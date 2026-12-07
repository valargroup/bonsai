//! The address layout, the framing and domain separation of every hash input, the prepared seed
//! states and the keyed BLAKE2b state, against the signature ZIP's "Addresses" and "Rationale
//! for the hash inputs" tables (scheme-testing-8, -9, -11).
use super::{counting_inputs, fixture_message, hex};
use crate::hash::{Hashes, Kind, Position};
use crate::params::{
    DIGEST_LABEL, FORS_HEIGHT, FORS_TREES, KEY_LABEL, MESSAGE_LABEL, N, PARAMETER_BLOCK,
    PRUNED_NODE_LABEL, WOTS_CHAINS, WOTS_LABEL,
};
use crate::record::{self, Call, Role};
use crate::{verify, KeyMode, SigningKey};
use blake2::{Blake2b512, Blake2s256, Digest};
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

const KINDS: [Kind; 7] = [
    Kind::WotsChain,
    Kind::WotsPublicKey,
    Kind::Tree,
    Kind::Fors,
    Kind::ForsRoots,
    Kind::WotsSecret,
    Kind::ForsSecret,
];

/// scheme-testing-8: "Addresses" is layer || be64(tree) || type || be32(w1) || be32(w2) ||
/// be32(w3). Trees are at most 24 bits (layer 0 has 2^24 trees), held in a `u32`, so the test
/// covers every 32-bit boundary; the eight-byte field must still carry them unshifted.
#[test]
fn addresses_encode_every_field_big_endian() {
    for layer in 0..3 {
        for tree in [
            0u32,
            1,
            0xFF,
            0x100,
            0xFFFF,
            0xFF_FFFF,
            0x100_0000,
            0x8000_0000,
            u32::MAX,
        ] {
            for (kind, number) in KINDS.into_iter().zip(0u8..) {
                for words in [[0, 0, 0], [1, 2, 3], [0x8000_0000, 0xFF, u32::MAX]] {
                    let at = Position {
                        layer,
                        tree,
                        leaf: words[0],
                    };
                    let address = at.address(kind, words);
                    let mut expected = std::vec![layer as u8];
                    expected.extend((tree as u64).to_be_bytes());
                    expected.push(number);
                    for word in words {
                        expected.extend(word.to_be_bytes());
                    }
                    assert_eq!(address.to_vec(), expected);
                    // Round trip: every field reads back from its offset.
                    assert_eq!(usize::from(address[0]), layer);
                    assert_eq!(
                        u64::from_be_bytes(address[1..9].try_into().unwrap()),
                        u64::from(tree)
                    );
                    assert_eq!(address[9], number);
                    for (i, word) in words.into_iter().enumerate() {
                        let at = 10 + 4 * i;
                        assert_eq!(
                            u32::from_be_bytes(address[at..at + 4].try_into().unwrap()),
                            word
                        );
                    }
                }
            }
        }
    }
}

fn record_key_and_signatures() -> (Vec<Call>, [u8; 40], Vec<Vec<u8>>) {
    let inputs = counting_inputs();
    record::start();
    let key = SigningKey::from_seed(KeyMode::Regular, inputs.secret, inputs.pk_seed);
    let messages: Vec<Vec<u8>> = [0usize, 52, 200]
        .into_iter()
        .map(|length| (0..length).map(|i| (i * 31 + 7) as u8).collect())
        .collect();
    for message in &messages {
        let signature = key.sign(message);
        assert!(verify(&key.public_key(), message, &signature));
    }
    (record::stop(), key.public_key(), messages)
}

/// The role of a keyed call, read from its framing: the secret seeds take the 40-byte key; the
/// randomizer and the derived siblings take SK.prf and start with S, then their label.
fn keyed_role(call: &Call, seed: &[u8]) -> &'static str {
    let input = call.input.as_ref().unwrap();
    if call.role == Role::Keyed(40) {
        return "secret seed";
    }
    assert_eq!(call.role, Role::Keyed(N));
    assert_eq!(&input[..N], seed, "keyed SK.prf calls start with S");
    if input[N..].starts_with(MESSAGE_LABEL) {
        "randomizer"
    } else if input[N..].starts_with(PRUNED_NODE_LABEL) {
        "derived sibling"
    } else {
        panic!("keyed call with no role: {}", hex(input))
    }
}

/// scheme-testing-9: every hash call of one regular key generation and three signatures and
/// verifications, against the ZIP's hash table: input lengths, the fixed bytes of each frame,
/// the address types each function takes, no input under two roles and no address under two
/// inputs. H is the BLAKE2s parent hash of docs/spec.md and zips#46.
#[test]
fn every_hash_input_is_framed_as_the_zip_table_says() {
    let (calls, public_key, messages) = record_key_and_signatures();
    let seed = &public_key[..N];
    let parameter_hash = Blake2b512::digest(PARAMETER_BLOCK);
    let mut roles_of_input: BTreeMap<[u8; 16], BTreeSet<&str>> = BTreeMap::new();
    let mut input_of_address: BTreeMap<(Role, [u8; 22]), [u8; 16]> = BTreeMap::new();
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for call in &calls {
        let role = match call.role {
            Role::F => {
                assert_eq!(call.len, 106);
                let kind = call.address.unwrap()[9];
                assert!([0, 3, 5, 6].contains(&kind), "F at type {kind}");
                "F"
            }
            Role::H => {
                assert_eq!(call.len, 126);
                let kind = call.address.unwrap()[9];
                assert!([2, 3].contains(&kind), "H at type {kind}");
                "H"
            }
            Role::T => {
                let kind = call.address.unwrap()[9];
                let expected = match kind {
                    4 => 128 + 22 + FORS_TREES * N,
                    1 => 128 + 22 + WOTS_CHAINS * N,
                    _ => panic!("T at type {kind}"),
                };
                assert_eq!(call.len, expected);
                "T"
            }
            Role::Digit => {
                let input = call.input.as_ref().unwrap();
                assert_eq!(call.len, 86);
                assert_eq!(&input[..20], WOTS_LABEL);
                assert_eq!(&input[20..40], seed);
                let address = call.address.unwrap();
                assert_eq!(address[9], 0, "digit hash at type 0");
                assert_eq!(&address[14..], &[0; 8], "digit hash words (leaf, 0, 0)");
                "digit"
            }
            Role::First => {
                let input = call.input.as_ref().unwrap();
                assert!(messages.iter().any(|m| call.len == 80 + m.len()));
                assert_eq!(&input[..20], MESSAGE_LABEL);
                assert_eq!(&input[40..80], public_key);
                "I"
            }
            Role::Digest => {
                let input = call.input.as_ref().unwrap();
                assert_eq!(call.len, 128);
                assert_eq!(&input[..20], DIGEST_LABEL);
                assert_eq!(&input[40..60], seed);
                assert_eq!(&input[124..], &[0; 4]);
                "D"
            }
            Role::Parameters => {
                assert_eq!(call.input.as_deref(), Some(&PARAMETER_BLOCK[..]));
                assert_eq!(call.len, 182);
                "P"
            }
            Role::Keyed(_) => {
                let input = call.input.as_ref().unwrap();
                let role = keyed_role(call, seed);
                match role {
                    "secret seed" => {
                        assert_eq!(call.len, 85);
                        assert_eq!(&input[..19], KEY_LABEL);
                        assert!(input[19] <= 1 && input[20] <= 1, "mode and role bytes");
                        assert_eq!(input[21..], parameter_hash[..]);
                    }
                    "randomizer" => {
                        assert!(messages.iter().any(|m| call.len == 44 + m.len()));
                    }
                    _ => {
                        assert_eq!(call.len, 69);
                        assert_eq!(input[N + 27 + 9], Kind::Tree as u8);
                    }
                }
                role
            }
        };
        *seen.entry(role).or_default() += 1;
        roles_of_input.entry(call.digest).or_default().insert(role);
        if let (Some(address), Role::F | Role::H | Role::T) = (call.address, call.role) {
            let earlier = *input_of_address
                .entry((call.role, address))
                .or_insert(call.digest);
            assert_eq!(
                earlier,
                call.digest,
                "two inputs at address {}",
                hex(&address)
            );
        }
    }
    for role in [
        "F",
        "H",
        "T",
        "digit",
        "I",
        "D",
        "P",
        "secret seed",
        "randomizer",
        "derived sibling",
    ] {
        assert!(seen.get(role).copied().unwrap_or(0) > 0, "no {role} call");
    }
    for (digest, roles) in roles_of_input {
        assert_eq!(roles.len(), 1, "input {} under {roles:?}", hex(&digest));
    }
}

/// scheme-testing-8: in every recorded address the words the ZIP marks unused are zero, and
/// FORS addresses name layer 0.
#[test]
fn unused_address_words_are_zero_for_every_kind() {
    let (calls, _, _) = record_key_and_signatures();
    let mut kinds = BTreeSet::new();
    for call in calls {
        let Some(address) = call.address else {
            continue;
        };
        let word =
            |i: usize| u32::from_be_bytes(address[10 + 4 * i..14 + 4 * i].try_into().unwrap());
        let kind = address[9];
        kinds.insert(kind);
        match kind {
            0 => {}                                          // (leaf, chain, step)
            1 | 4 => assert_eq!((word(1), word(2)), (0, 0)), // (leaf, 0, 0)
            2 => assert_eq!(word(0), 0),                     // (0, height, index)
            3 => {}                                          // (leaf, height, index)
            5 => assert_eq!(word(2), 0),                     // (leaf, chain, 0)
            6 => assert_eq!(word(1), 0),                     // (leaf, 0, index)
            _ => panic!("address type {kind}"),
        }
        if [3, 4, 6].contains(&kind) {
            assert_eq!(address[0], 0, "FORS addresses are at layer 0");
        }
        assert!(address[0] <= 2);
    }
    assert_eq!(kinds, (0..7).collect());
}

/// scheme-testing-8: one signature's FORS calls use 18 * 2,047 node addresses and 18 * 1,024
/// secret addresses, 55,278 in all, each with one input and carrying the global index
/// t * 2^(10 - j) + i that "Addresses" defines.
#[test]
fn fors_addresses_at_one_position_are_distinct_and_global() {
    let inputs = counting_inputs();
    let key = SigningKey::from_seed(KeyMode::Regular, inputs.secret, inputs.pk_seed);
    record::start();
    let _ = key.sign(&fixture_message(5));
    let calls = record::stop();
    // The signer derives the revealed secret twice; a repeated address must repeat its input.
    let mut inputs = BTreeMap::new();
    for call in calls {
        if let Some(address) = call.address {
            if address[9] == Kind::Fors as u8 || address[9] == Kind::ForsSecret as u8 {
                let earlier = *inputs.entry(address).or_insert(call.digest);
                assert_eq!(earlier, call.digest, "two inputs at {}", hex(&address));
            }
        }
    }
    let recorded: BTreeSet<_> = inputs.into_keys().collect();
    let first = recorded.iter().next().unwrap();
    let (tree, leaf) = (&first[1..9], &first[10..14]);
    let mut expected = BTreeSet::new();
    for t in 0..FORS_TREES as u32 {
        for height in 0..=FORS_HEIGHT as u32 {
            for i in 0..1u32 << (FORS_HEIGHT as u32 - height) {
                let index = (t << (FORS_HEIGHT as u32 - height)) + i;
                let mut address = [0; 22];
                address[1..9].copy_from_slice(tree);
                address[9] = Kind::Fors as u8;
                address[10..14].copy_from_slice(leaf);
                address[14..18].copy_from_slice(&height.to_be_bytes());
                address[18..].copy_from_slice(&index.to_be_bytes());
                expected.insert(address);
                if height == 0 {
                    address[9] = Kind::ForsSecret as u8;
                    address[14..18].fill(0);
                    expected.insert(address);
                }
            }
        }
    }
    assert_eq!(expected.len(), 55_278);
    assert_eq!(recorded, expected);
}

/// scheme-testing-11: the prepared BLAKE2s and BLAKE2b states after the padded seed block
/// equal one-shot hashing of the whole input, for 196 seeds: all-zero (the padding itself),
/// all-0xff, seeds whose tail equals the padding, and seeded random seeds.
#[test]
fn prepared_seed_states_equal_one_shot_hashing() {
    let mut seeds: Vec<[u8; N]> = std::vec![[0; N], [0xff; N]];
    for zeros in 1..N {
        let mut seed = [0xa5; N];
        seed[N - zeros..].fill(0);
        seeds.push(seed);
    }
    let mut state = [0u8; 64];
    while seeds.len() < 196 {
        state = Blake2b512::digest(state).into();
        seeds.push(state[..N].try_into().unwrap());
    }
    let left = [0x6a; N];
    let right = [0xb9; N];
    for seed in seeds {
        let hashes = Hashes::new(&seed);
        let one_shot_s = |address: &[u8], data: &[u8]| {
            let digest = Blake2s256::new()
                .chain_update(seed)
                .chain_update([0; 64 - N])
                .chain_update(address)
                .chain_update(data)
                .finalize();
            digest[..N].to_vec()
        };
        let one_shot_b = |address: &[u8], data: &[u8]| {
            let digest = Blake2b512::new()
                .chain_update(seed)
                .chain_update([0; 128 - N])
                .chain_update(address)
                .chain_update(data)
                .finalize();
            digest[..N].to_vec()
        };
        let at = Position::new(0, 0x00ab_cdef);
        let chain = at.address(Kind::WotsChain, [at.leaf, 52, 6]);
        assert_eq!(hashes.f(chain, &left).to_vec(), one_shot_s(&chain, &left));
        let parent = at.tree_node(3, 2);
        assert_eq!(
            hashes.h(parent, &left, &right).to_vec(),
            one_shot_s(&parent, &[left, right].concat())
        );
        for count in [FORS_TREES, WOTS_CHAINS] {
            let nodes = std::vec![right; count];
            let address = at.address(Kind::ForsRoots, [at.leaf, 0, 0]);
            assert_eq!(
                hashes.t(address, &nodes).to_vec(),
                one_shot_b(&address, nodes.as_flattened())
            );
        }
    }
}
