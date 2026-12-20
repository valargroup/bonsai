//! Supply the public authentication path just as the USB host does.
use super::*;

pub(crate) fn sign(secret: &[u8; 2 * N], public: &Node) -> Vec<u8> {
    let mut setup = KeySetup::new(secret, public);
    let mut leaves = vec![0; TOP_LEAVES as usize * N];
    let mut offset = 0;
    while !setup.is_complete() {
        let n = setup.next_leaves(&mut leaves[offset..]);
        assert!(n > 0);
        offset += n;
    }
    assert_eq!(offset, leaves.len());
    let key = setup.key().unwrap();
    let digest = [0x5a; 32];
    let mut stream = key.start(b"ZcashT", &digest).unwrap();
    let mut slot = usize::from(stream.top_index());
    let mut row = leaves.as_chunks::<N>().0.to_vec();
    let mut path = Vec::with_capacity(TOP_PATH_BYTES);
    let mut scratch = Scratch::new();
    let address = Address::wots(TOP_LAYER, 0);
    for height in 1..=LIVE_HEIGHT {
        path.extend_from_slice(&row[slot ^ 1]);
        row = row
            .chunks_exact(2)
            .enumerate()
            .map(|(i, pair)| {
                key.parent(
                    &mut scratch,
                    &address,
                    height as u32,
                    i as u32,
                    &pair[0],
                    &pair[1],
                )
            })
            .collect();
        slot >>= 1;
    }
    path.extend_from_slice(&key.upper_siblings());
    assert!(stream.accept_top_path(key, &path, false));
    let mut record = key.public_key().to_vec();
    record.extend_from_slice(&digest);
    let mut piece = [0; MAX_PIECE_BYTES];
    loop {
        let n = stream.next_piece(key, &mut piece).unwrap();
        if n == 0 {
            break;
        }
        record.extend_from_slice(&piece[..n]);
    }
    assert_eq!(record.len(), 2 * N + digest.len() + 9_134);
    record
}
