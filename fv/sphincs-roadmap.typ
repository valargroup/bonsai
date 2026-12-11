// SPHINCS+ security: a proof roadmap.
// Build: typst compile fv/sphincs-roadmap.typ
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

#set document(title: "SPHINCS+ security: a proof roadmap")
#set page(paper: "a4", margin: (x: 20mm, y: 22mm), numbering: "1")
#set text(size: 10pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading.where(level: 1): it => { v(0.6em); it; v(0.2em) }
#show link: set text(fill: rgb("#1f4e8a"))
#set table(align: left)
#show table: set par(justify: false)
#show figure.where(kind: table): set block(breakable: true)

// ---------- notation ----------
#let Th = math.op("Th")
#let InSec = math.op("InSec")
#let Succ = math.op("Succ")
#let Adv = math.op("Adv")
#let PRF = math.op("PRF")
#let PRFm = $"PRF"_("msg")$
#let Hm = $H_("msg")$
#let DIST = math.op("DIST")
#let SP = math.op("SP")
#let MAP = math.op("MAP")
#let Vf = math.op("Vf")
#let getsr = $limits(arrow.l)^(#text(size: 6.5pt)[\$])$
#let Sk = $"SK"$
#let PK = $"PK"$
#let skseed = $"SK.seed"$
#let skprf = $"SK.prf"$
#let pkseed = $"PK.seed"$
#let pkroot = $"PK.root"$
#let len = $"len"$
#let Tk = $"T"_k$
#let Tlen = $"T"_"len"$

// ---------- three-part result boxes ----------
#let kindcolor = (
  "Definition": rgb("#2f5f97"),
  "Theorem": rgb("#9b2f2f"),
  "Lemma": rgb("#6a3f9b"),
  "Observation": rgb("#2f7a4f"),
  "Generic bound": rgb("#8a6a1f"),
)
#let part(name, c, body) = block(above: 0.75em, below: 0.2em)[
  #text(fill: c, size: 8pt, weight: "bold", tracking: 0.6pt)[#upper(name)] \
  #body
]
#let result(kind, id, title, src: none, why-title: [Goal, intuition, caveats], stmt, why, sketch) = {
  let c = kindcolor.at(kind, default: black)
  let box = block(
    breakable: true, width: 100%,
    inset: (left: 9pt, right: 7pt, top: 7pt, bottom: 7pt),
    stroke: (left: 2.2pt + c), fill: c.lighten(95%),
    above: 1.1em, below: 1.1em,
  )[
    #text(fill: c, weight: "bold")[#kind #(id + ".")] #h(0.25em) *#title* #h(1fr)
    #if src != none { text(size: 8pt, fill: luma(80))[#src] }
    #v(0.15em)
    #if stmt != none { part([Statement], c, stmt) }
    #if why != none { part(why-title, c, why) }
    #if sketch != none and sketch != [] { part([Proof sketch], c, sketch) }
  ]
  figure(box, kind: "result", supplement: kind, numbering: _ => id, outlined: false)
}
#let defn(id, title, src: none, body, remarks) = result(
  "Definition", id, title, src: src, why-title: [Remarks], body, remarks, none,
)
#show figure.where(kind: "result"): set align(start)
#show figure.where(kind: "result"): set block(breakable: true)
#show figure.where(kind: "result"): it => it.body

#let note(body) = block(
  width: 100%, inset: 7pt, radius: 2pt, fill: luma(245), stroke: 0.4pt + luma(200),
)[#body]

// diagram styling helpers
#let col-asm = rgb("#f6efe0")
#let col-lem = rgb("#efe8f7")
#let col-thm = rgb("#f7e6e6")
#let col-gen = rgb("#e8f1ea")
#let col-old = rgb("#eeeeee")

// ==========================================================================
#align(center)[
  #text(size: 17pt, weight: "bold")[SPHINCS#super[+] security: a proof roadmap]
  #v(0.2em)
  #text(size: 11pt)[Notes on the reductions behind the tight proof, \ with the EasyCrypt formalization alongside]
  #v(0.4em)
  #text(size: 9pt, fill: luma(80))[Prepared for the Bonsai formal-verification effort (`fv/`). Companion to `fv/README.md`.]
]

#v(0.6em)

#note[
  *How to read these notes.* Each reduction appears as a box with three parts:
  + *Statement*: the theorem or lemma, with the bound as the source states it.
  + *Goal, intuition, caveats*: why the step exists, why it is true, and what is easy to get wrong.
  + *Proof sketch*: the shape of the reduction (which challenge goes where, and what the extraction returns). Full proofs are in the sources.

  Definitions use the same box with a Remarks part instead. Identifiers (D for definitions, L for lemmas, T for theorems, G for generic bounds, O for observations) match the nodes of the roadmap figures in @sec-roadmap.
]

#v(0.4em)

#table(
  columns: (auto, 1fr, 1.15fr),
  stroke: 0.4pt + luma(190),
  inset: 5pt,
  table.header([*Key*], [*Source*], [*Used here for*]),
  [R3.1], [SPHINCS#super[+] submission v3.1, section 9 (also 2.7 and 8)], [ITSR and DM-SPR definitions, the original (flawed) Theorem 9.1, generic attack bounds, security level],
  [HK22], [Hülsing, Kudinov. Recovering the tight security proof of SPHINCS#super[+]. ePrint 2022/346], [WOTS-TW, the SM-\* notions, Theorems 1--3 (the tight proof), generic bounds of section 8 and appendices D, E],
  [BDGHMS23], [Barbosa, Dupressoir, Grégoire, Hülsing, Meijers, Strub. Machine-checked security for XMSS as in RFC 8391 and SPHINCS#super[+]. CRYPTO 2023], [EasyCrypt Security Theorems 1--3, the formal game definitions],
  [SPX+C], [Hülsing, Kudinov, Ronen, Yogev. SPHINCS#super[+]C], [WOTS+C, S-TCR(Prop): only in @sec-bonsai],
  [BH19], [Bernstein, Hülsing. Decisional second-preimage resistance. ASIACRYPT 2019], [DSPR and PRE from SPR and DSPR (reproduced as HK22 appendix D)],
)

#outline(depth: 2, indent: auto)

// ==========================================================================
= The setting <sec-setting>

== The objects

A SPHINCS#super[+] key pair is $Sk = (skseed, skprf, pkseed, pkroot)$ and $PK = (pkseed, pkroot)$. The proof never looks at a concrete hash function. It sees four kinds of primitive:

#table(
  columns: (auto, auto, 1fr, 1fr),
  stroke: 0.4pt + luma(190),
  inset: 5pt,
  table.header([*Primitive*], [*Type*], [*Role in SPHINCS#super[+]*], [*Bonsai instance*]),
  [$F = Th_1$], [tweakable hash, $n -> n$], [WOTS chain steps; FORS leaf from FORS secret], [$F$ (BLAKE2s-256, 106-byte input)],
  [$H = Th_2$], [tweakable hash, $2n -> n$], [Merkle parents in XMSS and FORS trees], [$H$ (BLAKE2s-256)],
  [$Tlen$], [tweakable hash, $len dot n -> n$], [WOTS public key compression ($len$ chain ends)], [$T$ over 53 chain ends (BLAKE2b-512)],
  [$Tk$], [tweakable hash, $k dot n -> n$], [FORS public key ($k$ roots)], [$T$ over 18 roots (BLAKE2b-512)],
  [$PRF$], [keyed, $(skseed, "ADRS") -> n$], [WOTS and FORS secret elements], [$F(A, skseed)$, types 5 and 6],
  [$PRFm$], [keyed, $(skprf, "OptRand", M) -> n$], [randomizer $R$], [keyed BLAKE2b-512, personalized, over $S || M' || "be32"(c)$, with $M'$ the message with its context],
  [$Hm$], [keyed, $(R, PK, M) -> m$], [digest $"md"$ and instance index $"idx"$], [$D(I(dot))$, bits $[0, 212)$],
)

All tweakable hashes share the public parameter $P = pkseed$; the tweak is the address. The whole proof is driven by one structural invariant:

#note[
  *Address uniqueness.* Within one key pair, every call to a tweakable hash uses a distinct tweak, and the challenge positions of every reduction are a set of distinct tweaks. This is what lets each hash call count as an independent target. Every SM-\* notion below encodes it as the predicate $DIST$.
]

== Security games

#defn("D1", [EU-CMA], src: [HK22 Def. 15; BDGHMS23 Fig. 15])[
  For $Sigma = ("Kg", "Sign", Vf)$ and an adversary $cal(A)$ making $q_s$ classical signing queries $M_1, ..., M_(q_s)$:
  $ Succ^("eu-cma")_(Sigma, q_s)(cal(A)) = Pr[("sk", "pk") <- "Kg"(); (M^*, sigma^*) <- cal(A)^("Sign"("sk", dot))("pk") : Vf("pk", M^*, sigma^*) = 1 and M^* in.not {M_i}]. $
  $InSec^("eu-cma")(Sigma; xi, q_s)$ is the maximum over adversaries running in time $xi$.
][
  - Signing queries stay classical even for quantum adversaries: the signer is an honest classical device. Quantum access applies only to public functions.
  - Time is counted in hash evaluations throughout. The adversary's own hash queries are what the generic bounds of @sec-generic count.
]

#defn("D2", [EU-naCMA and $d$-EU-naCMA (= M-EUF-GCMA)], src: [HK22 Def. 8 and §6; BDGHMS23 Fig. 11--12])[
  *One instance.* $cal(A)_1$ outputs messages $M_1, ..., M_q$ *before* it sees the public key; it then receives $"pk"$ and the signatures and must forge on a fresh message. For one-time schemes $q = 1$.

  *$d$ instances.* One public seed $"Seed"$ is sampled and kept hidden during the first stage. $cal(A)_1$ has a signing oracle that takes $(M, "ADRS")$, generates a fresh WOTS-TW key pair at prefix $"ADRS"$, and returns $(sigma, M, "pk"')$ where $"pk"'$ omits the seed. $cal(A)_1$ also has the collection oracle $Th_lambda("Seed", dot, dot)$. Then $cal(A)_2$ gets $"Seed"$ and outputs $(M^*, sigma^*, j)$. It wins if
  $ Vf("pk"_j, sigma^*, M^*) = 1 and M^* != M_j and DIST({"ADRS"_i}) and {"ADRS"_i} inter {"adrs"(T) : T "queried to" Th_lambda} = emptyset. $
][
  - The decisive restriction is the order: the message of each instance is fixed before its public key exists. A reduction may therefore build the public key *around* the signature, which is what makes the WOTS proof tight (@sec-wots).
  - BDGHMS23 calls the same game M-EUF-GCMA ("generic chosen message") and checks the address rules with an explicit validity predicate $"VAD"_d$.
  - This notion is too weak for standalone XMSS, where the adversary influences what WOTS signs; that is why BDGHMS23 needs the ROM for XMSS (@thm-ec3). It is enough for SPHINCS#super[+], where WOTS signs only tree roots and FORS public keys that the signer computes.
]

#defn("D3", [EUF-RMA for fixed-length XMSS], src: [BDGHMS23 Fig. 14])[
  The adversary picks an address $"ad"$. The game generates a fixed-length XMSS-TW key at $"ad"$, signs $2^(h')$ *uniformly random* $n$-bit messages (one tree of height $h'$), and hands the adversary $"pk"$, the messages and the signatures. The adversary wins with a valid signature on a message outside that list.
][
  This is the interface BDGHMS23 uses between one XMSS tree and the hash-then-sign wrapper. SPHINCS#super[+] does not use it verbatim, because its inner messages are signer-derived nodes, not random strings (@sec-trees).
]

== Two design facts the proof depends on

#result("Observation", "O1", [Distinct tweaks remove multi-target degradation], src: [R3.1 §8.1.1, §9.3.1])[
  Let $f : {0,1}^alpha -> {0,1}^n$ be random and give a $q$-query classical adversary $p$ targets $y_i = f(x_i)$ of the *same* function. It finds a (second) preimage of some target with probability about $p q \/ 2^n$. If instead target $i$ lives under its own function $f_(T_i)$ (distinct tweaks, independent random functions), the success probability is at most $(q+1)\/2^n$, independent of $p$.
][
  - This is the reason tweakable hashes exist. SPHINCS#super[+] exposes about $k dot 2^(h+a+1)$ hash targets per key. Without tweaks every one of them would cost $log_2$ of their number in bits.
  - The protection is exactly as good as the uniqueness of tweaks. Two calls with the same $(P, T)$ fall back into one function and re-create the $p$ factor. Inside a key this is address uniqueness. *Across keys* the tweak carries no key identity, so the public seed $P$ must differ between keys; this is the source of Bonsai's rule that every key has its own uniformly random $S$.
  - For a real hash, the keys of the functions are $P || "ADRS"$, not uniform keys. R3.1 notes that this assumes no exponentially large subset of the domain on which second preimages are easy, which holds for Merkle--Damgård and sponge hashes when the compression function behaves randomly.
][
  Each query $x$ is evaluated under exactly one tweak, so it can hit at most one target, with probability $2^(-n)$. A union bound over $q$ queries plus the final output gives $(q+1) \/ 2^n$.
]

#result("Observation", "O2", [Verifiable index selection], src: [R3.1 §8.1.4])[
  If the FORS instance index $I$ were not bound to the message, the adversary could hash a message to $k$ positions and then search all $2^h$ instances for one where all $k$ positions are already revealed. Computing $("md" || "idx") = Hm(R, PK, M)$ fixes $I$ together with the positions and removes this factor $2^h$.
][
  This is why the property assumed of $Hm$ is *interleaved* target subset resilience (@def-itsr) rather than the multi-target TSR of earlier work, where $I$ was the adversary's free choice. The verifier recomputes $I$, so it does not appear in the signature either.
][] <thm-o2>

#note[
  *Notation and units.* Parameter names follow FIPS 205: $h$ is the hypertree height, $d$ the number of layers, $h' = h\/d$ the height of one XMSS tree, $k$ the number of FORS trees, $a$ the height of a FORS tree (so $2^a$ leaves), $w$ the Winternitz parameter, $len = len_1 + len_2$ the number of WOTS chains, and $m$ the digest length. The functions $Tlen$ and $Tk$ are FIPS 205's $T_ell$, set upright to keep them apart from tweaks $T_i$. HK22 and BDGHMS23 write $l$ for $len$ and $t$ for $2^a$. One exception to FIPS 205: lengths are in *bits*, as in HK22 and BDGHMS23, because some quantities are not whole bytes (Bonsai uses 212 digest bits). So $n = 128, 192, 256$ for SPHINCS#super[+] and $n = 160$ for Bonsai, and generic bounds read $2^n$. FIPS 205 and R3.1 count $n$ in bytes and write $2^(8n)$.
]

// ==========================================================================
= The assumptions, formally <sec-assumptions>

== Tweakable hash functions and collections

#defn("D4", [Tweakable hash function, collection, DIST], src: [HK22 Def. 1, Def. 7; BDGHMS23 §2])[
  A tweakable hash function is $Th : cal(P) times cal(T) times {0,1}^alpha -> {0,1}^n$, $"MD" <- Th(P, T, M)$, with public parameter $P$ and tweak $T$. A *collection* $Th_lambda = {Th_(alpha_i)}$ is a family of tweakable hashes for several input lengths $alpha_i$ that share $P$. For a list of tweaks,
  $ DIST(T_1, ..., T_p) = [forall i != k : T_i != T_k]. $
  A notion for "$Th_m$ as a member of $Th_lambda$" is the stand-alone notion with one change: the first-stage adversary also gets classical access to $Th_lambda(P, dot, dot)$, provided no tweak it uses there is also used in a challenge query.
][
  - Collections exist because in SPHINCS#super[+] the input of one challenge (a parent node) is the output of other functions (children, compressed public keys) under the same $P$. Without the collection oracle, a reduction could not compute those inputs before it learns $P$.
  - The tweak-disjointness condition between the two oracles is easy to violate in a concrete scheme: if two members of the collection are called with the same address, the condition fails even though the functions differ. @sec-bonsai returns to this for Bonsai's digit hash.
  - *Tweak advice*: some reductions (@thm-gen-thf) need the adversary to announce all its challenge tweaks in advance. SPHINCS#super[+] reductions can, because all addresses of the virtual structure are known up front.
]

== The four THF notions of the tight proof

Each notion is a two-stage game: $cal(A)_1$ fixes $p$ targets through a challenge oracle under a hidden $P$, then $cal(A)_2$ receives $P$ and attacks one target. Quantum adversaries have quantum access to public functions and classical access to challenge oracles.

#defn("D5", [SM-TCR: single-function, multi-target, target-collision resistance], src: [HK22 Def. 2; BDGHMS23 Fig. 5, 7])[
  $cal(A)_1$ makes $p$ queries $(T_i, M_i)$ to $Th(P, dot, dot)$; let $Q = {(T_i, M_i)}$.
  $ Succ^("sm-tcr")_(Th, p)(cal(A)) = Pr[ & P getsr cal(P); S <- cal(A)_1^(Th(P, dot, dot))(); (j, M) <- cal(A)_2(Q, S, P) : \
    & Th(P, T_j, M) = Th(P, T_j, M_j) and M != M_j and DIST(T_1, ..., T_p) ]. $
][
  - "Target" because the adversary commits to $M_j$ before seeing $P$; this is weaker than collision resistance, which is why output length $n$ (not $2n$) suffices.
  - The reduction, not the forger, plays $cal(A)_1$: it queries every honest node of the structure as a target. Because it chose the inputs, it knows them, which matters for FORS secrets (@lem-fs).
]

#defn("D6", [SM-PRE: single-function, multi-target preimage resistance], src: [HK22 Def. 3; BDGHMS23 Fig. 8])[
  $cal(A)_1$ makes $p$ queries $T_i$; the oracle samples a hidden $x_i getsr {0,1}^alpha$ and returns $y_i = Th(P, T_i, x_i)$.
  $ Succ^("sm-pre")_(Th, p)(cal(A)) = Pr[P getsr cal(P); S <- cal(A)_1^(Th(P, dot, x_i))(); (j, M) <- cal(A)_2(Q, S, P) : Th(P, T_j, M) = y_j and DIST]. $
][
  - The target is the image of a uniform *input*, not a uniform element of the range. That is the only distribution a reduction can plant cheaply, and it is why WOTS needs undetectability first (@thm-w1, hop 2).
  - The reduction does not learn $x_i$. So SM-PRE cannot be used where the reduction must later reveal the preimage (FORS secrets): that situation is "T-openPRE" in the terminology of BH19, handled by @lem-pre.
]

#defn("D7", [SM-UD: single-function, multi-target undetectability], src: [HK22 Def. 4; BDGHMS23 Fig. 6])[
  A hidden bit $b$. On tweak $T_i$ the oracle $O_P(T_i, b)$ returns $Th(P, T_i, x_i)$ for fresh uniform $x_i$ if $b = 0$, and a uniform $y_i in {0,1}^n$ if $b = 1$.
  $ Adv^("sm-ud")_(Th, p)(cal(A)) = abs( Pr[1 <- cal(A)_2(Q, S, P) and DIST : S <- cal(A)_1^(O_P(dot, 0))] - Pr[1 <- cal(A)_2(Q, S, P) and DIST : S <- cal(A)_1^(O_P(dot, 1))] ). $
][
  - UD is the property that was missing in R3.1's argument. A chain value inside WOTS is an *output of $F$*, not a uniform string. UD says the two look alike, which lets a proof treat an intermediate chain value as a fresh uniform input.
  - It is a decisional notion, so its generic quantum bound has the shape $q \/ 2^(n\/2)$ rather than $q^2 \/ 2^n$ (@thm-gen-ud). Both reach 1 at $q approx 2^(n\/2)$.
]

#defn("D8", [SM-DSPR: decisional second-preimage resistance], src: [HK22 Def. 5--6; BH19])[
  The second-preimage-exists predicate is $SP_(P,T)(x) = [abs(Th_(P,T)^(-1)(Th_(P,T)(x))) >= 2]$. $cal(A)_1$ makes $p$ queries $(T_i, M_i)$ to $Th(P, dot, dot)$, then $cal(A)_2$ outputs $(j, b)$.
  $ "succ" = Pr[SP_(P, T_j)(M_j) = b and DIST], quad "triv" = Pr[SP_(P, T_j)(M_j) = 1 and DIST], $
  $ Adv^("sm-dspr")_(Th, p)(cal(A)) = max{0, "succ" - "triv"}. $
][
  - For a random length-preserving function, about $1\/e$ of all inputs have no second preimage, so "always answer 1" is right with probability about $1 - 1\/e$. Advantage is measured against that trivial strategy.
  - DSPR replaces the false statistical assumption of R3.1 (@def-sib). Instead of requiring every image to have two preimages, it requires that nobody can *tell* which inputs have one.
]

== Keyed-hash notions

#defn("D9", [PRF], src: [HK22 Def. 13; BDGHMS23 Fig. 3--4])[
  For $F : cal(K) times cal(M) -> cal(N)$,
  $ Adv^("prf")_(F, q)(cal(A)) = abs( Pr_(S getsr cal(K))[cal(A)^(F(S, dot)) = 1] - Pr_(G getsr cal(N)^cal(M))[cal(A)^(G(dot)) = 1] ), $
  with $q$ classical queries.
][
  - Used three times in SPHINCS#super[+]: $PRF$ on $skseed$, $PRFm$ on $skprf$, and (standalone XMSS only) the message-key generator MKG of BDGHMS23.
  - A PRF hop is a "free" first step only if the scheme never queries the PRF on the same input twice for different purposes. Address uniqueness gives this for $PRF$; for $PRFm$ repeated queries return the same value in both worlds.
]

#defn("D10", [ITSR: interleaved target subset resilience], src: [R3.1 §9.1; HK22 Def. 11])[
  Let $MAP_(h,k,a) : {0,1}^m -> [0, 2^h - 1] times [0, 2^a - 1]^k$ send a digest to $((I, 1, J_1), ..., (I, k, J_k))$ with a *common* instance index $I$. For a keyed $H : cal(K) times {0,1}^alpha -> {0,1}^m$ let $G = MAP_(h,k,a) compose H$. The oracle $O(M_i)$ samples $K_i getsr cal(K)$ and returns $(K_i, G(K_i, M_i))$.
  $ Succ^("itsr")_(H, q)(cal(A)) = Pr[(K, M) <- cal(A)^(O(dot)) : G(K, M) subset.eq union.big_(j=1)^q G(K_j, M_j) and (K, M) in.not {(K_j, M_j)}]. $
][
  - This is the FORS-specific assumption. Read $G(K, M)$ as the set of FORS secrets a signature reveals: $I$ picks the FORS instance, $J_i$ the leaf in tree $i$. The adversary wins if a new $(R, M)$ selects only secrets that earlier signatures already revealed.
  - In SPHINCS#super[+], $K = R$ and the message is $(PK, M)$. The oracle's fresh uniform $K_i$ models $PRFm$ after it has been replaced by a random function.
  - "Interleaved" refers to $I$ being computed, not chosen (@thm-o2). Covered positions must lie in the same instance: secrets revealed at another $I$ do not count.
  - The adversary may evaluate $G$ itself on any $(K, M)$; those evaluations do not add to the covering set. For a random $H$ every such evaluation is one lottery ticket, which is where the factor $(q_("hash") + 1)$ in @thm-gen-itsr comes from.
] <def-itsr>

#defn("D11", [Distinct-function notions for keyed hashes: DM-SPR, DM-DSPR, DM-PRE, DM-UD], src: [R3.1 eq. (16); HK22 App. C])[
  Same as D5--D8 but for a keyed $H : cal(K) times {0,1}^alpha -> {0,1}^n$: $cal(A)_1$ chooses $p$ *distinct keys* $K_i$, the game samples $M_i getsr {0,1}^alpha$, and $cal(A)_2$ receives $(K_i, M_i)$ (SPR, DSPR) or $(K_i, H(K_i, M_i))$ (PRE), or distinguishes $H(K_i, M_i)$ from uniform (UD). For example,
  $ Succ^("dm-spr")_(H, p)(cal(A)) = Pr[{K_i} <- cal(A)_1(); M_i getsr {0,1}^alpha; (j, M') <- cal(A)_2({(K_i, M_i)}) : M' != M_j and H(K_j, M') = H(K_j, M_j) and DIST({K_i})]. $
][
  - "Distinct function" (R3.1's pq-dm-spr) differs from "multi-function" only in who picks the keys: here the adversary, there the game. For random functions they coincide.
  - These are the assumptions on the *underlying* keyed hash when a tweakable hash is built from one (robust construction, @thm-gen-thf). R3.1's old Theorem 9.1 is stated directly in DM-SPR.
]

#defn("D12", [M-eTCR: multi-target extended target-collision resistance], src: [BDGHMS23 Fig. 1--2; HRS16])[
  The adversary submits messages $x$; for each, the oracle samples a fresh key $k$ and records $(k, x)$. The adversary wins with $(i, k', x')$ such that $x' != x_i$ and $"KHF"(k_i, x_i) = "KHF"(k', x')$. Note $k'$ is free ("extended").
][
  Only standalone XMSS needs it, for message compression MCO. With MCO a random oracle it degenerates to a statistical collision event.
]

== The retired assumption

#defn("D13", [Every image has a sibling (R3.1 eq. 14)], src: [R3.1 §9])[
  $ forall k in {0,1}^n, forall y in "IMG"(F_k), exists x != x' : F_k(x) = F_k(x') = y. $
][
  - False for a random function: a point $x$ has no sibling with probability $(1 - 2^(-n))^(2^n - 1) approx 1\/e$. A good hash should therefore *violate* it, unless built specially (R3.1 suggests $"SHA2"("trunc"_248("SHA2"(x)))$ at a factor-2 cost).
  - It was used to argue that an unrevealed FORS secret keeps one bit of entropy. @lem-pre replaces it with DSPR.
] <def-sib>

== Summary of what the tight proof assumes

#figure(
  table(
    columns: (auto, auto, auto, 1fr, auto),
    stroke: 0.4pt + luma(190),
    inset: 4.5pt,
    align: (left, left, left, left, left),
    table.header([*Notion*], [*On*], [*Targets in T6*], [*Protects*], [*Generic status (quantum)*]),
    [PRF], [$PRF$], [$q_1 < 2^(h+1)(k dot 2^a + len)$], [all WOTS and FORS secrets], [proven],
    [PRF], [$PRFm$], [$q_s$], [randomizers], [proven],
    [ITSR], [$Hm$], [$q_s$], [FORS coverage], [conjectured],
    [SM-UD ($times w$)], [$F$], [$q_2 < 2^(h+1) len$], [hiding of unrevealed chain values], [proven],
    [SM-TCR], [$F$], [$q_3 + q_7$], [chain-step and FORS-leaf collisions], [proven],
    [SM-PRE], [$F$], [$q_2$], [chain values at signature positions], [tight bound needs a conjecture],
    [SM-TCR], [$H$], [$q_4 < k dot 2^(h+a+2)$], [Merkle collisions (XMSS and FORS)], [proven],
    [SM-TCR], [$Tk$], [$q_5 <= 2^h$], [FORS public keys], [proven],
    [SM-TCR], [$Tlen$], [$q_6 < 2^(h+1)$], [WOTS public keys], [proven],
    [$3 times$ SM-TCR + SM-DSPR], [$F$], [$q_8 <= k dot 2^(h+a)$], [unopened FORS secrets], [DSPR multi-target conjectured],
  ),
  caption: [Assumptions of the tight SPHINCS#super[+] bound (HK22 Theorem 3), with the target counts it uses. Status from HK22 Table 1.],
) <tab-assumptions>

// ==========================================================================
#page(flipped: true)[
= The roadmap <sec-roadmap>

#figure(
  diagram(
    spacing: (8mm, 12mm),
    node-stroke: 0.5pt,
    node-corner-radius: 3pt,
    node-inset: 5pt,
    node-shape: rect,
    edge-stroke: 0.6pt,
    mark-scale: 70%,
    // goal
    node((4.2, 0), align(center)[*T6* \ SPHINCS#super[+] EU-CMA \ (HK22 Thm 3)], fill: col-thm, name: <t6>),
    // second layer
    node((1.3, 0), align(left)[PRF on $skseed$ #h(1fr) #text(size: 7pt)[G0→G1] \
      PRF on $skprf$ #h(1fr) #text(size: 7pt)[G1→G2] \
      ITSR of $Hm$ #h(1fr) #text(size: 7pt)[G2→G3]], fill: col-asm, width: 40mm, name: <keys>),
    node((3.3, 1), align(center)[*T2* \ $d$-EU-naCMA \ WOTS-TW], fill: col-thm, name: <t2>),
    node((5.4, 1), align(center)[*L4* \ hypertree \ extraction], fill: col-lem, name: <l4>),
    node((7.6, 1), align(center)[*L5* FORS extraction \ *L7* FORS secrets], fill: col-lem, name: <l5>),
    // third layer
    node((3.3, 2), align(center)[*T1* \ EU-naCMA \ one WOTS-TW], fill: col-thm, name: <t1>),
    node((1.6, 2), align(center)[*L1* encoding \ antichain \ *L2* chains], fill: col-lem, name: <l1>),
    node((5.4, 2), align(center)[*L3* \ Merkle path \ extraction], fill: col-lem, name: <l3>),
    node((9.0, 2), align(center)[*L6* \ PRE from \ SPR + DSPR], fill: col-lem, name: <l6>),
    // assumptions
    node((2.2, 3), align(center)[SM-UD $F$ \ ($times w$, $q_2$)], fill: col-asm, name: <ud>),
    node((3.3, 3), align(center)[SM-TCR $F$ \ chains $q_3$], fill: col-asm, name: <tcrf>),
    node((4.4, 3), align(center)[SM-PRE $F$ \ $q_2$], fill: col-asm, name: <pref>),
    node((5.4, 3), align(center)[SM-TCR $H$ \ $q_4$], fill: col-asm, name: <tcrh>),
    node((6.4, 3), align(center)[SM-TCR $Tlen$ \ $q_6$], fill: col-asm, name: <tcrl>),
    node((7.4, 3), align(center)[SM-TCR $Tk$ \ $q_5$], fill: col-asm, name: <tcrk>),
    node((8.4, 3), align(center)[SM-TCR $F$ \ leaves $q_7$, \ secrets $q_8$], fill: col-asm, name: <tcrf2>),
    node((9.5, 3), align(center)[SM-DSPR $F$ \ $q_8$], fill: col-asm, name: <dspr>),
    // edges into T6 (labels near the source, where edges are apart)
    edge(<keys>, <t6>, "-|>"),
    edge(<t2>, <t6>, "-|>", text(size: 7pt)[G3.4→G4], label-pos: 0.4, label-side: left),
    edge(<l4>, <t6>, "-|>", text(size: 7pt)[G3→G3.3], label-pos: 0.4, label-side: right),
    edge(<l5>, <t6>, "-|>", text(size: 7pt)[G3.1--G3.4, G4], label-pos: 0.3, label-side: right),
    // inner
    edge(<t1>, <t2>, "-|>", text(size: 7pt)[same hops, \ $d$ instances], label-side: left),
    edge(<l1>, <t1>, "-|>"),
    edge(<l3>, <l4>, "-|>"),
    edge(<l6>, <l5>, "-|>"),
    edge(<ud>, <t1>, "-|>"),
    edge(<tcrf>, <t1>, "-|>"),
    edge(<pref>, <t1>, "-|>"),
    edge(<tcrh>, <l3>, "-|>"),
    edge(<tcrl>, <l4>, "-|>"),
    edge(<tcrk>, <l5>, "-|>"),
    edge(<tcrf2>, <l5>, "-|>"),
    edge(<tcrf2>, <l6>, "-|>", text(size: 7pt)[$times 3$], label-side: left),
    edge(<dspr>, <l6>, "-|>"),
    // the random-oracle boundary
    edge((1.3, 3.62), (10.6, 3.62), "-", stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed"),
      text(size: 7pt, fill: luma(70))[↑ standard model, no random oracle #h(1.5em) ↓ ROM / QROM], label-pos: 0.17, label-side: center, label-fill: white),
    // generic bounds and the security level
    node(enclose: (<b23>, <b4>, <b1>, <b6>, <b5>), stroke: (paint: rgb("#5f8f6a"), dash: "dashed"), inset: 4pt, name: <bnd>),
    node((1.3, 4.3), align(center)[*B2* PRF \ *B3* ITSR], fill: col-gen, name: <b23>),
    node((2.2, 4.3), align(center)[*B4* SM-UD], fill: col-gen, name: <b4>),
    node((4.4, 4.3), align(center)[*B1* SM-TCR \ (and S-TCR)], fill: col-gen, name: <b1>),
    node((6.4, 4.3), align(center)[*B6* simple THF: \ hash as (Q)RO], fill: col-gen, name: <b6>),
    node((9.0, 4.3), align(center)[*B5* SM-PRE, \ SM-DSPR (conj.)], fill: col-gen, name: <b5>),
    node((10.2, 4.3), align(center)[*T7* \ security level \ (bits)], fill: col-thm, name: <t7>),
    edge(<t6>, (10.2, 0), <t7>, "-|>", text(size: 7pt)[parameters $n, h, d, a, k, w$; budget $q_s$], label-pos: 0.3, label-side: left),
    edge(<bnd>, <t7>, "-|>"),
  ),
  caption: [The tight proof. Orange: assumptions. Purple: deterministic or combinatorial lemmas. Red: reductions. Green: generic bounds (@sec-generic, detailed in @fig-generic). Edge labels name the game hop of @thm-main that consumes the result. Everything above the dashed line, T6 included, is a standard-model statement about the orange notions. The random oracle enters only below it, in the generic bounds that T7 substitutes into T6.],
) <fig-roadmap>

#v(0.5em)

#grid(
  columns: (1fr, 1fr),
  gutter: 14mm,
  [
    #figure(
      diagram(
        spacing: (8mm, 10mm),
        node-stroke: 0.5pt, node-corner-radius: 3pt, node-inset: 5pt, node-shape: rect, mark-scale: 70%,
        node((1.5, 0), align(center)[*T0* SPHINCS#super[+] EU-CMA \ (R3.1 Thm 9.1, *flawed*)], fill: col-old, name: <t0>),
        node((0, 1), align(center)[PRF, $PRFm$], fill: col-asm, name: <a>),
        node((1, 1), align(center)[ITSR $Hm$], fill: col-asm, name: <b>),
        node((2, 1), align(center)[DM-SPR \ $F, H, T$], fill: col-asm, name: <c>),
        node((3, 1), align(center)[eq. 14 \ (D13)], fill: col-old, name: <d>),
        node((2.5, 2), align(center)[$"PRF"_("BM")$ as \ QROM (bitmasks)], fill: col-old, name: <e>),
        edge(<a>, <t0>, "-|>"), edge(<b>, <t0>, "-|>"), edge(<c>, <t0>, "-|>"),
        edge(<d>, <t0>, "-|>", stroke: (dash: "dashed")),
        edge(<e>, <c>, "-|>", [programs inputs], label-size: 7pt),
      ),
      caption: [The original reduction. The dashed premise is false for random functions, and the WOTS step needs more than SPR.],
    ) <fig-old>
  ],
  [
    #figure(
      diagram(
        spacing: (7mm, 9mm),
        node-stroke: 0.5pt, node-corner-radius: 3pt, node-inset: 5pt, node-shape: rect, mark-scale: 70%,
        node((1.5, 0), align(center)[*T5* XMSS-TW EUF-CMA \ (ROM for MCO)], fill: col-thm, name: <x3>),
        node((0, 1), align(center)[PRF \ MKG], fill: col-asm, name: <mkg>),
        node((1, 1), align(center)[M-eTCR \ MCO], fill: col-asm, name: <mco>),
        node((2.4, 1), align(center)[*T4* FL-XMSS-TW \ EUF-RMA], fill: col-thm, name: <x2>),
        node((0.9, 2), align(center)[PRF \ SKWG], fill: col-asm, name: <skwg>),
        node((2, 2), align(center)[*T3* WOTS-TW\$ \ M-EUF-GCMA], fill: col-thm, name: <x1>),
        node((3.1, 2), align(center)[SM-TCR \ PKCO], fill: col-asm, name: <pkco>),
        node((4.0, 2), align(center)[SM-TCR \ TRC], fill: col-asm, name: <trc>),
        node((1.2, 3), align(center)[SM-UD $F$ \ $(w-2)$], fill: col-asm, name: <eud>),
        node((2.2, 3), align(center)[SM-TCR $F$], fill: col-asm, name: <etcr>),
        node((3.2, 3), align(center)[SM-PRE $F$], fill: col-asm, name: <epre>),
        edge(<mkg>, <x3>, "-|>"), edge(<mco>, <x3>, "-|>"), edge(<x2>, <x3>, "-|>"),
        edge(<skwg>, <x2>, "-|>"), edge(<x1>, <x2>, "-|>"), edge(<pkco>, <x2>, "-|>"), edge(<trc>, <x2>, "-|>"),
        edge(<eud>, <x1>, "-|>"), edge(<etcr>, <x1>, "-|>"), edge(<epre>, <x1>, "-|>"),
      ),
      caption: [What BDGHMS23 machine-checks (their Figure 10). T3 is the step shared with SPHINCS#super[+]: it is HK22's Theorem 2 with the PRF removed.],
    ) <fig-ec>
  ],
)
]

*Walking the figure.* There are four independent strands, one per way a forgery can succeed, plus two bookkeeping hops:

+ *Key material* (left): replace $PRF$ and $PRFm$ by random functions. After this every secret is uniform and every randomizer is fresh.
+ *Message to FORS positions* (ITSR): the forgery's digest must select at least one FORS secret that no signature revealed. Otherwise the forger has broken ITSR.
+ *Structure* (L3, L4 and the TCR assumptions on $H$, $Tlen$, $Tk$, $F$): walk the forgery's authentication data from the top root downwards. Wherever the forged computation and the honest one first agree, the inputs just below that point are a collision under a tweak the reduction planted as a target. If no collision occurs anywhere, the forgery either contains a WOTS forgery for some instance, or reproduces the honest FORS leaf at an unrevealed position.
+ *One-time signatures* (T1, T2): a WOTS forgery gives, in some chain, an earlier position than the honest signature revealed. Its chain either collides with the honest chain (TCR) or passes through the revealed value (PRE); UD is needed so that a PRE challenge can be planted where the honest value sits.
+ *FORS secrets* (L6, L7): the forger reproduced the honest leaf at an unrevealed position without a collision, so it found a preimage of a leaf whose preimage the reduction must itself know. DSPR together with TCR bounds this.

The rest of the notes follows the figure bottom-up: first the retired proof (@sec-old), then WOTS (@sec-wots), trees (@sec-trees), FORS (@sec-fors), the assembled theorem (@sec-main), and the generic bounds that turn it into bits (@sec-generic). The dashed line in @fig-roadmap marks where the random oracle enters: nothing above it uses one.

// ==========================================================================
= The original reduction and its flaw <sec-old>

#result("Theorem", "T0", [SPHINCS#super[+] EU-CMA, the original reduction (retired)], src: [R3.1 Theorem 9.1, eq. (15)])[
  Assume $F, H, T$ are post-quantum DM-SPR, $F$ satisfies eq. 14 (@def-sib), $PRF$ and $PRFm$ are post-quantum PRFs, the bitmask generator $"PRF"_("BM")$ is a quantum random oracle, and $Hm$ is post-quantum ITSR. Then
  $ & InSec^("pq-eu-cma")("SPHINCS"^+; xi) \
    & quad <= 2 dot (InSec^("pq-prf")(PRF; xi) + InSec^("pq-prf")(PRFm; xi) + InSec^("pq-itsr")(Hm; xi) \
    & quad quad + InSec^("pq-dm-spr")(F; xi) + InSec^("pq-dm-spr")(H; xi) + InSec^("pq-dm-spr")(T; xi)). $
][
  - *Goal.* A tight bound with no factor in $2^h$ or $d$: the loss is only the leading 2. R3.1 keeps it "for reference" and states that it is flawed; the non-tight WOTS#super[+] proof of earlier work still applies but cannot justify the parameters.
  - *Robust only.* The proof removes the tweakable-hash abstraction: every call is $H_(K)(M xor "BM")$ with $"BM" = "PRF"_("BM")(pkseed, "ADRS")$, and the QROM lets the reduction program a bitmask so that the real hash input equals its SPR challenge.
  - *Flaw 1, statistical.* Eq. 14 fails for about $1\/e$ of the inputs of a random function (D13). Assuming it is assuming a non-random hash.
  - *Flaw 2, the WOTS step (KKF20).* Game 3 claims that a WOTS forgery always yields a second preimage by pigeonhole. It does not when the forged chain *passes through* the honest revealed value: then the forger has inverted $F$ at a chain value, which needs preimage resistance. The argument that "the preimage is hidden among two siblings" requires the hidden value to be uniform given the adversary's view, but an intermediate chain value is an *output* of $F$. Repairing this needs undetectability (D7), which the theorem does not assume.
  - Neither flaw is an attack. HK22 recovers almost the same bound with an extra factor $w$ (@thm-main).
][
  - *G0 → G1, G1 → G2*: replace $PRF$, then $PRFm$, by random functions.
  - *G2 → G3*: lose if the FORS part of the forgery differs from the honest FORS signature of $M^*$. Program bitmasks so that every hash input in the structure equals a DM-SPR challenge; a valid forgery that differs from the honest one collides somewhere on the way to the root (pigeonhole), giving a second preimage for $F$, $H$ or $T$.
  - *G3 → G4*: lose if the forgery contains an honest FORS secret that was never revealed. The flawed step: by eq. 14 that secret has a sibling, and the claim is that it keeps one bit of entropy, so $Succ^("G3") - Succ^("G4") <= 1/2 Succ^("G3")$, giving the leading factor 2.
  - *G4*: a valid forgery now uses only revealed secrets, which is the ITSR event.
]

// ==========================================================================
= One-time signatures: WOTS-TW <sec-wots>

WOTS-TW is the Winternitz scheme of SPHINCS#super[+] written with tweakable hashes. With chain tweaks $T_(i,j)$ (chain $i$, step $j$), the chaining function is
$ c^(j, 0)(x, i) = x, quad c^(j, k)(x, i) = Th(P, T_(i, j+k-1), c^(j, k-1)(x, i)). $
Secret elements are $"sk"_i = PRF(S, T_(i,0))$, public elements are $"pk"_i = c^(0, w-1)("sk"_i, i)$. A message $M$ is written in base $w$ as $len_1$ digits, the checksum $C = sum_i (w - 1 - M_i)$ adds $len_2$ digits, and $B = (b_1, ..., b_len) = M || C$. The signature is $sigma_i = c^(0, b_i)("sk"_i, i)$; verification checks $"pk"_i = c^(b_i, w-1-b_i)(sigma_i, i)$.

#result("Lemma", "L1", [The encoding is an antichain], src: [HK22 §3; BDGHMS23 §4 (abstract property)])[
  For $M != M'$ with encodings $B, B'$, there is an $i$ with $b'_i < b_i$.
][
  - This is the entire combinatorial content of the checksum. BDGHMS23 proves the WOTS theorem for *any* encoding with this property and then checks it for the concrete checksum. Equivalently: the image of the encoding is an antichain under the componentwise order.
  - The property is what turns "the forger revealed a different message" into "the forger had to walk *backwards* in some chain". All later extraction starts from such an $i$.
  - BDGHMS23 notes that the RFC 8391 (XMSS) checksum encoding matches the SPHINCS#super[+] one only for some parameter sets; the abstract property is what must be rechecked for a new encoding. WOTS+C (@sec-bonsai) satisfies it on distinct digit vectors by having a constant digit sum.
][
  If some message digit of $M'$ is smaller, done. Otherwise $M'_i >= M_i$ for all message digits with at least one strict, so $sum M' > sum M$ and $C' < C$. Both checksums use $len_2$ big-endian base-$w$ digits ($len_2$ is chosen so that $len_1(w-1)$ fits), so the first checksum digit where they differ is smaller in $C'$.
]

#result("Lemma", "L2", [Chain composition], src: [BDGHMS23 §2])[
  $c^(s+i, j)(c^(s, i)(x)) = c^(s, i+j)(x)$.
][
  Trivial by induction, but it is the equality that lets a proof compute a public key by *finishing chains from the signature* instead of from the secret key. BDGHMS23's first game hop is exactly this rewrite and costs nothing.
][]

#result("Theorem", "T1", [WOTS-TW is one-time EU-naCMA secure], src: [HK22 Theorem 1])[
  Let $Th : cal(P) times cal(T) times {0,1}^n -> {0,1}^n$ be SM-TCR, SM-PRE and SM-UD, and $PRF$ a PRF. With $tilde(t) = t + len w$,
  $ & InSec^("eu-nacma")("WOTS-TW"; t, 1) \
    & quad <= InSec^("prf")(PRF; tilde(t), len) + InSec^("sm-tcr")(Th; tilde(t), len w) + InSec^("sm-pre")(Th; tilde(t), len) + w dot InSec^("sm-ud")(Th; tilde(t), len). $
][
  - *Goal.* The fixed version of the step that broke R3.1. It is tight: the reduction never guesses where the forger will deviate, so it loses no guessing factor.
  - *Why non-adaptive is the key.* The reduction sees $M$ before it must publish $"pk"$. It can therefore place challenges *at the signature positions* $b_i$ and compute $"pk"$ forward from them. Under adaptive CMA, $"pk"$ would have to exist before $M$ and the reduction would have to guess where to plant challenges.
  - *Why UD.* A preimage challenge (D6) is $Th(P, T, x)$ for *uniform* $x$. The honest value at position $b_i$ is $Th(P, T_(i, b_i - 1), c^(0, b_i - 1)("sk"_i))$, whose input is an output of earlier chain steps. UD hybrids replace that input by a uniform one so the PRE challenge has the right distribution.
  - *Where $w$ comes from.* One SM-UD hop per chain step removed, at most $w$ of them (BDGHMS23 counts exactly: $w - 2$, see @tab-ec).
  - *Caveat.* The time $tilde(t)$ includes building the public key, $len dot w$ hash calls. Each challenge is planted at a distinct tweak, so the DIST predicate of every notion holds by address uniqueness.
][
  #figure(
    diagram(
      spacing: (14mm, 7mm),
      node-inset: 3pt, mark-scale: 65%, edge-stroke: 0.6pt, node-shape: rect,
      // honest chain (middle); y grows downwards
      node((1, 0), [$"pk"_i$], stroke: 0.6pt, name: <pk>),
      node((1, 1), [$z$], name: <z>),
      node((1, 2), [$sigma_i$ #h(0.2em) #text(size: 7pt)[(step $b_i$)]], stroke: 0.6pt, name: <sig>),
      node((1, 3), [$c^(0, b_i - 1)("sk"_i)$], name: <pre>),
      node((1, 4), [$dots.v$], name: <dots>),
      node((1, 5), [$"sk"_i$], name: <sk>),
      edge(<sk>, <dots>, "->"), edge(<dots>, <pre>, "->"),
      edge(<pre>, <sig>, "->", text(size: 6.5pt)[UD], label-side: right),
      edge(<sig>, <z>, "->"), edge(<z>, <pk>, "->"),
      // PRE case (left)
      node((0, 4), [$sigma'_i$ #h(0.2em) #text(size: 7pt)[(step $b'_i$)]], name: <p0>),
      node((0, 3), [$x'$], name: <p1>),
      edge(<p0>, <p1>, "->"),
      edge(<p1>, <sig>, "->", text(size: 6.5pt)[PRE], label-side: left),
      // TCR case (right)
      node((2, 4), [$sigma'_i$ #h(0.2em) #text(size: 7pt)[(step $b'_i$)]], name: <q0>),
      node((2, 2), [$!= sigma_i$], name: <q1>),
      node((2, 1), [$y' != z$], name: <q2>),
      edge(<q0>, <q1>, "->"), edge(<q1>, <q2>, "->"),
      edge(<q2>, <pk>, "->", text(size: 6.5pt)[TCR], label-side: right),
    ),
    caption: [Extraction in one chain with $b'_i < b_i$ (secret key at the bottom). Middle: the honest chain; the UD hops make the input of $sigma_i$ uniform. Left: the forged chain reaches $sigma_i$, and its previous value $x'$ is a preimage (PRE). Right: it misses $sigma_i$ and merges with the honest chain later; the first merge is a collision under one tweak (TCR, drawn here at the last step).],
  ) <fig-chain>

  - *G1 → G2* (PRF, $len$ queries): secrets become uniform. Inputs $T_(i,0)$ are distinct, so outputs are independent.
  - *G2 → G3* (UD, factor $w$): answer the query with $sigma_i = Th(P, T_(i, b_i - 1), u_i)$ for fresh uniform $u_i$ ($sigma_i = u_i$ if $b_i = 0$) and finish the chains to get $"pk"$. Hybrid $H_k$ applies $b_i - 1 - k$ steps to a uniform value; adjacent hybrids differ by one layer of $len$ UD challenges at tweaks $T_(i, k)$. The seed is requested from the UD challenger only after the challenges, matching the two-stage game.
  - *G3 → G4* (TCR, $len dot w$ targets): lose if some $i$ has $b'_i < b_i$ and $c^(b'_i, b_i - b'_i)(sigma'_i) != sigma_i$. The reduction obtains $sigma_i$ and every later chain value through the SM-TCR oracle, so each step from $b_i$ to $w - 1$ is a target. Both chains end at $"pk"_i$ but differ at $b_i$, so by pigeonhole the first step where they agree is a collision at a planted target.
  - *G4* (PRE, $len$ targets): by L1 some $i$ has $b'_i < b_i$, and G4 excludes the collision case, so the forged chain reaches $sigma_i$ exactly. The reduction planted $sigma_i$ as an SM-PRE challenge at tweak $T_(i, b_i - 1)$; the forged chain value one step earlier is the preimage.
] <thm-w1>

#result("Theorem", "T2", [Many WOTS-TW instances under one seed], src: [HK22 Theorem 2])[
  For $F = Th_1$ an SM-TCR, SM-PRE and SM-UD member of a collection, and $tilde(t) = t + d len w$,
  $ & InSec^(d"-eu-nacma")("WOTS-TW"; t, d) \
    & quad < InSec^("prf")(PRF; tilde(t), d len) + InSec^("sm-tcr")(F in Th; tilde(t), d len w) \
    & quad quad + InSec^("sm-pre")(F in Th; tilde(t), d len) + w dot InSec^("sm-ud")(F in Th; tilde(t), d len). $
][
  - *Goal.* SPHINCS#super[+] has fewer than $2^(h+1)$ WOTS instances (one per hypertree leaf at every layer: $sum_j 2^(h - j h') < 2^(h+1)$), all under one public seed. The bound has *no factor $d$*: only the target counts grow, and the generic bounds of @sec-generic do not depend on the target count when tweaks are distinct (O1).
  - *Why it fits SPHINCS#super[+].* A WOTS instance at layer $j$ signs the root of the tree below it (or a FORS public key at layer 0). The reduction computes that root itself, so it can issue the signing query before it needs the instance's public key, exactly as D2 requires.
  - *Caveats.* One signing query per address (one-time). Instance prefixes are distinct, and the adversary never queries the collection oracle on an instance's tweaks. Inside T6 the PRF term is already spent in G0 → G1 and is not counted twice.
][
  The hops of T1, run in parallel on $d$ disjoint sets of challenges, one set per prefix. The single difference: in T1 the reduction asks for the seed to finish chains, but here more signing queries may follow, so it finishes chains and builds public keys with the collection oracle $Th_lambda$ and receives the seed only after the last query.
]

#result("Theorem", "T3", [WOTS-TW\$ is M-EUF-GCMA secure (machine-checked)], src: [BDGHMS23 Security Theorem 1])[
  For WOTS-TW#super[\$] (uniform secret keys, no PRF) and any adversary $cal(A)$ there are $cal(B)_0, cal(B)_1, cal(B)_2$ with about the same running time such that
  $ & Adv^("M-EUF-GCMA")_("WOTS-TW"\$, "FC", d)(cal(A)) \
    & quad <= (w - 2) dot Adv^("SM-DT-UD-C")_(F, "FC", d dot "len")(cal(B)_0) \
    & quad quad + Adv^("SM-DT-TCR-C")_(F, "FC", d dot "len" dot w)(cal(B)_1) + Adv^("SM-DT-PRE-C")_(F, "FC", d dot "len")(cal(B)_2). $
][
  - *Goal.* An independent, mechanized check of the step that was flawed in R3.1. BDGHMS23 describe it as confirming that the core of HK22's proof is correct.
  - *Differences from T2* (see also @tab-ec): the PRF hop moves up to the tree level, the UD factor is $w - 2$ instead of $w$, the encoding is abstract (L1), the address rules are checked by an explicit validity predicate, and the result is classical only. No formal running-time analysis is given; the reductions are evidently about as fast as $cal(A)$.
][
  - *Game 0* ($=$ original, by L2): compute $"pk"$ by finishing the chains from the signature. Equality of games, no cost.
  - *Game 1* (UD, $w - 2$): sign with only the last chain step applied to a uniform value. The reduction picks a hybrid index uniformly in $[0, w - 3]$ and embeds the UD challenge there, hence $w - 2$.
  - *Bound on Game 1*: take $i$ with $"em"'[i] < "em"[i]$. If the forged chain at position $"em"[i]$ differs from $sigma_i$ it later merges with the honest chain (TCR); if it equals $sigma_i$ the value one step earlier is a preimage (PRE).
]

// ==========================================================================
= Merkle trees and the hypertree <sec-trees>

#result("Lemma", "L3", [Merkle path extraction], src: [HK22 §7.2 (G3.1); BDGHMS23 §5 (case $not E_F and not E_P$)])[
  Let two authentication paths with the *same leaf index* $i$ fold leaves $L != L'$ (or the same leaf with different siblings) to the same root, using $H$ at the tweak of each tree position. Then there is a height $j$ at which the two computed nodes are equal while their $(2n)$-bit child pairs differ. These child pairs are an $H$-collision at the tweak of node $(j, i >> j)$.
][
  - *Goal.* The tree layer costs exactly one SM-TCR term for $H$, whatever the number of trees and layers.
  - *Why the index must agree.* The tweak names the tree position, so a path for a different index uses different tweaks and does not collide with the honest path. In SPHINCS#super[+] the index is not the forger's choice: it is the position $I$ from $Hm$, split across layers.
  - *Planting.* The reduction obtains every honest internal node through the SM-TCR oracle, querying $(T_("node"), "left" || "right")$. This plants all internal nodes of all trees as targets: $q_4 < k dot 2^(h+a+2)$ in T6 counts the FORS trees as well (HK22 G3.1).
  - BDGHMS23 plants $2^(h') - 1$ targets for one tree of $2^(h')$ leaves.
][
  Deterministic. Walk from the leaves upwards. The two computed values differ at height 0 and agree at the root, so there is a first height $j$ where they agree. Just below it the inputs differ (the computed child differs, or the sibling differs), the tweak is the same, and the outputs agree.
]

#result("Lemma", "L4", [Hypertree extraction], src: [HK22 §7.2 (G3.1--G3.3, G3.4→G4); BDGHMS23 §5 (events $E_F$, $E_P$)])[
  Let a signature verify against $pkroot$ at position $I$, and let $V^*$ be the FORS public key the verifier computes. Either $V^*$ equals the honest FORS public key at $I$, or one of the following holds at some layer: an $H$-collision on a tree path (L3), a $Tlen$-collision between a forged and an honest WOTS public key, or a WOTS forgery: a valid WOTS signature on a node different from the one the honest instance signed, under the honest WOTS public key.
][
  - *Goal.* Reduce the whole hypertree to three tagged events, each with its own assumption. This is the case split BDGHMS23 makes for one tree ($E_F$: WOTS forgery; $E_P$: compression collision; otherwise tree collision) iterated over layers.
  - *Caveat.* The WOTS forgery case is a forgery *in the sense of D2*: the honest instance signed a signer-determined node before its public key was fixed. This is what makes T2 applicable inside T6, and why the reduction must build the entire virtual structure up front (all $2^h$ FORS instances and fewer than $2^(h+1)$ WOTS instances). The reduction's running time is therefore of order $k dot 2^(h+a)$ hash calls. The bound is tight in success probability; the reduction is not polynomial in $h$.
][
  Induct from the top layer down. At the top, the computed root equals $pkroot$. At layer $j$: if the computed leaf differs from the honest leaf at the same index, L3 gives an $H$-collision. Otherwise the leaves agree; if the computed WOTS public keys differ, they collide under $Tlen$ at the leaf tweak; if they agree, then either the signed node equals the honest node (descend to the next layer with it) or the forger produced a WOTS signature on a new node under the honest key. At the bottom, the signed node is $V^*$.
]

#result("Theorem", "T4", [Fixed-length XMSS-TW is EUF-RMA secure (machine-checked)], src: [BDGHMS23 Security Theorem 2])[
  For a tree of height $h'$ and a collection containing $F$, PKCO (public-key compression) and TRC (tree hash):
  $ Adv^("EUF-RMA")_("FL-XMSS-TW")(cal(A)) <= Adv^("PRF")_("SKWG")(cal(B)_0) + Adv^("M-EUF-GCMA")_("WOTS-TW"\$, "THFC", 2^(h'))(cal(B)_1) + Adv^("SM-DT-TCR-C")_("PKCO", "THFC", 2^(h'))(cal(B)_2) + Adv^("SM-DT-TCR-C")_("TRC", "THFC", 2^(h') - 1)(cal(B)_3). $
][
  - *Goal.* The one-tree analogue of the structure strand of @fig-roadmap, mechanized.
  - *Caveat.* EUF-RMA signs *uniform random* messages. Inside SPHINCS#super[+] trees sign roots and FORS public keys, which are neither random nor adversarial. So T4 is not plugged into T6 directly; HK22 performs the same case split inline (L4). What carries over unchanged is T3.
][
  PRF hop on the secret-key generator SKWG. Then split a valid forgery by the events of L4 restricted to one tree: $E_F$ (WOTS public key equals the honest one: forward to the M-EUF-GCMA challenger, which produced all $2^(h')$ instances on random messages), $not E_F and E_P$ (PKCO collision, all $2^(h')$ WOTS public keys planted as targets), otherwise TRC collision by L3 with all $2^(h') - 1$ internal nodes planted.
]

#result("Theorem", "T5", [Standalone XMSS-TW is EUF-CMA secure in the ROM (machine-checked)], src: [BDGHMS23 Security Theorem 3])[
  With MCO a random oracle, $q_M$ oracle queries, $q_S$ signing queries and message-key space $"MS"$:
  $ Adv^("EUF-CMA")_("XMSS-TW")(cal(A)) <= Adv^("PRF")_("MKG")(cal(B)_0) + Adv^("M-eTCR")_("MCO")(cal(B)_1) + Adv^("EUF-RMA")_("FL-XMSS-TW")(cal(B)_2) + ((q_M + q_S + 1) q_S) / abs("MS") + 2^(h') / 2^n. $
][
  - *Goal.* Close the gap HK22 left for XMSS: T2 gives only non-adaptive security, but standalone XMSS signs adversary-chosen messages. Random-oracle message compression turns them into random messages (RMA).
  - *Why SPHINCS#super[+] does not need this.* SPHINCS#super[+] never feeds the adversary's message into a WOTS instance. The message enters only $Hm$, whose output selects FORS positions; ITSR and FORS handle it, and every WOTS input is a signer-computed node.
  - The $2^(h') \/ 2^n$ term is the chance that the forger's compressed message equals one of the unused random messages of the RMA game.
][
  PRF hop on MKG. Split on $E_("COLL")$: the forgery's $("mk"', m')$ collides under MCO with a signing query (M-eTCR, a statistical event for a random oracle). Otherwise the reduction answers the $i$-th signing query by sampling $"mk"$ and *reprogramming* $"MCO"("mk", m) := m_i$, the $i$-th random message of its EUF-RMA game. The adversary notices only if it queried that point before, probability at most $(q_M + q_S + 1) q_S \/ abs("MS")$.
] <thm-ec3>

// ==========================================================================
= FORS <sec-fors>

#result("Lemma", "L5", [FORS extraction], src: [HK22 §7.2 (G3--G4)])[
  Let a forgery at instance $I$ with positions $J_1, ..., J_k$ (from $Hm(R^*, PK, M^*)$) produce the honest FORS public key at $I$. Then one of: (a) a $Tk$-collision on the $k$ roots; (b) an $H$-collision in some FORS tree (L3); (c) an $F$-collision at a FORS leaf; (d) for every $t$ the forged secret $x'_t$ equals the honest secret $"sk"_(I,t,J_t)$. In case (d), either every $(I, t, J_t)$ was revealed by a signing query (an ITSR event), or the forger reproduced an *unrevealed* honest secret.
][
  - *Goal.* Separate what FORS assumes of the hash (collisions) from what it assumes of the digest function (coverage, ITSR) and from secret hiding (L7).
  - *Caveat on order.* HK22 removes the ITSR event first (G2 → G3), then the collision events (G3.1 to G3.4, including WOTS via L4), leaving only case (d) with an unrevealed position for G4.
][
  L3 on each tree and a pigeonhole on the $k$ roots, as in L4. If no collision occurs, every forged leaf equals the honest leaf at its index, and without an $F$-collision every forged secret equals the honest one.
]

#result("Lemma", "L6", [Preimage resistance from SPR and DSPR], src: [HK22 Theorem 9 (App. D), following BH19])[
  For a keyed hash $H$ and any DM-PRE adversary $cal(A)$, let $cal(B)$ and $cal(C)$ run $cal(A)$ on images of the DSPR and SPR challenges. Then
  $ Succ^("dm-pre")_(H, p)(cal(A)) <= Adv^("dm-dspr")_(H, p)(cal(B)) + 3 dot Succ^("dm-spr")_(H, p)(cal(C)). $
  The same holds for SM-PRE of a tweakable hash, and gives the generic SM-PRE bound of @thm-gen-pre.
][
  - *Goal.* Preimage resistance of a *length-preserving* function cannot be argued by compression: about $1\/e$ of all targets have a unique preimage, and returning it is not a second preimage. DSPR says the adversary cannot tell which targets those are, so it cannot concentrate its success on them.
  - *Why this matters for SPHINCS#super[+].* SPR and DSPR challenges *give the reduction the preimage* ($M_i$ is chosen by the game and handed over). A reduction that must later open some preimages (FORS secrets) can still use them, unlike SM-PRE, where the reduction never learns $x_i$.
  - *Caveat.* The tight multi-target DSPR bound is a conjecture; unconditionally, plug-and-pray loses a factor $p$.
][
  Condition on $i$, the number of preimages of the target, and let $s_i$, $f_i$ be the probabilities that $cal(A)$ succeeds, resp. fails, with $i$ preimages. The target $M_j$ is uniform among its $i$ preimages and $cal(A)$ sees only the image, so a successful $cal(A)$ returns $M' != M_j$ with probability $(i-1)\/i$.
  - $cal(C)$ outputs $cal(A)$'s answer: $Succ(cal(C)) = sum_(i > 1) (i-1)/i s_i$.
  - $cal(B)$ outputs $b = [M' != M_j]$. It is right on $s_1$ (unique preimage, $b = 0$), on $(i-1)/i s_i$, and on every failure with $i > 1$. The trivial strategy scores $sum_(i>1) (s_i + f_i)$, so $Adv(cal(B)) = s_1 - sum_(i > 1) s_i \/ i$.
  - Adding: $Adv(cal(B)) + 3 Succ(cal(C)) = s_1 + sum_(i>1) (3i - 4)/i s_i >= s_1 + sum_(i>1) s_i = Succ(cal(A))$, since $(3i - 4)\/i >= 1$ exactly when $i >= 2$. This is where the 3 comes from.
] <lem-pre>

#result("Lemma", "L7", [Unrevealed FORS secrets stay hidden], src: [HK22 eq. (12); BHK+19 Claim 23])[
  In the last game of T6,
  $ Succ^("G4") <= 3 dot InSec^("sm-tcr")(F in Th; xi, q_8) + InSec^("sm-dspr")(F in Th; xi, q_8), quad q_8 <= k dot 2^(h+a). $
][
  - *Goal.* Replace the "one bit of entropy" step of T0 by standard notions.
  - *Why not SM-PRE.* The reduction must hand out the FORS secrets that signatures reveal, so it must know every secret. SM-PRE hides them from the reduction too. Planting each secret as an SM-TCR / SM-DSPR target (where the reduction picks the uniform input) keeps them openable.
  - *Caveat.* HK22 refers to the 2019 SPHINCS#super[+] paper (BHK+19, Claim 23) for the full argument, which was read from the copy at sphincs.org together with the EasyCrypt proof `OpenPRE_From_TCR_DSPR_THF.eca`; L7 is proven in Lean (`Roadmap.L7.openPreAdvantage_le`). The factor 3 and the DSPR term are those of L6.
][
  Plant every FORS secret $x$ (uniform after G1) as a target $(T, x)$ of both games, where $T$ is its FORS-leaf tweak; build the leaves from the oracle answers. In G4 the forger returns, at an unrevealed position, some $x'$ with $F(T, x') = F(T, x)$. If $x' != x$, that is an SM-TCR solution. Otherwise the forger found the planted preimage itself; the accounting of L6, applied to the $q_8$ planted targets, bounds this by DSPR plus TCR.
] <lem-fs>

// ==========================================================================
= The tight theorem <sec-main>

#result("Theorem", "T6", [SPHINCS#super[+] is EU-CMA secure, tightly], src: [HK22 Theorem 3])[
  With $F, H, Tlen, Tk$ members of one collection $Th$,
  $ & InSec^("eu-cma")("SPHINCS"^+; xi, q_s) \
    & quad <= InSec^("prf")(PRF; xi, q_1) + InSec^("prf")(PRFm; xi, q_s) + InSec^("itsr")(Hm; xi, q_s) \
    & quad quad + w dot InSec^("sm-ud")(F in Th; xi, q_2) + InSec^("sm-tcr")(F in Th; xi, q_3 + q_7) + InSec^("sm-pre")(F in Th; xi, q_2) \
    & quad quad + InSec^("sm-tcr")(H in Th; xi, q_4) + InSec^("sm-tcr")(Tk in Th; xi, q_5) + InSec^("sm-tcr")(Tlen in Th; xi, q_6) \
    & quad quad + 3 dot InSec^("sm-tcr")(F in Th; xi, q_8) + InSec^("sm-dspr")(F in Th; xi, q_8), $
  with the target counts of @tab-counts.
][
  - *Goal.* EU-CMA in the standard model *for tweakable hashes*: no random oracle appears in the statement. Every term is either a PRF term, ITSR, or a multi-target THF notion whose generic bound does not grow with the target count. Compared to T0, the loss is a factor $w$ on the UD term instead of a factor 2 overall, and three more notions (UD, PRE, DSPR) appear.
  - *Where the ROM hides.* For the *simple* instantiation (Construction 2, used by SPHINCS#super[+]-simple, SLH-DSA and Bonsai), the THF notions are justified only by modeling the hash as a (quantum) random oracle (@thm-gen-thf). For the robust one, only the bitmask generator is a random oracle.
  - *The signing budget lives in one term.* $q_s$ appears only in the two terms about messages; ITSR is the term that grows with the number of signatures (@thm-gen-itsr), and it sets the budget.
  - *Determinism.* After G2, $PRFm$ is a random function: a repeated message gets a repeated $R$. The ITSR oracle samples a fresh key for each query; a reduction caches answers, and repeated digests add no coverage.
  - *Running time.* Every reduction builds the whole virtual structure (L4), of order $k dot 2^(h+a)$ calls, which is part of $xi$ for the derived adversaries.
][
  #figure(
    diagram(
      spacing: (7.5mm, 7mm),
      node-stroke: 0.5pt, node-corner-radius: 2pt, node-inset: 4pt, node-shape: rect, mark-scale: 65%,
      node((0, 0), [G0], name: <g0>),
      node((1, 0), [G1], name: <g1>),
      node((2, 0), [G2], name: <g2>),
      node((3, 0), [G3], name: <g3>),
      node((4, 0), [G3.1], name: <g31>),
      node((5, 0), [G3.2], name: <g32>),
      node((6, 0), [G3.3], name: <g33>),
      node((7, 0), [G3.4], name: <g34>),
      node((8, 0), [G4], name: <g4>),
      node((9, 0), [$0$], stroke: none, name: <end>),
      edge(<g0>, <g1>, "->", text(size: 6pt)[PRF], label-side: left),
      edge(<g1>, <g2>, "->", text(size: 6pt)[$"PRF"_"msg"$], label-side: right),
      edge(<g2>, <g3>, "->", text(size: 6pt)[ITSR], label-side: left),
      edge(<g3>, <g31>, "->", text(size: 6pt)[$H$], label-side: right),
      edge(<g31>, <g32>, "->", text(size: 6pt)[$Tk$], label-side: left),
      edge(<g32>, <g33>, "->", text(size: 6pt)[$Tlen$], label-side: right),
      edge(<g33>, <g34>, "->", text(size: 6pt)[$F$], label-side: left),
      edge(<g34>, <g4>, "->", text(size: 6pt)[T2], label-side: right),
      edge(<g4>, <end>, "->", text(size: 6pt)[L7], label-side: left),
    ),
    caption: [Game hops of T6. Each arrow carries the assumption or result that bounds it (TCR for $H$, $Tk$, $Tlen$, $F$ in the middle).],
  ) <fig-hops>

  #table(
    columns: (auto, 1fr, auto),
    stroke: 0.4pt + luma(190), inset: 4pt,
    table.header([*Hop*], [*Change: the game is lost if ...*], [*Bound by*]),
    [G0 → G1], [WOTS and FORS secrets are uniform instead of $PRF(skseed, "ADRS")$], [PRF, $q_1$],
    [G1 → G2], [$PRFm(skprf, dot)$ is a random function], [PRF, $q_s$],
    [G2 → G3], [the forgery's FORS part uses only secrets already revealed at its instance], [ITSR (D10)],
    [G3 → G3.1], [the forgery contains a second preimage of $H$ in some tree (XMSS or FORS)], [L3, $q_4$],
    [G3.1 → G3.2], [... of $Tk$ in a FORS public key], [L5 (a), $q_5$],
    [G3.2 → G3.3], [... of $Tlen$ in a WOTS public key], [L4, $q_6$],
    [G3.3 → G3.4], [... of $F$ outside WOTS (FORS leaves)], [L5 (c), $q_7$],
    [G3.4 → G4], [the forgery contains a WOTS forgery for one of fewer than $2^(h+1)$ instances], [T2 without its PRF term],
    [G4], [(what remains) the forger reproduced an unrevealed FORS secret], [L7, $q_8$],
  )
] <thm-main>

#figure(
  table(
    columns: (auto, auto, 1fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Count*], [*Bound*], [*What is counted*]),
    [$q_1$], [$< 2^(h+1)(k dot 2^a + len)$], [PRF calls: $k dot 2^(h+a)$ FORS secrets plus $len$ secrets per WOTS instance],
    [$q_2$], [$< 2^(h+1) len$], [WOTS chains: one UD / PRE target per chain per instance],
    [$q_3$], [$< 2^(h+1) len w$], [WOTS chain steps as TCR targets],
    [$q_4$], [$< k dot 2^(h+a+2)$], [internal nodes of all XMSS and FORS trees],
    [$q_5$], [$<= 2^h$], [FORS public keys (one per instance)],
    [$q_6$], [$< 2^(h+1)$], [WOTS public keys (one per instance)],
    [$q_7$], [$< k dot 2^(h+a+1)$], [FORS leaves. HK22's eq. (10) uses the sharper $k dot 2^(h+a)$],
    [$q_8$], [$<= k dot 2^(h+a)$], [FORS secrets planted for L7],
  ),
  caption: [Target counts of T6. The number of WOTS instances is $sum_(j=0)^(d-1) 2^(h - j h') < 2^(h+1)$.],
) <tab-counts>

// ==========================================================================
= Generic security of the assumptions <sec-generic>

T6 turns a forger into an attack on one of the notions. To get bits of security, each notion is bounded for an *idealized* hash (random function, classical or quantum queries). These bounds are where "number of targets does not matter" becomes true.

#figure(
  diagram(
    spacing: (10mm, 10mm),
    node-stroke: 0.5pt, node-corner-radius: 3pt, node-inset: 5pt, node-shape: rect, mark-scale: 70%,
    node((1.3, 0), align(center)[Avg-Search$""_lambda$ \ $<= 8 lambda (q+1)^2$ \ (HRS16)], fill: col-gen, name: <avg>),
    node((0, 0), align(center)[Dist($S_0$, $S_1$) \ $<= 6q \/ 2^(n\/2)$ \ (KLM06)], fill: col-gen, name: <dist>),
    node((2.6, 0), align(center)[reprogramming \ $delta = 4q^2 \/ abs(cal(P))$ \ (HK22 L4)], fill: col-gen, name: <rep>),
    node((4.6, 0), align(center)[key search], fill: col-gen, name: <ks>),
    node((5.8, 0), align(center)[covering \ (DarkSide)], fill: col-gen, name: <cov>),
    node((1.9, 1.3), align(center)[*B1* SM-TCR \ (and S-TCR(+C))], fill: col-asm, name: <g1>),
    node((0, 1.3), align(center)[*B4* SM-UD], fill: col-asm, name: <g4>),
    node((3.3, 1.3), align(center)[*B5* SM-PRE \ via L6], fill: col-asm, name: <g5>),
    node((4.6, 1.3), align(center)[*B2* PRF], fill: col-asm, name: <g2>),
    node((5.8, 1.3), align(center)[*B3* ITSR], fill: col-asm, name: <g3>),
    node((3.3, 2.4), align(center)[SM-DSPR \ (conjectured, BH19)], fill: col-old, name: <dspr>),
    edge(<avg>, <g1>, "-|>"), edge(<rep>, <g1>, "-|>"),
    edge(<dist>, <g4>, "-|>"),
    edge(<g1>, <g5>, "-|>", [$times 3$], label-size: 7pt),
    edge(<dspr>, <g5>, "-|>"),
    edge(<ks>, <g2>, "-|>"),
    edge(<cov>, <g3>, "-|>"),
  ),
  caption: [How each notion is bounded for an ideal hash. Green: query-complexity facts about boolean functions or combinatorics.],
) <fig-generic>

#result("Generic bound", "B1", [SM-TCR (and DM-SPR) of a random tweakable hash], src: [R3.1 §9.3.1; HK22 Lemma 5, App. E])[
  Classically, any $q$-query adversary succeeds with probability $(q+1)\/2^n$, *for any number of targets*. Quantumly, with $q$ quantum queries,
  $ Succ^("sm-tcr")_(Th, p)(cal(A)) <= (32 (q + 1/2)^2) / 2^n + (16 q^2) / abs(cal(P)). $
][
  - The independence from $p$ is O1 made formal. It requires DIST.
  - The second term is the price of letting $cal(A)_1$ query the hash (quantumly) *before* it learns $P$: it could have queried at the right $P$ by luck. So $abs(cal(P))$, the public-seed space, must be about as large as $2^n$.
  - HK22's version removes a restriction of the earlier SPHINCS#super[+] analysis, which did not give $cal(A)_1$ quantum access.
][
  *Hop (Lemma 4):* answer challenge queries with an independent random $g$ and reprogram $Th(P, dot, dot) := g$ only after the first stage. Telling this apart means having queried $Th$ at the secret $P$: distinguishing the point function $f_P$ from $0$ costs $4 q^2 \/ abs(cal(P))$ with $2q$ queries. *Embedding:* in the reprogrammed game, define $g(T_i, dot)$ to hit the target digest $"MD"_i$ exactly on the marked inputs of a function $f$ drawn with mark probability $lambda = 2^(-n)$, and to avoid it elsewhere. A collision with target $i$ is then a marked input, and Avg-Search gives $8 dot 2^(-n)(2q + 1)^2$.
]

#result("Generic bound", "B2", [PRF], src: [R3.1 §9.3.2; HK22 Table 1, App. F.2])[
  Exhaustive key search: classically $(q + 1)\/2^n$ for an $n$-bit key. R3.1 states $Theta((q+1)^2 \/ 2^n)$ quantumly (Grover on the key); HK22's table lists the distinguishing bound $Theta(q\/2^(n\/2))$ of XY19.
][
  The two quantum forms describe different quantities (key recovery vs. distinguishing advantage) and agree on where they reach 1, at $q approx 2^(n\/2)$. Bit-security computations only use that crossing point.
][]

#result("Generic bound", "B3", [ITSR of a random function], src: [R3.1 §9.3.3; HK22 Table 1])[
  For $q$ signatures and $q_("hash")$ hash queries, classically
  $ Succ^("itsr") <= (q_("hash") + 1) dot sum_(gamma = 0)^q underbrace((1 - (1 - 2^(-a))^gamma)^k, "DarkSide"_gamma^k) binom(q, gamma) (1 - 1/2^h)^(q - gamma) 1/2^(h gamma), $
  and quantumly $O((q_("hash") + 1)^2 dot sum_gamma (...))$ by Grover. With $a = 14$, $k = 22$, $h = 64$, $q = 2^64$ the sum is about $2^(-256.01)$, mostly from $gamma$ between 7 and 13.
][
  - This is the only term that depends on the number of signatures. Setting it below $2^(-"target")$ per hash query defines the signing budget.
  - The sum is the probability that one fresh random digest is covered by $q$ earlier ones. Each adversary hash query is one independent try; nothing better is possible for a random function, so this is an unstructured search.
  - The ITSR assumption for a *real* $Hm$ is a conjecture: R3.1 argues that a faster-than-generic attack would mean finding inputs with prescribed output-bit patterns, a major cryptanalytic advance.
  - $(1 - 2^(-a))^gamma approx 1 - gamma 2^(-a)$ is the usual approximation.
][
  Fix the fresh digest's instance $I_0$. The number $gamma$ of earlier signatures that landed on $I_0$ is binomial with parameter $2^(-h)$. Given $gamma$, tree $i$'s fresh index is covered unless all $gamma$ indices in tree $i$ miss it: $"DarkSide"_gamma = 1 - (1 - 2^(-a))^gamma$. Trees are independent, so all $k$ are covered with probability $"DarkSide"_gamma^k$. Sum over $gamma$, then union-bound over the $q_("hash") + 1$ candidate digests.
] <thm-gen-itsr>

#result("Generic bound", "B4", [SM-UD of a random tweakable hash], src: [HK22 Lemmas 1--3, §8.3])[
  For any $q$-query quantum adversary, $Adv^("sm-ud")_(Th, p)(cal(A)) <= 12 q \/ 2^(n\/2)$, independent of $p$. Classically $O(q\/2^n)$ (DSS05).
][
  - A matching attack: the image of a random function covers about $1 - 1\/e$ of the range, so a preimage search on the challenge distinguishes "image of something" from "uniform" with constant bias once it succeeds. Grover makes that cost about $2^(n\/2)$.
  - This bound enters T6 multiplied by $w$. It is the only multiplicative loss in the tight proof.
][
  Distinguishing a weight-0 from a weight-1 boolean function on $n$ bits takes $6q\/2^(n\/2)$ (KLM06). A random shift per tweak lifts this to $abs(cal(T))$ independent functions without loss (Lemma 2). Build a random $Th$ that, on the one marked input of tweak $T$, returns a value $e_y(T)$, and answer the challenge for $T_i$ with $e_y(T_i)$. If the boolean function has weight 1, $e_y(T_i)$ is the image of a uniform (marked) input: the real UD world. If weight 0, it is independent of $Th$: the random world. Simulating needs $2q$ queries, hence $12 q$.
] <thm-gen-ud>

#result("Generic bound", "B5", [SM-PRE and SM-DSPR], src: [HK22 §8.1, App. D; BH19])[
  $Succ^("sm-pre") = Theta((q+1)^2\/2^n)$, derived from L6 and B1, *if* multi-target DSPR has the same $Theta((q+1)^2\/2^n)$ bound as single-target DSPR. Single-target DSPR is proven at that bound (BH19); the multi-target case is conjectured (BHK+19), and unconditionally loses a factor $p$.
][
  - The older direct PRE bound (HRS16) applies only to functions compressing by at least a factor 2, not to $F : {0,1}^n -> {0,1}^n$.
  - Support for the conjecture: the best known multi-target DSPR attack is still a second-preimage search, whose cost does not depend on the number of targets.
][] <thm-gen-pre>

#result("Generic bound", "B6", [From the underlying hash to the THF notions], src: [HK22 §9 Theorems 5--8; R3.1 §8.1.6])[
  *Robust* (Construction 1): $Th(P, T, M) = H_1(P || T, M xor H_2(P || T))$. With $H_2$ a quantum random oracle not available to $cal(A)_1$, and tweak advice:
  $ & Succ^("sm-tcr")(Th) <= InSec^("dm-spr")(H_1), quad Adv^("sm-dspr")(Th) <= InSec^("dm-dspr")(H_1), \
    & Succ^("sm-pre")(Th) <= InSec^("dm-pre")(H_1), quad InSec^("sm-ud")(Th) <= InSec^("dm-ud")(H_1). $
  *Simple* (Construction 2): $Th(P, T, M) = H(P || T || M)$. Only the (Q)ROM applies: model $H$ as random and use B1--B5.
][
  - For robust, the ROM is confined to bitmask generation (R3.1: storing all bitmasks in the public key would give a standard-model proof). For simple, the whole argument is in the ROM.
  - HK22 conjectures that every bound holds unchanged for collections: for a random THF every tweak is an independent function, and so far every reduction simulates the other members independently.
  - The bounds do *not* cover the iterated structure of a real hash below the ROM level (internal-state collisions in Merkle--Damgård or sponge). This is why SPHINCS#super[+]-SHA2 uses SHA-512 for some calls at higher levels, and why Bonsai restricts BLAKE2s-256 to single-block inputs after the seed block.
][
  For the four robust statements: the reduction picks $P$, sets each DM-\* key to $P || T_i$, and translates between $M$ and $M xor H_2(P || T_i)$. That map is a bijection on uniform inputs, so the distributions of challenges agree exactly.
] <thm-gen-thf>

#result("Theorem", "T7", [Security level of a parameter set], src: [R3.1 §9.3.4 eq. (17)--(18)])[
  Substituting generic bounds into T0, R3.1 obtains for classical adversaries
  $ InSec^("eu-cma")("SPHINCS"^+; q_("hash")) <= 10 (q_("hash") + 1)/2^n + 2 (q_("hash") + 1) sum_gamma (1 - (1 - 2^(-a))^gamma)^k binom(q, gamma) (1 - 1/2^h)^(q - gamma) 1/2^(h gamma), $
  and the analogous quantum expression with $(q_("hash") + 1)^2$. The bit security is the $log_2 q_("hash")$ at which the bound reaches 1.
][
  - *Where the random oracle enters.* T6 and every result below it in @fig-roadmap are standard-model statements: they bound a forger by the advantages against the orange notions, whatever the hash is. The (Q)ROM is used only to bound those notions for an ideal hash (B1--B6), so T7 is the first place it appears on the SPHINCS#super[+] path. The flawed T0 is different: its reduction itself programs bitmasks in the QROM. BDGHMS23's T5 uses the ROM for standalone XMSS, which SPHINCS#super[+] does not need.
  - *What T7 needs.* One concrete bound per term of T6, evaluated at the parameters $n, h, d, a, k, w$ and the budget $q_s$:
    - the PRF terms (B2);
    - ITSR (B3), the only term that depends on $q_s$;
    - SM-UD (B4), multiplied by $w$;
    - SM-TCR for $F$, $H$, $Tk$ and $Tlen$ (B1);
    - SM-PRE and SM-DSPR (B5).

    B6 states the modelling step that lets B1--B5 apply to a concrete hash. Quantumly, B3 and the multi-target part of B5 are conjectures, so T7 is a proven bound only in the classical ROM.
  - Substituting into T6 instead, and counting each THF term at its classical generic value $(q+1)\/2^n$, gives about $(w + 11)(q_("hash") + 1)\/2^n$ plus the ITSR sum. The $w + 11$ comes from 2 PRF terms, $w$ UD, TCR and PRE of $F$, TCR of $H$, $Tk$, $Tlen$, $3 times$ TCR and DSPR of $F$. That is a loss of $log_2(w + 11)$ bits against $n$, about 4.8 for $w = 16$. (This count is not in the sources, and the classical constant of the UD term is only known up to $O(dot)$.)
  - Published bit-security claims usually ignore such constants. A mechanized bound should compute them (Bonsai's plan item NUM3).
][]

// ==========================================================================
= What the EasyCrypt formalization covers <sec-ec>

#figure(
  table(
    columns: (auto, 1fr, 1fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Aspect*], [*HK22 (paper)*], [*BDGHMS23 (EasyCrypt)*]),
    [WOTS notion], [$d$-EU-naCMA], [M-EUF-GCMA, the same game],
    [Secret keys], [PRF inside WOTS-TW (PRF term in T1, T2)], [WOTS-TW\$ with uniform keys; PRF hop at tree level (SKWG)],
    [UD factor], [$w$ (loose: $b_("max") <= w$)], [$w - 2$ (exact number of hybrids, uniform index in $[0, w-3]$)],
    [Encoding], [the concrete checksum], [any encoding with the L1 property; checksum proved separately],
    [Tree layer], [inline in the SPHINCS#super[+] game sequence (G3.1--G3.3)], [standalone T4, EUF-RMA for one tree],
    [What trees sign], [signer-computed nodes], [uniform random messages],
    [Arbitrary messages], [FORS and ITSR (no ROM in the statement)], [hash-then-sign, MCO a random oracle (T5)],
    [Adversaries], [quantum, with classical queries to secret oracles], [classical only],
    [Address rules], [DIST and tweak-disjointness, in prose], [explicit predicates $"VQS"_t$, $"VAD"_d$ checked by the game],
    [Running time], [stated ($tilde(t) = t + d len w$)], [not formally analyzed],
    [Not covered], [--], [FORS, ITSR, hypertree composition (L4 over layers), T6, THF constructions (B6), generic bounds],
  ),
  caption: [Cross-comparison of the paper proof and the mechanized proof.],
) <tab-ec>

Two lessons carry over to any new mechanization. First, the only flawed step historically (WOTS) is now verified twice, by hand and in EasyCrypt; the parts no tool has checked are FORS, ITSR and the composition over layers. Second, the formalization made the address discipline an explicit predicate of the game rather than a side remark. That is where scheme-specific encodings (like Bonsai's) can silently break the notions' preconditions.

// ==========================================================================
= Where Bonsai bends the roadmap <sec-bonsai>

The figure of @sec-roadmap applies to Bonsai node by node, with the changes below. Each row names the node it affects and the obligation it creates.

#defn("D14", [S-TCR(Prop)], src: [SPX+C Def. C.1])[
  As SM-TCR, but on query $(T_i, M_i)$ the oracle returns $(Th(P, T_i, M_i || j_i), j_i)$ for some counter $j_i$ with $"Prop"(Th(P, T_i, M_i || j_i)) = 1$. The adversary wins with $(i, M, j)$, $M != M_i$, $Th(P, T_i, M || j) = Th(P, T_i, M_i || j_i)$, under DIST.
][
  Needed because the signer queries one tweak with many counters while searching, which SM-TCR forbids. Generic bound as B1: $32(q + 1/2)^2\/2^n + 16 q^2\/abs(cal(P))$ (SPX+C Lemma E.4).
]

#result("Theorem", "T8", [SPHINCS#super[+]C: WOTS+C adds one term], src: [SPX+C Theorems C.2, D.1, 5.2])[
  $ InSec^(d"-eu-nacma")("WOTS+C"; t, d) < InSec^("s-tcr(+C)")(Th in Th_lambda; t', d) + InSec^(d"-eu-nacma")("WOTS-TW"; t', d), $
  and T6 holds for SPHINCS#super[+]C with the extra term $InSec^("s-tcr(+C)")(Th_(+C) in Th_lambda; xi, q_6)$.
][
  - The counter-ground digest of a node selects digits with a fixed sum and fixed zero digits. Distinct digit vectors with equal sums are incomparable, so L1 holds without checksum chains.
  - Two cases for a forgery: the forged node and counter give the *same* digit vector as the honest one (an S-TCR(+C) collision), or a different one, which is a WOTS-TW forgery by L1.
  - SPX+C assumes the counter search never fails; Bonsai must bound exhaustion separately.
][
  GAME 1 loses on a digest collision with the honest signature: the reduction obtains the honest digest from the $O^("+C")$ oracle and builds the rest with $Th_lambda$, receiving the seed last. In GAME 1, a forgery with a different digit vector is passed to the $d$-instance WOTS-TW challenger after stripping the counter.
]

#figure(
  table(
    columns: (1fr, auto, 1.5fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Bonsai change*], [*Node*], [*Obligation*]),
    [WOTS+C, $w = 8$, 53 chains, sum 232, leading bit zero], [T1, T2 → T8], [L1 for the fixed-sum slice; acceptance probability; S-TCR(+C) term with Prop = (leading bit zero, sum 232)],
    [Smallest qualifying counter], [D2, D14], [Each one-time key signs one node with one digit set. This is the one-query-per-address condition of D2, which no verifier can check],
    [Digit hash $G$ shares type 0 and words (leaf, 0, 0) with chain step 0 of $F$], [D4 (collection oracle)], [D4 forbids one tweak in both the challenge and the collection oracle. Model the tweak of $G$ to include its role ($G$ has a BLAKE2s personalization and an input layout of its own), or argue directly in the ROM that $G$ and $F$ are independent oracles],
    [Simple instantiation, BLAKE2, truncated to $n = 160$], [B6], [All THF notions only in the ROM; generic bounds at $n = 160$, $abs(cal(P)) = 2^160$. The single-block rule for BLAKE2s-256 is an argument below the ROM. The digit hash spans two BLAKE2s blocks and is not covered by that rule],
    [Key derivation from $K$, mode and $"BLAKE2b"(P)$], [before G0], [One extra PRF hop],
    [Two-stage digest $D(I(dot))$, 212 bits], [ITSR (B3)], [ITSR for a composed function: ideal bound plus an $I$-collision term],
    [Regular keys grind $R$ until $J$ is live], [G1 → G2, ITSR], [The ITSR oracle's key is no longer uniform: it is the first live candidate. Rejection sampling keeps $J$ uniform on live positions; a forgery at a non-live position has no revealed secrets],
    [Derived right siblings from $skprf$ (regular keys)], [L3, L4], [New PRF hop; a forged path through a pruned subtree must produce the derived sibling value under $H$ at its own address (a preimage-type event with uniform target). No SPHINCS#super[+] counterpart],
    [Heights 16, 8, 8 ($h = 32$, $d = 3$)], [@tab-counts], [Target counts only; fewer than $2^33$ WOTS instances],
    [Budget $2^21$ (regular), $2^28$ (custody)], [B3], [$q_s$ in the ITSR sum (with the live-position restriction for regular keys)],
    [One public seed per key], [O1], [HK22 is single-key. A shared seed puts two keys' targets under the same functions, re-creating multi-target loss],
  ),
  caption: [Bonsai's changes mapped to the nodes of the roadmap.],
) <tab-bonsai>

// ==========================================================================
= Glossary <sec-glossary>

The security notions of the SPHINCS#super[+] literature are named by stacking prefixes and suffixes onto a few base properties. HK22's full name for the collision notion of D5 is PQ-SM-DT-TCR. BDGHMS23 writes SM-DT-TCR-C for the same notion inside a collection. This section first decodes the name parts. It then explains each base property and why the proofs need it, and finally the games and objects the proofs are built from. It assumes collision resistance, one-wayness, PRFs, distinguishing games in the style of IND-CPA, and EU-CMA.

#let gl(term, body) = block(above: 0.9em, below: 0.9em, breakable: true)[*#term.* #h(0.2em) #body]

== Reading the names

#figure(
  table(
    columns: (auto, auto, 1fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Part*], [*Stands for*], [*Meaning*]),
    [PQ-], [post-quantum], [The adversary is a quantum algorithm with quantum access to public functions. Oracles that hold secrets (challenge and signing oracles) stay classical. These notes drop the prefix. Each bound in @sec-generic says whether it is classical or quantum.],
    [SM-], [single-function, multi-target], [One function instance, fixed by one public parameter $P$, carries all $p$ targets, which only their tweaks tell apart. This is the realistic setting: a key pair has one $pkseed$, so every hash call of the key uses the same function.],
    [MM-], [multi-function, multi-target], [Each target comes with its own function key, sampled by the game (R3.1's pq-mm-spr). This is easier to analyse, but a concrete hash has no independent key per target.],
    [DM-], [distinct-function, multi-target], [As MM-, but the adversary picks the keys, which must be pairwise distinct (D11). These notions describe the keyed hash underneath a robust tweakable hash.],
    [M-], [multi-target], [BDGHMS23's prefix for its keyed notion M-eTCR (D12), where each target gets a fresh key.],
    [DT], [distinct tweaks], [All challenge tweaks are pairwise distinct (the $DIST$ predicate of D4). Without it, an SM- notion falls back to a plain multi-target notion with a $p$-fold loss (O1). Every SM- notion in these notes has it, so DT is left out of their names.],
    [-C], [as a member of a collection], [The adversary also gets a collection oracle. It evaluates the other functions of the collection under the same $P$, on tweaks that no challenge uses (D4).],
    [$d$-], [$d$ instances], [A multi-instance game: $d$ one-time key pairs under one public seed (D2).],
    [S-], [special], [In S-TCR(Prop), the challenge oracle tries counters until the output satisfies a predicate Prop (D14).],
    [e], [extended], [In eTCR, a collision may change the key as well as the message (D12).],
    [D], [decisional], [In DSPR, the adversary answers a yes/no question about a target instead of computing a value (D8).],
    [-open], [target opening], [In T-openPRE, the preimages of some targets are known to the game, because the scheme reveals them.],
  ),
  caption: [The parts of a notion's name. Example: PQ-SM-DT-TCR-C is target-collision resistance against quantum adversaries, for one function with many targets at distinct tweaks, as a member of a collection.],
) <tab-names>

== Base properties

#gl[Target-collision resistance (TCR)][
  The adversary first commits to an input $M$, the target. Only then is the function fixed: the key, or here the public parameter $P$. The adversary must then find $M' != M$ with the same output.

  In collision resistance, the adversary picks both inputs after seeing the function. Committing first removes the birthday attack. A generic attacker must hit one fixed output, which costs about $2^n$ queries rather than $2^(n\/2)$. This is why SPHINCS#super[+] reaches $n$-bit security with $n$-bit hashes, where a design based on collision resistance would need $2n$ bits.

  In the proofs, the targets are honest nodes: the signer chooses their inputs, not the forger. A forgery that differs from the honest structure but reaches the same root must, somewhere on the way, map a different input to an honest node. That is a target collision.

  SM-TCR (D5) has many targets $(T_i, M_i)$ under one $P$, and a collision with any one of them wins. With distinct tweaks, each attacker query can hit only the target at its own tweak, so many targets cost nothing extra (O1).
]

#gl[Second-preimage resistance (SPR)][
  This is TCR with the target chosen uniformly at random by the game instead of by the adversary. A random target is a special case of a committed one, so TCR implies SPR.

  - R3.1's retired proof (@sec-old) assumes DM-SPR.
  - The step from SPR and DSPR to PRE (@lem-pre) uses SPR because a random target is what a preimage challenge looks like from the inside.
]

#gl[Extended TCR (eTCR) and M-eTCR][
  This is TCR where the colliding pair may also use a different key: $(k', M') != (k, M)$ with equal outputs. M-eTCR has many targets, each with its own fresh key. Only standalone XMSS needs it, to compress messages (@sec-ec). SPHINCS#super[+] does not.
]

#gl[Preimage resistance (PRE)][
  This is one-wayness, with two details that matter here:

  - The target is $Th(P, T, x)$ for a hidden uniform input $x$, not a uniform element of the range.
  - Any preimage wins, including $x$ itself.

  For a random function, the image of a uniform input has on average two preimages: $x$ and, in expectation, one other. A generic attacker therefore succeeds with probability about $2q\/2^n$, not $q\/2^n$.

  SM-PRE (D6) has many such targets under one $P$. In WOTS it protects the chain values a signature reveals: lowering a digit means computing a chain value one step below a revealed one.
]

#gl[Undetectability (UD)][
  The output of $Th(P, T, dot)$ on a hidden uniform input cannot be told apart from a uniform $n$-bit string. SM-UD (D7) asks this for many tweaks at once. It is a distinguishing notion, like IND-CPA.

  One way to see it: for each tweak, $x |-> Th(P, T, x)$ must be a pseudorandom generator from $n$ bits to $n$ bits. Without stretch, such a generator can fail in only one way: its image is a strict subset of the range, about $1 - 1\/e approx 63%$ of it for a random function. With few queries, nobody can detect that subset. Hence the name.

  The proofs need UD because a value inside a WOTS chain is an output of $F$, not a uniform string. A reduction for SM-PRE receives challenges that are images of uniform inputs, and it must plant one at a chain position. UD lets it replace the honest chain values below that position by uniform strings one step at a time. Each step is one hybrid, which is where the factor $w$ (or $w - 2$ in BDGHMS23) on the UD term comes from (@thm-w1).

  R3.1's proof had no such step, which is one of the flaws that HK22 repaired.
]

#gl[Decisional second-preimage resistance (DSPR)][
  Given a target input $x$, decide whether $x$ has a second preimage: another input with the same output (D8). For a random length-preserving function, about $1 - 1\/e$ of all inputs have one. So the trivial strategy, always answering yes, is right with probability about $0.63$. Advantage is measured above that baseline.

  DSPR matters because of an observation of BH19: SPR and DSPR together imply PRE. Consider an inverter that, given $F(x)$, returns some preimage $x'$:

  - If $x$ has a sibling, the inverter cannot know which of the preimages the game holds, so $x' != x$ about half the time. That is a second preimage, an SPR break.
  - If instead $x' = x$ suspiciously often, then the inverter's behaviour reveals whether $x$ has siblings. That is a DSPR break.

  Accounting for both cases gives the factor 3 in @lem-pre.

  DSPR replaces R3.1's false assumption that every image has two preimages (@def-sib). The old assumption demanded that every input have a sibling. DSPR only demands that nobody can tell which inputs lack one.
]

#gl[T-openPRE][
  This is a multi-target preimage game in which the challenger knows some of the preimages. In FORS, the reduction must reveal the secrets that signatures open while it embeds challenges in the unopened ones, so it has to know the opened secrets. Plain SM-PRE hides every preimage from the challenger and therefore does not fit.

  BH19 introduced the name. HK22 handles this case with 3·SM-TCR + SM-DSPR through BHK#super[+]19 Claim 23 (@lem-fs).
]

#gl[Pseudorandom function (PRF)][
  This is the usual notion (D9). SPHINCS#super[+] applies it twice:

  - $PRF$ derives every secret element from $skseed$ and an address. Bonsai computes this as $F(A, skseed)$: the key sits in the message position of $F$, and the address plays the role of the PRF input.
  - $PRFm$ derives the randomizer $R$ from $skprf$ and the message.

  Replacing both by random functions is the first hop of every proof.
]

#gl[Target subset resilience (TSR) and interleaved TSR (ITSR)][
  A hash maps each message to a set of $k$ positions. Signing a message reveals the secrets at its positions. After $q$ signed messages, it should be hard to find a new message whose positions are all among those already revealed.

  FORS is exactly this: one secret per tree per signature, $k$ trees, $2^a$ leaves each. "Interleaved" refers to the $2^h$ separate FORS instances (D10): the hash also chooses the instance $I$, and revealed positions count only within the same instance.

  ITSR differs from the other notions in three ways:

  - Even a random function fails it with noticeable probability once many messages are signed, so ITSR is a statement about a budget of signatures, not only about the hash.
  - Its bound grows with $q_s$.
  - Each extra hash query is one more lottery ticket (@thm-gen-itsr).

  The per-tree probability that a fresh position was already revealed is called DarkSide in R3.1.
]

#gl[Special TCR, S-TCR(Prop)][
  This is TCR where the challenge oracle, for one tweak, tries counters $j = 0, 1, ...$ until the output satisfies a predicate Prop. It then returns that output together with $j$ (D14).

  It models WOTS+C signing. There, the signer hashes the node with successive counters under one tweak until the digits have the required form, which SM-TCR forbids, because SM-TCR allows only one query per tweak. A forger who finds another (node, counter) pair with the same output reuses the honest digits without inverting any chain.
]

== Games and objects

#gl[Tweakable hash function (THF)][
  This is a function $Th(P, T, M)$ with a public parameter $P$ (the public seed) and a tweak $T$ (the address) (D4). Each pair $(P, T)$ selects a separate function. The tweak works like a domain-separation label that differs for every hash call site in the key: every chain step, tree node and leaf has its own.

  This turns an attack on $2^(50)$ targets under one function into $2^(50)$ independent single-target attacks, at no cost in hash length (O1). The guarantee holds only as long as tweaks really are distinct. Bonsai's digit hash, which shares its address with a chain step, is a case where that needs checking (@sec-bonsai).
]

#gl[Collection and collection oracle][
  A collection is a family of tweakable hashes with different input lengths that share one $P$: here $F$, $H$, $Tlen$ and $Tk$ (D4). A notion "as a member of a collection" gives the adversary an oracle for the other members.

  The oracle is there because in a hypertree, the input of one challenge is the output of other functions. A reduction must compute those other outputs before it learns $P$, and the oracle lets it. The price is a side condition: no tweak may appear both in a challenge query and in a collection query.
]

#gl[$DIST$][
  This is the predicate that all tweaks in a list are pairwise distinct (D4). Every SM- game checks it on the challenge tweaks, so the notion says nothing about adversaries that repeat a tweak. In a proof, address uniqueness is what makes the honest structure satisfy it.
]

#gl[Two-stage adversary and challenge oracle][
  The adversary of an SM- game has two stages:

  - The first stage, $cal(A)_1$, fixes the targets through a challenge oracle while $P$ is still hidden.
  - The second stage, $cal(A)_2$, receives $P$ and attacks.

  In a reduction, the reduction is $cal(A)_1$: it builds the whole honest structure through the oracles without knowing $P$, and it passes $P$ to the forger only as part of the public key. Hiding $P$ in the first stage makes the notion weaker, and therefore easier for a hash to satisfy: targets cannot be chosen as weak points of a known function.
]

#gl[Tweak advice][
  Some generic bounds (@thm-gen-thf) need the first stage to announce all its challenge tweaks before it queries anything. SPHINCS#super[+] reductions can do this, because every address of the hypertree is known in advance.
]

#gl[Simple and robust instantiation][
  These are two ways to build a tweakable hash from an ordinary hash:

  - *Simple:* hash $P$, $T$ and $M$ together. SLH-DSA and Bonsai use it. All its security notions are justified only by modeling the hash as a random oracle.
  - *Robust:* first mask $M$ with a bitmask derived from $(P, T)$. Only the bitmask generator is modeled as a random oracle, and the rest reduces to the DM- notions of the underlying hash (@thm-gen-thf).
]

#gl[$Succ$, $Adv$ and $InSec$][
  - $Succ$ is one adversary's success probability in a search game.
  - $Adv$ is its advantage in a decisional game: the distance between two worlds, or the excess over a trivial strategy as in DSPR.
  - $InSec^("notion")(X; xi, p)$, the insecurity, is the maximum of $Succ$ or $Adv$ over all adversaries that run in time $xi$ and use $p$ targets or queries.

  The theorems in these notes are bounds between $InSec$ terms.
]

#gl[EU-naCMA, $d$-EU-naCMA and M-EUF-GCMA][
  EU-naCMA is unforgeability under a non-adaptive chosen-message attack. The adversary names its messages before it sees the public key (D2). The $d$-instance version has $d$ one-time key pairs under one seed. BDGHMS23 calls the same game M-EUF-GCMA, for generic chosen-message attack.

  The order of events is what makes the WOTS proof tight: with the message fixed first, a reduction can build the public key around the signature it must produce. Inside SPHINCS#super[+], WOTS signs only nodes that the signer computes. So the non-adaptive notion is enough there, though not for standalone XMSS.
]

#gl[EUF-RMA][
  This is unforgeability under random-message attack: the game signs uniformly random messages (D3). BDGHMS23 uses it as the interface between one XMSS tree and the hash-then-sign wrapper.
]

#gl[WOTS-TW, WOTS-TW\$ and WOTS+C][
  - *WOTS-TW* is WOTS built from a tweakable hash: step $j$ of chain $i$ uses its own tweak.
  - *WOTS-TW\$* (BDGHMS23) is the same scheme with uniformly random secret keys instead of keys derived by a PRF.
  - *WOTS+C* (SPX+C) drops the checksum chains. The signer tries counters until the digest's digits have a fixed sum. Two different digit vectors with the same sum are incomparable, which is the property the checksum used to provide (L1).
]

#gl[Tight reduction][
  A reduction is tight if it loses no factor in the number of targets, signatures or hash queries, only additive terms. HK22's title refers to this. R3.1's earlier claim of a tight proof rested on a flawed argument (@sec-old). A non-tight proof, for example one that guesses which of $2^(h+1)$ WOTS instances the forger attacks, would lose about $h$ bits.
]
