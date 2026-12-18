// SPHINCS+ security: a proof roadmap.
// Build: typst compile fv/sphincs-roadmap.typ
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge
#import "@preview/cetz:0.3.4"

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
#let Tk = $"T"_k$
#let Tlen = $"T"_ell$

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


// ---------- the hops of T6: colours and badges ----------
#let hopcol = (
  key: rgb("#2f5f97"),
  itsr: rgb("#b5651d"),
  coll: rgb("#9b2f2f"),
  wots: rgb("#6a3f9b"),
  fs: rgb("#2f7a4f"),
)
#let hopkind = ("key", "key", "itsr", "coll", "coll", "coll", "coll", "wots", "fs")
#let badge(n) = box(baseline: 22%, circle(
  radius: 5.4pt, fill: hopcol.at(hopkind.at(n - 1)), stroke: none, inset: 0pt,
  align(center + horizon, text(fill: white, size: 6.5pt, weight: "bold", str(n))),
))

// ---------- the structure of a signature, with the hops of T6 ----------
#let hop-legend = table(
  columns: (auto, auto, 1fr),
  stroke: none, inset: (x: 3pt, y: 2.4pt),
  table.header([], [*Hop*], [*What changes*]),
  badge(1), [G0 → G1], [$PRF(skseed, dot)$: the secrets become uniform],
  badge(2), [G1 → G2], [$PRFm(skprf, dot)$: the randomizers become uniform],
  badge(3), [G2 → G3], [lost if $Hm$ selects only revealed secrets (ITSR)],
  badge(4), [G3 → G3.1], [lost on an $H$-collision in an XMSS or FORS tree],
  badge(5), [G3.1 → G3.2], [lost on a $Tk$-collision at a FORS public key],
  badge(6), [G3.2 → G3.3], [lost on a $Tlen$-collision at a WOTS public key],
  badge(7), [G3.3 → G3.4], [lost on an $F$-collision at a FORS leaf],
  badge(8), [G3.4 → G4], [lost on a WOTS forgery (T2)],
  badge(9), [G4], [what remains: an unrevealed FORS secret (L7)],
)

#let structure-figure = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let thin = 0.5pt + luma(90)
  let fine = 0.4pt + luma(120)
  let dashed = (paint: luma(90), thickness: 0.5pt, dash: "dashed")
  let dotted = (paint: luma(90), thickness: 0.5pt, dash: "dotted")
  let secret = rgb("#c62828")
  let tri(apex, w, ht) = line(
    apex, (apex.at(0) - w / 2, apex.at(1) - ht), (apex.at(0) + w / 2, apex.at(1) - ht),
    close: true, fill: luma(246), stroke: thin,
  )
  // badges one point larger than in the text
  let b(pos, n) = content(pos, box(std.circle(
    radius: 6.2pt, fill: hopcol.at(hopkind.at(n - 1)), stroke: none, inset: 0pt,
    align(center + horizon, text(fill: white, size: 7.5pt, weight: "bold", str(n))),
  )))
  let lbl(pos, body, anchor: "center") = content(pos, text(size: 8pt, body), anchor: anchor)
  // the name of the hash on an edge
  let hl(pos, body, anchor: "center") = content(pos, text(size: 9pt, body), anchor: anchor)
  let sec(pos, r: 0.07) = circle(pos, radius: r, fill: secret, stroke: none)
  let node(pos, r: 0.06) = circle(pos, radius: r, fill: black, stroke: none)
  let sq(pos, fill, s: 0.1) = rect(
    (pos.at(0) - s, pos.at(1) - s), (pos.at(0) + s, pos.at(1) + s), fill: fill, stroke: 0.6pt + black,
  )
  let chainhead = (end: "straight", size: 0.07, stroke: 0.4pt + luma(120))
  // a WOTS key at x, box bottom y: ℓ chains from the secrets (red, bottom) to the
  // chain ends (black, top), compressed by T_ℓ into the public key (solid square)
  let wots(x, y, names: false) = {
    rect((x - 0.85, y), (x + 0.85, y + 0.8), fill: white, stroke: thin, radius: 2pt)
    for i in range(5) {
      let cx = x - 0.62 + i * 0.27
      line((cx, y + 0.15), (cx, y + 0.63), stroke: fine, mark: chainhead)
      line((cx, y + 0.66), (x, y + 1.15), stroke: fine)
      sec((cx, y + 0.15), r: 0.055)
      node((cx, y + 0.66), r: 0.045)
    }
    if names {
      hl((x + 0.66, y + 0.4), [$F$])
      hl((x + 0.4, y + 1.0), [$Tlen$], anchor: "west")
    }
    sq((x, y + 1.25), black)
  }
  // a path of nodes from a leaf to the apex of a tree
  let path(leaf, apex) = {
    let (lx, ly) = leaf
    let (ax, ay) = apex
    line(leaf, apex, stroke: 0.6pt + black)
    for t in (0.33, 0.66) { node((lx + (ax - lx) * t, ly + (ay - ly) * t)) }
  }

  // ---- the hops (top left) ----
  content((-0.9, 14.3), anchor: "north-west", box(width: 10cm, text(size: 9pt, hop-legend)))

  let cx = 11.2 // the axis of the hypertree
  // ---- the top layer ----
  tri((cx, 13.6), 3.6, 2.3)
  path((cx + 0.7, 11.3), (cx, 13.6))
  node((cx, 13.6), r: 0.08)
  lbl((cx, 13.95), [$pkroot$])
  lbl((cx + 1.95, 12.65), [layer $d - 1$ \ height $h'_"last"$], anchor: "west")
  b((cx - 0.5, 12.25), 4)
  wots(cx + 0.7, 10.05)
  line((cx + 0.82, 11.36), (cx + 1.95, 11.6), stroke: fine)
  lbl((cx + 2.0, 11.6), [WOTS public key], anchor: "west")
  b((cx + 1.3, 10.98), 6)
  b((cx - 0.42, 10.2), 1)
  b((cx + 1.82, 10.4), 8)
  lbl((cx + 2.1, 10.4), [WOTS key: $ell$ chains], anchor: "west")

  // ---- the layers in between ----
  lbl((cx + 1.7, 9.6), [$dots.v$ #h(0.3em) layers $d - 2, ..., 1$], anchor: "west")
  line((cx + 0.55, 10.0), (cx + 0.07, 9.24), stroke: dashed, mark: (end: ">", size: 0.15))
  lbl((cx + 0.17, 9.62), [signs the root below], anchor: "east")

  // ---- layer 0 ----
  tri((cx, 9.1), 3.6, 2.3)
  path((cx - 0.7, 6.8), (cx, 9.1))
  node((cx, 9.1), r: 0.08)
  hl((cx - 0.17, 7.9), [$H$], anchor: "west")
  lbl((cx + 1.95, 8.0), [layer 0 \ height $h'$], anchor: "west")
  b((cx - 0.95, 7.9), 4)
  let fx = cx - 0.7
  wots(fx, 5.55, names: true)
  b((cx + 0.42, 6.55), 6)
  b((fx + 1.12, 5.85), 8)
  b((fx - 1.12, 5.7), 1)

  // ---- the FORS public key and the FORS instance ----
  line((fx, 5.5), (fx, 4.9), stroke: dashed, mark: (end: ">", size: 0.15))
  lbl((fx - 0.12, 5.2), [signs], anchor: "east")
  sq((fx, 4.75), white)
  lbl((fx + 0.22, 4.75), [FORS public key], anchor: "west")
  b((fx - 0.5, 4.6), 5)
  let xs = (fx - 1.9, fx - 0.75, fx + 0.4, fx + 2.5)
  let offs = (0.25, -0.2, 0.1, -0.3)
  for (i, x) in xs.enumerate() {
    tri((x, 3.75), 1.0, 1.5)
    line((x, 3.75), (fx, 4.64), stroke: fine)
    let lx = x + offs.at(i)
    path((lx, 2.25), (x, 3.75))
    line((lx, 1.63), (lx, 2.16), stroke: fine, mark: (end: "straight", size: 0.08, stroke: 0.4pt + luma(120)))
    node((lx, 2.25), r: 0.07)
    sec((lx, 1.55), r: 0.08)
  }
  hl((fx + 1.6, 4.35), [$Tk$])
  hl((xs.at(3) + offs.at(3) + 0.12, 1.9), [$F$], anchor: "west")
  content((fx + 1.45, 2.95), text(size: 10pt)[$dots.c$])
  lbl((fx + 0.3, 0.85), [FORS instance $I$: $k$ trees of height $a$; one revealed secret per tree])
  b((xs.at(0) - 0.6, 3.0), 4)
  b((xs.at(0) - 0.4, 1.9), 7)
  b((xs.at(0) - 0.4, 1.4), 1)
  b((xs.at(3) + 0.5, 1.5), 9)

  // ---- the message digest ----
  let mx = 4.0 // the axis of the digest pipeline
  lbl((mx, 8.05), [message $M$])
  line((mx, 7.82), (mx, 7.55), stroke: thin, mark: (end: ">", size: 0.15))
  rect((mx - 2.25, 6.9), (mx + 2.25, 7.55), fill: white, stroke: thin, radius: 2pt)
  lbl((mx, 7.22), [$R = PRFm(skprf, "OptRand", M)$])
  b((mx - 2.6, 7.22), 2)
  line((mx, 6.9), (mx, 6.6), stroke: thin, mark: (end: ">", size: 0.15))
  rect((mx - 2.25, 5.95), (mx + 2.25, 6.6), fill: white, stroke: thin, radius: 2pt)
  lbl((mx, 6.27), [$Hm(R, pkseed, pkroot, M)$])
  b((mx - 2.6, 6.27), 3)
  line((mx, 5.95), (mx, 5.65), stroke: thin, mark: (end: ">", size: 0.15))
  rect((mx - 2.25, 5.0), (mx + 0.45, 5.65), fill: luma(240), stroke: thin)
  rect((mx + 0.45, 5.0), (mx + 2.25, 5.65), fill: luma(240), stroke: thin)
  lbl((mx - 0.9, 5.32), [$"md"$: $k a$ bits])
  lbl((mx + 1.35, 5.32), [$"idx"$: $h$ bits])
  line((mx + 2.25, 5.45), (fx - 0.18, 6.75), stroke: dotted, mark: (end: ">", size: 0.15))
  lbl((mx + 3.55, 6.35), [instance $I$])
  line((mx - 0.9, 5.0), (mx - 0.9, 2.45), (xs.at(0) - 0.25, 2.45), stroke: dotted, mark: (end: ">", size: 0.15))
  lbl((mx - 0.8, 2.7), [leaf $J_t$ in tree $t$], anchor: "west")
})

// ---------- T6 term by term, with the generic bound of each notion ----------
#let generic-figure = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let edge-col = luma(90)
  let bx(x0, y0, x1, y1, fill, body, size: 9pt) = {
    rect((x0, y0), (x1, y1), fill: fill, stroke: 0.5pt + edge-col, radius: 2pt)
    content(
      ((x0 + x1) / 2, (y0 + y1) / 2),
      box(width: (x1 - x0) * 1cm - 5pt, align(center, text(size: size, { set par(justify: false); body }))),
    )
  }
  let head(x, body) = content((x, 0.55), text(size: 9pt, weight: "bold", body))

  // columns
  let (t0, t1) = (0, 2.3)      // T6
  let bus = 2.6
  let (o0, o1) = (2.9, 6.75)   // the terms of T6 (orange)
  let rom = 7.15               // the random-oracle boundary
  let (g0, g1) = (7.55, 10.75) // the generic bounds (green)
  let (f0, f1) = (11.3, 16.6)  // the facts behind them (gray)

  let pitch = 0.74
  let bh = 0.56
  let gap = 0.32
  // each group: the generic bound, the terms of T6 it instantiates, the facts it rests on
  let groups = (
    (
      name: [*B2* PRF \ #text(size: 8.5pt)[$(q + 1) \/ 2^n$]],
      terms: (
        [$InSec^("prf")(PRF; xi, q_1)$],
        [$InSec^("prf")(PRFm; xi, q_s)$],
      ),
      facts: ([key search: $(q + 1) \/ 2^n$; \ quantum $Theta(q \/ 2^(n\/2))$ (XY19)],),
    ),
    (
      name: [*B3* ITSR \ #text(size: 8.5pt)[$(q_"hash" + 1) dot "Cover"(q_s)$]],
      terms: ([$InSec^("itsr")(Hm; xi, q_s)$],),
      facts: ([covering (DarkSide): \ #text(size: 7.5pt)[$"Cover"(q_s) = sum_gamma "DS"_gamma^k binom(q_s, gamma) (1 - 2^(-h))^(q_s - gamma) 2^(-h gamma)$ \ with $"DS"_gamma = 1 - (1 - 2^(-a))^gamma$]],),
      rows: 2.5,
    ),
    (
      name: [*B4* SM-UD \ #text(size: 8.5pt)[$O(q \/ 2^n)$, any $p$]],
      terms: ([$w dot InSec^("sm-ud")(F; xi, q_2)$],),
      facts: ([$"Dist"(S_0, S_1) <= 6 q \/ 2^(n\/2)$ (KLM06)],),
      rows: 1.3,
    ),
    (
      name: [*B1* SM-TCR \ #text(size: 8.5pt)[$(q + 1) \/ 2^n$, any $p$]],
      terms: (
        [$InSec^("sm-tcr")(F; xi, q_3 + q_7)$],
        [$InSec^("sm-tcr")(H; xi, q_4)$],
        [$InSec^("sm-tcr")(Tk; xi, q_5)$],
        [$InSec^("sm-tcr")(Tlen; xi, q_6)$],
        [$3 dot InSec^("sm-tcr")(F; xi, q_8)$],
      ),
      facts: (
        [$"Avg-Search"_lambda <= 8 lambda (q + 1)^2$ (HRS16)],
        [reprogramming $delta = 4 q^2 \/ abs(cal(P))$ (HK22 L4)],
      ),
    ),
    (
      name: [*B5* SM-PRE, SM-DSPR \ #text(size: 8pt)[PRE: $3 times$ B1 + DSPR (L6)]],
      terms: (
        [$InSec^("sm-pre")(F; xi, q_2)$],
        [$InSec^("sm-dspr")(F; xi, q_8)$],
      ),
      facts: ([multi-target SM-DSPR: \ conjectured (BH19, BHK+19)],),
    ),
  )

  head((t0 + t1) / 2, [T6])
  head((o0 + o1) / 2, [Its terms (standard model)])
  head((g0 + g1) / 2, [Generic bounds (T7)])
  head((f0 + f1) / 2, [Query-complexity facts])

  let y = 0
  let rowys = ()
  for g in groups {
    let n = g.terms.len()
    let span = calc.max(n, g.at("rows", default: n)) * pitch
    let top = y
    let bot = y - span
    // the terms, centred in the span
    let first = top - (span - n * pitch) / 2 - pitch / 2
    for (i, t) in g.terms.enumerate() {
      let ry = first - i * pitch
      bx(o0, ry - bh / 2, o1, ry + bh / 2, col-asm, t)
      rowys.push(ry)
      line((g0, ry), (o1, ry), stroke: (paint: edge-col, thickness: 0.6pt, dash: "dotted"), mark: (end: ">", size: 0.12))
    }
    // the generic bound
    let gt = top - 0.05
    let gb = bot + 0.05
    bx(g0, gb, g1, gt, col-gen, g.name)
    // the facts, stacked in the span
    let m = g.facts.len()
    let fh = (span - 0.1) / m
    for (j, f) in g.facts.enumerate() {
      let fy0 = gt - j * fh
      let fy1 = fy0 - fh + 0.08
      bx(f0, fy1, f1, fy0, col-old, f, size: 8.5pt)
      line((f0, (fy0 + fy1) / 2), (g1, (fy0 + fy1) / 2), stroke: 0.6pt + edge-col, mark: (end: ">", size: 0.12))
    }
    y = bot - gap
  }
  let ybot = y + gap

  // T6 and the sum
  bx(t0, ybot + 0.05, t1, -0.05, col-thm, [
    *T6* \ (HK22 Thm 3) \ #v(0.4em)
    $InSec^("eu-cma")$ \ #text(size: 8.5pt)[$("SPHINCS"^+; xi, q_s)$] \ #v(0.4em)
    $<=$ the sum \ of the terms
  ], size: 9.5pt)
  let ym = (ybot - 0.05) / 2
  line((t1, ym), (bus, ym), stroke: 0.6pt + edge-col)
  line((bus, rowys.first()), (bus, rowys.last()), stroke: 0.6pt + edge-col)
  for ry in rowys { line((bus, ry), (o0, ry), stroke: 0.6pt + edge-col) }

  // the random-oracle boundary
  line((rom, 0.3), (rom, ybot - 0.1), stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed"))
  content((rom, ybot - 0.4), text(size: 8.5pt, fill: luma(70))[standard model #h(0.6em) | #h(0.6em) hash as a (quantum) random oracle (B6)])
})

// ---------- from T6 to the release constants: the direct and shared finishes ----------
#let col-rom = rgb("#e6eef8")
#let col-share = rgb("#d9ecdd")
#let finish-figure = context cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let edge-col = luma(120)
  let gray = luma(85)
  let bx(x0, y0, x1, y1, fill, body, size: 10pt, stroke: 0.5pt + edge-col, al: center) = {
    rect((x0, y0), (x1, y1), fill: fill, stroke: stroke, radius: 3pt)
    content(
      ((x0 + x1) / 2, (y0 + y1) / 2),
      box(width: (x1 - x0) * 1cm - 12pt, align(al, text(size: size, { set par(justify: false); body }))),
    )
  }
  let head(x, body, y: 0.85) = content((x, y), align(center, text(size: 10.5pt, body)))
  // a regular-key value, after the custody one
  let r(v) = text(fill: gray)[(#v)]
  // a Lean name, breakable after each underscore
  let lem(name) = text(size: 8pt, fill: luma(60), raw(name.replace("_", "_\u{200B}")))
  let term(body, wt) = [#body #h(1fr) #text(fill: gray)[#wt]]

  // columns
  let (o0, o1) = (0, 4.1)        // the terms of T6
  let (e0, e1) = (4.7, 10.3)     // the event classes of T8
  let cols = ((10.8, 13.75), (14.05, 17.0)) // T8, T9

  let pitch = 0.8
  let bh = 0.58
  let cpad = 10pt                // top and bottom margin inside a class box
  let cw = (e1 - e0) * 1cm - 12pt
  // the height of a class box, from its content
  let chOf(body) = (measure(box(width: cw, text(size: 10pt, { set par(justify: false); body }))).height + 2 * cpad) / 1cm
  let gap = 0.6

  let cls-body(title, name) = [*#title* \ #lem(name)]
  let groups = (
    (
      terms: (term([ITSR of $Hm$], [$1/8$ #r[$1/4$]]),),
      classes: (
        ("cov", cls-body([Covered digest], "coverageBound_custody / _regular")),
        ("guess", cls-body([Guessed randomizer], "prEvent_pairHit_le / prEvent_badAt_le")),
      ),
    ),
    (
      terms: (term([S-TCR of $G$], [1]),),
      classes: (("digit", cls-body([Digit-hash collision], "prEvent_residualWin_digitCollision_le")),),
    ),
    (
      terms: (term([PreU of $H$], [0 #r[1]]),),
      classes: (("sib", cls-body([Preimage of a derived sibling], "prEvent_residualWin_siblingPreimage_le")),),
    ),
    (
      terms: (
        term([TCR of $H$], [1]),
        term([TCR of $Tk$], [1]),
        term([TCR of $Tlen$], [1]),
        term([TCR of $F$, leaves], [1]),
        term([TCR of $F$, chains], [1]),
      ),
      classes: (("coll", cls-body([Collision of $F$, $H$ or $"T"$ at an honest node], "prEvent_collisionWin_le")),),
    ),
    (
      terms: (
        term([PRF of $skprf$], [1]),
        term([PRF of $skseed$], [1]),
        term([$(w - 2) times$ UD of $F$], [6]),
        term([PRE of $F$], [2]),
        term([L7: $3 times$ TCR + DSPR], [4]),
      ),
      classes: (("hid", cls-body([Hidden input: a guessed secret], "prEvent_hiddenWin_or_prfQueried_le")),),
    ),
  )

  let finishes = (
    (
      name: [*T8* \ #text(size: 9.5pt)[direct]],
      chips: (
        (("cov",), [$1/8$ #r[$1/4$]]),
        (("guess",), [$1$ #r[$5/4$]]),
        (("digit",), [$1$]),
        (("sib",), [$0$ #r[$1$]]),
        (("coll",), [$1$]),
        (("hid",), [$1$]),
      ),
      c: [$33/8$ #r[$11/2$]], bits: "157.96", rbits: "157.54",
    ),
    (
      name: [*T9* \ #text(size: 9.5pt)[shared budget]],
      chips: (
        (("cov",), [$1/8$ #r[$1/4$]]),
        (("guess", "digit", "sib", "coll"), [*one budget* \ #v(0.3em) $1$]),
        (("hid",), [$1$]),
      ),
      c: [$17/8$ #r[$9/4$]], bits: "158.91", rbits: "158.83",
    ),
  )

  head((o0 + o1) / 2, [*T6* \ #text(size: 9.5pt)[term, weight in T7]])
  head((e0 + e1) / 2, [*The event class in the ROM* \ #text(size: 9.5pt)[and its Lean lemma in T8]])
  for (i, f) in finishes.enumerate() {
    let (a, b) = cols.at(i)
    head((a + b) / 2, f.name)
  }

  let y = 0
  let cls = (:)
  for g in groups {
    let n = g.terms.len()
    let m = g.classes.len()
    let hs = g.classes.map(c => chOf(c.at(1)))
    let need = hs.sum() + 0.14 * (m - 1)
    let span = calc.max(n * pitch, need)
    let top = y
    let bot = y - span
    let cys = ()
    let cy = top - (span - need) / 2
    for (j, c) in g.classes.enumerate() {
      let h = hs.at(j)
      bx(e0, cy - h, e1, cy, col-rom, c.at(1), al: left)
      cls.insert(c.at(0), (cy, cy - h))
      cys.push(cy - h / 2)
      cy = cy - h - 0.14
    }
    let first = top - (span - n * pitch) / 2 - pitch / 2
    for (i, t) in g.terms.enumerate() {
      let ry = first - i * pitch
      bx(o0, ry - bh / 2, o1, ry + bh / 2, col-asm, t, size: 9.5pt, al: left)
      for cy in cys { line((o1, ry), (e0, cy), stroke: 0.5pt + edge-col) }
    }
    y = bot - gap
  }
  let ybot = y + gap

  // the chips, over faint guides from the classes
  for (k, (t, bt)) in cls {
    line((e1, (t + bt) / 2), (cols.last().at(1), (t + bt) / 2), stroke: (paint: luma(200), thickness: 0.4pt, dash: "dotted"))
  }
  for (i, f) in finishes.enumerate() {
    let (a, b) = cols.at(i)
    for (keys, body) in f.chips {
      let t = cls.at(keys.first()).at(0)
      let bt = cls.at(keys.last()).at(1)
      let merged = keys.len() > 1
      bx(a, bt, b, t, if merged { col-share } else { white }, body, size: 11pt,
        stroke: if merged { 0.9pt + rgb("#2f7a4f") } else { 0.5pt + edge-col })
    }
  }

  // the results: T7 under the terms, the two finishes under their columns
  let ty = ybot - 0.35
  let th = 1.85
  let result(a, b, c, bits, rbits, stroke) = {
    rect((a, ty - th), (b, ty), fill: white, stroke: stroke, radius: 3pt)
    content(((a + b) / 2, ty - 0.36), text(size: 10pt)[$c =$ #c])
    content(((a + b) / 2, ty - 0.95), [#text(size: 14pt, weight: "bold", bits) #text(size: 9pt, weight: "bold")[bits]])
    content(((a + b) / 2, ty - 1.48), text(size: 10pt, fill: gray)[(#rbits)])
  }
  result(o0 + 0.4, o1 - 0.4, [$161/8$ #r[$85/4$]], "155.67", "155.59", (paint: black, thickness: 1pt, dash: "dashed"))
  content(((o0 + o1) / 2, ty - th - 0.3), text(size: 9pt, fill: gray)[*T7*: needs B1--B5])
  for (i, f) in finishes.enumerate() {
    let (a, b) = cols.at(i)
    result(a, b, f.c, f.bits, f.rbits, 1pt + black)
  }
  // the convention
  content(((e0 + e1) / 2, ty - th / 2), align(center, text(size: 10pt)[
    security level $160 - log_2 c$, \
    custody keys #text(fill: gray)[(regular keys)]; \
    units of $q \/ 2^160$
  ]))
})

// ---------- BLAKE2 as a chain of ideal compressions ----------
#let col-ideal = rgb("#fbe3cf")
#let blake-figure = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let edge-col = luma(80)
  let t(body, size: 9.5pt) = text(size: size, body)
  let arr(a, b) = line(a, b, stroke: 0.7pt + edge-col, mark: (end: ">", size: 0.14, fill: edge-col))
  let comp(x, y) = {
    rect((x - 0.6, y - 0.5), (x + 0.6, y + 0.5), fill: col-ideal, stroke: 0.7pt + rgb("#b5651d"), radius: 2pt)
    content((x, y), t(size: 11pt)[$C$])
  }
  let y = 0
  let xs = (4.3, 7.4, 11.6)
  // the initial chaining value
  content((1.35, y), t[$h_0 = "IV" xor (k_"bytes", n_"bytes", "label")$])
  arr((3.25, y), (xs.at(0) - 0.6, y))
  for (i, x) in xs.enumerate() {
    comp(x, y)
    let mb = if i == 0 { [$m_1$] } else if i == 1 { [$m_2$] } else { [$m_L$] }
    rect((x - 0.6, y + 1.05), (x + 0.6, y + 1.65), fill: white, stroke: 0.5pt + edge-col, radius: 1pt)
    content((x, y + 1.35), t(mb))
    arr((x, y + 1.05), (x, y + 0.5))
    let cf = if i == 2 { [$sans("count")_L$, $sans("isFinal") = 1$] } else { [$sans("count")_#(i + 1)$, $sans("isFinal") = 0$] }
    content((x, y - 1.05), t(size: 8.5pt, cf))
    arr((x, y - 0.82), (x, y - 0.5))
  }
  arr((xs.at(0) + 0.6, y), (xs.at(1) - 0.6, y))
  content(((xs.at(0) + xs.at(1)) / 2, y + 0.25), t[$h_1$])
  line((xs.at(1) + 0.6, y), (8.9, y), stroke: 0.7pt + edge-col)
  content((9.5, y), t[$dots.c$])
  arr((10.1, y), (xs.at(2) - 0.6, y))
  content((10.55, y + 0.27), t[$h_(L-1)$])
  arr((xs.at(2) + 0.6, y), (13.3, y))
  content((12.75, y + 0.25), t[$h_L$])
  content((13.4, y), anchor: "west", t[$"digest" = sans("truncate")_(n_"bytes") (h_L)$])
  // the message
  content((xs.at(0) - 0.75, y + 1.35), anchor: "east", t(size: 8.5pt)[key block, if keyed])
  line((xs.at(0) - 0.6, y + 1.85), (xs.at(2) + 0.6, y + 1.85), stroke: 0.5pt + edge-col)
  content(((xs.at(0) + xs.at(2)) / 2, y + 2.1), t[the input, zero-padded and cut into $L$ blocks of 16 words])

  // the sizes
  content(((xs.at(0) + xs.at(2)) / 2, -1.65), anchor: "north", text(size: 9.5pt, table(
    columns: (auto, auto, auto),
    stroke: none, inset: (x: 7pt, y: 3pt), align: (left, center, center),
    table.hline(stroke: 0.5pt),
    [], [*BLAKE2s*], [*BLAKE2b*],
    table.hline(stroke: 0.4pt),
    [word], [$w = 32$ bits], [$w = 64$ bits],
    [chaining value $h$ (the state between blocks)], [$8 w = 256$ bits], [$8 w = 512$ bits],
    [message block $m$], [$16 w = 512$ bits (64 bytes)], [$16 w = 1024$ bits (128 bytes)],
    [$sans("count")$: bytes hashed so far], [$2 w = 64$ bits], [$2 w = 128$ bits],
    [$sans("isFinal")$: the last block], [1 bit], [1 bit],
    table.hline(stroke: 0.5pt),
  )))
})

// ---------- how a collision of chaining values of G can help ----------
#let merge-figure = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let edge-col = luma(80)
  let ochre = rgb("#b5651d")
  let t(body, size: 9.5pt) = text(size: size, body)
  let arr(a, b, col: edge-col, dash: none) = line(a, b,
    stroke: (paint: col, thickness: 0.7pt, dash: dash), mark: (end: ">", size: 0.13, fill: col))
  let comp(x, y) = {
    rect((x - 0.38, y - 0.34), (x + 0.38, y + 0.34), fill: col-ideal, stroke: 0.7pt + ochre, radius: 2pt)
    content((x, y), t(size: 10pt)[$C$])
  }
  let blk(x, y, body, w: 2.1, stroke: 0.5pt + edge-col) = {
    rect((x - w / 2, y - 0.27), (x + w / 2, y + 0.27), fill: white, stroke: stroke, radius: 1pt)
    content((x, y), t(size: 8.5pt, body))
  }
  let cv(x, y, body) = {
    circle((x, y), radius: 0.3, fill: white, stroke: 0.7pt + edge-col)
    content((x, y), t(size: 9pt, body))
  }
  let dsh = (paint: ochre, thickness: 0.8pt, dash: "dashed")

  // ---- left: merged targets ----
  let (y1, y2, ym) = (1.0, -0.2, 0.4)
  content((3.4, 2.55), t[*Merged targets*])
  blk(1.05, y1, [$A_1 parallel V_1 parallel u_1$])
  blk(1.05, y2, [$A_2 parallel V_2 parallel u_2$])
  comp(2.75, y1)
  comp(2.75, y2)
  arr((2.1, y1), (2.37, y1))
  arr((2.1, y2), (2.37, y2))
  cv(4.0, ym, [$h$])
  arr((3.13, y1), (3.73, ym + 0.14))
  arr((3.13, y2), (3.73, ym - 0.14))
  comp(5.2, ym)
  blk(5.2, ym + 0.95, [$"pad"(v)$], w: 1.1)
  arr((5.2, ym + 0.68), (5.2, ym + 0.34))
  arr((4.3, ym), (4.82, ym))
  arr((5.58, ym), (6.0, ym))
  content((6.05, ym), anchor: "west", t[$y = y_(A_1)$ or $y_(A_2)$?])
  content((3.9, -0.95), align(center, t(size: 9pt)[two links reach one $h$: \ one final query tests both targets]))

  // ---- right: an honest chaining value ----
  let dx = 9.3
  content((dx + 3.4, 2.55), t[*An honest chaining value*])
  blk(dx + 1.05, y1, [$A parallel V_A parallel u$])
  blk(dx + 1.05, y2, [$A parallel V' parallel u'$], stroke: 0.8pt + ochre)
  comp(dx + 2.75, y1)
  comp(dx + 2.75, y2)
  arr((dx + 2.1, y1), (dx + 2.37, y1))
  arr((dx + 2.1, y2), (dx + 2.37, y2), col: ochre)
  cv(dx + 4.0, y1, [$h^*$])
  arr((dx + 3.13, y1), (dx + 3.7, y1))
  line((dx + 3.13, y2), (dx + 3.8, y1 - 0.24), stroke: dsh, mark: (end: ">", size: 0.13, fill: ochre))
  comp(dx + 5.2, y1)
  blk(dx + 5.2, y1 + 0.95, [$"pad"(v)$], w: 1.1)
  arr((dx + 5.2, y1 + 0.68), (dx + 5.2, y1 + 0.34))
  arr((dx + 4.3, y1), (dx + 4.82, y1))
  arr((dx + 5.58, y1), (dx + 6.0, y1))
  content((dx + 6.05, y1), anchor: "west", t[$y_A$])
  content((dx + 3.9, -0.95), align(center, t(size: 9pt)[a new first block reaches $h^*$: \ it inherits the honest digest $y_A$]))
})

// ---------- from the terms of T6 to the constant of T10 ----------
#let icm-figure = context cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let edge-col = luma(120)
  let gray = luma(85)
  let ochre = rgb("#b5651d")
  let green = rgb("#2f7a4f")
  let bx(x0, y0, x1, y1, fill, body, size: 10pt, stroke: 0.5pt + edge-col, al: center) = {
    rect((x0, y0), (x1, y1), fill: fill, stroke: stroke, radius: 3pt)
    content(
      ((x0 + x1) / 2, (y0 + y1) / 2),
      box(width: (x1 - x0) * 1cm - 12pt, align(al, text(size: size, { set par(justify: false); body }))),
    )
  }
  let head(x, body, y: 0.85) = content((x, y), align(center, text(size: 10.5pt, body)))
  // a regular-key value, after the custody one
  let r(v) = text(fill: gray)[(#v)]
  let term(body, wt) = [#body #h(1fr) #text(fill: gray)[#wt]]
  // the shape of the compressions of a class
  let shape(body) = text(size: 8pt, fill: luma(60), body)
  let cls-body(title, sh) = [*#title* \ #shape(sh)]

  // columns
  let (o0, o1) = (0, 3.9)        // the terms of T6
  let (e0, e1) = (4.35, 9.95)    // the classes of compressions
  let pl = (10.3, 11.75)         // the planted ticket
  let hd = (11.95, 13.4)         // the hidden ticket
  let tc = (13.8, 17.0)          // the units of T10

  let pitch = 0.72
  let bh = 0.54
  let cpad = 6pt                 // top and bottom margin inside a class box
  let cw = (e1 - e0) * 1cm - 12pt
  // the height of a class box, from its content
  let chOf(body) = (measure(box(width: cw, text(size: 10pt, { set par(justify: false); body }))).height + 2 * cpad) / 1cm
  let gap = 0.3

  // each class: key, body, planted ticket, hidden ticket
  let groups = (
    (
      terms: (term([ITSR of $Hm$], [$1/8$ #r[$1/4$]]),),
      classes: (
        ("cov", cls-body([Covered digest], [no class: against the painted cells]), none, none),
        ("guess", cls-body([Guessed randomizer], [BLAKE2b · final block of $D$]), [$1$ #r[$2$]], none),
      ),
    ),
    (
      terms: (term([S-TCR of $G$], [1]),),
      classes: (("digit", cls-body([Digit-hash collision], [BLAKE2s · count 66 · final]), [$1$], none),),
    ),
    (
      terms: (term([TCR of $H$], [1]), term([PreU of $H$], [0 #r[1]])),
      classes: (("h", cls-body([Final of $H$: a collision, or the preimage of a derived sibling], [BLAKE2s · count 126 · final]), [$1$ #r[$2$]], none),),
    ),
    (
      terms: (term([TCR of $Tk$], [1]), term([TCR of $Tlen$], [1])),
      classes: (("t", cls-body([Collision of $Tk$ or $Tlen$], [BLAKE2b · final · 18 or 53 nodes]), [$1$], none),),
    ),
    (
      terms: (term([TCR of $F$, leaves], [1]), term([L7: $3 times$ TCR + DSPR], [4])),
      classes: (("leaf", cls-body([FORS leaf: a collision, or the unrevealed secret], [BLAKE2s · count 106 · final · FORS address]), [$1$], [$1$]),),
    ),
    (
      terms: (term([TCR of $F$, chains], [1]), term([$(w - 2) times$ UD of $F$], [6]), term([PRE of $F$], [2])),
      classes: (("chain", cls-body([Chain step: a collision, or a hidden chain value], [BLAKE2s · count 106 · final · chain address]), [$1$], [$1$]),),
    ),
    (
      terms: (term([PRF of $skseed$], [1]),),
      classes: (("seed", cls-body([Guess of $skseed$], [BLAKE2s · count 106 · final · secret address]), [$1$], none),),
    ),
    (
      terms: (term([PRF of $skprf$], [1]),),
      classes: (("prf", cls-body([Guess of $skprf$], [BLAKE2b · key block of $skprf$]), [$1$], none),),
    ),
  )

  head((o0 + o1) / 2, [*T6* \ #text(size: 9.5pt)[term, weight in T7]])
  head((e0 + e1) / 2, [*The class of compressions* \ #text(size: 9.5pt)[that can cause the event]])
  head((pl.at(0) + pl.at(1)) / 2, [*Planted* \ #text(size: 9.5pt)[ticket]])
  head((hd.at(0) + hd.at(1)) / 2, [*Hidden* \ #text(size: 9.5pt)[ticket]])
  head((tc.at(0) + tc.at(1)) / 2, [*T10* \ #text(size: 9.5pt)[units of $q \/ 2^160$]])

  let y = 0
  let cls = (:)
  for g in groups {
    let n = g.terms.len()
    let m = g.classes.len()
    let hs = g.classes.map(c => chOf(c.at(1)))
    let need = hs.sum() + 0.14 * (m - 1)
    let span = calc.max(n * pitch, need)
    let top = y
    let bot = y - span
    let cys = ()
    let cy = top - (span - need) / 2
    for (j, c) in g.classes.enumerate() {
      let h = hs.at(j)
      bx(e0, cy - h, e1, cy, col-rom, c.at(1), al: left)
      cls.insert(c.at(0), (cy, cy - h, c.at(2), c.at(3)))
      cys.push(cy - h / 2)
      cy = cy - h - 0.14
    }
    let first = top - (span - n * pitch) / 2 - pitch / 2
    for (i, t) in g.terms.enumerate() {
      let ry = first - i * pitch
      bx(o0, ry - bh / 2, o1, ry + bh / 2, col-asm, t, size: 9.5pt, al: left)
      for cy in cys { line((o1, ry), (e0, cy), stroke: 0.5pt + edge-col) }
    }
    y = bot - gap
  }
  let ybot = y + gap

  // the tickets, over faint guides from the classes
  for (k, (t, bt, p, hid)) in cls {
    line((e1, (t + bt) / 2), (tc.at(1), (t + bt) / 2), stroke: (paint: luma(200), thickness: 0.4pt, dash: "dotted"))
  }
  for (k, (t, bt, p, hid)) in cls {
    if p != none { bx(pl.at(0), bt, pl.at(1), t, white, p, size: 11pt) }
    if hid != none { bx(hd.at(0), bt, hd.at(1), t, col-ideal, hid, size: 11pt, stroke: 0.9pt + ochre) }
  }

  // the units of T10 for the classes
  let span-of(a, b) = (cls.at(a).at(0), cls.at(b).at(1))
  let (t, bt) = span-of("cov", "cov")
  bx(tc.at(0), bt, tc.at(1), t, white, [$3/32$ #r[$5/32$]], size: 11pt)
  let (t, bt) = span-of("guess", "prf")
  bx(tc.at(0), bt, tc.at(1), t, col-share, [*at most two tickets per compression* \ #v(0.3em) $2$], size: 11pt, stroke: 0.9pt + green)

  // the transfer of the hidden count, and the slack
  let rh = 1.0
  let ty0 = ybot - 0.3
  let hx = (hd.at(0) + hd.at(1)) / 2
  line((hx, cls.at("chain").at(1)), (hx, ty0), stroke: (paint: ochre, thickness: 0.8pt, dash: "dashed"), mark: (end: ">", size: 0.16, fill: ochre))
  bx(e0, ty0 - rh, hd.at(1), ty0, col-ideal, [*The transfer* tests each count before query $j+1$ of its class. The two sums cost at most $t^2 <= (2\/5)t$.], size: 9.5pt, stroke: 0.9pt + ochre, al: left)
  bx(tc.at(0), ty0 - rh, tc.at(1), ty0, col-ideal, [$2/5$], size: 11pt, stroke: 0.9pt + ochre)
  let sy0 = ty0 - rh - 0.2
  let sh0 = 1.0
  bx(e0, sy0 - sh0, hd.at(1), sy0, luma(242), [*The slack* holds the compressions of no class, the exhausted searches and the guess of $K$: below $t \/ 400$.], size: 9.5pt, al: left)
  bx(tc.at(0), sy0 - sh0, tc.at(1), sy0, luma(242), [$1/160$], size: 11pt)

  // the results: T7 under the terms, T10 under its column
  let ty = sy0 - sh0 - 0.35
  let th = 1.85
  let result(a, b, c, bits, rbits, stroke) = {
    rect((a, ty - th), (b, ty), fill: white, stroke: stroke, radius: 3pt)
    content(((a + b) / 2, ty - 0.36), text(size: 10pt)[$c =$ #c])
    content(((a + b) / 2, ty - 0.95), [#text(size: 14pt, weight: "bold", bits) #text(size: 9pt, weight: "bold")[bits]])
    content(((a + b) / 2, ty - 1.48), text(size: 10pt, fill: gray)[(#rbits)])
  }
  result(o0 + 0.4, o1 - 0.4, [$161/8$ #r[$85/4$]], "155.67", "155.59", (paint: black, thickness: 1pt, dash: "dashed"))
  content(((o0 + o1) / 2, ty - th - 0.3), text(size: 9pt, fill: gray)[*T7*: needs B1--B5])
  result(tc.at(0), tc.at(1), [$5/2$ #r[$41/16$]], "158.68", "158.64", 1pt + black)
  content(((e0 + hd.at(1)) / 2, ty - th / 2), align(center, text(size: 10pt)[
    security level $160 - log_2 c$, \
    custody keys #text(fill: gray)[(regular keys)]; \
    $t = q \/ 2^160$, $q$ counts compressions
  ]))

  // c term by term, against T9 (custody keys)
  let u = 4.4
  let bx0 = 1.9
  let bar-h = 0.62
  let by = ty - th - 0.8
  content((bx0 + 2.5 * u / 2, by + 0.05), text(size: 10pt)[*The constant term by term*, custody keys])
  let bar(y, label, segs, total) = {
    content((bx0 - 0.2, y - bar-h / 2), anchor: "east", text(size: 10pt, label))
    let x = bx0
    for (w, fill, stroke, inside) in segs {
      rect((x, y - bar-h), (x + w * u, y), fill: fill, stroke: stroke)
      if inside != none { content((x + w * u / 2, y - bar-h / 2), text(size: 8.5pt, inside)) }
      x = x + w * u
    }
    content((x + 0.15, y - bar-h / 2), anchor: "west", text(size: 10pt, total))
  }
  let sh = 0.5pt + green
  let co = 0.5pt + edge-col
  let oc = 0.9pt + ochre
  bar(by - 0.4, [*T9*], (
    (1, col-share, sh, [hits: one budget]),
    (1, col-share, sh, [hidden inputs]),
    (1 / 8, white, co, [$1/8$]),
  ), [$= 17/8$])
  bar(by - 0.4 - bar-h - 0.3, [*T10*], (
    (2, col-share, sh, [two tickets per compression]),
    (3 / 32, white, co, none),
    (2 / 5, col-ideal, oc, [transfer $2/5$]),
    (1 / 160, luma(242), co, none),
  ), [$= 5/2$ #h(0.3em) #text(size: 8.5pt, fill: gray)[(slack $1/160$)]])
})

// ==========================================================================
#align(center)[
  #text(size: 17pt, weight: "bold")[SPHINCS#super[+] security: a proof roadmap]
  #v(0.2em)
  #text(size: 11pt)[Notes on the reductions behind the tight proof]
  #v(0.4em)
  #text(size: 9pt, fill: luma(80))[Prepared for the Bonsai formal-verification effort (`fv/`). Companion to `fv/README.md`.]
]

#v(0.6em)

#note[
  *How to read these notes.* The notes zoom in step by step. They assume the structure of an SLH-DSA signature as FIPS 205 draws it in its Figure 1, and each section adds detail to the one before it. A reader can stop after any section with a complete picture at that resolution.
  + @sec-setting fixes the notation, recalls the structure of a signature and gives the addresses.
  + @sec-ideas gives the two design facts that make a tight proof possible.
  + @sec-main states the tight theorem T6 and explains each of its game hops in words: what the hop changes, which part of the signature it concerns, which notion bounds it and why with that number of targets. A reader who stops here has the whole argument.
  + @sec-roadmap maps every hop to the result that bounds it. The sections after it zoom in: the notions (@sec-assumptions), WOTS (@sec-wots), the trees (@sec-trees), FORS (@sec-fors) and the generic bounds that turn T6 into bits (@sec-generic).
  + The last sections give the changes of Bonsai and its concrete bounds in the random-oracle model (@sec-bonsai), the ideal compression model of BLAKE2 (@sec-icm) and the correspondence with the Lean development (@sec-lean).

  Each reduction appears as a box with three parts:
  + *Statement*: the theorem or lemma, with the bound as the source states it.
  + *Goal, intuition, caveats*: why the step exists, why it is true, and what is easy to get wrong.
  + *Proof sketch*: the shape of the reduction (which challenge goes where, and what the extraction returns). Full proofs are in the sources.

  Definitions use the same box with a Remarks part instead. Identifiers (D for definitions, L for lemmas, T for theorems, B for generic bounds, O for observations) match the nodes of the roadmap figure in @sec-roadmap.
]

#v(0.4em)

#table(
  columns: (auto, 1fr, 1.15fr),
  stroke: 0.4pt + luma(190),
  inset: 5pt,
  table.header([*Key*], [*Source*], [*Used here for*]),
  [R3.1], [SPHINCS#super[+] submission v3.1, section 9 (also 2.7 and 8)], [ITSR and DM-SPR definitions, generic attack bounds, security level],
  [HK22], [Hülsing, Kudinov. Recovering the tight security proof of SPHINCS#super[+]. ePrint 2022/346], [WOTS-TW, the SM-\* notions, Theorems 1--3 (the tight proof), generic bounds of section 8 and appendices D, E],
  [BDGHMS23], [Barbosa, Dupressoir, Grégoire, Hülsing, Meijers, Strub. Machine-checked security for XMSS as in RFC 8391 and SPHINCS#super[+]. CRYPTO 2023], [the formal game definitions and the exact UD count $w - 2$],
  [SPX+C], [Hülsing, Kudinov, Ronen, Yogev. SPHINCS#super[+]C], [WOTS+C, S-TCR(Prop): only in @sec-bonsai],
  [BH19], [Bernstein, Hülsing. Decisional second-preimage resistance. ASIACRYPT 2019], [DSPR and PRE from SPR and DSPR (reproduced as HK22 appendix D)],
)

#outline(depth: 2, indent: auto)

// ==========================================================================
= The scheme and its notation <sec-setting>

== Notation and units <sec-notation>

Parameter names follow FIPS 205, with three changes. Lengths are in *bits*, as in HK22 and BDGHMS23, because some quantities are not whole bytes: Bonsai's digest has 212 bits. The hypertree may have a top tree of its own height, as Bonsai's does. The number of WOTS chains is $ell$, written $"len"$ in FIPS 205.

#table(
  columns: (auto, 1fr, auto, auto),
  stroke: 0.4pt + luma(190),
  inset: 4.5pt,
  table.header([*Symbol*], [*Meaning*], [*SLH-DSA*], [*Bonsai*]),
  [$n$], [Security parameter: the bits of a node, of a secret, of a seed and of every hash value in the structure], [128, 192, 256], [160],
  [$d$], [Layers of the hypertree, numbered from 0 (bottom) to $d - 1$ (top)], [7 to 22], [3],
  [$h'$], [Height of an XMSS tree of layers 0 to $d - 2$], [3 to 9], [8],
  [$h'_"last"$], [Height of the XMSS tree of the top layer $d - 1$], [$h'$], [16],
  [$h$], [Height of the hypertree, $h = (d - 1) h' + h'_"last"$. Layer 0 has $2^h$ WOTS keys, so a key pair has $2^h$ FORS instances], [63 to 68], [32],
  [$k$], [FORS trees in one FORS instance], [14 to 35], [18],
  [$a$], [Height of a FORS tree, which has $t = 2^a$ leaves], [6 to 14], [10],
  [$lg_w$], [Bits of one WOTS digit], [4], [3],
  [$w$], [$w = 2^(lg_w)$: the values of one chain, from the secret (value 0) to the chain end (value $w - 1$), so $w - 1$ hash steps], [16], [8],
  [$ell$], [Chains of one WOTS key], [$ell_1 + ell_2$: \ 35, 51, 67], [$ell_1 - 1$: \ 53],
  [$m$], [Bits of the digest of $Hm$ that the scheme uses: $k a$ bits for the FORS leaves and $h$ bits for the instance], [$k a + h$], [212],
  [$q_s$], [Signing queries of the forger], [up to $2^64$], [$2^21$ regular, \ $2^28$ custody],
  [$xi$], [Running time of the forger, counted in hash evaluations], [], [],
  [$q_1, ..., q_8$], [Target counts of the reductions of T6 (@tab-counts)], [], [],
)

- *Chains.* WOTS#super[+] writes the $n$-bit node to be signed as $ell_1 = n \/ lg_w$ digits and appends a checksum of $ell_2$ digits, so $ell = ell_1 + ell_2$: for SLH-DSA, $ell_1 = 32, 48, 64$ and $ell_2 = 3$. WOTS+C (SPX+C, Bonsai) has no checksum chains. Its signer searches a counter until the digit hash of the node has a leading digit of zero and a fixed digit sum. Bonsai splits the 160-bit digit hash into $ell_1 = ceil(160 \/ 3) = 54$ digits, of which the leading one is a single bit. The search makes it zero, so it needs no chain, and $ell = ell_1 - 1 = 53$.
- *The digest length.* $m$ appears only in the type of $Hm$ and in the definition of ITSR (D10); the bound of T6 does not contain it. FIPS 205 counts $m$ in bytes and rounds each field up to whole bytes: $m = ceil(k a \/ 8) + ceil((h - h') \/ 8) + ceil(h' \/ 8)$, for example 30 bytes for SLH-DSA-SHA2-128s.
- *Bits.* $n = 128, 192, 256$ for SPHINCS#super[+] and $n = 160$ for Bonsai, and the generic bounds read $2^n$. FIPS 205 and R3.1 count $n$ in bytes and write $2^(8n)$.
- *Other names.* HK22 and BDGHMS23 write $l$ for $ell$ and $t$ for $2^a$. The functions $Tlen$ and $Tk$ are FIPS 205’s $T_ell$, set upright to keep them apart from the tweaks $T_i$.
- *Bonsai's hypertree.* Bonsai's top tree has height $h'_"last" = 16$ and its other two trees have height $h' = 8$, so $h = 2 dot 8 + 16 = 32$. The 32-bit instance index, which Bonsai calls the position, splits into the leaf of the top tree (16 bits), the leaf at layer 1 (8 bits) and the leaf at layer 0 (8 bits). Where a count in these notes uses equal heights, such as the number $sum_(j = 0)^(d - 1) 2^(h - j h')$ of WOTS keys, Bonsai's value is computed with its own heights: $2^32 + 2^24 + 2^16 < 2^33$ WOTS keys.

== The structure of a signature <sec-structure>

A SPHINCS#super[+] key pair is $Sk = (skseed, skprf, pkseed, pkroot)$ and $PK = (pkseed, pkroot)$. $skseed$ derives every secret of the key, $skprf$ derives the randomizers, $pkseed$ is the public parameter of every hash call, and $pkroot$ is the root of the top tree. Signing a message $M$ takes four steps:

+ *Randomizer.* $R = PRFm(skprf, "OptRand", M)$.
+ *Digest.* $("md" || "idx") = Hm(R, pkseed, pkroot, M)$. The $h$ bits of $"idx"$ name the FORS instance $I$, which is also a leaf of the hypertree at layer 0. The $k a$ bits of $"md"$ name one leaf $J_t$ in each FORS tree $t$ of that instance.
+ *FORS signature.* The $k$ secrets at the leaves $J_1, ..., J_k$ of instance $I$, each with its authentication path. The verifier computes the $k$ roots and compresses them with $Tk$ into the FORS public key.
+ *Hypertree signature.* At layer 0, the WOTS key at leaf $I$ signs the FORS public key; with the authentication path of that leaf, the verifier computes the root of the layer-0 tree. At layer 1, a WOTS key signs that root, and so on up to the top tree, whose root must equal $pkroot$.

A WOTS key has $ell$ chains. Its secrets are the first values of the chains, $F$ applied $w - 1$ times gives the chain ends, and $Tlen$ compresses the chain ends into the WOTS public key, which is a leaf of an XMSS tree. A signature on a node reveals, in each chain, the value at the position of the corresponding digit. @fig-structure draws the structure and marks, for every part of it, the hop of T6 that treats it.

#figure(
  kind: image,
  placement: auto,
  align(center, structure-figure),
  caption: [The structure of a signature, in the style of FIPS 205 Figure 1, drawn for the proof. Triangles are XMSS and FORS trees and a box of chains is a WOTS key. Red dots are secrets, black dots are nodes on the signing path (FORS leaves, inner nodes, chain ends), a solid square is a WOTS public key (a leaf of an XMSS tree) and the open square is the FORS public key. Each kind of edge is labeled once with its hash: $F$ for the chains and the FORS leaves, $H$ inside the trees, $Tlen$ and $Tk$ for the compressions into public keys. A dashed arrow points from a WOTS key to the value it signs. The badges mark the parts that the hops of T6 treat (@sec-main). Blue hops replace a pseudorandom value by a random one; orange is the digest; red hops exclude a collision; purple excludes a WOTS forgery; green bounds what remains.],
) <fig-structure>

== The primitives

The proof never looks at a concrete hash function. It sees four tweakable hashes and three keyed functions:

#table(
  columns: (auto, auto, 1fr, 1fr),
  stroke: 0.4pt + luma(190),
  inset: 5pt,
  table.header([*Primitive*], [*Type*], [*Role in SPHINCS#super[+]*], [*Bonsai instance*]),
  [$F = Th_1$], [tweakable hash, $n -> n$], [WOTS chain steps; FORS leaf from FORS secret], [$F$ (BLAKE2s-256, 106-byte input)],
  [$H = Th_2$], [tweakable hash, $2n -> n$], [Merkle parents in XMSS and FORS trees], [$H$ (BLAKE2s-256)],
  [$Tlen$], [tweakable hash, $ell dot n -> n$], [WOTS public key compression ($ell$ chain ends)], [$T$ over 53 chain ends (BLAKE2b-512)],
  [$Tk$], [tweakable hash, $k dot n -> n$], [FORS public key ($k$ roots)], [$T$ over 18 roots (BLAKE2b-512)],
  [$PRF$], [keyed, $(skseed, "ADRS") -> n$], [WOTS and FORS secret elements], [$F(A, skseed)$, types 5 and 6],
  [$PRFm$], [keyed, $(skprf, "OptRand", M) -> n$], [randomizer $R$], [keyed BLAKE2b-512, personalized, over $S || M' || "be32"(c)$, with $M'$ the message with its context],
  [$Hm$], [keyed, $(R, PK, M) -> m$], [digest $"md"$ and instance index $"idx"$], [$D(I(dot))$, bits $[0, 212)$],
)

All tweakable hashes share the public parameter $P = pkseed$; the tweak is the address of the call.

== Addresses <sec-adrs>

Every call of a tweakable hash and of $PRF$ takes an address $"ADRS"$, which names the place of the call in the key: the layer, the tree, the kind of value, and its place in that tree. FIPS 205 (its Figure 2) lays out an address as 32 bytes: a layer address, a tree address, a type, and three words whose meaning depends on the type. Bonsai uses 22 bytes in the same order, the layout of the compressed address of the SHA-2 instantiation of FIPS 205 (its section 11.2).

#let adrs-row(cells) = grid(
  columns: cells.map(c => c.at(0) * 1fr),
  stroke: 0.5pt + luma(110),
  inset: 4pt,
  align: center,
  ..cells.map(c => text(size: 8pt, c.at(1))),
)
#block(breakable: false)[
  #text(size: 8pt)[*FIPS 205, 32 bytes*]
  #adrs-row(((4, [layer \ 4 B]), (12, [tree address \ 12 B]), (4, [type \ 4 B]), (4, [word 1 \ 4 B]), (4, [word 2 \ 4 B]), (4, [word 3 \ 4 B])))
  #v(2mm)
  #box(width: 80%)[
    #text(size: 8pt)[*Bonsai, 22 bytes*]
    #adrs-row(((2.5, [layer \ 1 B]), (8, [tree \ 8 B]), (2.5, [type \ 1 B]), (4, [$a$ \ 4 B]), (4, [$b$ \ 4 B]), (4, [$c$ \ 4 B])))
  ]
]

#table(
  columns: (auto, auto, auto, auto, 1fr),
  stroke: 0.4pt + luma(190),
  inset: 4.5pt,
  table.header([*Type*], [*FIPS 205 name*], [*Words 1, 2, 3*], [*Call*], [*Its role in T6*]),
  [0], [WOTS\_HASH], [key pair, chain $i$, step $j$], [$F$], [the tweak $T_(i,j)$ of a chain step: SM-UD, SM-TCR and SM-PRE targets of WOTS ($q_2$, $q_3$)],
  [1], [WOTS\_PK], [key pair, 0, 0], [$Tlen$], [one SM-TCR target per WOTS key ($q_6$)],
  [2], [TREE], [0, height, index], [$H$], [one SM-TCR target per internal node of an XMSS tree ($q_4$)],
  [3], [FORS\_TREE], [key pair, height, index], [$F$ at height 0, $H$ above], [the FORS leaves ($q_7$, $q_8$) and the internal nodes of the FORS trees ($q_4$)],
  [4], [FORS\_ROOTS], [key pair, 0, 0], [$Tk$], [one SM-TCR target per FORS instance ($q_5$)],
  [5], [WOTS\_PRF], [key pair, chain $i$, 0], [$PRF$], [the input of a WOTS secret ($q_1$)],
  [6], [FORS\_PRF], [key pair, 0, index], [$PRF$], [the input of a FORS secret ($q_1$)],
)

The layer, the tree address and the key pair together name one WOTS key, and at layer 0 one FORS instance: they are the prefix of the multi-instance game D2. The index of a FORS address counts across the $k$ trees of the instance, so a FORS leaf has its own address in every tree. Bonsai has the same seven types with the words $(a, b, c)$ of this table (`BonsaiSpec/Scheme/Address.lean`). Its digit hash $G$ takes the address of type 0 with the words (leaf, 0, 0), which is also the address of step 0 of chain 0; @sec-bonsai explains why the proof keeps the two calls apart.

#note[
  *Address uniqueness.* Within one key pair, every call to a tweakable hash uses a distinct address, and the challenge positions of every reduction are a set of distinct tweaks. This is what lets each hash call count as an independent target. Every SM-\* notion below encodes it as the predicate $DIST$.
]

// ==========================================================================
= Two ideas behind the tight proof <sec-ideas>

A SPHINCS#super[+] key exposes about $k dot 2^(h+a+1)$ hash values that an attacker could aim at, and its signatures may use any of $2^h$ FORS instances. A proof that paid for either number, by a union bound over targets or by guessing an instance, would lose $h$ bits or more. Two design decisions remove both losses. Every hop of T6 (@sec-main) relies on one of them.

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

Together: by O1, each hash query of an attacker is evaluated under one tweak and can hit at most one target, so the collision and inversion terms of T6 do not grow with the size of the structure. By O2, the digest fixes the instance and the leaves at once, so the coverage term ITSR does not grow with the number of instances.

// ==========================================================================
= The tight theorem at a glance <sec-main>

T6 is HK22’s Theorem 3. It bounds the EU-CMA insecurity of SPHINCS#super[+] by a sum of eleven terms, each the insecurity of one primitive against one notion. The Lean development proves it for Bonsai, with a few more terms (@sec-lean). This section explains where each term comes from. It uses the notions by name only: @sec-assumptions defines them, and the glossary (@sec-glossary) explains them informally.

== The game sequence

The proof starts from G0, the EU-CMA game (D1): the game generates a key pair, gives $PK$ to the forger, signs the messages the forger asks for, and the forger wins with a valid signature on a new message. Each later game differs from the one before in one place. There are two kinds of hop:

- *Replacement hops* (G0 → G1 and G1 → G2) replace a pseudorandom function by a truly random one. The two games differ by at most the advantage of a distinguisher that plays the game with its PRF oracle in place of the function.
- *Exclusion hops* (G2 → G3 up to G3.4 → G4) declare the game lost on one more kind of forgery, an event $E$. The two games run identically until the forger outputs, and differ only when $E$ happens, so their success probabilities differ by at most $Pr[E]$. A reduction plays the game for the forger and wins against one notion whenever $E$ happens.

In the last game, G4, the forger can win only by inverting $F$ at a FORS secret that no signature revealed, and L7 bounds that directly. The success of the forger telescopes:
$ Succ^("G0") <= sum_("hops" i -> i') abs(Succ^(G_i) - Succ^(G_(i'))) + Succ^("G4"). $
Each summand is one term of T6, and @fig-structure marks the part of the signature it concerns.

== The reduction is the signer

The reductions of all exclusion hops have one shape. A notion such as SM-TCR is a two-stage game (D5): the first stage fixes targets through a challenge oracle while the public parameter $P$ is hidden, the second stage receives $P$ and must break one target. The reduction plays both stages around the forger:

+ *First stage, $P$ hidden: build the whole structure.* The reduction samples every secret itself (they are uniform after G1) and computes the entire virtual structure: all $2^h$ FORS instances, all WOTS keys of all layers, all trees up to $pkroot$. Each hash value that its hop watches, it obtains from the challenge oracle of its notion, which makes the value a target at its address. Every other hash value it obtains from the collection oracle (D4).
+ *Publish the key.* It receives $P$ and gives the forger $PK = (P, pkroot)$.
+ *Sign.* It answers every signing query from the stored structure. It knows every value, so a signature costs no oracle query.
+ *Extract.* When the forger outputs, the reduction recomputes the verification. If the event $E$ of its hop happened, the forgery contains a solution at one of its targets, for example the two different inputs at the first place where the forged values join the honest ones.

The first step is why the targets are fixed before the forger starts, and it is why WOTS needs only non-adaptive security: every node that a WOTS key will sign is computed in step 1, before anyone sees that key.

== The statement

#result("Theorem", "T6", [SPHINCS#super[+] is EU-CMA secure, tightly], src: [HK22 Theorem 3])[
  With $F, H, Tlen, Tk$ members of one collection $Th$,
  $ & InSec^("eu-cma")("SPHINCS"^+; xi, q_s) \
    & quad <= InSec^("prf")(PRF; xi, q_1) + InSec^("prf")(PRFm; xi, q_s) + InSec^("itsr")(Hm; xi, q_s) \
    & quad quad + w dot InSec^("sm-ud")(F in Th; xi, q_2) + InSec^("sm-tcr")(F in Th; xi, q_3 + q_7) + InSec^("sm-pre")(F in Th; xi, q_2) \
    & quad quad + InSec^("sm-tcr")(H in Th; xi, q_4) + InSec^("sm-tcr")(Tk in Th; xi, q_5) + InSec^("sm-tcr")(Tlen in Th; xi, q_6) \
    & quad quad + 3 dot InSec^("sm-tcr")(F in Th; xi, q_8) + InSec^("sm-dspr")(F in Th; xi, q_8), $
  with the target counts of @tab-counts.
][
  - *Goal.* EU-CMA in the standard model *for tweakable hashes*: no random oracle appears in the statement. Every term is either a PRF term, ITSR, or a multi-target THF notion whose generic bound does not grow with the target count. The only multiplicative loss is the factor $w$ on the UD term.
  - *Where the ROM hides.* For the *simple* instantiation (Construction 2, used by SPHINCS#super[+]-simple, SLH-DSA and Bonsai), the THF notions are justified only by modeling the hash as a (quantum) random oracle (@thm-gen-thf). For the robust one, only the bitmask generator is a random oracle.
  - *The signing budget lives in two terms.* $q_s$ appears only in the terms about messages, $PRFm$ and ITSR. ITSR is the term that grows with the number of signatures (@thm-gen-itsr), and it sets the budget.
  - *Determinism.* After G2, $PRFm$ is a random function: a repeated message gets a repeated $R$. The ITSR oracle samples a fresh key for each query; a reduction caches answers, and repeated digests add no coverage.
  - *Time and targets.* Every term is taken at the full time $xi$ of the forger, and the target counts are those of the whole structure, not of the signatures. @sec-reading explains both.
  - *For Bonsai.* The Lean development proves T6 for Bonsai (@sec-lean). Its game sequence adds a hop for the master key $K$ before G0, the digit hash $G$ (L8), the derived siblings, and a term for exhausted counter searches (@sec-bonsai). Each term is the advantage of an explicit adversary, for every hash family.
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
      edge(<g0>, <g1>, "->", badge(1), label-side: left),
      edge(<g1>, <g2>, "->", badge(2), label-side: left),
      edge(<g2>, <g3>, "->", badge(3), label-side: left),
      edge(<g3>, <g31>, "->", badge(4), label-side: left),
      edge(<g31>, <g32>, "->", badge(5), label-side: left),
      edge(<g32>, <g33>, "->", badge(6), label-side: left),
      edge(<g33>, <g34>, "->", badge(7), label-side: left),
      edge(<g34>, <g4>, "->", badge(8), label-side: left),
      edge(<g4>, <end>, "->", badge(9), label-side: left),
    ),
    caption: [The games of T6. Each arrow carries the badge of its hop in @fig-structure and in the table below.],
  ) <fig-hops>

  #table(
    columns: (auto, auto, 1fr, auto),
    stroke: 0.4pt + luma(190), inset: 4pt,
    table.header([], [*Hop*], [*Change: the game is lost if ...*], [*Bound by*]),
    badge(1), [G0 → G1], [WOTS and FORS secrets are uniform instead of $PRF(skseed, "ADRS")$], [PRF, $q_1$],
    badge(2), [G1 → G2], [$PRFm(skprf, dot)$ is a random function], [PRF, $q_s$],
    badge(3), [G2 → G3], [the forgery's FORS part uses only secrets already revealed at its instance], [ITSR (D10), $q_s$],
    badge(4), [G3 → G3.1], [the forgery contains a second preimage of $H$ in some tree (XMSS or FORS)], [L3, $q_4$],
    badge(5), [G3.1 → G3.2], [... of $Tk$ in a FORS public key], [L5 (a), $q_5$],
    badge(6), [G3.2 → G3.3], [... of $Tlen$ in a WOTS public key], [L4, $q_6$],
    badge(7), [G3.3 → G3.4], [... of $F$ outside WOTS (FORS leaves)], [L5 (c), $q_7$],
    badge(8), [G3.4 → G4], [the forgery contains a WOTS forgery for one of fewer than $2^(h+1)$ instances], [T2 without its PRF term, $q_2$, $q_3$],
    badge(9), [G4], [(what remains) the forger reproduced an unrevealed FORS secret], [L7, $q_8$],
  )
] <thm-main>

#figure(
  table(
    columns: (auto, auto, auto, 1fr, auto),
    stroke: 0.4pt + luma(190),
    inset: 4.5pt,
    align: (left, left, left, left, left),
    table.header([*Notion*], [*On*], [*Targets in T6*], [*Protects*], [*Generic status (quantum)*]),
    [PRF], [$PRF$], [$q_1 < 2^(h+1)(k dot 2^a + ell)$], [all WOTS and FORS secrets], [proven],
    [PRF], [$PRFm$], [$q_s$], [randomizers], [proven],
    [ITSR], [$Hm$], [$q_s$], [FORS coverage], [conjectured],
    [SM-UD ($times w$)], [$F$], [$q_2 < 2^(h+1) ell$], [hiding of unrevealed chain values], [proven],
    [SM-TCR], [$F$], [$q_3 + q_7$], [chain-step and FORS-leaf collisions], [proven],
    [SM-PRE], [$F$], [$q_2$], [chain values at signature positions], [tight bound needs a conjecture],
    [SM-TCR], [$H$], [$q_4 < k dot 2^(h+a+2)$], [Merkle collisions (XMSS and FORS)], [proven],
    [SM-TCR], [$Tk$], [$q_5 <= 2^h$], [FORS public keys], [proven],
    [SM-TCR], [$Tlen$], [$q_6 < 2^(h+1)$], [WOTS public keys], [proven],
    [$3 times$ SM-TCR + SM-DSPR], [$F$], [$q_8 <= k dot 2^(h+a)$], [unopened FORS secrets], [DSPR multi-target conjectured],
  ),
  caption: [Assumptions of the tight SPHINCS#super[+] bound (HK22 Theorem 3), with the target counts it uses. Status from HK22 Table 1.],
) <tab-assumptions>

== The hops in words <sec-hops>

Each paragraph names what the hop changes, the event on which the two games differ, the reduction that catches the event, and the targets that the reduction plants.

#let hop(n, title, body) = block(above: 1em, below: 1em, breakable: true)[
  #badge(n) #h(0.3em) *#title* \
  #body
]

#hop(1, [G0 → G1: the secrets become uniform. PRF on $skseed$.])[
  In G0 every WOTS and FORS secret is $PRF(skseed, "ADRS")$; in G1 it is an independent uniform $n$-bit string. A PRF distinguisher runs the game with its oracle in place of $PRF(skseed, dot)$ and outputs 1 if the forger wins: with the real function it plays G0, with a random function G1. The addresses of the secrets (types 5 and 6) are distinct, so a random function gives independent secrets. The distinguisher asks one query per secret of the structure, $q_1$ in all: $k dot 2^a$ per FORS instance and $ell$ per WOTS key. From here on, every reduction samples the secrets itself and knows all of them.
]

#hop(2, [G1 → G2: the randomizers become random. PRF on $skprf$.])[
  In G2 the randomizer $R$ is a random function of $("OptRand", M)$ instead of $PRFm(skprf, "OptRand", M)$. The distinguisher is the same as in hop 1, with one query per signature, $q_s$ in all. A repeated message gets the same $R$ in both games. After this hop, the digest of every signed message is computed from a uniform $R$ that the forger cannot influence.
]

#hop(3, [G2 → G3: the digest must select an unrevealed secret. ITSR of $Hm$.])[
  G3 is lost if the FORS part of the forgery consists only of secrets that earlier signatures revealed at the same instance. Such a forgery breaks no property of $F$, $H$ or $T$: the forger copies the revealed secrets with their authentication paths, and the hypertree signature from an earlier signature at that instance, which the instance determines. What it needs is a lucky digest: $Hm(R^*, PK, M^*)$ must name an instance and $k$ leaves that are all revealed. ITSR (D10) is the hardness of finding one. The ITSR adversary runs G2 with secrets it samples itself, signs with the randomizers that its ITSR oracle draws (uniform, as in G2), and outputs the $(R^*, M^*)$ of the forgery. The ITSR term has $q_s$ queries, and it is the term that grows with $q_s$: more signatures reveal more leaves. It sets the signing budget.

  After G3, the forgery contains, in some tree $t$ of its instance $I^*$, a secret $x'$ at a leaf that no signature revealed. Its value travels up the structure: from $x'$ to the leaf $F(x')$, the FORS root, the FORS public key, through the WOTS keys and trees of every layer, to the top root, which equals $pkroot$ because the signature verifies. Either the forged values join the honest structure somewhere with different inputs, or they equal the honest values everywhere, $x'$ included. Hops 4 to 8 exclude the ways to join; G4 is what remains.
]

#hop(4, [G3 → G3.1: no collision in a tree. SM-TCR of $H$.])[
  G3.1 is lost if the forgery contains an $H$-collision in a tree: a node whose recomputed value equals the honest node at the same address while its two children differ from the honest children. By L3, two authentication paths for the same leaf index that reach the same root from different values meet at a first common node, and the inputs just below it differ. The reduction plants every internal node of every XMSS tree and every FORS tree as an SM-TCR target, the address with the honest children, $q_4$ in all.
]

#hop(5, [G3.1 → G3.2: no collision at a FORS public key. SM-TCR of $Tk$.])[
  G3.2 is lost if the $k$ FORS roots recomputed from the forgery differ from the honest roots of instance $I^*$ while $Tk$ compresses them to the honest FORS public key. The reduction plants the FORS public key of every instance: $q_5 = 2^h$ targets.
]

#hop(6, [G3.2 → G3.3: no collision at a WOTS public key. SM-TCR of $Tlen$.])[
  G3.3 is lost if the $ell$ chain ends recomputed from a WOTS signature of the forgery differ from the honest chain ends while $Tlen$ compresses them to the honest WOTS public key, a leaf of an XMSS tree. The reduction plants the public key of every WOTS key: $q_6 < 2^(h+1)$ targets.
]

#hop(7, [G3.3 → G3.4: no collision at a FORS leaf. SM-TCR of $F$.])[
  G3.4 is lost if a FORS secret of the forgery differs from the honest secret at its leaf while $F$ maps it to the honest leaf. The reduction plants every FORS leaf, the address with the honest secret: $q_7$ targets.

  What can a forgery still do in G3.4? Walk it from the top root down (L4). At every layer, the recomputed tree nodes and WOTS public key equal the honest ones, since hops 4 and 6 exclude the alternatives. So either the node that the forgery's WOTS signature signs is the node that the honest WOTS key signed, and the walk descends to the layer below, or it is a different node: a WOTS forgery under an honest key. If the walk reaches the FORS public key without a WOTS forgery, hops 5, 4 and 7 force the roots, the tree nodes, the leaves and finally the secrets of the forgery to be the honest ones.
]

#hop(8, [G3.4 → G4: no WOTS forgery. T2: SM-UD, SM-TCR and SM-PRE of $F$.])[
  G4 is lost if the forgery contains a valid WOTS signature, under one of the fewer than $2^(h+1)$ honest WOTS keys, on a node other than the one that key signed. Each WOTS key of the structure signs one node, the root of the tree below it or a FORS public key, and the reduction computes that node in step 1, before the key is used. This is the non-adaptive multi-instance game $d$-EU-naCMA (D2), and T2 bounds it by three notions of $F$ (its PRF term is already spent in hop 1):
  - *SM-UD, $w$ times, $q_2$ targets.* A WOTS signature reveals, in each chain, the value at its digit. That value is an output of $F$, and UD lets the reduction replace it, one chain step at a time, by the image of a uniform value, so that a preimage challenge can stand in its place.
  - *SM-TCR, $q_3$ targets: every chain step.* The forged signature starts lower in some chain (L1: the checksum or the fixed digit sum). If its chain meets the honest chain above the revealed value, the two inputs where they meet collide.
  - *SM-PRE, $q_2$ targets: one per chain.* If the forged chain passes through the revealed value instead, its value one step earlier is a preimage of that value.

  @fig-chain draws the two cases.
]

#hop(9, [G4: an unrevealed FORS secret. L7: SM-TCR and SM-DSPR of $F$.])[
  What remains: at a FORS leaf that no signature revealed, the forger output the honest secret $x$. It inverted $F$ at a leaf whose preimage is uniform and hidden from it. This is a preimage problem, but not SM-PRE: the reduction must reveal the secrets of the leaves that signatures select, so it must know every secret, and SM-PRE hides the preimages from the reduction too. L7 plants every FORS secret as a target of SM-TCR and of SM-DSPR, where the reduction picks the input and knows it. An inverter that often returns a preimage other than $x$ breaks SM-TCR. One that returns $x$ itself more often than chance tells the leaves with a unique preimage from the others, which breaks SM-DSPR. The count of L6 gives $3 dot InSec^("sm-tcr") + InSec^("sm-dspr")$ with $q_8$ targets, all FORS secrets.
]

== Reading the bound: the time and the target counts <sec-reading>

*Every term has the full time $xi$.* $InSec^X (f; xi, p)$ is the best success, or advantage, of any adversary with time $xi$ and $p$ targets against notion $X$ for $f$. The adversary behind each term of T6 is a reduction that runs the forger once, from its first query to its output, and watches one event. It cannot run only the part of the forger that attacks $H$: the forger's queries to all the functions are interleaved, and which event happened, if any, is known only once the forgery is out. So every reduction makes all the hash queries of the forger, and its time is $xi$ plus the cost of building the structure, of order $k dot 2^(h+a)$ hash evaluations (L4); HK22 writes $xi$ for both. Two consequences:

- *The bound holds however the forger spends its time.* It makes no assumption on how the forger divides its queries between the parts of the structure. A forger that spends all its time on collisions of $H$ is covered by the $H$ term; one that spreads its time is covered by all terms together.
- *The bound is conservative once the generic bounds are substituted* (T7). Each term then becomes about $(q + 1) \/ 2^n$, with $q$ the full query count, so the sum charges every query once per term, although by O1 its one answer hits at most one target. The constant in front of $q \/ 2^n$ is about the number of terms, $w + 11$ for SPHINCS#super[+] (T7), and it costs $log_2$ of that constant in bits. Bonsai's release bounds recover most of this in the ROM: their shared-budget finish charges each query once across the target hits and once across the hidden inputs, so $c$ is about 2 (`BonsaiSpec/Security/Statements.lean`).

*The target counts count the structure, not the signatures.* The counts $q_1, ..., q_8$ depend only on the parameters; only the $PRFm$ and ITSR terms have $q_s$. The reduction fixes all its targets in the first stage of its notion, before it learns $P$. $P$ is part of $PK$, so this happens before the forger starts, and thus before anyone knows which messages the forger will ask to sign, and with them which instances and leaves the signatures will use: those come from $Hm(R, PK, M)$ (O2). A reduction that planted targets only where signatures will land would have to guess those places and lose a factor in the number of instances. So it plants a target at every place: every node of the virtual structure. It must compute every node anyway, because $pkroot$ depends on all of them. The large counts cost nothing: with distinct tweaks, the generic bounds of SM-TCR and SM-UD do not depend on the number of targets (O1, B1, B4), and those of SM-PRE and SM-DSPR do not either under the conjecture of B5. The two terms with $q_s$ are those where the game, not the reduction, creates the challenges: one PRF query per signature, and for ITSR the secrets that the signatures reveal.

#block(breakable: false)[
#figure(
  table(
    columns: (auto, auto, 1fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Count*], [*Bound*], [*What is counted*]),
    [$q_1$], [$< 2^(h+1)(k dot 2^a + ell)$], [PRF calls: $k dot 2^(h+a)$ FORS secrets plus $ell$ secrets per WOTS instance],
    [$q_2$], [$< 2^(h+1) ell$], [WOTS chains: one UD / PRE target per chain per instance],
    [$q_3$], [$< 2^(h+1) ell w$], [WOTS chain steps as TCR targets],
    [$q_4$], [$< k dot 2^(h+a+2)$], [internal nodes of all XMSS and FORS trees],
    [$q_5$], [$<= 2^h$], [FORS public keys (one per instance)],
    [$q_6$], [$< 2^(h+1)$], [WOTS public keys (one per instance)],
    [$q_7$], [$< k dot 2^(h+a+1)$], [FORS leaves. HK22’s eq. (10) uses the sharper $k dot 2^(h+a)$],
    [$q_8$], [$<= k dot 2^(h+a)$], [FORS secrets planted for L7],
  ),
  caption: [Target counts of T6. The number of WOTS instances is $sum_(j=0)^(d-1) 2^(h - j h') < 2^(h+1)$.],
) <tab-counts>
]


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
]


*Walking the figure.* There are four independent strands, one per way a forgery can succeed, plus two bookkeeping hops:

+ *Key material* (left): replace $PRF$ and $PRFm$ by random functions. After this every secret is uniform and every randomizer is fresh.
+ *Message to FORS positions* (ITSR): the forgery's digest must select at least one FORS secret that no signature revealed. Otherwise the forger has broken ITSR.
+ *Structure* (L3, L4 and the TCR assumptions on $H$, $Tlen$, $Tk$, $F$): walk the forgery's authentication data from the top root downwards. Wherever the forged computation and the honest one first agree, the inputs just below that point are a collision under a tweak the reduction planted as a target. If no collision occurs anywhere, the forgery either contains a WOTS forgery for some instance, or reproduces the honest FORS leaf at an unrevealed position.
+ *One-time signatures* (T1, T2): a WOTS forgery gives, in some chain, an earlier position than the honest signature revealed. Its chain either collides with the honest chain (TCR) or passes through the revealed value (PRE); UD is needed so that a PRE challenge can be planted where the honest value sits.
+ *FORS secrets* (L6, L7): the forger reproduced the honest leaf at an unrevealed position without a collision, so it found a preimage of a leaf whose preimage the reduction must itself know. DSPR together with TCR bounds this.

The sections after this one follow the figure bottom-up: the notions (@sec-assumptions), WOTS (@sec-wots), the trees (@sec-trees), FORS (@sec-fors), and the generic bounds that turn T6 into bits (@sec-generic). The dashed line in @fig-roadmap marks where the random oracle enters: nothing above it uses one.


// ==========================================================================
= The assumptions, formally <sec-assumptions>

== Security games for signatures

#defn("D1", [EU-CMA], src: [HK22 Def. 15; BDGHMS23 Fig. 15])[
  For $Sigma = ("Kg", "Sign", Vf)$ and an adversary $cal(A)$ making $q_s$ classical signing queries $M_1, ..., M_(q_s)$:
  $ Succ^("eu-cma")_(Sigma, q_s)(cal(A)) = Pr[("sk", "pk") <- "Kg"(); (M^*, sigma^*) <- cal(A)^("Sign"("sk", dot))("pk") : Vf("pk", M^*, sigma^*) = 1 and M^* in.not {M_i}]. $
  $InSec^("eu-cma")(Sigma; xi, q_s)$ is the maximum over adversaries running in time $xi$.
][
  - Signing queries stay classical even for quantum adversaries: the signer is an honest classical device. Quantum access applies only to public functions.
  - Time is counted in hash evaluations throughout. The adversary's own hash queries are what the generic bounds of @sec-generic count.
]

#defn("D2", [EU-naCMA and $d$-EU-naCMA], src: [HK22 Def. 8 and §6; BDGHMS23 Fig. 11--12])[
  *One instance.* $cal(A)_1$ outputs messages $M_1, ..., M_q$ *before* it sees the public key; it then receives $"pk"$ and the signatures and must forge on a fresh message. For one-time schemes $q = 1$.

  *$d$ instances.* One public seed $"Seed"$ is sampled and kept hidden during the first stage. $cal(A)_1$ has a signing oracle that takes $(M, "ADRS")$, generates a fresh WOTS-TW key pair at prefix $"ADRS"$, and returns $(sigma, M, "pk"')$ where $"pk"'$ omits the seed. $cal(A)_1$ also has the collection oracle $Th_lambda("Seed", dot, dot)$. Then $cal(A)_2$ gets $"Seed"$ and outputs $(M^*, sigma^*, j)$. It wins if
  $ Vf("pk"_j, sigma^*, M^*) = 1 and M^* != M_j and DIST({"ADRS"_i}) and {"ADRS"_i} inter {"adrs"(T) : T "queried to" Th_lambda} = emptyset. $
][
  - The decisive restriction is the order: the message of each instance is fixed before its public key exists. A reduction may therefore build the public key *around* the signature, which is what makes the WOTS proof tight (@sec-wots).
  - The notion is enough for SPHINCS#super[+] because WOTS signs only tree roots and FORS public keys, which the signer computes. It would be too weak for a scheme in which the adversary influences what WOTS signs.
]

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
  - A chain value inside WOTS is an *output of $F$*, not a uniform string. UD says the two look alike, which lets a proof treat an intermediate chain value as a fresh uniform input.
  - It is a decisional notion, so its generic quantum bound has the shape $q \/ 2^(n\/2)$ rather than $q^2 \/ 2^n$ (@thm-gen-ud). Both reach 1 at $q approx 2^(n\/2)$.
]

#defn("D8", [SM-DSPR: decisional second-preimage resistance], src: [HK22 Def. 5--6; BH19])[
  The second-preimage-exists predicate is $SP_(P,T)(x) = [abs(Th_(P,T)^(-1)(Th_(P,T)(x))) >= 2]$. $cal(A)_1$ makes $p$ queries $(T_i, M_i)$ to $Th(P, dot, dot)$, then $cal(A)_2$ outputs $(j, b)$.
  $ "succ" = Pr[SP_(P, T_j)(M_j) = b and DIST], quad "triv" = Pr[SP_(P, T_j)(M_j) = 1 and DIST], $
  $ Adv^("sm-dspr")_(Th, p)(cal(A)) = max{0, "succ" - "triv"}. $
][
  - For a random length-preserving function, about $1\/e$ of all inputs have no second preimage, so "always answer 1" is right with probability about $1 - 1\/e$. Advantage is measured against that trivial strategy.
  - DSPR does not require that every image have two preimages, which is false for a random function. It requires only that nobody can *tell* which inputs have a second preimage.
]

== Keyed-hash notions

#defn("D9", [PRF], src: [HK22 Def. 13; BDGHMS23 Fig. 3--4])[
  For $F : cal(K) times cal(M) -> cal(N)$,
  $ Adv^("prf")_(F, q)(cal(A)) = abs( Pr_(S getsr cal(K))[cal(A)^(F(S, dot)) = 1] - Pr_(G getsr cal(N)^cal(M))[cal(A)^(G(dot)) = 1] ), $
  with $q$ classical queries.
][
  - Used twice in SPHINCS#super[+]: $PRF$ on $skseed$ and $PRFm$ on $skprf$.
  - A PRF hop is a "free" first step only if the scheme never queries the PRF on the same input twice for different purposes. Address uniqueness gives this for $PRF$; for $PRFm$ repeated queries return the same value in both worlds.
]

#defn("D10", [ITSR: interleaved target subset resilience], src: [R3.1 §9.1; HK22 Def. 11])[
  *Selection.* An $m$-bit digest, $m = k a + h$, is $"md" || "idx"$ (@sec-structure). Its $h$ bits $"idx"$ are the instance index $I$, and $"md"$ splits into $k$ indices $J_1, ..., J_k$ of $a$ bits. The digest *selects* the $k$ FORS secrets
  $ MAP_(h,k,a)("md" || "idx") = {(I, 1, J_1), ..., (I, k, J_k)} subset.eq [0, 2^h) times [1, k] times [0, 2^a), $
  the leaf $J_t$ of tree $t$ in instance $I$. For a keyed $H : cal(K) times {0,1}^alpha -> {0,1}^m$, let $G(K, M) = MAP_(h,k,a)(H(K, M))$ be the set that the key $K$ and the message $M$ select.

  *Game.* The oracle $O$, on a message $M_i$, samples a fresh key $K_i getsr cal(K)$ and returns it; the adversary computes $G(K_i, M_i)$ itself. After $q$ queries the adversary outputs a key and a message, and wins if the pair is new and every secret it selects was selected by a query:
  $ Succ^("itsr")_(H, q)(cal(A)) = Pr[(K, M) <- cal(A)^(O(dot)) : (K, M) in.not {(K_j, M_j)}_(j <= q) and G(K, M) subset.eq union.big_(j=1)^q G(K_j, M_j)]. $
][
  - *In SPHINCS#super[+]*, the key is the randomizer $R$, the message is $(pkseed, pkroot, M)$, and $G(K_j, M_j)$ is the set of FORS secrets that signature $j$ reveals. A win is a new randomized message whose FORS signature can be assembled from revealed secrets alone. The fresh uniform $K_i$ of the oracle is the randomizer of G2, where $PRFm$ is a random function: the forger cannot choose the randomizers of its signing queries, but it chooses the randomizer of its forgery freely.
  - *A picture.* Think of $2^h$ boards, the instances, each with $k$ columns of $2^a$ cells. Each signature paints one cell in every column of one board; a uniform digest chooses the board and the cells. The adversary wins with a new digest whose board has, in every column, the selected cell already painted.
  - *Interleaved.* The painted cells may come from different signatures, tree 1 from one and tree 2 from another, but they must lie on the board $I$ of the new digest. Cells painted on other boards do not count. $Hm$ computes the instance together with the leaves (@thm-o2). In the multi-target TSR of earlier work the adversary chose $I$ and could search all $2^h$ boards.
  - *Lottery tickets.* The adversary may evaluate $G$ on any $(K, M)$; such evaluations paint nothing. For a random $H$, each evaluation is one ticket that wins with the probability that a fresh digest lands on painted cells only, which gives the factor $(q_("hash") + 1)$ of @thm-gen-itsr. That probability grows with the number $q$ of signatures, so ITSR is a statement about a signing budget, not only about the hash.
  - *Freshness.* The pair $(K, M)$ must be new; the message alone may repeat. An EU-CMA forgery has a new message, so its pair is new, and ITSR asks for more than the proof needs.
  - *Bonsai* (`itsr`, `itsrOracle` and `Covered` in `BonsaiSpec/Security/Notions.lean`): the instance is the 32-bit position and $k = 18$, $a = 10$. The oracle draws randomizers until the key mode accepts the position of the digest, as a regular signer grinds its randomizer, and the message is the message with its context $M'$.
] <def-itsr>

#defn("D11", [Distinct-function notions for keyed hashes: DM-SPR, DM-DSPR, DM-PRE, DM-UD], src: [R3.1 eq. (16); HK22 App. C])[
  Same as D5--D8 but for a keyed $H : cal(K) times {0,1}^alpha -> {0,1}^n$: $cal(A)_1$ chooses $p$ *distinct keys* $K_i$, the game samples $M_i getsr {0,1}^alpha$, and $cal(A)_2$ receives $(K_i, M_i)$ (SPR, DSPR) or $(K_i, H(K_i, M_i))$ (PRE), or distinguishes $H(K_i, M_i)$ from uniform (UD). For example,
  $ Succ^("dm-spr")_(H, p)(cal(A)) = Pr[{K_i} <- cal(A)_1(); M_i getsr {0,1}^alpha; (j, M') <- cal(A)_2({(K_i, M_i)}) : M' != M_j and H(K_j, M') = H(K_j, M_j) and DIST({K_i})]. $
][
  - "Distinct function" (R3.1’s pq-dm-spr) differs from "multi-function" only in who picks the keys: here the adversary, there the game. For random functions they coincide.
  - These are the assumptions on the *underlying* keyed hash when a tweakable hash is built from one (robust construction, @thm-gen-thf).
]

@tab-assumptions in @sec-main lists what the tight proof assumes of each primitive, with the number of targets of each notion.


// ==========================================================================
= One-time signatures: WOTS-TW <sec-wots>

WOTS-TW is the Winternitz scheme of SPHINCS#super[+] written with tweakable hashes. With chain tweaks $T_(i,j)$ (chain $i$, step $j$), the chaining function is
$ c^(j, 0)(x, i) = x, quad c^(j, k)(x, i) = Th(P, T_(i, j+k-1), c^(j, k-1)(x, i)). $
Secret elements are $"sk"_i = PRF(S, T_(i,0))$, public elements are $"pk"_i = c^(0, w-1)("sk"_i, i)$. A message $M$ is written in base $w$ as $ell_1$ digits, the checksum $C = sum_i (w - 1 - M_i)$ adds $ell_2$ digits, and $B = (b_1, ..., b_ell) = M || C$. The signature is $sigma_i = c^(0, b_i)("sk"_i, i)$; verification checks $"pk"_i = c^(b_i, w-1-b_i)(sigma_i, i)$.

#result("Lemma", "L1", [The encoding is an antichain], src: [HK22 §3; BDGHMS23 §4 (abstract property)])[
  For $M != M'$ with encodings $B, B'$, there is an $i$ with $b'_i < b_i$.
][
  - This is the entire combinatorial content of the checksum. The WOTS theorem holds for *any* encoding with this property, so the property is all that must be checked for a concrete checksum. Equivalently: the image of the encoding is an antichain under the componentwise order.
  - The property is what turns "the forger revealed a different message" into "the forger had to walk *backwards* in some chain". All later extraction starts from such an $i$.
  - A new encoding must be checked against this property. WOTS+C (@sec-bonsai) satisfies it on distinct digit vectors by having a constant digit sum.
][
  If some message digit of $M'$ is smaller, done. Otherwise $M'_i >= M_i$ for all message digits with at least one strict, so $sum M' > sum M$ and $C' < C$. Both checksums use $ell_2$ big-endian base-$w$ digits ($ell_2$ is chosen so that $ell_1(w-1)$ fits), so the first checksum digit where they differ is smaller in $C'$.
]

#result("Lemma", "L2", [Chain composition], src: [BDGHMS23 §2])[
  $c^(s+i, j)(c^(s, i)(x)) = c^(s, i+j)(x)$.
][
  Trivial by induction, but it is the equality that lets a proof compute a public key by *finishing chains from the signature* instead of from the secret key. A game hop that makes this rewrite costs nothing.
][]

#result("Theorem", "T1", [WOTS-TW is one-time EU-naCMA secure], src: [HK22 Theorem 1])[
  Let $Th : cal(P) times cal(T) times {0,1}^n -> {0,1}^n$ be SM-TCR, SM-PRE and SM-UD, and $PRF$ a PRF. With $tilde(t) = t + ell w$,
  $ & InSec^("eu-nacma")("WOTS-TW"; t, 1) \
    & quad <= InSec^("prf")(PRF; tilde(t), ell) + InSec^("sm-tcr")(Th; tilde(t), ell w) + InSec^("sm-pre")(Th; tilde(t), ell) + w dot InSec^("sm-ud")(Th; tilde(t), ell). $
][
  - *Goal.* The WOTS step of the tight proof. It is tight: the reduction never guesses where the forger will deviate, so it loses no guessing factor.
  - *Why non-adaptive is the key.* The reduction sees $M$ before it must publish $"pk"$. It can therefore place challenges *at the signature positions* $b_i$ and compute $"pk"$ forward from them. Under adaptive CMA, $"pk"$ would have to exist before $M$ and the reduction would have to guess where to plant challenges.
  - *Why UD.* A preimage challenge (D6) is $Th(P, T, x)$ for *uniform* $x$. The honest value at position $b_i$ is $Th(P, T_(i, b_i - 1), c^(0, b_i - 1)("sk"_i))$, whose input is an output of earlier chain steps. UD hybrids replace that input by a uniform one so the PRE challenge has the right distribution.
  - *Where $w$ comes from.* One SM-UD hop per chain step removed, at most $w$ of them (BDGHMS23 count them exactly: $w - 2$ hybrids).
  - *Caveat.* The time $tilde(t)$ includes building the public key, $ell dot w$ hash calls. Each challenge is planted at a distinct tweak, so the DIST predicate of every notion holds by address uniqueness.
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

  - *G1 → G2* (PRF, $ell$ queries): secrets become uniform. Inputs $T_(i,0)$ are distinct, so outputs are independent.
  - *G2 → G3* (UD, factor $w$): answer the query with $sigma_i = Th(P, T_(i, b_i - 1), u_i)$ for fresh uniform $u_i$ ($sigma_i = u_i$ if $b_i = 0$) and finish the chains to get $"pk"$. Hybrid $H_k$ applies $b_i - 1 - k$ steps to a uniform value; adjacent hybrids differ by one layer of $ell$ UD challenges at tweaks $T_(i, k)$. The seed is requested from the UD challenger only after the challenges, matching the two-stage game.
  - *G3 → G4* (TCR, $ell dot w$ targets): lose if some $i$ has $b'_i < b_i$ and $c^(b'_i, b_i - b'_i)(sigma'_i) != sigma_i$. The reduction obtains $sigma_i$ and every later chain value through the SM-TCR oracle, so each step from $b_i$ to $w - 1$ is a target. Both chains end at $"pk"_i$ but differ at $b_i$, so by pigeonhole the first step where they agree is a collision at a planted target.
  - *G4* (PRE, $ell$ targets): by L1 some $i$ has $b'_i < b_i$, and G4 excludes the collision case, so the forged chain reaches $sigma_i$ exactly. The reduction planted $sigma_i$ as an SM-PRE challenge at tweak $T_(i, b_i - 1)$; the forged chain value one step earlier is the preimage.
] <thm-w1>

#result("Theorem", "T2", [Many WOTS-TW instances under one seed], src: [HK22 Theorem 2])[
  For $F = Th_1$ an SM-TCR, SM-PRE and SM-UD member of a collection, and $tilde(t) = t + d ell w$,
  $ & InSec^(d"-eu-nacma")("WOTS-TW"; t, d) \
    & quad < InSec^("prf")(PRF; tilde(t), d ell) + InSec^("sm-tcr")(F in Th; tilde(t), d ell w) \
    & quad quad + InSec^("sm-pre")(F in Th; tilde(t), d ell) + w dot InSec^("sm-ud")(F in Th; tilde(t), d ell). $
][
  - *Goal.* SPHINCS#super[+] has fewer than $2^(h+1)$ WOTS instances (one per hypertree leaf at every layer: $sum_j 2^(h - j h') < 2^(h+1)$), all under one public seed. The bound has *no factor $d$*: only the target counts grow, and the generic bounds of @sec-generic do not depend on the target count when tweaks are distinct (O1).
  - *Why it fits SPHINCS#super[+].* A WOTS instance at layer $j$ signs the root of the tree below it (or a FORS public key at layer 0). The reduction computes that root itself, so it can issue the signing query before it needs the instance's public key, exactly as D2 requires.
  - *Caveats.* One signing query per address (one-time). Instance prefixes are distinct, and the adversary never queries the collection oracle on an instance's tweaks. Inside T6 the PRF term is already spent in G0 → G1 and is not counted twice.
][
  The hops of T1, run in parallel on $d$ disjoint sets of challenges, one set per prefix. The single difference: in T1 the reduction asks for the seed to finish chains, but here more signing queries may follow, so it finishes chains and builds public keys with the collection oracle $Th_lambda$ and receives the seed only after the last query.
]

// ==========================================================================
= Merkle trees and the hypertree <sec-trees>

#result("Lemma", "L3", [Merkle path extraction], src: [HK22 §7.2 (G3.1); BDGHMS23 §5 (case $not E_F and not E_P$)])[
  Let two authentication paths with the *same leaf index* $i$ fold leaves $L != L'$ (or the same leaf with different siblings) to the same root, using $H$ at the tweak of each tree position. Then there is a height $j$ at which the two computed nodes are equal while their $(2n)$-bit child pairs differ. These child pairs are an $H$-collision at the tweak of node $(j, i >> j)$.
][
  - *Goal.* The tree layer costs exactly one SM-TCR term for $H$, whatever the number of trees and layers.
  - *Why the index must agree.* The tweak names the tree position, so a path for a different index uses different tweaks and does not collide with the honest path. In SPHINCS#super[+] the index is not the forger's choice: it is the position $I$ from $Hm$, split across layers.
  - *Planting.* The reduction obtains every honest internal node through the SM-TCR oracle, querying $(T_("node"), "left" || "right")$. This plants all internal nodes of all trees as targets: $q_4 < k dot 2^(h+a+2)$ in T6 counts the FORS trees as well (HK22 G3.1).
][
  Deterministic. Walk from the leaves upwards. The two computed values differ at height 0 and agree at the root, so there is a first height $j$ where they agree. Just below it the inputs differ (the computed child differs, or the sibling differs), the tweak is the same, and the outputs agree.
]

#result("Lemma", "L4", [Hypertree extraction], src: [HK22 §7.2 (G3.1--G3.3, G3.4→G4); BDGHMS23 §5 (events $E_F$, $E_P$)])[
  Let a signature verify against $pkroot$ at position $I$, and let $V^*$ be the FORS public key the verifier computes. Either $V^*$ equals the honest FORS public key at $I$, or one of the following holds at some layer: an $H$-collision on a tree path (L3), a $Tlen$-collision between a forged and an honest WOTS public key, or a WOTS forgery: a valid WOTS signature on a node different from the one the honest instance signed, under the honest WOTS public key.
][
  - *Goal.* Reduce the whole hypertree to three tagged events, each with its own assumption.
  - *Caveat.* The WOTS forgery case is a forgery *in the sense of D2*: the honest instance signed a signer-determined node before its public key was fixed. This is what makes T2 applicable inside T6, and why the reduction must build the entire virtual structure up front (all $2^h$ FORS instances and fewer than $2^(h+1)$ WOTS instances). The reduction's running time is therefore of order $k dot 2^(h+a)$ hash calls. The bound is tight in success probability; the reduction is not polynomial in $h$.
][
  Induct from the top layer down. At the top, the computed root equals $pkroot$. At layer $j$: if the computed leaf differs from the honest leaf at the same index, L3 gives an $H$-collision. Otherwise the leaves agree; if the computed WOTS public keys differ, they collide under $Tlen$ at the leaf tweak; if they agree, then either the signed node equals the honest node (descend to the next layer with it) or the forger produced a WOTS signature on a new node under the honest key. At the bottom, the signed node is $V^*$.
]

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
  - *Goal.* Bound the last game, in which the forger reproduces an unrevealed FORS secret, by standard notions.
  - *Why not SM-PRE.* The reduction must hand out the FORS secrets that signatures reveal, so it must know every secret. SM-PRE hides them from the reduction too. Planting each secret as an SM-TCR / SM-DSPR target (where the reduction picks the uniform input) keeps them openable.
  - *Caveat.* HK22 refers to the 2019 SPHINCS#super[+] paper (BHK+19, Claim 23) for the full argument; L7 is proven in Lean (`Roadmap.L7.openPreAdvantage_le`). The factor 3 and the DSPR term are those of L6.
][
  Plant every FORS secret $x$ (uniform after G1) as a target $(T, x)$ of both games, where $T$ is its FORS-leaf tweak; build the leaves from the oracle answers. In G4 the forger returns, at an unrevealed position, some $x'$ with $F(T, x') = F(T, x)$. If $x' != x$, that is an SM-TCR solution. Otherwise the forger found the planted preimage itself; the accounting of L6, applied to the $q_8$ planted targets, bounds this by DSPR plus TCR.
] <lem-fs>

// ==========================================================================
= Generic security of the assumptions <sec-generic>

T6 turns a forger into an attack on one of the notions. To get bits of security, each notion is bounded for an *idealized* hash (random function, classical or quantum queries). These bounds are where "number of targets does not matter" becomes true.

#figure(
  generic-figure,
  caption: [T6 term by term, and how T7 bounds each term for an ideal hash. Orange: the eleven terms of T6, each at the full time $xi$ of the forger and with its target count (@tab-counts). Green: the generic bound of each notion; a dotted arrow shows which terms it instantiates. Gray: the query-complexity facts behind each generic bound, with their concrete bounds. Left of the dashed line everything holds for any hash; right of it the hash is modeled as a (quantum) random oracle (B6). Substituting the green bounds into the orange terms is T7.],
) <fig-generic>

#result("Generic bound", "B1", [SM-TCR (and DM-SPR) of a random tweakable hash], src: [R3.1 §9.3.1; HK22 Lemma 5, App. E])[
  Classically, any $q$-query adversary succeeds with probability $(q+1)\/2^n$, *for any number of targets*. Quantumly, with $q$ quantum queries,
  $ Succ^("sm-tcr")_(Th, p)(cal(A)) <= (32 (q + 1/2)^2) / 2^n + (16 q^2) / abs(cal(P)). $
][
  - The independence from $p$ is O1 made formal. It requires DIST.
  - The second term is the price of letting $cal(A)_1$ query the hash (quantumly) *before* it learns $P$: it could have queried at the right $P$ by luck. So $abs(cal(P))$, the public-seed space, must be about as large as $2^n$.
  - HK22’s version removes a restriction of the earlier SPHINCS#super[+] analysis, which did not give $cal(A)_1$ quantum access.
][
  *Hop (Lemma 4):* answer challenge queries with an independent random $g$ and reprogram $Th(P, dot, dot) := g$ only after the first stage. Telling this apart means having queried $Th$ at the secret $P$: distinguishing the point function $f_P$ from $0$ costs $4 q^2 \/ abs(cal(P))$ with $2q$ queries. *Embedding:* in the reprogrammed game, define $g(T_i, dot)$ to hit the target digest $"MD"_i$ exactly on the marked inputs of a function $f$ drawn with mark probability $lambda = 2^(-n)$, and to avoid it elsewhere. A collision with target $i$ is then a marked input, and Avg-Search gives $8 dot 2^(-n)(2q + 1)^2$.
]

#result("Generic bound", "B2", [PRF], src: [R3.1 §9.3.2; HK22 Table 1, App. F.2])[
  Exhaustive key search: classically $(q + 1)\/2^n$ for an $n$-bit key. R3.1 states $Theta((q+1)^2 \/ 2^n)$ quantumly (Grover on the key); HK22’s table lists the distinguishing bound $Theta(q\/2^(n\/2))$ of XY19.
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

#result("Theorem", "T7", [Security level of a parameter set], src: [HK22 Theorem 3, §8 and Table 1; R3.1 §9.3.4])[
  Substitute the generic bounds B1--B5 into T6, with every term of the forger's $q_("hash")$ hash queries. Each THF term and each PRF term has the classical generic value $(q_("hash") + 1)\/2^n$, and ITSR has the value of B3. For classical adversaries this gives about
  $ InSec^("eu-cma")("SPHINCS"^+; q_("hash")) <= (w + 11) (q_("hash") + 1)/2^n + (q_("hash") + 1) sum_gamma (1 - (1 - 2^(-a))^gamma)^k binom(q_s, gamma) (1 - 1/2^h)^(q_s - gamma) 1/2^(h gamma), $
  and the analogous quantum expression with $(q_("hash") + 1)^2$. The bit security is the $log_2 q_("hash")$ at which the bound reaches 1.
][
  - *Where the random oracle enters.* T6 and every result below it in @fig-roadmap are standard-model statements: they bound a forger by the advantages against the orange notions, whatever the hash is. The (Q)ROM is used only to bound those notions for an ideal hash (B1--B6), so T7 is the first place it appears on the SPHINCS#super[+] path.
  - *What T7 needs.* One concrete bound per term of T6, evaluated at the parameters $n, h, d, a, k, w$ and the budget $q_s$:
    - the PRF terms (B2);
    - ITSR (B3), the only term that depends on $q_s$;
    - SM-UD (B4), multiplied by $w$;
    - SM-TCR for $F$, $H$, $Tk$ and $Tlen$ (B1);
    - SM-PRE and SM-DSPR (B5).

    B6 states the modelling step that lets B1--B5 apply to a concrete hash. Quantumly, B3 and the multi-target part of B5 are conjectures, so T7 is a proven bound only in the classical ROM.
  - *The constant.* The $w + 11$ comes from 2 PRF terms, $w$ UD, TCR and PRE of $F$, TCR of $H$, $Tk$, $Tlen$, $3 times$ TCR and DSPR of $F$. That is a loss of $log_2(w + 11)$ bits against $n$, about 4.8 for $w = 16$. (This count is not in the sources, and the classical constant of the UD term is only known up to $O(dot)$.)
  - Published bit-security claims usually ignore such constants. A mechanized bound should compute them (Bonsai's plan item NUM3).
  - *For Bonsai.* With Bonsai's terms at $n = 160$, the classical bound is about $c dot q \/ 2^160$, with $c = 161\/8$ for custody keys and $85\/4$ for regular keys: about 155.67 and 155.59 bits (@fig-finishes). The development does not prove T7 for Bonsai, since it needs B1--B5 for BLAKE2. The release theorems T8 and T9 bound the same events directly in the random-oracle model (@sec-finishes).
][]

// ==========================================================================
= Where Bonsai bends the roadmap <sec-bonsai>

Bonsai follows T6 with a few choices, which the first part of this section lists: some only instantiate parameters of SPHINCS#super[+], others change the construction. The second part turns the game sequence into numbers: the two finishes of the Lean development, T8 and T9 (@sec-finishes).

== The changes

The figure of @sec-roadmap applies to Bonsai node by node. @tab-bonsai lists Bonsai's choices in two groups. *Instantiations* only set values that SPHINCS#super[+] leaves open; the proof is unchanged and its numbers move. *Deviations* change the construction, and each adds a step or a term to the proof. Each row names the node it affects.

#defn("D14", [S-TCR(Prop)], src: [SPX+C Def. C.1])[
  As SM-TCR, but on query $(T_i, M_i)$ the oracle returns $(Th(P, T_i, M_i || j_i), j_i)$ for some counter $j_i$ with $"Prop"(Th(P, T_i, M_i || j_i)) = 1$. The adversary wins with $(i, M, j)$, $M != M_i$, $Th(P, T_i, M || j) = Th(P, T_i, M_i || j_i)$, under DIST.
][
  Needed because the signer queries one tweak with many counters while searching, which SM-TCR forbids. Generic bound as B1: $32(q + 1/2)^2\/2^n + 16 q^2\/abs(cal(P))$ (SPX+C Lemma E.4).
]

#result("Lemma", "L8", [SPHINCS#super[+]C: WOTS+C adds one term], src: [SPX+C Theorems C.2, D.1, 5.2])[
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
    table.header([*Bonsai choice*], [*Node*], [*What it asks of the proof*]),
    table.cell(colspan: 3, fill: luma(240))[*Instantiations.* Values chosen inside SPHINCS#super[+]; the proof is unchanged, only its numbers move.],
    [Heights 16, 8, 8 ($h = 32$, $d = 3$)], [@tab-counts], [Only the target counts. T6 does not need equal heights; there are fewer than $2^33$ WOTS keys],
    [Budget $2^21$ (regular), $2^28$ (custody)], [B3], [The value of $q_s$ in the ITSR sum (for regular keys, with the live positions)],
    [One public seed per key], [O1], [As in SLH-DSA. The bounds are for one key; two keys under one seed would share their targets],
    [Simple instantiation, BLAKE2, truncated to $n = 160$], [B6], [All THF notions hold only in the ROM, with generic bounds at $n = 160$ and $abs(cal(P)) = 2^160$. Below the ROM, the hash rule restricts BLAKE2s to one compression after the seed block (@sec-icm)],
    table.cell(colspan: 3, fill: luma(240))[*Deviations.* Changes of the construction; each adds a step or a term to the proof.],
    [WOTS+C, $w = 8$, 53 chains, sum 232, leading bit zero], [T1, T2 → L8], [L1 for the fixed-sum slice; acceptance probability; S-TCR(+C) term with Prop = (leading bit zero, sum 232)],
    [Smallest qualifying counter], [D2, D14], [Each one-time key signs one node with one digit set. This is the one-query-per-address condition of D2, which no verifier can check],
    [Digit hash $G$ shares type 0 and words (leaf, 0, 0) with chain step 0 of $F$], [D4 (collection oracle)], [D4 forbids one tweak in both the challenge and the collection oracle. The tweak of $G$ includes its role ($G$ has a BLAKE2s personalization and an input layout of its own)],
    [Key derivation from $K$, mode and $"BLAKE2b"(P)$], [before G0], [One extra PRF hop],
    [Two-stage digest $D(I(dot))$, 212 bits], [ITSR (B3)], [ITSR for a composed function: ideal bound plus an $I$-collision term],
    [Regular keys grind $R$ until $J$ is live], [G1 → G2, ITSR], [The ITSR oracle's key is no longer uniform: it is the first live candidate. Rejection sampling keeps $J$ uniform on live positions; a forgery at a non-live position has no revealed secrets],
    [Derived right siblings from $skprf$ (regular keys)], [L3, L4], [New PRF hop; a forged path through a pruned subtree must produce the derived sibling value under $H$ at its own address (a preimage-type event with uniform target). No SPHINCS#super[+] counterpart],
  ),
  caption: [Bonsai's choices mapped to the nodes of the roadmap: instantiations first, then deviations.],
) <tab-bonsai>

== From the game sequence to a number <sec-finishes>

T6 says what a forger must break; it does not say how many bits of security a parameter set has. For that, every term must become a number. T7 does it by substituting generic bounds into the terms. The Lean development proves T6 for Bonsai (@sec-lean), but not the generic bounds. It finishes the argument in the random-oracle model in two ways, the second more economical than the first. The game sequence is the same in both; what changes is the bookkeeping. This section builds that bookkeeping up one step at a time.

*The currency: hash queries.* In the random-oracle model, a hash query is the only way a forger learns anything about the hash. A query at a new point gets a fresh, uniform 160-bit answer. Every bad event of the game sequence comes down to one lucky query, in one of two ways:

- *its answer* lands on a value that was fixed before: the answer equals an honest node at the same address (a collision), or the digest it returns selects only revealed FORS secrets (a covered digest);
- *its input* names a value that the forger was never shown, such as an unrevealed FORS secret, a chain value below a revealed one, or a key (a guess).

For one bad event, one query is lucky with probability at most $2^(-160)$. The query has one point, and at that point at most one value is waiting to be hit or guessed. Call $q$ the number of hash queries of the forger: the $xi$ of T6, counted in queries.

*Paying for a query.* A proof splits a forgery into bad events $E_1, ..., E_m$ and bounds each one on its own. For one event, each of the $q$ queries is lucky with probability at most $2^(-160)$, so $Pr[E_i] <= q \/ 2^160$: a union bound over the queries. Adding the events gives
$ Pr["forgery"] <= Pr[E_1] + dots.c + Pr[E_m] <= m dot q / 2^160. $
In this sum every query appears $m$ times, once in the bound of each event, and each time it contributes its $2^(-160)$. The proof *pays* for the query $m$ times. Every bound of this section has this form, $c dot q \/ 2^160$, where $c$ is the number of times the proof pays for each query. Two of the three quantities are fixed: the price $2^(-160)$ by the 160-bit outputs, and the number $q$ of queries by the forger. A proof controls only how often it pays. That is why the finishes differ only in $c$.

*Why paying more than once is wasteful.* Paying for a query $m$ times assumes that it could cause each of the $m$ events, with probability $2^(-160)$ each. Often it cannot. Suppose the events wait for values at different points, as different addresses make them. A query has one point, so it can cause only the event that waits at that point. Think of lotteries with tickets of different colors: a red ticket can win only the red lottery. Then the probability that *some* event happens is at most $q \/ 2^160$, so $c = 1$, however many events there are. A proof collects this saving only if it shows that the events do not compete for the same query. Both finishes show it for the events that wait for a guess. T9 also shows it for the events that wait for an answer. Some events do compete. A query whose input is a hidden value can also be a query whose answer hits a target, and such a query must be paid for twice.

*From $c$ to bits.* A forger that wants to succeed with probability close to 1 needs $c dot q \/ 2^160 approx 1$, that is $q approx 2^160 \/ c$ queries. So the security level is $160 - log_2 c$ bits, and each doubling of $c$ costs one bit. The lower-order term $eta$ of the theorems below stays under $2^(-160)$ and does not change this count. The question of this section is how many times each finish pays for one query.

*Step 0. T7: each query paid for once per term.* T6 is a sum of advantages, one per hop and notion. A generic bound for each notion turns each term into about $q \/ 2^160$ (@fig-generic), and the sum is T7. Each term is a separate experiment with its own copy of the forger, so each pays for all $q$ queries. Inside one term the number of targets does not matter (O1), but nothing is shared across terms. The weights of the terms add up to $c = 161\/8 approx 20$ for custody keys: about 4.3 bits below 160. For Bonsai, T7 needs B1--B5 for BLAKE2, which the development does not prove; @fig-finishes shows its weights on the left as the baseline.

*Step 1. T8, the direct finish: once per class of events.* T8 runs the game sequence once, in the random-oracle model, and asks at the end which bad event a winning run shows. It never reduces to a notion. Bad events of the same class are bounded together, in one bound:

- *Collisions.* The forged signature recomputes a node at some address, and its value equals the honest node there while the inputs differ. Before the forger runs, the honest structure holds exactly one value per address and role. A query can therefore collide with one honest value only: the one at its own address. One bound covers every collision of $F$, $H$ and $"T"$ at every address (`prEvent_collisionWin_le`). The five TCR terms of T6, five units in T7, become one unit. This is O1 at work across the functions as well as across the targets.
- *Hidden inputs.* In the standard model a revealed chain value $F(x)$ is the output of an arbitrary function and may betray $x$. Three notions rule that out: UD (six hybrids), PRE, and in L7 TCR with DSPR. In the random-oracle model, $F(x)$ is a fresh random string that says nothing about $x$ unless someone queried $F$ at $x$. All three arguments collapse into one event: the forger queried $F$ at a value it was never shown. That value is $skseed$, a chain value below the revealed digit, or an unrevealed FORS secret. The hidden values form a tree: $skseed$ derives the secrets, and each secret starts a chain. The key $skprf$ belongs to the same class. A query keyed by $skprf$ would make the randomizers and the derived siblings predictable. It is a guess of a value that the forger was never shown, like the others. The hidden values sit at disjoint points: $F$ at the address of a secret for the first three, BLAKE2b with a 20-byte key for $skprf$. A query has one point, so it tests at most one hidden value. One bound therefore charges each query once for all of them (`prEvent_hiddenWin_or_prfQueried_le`, through the label games). Fourteen units of T7 become one.
- *Coverage*, the job of ITSR, splits into two events, each charged on its own:
  - a *guessed randomizer*: the forger queried the digest at a point $(r, M)$, then asked for a signature on $M$, and the signer drew $r$. That signature uses a FORS selection that the forger knew in advance. This is a real dependency, not a weakness of the proof. Suppose the forger found two pairs $(r_0, M_0)$ and $(r_1, M_1)$ with the same digest. It asks for a signature on $M_0$. If the signer draws $r_0$, the same signature with the randomizer $r_1$ is a forgery on $M_1$. The event costs one unit. A regular signer tries about 512 randomizers per signature, and the forger may have prepared any accepted one. Its bound is $q \/ (2^160 - (q + 2^32))$, at most $5\/4$ of a unit wherever the whole bound is below 1;
  - the *covered digest* proper, the lottery of D10. Each query is a ticket against the cells that at most $q_s$ signatures painted: $2^(-163)$ per query for custody keys ($q_s <= 2^28$) and $2^(-162)$ for regular keys ($2^23$ live positions), that is $1\/8$ and $1\/4$ of a unit.
- *Bonsai's own events*: a collision of the digit hash $G$ (the S-TCR(+C) term of L8), and for regular keys the preimage of a derived sibling. Each costs one unit.

The units add up to $c = 33\/8$ for custody keys and $11\/2$ for regular keys: about 157.96 and 157.54 bits.

*Step 2. T9, the shared budget: once for all targets.* Four classes of T8 describe the same kind of luck:

- a collision of $F$, $H$ or $"T"$;
- a collision of the digit hash;
- the preimage of a derived sibling;
- a guessed randomizer, or for regular keys an accepted randomizer that the forger prepared.

In the first three, a fresh answer equals a value that was fixed before the forger started: the honest node, the accepted digit hash or the sibling value. Each value lives at its own point, separated by role, address and personalization, so every point carries at most one target (`jointTarget`). One query has one point, so it can win at most one of these lotteries. Yet T8 charges it three times.

The randomizer is the fourth lottery, seen from the other side. The signer's draw lands on a point that the forger queried earlier: a point of the first digest stage $I$. That point depends on a message, so it carries no target. The forger therefore pays for a guessed randomizer with its query at $I$, and that query is charged for nothing else. T9 adds the potentials of the four events before the budget is spent (`JointPotential.lean`). Each query raises the joint potential by at most $2^(-160)$, so the four events cost $q \/ 2^160$ together.

*Regular keys: counting completed pairs.* A regular signer draws randomizers until the digest selects a live position. A randomizer that the forger prepares for a message $M$ takes two of its queries: the first-stage query $I(r, M)$, and the digest query $D(r, S, I(r, M))$ at its answer. The potential of the accepted randomizers grows only at such digest points. Distinct digest points of this kind have distinct first-stage points, because a point $I(r, M)$ fixes $r$ and its answer. So twice their number is at most the queries of the forger at $I$ plus its queries at $D$ (`two_mul_eligDigests_le`). Each of these queries costs at most $1 \/ (2 (2^160 - q - 2^32))$. That is at most $2^(-160)$ when $q + 2^32 <= 2^159$. The condition covers every $q$ at which the bound is below 1: $9\/4 dot q \/ 2^160 < 1$ gives $q < 2^159 - 2^32$. So the target hits and the accepted randomizers also cost $q \/ 2^160$ together (`prEvent_targetWin_or_badAt_le_unit`). The pair counting keeps the randomizer event; it bounds the same event more tightly.

The constants drop from $33\/8$ to $17\/8$ for custody keys and from $11\/2$ to $9\/4$ for regular keys: about 158.91 and 158.83 bits.

*What cannot share, and why.* The two units of T9 are two kinds of luck: guessing a hidden input, and hitting a value that was fixed before the forger ran. They stay apart, and the covered digests stay on their own:

- *Hidden inputs.* The event is about the input of a query, and its probability comes from the hidden value, not from the answer. One query can take part in both kinds of luck. Take an unrevealed FORS leaf $y = F(x)$ that the forger sees, with a secret $x$ that it does not see. A query of $F$ at $x'$, at the address of that leaf, wins in two ways. If $x' = x$, it guesses the hidden input. If $x' != x$ and $F(x') = y$, it collides with the honest leaf. Each way has probability about $2^(-160)$, so this one query costs about $2 dot 2^(-160)$. The bound of the hidden inputs also lives in another experiment, the label games, where the potential of the targets is not defined.
- *Covered digests.* Their prize is not fixed before the forger starts: every signature paints more cells, so the rate per query depends on the signing history. They cost only $1\/8$ or $1\/4$ of a unit anyway.

*How far this can go.* A provisional estimate of a generic attack gives $c >= 1.93$ for every bound of this form, so at most about 159.05 bits. T9 reaches $c = 17\/8 = 2.125$ for custody keys and $c = 9\/4 = 2.25$ for regular keys. The two whole units are the two kinds of luck, and the rest is the covered digests. $c <= 2$ is a research target.

@fig-finishes draws the three steps: the terms of T6, the event class that bounds each in the random-oracle model, and the units that each finish charges, with the shared budget of T9 in green.

#page[
#figure(
  finish-figure,
  caption: [From T6 to the release constants. Left: each term of T6 with its weight in T7; their sum is the dashed result, which needs B1--B5. Middle: the class of events that bounds the term in the random-oracle model, with its Lean lemma in T8. Right: the units of $q \/ 2^160$ that each finish charges; a green box is one budget for several classes. Values are for custody keys, regular keys in brackets. Not drawn: the guess of the 40-byte master key $K$, from which $skseed$ and $skprf$ are derived, adds $1 \/ 2^160$ to every $c$, and $eta <= 2^(-160)$ holds the exhausted searches and the first digest stage.],
) <fig-finishes>
]

=== The two theorems

Both bound the advantage of a forger against a single key, at the byte level, in the classical random-oracle model (`BonsaiSpec/Security/Games.lean`). The cost $q$ of the forger counts its hash queries, repeated ones included, together with the queries that verify its forgery. $q_s$ counts its signing queries with a valid context, within the signing budget of the key mode: $2^28$ for custody keys and $2^21$ for regular keys. Both have the form

$ "Adv"^("eu-cma")(cal(A)) <= c dot q / 2^160 + eta(q, q_s), $

and differ only in $c$. The lower-order term is the same in both:

$ eta_("custody") &= 2 / 2^1496310 + (q dot q_s) / 2^512 + (q + q_s)^2 / 2^513, \
  eta_("regular") &= 2 / 2^1496310 + (q + 2^32 q_s)^2 / 2^512 + (q + 2^32 q_s)^2 / 2^513. $

Its first summand bounds the exhausted counter searches. The other summands are the guesses and collisions of the 512-bit first digest stage $I$, where a regular key tries up to $2^32$ randomizers per signature. For $q <= 2^160$, $eta <= 2^(-160)$. Every $c$ also has the summand $1 \/ 2^160$. It is the guess of the master key $K$, of $q \/ 2^320$. $K$ is the 40-byte secret from which $skseed$ and $skprf$ are derived, and the bound of the hidden inputs pays for its guess once.

#result("Theorem", "T8", [The direct finish], src: [`*_release`, `ROM/DirectAssembly.lean`])[
  $ c_("custody") = 33/8 + 1/2^160 quad (approx 157.96 "bits"), quad quad c_("regular") = 11/2 + 1/2^160 quad (approx 157.54 "bits"). $
  Custody: $33\/8 = 1 + 1 + 1 + 1 + 1\/8$, for the collisions of $F$, $H$ and $"T"$, the digit hash, the hidden inputs with the query keyed by $skprf$, the guessed randomizer and the covered digest. Regular: $11\/2 = 1 + 1 + 1 + 1 + 5\/4 + 1\/4$, with one more unit for the preimage of a derived sibling, $5\/4$ for the accepted randomizers and $1\/4$ for the covered digest.
][
  - *Goal.* A number for Bonsai, with every constant computed, not hidden in an $O(dot)$.
  - *Intuition.* Bound each class of bad events once, in the random-oracle model, against all $q$ queries, and add (step 1 above).
  - *Caveats.* The statement is classical and single-key; the public seed is per key (@tab-bonsai). It has $c_0 = 0$ because $q$ counts the queries that verify the forgery. The regular bound $q \/ (2^160 - (q + 2^32))$ on the accepted randomizers is at most $5\/4 dot q \/ 2^160$ wherever the whole bound is below 1 (`guess_le`).
][
  The phase before the forger samples the honest structure of all $2^32$ positions (`DirectRun.lean`). By the extraction theorem, a winning run shows a collision of $F$, $H$ or $"T"$ or a residual event (`collisionWin_or_residualWin`): a digit-hash collision, a hidden chain value, the preimage of a derived sibling, an exhausted search, or FORS secrets that are all honest. The last is a covered digest or an unrevealed secret. `win_cases_prf` moves a query keyed by $skprf$ into the class of the hidden inputs. Each class has its bound. Collisions: by the potential over the tweaks with one honest point (`HonestCollision.lean`). Hidden inputs with $skprf$: by the label games, in a run that draws $skseed$ and $skprf$ after the forger and charges each logged query once (`HiddenPrfBound.lean`, `DeferredPrf.lean`). Coverage: by four events, the covered digest, the guessed randomizer and two events of the first digest stage that go to $eta$ (`CoverageCustodyBound.lean`, `CoverageRegularBound.lean`). `bound_of_coverage` adds them.
] <thm-direct>

#result("Theorem", "T9", [The shared-budget finish], src: [`*_release_shared`, `ROM/SharedAssembly.lean`])[
  $ c_("custody") = 17/8 + 1/2^160 quad (approx 158.91 "bits"), quad quad c_("regular") = 9/4 + 1/2^160 quad (approx 158.83 "bits"). $
  Custody: $17\/8 = 1 + 1 + 1\/8$, for the target hits with the guessed randomizers, the hidden inputs with the query keyed by $skprf$, and the covered digests. Regular: $9\/4 = 1 + 1 + 1\/4$, where the first unit is the target hits with the accepted randomizers.
][
  - *Goal.* Charge each query once for all the events in which a fresh answer hits a value fixed in advance, the randomizers included.
  - *Intuition.* One target per point, one point per query: a query wins at most one of these lotteries. A guessed randomizer is paid by a query of the first digest stage, which carries no target (step 2 above).
  - *Caveats.* For regular keys the unit cost needs $q + 2^32 <= 2^159$; beyond it the bound is at least 1. These are the best proven levels of the development in the random-oracle model. A separate pair of release theorems states bounds in a model where BLAKE2 is built from ideal compression functions: $c = 11\/4$ (custody) and $45\/16$ (regular), with no lower-order term (T10, @sec-icm).
][
  At the end of the phase before the forger, the state fixes at most one target per point (`jointTarget`). Each target event is then a fresh hit of a non-honest query at its point (`freshHit_of_targetWin`). For custody keys the guessed randomizers are linked pairs: a randomizer point of the signer and an older point of $I$ that the forger queried, each in at most one pair. `prEvent_freshHit_or_pairHit_le` (`JointPotential.lean`) adds the two potentials and spends one budget of $q$ queries (`prEvent_targetWin_or_guess_le`, `SharedBudget.lean`). For regular keys the potential of the accepted randomizers is charged only at digest points whose first-stage point the forger queried (`guessPot_record_le_elig`). `two_mul_eligDigests_le` counts these points against the queries of the forger at $I$ and $D$ (`prEvent_targetWin_or_badAt_le_unit`, `TargetWinOrBadAtUnit.lean`). `sharedBound_custody` and `sharedBound_regular` add the hidden inputs with $skprf$ and the covered digests.
] <thm-shared>

// ==========================================================================
= The ideal compression model <sec-icm>

The random-oracle model of @sec-finishes treats each BLAKE2 call as one random function, however many compressions it takes. A real BLAKE2 is iterated: it runs a compression function block by block through a chaining value. This section opens that box. @sec-icm-chain shows what an iterated hash looks like. @sec-icm-identity explains the one thing that changes: a prefix of an input keeps its identity only through a chaining value, and two prefixes can collide. @sec-icm-adds lists what this adds to the analysis. @sec-icm-route shows how the Lean development proves a bound in a model where only the compression function is ideal (T10), on a route of its own.

== BLAKE2 as a chain of compressions <sec-icm-chain>

#figure(
  blake-figure,
  caption: [BLAKE2 (RFC 7693) as a chain of compressions. The initial chaining value $h_0$ is the IV with the parameter block folded in: the key length $k_"bytes"$, the digest length $n_"bytes"$ and the personalization $"label"$. A keyed call puts the zero-padded key in the first block. Each compression $C$ (shaded) reads the chaining value, one block, the byte count $sans("count")$ and the flag $sans("isFinal")$. In the ideal compression model $C$ is a uniformly random function $C : {0,1}^(8w) times {0,1}^(16w) times {0,1}^(2w) times {0,1} -> {0,1}^(8w)$, one for BLAKE2s and one for BLAKE2b, which the adversary may query at any input; the rest is RFC 7693 unchanged.],
) <fig-blake>

A BLAKE2 call starts from an initial chaining value $h_0 = "IV" xor (k_"bytes", n_"bytes", "label")$, which depends only on the parameter block: the key length $k_"bytes"$, the digest length $n_"bytes"$ and the personalization $"label"$, the two lengths in bytes (`kk` and `nn` of RFC 7693). The call cuts its input into $L$ blocks of 16 words; a keyed call first hashes the key, zero-padded to one block. It then applies the compression function $C$ once per block:
$ h_i = C(h_(i-1), m_i, sans("count")_i, sans("isFinal")_i), $
where $sans("count")_i$ counts the bytes hashed so far and $sans("isFinal")_i$ marks the last block. The number of blocks does not enter $h_0$: the length of the input enters through the byte counts. The digest is $sans("truncate")_(n_"bytes") (h_L)$, the first $n_"bytes"$ bytes of the last chaining value. Bonsai sets $n_"bytes" = 32$ for BLAKE2s and $64$ for BLAKE2b, and a node is the first 20 bytes of a BLAKE2s digest. @fig-blake gives the sizes.

*The model.* The ideal compression model (ICM) replaces $C$ by a uniformly random function, one for BLAKE2s and one for BLAKE2b, and keeps everything else exactly as RFC 7693 composes it (`BonsaiSpec/Security/Compression.lean`). With the real compression function in place of the ideal one, the composition is the concrete BLAKE2 of the specification (`hashes_compression_F`). The adversary may query $C$ at any input, including the middle of a chain that it never started from $h_0$. Its cost $q$ is the number of its compression queries.

== A prefix keeps its identity only through a chaining value <sec-icm-identity>

In the ROM an oracle point is a whole call: the variant, the key, the personalization and the complete input (`BonsaiSpec/Security/Oracle.lean`). Two calls with different inputs get independent answers, whatever they share. In the ICM a point is one compression: the variant, a chaining value $h$, a block $m$, the byte count and the final flag (`Compression.Input`), and nothing else. The public seed, the address and the earlier blocks reach a compression only through $h$, unless its block repeats them. @tab-identity compares the two.

#figure(
  table(
    columns: (1.3fr, 1fr, 1.5fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt, align: left,
    table.header([*Information*], [*ROM*], [*ICM*]),
    [personalization, key length], [part of the oracle point], [folded into $h_0$],
    [the key], [part of the oracle point], [a key block, then only through $h$],
    [public seed, address, nodes], [part of the input], [a block, then only through $h$],
    [the earlier blocks of a call], [part of the input], [only through $h$],
    [the position in the call], [not visible], [the byte count and the final flag],
  ),
  caption: [What identifies an answer. In the ROM a complete input keeps its identity until the oracle answers. In the ICM a prefix keeps it only through a chaining value of 256 bits (BLAKE2s) or 512 bits (BLAKE2b).],
) <tab-identity>

*Collisions are cheap, second preimages are not.* Fix $h_0$, the byte count and the flag. Then $m |-> C(h_0, m, 64, 0)$ is a random function from 512 to 256 bits. An adversary who chooses both blocks finds two with one answer after about $2^128$ compressions, by the birthday bound. Both are legitimate prefixes: they start from the right $h_0$, with the right counter and flag, and from then on they give equal answers for every common continuation. To reach a chaining value that it did not choose, such as one of an honest call, the adversary needs about $2^256$ compressions instead. So a fixed $h_0$ does not prevent collisions. It only fixes where both prefixes start; the adversary still chooses both ends of the equality.

*A collision is not a forgery.* A collision of chaining values makes BLAKE2s distinguishable from a random oracle far below $2^160$ queries. Take $G$, whose first block holds the address, the signed node and two counter bytes. Collide two first blocks at one address, about $2^128$ candidate nodes, and the two calls agree on every final block: two queries of the whole hash per candidate show equal pairs with probability about 0.39, where a random oracle gives them with probability below $2^(-65)$. So no proof can treat such a hash as a random oracle up to $2^160$ queries. A forgery needs more, however: the proof asks for a second preimage of an honest value at a given address, and a collision of two inputs of the adversary's choice is not one. A collision helps in two ways only (@fig-merge):
- *Merged targets.* Two prefixes with different addresses reach one chaining value $h$. The final compression at $h$ has lost the address, so one query there tests the targets of both addresses.
- *An honest chaining value.* A new prefix reaches a chaining value of an honest call, and inherits its digest.
The byte count and the final flag separate compressions at different positions in a call. They cannot restore what a collision of two prefixes at the same position has lost.

#figure(
  merge-figure,
  caption: [The two ways in which a collision of chaining values of $G$ can help a forgery. The first block of $G$ holds the address $A$, the node $V$ and two counter bytes $u$; the final block holds the other two, $v$. Left: two first blocks with different addresses reach one $h$, so one final query tests the targets of both addresses. Right: a new first block (orange) reaches the chaining value $h^*$ of an honest call, and every final at $h^*$ then gives the honest digest.],
) <fig-merge>

*The hash rule.* The specification chooses its hashes so that both cases are simple to bound. @tab-roles lists the calls.
- $F$ and $H$ use BLAKE2s, but their only chaining value is the one after the block of the public seed, fixed before the adversary runs. The address and all input nodes are in the final block, so a final compression determines the call (`F_final_inj`, `H_final_inj`). There is nothing to merge.
- The longer calls, $Tk$, $Tlen$, the digest stages and the keyed calls, use BLAKE2b. Its 512-bit chaining value makes every collision negligible: at most $(2 N_b^2 + N_b) \/ 2^512$ for $N_b$ compressions (`TChain.lean`).
- $G$ is the one exception. Its middle chaining value moves with the signed node and the counter, and its proof counts both ways directly (@sec-icm-adds, item 1).
The rule is a choice that keeps the proof simple. It does not show that a variable 256-bit chaining value would bring Bonsai below 160 bits: $G$ has one and keeps 160 bits.

#figure(
  table(
    columns: (1fr, 0.8fr, 1.6fr, 1.2fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Role*], [*Hash*], [*Blocks*], [*Chaining values inside*]),
    [$F$: secrets, chain steps, FORS leaves], [BLAKE2s], [the seed block, then one final block: address and node, 106 bytes in all], table.cell(rowspan: 2)[one, after the seed block: fixed by the public seed, the same for every call of $F$ and $H$ of the key],
    [$H$: tree parents], [BLAKE2s], [the seed block, then one final block: address and two nodes, 126 bytes],
    [$G$: digit hash], [BLAKE2s, personalized], [66 bytes: a first block with the seed, the address, the signed node and two counter bytes; a final block with the other two], [one per first block: it varies with the node and the counter],
    [$Tk$, $Tlen$], [BLAKE2b], [the seed block, then the address and 18 or 53 nodes], [512 bits],
    [digest stages $I$, $D$], [BLAKE2b, personalized], [$I$: the randomizer, the public key and $M'$, one block while $M'$ has at most 68 bytes; $D$: 104 bytes], [512 bits],
    [randomizer, derived siblings], [BLAKE2b keyed by $skprf$], [the key block, then the input], [512 bits],
    [seed derivation], [BLAKE2b keyed by $K$], [the key block, then mode, role and the parameter-block digest], [512 bits],
  ),
  caption: [Bonsai's hash calls as compressions. Only $F$, $H$ and $G$ use BLAKE2s, and only $G$ has a 256-bit chaining value that the input moves.],
) <tab-roles>

== What the model adds to the analysis <sec-icm-adds>

The game sequence is the same. Five things are new.

+ *The chaining values of $G$.* The honest digest $y_A$ of the digit hash at an address $A$ is fixed before the adversary runs. A forged $G$ at $A$ with a node $V' != V_A$ wins if it gives $y_A$. A fresh final compression does so with probability $epsilon = 2^(-160)$, as for $F$ and $H$. Write $delta = 2^(-256)$ for a hit of a chosen chaining value and $N approx 2^32$ for the number of honest targets of $G$. A chain of $G$ can also win in three ways (`ChainHit.lean`):
  - *Merged links.* If $r$ first blocks reach one $h$, a final at $h$ tests $r$ targets. A new first block hits an earlier one with probability at most $q delta$, so the redundant first blocks number at most $q^2 delta$ in expectation, and each helps at most $2^32$ finals: $epsilon dot 2^32 delta q^2$.
  - *An honest chaining value.* A new first block reaches one of the $N_1$ chaining values of the honest first blocks: $N_1 delta q$. A first block holds only two counter bytes, so one target has at most $2^16$ first blocks and $N_1 <= N dot 2^16$.
  - *The final first.* The adversary evaluates a final at a chaining value of its choice and hits a target, and a later first block reaches that value: $delta q dot N epsilon q$.
  With $t = q \/ 2^160$ the sum is $2^(-64) t^2 + N 2^(-80) t + N 2^(-96) t^2$, below $2^(-47) t$ for $q <= 2^160$ (`gErr_le_47`). The largest part is the second: a multi-target second preimage of an honest chaining value, linear in $q$ with a small factor. The collisions of the adversary cost less, since a collision must also hit a target. There is no term $q^2 \/ 2^256$ on its own. The 512-bit chaining values of BLAKE2b cost less than $q \/ 2^170$.
+ *The roles are no longer independent functions by assumption.* In the ROM every personalization and key length selects an oracle of its own. Here they are one compression function started from eight initial chaining values: two of BLAKE2s and six of BLAKE2b, distinct within each variant (`Decoder.lean`). Distinct starts separate only the first compressions of the calls, and chains can merge later. That different roles never answer for each other comes from the blocks: within one key, the final compression of $F$ or $H$ determines the call (`F_final_inj`, `H_final_inj`), and so do the two blocks of $G$ together (`G_final_inj`). The final block of $G$ alone does not.
+ *A query is a compression, not a call.* The adversary may enter a chain anywhere. Each call takes at least one compression, so $q$ still bounds the number of calls. For the targets of $F$ and $H$ what counts is the final compression, one per call: one lottery ticket per query, as before.
+ *Long messages cost.* The verification of a forgery hashes $M'$ with BLAKE2b, one compression per 128 bytes. So no constant $c_0$ covers it, and $q$ counts the verification ($c_0 = 0$). The signer's compressions are not counted in $q$. Two long messages could share a chaining value inside the signer's hashes, so the cost model bounds every signed $M'$ to fewer than $2^64$ bytes.
+ *Truncation is harmless.* A node is the first 20 bytes of a chaining value. A fresh compression answer hits a given node with probability $2^(-160)$, as in the ROM.

== A third route to a number <sec-icm-route>

*Why not transfer T9.* The direct way to a bound in the ICM is a simulator: answer the compression queries of the adversary from a random oracle, and apply T9 to the result. A simulator of this kind must reproduce the behaviour of $G$, and the collision test of @sec-icm-identity tells the two apart near $2^128$ queries. An earlier Lean route did this and paid the birthday bound of the 256-bit chaining values, a factor $2^32$ in $c$. The other way bounds one notion at a time in the ICM. It is sound, but it counts some forgeries twice: a collision at an unrevealed FORS leaf wins both SM-TCR and T-openPRE. That route reached $c = 63\/8$. The proof of T10 takes a third way. It keeps the game sequence and the events of T6, and bounds each event at the level of compressions, as T8 and T9 do at the level of calls.

It keeps the currency of @sec-finishes: every bound has the form $c dot q \/ 2^160$, and $c$ is the number of times the proof pays for one query. Here $q$ counts compressions. Write $t = q \/ 2^160$. @fig-icm follows each term of T6 to the constant, column by column, and the steps below read it from left to right.

*Step 1: the standard model, averaged over tables.* Sample the whole compression table first. Under a fixed table every hash is a fixed function, the hash family of the table, and T6 holds for it as for any family. So the advantage in the compression model is the average, over a uniform table, of the advantage of T6 at that family (`advantage_eq_avg`, `Averaging.lean`). This is an equality, with no loss. The key hops G−1 to G2 apply as they stand. After them, T6 serves only to cover a winning forgery: every win of its last game is in at least one of its events (`win_unionN`), and a union bound adds their probabilities. The events may overlap; what keeps the sum small is the count of the compressions that each event needs, in Step 3. The proof does not reduce these events to notions, which would count the overlaps twice. It bounds each event directly (`EventAssembly.lean`).

*Step 2: one lottery per class of compressions.* Each event has a *twin* of the last game. The twin samples the target of the event before the adversary runs, as a reduction plants a challenge. The event then becomes "a fresh compression answer equals a value that was planted in advance". A fresh answer is uniform and a node is 20 bytes of it, so one compression wins with probability $2^(-160)$. The event costs $2^(-160)$ times the expected number of compressions that could win it. These compressions can be told by their shape alone: the variant, the byte counter, the final flag and the type of the address in the block (the middle column of @fig-icm). A collision of $H$ needs a final BLAKE2s compression with counter 126. A collision of $G$ needs counter 66. A collision at a FORS leaf needs counter 106 and a FORS address in the block. The shapes of different classes are disjoint, so one compression belongs to at most one class (`weightsEv_le`). This is the "one target per point" of T9, with the shape of a compression in place of the point of a call. The guesses of $skseed$ and $skprf$ are lotteries of the same kind: the key is planted first, and a compression of its shape guesses it with probability $2^(-160)$.

*Step 3: at most two tickets per compression.* Two classes give a compression a second ticket. A final compression of $F$ at a chain address or at a FORS leaf can hit the honest node there. Its input can also be a hidden value: a chain value below the signed digit, or an unrevealed FORS secret. This is the double luck of @sec-finishes. Take the honest leaf $y = F(x)$ with the secret $x$: a query at $x'$ wins if $x' = x$, because it guessed the hidden input, and if $F(x') = y$ with $x' != x$, because it collided. The proof charges such a compression once in each column of @fig-icm: a *planted* ticket and a *hidden* ticket. No compression holds more than two tickets. For regular keys a final of $D$ has the weight 2 of the prepared randomizers, and a final of $H$ can be both a collision and the preimage of a derived sibling, but these compressions have no hidden ticket. Compressions of no class, such as the non-final blocks, the block of the public seed and the first block of $G$, hold no ticket. They enter only the small terms of the chaining values (@sec-icm-adds, item 1). With $T$ and $a$ the planted and the hidden tickets of the last game, times $2^(-160)$:
$ T + a <= 2 t, quad a <= t. $
These two units are the two units of T9, one for the hits and one for the hidden inputs, now counted per compression. For regular keys they also cover what T9 needed its pair counting for: the weight 2 on a final of $D$ costs nothing, since the cap of two tickets holds anyway.

*Step 4. Test the count before the next query.* The two-ticket bound compares counts in the last game of T6. Yet the proof of a hidden guess counts queries in an ideal game. For example, the honest leaf $y = F(x)$ in the last game depends on the table at $x$. An adversary can try candidates and stop on seeing $y$. It may stop early precisely because it guessed $x$. Multiplying the expected number of tries in that game by $2^(-160)$ can therefore undercount success. The ideal game builds the leaf independently of the table at the secret. There the guessing bound holds, but the number of tries can change.

Write $epsilon = 2^(-160)$. For one hidden family let $I$ and $R$ count the recorded queries of its shape in the ideal and real twins. To test $I > j$, run the program until it asks for query $j+1$ of that shape. Return true *before answering it*, or false if the program finishes first. This gives the same test under either handler, even for adaptive queries. Only the first $j$ answers of this shape can have exposed a hidden guess. Thus the reverse comparison costs at most $j epsilon$ (`prefix_record`, `prEvent_rcW_tail`, `prEvent_rc_tail`):
$ Pr[I > j] <= Pr[R > j] + j epsilon. $
Sum over $0 <= j < q$. The left side gives the expected ideal count. The real count contributes to $a$ in Step 3, up to the exhausted searches for the chains. Scaling the two sums by $epsilon$, one for WOTS and one for FORS, gives the total extra cost
$ 2 epsilon^2 sum_(j=0)^(q-1) j = q (q - 1) epsilon^2 <= t^2. $
This compares each ideal game directly with the same last game (`walkErr_le`, `openErr_le`). No bound on the number of queries of either shape is needed beyond the common budget $q$.

*Step 5. One calculation for both profiles.* The exact coverage fractions of NUM2 give $s = 3\/32$ for custody keys and $5\/32$ for regular keys when rounded up in units of $1\/32$. Including the exhausted searches, the chaining values of $G$ and BLAKE2b, and the guess of $K$, the bound is
$ "Adv" <= (2 + s) t + t^2 + (1/8192 + 1/512) t. $
Both release constants are at least $5\/2$. Whenever $c t <= 1$, we have $t <= 2\/5$ and $t^2 <= (2\/5)t$. For regular keys this range still gives $q + 2^64 + q_s dot 2^96 + 1 <= 2^159$, as required for prepared randomizers. The two sums $2 + s + 2\/5$ leave exactly $1\/160$ in each release constant. This covers the two small fractions. Where $c t > 1$ the probability bound is automatic.

*What remains.* Hiding both families in one game could remove the transfer for custody keys. This would require a proof that the joint experiment reproduces the last game, including the table reads during setup and the writes when FORS secrets open. The bounds below use the two existing games.

#pagebreak(weak: true)
#result("Theorem", "T10", [Bonsai in the ideal compression model], src: [`*_releaseC`, `Compression/Release.lean`])[
  With BLAKE2s and BLAKE2b built from ideal compression functions as in RFC 7693, for every adversary of $q$ compression queries, the verification of its output included, and $q_s$ signing queries within the budget, each on fewer than $2^64$ bytes:
  $ "Adv"^("eu-cma")(cal(A)) <= c dot q / 2^160, quad c_("custody") = 5/2 quad (approx 158.68 "bits"), quad c_("regular") = 41/16 quad (approx 158.64 "bits"), $
  with no lower-order term.
][
  - *Goal.* A bound in a model that sees the iteration of BLAKE2, and checks the hash rule of the specification.
  - *Intuition.* The game sequence of T6 at a random compression table. Each event of its last game is a lottery of one class of compressions, and one compression holds at most two tickets: a planted one and a hidden one. The hidden tickets are counted in an ideal game, and testing each count just before its next query limits the combined transfer to $t^2$.
  - *Comparison.* T10 counts compressions. T9 counts whole calls. The linear T10 bound allows $2\/5$ for the transfer even though the cost per unit of $t$ is at most $t$. The release levels are about 0.23 bits below T9 for custody keys and 0.19 bits below for regular keys.
  - *Caveat.* Classical and single-key, like T8 and T9.
][
  `advantage_eq_avg` turns the compression advantage into an average of T6's advantage. `advantage_le_of_events` runs the key hops and bounds the last game by the sum of its events. `eventBounds` bounds each event against a lazily sampled compression function through its twin. `prefix_pair_le` sums the two transfer costs and `total_le` checks the shared arithmetic (`Numerics/IcmEvents.lean`). An adversary with $q = 0$ has advantage 0, since its output cannot be verified (`advantage_eq_zero`).
] <thm-icm>

#page[
#figure(
  icm-figure,
  caption: [From T6 to the constant of T10. Left: each term of T6 with its weight in T7, as in @fig-finishes. Middle: the event of the last game that bounds the term, and the shape of the compressions that can cause it; disjoint shapes make disjoint lotteries. Next: the tickets of one compression of that shape, in units of $2^(-160)$. A *planted* ticket wins if the answer hits a value fixed before the adversary runs, or if the input guesses a key. A *hidden* ticket wins if the input is a hidden value of the honest structure; it is counted in an ideal game (orange). Right: the units of $t = q \/ 2^160$ that T10 charges; the green box is one budget. Bottom: the constant of custody keys term by term, against T9. Regular keys in brackets.],
) <fig-icm>
]

// ==========================================================================
= From the notes to the Lean development <sec-lean>

The Lean development proves T6 for Bonsai, with Bonsai's additions to the game sequence. Three files hold what a reader needs to check it against these notes:

- `BonsaiSpec/Security/Notions.lean` defines the notions of @sec-assumptions as experiments and advantages, and the collection and the members of Bonsai.
- `BonsaiSpec/Security/Statements.lean` defines the form of the statement, `StandardModel mode bound`: for every hash family `H` and every adversary `A`, `advantageAt H mode A ≤ bound H A`, where `advantageAt` is the EU-CMA advantage when every hash query is answered by `H`.
- `BonsaiProof/StandardModel/AdvantageBound.lean` defines the sum `bound H mode A` and proves `advantage_le`. `BonsaiProof/Theorems.lean` states it as `t6_custody` and `t6_regular`.

*Two differences of form.* First, the bound is a sum of the advantages of explicit adversaries, functions of `H` and `A`, not of $InSec$ terms over all adversaries with time $xi$. The time does not appear in the statement; a reader checks the definitions of the adversaries. Second, the games put no cap on the number of targets. How many targets an adversary of T6 uses is a theorem about that adversary, at the counts of @tab-counts (`CollisionTargetCounts.lean`, `OpenPreTargetCounts.lean` and `WotsTargetCounts.lean` in `BonsaiProof/StandardModel/`).

#table(
  columns: (auto, auto, 1fr),
  stroke: 0.4pt + luma(190), inset: 4.5pt,
  table.header([*Notes*], [*Notion of the notes*], [*`BonsaiSpec/Security/Notions.lean`*]),
  [D4], [collection, member, DIST, collection oracle], [`Collection`, `Member`, `Valid`, `collectionOracle`, `stageOracles`],
  [D5], [SM-TCR], [`smTcr`, `tcrAdvantage`],
  [D6], [SM-PRE, and with uniform targets], [`smPre`, `preAdvantage`; `smPreU`, `preUAdvantage`],
  [D7], [SM-UD], [`smUd`, `udAdvantage`],
  [D8], [SM-DSPR], [`smDspr`, `dsprAdvantage`],
  [L7], [T-openPRE], [`openPre`, `openPreAdvantage`],
  [D9], [PRF], [VCVio's `PRFScheme.prfAdvantage`; `prfK`, `prfSeed`, `prfPrf`],
  [D10], [ITSR], [`itsr`, `itsrAdvantage`, `Covered`],
  [D14], [S-TCR(Prop)], [`sTcr`, `sTcrAdvantage`],
)

The tweak of Bonsai's collection is the pair of the role and the address (`Tweak`), because the digit hash $G$ and step 0 of chain 0 of $F$ share an address (@sec-bonsai). The members are `memberF`, `memberH`, `memberT 18`, `memberT 53` and `memberG`.

The terms of `bound` follow the hops of @sec-main, with Bonsai's additions:

#table(
  columns: (auto, auto, 1fr, auto),
  stroke: 0.4pt + luma(190), inset: 4.5pt,
  table.header([], [*Hop*], [*Term of `bound`*], [*Adversary*]),
  [], [G−1 → G0], [PRF of the master key K, `prfK` (Bonsai only)], [`redK`],
  badge(1), [G0 → G1], [PRF of $skseed$, `prfSeed`], [`redSeed`],
  badge(2), [G1 → G2], [PRF of $skprf$ in its two roles, randomizers and derived siblings, `prfPrf`], [`redPrf`],
  badge(3), [G2 → G3], [`itsrAdvantage`], [`redItsr`],
  badge(4), [G3 → G3.1], [`tcrAdvantage` of `memberH`; `preUAdvantage` of `memberH` for the derived siblings (regular keys)], [`redTreeColl`; `redSibling`],
  badge(5), [G3.1 → G3.2], [`tcrAdvantage` of `memberT 18`], [`redRootsColl`],
  badge(6), [G3.2 → G3.3], [`tcrAdvantage` of `memberT 53`], [`redOtsKeyColl`],
  badge(7), [G3.3 → G3.4], [`tcrAdvantage` of `memberF` at the FORS leaves], [`redLeafColl`],
  badge(8), [G3.4 → G4], [L8, then T2: `sTcrAdvantage` of `memberG`; six `udAdvantage` of `memberF`, $w - 2$ as in BDGHMS23; `tcrAdvantage` and `preAdvantage` of `memberF` in the chains], [through `redWots`],
  badge(9), [G4], [L7: `dsprAdvantage` plus three times `tcrAdvantage` of `memberF`], [through `redOpen`],
  [], [--], [the exhaustion term `exhaustion H mode`: some one-time key has no qualifying counter], [none],
)

The release theorems of the development are not T6. They bound the same experiment in the random-oracle model, where each event of the game sequence is bounded directly, without a reduction to a notion: T8 and T9 of @sec-finishes (`BonsaiSpec/Security/Statements.lean`).

// ==========================================================================
= Glossary <sec-glossary>

The security notions of the SPHINCS#super[+] literature are named by stacking prefixes and suffixes onto a few base properties. HK22’s full name for the collision notion of D5 is PQ-SM-DT-TCR. BDGHMS23 writes SM-DT-TCR-C for the same notion inside a collection. This section first decodes the name parts. It then explains each base property and why the proofs need it, and finally the games and objects the proofs are built from. It assumes collision resistance, one-wayness, PRFs, distinguishing games in the style of IND-CPA, and EU-CMA.

#let gl(term, body) = block(above: 0.9em, below: 0.9em, breakable: true)[*#term.* #h(0.2em) #body]

== Reading the names

#figure(
  table(
    columns: (auto, auto, 1fr),
    stroke: 0.4pt + luma(190), inset: 4.5pt,
    table.header([*Part*], [*Stands for*], [*Meaning*]),
    [PQ-], [post-quantum], [The adversary is a quantum algorithm with quantum access to public functions. Oracles that hold secrets (challenge and signing oracles) stay classical. These notes drop the prefix. Each bound in @sec-generic says whether it is classical or quantum.],
    [SM-], [single-function, multi-target], [One function instance, fixed by one public parameter $P$, carries all $p$ targets, which only their tweaks tell apart. This is the realistic setting: a key pair has one $pkseed$, so every hash call of the key uses the same function.],
    [MM-], [multi-function, multi-target], [Each target comes with its own function key, sampled by the game (R3.1’s pq-mm-spr). This is easier to analyse, but a concrete hash has no independent key per target.],
    [DM-], [distinct-function, multi-target], [As MM-, but the adversary picks the keys, which must be pairwise distinct (D11). These notions describe the keyed hash underneath a robust tweakable hash.],
    [DT], [distinct tweaks], [All challenge tweaks are pairwise distinct (the $DIST$ predicate of D4). Without it, an SM- notion falls back to a plain multi-target notion with a $p$-fold loss (O1). Every SM- notion in these notes has it, so DT is left out of their names.],
    [-C], [as a member of a collection], [The adversary also gets a collection oracle. It evaluates the other functions of the collection under the same $P$, on tweaks that no challenge uses (D4).],
    [$d$-], [$d$ instances], [A multi-instance game: $d$ one-time key pairs under one public seed (D2).],
    [S-], [special], [In S-TCR(Prop), the challenge oracle tries counters until the output satisfies a predicate Prop (D14).],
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

  The step from SPR and DSPR to PRE (@lem-pre) uses SPR because a random target is what a preimage challenge looks like from the inside.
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
]

#gl[Decisional second-preimage resistance (DSPR)][
  Given a target input $x$, decide whether $x$ has a second preimage: another input with the same output (D8). For a random length-preserving function, about $1 - 1\/e$ of all inputs have one. So the trivial strategy, always answering yes, is right with probability about $0.63$. Advantage is measured above that baseline.

  DSPR matters because of an observation of BH19: SPR and DSPR together imply PRE. Consider an inverter that, given $F(x)$, returns some preimage $x'$:

  - If $x$ has a sibling, the inverter cannot know which of the preimages the game holds, so $x' != x$ about half the time. That is a second preimage, an SPR break.
  - If instead $x' = x$ suspiciously often, then the inverter's behaviour reveals whether $x$ has siblings. That is a DSPR break.

  Accounting for both cases gives the factor 3 in @lem-pre.

  DSPR does not demand that every input have a sibling, which is false for about $1\/e$ of the inputs of a random function. It demands only that nobody can tell which inputs lack one.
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

#gl[EU-naCMA and $d$-EU-naCMA][
  EU-naCMA is unforgeability under a non-adaptive chosen-message attack. The adversary names its messages before it sees the public key (D2). The $d$-instance version has $d$ one-time key pairs under one seed.

  The order of events is what makes the WOTS proof tight: with the message fixed first, a reduction can build the public key around the signature it must produce. Inside SPHINCS#super[+], WOTS signs only nodes that the signer computes. So the non-adaptive notion is enough there.
]

#gl[WOTS-TW and WOTS+C][
  - *WOTS-TW* is WOTS built from a tweakable hash: step $j$ of chain $i$ uses its own tweak.
  - *WOTS+C* (SPX+C) drops the checksum chains. The signer tries counters until the digest's digits have a fixed sum. Two different digit vectors with the same sum are incomparable, which is the property the checksum used to provide (L1).
]

#gl[Tight reduction][
  A reduction is tight if it loses no factor in the number of targets, signatures or hash queries, only additive terms. HK22’s title refers to this. A non-tight proof, for example one that guesses which of $2^(h+1)$ WOTS instances the forger attacks, would lose about $h$ bits.
]
