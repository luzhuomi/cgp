# Status archive — `cgp/robust/greedyposix`

THE RESEARCH RECORD MOVED OUT OF `SumDriver` §8 BY AUDIT (140): the
pre-(100) era — the unnumbered "Closed here" items and the numbered
items up to (99), verbatim, plus the tail of that record. It is not a
module: nothing imports it; it is documentation in the measurement
folder. The module map (127) and the numbered log (100)–(139) STAY in
`SumDriver` — that is the record the code comments cite (the open row
item (103) and its discharge (107)–(124), the decision era, the
comment conventions). Era tags before (100) resolve HERE. Read this
file only when a specific engine lemma raises "why does this exist":
every item is a closed research step, no open obligation lives here
(current open items are stated in `SumDriver` §6.5 and §8's log).

---

Closed here:

* the head-shape case analysis of a family member at `(l + s)`
  (`LeftU/LeftU` via `der-+LL`, `LeftU/RightU` via `choice-lr`,
  `RightU/RightU` via `der-+RR`, `RightU/LeftU` refuted by
  `no-ᵍ-+RL`), driven from the winner `q` ITSELF — a separate
  inversion function would not refine `q`, so no equation about its
  key could reach the goal. (Agda leaves the with-scrutinee unreduced
  in the branch: the pool argument of `below-mp` therefore has to be
  written with the REFINED child status, and the fold facts are
  parameters whose types mention those parameter names.)
* the fold of the lift-families over the cross candidate — `pick₁m`
  with the candidate type `CandG` (`mgp-3f`: cross REALIZED at any
  bound K; `mgp-noL`/`mgp-noR`: the scan NO verdict at a KNOWN child
  minimum, where the cross bound comes from `x≤-below`/`x≤-empty`);
* `rl-cand`: the reversed cross family `(RightU u , LeftU v)` is an
  ALWAYS-realized DNP family (`no-ᵍ-+RL`) and its minimum is the
  `maxLen`-witness of `s` against the `minTree` of `l` — `0` when `s`
  is unbounded;
* `dgp-+`: `DGP (l + s)` exists UNCONDITIONALLY once both child
  statuses are known (the `choice-lr` cross is never a DNP member);
* `●-go`: `●` over a derivation-free left, in BOTH right directions —
  the right minimum composes (`mgp-●ʳ`) and a right `¬ NRP` verdict
  composes to a node `¬ NRP` (`inv-NRP-●` re-reads any node pair as a
  pair of the right factor);
* `mgp-+-0` / `+-goM`: a `+` node whose sides BOTH have an ε-tree
  (every star does — the empty forest): the `choice-lr` cross pair of
  the two length-0 trees has gap `0 ∸ 0 = 0`, the least a gap can be,
  so the node minimum needs NO window question (`at-dec r zero`
  decides the test);
* the ZERO-MINIMA section: `mgp-from0` (a pair of gap 0 IS a minimum),
  `zeroMin?` (a KNOWN status carries a zero minimum — the key of a
  pair is a computed number, so this is a test), the gap-preserving
  lifts `mgp-+ˡ0`/`mgp-+ʳ0` (injections) and `mgp-●-0`
  (`nrp-●-padˡ`/`gap-●-padˡ`: the `seq₁`-padding at ANY right tree —
  `seq₁` needs no equality premise, so `anyTree s` suffices), the
  mirror `mgp-●-0ʳ` (§6.1: a zero minimum of the RIGHT factor lifted
  through `seq₂` by MinGap's `nrp-●ʳ-pad`, its gap preserved by
  `gap-●-pad`), and the dispatches `+-goM`/`●-goM`/`●-goM-r` that run
  them FIRST. A gap-0 pair is automatically minimal — the length field
  of an `NRP` bounds its own gap below by `0` — so NONE of these needs
  a window, a bound or the enumeration. This settles the
  `●`-over-an-`RP`-left shape as soon as EITHER child is settled at 0
  (a star over a derivable body always is: `lift-swap`'s swapped
  forests); a left with a related pair is exactly what `●-go` cannot
  see;
* `●-goM-flat` with MinGap's `flatVal?`/`mgp-●ˡ-flat`/`inv-NRP-●ˡ-flat`:
  `●` over a right factor that is SINGLE-VALUED and has NO related
  pair — the node's ordered pairs are exactly the `seq₁`-lifts of the
  left's and the padding cancels in the node's length field, so the
  LEFT status transports whole (§6.1). No window, no pair-distance
  question, no enumeration of differences; §7 reads `mgapSC ((b●b)★ ● b)
  = 2` — the star's own minimum moved through the padding — and from it
  the sum `(b●b)★ ● b + (b + b●b)★ = 0`;
* `●-mult`/`●-goM-★` with the length description of the star and the
  transport `rp-●-pad` (§6.1): the PAIR-SET SPECTRUM of a left built
  over a star `m ★` — the differences of its related pairs that reach
  the empty forest are exactly the LENGTHS of the star, and the
  description decides those (`lenSL (m ★) = mon (lenSL m)`), so the
  scan walks the description for ANY body, single-valued or not; at a
  padded left `(m ★) ● r` the star's witnesses are carried through the
  padding tree, which cancels in the difference. Walked against the
  complete pair-distance decision of the right factor: complete at a
  BOUNDED right side (the side bound caps the range), immediate at a
  PUMPED one (`q` copies of the shortest body tree is a star length and
  a multiple of the period, so `Dist?` realises it), component-wise at
  a UNION. §7 reads `mgapSC (b2b★ ● (ε + (b●b)●(b●b))) = 0`, a node
  whose balance uses the difference `4` — no minimum pair of the left
  carries it and the fixed anchors miss it (`●-dist` says `nothing`
  there) — and `mgapSC (((b●b)★ ● b) ● (ε + (b●b)●(b●b))) = 0`
  (`mgap-●-spec-seq`), where the difference `4` reaches the node only
  through the padding factor;
* `●-min-★`/`●-min-★-go` (§6.2): the POSITIVE minimum at a `●` whose
  left is the BARE star `m ★` over a PAIR-FREE body and whose right
  has a KNOWN status and is BOUNDED — the case a refutation of the
  spectrum scan leaves open. MinGap's star inversion `★-der-diff`
  collapses every `seq₁` node pair's difference to the weight of ONE
  non-empty forest of body trees and `★-min-bound` puts the left
  forest heavier, so the pair's gap is EXACTLY `(wlen ws + lenU u₂)
  ∸ lenU v₂` — the value of a RECORD, and a record that does not
  truncate is already an ordered pair of the node (`star-cons-nil`
  padded by its own tree pair). Scanning forests of weight up to
  `minLen m + maxLen s` (`Sem-dec` + `realize-Tot`) against EVERY
  right tree pair (`at-dec`) is exhaustive — above the bound the gap
  exceeds the seed record at `minLen m` — and MinGap's generic
  `srch` returns the pool minimum, which `pick₁m` then folds against
  the `seq₂` family through the right's own minimum (`inv-NRP-●ˢ`
  reads any node pair back into the right factor, and its `¬ NRP`
  verdict refutes that family outright). §7 reads `mgapSC
  (((b●b●b)★ ● ((b●b●b) + b))) = 1` (won by a seq₁ record, `3 + 1 ∸
  3`), `mgapSC (((b●b●b)★ ● ((b●b) + b))) = 1` (won by the right's
  own minimum; the seq₁ records only reach 2) and `mgapSC (((b●b)★ ●
  ((b●b) + b))) = 1` — all three answered `nothing` before. A padded
  left `(m ★) ● r` is reached by §6.2-bis below; with an UNBOUNDED
  right (no finite pool) it stays open;
* `●-min-★seq`/`●-min-★seq-go` (§6.2-bis): the same scan at a PADDED
  star left `((m ★) ● r) ● s` with BOUNDED star-free padding `r` and
  BOUNDED known right `s`. The inversion of the `● r` node has TWO
  rules, so the pool splits into flagged families: `seq₁` at `● r`
  keeps the star pair of §6.2 but with ARBITRARY r-trees — a pure
  padding SHIFT bounded by `maxLen r`, folded into the scan bound
  `nmax = minLen m + maxLen r + maxLen s`; `seq₂` at `● r` is the
  THIRD family, an ORDERED PAIR OF `r` at equal star trees, at every
  scanned right length. One `srch` over both families, folded against
  `ks` exactly as §6.2. §7 reads `mgapSC ((b3★ ● mb2) ● (b³ + b)) =
  0`: the star pair `(s ● x , x)` padded independently — `3 + 1 + 1 =
  2 + 3` — an equal-length node pair that no earlier rule finds (no
  factor has a zero minimum, `●-dist` balances its two left witnesses
  against right distances ±2 only); it answered `nothing` before. A
  PADDED left with an UNBOUNDED right stays open to this scan — only
  the zero rule (`mgp-●-0ʳ`) settles such a node, and only when the
  right's OWN minimum is 0;
* `●-min-★tail`/`●-min-★tail-go` (§6.2-ter): the same scan at a
  TRAILING-STAR left `((X ● (m ★)) ● s)` — the bare star with a
  PAIR-FREE spine `X` on its LEFT — pair-free body `m`, BOUNDED
  known right `s`. The spine's pair status splits its inversion:
  `seq₁` at `X ● ★` would carry a spine pair (refuted by `¬ rpX`),
  and `seq₂` forces EQUAL spine trees — so only the star pair
  survives, `★-der-diff` collapses it to ONE non-empty forest and
  the spine cancels through `[m+n]∸[m+o]`: §6.2's single-family
  record pool UNCHANGED, no shift term, bound `minLen m + maxLen s`.
  A spine WITH related pairs would need TWO independent star forests
  per record — the pair-set/spectrum enumeration of §8 item 1(b) —
  so the rule refuses that left. §7 reads `mgapSC (((c●c) ● (d●d)★)
  ● (b⁶ + b³)) = 1`: won by a forest of weight 4 against the right's
  length-6 tree (`(4 + 3) ∸ 6 = 1`, admissible since `6 ≤ 7`), while
  the star's own minimum forest `2 + 3 < 6` pairs DEFICIT (no
  minimum carries it) and the `seq₂` family only reaches the right's
  own minimum 3; the node answered `nothing` before. A TRAILING-STAR
  left whose spine has a related pair is closed at a BOUNDED known
  right by §6.2-quater below;
* `●-min-★spine`/`●-min-★spine-go` (§6.2-quater): the same scan at a
  TRAILING-STAR left `((X ● (m ★)) ● s)` whose STAR-FREE spine `X`
  HAS an ordered pair — the input §6.2-ter refuses. `seq₁` at the
  spine is unconditional, so a spine pair lifts with TWO INDEPENDENT
  star forests and INDEPENDENT right trees: a record is a PAIR-SET
  quadruple `(u, v, ws₁, ws₂, u₂, v₂)` with value
  `(|u| + (fw ws₁ + |u₂|)) ∸ (|v| + (fw ws₂ + |v₂|))`; the forest
  difference descends with the right trees (`Semilinear.dist-ub` at
  the spine's pump data — matched directly as the pump side of
  `lenSL (m ★)`), and `fw n`/`fw (n + g₁)` realize paired weights
  for every descended length (`Sem-dec` + `realize-Tot`). The forest
  range `G = minLen m + (maxLen X + maxLen s)` is enough: a spine
  pair's padding difference is capped by the two trees' lengths, so
  `∸-cross` turns an out-of-range difference into a seed-beater, and
  the flipped family (left forest larger) is capped by the same `G`.
  The pool glues §6.2-ter's collapsed-forest family (via
  `★-der-diff`, one non-empty forest) with this pair-set family
  through one `Rec` sum, seeded by the §6.2-ter seed record and
  folded against `ks` exactly as before. §7 reads `mgapSC (((c²+c)
  ● (d●d)★) ● (b⁶ + b³)) = 0` — won by the spine pair `(c², c)` with
  forests of weight 2 and 0 at right trees 3 and 6:
  `(2 + (2 + 3)) ∸ (1 + (0 + 6)) = 0`, admissible since `7 ≤ 7`,
  while ONE collapsed forest at equal right trees costs ≥ 2 — and
  `mgapSC ((… same left …) ● b³) = 1` — the right shift cancels and
  the spine pair's own gap survives at equal forests; both answered
  `nothing` before. At an UNBOUNDED right the POSITIVE minimum of the
  spine shape stays open (no finite pool for the two independent right
  trees); a ZERO balance there is answered by the spectrum scan with
  the `rp-●-padˡ` transport (§6.2-quater, §7 (17) `mgap-trail-0`);
* `●-min-pair`/`●-min-pair-go` (§6.3): the POSITIVE minimum at a `●`
  whose left is STAR-FREE — so its whole PAIR SET is enumerable
  (`allTrees` lists every tree, `dec-ᵍ` decides every pair) — and whose
  right is UNBOUNDED with a PUMP side or a MIXED-UNION side — one
  pumped LEAF, possibly NESTED in the `+` spine, beside bounded
  branches (§6.3):
  the shape §6.2 cannot reach (an
  unbounded right has no finite tree list) and the enumeration cannot
  (the node is starful). The pool is two-dimensional: the left's pairs
  against right trees at the lengths `0..B`, `B = hb + per · suc (maxLen
  l)` — the range that covers both shapes below. `seq₁` conditions
  nothing on the right trees, so every ADMISSIBLE record is a
  node pair whose gap IS the record value, and the scan misses none —
  for BOTH shapes of left pair, read off the pair's own lengths (`prk`):
  a LENGTH-ORDERED pair (|v| ≤ |u|) has its right padding at (a, b), and
  `dist-ub` descends it at the SAME difference `c = b ∸ a` to a pair with
  the smaller value at most `hb`, so the descended record reproduces the
  gap exactly (admissibility bounds `c` by `maxLen l`); a padding running
  the other way is matched by the equal-padding record of the SAME left
  pair, whose padding cancels. A DEFICIT pair (|v| = |u| + suc δ) can
  only be padded TOWARD the deficit and its gap is then exactly
  `e ∸ suc δ`, independent of where the pair sits: if the descended pair
  is inside the scan range its own record again reproduces it, and
  otherwise `e` exceeds the whole pump range and `Semilinear.dist-ge`
  supplies the admissible record AT the pump distance `per · suc δ` —
  strictly smaller, since `suc δ ≤ e` and the pair's own difference is
  above that range. The seed comes from the
  `rp?` witness itself (either shape gives an admissible record), so the
  search never comes back `none` and NO status of the left is needed;
  `seq₂` is folded by the right's KNOWN status exactly as in §6.2. §7
  reads `mgapSC (mb2 ● b2b★) = 1` (the pump realises no distance at or
  below the left's own gap 1, so the equal-padding record wins) and
  `mgapSC (((b●b)●(b●b) + b) ● b2b★) = 1` — there the pump DOES realise
  the difference 2, which stays admissible, and the DESCENDED record at
  right lengths (2, 4) beats the left's own gap 3; both answered
  `nothing` before. The DEFICIT shape, `mgapSC (((b●b) + (b●b)●b) ●
  b2b★) = 1`: that left has NO admissible pair at all (its own verdict is
  `¬ NRP`), the pair is admissible only once padded toward the deficit,
  and the pump-distance record at right lengths (2, 0) attains `2 ∸ 1 =
  1`. It answered `nothing` too, at the length-order gate this increment
  removed. THE MIXED-UNION right: `Sem-side` merges two pumped branches
  into ONE pump and two bounded branches into ONE bound, so a union of
  computable branches that is neither ONE pump nor ONE bound has AT
  LEAST ONE and possibly SEVERAL pumped leaves — the union clause
  walks the `+` spine (`mix-union?`) and builds a PUMP-BOUNDED view
  (`MixN`): the branch data of ONE pumped leaf (pump data `PMPD`) plus
  a MERGED length bound on every other branch (flat `mix-side` in
  either orientation, or the nested views glued by `nest∪ˡ`/`nest∪ʳ`
  with the bounds combined by `⊔`), and `●-min-pair-∪` runs the same
  search at
  `B = (hb ⊔ ub) + per · suc (maxLen l)`, reading branch members back
  as members of the whole (`SplitOf`/`brk∪`, `nest∪ˡ`/`nest∪ʳ`). Every
  node pair is
  covered: at right lengths INSIDE the scan its own record reproduces
  the gap whatever branch carries them (`fam-T`); at a shared pumped
  branch the §6.3 argument runs AT THAT BRANCH (`dist-ub`/`dist-ge`
  there); SPLIT across the branches the bounded length is at most `ub`,
  inside the scan — an ordered split pair with the BOUNDED side first
  cannot exist (admissibility bounds the padding difference by
  `maxLen l`, so the pumped length would be bounded too), with the
  pumped branch first an equal-padding record or a contradiction, and a
  split DEFICIT pair is covered by the record AT the top pump distance
  `per · suc j`: its padding difference EXCEEDS the whole pump range
  (first length past the scan, second within the bound), so that
  record's value `per · suc j ∸ suc δ` is below the pair's own gap
  (`fam-X`). §7 reads `mgapSC (((b2b●b2b)●b + b2b●b2b) ● (b2b +
  (b2b●b2b)★)) = 1` (an ordered pair the right balances at no distance
  1) and the DEFICIT shape at the same MIXED right; the NESTED shape
  `mgapSC (mb2 ● (b2b + (b4★ + b6))) = 1` — the pumped leaf inside a
  branch of the union, the bounded leaves of EVEN lengths 2 and 6 so
  the right realises no odd distance — and its DEFICIT variant (the
  search at the merged complement bound `2 ⊔ 6`) — all answered
  `nothing` before. A union with TWO pumped leaves needs no arm of
  its own: both halves of its top union are stars with an ε-tree, so
  the right's status is `0` (`mgp-+-0`) and the zero rule `mgp-●-0ʳ`
  settles the node before the dispatch — §7 reads
  `mgapSC (mb2 ● (((b2b●b2b)★ + b2b) + (b6 + (b2b●b2b)★))) = 0`
  (`mgap-●-mix₅`).
* `●-goD-flat` with MinGap's `dgp-●ˡ-uniq`/`dgp-●ˡ-uniq-no`/
  `dgp-●ˡ-flat0` (and the pad/inversion lemmas `dnp-●ˡ-pad`,
  `dgap-●-padˡ`, `inv-DNP-●ˡ-uniq`, `dnp-●ʳ-pad0`): the DGP side of `●`
  over a SINGLE-VALUED right factor — the companion of `●-goM-flat`,
  and the first DGP rule at a `●` whose LEFT has related pairs, where
  nothing applied before. A right DNP pair (`dnp?`) padded by the same
  left tree is a node DNP pair whose long-gap is `n ∸ n = 0`, the least
  a long-gap can be, so the node DGP is published with no scan at all;
  a single-TREE right factor (`uniq?`) makes the node's DNP pairs
  exactly the seq₁-lifts of the left's, so the left DGP transports and a
  left EMPTY verdict composes. §7 reads `dgapSC ((b●b)★ ● b) = 2` (the
  star's own DGP moved through a single letter) and
  `dgapSC (b2b★ ● (b + b)) = 0`;
* the computed statuses `KnownM?`/`KnownD?` (star-free exact both
  verdicts, star roots always, the `●` shapes above, `+` through
  `+-go`/`+-lb`/`+-rb` whenever either side is bounded, `+` through
  `+-ub` when BOTH sides are unbounded and their length descriptions
  have computable sides, and the ε-cross rule above) and their
  readbacks §7. `KnownD?` is now TOTAL: `KnownD-known` (§6 TOTALITY,
  instances §7 (16)) refutes `KnownD? r ≡ nothing` for EVERY regex —
  the D criterion never declines to answer; `KnownM?` stays PARTIAL
  as a STATEMENT — its `+` row is now CLOSED OUTRIGHT (the blanket
  `+-row`, §6 TOTALITY-M); what remains open is the RELATED-left
  `●` row (§6.5, where it is named `●-Row★`; the headline has no
  OTHER row — its long leg is total for every regex, and the
  `residLP-●?` stall that was supposed to need one is refuted as a gap
  by MinGap `residLP-●?-ok` and §7 (31)). Its `●` row now has THREE
  PROVED PIECES — a zero minimum on either side, and a single-valued
  pair-free right (`●-row★-0ˡ`/`●-row★-0ʳ`/`●-row★-flat`, §6.5) — and
  §7 (32) probes what is left: EIGHTEEN star-containing nodes with both
  records published, NONE of them a don't-know; SIX of the seven lefts
  are related, so FOURTEEN nodes are instances of the row, and
  `r32-cover-is` traces each of those fourteen to `●-dist`, `●-goM-★` or
  the §6.3 pair-set scan. A fourth piece is proved outright:
  `●-row★-rn` — a node whose re-association bridge `●-min-★rn-go`
  publishes is settled, whatever the scans did — and §7 (33) measures its
  width: at fourteen nodes whose left is a `+` spine with a star in it
  (a shape no scan rule reads) the bridge publishes at EVERY one, and the
  oracle publishes at all of them. The shape the row still asks about is
  the instance where NO record-level rule AND NOT the bridge fires — one
  conjunction, since `●-goM` IS that rule list and the bridge runs
  exactly when it declines; measured, `●-goM` in fact declines at NONE of
  the fifty-two probed nodes (`r32-goM✗`/`r33-goM✗`/`r34-goM✗` all `≡
  0`), so the bridge is a fallback these batteries never reach. §7 (34) measures that conjunction directly
  (`r34-resid?`) at twenty nodes of a third family (stars over `+`
  bodies): all twenty ARE row instances, the oracle publishes at all
  twenty, and the conjunction is FALSE at every one — the shape the row
  still asks about is empty at every probed node: of the fifty-two nodes
  the three batteries form, forty-eight are row instances and none is a
  counterexample (`r32-cex-is`, `r33-cex-is`, `r34-resid-is`). §7 (36)
  adds a FOURTH family — a bare star over a `●` BODY (constructible via
  `ε∉fst`/`ε∉snd`, and touched by no earlier battery), a star over a `●`
  of `●`, a `+` with a star branch — fourteen nodes, all row instances
  (`r36-inst-is ≡ 16383`), none a counterexample (`r36-cex-is ≡ 0`), the
  oracle publishing at all fourteen (`r36-stall-is ≡ 0`): SIXTY-SIX
  nodes. §7 (37) then replaces hand-picking by a GRID — ten lefts × ten
  rights, one per grammar rule, one hundred nodes — with
  `g37-cex-is ≡ 0` and `g37-stall-is ≡ 0`: ONE HUNDRED AND SIXTY-SIX
  nodes in total, no counterexample. CAVEAT FOUND AND FIXED while probing that family:
  `r32-row✗?`'s last clause returned `is-just (bridge)` — true when the
  bridge PUBLISHES, the opposite of its documented predicate and of
  (34)'s `r34-resid?`, which negates correctly. LATENT: the clause is
  reached only where `●-goM` declines, which `r32-goM✗-is ≡ 0` excludes
  everywhere, so the bit read 0 either way — the (32)/(33) evidence
  rests on `r32-goM✗-is ≡ 0` plus the oracle mask, not on that bit.
   The chain is now converted into theorems link by link, at the ENGINE
   level rather than the oracle's, and its SOUNDNESS half is complete:
   `●-goM-0ˡ` (a related left with a ZERO-minimum record makes `●-goM`
   publish, no hypothesis about the right), `●-goM-0ʳ` (the right's zero
   minimum, past the left arm and past the single-valued-right lift),
   `●-goM-dist` (the exact-distance rule `●-dist`, the DOMINANT rule of
   the batteries: `r34-digits-is ≡ 0`), `●-goM-block` (the whole first
   dispatch block `●-goM-d` — `●-dist`, `●-goM-★`, the star-free search —
   in one case split, publishing at all thirty-four nodes of (33) and
   (34)) and `●-goM-r0-publish` (ALL EIGHT rules in one hypothesis: the
   list's output is one subterm of the goal). §7 (35) instances them,
   the last at `r32-N01` — a node where the block DECLINES, so the
   five-rule tail is what publishes. What remains is the CONVERSE. A probe of the hypothesis, over every
   factor of the three batteries, finds it at: LEFTS — (32) 0 of 7,
   (33) 3 of 6, (34) 6 of 6; RIGHTS — (32) 2 of 8, (33) 1 of 4,
   (34) 4 of 4. A bare star does NOT supply a zero minimum (`zm?` reads
   the minimum pair's key, not the shortest word); a star OVER a `+`
   does. WITHDRAWN: an earlier draft of this bullet reported different
   mask figures and called the second link unproved.
  UPDATE (the reduce): the one-converse shape is now a TYPE —
  `Row★-core` plus `●-row★-reduce : Row★-core → ●-Row★` (§6.5) — so
  the open item above is not prose but one statement; and it has since
  been SHARPENED to one hypothesis (`Row★-core-free` +
  `●-row★-reduce-free`): the record-level list is record-free except at
  the two zero arms, the single-valued-right lift, and `●-dist`'s pair
  pool, where a record only ADDS a pair — while the bridge runs the
  list with NO left record at all, so ONE decline witnesses the whole
  don't-know. §7 (67)/(68) pin both statements at the (65) node and at
  the (64) family: live instance pre-rule, closed on both routes after,
  and the bridge answering everywhere measured. §7 (69) DISCHARGES that
  one hypothesis on the first node class — a bare-star left over a
  BOUNDED right: the bridge is the record-free chain at the star's
  structural pair, two arms of that chain are closed by general lemmas
  (`●-min-★rn★-zero`, `●-min-★rn★-block`), and §6.2's star-spectrum
  search publishes for every body over a bounded right, refuting the
  decline at `g64-n1` (`g69-free1`). §7 (70) then DISCHARGES it at the
  two nodes of that family whose rights are UNBOUNDED (`bounds ≡ inj₁`,
  computed: `g69-bnd3`/`g69-bnd5`): the hypotheses of the same two
  general lemmas hold there — the exact-distance block answers at the
  pump right (`g70-bl3`), the right carries its own gap-zero minimum at
  the starred one (`g70-zm5`) — so the bridge's publication at
  `g64-n3`/`g64-n5` is DERIVED (`g70-rn3`, `g70-rn5`) and the
  hypothesis is refuted at both (`g70-free3`, `g70-free5`): the whole
  (64) family is discharged. §7 (71) then makes the discharge a
  RECURSION STEP: the bridge's `●` clause is stated as a composition
  law (`●-min-★rn-spine`) and run at a NEW node class — padded-star
  lefts, one spine factor then two — whose inner legs run at the
  ACCUMULATED right the recursion itself builds (`g71-A`, bounded by
  the same computed decider, scan-total for every body: `g71-★over`);
  which arm answers there is READ from the (64) picture function
  (mask 509, the star-scan's pair branch), not assumed. What the
  general form still lacks, measured: no single predicate over the
  chain's arms is statable (a with-application is not a term —
  `NotImplemented`), and the third arm's class totality needs a
  bounded right because over a pump the arm's question is the body's
  own pair difference; the `+` clause of the bridge has no two-leg
  law (its case tree continues into the whole chain — `Missing
  with-clauses`), so no LAW covers sum nodes. §7 (72) reaches them
  anyway by dropping the shape restriction from the STATEMENT: the
  bridge being Maybe-valued, one top-level equation `●-min-★rn-go l
  ks ≡ just r` carries the discharge at ANY left (`●-min-★rn-witness`
  — `Row★-core-free`'s hypothesis read the other way); run at three
  sum-node lefts (bounded, starred, zero-free rights), witnesses
  extracted and the don't-know refuted at each, the answering arms
  read from the picture (masks 63, 159, 191). The cost is explicit:
  producing the witness is computation, not law — the general form
  moved the content, it did not remove it. §7 (73) then supplies
  the `+` clause's law after all: its `Missing with-clauses` was a
  `...`-continuation PARSING artifact, not the chain's depth
  (`●-min-★rn-sum` — legs by equation as in the spine law, plus one
  bare-`is-just` hypothesis for the fold), and the (72) family's
  sum nodes are re-discharged as DERIVATION TREES — letter-leaf
  theorems via `●-go-publish`, the spine law for the legs, the `+`
  law at the node — the first descent-direction discharge (a node
  published FROM its children, no evaluation of the node). The
  fold's verdict was computation at its OWN decisions (the leg
  records' `zeroMin?`, measured); §7 (74) made THAT a theorem too:
  `+-goM-zˡ`/`+-goM-zʳ`/`+-goM-ε` publish the fold from a gap-zero
  minimum in a leg record or ε on both sides - the corrected
  mechanism being that a with-application never unsticks behind a
  split it did not make, so the laws mirror the fold's LEADING
   `at-dec` tests and keep the refutable branches as wildcards. §7
   (75) closes the fold's LAST arm as a theorem AT A RECORD THAT
   CARRIES A MINIMUM (`+-ub-pub`/`+-lb-pubˡ`/`+-rb-pubˡ`/`+-lb-pubʳ`/
   `+-rb-pubʳ` by arm, then `+-go-pubˡ`/`+-go-pubʳ` and the fold
   `+-goM-pubˡ`/`+-goM-pubʳ`/`+-goM-pub⊎`; `●-min-★rn-sum-pub`
   replaces the `+` law's `hfold` by that record hypothesis), and
   MEASURES the boundary the theorem cannot cross: at `$ a` plus
   `($ c ● $ d)` both records ARE present, both are EMPTY verdicts,
   no cross pair exists (`Pair₂` empty — every right tree is longer
   than the left's maximum), and the fold answers its "all three
   families empty" `nothing`: `hfold` is NOT derivable from "both
   legs known". That gap is a BOUNDS gap, not an unknown truth — at
   that shape the node's OWN verdict is the empty one
   (`KnownM? (a + c●d)` = `just (inj₂ …)`, measured). The mechanism
   note also corrects (74): a with-PATTERN supplies no equation for a
   term written INSIDE the clause body, only context hypotheses are
   refined — `with … in e` names the equation, and that closes the
   `+-ub` leaves. (76) closes the ANCHOR half of that gap: the pair
   itself becomes the hypothesis (`gapped≤MaxLen`, `+-lb-pub×` — at a
   bounded left a pair of trees IS the witness the scan searches for,
   whatever the records say), with the exact complement at two empty
   verdicts (`+-lb-¬pair`) and the lift
   `+-go-pub×`/`+-goM-pub×`/`●-min-★rn-sum-pair` — §7 (76) discharges
   the (73) family's node 3, the shape (74) and (75) both miss, from
   PAIR data.
   (77) states what that boundary IS: the ordered pairs of a `+` node
   are exactly the pairs of the sides plus the cross pairs
   (`inv-NRP-+`, together with the existing `nrp-+ˡ`/`nrp-+ʳ`/`nrp-+×`),
   so at two empty verdicts with no cross pair the node's EMPTY verdict
   is DERIVED (`¬NRP-+`, `¬MGP-¬NRP`) — §7 (77) runs it at the (75)
   counterexample, and runs the inversion on the engine's own minimum
   witness at the (76) node (its shape is the cross family). Measured
   there too: the bridge does NOT lose that shape — the `●` chain over
   the declining `+` node publishes with the empty verdict by its own
   route. So the open FORMS shrink to one ENGINE note plus one class
   question: `+-lb`'s last branch could return `just (inj₂ …)` from the
   `¬ Pair₂` its own scan produced (that moves `KnownM?` off the
   star-free fallback onto the fold path and publishes nothing new),
   and a class statement for the whole chain
   is where a hypothesis can still hold — the terrain of the
   right-side rules. (78)+(79) ANSWER THAT, ON A TEST: the class of
   right factors is `zeroMin?` on the right's OWN record — a gap-zero
   minimum — and at such a right the `●` node is settled THROUGH THE
   BRIDGE, with no hypothesis about the left at all (`●-rn-go-0`,
   `●-row★-rn-0`): all twenty §7 (34) nodes stop being bits. The one
   step where the right factor is a record the engine PRODUCES — the
   bridge's own `●` clause — is carried by the SEMANTIC form of the
   class (`ZeroGap`, `ZeroGap-●ʳ`, `zeroMin?-yes`): the padding lemma
   `gap-●-pad` says the gap is preserved, which is exactly what `keyN`
   computes, so no computation about the produced witness's shape is
   asked. What is left is ONE KIND: a right whose minimum is POSITIVE
   (measured outside the class at a bare star, `g78-z-bare`), and even
   there the node publishes by other rules (`g78-other`) — the class is
   sufficient, never a restriction on the engine. (80) makes that a
   CLASSIFICATION rather than a leftover: a right factor's verdict is
   (i) `inj₂`, no related pair, (ii) `inj₁` at gap-ZERO minimum, or
   (iii) `inj₁` at a POSITIVE minimum, and §7 (80) computes the kind of
   every right the batteries use (`g80-kind`: the (34) rights and
   `r34-bc★` are (ii), a bare star is (iii), a letter or a letter
   concatenation is (i)). Kind (i) is DISCHARGED, not asked: the class
   test `flatVal? s ≡ just` + `rp? s ≡ no` builds star-freeness
   (`flat?-sf`), the star-free totality publishes the record
   (`flat?-known`), and `●-row★-flat-0` is `●-row★-flat` with the
   right's record hypothesis REMOVED; `flat?-¬zm` proves the two classes
   are disjoint, which is also why (i) still needs the left's record.
   The row therefore reaches `Row★-core-free` at kind (iii) only — and
   (81) takes a first bite out of THAT cell: the (63) criterion, read
   as a class rule instead of a search rule, says a right whose WINDOW
   LANGUAGE has a period with a member (`Periodic`, decided by `per?`)
   gives the NODE a gap-zero pair whenever the left is ` m ★ ` with `m`
   pair-free (`ZeroGap-★per`), so the node is in (79)'s class and every
   node above it is discharged by `●-row★-rn-0` — §7 (81) at the (32)
   and (33) families' own `r32-d2★ ● r32-d2★` and at the (64) family's
   two UNBOUNDED nodes. `g81-map` computes kind × class-bit for every
   right the batteries use: the three kind-(iii) rights are ALL in this
   class, and (69)'s bounded right plus (80)'s single-valued ones are
   all outside it — the class boundary is a period, so the two are
   disjoint by meaning, not by measurement. The cell is NOT closed: the
   rule's hypothesis is a NODE shape (a star over a pair-free body),
   measured at `g81-arm-S3` — the same periodic right under a LETTER
   left, where the arm declines. So a positive-minimum right under any
   other left is still the row's open question.
   (82) WIDENS THAT BITE, AND SHOWS THE TEST WAS THE WRONG HANDLE.
   `per?` is partial: a star whose body's own side was declined has NO
   side (Semilinear §9, its `mc2-none`) and is unbounded, so neither
   (69)'s class nor (81)'s test sees it — `g82-codeB` measures the pair
   (side, bounded) over the batteries' rights and that combination is
   non-empty (two rights). The class is there all the same, because it
   has INTRODUCTION RULES rather than only a decision: it is closed
   under `●`/`+`, so a compound right gets its period from a FACTOR
   (the (64) family's `g64-R3`), and it is created at a star from the
   engine's positive-value decision `posVal` (`Periodic-★` — the period
   of a star is the length of a positive member of its body), which
   asks no side at all. Composed (`ZeroGap-★★`) the statement is about
   NODE SHAPES: ` m ★ ● s ★ ` with `m` pair-free and `s` having any
   positive member is in (79)'s class, and §7 (82) discharges the row
   above two such no-side nodes and at a second left over the (34)
   family's star. `Periodic-¬bdd` turns (81)'s measured disjointness
   from a bound into a theorem. What stays open is unchanged and is
   measured again (`g82-arm-R2`): the right's class is now constructible
   for free, but the LEFT's shape remains the hypothesis, so a
   positive-minimum right under a left that is not a star over a
   pair-free body is still what `Row★-core-free` is asked about.
   (83) ESTABLISHES WHAT THAT RESIDUAL IS. The class has a CONVERSE at
   pair-free lefts (`ZeroGap-●-inv`: MinGap's `inv-NRP-●` re-reads a
   pair at the node as a pair of the right, its gap not increased, the
   other branch being a related pair of the left), which with (79)'s
   padding makes the class at a pair-free left EQUIVALENT to the class
   of the right; and the zero test is false exactly when no zero pair
   exists (`zeroMin?-no`, the negative of `zeroMin?-yes`). A kind-(iii)
   right has no zero pair at all, so at a pair-free left its node is
   PROVABLY outside the class and its test is provably false — §7 (83)
   derives the test's value at four such nodes and computes it at one
   letter left over seven rights (`g82`-style table, value 10000111 with
   a marker digit: 0 for the kind-(iii) and thin rights, 1 for every
   class right). So the open cell is not a missing zero-pair rule: no
   such rule reaches those nodes. What remains for the row at them is a
   PUBLICATION question — a rule that produces a record at a language
   with no gap-zero pair.
   (84) ANSWERS THAT QUESTION AT A PAIR-FREE LEFT, AND IT IS THE `●`
   CLAUSE'S FIRST ARM: at a left `rp?` declines the node is evaluated as
   `●-go ¬rl (KnownM? s)`, which publishes at EITHER polarity of the
   right's verdict (`mgp-●ʳ` lifts a record past the left, `inv-NRP-●`
   composes the pair-free verdict), so the right's MINIMUM never enters
   and the row needs only that its verdict EXISTS — `●-row★-¬rp`, the
   exact complement of `●-row★-rn-0` (that one asks the zero test at any
   left, this one asks no test at a pair-free left). §7 (84) discharges
   the four (83) limit rows and computes the (80) kind at those nodes:
   the right and the node give the SAME digit string, `g84-codeR ≡
   g84-codeN ≡ 3331222` — through a pair-free left the verdict is
   reproduced, positive minimum included, which is the record no zero-pair
   rule can produce. The residual is the other half of the split, a left
   WITH an ordered pair over a kind-(iii) right, where `Row★-core-free`
   is still asked; measured there too (`g84-rp-L1`, `g84-kind-L1`), that
   node publishes as well, at a positive minimum — so the missing piece
   there is the LAW about the bridge, not a publication.
   (85) ANSWERS BOTH HALVES OF THAT, EACH IN THE OPPOSITE WAY. The
   CLASS side: the (83) reflection cannot extend to a related left —
   §7 (85) measures a node, all of it star-free, whose left is kind
   (iii) (its minimum at gap 1) and whose right is kind (i) (no ordered
   pair at all) and which is ITSELF kind (ii): a gap-zero pair exists at
   the node and in neither factor, and the engine reads it. The rule
   that builds such a pair is `ZeroGap-●-fit` (MinGap `nrp-●ˡ-fit`/
   `gap-●ˡ-fit`), the MGP twin of `dgp-●-fit`: a left PAIR at gap g
   plus a right tree pair whose lengths differ by g is a node zero pair,
   since `seq₁` puts no condition on the right components and their
   difference is free to cancel the gap — exactly the derivation branch
   `¬ RP l` excludes. So the class at a `●` node is NOT a property of
   its factors, and the fit is what replaces that reading. The
   PUBLICATION side: at the (84) related-left node the bridge PUBLISHES
   — measured, and derived from the two legs by `●-min-★rn-sum-pub` with
   `hrec` from `mgp-●ʳ` — its row is discharged, and the mask `479`
   names the publisher among the record-level arms: the §6.3 pair-set
   pool, every other arm declining. No node in this battery declines at
   the bridge; the law `Row★-core-free` asks for is still unnamed.
   (86) PROVES THAT LAW FOR EVERY LEFT WITH NO PAIR, AND THE PROOF
   USES NO DATA — only the ABSENCE of pairs. `●-min-★rn-go-¬rp` (with
   the bridge-clause helper `●-min-★rn-go-●`): over a pair-free left
   the bridge forwards the right's MINIMUM through `mgp-●ʳ`/
   `mgp-inv-assoc` and publishes it, at every location and every right
   status; the induction has no `+` or `*` case because the hypothesis
   is REFUTED there by the very pairs `rp?` builds — the pair-free
   lefts are exactly ε, the letters and `●` of such. Corollary
   `●-min-★rn-go-+¬rp`: at a `+`-rooted left — always related — with
   pair-free LEGS the bridge publishes; §7 (86) derives the (84) node's
   bridge bit `g85-rn` from the legs' CLASS data alone (`g86-rn-L1`)
   and refutes the decline at it (`g86-free-L1`, `●-row★-rn-+`). The
   battery also runs the law at a pair-free `●`-chain left, where the
   record the law BUILDS is the record the bridge prints (`g86-agree`)
   and the full machine publishes too, at a positive minimum
   (`g86-kind`). What `Row★-core-free` still asks about is a left
   related through its own structure: a `●` with a related factor, or
   a `+` with a related leg.
   (87) READS THE BRIDGE'S BASE CLAUSE — and the residual's SHAPE
   changes with it. At a left that is no longer `●`/`+` the bridge is
   the plain chain `●-goM-r0` with the left's status DON'T-KNOW; the
   equation is the clause verbatim and holds AT INSTANCES by refl
   (`g87-base-i`), but NOT in general with an arbitrary chain witness
   — the chain reads its witness (probe `UnequalTerms`). The chain
   declines at NO node (87) runs: at star-over-star the
   exact-distance arm (`●-dist` inside `●-goM-d`) balances the left's
   pair against right trees and publishes a ZERO record through the
   bridge, the full machine agreeing at kind (ii) (`g87-min`,
   `g87-kind`); at the (85) node the bridge — not the full search —
   publishes through the (76) fold over the legs' EMPTY verdicts, and
   the pair it prints is exactly the one `ZeroGap-●-fit` builds
   (`g87-fit-run`, `g87-fit-same`): the fit's output is ENGINE
   BEHAVIOUR today (`●-dist` at a bare related left, the fold at a
   `+` root), and only the rule's own wiring remains open. No
   `Row★-core-free` counterexample: at base-clause lefts `h` IS the
   statement that the don't-know chain declines.
   (88) RUNS THE INSTANCES INSIDE THAT CELL — THREE DERIVED, TWO
   MEASURED, NO DECLINE. `●-min-★rn-go-●` assumes NOTHING but two
   leg equations, so its bit form `●-min-★rn-go-●-pub` states
   "publishing legs, publishing node" at every `●` root; §7 (88)
   derives publication for a `●`-chain over a star beyond a letter
   left from ONE computed record at the star base plus (86)'s law at
   the letter (`g88-rn-a`), derives it at a `+` root with a STAR leg
   through `●-min-★rn-sum-pub` over leg RECORDS — (87)'s zero record
   and (86)'s — asking pair-freeness of NEITHER leg (`g88-rn-c`),
   and at a STAR left over a bounded POSITIVE-minimum right measures
   the §6.2 scan answering positively at right and node, the full
   machine agreeing at kind (iii) (`g88-mb-pos`, `g88-mbN-pos`,
   `g88-kind-mb`). The chain with the star at the FAR LEFT publishes
   by MEASUREMENT only — its star leg reads the accumulated right's
   record, and projected Σ-records do not force (`g88-bit-b`). `h`
   refuted at every instance; the cell's question is unchanged.
   (89) ANSWERS THAT QUESTION — `Row★-core-free` IS REFUTED. The
   counterexample: star over a RELATED body (`r32-mb★`, (32)'s
   key-0 record) over a LETTER right — every premise holds, the
   don't-know bridge declines (`g89-bridge-nothing`), and the type
   applied to the instance is `⊥` (`g89-cex✗`). The two-hypothesis
   `Row★-core` SURVIVES the same node: the record list with the
   left's verdict ANSWERS (the zero-minimum forwards through
   `mgp-●-0`, `g89-list-answers`) and the machine publishes
   (`g89-machine`) — the (34) reduce through `Row★-core` is the
   path. The same battery measures the chain's COMPLETE star-free
   arm (`sfM`) answering at a related star-free left with no
   length-slack pair (`g89-sf-chain`): no star-free shape probed
   here declines at the chain — the only left that declined is a
   STAR one, where a related body's zero record is exactly what the
   list forwards.
   (89) also DERIVES (88)'s measured-only `●`-chain node with the
   ↓-extracted verdicts, `refl` equations and `●-min-★rn-go-●-pub`
   (`g89-derived`): the Σ-opacity was a probe artifact.
   (90) CLOSES THE FIRST CASE OF `Row★-core`, IN GENERAL — the star
   left with a RELATED body: `star-zeroPair-RP` swaps a body ORDER
   pair to a key-0 star pair (the `lift-swap` data `mgpZ?` reads),
   `zeroMin?-min` runs any record bounding a zero pair through its
   own zero test, and `●-goM-pub★` concludes the record list NEVER
   declines there — any right status, any left record. `●-row★-core-★`
   refutes the residual's hypothesis pair at the whole family with
   the bridge side unread; §7 (90) runs it at the (89) node and at
   a NEW star-over-star node (both unbounded, machine agrees at kind
   (ii)); the pair-free-body control fails the hypothesis (`RP-●¬`
   at two letters) and stays open — `★-min-bound` says its star
   carries NO zero pair.
   (91) LIFTS THE STAR FAMILY CLOSEDNESS TO THE ORACLE:
   `KnownM?-★rel` — at ` (m ★) ● s ` with `RP m`, `KnownM?` never
   declines and NO right hypothesis is read. The `●` clause is
   mirrored one with-level at a time: the star's structural pair
   closes the `rp?`-no arm, `★-knownM` the declined-record arm, and
   past the published record the goal EXPOSES `●-goM`'s first
   scrutinee, whose decline `zeroMin?≢no-★rel` refutes — so the
   bridge arm (the (89) decline) is never reached. §7 (91): the
   don't-know predicate refuted at the (89) node by law, the
   headline verdict printed there, and a never-measured node (that
   left over the no-slack ` c + (c●d) `) settled with machine
   agreement.
   (92) PINS THE BRIDGE AT A `●` SPINE: `●-rn-●-desc` — a bridge
   decline at ` ( x ● y ) ● s ` is EXACTLY a leg decline (far factor
   at the original right, or near factor at the accumulated right);
   the (89) decline propagates through padding (`g92-n5✗`) and the
   lemma re-reads it as a leg fact (`g92-pin`). MEASUREMENTS at the
   open families — `+`/`●` roots with related factors over the
   kind-(iii) rights — show the oracle AND the bridge publishing at
   every node formed; the (89) star leg over the pair-carrying
   ` L1 ` publishes (`g92-leg-rn-bit`): the (89) decline is a
   star-over-letter-right effect. First row-shaped fact at a
   complete-legged spine (`g92-n4-law`, the descent read backwards).
   (93) RUNS THE ASCENT AT THE (92) FAMILY: first DERIVATIONS with a
   STAR leg over a related body — star legs BY VALUE over both
   kind-(iii) rights (discarding branches closed by hand pairs:
   `star-cons-nil` seq₁-lifted at EQUAL right components, with the
   `>ⁱ`/`>` polarity note — the raw constructor needs its own
   `sub`); the `●` spine then published by `●-min-★rn-go-●-pub`
   (pair-free near factor through (86)'s law), the `+` root by
   `●-min-★rn-sum-pub` from the two leg records, and a never-built
   node ` b ● (mb★) ` over ` d2★ ` published, machine-agreed, full
   verdict printed (`g93-decD`). The row residual `h` is REFUTED at
   every one of these nodes. No new lemma: the measurements become
   compositions.
   (94) CLOSES THE FAMILY UNDER SPINE PADDING, BOTH POLARITIES: the
   deep spine ` ( ( b ● b ) ● (mb★) ) ● L1 ` publishes BY LAW —
   (93)'s composition plus the new leg kind, the PAIR-FREE PREFIX
   ` b ● b ` through (86)'s law (`¬ RP` read off the machine's
   `rp?`); machine agreement and the full verdict at the deep node,
   row residual refuted. Over the letter the same pad DECLINES, and
   the (92) descent PINS it at the (89) leg at the original right —
   the near alternative refuted UNCONDITIONALLY (`g94-pin✗`). The
   publish-claim composes along spines; the residual-PAIR claim
   still does not.
   (95) MEASURES THE LAST CASE-MAP FAMILY — star over a PAIR-FREE
   body, ` d2★ ● s `, at six right kinds: the bridge AND the
   oracle publish EVERYWHERE (the bridge arm genuinely reached: the
   left's zero test provably NO, its RP YES). Classes recorded via
   kind bits: ZERO at ★ over ★ with both bodies pair-free
   (contrast (90)), POSITIVE elsewhere; full verdicts print at the
   sharpest nodes. The (89) decline ISOLATED as a body×right
   interaction — the same right carries a declining related-body
   star and a PUBLISHING pair-free-body star. No law covers these
   lefts (`KnownM?-★rel`/`●-row★-core-★` ask the absent body
   pair); after (95) the machine speaks at EVERY probed shape —
   every open item is a proof.
   (96) PROVES THE FIRST LAW FOR THAT FAMILY: at a star over a
   PAIR-FREE body the bridge NEVER declines — `●-rn-★¬rp` (bounded
   right: the `Unbounded` refutation is the only hypothesis, NO
   minimum asked) and `●-rn-★0ʳ` (zero-min right, any shapes). The
   chain is mirrored at the GOAL position in evaluation order;
   mechanism measured: refinement is inert only at a clause's own
   WITH-application, so the bridge step is pure CONVERSION (the
   star's `rp?` witness is explicit) and the star arm's internal
   scrutinees are decided BEFORE its result. §7 (96) restates the
   whole (95) battery as corollaries and PINPOINTS the one node
   neither hypothesis reaches (` d2★ ● d2★ `: unbounded right with
   a POSITIVE record, `g96-✗-U3`/`g96-✗-z3`) — the meet arm
   answers it; its law is the family's remaining edge.
   (97) CLOSES THAT EDGE: `●-rn-★pmp` — the MEET-ARM law: at the
   star over the PAIR-FREE body over any right whose meet
   DECISION `cat-zero-pmp?` publishes (pump descriptor of the
   right + pair-free body — the (64) computed decision; the
   right's boundedness, body and zero status NOT asked), the
   bridge never declines. Node (iii) ` d2★ ● d2★ ` restated as a
   corollary (`g97-row-n3`); the decision bit at the node is
   `refl` (no hand hypotheses — the (64) mechanism). A
   NEVER-MEASURED shape published by the law AND machine-agreed:
   ` d2★ ● mb★ ` — star over a pair-free body over a star with a
   RELATED body, the (89) left's own body (`g97-n7-*`). THE
   (95) BATTERY IS NOW FULLY DERIVED: bounded rights by (96),
   zero-min rights by (96), pump-descriptor rights by (97).
   Mechanism note added to the record: at the unbounded branch
   the chain auto-reduces through the declining star arm and the
   shape-failing padding arms (no splits needed); returning to a
   sibling branch after a nested chain needs the (91) explicit
   full-LHS clause style — dot syntax mis-attaches (measured).
   (98) THE ORACLE SIDE OF THE FAMILY: `KnownM?-★¬rp`/`KnownM?-★pmp`/
   `KnownM?-★0ʳ` — the three (95)-battery bits (`g95-n*-mach` and
   friends) become COROLLARIES of laws stated at the ORACLE
   `KnownM?` itself, over a pair-free-body star left. Hypotheses:
   the record bit `hs` plus the same s-level/value-level bits as
   the bridge laws (`¬rm`/`¬Us`, the `cat-zero-pmp?` bit `p0`, the
   value-level `zm?` bit `z` — the `●-row★-0ʳ` form). MECHANISM
   (measured, P98 rounds 1-9): past the oracle prefix the refined
   `e` is the FROZEN with-application of the generated clause
   functions — NO equation bridges it to a plain call (the v7
   delegation to generalized cores died on this: `trans (sym refl)`
   does not convert a with-app spine), and a re-split whose
   patterns are only wildcards does NOT fire the engine case tree
   either. What DOES drive the chain: writing `with` on the
   engine's OWN scrutinees, in order — each whole-call split fires
   the matching engine clause, given the ARGUMENTS match: the
   star's RP pair is CONCRETE (the `minTree`-built witness, same
   as the `no ¬r★` refutation's) and must be spelled, an opaque
   pattern variable fails. So each law mirrors the engine case
   tree IN PLACE; `●-goM-flat` (no internal with) matches as a
   plain call; its `just` arm refutes directly. SYNTAX learned: a
   sibling section of an outer split ENDING IN A NEW `with` cannot
   be an ellipsis line once a deeper nested with has been opened —
   UnexpectedWithPatterns; it must be an explicit clause restating
   the FULL pattern vector since the definition head, including
   EVERY intermediate with-scrutinee (one missing `●-goM-flat`
   result shifted a 10-pattern vector: WithClausePatternMismatch);
   the (97) `inj₂ bb` clause is that idiom. A probe note goes on
   the record: SumDriver's last ``` fence closes at the file's
   prose tail, so appending a probe block AT EOF puts it in PROSE
   — it "compiles" while checking NOTHING; probe blocks must sit
   inside a code region.
   (99) THE RESIDUAL HUNT AT THE FAMILY — A MEASURED NEGATIVE
   (`SumTests` §7 (99)): ten adversarial rights at the
   pair-free-body star left ` d2★ ` — bare star, star as each
   child of `●`, `+` into a star, stars over `●` bodies (with and
   without an order pair), `●` of stars, star over stars — plus a
   BOUNDED positive-record control. The residual's triple failure
   (unbounded right, declining zero test, declining pump) NEVER
   APPEARS: the BRIDGE `●-min-★rn-go` publishes at ALL TEN right
   records, so `●-row★-rn` discharges every node's decline BY LAW
   (`g99-row-n1…n10`, the child-known bits all `refl`); the pump
   declines only at the control, and the zero test passes at the
   three zero-class rights. MECHANISM: the bridge's KGap argument
   may be passed RAW (`KnownM? s`, unreduced) — the law's `rn`
   hypothesis is then the SAME refl as the measured bridge bit;
   the (98) `g98-hs` bit-helper discharges both child-known
   hypotheses from bare `refl`. The row's residual stays
   measured-empty over the enlarged family; the general row
   remains the research step.

---

   The don't-know §7 (25)
  observed at the former `+-rowM` exception is CLOSED: the `+-ub` window at
  a PAIR of concatenation sides is decided from the sides' descent
  data (`desc-cls`/`win-cc`, Semilinear §8) and §7 (25) answers `0`
  — NO constructed shape declines at `KnownM?` any more; the
  declined-side exception is closed by the no-side theorem
  (`sfSide-bdd`/`noSide-zeroPair`/`noSide-zeroMin` — the §7 (26)
  pre-emption promoted to a proof). The strongest `●` shape probed
  against the row, a MIXED UNION UNDER a concatenation over a related
  star-free left, PUBLISHES at four taggings (§7 (28), `SumRow`);
* `●-goD` + `uniq?` (MinGap): the DGP side of `●` over a
  derivation-free LEFT is COMPUTED — both hypotheses of `dgp-●ʳ`
  (`¬ RP l` from the complete `rp?`, and `Uniq l` from `uniq?`, decided
  structurally: yes exactly at ε, letters and `●` of unique factors)
  are data, so no hand-written uniqueness proof is needed any more;
  §7 reads `dgapSC (b2b ● b2b★) = 2` and the published EMPTY verdict
  at `b2b ● c`;
* `dgp-●-0ʳ` (built from MinGap's hypothesis-free pad
  `dnp-●ʳ-pad-self`/`dgap-●-pad-self`) + `zeroDMin?`/`●-goD-0ʳ`: a `●`
  whose RIGHT factor's DGP sits at LONG-GAP 0 publishes a node DGP at 0,
  asking NOTHING of the left — the pair survives the same-tree padding
  (the seq₁ case would relate the padding tree to ITSELF, `no-ᵍ-self`),
  the padding cancels in the long-gap, and 0 bounds every long-gap, so
  the minimality is free and the node's pair family is never inverted.
  The DGP twin of `mgp-●-0ʳ`; `zeroDMin?` reads the computed number
  `dgapP`, so the rule is a test, not a hypothesis. The first D rule at
  a `●` with a MULTI-VALUED right and a STAR-CONTAINING left;
* `dgp-●-fit`/`●-goD-fit` (+ `fit-test?`/`absorb-tree`, built from
  MinGap `dnp-●ˡ-pad²`/`dgap-●-pad²`): a `●` whose LEFT factor carries a
  DNP pair publishes a node DGP at 0 whenever the RIGHT factor has two
  trees whose length difference absorbs that pair's long-gap — padding
  the pair's SHORTER tree with the LONGER right tree makes the two
  differences cancel (`dgap-●-pad²` ADDS them: no cancellation, and no
  hypothesis about the padding at all), and the minimality is again free
  at 0. Both inputs are COMPUTED: `bounds s` gives the MAX tree (the
  BOUNDED case, question `pair difference + minLen ≤ maxLen` by `_≤?_`
  on the numbers, with `minTree s` as the other padding) or
  `Unbounded s` gives an absorbing tree via `bigTree` (the UNBOUNDED
  case, NO question). The record contributes only its PAIR, so this is
  the other D rule at a `●` with a star-containing left and a
  multi-valued right — `dgp-●ʳ` asks `Uniq l` (no star is unique: a
  forest against its own extension), `●-goD-flat` asks a single-valued
  right, and the exact enumeration needs a tree list a star does not
  have. It is also why there is NO left-side twin of the rule above: a
  zero difference fits EVERY range. §7 reads (11) the right-side zero
  record (`dgap-★-c2`: `dgapSC ((c●c)★ ● (b + b●b)) = 0` at a star over
  a PAIR-FREE body) and (12) the fit rule — `dgap-★-fit`:
  `dgapSC ((c●c)★ ● ((c●c) + ε)) = 0` (a bounded range of 2, exactly
  one body of that star) and `dgap-fit-ub`: `dgapSC ((d●d)★ ● (d●d)★)
  = 0` (unbounded right) — both nodes were don't-knows one increment
  ago — and the (11) node decides `dec-Long?` YES over the span-2 right
  `rM3` with `Iso` refuted (`dec-LP-★-c2`, `dec-LP-★-sum`): the first
  star-containing LEFTS carried to a headline decision through a DGP
  record;
* `dgp-●-min`/`●-goD-min` (+ MinGap `lb-DNP-●`): a `●` over a
  BOUNDED right whose OWN published minimum `R` satisfies `R ≤ L ∸ M`
  (`L` the left's published minimum, `M = maxLen` of the right from
  `bounds s`) publishes `R` — the FIRST non-zero publication at a `●`.
  The witness is the right pair lifted past any left tree
  (`dnp-●ʳ-pad-self`, gap unchanged by `dgap-●-pad-self`); the bound
  for all other pairs is the two-case inversion `lb-DNP-●`: a node DNP
  pair has either DIFFERENT left trees — a DNP pair of `l` (else
  `seq₁` lifts), and its long-gap is at least `L ∸ M` because the two
  paddings can cancel at most `maxLen` — or EQUAL left trees — the lift
  of a DNP pair of `s` (else `seq₂` lifts), at least `R`. No
  hypothesis on either regex is needed, because `DNP` already excludes
  both premises of a node derivation; only a TREE-EQUALITY decision
  (`tree-≟`) is used. The test is decidable because both records are
  KNOWN and the max length is COMPUTED. An UNBOUNDED right needs no
  such rule: the left infimum there is 0, which is the FIT rule's case
  (§7 reads (13): `dgap-min-c4` `dgapSC (((c●c)●(c●c))★ ● rM3) = 2`,
  the test holding at its boundary `2 ≤ 4 ∸ 2`; the nodes that used to
  be its ablations are closed by the PAIR rule below — `KnownD-pair-a2`
  (a 3-letter CHAIN star, its star value `dgap-★-c3 = 3` being the
  PAIR-FREE body's `lift-dmin` value, over the SAME right `rM3`, where
  the test fails at `2 > 3 ∸ 2`) and `KnownD-pair-a1` (widening the
  right to `rM4 = ((c●c)●c) + ε`, max 3, min 0, own minimum the `RL`
  cross pair at 3, `3 > 4 ∸ 3`.) The rule is one-sided: it publishes
  the RIGHT minimum only — its other side is the PAIR rule below.;
* `dgp-●-pairR`/`dgp-●-pairRˡ`/`●-goD-pairR` (+ MinGap
  `lb-DNP-●-pairR`, `∸-ext`, `∸-spread`): the `●` rule that closes the
  window `●-goD-min` leaves. It compares the two families on the right
  factor's WHOLE LENGTH RANGE `M ∸ m` (`m` its MIN length, from
  `minTree s`) instead of on `M`, and publishes the SMALLER of `R` and
  `L ∸ (M ∸ m)` — the case `m ≡ 0` of the comparison is exactly the MIN
  rule's test, so the two agree where both fire. WHY `M ∸ m` and not
  `M`: a node pair with DIFFERENT left trees is a left pair padded by
  TWO right trees, and their contributions CANCEL down to their
  difference; the shorter one has length at least the factor's MIN
  length, so the cancellation is at most `M ∸ m` (`∸-spread`, reading
  `(lv ∸ lu) ∸ (M ∸ m) ≡ (lv + m) ∸ (lu + M)` via `∸-ext`). The witness
  is the achieving side's, and both sides are DECIDED by computation:
  the right pair self-padded past any left tree when the comparison
  holds, otherwise the record's left pair padded at the two EXTREME
  TREES of the factor (`bounds s` gives the max tree and its length
  equation, `minTree s` the min tree and its own), whose gap IS
  `L ∸ (M ∸ m)` by `∸-ext` + `dgap-●-pad²`. Together with FIT (which
  covers every UNBOUNDED right) and MIN, this makes the D record at `●`
  complete over a BOUNDED right whenever BOTH child records carry a
  DNP pair: the dispatch cannot stall on a numeric question any more. §7 reads
  (14) the right branch at a right whose MIN length is non-zero,
  `dgap-pair-r`: `dgapSC (((c●c)●(c●c))★ ● ((c⁴) + (c²))) = 2` (MIN
  declines at `2 > 4 ∸ 4`, the PAIR test holds at its boundary
  `2 ≤ 4 ∸ (4 ∸ 2)`; the right's own value read directly as
  `dgap-sPair = 2`), and the left branch one letter later,
  `dgap-pair-l = 1` (`3 > 4 ∸ (5 ∸ 2)`, right value `dgap-sPairBig = 3`)
  — the two nodes differ in that comparison alone; plus the two former
  don't-knows `dgap-pair-a1 = 1`, `dgap-pair-a2 = 1`.
  Records are never MISSING (§6 TOTALITY, `KnownD-known`): every
  factor has one, so the rule's hypotheses are always DATA. A right
  record that reads `inj₂` (proved ¬ DNP) is a single-VALUED right —
  the exactness of `flatVal?` (`not-flat→dnp`) — and the single-
  valued dispatch covers it; the numeric window the MIN rule left is
  closed by PAIR unconditionally.
* the new records AT THE HEADLINE (§7 (15)): `dec-Long?` at a `●` runs
  its residual leg `lp-●-resid?` on the LEFT factor's DGP record, so a
  node the MIN/PAIR rules decide is an INPUT to the headline one level
  up. `dgap-pair-1`/`mgap-pair-1` read both numbers of the node the PAIR
  rule settles at 2 (`((c●c)●(c●c))★ ● ((c⁴)+(c²))`), and over the
  span-2 right `rM3` BOTH witness questions come back NO — the node
  carries an `Iso` **YES certificate**, the first one reached over a
  star-containing left through a DGP record (`dec-Iso-pair-1`). At the
  two nodes whose left factors the PAIR rule settled at 1 the witnesses
  exist on BOTH sides and `Iso` is refuted (`dec-Iso-pair-2`,
  `dec-Iso-pair-3`). The record itself was read at five deeper nestings
  — the new nodes under further `●`s, over sums, and over UNBOUNDED
  factors (`KnownD-deep-1..5`) — every one answers.
  CLOSED as a THEOREM (§6 TOTALITY, §7 (16)): `KnownD-known` proves
  `KnownD? r ≢ nothing` for EVERY `r`. The audit's prediction was
  right about the LEFT split (`RP→DNP` + the exactness of `uniq?` via
  `¬DNP→Uniq`) but not about where the work was: the `●` TAIL is a
  four-deep with-definition whose rules re-read the SAME computed
  values (`bounds s`, `minTree s`), and an Agda with-clause refines
  only occurrences already exposed in its goal — a deeper group
  re-opens those calls UNrefined. The fix was to make the tail and its
  FIT rule take the computed values as PARAMETERS (split once, in the
  defining clauses), plus two exactness facts: `dnp?` answers nothing
  only at a single-tree star-free regex (`dnp?-chain` — the asymmetry
  step the audit predicted lives in `RP→DNP`/`¬DNP→Uniq`), and a
  factor without one flat length carries a DNP pair (`not-flat→dnp`).
* `sfM-go`/`sfD-go`: `●` whose left factor HAS a related pair falls
  back to the exact finite search whenever the node is star-free
  (`mgapSC (mb2 ● b3) = 1`, §7 — `mb2` has the `choice-lr` derivation,
  so the node's only ordered pairs are the 5/4-letter trees);
* `minNrp?`/`sp-●-right-min` (§6.4): the `●` residual leg of the
  witness search (Descend `sp-●-right`) fed by the min-gap status
  instead of the first pair the structural search reaches. The leg's
  bounds test is monotone in the fuel gap, so the published MINIMUM
  pair is the best possible fuel: the leg is exact at every left with
  a KNOWN status (a failed test at the minimum pair fails at every
  pair; an `inj₂` status refutes the fuel itself). §7 reads the
  witness at `lM = (d³ + d²) ● (e + e²)` over `c + ε`: the structural
  pair (gap `1`) fails the test at range `1` and the unfueled leg
  answers nothing, the published gap-`0` pair passes it.
 * `rp-●-padˡ` + the `●-goM-★` TRAILING clause (§6.2-quater, §7 (17)):
   the spectrum scan now also reads a left `r ● (m ★)` — a star
   PRECEDED by one factor. The transport pads the star's related pair
   with ONE TREE OF THE PRECEDING FACTOR on both sides (`seq₂` at
   EQUAL trees), so nothing of that factor is asked — no pair, no
   star-freeness — only `anyTree r`, which every regex has. At an
   UNBOUNDED right the scan's PUMP branch needs no finite tree list,
   so the zero balance through this transport is found there — the
   following-shape twin `rp-●-pad` reaches the same branch, and the
   generalisation of both to ARBITRARY spines is the `CT?` entry
   below.
   §7 (17) is the ABLATION:
   `trail ● (e●e)★` — spine `Xt` carries a `choice-lr` pair (its own
   record reads 1), the pump realises only EVEN distances so no left
   pair balances, the left is not star-free, the right is unbounded
   and its own minimum is 2 — `nothing` before this increment, `0`
   after, and 0 can only come from a star pair of difference 4 (two
   body trees) against a distance the pump realises at 4.
 * `CT?` + the rewritten `●-goM-★` (§6.2-quater, §7 (18)): the
   spectrum scan reaches its star core through ANY spine of `●`s and
   `+`s, not one hardcoded padding factor. The core search returns the
   core AND the transport, built step by step: `rp-●-pad`/`rp-●-padˡ`
   pad through a `●` factor with ONE sibling tree (equal padding —
   `seq₁`/`seq₂` ask nothing of it, the difference cancels), and the
   new `rp-+ˡ`/`rp-+ʳ` inject through a sum branch (`choice-ll`/
   `choice-rr` add nothing to the lengths, the difference is
   UNCHANGED). Nothing on the path is asked of any factor, so
   `CT? l ≡ nothing` exactly when `l` is star-free — the same
   totality fact as `sf?`, but constructive the other way: it BUILDS
   the witness transport. CONSEQUENCE (with the pump branch of
   `●-mult`, which needs no finite tree list): a `●` node whose left
   syntactically contains a star over an UNBOUNDED right is settled
   at `0` at any nesting — §7 (18) reads the two-padded node
   `((d₃★ ● c) ● c) ● e₅★` and the sum-spine node `(d₃★ + f) ● e₅★`,
   both `nothing` before this increment (probed), `just 0` after; the
   exact-distance rule CANNOT reach them (the body lengths 3, 5 make
   every record difference a multiple of 3, the pump realises only
   multiples of 5, and the cross gap `3 ∸ 1` of the second is
   neither), so the answers come from the scan. The one-padded shape
   (`mgap-●-core1`) is the regression guard for the rewrite.
 * The NO-OBSERVED-DON'T-KNOW audit (§7 (21)–(23)): every constructor
   combination whose engines were at some point don't-know families
   publishes a VERDICT — `+` at two pump sides with no zero minimum
   either side (window decides `1`), `+` with an EMPTY-verdict child
   (`0` at the ε-tree cross), `●` at bare-pump, mixed-union and
   two-pump-union rights, bridge peels into UNBOUNDED accumulated
   rights, stars inside `+` branches and over pair-carrying `+`
   bodies, RP-FREE lefts over star-containing rights, and `●` over a
   MON right (the star at the head of the right `●`-spine — a side
   shape the battery had missed: `Sem-side` flattens `mon` to a PUMP
   (`mon-side`) and §6.3 computes the positive minimum EXACTLY —
   `KnownM-●-monright` = `1`) — and (23) adds the instances of a NEW
   DESCRIPTOR stall (`Sem-side`'s `⊕` arm declines a side that is
   itself a union spine — `lenSL` builds one at a `●` inside a mixed
   union, Semilinear §8 `sd-⊕∪`): the ORACLE reads `0` at every such
   instance, the zero arms outracing the side consumer — and (24)
   pushes the SAME family to instances the zero arms MISS (both child
   minima `1`): there the SIDES are consumed and the window is
   answered COMPONENTWISE, so the node PUBLISHES (`nd-node-min` =
   `0`); PAIRING two such shapes moves the question to the window at
   a PAIR of concatenation sides — ANSWERED now, from the two sides'
   descent data (`desc-cls`/`win-cc`): the node publishes at `0`
   (25) (while a STAR child never reaches that leaf: the zero arms
   pre-empt the row on the star's
   gap-0 pair, (26)) —
   and the LAST
   suspected stall family is NOT REACHABLE: a star body cannot BE a
   star (`ε∉?` at a star is `no`) but MAY hold one under `●` — then
   the body carries a related pair and the outer star reads `0` at
   its swap pair (`mgpZ?`/`lift-swap`, `KnownM-★-starbody`); every multi-star spine has a node whose
   right factor contains the next star, and that node is a `CT?`
   pump-zero, with the zero lifting through `mgp-●-0`/`mgp-●-0ʳ`/
   `mgp-+ˡ0`/`mgp-+ʳ0` to the top, whatever the outer right is
   (EMPTY-verdict, pair-carrying, deep — all `just 0`); two stars as
   `+` branches is the ε-cross rule. What remains for a TOTAL
   `Dec (Iso r)` is the TOTALITY of `KnownM?` — and its EXACT shape
   is now fixed (§6 TOTALITY-M): the structural induction is
   written (`KnownM-known`); the star row (`★-knownM`, `mgpZ?`
   computes every body), the derivation-free-left `●` row
   (`●-norowM`, `●-go` composes either right verdict), the fallback
   (`sfM-go-nothing`: declines only at star-containing regexes) and
   the `+` row are THEOREMS — and the pair transport the `+` row
   needs is a theorem too:
   `nrp-of-¬sf`, a star-CONTAINING regex carries an ORDERED related
   pair (the star's `star-cons-nil` witness lifted through the `CT?`
   transports), so the EMPTY verdict is only ever a star-free fact.
   The `nub` hypothesis of `+-rowM` is DROPPED this increment: the
   blanket `+-row` (NO hypothesis) is a THEOREM. Its two open leaves
   were closed one per increment: the pair of CONCATENATION sides
   (§7 (25), the former counterexample, now PUBLISHES at `0` — the
   window decision `win-cc` from the descent datum of both sides,
   Semilinear §8), and the DECLINED-SIDE child — the NO-SIDE
   THEOREM this increment: `sfSide-bdd` (a STAR-FREE regex publishes
   a BOUND — the `Sem-side` merges are now TOTAL on published sides
   via the value-preserving `∪-merge`/`⊕-merge` refactor) forces a
   STAR below a declined side, and that star's swap pair reads key
   `0` (`star-zeroPair`), carried up by the key-preserving lifts —
   so the `+-goM` zero arms pre-empt the scan on a no-side child
   (`noSide-zeroMin`, the §7 (26) pre-emption promoted). The
   window-leaf totality at PUBLISHED sides is
   `minDiff-ub?-just` (Semilinear §8/§9). The ONE remaining
   proof gap is the RELATED-left `●` row AT A STAR-CONTAINING NODE
   (`KnownM-known-sf`: the row is asked only where
   `sf? ( l ● s ` loc ) ≡ no ¬sf`, because `KnownM?-sf` settles every
   star-free regex)
   — the star-position analysis
   — the §7 (21)–(22) audit promoted to a proof.

Open:

* `KnownM?` at `+` with BOTH sides unbounded is CLOSED whenever the two
  length descriptions have computable sides (`+-ub`: `Sem-side` +
  `WindowSide?` + `minDiff-ub?` of `Semilinear` §8, the scan anchored
  at the gap of the pair `pair₂-ub` constructs) — `mgap-+-nz` reads
  `just 0` at locs 203–204, the shape with no ε-tree and no zero
  minimum on either side. The former honest gap of that
  engine — `Sem-side` answering `nothing` for a `mon` whose body is
  not pinned to one value (`((b●b) + b)★`: body lengths {1, 2}) — is
  CLOSED: the body is bounded, and the head bound `p·u` is the Apéry
  computation over `mon` (`Semilinear` §7 `hb-mon-bdd`, read back as
  §9 `sd-mb2`); the same holds for a `mon` over a PUMPED body — the
  two-moduli bound `p · (hbA + addP p pA)` (`Semilinear` §7
  `hb-mon-pmp`, read back as `sd-★-pmp` and the window check
  `win-★-pmp`), and likewise over a MIXED UNION body (one branch
  bounded, one pumped) at the LARGER branch bound (`Semilinear` §7
  `hb-mon-∪`, `hb-mon-∪ᵖ`, read back as `sd-∪ᵇᵖ`, `sd-∪ᵖᵇ`). A
  `Sem-side` `nothing` now occurs only where the body has no positive
  value, or where the BODY's own side is a concatenation — `mon-side`
  declines an `sdd-cat` (§7 `sd-cat-mon`; such a child is now
  proved pre-empted by the zero arms — `noSide-zeroMin`, §7 (27))). Every union spine,
  at any depth, closes at the largest leaf
  cap (`Semilinear` §7 `spine-of?`, `hb-mon-∪ⁿ`, read back as
  `sd-∪ⁿ`, `sd-∪ⁿ²`). As
  SOON as one side has a zero minimum the node is settled without any
  window (`mgp-+ʳ0`, read back at locs 205–206). `KnownD?` needs
  no window — the RL family is unconditional — so the DGP side of `+`
  is complete.
* `KnownM?` at `●` over a RELATED left factor whose minimum is
  NON-zero and whose node is not star-free: CLOSED when either child
  is settled at `0` (`mgp-●-0` through `seq₁`, `mgp-●-0ʳ` through
  `seq₂`; `mgap-●-nz` at loc 199 reads `just 0`) AND whenever the
  EXACT-DISTANCE rule finds a balance (`●-dist`, §6.1: the minimum
  pairs of two stars balance at `2 + 0 = 0 + 2`, `mgap-●-dist` loc
  208; a left factor with NO ordered pair — only a DEFICIT pair —
  balances across a star, `mgap-●-def` loc 217). A star-free node is
  answered by the enumeration — NOW A THEOREM AT EVERY STAR-FREE REGEX
  (`KnownM?-sf`, §6 TOTALITY-M; read back at the §7 (29) row shape with
  its star replaced by letters) —, a derivation-free left by
  `●-go`/`●-goD`. What is NOT closed is the COMPLETENESS of the
  balance search: a node pair of gap `0` exists exactly when the
  length set of `s` realises a PAIR `(n, n + g)` for a signed
  difference `g` of a related pair of `l`. That pair-distance
  question is decided COMPLETELY by `Semilinear` §8 (`Dist?` +
  `realize` → `●-pad-sem`) at every computable side (bounded scan;
  a single pump, non-multiples decided at the head bound by
  `dist-ub`; crosses by the full union scan, at ANY nesting by the
  spine descent `dist-ub-∪ⁿ`), and the `minTree`-
  anchor `at-dec` searches catch the rest of the computed
  witnesses — so a `nothing` from `●-dist` REFUTES the tried
  differences when the right side data is computable; what remains
  is ENUMERATING which differences a related pair of `l` can have
  (pair sets, not length sets: item 1(b)). Two shapes escape that
  enumeration: a SINGLE-VALUED right factor with no related pair,
  where the node's pair set IS the left's (`mgap-●-lift`); and a left
  built over a star: when the star's body has NO related pair the
  star's WHOLE difference set is the set of its LENGTHS
  (`★-min-bound`), decided and walked through the length description of
  the star at any computable right side (`●-mult`, `mgap-●-spectrum`,
  `mgap-●-spec-multi`) and carried through a padding factor of the left
  by `rp-●-pad` (`mgap-●-spec-seq`); when the body HAS one the node is
  settled at 0 by the zero rules (`mgap-●-bodypair`). The POSITIVE
  minimum after a refutation is settled for the BARE star over a
  pair-free body by the record scan of §6.2 (`●-min-★`, `mgap-●-pmin₁`
  –`mgap-●-pmin₃`): at a bounded right with KNOWN status the seq₁
  family is exhausted by the forest-weight scan and the seq₂ family is
  bounded by the right status — the other two star rules add nothing to
  enumerate. What remained of item 1(b) at a star left — a PADDED left
  `(m ★) ● r` with a POSITIVE minimum at a multi-length right, which
  adds a third family (the pairs of `r`) — is CLOSED at a BOUNDED
  right by the flagged record scan of §6.2-bis (`●-min-★seq`,
  `mgap-●-pmin₄`): the third family runs over the padding's complete
  pair list, and the star family's r-trees are a shift bounded by
  `maxLen r`. At a SINGLE-VALUED pair-free right the padding
  transports the left status wholesale (`●-goM-flat`), and a zero
  balance through the padding is found by the spectrum scan
  (`rp-●-pad`, `mgap-●-spec-seq`); at an UNBOUNDED right the node is
  now CLOSED at `0` at ANY nesting and through any sum spine: the core
  search `CT?` runs the scan at every star-reaching left and the
  scan's PUMP branch answers unconditionally (`mgap-●-core2`,
  `mgap-●-core+`, §7 (18)) — a POSITIVE minimum never arises there.
   What stays open is a BOUNDED right whose scan REFUTES and whose
   shape goes beyond the record scans. The multi-factor `●` spine is
   CLOSED since the re-association bridge (§6.2-quinquies: the tree
   maps `rn3`/`ln3` are a length-preserving order ISOMORPHISM — a
   local copy of PDInstance's `inv-assoc` with the `seq₁`/`seq₂`
   case split — and `mgp-inv-assoc`/`rn3-NRP` carry BOTH verdicts
   back), so §6.2 runs at the bare star over the accumulated right
   factor at ANY spine depth (`mgap-rn-2p`, `mgap-rn-3p`, §7 (19),
   values EXACTLY `1`). A `+` at the spine's far end is
   CLOSED since the DIST bridge (§6.2-sexies: `rdist`/`ldist` relabel
   the branch path across ` ( a + b ) ● s ↔ ( a ● s ) + ( b ● s ) ` —
   a constructor bijection with word lengths UNCHANGED, the order
   mirrored clause by clause — and `mgp-ldist`/`rdist-NRP` carry the
   `+` window fold's verdict back across it; the CROSS pairs between
   the branches are contributed by `+-goM` itself (`mgap-dist-1`,
   `mgap-dist-2`, §7 (20), values EXACTLY `1`; the pre-change stalls
   machine-recorded in `probep2-before-final.log`). A branch whose OWN
   status declines is then impossible at that BOUNDED right: star-free
   branches are exact-decided (`sfM-go`), a star over a pair-CARRYING
   body reads `0` (the swap pair at that star, and the zero lifts
   through the `+` fold and every `●` rule), a star over a pair-FREE
   body is answered by the §6.2 scan through the recursion — the
   star-in-`+`-in-spine shape reads a verdict at EXACT values
   (`KnownM-dist-ub`, `KnownM-●-starbody`, `KnownM-+-2stars`,
   §7 (21)–(22)).
  A TRAILING-STAR left `X ● (m ★)`
  over a pair-free
  body adds the spine's inversion instead: with a PAIR-FREE spine the
  spine cancels and §6.2's single-family pool applies UNCHANGED
  (§6.2-ter, `mgap-●-pmin₅`); with a spine that HAS an ordered pair
  the pair lifts at the spine through `seq₁` with TWO INDEPENDENT
  star forests and INDEPENDENT right trees — the pair-set
  enumeration of §6.2-quater (`●-min-★spine`, `mgap-●-pmin₆`–
  `mgap-●-pmin₇`), CLOSED at a BOUNDED known right with forest range
  `minLen m + (maxLen X + maxLen s)` (`∸-cross` caps the spine's own
  padding difference); at an UNBOUNDED right the node is closed at
  `0` by the same scan — the core transport now covers the spine
  shape at any depth (`mgap-trail-0`, §7 (17), `mgap-●-core2`,
  §7 (18)).
  A body
  WITH a related pair gives the star a gap-0 pair through `star-head`,
  whose tails are unconstrained (`lift-swap`, `mgap-●-bodypair`), so the
  node is settled at 0 before any scan; with a body that has NO related
  pair the star inversion `★-min-bound` makes the walked set the star's
  WHOLE difference set. Outside the star case a STAR-FREE left is now
  enumerated through its PAIR SET directly (§6.3) — its trees and its
  pairs are finite lists and `dec-ᵍ` decides every one of them — at any
  right whose side is a PUMP or a MIXED UNION — one pumped LEAF,
  possibly NESTED in the `+` spine, beside bounded branches —
  for ordered pairs of EITHER length shape
  (the deficit ones included by the pump-distance record of
  `Semilinear.dist-ge`). (A star-free left with a BOUNDED right needs no
  such scan: the node is star-free, and the exact enumeration answers it
  — as does `mgp-●ˡ-flat` at a single-valued right.) What remains there:
  a right whose side has no computable description at all — which DOES
  still occur for regexes, and is witnessed: the `mon`-over-a-
  concatenation shape of `Semilinear` §9 item (ii) survives at
  `SumTests §7 (27)`'s `ns-star = ( ( ( a b )★ + c ) ● ( d e f ) )★ `
  (`ns-noside`), whose body has NO member at 1 (`ns-min3`), and at the
  description level in `Semilinear mc2-none`. The SECOND witness of that
  item — the star over ` ( ( b ● b + b ) + ( b ● b )★ ) ● ( b ● b ) `,
  §9 (ii)'s pinned `sd-⊕∪★` — had never been put into a node; §7 (45)
  does that, and the outcome is the one the theorem predicts: the side is
  `nothing` (`g45-side-is ≡ 132`, its body's side in hand), the regex
  still publishes a record at minimum `0` with the zero bit set
  (`g45-ns-rec-is ≡ 1`, `g45-ns-zrm-is ≡ 1`), and as a `●` right, a `●`
  left and a `+` branch it stalls nothing (`g45-stall-is ≡ 0`), answers
  `0` at all four nodes (`g45-nd-is ≡ 4369`) and is not a residual
  instance (`g45-resid-is ≡ 0`). NARROWED THIS INCREMENT: the
  former witness §7 (39)'s `g39-S3 = ( ( h ● ( ( a b c d ) ★
  + e f g i j ) ) )★ ` is DESCRIBED now — its body reaches 1 (the letter
  `h `), so `mon-cat-1` gives period 1 at head bound 0 (`g39-side-is`
  moved `2100 → 564`: code `8 → 2`), and the star-record lift reads it
  (`g39-spec` moved `18 → 54`). What the no-side case does when it DOES
  occur is unchanged and harmless AT THE ROW: `noSide-zeroMin` proves that
  a no-side regex WITH A KNOWN STATUS publishes its ZERO minimum, so the
  zero arm answers before the description is missed, and (39) measures the
  zero path at its S3 nodes (`g39-zrm-is ≡ 4`, bit 2 set, and
  `g39-stall-is` clear there);
   and a right whose MIXED-UNION side sits UNDER a concatenation,
   ` ((d●d)★ + eee) ● f `: the §6.3 union dispatch is keyed to the
   right BEING a `+` REGEX (`mix-union? ( s₁ + s₂ ` loc )`), so that
   arm is NOT reached there — read from the SIDE the descriptor already
   computes it would be. MEASURED NOW, §7 (44), at six nodes of that
   right shape with the star-free left the arm serves and a star left:
   `g44-mu-is ≡ 4` (`mix-union?` recognises the union as a TOP-LEVEL
   right and declines on the same one `●` deep — the blindness is the
   depth, not the union), `g44-pair-is ≡ 4` (the scan itself: DECLINES
   at the `●`-deep right, PUBLISHES at the top-level control, same left),
   and the gap costs nothing — `g44-rule-is ≡ 0`: at ALL SIX nodes the
   first record-level rule to publish is `●-dist`; the bridge publishes
   at each star-left node too (`g44-rn-is ≡ 7`); the residual
   conjunction is FALSE at every one (`g44-resid-is ≡ 0`); and all six
   publish at minimum `0` (`g44-stall-is ≡ 0`, `g44-nd-is ≡ 1118481`).
   That entry also records the control that was designed WRONG: the
   bounded twin ` ((d●d) + bbc) ● f ` carries NO ordered pair, and
   `g44-s2-pub`/`g44-s2-empty` pin the status as PUBLISHED-AND-EMPTY
   (`¬ NRP`) rather than a don't-know — ` d ● d ` has no ordered pair
   (irreflexivity), and the union's `choice-lr` pair puts the SHORTER
   tree first, which `NRP` refuses. THE FOUR TAGGINGS OF (28) are NOT the
   whole shape: §7 (39) builds one whose `+` branches have DISJOINT length sets
   — `g39-S1 = ( h ● ( ( a b c d ) ★ + ( e f g i j ) ) ) `, a side that
   IS computed and IS an `sdd-cat` (`g39-side-is`, code 4) with a
   POSITIVE record (`g39-rec-is ≡ 66052`, first field 3) — and at
   `g39-L1 ● g39-S1 ` and `g39-L2 ● g39-S1 ` NOTHING ANSWERED: the row's
   own predicate failed (`g39-cex` was `9`) and the oracle published
   nothing (`g39-stall` was `9`). `●-dist` covered the four control nodes
   of that battery (`g39-dist` was `54`) and was the ONE search that
   declined at the cat, so the missing arm was a cat case for the distance
   search. IT IS WRITTEN — `Semilinear §8 Dist?` lifts a pair that lives
   inside ONE component of a concatenation through a member of the other —
   and the same battery now answers the true minimum at all six nodes
   (`g39-cex-is ≡ 0`, `g39-stall-is ≡ 0`, `g39-dist-is ≡ 63`, `g39-nd-is`
   is `1` = minimum `0` everywhere). WHAT STAYS OPEN at such a right: a
   pair whose values sit in DIFFERENT components of the cat — and no
   two-sided lift applies to THIS right, because its first component is the
   single letter `h `: a bounded component has no pumpable member to move,
   which is exactly the hypothesis the two-sided arm of §9 needs. The
   descent datum of `desc-cls` still moves ONE value and never produces a
   pair, so `nothing` at a cat side is still a
   DON'T-KNOW; and the other searches, which read the cat no better than
   before (`g39-spec-is ≡ 18` reaches only the two bare-union nodes,
   `g39-pair-is ≡ 0` needs a star-free left). THE TWO-PERIOD ARM DOES
   GET REACHED, at another right: §7 (40)'s
   `g40-R1 = ( ( fgh )★ + bcd ) ● ( ( pq )★ + de ) ` has TWO pumpable
   components and the exact-distance rule publishes at its node and
   declines at the bounded-factor twin (`g40-dist-is ≡ 1`, with the four
   length-set search `g40-dc-is ≡ 101` pinning why) — but the row there
   answers through a ZERO arm (`g40-zrm-is ≡ 3`,
   `g40-nd-is ≡ ( 1 ∷ 1 ∷ [] )`), a shape-dependent fact that §9 of
   `Semilinear` now flags as the open question about WHICH leg answers.
   NARROWED BY §7 (41): that zero is not an artefact of (40)'s branch
   collisions. At ` ( ( a b c d )★ + x y ) ● ( p q r )★ ` both components
   are POSITIVE (`g41-crec-is ≡ 1027`, `g41-czrm-is ≡ 0`) and the cat
   still answers `0` (`g41-rec-is ≡ 769`); the record's own gap-0 pair
   splits the common multiple of 4 and 3 (`g41-zsp-is`: left halves `12`
   and `0`), which is the pair `Semilinear ⊕-amb` constructs. And the leg
   that puts it there, measured at that node, is the star-record spectrum
   lift — `g41-rul-is ≡ 2`, with the exact-distance leg declining there and
   the three legs silent at the twin (`g41-rul2-is ≡ 0`). The pair itself is
   now BUILT, not just measured: `Semilinear cross-NRP` makes it an `NRP`
   with `keyN ≡ zero` at a top-`+` left over a bare star. The row half was
   then MEASURED (§7 (42), (43)): four two-pump cats, zero-free components,
   gaps no component reaches alone, every cat publishing a KNOWN `0`
   — so at every shape the arm applies at, the zero arm applies too and is
   tried first, and no row is known where arm (b) decides. The LEG, though,
   does decide at one of them: `g42-rul1-is ≡ 3` at ` A₁ ● ( ( p q r )★ + t
   ) ` — `●-dist` reaches that record where at (41)'s cat it declined, using
   the two factors' own minimum pairs (arm (a)). Whether a
   zero is forced for EVERY pair of pumpable components stays open, as does
   the row-level mask measurement itself: at (41) the node-level masks
   exceed the build budget (past 7 min, 10 GB exhausted).
  and a left that is neither star-free nor a bare star (a padded
  `(m ★) ● r` with `r` star-free, or a trailing `X ● (m ★)` with `X`
  star-free), for which no complete pair list exists — `allTrees` and
  `dec-ᵍ` both need the star-free proof. (Those shapes are scanned at
  a BOUNDED known right by §6.2-bis, §6.2-ter and §6.2-quater; at an
  UNBOUNDED right the core search `CT?` now applies the spectrum scan
  to ALL of them — at any depth and through sum spines — and its
  PUMP branch settles them at `0` (§7 (18)). A BOUNDED right with a
  deeper shape never arises either: a shape beyond the record scans
  needs TWO stars on the left and none inside a body (a star body
  cannot BE a star, and one holding a star under `●` has a related
  pair — the outer star reads `0` at its swap pair, `mgpZ?`,
  `KnownM-★-starbody`), and then
  the node enclosing the first star has a star-containing right
  factor: unbounded with a computable pump, so `CT?` reads `0` and
  the zero lifts through every constructor — every probe of that
  family returns `just 0` (`KnownM-2star-bdd`, `KnownM-+-2stars`,
  `KnownM-2star-pairright`, `KnownM-3star-spine`, `KnownM-2star-dist`,
  §7 (22)).)
* the headline `Dec (Iso r)` — CLOSED AS A PARTIAL DECISION (§6.5:
  `dec-Short?`/`dec-Long?`/`dec-Iso?`), TOTAL AT EVERY STAR-FREE REGEX
  WITH NO HYPOTHESIS (`dec-Short?-sf`, `dec-Long?-total`,
  `dec-Iso?-sf`, §6.5; read back at the star-free (29) node as §7 (30),
  where it publishes WITH a `yes` certificate), total everywhere under
  the ONE named row `●-Row★` (`dec-Iso?-known`), and TOTAL ON ITS LONG
  LEG AT EVERY REGEX WITH NO HYPOTHESIS AT ALL (`dec-Long?-total`, §6.5;
  §7 (31) reads the mechanism back: at six star-containing lefts the
  exact dual test DOES decline, and at every one of them the left factor
  itself answers YES for `LongPair` — the shape the decline needs IS
  that pair, so the clause is never REACHED at such a left),
  assembled
  from the IFF
  decompositions (Descend §2/§4), the exact residual test `resid-●?`
  at a KNOWN left minimum, the projected refutations `ts→nrp`/
  `tl→dnp`, the star normal forms with their fuel projections
  `ns→fuel`/`nl→dnp`, and the pair-wise greedy order decision
  `der-≟` — a recursion on the TREE shapes, so the posix↔greedy
  glue needs NO star-free proof (StarFreeDecide's `dec-ᵍ` needed
  one because it recurses on the regex). §7 reads certificates
  THROUGH the glue (`dec-Iso-++`, `dec-Iso-b2b★`, `dec-Iso-●`),
  witnesses on both sides (`dec-SP-B1`, `dec-LP-B1`, `dec-SP-bl2★`,
  `dec-SP-mb2★`), the exact residual no-side (`dec-SP-490`) and the
  exact DUAL no-side, which settles the nodes that used to stall
  (`residLP-490`, `residLP-492`, `dec-Iso-492`, `dec-LP-490`), its
  YES side with the witness it builds at the node (`residLP-A1-span2`,
  `dec-LP-506`, `dec-LP-507` — the pump at an unbounded right), and
  its former don't-know, isolated on BOTH sides of the comparison and
  now CLOSED at a star-free left by the FIT record: the case where the
  min-diff pair's long-gap is BELOW the right span but that pair is
  itself the LONGER side (`|v₁| < |u₁|`, a `LongPair` of the left
  factor carrying no residual shape) is decided by the minimal pair
  AMONG THE PAIRS THAT DO CARRY THE SHAPE (MinGap §6, `DGP-fit`,
  `residLP-fit?`). Read back: the refutation at a left with no such
  pair — the shape that used to be the don't-know (`residLP-st-span`,
  now a `no` verdict, and the node `dec-Iso-st2`) — and the witness at
  a left that does carry one (`residLP-lF-span2`, `dec-LP-521`,
  `dec-Iso-521`), with the refutations at spans 1 and 0
  (`residLP-lF-span1`, `residLP-lF-span0`). Both new verdicts are
  ABLATED against the min-gap record alone (`lp-●-rec-only`,
  `residLP-abl-stL`, `residLP-abl-lF`): at those two shapes that
  record still answers `nothing`, so the verdicts come from the fit
  search and not from the record. A
  TOTAL `dec-Iso` stays blocked on ONE NAMED ROW, and on nothing
  else: §6.5 states it as a type (`●-Row★` — the RELATED-left `●`
  clause of the M-oracle at a node `sf?` MARKS STAR-CONTAINING, no
  star-free node being asked about since `KnownM?-sf` settles those)
  and BRIDGES it: `dec-Short?-known` (the short leg, whose only oracle
  gate is `sp-●-resid?`) and `dec-Iso?-known` (the headline under
  exactly that one). THE ROW ITSELF IS NOW PART THEOREM: its three
  record-level shapes — a ZERO minimum published by the LEFT, by the
  RIGHT, and a single-valued, pair-free right, i.e. everything the `●`
  clause tests before any scan rule — carry no hypothesis
  (`●-row★-0ˡ`/`●-row★-0ʳ`/`●-row★-flat`, each a with-tree over the
  same dispatch, with the shape's polarity pinned as a Boolean equation),
  and §7 (32) instances all three. What is left of the row is the shape
  NONE of those tests sees: both records publishing a POSITIVE minimum,
  the right multi-valued or pair-carrying. §7 (32) probes it at
  EIGHTEEN nodes (seven related lefts × eight star-containing rights,
  both records published) and the row does NOT fail once; the verdicts
  come from `●-dist` at ten nodes, from `●-goM-★` at six of those, and
  from the §6.3 pair-set scan at eight — and their union is EXACTLY the
  fourteen nodes where the row's premises hold (`r32-cover-is`; the other
  four have an UNRELATED left and belong to the `●-go` clause). So the
  open part of the row is one specific shape — an instance at which NONE
  of those rules AND NOT the re-association bridge fires (`●-row★-rn` is
  the fourth proved piece, and §7 (33) shows the bridge publishing at
  every one of fourteen nodes whose left is a `+` spine with a star in
  it, a shape no scan rule reads — (78)+(79) turn that bit into a
  theorem at EVERY left over a right whose record carries a gap-ZERO
  minimum, `●-rn-go-0`: the class is invariant under the bridge's own
  `+` descent and under its `●` step) — not a region where the machine
  declines: five batteries, one hundred and sixty-six nodes, no
  counterexample of the
  row's leftover shape — and §7 (34) measures the leftover directly as
  the single conjunction "`●-goM` declines AND the bridge declines"
  (`r34-resid?`), finding it false at all twenty nodes of a family of
  stars over `+` bodies. THE LONG LEG IS
  NOT A GATE: `dec-Long?-total`
  refutes `dec-Long? r ≡ nothing` for EVERY regex, with no row and no
  star-free proof. An earlier version of this file named a SECOND row
  for it (`LP-Row`: "the dual test never declines at a star-containing
  left") — §7 (31) REFUTES that row: six lefts where the test really
  does answer the DON'T-KNOW. What the probe found instead is that the
  decline is a WITNESS — the test declines exactly when the min-diff
  pair is the LONGER side, and a DNP pair of that shape IS a `LongPair`
  of the left (MinGap `residLP-●?-ok`), while the driver reads the
  residual only after the left has answered `no` for `LongPair`.
  AT A STAR-FREE REGEX NO ROW IS
  ASKED: `dec-Short?-sf`, `dec-Long?-total` and `dec-Iso?-sf` decide
  `Iso` there outright (§7 (30) reads that back at the (29) node, where
  the headline publishes WITH a YES certificate — `Iso` PROVED).
  The M-oracle gap itself is reduced (§6 TOTALITY-M, `KnownM-known-sf`)
  to the first of those rows: the RELATED-left `●` row at known children
  at a star-containing node (no star-free regex can decline:
  `KnownM?-sf`); the blanket
  `+` row is now a THEOREM (`+-row` — the `+-ub` window leaf total at
  every pair of published sides, and a declined-side child pre-empted
  on the zero arms by the no-side theorem — no constructed shape
  declines at `KnownM?` any more: the
  last pinned instance, §7 (25), answers `0` from the descent data
  `desc-cls`/`win-cc`, and the §7 (24) shape — a side the descriptor
  did not compute — is CLOSED too; and the strongest `●` shape probed
  against the row, §7 (28), publishes); the induction, the star row, the
  derivation-free-left row and the `+` row (`+-rowM` and the blanket
  `+-row`) are done.
  (The D
  oracle is TOTAL; NO M stall is OBSERVED any more; the shape last
  suspected — a star body that HAS pairs at a BOUNDED right whose
  balance search refutes — reads `0` AT THE STAR itself (its swap
  pair, `star-head` with unconstrained tails: `KnownM-●-starbody`),
  so its scan is never even reached; the multi-star spines are
  settled at `0` by the `CT?` pump answer at the first enclosing
  node (§7 (22)); the §6.2-quinquies bridge carries ANY `●` spine to
  the §6.2 record scan and the §6.2-sexies bridge descends the `+`
  itself (§7 `mgap-dist-1`, `mgap-dist-2`);
  oracles
  ARE complete at a star-free regex now — A THEOREM (`KnownM?-sf`):
  every `+`/`●` dispatch falls
  through to the exact enumeration, §7 `KnownM-sum₄?`,
  `KnownM-chain`, `dgap-chain-+`, `dgap-chain`), and the same in-test
  stall at a STAR-CONTAINING left — there the pair list is not
  enumerable, so there is no fit record to search — that stall is real,
  §7 (31) forces it six times, but it does not make the headline
  decline: a stall is only possible at a left that HAS a `LongPair`
  (MinGap `residLP-●?-ok`), and the driver reaches the residual only
  after the left has answered `no`. The list is not
  closed under stars, though: two D rules carry a STAR-CONTAINING left
  to a verdict — one needs NOTHING of the left (its right factor's
  minimum sits at long-gap 0), the other needs only the left's published
  PAIR and nothing of the right but its two extreme trees — and both
  reach a complete headline
  verdict with a star on the left (§7 (11): the node
  `((c●c)★ ● (b + b●b)) ● rM3` decides `dec-Long?` YES and `Iso` NO,
  and the input the dual test reads is the star node's DGP record). A
  third rule reads BOTH records and publishes the smaller family's
  minimum (§7 (13)), and a fourth decides the comparison on the right
  factor's WHOLE RANGE and publishes the smaller of the two families
  (§7 (14), `●-goD-pairR`) — so at a BOUNDED right NO numeric question
  is left: either the FIT test holds or PAIR fires. What REMAINED — a
  MISSING record beside a right that is neither single-valued nor at a
  zero minimum — is REFUTED to occur: `KnownD-known` (§6 TOTALITY,
  §7 (16)) gives EVERY regex a D record, an `inj₂` right record means
  a single-VALUED right (`not-flat→dnp`) which the single-valued
  dispatch covers, and the tail lemmas `●-tail-pair`/`●-tail-noR`
  close the shared tail at every answer of every test. What stays
  open is the RIGHT-side analogue of the fit
  rule, which needs a DNP pair of the PADDING factor
  (`inv-●-der`'s seq₂ case), not just its extreme trees (§7
  `dgap-pair-a1`). The
  pair-wise ORDER
  question itself is now decidable at every regex — `der-≟` — so the
  headline gap is exactly the normal-form completeness, not the
  derivation question.

