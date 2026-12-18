# `cgp/robust/greedyposix/` — module summary and import DAG

State as of audit (155) — DOC CORRECTION: the TOTALITY-M lead in
`SumDriver` §6.5 no longer claims the M-side twin of `KnownD-known` is
open — it is a theorem (`KnownM-known` in `IsoCheck`, the driver
instanced at the proved row `Row★-core-all`); the section's bullets are
explicitly dated as logs.
Before that: (154), DOCUMENTATION ONLY: the `KnownM-go` header
in `SumCompose` is rewritten to read as its case tree too — the sum it
decides, the dispatch in order (the BRIDGE and the record scans stated
as what they reach), and the TOTALITY-M picture as one end-note: the
rows closed outright, the ONE open row = the exact `●-Row★` hypothesis
with its membership list, the shapes measured closed, and why no
star-free node is open. No code or claim changed.
Before that: (153), DOCUMENTATION ONLY: the `KnownD-go` header in
`SumCompose` is rewritten to read as its case tree (the sum it decides,
the dispatch in order with each rule's TEST stated, totality as a
separate note). No code or claim changed; `flatVal-go`'s meaning — one
FLAT LENGTH for the whole factor — is now stated at first use.
Before that: (152), the RESIDUAL TYPES are renamed:
`TopShort●`/`TopLong●` → `ShortResid●`/`LongResid●` with their
companions (`←top`→`←resid`, the `crossSS`/`nrp`/`dnp` projections, the
leg probes `shortResid●?`/`¬Long-l→longResid●?`) — the name now matches
the `resid` family that DECIDES them (`sp-●-resid-go`, `resid-●?`,
`desc-●-resid`), which every doc already called "the residual". A stale
duplicate `Purpose:` header in `Descend` was deleted with the fix the
user spotted. Before that: (151), `SumDriver`'s re-export of the BASE gets its
EXACT `using` list: 51 names, the ones this module or its four base-only
consumers actually read (the scan is §8 (151)); the other ~100 base
names were passing through for nothing. Before that: (150),
`SumDriver.minDnp?` is DELETED: after (148)
it had no consumer (its three readers were the partial long leg and its
two `★` clause lemmas), and the total leg `long?` never read it — its
`★` clause takes `proj₁` of the D-record from `knownD?`. Before that:
(149), the two LEGS are RENAMED: `dec-Short?2` →
`short?`, `dec-Long?2` → `long?` (the `…2` suffix was an artifact of the
partial pair that (148) deleted; the two legs are the only pair
decisions left). `SumDriver` §8's earlier entries keep the old names as
dated wording. Before that: (148), the PARTIAL DECISION REMOVED —
`IsoCheck.dec-Short?`/`dec-Long?`/`dec-Iso?`, their per-clause decline
lemmas and the bridge (`dec-Short?-known`, `dec-Long?-total`,
`dec-Iso?-known`) are gone: the module's own legs `short?`/
`long?` have no `nothing` arm, so the headline `dec-Iso` is a
total `Dec (Iso r)` and a partial copy of the same recursion has no
subject. `SumTests` loses the §7 readings that applied them and its
whole `IsoCheck` import; `test/IsoDecProbe` loses the (143)-(145)
agreement layer (its comparator is gone). Coverage that goes with it is
listed in the (148) record. Before that: (147), the star-free case of
the decision removed as subsumed; (146), the RECORD TRIM —
`SumDriver` §8 keeps
only the decision-era entries ((124) onward; (100)-(123), (129), (130),
(137) deleted), and `test/IsoDecProbe` is scoped to the DECISION layer
(the engine-layer publications, residual surveys and bridge readings there
were removed, with their now-unused `using` names). Nothing else changed.
Earlier: (166) SPLIT the zero tests rather than retyping them: total `zeroMin?`/`zeroDMin?` (no-side discharged by the record's own minimality field, then by `¬ NRP`/`¬ DNP`), with `zeroMin-go`/`zeroDMin-go` as one-line `Maybe` wrappers — `zeroDMin-go` cannot be a decision at all, its input is `Maybe (KLong r)`; the (160) VERDICT class was wrong about it and is corrected; (165) retyped `LP-fit-go` into the verdict sum `LP-fit? : ( |u₁| ≤ |v₁| ) ⊎ ( |v₁| < |u₁| ) ` — it runs `tri`, so its `nothing` was the trichotomy's third case; NOT a `Dec`, because the useful negative is the strict fact, and the MinGap §6 VERDICT class is now empty; (164) retyped `dgp-go` into `dgpSF? : ( r ) → ( sf : StarFree r ) → Dec ( DGP r ) ` — its `nothing` was the search's own `¬ DNP` evidence, so the proof is now carried; `¬dnp` moved under `dgpSR`, the `KLong` verdict shape of SumCompose §1 reached down to MinGap, and both branches are pinned by battery readings; (163) the pointer audit (158) promised: 15 unresolved names in `Used by:`/`Cited by:` headers across 9 modules (50 sites) were repointed to the code that really reads each definition, 13 of them marked with the (133)/(134) deletion that removed them, and the other two (`iso-bb`, `mix-∪`) shown to have NEVER been defined — their headers were wrong from the day they were written; after the pass the audit resolves every listed name; (162) renamed the last two `Maybe`-valued probes (`test/SumBattery` `per?`/`minNrp?` → `*-go`) — after it, no `?`-named function in the package returns `Maybe`; (161) renamed the semilinear certificates (`spine-of?`/`handle?`/`mult?`/`coins?`/`Dist?`/`cat-zero-pmp?` → `*-go`, 217 sites) — `mult?`/`coins?` join the retyping list, their `nothing` is the no-solution verdict; (160) renamed the certificate searchers in `MinGap` §6 and `SumCompose` §4 (`mgpZ?`/`dgpZ?`/`dgp?`/`flatVal?`/`LP-fit?`/`zeroMin?`/`zeroDMin?`/`CT?`/`bnd?`/`mix-union?`/`●-min-pair-∪?` → `*-go`, 518 sites) and documented what each `nothing` reports — domain test, conservative decline, or the negative verdict itself; the four whose `nothing` IS the verdict are retyping candidates (`Dec`), listed in `SumDriver` §8 (160); (159) renamed the witness searchers in `Descend` (`nrp?`/`dnp?`/`sp?`/`lp?`/`nrp-●?`/`dnp-●?`/`dnp-★?`/`find-witness?` → `*-go`; a `nothing` from them is not a refutation, so the `?` would claim a decision the module does not have); (158) renamed the window family in `Semilinear` §8 (`WindowS?`/`WindowSide?`/`below?`/`minDiff-ub?` → `*-go`, plus the `Maybe`-typed binder `w?` → `w-go`), kept `minDiff⊎?` at `?` (verdict sums), and repointed six `Used by:` claims that named the (133)-removed `Window-dec`; nine more dead `Used by:` names are listed in `SumDriver` §8 (158) for a follow-up audit; (157) renamed the residual probes the same way (`sp-●-resid?` → `sp-●-resid-go`, `residLP-●?` → `residLP-●-go`); the remaining `Maybe`-valued probes are listed in `SumDriver` §8 (157) as stages 3-6 of the same rule; (156) applied the NAMING RULE below to the status layer:
`KnownM?`/`KnownD?` (the `Maybe` dispatches) became `KnownM-go`/
`KnownD-go`, and the total oracles `knownM`/`knownD` became `knownM?`/
`knownD?` — identifiers and their documentation only, no type or rule
changed; (155) corrected the §6.5 TOTALITY-M lead, which still claimed the
M-side twin of `KnownD-known` was unproved: it is a theorem (`KnownM-known`,
(144), discharged by (124)-(128)); (153)/(154) rewrote both dispatcher
headers to read as their case trees, sum first, dispatch in order,
totality as an end-note; (152) named `ShortResid●`/`LongResid●` and their
companion lemmas after the probes that decide them; (151) narrowed
`SumDriver`'s base re-export to its exact 51-name `using` list; (150)
deleted `minDnp?`; (149) renamed the legs `short?`/`long?`; (148) deleted
the partial decision layer (`dec-Short?`/`dec-Long?`/`dec-Iso?`, 13
definitions) once the tests read only `dec-Iso` — the only decision layer
is now the total one, and `test.IsoDecProbe` keeps the NO witnesses;
(145) retired the `Maybe`-fed wrappers `dec-Short`/
`dec-Long` once the headline was rewired onto the no-`Maybe`
legs (`dec-Short?2`, `dec-Long?2`, from the
instantiated status oracles `KnownM-known`/`knownM?` of (143) and
`knownD?` of (144)); (142) stated the
min-gap layer without `Maybe` (`mgp★` at every star root, `mgpSF?` as
an exact `Dec` at
star-free regexes; the `mgpZ-go2` stub retired as unreachable at this
level); (141) renamed the pair-constructor families to one
`sp-`/`lp-` + `→`-decompose/`←`-construct scheme
(identifiers only, no types touched); (140) moved the research
archive out of `SumDriver` §8 to `test/StatusArchive.md` (pre-(100)
record, prose only, no structure changed; (139) machine-checked every `Used by:`
consumer pointer in `SumDriver`; (138) split `Used by:` from
`Cited by:`; (137) added the total pair decisions `dec-Short`/
`dec-Long` and made `dec-Iso` a pure `Dec` assembly). Line counts are of the current
files. Generated from the actual `import` / `open ... public` lines.

## Engine / decision layers (the decision chain)

NAMING RULE, applied across these modules since (156): a `?` suffix means
a DECIDABLE result — `Dec`, or a sum of verdicts (`KGap`, `KLong`) — never
`Maybe`. A function whose result may be `nothing` is a `-go` name, the
house suffix for a rule chain that can stall (`●-go`, `sfM-go`,
`KnownM-go`, `KnownD-go`); its `Maybe` is measurement, not a result
carrier, and the totality proofs (`KnownD-known`, `KnownM-known`) turn it
into a value before any consumer sees it.

| Module | Lines | Serves |
|---|---|---|
| `Iso` | 958 | **The predicate.** `Iso` (short-pair/long-pair isonomy), `ShortPair`/`LongPair`, and the meta-facts linking them to the two orders. Self-contained: only the shared base. |
| `StarBound` | 1375 | **Star/tree bounds.** `NRP`/`DNP` records and their totality, `MaxLen`/`MinLen`, `Tot` forests and weights, the shape library (`b2b`, `mb2`, `star-*`). |
| `StarFreeDecide` | 523 | **Star-freeness.** `StarFree`, the decision `sf?`, and the zero-pair facts its answers produce. |
| `LenSearch` | 690 | **Length search.** `lenU`, enumeration (`upto`), membership (`_∈l_`), minimal-witness searches used by every upper layer. |
| `Descend` | 1245 | **Descent.** Derivation comparison `der-≟`, descent classification (`desc-cls`), `RP`/`DGP` records, `sp-go`/`lp-go` witness searches (`Maybe` of a record, so `-go`: the search may exhibit nothing, the record may still hold) and the `nrp-*`/`der-*` lemmas; the Dec-shaped bits (`rp?`, `crossShort?`) keep `?`. |
| `MinGap` | 2875 | **Minimum gaps.** `MGP`/`DGP`/`SR` records, `allPairs`/`allTrees` sampling, the minimal-gap computation at every regex operator and its correctness; `mgpSF?`/`dgpSF?` decide `MGP`/`DGP` at star-free regexes and `mgp★` supplies it at every star root — both with no `Maybe` (142; the DGP twin retyped by (164), its `nothing` was the search's own `¬ DNP` evidence). |
| `WindowDecide` | 442 | **Two-sided windows.** `Pair₂`/`gapped`/`MinD`, `minDiff⊎?`, the `dec-×`/`srch-list` search combinators, the `+-ub` window at concatenation pairs. |
| `Semilinear` | 5865 | **The arithmetic half.** `SL` semilinear expressions (`pt`/`∪`/`⊕`/`mon`), `Sem` and `Sem-dec`/`Mon-dec`, boundedness (`Closed`, `head-bdd`), distributions, sides (`Side`/`sdd`/`pmp`), pump certificates, the meet machinery. |
| `SumCompose` | 7814 | **Row composition.** Composes the semilinear and star data into one descriptor at `_●_` nodes (`mgapSC` and the search-layer readings); the row algebra of concatenation. |
| `SumDriver` | 7071 | **THE ENGINE.** Status records (`KnownM-go`/`KnownD-go`, `Maybe` = observable dispatch) and their totality (`KnownD-known`, `KnownM-known-sf`), the residual tests, certificate construction, the row machinery the decision consumes; `open SumCompose public using (…51 names)` — the base slice actually read here or by `SumRow`/the tests, which reach the base only through it (151). §8 keeps the module map + the decision-era log (124)–(166); the pre-(100) research record moved by (140) to `test/StatusArchive.md`, the pre-(124) campaign and the subject-gone entries cut by (146). |
| `SumRow` | 207 | **The supplied row.** Block (28): the strongest probe of the related-left `●` row, kept separate because it forces long evaluations; supplies `Row★-core-all` for the decision (its driver instance, hence `dec-Iso`). |
| `IsoCheck` | 356 | **THE DECISION, TOTAL.** The status oracles `knownM?`/`knownD?` — the records decided at EVERY regex, built by instantiating the totality proofs (`KnownM-known`, from `KnownM-known-sf` + `Row★-core-all`) give the no-`Maybe` legs `short?`/`long?` (143/144; renamed in (149), they were `dec-Short?2`/`dec-Long?2`) and `dec-MGP`; `dec-Iso` combines the two legs into `Dec (Iso r)`; `dec-MGP` decides the status question itself. No `Maybe` anywhere: the partial tests `dec-Short?`/`dec-Long?`/`dec-Iso?`, their clause lemmas and the bridge are removed (148), the `Maybe`-fed wrappers retired (145), the star-free lemmas removed (147) — this module imports no `Maybe`-layer or star-free machinery. re-exports `Iso` publicly. |

## Robustness consumers (downstream of the decision)

| Module | Lines | Serves |
|---|---|---|
| `Robust` | 247 | The property `Robust r` (greedy vs posix maximal parse trees agree word-by-word) and the bridge `iso→robust`; example witnesses. |
| `RobustCheck` | 808 | The criteria side: `NonRobust`, the characterization `Robust ↔ ¬ NonRobust`, decision criteria in the shape of `AmbigCheck` §13. |

## Measurement surface (`test/`, never imported by the decision)

| Module | Lines | Serves |
|---|---|---|
| `test/SumBattery` | 4045 | The battery readings of ALL the engines moved out by (132)/(133); opens `SumDriver` + engines with using-lists; (142) adds the no-`Maybe` min-gap readings (`mgpSF-no-b2b`, `mgpSF-yes-Xl`, `mgp-Xl-gap`, `mgp★-minlen`, `mgp★-swap0`); (164) adds their DGP twin (`dgpSF-no-b2b`, `dgpSF-yes-Xl`, `dgp-Xl`, `dgp-Xl-gap`). |
| `test/SumTests` | 13865 | The §7 battery: shape-by-shape probes of every descriptor rule. Since (148) it reads NO decision name — the verdict readings of the partial tests are gone; what remains probes the records, the residual tests and the row machinery. |
| `test/IsoDecProbe` | 319 | The DECISION-layer probes only, as scoped by (146): the `g119-*` hand-built `¬ Iso` witnesses, the (124)/(125) `dec-Iso` verdict checks and picture sweeps (52 nodes, every bit pinned by evaluation), and `dec-MGP` polarity at `b2b`/`star-b2b`. The (143)-(145) agreement readings are gone (148): they compared the total legs against the partial tests, which no longer exist. The engine-layer families that were here (the `●-goM`/`●-min-★rn-go`/`KnownM-go` publications, the (120)/(121) residual surveys, the (122)/(123) bridge readings) were removed; that coverage stays in §7 and `test/SumBattery`. |
| `test/StatusArchive.md` | 1448 | NOT A MODULE (documentation, nothing imports it): the pre-(100) research record moved out of `SumDriver` §8 by (140); era tags before (100) resolve here. |

## Import DAG (internal edges only; every module also imports the shared base)

```
  shared base: cgp.RE · cgp.ParseTree · cgp.greedy.Order · cgp.posix.Order
                        │ (plus MaxWord/PartialDerivative/AmbigCheck/PDInstance/Utils for Robust*)
                        ▼
L1  Iso ───────────────────────────────────┐
      │            ┌──────────────┐        │
      ▼            ▼              ▼        ▼
L2  StarBound   StarFreeDecide   │      (Iso also feeds SumCompose/SumDriver/IsoCheck directly)
      │  ╲          │            │
      ▼    ╲        ▼            ▼
L3  LenSearch      Descend ─────┤
      │  ╲            │         │
      │    ╲          ▼         ▼
      ╲     ╲    MinGap ◄───────┘   (MinGap ← Descend, Iso, StarBound, StarFreeDecide)
        ╲    ╲        │
         ▼    ▼       ▼
L4      WindowDecide ◄─┘            (WindowDecide ← LenSearch, MinGap, StarBound)
                  │
                  ▼
L5              Semilinear          (Semilinear ← Descend, LenSearch, MinGap, StarBound, WindowDecide)
                    │
                    ▼
L6              SumCompose          (SumCompose ← all of L1–L5 + Semilinear)
                    │  (open SumCompose public)
                    ▼
L7              SumDriver           (SumDriver ← everything internal except IsoCheck)
                 ╱        ╲
                ▼          ▼
L8   IsoCheck ──┘          SumRow          (IsoCheck ← SumDriver, SumCompose, Descend, MinGap,
     │  (Iso re-exported public)                   StarBound, Iso — NO StarFreeDecide (147))
     ▼                                            (SumRow ← SumDriver)
L9  Robust
     ▼
L10 RobustCheck

  MEASUREMENT BRANCH (nothing above imports it):
    test/SumBattery ← SumDriver(sees the 51-name base slice via its re-export), Semilinear,
                      MinGap, StarBound, Descend, LenSearch, WindowDecide, StarFreeDecide, Iso
    test/SumTests   ← SumBattery + SumDriver + engines   (no IsoCheck since (148))
    test/IsoDecProbe← SumTests + SumBattery + IsoCheck + engines
    SumRow          ← test/SumBattery   (the single edge pointing INTO the test/ directory —
                                         a supplied row, not a proof dependency)
```

## Exact edge list

```
Iso            → ∅
StarBound      → Iso
StarFreeDecide → Iso
LenSearch      → StarBound
Descend        → Iso, StarBound
MinGap         → Descend, Iso, StarBound, StarFreeDecide
WindowDecide   → LenSearch, MinGap, StarBound
Semilinear     → Descend, LenSearch, MinGap, StarBound, WindowDecide
SumCompose     → Descend, Iso, LenSearch, MinGap, Semilinear, StarBound,
                 StarFreeDecide, WindowDecide
SumDriver      → everything internal except IsoCheck (and re-exports the 51 base names its chain reads, 151)
IsoCheck       → SumDriver, SumCompose, Descend, MinGap, StarBound, Iso
                 (and re-exports Iso publicly)
SumRow         → SumDriver, test.SumBattery
Robust         → IsoCheck
RobustCheck    → Robust
test.SumBattery   → SumDriver, Semilinear, MinGap, StarBound, Descend, LenSearch,
                    WindowDecide, StarFreeDecide, Iso
test.SumTests     → SumBattery, SumDriver, engines
test.IsoDecProbe  → SumTests, SumBattery, IsoCheck, engines
```

Two structural facts:

* Nothing outside this folder imports any of its modules: the DAG has a
  single top, `RobustCheck`.
* The test→engine direction is one-way: the only arrow pointing into
  `test/` is `SumRow → SumBattery` (the supplied row). The decision
  chain itself never reads the measurement surface (enforced since
  (132), extended to `SumCompose`/`Semilinear` by (133), verified
  empty for the engine layer by (134)).

The `Iso`/`IsoCheck` split mirrors `Robust`/`RobustCheck`: the property
module below, the check/decision module above it re-exporting the
property publicly (`RobustCheck` does not currently re-export `Robust`;
`IsoCheck` does re-export `Iso`, which is what `Robust`'s
`open IsoCheck using (Iso; iso)` relies on).
