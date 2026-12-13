# `cgp/robust/greedyposix/` — module summary and import DAG

State as of audit (134) (`robust` @ `6148ae3`). Line counts are of the
current files. Generated from the actual `import` / `open ... public`
lines, not from memory.

## Engine / decision layers (the decision chain)

| Module | Lines | Serves |
|---|---|---|
| `IsoCheck` | 955 | **The predicate.** `Iso` (short-pair/long-pair isonomy), `ShortPair`/`LongPair`, and the meta-facts linking them to the two orders. Self-contained: only the shared base. |
| `StarBound` | 1372 | **Star/tree bounds.** `NRP`/`DNP` records and their totality, `MaxLen`/`MinLen`, `Tot` forests and weights, the shape library (`b2b`, `mb2`, `star-*`). |
| `StarFreeDecide` | 518 | **Star-freeness.** `StarFree`, the decision `sf?`, and the zero-pair facts its answers produce. |
| `LenSearch` | 690 | **Length search.** `lenU`, enumeration (`upto`), membership (`_∈l_`), minimal-witness searches used by every upper layer. |
| `Descend` | 1238 | **Descent.** Derivation comparison `der-≟`, descent classification (`desc-cls`), `RP`/`DGP` records, `sp?`/`lp?` decision bits and the `nrp-*`/`der-*` lemmas. |
| `MinGap` | 2748 | **Minimum gaps.** `MGP`/`DGP`/`SR` records, `allPairs`/`allTrees` sampling, the minimal-gap computation at every regex operator and its correctness. |
| `WindowDecide` | 431 | **Two-sided windows.** `Pair₂`/`gapped`/`MinD`, `minDiff⊎?`, the `dec-×`/`srch-list` search combinators, the `+-ub` window at concatenation pairs. |
| `Semilinear` | 5813 | **The arithmetic half.** `SL` semilinear expressions (`pt`/`∪`/`⊕`/`mon`), `Sem` and `Sem-dec`/`Mon-dec`, boundedness (`Closed`, `head-bdd`), distributions, sides (`Side`/`sdd`/`pmp`), pump certificates, the meet machinery. |
| `SumCompose` | 7686 | **Row composition.** Composes the semilinear and star data into one descriptor at `_●_` nodes (`mgapSC` and the search-layer readings); the row algebra of concatenation. |
| `SumDriver` | 8268 | **THE ENGINE.** Status records and their totality (`KnownM?`/`KnownD-known`), the residual tests, certificate construction, the row machinery the decision consumes; `open SumCompose public` (the base is visible through it). Audit log + §8 module map live here. |
| `SumRow` | 207 | **The supplied row.** Block (28): the strongest probe of the related-left `●` row, kept separate because it forces long evaluations; supplies `Row★-core-all` for `dec-Iso`. |
| `Iso` | 486 | **THE DECISION.** `dec-Short?`/`dec-Long?`/`dec-Iso?`, the bridge lemmas, and total, supplied `dec-Iso`; re-exports `IsoCheck` publicly. |

## Robustness consumers (downstream of the decision)

| Module | Lines | Serves |
|---|---|---|
| `Robust` | 247 | The property `Robust r` (greedy vs posix maximal parse trees agree word-by-word) and the bridge `iso→robust`; example witnesses. |
| `RobustCheck` | 808 | The criteria side: `NonRobust`, the characterization `Robust ↔ ¬ NonRobust`, decision criteria in the shape of `AmbigCheck` §13. |

## Measurement surface (`test/`, never imported by the decision)

| Module | Lines | Serves |
|---|---|---|
| `test/SumBattery` | 3969 | The battery readings of ALL the engines moved out by (132)/(133); opens `SumDriver` + engines with using-lists. |
| `test/SumTests` | 14102 | The §7 battery: shape-by-shape probes of every descriptor rule. |
| `test/IsoDecProbe` | 616 | The (119)-(125) verdict probes of `dec-Iso` itself. |

## Import DAG (internal edges only; every module also imports the shared base)

```
  shared base: cgp.RE · cgp.ParseTree · cgp.greedy.Order · cgp.posix.Order
                        │ (plus MaxWord/PartialDerivative/AmbigCheck/PDInstance/Utils for Robust*)
                        ▼
L1  IsoCheck ──────────────────────────────┐
      │            ┌──────────────┐        │
      ▼            ▼              ▼        ▼
L2  StarBound   StarFreeDecide   │      (IsoCheck also feeds SumCompose/SumDriver/Iso directly)
      │  ╲          │            │
      ▼    ╲        ▼            ▼
L3  LenSearch      Descend ─────┤
      │  ╲            │         │
      │    ╲          ▼         ▼
      ╲     ╲    MinGap ◄───────┘   (MinGap ← Descend, IsoCheck, StarBound, StarFreeDecide)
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
L7              SumDriver           (SumDriver ← everything internal except Iso)
                 ╱        ╲
                ▼          ▼
L8   Iso ────────┘          SumRow          (Iso ← SumDriver, SumCompose, Descend, MinGap,
     │  (IsoCheck re-exported public)                 StarBound, StarFreeDecide, IsoCheck)
     ▼                                            (SumRow ← SumDriver)
L9  Robust
     ▼
L10 RobustCheck

  MEASUREMENT BRANCH (nothing above imports it):
    test/SumBattery ← SumDriver(sees SumCompose via its public re-export), Semilinear,
                      MinGap, StarBound, Descend, LenSearch, WindowDecide, StarFreeDecide, IsoCheck
    test/SumTests   ← SumBattery + SumDriver + Iso + engines
    test/IsoDecProbe← SumTests + SumBattery + Iso + engines
    SumRow          ← test/SumBattery   (the single edge pointing INTO the test/ directory —
                                         a supplied row, not a proof dependency)
```

## Exact edge list

```
IsoCheck       → ∅
StarBound      → IsoCheck
StarFreeDecide → IsoCheck
LenSearch      → StarBound
Descend        → IsoCheck, StarBound
MinGap         → Descend, IsoCheck, StarBound, StarFreeDecide
WindowDecide   → LenSearch, MinGap, StarBound
Semilinear     → Descend, LenSearch, MinGap, StarBound, WindowDecide
SumCompose     → Descend, IsoCheck, LenSearch, MinGap, Semilinear, StarBound,
                 StarFreeDecide, WindowDecide
SumDriver      → everything internal except Iso (and re-exports SumCompose publicly)
Iso            → SumDriver, SumCompose, Descend, MinGap, StarBound, StarFreeDecide, IsoCheck
SumRow         → SumDriver, test.SumBattery
Robust         → Iso
RobustCheck    → Robust
test.SumBattery   → SumDriver, Semilinear, MinGap, StarBound, Descend, LenSearch,
                    WindowDecide, StarFreeDecide, IsoCheck
test.SumTests     → SumBattery, SumDriver, Iso, engines
test.IsoDecProbe  → SumTests, SumBattery, Iso, engines
```

Two structural facts:

* Nothing outside this folder imports any of its modules: the DAG has a
  single top, `RobustCheck`.
* The test→engine direction is one-way: the only arrow pointing into
  `test/` is `SumRow → SumBattery` (the supplied row). The decision
  chain itself never reads the measurement surface (enforced since
  (132), extended to `SumCompose`/`Semilinear` by (133), verified
  empty for the engine layer by (134)).
