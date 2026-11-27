# `MonSearchOOM.lagda.md` — minimal reproduction of the 61 GB check-time memory explosion

The bug this reproduces: `cgp/robust/greedyposix/Semilinear.lagda.md`
§6 / `SumCompose.lagda.md` `+-ub`, November 2026. Type-checking one
`refl` check made Agda reach **61 GB peak RSS and get killed**
(5 min). After the engine was rewritten the same checks cost
**14 s / 1.1 GB**. Nothing about the statements changed — only the
shape of the search that the `refl` check normalises.

## Run it

From the repository root:

    /usr/bin/time -v agda -i memexp memexp/MonSearchOOM.lagda.md

The file is standalone (no `cgp` imports, only the standard library).
`N` at the end of the file is the target of the four checks; raise it
to scale the effect, delete a check to isolate it.

## What it contains

Two membership engines for the same tiny language of length
descriptions (`pt k`, `A ⊕ B`, `mon A`), deciding the same predicate
`Sem A m`:

| engine | `mon A` (sums of body values) | `A ⊕ B` (sum of two descriptions) |
|---|---|---|
| `Sem-dec-gas` (the original, `c4b07ce`) | `MonF A ℓ m` = "a sum of AT MOST `ℓ` elements": the `inj₁` branch spends gas **without consuming a summand**, so the same target is re-searched at every gas level | recurses on both sides for **every** pair `(p,q)` in `(m+1)²`, and tests `p + q ≟ m` **afterwards** |
| `Sem-dec-tgt` (the current, `021865d`) | the target IS the fuel: peel a positive summand `suc h`, recurse on the strictly smaller `m ∸ h` | the sum test runs **first**, so only pairs that add up recurse |

The four checks (`gas-1`, `tgt-1`, `gas-2`, `tgt-2`) all state `true`
for the same values, so the only difference between the runs is the
search shape.

## Measured (Agda 2.7.0.1, stdlib pre-compiled, cold module cache each run)

Peak RSS / wall time from `/usr/bin/time -v`:

| `N` | no checks (definitions only) | `tgt-2` | `gas-2` | whole file (4 checks) |
|---|---|---|---|---|
| 14 | 3 s / 0.32 GB | 3 s / 0.34 GB | 6 s / 0.61 GB | 5 s / 0.59 GB |
| 16 | 3 s / 0.29 GB | 3 s / 0.33 GB | 13 s / 1.57 GB | — |
| 18 | 3 s / 0.32 GB | 3 s / 0.34 GB | 50 s / 9.7 GB | 45–49 s / 5.9–8.9 GB |
| 20 | 3 s / 0.32 GB | 3 s / 0.34 GB | 3 min 18 s / 36.2 GB | — |

`gas-1` (the star search alone, body with one value) is FLAT:
3 s / 0.34 GB at `N = 18`, 3 s / 0.36 GB at 20, 4.7 s / 0.44 GB at 24.

So the two shapes multiply, and neither one alone is enough:

* the gas counter re-explores the same target at every level, but the
  scan is still pruned by the body's own test (`dec-×` short-circuits,
  so only values the body accepts are recursed on) — cheap for a
  single-valued body;
* the `⊕` scan with the sum test LAST removes that pruning: it calls
  the (expensive) sub-searches for all `(m+1)²` pairs before any test
  rejects them.

`gas-2` is exactly the shape the window decision of `Semilinear` §8
(`WindowS?`) runs — a sum of two star-length sets — and it is called
`M²` times per window decision, which is what turned 61 GB into a kill
in the real module.

## How the real case was bisected (the method, worth keeping)

1. Compile the file with the definitions only (checks commented out):
   7 s / 0.79 GB — the definitions are not the problem.
2. Add the `refl` checks back one at a time; one window decision at
   `k = 7` alone reached 35 GB.
3. To force a fresh check of a large module, copy it under a new
   module name (or delete `.agda-compile`) — a cached module is not
   re-checked.
4. Measure with `/usr/bin/time -v`, never by eye.

## Rules of thumb (the fix, in general)

* Make every branch **consume the principal argument**. A parameter
  that only counts steps (gas, or fuel not tied to the target)
  multiplies the search tree.
* Put the **cheapest, most pruning test first** in a nested scan:
  `(p + q) ≟ m` before the two recursive calls, not after them.
* A `refl` check against a computed value forces the whole search
  tree, so the tree's shape — not the size of the answer — decides
  peak memory. Keep the expensive checks in a separate module if they
  are only calibration.
