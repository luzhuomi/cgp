# SumRow: §7 (28) - the probe of the related-left `●` row

This module is block (28) of the `SumCompose` document, kept apart from
the `SumTests` battery on purpose: the claims here force the `●` chain
at nodes whose evaluation is LONG - minutes against the seconds every
other instance in §7 costs.

The row still open in `SumDriver` (`KnownM-known`) says: at a `●` node
with a RELATED left factor, the chain never declines when both children
publish. This is the strongest shape probed against it, and it is NOT a
counterexample.

The shape: a star-free, RELATED left ` (b●b) + b ` over a right whose
side is a MIXED UNION UNDER A CONCATENATION,
` ((d●d)★ + eee) ● f ` - a pump beside an odd-length bounded branch
(the branch lengths are disjoint: even numbers, and `3`, so NO pair of
the right reads `0` and its minimum is the POSITIVE number `1`), then
padded by a letter. Both children publish with positive minima, so no
zero arm of the chain can fire.

What the measurement says:

* the §6.3 union arm is NOT reached at this right: `mix-union-go` reads
  the right as a `+` REGEX (`mix-union-go ( s₁ + s₂ ` loc )`) and here
  the mixed union sits under a `●`. Read from the SIDE the descriptor
  already computes, that arm would cover it;
* the node is answered anyway, through the re-association /
  distribution bridge: `●-min-★rn-go` returns `just` at the node and
  the record comes back through `mgp-ldist` (§6.2-quinquies/-sexies);
* the node publishes at FOUR taggings of the same shape - tags
  9900-9920, tags 1457-1470, and both mixed taggings (one family's
  left with the other's right) - at the same value `0`. The verdict of
  the engine at a `●` node is a function of the shape, not of the
  location tags, at every instance tried here.

So the row stands: unproved, unrefuted, and one more right shape known
to be covered.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumRow where

import cgp.RE as RE
open RE using ( RE; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver
import cgp.robust.greedyposix.test.SumBattery as SumBattery
open SumBattery

import Data.Bool as Bool
open Bool using (true)

import Data.Maybe as Maybe
open Maybe using (just; nothing; is-just)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)

-- the shape, at the tags 1457-1470

rA-b : RE
rA-b = $ 'b' ` 1457

rA-b2 : RE
rA-b2 = ( rA-b ● rA-b ` 1458 )

rA-L : RE
rA-L = rA-b2 + rA-b ` 1459

rA-d : RE
rA-d = $ 'd' ` 1460

rA-d2 : RE
rA-d2 = ( rA-d ● rA-d ` 1461 )

nε-rA-d2 : ε∉ rA-d2
nε-rA-d2 = RE.ε∉snd RE.ε∉$

rA-e : RE
rA-e = $ 'e' ` 1462

rA-e3 : RE
rA-e3 = ( ( rA-e ● rA-e ` 1463 ) ● rA-e ` 1464 )

rA-f : RE
rA-f = $ 'f' ` 1465

rA-R : RE
rA-R = ( rA-d2 * nε-rA-d2 ` 1466 ) + rA-e3 ` 1467

rA-R2 : RE
rA-R2 = ( rA-R ● rA-f ` 1468 )

rA-N : RE
rA-N = ( rA-L ● rA-R2 ` 1470 )

-- the same shape, at the tags 9900-9920

rB-b : RE
rB-b = $ 'b' ` 9900

rB-b2 : RE
rB-b2 = ( rB-b ● rB-b ` 9901 )

rB-L : RE
rB-L = rB-b2 + rB-b ` 9902

rB-d : RE
rB-d = $ 'd' ` 9903

rB-d2 : RE
rB-d2 = ( rB-d ● rB-d ` 9904 )

nε-rB-d2 : ε∉ rB-d2
nε-rB-d2 = RE.ε∉snd RE.ε∉$

rB-e : RE
rB-e = $ 'e' ` 9905

rB-e3 : RE
rB-e3 = ( ( rB-e ● rB-e ` 9906 ) ● rB-e ` 9907 )

rB-f : RE
rB-f = $ 'f' ` 9908

rB-R : RE
rB-R = ( rB-d2 * nε-rB-d2 ` 9910 ) + rB-e3 ` 9911

rB-R2 : RE
rB-R2 = ( rB-R ● rB-f ` 9912 )

rB-N : RE
rB-N = ( rB-L ● rB-R2 ` 9920 )

-- the two MIXED taggings: one family's left, the other's right

rC-N : RE
rC-N = ( rA-L ● rB-R2 ` 1470 )

rD-N : RE
rD-N = ( rB-L ● rA-R2 ` 9920 )

-- THE CHILDREN, at exact values: the left's minimum is `1` (the letter
--   branch of the union), the right's is `1` too (the star's EMPTY
--   forest beside the letter), and neither is zero, so no zero arm of
--   the `●` chain fires at any of the four nodes.
rA-L-min : mgapSC rA-L ≡ just 1
rA-L-min = refl

rA-R2-min : mgapSC rA-R2 ≡ just 1
rA-R2-min = refl

rB-L-min : mgapSC rB-L ≡ just 1
rB-L-min = refl

rB-R2-min : mgapSC rB-R2 ≡ just 1
rB-R2-min = refl

rB-R2-just : is-just (KnownM-go rB-R2) ≡ true
rB-R2-just = refl

-- THE ARM THAT IS NOT REACHED: the §6.3 union dispatch reads the right
--   as a `+` regex, and this right is a `●`.
rA-mix : mix-union-go rA-R2 ≡ nothing
rA-mix = refl

rB-mix : mix-union-go rB-R2 ≡ nothing
rB-mix = refl

-- THE ARM THAT ANSWERS INSTEAD: the re-association/distribution bridge
--   at the node (its record then comes back through `mgp-ldist`).
rB-rn : is-just (●-min-★rn-go {rB-R2} {9920} rB-L (KnownM-go rB-R2))
          ≡ true
rB-rn = refl

-- THE FOUR NODES publish, at the same value: the minimum is `0` — the
--   left pair `(b●b) > (b)` differs by `1`, and a pair of the right at
--   the OPPOSITE difference ( `(d●d)f` against `eeef` , `3` against
--   `4` , balanced by the letter both end with) cancels it.
rA-N-min : mgapSC rA-N ≡ just 0
rA-N-min = refl

rB-N-min : mgapSC rB-N ≡ just 0
rB-N-min = refl

rC-N-min : mgapSC rC-N ≡ just 0
rC-N-min = refl

rD-N-min : mgapSC rD-N ≡ just 0
rD-N-min = refl

-- and the verdicts are not tag-dependent: the same value at the two
--   mixed taggings is the point of the two claims above.
rA-N-just : is-just (KnownM-go rA-N) ≡ true
rA-N-just = refl

rB-N-just : is-just (KnownM-go rB-N) ≡ true
rB-N-just = refl

rC-N-just : is-just (KnownM-go rC-N) ≡ true
rC-N-just = refl

rD-N-just : is-just (KnownM-go rD-N) ≡ true
rD-N-just = refl
```
