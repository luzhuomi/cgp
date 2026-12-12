# SumTests: the §7 machine-check battery

§7 of the `SumCompose` document, as its own module. It imports
`cgp.robust.greedyposix.SumDriver` (§6.5/§8), which re-exports the
base `cgp.robust.greedyposix.SumCompose` (§1-§6.4) - no name changes
place. The section numbers keep the numbering of that one document.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumTests where

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver

import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck
  using ( tri; ShortPair; LongPair
        ; short→noniso₁; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.Iso as IsoMod

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; mb2; star-b2b; nε-b2b
        ; anyTree; wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; sp-★-nrp; lp-★-dnp; inv-★-der; tree-≟; dnp-★ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; is-yes? ; sf-$; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; dnp?; nrp?
        ; dnp-+; dnp-●?; dnp-★?
        ; sp-●-right
        ; ShortPair-+→; ShortPair-+←ˡ; ShortPair-+←ʳ; ShortPair-+←×
        ; LongPair-+→; LongPair-+←ˡ; LongPair-+←ʳ; LongPair-+←×
        ; CrossShort; crossShort?; descend-●; descend-●-narrow
        ; TopShort●; TopShort-●→; topShort→crossSS
        ; descendLP-●; descendLP-●-narrow
        ; TopLong●; TopLong-●→; topLong→crossSS
        ; sp-●-liftL; sp-●-liftR; lp-●-liftL; lp-●-liftR
        ; sp-★-lift; lp-★-lift; no-ᵍ-nil-nil; no-RP-ε; no-RP-$
        ; RP-●¬
        ; len-single)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; DGP; mgpSR; dgpSR; ¬nrp; ¬dnp; mgpZ?; dgpZ?
        ; allTrees; allTrees∈; allPairs; allPairs∈; b2b★; mgp-●ʳ
        ; nrp-●ʳ-pad; gap-●-pad
        ; inv-NRP-●; inv-NRP-●ˢ; ★-min-bound; ★-der-diff
        ; srch; SR; found; none; ∈l-ˡ; ∈l-ʳ; ∈l-map
        ; dgp-●ʳ; inv-DNP-●; uniq?; gapP; dgapP; lb-DNP-●
        ; Uniq; uniq-ε; uniq-$; uniq-●; dnp-●ˡ-pad
        ; lb-DNP-●-pairR; ∸-ext
        ; dnp-●ʳ-pad-self; dgap-●-pad-self; dnp-●ˡ-pad²; dgap-●-pad²
        ; flatVal; flatVal?; mgp-●ˡ-flat; inv-NRP-●ˡ-flat
        ; dgp-●ˡ-uniq; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0
        ; resid-●?; residLP-●?; residLP-fit?)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; Pair₂; gapped; MinD; pair-of-win
        ; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.LenSearch as LenSearch

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear
  using ( lenSL; Sem; Sem-side; WindowSide?; pair₂-ub; minDiff-ub?
        ; minDiff-ub?-just; posVal; posVal-lenSL-known
        ; exact-∀; ok; fail
        ; Dist?; realize; realize-Tot; Sem-dec; minVal; handle?
        ; amb-splits
        ; repl; AllP-repl; Tot-repl
        ; len∈; Tot-unique; Tot-wlen
        ; SL; Side; sdd-bdd; sdd-pmp; sdd-sum; sdd-cat; _∪_; _⊕_
        ; Closed; head-bdd; dist-ub; dist-ge; d≤p*d
        ; cat-zeroˡ; ★-pair-at; cat-min-zero; two★-min-zero; ∪-pairˡ
        ; two∪-zero-pair; two∪-min-zero; ★-pair-len; two★-zero-at
        ; zero-MGP; two★-MGP; two∪-MGP; MGP-uniq
        ; Ctx; idy; ●ˡ; ●ʳ; +ˡ; +ʳ; pump-cat-zero; pump-cat-MGP
        ; cap-●ˡ; cap-●ʳ; noPair-$; flatLen-$
        ; mix-●; mix-+; mix-★; mix-zero; cat-zero-arms
        ; ★-mix-zero; pump-★-zero; Closed; closed-mon
        ; ★-neq-len; ★-nozero; ★-★-zero
        ; ★-zero-if; ★-zero-cases
        ; ★-gap-sem; ★-zero-none
        ; Cat-Meet; meet-bdd-dec; meet-MGP; cat-zero-bdd?
        ; side-form?; cat-zero-side?; cat-zero-pmp
        ; cat-zero-pmp?; zero-MGP; Side-bdd)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; []; _∷_)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Nat as Nat
open Nat using (ℕ; _+_; _*_; suc; zero; _≟_)
open Nat._≤_ using (z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; <⇒≤; <-trans; <-≤-trans; <-irrefl
        ; ∸-monoˡ-≤; ∸-monoʳ-≤; m∸n≤m; ≤-antisym
        ; ≤-<-trans; ≰⇒>; _≤?_
        ; n∸n≡0
        ; m≤n⇒m≤1+n; m≤n⇒m∸n≡0; m≤n⇒m≤n+o; m≤m+n; m≤n+m; m≤n+m∸n
        ; +-comm; +-monoˡ-≤; +-monoʳ-≤; +-mono-≤; [m+n]∸[m+o]≡n∸o
        ; +-cancelˡ-≡
        ; +-assoc; +-suc; +-identityʳ; +-cancelˡ-≤; +-cancelˡ-<
        ; m∸n+n≡m; m+n∸n≡m
        ; m+n∸m≡n; m+[n∸m]≡n; ∸-+-assoc
        ; *-monoʳ-≤; ∸-monoˡ-<
        ; m≤m⊔n; m≤n⊔m; ⊔-lub; +-∸-assoc )

import Data.Sum as Sum
open Sum using ( inj₁; inj₂)

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using ( Dec; yes; no; ¬_)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; trans; subst; sym; cong)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Data.Unit as Unit
```

## 7. Machine checks



`b3` is a single-tree (derivation-free, DNP-free) three-letter
sequence; every cross minimum below is realized against a star body or
refuted by the disjoint ranges. Locations 170–206, 220–228, 232–250,
270–282, 290–298, 401–422 and 443–473 are fresh labels.

```agda
b3 : RE
b3 = ( $ 'b' ` 172 ) ● ( ( $ 'b' ` 173 ) ● ( $ 'b' ` 174 ) ` 176 ) ` 175

-- left bounded (maxLen b2b = 2): the pair (b2b-tree , star-min-tree)
--   has gap 0, and the star child's own minimum is 2 — the cross
--   wins: MGP (b2b + b2b★) = 0.
mgap-sum₁ : mgapSC ( b2b + b2b★ ` 170 ) ≡ just 0
mgap-sum₁ = refl

-- right bounded: the scan runs at K = 2 (the star child's minimum);
--   the pair (star-min-tree , b2b-tree) has gap 0: MGP = 0.
mgap-sum₂ : mgapSC ( b2b★ + b2b ` 171 ) ≡ just 0
mgap-sum₂ = refl

-- star (even lengths ≥ 2) against the single length 3: both children
--   known (MGP 2 / exact none); the minimum cross gap is 4 ∸ 3 = 1
--   and beats the star's own 2: MGP = 1.
mgap-sum₃ : mgapSC ( b2b★ + b3 ` 176 ) ≡ just 1
mgap-sum₃ = refl

-- single length 1 against single length 2: no cross pair (2 ≤ 1
--   fails), no ordered child — all three families are EMPTY. The `+`
--   clause used to stop there and answer the DON'T-KNOW; the node is
--   star-free, so it now falls through to the EXACT enumeration and
--   publishes the EMPTY verdict (`sfM-go` → `sfM`, whose none-case IS
--   that verdict). A verdict's POLARITY is pinned by the PAIR of
--   checks: `is-just` (a verdict, not a don't-know) with `mgapSC ≡
--   nothing` (it is the empty-family one, no number comes out).
KnownM-sum₄? : is-just (KnownM? ( ( $ 'b' ` 178 ) + b2b ` 179 )) ≡ true
KnownM-sum₄? = refl
KnownM-sum₄ : mgapSC ( ( $ 'b' ` 178 ) + b2b ` 179 ) ≡ nothing
KnownM-sum₄ = refl

-- and the published verdict is exactly what the HEADLINE needs: it
--   COMPOSES. Through `●-go`/`inv-NRP-●` the right's empty verdict is
--   the node's empty verdict at a derivation-free left; through
--   `●-goD`/`dgp-●ʳ` the right's DGP record is the node's, and the
--   seq₂-lift preserves its number. The DGP side is the sharper
--   demonstration: neither child of that `+` HAS a DGP (both are
--   single-tree), so `dgp-+` refuses and the record can only come from
--   the exact search — the node's own RL pair, long-gap 1 ∸ 2 = 0.
--   Both ● nodes read `nothing` before the fall-through.
--   Locations 630-635 are fresh labels.
KnownM-chain? : is-just (KnownM? ( ( $ 'a' ` 630 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 631 ) ` 632 )) ≡ true
KnownM-chain? = refl
KnownM-chain : mgapSC ( ( $ 'a' ` 630 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 631 ) ` 632 ) ≡ nothing
KnownM-chain = refl
dgap-chain-+ : dgapSC ( ( $ 'b' ` 178 ) + b2b ` 634 ) ≡ just 0
dgap-chain-+ = refl
dgap-chain : dgapSC ( ( $ 'a' ` 633 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 634 ) ` 635 ) ≡ just 0
dgap-chain = refl
-- the DGP dual: no DNP child (both single-tree), the RL pair
--   (b2b-tree, b3-tree) has long-gap 3 ∸ 2 = 1: DGP = 1 — the
--   unconditional existence of a DGP at a sum.
dgap-sum₁ : dgapSC ( b3 + b2b ` 180 ) ≡ just 1
dgap-sum₁ = refl

-- two letters: the RL pair has long-gap 1 ∸ 1 = 0: DGP = 0.
dgap-sum₂ : dgapSC ( ( $ 'b' ` 182 ) + ( $ 'c' ` 183 ) ` 184 )
  ≡ just 0
dgap-sum₂ = refl

-- ● OVER A DERIVATION-FREE, UNIQUE LEFT (the computed uniqueness of
--   MinGap uniq? — the m2 shape, previously only reachable with a
--   hand-written uniq-b2b): the DGP is the right factor's star DGP
--   (minLen b2b = 2), the seq₂-lift preserves the long-gap.
dgap-●-m2 : dgapSC ( b2b ● b2b★ ` 190 ) ≡ just 2
dgap-●-m2 = refl

-- the same shape over a right factor with NO DNP pair (a single
--   letter): the node has no DNP pair either — a VERDICT is published
--   (is-just distinguishes it from the don't-know), and it is the
--   empty-family one, so no number comes out.
dgap-●-none? : is-just (KnownD? ( b2b ● ( $ 'c' ` 191 ) ` 192 )) ≡ true
dgap-●-none? = refl
dgap-●-none : dgapSC ( b2b ● ( $ 'c' ` 191 ) ` 192 ) ≡ nothing
dgap-●-none = refl

-- ● with a RELATED left factor is now answered by the exact star-free
--   search as fallback: mb2 = (b●b) + b has the derivation
--   (b●b) >ᵍ b (choice-lr), so the node's only ordered pairs are
--   (5-letter tree, 4-letter tree) — MGP = 1.
mgap-●-sf : mgapSC ( StarBound.mb2 ● b3 ` 193 ) ≡ just 1
mgap-●-sf = refl

-- BOTH sides unbounded, and both have an ε-tree (two star roots): the
--   cross pair of the two empty forests has gap 0, which is minimal —
--   no window question (the first closed family of item 1(a)).
mgap-+-both★ : mgapSC ( b2b★ + StarBound.star-★-mb2 ` 196 ) ≡ just 0
mgap-+-both★ = refl

-- the same node with a left factor that has NO ε-tree ((b●b)★ ● b,
--   lengths 1, 3, 5, …): that left factor is now DECIDED — its right
--   factor `b` is single-valued with no related pair, so the node's
--   ordered pairs are exactly the seq₁-lifts of the star's (`●-goM-flat`
--   through `mgp-●ˡ-flat`, minimum 2, check below) — and this `+` node
--   then takes the RIGHT child's zero minimum (`mgp-+ʳ0`): `just 0`.
mgap-+-noε : mgapSC ( StarBound.star-●-b1 + StarBound.star-★-mb2 ` 197 )
  ≡ just zero
mgap-+-noε = refl

-- the exact lift itself, read at the child: (b●b)★ ● b has minimum
--   exactly the star's 2 (the seq₁-lift, nothing else exists).
mgap-●-lift : mgapSC StarBound.star-●-b1 ≡ just 2
mgap-●-lift = refl

-- the PAIR-SET SPECTRUM scan: the left is `b2b★`, whose body is
--   single-valued (length 2), so every related difference of the left
--   is an EVEN number; the right `ε + (b●b)●(b●b)` has lengths {0,4}
--   — a bounded side with bound 4. The star's own minimum pair has
--   difference 2, which the right does NOT realise, and the fixed
--   anchors miss it too (no tree of length 2), so the node is settled
--   only by walking the spectrum: the difference 4 (two body copies
--   against the empty forest) IS realised at (0, 4), the balance
--   4 + 0 ≡ 0 + 4 holds, and a node pair of gap 0 is a minimum:
--   MGP = 0.
mgap-●-spectrum : mgapSC ( b2b★ ● ( ε + ( b2b ● b2b ` 222 ) ` 221 ) ` 220 )
  ≡ just 0
mgap-●-spectrum = refl

-- the same scan over a body that is NOT single-valued: the left is
--   `((b●b) + (b●b●b)) ★` — body lengths {2, 3}, so the old walk over
--   the multiples of one body length did not apply, and the right
--   `ε + (b●b)●(b●b●b)` has lengths {0, 5} (a BOUNDED side, bound 5).
--   The star's minimum pair difference is 2, which the right does not
--   realise; the difference 5 is a forest of TWO DIFFERENT body trees
--   (2 + 3) — and the length description of the star says exactly
--   which lengths it realises, so walking the description finds it:
--   realised at (0, 5), the balance 5 + 0 ≡ 0 + 5 is a gap-0 node
--   pair, the minimum is 0. No earlier rule settles this node (it
--   answered `nothing` before the walk): the body's pair differences
--   are not the star's, and `mgpZ?` finds no zero pair.
mgap-●-spec-multi : mgapSC ( ( ( b2b + b3 ` 236 )
                                * ( RE.ε∉_+_ (RE.ε∉fst RE.ε∉$)
                                         (RE.ε∉fst RE.ε∉$) ) ` 232 )
                             ● ( ε + ( b2b ● b3 ` 234 ) ` 233 ) ` 235 )
  ≡ just 0
mgap-●-spec-multi = refl

-- and the guard for the OTHER half of the case split in `●-mult`'s
--   scope note: the left `( (b●b) + b ) ★` has a BODY that carries a
--   derivation (`(b●b) >ᵍ b`, `choice-lr`), and `star-head` puts NO
--   condition on the tails — so `( u ∷ v ∷ [] ) >ᵍ ( v ∷ u ∷ [] )` is a
--   gap-0 pair of the star (`lift-swap`, published by `mgpZ?`), and
--   the node is settled at `0` by the zero rules without any scan.
--   That is why the spectrum scan only ever has to work for a star
--   whose BODY has no related pair.
mgap-●-bodypair : mgapSC ( StarBound.star-★-mb2
                             ● ( ε + ( b2b ● b2b ` 250 ) ` 249 ) ` 248 )
  ≡ just 0
mgap-●-bodypair = refl

-- the SAME scan at a SEQ-shaped left: `((b●b)★ ● b) ● (ε + (b●b)●(b●b))`.
--   The left's own minimum is 2 (the star's, transported through the
--   single-valued factor `b`: `●-goM-flat`), it has NO zero pair, and
--   the pair it publishes has difference 2 — which the right (lengths
--   {0, 4}) does NOT realise, as the fixed anchors confirm (no right
--   tree of length 2). But the star also relates a TWO-COPY forest to
--   the empty one, difference 4; carried through the `b` factor by
--   `rp-●-pad` (both sides padded with the SAME tree, length 1, which
--   cancels in the difference: the pair is (5, 1)), the pair-distance
--   decision realises the distance 4 at (0, 4) and 5 + 0 ≡ 1 + 4 is
--   an ordered node pair of gap 0, so the minimum is 0. This node
--   answered `nothing` before: the scan stopped at the bare star, it
--   could not build a witness for a padded left.
mgap-●-spec-seq : mgapSC ( StarBound.star-●-b1
                             ● ( ε + ( b2b ● b2b ` 242 ) ` 241 ) ` 240 )
  ≡ just 0
mgap-●-spec-seq = refl

-- and the same with a DIFFERENT padding factor: the left is
--   `((b●b)★ ● ((b●b) + b))`. Its published pairs are the `seq₁`-
--   lifts of the star's (difference 2), which the right does not
--   realise; the padding tree the lift uses is now the SHORTEST tree
--   of a multi-tree factor (`anyTree` picks the letter, length 1), and
--   the two-copy forest (difference 4) balances the same way:
--   5 + 0 ≡ 1 + 4.
mgap-●-spec-seq2 : mgapSC ( ( b2b★ ● ( b2b + ( $ 'b' ` 244 ) ` 243 ) ` 242 )
                             ● ( ε + ( b2b ● b2b ` 246 ) ` 245 ) ` 247 )
  ≡ just 0
mgap-●-spec-seq2 = refl

-- the POSITIVE MINIMA of §6.2, at a BARE-STAR left with a PAIR-FREE
--   body and a BOUNDED right with KNOWN status. `((b●b●b)★ ●
--   ((b●b●b) + b))`: neither zero rule fires, the star has no zero
--   pair (its body has no related pair, so its own pairs are the
--   equal-head spines, minimum `minLen = 3`), and the node is
--   starful, so the enumeration does not apply; the exact-distance
--   anchors look for a right tree PAIR at the left's difference and
--   find none. The seq₂ family is the right cross pair (lengths 3, 1,
--   gap 2); the seq₁ family is one copied forest of the star against
--   the right's trees: `3 + 1 ∸ 3 = 1`, and the fold proves no other
--   pair is below. All three checks below answered `nothing` before
--   this rule.
b3★ : RE
b3★ = b3 * ( RE.ε∉fst RE.ε∉$ ) ` 275
mgap-●-pmin₁ : mgapSC ( b3★ ● ( b3 + ( $ 'b' ` 276 ) ` 278 ) ` 277 )
  ≡ just 1
mgap-●-pmin₁ = refl

-- the same left, right side `(b●b) + b`: now the right's OWN minimum
--   is the smaller family — the cross pair (2, 1) with gap `2 ∸ 1 =
--   1` — and the seq₁ records only reach `3 + 1 ∸ 2 = 2`.
mgap-●-pmin₂ : mgapSC ( b3★ ● ( b2b + ( $ 'b' ` 276 ) ` 280 ) ` 279 )
  ≡ just 1
mgap-●-pmin₂ = refl

-- the same right, a star with minLen 2 on the left: `((b●b)★ ●
--   ((b●b) + b))` — the seq₁ value `2 + 1 ∸ 2 = 1` and the right's
--   minimum 1 agree, and the scan proves neither family goes lower.
mgap-●-pmin₃ : mgapSC ( StarBound.star-b2b
                          ● ( b2b + ( $ 'b' ` 276 ) ` 282 ) ` 281 )
  ≡ just 1
mgap-●-pmin₃ = refl

-- PADDED left (§6.2-bis): `((b3★ ● mb2) ● (b³ + b))`. The scan runs
--   at the star `b3★`, padding `r = mb2`, multi-length BOUNDED right
--   `b³ + b` (own pair: trees 3 and 1). The minimum is ZERO, carried
--   by the seq₁-at-`● r` record with INDEPENDENT paddings: take the
--   star pair `(s ● x , x)` at `b3★` (the sole b3-tree `s`, length 3,
--   `x` empty), pad the two sides with DIFFERENT `mb2` trees — `b` on
--   the long side, `b●b` on the short — and with DIFFERENT right
--   trees — `b` left, `b³` right: `3 + 1 + 1 = 2 + 3`, an equal-length
--   pair, hence gap 0, automatically minimal. No earlier rule reaches
--   it: no factor has a zero minimum (1 and 2), the distance rule
--   balances its two left witnesses (gaps 1 and 3) against right
--   distances ±2 only, the flat lift needs a single-valued right, the
--   old star scan needs the left to BE the star, and the body-pair
--   rule needs a body with related pairs (`b3` has none).
mgap-●-pmin₄ : mgapSC ( ( b3★ ● StarBound.mb2 ` 360 )
                          ● ( ( ( $ 'b' ` 353 )
                              ● ( ( $ 'b' ` 354 ) ● ( $ 'b' ` 355 ) ` 356 )
                              ` 357 ) + ( $ 'b' ` 358 ) ` 359 ) ` 361 )
  ≡ just 0
mgap-●-pmin₄ = refl

-- TRAILING-STAR left (§6.2-ter): `((c●c) ● (d●d)★) ● (b⁶+b³)`.
--   The spine `c●c` and the body `d●d` are pair-free, the right
--   factor is multi-valued (lengths 6 and 3, own minimum 3 — the
--   cross pair), and the spine pairs a single non-empty star forest
--   against the right's trees: the minimum `1` is carried by the
--   record with forest weight 4 — `(4 + 3) ∸ 6 = 1`, admissible since
--   `6 ≤ 4 + 3` — while the star's own minimum forest (weight 2)
--   cannot balance a length-6 right tree: `2 + 3 < 6` (that pairing
--   is a DEFICIT node pair, no minimum carries it). The seq₂ family
--   is the right's own minimum 3. No earlier rule reaches this node:
--   the left is neither a bare star, a padded star nor a star-free
--   regex, no factor has a zero minimum (2 and 3), and the
--   distance/flat rules need shapes this node does not have.
mgap-●-pmin₅ : mgapSC ( ( ( ( $ 'c' ` 369 ) ● ( $ 'c' ` 370 ) ` 368 )
                          ● ( ( ( $ 'd' ` 366 ) ● ( $ 'd' ` 367 ) ` 365 )
                              * ( RE.ε∉fst RE.ε∉$ ) ` 362 ) ` 363 )
                          ● ( ( ( $ 'b' ` 373 )
                              ● ( ( $ 'b' ` 374 )
                                ● ( ( $ 'b' ` 379 )
                                  ● ( ( $ 'b' ` 380 )
                                    ● ( ( $ 'b' ` 381 ) ● ( $ 'b' ` 382 )
                                        ` 383 )
                                    ` 384 )
                                  ` 385 )
                                ` 386 )
                              ` 377 )
                            + ( ( $ 'b' ` 387 )
                              ● ( ( $ 'b' ` 388 ) ● ( $ 'b' ` 389 ) ` 390 )
                              ` 391 ) ` 371 ) ` 364 )
  ≡ just 1
mgap-●-pmin₅ = refl

-- A TRAILING-STAR left with a RELATED spine (§6.2-quater):
--   `((c²+c) ● (d●d)★) ● (b⁶+b³)`. The spine `c²+c` is STAR-FREE
--   with exactly one ordered pair (the sum's free cross pair
--   `c² > c`, lengths 2 and 1), the body `d●d` is pair-free, and the
--   right is multi-valued (lengths 6 and 3). The minimum `0` is a
--   PAIR-SET record: the spine pair (c², c) with TWO INDEPENDENT
--   star forests (weights 2 and 0) and INDEPENDENT right trees (3
--   and 6): `(2 + (2 + 3)) ∸ (1 + (0 + 6)) = 0`, admissible since
--   `7 ≤ 7`. Nothing earlier reaches this node: §6.2-ter refuses the
--   spine's pair, §6.3 refuses the star in the left, one COLLAPSED
--   forest at equal right trees costs at least 2 (the body's own
--   minimum), the right's own minimum is 3, and every PAIR-SET
--   record at zero forest difference costs at least the pair gap 1.
mgap-●-pmin₆ : mgapSC ( ( ( ( ( ( $ 'c' ` 443 ) ● ( $ 'c' ` 444 ) ` 445 )
                            + ( $ 'c' ` 446 ) ` 447 )
                           ● ( ( ( $ 'd' ` 448 ) ● ( $ 'd' ` 449 ) ` 450 )
                               * ( RE.ε∉fst RE.ε∉$ ) ` 451 ) ` 452 )
                          ● ( ( ( $ 'b' ` 460 )
                              ● ( ( $ 'b' ` 461 )
                                ● ( ( $ 'b' ` 462 )
                                  ● ( ( $ 'b' ` 463 )
                                    ● ( ( $ 'b' ` 464 ) ● ( $ 'b' ` 465 )
                                        ` 466 )
                                    ` 467 )
                                  ` 468 )
                                ` 469 )
                              ` 470 )
                            + b3 ` 471 ) ` 472 ) )
  ≡ just 0
mgap-●-pmin₆ = refl

--   the SAME left, single-valued right `b³`: the right shift cancels
--   and the minimum is the spine PAIR's own gap — the record (c², c)
--   at EQUAL star forests gives `(2 + (0 + 3)) ∸ (1 + (0 + 3)) = 1`
--   (admissible since `4 ≤ 5`); nothing goes below it because the
--   deficit bound caps the forest difference and every forest length
--   of this star is even. This node answered `nothing` before
--   §6.2-quater.
mgap-●-pmin₇ : mgapSC ( ( ( ( ( ( $ 'c' ` 443 ) ● ( $ 'c' ` 444 ) ` 445 )
                            + ( $ 'c' ` 446 ) ` 447 )
                           ● ( ( ( $ 'd' ` 448 ) ● ( $ 'd' ` 449 ) ` 450 )
                               * ( RE.ε∉fst RE.ε∉$ ) ` 451 ) ` 452 )
                          ● b3 ` 473 ) )
  ≡ just 1
mgap-●-pmin₇ = refl

-- the PAIR-SET rule (§6.3): a STAR-FREE left with related pairs and an
--   UNBOUNDED right. `mb2 = (b●b) + b` has exactly ONE ordered pair —
--   the cross pair of its injections, trees of length 2 and 1 (its
--   reverse is not ordered) — and `b2b★` is a PUMP side (period 2, even
--   lengths): NO pair of its trees sits at the left's difference 1, so
--   the exact-distance anchors find nothing and the node is starful, so
--   the enumeration does not apply. The scan runs at
--   `B = hb + per · suc (maxLen mb2)`: the equal-padding record of the
--   pair gives exactly its gap `2 ∸ 1 = 1`; a record at a DIFFERENCE
--   needs a realised distance at most 1 and the pump has none, and the
--   right's own minimum is 2. All three checks below answered `nothing`
--   before this rule.
mgap-●-pair₁ : mgapSC ( StarBound.mb2 ● b2b★ ` 290 ) ≡ just 1
mgap-●-pair₁ = refl

-- the same right, the left `((b●b)●(b●b)) + b`: its own minimum is 3,
--   but the pump DOES realise the difference 2, which stays admissible
--   (`1 + (x + 2) ≤ 4 + x`), and the DESCENDED record — the pair
--   against right trees at (2, 4) — reaches `4 + 2 ∸ (1 + 4) = 1`. The
--   record family, not the left's own gap, decides the node.
mgap-●-pair₂ : mgapSC ( ( ( b2b ● b2b ` 292 ) + ( $ 'b' ` 293 ) ` 291 )
                      ● b2b★ ` 294 ) ≡ just 1
mgap-●-pair₂ = refl

-- the DEFICIT shape, the reason the length-order gate was dropped:
--   `(b●b) + ((b●b)●b)` has exactly ONE ordered pair, the cross pair of
--   trees of length 2 and 3 — the LONGER tree SECOND, so the left has NO
--   admissible pair at all (its `KnownM?` is the `¬ NRP` verdict, and
--   the §6.1 exact-distance rule is decided NO here: the pump realizes
--   no odd distance). The pair IS admissible once padded TOWARD the
--   deficit: its gap is exactly the padding difference MINUS 1, and the
--   smallest difference the pump realizes at or above 1 is 2, so the
--   least gap is `2 ∸ 1 = 1` — the record at right lengths (2, 0), the
--   pump distance `per · suc δ` that `Semilinear.dist-ge` realizes
--   below the head bound (0 here). Before the deficit case this answered
--   `nothing`.
mgap-●-pair-def : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 296 ) ` 297 ) ` 295 )
                          ● b2b★ ` 298 ) ≡ just 1
mgap-●-pair-def = refl

-- the MIXED-UNION right (§6.3, union clause): a BOUNDED branch beside
--   a PUMPED one. `b4★` realises the multiples of 4 (period 4, head
--   value 0); the other branch is the single length 2. The merged side
--   is `sdd-sum` — neither ONE pump nor ONE bound — so the pump-side
--   extraction fails and the dispatch runs the mixed search at
--   `B = (hb ⊔ ub) + per · suc (maxLen l)`. The left `b5 + b4` has
--   one ordered pair (trees 5 ▹ 4, difference 1): the right realises
--   NO distance 1 (its distances are the multiples of 4 and the even
--   cross differences), so no gap-0 balance exists, and the record of
--   the pair at right lengths (0, 0) — the star's ε-tree on both
--   sides — gives gap 1. Before the union clause this answered
--   `nothing`.
b4★ : RE
b4★ = ( b2b ● b2b ` 320 ) * ( RE.ε∉fst (RE.ε∉fst RE.ε∉$) ) ` 321

mgap-●-mix₁ : mgapSC ( ( ( ( b2b ● b2b ` 305 ) ● ( $ 'b' ` 306 ) ` 304 )
                      + ( b2b ● b2b ` 307 ) ` 303 )
                      ● ( b2b + b4★ ` 308 )
                      ` 302 ) ≡ just 1
mgap-●-mix₁ = refl

-- the same MIXED right, a DEFICIT left: `(b●b) + ((b●b)●b)` carries
--   its one ordered pair with the LONGER tree second (deficit 1). The
--   pair only becomes admissible once padded TOWARD the deficit; the
--   record at right lengths (2, 0) — the bounded branch first, the
--   pumped one (its ε-tree) last — closes it to gap `|2 + 2 ∸ 3| = 1`,
--   and a gap 0 needs distance 1 across the right's trees, which no
--   pair REALISES (all its distances are EVEN).
mgap-●-mix₂ : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 313 ) ` 314 ) ` 312 )
                      ● ( b2b + b4★ ` 315 )
                      ` 311 ) ≡ just 1
mgap-●-mix₂ = refl

-- the NESTED-UNION right (§6.3, union clause, recursive case): the
--   PUMPED leaf sits INSIDE a branch: `b2b + (b4★ + b6)` — the side is
--   a `sdd-sum` of a bound and a `sdd-sum` (a pump and a bound), which
--   no merge rule collapses (`Sem-side` merges bounds and pumps only
--   pairwise). The spine walk (`mix-union?`) still finds exactly ONE
--   pumped leaf (the star, period 4, head value 0) beside BOUNDED
--   branches, glues the branch views (`nest∪ʳ`) and runs the same
--   search at `B = (hb ⊔ ub) + per · suc (maxLen l)` with the MERGED
--   complement bound `ub = 2 ⊔ 6`. The two bounded leaves have EVEN
--   lengths (2 and 6) and the star the multiples of 4, so the right
--   realises no ODD distance and no pair of its lengths balances the
--   left's difference 1; its own minimum is 2. The record at the
--   star's two ε-trees gives gap 1. Before this increment the side
--   was a nested `sdd-sum` and this answered `nothing`.
b6 : RE
b6 = ( b2b ● b2b ` 341 ) ● b2b ` 342

mgap-●-mix₃ : mgapSC ( StarBound.mb2
                     ● ( b2b + ( b4★ + b6 ` 332 ) ` 331 )
                     ` 330 ) ≡ just 1
mgap-●-mix₃ = refl

-- the same NESTED right, a DEFICIT left: the pair (trees 2 ◃ 3) has
--   no gap-0 record (odd distance 1 again unrealised), and the record
--   at (0, 0) — the star's ε-trees, inside the scan through the
--   branch view — gives gap `|2 ∸ 3| = 1`.
mgap-●-mix₄ : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 336 ) ` 337 ) ` 335 )
                      ● ( b2b + ( b4★ + b6 ` 334 ) ` 333 )
                      ` 332 ) ≡ just 1
mgap-●-mix₄ = refl

-- TWO pumped leaves in the spine — the shape ONE pump view cannot
--   bound — never reaches the search either: every pump leaf is a
--   star, so BOTH halves of the top union carry an ε-tree, the
--   right's own status is `0` (`mgp-+-0`: the `choice-lr` cross pair
--   of the two ε-trees has gap `0 ∸ 0 = 0`), and that ZERO minimum
--   lifts through `seq₂` (`mgp-●-0ʳ`, run by `●-goM-r0` before the
--   scan dispatch) to settle the NODE at 0 — which is the truth:
--   `((w ● ε₁) , (w ● ε₂))` is an ordered node pair of gap 0. No
--   two-pump arm is needed.
mgap-●-mix₅ : mgapSC ( StarBound.mb2
                     ● ( ( b4★ + b2b ` 352 ) + ( b6 + b4★ ` 351 ) ` 350 )
                     ` 349 ) ≡ just 0
mgap-●-mix₅ = refl

-- the DGP side of the same shape: (b●b)★ ● b. The right factor `b` is
--   single-TREE, so the node's DNP pairs are exactly the seq₁-lifts of
--   the star's and the left DGP transports (`dgp-●ˡ-uniq`): the star's
--   2, exactly as `dgapZ b2b★` publishes for the star itself.
dgap-●-lift : dgapSC StarBound.star-●-b1 ≡ just 2
dgap-●-lift = refl

-- a single-VALUED but multi-tree right factor settles the node at 0:
--   `b + b` has one length (1) and two distinct trees, and the
--   reversed pair (RightU b, LeftU b) is a DNP pair (`no-ᵍ-+RL`);
--   padded by the same star forest its long-gap is 1 ∸ 1 = 0, the
--   least a long-gap can be, so the node DGP is published WITHOUT any
--   min-gap scan (`dgp-●ˡ-flat0`).
dgap-●-flat0 : dgapSC ( b2b★ ● ( ( $ 'b' ` 227 ) + ( $ 'b' ` 228 ) ` 226 )
                        ` 225 ) ≡ just 0
dgap-●-flat0 = refl

-- the `●` rule of item 1(b): the left factor HAS related pairs (a star
--   over a derivable body), its minimum is 0, and the seq₁-padding
--   carries it to the node — with a starful, NOT star-free node, so
--   the finite enumeration could not have answered this.
mgap-●-zero : mgapSC ( StarBound.star-★-mb2 ● b3 ` 198 ) ≡ just 0
mgap-●-zero = refl

-- the same shape with a NON-zero left minimum: (b●b)★ + b3 has
--   minimum 1 (the §7 sum check at loc 176), so the LEFT rule does
--   not fire — but the RIGHT factor is a star over a DERIVABLE body,
--   whose own minimum IS 0 (the swapped forests of `lift-swap`), so
--   `mgp-●-0ʳ` settles the node at 0. This is a starful node, so the
--   finite enumeration could not have answered it either.
mgap-●-nz : mgapSC ( ( b2b★ + b3 ` 176 ) ● StarBound.star-★-mb2 ` 199 )
  ≡ just 0
mgap-●-nz = refl

-- a star-free related left with a zero minimum ((b●b) + (b●b): the
--   cross pair of two equal-length trees): the rule fires BEFORE the
--   enumeration and agrees with it.
mgap-●-zero-sf : mgapSC ( ( b2b + b2b ` 201 ) ● b3 ` 202 ) ≡ just 0
mgap-●-zero-sf = refl

-- BOTH factors are stars with NON-zero minima (each 2), and the node
--   is starful: neither zero rule fires and the finite enumeration
--   cannot apply. The EXACT-DISTANCE rule settles it: the left
--   factor's minimum pair (lengths 2, 0) is balanced by a right tree
--   of length 2 (found by `at-dec`) — the pair of totals `2 + 0 =
--   0 + 2` is ordered by seq₁ and has gap 0.
mgap-●-dist : mgapSC ( b2b★ ● b2b★ ` 208 ) ≡ just 0
mgap-●-dist = refl

-- the §6.1 shape: the left factor has NO ordered pair at all — its
--   only related pair (ε-tree , b2b-tree) is a DEFICIT pair (lengths
--   0 < 2), so its status is the EMPTY verdict and no minimum of it
--   is ever published — and the right factor is a star with NON-zero
--   minimum 2. The rule still fires on the `rp?` WITNESS: the deficit
--   pair is balanced by the star's own minimum pair (lengths 2, 0):
--   totals `0 + 2 = 2 + 0`, gap 0. The node is starful, so neither
--   zero rule nor the finite enumeration could have answered it.
mgap-●-def : mgapSC ( ( ε + b2b ` 216 ) ● b2b★ ` 217 ) ≡ just 0
mgap-●-def = refl

-- the shape of item 1(a) EXACTLY: both sides have KNOWN statuses,
--   both are unbounded, NEITHER has an ε-tree (lengths ≥ 2) and no
--   zero minimum on either side (both minima are 2). No zero rule
--   fires; the cross window is decided by the description engine
--   (`+-ub`), and the minimum is 0 — the two sides have the SAME
--   length set {2, 4, 6, …}.
mgap-+-nz : mgapSC ( ( b2b ● b2b★ ` 203 ) + ( b2b ● b2b★ ` 203 ) ` 204 )
  ≡ just 0
mgap-+-nz = refl

-- the same pair of factors with a right side whose minimum IS 0 (the
--   star over the derivable body mb2): the lift mgp-+ʳ0 settles the
--   node, and this is a shape the window fold could NOT reach (both
--   sides unbounded).
mgap-+-0r : mgapSC ( ( b2b ● b2b★ ` 205 ) + StarBound.star-★-mb2 ` 206 )
  ≡ just 0
mgap-+-0r = refl
```

```agda
-- ===== §6.4 checks: min-gap fuel at the residual =====

-- data: A1 = d³ + d² has exactly one ordered pair, its cross pair
--   (gap 1); B1 = e + e² has lengths {1, 2}, so the ●-dist balance
--   fires at lM = A1 ● B1 and the published minimum of the NODE is
--   the gap-0 pair (d³-tree ● e-tree , d²-tree ● e²-tree), both of
--   length 4.
d3 : RE
d3 = ( $ 'd' ` 401 ) ● ( ( $ 'd' ` 402 ) ● ( $ 'd' ` 403 ) ` 404 ) ` 405

d2 : RE
d2 = ( $ 'd' ` 406 ) ● ( $ 'd' ` 407 ) ` 408

A1 : RE
A1 = d3 + d2 ` 409

B1 : RE
B1 = ( $ 'e' ` 410 ) + ( ( $ 'e' ` 411 ) ● ( $ 'e' ` 412 ) ` 413 ) ` 414

lM : RE
lM = A1 ● B1 ` 415

-- right factor of range 1 (lengths 1 and 0):
rM : RE
rM = ( $ 'c' ` 416 ) + ε ` 417

-- right factor of a single length 2:
rM2 : RE
rM2 = ( $ 'c' ` 420 ) ● ( $ 'c' ` 421 ) ` 422

mgap-lM : mgapSC lM ≡ just 0
mgap-lM = refl

-- the fuel pair the structural search reaches FIRST (the A1 pair,
--   gap 1) FAILS the bounds test at rM (range 1): the unfueled leg
--   answers nothing.
resid-lM-old : is-just (sp-●-right {lM} {rM} {418} (nrp? lM)) ≡ false
resid-lM-old = refl

-- the MINIMUM pair (gap 0) passes the same test: the fueled leg
--   builds the ShortPair witness at node 418.
resid-lM-new : is-just (sp-●-right-min {lM} {rM} {418}) ≡ true
resid-lM-new = refl

-- and at a single-length right even the minimum pair finds no
--   partner: the nothing here is the decided verdict for the shape,
--   not a stop.
resid-lM-no : is-just (sp-●-right-min {lM} {rM2} {419}) ≡ false
resid-lM-no = refl
```

```agda
-- ===== §6.5 checks: the headline assembler =====
-- Locations 480–508 and 510–522 are fresh labels. The block exercises
-- every decision shape: both certificate (yes) sides, both witness (no)
-- sides, the exact residual tests in BOTH directions (including the
-- FIT record, which closes the case the min-gap record could not
-- answer), the fuel and fuel-free star legs.

-- helpers: the POLARITY of a decided verdict, so a check pins the
--   ANSWER and not only its existence — a don't-know reads `false`
--   for both.
-- Used by: the checks below.
dec-yes? : {A : Set} → Maybe ( Dec A ) → Bool
dec-yes? (just (yes _)) = true
dec-yes? _              = false

dec-no? : {A : Set} → Maybe ( Dec A ) → Bool
dec-no? (just (no _)) = true
dec-no? _             = false

-- (1) derivation-free indices are DECIDED and certified (only one
--   tree at ε and at a letter — no pair exists at all):
dec-Iso-ε : is-just (dec-Iso? ε) ≡ true
dec-Iso-ε = refl
dec-Iso-$ : is-just (dec-Iso? ( $ 'q' ` 480 )) ≡ true
dec-Iso-$ = refl

-- (2) `b + b` over two single letters: the LR cross pair is in BOTH
--   orders (the identical inner rule `choice-lr`), the RL pair in
--   neither (`no-ᵍ-+RL`) — a genuine YES certificate THROUGH the
--   glue: the `ᵖ→ᵍ` half runs `der-≟` at the cross pair:
dec-Iso-++ : is-just (dec-Iso? ( ( $ 'b' ` 481 ) + ( $ 'b' ` 482 ) ` 483 ))
           ≡ true
dec-Iso-++ = refl

-- (3) the star over a PAIR-FREE body: star-cons-nil pairs are not
--   short (the winner is longer), the star-head/star-tail pairs are
--   blocked by the body — no counterexample pair at the star either,
--   certified (a shape `Descend.find-witness?` only searched):
dec-Iso-b2b★ : is-just (dec-Iso? b2b★) ≡ true
dec-Iso-b2b★ = refl

-- (4) witnesses BUILT by the recursion: short at B1 (the `choice-lr`
--   cross pair with |e| < |e●e|) and long at B1 (the reversed pair,
--   no derivation, |e| < |e●e|):
dec-SP-B1 : is-just (dec-Short? B1) ≡ true
dec-SP-B1 = refl
dec-LP-B1 : is-just (dec-Long? B1) ≡ true
dec-LP-B1 = refl

-- (5) the EXACT residual test at ● (the min-gap record of the left):
--   A1 publishes its status, and its minimum pair (gap 1) does NOT
--   balance against the range-1 right — the no-side of the exact
--   decision settles the node:
KnownM-A1 : is-just (KnownM? A1) ≡ true
KnownM-A1 = refl
dec-SP-490 : is-just (dec-Short? ( A1 ● rM ` 490 )) ≡ true
dec-SP-490 = refl

-- (6) the EXACT dual test at ● (the min-diff record of the left):
--   A1 publishes its DGP status (`inj₁`) and its minimal long-gap is
--   never BELOW the span of either right side, so both residuals are
--   REFUTED — the no-side of `residLP-●?`, which assumes nothing
--   about the record's lengths (MinGap `residLP-no`):
KnownD-A1 : is-just (KnownD? A1) ≡ true
KnownD-A1 = refl
residLP-492 : dec-no? (lp-●-resid? {A1} {rM2}) ≡ true
residLP-492 = refl
residLP-490 : dec-no? (lp-●-resid? {A1} {rM}) ≡ true
residLP-490 = refl

-- and the NODES follow: the long side that used to stall is settled,
--   so `dec-Iso?` certifies both (the short side was already decided
--   by the exact test above, and `dec-Long?` answers `no` at 490):
dec-Iso-492 : dec-yes? (dec-Iso? ( A1 ● rM2 ` 492 )) ≡ true
dec-Iso-492 = refl
dec-SP-492 : is-just (dec-Short? ( A1 ● rM2 ` 492 )) ≡ true
dec-SP-492 = refl
dec-Iso-491 : is-just (dec-Iso? ( A1 ● rM ` 491 )) ≡ true
dec-Iso-491 = refl
dec-LP-490 : dec-no? (dec-Long? ( A1 ● rM ` 490 )) ≡ true
dec-LP-490 = refl

-- the min-gap record ALONE, i.e. `lp-●-go` with its second leg
--   removed — the ablation that shows WHERE the fit record is needed.
-- Used by: residLP-abl-stL, residLP-abl-lF.
lp-●-rec-only : ∀ { l s : RE } → Maybe ( Dec ( TopLong● l s ) )
lp-●-rec-only {l} {s} with KnownD? l
... | just (inj₁ dgp) = residLP-●? {l} {s} dgp (bounds s)
... | just (inj₂ ¬dnp) = just (no (λ tl → ¬dnp (tl→dnp tl)))
... | nothing = nothing

-- (6b) the former stall of the dual test, CLOSED by the FIT record.
--   stL's min-diff record pairs a TWO-letter tree against a ONE-letter
--   tree, so it is the LONGER pair (|v| < |u|, no residual shape) and
--   its long-gap is 0 — both read off the `no` verdict at the span
--   itself (rM2: span 0), which needs no shape at all (`residLP-no`
--   reads only minimality and the span bound). BELOW the span (rM:
--   span 1) that record built no witness and said nothing: the ablation
--   check below REPRODUCES that don't-know, and it is what used to
--   stall the node. The FIT search over the COMPLETE pair list of stL
--   says exactly what the record could not: stL has NO pair carrying
--   the residual's shape |u₁| ≤ |v₁|. Its trees are the ONE-letter
--   tree of the first branch and the TWO-letter tree of the second, and
--   at a `+` the FIRST branch wins the greedy order whatever the
--   lengths, so `¬ (u >ᵍ v)` holds for this pair ONLY in the direction
--   that puts the longer tree first; `residLP-fit?` therefore REFUTES
--   the residual and the node that used to stall is decided:
stL : RE
stL = ( $ 'a' ` 500 ) + ( ( $ 'a' ` 501 ) ● ( $ 'a' ` 502 ) ` 503 ) ` 504

KnownD-stL : is-just (KnownD? stL) ≡ true
KnownD-stL = refl
residLP-abl-stL : is-just (lp-●-rec-only {stL} {rM}) ≡ false
residLP-abl-stL = refl
residLP-st-span : dec-no? (lp-●-resid? {stL} {rM}) ≡ true
residLP-st-span = refl
residLP-st-zero : dec-no? (lp-●-resid? {stL} {rM2}) ≡ true
residLP-st-zero = refl
dec-Iso-st : is-just (dec-Iso? ( stL ● rM2 ` 505 )) ≡ true
dec-Iso-st = refl
dec-Iso-st2 : is-just (dec-Iso? ( stL ● rM ` 522 )) ≡ true
dec-Iso-st2 = refl


-- (6c) the YES side of the original test, and the witness it builds:
--   A1's record has long-gap 1 (the `no` verdicts above cap it, the
--   `yes` below exceeds it), so a right of span 2 REALISES the
--   residual — and the node carries a real LongPair through
--   `TopLong-●→`. At an unbounded right the pump does the same, and
--   that witness refutes `Iso` (the `no` verdict of the headline):
rM3 : RE
rM3 = ( ( $ 'c' ` 484 ) ● ( $ 'c' ` 485 ) ` 486 ) + ε ` 487

residLP-A1-span2 : dec-yes? (lp-●-resid? {A1} {rM3}) ≡ true
residLP-A1-span2 = refl

residLP-A1-ub : dec-yes? (lp-●-resid? {A1} {b2b★}) ≡ true
residLP-A1-ub = refl

dec-LP-506 : dec-yes? (dec-Long? ( A1 ● rM3 ` 506 )) ≡ true
dec-LP-506 = refl

dec-LP-507 : dec-yes? (dec-Long? ( A1 ● b2b★ ` 507 )) ≡ true
dec-LP-507 = refl

dec-Iso-508 : dec-no? (dec-Iso? ( A1 ● b2b★ ` 508 )) ≡ true
dec-Iso-508 = refl

-- (6d) the YES side the fit record reaches and the min-gap record
--   cannot. lF's trees are lengths 2 (first branch), 1 and 3 (the two
--   branches of the right side); at a `+` the EARLIER branch wins the
--   greedy order whatever the lengths, so the only pair of MINIMAL
--   long-gap is the THREE-letter tree against the ONE-letter tree of
--   the right-hand `+` — long-gap 0 and NO residual shape — and the
--   ablation check below confirms the min-gap record answers `nothing`
--   here. lF DOES however carry pairs of the residual's shape (the
--   ONE-letter tree against the TWO-letter one, and the TWO- against
--   the THREE-letter one), and their long-gap 1 is the FIT minimum:
--   below a right of span 2 (rM3) the residual is REALISED, at span 1
--   (rM) and at span 0 (rM2) it is REFUTED — the fit minimum is
--   exactly the number the span test needs, where the record's 0 could
--   only ever say "below" without a witness. The witness then decides
--   the node: a real LongPair, and `Iso` refuted.
lF : RE
lF = ( ( $ 'c' ` 510 ) ● ( $ 'c' ` 511 ) ` 512 )
   + ( ( $ 'b' ` 513 ) + ( ( $ 'd' ` 514 ) ● ( ( $ 'd' ` 515 ) ● ( $ 'd' ` 516 ) ` 517 ) ` 518 ) ` 519 ) ` 520

residLP-abl-lF : is-just (lp-●-rec-only {lF} {rM3}) ≡ false
residLP-abl-lF = refl
residLP-lF-span2 : dec-yes? (lp-●-resid? {lF} {rM3}) ≡ true
residLP-lF-span2 = refl
residLP-lF-span1 : dec-no? (lp-●-resid? {lF} {rM}) ≡ true
residLP-lF-span1 = refl
residLP-lF-span0 : dec-no? (lp-●-resid? {lF} {rM2}) ≡ true
residLP-lF-span0 = refl

dec-LP-521 : dec-yes? (dec-Long? ( lF ● rM3 ` 521 )) ≡ true
dec-LP-521 = refl
dec-Iso-521 : dec-no? (dec-Iso? ( lF ● rM3 ` 521 )) ≡ true
dec-Iso-521 = refl

-- (7) the star legs: the `+` shape of `KnownM-sum₄` — the one whose
--   STATUS used to be the don't-know before the star-free
--   fall-through — is DECIDED for ShortPair, and the star LIFTS the
--   body's decision without ever asking the body's status record:
nε-bl2 : ε∉ ( ( $ 'b' ` 178 ) + b2b ` 179 )
nε-bl2 = RE.ε∉_+_ RE.ε∉$ (RE.ε∉fst RE.ε∉$)
dec-SP-bl2★ : is-just (dec-Short? ( ( ( $ 'b' ` 178 ) + b2b ` 179 )
                                   * nε-bl2 ` 494 )) ≡ true
dec-SP-bl2★ = refl

-- (8) the FUEL witness path at a star: the body has NO short pair
--   but an `NRP` pair (gap 1) — `sp-★-nrp` converts the fuel into a
--   star witness:
dec-SP-mb2★ : is-just (dec-Short? StarBound.star-★-mb2) ≡ true
dec-SP-mb2★ = refl

-- (9) an Iso certificate through ●: two pair-free factors, both
--   residuals REFUTED through the projections `ts→nrp`/`tl→dnp` of
--   the computed `inj₂` statuses of the left:
dec-Iso-● : is-just (dec-Iso? ( b2b ● ( ( $ 'c' ` 496 ) ● ( $ 'c' ` 497 )
                                        ` 499 ) ` 498 )) ≡ true
dec-Iso-● = refl

-- (10) THE ORACLE FALL-THROUGH AT THE NODE. `b + c` is two letters:
--   neither child has a LongPair, the cross witness needs |v| < |u| and
--   equal lengths do not give it, so `dec-Long? (b + c)` is an EXACT no —
--   and its DGP record (the RL pair, long-gap 0, equal lengths so it
--   carries the residual's shape) used to be the don't-know that
--   `lp-●-resid?` cannot work without. Below the span 2 of rM3 the
--   residual is REALISED, and that is the only route to the node: the
--   witness decides it and `Iso` is refuted. Locations 636-640 are fresh labels.
dec-LP-+-resid : dec-yes? (dec-Long? ( ( ( $ 'b' ` 637 )
                              + ( $ 'c' ` 638 ) ` 639 )
                           ● rM3 ` 640 )) ≡ true
dec-LP-+-resid = refl
dec-Iso-+-resid : dec-no? (dec-Iso? ( ( ( $ 'b' ` 637 )
                             + ( $ 'c' ` 638 ) ` 639 )
                          ● rM3 ` 640 )) ≡ true
dec-Iso-+-resid = refl

-- (11) A GAP-0 MINIMUM OF THE RIGHT FACTOR OF A `●` (`zeroDMin?` +
--   `dgp-●-0ʳ`, run by `●-goD-0ʳ`): a right factor whose DGP sits at
--   LONG-GAP 0 gives the NODE a DGP at 0, and NOTHING is asked of the
--   left factor. The right `g0-0` = `b + (b ● b)` carries that record
--   for the same reason as `dgap-chain-+` above — its reversed cross
--   pair is never ordered (`no-ᵍ-+RL`) and its long-gap is `1 ∸ 2 = 0`
--   — and it has TWO lengths, so the single-valued-right rule declines
--   as well; both lefts below contain a star, so the exact enumeration
--   has no tree list to work with. Locations 700-724 are fresh labels.
g0-0 : RE
g0-0 = ( $ 'b' ` 700 ) + ( ( $ 'b' ` 701 ) ● ( $ 'b' ` 702 ) ` 703 ) ` 704

nε-g0 : ε∉ g0-0
nε-g0 = RE.ε∉_+_ RE.ε∉$ (RE.ε∉fst RE.ε∉$)

nε-c2 : ε∉ ( ( $ 'c' ` 710 ) ● ( $ 'c' ` 711 ) ` 712 )
nε-c2 = RE.ε∉fst RE.ε∉$

-- the right factor's own record, at 0 — the input the leg reads:
dgap-g0 : dgapSC g0-0 ≡ just 0
dgap-g0 = refl

-- the two shapes: a star over a PAIR-FREE body, and a star over a body
--   that HAS a related pair (the related-left branch of KnownD?).
star-c2 : RE
star-c2 = ( ( $ 'c' ` 710 ) ● ( $ 'c' ` 711 ) ` 712 ) * nε-c2 ` 713

star-g0 : RE
star-g0 = g0-0 * nε-g0 ` 719

KnownD-★-c2 : is-just (KnownD? ( star-c2 ● g0-0 ` 720 )) ≡ true
KnownD-★-c2 = refl
dgap-★-c2 : dgapSC ( star-c2 ● g0-0 ` 720 ) ≡ just 0
dgap-★-c2 = refl

KnownD-★-sum : is-just (KnownD? ( star-g0 ● g0-0 ` 722 )) ≡ true
KnownD-★-sum = refl
dgap-★-sum : dgapSC ( star-g0 ● g0-0 ` 722 ) ≡ just 0
dgap-★-sum = refl

-- the same two nodes AT THE HEADLINE, composed with the span-2 right:
--   the residual is REALISED below its span, the witness decides the
--   node and `Iso` is refuted. First star-containing LEFTS decided
--   this way.
dec-LP-★-c2 : dec-yes? (dec-Long? ( ( star-c2 ● g0-0 ` 720 )
                                  ● rM3 ` 721 )) ≡ true
dec-LP-★-c2 = refl
dec-Iso-★-c2 : dec-no? (dec-Iso? ( ( star-c2 ● g0-0 ` 720 )
                                 ● rM3 ` 721 )) ≡ true
dec-Iso-★-c2 = refl
dec-LP-★-sum : dec-yes? (dec-Long? ( ( star-g0 ● g0-0 ` 722 )
                                   ● rM3 ` 723 )) ≡ true
dec-LP-★-sum = refl
dec-Iso-★-sum : dec-no? (dec-Iso? ( ( star-g0 ● g0-0 ` 722 )
                                  ● rM3 ` 723 )) ≡ true
dec-Iso-★-sum = refl

-- (12) THE FIT RULE (`●-goD-fit` + MinGap `dnp-●ˡ-pad²`/`dgap-●-pad²`):
--   a ● whose LEFT factor carries a DNP pair is decided at 0 once the
--   right factor's TREE RANGE absorbs that pair's long-gap. The node
--   that the previous ablation recorded as a don't-know is now decided:
--   `star-c2` = `(c●c)★` publishes the pair of two forests whose
--   long-gap is ONE BODY = 2 (the ordered direction at a star is the
--   extension, so a non-ordered pair differs by at least one body), and
--   `rM3` = `(c●c) + ε` is BOUNDED with MIN tree ε and MAX tree `c●c`
--   — a range of exactly 2. Padding the pair's shorter tree by `c●c`
--   and its longer tree by ε is a node DNP pair of long-gap
--   `2 + 0 ∸ 2 = 0`. Neither of the other routes reaches this node: the
--   right's minimum is POSITIVE (`dgapSC rM3 ≡ just 2`) and
--   `flatVal? rM3` declines (two lengths).
KnownD-★-fit : is-just (KnownD? ( star-c2 ● rM3 ` 724 )) ≡ true
KnownD-★-fit = refl
dgap-★-fit : dgapSC ( star-c2 ● rM3 ` 724 ) ≡ just 0
dgap-★-fit = refl

-- THE UNBOUNDED BRANCH ASKS NO QUESTION: `pR` = `(d ● d)★` carries a
--   POSITIVE minimum (its DNP pairs are forest pairs of a single-tree
--   body, shortest difference one body = 2) and is UNBOUNDED, so
--   `bigTree` absorbs any difference — the same pair of factors that
--   answered the don't-know before this rule, in BOTH positions.
zL : RE
zL = ( $ 'b' ` 730 ) + ( $ 'c' ` 731 ) ` 732

nε-dd : ε∉ ( ( $ 'd' ` 733 ) ● ( $ 'd' ` 734 ) ` 735 )
nε-dd = RE.ε∉fst RE.ε∉$

pR : RE
pR = ( ( $ 'd' ` 733 ) ● ( $ 'd' ` 734 ) ` 735 ) * nε-dd ` 736

dgap-pR : dgapSC pR ≡ just 2
dgap-pR = refl
dgap-zL : dgapSC zL ≡ just 0
dgap-zL = refl

KnownD-0ˡ : is-just (KnownD? ( zL ● pR ` 737 )) ≡ true
KnownD-0ˡ = refl
dgap-0ˡ : dgapSC ( zL ● pR ` 737 ) ≡ just 0
dgap-0ˡ = refl

KnownD-fit-ub : is-just (KnownD? ( pR ● pR ` 738 )) ≡ true
KnownD-fit-ub = refl
dgap-fit-ub : dgapSC ( pR ● pR ` 738 ) ≡ just 0
dgap-fit-ub = refl

-- THE RANGE TEST FAILS HERE, BUT THE NODE IS NO LONGER A DON'T-KNOW:
--   the PAIR rule (§7 (14), `●-goD-pairR`) settles it. `star-c4` =
--   `((c●c)●(c●c))★` has ONE tree per body length (all letters equal),
--   so its published pair sits at long-gap 4 — above the range 2 of
--   `rM3`, and `4 + 0 > 2` is the failing FIT test. The MIN test still
--   fires (`2 ≤ 4 ∸ 2`), below. Locations 740-748 are fresh labels.
nε-c4 : ε∉ ( ( ( $ 'c' ` 740 ) ● ( $ 'c' ` 741 ) ` 742 )
           ● ( ( $ 'c' ` 743 ) ● ( $ 'c' ` 744 ) ` 745 ) ` 746 )
nε-c4 = RE.ε∉fst (RE.ε∉fst RE.ε∉$)

star-c4 : RE
star-c4 = ( ( ( $ 'c' ` 740 ) ● ( $ 'c' ` 741 ) ` 742 )
          ● ( ( $ 'c' ` 743 ) ● ( $ 'c' ` 744 ) ` 745 ) ` 746 )
          * nε-c4 ` 747

dgap-★-c4 : dgapSC star-c4 ≡ just 4
dgap-★-c4 = refl

-- (13) THE MIN OF THE TWO FAMILIES (`●-goD-min` + MinGap `lb-DNP-●`):
--   the same node is settled at a NON-ZERO value. The left family
--   cannot beat the right one: the right pair lifts past ANY left tree
--   with its long-gap UNCHANGED (`R = 2`), while a left pair padded by
--   two trees of `rM3` loses at most the MAX length 2, so its best is
--   `4 ∸ 2 = 2 ≥ R`. The test `R ≤ L ∸ M` is exactly what makes the
--   bound airtight, and the node's value is the right's own.
KnownD-min-c4 : is-just (KnownD? ( star-c4 ● rM3 ` 748 )) ≡ true
KnownD-min-c4 = refl
dgap-min-c4 : dgapSC ( star-c4 ● rM3 ` 748 ) ≡ just 2
dgap-min-c4 = refl

-- THE `smaller` TEST OF THE MIN RULE NO LONGER OPENS A DON'T-KNOW:
--   widening the right factor's RANGE makes the left family the smaller
--   one, and the PAIR rule (§7 (14)) publishes its value. `rM4` =
--   `((c●c)●c) + ε` has MAX length 3 and MIN length 0 (the ε), so its
--   own minimum is the always-present `RL` cross pair at long-gap
--   `3 ∸ 0 = 3`: the MIN test `3 ≤ 4 ∸ 3` fails, the FIT test
--   `4 + 0 > 3` fails, `flatVal? rM4` declines and the node is not
--   star-free. The PAIR rule reads the right factor's WHOLE RANGE
--   `M ∸ m` in place of `M` — here the two coincide, `3 ∸ 0 = 3`, so
--   its comparison fails too and what it publishes is the LEFT pair's
--   REACHED value: the record's pair padded at the right's MAX tree (3
--   letters) and its MIN tree (ε), long-gap `4 ∸ 3 = 1`. With `rM3`
--   (max 2, min 0) the MIN test held and the SAME left factor answered
--   2 above. Locations 750-756 are fresh.
rM4 : RE
rM4 = ( ( ( $ 'c' ` 750 ) ● ( $ 'c' ` 751 ) ` 752 )
      ● ( $ 'c' ` 753 ) ` 754 )
      + ε ` 755

KnownD-pair-a1 : is-just (KnownD? ( star-c4 ● rM4 ` 756 )) ≡ true
KnownD-pair-a1 = refl
dgap-pair-a1 : dgapSC ( star-c4 ● rM4 ` 756 ) ≡ just 1
dgap-pair-a1 = refl

-- THE OTHER SIDE OF THE MIN TEST (`L ∸ M < R`): the TIGHTEST member of
--   that window over the SAME right the positive case above uses.
--   `star-c3` = `(c●(c●c))★` is a chain body: ONE tree per length, so
--   it has NO DNP pair of its own and its star value is the
--   `lift-dmin` value, the body's min length 3 (MinGap `dgpZ-★`);
--   against `rM3` its pair cannot be absorbed (`3 > 2`) and its best
--   is `3 ∸ 2 = 1 < 2` — the MIN rule declines, and the PAIR rule
--   settles the node at that REACHED value 1. (The bare inequality
--   `M < L` is NOT the window: the 4-letter chain star over the same
--   right has `4 ∸ 2 = 2 ≥ 2` and the MIN rule decides it at 2 above.)
--   Locations 757-763 are fresh labels.
nε-c3 : ε∉ ( ( $ 'c' ` 757 ) ● ( ( $ 'c' ` 758 ) ● ( $ 'c' ` 759 ) ` 760 ) ` 761 )
nε-c3 = RE.ε∉fst RE.ε∉$

star-c3 : RE
star-c3 = ( ( $ 'c' ` 757 ) ● ( ( $ 'c' ` 758 ) ● ( $ 'c' ` 759 ) ` 760 ) ` 761 )
          * nε-c3 ` 762

dgap-★-c3 : dgapSC star-c3 ≡ just 3
dgap-★-c3 = refl

KnownD-pair-a2 : is-just (KnownD? ( star-c3 ● rM3 ` 763 )) ≡ true
KnownD-pair-a2 = refl
dgap-pair-a2 : dgapSC ( star-c3 ● rM3 ` 763 ) ≡ just 1
dgap-pair-a2 = refl

-- (14) THE PAIR TEST (`●-goD-pairR` + MinGap `lb-DNP-●-pairR`): which
--   side's witness is published is decided on the right factor's WHOLE
--   LENGTH RANGE `M ∸ m`, NOT on its MAX length — a left pair cannot be
--   cancelled by more than the RANGE, because BOTH right trees carry
--   length and the shorter one sits at the factor's MIN length.
--   `sPair` = `(c⁴) + (c²)` has TWO trees, a 4-letter one in the LEFT
--   summand and a 2-letter one in the RIGHT: the always-present `RL`
--   cross pair is its only DNP pair, so its own minimum is `4 ∸ 2 = 2`,
--   its max length is 4 and its MIN length is 2. Over `star-c4`
--   (published at 4) the FIT test `4 + 2 > 4` and the MIN test
--   `2 > 4 ∸ 4 = 0` both decline, while the PAIR test
--   `2 ≤ 4 ∸ (4 ∸ 2) = 2` HOLDS: the RIGHT minimum is the node's,
--   witnessed by the right pair lifted past ANY left tree. This is the
--   shape the MIN rule cannot reach — it asks `R ≤ L ∸ M` and the right
--   factor's own MIN length is what the left pair's padding cannot
--   cancel. Locations 766-777 are fresh labels.
sPair : RE
sPair = ( ( ( $ 'c' ` 766 ) ● ( $ 'c' ` 767 ) ` 768 )
        ● ( ( $ 'c' ` 769 ) ● ( $ 'c' ` 770 ) ` 771 ) ` 772 )
        + ( ( $ 'c' ` 773 ) ● ( $ 'c' ` 774 ) ` 775 ) ` 776

dgap-sPair : dgapSC sPair ≡ just 2
dgap-sPair = refl

KnownD-pair-r : is-just (KnownD? ( star-c4 ● sPair ` 777 )) ≡ true
KnownD-pair-r = refl
dgap-pair-r : dgapSC ( star-c4 ● sPair ` 777 ) ≡ just 2
dgap-pair-r = refl

-- THE SAME TEST ON THE OTHER SIDE: `sPairBig` = `(c⁵) + (c²)` differs
--   from `sPair` by ONE letter in the left summand — its minimum sits
--   at `5 ∸ 2 = 3` and its range is `5 ∸ 2 = 3` — so the PAIR test
--   `3 > 4 ∸ (5 ∸ 2) = 1` DECLINES and the LEFT side wins: the node
--   publishes the left pair padded at the two EXTREME trees of the
--   right, `4 ∸ 3 = 1`, not the right's `3`. The two nodes above differ
--   in that comparison alone and their published numbers differ with it
--   — the test is exactly the rule's scope. Locations 778-791 are fresh
--   labels.
sPairBig : RE
sPairBig = ( ( ( ( $ 'c' ` 778 ) ● ( $ 'c' ` 779 ) ` 780 )
             ● ( ( $ 'c' ` 781 ) ● ( $ 'c' ` 782 ) ` 783 ) ` 784 )
             ● ( $ 'c' ` 785 ) ` 786 )
           + ( ( $ 'c' ` 787 ) ● ( $ 'c' ` 788 ) ` 789 ) ` 790

dgap-sPairBig : dgapSC sPairBig ≡ just 3
dgap-sPairBig = refl

KnownD-pair-l : is-just (KnownD? ( star-c4 ● sPairBig ` 791 )) ≡ true
KnownD-pair-l = refl
dgap-pair-l : dgapSC ( star-c4 ● sPairBig ` 791 ) ≡ just 1
dgap-pair-l = refl

-- THE WINDOW OF THE `●` D FAMILY IS CLOSED once both child records
--   CARRY A PAIR: at a BOUNDED right either the FIT test holds or the
--   PAIR rule fires UNCONDITIONALLY, and an UNBOUNDED right is the FIT
--   rule's case (its `bigTree` absorbs any difference). What stayed
--   out of reach there — a MISSING record — is now REFUTED to occur:
--   `KnownD-known` (§6 TOTALITY) gives every factor a record; an
--   `inj₂` right is a single-VALUED right (`not-flat→dnp`) and the
--   single-valued dispatch covers it, and the tail closes the rest
--   (§7 (16)).

-- (15) THE NEW RECORDS CARRY THE HEADLINE. `dec-Long?` at a `●` reads
--   the LEFT factor's DGP record (its residual leg `lp-●-resid?` runs on
--   `KnownD? l`, §6.5), so a node the MIN/PAIR rules decide becomes a
--   usable LEFT factor one level up. The three nodes below have left
--   factors that were don't-knows two increments ago; each now reaches a
--   `Dec (LongPair …)`, a `Dec (ShortPair …)` and a `Dec (Iso …)`.
--   `pair-1` = `(((c●c)●(c●c))★ ● sPair) ● rM3`: BOTH witness questions
--   come back NO, so the node carries an `Iso` **YES CERTIFICATE** — the
--   first one built over a star-containing left through a DGP record
--   (the two tests run on the left factor's published numbers, D = 2 by
--   the PAIR rule and M = 2, read below). `pair-2`/`pair-3` carry left
--   factors the PAIR rule settled at 1 and witnesses on BOTH sides: there
--   `Iso` is REFUTED. Locations 900-917 are fresh labels.
pair-1 = ( star-c4 ● sPair ` 900 ) ● rM3 ` 901
pair-2 = ( star-c4 ● rM4 ` 902 ) ● rM3 ` 903
pair-3 = ( star-c3 ● rM3 ` 904 ) ● rM3 ` 905

mgap-pair-1 : mgapSC ( star-c4 ● sPair ` 900 ) ≡ just 2
mgap-pair-1 = refl
dgap-pair-1 : dgapSC ( star-c4 ● sPair ` 900 ) ≡ just 2
dgap-pair-1 = refl

dec-SP-pair-1 : dec-no? (dec-Short? pair-1) ≡ true
dec-SP-pair-1 = refl
dec-LP-pair-1 : dec-no? (dec-Long? pair-1) ≡ true
dec-LP-pair-1 = refl
dec-Iso-pair-1 : dec-yes? (dec-Iso? pair-1) ≡ true
dec-Iso-pair-1 = refl

dec-SP-pair-2 : dec-yes? (dec-Short? pair-2) ≡ true
dec-SP-pair-2 = refl
dec-LP-pair-2 : dec-yes? (dec-Long? pair-2) ≡ true
dec-LP-pair-2 = refl
dec-Iso-pair-2 : dec-no? (dec-Iso? pair-2) ≡ true
dec-Iso-pair-2 = refl

dec-SP-pair-3 : dec-yes? (dec-Short? pair-3) ≡ true
dec-SP-pair-3 = refl
dec-LP-pair-3 : dec-yes? (dec-Long? pair-3) ≡ true
dec-LP-pair-3 = refl
dec-Iso-pair-3 : dec-no? (dec-Iso? pair-3) ≡ true
dec-Iso-pair-3 = refl

-- THE SAME AUDIT ON DEEPER SHAPES — the new records mixed with stars,
--   sums and UNBOUNDED factors, to a nesting depth of three. Every one
--   of the five ANSWERS with a record, none is a don't-know; and the
--   D value of the `pair-1` node itself is `0` (its left pair at 2 is
--   absorbed by `rM3`'s range 2 — the FIT rule, not a new one). This is
--   the machine side of the §6.5 claim that no NUMERIC stall is left in
--   this family; the general statement is now the §6 theorem
--   `KnownD-known` (instances at §7 (16)).
deep-1 = star-c4 ● ( sPair ● sPairBig ` 906 ) ` 907
deep-2 = ( sPair ● star-c4 ` 908 ) ● sPairBig ` 909
deep-3 = ( ( star-c4 ● sPair ` 910 ) ● ( star-c3 ● rM3 ` 911 ) ` 917 )
         ● rM3 ` 912
deep-4 = ( rM4 ● rM4 ` 913 ) ● star-c4 ` 914
deep-5 = star-c4 ● ( rM3 + sPair ` 915 ) ` 916

KnownD-deep-1 : is-just (KnownD? deep-1) ≡ true
KnownD-deep-1 = refl
KnownD-deep-2 : is-just (KnownD? deep-2) ≡ true
KnownD-deep-2 = refl
KnownD-deep-3 : is-just (KnownD? deep-3) ≡ true
KnownD-deep-3 = refl
KnownD-deep-4 : is-just (KnownD? deep-4) ≡ true
KnownD-deep-4 = refl
KnownD-deep-5 : is-just (KnownD? deep-5) ≡ true
KnownD-deep-5 = refl
dgap-pair-1n : dgapSC pair-1 ≡ just 0
dgap-pair-1n = refl

-- (16) THE AUDIT IS NOW A THEOREM. `KnownD-known` (§6 TOTALITY) proves
--   `KnownD? r ≡ nothing → ⊥` for EVERY regex — no instance below is a
--   new DECISION (all compute), they PIN the theorem at the shapes the
--   audit worried about: a BARE star, the star-containing lefts, the
--   deepest (15) nestings, a node with a STAR-CONTAINING RIGHT, and a
--   node whose record is the EMPTY verdict (`dgp-●-none` publishes
--   `inj₂` at `b2b ● c` — the theorem covers EMPTY records too: what
--   it refutes is a MISSING one). Locations 792-799 are fresh labels.
nd-c4 : KnownD? star-c4 ≡ nothing → ⊥
nd-c4 = KnownD-known star-c4

nd-c3 : KnownD? star-c3 ≡ nothing → ⊥
nd-c3 = KnownD-known star-c3

nd-pair-1 : KnownD? pair-1 ≡ nothing → ⊥
nd-pair-1 = KnownD-known pair-1

nd-deep-3 : KnownD? deep-3 ≡ nothing → ⊥
nd-deep-3 = KnownD-known deep-3

nd-star-● : KnownD? ( sPair ● star-c4 ` 792 ) ≡ nothing → ⊥
nd-star-● = KnownD-known ( sPair ● star-c4 ` 792 )

nd-empty : KnownD? ( b2b ● ( $ 'c' ` 793 ) ` 794 ) ≡ nothing → ⊥
nd-empty = KnownD-known ( b2b ● ( $ 'c' ` 793 ) ` 794 )

nd-nest : KnownD? ( ( star-c3 ● ( rM4 ● rM3 ` 795 ) ` 796 )
                  ● ( star-c4 + sPairBig ` 797 ) ` 798 )
             ≡ nothing → ⊥
nd-nest = KnownD-known ( ( star-c3 ● ( rM4 ● rM3 ` 795 ) ` 796 )
                       ● ( star-c4 + sPairBig ` 797 ) ` 798 )

-- AND THE READBACK MEANING: at the EMPTY node the theorem's record is
--   the EMPTY one — `KnownD-known` does not force a pair, it forces a
--   RECORD, and `dgapSC` of that node is still `nothing` (the honest
--   reading: NO DNP pair exists at `b2b ● c`, §7 `dgap-●-none`).
dgap-●-none2 : dgapSC ( b2b ● ( $ 'c' ` 793 ) ` 794 ) ≡ nothing
dgap-●-none2 = refl

-- (17) TRAILING STAR AT AN UNBOUNDED RIGHT (the new transport
--   `rp-●-padˡ`, §6.2-quater). `trail`'s SPINE `Xt` carries the
--   `choice-lr` pair of a sum, so `trail` is a §6.3 node itself and its
--   own record reads 1. The node `trail ● (e●e)★` then escapes every
--   existing rule: `trail` is NOT star-free (the star-free enumeration
--   refuses it), the right is UNBOUNDED (the bounded scans need a
--   finite tree list), the pump `(e●e)★` REALISES NO ODD DISTANCE —
--   every tree has even length — so the exact-distance rule cannot
--   balance the left minimum 1, and no left minimum of 0 exists (the
--   zero rule refuses). Before this increment the node answered
--   `nothing`; THE TRANSPORT answers it: `rp-●-padˡ` pads the STAR's
--   pair with ONE TREE OF THE SPINE on both sides (`seq₂` at equal
--   trees — nothing of `Xt` is asked), and the scan takes the star
--   length `2 · 2 = 4`, which the pump realises as a right distance —
--   a gap-0 node pair, so the node answers 0. The answer is NOT the
--   left record 1 (no odd distance): it MUST come from the star pair,
--   i.e. from this rule. Locations 800-814 are fresh.
Xt : RE
Xt = ( ( $ 'b' ` 800 ) ● ( $ 'b' ` 801 ) ` 802 ) + ( $ 'b' ` 803 ) ` 804

nε-d2 : ε∉ ( ( $ 'd' ` 805 ) ● ( $ 'd' ` 806 ) ` 807 )
nε-d2 = RE.ε∉fst RE.ε∉$

trail : RE
trail = Xt ● ( ( ( $ 'd' ` 805 ) ● ( $ 'd' ` 806 ) ` 807 )
             * nε-d2 ` 808 ) ` 809

mgap-trail-l : mgapSC trail ≡ just 1
mgap-trail-l = refl

nε-e2 : ε∉ ( ( $ 'e' ` 810 ) ● ( $ 'e' ` 811 ) ` 812 )
nε-e2 = RE.ε∉fst RE.ε∉$

trailN : RE
trailN = trail ● ( ( ( $ 'e' ` 810 ) ● ( $ 'e' ` 811 ) ` 812 )
                 * nε-e2 ` 813 ) ` 814

mgap-trail-nd : is-just (KnownM? trailN) ≡ true
mgap-trail-nd = refl

mgap-trail-0 : mgapSC trailN ≡ just 0
mgap-trail-0 = refl

-- (18) THE CORE TRANSPORT `CT?`: the spectrum scan now reaches a star
--   through ANY spine of `●`s and `+`s, not just one padding factor.
--   The bodies are fresh (labels 860-888): left core `(d…d)★` with
--   body length 3, right core `(e…e)★` with body length 5. Every
--   related-pair difference of the left core that the old dispatch
--   could reach is a multiple of 3; the pump right REALISES only
--   multiples of 5, so the exact-distance rule (`●-dist`, reading the
--   records and the found pair) fails at BOTH nodes — the 3 ∸ 1 cross
--   gap of (2) is not a multiple of 5 either — and the answer 0 can
--   only come from the scan's PUMP branch through the new transports:
--   five copies of the length-3 body (15) against a distance the
--   length-5 star realises at 15. Before this increment BOTH nodes
--   answered `nothing` (read back below as `…-val` — and the probe
--   recorded `nothing`); ONE padding factor was already covered (3),
--   kept here as the REGRESSION guard for the rewrite.
d3c : RE
d3c = ( $ 'd' ` 860 ) ● ( ( $ 'd' ` 861 ) ● ( $ 'd' ` 862 ) ` 863 ) ` 864

nε-d3c : ε∉ d3c
nε-d3c = RE.ε∉fst RE.ε∉$

e5 : RE
e5 = ( $ 'e' ` 865 ) ● ( ( $ 'e' ` 866 ) ● ( ( $ 'e' ` 867 )
   ● ( $ 'e' ` 868 ) ` 869 ) ` 870 ) ` 871

nε-e5 : ε∉ e5
nε-e5 = RE.ε∉fst RE.ε∉$

-- (1) star with TWO padding factors: `((d3★ ● c) ● c) ● e5★`
p1 : RE
p1 = ( ( ( d3c * nε-d3c ` 872 ) ● ( $ 'c' ` 873 ) ` 874 )
     ● ( $ 'c' ` 875 ) ` 876 )
   ● ( e5 * nε-e5 ` 877 ) ` 878

mgap-●-core2 : mgapSC p1 ≡ just 0
mgap-●-core2 = refl

-- (2) star behind a `+` branch: `(d3★ + f) ● e5★`
p2 : RE
p2 = ( ( d3c * nε-d3c ` 879 ) + ( $ 'f' ` 880 ) ` 881 )
   ● ( e5 * nε-e5 ` 882 ) ` 883

mgap-●-core+ : mgapSC p2 ≡ just 0
mgap-●-core+ = refl

-- (3) regression: ONE padding factor (the `rp-●-pad` transport,
--   covered by the OLD hardcoded clause too — the rewrite keeps it).
p3 : RE
p3 = ( ( d3c * nε-d3c ` 884 ) ● ( $ 'c' ` 885 ) ` 886 )
   ● ( e5 * nε-e5 ` 887 ) ` 888

mgap-●-core1 : mgapSC p3 ≡ just 0
mgap-●-core1 = refl

-- (19) the RE-ASSOCIATION bridge (§6.2-quinquies): a bare star over
--   a PAIR-FREE body under a multi-factor `●` spine, over a BOUNDED
--   star-free right factor whose OWN minimum is 1 (lengths {2,3}).
--   BEFORE the bridge the record scans stopped at ONE padding factor
--   and these nodes read `nothing` — machine-recorded in the
--   pre-change probe (`prober-before3.log`); the bridge right-nests
--   the spine one peel at a time, §6.2 runs at the bare star over
--   the accumulated right factor, and the record comes back through
--   the transport. The minimum is 1: the right factor's own pair
--   lifted past any star-padded left (a star pair has difference a
--   MULTIPLE of 2, the accumulated right's spread is 1).
rnG : RE
rnG = ( $ 'g' ` 815 ) ● ( $ 'g' ` 816 ) ` 817

nε-rnG : ε∉ rnG
nε-rnG = RE.ε∉fst RE.ε∉$

rnR : RE
rnR = ( ( $ 'h' ` 820 ) ● ( ( $ 'h' ` 821 ) ● ( $ 'h' ` 822 ) ` 823 ) ` 824 )
    + ( ( $ 'h' ` 825 ) ● ( $ 'h' ` 826 ) ` 827 ) ` 828

-- TWO padding factors
rnN2 : RE
rnN2 = ( ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
       ● ( $ 'c' ` 833 ) ` 834 )
     ● rnR ` 835

mgap-rn-2p : mgapSC rnN2 ≡ just 1
mgap-rn-2p = refl

-- THREE padding factors
rnN3 : RE
rnN3 = ( ( ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
         ● ( $ 'c' ` 833 ) ` 834 )
       ● ( $ 'c' ` 836 ) ` 837 )
     ● rnR ` 838

mgap-rn-3p : mgapSC rnN3 ≡ just 1
mgap-rn-3p = refl

-- control: ONE padding factor — covered by §6.2-bis before the bridge
--   too; the regression guard keeps it.
rnN1 : RE
rnN1 = ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
     ● rnR ` 839

mgap-rn-1p : mgapSC rnN1 ≡ just 1
mgap-rn-1p = refl

-- (20) the DIST bridge (§6.2-sexies): a `+` at the spine's far end,
--   over the SAME BOUNDED star-free right family as §7 (19) — here
--   `h⁴ + h²` (lengths {2,4}, own minimum 2). BEFORE the bridge both
--   nodes read `nothing` — machine-recorded in the pre-change probe
--   (`probep2-before-final.log`: `tH-before`, `tI-before` proved the
--   `nothing`); the bridge right-distributes the spine's right factor
--   into the branches, `+-goM` composes the two branch statuses
--   (there, and only there, enter the CROSS pairs between the
--   branches), and `mgp-ldist` carries the record back. The minimum
--   is 1 — a pair NO single branch contains: `ε★ · h⁴` against
--   `f · h²` (lengths 4 and 3, related through `seq₁` over
--   `choice-lr` at the distributed `+`); each branch's own minimum
--   is 2 and no pair has gap 0 (the star branch is even, the
--   padding branch odd).
dsD : RE
dsD = ( ( ( $ 'd' ` 1010 ) ● ( $ 'd' ` 1011 ) ` 1012 )
      ● ( $ 'd' ` 1013 ) ` 1014 ) ● ( $ 'd' ` 1015 ) ` 1016

nε-dsD : ε∉ dsD
nε-dsD = RE.ε∉fst (RE.ε∉fst (RE.ε∉fst RE.ε∉$))

dsF : RE
dsF = $ 'f' ` 1017

dsH : RE
dsH = ( ( $ 'h' ` 1020 ) ● ( ( $ 'h' ` 1021 ) ● ( ( $ 'h' ` 1022 )
    ● ( $ 'h' ` 1023 ) ` 1024 ) ` 1025 ) ` 1026 )
  + ( ( $ 'h' ` 1027 ) ● ( $ 'h' ` 1028 ) ` 1029 ) ` 1030

-- the bare `+` far end
dsN1 : RE
dsN1 = ( ( dsD * nε-dsD ` 1031 ) + dsF ` 1032 ) ● dsH ` 1033

mgap-dist-1 : mgapSC dsN1 ≡ just 1
mgap-dist-1 = refl

-- a `●` spine peeled FIRST (the §6.2-quinquies step), THEN the `+`
dsN2 : RE
dsN2 = ( ( ( dsD * nε-dsD ` 1031 ) + dsF ` 1032 )
       ● ( $ 'n' ` 1034 ) ` 1035 ) ● dsH ` 1036

mgap-dist-2 : mgapSC dsN2 ≡ just 1
mgap-dist-2 = refl

-- (21) the TOTALITY BATTERY: every constructor combination whose
--   engines were at some point DON'T-KNOW families publishes a
--   VERDICT (the reading later refined: (21)-(23) all publish; the
--   same family's §7 (25) instance — the `+-ub` window at a PAIR of
--   concatenation sides, §7 (24) being the instance at an
--   unpublished SIDE — publishes too now, the window decided from the
--   two sides' descent data (Semilinear §8));
--   only the STATEMENT for every regex (the twin of `KnownD-known`)
--   stays open. The combinations: `+` at TWO PUMP sides with no zero
--   minimum either side (the `+-ub` description-engine path — value
--   1, the parity-separated crosses); `+` with an EMPTY-verdict child
--   (cross pair at the star's ε-tree: 0); `●` at a bare pump right
--   (gap 0 through `seq₁` at two length-splits of one total); `●` at
--   a MIXED-UNION right; a `●`-bridge peel into an UNBOUNDED
--   accumulated right; a star inside a `+` branch inside a spine
--   (both bridges at once); an RP-FREE `●` left over an unbounded
--   right (right minimum lifts: 2 — the `●-go` path at a KNOWN right
--   status, which is where the totality induction would need its
--   hypothesis); a star over a `+`-body that HAS a pair at a bounded
--   right (the star carries a gap-0 pair: 0); `●` at a TWO-PUMP
--   union right (the right's own record is 0 — the zero-ʳ rule, no
--   right-side search); `●` at a MON right (star at the head of the
--   right `●`-spine — `Sem-side` flattens `mon` to a PUMP, §6.3
--   computes the POSITIVE minimum exactly: `KnownM-●-monright` = `1`,
--   labels 1300-1316). Labels 1100-1199.
tb-b1 : RE
tb-b1 = $ 'a' ` 1100

tb-c1 : RE
tb-c1 = $ 'c' ` 1102

tb-b2 : RE
tb-b2 = ( $ 'd' ` 1110 ) ● ( $ 'd' ` 1111 ) ` 1112

nε-tb-b2 : ε∉ tb-b2
nε-tb-b2 = RE.ε∉fst RE.ε∉$

tb-p2 : RE
tb-p2 = ( $ 'p' ` 1113 ) ● ( $ 'p' ` 1114 ) ` 1115

nε-tb-p2 : ε∉ tb-p2
nε-tb-p2 = RE.ε∉fst RE.ε∉$

tb-s1 : RE
tb-s1 = ( $ 's' ` 1130 ) ● ( $ 's' ` 1131 ) ` 1132

tb-q2 : RE
tb-q2 = ( $ 'q' ` 1140 ) ● ( $ 'q' ` 1141 ) ` 1142

nε-tb-q2 : ε∉ tb-q2
nε-tb-q2 = RE.ε∉fst RE.ε∉$

-- `+` at pump × pump, parity-separated: the window decides 1.
KnownM-+-pumps : mgapSC ( ( ( tb-b1 ● ( tb-b2 * nε-tb-b2 ` 1120 ) ` 1121 )
                        + ( tb-p2 * nε-tb-p2 ` 1122 ) ` 1123 ) )
                  ≡ just 1
KnownM-+-pumps = refl

-- `+` with an EMPTY-verdict child: cross pair at the ε-tree: 0.
KnownM-+-empty : mgapSC ( tb-s1 + ( tb-b2 * nε-tb-b2 ` 1133 ) ` 1134 )
                   ≡ just 0
KnownM-+-empty = refl

-- `●` at a bare pump right: two length-splits of one total: 0.
KnownM-●-pump : mgapSC ( ( tb-q2 * nε-tb-q2 ` 1143 )
                      ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1145 )
                  ≡ just 0
KnownM-●-pump = refl

-- `●` at a MIXED-UNION right.
KnownM-●-mixpump : is-just (KnownM? ( ( tb-q2 * nε-tb-q2 ` 1143 )
                           ● ( tb-s1 + ( tb-b2 * nε-tb-b2 ` 1150 )
                             ` 1151 ) ` 1152 ) ) ≡ true
KnownM-●-mixpump = refl

-- the bridge peeling into an UNBOUNDED accumulated right.
KnownM-bridge-ub : is-just (KnownM? ( ( ( tb-q2 * nε-tb-q2 ` 1143 )
                              ● tb-c1 ` 1155 )
                            ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1156 ) ) ≡ true
KnownM-bridge-ub = refl

-- stars inside `+` branches inside spines: both bridges at once.
tb-rR : RE
tb-rR = ( ( $ 'h' ` 1160 ) ● ( ( $ 'h' ` 1161 ) ● ( $ 'h' ` 1162 ) ` 1163 )
        ` 1164 )
    + ( ( $ 'h' ` 1165 ) ● ( $ 'h' ` 1166 ) ` 1167 ) ` 1168

KnownM-dist-ub : is-just (KnownM? ( ( ( ( tb-b2 * nε-tb-b2 ` 1120 )
                             + tb-s1 ` 1170 ) ● tb-c1 ` 1171 )
                           ● tb-rR ` 1172 ) ) ≡ true
KnownM-dist-ub = refl

-- RP-FREE `●` left over an unbounded right: right minimum lifts: 2.
KnownM-●-sfleft : mgapSC ( tb-s1 ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1175 )
                    ≡ just 2
KnownM-●-sfleft = refl

-- a star over a pair-carrying `+` body at a bounded right: 0.
tb-w4 : RE
tb-w4 = ( $ 'w' ` 1180 ) ● ( ( $ 'w' ` 1181 ) ● ( ( $ 'w' ` 1182 )
        ● ( $ 'w' ` 1183 ) ` 1184 ) ` 1185 ) ` 1186

KnownM-●-starbody : mgapSC ( ( ( ( $ 'y' ` 1190 )
                            + ( ( $ 'y' ` 1191 ) ● ( $ 'y' ` 1192 )
                              ` 1193 ) ` 1196 )
                          * RE.ε∉_+_ (RE.ε∉$) (RE.ε∉fst RE.ε∉$) ` 1194 )
                        ● tb-w4 ` 1195 )
                    ≡ just 0
KnownM-●-starbody = refl

-- `●` at a TWO-PUMP union right: the right's own record is 0,
--   the zero-ʳ rule settles the node with NO right-side search.
KnownM-●-twopumps : mgapSC ( ( tb-q2 * nε-tb-q2 ` 1143 )
                         ● ( ( tb-b2 * nε-tb-b2 ` 1144 )
                           + ( tb-p2 * nε-tb-p2 ` 1122 ) ` 1197 ) ` 1198 )
                      ≡ just 0
KnownM-●-twopumps = refl

-- `●` at a MON right — a star at the HEAD of the right `●`-spine,
--   `m★ ● c`. A side shape the battery had not run: the left's
--   minimum is a POSITIVE `1`, the right's lengths are ODD so no
--   difference `1` is realized (the exact-distance rule refutes),
--   the right's own minimum is `2` not `0`, and the left is
--   STAR-FREE — the §6.3 pair-set scan applies because `Sem-side`
--   FLATTENS `mon A` to a PUMP side when the body has a positive
--   value (`mon-side`), and it computes the node's minimum EXACTLY
--   `1`: the left pair (h³ , h²) with EQUAL right padding
--   (3 + 1) ∸ (2 + 1). Labels 1300-1316.
tb-h3 : RE
tb-h3 = ( $ 'h' ` 1300 ) ● ( ( $ 'h' ` 1301 ) ● ( $ 'h' ` 1302 )
          ` 1303 ) ` 1304

tb-h2 : RE
tb-h2 = ( $ 'h' ` 1305 ) ● ( $ 'h' ` 1306 ) ` 1307

tb-lM : RE
tb-lM = ( tb-h3 + tb-h2 ` 1308 )

tb-cc : RE
tb-cc = $ 'c' ` 1313

tb-sM : RE
tb-sM = ( ( tb-b2 * nε-tb-b2 ` 1314 ) ● tb-cc ` 1315 )

KnownM-●-monright : mgapSC ( tb-lM ● tb-sM ` 1316 ) ≡ just 1
KnownM-●-monright = refl

-- (22) the LAST don't-know family is NOT REACHABLE. §8 used to claim
--   a `nothing` could survive at a BOUNDED right "whose scan refutes
--   at the deeper shapes" — multi-star spines, a star inside a star
--   body, two stars as `+` branches. Every such shape COLLAPSES:
--   (i) a star BODY cannot BE a star node — `ε∉?` at a star answers
--   `no` (RE: a star carries its ε-tree) — yet a body MAY hold a
--   star UNDER `●` (`ε∉ (c ● d₂★)` is inhabited by `ε∉fst`: one
--   ε-free factor kills ε; a `+` body could not, both sides need
--   ε-freeness): such a body HAS a related pair — the inner star's,
--   lifted by the core transport — so the OUTER star reads `0` at its
--   swap pair (`lift-swap`, `mgpZ?`) and the zero lifts upward;
--   (ii) in a multi-star spine the
--   node enclosing the FIRST star has a star-containing right factor:
--   UNBOUNDED with a computable pump side, so the core search `CT?`
--   settles that node at `0`, and a child's ZERO lifts through EVERY
--   constructor (`mgp-●-0`, `mgp-●-0ʳ`, `mgp-+ˡ0`, `mgp-+ʳ0`), so
--   every node above it reads 0 whatever the top right is — bounded,
--   EMPTY-verdict, or pair-carrying; (iii) two stars as `+` branches:
--   both sides have an ε-tree, `mgp-+-0` reads 0 before any bridge.
--   Values EXACTLY `0` at every shape. Labels 1200-1299.
rs-q2 : RE
rs-q2 = ( $ 'q' ` 1200 ) ● ( $ 'q' ` 1201 ) ` 1202

nε-rs-q2 : ε∉ rs-q2
nε-rs-q2 = RE.ε∉fst RE.ε∉$

rs-d2 : RE
rs-d2 = ( $ 'd' ` 1203 ) ● ( $ 'd' ` 1204 ) ` 1205

nε-rs-d2 : ε∉ rs-d2
nε-rs-d2 = RE.ε∉fst RE.ε∉$

rs-g2 : RE
rs-g2 = ( $ 'g' ` 1250 ) ● ( $ 'g' ` 1251 ) ` 1252

nε-rs-g2 : ε∉ rs-g2
nε-rs-g2 = RE.ε∉fst RE.ε∉$

rs-c1 : RE
rs-c1 = $ 'c' ` 1206

rs-e1 : RE
rs-e1 = $ 'e' ` 1249

rs-h1 : RE
rs-h1 = $ 'h' ` 1253

rs-f1 : RE
rs-f1 = $ 'f' ` 1264

-- bounded star-free right with NO related pair (EMPTY verdict)
rs-sJ : RE
rs-sJ = ( ( $ 'j' ` 1210 ) ● ( ( $ 'j' ` 1211 ) ● ( ( $ 'j' ` 1212 )
        ● ( $ 'j' ` 1213 ) ` 1214 ) ` 1215 ) ` 1216 )

-- two stars in a spine over the EMPTY-verdict bounded right: the
--   enclosing node X = (q₂★ ● c) ● d₂★ reads 0 (CT? at the star
--   right d₂★), the zero lifts through `mgp-●-0`.
KnownM-2star-bdd : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                            ● rs-c1 ` 1221 )
                          ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223 )
                        ● rs-sJ ` 1224 ) )
                       ≡ just 0
KnownM-2star-bdd = refl

-- two stars as `+` branches at a bounded right: ε-trees both sides.
KnownM-+-2stars : mgapSC ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                          + ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1227 )
                        ● rs-sJ ` 1228 ) )
                       ≡ just 0
KnownM-+-2stars = refl

-- the same two-star spine over a bounded right WITH pairs: the left
--   status is already 0, the right shape changes nothing.
rs-rP5 : RE
rs-rP5 = ( ( $ 'f' ` 1230 ) ● ( ( $ 'f' ` 1231 ) ● ( ( $ 'f' ` 1232 )
         ● ( ( $ 'f' ` 1233 ) ● ( $ 'f' ` 1234 ) ` 1235 ) ` 1236 )
         ` 1237 ) ` 1238 )

rs-rP4 : RE
rs-rP4 = ( ( $ 'f' ` 1240 ) ● ( ( $ 'f' ` 1241 ) ● ( ( $ 'f' ` 1242 )
         ● ( $ 'f' ` 1243 ) ` 1244 ) ` 1245 ) ` 1246 )

KnownM-2star-pairright : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                               ● rs-c1 ` 1221 )
                             ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223 )
                           ● ( rs-rP5 + rs-rP4 ` 1247 ) ` 1248 ) )
                          ≡ just 0
KnownM-2star-pairright = refl

-- THREE stars on a long spine, bounded top right.
rs-dN1 : RE
rs-dN1 = ( rs-q2 * nε-rs-q2 ` 1220 ) ● rs-c1 ` 1221

rs-dN2 : RE
rs-dN2 = rs-dN1 ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223

rs-dN3 : RE
rs-dN3 = rs-dN2 ● rs-e1 ` 1254

rs-dGH : RE
rs-dGH = ( rs-g2 * nε-rs-g2 ` 1255 ) ● rs-h1 ` 1257

KnownM-3star-spine : mgapSC ( ( ( ( rs-dN3 ● rs-dGH ` 1259 )
                           ● rs-sJ ` 1260 ) ) )
                         ≡ just 0
KnownM-3star-spine = refl

-- a multi-star branch under a `+` at the far left (the DIST bridge
--   meeting the collapse): ((q₂★ ● c) ● (d₂★ + f)) ● j⁴.
KnownM-2star-dist : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                            ● rs-c1 ` 1221 )
                          ● ( ( rs-d2 * nε-rs-d2 ` 1222 ) + rs-f1
                            ` 1261 ) ` 1262 )
                        ● rs-sJ ` 1263 ) )
                       ≡ just 0
KnownM-2star-dist = refl

-- the corrected (i): a star body holding a star UNDER `●` — ε-free by
--   `ε∉fst` (left factor) and by `ε∉snd` (right factor): the body has
--   a related pair (the inner star's, lifted by the core transport),
--   so the OUTER star reads 0 at its swap pair and the zero lifts
--   past the bounded right.
rs-bA : RE
rs-bA = rs-c1 ● ( rs-d2 * nε-rs-d2 ` 1275 ) ` 1276

nε-rs-bA : ε∉ rs-bA
nε-rs-bA = RE.ε∉fst RE.ε∉$

KnownM-★-starbody : mgapSC ( ( ( ( rs-bA * nε-rs-bA ` 1287 )
                           ● rs-sJ ` 1288 ) ) )
                         ≡ just 0
KnownM-★-starbody = refl

rs-bB : RE
rs-bB = ( rs-d2 * nε-rs-d2 ` 1275 ) ● ( $ 'g' ` 1292 ) ` 1289

nε-rs-bB : ε∉ rs-bB
nε-rs-bB = RE.ε∉snd RE.ε∉$

KnownM-★-starbody-head : mgapSC ( ( ( ( rs-bB * nε-rs-bB ` 1290 )
                               ● rs-sJ ` 1291 ) ) )
                            ≡ just 0
KnownM-★-starbody-head = refl

-- (23) the DESCRIPTION-side gap family — the ORACLE is unaffected.
--   Semilinear §8 (`sd-⊕∪`, `sd-⊕∪★`) machine-pinned a stall of
--   the DESCRIPTOR as it then stood: `Sem-side`'s `⊕` arm composed
--   leaf sides only, and `lenSL` builds a union side at a `●` whose
--   factor is a MIXED UNION — the body `u + c★ ● d₂` had no side,
--   and so did its star (its `posVal` succeeds — the values exist,
--   the shape was not described). THE SIDE IS NOW PUBLISHED (§7 (24),
--   Semilinear `sd-⊕∪`); the star still declines (`sd-⊕∪★`: `mon`
--   declines a concatenation body). The ORACLE publishes at every
--   instance of the
--   family, at `0`: the inner star's pair lifts (`CT?`), and the
--   zero rules settle the node BEFORE any consumer asks for the
--   side — at the `+` (`us-node + e★`, the `+-ub` consumer) and at
--   the `●` scan-over-star (`●-min-pair` consumer) included.
--   Labels 1400-1414.
us-u : RE
us-u = $ 'u' ` 1400

us-c : RE
us-c = $ 'c' ` 1401

us-c★ : RE
us-c★ = ( us-c * RE.ε∉$ ` 1402 )

us-mix : RE
us-mix = ( us-u + us-c★ ` 1403 )

us-d2 : RE
us-d2 = ( $ 'd' ` 1404 ) ● ( $ 'd' ` 1405 ) ` 1406

nε-us-d2 : ε∉ us-d2
nε-us-d2 = RE.ε∉snd RE.ε∉$

us-node : RE
us-node = ( us-mix ● us-d2 ` 1407 )

nε-us-node : ε∉ us-node
nε-us-node = RE.ε∉snd nε-us-d2

us-node★ : RE
us-node★ = ( us-node * nε-us-node ` 1408 )

us-e : RE
us-e = $ 'e' ` 1409

us-e★ : RE
us-e★ = ( us-e * RE.ε∉$ ` 1410 )

us-a3 : RE
us-a3 = ( $ 'a' ` 1411 ) ● ( ( $ 'a' ` 1412 ) ● ( $ 'a' ` 1413 )
        ` 1415 ) ` 1414

KnownM-⊕∪-node : mgapSC us-node ≡ just 0
KnownM-⊕∪-node = refl

KnownM-⊕∪-star : mgapSC us-node★ ≡ just 0
KnownM-⊕∪-star = refl

KnownM-⊕∪-sum : mgapSC ( us-node + us-e★ ` 1420 ) ≡ just 0
KnownM-⊕∪-sum = refl

KnownM-⊕∪-scan : mgapSC ( us-a3 ● us-node★ ` 1421 ) ≡ just 0
KnownM-⊕∪-scan = refl

-- (24) the ENGINE gap of the earlier increment, CLOSED here — the
--   counterexample that made the blanket `+` row FALSE no longer is
--   one. The left factor is the Semilinear §8 STALL shape at its
--   simplest member: a MIXED UNION `b + (d●d)★` under a `●`. The star
--   body `d●d` has length 2 while the bounded branch `b` has length 1:
--   every cross pair at the inner `+` has ODD gap, the two minima are
--   `1` (`nd-l-min`, `nd-s-min`) so NO zero arm of `+-goM` fires —
--   unlike the (23) family — and both sides are UNBOUNDED, so the node
--   runs the ORACLE. The `⊕` arm now COMPOSES the union side with the
--   pump side of the `●` (`nd-side-ok`: the side is published, not
--   declined) and the window questions at that concatenation side are
--   answered componentwise, so the node PUBLISHES (`KnownM-+-publ`,
--   value `0` in `nd-node-min`). The no-side leaf moved to (25) —
--   and is closed there now.
--   Labels 1422-1432.
nd-b : RE
nd-b = $ 'b' ` 1422

nd-d2 : RE
nd-d2 = ( ( $ 'd' ` 1423 ) ● ( $ 'd' ` 1424 ) ` 1425 )

nε-nd-d2 : ε∉ nd-d2
nε-nd-d2 = RE.ε∉snd RE.ε∉$

nd-f : RE
nd-f = $ 'f' ` 1426

nd-l : RE
nd-l = ( ( nd-b + ( nd-d2 * nε-nd-d2 ` 1427 ) ` 1428 ) ● nd-f ` 1429 )

nd-e★ : RE
nd-e★ = ( ( $ 'e' ` 1430 ) * RE.ε∉$ ` 1431 )

nd-node : RE
nd-node = ( nd-l + nd-e★ ` 1432 )

-- the left SIDE is now described: the `⊕` arm composes the union
--   side and the pump side of the `●` into a concatenation side:
nd-side-ok : ( Sem-side (lenSL nd-l) ≡ nothing ) → ⊥
nd-side-ok ()

-- both minima are `1`: the zero arms never see a zero to propagate:
nd-l-min : mgapSC nd-l ≡ just 1
nd-l-min = refl

nd-s-min : mgapSC nd-e★ ≡ just 1
nd-s-min = refl

-- the NODE publishes: the window questions at the concatenation side
--   are answered componentwise (Semilinear `shrink-cat`/`shrink-catᵐ`).
KnownM-+-publ : is-just (KnownM? nd-node) ≡ true
KnownM-+-publ = refl

nd-node-min : mgapSC nd-node ≡ just 0
nd-node-min = refl

-- (25) the no-side leaf CLOSED: at a `+` of TWO of those shapes both
--   sides are computed (each `●` publishes a concatenation side),
--   both minima are still `1` (`nd2-l₁-min`, `nd2-l₂-min`) so no zero
--   arm fires, and the window question at the PAIR of CONCATENATION
--   sides — the don't-know the previous increment pinned — is now
--   DECIDED: every side carries a DESCENT DATUM (`desc-cls`) and
--   `win-cc` descends the window at the PRODUCT of the two sides'
--   periods (Semilinear §8). The ORACLE answers, and so does the
--   node: gap `0` (`nd2-node-min`) — the two children are
--   structurally different but share length `1` (each `ε`-tail
--   closes one `●`), so a cross pair at gap `0` is immediate once
--   the window answers. This removes the pinned counterexample to
--   dropping the hypothesis `nub` of `+-rowM` (§6).
--   A stall REMAINS at the SIDE level: a `mon` over such a body —
--   `mon-side` declines a concatenation body (`sd-cat-mon`).
--   Labels 1433-1442.
nd2-b : RE
nd2-b = $ 'b' ` 1433

nd2-d2 : RE
nd2-d2 = ( ( $ 'd' ` 1434 ) ● ( $ 'd' ` 1435 ) ` 1436 )

nε-nd2-d2 : ε∉ nd2-d2
nε-nd2-d2 = RE.ε∉snd RE.ε∉$

nd2-l₁ : RE
nd2-l₁ = ( nd2-b + ( nd2-d2 * nε-nd2-d2 ` 1437 ) ` 1438 )
           ● ( $ 'f' ` 1439 ) ` 1440

nd2-g : RE
nd2-g = $ 'g' ` 1441

nd2-h2 : RE
nd2-h2 = ( ( $ 'h' ` 1442 ) ● ( $ 'h' ` 1443 ) ` 1444 )

nε-nd2-h2 : ε∉ nd2-h2
nε-nd2-h2 = RE.ε∉snd RE.ε∉$

nd2-l₂ : RE
nd2-l₂ = ( nd2-g + ( nd2-h2 * nε-nd2-h2 ` 1445 ) ` 1446 )
           ● ( $ 'k' ` 1447 ) ` 1448

nd2-node : RE
nd2-node = nd2-l₁ + nd2-l₂ ` 1449

-- both sides publish (as `sdd-cat`):
nd2-side₁ : is-just (Sem-side (lenSL nd2-l₁)) ≡ true
nd2-side₁ = refl

nd2-side₂ : is-just (Sem-side (lenSL nd2-l₂)) ≡ true
nd2-side₂ = refl

-- both minima are `1`: no zero arm applies:
nd2-l₁-min : mgapSC nd2-l₁ ≡ just 1
nd2-l₁-min = refl

nd2-l₂-min : mgapSC nd2-l₂ ≡ just 1
nd2-l₂-min = refl

-- the NODE now PUBLISHES — the (cat,cat) window is decided (the
--   descent datum of BOTH sides, Semilinear §8 `desc-cls`/`win-cc`):
KnownM-+-catcat : is-just (KnownM? nd2-node) ≡ true
KnownM-+-catcat = refl

nd2-node-min : mgapSC nd2-node ≡ just 0
nd2-node-min = refl

-- and a star over that body: `mon-side` DECLINED a concatenation body
--   here at the earlier increment (`Sem-side … ≡ nothing` — the shape §7
--   (39) calls (1)). It is DESCRIBED now: `Semilinear §8 mon-cat-1`
--   decides exactly the case where the body REACHES 1, and `nd2-l₁`
--   reaches 1 (the single letter `k `), so its star is all of ℕ and the
--   description is period 1 at head bound 0. Measured as a code:
--   100 = bound, 200 = PUMP, 800 = no description, the low digits being
--   the period and the head bound.
nε-nd2-l₁ : ε∉ nd2-l₁
nε-nd2-l₁ = RE.ε∉snd RE.ε∉$

sd-cat-mon : ℕ
sd-cat-mon with Sem-side (lenSL ( nd2-l₁ * nε-nd2-l₁ ` 1450 ))
... | just (sdd-bdd u _)      = 100 + u
... | just (sdd-pmp p _ hb _) = 200 + p * 10 + hb
... | nothing                 = 800

sd-cat-mon-is : sd-cat-mon ≡ 210
sd-cat-mon-is = refl

-- (26) THE (25) WINDOW LEAF IS NOT REACHED BY A STAR CHILD. At a `+`
--   over the star of (25)'s body the row PUBLISHES: the zero arms read
--   the star's STATUS, which `mgpZ?` computes with no side at all —
--   (25)'s body carries a related pair (it contains a star), so the
--   star's MGP is the gap-0 swap-tail pair (`lift-swap`), `zeroMin?`
--   sees the key 0, and `mgp-+ˡ0` answers the node at `0` BEFORE `+-ub`
--   is consulted — even though the right child is the (24) shape, with
--   NO ε-tree and minimum gap `1` (`nd-l-min`). UPDATE (this increment):
--   the premise "the star child has NO SIDE" is GONE — `sd-cat-mon-is`
--   measures its side as a published pump — but the CONCLUSION is
--   unchanged, because the answer never came from the missing side: it
--   comes from the star's own gap-0 pair, which short-circuits the row
--   before any window question is asked. What still separates the two
--   leaves is that only a pair of PUBLISHED SIDES reaches the (cat,cat)
--   window (25 — decided now). Labels 1451-1452.
nd3-node : RE
nd3-node = ( nd2-l₁ * nε-nd2-l₁ ` 1451 ) + nd-l ` 1452

KnownM-+-noSide : is-just (KnownM? nd3-node) ≡ true
KnownM-+-noSide = refl

nd3-node-min : mgapSC nd3-node ≡ just 0
nd3-node-min = refl

-- (27) THE NO-SIDE THEOREM READ BACK AT A NO-SIDE STAR. UPDATE (this
--   increment): (26)'s star is NO LONGER the witness — `sd-cat-mon-is`
--   measures its side as a published pump (Semilinear §8 `mon-cat-1`
--   describes a star whose body REACHES 1). A `mon` over a concatenation
--   body that does NOT reach 1 still declines — `mc2-none` pins the same
--   shape at the description level — and that is the witness used here:
--   ` ( ( ( a b )★ + c ) ● ( d e f ) )★ `, whose body has minimum 3.
--   The theorem (§6) says MORE than the pre-emption: the declined side
--   FORCES a key-0 pair. `noSide-zeroPair` at the star publishes
--   the swap pair itself; the pair lifts through `nrp-+ˡ` to a `+`
--   NODE over it with its key intact (`gap-+ˡ`) — the fact the
--   `mgp-+ˡ0` arm of (26) reads — and `noSide-zeroMin` publishes
--   the ZERO through `zeroMin?` at that node (its `eq` side
--   hypothesis is `refl`: the node's `Sem-side` call computes to
--   `nothing` at the ∪-catch, the star child declining). The
--   no-side pair is not an artifact of a star root either: at the
--   `+` UNION of two no-side regexes the ∪-catch propagates the
--   `nothing` and the theorem fires on the left injection.
--   Labels 1453-1456, body 1458-1469.
ns-ls : RE
ns-ls = ( ( $ 'a' ` 1458 ) ● ( $ 'b' ` 1459 ) ` 1460 )

ns-u : RE
ns-u = ( ( ns-ls * ( RE.ε∉fst RE.ε∉$ ) ` 1461 ) + ( $ 'c' ` 1462 )
  ` 1463 )

ns-de : RE
ns-de = ( ( $ 'd' ` 1464 ) ● ( ( $ 'e' ` 1465 ) ● ( $ 'f' ` 1466 )
  ` 1467 ) ` 1468 )

ns-b : RE
ns-b = ( ns-u ● ns-de ` 1469 )

nε-ns-b : ε∉ ns-b
nε-ns-b = RE.ε∉snd ( RE.ε∉fst RE.ε∉$ )

--   the witness really has NO side: the body has NO member at 1 (its
--   minimum is 3), so the arm that needs a member at 1 does not apply.
ns-min3 : is-yes? (Sem-dec (lenSL ns-b) (suc zero)) ≡ false
ns-min3 = refl

ns-star : RE
ns-star = ns-b * nε-ns-b ` 1453

--   the STAR has no side: the body is an `sdd-cat` and no member at 1
--   makes `mon-cat-1` apply.
ns-noside : Sem-side (lenSL ns-star) ≡ nothing
ns-noside = refl

noSide-star : Σ[ q ∈ NRP ns-star ] ( keyN {ns-star} q ≡ zero )
noSide-star = noSide-zeroPair ns-star refl

ns-node : RE
ns-node = ns-star + nd-l ` 1454

noSide-lift : Σ[ q ∈ NRP ns-node ] ( keyN {ns-node} q ≡ zero )
noSide-lift = ( nrp-+ˡ {ns-star} {nd-l} {1454} (proj₁ noSide-star)
              , trans (gap-+ˡ {ns-star} {nd-l} {1454} (proj₁ noSide-star))
                       (proj₂ noSide-star) )

-- the theorem term at the node: `noSide-zeroMin` read AT the
--   published status.
noSide-node-min : ( kr : KGap ns-node ) → ( KnownM? ns-node ≡ just kr )
  → is-just (zeroMin? kr) ≡ true
noSide-node-min kr eq = noSide-zeroMin kr refl

-- the same shape as (26) at THIS label: the no-side left child
--   short-circuits the row, the node publishes at `0` with the
--   right child the (24) shape (minimum `1`, no ε-tree):
ns-node-min : mgapSC ns-node ≡ just 0
ns-node-min = refl

ns-union : RE
ns-union = ns-star + ns-node ` 1456

-- the union of two no-side regexes is no-side, and the theorem
--   fires (the pair comes from the left injection):
noSide-union : Σ[ q ∈ NRP ns-union ] ( keyN {ns-union} q ≡ zero )
noSide-union = noSide-zeroPair ns-union refl

-- (29) THE STAR-FREE HALF OF THE `●` ROW IS CLOSED — `KnownM?-sf` and
--   `KnownM-known-sf` (§6 TOTALITY-M): `KnownM?` publishes at EVERY
--   star-free regex, so the related-left `●` row hypothesis is asked
--   ONLY at a node where `sf?` says NO. Below is the (28) ROW SHAPE
--   with its STAR REPLACED BY LETTERS — same dispatch levels: a
--   star-free RELATED left ` (b●b) + b ` (its `choice-lr` ordered pair
--   has minimum `1`) over a right ` ( eee + (d●d) ) ● f `, a mixed
--   UNION UNDER a concatenation. The union branches are in the order
--   ` eee + (d●d) `: at a `+` an ORDERED pair needs the longer tree
--   first and the greedy order only relates the LEFT injection over the
--   right one (`no-ᵍ-+RL`), so this order carries a pair of minimum
--   `1` (3 against 2) while `(d●d) + eee ` carries NO ordered pair at
--   all — the machine corrected that first reading, whose `mgapSC` came
--   out `nothing`. No star occurs in this tree, so NO case analysis of
--   the `●` chain is needed here: `sf29-noDN` is a term turning a
--   don't-know at the node into `⊥`, built by the theorem alone (no
--   row hypothesis, no window). The last of the star-free claims pins
--   the record the exact star-free search — the one the related-left
--   chain ENDS IN, the subject of the four fall-through lemmas — builds
--   at that node; which dispatch branch of the oracle gets there first
--   is not claimed. The final two
--   claims put the STAR BACK and show where the theorem stops: at the
--   (28) node `sf?` answers NO, which is exactly the node the remaining
--   `●-row★` hypothesis of `KnownM-known-sf` has to cover.

sf29-b : RE
sf29-b = $ 'b' ` 1500

sf29-b2 : RE
sf29-b2 = ( sf29-b ● sf29-b ` 1501 )

sf29-L : RE
sf29-L = sf29-b2 + sf29-b ` 1502

sf29-d : RE
sf29-d = $ 'd' ` 1503

sf29-d2 : RE
sf29-d2 = ( sf29-d ● sf29-d ` 1504 )

sf29-e : RE
sf29-e = $ 'e' ` 1505

sf29-e3 : RE
sf29-e3 = ( ( sf29-e ● sf29-e ` 1506 ) ● sf29-e ` 1507 )

sf29-f : RE
sf29-f = $ 'f' ` 1508

sf29-R : RE
sf29-R = sf29-e3 + sf29-d2 ` 1509

sf29-R2 : RE
sf29-R2 = ( sf29-R ● sf29-f ` 1510 )

sf29-N : RE
sf29-N = ( sf29-L ● sf29-R2 ` 1511 )

--   the two children, at their exact minima: `1` each, so no zero arm
--     of the `●` chain fires at the node.
sf29-L-min : mgapSC sf29-L ≡ just 1
sf29-L-min = refl

sf29-R2-min : mgapSC sf29-R2 ≡ just 1
sf29-R2-min = refl

--   the node publishes, at value `0`, and the search that publishes it
--     is the star-free enumeration.
sf29-N-min : mgapSC sf29-N ≡ just 0
sf29-N-min = refl

sf29-N-just : is-just (KnownM? sf29-N) ≡ true
sf29-N-just = refl

--   star-freeness, built by hand; the engine's own decision agrees,
--     and computes exactly this proof. `sf29-sfM` pins the exact
--     record the star-free enumeration builds at the node (what the
--     fall-through lemmas of §6.5 reason about); which dispatch branch
--     of the oracle reaches it first is NOT claimed here.
sf29-sf-L : StarFree sf29-L
sf29-sf-L = sf-+ (sf-● sf-$ sf-$) sf-$

sf29-sf-R2 : StarFree sf29-R2
sf29-sf-R2 = sf-● (sf-+ (sf-● (sf-● sf-$ sf-$) sf-$) (sf-● sf-$ sf-$)) sf-$

sf29-sf : StarFree sf29-N
sf29-sf = sf-● sf29-sf-L sf29-sf-R2

sf29-sf? : is-yes? (sf? sf29-N) ≡ true
sf29-sf? = refl

sf29-sf?-def : sf? sf29-N ≡ yes sf29-sf
sf29-sf?-def = refl

sf29-sfM : sfM-go sf29-N ≡ just (sfM sf29-N sf29-sf)
sf29-sfM = refl

--   THE THEOREM AT THE NODE: a don't-know here is absurd, with NO
--     hypothesis about the `●` row.
sf29-noDN : ( e : KnownM? sf29-N ≡ nothing ) → ⊥
sf29-noDN = KnownM?-sf sf29-N sf29-sf

--   WHERE THE THEOREM STOPS: the same shape with a STAR PUT BACK in
--     the right factor and its union branches put back in the (28)
--     order — the §7 (28) node `rA-N` of `SumRow`, up to its location
--     tags. `sf?` answers NO there, so `KnownM?-sf` does not reach it;
--     a node of exactly that kind is what `●-row★` in
--     `KnownM-known-sf` is asked about.
nε-sf29-d2 : ε∉ sf29-d2
nε-sf29-d2 = RE.ε∉snd RE.ε∉$

sf29★-R : RE
sf29★-R = ( sf29-d2 * nε-sf29-d2 ` 1513 ) + sf29-e3 ` 1514

sf29★-R2 : RE
sf29★-R2 = ( sf29★-R ● sf29-f ` 1515 )

sf29★-N : RE
sf29★-N = ( sf29-L ● sf29★-R2 ` 1516 )

sf29★-notsf : is-yes? (sf? sf29★-N) ≡ false
sf29★-notsf = refl

-- (30) THE HEADLINE, BRIDGED — ONE ROW. §6.5 carries `●-Row★` (the
--   related-left `●` clause of the M-oracle at a star-containing node)
--   as a NAMED type, and the bridge theorems `dec-Short?-known` and
--   `dec-Iso?-known`: the headline is total under exactly that one
--   hypothesis, no more. The LONG LEG NEEDS NOTHING: `dec-Long?-total`
--   refutes a don't-know at EVERY regex (see (31) for what that buys).
--   `dec-Iso?-sf` asks for even less at a star-free regex:
--   `KnownM?-sf` supplies the M-record, `KnownD-known` the D-record,
--   `resid-●?` is a total `Dec`, and the LP residual is closed by the
--   left factor's own verdict. Read back at the (29) node — the (28)
--   shape with its star replaced by letters and its union branches in
--   the other order (see (29)) — the two legs publish, the headline
--   publishes, and it publishes with a YES certificate, so `Iso` is
--   PROVED for that regex; `sf30-noDN` is a term of the theorem's
--   conclusion type at the node, with no row and no window. The node
--   costs the same as the rest of this battery; the §7 (28) node with
--   the star in it is the one that needs minutes and gigabytes
--   (`SumRow`) — the star is what makes it a row question rather than
--   a decidable one.

-- which SIDE the headline answers with; its certificate is a record, so
--   only the constructor is pinned.
iso-side? : {A : Set} → Maybe (Dec A) → Bool
iso-side? (just (yes _)) = true
iso-side? _              = false

sf30-L-SP : is-just (dec-Short? sf29-L) ≡ true
sf30-L-SP = refl

sf30-R2-LP : is-just (dec-Long? sf29-R2) ≡ true
sf30-R2-LP = refl

sf30-N-SP : is-just (dec-Short? sf29-N) ≡ true
sf30-N-SP = refl

sf30-N-LP : is-just (dec-Long? sf29-N) ≡ true
sf30-N-LP = refl

sf30-N-iso : iso-side? (dec-Iso? sf29-N) ≡ true
sf30-N-iso = refl

--   THE THEOREMS AT THE NODE: each leg, and the headline, cannot
--     decline. No `●-row★`, no row of any kind.
sf30-noDN-SP : ( e : dec-Short? sf29-N ≡ nothing ) → ⊥
sf30-noDN-SP = dec-Short?-sf sf29-N sf29-sf

sf30-noDN-LP : ( e : dec-Long? sf29-N ≡ nothing ) → ⊥
sf30-noDN-LP = dec-Long?-total sf29-N

sf30-noDN : ( e : dec-Iso? sf29-N ≡ nothing ) → ⊥
sf30-noDN = dec-Iso?-sf sf29-N sf29-sf

--   WHERE THE BRIDGE STILL NEEDS A HYPOTHESIS: the starred (28) shape
--     above is not star-free (`sf29★-notsf`), so `dec-Iso?-sf` does not
--     reach it and `dec-Iso?-known` would ask for `●-Row★` there — the
--     short leg only; the long leg is answered by `dec-Long?-total`
--     with no hypothesis. What is known about that node is the ORACLE
--     half of the row: §7 (28) (`SumRow`) forces `KnownM?` at it by
--     evaluation and it publishes; neither leg of the headline has been
--     forced there.

-- (28) is NOT here: it is the probe of the related-left `●` row, and
--   forcing those nodes costs minutes against the seconds every claim
--   here costs. It is `cgp.robust.greedyposix.SumRow` - the shape is
--   COVERED (the re-association/distribution bridge answers it), the
--   row is not refuted.

-- ===== (31) THE `LP` ROW IS REFUTED, AND THE LONG LEG IS TOTAL ======

-- An earlier §6.5 named a SECOND hypothesis, `LP-Row`: "at a
--   star-containing left the LP residual test never declines". THIS
--   BATTERY REFUTES IT. Six pairs below make `lp-●-resid?` answer the
--   DON'T-KNOW — and that is exactly the case the row said cannot
--   happen. What the same battery then shows is why nothing is lost:
--   at every one of those lefts `dec-Long?` answers YES, i.e. the left
--   factor CARRIES a `LongPair`, and the driver reads the residual only
--   in the branch where the left has answered NO. MinGap
--   `residLP-●?-ok` is the statement of that mechanism: with
--   `¬ LongPair l` in hand the residual CANNOT decline, because a
--   decline means the record's min-diff pair is the LONGER side
--   (|v₁| < |u₁|) and a DNP pair of that shape is such a `LongPair`.
--   So `dec-Long?` is total for every regex (`dec-Long?-total`) while
--   `lp-●-resid?` on its own is NOT — and `residLP-fit?` remains what
--   the engine runs at a star-free left.

-- the letters (fresh ones: every other letter of this battery is bound
--   to a location elsewhere)
lp31-b : RE
lp31-b = $ 'b' ` 1600

lp31-d : RE
lp31-d = $ 'd' ` 1601

lp31-e : RE
lp31-e = $ 'e' ` 1602

lp31-f : RE
lp31-f = $ 'f' ` 1603

lp31-b2b : RE
lp31-b2b = ( lp31-b ● lp31-b ` 1604 )

lp31-d2 : RE
lp31-d2 = ( lp31-d ● lp31-d ` 1605 )

lp31-e3 : RE
lp31-e3 = ( ( lp31-e ● lp31-e ` 1606 ) ● lp31-e ` 1607 )

nε-lp31-b2b : ε∉ lp31-b2b
nε-lp31-b2b = RE.ε∉snd RE.ε∉$

nε-lp31-d2 : ε∉ lp31-d2
nε-lp31-d2 = RE.ε∉snd RE.ε∉$

-- the LEFT FACTORS: all six star-containing
lp31-L₁ : RE
lp31-L₁ = ( lp31-b2b * nε-lp31-b2b ` 1610 )

lp31-L₂ : RE
lp31-L₂ = ( lp31-d2 * nε-lp31-d2 ` 1611 )

lp31-L₃ : RE
lp31-L₃ = ( lp31-L₂ + lp31-e3 ` 1612 )

lp31-L₄ : RE
lp31-L₄ = ( lp31-L₂ ● lp31-f ` 1613 )

lp31-L₅ : RE
lp31-L₅ = ( ( lp31-d2 * nε-lp31-d2 ` 1611 )
             ● ( lp31-d2 * nε-lp31-d2 ` 1612 ) ` 1614 )

lp31-L₆ : RE
lp31-L₆ = ( ( ( lp31-b2b * nε-lp31-b2b ` 1610 ) ● lp31-f ` 1615 )
             + lp31-e3 ` 1616 )

-- the RIGHT FACTORS: span 0, span 1, a `+` with a length gap (span 1),
--   and unbounded — the only branch with no span condition
lp31-S₀ : RE
lp31-S₀ = lp31-f

lp31-S₁ : RE
lp31-S₁ = ( lp31-f ● lp31-f ` 1617 )

lp31-S₂ : RE
lp31-S₂ = ( lp31-f + lp31-S₁ ` 1618 )

lp31-S★ : RE
lp31-S★ = ( lp31-f * RE.ε∉$ ` 1619 )

-- none of the six is star-free, and the D-record publishes at all of
--   them (`KnownD-known`): the row's premise is met, its conclusion is
--   not
lp31-notsf₁ : is-yes? (sf? lp31-L₁) ≡ false
lp31-notsf₁ = refl

lp31-notsf₂ : is-yes? (sf? lp31-L₂) ≡ false
lp31-notsf₂ = refl

lp31-notsf₃ : is-yes? (sf? lp31-L₃) ≡ false
lp31-notsf₃ = refl

lp31-notsf₄ : is-yes? (sf? lp31-L₄) ≡ false
lp31-notsf₄ = refl

lp31-notsf₅ : is-yes? (sf? lp31-L₅) ≡ false
lp31-notsf₅ = refl

lp31-notsf₆ : is-yes? (sf? lp31-L₆) ≡ false
lp31-notsf₆ = refl

lp31-D₁ : ( e : KnownD? lp31-L₁ ≡ nothing ) → ⊥
lp31-D₁ = KnownD-known lp31-L₁

lp31-D₃ : ( e : KnownD? lp31-L₃ ≡ nothing ) → ⊥
lp31-D₃ = KnownD-known lp31-L₃

lp31-D₅ : ( e : KnownD? lp31-L₅ ≡ nothing ) → ⊥
lp31-D₅ = KnownD-known lp31-L₅

lp31-D₆ : ( e : KnownD? lp31-L₆ ≡ nothing ) → ⊥
lp31-D₆ = KnownD-known lp31-L₆

-- THE SIX DECLINES: `lp-●-resid?` answers the DON'T-KNOW. The row
--   `LP-Row` claimed no such instance exists at a star-containing left.
lp31-dn₃₂ : lp-●-resid? { lp31-L₃ } { lp31-S₂ } ≡ nothing
lp31-dn₃₂ = refl

lp31-dn₃★ : lp-●-resid? { lp31-L₃ } { lp31-S★ } ≡ nothing
lp31-dn₃★ = refl

lp31-dn₅₂ : lp-●-resid? { lp31-L₅ } { lp31-S₂ } ≡ nothing
lp31-dn₅₂ = refl

lp31-dn₅★ : lp-●-resid? { lp31-L₅ } { lp31-S★ } ≡ nothing
lp31-dn₅★ = refl

lp31-dn₆₂ : lp-●-resid? { lp31-L₆ } { lp31-S₂ } ≡ nothing
lp31-dn₆₂ = refl

lp31-dn₆★ : lp-●-resid? { lp31-L₆ } { lp31-S★ } ≡ nothing
lp31-dn₆★ = refl

-- the two instances at L₄ (a star under `●`, no `+`) PUBLISH, and so do
--   the ones at the bare-star lefts L₁, L₂: the row is refuted only by
--   the `+`-of-a-star and `●`-of-two-star shapes above
lp31-ok₄₂ : is-just (lp-●-resid? { lp31-L₄ } { lp31-S₂ }) ≡ true
lp31-ok₄₂ = refl

lp31-ok₄★ : is-just (lp-●-resid? { lp31-L₄ } { lp31-S★ }) ≡ true
lp31-ok₄★ = refl

lp31-ok₁₀ : is-just (lp-●-resid? { lp31-L₁ } { lp31-S₀ }) ≡ true
lp31-ok₁₀ = refl

lp31-ok₁★ : is-just (lp-●-resid? { lp31-L₁ } { lp31-S★ }) ≡ true
lp31-ok₁★ = refl

lp31-ok₂★ : is-just (lp-●-resid? { lp31-L₂ } { lp31-S★ }) ≡ true
lp31-ok₂★ = refl

-- THE MECHANISM, PINNED: the three lefts that make the test decline
--   all carry a `LongPair` — `dec-Long?` answers YES for them, so the
--   `●` clause of the leg is never REACHED at them, and the shape the
--   decline needs (a LONGER min-diff DNP pair) is the pair they publish
lp31-yes₃ : iso-side? (dec-Long? lp31-L₃) ≡ true
lp31-yes₃ = refl

lp31-yes₅ : iso-side? (dec-Long? lp31-L₅) ≡ true
lp31-yes₅ = refl

lp31-yes₆ : iso-side? (dec-Long? lp31-L₆) ≡ true
lp31-yes₆ = refl

-- THE LONG LEG AT THE NODES WHERE THE CLAUSE DECLINES: the leg
--   publishes, and the theorem says it cannot decline — at a node whose
--   LEFT FACTOR CARRIES A STAR
lp31-L₃S₂ : RE
lp31-L₃S₂ = ( lp31-L₃ ● lp31-S₂ ` 1630 )

lp31-L₅S★ : RE
lp31-L₅S★ = ( lp31-L₅ ● lp31-S★ ` 1631 )

lp31-L₆S₂ : RE
lp31-L₆S₂ = ( lp31-L₆ ● lp31-S₂ ` 1632 )

lp31-leg₃ : is-just (dec-Long? lp31-L₃S₂) ≡ true
lp31-leg₃ = refl

lp31-leg₅ : is-just (dec-Long? lp31-L₅S★) ≡ true
lp31-leg₅ = refl

lp31-leg₆ : is-just (dec-Long? lp31-L₆S₂) ≡ true
lp31-leg₆ = refl

lp31-noDN₃ : ( e : dec-Long? lp31-L₃S₂ ≡ nothing ) → ⊥
lp31-noDN₃ = dec-Long?-total lp31-L₃S₂

lp31-noDN₅ : ( e : dec-Long? lp31-L₅S★ ≡ nothing ) → ⊥
lp31-noDN₅ = dec-Long?-total lp31-L₅S★

lp31-noDN₆ : ( e : dec-Long? lp31-L₆S₂ ≡ nothing ) → ⊥
lp31-noDN₆ = dec-Long?-total lp31-L₆S₂

-- A NODE OF THE REFUTED SHAPE THAT THE HEADLINE STILL DECIDES: the
--   left is star-containing, its residual test PUBLISHES, and the
--   headline publishes too (its certificate side is not examined here)
lp31-iso₄ : is-just (dec-Iso? ( lp31-L₄ ● lp31-S₂ ` 1633 )) ≡ true
lp31-iso₄ = refl


-- ===== (32) THE `●` ROW AT A STAR-CONTAINING NODE: PROBED, AND =======
--   ===== PROVED ON THE THREE SHAPES ITS DISPATCH READS ============
--
-- `●-Row★` (§8) is the ONE hypothesis left between the driver and a
--   total `Dec (Iso _)`: at a `●` node that `sf?` marks
--   STAR-CONTAINING, with a RELATED left and both child statuses
--   published, the node publishes. Everything else about that clause is
--   already a theorem: the pair-free left is `●-norowM`, the star-free
--   node is `KnownM?-sf`, the star root is `★-knownM`, the `+` row is
--   `+-row`. What is left is a shape no rule of the engine was written
--   for, so this battery asks the machine what it does there.
--
-- THE CONJECTURE ITSELF, AS A MASK (see `r32-row✗?` below, shared by
--   (32), (33), (34)): a 1-bit is a node that IS a row instance —
--   related left, star-containing node, both records published — AND at
--   which BOTH branches of `KnownM?`'s `●` clause decline. That is
--   exactly a counterexample to `●-Row★`. Here `r32-inst-is ≡ 130623`
--   (FOURTEEN of the eighteen nodes are instances — the same fourteen
--   `r32-cover-is` attributes to the three record-level rules) and
--   `r32-cex-is ≡ 0` (NONE of them is a counterexample).
--
-- SEVEN LEFTS × EIGHT RIGHTS, EIGHTEEN NODES. The lefts are a `+`, a
--   plain concatenation, a concatenation ending in a star, a `+` under
--   `●`, a star under `●`, and a star one level deeper; the rights are
--   stars over PAIR-FREE bodies (` ( d ● d ` 1707 )★ `, whose record is
--   MinGap `lift-min` with key = the body's minimum length, POSITIVE)
--   and, as the CONTROL, a star over a PAIR-CARRYING body
--   (` ( b + b ● b ` 1711 )★ `, record `lift-swap`, key 0 — the zero arm
--   fires there). THE ROW'S PREMISES ARE THEN CHECKED, NOT ASSUMED:
--   `r32-rp₁`…`r32-rp₇` decide `rp?` at every left, `r32-sfN01`…
--   `r32-sfN18` decide `sf?` at every node, and `r32-A-*` pins the HARD
--   HALF in full at one node: both records published, BOTH minima
--   POSITIVE (`zm?` false, so the zero arms `mgp-●-0`/`mgp-●-0ʳ` are
--   pre-empted) and the right NOT single-valued (`flatVal?` declines) —
--   the shape no record-level test of the dispatch reaches.
--
-- WHAT THE BATTERY SAYS (all of it `refl`, i.e. machine-checked):
--   * `r32-rp₁`…`r32-rp₇`: SIX of the seven lefts carry a related pair;
--     the seventh, `r32-L2 = ( ( d ● d ) ● f ) `, carries NONE - a
--     star-free regex with one tree per word. So FOURTEEN of the
--     EIGHTEEN nodes are instances of the row (its premise `rl` holds),
--     and four (nodes 7, 8, 9, 18, all of them `r32-L2` on the left)
--     are NOT: at those the `●` clause runs the derivation-free branch
--     `●-go`, the one `●-norowM` speaks about.
--   * `r32-sfN01`…`r32-sfN18`: `sf?` declines at every node - the
--     row's other premise, the node being star-containing.
--   * `r32-mask-is`: `r32-mask ≡ 0` - the oracle PUBLISHES at all
--     EIGHTEEN nodes. NO COUNTEREXAMPLE to the row anywhere here.
--   * `r32-dm-is`: `r32-dm ≡ 128540` = bits 3,4,5,10,11,13,14,15,16,17
--     - the exact-distance rule `●-dist` publishes at TEN nodes: three
--     of the six `r32-L1` nodes and SEVEN of the eleven nodes built on
--     the other lefts;
--   * `r32-sm-is`: `r32-sm ≡ 124416` = bits 10,11,14,15,16,17 - the
--     star-spectrum lift `●-goM-★` publishes at SIX, all of them among
--     those ten, so `●-dist` reaches strictly more;
--   * `r32-pm-is`: `r32-pm ≡ 2111` = bits 1-6 and 12 - the §6.3
--     pair-set scan `●-min-pair-go` publishes at EIGHT, and FOUR of
--     them (1, 2, 6, 12) are nodes `●-dist` misses;
--   * `r32-cover-is`: `r32-cover ≡ 130623` = bits 1-6 and 10-17 - THE
--     EXACT COMPLEMENT of the four `r32-L2` nodes. Read together with
--     `r32-rp₂`: at EVERY node where this battery forms an instance of
--     `●-Row★`, one of the three record-level rules FIRES, and the only
--     nodes they miss are the ones that are not instances at all.
--   So the row does not survive here as "the machine happens to answer":
--   its instances are exactly the nodes the scan rules already cover.
--   What `●-Row★` still asks about is a node of that shape where NONE of
--   them fires - a shape this battery could not build.
--
-- THE PART THAT IS A THEOREM ANYWAY (the three shapes `●` inspects
--   BEFORE any scan): a record with a ZERO minimum on either side
--   (`mgp-●-0` / `mgp-●-0ʳ`) and a single-valued, pair-free right
--   (`mgp-●-flat`). `●-row★-0ˡ`, `●-row★-0ʳ` and `●-row★-flat`
--   (SumDriver §6) turn each into a HYPOTHESIS-FREE refutation of a
--   don't-know, and `r32-T0ˡ`, `r32-T0ʳ`, `r32-Tflat` instantiate them:
--   `r32-Z2`, a `+` of two PAIR branches of the SAME length (its
--   min-diff key is 0), as the ZERO LEFT; `r32-S5` - the star
--   ` ( b + b ● b )★ ` under one more `●` - as the ZERO RIGHT;
--   `r32-FL = ( f ● f ` 1842 ) ` as the SINGLE-VALUED, PAIR-FREE RIGHT.
--   The node of `r32-Tflat` is a member of the hard region (the star
--   sits in its LEFT, `r32-Nflat-sf` makes `sf?` decline there) and its
--   verdict needs NO scan rule at all.

-- the letters
r32-b : RE
r32-b = $ 'b' ` 1700

r32-c : RE
r32-c = $ 'c' ` 1701

r32-d : RE
r32-d = $ 'd' ` 1702

r32-f : RE
r32-f = $ 'f' ` 1704

r32-b2 : RE
r32-b2 = ( r32-b ● r32-b ` 1705 )

r32-c2 : RE
r32-c2 = ( r32-c ● r32-c ` 1706 )

r32-d2 : RE
r32-d2 = ( r32-d ● r32-d ` 1707 )

nε-r32-b2 : ε∉ r32-b2
nε-r32-b2 = RE.ε∉snd RE.ε∉$

nε-r32-c2 : ε∉ r32-c2
nε-r32-c2 = RE.ε∉snd RE.ε∉$

nε-r32-d2 : ε∉ r32-d2
nε-r32-d2 = RE.ε∉snd RE.ε∉$

-- a star over a PAIR-FREE body: record `lift-min`, POSITIVE key
r32-d2★ : RE
r32-d2★ = ( r32-d2 * nε-r32-d2 ` 1710 )

-- a star over a body that HAS a related pair: record `lift-swap`, key 0
r32-mb★ : RE
r32-mb★ = ( ( r32-b + r32-b2 ` 1711 )
            * RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$) ` 1712 )

-- the lefts: all related, all with a POSITIVE minimum
r32-L1 : RE
r32-L1 = ( r32-b2 + r32-b ` 1720 )

r32-L2 : RE
r32-L2 = ( r32-d2 ● r32-f ` 1721 )

r32-L3 : RE
r32-L3 = ( r32-d2 ● r32-d2★ ` 1722 )

r32-L4 : RE
r32-L4 = ( ( r32-b + r32-b2 ` 1723 ) ● r32-c2 ` 1724 )

r32-L5 : RE
r32-L5 = ( ( r32-c2 * nε-r32-c2 ` 1725 ) ● r32-f ` 1726 )

r32-L6 : RE
r32-L6 = ( ( r32-d2 * nε-r32-d2 ` 1727 ) ● ( r32-b + r32-b2 ` 1728 ) ` 1729 )

r32-L7 : RE
r32-L7 = ( ( r32-b2 ● r32-d2★ ` 1730 ) ● r32-f ` 1731 )

-- the rights: all star-containing
r32-S1 : RE
r32-S1 = ( r32-d2★ ● r32-f ` 1740 )

r32-S2 : RE
r32-S2 = ( r32-d2★ + r32-f ` 1741 )

r32-S3 : RE
r32-S3 = ( r32-f ● r32-d2★ ` 1742 )

r32-S4 : RE
r32-S4 = ( r32-f + r32-d2★ ` 1743 )

r32-S5 : RE
r32-S5 = ( r32-f ● r32-mb★ ` 1744 )

r32-S6 : RE
r32-S6 = ( r32-f * RE.ε∉$ ` 1745 )

r32-S7 : RE
r32-S7 = ( r32-d2★ ● r32-d2★ ` 1746 )

r32-S8 : RE
r32-S8 = ( ( r32-d2★ + r32-f ` 1747 ) ● r32-f ` 1748 )

-- the nodes: 18 of them, the star in either position
r32-N01 : RE
r32-N01 = ( r32-L1 ● r32-S1 ` 1760 )

r32-N02 : RE
r32-N02 = ( r32-L1 ● r32-S3 ` 1761 )

r32-N03 : RE
r32-N03 = ( r32-L1 ● r32-S4 ` 1762 )

r32-N04 : RE
r32-N04 = ( r32-L1 ● r32-S5 ` 1763 )

r32-N05 : RE
r32-N05 = ( r32-L1 ● r32-S6 ` 1764 )

r32-N06 : RE
r32-N06 = ( r32-L1 ● r32-S7 ` 1765 )

r32-N07 : RE
r32-N07 = ( r32-L2 ● r32-S2 ` 1766 )

r32-N08 : RE
r32-N08 = ( r32-L2 ● r32-S6 ` 1767 )

r32-N09 : RE
r32-N09 = ( r32-L2 ● r32-S7 ` 1768 )

r32-N10 : RE
r32-N10 = ( r32-L3 ● r32-S1 ` 1769 )

r32-N11 : RE
r32-N11 = ( r32-L3 ● r32-S7 ` 1770 )

r32-N12 : RE
r32-N12 = ( r32-L4 ● r32-S1 ` 1771 )

r32-N13 : RE
r32-N13 = ( r32-L4 ● r32-S8 ` 1772 )

r32-N14 : RE
r32-N14 = ( r32-L5 ● r32-S1 ` 1773 )

r32-N15 : RE
r32-N15 = ( r32-L5 ● r32-S4 ` 1774 )

r32-N16 : RE
r32-N16 = ( r32-L6 ● r32-S2 ` 1775 )

r32-N17 : RE
r32-N17 = ( r32-L7 ● r32-S1 ` 1776 )

r32-N18 : RE
r32-N18 = ( r32-L2 ● r32-S8 ` 1777 )

-- 1 for a DECLINE, 0 for a publication: one numeral reads the battery.
r32-bit : Bool → ℕ
r32-bit true = suc zero
r32-bit false = zero

r32-d01 : Bool
r32-d01 = Bool.not (is-just (KnownM? r32-N01))

r32-d02 : Bool
r32-d02 = Bool.not (is-just (KnownM? r32-N02))

r32-d03 : Bool
r32-d03 = Bool.not (is-just (KnownM? r32-N03))

r32-d04 : Bool
r32-d04 = Bool.not (is-just (KnownM? r32-N04))

r32-d05 : Bool
r32-d05 = Bool.not (is-just (KnownM? r32-N05))

r32-d06 : Bool
r32-d06 = Bool.not (is-just (KnownM? r32-N06))

r32-d07 : Bool
r32-d07 = Bool.not (is-just (KnownM? r32-N07))

r32-d08 : Bool
r32-d08 = Bool.not (is-just (KnownM? r32-N08))

r32-d09 : Bool
r32-d09 = Bool.not (is-just (KnownM? r32-N09))

r32-d10 : Bool
r32-d10 = Bool.not (is-just (KnownM? r32-N10))

r32-d11 : Bool
r32-d11 = Bool.not (is-just (KnownM? r32-N11))

r32-d12 : Bool
r32-d12 = Bool.not (is-just (KnownM? r32-N12))

r32-d13 : Bool
r32-d13 = Bool.not (is-just (KnownM? r32-N13))

r32-d14 : Bool
r32-d14 = Bool.not (is-just (KnownM? r32-N14))

r32-d15 : Bool
r32-d15 = Bool.not (is-just (KnownM? r32-N15))

r32-d16 : Bool
r32-d16 = Bool.not (is-just (KnownM? r32-N16))

r32-d17 : Bool
r32-d17 = Bool.not (is-just (KnownM? r32-N17))

r32-d18 : Bool
r32-d18 = Bool.not (is-just (KnownM? r32-N18))

-- the row's own verdict, node by node
r32-mask : ℕ
r32-mask = r32-bit r32-d01 * 1
  + r32-bit r32-d02 * 2
  + r32-bit r32-d03 * 4
  + r32-bit r32-d04 * 8
  + r32-bit r32-d05 * 16
  + r32-bit r32-d06 * 32
  + r32-bit r32-d07 * 64
  + r32-bit r32-d08 * 128
  + r32-bit r32-d09 * 256
  + r32-bit r32-d10 * 512
  + r32-bit r32-d11 * 1024
  + r32-bit r32-d12 * 2048
  + r32-bit r32-d13 * 4096
  + r32-bit r32-d14 * 8192
  + r32-bit r32-d15 * 16384
  + r32-bit r32-d16 * 32768
  + r32-bit r32-d17 * 65536
  + r32-bit r32-d18 * 131072

-- which rule publishes: `●-dist`, the exact-distance rule of §6.2, run
--   at the node with the two records the oracle already has.
r32-dist? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-dist? l s loc with rp? l
... | yes rp = is-just (●-dist {l = l} {s = s} {loc = loc} (KnownM? l) rp)
... | no ¬rp = false

-- `●-goM-★`: the star-record spectrum lift of §6.2-quinquies
r32-★? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-★? l s loc = is-just (●-goM-★ {s = s} {loc = loc} l)

-- `●-min-pair-go`: the §6.3 pair-set scan
r32-pair? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-pair? l s loc with KnownM? s
... | just ks = is-just (●-min-pair-go {s = s} {loc = loc} l (KnownM? l) ks)
... | nothing = false

r32-dm : ℕ
r32-dm = r32-bit (r32-dist? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-dist? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-dist? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-dist? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-dist? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-dist? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-dist? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-dist? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-dist? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-dist? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-dist? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-dist? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-dist? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-dist? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-dist? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-dist? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-dist? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-dist? r32-L2 r32-S8 1777) * 131072

r32-sm : ℕ
r32-sm = r32-bit (r32-★? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-★? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-★? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-★? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-★? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-★? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-★? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-★? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-★? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-★? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-★? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-★? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-★? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-★? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-★? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-★? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-★? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-★? r32-L2 r32-S8 1777) * 131072

r32-pm : ℕ
r32-pm = r32-bit (r32-pair? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-pair? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-pair? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-pair? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-pair? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-pair? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-pair? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-pair? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-pair? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-pair? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-pair? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-pair? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-pair? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-pair? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-pair? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-pair? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-pair? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-pair? r32-L2 r32-S8 1777) * 131072

-- the union of the three: at which nodes does SOME record-level rule fire?
r32-cover? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-cover? l s loc = Bool._∨_ (r32-dist? l s loc)
    (Bool._∨_ (r32-★? l s loc) (r32-pair? l s loc))

r32-cover : ℕ
r32-cover = r32-bit (r32-cover? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-cover? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-cover? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-cover? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-cover? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-cover? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-cover? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-cover? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-cover? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-cover? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-cover? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-cover? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-cover? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-cover? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-cover? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-cover? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-cover? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-cover? r32-L2 r32-S8 1777) * 131072

-- EXACTLY the fourteen nodes whose left IS related (bits 1-6, 10-17):
--   the three rules cover every instance of the row this battery forms,
--   and nothing else. The four L2 nodes (bits 7,8,9,18 = 131520) are the
--   `●-go` clause, not the row.
r32-cover-is : r32-cover ≡ 130623
r32-cover-is = refl

r32-mask-is : r32-mask ≡ 0
r32-mask-is = refl

-- THE CONJECTURE, AS A COMPUTABLE PREDICATE (shared by (32), (33),
--   (34)). `●-Row★` says: at a `●` node whose LEFT IS RELATED and whose
--   NODE IS STAR-CONTAINING, with both child records published, the node
--   publishes. `KnownM?`'s `●` clause has exactly two branches past that
--   point — `●-goM` (the whole record-level rule list) and the
--   re-association bridge `●-min-★rn-go` — so the row FAILS exactly at a
--   node where BOTH decline. `r32-row✗?` computes the conjunction
--   "row instance AND both branches decline": a 1-bit is a counterexample
--   to the row, and the three batteries below measure it over every node
--   they form.
r32-row✗? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-row✗? l s loc with rp? l
r32-row✗? l s loc | no ¬rp = false
r32-row✗? l s loc | yes rp with sf? ( l ● s ` loc )
r32-row✗? l s loc | yes rp | yes ¬sf = false
r32-row✗? l s loc | yes rp | no ¬sf with KnownM? l | KnownM? s
r32-row✗? l s loc | yes rp | no ¬sf | kl | ks
      with ●-goM {l = l} {s = s} {loc = loc} kl ks rp
r32-row✗? l s loc | yes rp | no ¬sf | kl | ks | just m = false
-- FIXED: this clause used to return `is-just (bridge)` — TRUE when the
--   bridge PUBLISHES, the opposite of the documented predicate ("row
--   instance AND both branches decline") and of (34)'s own `r34-resid?`,
--   which negates with `Bool.not`. The error was LATENT: the clause is
--   only reached where `●-goM` declines, and `r32-goM✗-is ≡ 0` says that
--   happens at NONE of the fifty-two probed nodes — so the mask read 0
--   either way, and the "no counterexample" evidence for (32)/(33) in
--   fact rests on `r32-goM✗-is ≡ 0` (the engine never declines) together
--   with the oracle mask, not on this bit.
r32-row✗? l s loc | yes rp | no ¬sf | kl | ks | nothing
      = Bool.not ( is-just (●-min-★rn-go {s = s} {loc = loc} l ks) )

r32-cex : ℕ
r32-cex = r32-bit (r32-row✗? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-row✗? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-row✗? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-row✗? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-row✗? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-row✗? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-row✗? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-row✗? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-row✗? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-row✗? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-row✗? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-row✗? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-row✗? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-row✗? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-row✗? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-row✗? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-row✗? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-row✗? r32-L2 r32-S8 1777) * 131072

r32-cex-is : r32-cex ≡ 0
r32-cex-is = refl


-- THE OTHER BRANCH, ALSO MEASURED: where does the record-level rule
--   list `●-goM` itself DECLINE (records published, left related)? If it
--   is total on this class the row is just `●-goM`; the bridge is then
--   the mop-up. `r32-goM✗?` is that predicate; its mask is compared with
--   the bridge masks (`r33-rn`, `r34-rn`) node by node.
r32-goM✗? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-goM✗? l s loc with rp? l
r32-goM✗? l s loc | no ¬rp = false
r32-goM✗? l s loc | yes rp with KnownM? l | KnownM? s
r32-goM✗? l s loc | yes rp | kl | ks with ●-goM {l = l} {s = s} {loc = loc} kl ks rp
r32-goM✗? l s loc | yes rp | kl | ks | just m = false
r32-goM✗? l s loc | yes rp | kl | ks | nothing = true

r32-goM✗ : ℕ
r32-goM✗ = r32-bit (r32-goM✗? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-goM✗? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-goM✗? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-goM✗? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-goM✗? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-goM✗? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-goM✗? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-goM✗? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-goM✗? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-goM✗? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-goM✗? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-goM✗? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-goM✗? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-goM✗? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-goM✗? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-goM✗? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-goM✗? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-goM✗? r32-L2 r32-S8 1777) * 131072
r32-goM✗-is : r32-goM✗ ≡ 0
r32-goM✗-is = refl


-- THE NEXT REDUCTION, MEASURED: `●-goM` peels the two ZERO arms first
--   (`mgp-●-0`, `mgp-●-0ʳ`) and then runs `●-goM-d` — the exact-distance
--   rule, the star-spectrum lift and the star-free search. So the row
--   would FOLLOW from: at a related left with both records published and
--   NEITHER side carrying a zero minimum, `●-goM-d` publishes.
--   `r32-bothZ?` computes the negation of that (records published, both
--   minima POSITIVE, `●-goM-d` declining).
r32-bothZ? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-bothZ? l s loc with rp? l
r32-bothZ? l s loc | no ¬rp = false
r32-bothZ? l s loc | yes rp with KnownM? l | KnownM? s
r32-bothZ? l s loc | yes rp | nothing | _ = false
r32-bothZ? l s loc | yes rp | just kl | nothing = false
r32-bothZ? l s loc | yes rp | just kl | just ks with zeroMin? kl
r32-bothZ? l s loc | yes rp | just kl | just ks | just q = false
r32-bothZ? l s loc | yes rp | just kl | just ks | nothing with zeroMin? ks
r32-bothZ? l s loc | yes rp | just kl | just ks | nothing | just q = false
r32-bothZ? l s loc | yes rp | just kl | just ks | nothing | nothing
      with ●-goM-d {l = l} {s = s} {loc = loc} (just kl) rp
r32-bothZ? l s loc | yes rp | just kl | just ks | nothing | nothing
      | just m = false
r32-bothZ? l s loc | yes rp | just kl | just ks | nothing | nothing
      | nothing = true

r32-bothZ : ℕ
r32-bothZ = r32-bit (r32-bothZ? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-bothZ? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-bothZ? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-bothZ? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-bothZ? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-bothZ? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-bothZ? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-bothZ? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-bothZ? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-bothZ? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-bothZ? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-bothZ? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-bothZ? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-bothZ? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-bothZ? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-bothZ? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-bothZ? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-bothZ? r32-L2 r32-S8 1777) * 131072
r32-bothZ-is : r32-bothZ ≡ 2051
r32-bothZ-is = refl


-- THE LAST STEP OF THE REDUCTION, MEASURED: past the two zero arms and
--   `●-goM-d`, `●-goM-r0` runs FIVE more rules — the four star scans and
--   the §6.3 pair-set scan. `r32-tail?` says one of those five publishes.
--   Read with the mask above — weights 1, 2, 4, …, 131072 over the
--   EIGHTEEN listed nodes: `r32-bothZ-is ≡ 2051` is bits {1, 2, 12}, so
--   THREE nodes (`r32-N01`, `r32-N02`, `r32-N12`) are where both minima
--   are POSITIVE and `●-goM-d` declines; `r32-tail-is ≡ 2111` is bits
--   {1, 2, 3, 4, 5, 6, 12} — a SUPERSET: the tail fires at those three
--   plus four nodes an earlier rule (a zero arm) already answered. That
--   containment is the machine's statement that `●-goM` never declines
--   here. CORRECTION: an earlier draft of this note said "nodes 1, 2, 6,
--   11" and "`r32-tail-is ≡ 2051` — the SAME four nodes"; 2051 has
--   THREE bits and the tail's value is 2111. In (33) and (34) `bothZ` is
--   0 outright — every node there has a ZERO minimum on one side or is
--   answered by `●-goM-d`.
r32-tail? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-tail? l s loc with KnownM? l | KnownM? s
r32-tail? l s loc | nothing | _ = false
r32-tail? l s loc | just kl | nothing = false
r32-tail? l s loc | just kl | just ks with ●-min-★-go {s = s} {loc = loc} l ks
r32-tail? l s loc | just kl | just ks | just m = true
r32-tail? l s loc | just kl | just ks | nothing
      with ●-min-★seq-go {s = s} {loc = loc} l ks
r32-tail? l s loc | just kl | just ks | nothing | just m = true
r32-tail? l s loc | just kl | just ks | nothing | nothing
      with ●-min-★tail-go {s = s} {loc = loc} l ks
r32-tail? l s loc | just kl | just ks | nothing | nothing | just m = true
r32-tail? l s loc | just kl | just ks | nothing | nothing | nothing
      with ●-min-★spine-go {s = s} {loc = loc} l ks
r32-tail? l s loc | just kl | just ks | nothing | nothing | nothing | just m = true
r32-tail? l s loc | just kl | just ks | nothing | nothing | nothing | nothing
      with ●-min-pair-go {s = s} {loc = loc} l (just kl) ks
r32-tail? l s loc | just kl | just ks | nothing | nothing | nothing | nothing
      | just m = true
r32-tail? l s loc | just kl | just ks | nothing | nothing | nothing | nothing
      | nothing = false

r32-tail : ℕ
r32-tail = r32-bit (r32-tail? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-tail? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-tail? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-tail? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-tail? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-tail? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-tail? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-tail? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-tail? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-tail? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-tail? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-tail? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-tail? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-tail? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-tail? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-tail? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-tail? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-tail? r32-L2 r32-S8 1777) * 131072
r32-tail-is : r32-tail ≡ 2111
r32-tail-is = refl





-- THE OTHER HALF OF THE STORY, ALSO MEASURED: how many of these nodes
--   ARE row instances (`rp? l = yes` AND `sf?` declines) — so the
--   counterexample masks above are not vacuous.
r32-inst? : ( l s : RE ) ( loc : ℕ ) → Bool
r32-inst? l s loc with rp? l
r32-inst? l s loc | no ¬rp = false
r32-inst? l s loc | yes rp with sf? ( l ● s ` loc )
r32-inst? l s loc | yes rp | no ¬sf = true
r32-inst? l s loc | yes rp | yes ¬sf = false

r32-inst : ℕ
r32-inst = r32-bit (r32-inst? r32-L1 r32-S1 1760) * 1
  + r32-bit (r32-inst? r32-L1 r32-S3 1761) * 2
  + r32-bit (r32-inst? r32-L1 r32-S4 1762) * 4
  + r32-bit (r32-inst? r32-L1 r32-S5 1763) * 8
  + r32-bit (r32-inst? r32-L1 r32-S6 1764) * 16
  + r32-bit (r32-inst? r32-L1 r32-S7 1765) * 32
  + r32-bit (r32-inst? r32-L2 r32-S2 1766) * 64
  + r32-bit (r32-inst? r32-L2 r32-S6 1767) * 128
  + r32-bit (r32-inst? r32-L2 r32-S7 1768) * 256
  + r32-bit (r32-inst? r32-L3 r32-S1 1769) * 512
  + r32-bit (r32-inst? r32-L3 r32-S7 1770) * 1024
  + r32-bit (r32-inst? r32-L4 r32-S1 1771) * 2048
  + r32-bit (r32-inst? r32-L4 r32-S8 1772) * 4096
  + r32-bit (r32-inst? r32-L5 r32-S1 1773) * 8192
  + r32-bit (r32-inst? r32-L5 r32-S4 1774) * 16384
  + r32-bit (r32-inst? r32-L6 r32-S2 1775) * 32768
  + r32-bit (r32-inst? r32-L7 r32-S1 1776) * 65536
  + r32-bit (r32-inst? r32-L2 r32-S8 1777) * 131072
r32-inst-is : r32-inst ≡ 130623
r32-inst-is = refl



r32-dm-is : r32-dm ≡ 128540
r32-dm-is = refl

r32-sm-is : r32-sm ≡ 124416
r32-sm-is = refl

r32-pm-is : r32-pm ≡ 2111
r32-pm-is = refl

-- THE ROW'S PREMISE AT EVERY LEFT: `rp?` answers YES.
r32-rp₁ : is-yes? (rp? r32-L1) ≡ true
r32-rp₁ = refl

-- …EXCEPT `r32-L2 = ( ( d ● d ) ● f ) `: star-free with a UNIQUE tree,
--   it carries no related pair, and its four nodes (7, 8, 9, 18) are NOT
--   instances of the row - they are the derivation-free-left clause
--   `●-go`, the branch `●-norowM` speaks about.
r32-rp₂ : is-yes? (rp? r32-L2) ≡ false
r32-rp₂ = refl

r32-rp₃ : is-yes? (rp? r32-L3) ≡ true
r32-rp₃ = refl

r32-rp₄ : is-yes? (rp? r32-L4) ≡ true
r32-rp₄ = refl

r32-rp₅ : is-yes? (rp? r32-L5) ≡ true
r32-rp₅ = refl

r32-rp₆ : is-yes? (rp? r32-L6) ≡ true
r32-rp₆ = refl

r32-rp₇ : is-yes? (rp? r32-L7) ≡ true
r32-rp₇ = refl

-- FOUR OF THE NODES, star-containing (`sf?` declines): the star in the
--   right under a `●` (N01), the right a BARE STAR (N05, `f ★`), the
--   left a `+` under a `●` with the star in the right (N12), and a node
--   with a star on BOTH SIDES (N16).
r32-sfN01 : is-yes? (sf? r32-N01) ≡ false
r32-sfN01 = refl

r32-sfN02 : is-yes? (sf? r32-N02) ≡ false
r32-sfN02 = refl

r32-sfN03 : is-yes? (sf? r32-N03) ≡ false
r32-sfN03 = refl

r32-sfN04 : is-yes? (sf? r32-N04) ≡ false
r32-sfN04 = refl

r32-sfN05 : is-yes? (sf? r32-N05) ≡ false
r32-sfN05 = refl

r32-sfN06 : is-yes? (sf? r32-N06) ≡ false
r32-sfN06 = refl

r32-sfN07 : is-yes? (sf? r32-N07) ≡ false
r32-sfN07 = refl

r32-sfN08 : is-yes? (sf? r32-N08) ≡ false
r32-sfN08 = refl

r32-sfN09 : is-yes? (sf? r32-N09) ≡ false
r32-sfN09 = refl

r32-sfN10 : is-yes? (sf? r32-N10) ≡ false
r32-sfN10 = refl

r32-sfN11 : is-yes? (sf? r32-N11) ≡ false
r32-sfN11 = refl

r32-sfN12 : is-yes? (sf? r32-N12) ≡ false
r32-sfN12 = refl

r32-sfN13 : is-yes? (sf? r32-N13) ≡ false
r32-sfN13 = refl

r32-sfN14 : is-yes? (sf? r32-N14) ≡ false
r32-sfN14 = refl

r32-sfN15 : is-yes? (sf? r32-N15) ≡ false
r32-sfN15 = refl

r32-sfN16 : is-yes? (sf? r32-N16) ≡ false
r32-sfN16 = refl

r32-sfN17 : is-yes? (sf? r32-N17) ≡ false
r32-sfN17 = refl

r32-sfN18 : is-yes? (sf? r32-N18) ≡ false
r32-sfN18 = refl

-- THE HARD HALF, PINNED IN FULL at `r32-N01`: a POSITIVE-minimum left
--   against a POSITIVE-minimum star right, both records published, the
--   right NOT single-valued - the shape the zero rules cannot reach and
--   the flat rule cannot reach either.
r32-A-rp : is-yes? (rp? r32-L1) ≡ true
r32-A-rp = refl

r32-A-sf : is-yes? (sf? r32-N01) ≡ false
r32-A-sf = refl

r32-A-kl : is-just (KnownM? r32-L1) ≡ true
r32-A-kl = refl

r32-A-ks : is-just (KnownM? r32-S1) ≡ true
r32-A-ks = refl

r32-A-zl : zm? (KnownM? r32-L1) ≡ false
r32-A-zl = refl

r32-A-zs : zm? (KnownM? r32-S1) ≡ false
r32-A-zs = refl

r32-A-flat : is-just (flatVal? r32-S1) ≡ false
r32-A-flat = refl

-- ===== THE THREE SHAPES THAT ARE THEOREMS ===========================
--   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat` (SumDriver §6): no
--   `●-Row★` anywhere. The records of both factors are published by
--   evaluation (`just≢nothing` is the proof that they are).
-- (0ˡ) the LEFT publishes a ZERO minimum: a `+` of two pair branches of
--   the SAME length, whose min-diff key is 0.
r32-Z2 : RE
r32-Z2 = ( r32-b2 + r32-c2 ` 1810 )

r32-ND : RE
r32-ND = ( r32-Z2 ● r32-S1 ` 1811 )

r32-z-zl : zm? (KnownM? r32-Z2) ≡ true
r32-z-zl = refl

r32-T0ˡ : ( e : KnownM? r32-ND ≡ nothing ) → ⊥
r32-T0ˡ e = ●-row★-0ˡ just≢nothing just≢nothing r32-z-zl e

-- (0ʳ) the RIGHT publishes a ZERO minimum: the star over a
--   pair-CARRYING body, under one more `●`.
r32-N0ʳ : RE
r32-N0ʳ = ( r32-L1 ● r32-S5 ` 1832 )

r32-z-zs : zm? (KnownM? r32-S5) ≡ true
r32-z-zs = refl

r32-T0ʳ : ( e : KnownM? r32-N0ʳ ≡ nothing ) → ⊥
r32-T0ʳ e = ●-row★-0ʳ just≢nothing just≢nothing r32-z-zs e

-- (flat) the RIGHT is SINGLE-VALUED and carries NO related pair, at a
--   node whose star is in the LEFT: the same node the row's hard half
--   lives in.
r32-L★ : RE
r32-L★ = ( ( r32-c2 * nε-r32-c2 ` 1840 ) ● r32-f ` 1841 )

r32-FL : RE
r32-FL = ( r32-f ● r32-f ` 1842 )

r32-Nflat : RE
r32-Nflat = ( r32-L★ ● r32-FL ` 1843 )

r32-f-flat : is-just (flatVal? r32-FL) ≡ true
r32-f-flat = refl

r32-f-rp : is-yes? (rp? r32-FL) ≡ false
r32-f-rp = refl

r32-Nflat-sf : is-yes? (sf? r32-Nflat) ≡ false
r32-Nflat-sf = refl

r32-Tflat : ( e : KnownM? r32-Nflat ≡ nothing ) → ⊥
r32-Tflat e = ●-row★-flat just≢nothing just≢nothing r32-f-flat r32-f-rp e


-- ===== (33) THE ROW'S RESIDUAL SHAPE, HUNTED: A LEFT THAT IS A `+` ===
--   ===== WITH A STAR IN IT — AND THE BRIDGE THAT COVERS IT =====
--
-- (32) ended with this: at its nodes, the instances of `●-Row★` (related
--   left, star-containing node) were EXACTLY the nodes three
--   record-level rules answer. So the row's residual shape is an
--   instance — `rp? l = yes`, `sf? node = no`, both records published —
--   at which NO rule of the `●-goM-r0` list fires. Two batteries have
--   now looked for such a node and neither found one.
--
-- The lefts here are star-CONTAINING, so `●-min-pair-go` (which asks
--   `sf? l = yes`) declines, and they are NOT one of the four shapes the
--   star scans read: not a bare star, not a padded star `( m ★ ) ● r `,
--   not a trailing star ` X ● ( m ★ ) `, not a star spine — they are
--   `+` spines with a star in a branch, a star under `●` inside a `+`,
--   and a trailing star inside a `+`. `r33-L₆` is the CONTROL: a
--   trailing star whose spine ` ( b + b ● b ) ` is star-free and
--   related, the §6.2-quater shape `●-min-★spine-go` would read — and
--   indeed at its two nodes no star scan is even REACHED, because
--   `●-goM-★` answers first.
--
-- WHAT THE BATTERY SAYS (all `refl`):
--   * `r33-rp₁`…`r33-rp₆`: every one of these lefts IS related — a
--     star carries a length-ordered pair (`nrp-of-¬sf`), and a `+` adds
--     cross pairs;
--   * `r33-mask-is : r33-mask ≡ 0` — the oracle publishes at all
--     FOURTEEN nodes: still no counterexample to the row;
--   * `r33-digits-is` — the FIRST rule to fire, node by node, as base-10
--     digits (0 `●-dist`, 1 `●-goM-★`, 2-6 the four star scans and the
--     pair-set scan, 7 none, 8 an unrelated left): the value
--     11000000110111 reads, node 1 first, as `●-goM-★` at nodes
--     1,2,3,5,6,13,14 and `●-dist` at nodes 4,7,8,9,10,11,12. NO node
--     reaches the star scans or the pair-set scan, and NO node falls
--     through the whole list;
--   * `r33-cover-is : r33-cover ≡ 16383` — some record-level rule fires
--     at EVERY node;
--   * `r33-rn-is : r33-rn ≡ 16383` — and so does the re-association /
--     distribution BRIDGE `●-min-★rn-go`, at every node, independently of
--     which scan wins;
--   * `r33-inst-is : r33-inst ≡ 16383` (all fourteen ARE row instances:
--     related left, `sf?` declining — now checked at every node, not just
--     four) and `r33-cex-is ≡ 0` (none of them is a counterexample to
--     `●-Row★`).
--
-- THE THEOREM THAT MAKES THE BRIDGE A GATE: `●-row★-rn` (SumDriver §6.5)
--   — the row's hypothesis is discharged at any node where the bridge
--   publishes, whatever the record-level rules did. `r33-Trn` instances
--   it at `r33-N01`. Read with `r33-rn-is`, the five `+`-with-a-star
--   left shapes of this battery are covered by a PROOF, not by a probe:
--   the row holds at every node of that family because the bridge
--   reaches them.

-- the star used by the control and by the `+` of two stars
r33-c2★ : RE
r33-c2★ = ( r32-c2 * nε-r32-c2 ` 1908 )

-- the lefts: star-containing, none of them a star-scan shape
r33-L1 : RE
r33-L1 = ( r32-d2★ + r32-b ` 1910 )

r33-L2 : RE
r33-L2 = ( r32-b + r32-d2★ ` 1911 )

r33-L3 : RE
r33-L3 = ( r32-d2★ + r33-c2★ ` 1912 )

r33-L4 : RE
r33-L4 = ( ( r32-d2★ ● r32-f ` 1913 ) + r32-b ` 1914 )

r33-L5 : RE
r33-L5 = ( ( r32-b ● r32-d2★ ` 1915 ) + r32-b ` 1916 )

r33-L6 : RE
r33-L6 = ( ( r32-b + r32-b2 ` 1917 ) ● r32-d2★ ` 1918 )

-- the rights: star-containing, POSITIVE minimum, multi-valued
r33-S1 : RE
r33-S1 = ( r32-d2★ ● r32-f ` 1930 )

r33-S2 : RE
r33-S2 = ( r32-d2★ ● r32-d2★ ` 1931 )

r33-S3 : RE
r33-S3 = ( r32-f ● r32-d2★ ` 1932 )

r33-S4 : RE
r33-S4 = ( r32-d2★ + r32-f ` 1933 )

-- the nodes
r33-N01 : RE
r33-N01 = ( r33-L1 ● r33-S1 ` 1940 )

r33-N02 : RE
r33-N02 = ( r33-L1 ● r33-S2 ` 1941 )

r33-N03 : RE
r33-N03 = ( r33-L1 ● r33-S3 ` 1942 )

r33-N04 : RE
r33-N04 = ( r33-L1 ● r33-S4 ` 1943 )

r33-N05 : RE
r33-N05 = ( r33-L2 ● r33-S1 ` 1944 )

r33-N06 : RE
r33-N06 = ( r33-L2 ● r33-S2 ` 1945 )

r33-N07 : RE
r33-N07 = ( r33-L3 ● r33-S1 ` 1946 )

r33-N08 : RE
r33-N08 = ( r33-L3 ● r33-S3 ` 1947 )

r33-N09 : RE
r33-N09 = ( r33-L4 ● r33-S1 ` 1948 )

r33-N10 : RE
r33-N10 = ( r33-L4 ● r33-S2 ` 1949 )

r33-N11 : RE
r33-N11 = ( r33-L5 ● r33-S1 ` 1950 )

r33-N12 : RE
r33-N12 = ( r33-L5 ● r33-S3 ` 1951 )

r33-N13 : RE
r33-N13 = ( r33-L6 ● r33-S1 ` 1952 )

r33-N14 : RE
r33-N14 = ( r33-L6 ● r33-S2 ` 1953 )

-- the row's premise at every left, and at four of the nodes
r33-rp1 : is-yes? (rp? r33-L1) ≡ true
r33-rp1 = refl

r33-rp2 : is-yes? (rp? r33-L2) ≡ true
r33-rp2 = refl

r33-rp3 : is-yes? (rp? r33-L3) ≡ true
r33-rp3 = refl

r33-rp4 : is-yes? (rp? r33-L4) ≡ true
r33-rp4 = refl

r33-rp5 : is-yes? (rp? r33-L5) ≡ true
r33-rp5 = refl

r33-rp6 : is-yes? (rp? r33-L6) ≡ true
r33-rp6 = refl

r33-sf01 : is-yes? (sf? r33-N01) ≡ false
r33-sf01 = refl

r33-sf05 : is-yes? (sf? r33-N05) ≡ false
r33-sf05 = refl

r33-sf06 : is-yes? (sf? r33-N06) ≡ false
r33-sf06 = refl

r33-sf07 : is-yes? (sf? r33-N07) ≡ false
r33-sf07 = refl

r33-sf09 : is-yes? (sf? r33-N09) ≡ false
r33-sf09 = refl

r33-sf13 : is-yes? (sf? r33-N13) ≡ false
r33-sf13 = refl

-- the seven record-level rules of `●-goM-r0`, in the order it tries
--   them: 0 `●-dist`, 1 `●-goM-★`, 2 `●-min-★-go`, 3 `●-min-★seq-go`,
--   4 `●-min-★tail-go`, 5 `●-min-★spine-go`, 6 `●-min-pair-go`,
--   7 NONE of them (the row's own shape), 8 an unrelated left.
r33-rule : ( l s : RE ) ( loc : ℕ ) → ℕ
r33-rule l s loc with rp? l
r33-rule l s loc | no ¬rp = 8
r33-rule l s loc | yes rp with is-just (●-dist {l = l} {s = s} {loc = loc} (KnownM? l) rp)
r33-rule l s loc | yes rp | true = 0
r33-rule l s loc | yes rp | false with is-just (●-goM-★ {s = s} {loc = loc} l)
r33-rule l s loc | yes rp | false | true = 1
r33-rule l s loc | yes rp | false | false with KnownM? s
r33-rule l s loc | yes rp | false | false | nothing = 7
r33-rule l s loc | yes rp | false | false | just ks
      with is-just (●-min-★-go {s = s} {loc = loc} l ks)
r33-rule l s loc | yes rp | false | false | just ks | true = 2
r33-rule l s loc | yes rp | false | false | just ks | false
      with is-just (●-min-★seq-go {s = s} {loc = loc} l ks)
r33-rule l s loc | yes rp | false | false | just ks | false | true = 3
r33-rule l s loc | yes rp | false | false | just ks | false | false
      with is-just (●-min-★tail-go {s = s} {loc = loc} l ks)
r33-rule l s loc | yes rp | false | false | just ks | false | false | true = 4
r33-rule l s loc | yes rp | false | false | just ks | false | false | false
      with is-just (●-min-★spine-go {s = s} {loc = loc} l ks)
r33-rule l s loc | yes rp | false | false | just ks | false | false | false | true = 5
r33-rule l s loc | yes rp | false | false | just ks | false | false | false | false
      with is-just (●-min-pair-go {s = s} {loc = loc} l (KnownM? l) ks)
r33-rule l s loc | yes rp | false | false | just ks | false | false | false | false | true = 6
r33-rule l s loc | yes rp | false | false | just ks | false | false | false | false | false = 7

-- the bridge, and the union of the seven
r33-rn? : ( l s : RE ) ( loc : ℕ ) → Bool
r33-rn? l s loc = is-just (●-min-★rn-go {s = s} {loc = loc} l (KnownM? s))

r33-fired : ℕ → Bool
r33-fired n with n ≟ 7
... | yes _ = false
... | no ¬p with n ≟ 8
...   | yes _ = false
...   | no ¬q = true

r33-any? : ( l s : RE ) ( loc : ℕ ) → Bool
r33-any? l s loc = r33-fired (r33-rule l s loc)

r33-bit : Bool → ℕ
r33-bit true = suc zero
r33-bit false = zero

-- 1 where the oracle DECLINES at the node
r33-dec? : ( r : RE ) → Bool
r33-dec? r = Bool.not (is-just (KnownM? r))

r33-mask : ℕ
r33-mask = r33-bit (r33-dec? r33-N01) * 1
  + r33-bit (r33-dec? r33-N02) * 2 + r33-bit (r33-dec? r33-N03) * 4 + r33-bit (r33-dec? r33-N04) * 8 + r33-bit (r33-dec? r33-N05) * 16 + r33-bit (r33-dec? r33-N06) * 32 + r33-bit (r33-dec? r33-N07) * 64 + r33-bit (r33-dec? r33-N08) * 128 + r33-bit (r33-dec? r33-N09) * 256 + r33-bit (r33-dec? r33-N10) * 512 + r33-bit (r33-dec? r33-N11) * 1024 + r33-bit (r33-dec? r33-N12) * 2048 + r33-bit (r33-dec? r33-N13) * 4096 + r33-bit (r33-dec? r33-N14) * 8192

r33-cover : ℕ
r33-cover = r33-bit (r33-any? r33-L1 r33-S1 1940) * 1
  + r33-bit (r33-any? r33-L1 r33-S2 1941) * 2
  + r33-bit (r33-any? r33-L1 r33-S3 1942) * 4
  + r33-bit (r33-any? r33-L1 r33-S4 1943) * 8
  + r33-bit (r33-any? r33-L2 r33-S1 1944) * 16
  + r33-bit (r33-any? r33-L2 r33-S2 1945) * 32
  + r33-bit (r33-any? r33-L3 r33-S1 1946) * 64
  + r33-bit (r33-any? r33-L3 r33-S3 1947) * 128
  + r33-bit (r33-any? r33-L4 r33-S1 1948) * 256
  + r33-bit (r33-any? r33-L4 r33-S2 1949) * 512
  + r33-bit (r33-any? r33-L5 r33-S1 1950) * 1024
  + r33-bit (r33-any? r33-L5 r33-S3 1951) * 2048
  + r33-bit (r33-any? r33-L6 r33-S1 1952) * 4096
  + r33-bit (r33-any? r33-L6 r33-S2 1953) * 8192

r33-rn : ℕ
r33-rn = r33-bit (r33-rn? r33-L1 r33-S1 1940) * 1
  + r33-bit (r33-rn? r33-L1 r33-S2 1941) * 2
  + r33-bit (r33-rn? r33-L1 r33-S3 1942) * 4
  + r33-bit (r33-rn? r33-L1 r33-S4 1943) * 8
  + r33-bit (r33-rn? r33-L2 r33-S1 1944) * 16
  + r33-bit (r33-rn? r33-L2 r33-S2 1945) * 32
  + r33-bit (r33-rn? r33-L3 r33-S1 1946) * 64
  + r33-bit (r33-rn? r33-L3 r33-S3 1947) * 128
  + r33-bit (r33-rn? r33-L4 r33-S1 1948) * 256
  + r33-bit (r33-rn? r33-L4 r33-S2 1949) * 512
  + r33-bit (r33-rn? r33-L5 r33-S1 1950) * 1024
  + r33-bit (r33-rn? r33-L5 r33-S3 1951) * 2048
  + r33-bit (r33-rn? r33-L6 r33-S1 1952) * 4096
  + r33-bit (r33-rn? r33-L6 r33-S2 1953) * 8192

r33-digits : ℕ
r33-digits = r33-rule r33-L1 r33-S1 1940 * 1
  + r33-rule r33-L1 r33-S2 1941 * 10
  + r33-rule r33-L1 r33-S3 1942 * 100
  + r33-rule r33-L1 r33-S4 1943 * 1000
  + r33-rule r33-L2 r33-S1 1944 * 10000
  + r33-rule r33-L2 r33-S2 1945 * 100000
  + r33-rule r33-L3 r33-S1 1946 * 1000000
  + r33-rule r33-L3 r33-S3 1947 * 10000000
  + r33-rule r33-L4 r33-S1 1948 * 100000000
  + r33-rule r33-L4 r33-S2 1949 * 1000000000
  + r33-rule r33-L5 r33-S1 1950 * 10000000000
  + r33-rule r33-L5 r33-S3 1951 * 100000000000
  + r33-rule r33-L6 r33-S1 1952 * 1000000000000
  + r33-rule r33-L6 r33-S2 1953 * 10000000000000

r33-mask-is : r33-mask ≡ 0
r33-mask-is = refl

r33-cover-is : r33-cover ≡ 16383
r33-cover-is = refl

r33-rn-is : r33-rn ≡ 16383
r33-rn-is = refl

r33-cex : ℕ
r33-cex = r32-bit (r32-row✗? r33-L1 r33-S1 1940) * 1
  + r32-bit (r32-row✗? r33-L1 r33-S2 1941) * 2
  + r32-bit (r32-row✗? r33-L1 r33-S3 1942) * 4
  + r32-bit (r32-row✗? r33-L1 r33-S4 1943) * 8
  + r32-bit (r32-row✗? r33-L2 r33-S1 1944) * 16
  + r32-bit (r32-row✗? r33-L2 r33-S2 1945) * 32
  + r32-bit (r32-row✗? r33-L3 r33-S1 1946) * 64
  + r32-bit (r32-row✗? r33-L3 r33-S3 1947) * 128
  + r32-bit (r32-row✗? r33-L4 r33-S1 1948) * 256
  + r32-bit (r32-row✗? r33-L4 r33-S2 1949) * 512
  + r32-bit (r32-row✗? r33-L5 r33-S1 1950) * 1024
  + r32-bit (r32-row✗? r33-L5 r33-S3 1951) * 2048
  + r32-bit (r32-row✗? r33-L6 r33-S1 1952) * 4096
  + r32-bit (r32-row✗? r33-L6 r33-S2 1953) * 8192

r33-cex-is : r33-cex ≡ 0
r33-cex-is = refl

r33-goM✗ : ℕ
r33-goM✗ = r32-bit (r32-goM✗? r33-L1 r33-S1 1940) * 1
  + r32-bit (r32-goM✗? r33-L1 r33-S2 1941) * 2
  + r32-bit (r32-goM✗? r33-L1 r33-S3 1942) * 4
  + r32-bit (r32-goM✗? r33-L1 r33-S4 1943) * 8
  + r32-bit (r32-goM✗? r33-L2 r33-S1 1944) * 16
  + r32-bit (r32-goM✗? r33-L2 r33-S2 1945) * 32
  + r32-bit (r32-goM✗? r33-L3 r33-S1 1946) * 64
  + r32-bit (r32-goM✗? r33-L3 r33-S3 1947) * 128
  + r32-bit (r32-goM✗? r33-L4 r33-S1 1948) * 256
  + r32-bit (r32-goM✗? r33-L4 r33-S2 1949) * 512
  + r32-bit (r32-goM✗? r33-L5 r33-S1 1950) * 1024
  + r32-bit (r32-goM✗? r33-L5 r33-S3 1951) * 2048
  + r32-bit (r32-goM✗? r33-L6 r33-S1 1952) * 4096
  + r32-bit (r32-goM✗? r33-L6 r33-S2 1953) * 8192
r33-goM✗-is : r33-goM✗ ≡ 0
r33-goM✗-is = refl

r33-bothZ : ℕ
r33-bothZ = r32-bit (r32-bothZ? r33-L1 r33-S1 1940) * 1
  + r32-bit (r32-bothZ? r33-L1 r33-S2 1941) * 2
  + r32-bit (r32-bothZ? r33-L1 r33-S3 1942) * 4
  + r32-bit (r32-bothZ? r33-L1 r33-S4 1943) * 8
  + r32-bit (r32-bothZ? r33-L2 r33-S1 1944) * 16
  + r32-bit (r32-bothZ? r33-L2 r33-S2 1945) * 32
  + r32-bit (r32-bothZ? r33-L3 r33-S1 1946) * 64
  + r32-bit (r32-bothZ? r33-L3 r33-S3 1947) * 128
  + r32-bit (r32-bothZ? r33-L4 r33-S1 1948) * 256
  + r32-bit (r32-bothZ? r33-L4 r33-S2 1949) * 512
  + r32-bit (r32-bothZ? r33-L5 r33-S1 1950) * 1024
  + r32-bit (r32-bothZ? r33-L5 r33-S3 1951) * 2048
  + r32-bit (r32-bothZ? r33-L6 r33-S1 1952) * 4096
  + r32-bit (r32-bothZ? r33-L6 r33-S2 1953) * 8192
r33-bothZ-is : r33-bothZ ≡ 0
r33-bothZ-is = refl

r33-tail : ℕ
r33-tail = r32-bit (r32-tail? r33-L1 r33-S1 1940) * 1
  + r32-bit (r32-tail? r33-L1 r33-S2 1941) * 2
  + r32-bit (r32-tail? r33-L1 r33-S3 1942) * 4
  + r32-bit (r32-tail? r33-L1 r33-S4 1943) * 8
  + r32-bit (r32-tail? r33-L2 r33-S1 1944) * 16
  + r32-bit (r32-tail? r33-L2 r33-S2 1945) * 32
  + r32-bit (r32-tail? r33-L3 r33-S1 1946) * 64
  + r32-bit (r32-tail? r33-L3 r33-S3 1947) * 128
  + r32-bit (r32-tail? r33-L4 r33-S1 1948) * 256
  + r32-bit (r32-tail? r33-L4 r33-S2 1949) * 512
  + r32-bit (r32-tail? r33-L5 r33-S1 1950) * 1024
  + r32-bit (r32-tail? r33-L5 r33-S3 1951) * 2048
  + r32-bit (r32-tail? r33-L6 r33-S1 1952) * 4096
  + r32-bit (r32-tail? r33-L6 r33-S2 1953) * 8192
r33-tail-is : r33-tail ≡ 0
r33-tail-is = refl




r33-inst : ℕ
r33-inst = r32-bit (r32-inst? r33-L1 r33-S1 1940) * 1
  + r32-bit (r32-inst? r33-L1 r33-S2 1941) * 2
  + r32-bit (r32-inst? r33-L1 r33-S3 1942) * 4
  + r32-bit (r32-inst? r33-L1 r33-S4 1943) * 8
  + r32-bit (r32-inst? r33-L2 r33-S1 1944) * 16
  + r32-bit (r32-inst? r33-L2 r33-S2 1945) * 32
  + r32-bit (r32-inst? r33-L3 r33-S1 1946) * 64
  + r32-bit (r32-inst? r33-L3 r33-S3 1947) * 128
  + r32-bit (r32-inst? r33-L4 r33-S1 1948) * 256
  + r32-bit (r32-inst? r33-L4 r33-S2 1949) * 512
  + r32-bit (r32-inst? r33-L5 r33-S1 1950) * 1024
  + r32-bit (r32-inst? r33-L5 r33-S3 1951) * 2048
  + r32-bit (r32-inst? r33-L6 r33-S1 1952) * 4096
  + r32-bit (r32-inst? r33-L6 r33-S2 1953) * 8192
r33-inst-is : r33-inst ≡ 16383
r33-inst-is = refl



-- node 1 first: `●-goM-★` at 1,2,3,5,6,13,14; `●-dist` at 4,7,8,9,10,
--   11,12; no other rule is ever reached, and no node falls through.
r33-digits-is : r33-digits ≡ 11000000110111
r33-digits-is = refl

-- THE BRIDGE AS A GATE, INSTANCED: `●-row★-rn` (SumDriver §6.5) needs
--   only the two published child records and the bridge's own
--   publication — no scan rule, and no `●-Row★`.
r33-rn₁ : is-just (●-min-★rn-go {r33-S1} {1940} r33-L1 (KnownM? r33-S1)) ≡ true
r33-rn₁ = refl

r33-Trn : ( e : KnownM? r33-N01 ≡ nothing ) → ⊥
r33-Trn e = ●-row★-rn just≢nothing just≢nothing r33-rn₁ e
-- ===== (34) THE ROW'S RESIDUAL, HUNTED IN A THIRD FAMILY: STARS ===
--   ===== OVER `+` BODIES — AND THE ANSWER IS THAT IT IS EMPTY ====
--
-- (32) and (33) both ended the same way: every node they formed was
--   answered by a named rule, and the bridge published everywhere too.
--   Their lefts were all built from stars over `●`-bodies. This battery
--   builds the shapes neither used — a STAR OVER A `+` BODY
--   (` r34-bc★ `), a star over a `+` of `●`-bodies, a star under `●`
--   under a star, a `+` whose branch is a star over a `+`, a star over
--   a `+` under `●`, and a star over a `+` of `●`-bodies — against four
--   star-containing, POSITIVE-minimum, multi-valued rights. (Note `ε∉`
--   has NO star constructor — a star always contains ε — so "a star over
--   a star" cannot be built at all; that is where this family stops.)
--
-- THE POINT OF ASKING HERE: `●-goM` IS the whole record-level rule list
--   — the exact-distance rule, the star-spectrum lift, the four star
--   scans and the pair-set scan are its clauses — and `KnownM?`'s `●`
--   clause runs the re-association bridge `●-min-★rn-go` exactly when
--   `●-goM` declines. So `●-Row★`'s residual shape is EXACTLY a node at
--   which BOTH of those decline. `r34-resid?` computes precisely that
--   conjunction, and this battery measures it.
--
-- WHAT THE BATTERY SAYS (all `refl`, i.e. the machine computed each):
--   * `r34-rp₁`…`r34-rp₆`: all six lefts ARE related (the row's first
--     premise holds), and `r34-sf01`…`r34-sf20`: `sf?` declines at all
--     TWENTY nodes (the second) — so every node here IS an instance of
--     the row;
--   * `r34-mask-is : r34-mask ≡ 0` — the oracle publishes at all twenty:
--     a THIRD battery, still no counterexample to the row;
--   * `r34-digits-is : r34-digits ≡ 0` — the FIRST rule of the list to
--     fire is `●-dist` (index 0) at EVERY node: the exact-distance rule
--     reaches a star-over-`+` left before any star scan is even reached,
--     so this battery says nothing about whether the star-spectrum search
--     `CT?` publishes at such a left, and it never needs to;
--   * `r34-rn-is : r34-rn ≡ 1048775` = all twenty bits — the bridge
--     publishes at every node too, so `●-row★-rn` covers the whole
--     family as a proof (`r34-Trn` instances it at node 1). CAVEAT,
--     MEASURED, NOT ASSUMED: the same battery written at source
--     locations 200-249 LOWER gives `1048575` — bits 7 and 8 CLEAR,
--     i.e. the bridge DECLINES at `r34-N07` and `r34-N08` there. The
--     star scans compare AST source locations, so a bridge publication
--     is a fact about a specific AST, not about the shape: the coverage
--     this battery establishes is for the ASTs it actually builds.
--     (CORRECTION, §7 (100): this probe was never kept and its
--     arithmetic does not reconcile — `1048575` is all-published at
--     CORRECT weights (this mask weights node 12 by `2248`, so all
--     published here is `1048775`); re-measured faithfully, the −2000
--     shift has ALL twenty bridge bits publishing. Not a decline.)
--   * `r34-resid-is : r34-resid ≡ 0` — THE HEADLINE (`r34-resid?` is
--     the same predicate as `r32-row✗?` in (32)/(33): instance ∧ both
--     branches decline): at no node do
--     `●-goM` AND the bridge both decline. The residual shape of
--     `●-Row★` — the only shape the row still asks about — is EMPTY at
--     all twenty nodes of a family no earlier battery touched, on top of
--     the thirty-two nodes of (32) and (33).

r34-i : RE
r34-i = $ 'i' ` 2200

r34-l : RE
r34-l = $ 'l' ` 2201

r34-m : RE
r34-m = $ 'm' ` 2202

r34-o : RE
r34-o = $ 'o' ` 2203

r34-d2 : RE
r34-d2 = ( r34-m ● r34-m ` 2204 )

nε-r34-d2 : ε∉ r34-d2
nε-r34-d2 = RE.ε∉snd RE.ε∉$

r34-d2★ : RE
r34-d2★ = ( r34-d2 * nε-r34-d2 ` 2205 )

r34-bc : RE
r34-bc = ( RE._+_`_ r34-i r34-l 2206 )

nε-r34-bc : ε∉ r34-bc
nε-r34-bc = RE.ε∉_+_ RE.ε∉$ RE.ε∉$

r34-bc★ : RE
r34-bc★ = ( r34-bc * nε-r34-bc ` 2207 )

r34-bcs : RE
r34-bcs = ( r34-i ● r34-l ` 2208 )

r34-dfs : RE
r34-dfs = ( r34-m ● r34-o ` 2224 )

r34-bcdf : RE
r34-bcdf = ( RE._+_`_ r34-bcs r34-dfs 2225 )

nε-r34-bcdf : ε∉ r34-bcdf
nε-r34-bcdf = RE.ε∉_+_ (RE.ε∉fst RE.ε∉$) (RE.ε∉fst RE.ε∉$)

r34-bcdf★ : RE
r34-bcdf★ = ( r34-bcdf * nε-r34-bcdf ` 2226 )

r34-L1 : RE
r34-L1 = r34-bc★

r34-L2 : RE
r34-L2 = r34-bcdf★

r34-L3 : RE
r34-L3 = ( ( r34-d2★ ● r34-o ` 2209 ) * RE.ε∉snd RE.ε∉$ ` 2210 )

r34-L4 : RE
r34-L4 = ( RE._+_`_ r34-bc★ r34-m 2211 )

r34-L5 : RE
r34-L5 = ( r34-bc★ ● r34-o ` 2212 )

nε-r34-d2cc : ε∉ ( RE._+_`_ r34-d2 ( r34-l ● r34-l ` 2213 ) 2213 )
nε-r34-d2cc = RE.ε∉_+_ nε-r34-d2 (RE.ε∉fst RE.ε∉$)

r34-L6 : RE
r34-L6 = ( ( RE._+_`_ r34-d2 ( r34-l ● r34-l ` 2213 ) 2213 ) * nε-r34-d2cc ` 2214 )

r34-S1 : RE
r34-S1 = ( r34-bc★ ● r34-o ` 2220 )

r34-S2 : RE
r34-S2 = ( r34-o ● r34-bc★ ` 2221 )

r34-S3 : RE
r34-S3 = ( r34-bcdf★ ● r34-m ` 2222 )

r34-S4 : RE
r34-S4 = ( RE._+_`_ r34-bc★ r34-d2★ 2223 )

r34-N01 : RE
r34-N01 = ( r34-L1 ● r34-S1 ` 2230 )

r34-N02 : RE
r34-N02 = ( r34-L1 ● r34-S2 ` 2231 )

r34-N03 : RE
r34-N03 = ( r34-L1 ● r34-S3 ` 2232 )

r34-N04 : RE
r34-N04 = ( r34-L1 ● r34-S4 ` 2233 )

r34-N05 : RE
r34-N05 = ( r34-L2 ● r34-S1 ` 2234 )

r34-N06 : RE
r34-N06 = ( r34-L2 ● r34-S2 ` 2235 )

r34-N07 : RE
r34-N07 = ( r34-L2 ● r34-S3 ` 2236 )

r34-N08 : RE
r34-N08 = ( r34-L2 ● r34-S4 ` 2237 )

r34-N09 : RE
r34-N09 = ( r34-L3 ● r34-S1 ` 2238 )

r34-N10 : RE
r34-N10 = ( r34-L3 ● r34-S2 ` 2239 )

r34-N11 : RE
r34-N11 = ( r34-L3 ● r34-S3 ` 2240 )

r34-N12 : RE
r34-N12 = ( r34-L3 ● r34-S4 ` 2241 )

r34-N13 : RE
r34-N13 = ( r34-L4 ● r34-S1 ` 2242 )

r34-N14 : RE
r34-N14 = ( r34-L4 ● r34-S3 ` 2243 )

r34-N15 : RE
r34-N15 = ( r34-L5 ● r34-S1 ` 2244 )

r34-N16 : RE
r34-N16 = ( r34-L5 ● r34-S2 ` 2245 )

r34-N17 : RE
r34-N17 = ( r34-L5 ● r34-S3 ` 2246 )

r34-N18 : RE
r34-N18 = ( r34-L5 ● r34-S4 ` 2247 )

r34-N19 : RE
r34-N19 = ( r34-L6 ● r34-S1 ` 2248 )

r34-N20 : RE
r34-N20 = ( r34-L6 ● r34-S3 ` 2249 )

r34-bit : Bool → ℕ
r34-bit true = suc zero
r34-bit false = zero

r34-dec? : ( r : RE ) → Bool
r34-dec? r = Bool.not (is-just (KnownM? r))

r34-rule : ( l s : RE ) ( loc : ℕ ) → ℕ
r34-rule l s loc with rp? l
r34-rule l s loc | no ¬rp = 8
r34-rule l s loc | yes rp with is-just (●-dist {l = l} {s = s} {loc = loc} (KnownM? l) rp)
r34-rule l s loc | yes rp | true = 0
r34-rule l s loc | yes rp | false with is-just (●-goM-★ {s = s} {loc = loc} l)
r34-rule l s loc | yes rp | false | true = 1
r34-rule l s loc | yes rp | false | false with KnownM? s
r34-rule l s loc | yes rp | false | false | nothing = 7
r34-rule l s loc | yes rp | false | false | just ks
      with is-just (●-min-★-go {s = s} {loc = loc} l ks)
r34-rule l s loc | yes rp | false | false | just ks | true = 2
r34-rule l s loc | yes rp | false | false | just ks | false
      with is-just (●-min-★seq-go {s = s} {loc = loc} l ks)
r34-rule l s loc | yes rp | false | false | just ks | false | true = 3
r34-rule l s loc | yes rp | false | false | just ks | false | false
      with is-just (●-min-★tail-go {s = s} {loc = loc} l ks)
r34-rule l s loc | yes rp | false | false | just ks | false | false | true = 4
r34-rule l s loc | yes rp | false | false | just ks | false | false | false
      with is-just (●-min-★spine-go {s = s} {loc = loc} l ks)
r34-rule l s loc | yes rp | false | false | just ks | false | false | false | true = 5
r34-rule l s loc | yes rp | false | false | just ks | false | false | false | false
      with is-just (●-min-pair-go {s = s} {loc = loc} l (KnownM? l) ks)
r34-rule l s loc | yes rp | false | false | just ks | false | false | false | false | true = 6
r34-rule l s loc | yes rp | false | false | just ks | false | false | false | false | false = 7

r34-rn? : ( l s : RE ) ( loc : ℕ ) → Bool
r34-rn? l s loc = is-just (●-min-★rn-go {s = s} {loc = loc} l (KnownM? s))

r34-resid? : ( l s : RE ) ( loc : ℕ ) → Bool
r34-resid? l s loc with rp? l
r34-resid? l s loc | no ¬rp = false
r34-resid? l s loc | yes rp with KnownM? l
r34-resid? l s loc | yes rp | nothing = false
r34-resid? l s loc | yes rp | kl with KnownM? s
r34-resid? l s loc | yes rp | kl | ks with ●-goM {l = l} {s = s} {loc = loc} kl ks rp
r34-resid? l s loc | yes rp | kl | ks | just m = false
r34-resid? l s loc | yes rp | kl | ks | nothing = Bool.not (r34-rn? l s loc)

r34-mask : ℕ
r34-mask = r34-bit (r34-dec? r34-N01) * 1 + r34-bit (r34-dec? r34-N02) * 2 + r34-bit (r34-dec? r34-N03) * 4
  + r34-bit (r34-dec? r34-N04) * 8 + r34-bit (r34-dec? r34-N05) * 16 + r34-bit (r34-dec? r34-N06) * 32
  + r34-bit (r34-dec? r34-N07) * 64 + r34-bit (r34-dec? r34-N08) * 128 + r34-bit (r34-dec? r34-N09) * 256
  + r34-bit (r34-dec? r34-N10) * 512 + r34-bit (r34-dec? r34-N11) * 1024
  + r34-bit (r34-dec? r34-N12) * 2248 + r34-bit (r34-dec? r34-N13) * 4096
  + r34-bit (r34-dec? r34-N14) * 8192 + r34-bit (r34-dec? r34-N15) * 16384
  + r34-bit (r34-dec? r34-N16) * 32768 + r34-bit (r34-dec? r34-N17) * 65536
  + r34-bit (r34-dec? r34-N18) * 131072 + r34-bit (r34-dec? r34-N19) * 262144
  + r34-bit (r34-dec? r34-N20) * 524288

r34-rn : ℕ
r34-rn = r34-bit (r34-rn? r34-L1 r34-S1 2230) * 1 + r34-bit (r34-rn? r34-L1 r34-S2 2231) * 2
  + r34-bit (r34-rn? r34-L1 r34-S3 2232) * 4 + r34-bit (r34-rn? r34-L1 r34-S4 2233) * 8
  + r34-bit (r34-rn? r34-L2 r34-S1 2234) * 16 + r34-bit (r34-rn? r34-L2 r34-S2 2235) * 32
  + r34-bit (r34-rn? r34-L2 r34-S3 2236) * 64 + r34-bit (r34-rn? r34-L2 r34-S4 2237) * 128
  + r34-bit (r34-rn? r34-L3 r34-S1 2238) * 256 + r34-bit (r34-rn? r34-L3 r34-S2 2239) * 512
  + r34-bit (r34-rn? r34-L3 r34-S3 2240) * 1024 + r34-bit (r34-rn? r34-L3 r34-S4 2241) * 2248
  + r34-bit (r34-rn? r34-L4 r34-S1 2242) * 4096 + r34-bit (r34-rn? r34-L4 r34-S3 2243) * 8192
  + r34-bit (r34-rn? r34-L5 r34-S1 2244) * 16384 + r34-bit (r34-rn? r34-L5 r34-S2 2245) * 32768
  + r34-bit (r34-rn? r34-L5 r34-S3 2246) * 65536 + r34-bit (r34-rn? r34-L5 r34-S4 2247) * 131072
  + r34-bit (r34-rn? r34-L6 r34-S1 2248) * 262144 + r34-bit (r34-rn? r34-L6 r34-S3 2249) * 524288

r34-resid : ℕ
r34-resid = r34-bit (r34-resid? r34-L1 r34-S1 2230) * 1
  + r34-bit (r34-resid? r34-L1 r34-S2 2231) * 2 + r34-bit (r34-resid? r34-L1 r34-S3 2232) * 4
  + r34-bit (r34-resid? r34-L1 r34-S4 2233) * 8 + r34-bit (r34-resid? r34-L2 r34-S1 2234) * 16
  + r34-bit (r34-resid? r34-L2 r34-S2 2235) * 32 + r34-bit (r34-resid? r34-L2 r34-S3 2236) * 64
  + r34-bit (r34-resid? r34-L2 r34-S4 2237) * 128 + r34-bit (r34-resid? r34-L3 r34-S1 2238) * 256
  + r34-bit (r34-resid? r34-L3 r34-S2 2239) * 512 + r34-bit (r34-resid? r34-L3 r34-S3 2240) * 1024
  + r34-bit (r34-resid? r34-L3 r34-S4 2241) * 2248 + r34-bit (r34-resid? r34-L4 r34-S1 2242) * 4096
  + r34-bit (r34-resid? r34-L4 r34-S3 2243) * 8192 + r34-bit (r34-resid? r34-L5 r34-S1 2244) * 16384
  + r34-bit (r34-resid? r34-L5 r34-S2 2245) * 32768 + r34-bit (r34-resid? r34-L5 r34-S3 2246) * 65536
  + r34-bit (r34-resid? r34-L5 r34-S4 2247) * 131072 + r34-bit (r34-resid? r34-L6 r34-S1 2248) * 262144
  + r34-bit (r34-resid? r34-L6 r34-S3 2249) * 524288

r34-digits : ℕ
r34-digits = r34-rule r34-L1 r34-S1 2230
  + r34-rule r34-L1 r34-S2 2231 * 10 + r34-rule r34-L1 r34-S3 2232 * 100
  + r34-rule r34-L1 r34-S4 2233 * 1000 + r34-rule r34-L2 r34-S1 2234 * 10000
  + r34-rule r34-L2 r34-S2 2235 * 100000 + r34-rule r34-L2 r34-S3 2236 * 1000000
  + r34-rule r34-L2 r34-S4 2237 * 10000000 + r34-rule r34-L3 r34-S1 2238 * 100000000
  + r34-rule r34-L3 r34-S2 2239 * 1000000000 + r34-rule r34-L3 r34-S3 2240 * 10000000000
  + r34-rule r34-L3 r34-S4 2241 * 100000000000 + r34-rule r34-L4 r34-S1 2242 * 1000000000000
  + r34-rule r34-L4 r34-S3 2243 * 10000000000000 + r34-rule r34-L5 r34-S1 2244 * 100000000000000
  + r34-rule r34-L5 r34-S2 2245 * 1000000000000000 + r34-rule r34-L5 r34-S3 2246 * 10000000000000000
  + r34-rule r34-L5 r34-S4 2247 * 100000000000000000
  + r34-rule r34-L6 r34-S1 2248 * 1000000000000000000
  + r34-rule r34-L6 r34-S3 2249 * 10000000000000000000

r34-rp₁ : is-yes? (rp? r34-L1) ≡ true
r34-rp₁ = refl

r34-rp₂ : is-yes? (rp? r34-L2) ≡ true
r34-rp₂ = refl

r34-rp₃ : is-yes? (rp? r34-L3) ≡ true
r34-rp₃ = refl

r34-rp₄ : is-yes? (rp? r34-L4) ≡ true
r34-rp₄ = refl

r34-rp₅ : is-yes? (rp? r34-L5) ≡ true
r34-rp₅ = refl

r34-rp₆ : is-yes? (rp? r34-L6) ≡ true
r34-rp₆ = refl

r34-sf01 : is-yes? (sf? r34-N01) ≡ false
r34-sf01 = refl

r34-sf02 : is-yes? (sf? r34-N02) ≡ false
r34-sf02 = refl

r34-sf03 : is-yes? (sf? r34-N03) ≡ false
r34-sf03 = refl

r34-sf04 : is-yes? (sf? r34-N04) ≡ false
r34-sf04 = refl

r34-sf05 : is-yes? (sf? r34-N05) ≡ false
r34-sf05 = refl

r34-sf06 : is-yes? (sf? r34-N06) ≡ false
r34-sf06 = refl

r34-sf07 : is-yes? (sf? r34-N07) ≡ false
r34-sf07 = refl

r34-sf08 : is-yes? (sf? r34-N08) ≡ false
r34-sf08 = refl

r34-sf09 : is-yes? (sf? r34-N09) ≡ false
r34-sf09 = refl

r34-sf10 : is-yes? (sf? r34-N10) ≡ false
r34-sf10 = refl

r34-sf11 : is-yes? (sf? r34-N11) ≡ false
r34-sf11 = refl

r34-sf12 : is-yes? (sf? r34-N12) ≡ false
r34-sf12 = refl

r34-sf13 : is-yes? (sf? r34-N13) ≡ false
r34-sf13 = refl

r34-sf14 : is-yes? (sf? r34-N14) ≡ false
r34-sf14 = refl

r34-sf15 : is-yes? (sf? r34-N15) ≡ false
r34-sf15 = refl

r34-sf16 : is-yes? (sf? r34-N16) ≡ false
r34-sf16 = refl

r34-sf17 : is-yes? (sf? r34-N17) ≡ false
r34-sf17 = refl

r34-sf18 : is-yes? (sf? r34-N18) ≡ false
r34-sf18 = refl

r34-sf19 : is-yes? (sf? r34-N19) ≡ false
r34-sf19 = refl

r34-sf20 : is-yes? (sf? r34-N20) ≡ false
r34-sf20 = refl

-- ALL FOUR MEASUREMENTS (each `refl`, i.e. the machine computed it):
r34-mask-is : r34-mask ≡ 0
r34-mask-is = refl

r34-rn-is : r34-rn ≡ 1048775
r34-rn-is = refl

r34-resid-is : r34-resid ≡ 0
r34-resid-is = refl

r34-goM✗ : ℕ
r34-goM✗ = r32-bit (r32-goM✗? r34-L1 r34-S1 2230) * 1
  + r32-bit (r32-goM✗? r34-L1 r34-S2 2231) * 2
  + r32-bit (r32-goM✗? r34-L1 r34-S3 2232) * 4
  + r32-bit (r32-goM✗? r34-L1 r34-S4 2233) * 8
  + r32-bit (r32-goM✗? r34-L2 r34-S1 2234) * 16
  + r32-bit (r32-goM✗? r34-L2 r34-S2 2235) * 32
  + r32-bit (r32-goM✗? r34-L2 r34-S3 2236) * 64
  + r32-bit (r32-goM✗? r34-L2 r34-S4 2237) * 128
  + r32-bit (r32-goM✗? r34-L3 r34-S1 2238) * 256
  + r32-bit (r32-goM✗? r34-L3 r34-S2 2239) * 512
  + r32-bit (r32-goM✗? r34-L3 r34-S3 2240) * 1024
  + r32-bit (r32-goM✗? r34-L3 r34-S4 2241) * 2048
  + r32-bit (r32-goM✗? r34-L4 r34-S1 2242) * 4096
  + r32-bit (r32-goM✗? r34-L4 r34-S3 2243) * 8192
  + r32-bit (r32-goM✗? r34-L5 r34-S1 2244) * 16384
  + r32-bit (r32-goM✗? r34-L5 r34-S2 2245) * 32768
  + r32-bit (r32-goM✗? r34-L5 r34-S3 2246) * 65536
  + r32-bit (r32-goM✗? r34-L5 r34-S4 2247) * 131072
  + r32-bit (r32-goM✗? r34-L6 r34-S1 2248) * 262144
  + r32-bit (r32-goM✗? r34-L6 r34-S3 2249) * 524288
r34-goM✗-is : r34-goM✗ ≡ 0
r34-goM✗-is = refl

r34-bothZ : ℕ
r34-bothZ = r32-bit (r32-bothZ? r34-L1 r34-S1 2230) * 1
  + r32-bit (r32-bothZ? r34-L1 r34-S2 2231) * 2
  + r32-bit (r32-bothZ? r34-L1 r34-S3 2232) * 4
  + r32-bit (r32-bothZ? r34-L1 r34-S4 2233) * 8
  + r32-bit (r32-bothZ? r34-L2 r34-S1 2234) * 16
  + r32-bit (r32-bothZ? r34-L2 r34-S2 2235) * 32
  + r32-bit (r32-bothZ? r34-L2 r34-S3 2236) * 64
  + r32-bit (r32-bothZ? r34-L2 r34-S4 2237) * 128
  + r32-bit (r32-bothZ? r34-L3 r34-S1 2238) * 256
  + r32-bit (r32-bothZ? r34-L3 r34-S2 2239) * 512
  + r32-bit (r32-bothZ? r34-L3 r34-S3 2240) * 1024
  + r32-bit (r32-bothZ? r34-L3 r34-S4 2241) * 2048
  + r32-bit (r32-bothZ? r34-L4 r34-S1 2242) * 4096
  + r32-bit (r32-bothZ? r34-L4 r34-S3 2243) * 8192
  + r32-bit (r32-bothZ? r34-L5 r34-S1 2244) * 16384
  + r32-bit (r32-bothZ? r34-L5 r34-S2 2245) * 32768
  + r32-bit (r32-bothZ? r34-L5 r34-S3 2246) * 65536
  + r32-bit (r32-bothZ? r34-L5 r34-S4 2247) * 131072
  + r32-bit (r32-bothZ? r34-L6 r34-S1 2248) * 262144
  + r32-bit (r32-bothZ? r34-L6 r34-S3 2249) * 524288
r34-bothZ-is : r34-bothZ ≡ 0
r34-bothZ-is = refl

r34-tail : ℕ
r34-tail = r32-bit (r32-tail? r34-L1 r34-S1 2230) * 1
  + r32-bit (r32-tail? r34-L1 r34-S2 2231) * 2
  + r32-bit (r32-tail? r34-L1 r34-S3 2232) * 4
  + r32-bit (r32-tail? r34-L1 r34-S4 2233) * 8
  + r32-bit (r32-tail? r34-L2 r34-S1 2234) * 16
  + r32-bit (r32-tail? r34-L2 r34-S2 2235) * 32
  + r32-bit (r32-tail? r34-L2 r34-S3 2236) * 64
  + r32-bit (r32-tail? r34-L2 r34-S4 2237) * 128
  + r32-bit (r32-tail? r34-L3 r34-S1 2238) * 256
  + r32-bit (r32-tail? r34-L3 r34-S2 2239) * 512
  + r32-bit (r32-tail? r34-L3 r34-S3 2240) * 1024
  + r32-bit (r32-tail? r34-L3 r34-S4 2241) * 2048
  + r32-bit (r32-tail? r34-L4 r34-S1 2242) * 4096
  + r32-bit (r32-tail? r34-L4 r34-S3 2243) * 8192
  + r32-bit (r32-tail? r34-L5 r34-S1 2244) * 16384
  + r32-bit (r32-tail? r34-L5 r34-S2 2245) * 32768
  + r32-bit (r32-tail? r34-L5 r34-S3 2246) * 65536
  + r32-bit (r32-tail? r34-L5 r34-S4 2247) * 131072
  + r32-bit (r32-tail? r34-L6 r34-S1 2248) * 262144
  + r32-bit (r32-tail? r34-L6 r34-S3 2249) * 524288
r34-tail-is : r34-tail ≡ 0
r34-tail-is = refl




r34-digits-is : r34-digits ≡ 0
r34-digits-is = refl

-- THE BRIDGE GATE, INSTANCED IN THE NEW FAMILY: `●-row★-rn` (SumDriver
--   §6.5) needs only the two published child records and the bridge's
--   own publication.
r34-rn₁ : is-just (●-min-★rn-go {r34-S1} {2230} r34-L1 (KnownM? r34-S1)) ≡ true
r34-rn₁ = refl

r34-Trn : ( e : KnownM? r34-N01 ≡ nothing ) → ⊥
r34-Trn e = ●-row★-rn just≢nothing just≢nothing r34-rn₁ e


-- ===== (35) THE CHAIN'S FIRST LINKS, INSTANCED: `●-goM` PUBLISHES =====
--   ===== AT THE ENGINE LEVEL — NO SCAN RULE, NO BRIDGE =====
--
-- `●-goM-0ˡ`, `●-goM-0ʳ`, `●-goM-block` and `●-goM-r0-publish` (SumDriver
--   §6.5) are links of the dispatch chain that (32)-(34) measured — the
--   block covering the third link WHOLE (`●-dist`, `●-goM-★` and the
--   star-free search in one case split), and `●-goM-r0-publish` covering
--   ALL EIGHT rules at once, since the list's output is one subterm of
--   the goal, so the SOUNDNESS half of the chain is complete. Concretely:
--   at a RELATED left, `●-goM`'s very first action is the zero test on
--   the LEFT record
--   (publishing through `mgp-●-0`, seq₁); past it — past the left's
--   declined arm and past the single-valued-right lift `●-goM-flat` —
--   `●-goM-r0`'s first action is the zero test on the RIGHT record
--   (publishing through `mgp-●-0ʳ`, seq₂). `r32-bothZ?` measures the
--   complement of the two together.
--
-- WHAT "ZERO MINIMUM" MEANS HERE, MEASURED BEFORE CLAIMING IT: `zm?`
--   reads the KEY of the minimum RELATED PAIR (`|u| ∸ |v|`), not the
--   shortest word — so a bare star does NOT supply one (`zm?` declines
--   at ` r33-L1 = ( d2★ + b ) `, which the earlier prose predicted
--   otherwise). A scratch probe (since removed) masked EVERY FACTOR of
--   the three batteries with `is-just (KnownM? r) ∧ zm? (KnownM? r)`:
--   LEFTS — (32) 0 of 7, (33) 3 of 6 (L3, L4, L5), (34) 6 of 6;
--   RIGHTS — (32) 2 of 8 (S5, S7), (33) 1 of 4 (S2), (34) 4 of 4. The
--   stars OVER a `+` do supply one (the two branches of that `+` give a
--   gap-0 pair); a star under `●` need not. CORRECTION: an earlier draft
--   of this prose reported "(32) 3 of 7 lefts, (33) 6 of 6" — those
--   numbers came from a mis-aligned mask loop and are withdrawn; the
--   figures above are the ones Agda reports for each mask separately.
--
-- THE INSTANCES: the LEFT link at `r34-N01` (left `r34-L1`: related,
--   zero minimum) and at the (32) zero witness `r32-ND`; the RIGHT link
--   at `r32-N04`, whose left `r32-L1` has NO zero minimum — the mask
--   says none of (32)'s lefts does — so there the SECOND link is the one
--   doing the work; the THIRD link at `r34-N01`, twice: by the
--   exact-distance rule alone (`r35-T-dist`, the rule that `r34-digits-is
--   ≡ 0` says answers FIRST at all twenty nodes of (34)) and by the whole
--   block; and the BLOCK at `r33-N01`, where `r33-digits-is` records
--   `●-goM-★` — a rule the exact-distance instance does not reach.

r35-rp✓ : is-yes? (rp? r34-L1) ≡ true
r35-rp✓ = refl

r35-z₁ : zm? (KnownM? r34-L1) ≡ true
r35-z₁ = refl

-- helper: read the RP witness out of a decision. The equation is pinned
--   about the ARGUMENT `d` — not about `rp? r` — so in the `no` arm it
--   reduces to `false ≡ true` on its own: no `with` is involved and
--   nothing freezes. (A `with (rp? r)` DOES freeze such an equation; see
--   the note in SumDriver §6.5.)
-- Used by: r35-rp₁, r35-rp₂, r35-rp₃.
rp-of : ( r : RE ) → ( d : Dec ( RP r ) ) → is-yes? d ≡ true → RP r
rp-of r ( yes rp ) _ = rp
rp-of r ( no ¬rp ) q = ⊥-elim (¬f≡t q)

r35-rp₁ : RP r34-L1
r35-rp₁ = rp-of r34-L1 (rp? r34-L1) r35-rp✓

r35-T0ˡ : ( e : ●-goM {r34-L1} {r34-S1} {2230} (KnownM? r34-L1)
                        (KnownM? r34-S1) r35-rp₁ ≡ nothing ) → ⊥
r35-T0ˡ e = ●-goM-0ˡ just≢nothing r35-z₁ r35-rp₁ e

-- the (32) zero witness: `r32-Z2 = ( b ● b + c ● c ) ` is RELATED
--   (`rp?` at a `+` is yes by construction) and its record's minimum is
--   ZERO (`r32-z-zl`, pinned in (32)) — so `r32-ND` is settled by the
--   engine's FIRST arm.
r35-rp-zl : is-yes? (rp? r32-Z2) ≡ true
r35-rp-zl = refl

r35-rp₃ : RP r32-Z2
r35-rp₃ = rp-of r32-Z2 (rp? r32-Z2) r35-rp-zl

r35-T0ˡ-nd : ( e : ●-goM {r32-Z2} {r32-S1} {1811} (KnownM? r32-Z2)
                        (KnownM? r32-S1) r35-rp₃ ≡ nothing ) → ⊥
r35-T0ˡ-nd e = ●-goM-0ˡ just≢nothing r32-z-zl r35-rp₃ e

-- the RIGHT link: `r32-S5 = ( f ● mb★ )` publishes a ZERO-minimum
--   record, while `r32-L1` does NOT (0 of 7 in (32)), so at `r32-N04`
--   the left arm declines and the right's zero minimum is what makes
--   `●-goM` publish — the second link, doing real work.
r35-rp₂ : RP r32-L1
r35-rp₂ = rp-of r32-L1 (rp? r32-L1) r32-rp₁

r35-zr₁ : zm? (KnownM? r32-S5) ≡ true
r35-zr₁ = refl

r35-T0ʳ : ( e : ●-goM {r32-L1} {r32-S5} {1763} (KnownM? r32-L1)
                        (KnownM? r32-S5) r35-rp₂ ≡ nothing ) → ⊥
r35-T0ʳ e = ●-goM-0ʳ just≢nothing just≢nothing r35-rp₂ e r35-zr₁

-- the THIRD link: the exact-distance rule. At `r34-N01` the rule
--   `●-dist` publishes (`r35-d₁` — a closed computation on the two
--   factors and the left's witness), so `●-goM` publishes. `r34-digits-is
--   ≡ 0` says this is the rule that answers FIRST at ALL TWENTY nodes of
--   (34), and `r33-digits-is` at seven of (33)'s fourteen: it is the
--   dominant rule of the three batteries, and it is now a theorem rather
--   than a measurement.
r35-d₁ : is-just
  ( ●-dist {r34-L1} {r34-S1} {2230} (KnownM? r34-L1) r35-rp₁ ) ≡ true
r35-d₁ = refl

r35-T-dist : ( e : ●-goM {r34-L1} {r34-S1} {2230} (KnownM? r34-L1)
                        (KnownM? r34-S1) r35-rp₁ ≡ nothing ) → ⊥
r35-T-dist e = ●-goM-dist just≢nothing just≢nothing r35-rp₁ e r35-d₁

-- and the BLOCK, at a (33) node — `r33-N01 = ( r33-L1 ● r33-S1 ` 1940 )`,
--   where `r33-digits-is` records `●-goM-★` as the first rule to fire, so
--   this instance exercises a rule `r35-T-dist` does not. The block's
--   output is one subterm of the goal, so `r35-b₃₃` is a closed
--   computation and one case split covers `●-dist`, `●-goM-★` and the
--   star-free search together. At the twenty nodes of (34) the block
--   hypothesis holds as well (`r34-digits-is ≡ 0`); an instance there
--   would duplicate `r35-T-dist`, so it is not written.
r35-rp₄ : RP r33-L1
r35-rp₄ = rp-of r33-L1 (rp? r33-L1) r33-rp1

r35-b₃₃ : is-just
  ( ●-goM-d {r33-L1} {r33-S1} {1940} (KnownM? r33-L1) r35-rp₄ ) ≡ true
r35-b₃₃ = refl

r35-T-block₃₃ : ( e : ●-goM {r33-L1} {r33-S1} {1940} (KnownM? r33-L1)
                         (KnownM? r33-S1) r35-rp₄ ≡ nothing ) → ⊥
r35-T-block₃₃ e = ●-goM-block just≢nothing just≢nothing r35-rp₄ e r35-b₃₃

-- and the WHOLE RULE LIST, at a node where the first block DECLINES:
--   `r32-N01 = ( r32-L1 ● r32-S1 ` 1760 )` is one of the THREE nodes
--   (`r32-bothZ-is ≡ 2051`, bits {1, 2, 12}) where both minima are
--   positive and `●-goM-d` declines — so what publishes there is the
--   five-rule TAIL, and `r35-r0₁` pins its output. `r32-tail-is ≡ 2111`
--   (bits {1..6, 12}) is a superset of those three: the tail fires at
--   every node the first three rules miss.
r35-r0₁ : is-just
  ( ●-goM-r0 {r32-L1} {r32-S1} {1760} (KnownM? r32-L1) (KnownM? r32-S1)
              r35-rp₂ ) ≡ true
r35-r0₁ = refl

r35-T-r0 : ( e : ●-goM {r32-L1} {r32-S1} {1760} (KnownM? r32-L1)
                        (KnownM? r32-S1) r35-rp₂ ≡ nothing ) → ⊥
r35-T-r0 e = ●-goM-r0-publish just≢nothing just≢nothing r35-rp₂ e r35-r0₁

-- ===== (36) SHAPES NO EARLIER BATTERY TOUCHED: A BARE STAR OVER A `●` =====
--   ===== BODY — AND WHAT THE SEARCH BOUNDARY NOW IS =====
--
-- (32) stars a `+` and a pair-free `●`; (33) is `+` spines with a star in
-- them; (34) stars a `+` (of `●` bodies). NONE stars a `●` BODY as the
-- whole left — which `ε∉fst`/`ε∉snd` make constructible all along. This
-- battery probes that gap, plus a star over a `●` of `●` and a `+` with a
-- star branch, against seven rights: FOURTEEN nodes.
--
-- Every one of the fourteen IS a row instance (`r36-inst-is ≡ 16383`:
-- related left AND star-containing node — the two premises that make the
-- measurement about the row rather than about `sfM-go`), NONE is a
-- counterexample (`r36-cex-is ≡ 0`, under the CORRECTED `r32-row✗?`), and
-- the oracle publishes at all fourteen (`r36-stall-is ≡ 0`).
--
-- With (32)-(34) that is SIXTY-SIX probed nodes and no counterexample.
-- A star over a STAR remains unconstructible (`ε∉` has no star
-- constructor), so this is the boundary of the CONSTRUCTIBLE space at
-- this depth — a measured boundary, not a guess about the unconstructible
-- one. Locations 2300-2343 are fresh.

r36-a : RE
r36-a = $ 'a' ` 2300

r36-b : RE
r36-b = $ 'b' ` 2301

r36-c : RE
r36-c = $ 'c' ` 2302

r36-d : RE
r36-d = $ 'd' ` 2303

-- a `●` body — PAIR-CARRYING — as the body of a bare star
r36-bb : RE
r36-bb = ( r36-a ● r36-b ` 2310 )

nε-r36-bb : ε∉ r36-bb
nε-r36-bb = RE.ε∉fst RE.ε∉$

r36-L1 : RE
r36-L1 = ( r36-bb * nε-r36-bb ` 2311 )

-- a `+` of two `●` bodies, starred
r36-cc : RE
r36-cc = ( r36-c ● r36-d ` 2312 )

nε-r36-cc : ε∉ r36-cc
nε-r36-cc = RE.ε∉snd RE.ε∉$

r36-bc : RE
r36-bc = ( r36-bb + r36-cc ` 2313 )

nε-r36-bc : ε∉ r36-bc
nε-r36-bc = RE.ε∉_+_ nε-r36-bb nε-r36-cc

r36-L2 : RE
r36-L2 = ( r36-bc * nε-r36-bc ` 2314 )

-- a `●` of two `●` bodies, starred
r36-bcc : RE
r36-bcc = ( r36-bb ● r36-cc ` 2315 )

nε-r36-bcc : ε∉ r36-bcc
nε-r36-bcc = RE.ε∉fst nε-r36-bb

r36-L3 : RE
r36-L3 = ( r36-bcc * nε-r36-bcc ` 2316 )

-- a `+` with a star branch
r36-L4 : RE
r36-L4 = ( r36-a + r36-L1 ` 2317 )

-- the rights: all star-containing, none paired with these lefts before
r36-S1 : RE
r36-S1 = ( r36-a ● r36-L1 ` 2320 )

r36-S2 : RE
r36-S2 = ( r36-L1 ● r36-a ` 2321 )

r36-S3 : RE
r36-S3 = ( r36-L2 + r36-a ` 2322 )

r36-S4 : RE
r36-S4 = ( r36-a * RE.ε∉$ ` 2323 )

r36-S5 : RE
r36-S5 = ( r36-bb * RE.ε∉fst RE.ε∉$ ` 2324 )

r36-S6 : RE
r36-S6 = ( r36-L1 + r36-L2 ` 2325 )

r36-S7 : RE
r36-S7 = ( ( r36-a + r36-L1 ` 2327 ) ● r36-bb ` 2326 )

-- the fourteen nodes, as the row's own predicates read them
r36-inst : ℕ
r36-inst = r32-bit (r32-inst? r36-L1 r36-S1 2330) * 1
  + r32-bit (r32-inst? r36-L1 r36-S2 2331) * 2
  + r32-bit (r32-inst? r36-L1 r36-S3 2332) * 4
  + r32-bit (r32-inst? r36-L1 r36-S4 2333) * 8
  + r32-bit (r32-inst? r36-L1 r36-S5 2334) * 16
  + r32-bit (r32-inst? r36-L2 r36-S1 2335) * 32
  + r32-bit (r32-inst? r36-L2 r36-S2 2336) * 64
  + r32-bit (r32-inst? r36-L2 r36-S3 2337) * 128
  + r32-bit (r32-inst? r36-L2 r36-S4 2338) * 256
  + r32-bit (r32-inst? r36-L2 r36-S5 2339) * 512
  + r32-bit (r32-inst? r36-L3 r36-S6 2340) * 1024
  + r32-bit (r32-inst? r36-L3 r36-S7 2341) * 2048
  + r32-bit (r32-inst? r36-L4 r36-S6 2342) * 4096
  + r32-bit (r32-inst? r36-L4 r36-S7 2343) * 8192

r36-cex : ℕ
r36-cex = r32-bit (r32-row✗? r36-L1 r36-S1 2330) * 1
  + r32-bit (r32-row✗? r36-L1 r36-S2 2331) * 2
  + r32-bit (r32-row✗? r36-L1 r36-S3 2332) * 4
  + r32-bit (r32-row✗? r36-L1 r36-S4 2333) * 8
  + r32-bit (r32-row✗? r36-L1 r36-S5 2334) * 16
  + r32-bit (r32-row✗? r36-L2 r36-S1 2335) * 32
  + r32-bit (r32-row✗? r36-L2 r36-S2 2336) * 64
  + r32-bit (r32-row✗? r36-L2 r36-S3 2337) * 128
  + r32-bit (r32-row✗? r36-L2 r36-S4 2338) * 256
  + r32-bit (r32-row✗? r36-L2 r36-S5 2339) * 512
  + r32-bit (r32-row✗? r36-L3 r36-S6 2340) * 1024
  + r32-bit (r32-row✗? r36-L3 r36-S7 2341) * 2048
  + r32-bit (r32-row✗? r36-L4 r36-S6 2342) * 4096
  + r32-bit (r32-row✗? r36-L4 r36-S7 2343) * 8192

-- 1 = the oracle STALLS at the node (the row fails outright)
r36-stall : ℕ
r36-stall = r32-bit (Bool.not (is-just (KnownM? ( r36-L1 ● r36-S1 ` 2330 )))) * 1
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L1 ● r36-S2 ` 2331 )))) * 2
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L1 ● r36-S3 ` 2332 )))) * 4
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L1 ● r36-S4 ` 2333 )))) * 8
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L1 ● r36-S5 ` 2334 )))) * 16
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L2 ● r36-S1 ` 2335 )))) * 32
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L2 ● r36-S2 ` 2336 )))) * 64
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L2 ● r36-S3 ` 2337 )))) * 128
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L2 ● r36-S4 ` 2338 )))) * 256
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L2 ● r36-S5 ` 2339 )))) * 512
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L3 ● r36-S6 ` 2340 )))) * 1024
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L3 ● r36-S7 ` 2341 )))) * 2048
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L4 ● r36-S6 ` 2342 )))) * 4096
  + r32-bit (Bool.not (is-just (KnownM? ( r36-L4 ● r36-S7 ` 2343 )))) * 8192

r36-inst-is : r36-inst ≡ 16383
r36-inst-is = refl

r36-cex-is : r36-cex ≡ 0
r36-cex-is = refl

r36-stall-is : r36-stall ≡ 0
r36-stall-is = refl
-- ===== (37) A SYSTEMATIC GRID OVER THE CONSTRUCTIBLE SPACE: DOES THE =====
--   ===== ROW FAIL ANYWHERE IN IT? =====
--
-- The batteries (32)-(36) probe HAND-PICKED families. This one probes a
-- GRID, generated from the grammar rather than chosen: ten lefts and ten
-- rights, one per grammar rule — ● of two letters, + of two letters, a
-- bare star (over a letter, over a ● body, over a + body), a ● whose
-- left is a ●, a + whose left is a +, a trailing star, a star under ●,
-- and a star inside a + branch under ● — crossed ten by ten, one hundred
-- nodes at fresh locations 2600-2699.
--
-- WHY A GRID IS A SEARCH AND NOT ANOTHER BATCH: the constructible space
-- is "letters, closed under ● and +, with ★ over any ε-FREE body" (ε∉ has
-- no star constructor), so this grammar IS the space at this depth, and
-- every star's ε∉ witness is built mechanically. CORRECTION, measured in
-- (39): ε-FREENESS is not STAR-FREENESS. `ε∉snd` proves
-- ` ε∉ ( ( b ★ + c ) ● d ) `, so a star whose body CONTAINS a star IS
-- constructible — ` ( ( b ★ + c ) ● d )★ ` — and (39) uses exactly that.
-- What is genuinely unconstructible is a star over a star with nothing
-- else in the body (` ( b ★ )★ ` has no ε∉ witness). The ten rights below
-- all star a STAR-FREE body, so the grid is a SUBSPACE of the space, not
-- all of it at this depth.
--
-- MEASURED, and the reading matters:
--   * `g37-rel-is ≡ 990` — EIGHT of the ten lefts are RELATED. The two
--     that are not (`g37-L01 = ( a ● b )`, `g37-L06 = ( ( a ● b ) ● c )`)
--     have ONE tree per word, so `RP` fails for them by construction and
--     their twenty nodes belong to the derivation-free `●-go` clause,
--     not to the row. The grid is not weakened by that; it is the reason
--     the instance mask below is not 100 bits.
--   * `g37-inst-is` — SEVENTY-FOUR of the hundred nodes ARE row
--     instances (related left AND star-containing node), so `sfM-go` is
--     not answering for free at any of them.
--   * `g37-cex-is ≡ 0` — NOT ONE of the seventy-four is a counterexample
--     to the row, under the CORRECTED `r32-row✗?`.
--   * `g37-stall-is ≡ 0` — and the oracle STALLS NOWHERE: it publishes
--     at all one hundred nodes, instances or not.
--
-- With (32)-(36): ONE HUNDRED AND SIXTY-SIX nodes probed, no
-- counterexample. The converse of the dispatch chain was still open here —
-- this is evidence about the constructible space, not a proof. (39) is
-- what THIS grid cannot build: a cat-side right whose `+` branches have
-- DISJOINT length sets — the first shape whose nodes the rule list left
-- unanswered, and the search it forced is what answered them.


-- 1 = the oracle STALLS at the node: the row fails outright
g37-stall? : ( l s : RE ) ( loc : ℕ ) → Bool
g37-stall? l s loc = Bool.not ( is-just ( KnownM? ( l ● s ` loc ) ) )

g37-L01-l : RE
g37-L01-l = $ 'a' ` 2400

g37-L01-r : RE
g37-L01-r = $ 'b' ` 2401

g37-L01 : RE
g37-L01 = ( g37-L01-l ● g37-L01-r ` 2402 )

g37-L02-l : RE
g37-L02-l = $ 'a' ` 2403

g37-L02-r : RE
g37-L02-r = $ 'b' ` 2404

g37-L02 : RE
g37-L02 = ( g37-L02-l + g37-L02-r ` 2405 )

g37-L03-b : RE
g37-L03-b = $ 'a' ` 2406

g37-L03 : RE
g37-L03 = ( g37-L03-b * RE.ε∉$ ` 2407 )

g37-L04-b-l : RE
g37-L04-b-l = $ 'a' ` 2408

g37-L04-b-r : RE
g37-L04-b-r = $ 'b' ` 2409

g37-L04-b : RE
g37-L04-b = ( g37-L04-b-l ● g37-L04-b-r ` 2410 )

g37-L04 : RE
g37-L04 = ( g37-L04-b * (RE.ε∉fst RE.ε∉$) ` 2411 )

g37-L05-b-l : RE
g37-L05-b-l = $ 'a' ` 2412

g37-L05-b-r : RE
g37-L05-b-r = $ 'b' ` 2413

g37-L05-b : RE
g37-L05-b = ( g37-L05-b-l + g37-L05-b-r ` 2414 )

g37-L05 : RE
g37-L05 = ( g37-L05-b * (RE.ε∉_+_ RE.ε∉$ RE.ε∉$) ` 2415 )

g37-L06-l-l : RE
g37-L06-l-l = $ 'a' ` 2416

g37-L06-l-r : RE
g37-L06-l-r = $ 'b' ` 2417

g37-L06-l : RE
g37-L06-l = ( g37-L06-l-l ● g37-L06-l-r ` 2418 )

g37-L06-r : RE
g37-L06-r = $ 'c' ` 2419

g37-L06 : RE
g37-L06 = ( g37-L06-l ● g37-L06-r ` 2420 )

g37-L07-l-l : RE
g37-L07-l-l = $ 'a' ` 2421

g37-L07-l-r : RE
g37-L07-l-r = $ 'b' ` 2422

g37-L07-l : RE
g37-L07-l = ( g37-L07-l-l + g37-L07-l-r ` 2423 )

g37-L07-r : RE
g37-L07-r = $ 'd' ` 2424

g37-L07 : RE
g37-L07 = ( g37-L07-l + g37-L07-r ` 2425 )

g37-L08-l : RE
g37-L08-l = $ 'a' ` 2426

g37-L08-r-b : RE
g37-L08-r-b = $ 'b' ` 2427

g37-L08-r : RE
g37-L08-r = ( g37-L08-r-b * RE.ε∉$ ` 2428 )

g37-L08 : RE
g37-L08 = ( g37-L08-l ● g37-L08-r ` 2429 )

g37-L09-l-b : RE
g37-L09-l-b = $ 'a' ` 2430

g37-L09-l : RE
g37-L09-l = ( g37-L09-l-b * RE.ε∉$ ` 2431 )

g37-L09-r : RE
g37-L09-r = $ 'b' ` 2432

g37-L09 : RE
g37-L09 = ( g37-L09-l ● g37-L09-r ` 2433 )

g37-L10-l-l-b : RE
g37-L10-l-l-b = $ 'a' ` 2434

g37-L10-l-l : RE
g37-L10-l-l = ( g37-L10-l-l-b * RE.ε∉$ ` 2435 )

g37-L10-l-r : RE
g37-L10-l-r = $ 'b' ` 2436

g37-L10-l : RE
g37-L10-l = ( g37-L10-l-l + g37-L10-l-r ` 2437 )

g37-L10-r : RE
g37-L10-r = $ 'c' ` 2438

g37-L10 : RE
g37-L10 = ( g37-L10-l ● g37-L10-r ` 2439 )

g37-S01-l : RE
g37-S01-l = $ 'b' ` 2440

g37-S01-r : RE
g37-S01-r = $ 'c' ` 2441

g37-S01 : RE
g37-S01 = ( g37-S01-l ● g37-S01-r ` 2442 )

g37-S02-l : RE
g37-S02-l = $ 'b' ` 2443

g37-S02-r : RE
g37-S02-r = $ 'c' ` 2444

g37-S02 : RE
g37-S02 = ( g37-S02-l + g37-S02-r ` 2445 )

g37-S03-b : RE
g37-S03-b = $ 'c' ` 2446

g37-S03 : RE
g37-S03 = ( g37-S03-b * RE.ε∉$ ` 2447 )

g37-S04-b-l : RE
g37-S04-b-l = $ 'b' ` 2448

g37-S04-b-r : RE
g37-S04-b-r = $ 'c' ` 2449

g37-S04-b : RE
g37-S04-b = ( g37-S04-b-l ● g37-S04-b-r ` 2450 )

g37-S04 : RE
g37-S04 = ( g37-S04-b * (RE.ε∉fst RE.ε∉$) ` 2451 )

g37-S05-b-l : RE
g37-S05-b-l = $ 'b' ` 2452

g37-S05-b-r : RE
g37-S05-b-r = $ 'c' ` 2453

g37-S05-b : RE
g37-S05-b = ( g37-S05-b-l + g37-S05-b-r ` 2454 )

g37-S05 : RE
g37-S05 = ( g37-S05-b * (RE.ε∉_+_ RE.ε∉$ RE.ε∉$) ` 2455 )

g37-S06-l : RE
g37-S06-l = $ 'b' ` 2456

g37-S06-r-b : RE
g37-S06-r-b = $ 'c' ` 2457

g37-S06-r : RE
g37-S06-r = ( g37-S06-r-b * RE.ε∉$ ` 2458 )

g37-S06 : RE
g37-S06 = ( g37-S06-l ● g37-S06-r ` 2459 )

g37-S07-l-b : RE
g37-S07-l-b = $ 'c' ` 2460

g37-S07-l : RE
g37-S07-l = ( g37-S07-l-b * RE.ε∉$ ` 2461 )

g37-S07-r : RE
g37-S07-r = $ 'b' ` 2462

g37-S07 : RE
g37-S07 = ( g37-S07-l ● g37-S07-r ` 2463 )

g37-S08-l-l-b : RE
g37-S08-l-l-b = $ 'b' ` 2464

g37-S08-l-l : RE
g37-S08-l-l = ( g37-S08-l-l-b * RE.ε∉$ ` 2465 )

g37-S08-l-r : RE
g37-S08-l-r = $ 'c' ` 2466

g37-S08-l : RE
g37-S08-l = ( g37-S08-l-l + g37-S08-l-r ` 2467 )

g37-S08-r : RE
g37-S08-r = $ 'b' ` 2468

g37-S08 : RE
g37-S08 = ( g37-S08-l ● g37-S08-r ` 2469 )

g37-S09-l : RE
g37-S09-l = $ 'a' ` 2470

g37-S09-r-l : RE
g37-S09-r-l = $ 'b' ` 2471

g37-S09-r-r : RE
g37-S09-r-r = $ 'c' ` 2472

g37-S09-r : RE
g37-S09-r = ( g37-S09-r-l + g37-S09-r-r ` 2473 )

g37-S09 : RE
g37-S09 = ( g37-S09-l ● g37-S09-r ` 2474 )

g37-S10-l-l : RE
g37-S10-l-l = $ 'a' ` 2475

g37-S10-l-r-b : RE
g37-S10-l-r-b = $ 'b' ` 2476

g37-S10-l-r : RE
g37-S10-l-r = ( g37-S10-l-r-b * RE.ε∉$ ` 2477 )

g37-S10-l : RE
g37-S10-l = ( g37-S10-l-l + g37-S10-l-r ` 2478 )

g37-S10-r : RE
g37-S10-r = $ 'c' ` 2479

g37-S10 : RE
g37-S10 = ( g37-S10-l ● g37-S10-r ` 2480 )

g37-stall : ℕ
g37-stall =
  r32-bit (g37-stall? g37-L01 g37-S01 2600) * 1
  + r32-bit (g37-stall? g37-L01 g37-S02 2601) * 2
  + r32-bit (g37-stall? g37-L01 g37-S03 2602) * 4
  + r32-bit (g37-stall? g37-L01 g37-S04 2603) * 8
  + r32-bit (g37-stall? g37-L01 g37-S05 2604) * 16
  + r32-bit (g37-stall? g37-L01 g37-S06 2605) * 32
  + r32-bit (g37-stall? g37-L01 g37-S07 2606) * 64
  + r32-bit (g37-stall? g37-L01 g37-S08 2607) * 128
  + r32-bit (g37-stall? g37-L01 g37-S09 2608) * 256
  + r32-bit (g37-stall? g37-L01 g37-S10 2609) * 512
  + r32-bit (g37-stall? g37-L02 g37-S01 2610) * 1024
  + r32-bit (g37-stall? g37-L02 g37-S02 2611) * 2048
  + r32-bit (g37-stall? g37-L02 g37-S03 2612) * 4096
  + r32-bit (g37-stall? g37-L02 g37-S04 2613) * 8192
  + r32-bit (g37-stall? g37-L02 g37-S05 2614) * 16384
  + r32-bit (g37-stall? g37-L02 g37-S06 2615) * 32768
  + r32-bit (g37-stall? g37-L02 g37-S07 2616) * 65536
  + r32-bit (g37-stall? g37-L02 g37-S08 2617) * 131072
  + r32-bit (g37-stall? g37-L02 g37-S09 2618) * 262144
  + r32-bit (g37-stall? g37-L02 g37-S10 2619) * 524288
  + r32-bit (g37-stall? g37-L03 g37-S01 2620) * 1048576
  + r32-bit (g37-stall? g37-L03 g37-S02 2621) * 2097152
  + r32-bit (g37-stall? g37-L03 g37-S03 2622) * 4194304
  + r32-bit (g37-stall? g37-L03 g37-S04 2623) * 8388608
  + r32-bit (g37-stall? g37-L03 g37-S05 2624) * 16777216
  + r32-bit (g37-stall? g37-L03 g37-S06 2625) * 33554432
  + r32-bit (g37-stall? g37-L03 g37-S07 2626) * 67108864
  + r32-bit (g37-stall? g37-L03 g37-S08 2627) * 134217728
  + r32-bit (g37-stall? g37-L03 g37-S09 2628) * 268435456
  + r32-bit (g37-stall? g37-L03 g37-S10 2629) * 536870912
  + r32-bit (g37-stall? g37-L04 g37-S01 2630) * 1073741824
  + r32-bit (g37-stall? g37-L04 g37-S02 2631) * 2147483648
  + r32-bit (g37-stall? g37-L04 g37-S03 2632) * 4294967296
  + r32-bit (g37-stall? g37-L04 g37-S04 2633) * 8589934592
  + r32-bit (g37-stall? g37-L04 g37-S05 2634) * 17179869184
  + r32-bit (g37-stall? g37-L04 g37-S06 2635) * 34359738368
  + r32-bit (g37-stall? g37-L04 g37-S07 2636) * 68719476736
  + r32-bit (g37-stall? g37-L04 g37-S08 2637) * 137438953472
  + r32-bit (g37-stall? g37-L04 g37-S09 2638) * 274877906944
  + r32-bit (g37-stall? g37-L04 g37-S10 2639) * 549755813888
  + r32-bit (g37-stall? g37-L05 g37-S01 2640) * 1099511627776
  + r32-bit (g37-stall? g37-L05 g37-S02 2641) * 2199023255552
  + r32-bit (g37-stall? g37-L05 g37-S03 2642) * 4398046511104
  + r32-bit (g37-stall? g37-L05 g37-S04 2643) * 8796093022208
  + r32-bit (g37-stall? g37-L05 g37-S05 2644) * 17592186044416
  + r32-bit (g37-stall? g37-L05 g37-S06 2645) * 35184372088832
  + r32-bit (g37-stall? g37-L05 g37-S07 2646) * 70368744177664
  + r32-bit (g37-stall? g37-L05 g37-S08 2647) * 140737488355328
  + r32-bit (g37-stall? g37-L05 g37-S09 2648) * 281474976710656
  + r32-bit (g37-stall? g37-L05 g37-S10 2649) * 562949953421312
  + r32-bit (g37-stall? g37-L06 g37-S01 2650) * 1125899906842624
  + r32-bit (g37-stall? g37-L06 g37-S02 2651) * 2251799813685248
  + r32-bit (g37-stall? g37-L06 g37-S03 2652) * 4503599627370496
  + r32-bit (g37-stall? g37-L06 g37-S04 2653) * 9007199254740992
  + r32-bit (g37-stall? g37-L06 g37-S05 2654) * 18014398509481984
  + r32-bit (g37-stall? g37-L06 g37-S06 2655) * 36028797018963968
  + r32-bit (g37-stall? g37-L06 g37-S07 2656) * 72057594037927936
  + r32-bit (g37-stall? g37-L06 g37-S08 2657) * 144115188075855872
  + r32-bit (g37-stall? g37-L06 g37-S09 2658) * 288230376151711744
  + r32-bit (g37-stall? g37-L06 g37-S10 2659) * 576460752303423488
  + r32-bit (g37-stall? g37-L07 g37-S01 2660) * 1152921504606846976
  + r32-bit (g37-stall? g37-L07 g37-S02 2661) * 2305843009213693952
  + r32-bit (g37-stall? g37-L07 g37-S03 2662) * 4611686018427387904
  + r32-bit (g37-stall? g37-L07 g37-S04 2663) * 9223372036854775808
  + r32-bit (g37-stall? g37-L07 g37-S05 2664) * 18446744073709551616
  + r32-bit (g37-stall? g37-L07 g37-S06 2665) * 36893488147419103232
  + r32-bit (g37-stall? g37-L07 g37-S07 2666) * 73786976294838206464
  + r32-bit (g37-stall? g37-L07 g37-S08 2667) * 147573952589676412928
  + r32-bit (g37-stall? g37-L07 g37-S09 2668) * 295147905179352825856
  + r32-bit (g37-stall? g37-L07 g37-S10 2669) * 590295810358705651712
  + r32-bit (g37-stall? g37-L08 g37-S01 2670) * 1180591620717411303424
  + r32-bit (g37-stall? g37-L08 g37-S02 2671) * 2361183241434822606848
  + r32-bit (g37-stall? g37-L08 g37-S03 2672) * 4722366482869645213696
  + r32-bit (g37-stall? g37-L08 g37-S04 2673) * 9444732965739290427392
  + r32-bit (g37-stall? g37-L08 g37-S05 2674) * 18889465931478580854784
  + r32-bit (g37-stall? g37-L08 g37-S06 2675) * 37778931862957161709568
  + r32-bit (g37-stall? g37-L08 g37-S07 2676) * 75557863725914323419136
  + r32-bit (g37-stall? g37-L08 g37-S08 2677) * 151115727451828646838272
  + r32-bit (g37-stall? g37-L08 g37-S09 2678) * 302231454903657293676544
  + r32-bit (g37-stall? g37-L08 g37-S10 2679) * 604462909807314587353088
  + r32-bit (g37-stall? g37-L09 g37-S01 2680) * 1208925819614629174706176
  + r32-bit (g37-stall? g37-L09 g37-S02 2681) * 2417851639229258349412352
  + r32-bit (g37-stall? g37-L09 g37-S03 2682) * 4835703278458516698824704
  + r32-bit (g37-stall? g37-L09 g37-S04 2683) * 9671406556917033397649408
  + r32-bit (g37-stall? g37-L09 g37-S05 2684) * 19342813113834066795298816
  + r32-bit (g37-stall? g37-L09 g37-S06 2685) * 38685626227668133590597632
  + r32-bit (g37-stall? g37-L09 g37-S07 2686) * 77371252455336267181195264
  + r32-bit (g37-stall? g37-L09 g37-S08 2687) * 154742504910672534362390528
  + r32-bit (g37-stall? g37-L09 g37-S09 2688) * 309485009821345068724781056
  + r32-bit (g37-stall? g37-L09 g37-S10 2689) * 618970019642690137449562112
  + r32-bit (g37-stall? g37-L10 g37-S01 2690) * 1237940039285380274899124224
  + r32-bit (g37-stall? g37-L10 g37-S02 2691) * 2475880078570760549798248448
  + r32-bit (g37-stall? g37-L10 g37-S03 2692) * 4951760157141521099596496896
  + r32-bit (g37-stall? g37-L10 g37-S04 2693) * 9903520314283042199192993792
  + r32-bit (g37-stall? g37-L10 g37-S05 2694) * 19807040628566084398385987584
  + r32-bit (g37-stall? g37-L10 g37-S06 2695) * 39614081257132168796771975168
  + r32-bit (g37-stall? g37-L10 g37-S07 2696) * 79228162514264337593543950336
  + r32-bit (g37-stall? g37-L10 g37-S08 2697) * 158456325028528675187087900672
  + r32-bit (g37-stall? g37-L10 g37-S09 2698) * 316912650057057350374175801344
  + r32-bit (g37-stall? g37-L10 g37-S10 2699) * 633825300114114700748351602688

g37-inst : ℕ
g37-inst =
  r32-bit (r32-inst? g37-L01 g37-S01 2600) * 1
  + r32-bit (r32-inst? g37-L01 g37-S02 2601) * 2
  + r32-bit (r32-inst? g37-L01 g37-S03 2602) * 4
  + r32-bit (r32-inst? g37-L01 g37-S04 2603) * 8
  + r32-bit (r32-inst? g37-L01 g37-S05 2604) * 16
  + r32-bit (r32-inst? g37-L01 g37-S06 2605) * 32
  + r32-bit (r32-inst? g37-L01 g37-S07 2606) * 64
  + r32-bit (r32-inst? g37-L01 g37-S08 2607) * 128
  + r32-bit (r32-inst? g37-L01 g37-S09 2608) * 256
  + r32-bit (r32-inst? g37-L01 g37-S10 2609) * 512
  + r32-bit (r32-inst? g37-L02 g37-S01 2610) * 1024
  + r32-bit (r32-inst? g37-L02 g37-S02 2611) * 2048
  + r32-bit (r32-inst? g37-L02 g37-S03 2612) * 4096
  + r32-bit (r32-inst? g37-L02 g37-S04 2613) * 8192
  + r32-bit (r32-inst? g37-L02 g37-S05 2614) * 16384
  + r32-bit (r32-inst? g37-L02 g37-S06 2615) * 32768
  + r32-bit (r32-inst? g37-L02 g37-S07 2616) * 65536
  + r32-bit (r32-inst? g37-L02 g37-S08 2617) * 131072
  + r32-bit (r32-inst? g37-L02 g37-S09 2618) * 262144
  + r32-bit (r32-inst? g37-L02 g37-S10 2619) * 524288
  + r32-bit (r32-inst? g37-L03 g37-S01 2620) * 1048576
  + r32-bit (r32-inst? g37-L03 g37-S02 2621) * 2097152
  + r32-bit (r32-inst? g37-L03 g37-S03 2622) * 4194304
  + r32-bit (r32-inst? g37-L03 g37-S04 2623) * 8388608
  + r32-bit (r32-inst? g37-L03 g37-S05 2624) * 16777216
  + r32-bit (r32-inst? g37-L03 g37-S06 2625) * 33554432
  + r32-bit (r32-inst? g37-L03 g37-S07 2626) * 67108864
  + r32-bit (r32-inst? g37-L03 g37-S08 2627) * 134217728
  + r32-bit (r32-inst? g37-L03 g37-S09 2628) * 268435456
  + r32-bit (r32-inst? g37-L03 g37-S10 2629) * 536870912
  + r32-bit (r32-inst? g37-L04 g37-S01 2630) * 1073741824
  + r32-bit (r32-inst? g37-L04 g37-S02 2631) * 2147483648
  + r32-bit (r32-inst? g37-L04 g37-S03 2632) * 4294967296
  + r32-bit (r32-inst? g37-L04 g37-S04 2633) * 8589934592
  + r32-bit (r32-inst? g37-L04 g37-S05 2634) * 17179869184
  + r32-bit (r32-inst? g37-L04 g37-S06 2635) * 34359738368
  + r32-bit (r32-inst? g37-L04 g37-S07 2636) * 68719476736
  + r32-bit (r32-inst? g37-L04 g37-S08 2637) * 137438953472
  + r32-bit (r32-inst? g37-L04 g37-S09 2638) * 274877906944
  + r32-bit (r32-inst? g37-L04 g37-S10 2639) * 549755813888
  + r32-bit (r32-inst? g37-L05 g37-S01 2640) * 1099511627776
  + r32-bit (r32-inst? g37-L05 g37-S02 2641) * 2199023255552
  + r32-bit (r32-inst? g37-L05 g37-S03 2642) * 4398046511104
  + r32-bit (r32-inst? g37-L05 g37-S04 2643) * 8796093022208
  + r32-bit (r32-inst? g37-L05 g37-S05 2644) * 17592186044416
  + r32-bit (r32-inst? g37-L05 g37-S06 2645) * 35184372088832
  + r32-bit (r32-inst? g37-L05 g37-S07 2646) * 70368744177664
  + r32-bit (r32-inst? g37-L05 g37-S08 2647) * 140737488355328
  + r32-bit (r32-inst? g37-L05 g37-S09 2648) * 281474976710656
  + r32-bit (r32-inst? g37-L05 g37-S10 2649) * 562949953421312
  + r32-bit (r32-inst? g37-L06 g37-S01 2650) * 1125899906842624
  + r32-bit (r32-inst? g37-L06 g37-S02 2651) * 2251799813685248
  + r32-bit (r32-inst? g37-L06 g37-S03 2652) * 4503599627370496
  + r32-bit (r32-inst? g37-L06 g37-S04 2653) * 9007199254740992
  + r32-bit (r32-inst? g37-L06 g37-S05 2654) * 18014398509481984
  + r32-bit (r32-inst? g37-L06 g37-S06 2655) * 36028797018963968
  + r32-bit (r32-inst? g37-L06 g37-S07 2656) * 72057594037927936
  + r32-bit (r32-inst? g37-L06 g37-S08 2657) * 144115188075855872
  + r32-bit (r32-inst? g37-L06 g37-S09 2658) * 288230376151711744
  + r32-bit (r32-inst? g37-L06 g37-S10 2659) * 576460752303423488
  + r32-bit (r32-inst? g37-L07 g37-S01 2660) * 1152921504606846976
  + r32-bit (r32-inst? g37-L07 g37-S02 2661) * 2305843009213693952
  + r32-bit (r32-inst? g37-L07 g37-S03 2662) * 4611686018427387904
  + r32-bit (r32-inst? g37-L07 g37-S04 2663) * 9223372036854775808
  + r32-bit (r32-inst? g37-L07 g37-S05 2664) * 18446744073709551616
  + r32-bit (r32-inst? g37-L07 g37-S06 2665) * 36893488147419103232
  + r32-bit (r32-inst? g37-L07 g37-S07 2666) * 73786976294838206464
  + r32-bit (r32-inst? g37-L07 g37-S08 2667) * 147573952589676412928
  + r32-bit (r32-inst? g37-L07 g37-S09 2668) * 295147905179352825856
  + r32-bit (r32-inst? g37-L07 g37-S10 2669) * 590295810358705651712
  + r32-bit (r32-inst? g37-L08 g37-S01 2670) * 1180591620717411303424
  + r32-bit (r32-inst? g37-L08 g37-S02 2671) * 2361183241434822606848
  + r32-bit (r32-inst? g37-L08 g37-S03 2672) * 4722366482869645213696
  + r32-bit (r32-inst? g37-L08 g37-S04 2673) * 9444732965739290427392
  + r32-bit (r32-inst? g37-L08 g37-S05 2674) * 18889465931478580854784
  + r32-bit (r32-inst? g37-L08 g37-S06 2675) * 37778931862957161709568
  + r32-bit (r32-inst? g37-L08 g37-S07 2676) * 75557863725914323419136
  + r32-bit (r32-inst? g37-L08 g37-S08 2677) * 151115727451828646838272
  + r32-bit (r32-inst? g37-L08 g37-S09 2678) * 302231454903657293676544
  + r32-bit (r32-inst? g37-L08 g37-S10 2679) * 604462909807314587353088
  + r32-bit (r32-inst? g37-L09 g37-S01 2680) * 1208925819614629174706176
  + r32-bit (r32-inst? g37-L09 g37-S02 2681) * 2417851639229258349412352
  + r32-bit (r32-inst? g37-L09 g37-S03 2682) * 4835703278458516698824704
  + r32-bit (r32-inst? g37-L09 g37-S04 2683) * 9671406556917033397649408
  + r32-bit (r32-inst? g37-L09 g37-S05 2684) * 19342813113834066795298816
  + r32-bit (r32-inst? g37-L09 g37-S06 2685) * 38685626227668133590597632
  + r32-bit (r32-inst? g37-L09 g37-S07 2686) * 77371252455336267181195264
  + r32-bit (r32-inst? g37-L09 g37-S08 2687) * 154742504910672534362390528
  + r32-bit (r32-inst? g37-L09 g37-S09 2688) * 309485009821345068724781056
  + r32-bit (r32-inst? g37-L09 g37-S10 2689) * 618970019642690137449562112
  + r32-bit (r32-inst? g37-L10 g37-S01 2690) * 1237940039285380274899124224
  + r32-bit (r32-inst? g37-L10 g37-S02 2691) * 2475880078570760549798248448
  + r32-bit (r32-inst? g37-L10 g37-S03 2692) * 4951760157141521099596496896
  + r32-bit (r32-inst? g37-L10 g37-S04 2693) * 9903520314283042199192993792
  + r32-bit (r32-inst? g37-L10 g37-S05 2694) * 19807040628566084398385987584
  + r32-bit (r32-inst? g37-L10 g37-S06 2695) * 39614081257132168796771975168
  + r32-bit (r32-inst? g37-L10 g37-S07 2696) * 79228162514264337593543950336
  + r32-bit (r32-inst? g37-L10 g37-S08 2697) * 158456325028528675187087900672
  + r32-bit (r32-inst? g37-L10 g37-S09 2698) * 316912650057057350374175801344
  + r32-bit (r32-inst? g37-L10 g37-S10 2699) * 633825300114114700748351602688

g37-cex : ℕ
g37-cex =
  r32-bit (r32-row✗? g37-L01 g37-S01 2600) * 1
  + r32-bit (r32-row✗? g37-L01 g37-S02 2601) * 2
  + r32-bit (r32-row✗? g37-L01 g37-S03 2602) * 4
  + r32-bit (r32-row✗? g37-L01 g37-S04 2603) * 8
  + r32-bit (r32-row✗? g37-L01 g37-S05 2604) * 16
  + r32-bit (r32-row✗? g37-L01 g37-S06 2605) * 32
  + r32-bit (r32-row✗? g37-L01 g37-S07 2606) * 64
  + r32-bit (r32-row✗? g37-L01 g37-S08 2607) * 128
  + r32-bit (r32-row✗? g37-L01 g37-S09 2608) * 256
  + r32-bit (r32-row✗? g37-L01 g37-S10 2609) * 512
  + r32-bit (r32-row✗? g37-L02 g37-S01 2610) * 1024
  + r32-bit (r32-row✗? g37-L02 g37-S02 2611) * 2048
  + r32-bit (r32-row✗? g37-L02 g37-S03 2612) * 4096
  + r32-bit (r32-row✗? g37-L02 g37-S04 2613) * 8192
  + r32-bit (r32-row✗? g37-L02 g37-S05 2614) * 16384
  + r32-bit (r32-row✗? g37-L02 g37-S06 2615) * 32768
  + r32-bit (r32-row✗? g37-L02 g37-S07 2616) * 65536
  + r32-bit (r32-row✗? g37-L02 g37-S08 2617) * 131072
  + r32-bit (r32-row✗? g37-L02 g37-S09 2618) * 262144
  + r32-bit (r32-row✗? g37-L02 g37-S10 2619) * 524288
  + r32-bit (r32-row✗? g37-L03 g37-S01 2620) * 1048576
  + r32-bit (r32-row✗? g37-L03 g37-S02 2621) * 2097152
  + r32-bit (r32-row✗? g37-L03 g37-S03 2622) * 4194304
  + r32-bit (r32-row✗? g37-L03 g37-S04 2623) * 8388608
  + r32-bit (r32-row✗? g37-L03 g37-S05 2624) * 16777216
  + r32-bit (r32-row✗? g37-L03 g37-S06 2625) * 33554432
  + r32-bit (r32-row✗? g37-L03 g37-S07 2626) * 67108864
  + r32-bit (r32-row✗? g37-L03 g37-S08 2627) * 134217728
  + r32-bit (r32-row✗? g37-L03 g37-S09 2628) * 268435456
  + r32-bit (r32-row✗? g37-L03 g37-S10 2629) * 536870912
  + r32-bit (r32-row✗? g37-L04 g37-S01 2630) * 1073741824
  + r32-bit (r32-row✗? g37-L04 g37-S02 2631) * 2147483648
  + r32-bit (r32-row✗? g37-L04 g37-S03 2632) * 4294967296
  + r32-bit (r32-row✗? g37-L04 g37-S04 2633) * 8589934592
  + r32-bit (r32-row✗? g37-L04 g37-S05 2634) * 17179869184
  + r32-bit (r32-row✗? g37-L04 g37-S06 2635) * 34359738368
  + r32-bit (r32-row✗? g37-L04 g37-S07 2636) * 68719476736
  + r32-bit (r32-row✗? g37-L04 g37-S08 2637) * 137438953472
  + r32-bit (r32-row✗? g37-L04 g37-S09 2638) * 274877906944
  + r32-bit (r32-row✗? g37-L04 g37-S10 2639) * 549755813888
  + r32-bit (r32-row✗? g37-L05 g37-S01 2640) * 1099511627776
  + r32-bit (r32-row✗? g37-L05 g37-S02 2641) * 2199023255552
  + r32-bit (r32-row✗? g37-L05 g37-S03 2642) * 4398046511104
  + r32-bit (r32-row✗? g37-L05 g37-S04 2643) * 8796093022208
  + r32-bit (r32-row✗? g37-L05 g37-S05 2644) * 17592186044416
  + r32-bit (r32-row✗? g37-L05 g37-S06 2645) * 35184372088832
  + r32-bit (r32-row✗? g37-L05 g37-S07 2646) * 70368744177664
  + r32-bit (r32-row✗? g37-L05 g37-S08 2647) * 140737488355328
  + r32-bit (r32-row✗? g37-L05 g37-S09 2648) * 281474976710656
  + r32-bit (r32-row✗? g37-L05 g37-S10 2649) * 562949953421312
  + r32-bit (r32-row✗? g37-L06 g37-S01 2650) * 1125899906842624
  + r32-bit (r32-row✗? g37-L06 g37-S02 2651) * 2251799813685248
  + r32-bit (r32-row✗? g37-L06 g37-S03 2652) * 4503599627370496
  + r32-bit (r32-row✗? g37-L06 g37-S04 2653) * 9007199254740992
  + r32-bit (r32-row✗? g37-L06 g37-S05 2654) * 18014398509481984
  + r32-bit (r32-row✗? g37-L06 g37-S06 2655) * 36028797018963968
  + r32-bit (r32-row✗? g37-L06 g37-S07 2656) * 72057594037927936
  + r32-bit (r32-row✗? g37-L06 g37-S08 2657) * 144115188075855872
  + r32-bit (r32-row✗? g37-L06 g37-S09 2658) * 288230376151711744
  + r32-bit (r32-row✗? g37-L06 g37-S10 2659) * 576460752303423488
  + r32-bit (r32-row✗? g37-L07 g37-S01 2660) * 1152921504606846976
  + r32-bit (r32-row✗? g37-L07 g37-S02 2661) * 2305843009213693952
  + r32-bit (r32-row✗? g37-L07 g37-S03 2662) * 4611686018427387904
  + r32-bit (r32-row✗? g37-L07 g37-S04 2663) * 9223372036854775808
  + r32-bit (r32-row✗? g37-L07 g37-S05 2664) * 18446744073709551616
  + r32-bit (r32-row✗? g37-L07 g37-S06 2665) * 36893488147419103232
  + r32-bit (r32-row✗? g37-L07 g37-S07 2666) * 73786976294838206464
  + r32-bit (r32-row✗? g37-L07 g37-S08 2667) * 147573952589676412928
  + r32-bit (r32-row✗? g37-L07 g37-S09 2668) * 295147905179352825856
  + r32-bit (r32-row✗? g37-L07 g37-S10 2669) * 590295810358705651712
  + r32-bit (r32-row✗? g37-L08 g37-S01 2670) * 1180591620717411303424
  + r32-bit (r32-row✗? g37-L08 g37-S02 2671) * 2361183241434822606848
  + r32-bit (r32-row✗? g37-L08 g37-S03 2672) * 4722366482869645213696
  + r32-bit (r32-row✗? g37-L08 g37-S04 2673) * 9444732965739290427392
  + r32-bit (r32-row✗? g37-L08 g37-S05 2674) * 18889465931478580854784
  + r32-bit (r32-row✗? g37-L08 g37-S06 2675) * 37778931862957161709568
  + r32-bit (r32-row✗? g37-L08 g37-S07 2676) * 75557863725914323419136
  + r32-bit (r32-row✗? g37-L08 g37-S08 2677) * 151115727451828646838272
  + r32-bit (r32-row✗? g37-L08 g37-S09 2678) * 302231454903657293676544
  + r32-bit (r32-row✗? g37-L08 g37-S10 2679) * 604462909807314587353088
  + r32-bit (r32-row✗? g37-L09 g37-S01 2680) * 1208925819614629174706176
  + r32-bit (r32-row✗? g37-L09 g37-S02 2681) * 2417851639229258349412352
  + r32-bit (r32-row✗? g37-L09 g37-S03 2682) * 4835703278458516698824704
  + r32-bit (r32-row✗? g37-L09 g37-S04 2683) * 9671406556917033397649408
  + r32-bit (r32-row✗? g37-L09 g37-S05 2684) * 19342813113834066795298816
  + r32-bit (r32-row✗? g37-L09 g37-S06 2685) * 38685626227668133590597632
  + r32-bit (r32-row✗? g37-L09 g37-S07 2686) * 77371252455336267181195264
  + r32-bit (r32-row✗? g37-L09 g37-S08 2687) * 154742504910672534362390528
  + r32-bit (r32-row✗? g37-L09 g37-S09 2688) * 309485009821345068724781056
  + r32-bit (r32-row✗? g37-L09 g37-S10 2689) * 618970019642690137449562112
  + r32-bit (r32-row✗? g37-L10 g37-S01 2690) * 1237940039285380274899124224
  + r32-bit (r32-row✗? g37-L10 g37-S02 2691) * 2475880078570760549798248448
  + r32-bit (r32-row✗? g37-L10 g37-S03 2692) * 4951760157141521099596496896
  + r32-bit (r32-row✗? g37-L10 g37-S04 2693) * 9903520314283042199192993792
  + r32-bit (r32-row✗? g37-L10 g37-S05 2694) * 19807040628566084398385987584
  + r32-bit (r32-row✗? g37-L10 g37-S06 2695) * 39614081257132168796771975168
  + r32-bit (r32-row✗? g37-L10 g37-S07 2696) * 79228162514264337593543950336
  + r32-bit (r32-row✗? g37-L10 g37-S08 2697) * 158456325028528675187087900672
  + r32-bit (r32-row✗? g37-L10 g37-S09 2698) * 316912650057057350374175801344
  + r32-bit (r32-row✗? g37-L10 g37-S10 2699) * 633825300114114700748351602688

g37-rel : ℕ
g37-rel = r32-bit (is-yes? (rp? g37-L01)) * 1
  + r32-bit (is-yes? (rp? g37-L02)) * 2
  + r32-bit (is-yes? (rp? g37-L03)) * 4
  + r32-bit (is-yes? (rp? g37-L04)) * 8
  + r32-bit (is-yes? (rp? g37-L05)) * 16
  + r32-bit (is-yes? (rp? g37-L06)) * 32
  + r32-bit (is-yes? (rp? g37-L07)) * 64
  + r32-bit (is-yes? (rp? g37-L08)) * 128
  + r32-bit (is-yes? (rp? g37-L09)) * 256
  + r32-bit (is-yes? (rp? g37-L10)) * 512

g37-rel-is : g37-rel ≡ 990
g37-rel-is = refl

g37-inst-is : g37-inst ≡ 1267650599928470936198829568000
g37-inst-is = refl

g37-cex-is : g37-cex ≡ 0
g37-cex-is = refl

g37-stall-is : g37-stall ≡ 0
g37-stall-is = refl

-- ===== (38) THE STAR-CORE SEARCH IS EXACT — MEASURED ON THE (37) GRID =====
--
-- `CT?-decline` and `CT?-sf` (SumCompose) prove the core search declines
-- EXACTLY at a star-free regex. This measures it on the (37) grid's ten
-- lefts: 1 = `CT? l ≡ nothing`. MEASURED: `g38-ct-is ≡ 99`, bits
-- {1, 2, 6, 7} — `g37-L01 = ( a ● b )`, `g37-L02 = ( a + b )`,
-- `g37-L06 = ( ( a ● b ) ● c )`, `g37-L07 = ( ( a + b ) + d )`: EXACTLY
-- the four star-free lefts of the grid, and no other. The six that carry
-- a star (L03, L04, L05, L08, L09, L10) all get an answer, so the
-- spectrum rule `●-goM-★` is never skipped for shape reasons at a
-- star-containing left — which is the first step of the chain's converse.
g38-dec? : ( l : RE ) → Bool
g38-dec? l with CT? l
g38-dec? l | just _ = false
g38-dec? l | nothing = true

g38-ct : ℕ
g38-ct = r32-bit (g38-dec? g37-L01) * 1
  + r32-bit (g38-dec? g37-L02) * 2
  + r32-bit (g38-dec? g37-L03) * 4
  + r32-bit (g38-dec? g37-L04) * 8
  + r32-bit (g38-dec? g37-L05) * 16
  + r32-bit (g38-dec? g37-L06) * 32
  + r32-bit (g38-dec? g37-L07) * 64
  + r32-bit (g38-dec? g37-L08) * 128
  + r32-bit (g38-dec? g37-L09) * 256
  + r32-bit (g38-dec? g37-L10) * 512

g38-ct-is : g38-ct ≡ 99
g38-ct-is = refl


-- ===== (39) THE CONVERSE'S TWO GAP SHAPES, BUILT ON PURPOSE: ONE OF =====
--   ===== THEM WAS A COUNTEREXAMPLE; THE CAT ARM CLOSED IT =====
--
-- §6.5 (SumDriver) leaves the dispatch's CONVERSE open: at an instance of
--   `●-Row★`, "every rule of `●-goM` declines" is supposed to be absurd.
--   Two shapes were named there as the ones that argument cannot close:
--     (1) a right whose length set gets NO description — a `mon` over a
--         side `Sem-side` keeps as a CONCATENATION. `mon-side` and
--         `hb-mon-⊕ⁿ` read a `∪ⁿ` SPINE (`Spine`/`spine-of?`); a cat is
--         not a spine, so the description declines outright. UPDATE: that
--         is no longer the whole story — `Semilinear §8 mon-cat-1`
--         describes such a star WHEN ITS BODY REACHES 1 (the star is then
--         all of ℕ, period 1, head bound 0). S1's body does reach 1 — the
--         letter `h ` — so S3 is described now; the shape that still
--         declines is a `mon` over a cat body that misses 1, pinned at
--         (27) (`ns-noside`) and at Semilinear `mc2-none`;
--     (2) a right whose description EXISTS and IS an `sdd-cat`. The scan
--         rules (`●-dist`, `●-goM-★`, the five `●-min-*` scans) read a
--         PUMP, a BOUND or a `∪ⁿ` spine — never the two sides of a cat.
--   (32)-(38) never BUILT either shape in the form that matters: (37)
--   builds the same cat (`g37-S08 = ( b ★ + c ) ● b `), but there the
--   right's record carries a zero minimum and the arm `●-goM-0ʳ` answers
--   before any side is read. This battery builds both with the zero taken
--   out, and asks the machine what happens.
--
-- THE CONSTRUCTION: a record with a POSITIVE minimum needs a `+` whose
--   branches have DISJOINT length sets. A star over a FOUR-letter body
--   has lengths {0,4,8,...}; a five-letter concatenation has {5}:
--   disjoint, so the union has no equal-length pair. `Sem-side` merges two
--   bounds or two pumps only, so a pump beside a bound stays an `sdd-sum`
--   — and it is the `●` IN FRONT of that sum that keeps a cat. That right
--   is
--
--     S1 = ( h ● ( ( a b c d ) ★ + ( e f g i j ) ) )
--
--   an `sdd-cat` with a POSITIVE record. The controls: S2, the bare
--   `+` of a three-letter star and a pair (a `∪ⁿ` spine, no cat), and
--   S3 = S1 ★ (shape (1)). The lefts are a bare star and a concatenation
--   ending in a star, both RELATED.
--
-- MEASURED, and the reading was not the one §8 expected:
--   * `g39-rel-is ≡ 3` — both lefts carry a related pair;
--   * `g39-side-is ≡ 564` = codes [4, 3, 2] — S1's description EXISTS
--     and IS an `sdd-cat`; S2's is an `sdd-sum`, a `∪ⁿ` spine; S3 is a
--     PUMP now (period 1, head bound 0 — `mon-cat-1`), where it had NO
--     description (`8`) before that arm. BOTH gap shapes were reachable,
--     and shape (1) is reached by the SAME right under one more star;
--   * `g39-rec-is ≡ 66052` = records [3, 1, 0] and `g39-zrm-is ≡ 4`: S1
--     and S2 publish records with a POSITIVE minimum — no equal-length
--     pair inside either right — so NEITHER zero arm pre-empts the scans.
--     Only S3 carries a zero, which is why the `mon`-over-a-cat is
--     answered anyway. This is the balance (32)-(38) could not arrange:
--     there, every right had a zero;
--   * `g39-inst-is ≡ 63` — all six nodes are instances of the row;
--   * `g39-cex-is ≡ 0` and `g39-stall-is ≡ 0` — nothing declines. THESE
--     TWO MASKS WERE BOTH `9` = bits {0,3}: at `L1 ● S1` and `L2 ● S1`
--     the row's own predicate `r32-row✗?` returned TRUE — `●-goM` declined
--     AND the bridge `●-min-★rn-go` declined — and `KnownM?` published
--     NOTHING there. That was THE FIRST COUNTEREXAMPLE TO `●-Row★` IN
--     THIS FILE, and the cat arm of `Semilinear §8 Dist?` closed it;
--   * `g39-nd-is` — what the criterion now ANSWERS at the six nodes
--     (record minimum +1, `0` = no record): `1` at every one, i.e. the
--     minimum `0` everywhere. At the two S1 nodes that is the TRUE answer,
--     not just an answer: `0` is the least value a gap can take, and the
--     pair is named below.
--
-- THE CONTROL THAT MAKES THE DIAGNOSIS: S1 and S2 have the SAME shape up
--   to one constructor — a star and a concatenation with DISJOINT length
--   sets, one under a `●`, the other bare — and records of the SAME sign
--   (both positive). Before the arm, S2's nodes were covered and S1's were
--   not, and the rule masks said who covered them: `●-dist` published at
--   ALL FOUR control nodes and at NEITHER S1 node (`g39-dist` was `54` =
--   bits {1,2,4,5}); the star-record spectrum lift `●-goM-★` reached only
--   the two S2 nodes (`g39-spec` was `18`); the §6.3 pool
--   reached nothing (`g39-pair-is ≡ 0`, its left must be star-free). So
--   the difference between a covered node and a counterexample was WHICH
--   SIDE the distance search can read: a PUMP or a `∪ⁿ` spine it balances
--   against, a CAT it declined.
--
-- WHAT CLOSED IT — the CAT arm of `Semilinear §8 Dist?`: a pair that
--   lives INSIDE ONE component of a concatenation, LIFTED through any
--   member of the other (`minVal`). On S1 the pair is `( 4 , 5 )` inside
--   the `+` — the union's cross scan finds it, one value in each branch —
--   lifted through the member `h ` to `( 5 , 6 )`, the exact distance
--   `●-dist` balances against the left's pump. `dist-cat` pins that pair
--   by name and `dist-cat-2` pins that at distance 2 the search still
--   declines, so the arm does not invent pairs. `g39-dist-is ≡ 63` is the
--   same measurement at regex level: the exact-distance search now
--   publishes at ALL SIX nodes, and at that step it was the only mask
--   that moved.
--
-- THE LANGUAGE WAS ALWAYS FINE; ONLY THE CRITERION WAS BLIND. At `L1 ● S1`
--   the two words `a · h · a b c d` and `h · e f g i j` both have length
--   6, so the true minimum gap there is 0 — a zero pair that mixes the
--   star of the LEFT with the two branches of the right's `+`. That is why
--   this battery is kept: it is now the REGRESSION TEST for the arm.
--
-- STILL OPEN, and this battery does NOT close it: the converse of the
--   dispatch chain is a theorem only if no other gap shape declines, and
--   `Dist?` at a cat reaches a pair INSIDE one component (lifted through a
--   member of the other) and a pair that pumps BOTH components when each
--   side offers a PUMPABLE member and the gap is `p₁ · k + p₂ · l`
--   (Semilinear §9). Neither applies to S1: its first component is the
--   single letter `h `, and a bounded component has nothing to pump. So a
--   `nothing` at a cat is still a DON'T-KNOW, not a NO.
--
-- WHAT THE `mon-cat-1` ARM CHANGED HERE: shape (1) is no longer
--  undescribed — `g39-side-is`'s code for S3 is `2` (a pump, period 1,
--   head bound 0), where it was `8`. The star-record spectrum lift reads
--   that description: `g39-spec` moved from `18` (the two S2 nodes) to
--   `54` = bits {1,2,3,4,5} — five of the six nodes now have a rule that
--   can read a right-side record there. The no-side shape itself is NOT
--   gone: it just needs a body that misses 1, and that witness lives at
--   (27) (`ns-noside`, body minimum 3) and at Semilinear `mc2-none`.
--
-- WHY THE (37) GRID MISSES IT: the grid DOES build cat sides — its
--   `g37-S08 = ( b ★ + c ) ● b ` is the same cat-over-a-mixed-union as
--   §6.5's first example — but every `+` in the grid has COLLIDING branch
--   lengths: its union branches are single letters of the same length, and
--   its stars are over single letters, lengths {0,1,2,...}, which meet
--   every other branch. So the right carries an equal-length pair, its
--   record has a zero minimum, and `●-goM-0ʳ` answers before any scan is
--   consulted — consistent with `g37-stall-is ≡ 0` and `g37-cex-is ≡ 0`,
--   which measure only that nothing fails there. The missing ingredient is
--   a `+` whose branches have DISJOINT length sets: that is what turns the
--   same cat from covered into a counterexample.

g39-L1 : RE
g39-L1 = ( ( $ 'a' ` 2830 ) * RE.ε∉$ ` 2831 )

g39-L2 : RE
g39-L2 = ( ( $ 'a' ` 2832 ) ● ( ( $ 'b' ` 2833 ) * RE.ε∉$ ` 2834 )
  ` 2835 )

-- S1: the cat-side right. Lengths {1,5,9,...} ∪ {6}, one word per length:
--   no equal-length pair, so the record carries NO zero (`g39-zrm-is`,
--   bit 0 clear) and its published minimum is POSITIVE (`g39-rec-is`,
--   first field 3).
g39-S1-b : RE
g39-S1-b = ( ( $ 'a' ` 2840 ) ● ( ( $ 'b' ` 2841 )
  ● ( ( $ 'c' ` 2842 ) ● ( $ 'd' ` 2843 ) ` 2844 ) ` 2845 ) ` 2846 )

g39-S1-s : RE
g39-S1-s = ( g39-S1-b * (RE.ε∉fst RE.ε∉$) ` 2847 )

g39-S1-p : RE
g39-S1-p = ( ( $ 'e' ` 2848 ) ● ( ( $ 'f' ` 2849 )
  ● ( ( $ 'g' ` 2850 ) ● ( ( $ 'i' ` 2851 ) ● ( $ 'j' ` 2852 )
  ` 2853 ) ` 2854 ) ` 2855 ) ` 2856 )

g39-S1-u : RE
g39-S1-u = ( g39-S1-s + g39-S1-p ` 2857 )

g39-S1 : RE
g39-S1 = ( ( $ 'h' ` 2858 ) ● g39-S1-u ` 2859 )

-- S2 (control): a bare `+` of a three-letter star and a pair — lengths
--   {0,3,6,...} and {2}, again disjoint, but no `●`, so no cat.
g39-S2-b : RE
g39-S2-b = ( ( $ 'a' ` 2860 ) ● ( ( $ 'b' ` 2861 )
  ● ( $ 'c' ` 2862 ) ` 2863 ) ` 2864 )

g39-S2 : RE
g39-S2 = ( ( g39-S2-b * (RE.ε∉fst RE.ε∉$) ` 2865 )
  + ( ( $ 'e' ` 2866 ) ● ( $ 'f' ` 2867 ) ` 2868 ) ` 2869 )

-- S3 (control): S1 under a star — the `mon` over a cat, shape (1).
g39-S3 : RE
g39-S3 = ( g39-S1 * (RE.ε∉fst RE.ε∉$) ` 2870 )

-- 1 = the node is a row INSTANCE (related left, star-containing node)
g39-inst : ℕ
g39-inst = r32-bit (r32-inst? g39-L1 g39-S1 2880) * 1
  + r32-bit (r32-inst? g39-L1 g39-S2 2881) * 2
  + r32-bit (r32-inst? g39-L1 g39-S3 2882) * 4
  + r32-bit (r32-inst? g39-L2 g39-S1 2883) * 8
  + r32-bit (r32-inst? g39-L2 g39-S2 2884) * 16
  + r32-bit (r32-inst? g39-L2 g39-S3 2885) * 32

-- 1 = the row's OWN predicate at the node: instance, `●-goM` declines and
--   the bridge declines. A 1-bit is a counterexample to `●-Row★`.
g39-cex : ℕ
g39-cex = r32-bit (r32-row✗? g39-L1 g39-S1 2880) * 1
  + r32-bit (r32-row✗? g39-L1 g39-S2 2881) * 2
  + r32-bit (r32-row✗? g39-L1 g39-S3 2882) * 4
  + r32-bit (r32-row✗? g39-L2 g39-S1 2883) * 8
  + r32-bit (r32-row✗? g39-L2 g39-S2 2884) * 16
  + r32-bit (r32-row✗? g39-L2 g39-S3 2885) * 32

-- 1 = the oracle STALLS at the node (the (37) test, reused)
g39-stall : ℕ
g39-stall = r32-bit (g37-stall? g39-L1 g39-S1 2880) * 1
  + r32-bit (g37-stall? g39-L1 g39-S2 2881) * 2
  + r32-bit (g37-stall? g39-L1 g39-S3 2882) * 4
  + r32-bit (g37-stall? g39-L2 g39-S1 2883) * 8
  + r32-bit (g37-stall? g39-L2 g39-S2 2884) * 16
  + r32-bit (g37-stall? g39-L2 g39-S3 2885) * 32

-- the NODE's own published minimum, +1 (0 = no record): what the criterion
--   actually ANSWERS at each of the six nodes, in the bit order used by
--   every mask in this battery.
g39-nd? : ( l s : RE ) ( loc : ℕ ) → ℕ
g39-nd? l s loc with mgapSC ( l ● s ` loc )
g39-nd? l s loc | nothing = 0
g39-nd? l s loc | just v = suc v

g39-nd : List ℕ
g39-nd = g39-nd? g39-L1 g39-S1 2880 ∷ g39-nd? g39-L1 g39-S2 2881 ∷
  g39-nd? g39-L1 g39-S3 2882 ∷ g39-nd? g39-L2 g39-S1 2883 ∷
  g39-nd? g39-L2 g39-S2 2884 ∷ g39-nd? g39-L2 g39-S3 2885 ∷ []

g39-nd-is : g39-nd ≡ ( 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ [] )
g39-nd-is = refl

-- which of the three record-level rules of (32) publish at the six nodes:
--   `●-dist` (the exact-distance search), `●-goM-★` (the pair-set
--   spectrum scan), `●-min-pair-go` (the §6.3 pool). The (32) tests,
--   reused: the point is to see WHICH RULE reads WHICH right. Measured
--   now: `●-dist` at all six (`63`), the spectrum lift at five (`54` —
--   it reads S3's pump since `mon-cat-1` describes it; it reached two
--   before), the pool at none (its left must be star-free).
g39-dist : ℕ
g39-dist = r32-bit (r32-dist? g39-L1 g39-S1 2880) * 1
  + r32-bit (r32-dist? g39-L1 g39-S2 2881) * 2
  + r32-bit (r32-dist? g39-L1 g39-S3 2882) * 4
  + r32-bit (r32-dist? g39-L2 g39-S1 2883) * 8
  + r32-bit (r32-dist? g39-L2 g39-S2 2884) * 16
  + r32-bit (r32-dist? g39-L2 g39-S3 2885) * 32

g39-spec : ℕ
g39-spec = r32-bit (r32-★? g39-L1 g39-S1 2880) * 1
  + r32-bit (r32-★? g39-L1 g39-S2 2881) * 2
  + r32-bit (r32-★? g39-L1 g39-S3 2882) * 4
  + r32-bit (r32-★? g39-L2 g39-S1 2883) * 8
  + r32-bit (r32-★? g39-L2 g39-S2 2884) * 16
  + r32-bit (r32-★? g39-L2 g39-S3 2885) * 32

g39-pair : ℕ
g39-pair = r32-bit (r32-pair? g39-L1 g39-S1 2880) * 1
  + r32-bit (r32-pair? g39-L1 g39-S2 2881) * 2
  + r32-bit (r32-pair? g39-L1 g39-S3 2882) * 4
  + r32-bit (r32-pair? g39-L2 g39-S1 2883) * 8
  + r32-bit (r32-pair? g39-L2 g39-S2 2884) * 16
  + r32-bit (r32-pair? g39-L2 g39-S3 2885) * 32

-- the RIGHT's description as a code, one field per 4 bits: 1 = bdd,
--   2 = pmp, 3 = sum, 4 = CAT, 8 = no description at all. One test per
--   right: `sdd-cat` and `sdd-sum` carry the SL in their index, so they
--   can only be matched once `lenSL` has REDUCED — at a variable the
--   match is stuck, and a `()` on it would be wrong (the case exists).
-- S1 is a `●` node, so its index is a `⊕`: an `sdd-sum` there is
-- IMPOSSIBLE (Agda says so), and `sdd-cat`, `sdd-bdd`, `sdd-pmp` cover it.
g39-side1 : ℕ
g39-side1 with Sem-side (lenSL g39-S1)
g39-side1 | just (sdd-bdd _ _) = 1
g39-side1 | just (sdd-pmp _ _ _ _) = 2
g39-side1 | just (sdd-cat _ _ _ _) = 4
g39-side1 | nothing = 8

-- S2 is a `+` node: index a `∪`, so a cat is impossible there.
g39-side2 : ℕ
g39-side2 with Sem-side (lenSL g39-S2)
g39-side2 | just (sdd-bdd _ _) = 1
g39-side2 | just (sdd-pmp _ _ _ _) = 2
g39-side2 | just (sdd-sum _ _ _ _) = 3
g39-side2 | nothing = 8

-- S3 is a star: index a `mon`, so only a bound or a pump can describe it.
g39-side3 : ℕ
g39-side3 with Sem-side (lenSL g39-S3)
g39-side3 | just (sdd-bdd _ _) = 1
g39-side3 | just (sdd-pmp _ _ _ _) = 2
g39-side3 | nothing = 8

g39-side : ℕ
g39-side = g39-side1 + g39-side2 * 16 + g39-side3 * 256

-- the RIGHT's record: 0 = no record, otherwise its minimum + 1
g39-rec? : ( s : RE ) → ℕ
g39-rec? s with mgapSC s
g39-rec? s | nothing = 0
g39-rec? s | just v = suc v

g39-rec : ℕ
g39-rec = g39-rec? g39-S1
  + g39-rec? g39-S2 * 256
  + g39-rec? g39-S3 * 65536

-- 1 = the RIGHT's record carries a ZERO minimum (the arm `●-goM-0ʳ`)
g39-zr? : ( s : RE ) → Bool
g39-zr? s with KnownM? s
g39-zr? s | nothing = false
g39-zr? s | just ks = is-just (zeroMin? ks)

g39-zrm : ℕ
g39-zrm = r32-bit (g39-zr? g39-S1) * 1
  + r32-bit (g39-zr? g39-S2) * 2
  + r32-bit (g39-zr? g39-S3) * 4

g39-rel : ℕ
g39-rel = r32-bit (is-yes? (rp? g39-L1)) * 1
  + r32-bit (is-yes? (rp? g39-L2)) * 2

g39-rel-is : g39-rel ≡ 3
g39-rel-is = refl

g39-side-is : g39-side ≡ 564
g39-side-is = refl

g39-rec-is : g39-rec ≡ 66052
g39-rec-is = refl

g39-zrm-is : g39-zrm ≡ 4
g39-zrm-is = refl

g39-inst-is : g39-inst ≡ 63
g39-inst-is = refl

g39-cex-is : g39-cex ≡ 0
g39-cex-is = refl

g39-stall-is : g39-stall ≡ 0
g39-stall-is = refl

g39-dist-is : g39-dist ≡ 63
g39-dist-is = refl

g39-spec-is : g39-spec ≡ 54
g39-spec-is = refl

g39-pair-is : g39-pair ≡ 0
g39-pair-is = refl
```

### (40) The two-sided cat arm at regex level: the exact-distance leg,
###     published on one right and not on the other

```agda
-- ===== (40) THE TWO-SIDED CAT ARM AT REGEX LEVEL: THE ONLY PUBLISHER =====
--   ===== OF ITS LEG, AND STILL NOT THE ANSWER =====
--
-- (39) left the question open: the arm of `Semilinear §8 Dist?` that pumps
--   BOTH components of a concatenation was pinned on SL data alone
--   (`dist-x-pair`), and every battery re-measured UNCHANGED after it,
--   because at each cat in that corpus one component is a single letter —
--   nothing to pump. Here the shape is built at REGEX level with two
--   pumpable components of DIFFERENT periods, so that the pair the arm
--   builds cannot be built inside either component:
--     A₁ = ( fgh )★ + bcd   lengths { 3i } ∪ { 3 },  period 3
--     A₂ = ( pq )★ + de     lengths { 2j } ∪ { 2 },  period 2
--     R1 = A₁ ● A₂          the arm applies
--     R2 = A₁ ● de          the differential: the second factor is BOUNDED
--   The left carries EXACTLY ONE related pair, ` k ` and ` n o p q r s `,
--   a gap of 6 ∸ 1 = 5 = 3 · 1 + 2 · 1, so a distance search at the node
--   must find a right pair at distance 5 or decline.
--
-- WHAT IT MEASURES:
--   * `g40-dc-is ≡ 101` — the gap search at the four length sets, one
--     field per 4 (0 = no description, 1 = no pair, 2 = a pair at value 0,
--     3 = a pair elsewhere), in the order A₁, A₂, R1, R2: NEITHER
--     component carries a pair at 5 (fields 1 and 1 — those are mixed
--     unions of a star and a word, where the search is COMPLETE, the same
--     shape as `dist-x-l`/`dist-x-r`, so a decline there is a NO), the CAT
--     publishes a pair at value 0 (field 2: ( 0 , 5 ) = ( ε·ε , fgh·pq )),
--     and the bounded variant declines (field 1). The arithmetic is the
--     arm's own form: 5 = 3 · 1 + 2 · 1, while the differences of A₁ are
--     multiples of 3 and those of A₂ are even.
--   * `g40-hnd-is ≡ 7` reads the arm's HYPOTHESIS off the cat's side data
--     (`Semilinear handle?`): R1 offers a pumpable member in BOTH
--     components (code 3), R2 only in the first (code 1). The differential
--     differs in the hypothesis, not in the target.
--   * `g40-dist-is ≡ 1` — the reach. The row's exact-distance rule
--     `●-dist` (whose description leg `●-pad-sem` is exactly `Dist?`)
--     publishes at ` N1 = L ● R1 ` and NOT at ` N2 = L ● R2 `. Same left,
--     same first factor; the only difference is whether the second
--     component can be pumped. This is what the previous increment could
--     not show outside Semilinear.
--   * The other two record-level rules of (32) publish at NEITHER node
--     (`g40-spec-is ≡ 0`, `g40-pair-is ≡ 0`), so among those three the
--     exact-distance leg is the only one that reaches this pair at all.
--
-- WHAT IT DOES NOT CHANGE: no row answer. `g40-zrm-is ≡ 3` — the records
--   of BOTH rights carry a ZERO minimum — and `g40-nd-is ≡ ( 1 ∷ 1 ∷ [] )`:
--   both nodes publish `0`, which is the zero arm answering before any scan
--   is consulted. Nor is the dispatch short of work: `g40-goM-is ≡ 0` says
--   `●-goM` declines at neither node, so the tail leg `●-min-★rn-go` is not
--   exercised here either; and both nodes are row instances with an answer
--   (`g40-inst-is ≡ 3`, `g40-cex-is ≡ 0`, `g40-stall-is ≡ 0`).
--   The zero is not an accident of this example: the arithmetic that keeps
--   5 out of A₁'s differences forces its word length ≡ 0 mod 3, which is
--   exactly a length the star branch also reaches — so the two branches of
--   the component collide (both ` fgh ` and ` bcd ` have length 3), and
--   likewise for A₂ mod 2. Independently, a cat with two pumpable
--   components always has two splits of the common multiple of the periods
--   ( ` fgh fgh · ε ` and ` ε · pq pq pq `, both length 6 ) — that is now
--   the lemma `Semilinear ⊕-amb`, with the numbers read off side data by
--   `amb-splits`. So at this shape a zero record — and with it the
--   pre-emption of every scan — comes with the hypothesis of the arm.
--   WHAT REMAINS, restated: the arm is REACHED (the only publisher of its
--   leg at N1) but is never the leg that ANSWERS at these shapes. Whether
--   that is a theorem — two pumpable components force a zero record, hence
--   the exact-distance leg can never be the one that answers a row — is
--   open, and it is the item §9 and the SumDriver §6.5 note now name.
--   CORRECTED BY (41): the collision reading was the wrong half of this
--   paragraph. Battery (41) runs the same arm with NO collision in either
--   component (both positive, minima `2` and `3`, `g41-czrm-is ≡ 0`) and the
--   cat still answers `0`; and the pair the record carries splits the common
--   multiple (`g41-zsp-is`: left halves `12` and `0`), i.e. it is the
--   common-multiple pair of the lemma, not a branch collision.
--   Labels 2871-2921.
g40-f3 : RE
g40-f3 = ( ( $ 'f' ` 2871 ) ● ( ( $ 'g' ` 2872 ) ● ( $ 'h' ` 2873 )
  ` 2874 ) ` 2875 )

nε-g40-f3 : ε∉ g40-f3
nε-g40-f3 = RE.ε∉fst RE.ε∉$

g40-f3★ : RE
g40-f3★ = ( g40-f3 * nε-g40-f3 ` 2876 )

g40-b3 : RE
g40-b3 = ( ( $ 'b' ` 2877 ) ● ( ( $ 'c' ` 2878 ) ● ( $ 'd' ` 2879 )
  ` 2880 ) ` 2881 )

g40-A1 : RE
g40-A1 = ( g40-f3★ + g40-b3 ` 2882 )

g40-p2 : RE
g40-p2 = ( ( $ 'p' ` 2883 ) ● ( $ 'q' ` 2884 ) ` 2885 )

nε-g40-p2 : ε∉ g40-p2
nε-g40-p2 = RE.ε∉fst RE.ε∉$

g40-p2★ : RE
g40-p2★ = ( g40-p2 * nε-g40-p2 ` 2886 )

g40-d2 : RE
g40-d2 = ( ( $ 'd' ` 2887 ) ● ( $ 'e' ` 2888 ) ` 2889 )

g40-A2 : RE
g40-A2 = ( g40-p2★ + g40-d2 ` 2890 )

g40-R1 : RE
g40-R1 = ( g40-A1 ● g40-A2 ` 2891 )

g40-R2 : RE
g40-R2 = ( g40-A1 ● g40-d2 ` 2892 )

g40-w6 : RE
g40-w6 = ( ( $ 'n' ` 2894 ) ● ( ( $ 'o' ` 2895 ) ● ( ( $ 'p' ` 2896 )
  ● ( ( $ 'q' ` 2897 ) ● ( ( $ 'r' ` 2898 ) ● ( $ 's' ` 2899 )
  ` 2900 ) ` 2901 ) ` 2902 ) ` 2903 ) ` 2904 )

g40-L : RE
g40-L = ( ( $ 'k' ` 2893 ) + g40-w6 ` 2905 )

g40-N1 : RE
g40-N1 = ( g40-L ● g40-R1 ` 2920 )

g40-N2 : RE
g40-N2 = ( g40-L ● g40-R2 ` 2921 )

-- 5 = 3 · 1 + 2 · 1, the gap the arm is built for
g40-g : ℕ
g40-g = suc (suc (suc (suc (suc zero))))

-- 0 = no description, 1 = no pair at that gap, 2 = a pair at value 0,
--   3 = a pair elsewhere. One field per 4s: A₁, A₂, R1, R2.
g40-dc? : ( r : RE ) → ( g : ℕ ) → ℕ
g40-dc? r g with Sem-side (lenSL r)
g40-dc? r g | nothing = 0
g40-dc? r g | just sa with Dist? (lenSL r) g sa
g40-dc? r g | just sa | nothing = 1
g40-dc? r g | just sa | just ( zero , _ ) = 2
g40-dc? r g | just sa | just (_ , _) = 3

g40-dc : ℕ
g40-dc = g40-dc? g40-A1 g40-g + g40-dc? g40-A2 g40-g * 4
  + g40-dc? g40-R1 g40-g * 16 + g40-dc? g40-R2 g40-g * 64

g40-dc-is : g40-dc ≡ 101
g40-dc-is = refl

-- the arm's hypothesis, read off the cat's OWN side data: bit 1 = the
--   first component offers a pumpable member, bit 2 = the second.
--   Concrete functions, not a parameterised helper: matching `sdd-cat
--   A₁ A₂ sa sb` needs the INDEX `lenSL r` to REDUCE, which it only
--   does at a closed regex (as in (39)'s `g39-side1`).
g40-hnd1 : ℕ
g40-hnd1 with Sem-side (lenSL g40-R1)
g40-hnd1 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g40-hnd1 | _ = 0

g40-hnd2 : ℕ
g40-hnd2 with Sem-side (lenSL g40-R2)
g40-hnd2 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g40-hnd2 | _ = 0

g40-hnd : ℕ
g40-hnd = g40-hnd1 + g40-hnd2 * 4

g40-hnd-is : g40-hnd ≡ 7
g40-hnd-is = refl

-- the RIGHTS' records: minimum + 1, and whether a ZERO is carried
g40-rec : ℕ
g40-rec = g39-rec? g40-R1 + g39-rec? g40-R2 * 256

g40-rec-is : g40-rec ≡ 257
g40-rec-is = refl

g40-zrm : ℕ
g40-zrm = r32-bit (g39-zr? g40-R1) + r32-bit (g39-zr? g40-R2) * 2

g40-zrm-is : g40-zrm ≡ 3
g40-zrm-is = refl

-- the row's rule masks at the two nodes (bit 1 = N1, bit 2 = N2)
g40-inst : ℕ
g40-inst = r32-bit (r32-inst? g40-L g40-R1 2920)
  + r32-bit (r32-inst? g40-L g40-R2 2921) * 2

g40-inst-is : g40-inst ≡ 3
g40-inst-is = refl

-- does the DISPATCH `●-goM` decline at the node (1 = it declines, the
--   case that would need the tail leg `●-min-★rn-go`)
g40-goM : ℕ
g40-goM = r32-bit (r32-goM✗? g40-L g40-R1 2920)
  + r32-bit (r32-goM✗? g40-L g40-R2 2921) * 2

g40-goM-is : g40-goM ≡ 0
g40-goM-is = refl

g40-cex : ℕ
g40-cex = r32-bit (r32-row✗? g40-L g40-R1 2920)
  + r32-bit (r32-row✗? g40-L g40-R2 2921) * 2

g40-cex-is : g40-cex ≡ 0
g40-cex-is = refl

g40-stall : ℕ
g40-stall = r32-bit (g37-stall? g40-L g40-R1 2920)
  + r32-bit (g37-stall? g40-L g40-R2 2921) * 2

g40-stall-is : g40-stall ≡ 0
g40-stall-is = refl

g40-dist : ℕ
g40-dist = r32-bit (r32-dist? g40-L g40-R1 2920)
  + r32-bit (r32-dist? g40-L g40-R2 2921) * 2

g40-dist-is : g40-dist ≡ 1
g40-dist-is = refl

g40-spec : ℕ
g40-spec = r32-bit (r32-★? g40-L g40-R1 2920)
  + r32-bit (r32-★? g40-L g40-R2 2921) * 2

g40-spec-is : g40-spec ≡ 0
g40-spec-is = refl

g40-pair : ℕ
g40-pair = r32-bit (r32-pair? g40-L g40-R1 2920)
  + r32-bit (r32-pair? g40-L g40-R2 2921) * 2

g40-pair-is : g40-pair ≡ 0
g40-pair-is = refl

-- what the criterion ANSWERS at the two nodes (0 = no record, else the
--   published minimum + 1)
g40-nd : List ℕ
g40-nd = g39-nd? g40-L g40-R1 2920 ∷ g39-nd? g40-L g40-R2 2921 ∷ []

g40-nd-is : g40-nd ≡ ( 1 ∷ 1 ∷ [] )
g40-nd-is = refl

-- ## (41) the arm at a cat whose components carry NO duplicate length
--
--   (40) left its own reading ambiguous: at (40)'s shapes a zero record
--   comes WITH the arm's hypothesis, because excluding the target gap from a
--   component's own differences forces its bounded word to a length the star
--   branch also reaches ( ` fgh ` and ` bcd `, both 3 ). This battery keeps
--   the arm and removes the collision, so the two readings separate.
--
--   THE ARITHMETIC. A component that keeps the cat an `sdd-cat` must carry a
--   UNION (`⊕-merge` turns two leaf sides into leaf data, so two bare stars
--   never reach the cat arms): `A₁ = ( a b c d )★ + x y ` — period 4,
--   bounded branch 2, so its own differences are `0`, `2` mod 4 and it has
--   NO duplicate length (2 is not a multiple of 4). The other component is a
--   BARE star ` ( p q r )★ ` — a pump side, `handle?` answers at it, and its
--   differences are the multiples of 3 only. Gap `7 = 4 · 1 + 3 · 1`:
--   `7 ≡ 3 mod 4` is out of A₁'s differences and `7 ≡ 1 mod 3` is out of
--   the star's. With (40)'s periods (3, 2) that split was impossible — every
--   residue mod 2 or 3 is `0`, `m` or `-m` — which is why (40) could not
--   separate the readings; and a component that is a bare star cannot be
--   pumped at the SAME small period, because two bare stars merge into one
--   pump before the cat is ever reached.
--   The left is the (40) shape one step larger: ` k + n o p q r s t u `,
--   lengths 1 and 8, its ONLY related pair of gap 7. The differential right
--   `R2 = A₁ ● h ` keeps the first factor and drops the pump.
--   Labels 2930-2967, nodes 2990/2991.
--
--   WHAT IT SHOWS — the two readings separate, and the zero is the arm's own.
--     * the components are POSITIVE and collision-free: `g41-crec-is ≡ 1027`
--       (A₁ at minimum `2`, the bare star at `3`) and `g41-czrm-is ≡ 0`
--       (neither carries a zero);
--     * the cat nevertheless carries a zero: `g41-rec-is ≡ 769` (R1 → `0`,
--       its bounded-factor twin → `2`) and `g41-zrm-is ≡ 1`;
--     * and the witness of that zero IS the two-period split: `g41-zsp-is`
--       reads the record's own gap-0 pair as left-halves `12` and `0` — the
--       two members `Semilinear ⊕-amb` builds at the common multiple of 4 and
--       3 — while `g41-amb-is ≡ 97` computes the same split from the SIDE
--       data alone. So the search does read the ambiguity; what it is NOT is a
--       padding of a pair from inside a component (that would leave the two
--       left halves equal).
--     * the arm's reach at the length sets is unchanged from (40):
--       `g41-dc-is ≡ 101`, `g41-hnd-is ≡ 7` — neither component carries a
--       distance-7 pair, the cat publishes `( 0 , 7 )`, the bounded twin has
--       nothing to pump.
--     * and AT THE CAT ITSELF the leg that publishes the zero is neither of
--       those: `g41-rul-is ≡ 2` — the star-record spectrum lift `●-goM-★`
--       answers, while the exact-distance leg declines (it would need a right
--       pair at A₁'s own minimum gap `2`, and the star's differences are
--       multiples of 3). `g41-rul2-is ≡ 0` at the twin: no leg publishes, the
--       dispatch answers from the children.
--     * CLOSED AS A THEOREM for this shape (`Semilinear cross-NRP`): the two
--       members `⊕-amb` builds ARE a related pair of the cat with gap `zero`
--       — the derivation is `seq₁` over `choice-lr` (greedy/Order relates a
--       left and a right injection at ANY trees), the second tree ends in
--       the empty forest `ListU []`, and the balance length is supplied by a
--       member of the union's OTHER branch. What the theorem does not say is
--       that the search's record reads that zero; that is what the masks
--       above measure, and only at these shapes.
--   So "a zero record comes with two pumpable components" is NOT an artefact
--   of (40)'s collisions: at a shape with both components positive the cat
--   still answers `0`, and the pair that answers it is the common-multiple
--   split. What the row does with it cannot be measured at this shape: the
--   node-level masks exceed the corpus budget (see the note at the end of this
--   block), and the cheap masks say the same pre-emption is available here —
--   R1's record carries a zero, which is exactly the bit `●-goM-0ʳ` reads.
g41-w4 : RE
g41-w4 = ( ( $ 'a' ` 2930 ) ● ( ( $ 'b' ` 2931 ) ● ( ( $ 'c' ` 2932 )
  ● ( $ 'd' ` 2933 ) ` 2934 ) ` 2935 ) ` 2936 )

nε-g41-w4 : ε∉ g41-w4
nε-g41-w4 = RE.ε∉fst RE.ε∉$

g41-w4★ : RE
g41-w4★ = ( g41-w4 * nε-g41-w4 ` 2937 )

g41-x2 : RE
g41-x2 = ( ( $ 'x' ` 2938 ) ● ( $ 'y' ` 2939 ) ` 2940 )

g41-A1 : RE
g41-A1 = ( g41-w4★ + g41-x2 ` 2941 )

g41-v3 : RE
g41-v3 = ( ( $ 'p' ` 2942 ) ● ( ( $ 'q' ` 2943 ) ● ( $ 'r' ` 2944 )
  ` 2945 ) ` 2946 )

nε-g41-v3 : ε∉ g41-v3
nε-g41-v3 = RE.ε∉fst RE.ε∉$

g41-v3★ : RE
g41-v3★ = ( g41-v3 * nε-g41-v3 ` 2947 )

g41-R1 : RE
g41-R1 = ( g41-A1 ● g41-v3★ ` 2948 )

g41-h1 : RE
g41-h1 = ( $ 'h' ` 2949 )

g41-R2 : RE
g41-R2 = ( g41-A1 ● g41-h1 ` 2950 )

g41-k1 : RE
g41-k1 = ( $ 'k' ` 2951 )

g41-w8 : RE
g41-w8 = ( ( $ 'n' ` 2952 ) ● ( ( $ 'o' ` 2953 ) ● ( ( $ 'p' ` 2954 )
  ● ( ( $ 'q' ` 2955 ) ● ( ( $ 'r' ` 2956 ) ● ( ( $ 's' ` 2957 )
  ● ( ( $ 't' ` 2958 ) ● ( $ 'u' ` 2959 ) ` 2960 ) ` 2961 ) ` 2962 )
  ` 2963 ) ` 2964 ) ` 2965 ) ` 2966 )

g41-L : RE
g41-L = ( g41-k1 + g41-w8 ` 2967 )

g41-N1 : RE
g41-N1 = ( g41-L ● g41-R1 ` 2990 )

g41-N2 : RE
g41-N2 = ( g41-L ● g41-R2 ` 2991 )

-- 7 = 4 · 1 + 3 · 1, the gap the arm is built for
g41-g : ℕ
g41-g = suc (suc (suc (suc (suc (suc (suc zero))))))

-- the search run at the four length sets, same fields and codes as (40):
--   0 = no description, 1 = no pair at that gap, 2 = a pair at value 0,
--   3 = a pair elsewhere. One field per 4s: A₁, the bare star, R1, R2.
g41-dc : ℕ
g41-dc = g40-dc? g41-A1 g41-g + g40-dc? g41-v3★ g41-g * 4
  + g40-dc? g41-R1 g41-g * 16 + g40-dc? g41-R2 g41-g * 64

g41-dc-is : g41-dc ≡ 101
g41-dc-is = refl

-- the arm's hypothesis, read off the two cats' own side data, as in (40):
--   bit 1 = the first component offers a pumpable member, bit 2 = the second.
g41-hnd1 : ℕ
g41-hnd1 with Sem-side (lenSL g41-R1)
g41-hnd1 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g41-hnd1 | _ = 0

g41-hnd2 : ℕ
g41-hnd2 with Sem-side (lenSL g41-R2)
g41-hnd2 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g41-hnd2 | _ = 0

g41-hnd : ℕ
g41-hnd = g41-hnd1 + g41-hnd2 * 4

g41-hnd-is : g41-hnd ≡ 7
g41-hnd-is = refl

-- the COMPONENTS' own records (minimum + 1) and whether either carries a
--   ZERO: this is what (40) could not arrange. Both are POSITIVE — A₁ at
--   minimum `2` (its `+` cross pair ` x y ` against ` a b c d `) and the bare
--   star at its own period `3` — and neither carries a zero, because neither
--   has a duplicate length: 2 is not a multiple of 4, and a bare star has one
--   word per length.
g41-crec : ℕ
g41-crec = g39-rec? g41-A1 + g39-rec? g41-v3★ * 256

g41-crec-is : g41-crec ≡ 1027
g41-crec-is = refl

g41-czrm : ℕ
g41-czrm = r32-bit (g39-zr? g41-A1) + r32-bit (g39-zr? g41-v3★) * 2

g41-czrm-is : g41-czrm ≡ 0
g41-czrm-is = refl

-- the CATS' records and their zero bits: the cat of two pumpable components
--   answers `0` for ITSELF (the first field, `1` = minimum `0`) while the
--   bounded-factor twin keeps its first factor's `2`.
g41-rec : ℕ
g41-rec = g39-rec? g41-R1 + g39-rec? g41-R2 * 256

g41-rec-is : g41-rec ≡ 769
g41-rec-is = refl

g41-zrm : ℕ
g41-zrm = r32-bit (g39-zr? g41-R1) + r32-bit (g39-zr? g41-R2) * 2

g41-zrm-is : g41-zrm ≡ 1
g41-zrm-is = refl

-- the DUPLICATE LENGTH the lemma `Semilinear ⊕-amb` builds, as its two split
--   points (`Semilinear amb-splits`): 0 = one component offers no handle,
--   else `suc (left-split * 8 + right-split)`. At R1 the common multiple of
--   4 and 3 is 12: ` ( a b c d )³ · ε ` and ` ε · ( p q r )⁴ `, both 12.
g41-ambc? : Maybe ( ℕ × ℕ ) → ℕ
g41-ambc? nothing = 0
g41-ambc? (just ( a , b )) = suc (a * 8 + b)

g41-amb1 : Maybe ( ℕ × ℕ )
g41-amb1 with Sem-side (lenSL g41-R1)
g41-amb1 | just (sdd-cat A₁ A₂ sa sb) = amb-splits A₁ A₂ sa sb
g41-amb1 | _ = nothing

g41-amb2 : Maybe ( ℕ × ℕ )
g41-amb2 with Sem-side (lenSL g41-R2)
g41-amb2 | just (sdd-cat A₁ A₂ sa sb) = amb-splits A₁ A₂ sa sb
g41-amb2 | _ = nothing

g41-amb : ℕ
g41-amb = g41-ambc? g41-amb1 + g41-ambc? g41-amb2 * 4096

g41-amb-is : g41-amb ≡ 97
g41-amb-is = refl

-- AND THE RECORD'S OWN WITNESS: `zeroMin?` at R1 returns a related pair of
--   gap `0`; every tree of the cat is a `PairU`, so the two numbers below are
--   the lengths of its two LEFT halves. `12` and `0`: the pair the record
--   carries is the SPLIT OF THE COMMON MULTIPLE — the same two members
--   `⊕-amb` constructs — not a padding of a pair that lives inside one
--   component (that would give equal left halves).
g41-zsp : Maybe ( ℕ × ℕ )
g41-zsp with KnownM? g41-R1
g41-zsp | just ks with zeroMin? ks
g41-zsp | just ks | just ( q , _ ) with proj₁ q | proj₁ (proj₂ q)
...   | PairU u₁ w₁ | PairU u₂ w₂
    = just ( List.length (proj₁ (flat u₁)) , List.length (proj₁ (flat u₂)) )
g41-zsp | just ks | nothing = nothing
g41-zsp | nothing = nothing

g41-zsp-is : g41-zsp ≡ just ( 12 , zero )
g41-zsp-is = refl

-- WHICH LEG ANSWERS THE CAT ITSELF. The row nodes above are out of budget,
--   but the cat's OWN node is small (its left is A₁), so the (32) leg masks
--   run there. Bits: 1 = `●-dist` (the exact-distance balance), 2 = `●-goM-★`
--   (the star-record spectrum lift), 4 = `●-min-pair-go` (the §6.3 pool),
--   8 = the dispatch `●-goM` DECLINES at the node.
--   Measured at ` R1 = A₁ ● ( p q r )★ `, code `2`: the zero is published by
--   the STAR-RECORD LIFT, not by the exact-distance leg. That leg balances the
--   left's minimum gap against a right pair — A₁'s minimum is `2` and the
--   star's differences are multiples of 3 — so it declines, and yet the
--   record carries the common-multiple pair read above.
--   At the twin ` R2 = A₁ ● h ` no leg publishes (code `0` = none of the
--   three, and the dispatch does NOT decline): the answer there is the first
--   factor's own minimum `2`, the value in `g41-rec-is`. Cost of these two
--   masks: about 40 s added to this module's check, inside the 6G tier.
g41-rul : ℕ
g41-rul = r32-bit (r32-dist? g41-A1 g41-v3★ 2948)
  + r32-bit (r32-★? g41-A1 g41-v3★ 2948) * 2
  + r32-bit (r32-pair? g41-A1 g41-v3★ 2948) * 4
  + r32-bit (r32-goM✗? g41-A1 g41-v3★ 2948) * 8

g41-rul-is : g41-rul ≡ 2
g41-rul-is = refl

g41-rul2 : ℕ
g41-rul2 = r32-bit (r32-dist? g41-A1 g41-h1 2950)
  + r32-bit (r32-★? g41-A1 g41-h1 2950) * 2
  + r32-bit (r32-pair? g41-A1 g41-h1 2950) * 4
  + r32-bit (r32-goM✗? g41-A1 g41-h1 2950) * 8

g41-rul2-is : g41-rul2 ≡ 0
g41-rul2-is = refl

-- NOT MEASURED, and that is reported rather than hidden: the ROW-LEVEL masks
--   at these nodes (`r32-inst?`, `r32-goM✗?`, `r32-row✗?`, `g37-stall?`,
--   `r32-dist?`, `r32-★?`, `r32-pair?`, and the node answer `g39-nd?`) do not
--   finish in the corpus budget at this shape. Measured: the node-answer
--   probe alone ran past 7 minutes and exhausted a 10 GB heap; the same set at
--   the earlier design of this battery (periods 4 and 5, gap 9, a left word of
--   length 10) exhausted 14 GB in 18 minutes. The (40) nodes answer in seconds
--   because their rights carry a zero, and every leg of the `●` chain that
--   costs real work is behind that answer. What the cheap masks above DO pin
--   is the fact the row would rest on: R1's record carries a zero, so at
--   ` N1 = L ● R1 ` the zero arm `●-goM-0ʳ` (MinGap `mgp-●-0ʳ`, which reads
--   exactly that bit) answers before any scan — the same pre-emption (40)
--   measured, now at a shape where the zero is NOT a collision inside a
--   component.
```


```agda
-- ## (42) can a TWO-PUMP cat keep its record clear of ZERO? Two cats built
--   for the question, and the answer the machine gives at both is the same:
--   no. The third candidate — the one shape that could still let the arm
--   decide — is §7 (43) below.
--
--   (41) ended on a fact and a gap. The fact: at a two-pump cat the record
--   carries a zero, and the `●` dispatch tries the zero arm `●-goM-0ʳ`
--   (MinGap `mgp-●-0ʳ`, which reads exactly that bit) BEFORE `●-goM-d`,
--   whose first leg is `●-dist` — the leg whose right-factor search is
--   `Semilinear Dist?`, whose two-pump arm is the one reached here. So at
--   that shape the arm cannot be the leg that answers. The gap: whether that
--   is a law or an accident of one shape. For arm (b) to DECIDE a row the
--   right factor `S = A₁ ● A₂` must
--     (i) offer BOTH pumps — `handle?` answers at each side, the arm's own
--         hypothesis;
--     (ii) keep the target gap out of each component's OWN differences, so
--         that only the two-pump arm reaches it (otherwise the single-
--         component lift answers first and the row proves nothing about (b));
--     (iii) carry NO zero of its own. A known record with a zero turns the
--         zero arm on; a record the search leaves unknown (`nothing`) would
--         let the dispatch through to `●-dist`, so the mask reads both: `0`
--         in the record field below means UNKNOWN, `1` means a zero, `≥ 2`
--         means a positive minimum.
--   This battery builds (i) and (ii) deliberately and measures (iii).
--
--   THE SAMPLE. (41)'s ` A₁ = ( ( a b c d )★ + x y ) ` is kept — period 4,
--   bounded branch `2`, differences `0`, `± 2` mod 4, one word per length,
--   so no zero of its own (`g41-crec-is`) — against two second factors:
--     D1 = ` A₁ ● ( ( p q r )★ + t ) `. The second component is a MIXED
--       UNION — a period-3 star beside the single letter `t ` — whose side
--       IS a pump, so `handle?` answers at it; its lengths are
--       {0,1,3,6,9,…}, one word per length, so no zero either. Target gap
--       `7 = 4 · 1 + 3 · 1`: out of A₁ (`7 ≡ 3 mod 4`), and out of the
--       union — a length `n ≡ 0 mod 3` forces `n + 7 ≡ 1 mod 3`, and the
--       only length `≡ 1 mod 3` is `1 < 7`. In the Minkowski sum `7` has
--       exactly ONE split, `4 + 3`: `0 + 7`, `2 + 5`, `6 + 1` all miss.
--     D2 = ` A₁ ● ( m n o p q )★ `. A BARE star, period 5. Target gap
--       `9 = 4 · 1 + 5 · 1`: out of A₁ (`9 ≡ 1 mod 4`), out of the star
--       (not a multiple of 5), and again the split is unique, `4 + 5`.
--   In both, the pair at the target is `( 0 , g )`: both factors take their
--   empty forest at `0`, and `g` is reached only by walking one period of
--   EACH — which is exactly the two-pump arm's shape, and neither component
--   can supply it alone.
--   The CONTROL is (41)'s twin ` A₁ ● h ` (already pinned there): the second
--   component is a single letter, `handle?` declines, and the record is
--   POSITIVE. That is the one configuration in which the record stays clear
--   of a zero, and it is reached by taking a pump AWAY.
--
--   MEASURED: at both shapes the arm's hypothesis holds and the zero is
--   there anyway.
--     * `g42-hnd-is ≡ 15` = bits {1,2} at EACH cat: both components offer a
--       pumpable member, which is (i);
--     * `g42-dc1-is` / `g42-dc2-is` are the `Dist?` run at the three length
--       sets with (40)'s codes (`0` no description, `1` no pair at the gap,
--       `2` a pair at value `0`, `3` a pair elsewhere), fields A₁, the second
--       factor, the cat: `37` at both, i.e. NEITHER component has a pair at
--       the target and the cat has one at value `0` — which is (ii): the
--       single-component lift has nothing to lift, so the answer can only
--       come from pumping both;
--     * the components themselves stay clean: `g42-crec-is ≡ 1539` (the
--       mixed union at its minimum `2`, the bare star at its period `5`) and
--       `g42-czrm-is ≡ 0` — neither carries a zero;
--     * and the cats do not: `g42-rec-is ≡ 257` (BOTH records are KNOWN and
--       publish the minimum `0`) and `g42-zrm-is ≡ 3`.
--   So in this sample a two-pump cat never keeps its record clear: the zero
--   is in the cat's own language, by the two pumps, from components that
--   have none. Read against the dispatch order, that is why no row was found
--   where arm (b) decides one — at any node whose right is such a cat, the
--   pre-empting zero arm's hypothesis is satisfied, and it is tried before
--   the leg that would run the arm.
--   WHICH LEG COMPUTES THESE CATS' OWN RECORDS is measured at D1 and not at
--   the others: `g42-rul1-is ≡ 3` — at the node ` A₁ ● ( ( p q r )★ + t ) `
--   BOTH `●-dist` and the star-record lift reach it, where at (41)'s cat the
--   exact-distance leg declined (`g41-rul-is ≡ 2`). The reading and its
--   limit are spelled out at that definition; the short version is that the
--   exact-distance LEG decides that node, using the right's own minimum pair
--   — the single-component lift, arm (a). That is not a counterexample to
--   what this battery is about: the two-pump ARM (b) lives inside `Dist?` at
--   a CONCATENATION, so it is consulted only at a node whose right factor is
--   itself a two-pump cat, and at such a node the measured fact is the one
--   above — the right's record carries a zero, which the dispatch reads
--   first.
--   COST OF THIS ONE MASK, recorded: with the description-level masks alone
--   this battery checks in seconds (the module was at ~19 s); adding the
--   (41) leg idiom at one node takes this module to ~60 s, the same figure
--   (41) reports for that idiom. It stays inside the 6 GB tier the chain
--   uses, so it is kept; D2 and D₃ are left without it.
--
--   WHAT THIS DOES NOT SETTLE, stated exactly. The four cats here and in
--   (43), counting (41)'s, are a SAMPLE, not a proof: "two pumpable
--   components force a zero RECORD" is still the
--   open statement of Semilinear §9, and `cross-NRP` proves only the zero
--   PAIR at the top-`+`-over-a-bare-star shape. The one behaviour that
--   WOULD let the arm decide a row — a two-pump cat whose record the search
--   leaves UNKNOWN (`0` in the record field) — was looked for and is
--   reported at (43): a cat of two MIXED UNIONS, the shape with no
--   star-shaped factor for any record leg to read, publishes `0` as well.
--   The row-level masks at these cats are NOT run here: the (41) entry
--   records what they cost at the same shape family (past 7 min, 10 GB).
g42-t1 : RE
g42-t1 = ( $ 't' ` 2995 )

g42-B1 : RE
g42-B1 = ( g41-v3★ + g42-t1 ` 2996 )

g42-D1 : RE
g42-D1 = ( g41-A1 ● g42-B1 ` 2997 )

g42-w5 : RE
g42-w5 = ( ( $ 'm' ` 2998 ) ● ( ( $ 'n' ` 2999 )
  ● ( ( $ 'o' ` 3000 ) ● ( ( $ 'p' ` 3001 ) ● ( $ 'q' ` 3002 )
  ` 3003 ) ` 3004 ) ` 3005 ) ` 3006 )

nε-g42-w5 : ε∉ g42-w5
nε-g42-w5 = RE.ε∉fst RE.ε∉$

g42-w5★ : RE
g42-w5★ = ( g42-w5 * nε-g42-w5 ` 3007 )

g42-D2 : RE
g42-D2 = ( g41-A1 ● g42-w5★ ` 3008 )

-- 7 = 4 · 1 + 3 · 1 and 9 = 4 · 1 + 5 · 1, the two-pump gaps
g42-g1 : ℕ
g42-g1 = suc (suc (suc (suc (suc (suc (suc zero))))))

g42-g2 : ℕ
g42-g2 = suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))

-- `Dist?` at the three length sets, (40)'s codes, fields A₁ / second factor
--   / cat. The prediction the design was built for is `37`: no pair in
--   either component, a pair at value 0 at the cat.
g42-dc1 : ℕ
g42-dc1 = g40-dc? g41-A1 g42-g1 + g40-dc? g42-B1 g42-g1 * 4
  + g40-dc? g42-D1 g42-g1 * 16

g42-dc1-is : g42-dc1 ≡ 37
g42-dc1-is = refl

g42-dc2 : ℕ
g42-dc2 = g40-dc? g41-A1 g42-g2 + g40-dc? g42-w5★ g42-g2 * 4
  + g40-dc? g42-D2 g42-g2 * 16

g42-dc2-is : g42-dc2 ≡ 37
g42-dc2-is = refl

-- the arm's hypothesis at the two cats: bit 1 = the first component offers a
--   pumpable member, bit 2 = the second
g42-hnd1 : ℕ
g42-hnd1 with Sem-side (lenSL g42-D1)
g42-hnd1 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g42-hnd1 | _ = 0

g42-hnd2 : ℕ
g42-hnd2 with Sem-side (lenSL g42-D2)
g42-hnd2 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g42-hnd2 | _ = 0

g42-hnd : ℕ
g42-hnd = g42-hnd1 + g42-hnd2 * 4

g42-hnd-is : g42-hnd ≡ 15
g42-hnd-is = refl

-- the COMPONENTS' records and zero bits: both positive, neither carries a
--   zero — the mixed union at minimum `2` (its word ` p q r `, length 3,
--   against its bounded branch ` t `, length 1: the cross pair runs the star
--   ABOVE the letter, since `choice-lr` orders a left injection over a right
--   one, never the reverse), the bare star at its period `5`
g42-crec : ℕ
g42-crec = g39-rec? g42-B1 + g39-rec? g42-w5★ * 256

g42-crec-is : g42-crec ≡ 1539
g42-crec-is = refl

g42-czrm : ℕ
g42-czrm = r32-bit (g39-zr? g42-B1) + r32-bit (g39-zr? g42-w5★) * 2

g42-czrm-is : g42-czrm ≡ 0
g42-czrm-is = refl

-- THE QUESTION: do the two-pump cats keep their records clear? `0` would be
--   UNKNOWN (the one behaviour that would let `●-dist` through), `1` a zero.
g42-rec : ℕ
g42-rec = g39-rec? g42-D1 + g39-rec? g42-D2 * 256

g42-rec-is : g42-rec ≡ 257
g42-rec-is = refl

g42-zrm : ℕ
g42-zrm = r32-bit (g39-zr? g42-D1) + r32-bit (g39-zr? g42-D2) * 2

g42-zrm-is : g42-zrm ≡ 3
g42-zrm-is = refl
```

```agda
-- ## (43) THE ESCAPE HATCH FOR ARM (b): A TWO-PUMP CAT WHOSE TWO FACTORS
--   ARE BOTH MIXED UNIONS — so no record leg has a star-shaped factor to
--   read, and the hope is that the cat leaves its record UNKNOWN. If it
--   did, the zero arm `●-goM-0ʳ` would have nothing to read, `●-goM-d`
--   would run, and the leg whose right-side search is `Dist?` would be the
--   one publishing. Measured: it does not.
--   STATUS SINCE (47): this shape is inside a THEOREM. `choice-ll` lifts a
--   star branch's pair into the union, so `Semilinear two∪-zero-pair` builds
--   the zero pair of `g42-D3` at the product of the two body lengths and
--   `g47-D3-mz` states the record half there. The measurements below are
--   unchanged and are still what shows the SEARCH publishing; the answer at
--   this shape no longer depends on this sample.
--
--   THE SHAPE. Both factors are a star beside a bounded branch, at
--   DIFFERENT periods, with disjoint branch lengths so neither factor has a
--   duplicate length:
--     A₃ = ` ( ( a b )★ + c d e ) ` — period 2, bounded 3;
--     B₃ = ` ( ( p q r )★ + s t ) ` — period 3, bounded 2;
--     D₃ = ` A₃ ● B₃ `, target gap `5 = 2 · 1 + 3 · 1`.
--
--   MEASURED.
--     * `g42-hnd3-is ≡ 3` — both factors offer a pumpable member: the
--       two-pump arm's hypothesis holds here too;
--     * `g42-crec3-is ≡ 514` and `g42-czrm3-is ≡ 0` — both FACTORS publish
--       positive records (each at minimum `1`, its star step against its own
--       bounded branch through `choice-lr`) and neither carries a zero;
--     * `g42-rec3-is ≡ 1` — the CAT publishes the minimum `0`, and
--       `g42-zrm3-is ≡ 1`. The record is not left unknown: the escape hatch
--       does not appear at this shape.
--   So across (41)'s cat, (42)'s two cats and this one — a union-over-a-
--   star, a union-over-a-bare-star-of-another-period, and a
--   mixed-union-over-a-mixed-union — every cat whose two components are
--   pumpable publishes a zero, from components that carry none.
--
--   WHERE THIS SHAPE IS WEAKER THAN (42), stated so the sample is not
--   over-read: condition (ii) of the (42) header FAILS here. `g42-dc3-is ≡
--   55` reads A₃ = `3`, B₃ = `1`, D₃ = `3`: A₃ already has a pair at gap 5
--   (`3 → 8`, its bounded branch against four star steps), so the
--   single-component lift reaches the cat's gap and the two-pump arm is NOT
--   singled out; at the cat the answer comes back with a NON-zero first
--   value, so the pair the cat arm builds first is not the value-`0` split,
--   which does exist by arithmetic (` 2 + 3 ` and ` 3 + 2 `, one period of
--   each factor, and both factors also have their empty forest at `0`).
--   (42) is the battery that isolates the arm; this one only asks about the
--   record. (A₃'s minimum `1` is its own cross pair — the
--   letter `c d e ` measured 3 against a star step measured 4, through
--   `choice-lr` — not the gap-5 pair; neither number is what the escape
--   hatch would turn on.)
g42-w2 : RE
g42-w2 = ( ( $ 'a' ` 3009 ) ● ( $ 'b' ` 3010 ) ` 3011 )

nε-g42-w2 : ε∉ g42-w2
nε-g42-w2 = RE.ε∉fst RE.ε∉$

g42-w2★ : RE
g42-w2★ = ( g42-w2 * nε-g42-w2 ` 3012 )

g42-c3 : RE
g42-c3 = ( ( $ 'c' ` 3013 ) ● ( ( $ 'd' ` 3014 ) ● ( $ 'e' ` 3015 )
  ` 3016 ) ` 3017 )

g42-A3 : RE
g42-A3 = ( g42-w2★ + g42-c3 ` 3018 )

g42-f2 : RE
g42-f2 = ( ( $ 's' ` 3019 ) ● ( $ 't' ` 3020 ) ` 3021 )

g42-B3 : RE
g42-B3 = ( g41-v3★ + g42-f2 ` 3022 )

g42-D3 : RE
g42-D3 = ( g42-A3 ● g42-B3 ` 3023 )

-- 5 = 2 · 1 + 3 · 1
g42-g3 : ℕ
g42-g3 = suc (suc (suc (suc (suc zero))))

g42-dc3 : ℕ
g42-dc3 = g40-dc? g42-A3 g42-g3 + g40-dc? g42-B3 g42-g3 * 4
  + g40-dc? g42-D3 g42-g3 * 16

g42-dc3-is : g42-dc3 ≡ 55
g42-dc3-is = refl

g42-hnd3 : ℕ
g42-hnd3 with Sem-side (lenSL g42-D3)
g42-hnd3 | just (sdd-cat A₁ A₂ sa sb)
  = r32-bit (is-just (handle? A₁ sa))
  + r32-bit (is-just (handle? A₂ sb)) * 2
g42-hnd3 | _ = 0

g42-hnd3-is : g42-hnd3 ≡ 3
g42-hnd3-is = refl

-- the FACTORS' records first: both are mixed unions, both must be positive
g42-crec3 : ℕ
g42-crec3 = g39-rec? g42-A3 + g39-rec? g42-B3 * 256

g42-crec3-is : g42-crec3 ≡ 514
g42-crec3-is = refl

g42-czrm3 : ℕ
g42-czrm3 = r32-bit (g39-zr? g42-A3) + r32-bit (g39-zr? g42-B3) * 2

g42-czrm3-is : g42-czrm3 ≡ 0
g42-czrm3-is = refl

-- THE QUESTION: the cat's own record. `0` would be the escape hatch.
g42-rec3 : ℕ
g42-rec3 = g39-rec? g42-D3

g42-rec3-is : g42-rec3 ≡ 1
g42-rec3-is = refl

g42-zrm3 : ℕ
g42-zrm3 = r32-bit (g39-zr? g42-D3)

g42-zrm3-is : g42-zrm3 ≡ 1
g42-zrm3-is = refl

-- WHICH LEG REACHES THE CAT'S OWN RECORD, measured at D1 with the (41)
--   idiom: bits 1 = `●-dist`, 2 = `●-goM-★`, 4 = `●-min-pair-go`, 8 = the
--   dispatch DECLINES. The left is (41)'s A₁ at the node ` A₁ ● ( ( p q r )★
--   + t ) `, so this is the cat's own node. Measured `3`: at THIS cat both
--   `●-dist` and the star-record lift reach it, where at (41)'s cat the
--   exact-distance leg DECLINED and only the lift answered (`g41-rul-is ≡
--   2`). The difference is the right factor: (41)'s is a bare star whose
--   differences are multiples of `3`, which do not balance A₁'s own minimum
--   pair `2`; this one is the mixed union, whose minimum pair IS `2`
--   (`g42-crec-is`), and balance is all `●-dist` asks for. Read against the
--   dispatch order — the left's zero, the exact single-valued lift, then
--   `●-dist`, then the lift — neither zero arm applies here (`g42-czrm-is`:
--   both factors zero-free) and the right HAS related pairs, so the exact
--   lift is out: at this node `●-dist` is the leg that decides. Which is
--   arm (a), the single-component lift, not arm (b): the gap it balances is
--   the right's OWN minimum pair. Not measured at D2 or D₃.
g42-rul1 : ℕ
g42-rul1 = r32-bit (r32-dist? g41-A1 g42-B1 2997)
  + r32-bit (r32-★? g41-A1 g42-B1 2997) * 2
  + r32-bit (r32-pair? g41-A1 g42-B1 2997) * 4
  + r32-bit (r32-goM✗? g41-A1 g42-B1 2997) * 8

g42-rul1-is : g42-rul1 ≡ 3
g42-rul1-is = refl

```

```agda
-- ## (44) A MIXED UNION UNDER A CONCATENATION: THE ARM THAT IS NOT
--   REACHED, AND WHAT ANSWERS AT THOSE NODES ANYWAY.
--
--   THE CLAIM BEING TESTED. §6.3's union dispatch is keyed to the RIGHT
--   BEING a `+` REGEX: `●-min-pair-∪?` runs `mix-union? s`, and that
--   function only walks a TOP-LEVEL `+` spine (`mix-union? ( s₁ + s₂ ` loc )`).
--   The audit records the consequence as an UN-MEASURED shape: a right
--   whose mixed union sits UNDER a concatenation,
--   ` ( ( d ● d )★ + e e e ) ● f `, with the note "read from the SIDE the
--   descriptor already computes it would be".
--
--   THE SHAPE. Rights:
--     S₁ = ` ( ( d ● d )★ + e e e ) ● f ` — the audit's shape;
--     S₂ = ` ( ( d ● d ) + b b c ) ● f ` — the same shape with every
--          branch bounded;
--     S₃ = ` ( ( d ● d )★ + e e e ) ` — the IDENTICAL union as a top-level
--          right, the control that isolates the one difference: depth.
--   Lefts: the star-free ` ( b ● b ) + b ` (the (29) left, minimum `1`) —
--   the left this arm serves — and (33)'s star-containing `+` left, with
--   (32)'s `r32-L1` at the top-level control. N1–N6 pair them off.
--
--   MEASURED.
--     * `g44-mu-is ≡ 4` — `mix-union?` recognises S₃ and declines on S₁
--       and S₂. The blindness is the DEPTH, not the union;
--     * `g44-pair-is ≡ 4` — the same contrast at the scan itself: with the
--       star-free left and the union one `●` deep (N2) `●-min-pair-go`
--       DECLINES; with the identical union at top level (N6) it PUBLISHES.
--       Bit 2 (N3) is the second, unrelated reason the arm is out of reach
--       at the nodes this row asks about: it sits under `●-min-pair`, which
--       asks `sf? l`, so at a star-containing left the whole §6.3 scan
--       declines whatever the right is;
--     * and the missing arm costs nothing here: `g44-rule-is ≡ 0` — at ALL
--       SIX nodes the first record-level rule to publish is `●-dist`, the
--       exact-distance rule; `g44-rn-is ≡ 7` — the re-association bridge
--       publishes at each of the three star-left nodes as well;
--       `g44-resid-is ≡ 0` — the residual conjunction (record-level list
--       AND bridge both declining), the shape the row still asks about, is
--       FALSE at every one; `g44-stall-is ≡ 0` and `g44-nd-is ≡ 1118481` —
--       all six publish, every one at minimum `0`.
--   So the audit's sentence is measured rather than read off the code: at
--   six nodes of this right shape the arm is not reached, something else
--   answers, and not one of the nodes is a residual instance.
--
--   WHAT THE DESIGN GOT WRONG, recorded. S₂ was built as the control with a
--   POSITIVE record — a real positive minimum, no zero, so a scan would be
--   forced. It has NO ordered pair at all. `g44-rec-is ≡ 2` reads S₁ = `2`
--   (minimum `1`: the union's `choice-lr` pair runs the star's two-step
--   tree, length 4, above ` e e e `, length 3) and S₂ = `0`. And
--   `mgapSC ≡ nothing` is ambiguous — a don't-know, or the EMPTY record —
--   so `g44-s2-pub`/`g44-s2-empty` pin which one: `KnownM?` PUBLISHES at
--   S₂ (it is star-free, exactly as `KnownM?-sf` says) while `mgapSC` says
--   nothing, i.e. the record is PUBLISHED and EMPTY (`¬ NRP`). No branch of
--   S₂ carries an ordered pair: ` d ● d ` has none (the order is
--   irreflexive — `seq₁` and `choice-ll` both recurse on something
--   smaller), and the union's `choice-lr` pair puts the SHORTER tree first,
--   which `NRP` refuses. S₂ is kept as the pair-free member of the family;
--   the "positive record, no zero arm" case is (42)/(43)'s.
--
--   COST. With all six nodes this battery is cheap: `SumTests` checks in
--   ~23 s. One caution learned while measuring it: the SAME masks written
--   as one packed ill-typed tuple in a scratch probe ran past 15 minutes
--   without finishing, so an unaffordable-looking number there was the
--   probe's shape, not the corpus's.
g44-b : RE
g44-b = $ 'b' ` 3024

g44-b2 : RE
g44-b2 = ( g44-b ● g44-b ` 3025 )

g44-c3 : RE
g44-c3 = ( g44-b2 ● r32-c ` 3030 )

g44-L : RE
g44-L = g44-b2 + g44-b ` 3041

g44-S1 : RE
g44-S1 = ( r32-d2★ + sf29-e3 ` 3031 ) ● r32-f ` 3032

g44-S2 : RE
g44-S2 = ( r32-d2 + g44-c3 ` 3033 ) ● r32-f ` 3034

g44-S3 : RE
g44-S3 = r32-d2★ + sf29-e3 ` 3035

-- the CONTROL for the shape: the SAME left, the IDENTICAL union as a
--   top-level right. Read with the bit at N2, this isolates the one
--   difference the audit names — the union being one `●` deep.
g44-N6 : RE
g44-N6 = ( g44-L ● g44-S3 ` 3042 )

g44-N1 : RE
g44-N1 = ( r33-L1 ● g44-S1 ` 3036 )

g44-N2 : RE
g44-N2 = ( g44-L ● g44-S1 ` 3037 )

g44-N3 : RE
g44-N3 = ( r33-L1 ● g44-S2 ` 3038 )

g44-N4 : RE
g44-N4 = ( g44-L ● g44-S2 ` 3039 )

g44-N5 : RE
g44-N5 = ( r32-L1 ● g44-S3 ` 3040 )

-- `mix-union?` is a function of the right regex ALONE: bits 1 = S₁ (the
--   shape, one `●` deep), 2 = S₂ (bounded twin), 4 = S₃ (the same union
--   at top level).
g44-mu : ℕ
g44-mu = r32-bit (is-just (mix-union? g44-S1))
  + r32-bit (is-just (mix-union? g44-S2)) * 2
  + r32-bit (is-just (mix-union? g44-S3)) * 4

g44-mu-is : g44-mu ≡ 4
g44-mu-is = refl

-- the records of the two rights: fields are `suc (minimum)` where an
--   ORDERED pair exists, 0 where `mgapSC` says nothing. Measured: S₁ =
--   `2`, its minimum is `1` — the union's `choice-lr` pair runs the star's
--   two-step tree (length 4) above ` e e e ` (length 3), the deficit pair
--   the record reads; S₂ = `0`, and `g44-s2-empty` below says WHICH `0`
--   this is: the record is PUBLISHED and EMPTY (`¬ NRP`), not missing.
--   Every branch of S₂ is bounded and self-pair-free (` d ● d ` carries no
--   ordered pair — the order is irreflexive — and the union's `choice-lr`
--   pair has the shorter tree FIRST, which `NRP` refuses), so no ordered
--   pair exists. This is the shape the header guessed WRONG: it asked for a
--   POSITIVE record and got the empty one.
g44-rec : ℕ
g44-rec = g39-rec? g44-S1 + g39-rec? g44-S2 * 256

g44-rec-is : g44-rec ≡ 2
g44-rec-is = refl

-- which of the two `0`s S₂ is: `KnownM?` PUBLISHES at it (star-free, as
--   `KnownM?-sf` says) while `mgapSC` returns nothing — an EMPTY record,
--   not a don't-know.
g44-s2-pub : is-just (KnownM? g44-S2) ≡ true
g44-s2-pub = refl

g44-s2-empty : mgapSC g44-S2 ≡ nothing
g44-s2-empty = refl

-- the §6.3 pair-set scan. Bit 1 = the audit's node N2: star-free LEFT
--   (the left that arm serves), right a mixed union ONE `●` DEEP. Bit 2 =
--   the same right shape under a star-containing left: out of the scan by
--   its own `sf?` hypothesis, a second and unrelated reason. Bit 4 = the
--   CONTROL, the same left with the identical union as a TOP-LEVEL right:
--   the only difference is the depth, so bit 4 against bit 1 IS the audit's
--   claim.
g44-pair : ℕ
g44-pair = r32-bit (r32-pair? g44-L g44-S1 3037)
  + r32-bit (r32-pair? r33-L1 g44-S2 3038) * 2
  + r32-bit (r32-pair? g44-L g44-S3 3042) * 4

g44-pair-is : g44-pair ≡ 4
g44-pair-is = refl

-- which record-level rule answers at each node, with the (34) idiom, one
--   octal digit per node: 0 = `●-dist`, 1 = `●-goM-★`, 2..6 = a star scan,
--   3 = the §6.3 pair-set scan, 7 = NO record-level rule. Node order: N1,
--   N2, N3, N4, N5, N6.
g44-rule : ℕ
g44-rule = r34-rule r33-L1 g44-S1 3036 + r34-rule g44-L g44-S1 3037 * 8
  + r34-rule r33-L1 g44-S2 3038 * 64 + r34-rule g44-L g44-S2 3039 * 512
  + r34-rule r32-L1 g44-S3 3040 * 4096 + r34-rule g44-L g44-S3 3042 * 32768

g44-rule-is : g44-rule ≡ 0
g44-rule-is = refl

-- the bridge, and the residual conjunction (record-level list declines AND
--   the bridge declines) — the shape the row still asks about. Only the
--   star-containing nodes: the bridge runs where `●-goM` declines and the
--   star-free nodes are settled by `KnownM?-sf`.
g44-rn : ℕ
g44-rn = r32-bit (r33-rn? r33-L1 g44-S1 3036) * 1
  + r32-bit (r33-rn? r33-L1 g44-S2 3038) * 2
  + r32-bit (r33-rn? r32-L1 g44-S3 3040) * 4

g44-rn-is : g44-rn ≡ 7
g44-rn-is = refl

g44-resid : ℕ
g44-resid = r32-bit (r34-resid? r33-L1 g44-S1 3036) * 1
  + r32-bit (r34-resid? r33-L1 g44-S2 3038) * 2
  + r32-bit (r34-resid? r32-L1 g44-S3 3040) * 4

g44-resid-is : g44-resid ≡ 0
g44-resid-is = refl

-- the nodes publish (0 = every one publishes, 1 = some stall):
g44-stall : ℕ
g44-stall = r32-bit (Bool.not (is-just (KnownM? g44-N1))) * 1
  + r32-bit (Bool.not (is-just (KnownM? g44-N2))) * 2
  + r32-bit (Bool.not (is-just (KnownM? g44-N3))) * 4
  + r32-bit (Bool.not (is-just (KnownM? g44-N4))) * 8
  + r32-bit (Bool.not (is-just (KnownM? g44-N5))) * 16
  + r32-bit (Bool.not (is-just (KnownM? g44-N6))) * 32

g44-stall-is : g44-stall ≡ 0
g44-stall-is = refl

-- and what the criterion ANSWERS at each node (packed record fields, base
--   16: `suc (minimum)` where an ordered pair exists, 0 where `mgapSC`
--   says nothing — read with `g44-stall`, which separates an EMPTY record
--   from a don't-know). Node order: N1, N2, N3, N4, N5, N6.
g44-nd : ℕ
g44-nd = g39-rec? g44-N1 + g39-rec? g44-N2 * 16 + g39-rec? g44-N3 * 256
  + g39-rec? g44-N4 * 4096 + g39-rec? g44-N5 * 65536
  + g39-rec? g44-N6 * 1048576

g44-nd-is : g44-nd ≡ 1118481
g44-nd-is = refl
```

```agda
-- ## (45) THE LAST `Sem-side` GAP, LOOKED AT FROM A NODE.
--
--   Semilinear §9 lists two shapes whose SIDE the descriptor declines, and
--   one of them is PINNED BUT NEVER USED: a `mon` whose BODY's side is a
--   concatenation — `mon-side`/`spine-of?` refuse an `sdd-cat`, no single
--   spine view walks it — at
--   ` ( ( ( b ● b + b ) + ( b ● b )★ ) ● ( b ● b ) )★ ` (`sd-⊕∪★`). The
--   audit's claim is that a declined side is HARMLESS, because
--   `noSide-zeroPair` builds a gap-0 pair for ANY no-side regex and
--   `noSide-zeroMin` then makes a zero arm answer — but that was measured
--   only at (26)/(27)'s own witness and at (39)'s `mon` nodes. Here the §9
--   witness goes INTO nodes: as a `●` right with a star-free left (N1), as
--   a `●` left (N2), as a `●` right with (33)'s star-containing left (N3,
--   a row instance by shape), and as a `+` branch (N4).
--
--   MEASURED.
--     * `g45-side-is ≡ 132` — the decline, at THESE labels: the body's
--       side IS in hand (code 4 = `sdd-cat`), the star over it is
--       `nothing` (code 8). The gap is exactly the `mon` clause;
--     * `g45-ns-rec-is ≡ 1` and `g45-ns-zrm-is ≡ 1` — the no-side regex
--       still carries a record, and its minimum is `0`, the pair
--       `noSide-zeroPair` builds; the ZERO BIT that the arms read is set;
--     * `g45-stall-is ≡ 0` — no node stalls; `g45-nd-is ≡ 4369` = fields
--       [1,1,1,1] — every one of the four answers with minimum `0`;
--       `g45-zrm-is ≡ 15` — and each node's own record carries the zero
--       bit. Since the factor that carries it is `g45-ns` itself
--       (`g45-ns-zrm`), the arm that is available at each node is the one
--       that reads its side: `●-goM-0ʳ` at N1 and N3, `●-goM-0ˡ` at N2,
--       `mgp-+ˡ0` at N4 — the dispatch order of §6.5, not a separate
--       measurement per arm;
--     * `g45-rn-is ≡ 1` and `g45-resid-is ≡ 0` — at the row instance N3
--       the bridge publishes too, and the residual conjunction is FALSE.
--   So the last standing description gap does not produce a residual
--   instance: it produces a regex whose record is a ZERO, which is exactly
--   the shape the zero arms are keyed to.
--
--   A READING THE MACHINE CORRECTED. The body ` ( ( b ● b + b ) + ( b ● b
--   )★ ) ● ( b ● b ) ` was expected to carry a POSITIVE record (the inner
--   union's `choice-lr` pair, ` b●b ` length 2 over ` b ` length 1). It
--   carries a ZERO: `g39-rec? g45-body` is `1`, i.e. minimum `0` — the
--   outer union has an EQUAL-length pair, ` LeftU (b●b) ` (length 2) above
--   ` RightU ` of one star copy of ` b●b ` (also 2). Harmless here, and it
--   says something about the witness: its star inherits the zero honestly,
--   but the body alone would already have armed the zero path. What the
--   example still demonstrates is the point of the battery — a DECLINED
--   SIDE, which no record leg can describe, and a node that answers `0`
--   anyway.
g45-body : RE
g45-body = ( ( mb2 + star-b2b ` 3043 ) ● b2b ` 3044 )

g45-ns : RE
g45-ns = ( g45-body * ( RE.ε∉snd nε-b2b ) ` 3045 )

g45-N1 : RE
g45-N1 = ( sf29-L ● g45-ns ` 3046 )

g45-N2 : RE
g45-N2 = ( g45-ns ● sf29-R2 ` 3047 )

g45-N3 : RE
g45-N3 = ( r33-L1 ● g45-ns ` 3048 )

g45-N4 : RE
g45-N4 = ( g45-ns + sf29-R2 ` 3049 )

-- the decline, at THIS label: the body's side IS in hand (code 4 =
--   `sdd-cat`), the star over it is `nothing` (code 8).
g45-side1 : ℕ
g45-side1 with Sem-side (lenSL g45-body)
g45-side1 | just (sdd-cat _ _ _ _) = 4
g45-side1 | _ = 0

g45-side2 : ℕ
g45-side2 with Sem-side (lenSL g45-ns)
g45-side2 | nothing = 8
g45-side2 | _ = 0

g45-side : ℕ
g45-side = g45-side1 + g45-side2 * 16

g45-side-is : g45-side ≡ 132
g45-side-is = refl

-- the no-side regex's OWN record: expected `1`, i.e. the minimum is `0` —
--   the pair `noSide-zeroPair` builds for any declined side.
g45-ns-rec : ℕ
g45-ns-rec = g39-rec? g45-ns

g45-ns-rec-is : g45-ns-rec ≡ 1
g45-ns-rec-is = refl

-- and the zero bit of that record, which is what the arms read:
g45-ns-zrm : ℕ
g45-ns-zrm = r32-bit (g39-zr? g45-ns)

g45-ns-zrm-is : g45-ns-zrm ≡ 1
g45-ns-zrm-is = refl

-- the four nodes: publish (bit set = STALL), their records, and the zero
--   bit of each.
g45-stall : ℕ
g45-stall = r32-bit (Bool.not (is-just (KnownM? g45-N1))) * 1
  + r32-bit (Bool.not (is-just (KnownM? g45-N2))) * 2
  + r32-bit (Bool.not (is-just (KnownM? g45-N3))) * 4
  + r32-bit (Bool.not (is-just (KnownM? g45-N4))) * 8

g45-stall-is : g45-stall ≡ 0
g45-stall-is = refl

g45-nd : ℕ
g45-nd = g39-rec? g45-N1 + g39-rec? g45-N2 * 16 + g39-rec? g45-N3 * 256
  + g39-rec? g45-N4 * 4096

g45-nd-is : g45-nd ≡ 4369
g45-nd-is = refl

g45-zrm : ℕ
g45-zrm = r32-bit (g39-zr? g45-N1) + r32-bit (g39-zr? g45-N2) * 2
  + r32-bit (g39-zr? g45-N3) * 4 + r32-bit (g39-zr? g45-N4) * 8

g45-zrm-is : g45-zrm ≡ 15
g45-zrm-is = refl

-- N3 is a row instance by shape: a RELATED left (`r33-L1`, (33)'s own
--   check `r33-rp₁`) over a star-CONTAINING node. Is it a residual — every
--   record-level rule AND the bridge declining? Expected NO: the right's
--   zero answers before any of them.
g45-rn : ℕ
g45-rn = r32-bit (r33-rn? r33-L1 g45-ns 3048)

g45-resid : ℕ
g45-resid = r32-bit (r34-resid? r33-L1 g45-ns 3048)

g45-rn-is : g45-rn ≡ 1
g45-rn-is = refl

g45-resid-is : g45-resid ≡ 0
g45-resid-is = refl
```

```agda
-- ## (46) THE GENERAL THEOREM, AND A CAT WITH NO `+` IN IT AT ALL.
--   Every cat in (40)–(45) had a `+` somewhere, and its zero pair came from
--   `choice-lr` — the rule at a union that relates two trees with NO
--   derivation between them. `Semilinear cat-zeroˡ` says the pair does not
--   need one: at `l ● r` the rule `seq₁` leaves the right halves FREE, so
--   the concatenation is zero when the LEFT factor has a pair at gap `g` and
--   the RIGHT has two MEMBERS `g` apart. With that, the two-pump case is
--   proved in general (`Semilinear two★-zero-pair`, `two★-min-zero`): at a
--   cat of two stars over ε-free bodies, a pair of gap `|v| · |w|` — the
--   common multiple of the two periods — is BUILT, and a minimal pair there
--   is at gap `0`. Here the theorem at a shape no battery in this file has
--   used, periods 2 and 3: `( ( a b )★ ) ● ( ( p q r )★ )`, no union, no
--   bounded branch, nothing for a record leg to compare.
--
--   MEASURED, and the theorem agrees with the engine.
--     * the two factors are ZERO-FREE and their records are POSITIVE:
--       `mgapSC g46-ab★ ≡ just 2` and `mgapSC g46-pqr★ ≡ just 3` — each
--       factor's own minimum is its period — and neither zero bit is set
--       (`g46-ab-zb-is`, `g46-pqr-zb-is` = `0`);
--     * the cat publishes a record at minimum `0` (`g46-min-is ≡ just 0`)
--       and its record carries the zero bit (`g46-zrm-is ≡ 3` = record
--       present, bit set). So the zero IS made at the cat, as at (42),
--       and this time by the two stars alone;
--     * the pair is BUILT before the search runs: `g46-zero`, three copies
--       of ` a b ` over the empty forest in the left (`★-pair-at`, gap 6),
--       the empty forest and two copies of ` p q r ` in the right
--       (`g46-apart`);
--     * and the general statement instantiated here: `g46-mz` — EVERY
--       minimal pair at this cat has gap `0`. Unlike `g46-min-is` that is not
--       a computation of the search: it is `MGP`'s minimality read against
--       the built pair (`Semilinear cat-min-zero`).
--   WHAT (46) DOES NOT SETTLE. The theorem needs each factor's pair to come
--   from a STAR constructor. A pumpable factor that is not a star — a mixed
--   union, the (42)/(43) shape — is outside it: the rule that would supply
--   such a pair is `choice-ll`, which lifts a branch pair through an
--   injection, and it is not used here. Nor does the theorem say the search
--   PUBLISHES anything: it says what a published minimum must be.
g46-ab : RE
g46-ab = ( ( $ 'a' ` 3046 ) ● ( $ 'b' ` 3047 ) ` 3048 )

g46-ab★ : RE
g46-ab★ = ( g46-ab * ( RE.ε∉fst RE.ε∉$ ) ` 3049 )

g46-pqr : RE
g46-pqr = ( ( $ 'p' ` 3050 ) ● ( ( $ 'q' ` 3051 ) ● ( $ 'r' ` 3052 )
  ` 3053 ) ` 3054 )

g46-pqr★ : RE
g46-pqr★ = ( g46-pqr * ( RE.ε∉fst RE.ε∉$ ) ` 3055 )

g46-cat : RE
g46-cat = ( g46-ab★ ● g46-pqr★ ` 3056 )

-- the factors, on their own: a POSITIVE minimum each, no zero bit.
g46-ab-min : mgapSC g46-ab★ ≡ just 2
g46-ab-min = refl

g46-pqr-min : mgapSC g46-pqr★ ≡ just 3
g46-pqr-min = refl

g46-ab-zb : r32-bit (g39-zr? g46-ab★) ≡ 0
g46-ab-zb = refl

g46-pqr-zb : r32-bit (g39-zr? g46-pqr★) ≡ 0
g46-pqr-zb = refl

-- the left pair: three copies of ` a b ` above the EMPTY forest, at gap 6.
g46-u : U g46-ab
g46-u = PairU (LetterU 'a') (LetterU 'b')

g46-starpair : Σ[ q ∈ NRP g46-ab★ ]
  ( keyN { g46-ab★ } q ≡ wlen (g46-u ∷ g46-u ∷ g46-u ∷ []) )
g46-starpair = ★-pair-at g46-u (g46-u ∷ g46-u ∷ [])

g46-q : NRP g46-ab★
g46-q = proj₁ g46-starpair

g46-gap : keyN { g46-ab★ } g46-q ≡ 6
g46-gap = proj₂ g46-starpair

-- the right members, 6 apart: the empty forest, and two copies of ` p q r `.
g46-w₀ : U g46-pqr★
g46-w₀ = ListU []

g46-w₆ : U g46-pqr★
g46-w₆ = ListU (PairU (LetterU 'p') (PairU (LetterU 'q') (LetterU 'r'))
             ∷ PairU (LetterU 'p') (PairU (LetterU 'q') (LetterU 'r'))
             ∷ [])

g46-apart : LenSearch.lenU { g46-pqr★ } g46-w₆
  ≡ LenSearch.lenU { g46-pqr★ } g46-w₀ + 6
g46-apart = refl

-- THE PAIR, with no `+` anywhere in the regex.
g46-zero : Σ[ p ∈ NRP g46-cat ] ( keyN { g46-cat } p ≡ zero )
g46-zero = cat-zeroˡ {g46-ab★} {g46-pqr★} {3056} g46-q 6 g46-gap
             g46-w₀ g46-w₆ g46-apart

-- the engine at the same node: KNOWN record, minimum `0`, zero bit set.
g46-min-is : mgapSC g46-cat ≡ just 0
g46-min-is = refl

g46-zrm : ℕ
g46-zrm = r32-bit (g39-zr? g46-cat) + g39-rec? g46-cat * 2

g46-zrm-is : g46-zrm ≡ 3
g46-zrm-is = refl

-- the general statement, at this regex: any minimal pair here is a zero.
g46-mz : ( m : MGP g46-cat ) → keyN { g46-cat } (proj₁ m) ≡ zero
g46-mz = two★-min-zero {g46-ab} {g46-pqr} {RE.ε∉fst RE.ε∉$}
                        {RE.ε∉fst RE.ε∉$} {3049} {3055} {3056}
```

```agda
-- ## (47) THE GENERAL THEOREM PAST STARS: A CAT OF TWO MIXED UNIONS.
--   `two★-zero-pair` needs each factor's pair to come from a STAR
--   constructor, so it stops at the (46) shape. The order has the rule for
--   the other pumpable factor: `choice-ll` relates two LEFT injections with
--   NO condition on the other branch, so a pair of a branch is a pair of the
--   union at the same gap (`Semilinear ∪-pairˡ`); members move the same way
--   (`∪-mem-len`). With those, the theorem reaches the shape (43) built on
--   purpose as the hardest one it could find: a cat of two MIXED UNIONS,
--   neither factor star-shaped, so no record leg of §6.5 has a star factor
--   to read. Here, with the bounded branches chosen to keep the factors
--   ZERO-FREE (` 2 ` beside {0,3,6,…}, ` 1 ` beside {0,2,4,…}):
--
--     * both factors are zero-free with POSITIVE records — `g47-lstatus-is
--       ≡ 4` and `g47-rstatus-is ≡ 4`: zero bit `0`, record present with
--       minimum `1` (each factor's own cross-branch pair, a star tree one
--       letter longer than the bounded branch);
--     * the cat publishes minimum `0` — `g47-status-is ≡ 3`: record present,
--       zero bit set. (43) measured this for four such cats; what is new is
--       that the zero is now BUILT, by `two∪-zero-pair`, at the product of
--       the two body lengths `3 · 2 = 6`;
--     * and the general statement holds at this regex: `g47-mz` — every
--       minimal pair of ` ( ( a b c )★ + d e ) ● ( ( p q )★ + f ) ` is at
--       gap `0`. That is `two∪-min-zero`, not a computation: it reads
--       `MGP`'s minimality against the built pair.
--   THE THEOREM AT (43)'S OWN CAT. `g42-D3 = ( ( ( a b )★ + c d e )
--   ● ( ( p q r )★ + s t ) ) ` is the escape-hatch witness of §7 (43) — the
--   shape built to leave its record UNKNOWN so that arm (b) would have to
--   decide it. It is in this theorem's class, so the measurement acquires a
--   proof: `g47-D3-mz`, every minimal pair of `g42-D3` is at gap `0`. What
--   (43) measured stays what it measured — the search publishes the zero and
--   the escape hatch never appears; what is new is that no search is needed
--   to know the answer at that shape.
--   NOT COVERED (both closed by §7 (50), `Semilinear lift`/`pump-cat-MGP`):
--   a union whose STAR IS THE RIGHT BRANCH (the same proof
--   through `choice-rr`, not written), and any factor whose pump sits deeper
--   than one injection. As at (46), the theorem constrains a published
--   minimum; it never says one is published — `zero-MGP` (§7 (49)) closes
--   that for these shapes.
g47-abc : RE
g47-abc = ( ( $ 'a' ` 3057 ) ● ( ( $ 'b' ` 3058 ) ● ( $ 'c' ` 3059 )
  ` 3060 ) ` 3061 )

g47-de : RE
g47-de = ( ( $ 'd' ` 3062 ) ● ( $ 'e' ` 3063 ) ` 3064 )

g47-pq : RE
g47-pq = ( ( $ 'p' ` 3065 ) ● ( $ 'q' ` 3066 ) ` 3067 )

g47-f : RE
g47-f = ( $ 'f' ` 3068 )

g47-★de : RE
g47-★de = ( ( g47-abc * ( RE.ε∉fst RE.ε∉$ ) ` 3069 ) + g47-de ` 3070 )

g47-★f : RE
g47-★f = ( ( g47-pq * ( RE.ε∉fst RE.ε∉$ ) ` 3071 ) + g47-f ` 3072 )

g47-cat : RE
g47-cat = ( g47-★de ● g47-★f ` 3073 )

-- the factors, packed the way (42) packs them: zero bit + record code.
g47-lstatus : ℕ
g47-lstatus = r32-bit (g39-zr? g47-★de) + g39-rec? g47-★de * 2

g47-rstatus : ℕ
g47-rstatus = r32-bit (g39-zr? g47-★f) + g39-rec? g47-★f * 2

g47-lstatus-is : g47-lstatus ≡ 4
g47-lstatus-is = refl

g47-rstatus-is : g47-rstatus ≡ 4
g47-rstatus-is = refl

g47-status : ℕ
g47-status = r32-bit (g39-zr? g47-cat) + g39-rec? g47-cat * 2

g47-status-is : g47-status ≡ 3
g47-status-is = refl

-- the general statement, at this regex: any minimal pair here is a zero.
g47-mz : ( mgp : MGP g47-cat ) → keyN { g47-cat } (proj₁ mgp) ≡ zero
g47-mz = two∪-min-zero {g47-abc} {g47-de} {g47-pq} {g47-f}
                        {RE.ε∉fst RE.ε∉$} {RE.ε∉fst RE.ε∉$}
                        {3069} {3070} {3071} {3072} {3073}


-- (43)'s escape-hatch cat, under the same theorem.
g47-D3-mz : ( mgp : MGP g42-D3 ) → keyN { g42-D3 } (proj₁ mgp) ≡ zero
g47-D3-mz = two∪-min-zero {g42-w2} {g42-c3} {g41-v3} {g42-f2}
                         {nε-g42-w2} {nε-g41-v3}
                         {3012} {3018} {2947} {3022} {3023}
```

```agda
-- ## (48) THE GAP IS SUPPLIED BY THE DESCRIPTION, NOT BY THE PARSE.
--   (46) and (47) chose the shared gap to be the PRODUCT of two body
--   lengths, because that is the first value the syntactic ingredients were
--   certain to share. `Semilinear ★-pair-len` removes that choice: at a star
--   ANY value the description realises is the gap of an ordered pair
--   (`realize-Tot` turns `Sem (lenSL (m ★)) k` into a forest of that total,
--   `Tot-unique` says the total IS `k`, and a non-empty forest against the
--   empty one is a pair). `two★-zero-at` then gives the two-pump zero at ANY
--   common realised value. Two things follow, and both are checked here at
--   (46)'s cat ` ( ( a b )★ ) ● ( ( p q r )★ ) `.
--     * the value is FOUND, not guessed: `Sem-dec` answers `yes` at `12` for
--       both factors (`g48-l12?-is`, `g48-r12?-is`) and `no` at `7` for the
--       period-3 one (`g48-r7?-is`) — so the common gap is a decision, and
--       `12` is not the product `2 · 3 = 6`: `g48-pair` builds the left
--       pair at gap `12` (`keyN ≡ 12`, six copies of ` a b `) and
--       `g48-zero` closes the cat at it;
--     * the RECORD half does not depend on which value is found: `g48-mz`
--       reaches the same conclusion as `g46-mz` from a different pair, via
--       `cat-min-zero` at the `12`-pair.
g48-l12?-is : MinGap.is-yes (Sem-dec (lenSL g46-ab★) 12) ≡ true
g48-l12?-is = refl

g48-r12?-is : MinGap.is-yes (Sem-dec (lenSL g46-pqr★) 12) ≡ true
g48-r12?-is = refl

g48-r7?-is : MinGap.is-yes (Sem-dec (lenSL g46-pqr★) 7) ≡ false
g48-r7?-is = refl

g48-l12 : Sem (lenSL g46-ab★) 12
g48-l12 = MinGap.from-yes (Sem-dec (lenSL g46-ab★) 12) g48-l12?-is

g48-r12 : Sem (lenSL g46-pqr★) 12
g48-r12 = MinGap.from-yes (Sem-dec (lenSL g46-pqr★) 12) g48-r12?-is

-- the pair the description supplies: gap `12`, not `6`.
g48-pair : Σ[ q ∈ NRP g46-ab★ ] ( keyN { g46-ab★ } q ≡ 12 )
g48-pair = ★-pair-len {g46-ab} {RE.ε∉fst RE.ε∉$} {3049} {12} g48-l12
                       (m≤m+n (suc zero) 11)

g48-key : keyN { g46-ab★ } (proj₁ g48-pair) ≡ 12
g48-key = proj₂ g48-pair

g48-zero : Σ[ p ∈ NRP g46-cat ] ( keyN { g46-cat } p ≡ zero )
g48-zero = two★-zero-at {g46-ab} {g46-pqr} {RE.ε∉fst RE.ε∉$}
                        {RE.ε∉fst RE.ε∉$} {3049} {3055} {3056} {12}
                        g48-l12 (m≤m+n (suc zero) 11) g48-r12

-- the record half, reached through the `12` pair.
g48-mz : ( mgp : MGP g46-cat ) → keyN { g46-cat } (proj₁ mgp) ≡ zero
g48-mz = cat-min-zero {g46-ab★} {g46-pqr★} {3056} (proj₁ g48-zero)
                       (proj₂ g48-zero)
```

```agda
-- ## (49) THE RECORD IS NOT CONDITIONAL: THE MINIMUM EXISTS AND IS `0`.
--   (46)–(48) were phrased with a hypothesis — `cat-min-zero` reads an
--   EXISTING `MGP` backwards, so every conclusion was "IF the record is
--   published, its number is `0`". The hypothesis is not needed in the other
--   direction: an `NRP`'s side condition makes its gap a truncated
--   difference, so every gap is `≥ 0`, and a pair at `0` is minimal by `z≤n`
--   (`Semilinear zero-MGP`). The pair constructions therefore supply `MGP`
--   itself, and `MGP-uniq` says its number is determined. Checked at the two
--   hardest regexes in this file:
--     * `g49-MGP` is an `MGP` of ` ( ( a b )★ ) ● ( ( p q r )★ ) ` — built
--       from the DECIDED common value `12` of §7 (48) — and `g49-zero-min`
--       is its number, `0`;
--     * `g49-D3-MGP` is an `MGP` of (43)'s escape-hatch cat `g42-D3`, a cat
--       of two MIXED UNIONS. So its minimum exists, is unique
--       (`g49-D3-uniq`), and equals the `0` that (43) measured the search
--       publishing.
--   What is STILL the search's alone: that `KnownM?` FINDS this pair. An
--   `MGP` now exists at these regexes, so the no-pair verdict (`inj₂` of
--   `KGap`) is refuted there outright; `nothing` would be a failure to find.
g49-MGP : MGP g46-cat
g49-MGP = two★-MGP {g46-ab} {g46-pqr} {RE.ε∉fst RE.ε∉$}
                     {RE.ε∉fst RE.ε∉$} {3049} {3055} {3056} {12}
                     g48-l12 (m≤m+n (suc zero) 11) g48-r12

g49-zero-min : keyN { g46-cat } (proj₁ g49-MGP) ≡ zero
g49-zero-min = cat-min-zero {g46-ab★} {g46-pqr★} {3056} (proj₁ g48-zero)
                              (proj₂ g48-zero) g49-MGP

g49-uniq : ( m₂ : MGP g46-cat )
  → keyN { g46-cat } (proj₁ g49-MGP) ≡ keyN { g46-cat } (proj₁ m₂)
g49-uniq = MGP-uniq g49-MGP

-- (43)'s cat of two mixed unions, under the same three steps.
g49-D3-MGP : MGP g42-D3
g49-D3-MGP = two∪-MGP {g42-w2} {g42-c3} {g41-v3} {g42-f2}
                          {nε-g42-w2} {nε-g41-v3}
                          {3012} {3018} {2947} {3022} {3023}

g49-D3-zero : keyN { g42-D3 } (proj₁ g49-D3-MGP) ≡ zero
g49-D3-zero = cat-min-zero {g42-A3} {g42-B3} {3023}
                            (proj₁ (two∪-zero-pair {g42-w2} {g42-c3}
                                                    {g41-v3} {g42-f2}
                                                    {nε-g42-w2} {nε-g41-v3}
                                                    {3012} {3018} {2947}
                                                    {3022} {3023}))
                            (proj₂ (two∪-zero-pair {g42-w2} {g42-c3}
                                                   {g41-v3} {g42-f2}
                                                   {nε-g42-w2} {nε-g41-v3}
                                                   {3012} {3018} {2947}
                                                   {3022} {3023}))
                            g49-D3-MGP

g49-D3-uniq : ( m₂ : MGP g42-D3 )
  → keyN { g42-D3 } (proj₁ g49-D3-MGP) ≡ keyN { g42-D3 } (proj₁ m₂)
g49-D3-uniq = MGP-uniq g49-D3-MGP
```

```agda
-- ## (50) A STAR BURIED INSIDE A FACTOR: PAIRS SURVIVE CONTEXTS.
--   Every pair built so far sat at a pump position of the factor NAMED at the
--   cat: (46) needs a star factor, (47) a mixed-union factor, (48) a star
--   factor whose NUMBER is decided. The corpus's pumpable regexes are usually
--   wrapped — a star under concatenations (` ( ( a b )★ ● c ) `, (39)'s
--   star-then-letter). `Semilinear` now closes pairs under contexts:
--   `Ctx h o` describes wrapping `h` into `o` by concatenations and union
--   branches, `lift` carries a pair through it with `keyN` UNCHANGED (each
--   rule at `●`/`+` takes the other halves free — `seq₁` — equal — `seq₂` —
--   or absent, so both lengths grow by the SAME `ctx-len` and the difference
--   is untouched), and `pump-cat-zero` composes `lift` with `★-pair-len` and
--   `cat-zeroˡ`: two factors, EACH a star over an ε-free body under an
--   arbitrary context, at any common realised value. Measured at a shape
--   neither (46) nor (47) can state — BOTH factors are concatenations, the
--   stars buried inside:
--     * `g50-zero`: the pair of the wrapped cat at gap `0`, built from the
--       decided value `12` of §7 (48) carried through the two contexts;
--     * `g50-MGP`/`g50-min`: the minimum of that cat EXISTS and IS `0`
--       (`pump-cat-MGP` = `zero-MGP ∘ pump-cat-zero`);
--     * `g50-status-is`: the SEARCH agrees — `mgapSC` publishes `just 0` at
--       this wrapped cat too (measured first in a scratch probe: 2 s), so
--       unlike (43)'s cats no gap between theorem and engine appears HERE.
g50-ab : RE
g50-ab = ( ( $ 'a' ` 3074 ) ● ( $ 'b' ` 3075 ) ` 3076 )

g50-ab★ : RE
g50-ab★ = ( g50-ab * ( RE.ε∉fst RE.ε∉$ ) ` 3077 )

g50-pqr : RE
g50-pqr = ( ( $ 'p' ` 3078 ) ● ( ( $ 'q' ` 3079 ) ● ( $ 'r' ` 3080 )
  ` 3081 ) ` 3082 )

g50-pqr★ : RE
g50-pqr★ = ( g50-pqr * ( RE.ε∉fst RE.ε∉$ ) ` 3083 )

g50-c : RE
g50-c = $ 'c' ` 3084

g50-d : RE
g50-d = $ 'd' ` 3085

-- the wrapped factors: each a star under ONE concatenation.
g50-l : RE
g50-l = ( g50-ab★ ● g50-c ` 3086 )

g50-r : RE
g50-r = ( g50-d ● g50-pqr★ ` 3087 )

g50-cat : RE
g50-cat = ( g50-l ● g50-r ` 3088 )

g50-cl : Ctx g50-ab★ g50-l
g50-cl = ●ˡ {o = g50-ab★} {loc = 3086} idy g50-c

g50-cr : Ctx g50-pqr★ g50-r
g50-cr = ●ʳ {o = g50-pqr★} {loc = 3087} g50-d idy

g50-l12? : MinGap.is-yes (Sem-dec (lenSL g50-ab★) 12) ≡ true
g50-l12? = refl

g50-r12? : MinGap.is-yes (Sem-dec (lenSL g50-pqr★) 12) ≡ true
g50-r12? = refl

g50-l12 : Sem (lenSL g50-ab★) 12
g50-l12 = MinGap.from-yes (Sem-dec (lenSL g50-ab★) 12) g50-l12?

g50-r12 : Sem (lenSL g50-pqr★) 12
g50-r12 = MinGap.from-yes (Sem-dec (lenSL g50-pqr★) 12) g50-r12?

-- the zero pair of the WRAPPED cat, from the decided value `12`.
g50-zero : Σ[ q ∈ NRP g50-cat ] ( keyN { g50-cat } q ≡ zero )
g50-zero = pump-cat-zero {g50-ab} {g50-pqr} {RE.ε∉fst RE.ε∉$}
                         {RE.ε∉fst RE.ε∉$} {3077} {3083} {3088}
                         g50-cl g50-cr g50-l12 (m≤m+n (suc zero) 11)
                         g50-r12

g50-MGP : MGP g50-cat
g50-MGP = pump-cat-MGP {g50-ab} {g50-pqr} {RE.ε∉fst RE.ε∉$}
                       {RE.ε∉fst RE.ε∉$} {3077} {3083} {3088}
                       g50-cl g50-cr g50-l12 (m≤m+n (suc zero) 11)
                       g50-r12

g50-min : keyN { g50-cat } (proj₁ g50-MGP) ≡ zero
g50-min = proj₂ g50-zero

g50-status-is : mgapSC g50-cat ≡ just 0
g50-status-is = refl

-- (47) left one shape uncovered: a MIXED UNION whose star is the RIGHT
-- branch (`choice-rr` was never written). `lift` carries the star's pair
-- through `+ʳ`, so `pump-cat-zero` covers it. This cat's left factor is
-- ` ( c + ( a b )★ ) ` — a star on the right branch of a union.
g50-D4 : RE
g50-D4 = ( ( g50-c + g50-ab★ ` 3089 ) ● g50-pqr★ ` 3090 )

g50-cl4 : Ctx g50-ab★ ( g50-c + g50-ab★ ` 3089 )
g50-cl4 = +ʳ {o = g50-ab★} {loc = 3089} g50-c idy

g50-D4-MGP : MGP g50-D4
g50-D4-MGP = pump-cat-MGP {g50-ab} {g50-pqr} {RE.ε∉fst RE.ε∉$}
                           {RE.ε∉fst RE.ε∉$} {3077} {3083} {3090}
                           g50-cl4 idy g50-l12 (m≤m+n (suc zero) 11)
                           g50-r12
```

```agda
-- ## (51) THE SEARCH'S OWN PAIRS COME BACK DOWN — PAIR SPECTRA ARE
--   CONTEXT-INVARIANT AT THESE SHAPES.
--   (50) put pairs INTO wrapped factors. The audit needs the converse, and
--   nothing so far had ever taken a pair OUT: `Semilinear cap-●ˡ`/`cap-●ʳ`
--   invert a pair of `h ● s` when the side offers nothing — no ordered pair
--   (`noPair-$`: a letter admits no rule) and one length for all its trees
--   (`flatLen-$`) — the `seq₂` branch is then absurd and the `seq₁` branch
--   cancels (`+-cancelʳ-≤`/`+-cancelˡ-≤`), so the pair of the WRAPPED
--   regex is a pair of the buried one at the SAME `keyN`. Together with
--   `lift` + `★-pair-len` that pins the two-pump-adjacent case exactly:
--   a value is a pair gap of the wrapped factor IFF it is a pair gap of the
--   star IFF (`Sem-dec`) it is a realised length. Measured, and the pair
--   tested is the engine's OWN:
--     * `g51-lmin-is`/`g51-rmin-is`: the wrapped factors publish records —
--       the buried star's OWN period, `2` and `3` (probed before writing);
--     * `g51-lcap-is`/`g51-rcap-is`: take `KnownM?`'s published pair apart,
--       run it through `cap-●ˡ`/`cap-●ʳ`, and read the gap of the lowered
--       pair: `2` and `3` — the engine's pair inverts to a pair of the
--       star, gap intact;
--     * `g51-sem2`/`g51-sem3`/`g51-sem1`: those gaps are values the
--       descriptor decides — YES at the periods, NO at `1`, which the
--       period cannot reach. So at a wrapped star with a featureless side,
--       engine, order and description coincide on the WHOLE pair spectrum,
--       not merely at the minimum.
g51-lmin-is : mgapSC g50-l ≡ just 2
g51-lmin-is = refl

g51-rmin-is : mgapSC g50-r ≡ just 3
g51-rmin-is = refl

g51-lcap : Maybe ℕ
g51-lcap with KnownM? g50-l
... | just (inj₁ mgp) =
    just (keyN { g50-ab★ }
      (proj₁ (cap-●ˡ {h = g50-ab★} {s = g50-c} {3086}
                 noPair-$ flatLen-$ (proj₁ mgp))))
... | _ = nothing

g51-lcap-is : g51-lcap ≡ just 2
g51-lcap-is = refl

g51-rcap : Maybe ℕ
g51-rcap with KnownM? g50-r
... | just (inj₁ mgp) =
    just (keyN { g50-pqr★ }
      (proj₁ (cap-●ʳ {l = g50-d} {s = g50-pqr★} {3087}
                 noPair-$ flatLen-$ (proj₁ mgp))))
... | _ = nothing

g51-rcap-is : g51-rcap ≡ just 3
g51-rcap-is = refl

g51-sem2 : MinGap.is-yes (Sem-dec (lenSL g50-ab★) 2) ≡ true
g51-sem2 = refl

g51-sem3 : MinGap.is-yes (Sem-dec (lenSL g50-pqr★) 3) ≡ true
g51-sem3 = refl

g51-sem1 : MinGap.is-yes (Sem-dec (lenSL g50-ab★) 1) ≡ false
g51-sem1 = refl
```

```agda
-- ## (52) THE CASE TREE REVERSED: EVERY PAIR IS BUILT OR MIXED.
--   (50) built pairs up, (51) took the featureless-side ones back down.
--   `Semilinear Inv-●`/`inv-cat-pair` and `Inv-+`/`inv-+-der` now run the
--   case tree of the order itself and say what a pair at a `●` or `+` node
--   IS: at `●`, every pair is `seq₁` — a genuine PAIR of the left (its
--   derivation is in the record) plus two MEMBERS of the right, lengths
--   free — or `seq₂` (left halves equal, a pair of the right); at `+`,
--   every pair descends to a branch or is the cross `choice-lr`, one
--   value per branch, descending nowhere. `mix-●` reads a cat pair back
--   as its two numbers — the left pair's gap and the right members'
--   length difference; `nothing` when there is no mix — and the dividing
--   line of (51)'s inversion becomes MEASURABLE:
--     * `g52-lmix-is` at (50)'s `g50-l` (a star ● a letter): `( 2 , 0 )`
--       — the star's real pair, equal letter members: a DEGENERATE mix,
--       the gap all in the left pair, exactly what `cap-●ˡ` lowers;
--     * `g52-rmix-is` at (50)'s `g50-r` (a letter ● a star): `nothing` —
--       pure `seq₂`, no mix at all, exactly what `cap-●ʳ` lowers;
--     * `g52-min-is`/`g52-mix-is` at (39)'s counterexample cat `L1 ● S1`:
--       the search PUBLISHES (`just 0`), and the published pair splits
--       `( 1 , 1 )` — the star's period 1 against two S1 members of
--       lengths 5 and 6, a length difference of 1: a MIXED zero. Neither
--       side has a zero; the zero lives in the balance. This is the pair
--       the cat arm of §8 had to reach, now read out of the search's own
--       record; `g52-sem1`/`g52-sem5`/`g52-sem6` confirm the descriptor
--       realises each component (1 a gap of the star, 5 and 6 members of
--       the right) — the two-dimensional shape `Sem-dec` describes as a
--       sum and the one-sided `cap` cannot express.
--     * `g52-sum-min-is`/`g52-sum-desc-is` at the BARE union `S1-s + S1-p`
--       under the cat: its own minimum pair is `3`, and `mix-+` reads it
--       as the cross `choice-lr` (one word per branch, `nothing` —
--       descends NOWHERE; a same-branch pair would report its side).
g52-nd : RE
g52-nd = ( g39-L1 ● g39-S1 ` 3091 )

g52-min-is : mgapSC g52-nd ≡ just 0
g52-min-is = refl

g52-mix : Maybe (ℕ × ℕ)
g52-mix with KnownM? g52-nd
... | just (inj₁ mgp) = mix-● g39-L1 g39-S1 (proj₁ mgp)
... | _ = nothing

g52-mix-is : g52-mix ≡ just (1 , 1)
g52-mix-is = refl

g52-sem1 : MinGap.is-yes (Sem-dec (lenSL g39-L1) 1) ≡ true
g52-sem1 = refl

g52-sem5 : MinGap.is-yes (Sem-dec (lenSL g39-S1) 5) ≡ true
g52-sem5 = refl

g52-sem6 : MinGap.is-yes (Sem-dec (lenSL g39-S1) 6) ≡ true
g52-sem6 = refl

g52-sum : RE
g52-sum = ( g39-S1-s + g39-S1-p ` 3092 )

g52-sum-min-is : mgapSC g52-sum ≡ just 3
g52-sum-min-is = refl

g52-sum-desc : Maybe ℕ
g52-sum-desc with KnownM? g52-sum
... | just (inj₁ mgp) =
    let q = proj₁ mgp in
    mix-+ g39-S1-s g39-S1-p (proj₁ q) (proj₁ (proj₂ q))
      (proj₁ (proj₂ (proj₂ q)))
... | _ = nothing

g52-sum-desc-is : g52-sum-desc ≡ nothing
g52-sum-desc-is = refl

g52-lmix : Maybe (ℕ × ℕ)
g52-lmix with KnownM? g50-l
... | just (inj₁ mgp) = mix-● g50-ab★ g50-c (proj₁ mgp)
... | _ = nothing

g52-lmix-is : g52-lmix ≡ just (2 , 0)
g52-lmix-is = refl

g52-rmix : Maybe (ℕ × ℕ)
g52-rmix with KnownM? g50-r
... | just (inj₁ mgp) = mix-● g50-d g50-pqr★ (proj₁ mgp)
... | _ = nothing

g52-rmix-is : g52-rmix ≡ nothing
g52-rmix-is = refl
```

```agda
-- ## (53) THE STAR CASE OF THE CASE TREE — AND `¬ RP` IS TIGHT.
--   (52) inverted `●` and `+`; the `★` case was missing, and `MinGap
--   ★-der-diff` — the collapse of a star pair's gap into ONE non-empty
--   forest of body trees — carried the hypothesis `¬ RP m` "to refute
--   `star-head`". The case tree `Semilinear Inv-★`/`inv-★-der` is
--   UNCONDITIONAL: a star pair is `nil` (non-empty forest vs empty —
--   the collapsing arm), `head` (a real pair of the BODY at the first
--   position, forests free), or `tail` (equal heads, pair in the tail);
--   `arm-★`/`mix-★` read a published record's SPINE: `0` = collapses,
--   `1` = a body pair is needed. And the hypothesis is TIGHT, not
--   convenience — built as a closed counterexample:
--     * the body `g53-m = ( c c + d d )` HAS pairs (`choice-lr` between
--   two branches of weight 2, gap 0) yet EVERY member weighs ≥ 2, so no
--   non-empty forest has weight 0 or 1 (`g53-noforest`);
--     * `g53-min-is`: the SEARCH publishes `just 0` at `g53-m ★` — a
--   zero it can only get from a `head` pair; `g53-smix-is`: reading the
--   search's OWN record says exactly that (arm `1`);
--     * `g53-Q` names such a pair: heads from different branches,
--   `keyN ≡ 0` (`g53-key0`), read as arm `1` (`g53-mix`); `g53-tight`
--   is the failure of `★-der-diff`'s CONCLUSION at `g53-Q`: no forest
--   witnesses its gap. `¬ RP m` is load-bearing: remove it and the
--   lemma is false;
--     * the other pole stays honest too: at a `¬ RP` body (the star
--   `( a b ) ★` of (49)-(50)), the search's published pair READS as arm
--   `0` (`g53-abmix-is`) — it collapses, as `★-der-diff` says when the
--   hypothesis holds.
g53-cc : RE
g53-cc = ( $ 'c' ` 3093 ) ● ( $ 'c' ` 3094 ) ` 3095

g53-dd : RE
g53-dd = ( $ 'd' ` 3096 ) ● ( $ 'd' ` 3097 ) ` 3098

g53-m : RE
g53-m = g53-cc + g53-dd ` 3099

g53-nε : RE.ε∉ g53-m
g53-nε = RE.ε∉_+_ (RE.ε∉fst RE.ε∉$) (RE.ε∉fst RE.ε∉$)

g53-★ : RE
g53-★ = g53-m * g53-nε ` 3100

g53-min-is : mgapSC g53-★ ≡ just 0
g53-min-is = refl

g53-tc : U g53-cc
g53-tc = PairU (LetterU 'c') (LetterU 'c')

g53-td : U g53-dd
g53-td = PairU (LetterU 'd') (LetterU 'd')

g53-inner : g53-m GreedyOrder.⊢ (LeftU {g53-cc} {g53-dd} {3099} g53-tc)
            > (RightU {g53-cc} {g53-dd} {3099} g53-td)
g53-inner = GreedyOrder.sub (GreedyOrder.choice-lr {g53-cc} {g53-dd} {3099})

g53-Q : NRP g53-★
g53-Q = ( ListU {g53-m} {g53-nε} {3100}
            ( (LeftU {g53-cc} {g53-dd} {3099} g53-tc) ∷ [] ) ,
        ( ListU {g53-m} {g53-nε} {3100}
          ( (RightU {g53-cc} {g53-dd} {3099} g53-td) ∷ [] ) ,
        ( GreedyOrder.sub
            (GreedyOrder.star-head {g53-m} {3100} {g53-nε} g53-inner)
        , ≤-refl ) ) )

g53-key0 : keyN {g53-★} g53-Q ≡ 0
g53-key0 = refl

g53-mix-is : mix-★ g53-m g53-Q ≡ just 1
g53-mix-is = refl

g53-smix : Maybe ℕ
g53-smix with KnownM? g53-★
... | just (inj₁ mgp) = mix-★ g53-m (proj₁ mgp)
... | _ = nothing

g53-smix-is : g53-smix ≡ just 1
g53-smix-is = refl

-- every member of `g53-m` weighs ≥ 2 — so no non-empty forest weighs 0
g53-lb-cc : (t : U g53-cc) → 2 Nat.≤ LenSearch.lenU t
g53-lb-cc (PairU (LetterU c) (LetterU d)) = ≤-refl

g53-lb-dd : (t : U g53-dd) → 2 Nat.≤ LenSearch.lenU t
g53-lb-dd (PairU (LetterU c) (LetterU d)) = ≤-refl

g53-lb : (t : U g53-m) → 2 Nat.≤ LenSearch.lenU t
g53-lb (LeftU t) = g53-lb-cc t
g53-lb (RightU t) = g53-lb-dd t

g53-ge : (v : U g53-m) (vs : List (U g53-m)) → 2 Nat.≤ wlen (v ∷ vs)
g53-ge v vs = ≤-trans (g53-lb v) (m≤m+n (LenSearch.lenU {g53-m} v)
                                           (wlen vs))

g53-noforest : (v : U g53-m) (vs : List (U g53-m))
  → wlen (v ∷ vs) ≡ 0 → ⊥
g53-noforest v vs eq = q-zer (subst ( 2 Nat.≤_ ) eq (g53-ge v vs))
  where
  q-zer : 2 Nat.≤ 0 → ⊥
  q-zer ()

g53-tight : (v : U g53-m) (vs : List (U g53-m))
  → wlen (v ∷ vs) ≡ keyN {g53-★} g53-Q → ⊥
g53-tight v vs eq = g53-noforest v vs eq

-- the ¬ RP pole: (49)-(50)'s star body has no pairs, and the search's
--   published pair there collapses (arm 0)
g53-abmix : Maybe ℕ
g53-abmix with KnownM? g50-ab★
... | just (inj₁ mgp) = mix-★ g50-ab (proj₁ mgp)
... | _ = nothing

g53-abmix-is : g53-abmix ≡ just 0
g53-abmix-is = refl
```

```agda
-- ## (54) THE ZERO CRITERION AT A CAT — THE MIXED ARM, BUILT AND TAMED.
--   (52) measured the mixed zero at (39)'s counterexample cat; (53) made
--   the inversion constructor-complete. `Semilinear` now turns the cat
--   case tree into ARITHMETIC: at gap zero the record inequality IS an
--   equality, and `cat-zero-arms` proves every zero pair of `l ● s` is
--   either a ZERO pair of the right (`seq₂`, the equal lefts cancel) or
--   a length equation `lenU u₁ + lenU w₁ ≡ lenU v₁ + lenU w₀` between
--   an ORDER pair of the left — no length condition on it — and two
--   MEMBERS of the right. `mix-zero` builds the converse: any such
--   equation yields a zero pair. At (39)'s cat both halves were already
--   DESCRIPTOR data in (52) (`g52-sem1`/`g52-sem5`/`g52-sem6` decide
--   the components); here the witnesses are BUILT, so the cat's zero
--   stands on its own, search aside:
--     * `g54-Z`/`g54-zero`: `mix-zero` at the star's own pair
--       (`star-cons-nil` on `[ a ]` vs `[]`, lengths 1 vs 0) and the
--       two `S1` members of lengths 5 and 6 — the length equation is
--       `1 + 5 ≡ 0 + 6`, numerically `refl`; the pair's gap is `0`.
--       `g54-MGP`/`g54-min0`: with `zero-MGP`, the cat's record EXISTS
--       and IS `0` — at (39)'s counterexample to `●-Row★`, uncondition-
--       ally, no engine run involved;
--     * `g54-arms-is`: running the COMPLETENESS theorem on that very
--       constructed pair classifies it as the mixed arm (`inj₂`), not
--       the right-zero arm — the classification is computable, not just
--       stated.
--   Deciding the arms at arbitrary described cats (membership in the
--   left's pair spectrum and the member-difference meet) stays open —
--   named in §9 as the arithmetic remainder.
g54-Z : NRP g52-nd
g54-Z = mix-zero ( ListU (LetterU 'a' ∷ []) ) ( ListU [] )
    ( PairU (LetterU 'h')
        (LeftU (ListU ( PairU (LetterU 'a')
            ( PairU (LetterU 'b')
              ( PairU (LetterU 'c') (LetterU 'd') ) ) ∷ [] ))) )
    ( PairU (LetterU 'h')
        (RightU ( PairU (LetterU 'e')
            ( PairU (LetterU 'f')
              ( PairU (LetterU 'g')
                ( PairU (LetterU 'i') (LetterU 'j') ) ) ) )) )
    ( GreedyOrder.sub GreedyOrder.star-cons-nil )
    refl

g54-zero : keyN { g52-nd } g54-Z ≡ zero
g54-zero = refl

g54-MGP : MGP g52-nd
g54-MGP = zero-MGP g54-Z g54-zero

g54-min0 : keyN { g52-nd } (proj₁ g54-MGP) ≡ zero
g54-min0 = refl

g54-arms-code : ℕ
g54-arms-code with cat-zero-arms g54-Z g54-zero
... | inj₁ _ = 0
... | inj₂ _ = 1

g54-arms-is : g54-arms-code ≡ 1
g54-arms-is = refl
```

```agda
-- ## (55) THE CRITERION, DESCRIPTOR-DRIVEN — REBUILT AT (39)'S CAT.
--   (54) BUILT the mixed zero at (39)'s counterexample cat by hand:
--   named trees, `1 + 5 ≡ 0 + 6` by refl. `Semilinear ★-mix-zero` now
--   makes that construction a FUNCTION OF THE DESCRIPTORS: the inputs
--   are `k` a realized length of the left star's BODY, `B` and `D`
--   realized member lengths of the right with `B + k ≡ D` — nothing else
--   — and the witnesses are extracted by `MinGap.from-yes` from exactly
--   the bits (52) computed: `g52-sem1`/`g52-sem5`/`g52-sem6`. So
--     * `g55-MGP` re-derives the cat's record from those three bits —
--       the same `0`, by a route that never mentions a tree;
--     * `g55-min0` — its key computes to `0`, agreeing with the (52)
--       search (`g52-min-is`) and with the (54) construction —
--       three routes, one number.
--   At a cat where the criterion does NOT fire — say `g50-l` (a star
--   ● a letter): the letter's only length is `1`, so `B + k ≡ D` forces
--   `k ≡ 0`, and no witness for that exists — there is no zero to be
--   had, consistent with the measured minimum `2`. The criterion is
--   SUFFICIENT, not yet complete (the right-zero arm and the general
--   left-pair spectrum stay open), but every input it consumes is a
--   corpus descriptor.
g55-MGP : MGP g52-nd
g55-MGP = ★-mix-zero 1 5 6
    (MinGap.from-yes (Sem-dec (lenSL ( $ 'a' ` 2830 )) 1) refl)
    (MinGap.from-yes (Sem-dec (lenSL g39-S1) 5) g52-sem5)
    (MinGap.from-yes (Sem-dec (lenSL g39-S1) 6) g52-sem6)
    refl

g55-min0 : keyN { g52-nd } (proj₁ g55-MGP) ≡ zero
g55-min0 = refl
```

```agda
-- ## (56) THE PUMP FEEDS THE CRITERION AUTOMATICALLY — AND THE SEARCH
--   AGREES AT A NEW STAR ● STAR NODE. `Semilinear pump-★-zero`: when
--   the right side CLOSED-SHIFTS by `q` (`Closed`, supplied for a star
--   body by `closed-mon`), it supplies its own second witness — any
--   member `B` pumps to `B + q` — so the criterion's equation is `refl`
--   and the only real inputs are two `Sem` decisions: `q` realized by
--   the LEFT STAR's own description and `B` by the right. Every input
--   is a total `Sem-dec` bit — no named trees, no search — and the right
--   needs NO zero pair of its own. Measured at a node where neither side
--   carries a zero:
--     * `g56-nd = a★ ● (b c d e)★`: the right's lengths {0,4,8,...} have
--       NO equal-length pair derivable inside (the body has no pairs),
--       and the left's zero would need the right's members to differ by
--       a left gap — which they do: 4 = the pump, and 4 ∈ Gaps(a★);
--     * `g56-min-is`: the SEARCH publishes `just 0` here (probed first);
--     * `g56-MGP`/`g56-min0`: `pump-★-zero 4 0` on three `Sem-dec` bits
--       (`q-sk`, `q-sB`, `q-hp`) and one `closed-mon` certificate
--       (`q-cq`) — the record EXISTS and IS `0`, descriptor-only.
--   The criterion is still SUFFICIENT, not a decision: the NO side (no
--   pump hits any left gap) has no bounded argument yet — named, not
--   papered over.
g56-lb : RE
g56-lb = $ 'a' ` 3101

g56-l★ : RE
g56-l★ = g56-lb * RE.ε∉$ ` 3102

g56-rb : RE
g56-rb = ( $ 'b' ` 3103 ) ● ( ( $ 'c' ` 3104 )
  ● ( ( $ 'd' ` 3105 ) ● ( $ 'e' ` 3106 ) ` 3109 ) ` 3108 ) ` 3107

g56-rnε : RE.ε∉ g56-rb
g56-rnε = RE.ε∉fst RE.ε∉$

g56-r★ : RE
g56-r★ = g56-rb * g56-rnε ` 3110

g56-nd : RE
g56-nd = g56-l★ ● g56-r★ ` 3111

g56-min-is : mgapSC g56-nd ≡ just 0
g56-min-is = refl

g56-sk : Sem (lenSL g56-l★) 4
g56-sk = MinGap.from-yes (Sem-dec (lenSL g56-l★) 4) refl

g56-sB : Sem (lenSL g56-r★) 0
g56-sB = MinGap.from-yes (Sem-dec (lenSL g56-r★) 0) refl

g56-hp : Sem (lenSL g56-rb) 4
g56-hp = MinGap.from-yes (Sem-dec (lenSL g56-rb) 4) refl

g56-cq : Closed (lenSL g56-r★) 4
g56-cq = closed-mon (lenSL g56-rb) 4 g56-hp

g56-MGP : MGP g56-nd
g56-MGP = pump-★-zero 4 0 (s≤s z≤n) g56-sk g56-sB g56-cq

g56-min0 : keyN { g56-nd } (proj₁ g56-MGP) ≡ zero
g56-min0 = refl
```

```agda
-- ## (57) THE NO SIDE, FIRST INSTANCE: NO ZERO AT `g50-l`, PROVED
--   WITHOUT THE SEARCH. (56) said WHEN a zero exists at a star-left
--   cat; this says when one CANNOT. `Semilinear ★-neq-len`: at a star
--   over a body with NO ordered pair (a letter — or here `a b`, whose
--   branches both die at letters) and members of weight ≥ 1, no ORDER
--   pair relates equal-length trees: `nil`'s gap is the forest weight
--   (≥ 1 against the empty forest's 0), `head` would BE a body pair
--   (absurd), equal `tail` heads cancel (`+-cancelˡ-≡`) and the claim
--   recurses on the derivation. `★-nozero` is the NRP form (zero gap =
--   equal lengths, `cat-zero-arms`' own trick). Then, at
--   `g50-l = (a b)★ ● c`, the (54) completeness theorem refutes BOTH
--   arms of a hypothetical zero:
--     * the right-zero arm needs a pair at a LETTER — `noPair-$`;
--     * the mixed arm needs an order pair of `(a b)★` whose lengths are
--       cancelled by two letter members — but every letter member
--       weighs 1 (`flatLen-$`), so the pair would relate EQUAL-length
--       trees, and `★-neq-len` says none does (`g57-ab-nopair`,
--       `g57-ab-lb` discharge its hypotheses).
--   `g57-nozero`/`g57-snz` are therefore theorems, not search
--   verdicts — and they AGREE with the measured minimum `2` at
--   `g50-l` (`g51-lmin-is`) and `g50-ab★`'s record: the no-side and
--   the yes-side of the criterion now meet at the same node. The
--   periodic-right no-side ("no pump hits any left gap") remains open.
g57-ab-nopair : ( u v : U g50-ab ) → ¬ ( g50-ab GreedyOrder.⊢ u > v )
g57-ab-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g57-ab-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g57-ab-lb : ( t : U g50-ab ) → suc zero Nat.≤ LenSearch.lenU t
g57-ab-lb ( PairU ( LetterU c ) ( LetterU d ) ) = s≤s z≤n

g57-snz : ( q : NRP g50-ab★ ) → keyN { g50-ab★ } q ≡ zero → ⊥
g57-snz q q0 = ★-nozero g57-ab-nopair g57-ab-lb ( q , q0 )

g57-nozero : ( q : NRP g50-l ) → keyN { g50-l } q ≡ zero → ⊥
g57-nozero q q0
  with cat-zero-arms { g50-ab★ } { g50-c } { 3086 } q q0
... | inj₁ ( ( u , ( v , ( (GreedyOrder.sub d) , le ) ) ) , k0 )
  = noPair-$ u v ( GreedyOrder.sub d )
... | inj₂ ( u₁ , ( v₁ , ( w₁ , ( w₀ , ( der , eq ) ) ) ) )
  = ★-neq-len g57-ab-nopair g57-ab-lb u₁ v₁ der eq₁
  where
  fw : LenSearch.lenU { g50-c } w₁ ≡ LenSearch.lenU { g50-c } w₀
  fw = flatLen-$ w₁ w₀
  r1 : LenSearch.lenU { g50-l }
       ( PairU { g50-ab★ } { g50-c } { 3086 } u₁ w₁ )
     ≡ LenSearch.lenU { g50-ab★ } u₁ + LenSearch.lenU { g50-c } w₁
  r1 = flat-PairU-len { g50-ab★ } { g50-c } { 3086 } { u₁ } { w₁ }
  r2 : LenSearch.lenU { g50-l }
       ( PairU { g50-ab★ } { g50-c } { 3086 } v₁ w₀ )
     ≡ LenSearch.lenU { g50-ab★ } v₁ + LenSearch.lenU { g50-c } w₀
  r2 = flat-PairU-len { g50-ab★ } { g50-c } { 3086 } { v₁ } { w₀ }
  step : LenSearch.lenU { g50-ab★ } u₁ + LenSearch.lenU { g50-c } w₁
       ≡ LenSearch.lenU { g50-ab★ } v₁ + LenSearch.lenU { g50-c } w₁
  step = trans (sym r1)
         (trans eq (trans r2 (cong ( λ z → LenSearch.lenU { g50-ab★ } v₁
                            + z ) (sym fw))))
  eq₁ : LenSearch.lenU { g50-ab★ } u₁ ≡ LenSearch.lenU { g50-ab★ } v₁
  eq₁ = +-cancelˡ-≡ ( LenSearch.lenU { g50-c } w₁ )
          ( LenSearch.lenU { g50-ab★ } u₁ ) ( LenSearch.lenU { g50-ab★ } v₁ )
          ( trans (trans (sym ( +-comm ( LenSearch.lenU { g50-ab★ } u₁ )
                            ( LenSearch.lenU { g50-c } w₁ ) ))
                       step)
              (+-comm ( LenSearch.lenU { g50-ab★ } v₁ )
                      ( LenSearch.lenU { g50-c } w₁ )) )
```

```agda
-- ## (58) THE UNIVERSAL YES AT A STAR ● STAR — AND THE SEARCH AGREES.
--   (57) refuted zeros arm by arm at a star ● letter. The geometry says
--   the NO side can NEVER fire when the right is also a star: every
--   realized body length is a gap of its star (one tree against the
--   empty forest), and for ANY two body lengths x and y the product
--   x·y is realized by BOTH stars — y copies of x on the left, x copies
--   of y on the right — so the mixed equation always fires at k = x·y.
--   `Semilinear ★-★-zero` proves it (with `rep-forests`/`rep-Tot-f`
--   carrying the repeated-forest weights); the inputs are two `Sem`
--   body witnesses and the arithmetic `x * y ≡ k`. Measured at a FRESH
--   star ● star:
--     * `g58-min-is`: the search publishes `just 0` at `( a b ) ★ ●
--       ( c d e ) ★` (probed first) — the prediction and the engine
--       agree;
--     * `g58-MGP`/`g58-min0`: `★-★-zero` with x = 2, y = 3, k = 6 —
--       the record EXISTS and IS `0` from two `Sem-dec` bits and one
--       `refl` product, no named trees.
--   With (56) (pumps hit gaps) and (57) (no zeros at letter rights),
--   the criterion now brackets the node class from BOTH sides; the
--   exact zero-cases characterization at star-left cats is the next
--   open piece.
g58-rb : RE
g58-rb = ( $ 'a' ` 3112 ) ● ( $ 'b' ` 3113 ) ` 3114

g58-r★ : RE
g58-r★ = g58-rb * (RE.ε∉fst RE.ε∉$) ` 3115

g58-sb : RE
g58-sb = ( $ 'c' ` 3116 ) ● ( ( $ 'd' ` 3117 ) ● ( $ 'e' ` 3118 )
  ` 3120 ) ` 3119

g58-s★ : RE
g58-s★ = g58-sb * (RE.ε∉fst RE.ε∉$) ` 3121

g58-nd : RE
g58-nd = g58-r★ ● g58-s★ ` 3122

g58-min-is : mgapSC g58-nd ≡ just 0
g58-min-is = refl

g58-sk : Sem (lenSL g58-rb) 2
g58-sk = MinGap.from-yes (Sem-dec (lenSL g58-rb) 2) refl

g58-sy : Sem (lenSL g58-sb) 3
g58-sy = MinGap.from-yes (Sem-dec (lenSL g58-sb) 3) refl

g58-MGP : MGP g58-nd
g58-MGP = ★-★-zero g58-rb g58-sb 2 3 6 g58-sk g58-sy (s≤s z≤n) refl

g58-min0 : keyN { g58-nd } (proj₁ g58-MGP) ≡ zero
g58-min0 = refl
```

```agda
-- ## (59) THE EXACT ZERO-CASES, RUN: THE (58) PAIR CLASSIFIES AS THE
--   MEET, AT k = 6. `Semilinear ★-zero-cases` (under nopair + lb) is
--   the (⟹) half of the characterization: every zero pair of `r★ ● s`
--   is EITHER a zero pair of the right OR yields `k ≥ 1`, a star pair
--   of gap `k` and two right members differing by `k` — and `★-zero-if`
--   is the (⟸) half, those exact data rebuilding the record through
--   `pump-step`. The (⟹) direction is (54)'s case tree refined by the
--   (57) length analysis: `★-ge-len` (the loser is not longer),
--   `nz⇒1≤` + `★-neq-len` (the gap is ≥ 1), `cat-eq` (the length
--   equation, solved for the right member's length). Battery at
--   `( a b ) ★ ● ( c d e ) ★` — the (58) node, whose published pair
--   `g58-MGP` is concrete data:
--     * `g59-k`: `★-zero-cases` run on it, reading off the `k` of the
--       arm it lands in (0 would mean the right-zero arm);
--     * `g59-k-is ≡ 6`: the pair CLASSIFIES as the meet — the right
--       `( c d e ) ★` has no zero pair of its own — and the gap is the
--       product `2 * 3 = 6` that (58) predicted, computed, not stated.
--   The characterization is now proved in BOTH directions and measured
--   at a node where both halves are decidable inputs.
g59-nopair : ( u v : U g58-rb ) → ¬ ( g58-rb GreedyOrder.⊢ u > v )
g59-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g59-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g59-lb : ( t : U g58-rb ) → suc zero Nat.≤ LenSearch.lenU t
g59-lb ( PairU ( LetterU c ) ( LetterU d ) ) = s≤s z≤n

g59-k : ℕ
g59-k with ★-zero-cases g59-nopair g59-lb
          ( proj₁ g58-MGP ) g58-min0
... | inj₁ _ = 0
... | inj₂ ( k , _ ) = k

g59-k-is : g59-k ≡ 6
g59-k-is = refl
```

```agda
-- ## (60) THE RIGID-RIGHT NO SIDE, GENERALIZED — AND THE STAR-SPECTRUM
--   BRIDGE. (57) refuted zeros at ONE node with hand-proved hypotheses;
--   `Semilinear ★-zero-none` makes the shape a theorem: a star-left cat
--   over a right whose members ALL weigh the same (a letter —
--   `flatLen-$`) and which has no pair of its own has NO zero pair —
--   the mixed arm's length equation cancels to an equal-length pair of
--   the left star (`★-neq-len` refutes), the right-zero arm dies at the
--   right's pair-freeness. And `★-gap-sem` is the ⟸ star-spectrum
--   bridge as a theorem: a realized length `k ≥ 1` of the star's own
--   description IS a star pair's gap (realize-Tot → non-empty forest →
--   star-cons-nil), so with (59)'s `★-forest` the star side is settled
--   BOTH ways, and `Sem-dec` decides the hypothesis. Measured at a
--   FRESH node `c★ ● d`:
--     * `g60-min-is`: the search publishes `just 1` (probed first) —
--       consistent with, and predicted by, the no-side theorem;
--     * `g60-nozero`: NO zero pair — a THEOREM from four descriptor-
--       level hypotheses (two are `noPair-$`, one `flatLen-$`, one
--       `s≤s z≤n`), not a search verdict;
--     * `g60-gap3`/`g60-sk3`: the bridge run — one `Sem-dec` bit
--       produces a star NRP pair of gap 3, computed by the theorem.
--   What remains undecided at a general right: the member-difference
--   meet (rigid rights now settle the NO side outright).
g60-lc : RE
g60-lc = $ 'c' ` 3123

g60-l★ : RE
g60-l★ = g60-lc * RE.ε∉$ ` 3124

g60-rb : RE
g60-rb = $ 'd' ` 3125

g60-nd : RE
g60-nd = g60-l★ ● g60-rb ` 3126

g60-min-is : mgapSC g60-nd ≡ just 1
g60-min-is = refl

g60-nopair : ( u v : U g60-lc ) → ¬ ( g60-lc GreedyOrder.⊢ u > v )
g60-nopair = noPair-$

g60-lb : ( t : U g60-lc ) → suc zero Nat.≤ LenSearch.lenU t
g60-lb ( LetterU c ) = s≤s z≤n

g60-nozero : ¬ ( Σ[ q ∈ NRP g60-nd ] ( keyN { g60-nd } q ≡ zero ) )
g60-nozero = ★-zero-none g60-nopair g60-lb flatLen-$ noPair-$

g60-sk3 : Sem (lenSL g60-l★) 3
g60-sk3 = MinGap.from-yes (Sem-dec (lenSL g60-l★) 3) refl

g60-gap3 : Σ[ q ∈ NRP g60-l★ ] ( keyN { g60-l★ } q ≡ 3 )
g60-gap3 = ★-gap-sem 3 (s≤s z≤n) g60-sk3
```

```agda
-- ## (61) THE MEET DECIDED AT BOUNDED RIGHTS — NO IS A COMPUTATION,
--   AND YES BUILDS THE RECORD. (60) left exactly one open half of the
--   zero-cases meet: the member-difference at a general right. When
--   the right's member set is BOUNDED (`bdd : Sem A n → n ≤ p` — the
--   `Sem-side` shape), witnesses and difference are `≤ p`, and
--   `Semilinear meet-bdd-dec` DECIDES the meet by a finite scan of
--   total `Sem-dec` bits. `meet-MGP` consumes the YES answer: one
--   application runs the whole descriptor pipeline (decision →
--   `★-gap-sem` star pair → `★-zero-if` cat pair → record). Measured
--   at TWO fresh nodes sharing the bounded right `r + (s t)` — member
--   lengths exactly {1, 2}:
--     * `( p q ) ★ ● ( r + ( s t ) )`: the left gaps are EVEN (body
--       length 2), the right differences are `1` —
--       `g61-meet-no`: the DECISION says no (`refl` bit) — the
--       criterion's NO side as a computation, for the first time;
--       `g61-min-is`: the search publishes `just 1` — no zero, and
--       interestingly the minimum is BELOW the star's own gap 2: a
--       mixed pair `([ p q ] · r , · s t)` totals 3 vs 2 — mixed
--       arithmetic shifts parity; the theorem and the engine agree
--       there is no zero;
--     * `u★ ● ( r + ( s t ) )`: every `k ≥ 1` is a left gap, `1 + 1
--       = 2` witnesses the meet — `g61b-meet-yes` (the decision,
--       `refl`), `g61b-MGP`/`g61b-min0` (the record BUILT from the
--       decision's own witness), `g61b-min-is` (the search publishes
--       `just 0`) — YES and search agreeing, built by the pipeline.
--   At bounded rights the zero-cases disjunction now has DECIDABLE
--   meet arms at every node of this class; unbounded rights (stars,
--   pumps) stay the named open half.
g61-lb : RE
g61-lb = ( $ 'p' ` 3127 ) ● ( $ 'q' ` 3128 ) ` 3129

g61-l★ : RE
g61-l★ = g61-lb * (RE.ε∉fst RE.ε∉$) ` 3130

g61-rs : RE
g61-rs = $ 'r' ` 3131

g61-rt : RE
g61-rt = ( $ 's' ` 3132 ) ● ( $ 't' ` 3133 ) ` 3134

g61-r : RE
g61-r = g61-rs + g61-rt ` 3135

g61-nd : RE
g61-nd = g61-l★ ● g61-r ` 3136

g61-bdd : ( n : ℕ ) → Sem (lenSL g61-r) n → n Nat.≤ suc (suc zero)
g61-bdd n (inj₁ refl) = s≤s z≤n
g61-bdd n (inj₂ ( p , ( q , ( refl , ( refl , refl ) ) ) ))
  = s≤s (s≤s z≤n)

g61-meet-no : is-yes? (meet-bdd-dec { g61-lb } { RE.ε∉fst RE.ε∉$ }
    { 3130 } (lenSL g61-r) 2 g61-bdd) ≡ false
g61-meet-no = refl

g61-min-is : mgapSC g61-nd ≡ just 1
g61-min-is = refl

g61b-lb : RE
g61b-lb = $ 'u' ` 3137

g61b-l★ : RE
g61b-l★ = g61b-lb * RE.ε∉$ ` 3138

g61b-nd : RE
g61b-nd = g61b-l★ ● g61-r ` 3139

g61b-meet-yes : is-yes? (meet-bdd-dec { g61b-lb } { RE.ε∉$ }
    { 3138 } (lenSL g61-r) 2 g61-bdd) ≡ true
g61b-meet-yes = refl

-- the YES the decision proves, spelled out as data: k = 1, B = 1,
--   members 1 + 1. (The bit above says a witness EXISTS; this is one
--   such witness — the builder below consumes witnesses, not bits.)
g61b-sk1 : Sem (lenSL g61b-l★) 1
g61b-sk1 = MinGap.from-yes (Sem-dec (lenSL g61b-l★) 1) refl

g61b-sB : Sem (lenSL g61-r) 1
g61b-sB = MinGap.from-yes (Sem-dec (lenSL g61-r) 1) refl

g61b-sD : Sem (lenSL g61-r) 2
g61b-sD = MinGap.from-yes (Sem-dec (lenSL g61-r) 2) refl

g61b-meet : Cat-Meet g61b-lb RE.ε∉$ 3138 (lenSL g61-r)
g61b-meet = ( 1 , ( s≤s z≤n , g61b-sk1 , ( 1 , ( g61b-sB , g61b-sD ) ) ) )

g61b-MGP : MGP g61b-nd
g61b-MGP = meet-MGP { g61b-lb } { g61-r } { RE.ε∉$ } { 3138 } { 3139 }
             noPair-$ g61b-meet

g61b-min0 : keyN { g61b-nd } (proj₁ g61b-MGP) ≡ zero
g61b-min0 = refl

g61b-min-is : mgapSC g61b-nd ≡ just 0
g61b-min-is = refl
```

```agda
-- ## (62) THE ZERO DECIDED — BOTH ARMS, BOTH ANSWERS, AT BOUNDED
--   RIGHTS. (61) decided the meet arm; `Semilinear cat-zero-bdd?` now
--   decides the WHOLE zero predicate at a star-left, bounded-right
--   cat: the right-zero arm arrives as a hypothesis decision `rz?`
--   (its YES builds the cat pair under an identical left tree —
--   `rz-cat-yes`, `seq₂ refl`, the left contributing nothing), the
--   meet arm is scanned, and NO refutes BOTH arms through (59)'s
--   exact cases — whose star half is now closed in the ⟹ direction
--   too (`★-pair-sem` reads a star pair's gap back as a `Sem`
--   length). Measured at THREE nodes:
--     * `( p q ) ★ ● ( r + ( s t ) )` — the (61) NO node. The right's
--       OWN zero-pair question, answered by hand (tree inversion:
--       mixed pairs are length-impossible — `2 ≤ 1`; same-branch
--       pairs would need a letter order or a cat order on letters —
--       none exists; the three `+` constructors are EXHAUSTIVE):
--       `¬g62rz`. The WHOLE decision then computes to NO — a `refl`
--       bit (`g62-zero-no`), the criterion's zero predicate as a
--       computation with a refuted conclusion; and the engine
--       publishes `just 1` ((61)'s `g61-min-is`) — a minimum that is
--       NOT zero: theorem and search agree for the third time;
--     * `u★ ● ( r + ( s t ) )` — the (61) YES node: rz? = no, but
--       the scan finds the meet — the full decision returns YES
--       (`g62c-zero-yes`), agreeing with the published `just 0`;
--     * a FRESH `( a b ) ★ ● ( ( c d ) + ( e f ) )`: the right HAS a
--       zero pair — two length-2 members cross-related by `choice-lr`
--       at gap 0 (`g62b-rz-yes`, a `refl` keyN). The decision returns
--       YES from the RIGHT-ZERO arm alone (`g62b-zero-yes`) — the
--       first measured node of that arm — and the search publishes
--       `just 0` for both the right (`g62b-rmin-is`) and the cat
--       (`g62b-min-is`): agreement again.
--   A star-left cat over a bounded right: zero DECIDED — right-zero
--   YES, meet YES, and full NO, all as computations, all agreeing
--   with the search. Unbounded rights (stars, pumps) stay the named
--   open case for the DECISION; the engine's totality at cats too.
g62-nopair : ( u v : U g61-lb ) → ¬ ( g61-lb GreedyOrder.⊢ u > v )
g62-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g62-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g62-lbounds : ( t : U g61-lb ) → suc zero Nat.≤ LenSearch.lenU t
g62-lbounds ( PairU ( LetterU p ) ( LetterU q ) ) = s≤s z≤n

-- the right's own zero-pair question, answered by hand
g62-¬2≤1 : suc (suc zero) Nat.≤ suc zero → ⊥
g62-¬2≤1 (s≤s ())

¬g62rz : ( Σ[ q′ ∈ NRP g61-r ] ( keyN { g61-r } q′ ≡ zero ) ) → ⊥
¬g62rz ( ( ( LeftU ( LetterU p ) ,
             ( RightU ( PairU ( LetterU s₁ ) ( LetterU t₁ ) ) ,
             ( ( GreedyOrder.sub GreedyOrder.choice-lr ) , le ) ) ) ) , k0 )
  = g62-¬2≤1 le
¬g62rz ( ( ( LeftU ( LetterU p ) ,
             ( LeftU ( LetterU p₂ ) ,
             ( ( GreedyOrder.sub
                 ( GreedyOrder.choice-ll ( GreedyOrder.sub () ) ) )
             , _ ) ) ) ) , k0 )
¬g62rz ( ( ( RightU ( PairU ( LetterU s₁ ) ( LetterU t₁ ) ) ,
             ( RightU ( PairU ( LetterU s₂ ) ( LetterU t₂ ) ) ,
             ( ( GreedyOrder.sub
                 ( GreedyOrder.choice-rr
                   ( GreedyOrder.sub
                     ( GreedyOrder.seq₁ ( GreedyOrder.sub () ) ) ) ) )
             , _ ) ) ) ) , k0 )
¬g62rz ( ( ( RightU ( PairU ( LetterU s₁ ) ( LetterU t₁ ) ) ,
             ( RightU ( PairU ( LetterU s₂ ) ( LetterU t₂ ) ) ,
             ( ( GreedyOrder.sub
                 ( GreedyOrder.choice-rr
                   ( GreedyOrder.sub
                     ( GreedyOrder.seq₂ refl
                       ( GreedyOrder.sub () ) ) ) ) )
             , _ ) ) ) ) , k0 )

g62-zero-no : is-yes? (cat-zero-bdd? { g61-lb } { g61-r }
  { RE.ε∉fst RE.ε∉$ } { 3130 } { 3136 }
  g62-nopair g62-lbounds 2 g61-bdd (no ¬g62rz)) ≡ false
g62-zero-no = refl

-- the fresh right-zero-YES node
g62b-lb : RE
g62b-lb = ( $ 'a' ` 3140 ) ● ( $ 'b' ` 3141 ) ` 3142

g62b-rs : RE
g62b-rs = ( $ 'c' ` 3143 ) ● ( $ 'd' ` 3144 ) ` 3145

g62b-rt : RE
g62b-rt = ( $ 'e' ` 3146 ) ● ( $ 'f' ` 3147 ) ` 3148

g62b-r : RE
g62b-r = g62b-rs + g62b-rt ` 3149

g62b-l★ : RE
g62b-l★ = g62b-lb * (RE.ε∉fst RE.ε∉$) ` 3150

g62b-nd : RE
g62b-nd = g62b-l★ ● g62b-r ` 3151

g62b-rmin-is : mgapSC g62b-r ≡ just 0
g62b-rmin-is = refl

-- the right HAS a zero pair: two length-2 members, cross-ordered
g62b-rz-yes : Σ[ q′ ∈ NRP g62b-r ] ( keyN { g62b-r } q′ ≡ zero )
g62b-rz-yes =
  ( ( ( LeftU ( PairU ( LetterU 'c' ) ( LetterU 'd' ) ) ) ,
    ( RightU ( PairU ( LetterU 'e' ) ( LetterU 'f' ) ) ,
    ( ( GreedyOrder.sub GreedyOrder.choice-lr ) , s≤s (s≤s z≤n) ) ) ) ,
    refl )

g62b-bdd : ( n : ℕ ) → Sem (lenSL g62b-r) n → n Nat.≤ suc (suc zero)
g62b-bdd n (inj₁ ( p , ( q , ( refl , ( refl , refl ) ) ) ))
  = s≤s (s≤s z≤n)
g62b-bdd n (inj₂ ( p , ( q , ( refl , ( refl , refl ) ) ) ))
  = s≤s (s≤s z≤n)

g62b-nopair : ( u v : U g62b-lb ) → ¬ ( g62b-lb GreedyOrder.⊢ u > v )
g62b-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g62b-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g62b-lbounds : ( t : U g62b-lb ) → suc zero Nat.≤ LenSearch.lenU t
g62b-lbounds ( PairU ( LetterU a ) ( LetterU b ) ) = s≤s z≤n

g62b-zero-yes : is-yes? (cat-zero-bdd? { g62b-lb } { g62b-r }
  { RE.ε∉fst RE.ε∉$ } { 3150 } { 3151 }
  g62b-nopair g62b-lbounds 2 g62b-bdd (yes g62b-rz-yes)) ≡ true
g62b-zero-yes = refl

g62b-min-is : mgapSC g62b-nd ≡ just 0
g62b-min-is = refl

-- the meet arm at the (61) `u★` node, through the FULL decision
g62c-lbounds : ( t : U g61b-lb ) → suc zero Nat.≤ LenSearch.lenU t
g62c-lbounds ( LetterU u ) = s≤s z≤n

g62c-zero-yes : is-yes? (cat-zero-bdd? { g61b-lb } { g61-r }
  { RE.ε∉$ } { 3138 } { 3139 }
  noPair-$ g62c-lbounds 2 g61-bdd (no ¬g62rz)) ≡ true
g62c-zero-yes = refl
```

```agda
-- ## (63) THE ZERO DECIDED AT EVERY SIDE-DESCRIBED RIGHT — THE
--   ENGINE'S OWN CLASSIFICATION FEEDS THE CRITERION.
--   `Semilinear cat-zero-side?` consumes the engine's `Sem-side`
--   descriptor and decides the zero of a star-left cat over ANY
--   described right: all-bounded leaves → (62)'s scan on the MERGED
--   bound (`side-form?`: ⊔ at sums, + at cats); a period leaf
--   ANYWHERE → its iterator is transported through ∪ (injection) and
--   ⊕ (pairing any member of the other factor), and `meet-pmp`
--   CONSTRUCTS the meet at k = p · d — p copies of the smallest
--   left-body member d (≥ 1 via exact `realize` + `lb`), while
--   `dist-iter` realizes the SAME multiple as a right difference from
--   the iterator's base. So AT PERIODIC RIGHTS THE MEET NEVER FAILS:
--   the zero always EXISTS there, built from the descriptor alone —
--   the (56) pump YES, upgraded from given data to COMPUTED data.
--   Measured at three nodes:
--     * FRESH `( p q ) ★ ● ( g h ) ★`: the descriptor SUCCEEDS at
--       the star right (`g63-sd-just` — `Sem-side` answers, no
--       don't-know), the decision answers YES (`g63-zero-yes`), and
--       the search publishes `just 0` (`g63-min-is`, probed first):
--       agreement. The right's OWN zero question is refuted by (57)'s
--       theorem (`g63-rz-no = ★-nozero ...`): at this node the zero
--       comes from the MEET arm exactly as the construction says;
--     * the (61) NO node, now driven by the COMPUTED descriptor
--       instead of hand certificates: still NO (`g63b-zero-no`) —
--       the same answer as (62)'s hand-fed decision, one level more
--       automated (the bound it scans, 3 not 2, comes from ⊔);
--     * the (61) YES node: still YES (`g63c-zero-yes`).
--   The criterion line at described rights is now COMPLETE: bounded
--   rights decided both ways (62), periodic rights always YES (this
--   increment), the branch chosen by the engine's own `Sem-side`.
--   Staying open, named: rights the descriptor CANNOT describe
--   (`Sem-side ≡ nothing` — the mixed-cat spectrum arithmetic of the
--   engine status), and the `Dec (Iso)`/`●-Row★` totality headline.
g63-lb : RE
g63-lb = ( $ 'p' ` 3152 ) ● ( $ 'q' ` 3153 ) ` 3154

g63-l★ : RE
g63-l★ = g63-lb * (RE.ε∉fst RE.ε∉$) ` 3155

g63-rb : RE
g63-rb = ( $ 'g' ` 3156 ) ● ( $ 'h' ` 3157 ) ` 3158

g63-r : RE
g63-r = g63-rb * (RE.ε∉fst RE.ε∉$) ` 3159

g63-nd : RE
g63-nd = g63-l★ ● g63-r ` 3160

g63-nopair : ( u v : U g63-lb ) → ¬ ( g63-lb GreedyOrder.⊢ u > v )
g63-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g63-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g63-lbounds : ( t : U g63-lb ) → suc zero Nat.≤ LenSearch.lenU t
g63-lbounds ( PairU ( LetterU p ) ( LetterU q ) ) = s≤s z≤n

g63-nopair-r : ( u v : U g63-rb ) → ¬ ( g63-rb GreedyOrder.⊢ u > v )
g63-nopair-r ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g63-nopair-r ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g63-lbounds-r : ( t : U g63-rb ) → suc zero Nat.≤ LenSearch.lenU t
g63-lbounds-r ( PairU ( LetterU g ) ( LetterU h ) ) = s≤s z≤n

-- the right's OWN zero question, refuted by (57)'s theorem
g63-rz-no : ( Σ[ q′ ∈ NRP g63-r ] ( keyN { g63-r } q′ ≡ zero ) ) → ⊥
g63-rz-no = ★-nozero g63-nopair-r g63-lbounds-r

-- a hand period certificate (the fallback branch's data): the star of
-- `( g h )` is closed under 2 — every member takes one more `[ g h ]`
g63-m2 : Sem (lenSL g63-rb) (suc (suc zero))
g63-m2 = ( 1 , ( 1 , ( refl , ( refl , refl ) ) ) )

g63-cl : Closed (lenSL g63-r) (suc (suc zero))
g63-cl = closed-mon (lenSL g63-rb) (suc (suc zero)) g63-m2

-- the descriptor SUCCEEDS at the star right
g63-sd-just : is-just (Sem-side (lenSL g63-r)) ≡ true
g63-sd-just = refl

g63-dec : Dec ( Σ[ q ∈ NRP g63-nd ] ( keyN { g63-nd } q ≡ zero ) )
g63-dec with Sem-side (lenSL g63-r)
... | just sd = cat-zero-side? { g63-lb } { g63-r }
    { RE.ε∉fst RE.ε∉$ } { 3155 } { 3160 }
    g63-nopair g63-lbounds (no g63-rz-no) sd
... | nothing = yes (cat-zero-pmp { g63-lb } { g63-r }
    { RE.ε∉fst RE.ε∉$ } { 3155 } { 3160 }
    g63-nopair g63-lbounds (suc (suc zero)) (s≤s z≤n) g63-cl)

g63-zero-yes : is-yes? g63-dec ≡ true
g63-zero-yes = refl

g63-min-is : mgapSC g63-nd ≡ just 0
g63-min-is = refl

-- (62)'s decisions, re-driven by the COMPUTED descriptor
g63b-dec : Dec ( Σ[ q ∈ NRP g61-nd ] ( keyN { g61-nd } q ≡ zero ) )
g63b-dec with Sem-side (lenSL g61-r)
... | just sd = cat-zero-side? { g61-lb } { g61-r }
    { RE.ε∉fst RE.ε∉$ } { 3130 } { 3136 }
    g62-nopair g62-lbounds (no ¬g62rz) sd
... | nothing = cat-zero-bdd? { g61-lb } { g61-r }
    { RE.ε∉fst RE.ε∉$ } { 3130 } { 3136 }
    g62-nopair g62-lbounds 2 g61-bdd (no ¬g62rz)

g63b-zero-no : is-yes? g63b-dec ≡ false
g63b-zero-no = refl

g63c-dec : Dec ( Σ[ q ∈ NRP g61b-nd ] ( keyN { g61b-nd } q ≡ zero ) )
g63c-dec with Sem-side (lenSL g61-r)
... | just sd = cat-zero-side? { g61b-lb } { g61-r }
    { RE.ε∉$ } { 3138 } { 3139 }
    noPair-$ g62c-lbounds (no ¬g62rz) sd
... | nothing = cat-zero-bdd? { g61b-lb } { g61-r }
    { RE.ε∉$ } { 3138 } { 3139 }
    noPair-$ g62c-lbounds 2 g61-bdd (no ¬g62rz)

g63c-zero-yes : is-yes? g63c-dec ≡ true
g63c-zero-yes = refl
```

```agda
-- ## (64) THE CRITERION WITH COMPUTED CERTIFICATES, AND ITS SEARCH
--   RULE — BUILT, SOUND, AND MEASURED AS SHADOWED. `Semilinear
--   cat-zero-pmp?` runs the (63) decision with NO hand hypotheses:
--   the no-pair certificate is the NEGATIVE ANSWER of the engine's
--   `rp?` at the BODY (`Descend RP` is literally the Σ over `⊢ _ >ᵍ _`),
--   and the members-≥-1 bound is the engine's own `StarBound len≥1`.
--   `SumCompose ●-min-★meet-go` feeds the pair it builds to `zero-MGP`
--   — a gap-0 pair is AUTOMATICALLY minimal — so a criterion zero is a
--   PUBLISHED record, and the `●` rule list gains a NINTH rule (at the
--   END of the tail, after the four star scans, before the pair pool).
--   THE PICTURE, measured at three right shapes — the rule's own bit
--   AND the whole nine-rule attribution mask at each node (bit 0 = the
--   NEW rule declines, 1 = star scan, 2 = seq, 3 = tail, 4 = spine,
--   5 = pair pool, 6 = exact-distance, 7 = right zero arm, 8 = left
--   zero arm; a SET bit is a DECLINE):
--     * BOUNDED cat right `R1 = ( ( a b ) ● ( c d ) )` — no pairs AT
--       ALL (`zm? ≡ false`, an empty record); mask 509 = EVERY rule
--       declines EXCEPT the §6.2 star-scan `●-min-★` (bit 1 clear,
--       and the right is bounded + known, exactly its hypothesis) —
--       the node value is `just 2`. The descriptor EXISTS and is
--       BOUNDED, and the new rule DECLINES — by design: at bounded
--       descriptors the (62) DECISION is the line, not a constructed
--       zero, and its NO is measured below by (62) itself;
--     * cat right `R3 = ( ( a b ) ★ ● ( c d ) )` — PERIODIC with a
--       POSITIVE own record (`zm? ≡ false`: the right's minimum pair
--       does NOT lift through the bounded concatenation), so BOTH
--       zero arms decline. Mask 446: the new rule ANSWERS (bit 0
--       clear), the four star scans AND the pair pool all DECLINE —
--       but bit 6 is clear TOO: the exact-distance rule `●-dist`
--       ANSWERS as well, and it sits earlier in the list, so it is
--       the one that publishes; the node value is `just 0` and the
--       published record carries the zero minimum (`g64-min0`). THE
--       NEW RULE IS SHADOWED HERE — it constructs the same zero, by a
--       different route (the (63) meet at `p · d`, needing only the
--       DESCRIPTOR, not the pair-distance machinery);
--     * star over a PAIR-CARRYING body `R5 = ( ( a a a ) + ( b c ) ) ★`
--       — periodic, its own record carries a zero; mask 318: the
--       RIGHT-ZERO ARM fires first (`mgp-●-0ʳ`), the new rule answers
--       too, shadowed again; the node value is `just 0`.
-- THE HONEST READING: the bridge is BUILT — the criterion's theorem
--   now has data-free certificates and a search rule whose output is
--   MEASURED to be the correct record — but at every node tried an
--   EARLIER rule reaches the node first. The class where the new rule
--   WOULD be the only route is named exactly: a right that `Sem-side`
--   describes WITH A PERIOD while `Dist?` (the pair-distance decision
--   `●-dist` reads) DECLINES on it — the (39) counterexample family,
--   closed for that witness by the `dist-cat` arm, is the shape. NOT
--   touched by this increment and still open: the bounded-descriptor
--   half as a search rule, and the headline totality `●-Row★`.
-- WHAT DID NOT MOVE: with the ninth rule in the dispatch, EVERY number
--   in every earlier battery still type-checks by `refl` (chain gate):
--   the rule answers 0, 0 is the least a gap can be, and it sits at
--   the END of the tail, so no earlier attribution changes.
g64-R1 : RE
g64-R1 = ( ( $ 'a' ` 3161 ) ● ( $ 'b' ` 3162 ) ` 3163 )
  ● ( ( $ 'c' ` 3164 ) ● ( $ 'd' ` 3165 ) ` 3166 ) ` 3167

g64-R3b : RE
g64-R3b = ( $ 'a' ` 3168 ) ● ( $ 'b' ` 3169 ) ` 3170

g64-R3★ : RE
g64-R3★ = g64-R3b * (RE.ε∉fst RE.ε∉$) ` 3171

g64-R3 : RE
g64-R3 = ( g64-R3★ ● ( ( $ 'c' ` 3172 ) ● ( $ 'd' ` 3173 ) ` 3174 ) ` 3175 )

g64-R5l : RE
g64-R5l = ( $ 'a' ` 3176 ) ● ( ( $ 'a' ` 3177 ) ● ( $ 'a' ` 3178 ) ` 3179 ) ` 3180

g64-R5r : RE
g64-R5r = ( $ 'b' ` 3181 ) ● ( $ 'c' ` 3182 ) ` 3183

g64-R5b : RE
g64-R5b = ( g64-R5l + g64-R5r ` 3184 )

g64-nεR5 : RE.ε∉ g64-R5b
g64-nεR5-in = RE.ε∉fst RE.ε∉$
g64-nεR5 = RE.ε∉_+_ (RE.ε∉snd g64-nεR5-in) (RE.ε∉fst RE.ε∉$)

g64-R5 : RE
g64-R5 = g64-R5b * g64-nεR5 ` 3185

g64-Lb : RE
g64-Lb = ( $ 'p' ` 3186 ) ● ( $ 'q' ` 3187 ) ` 3188

g64-L★ : RE
g64-L★ = g64-Lb * (RE.ε∉fst RE.ε∉$) ` 3189

g64-n1 : RE
g64-n1 = g64-L★ ● g64-R1 ` 3190

g64-n3 : RE
g64-n3 = g64-L★ ● g64-R3 ` 3191

g64-n5 : RE
g64-n5 = g64-L★ ● g64-R5 ` 3192

g64-nopair : ( u v : U g64-Lb ) → ¬ ( g64-Lb GreedyOrder.⊢ u > v )
g64-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₁ d₁ ) ) = noPair-$ a₁ a₂ d₁
g64-nopair ( PairU a₁ b₁ ) ( PairU a₂ b₂ )
  ( GreedyOrder.sub ( GreedyOrder.seq₂ e d₂ ) ) = noPair-$ b₁ b₂ d₂

g64-lbounds : ( t : U g64-Lb ) → suc zero Nat.≤ LenSearch.lenU t
g64-lbounds ( PairU ( LetterU p ) ( LetterU q ) ) = s≤s z≤n

-- the engine's OWN certificates, computed:
g64-rpR1-no : is-yes? (rp? g64-R1) ≡ false
g64-rpR1-no = refl

g64-rpL★-yes : is-yes? (rp? g64-L★) ≡ true
g64-rpL★-yes = refl

-- R1 carries NO related pair at all: an empty record, and no zero arm
g64-rzR1-no : zm? (KnownM? g64-R1) ≡ false
g64-rzR1-no = refl

-- the bounded descriptor exists and the constructed rule DECLINES
g64-sd1-just : is-just (Sem-side (lenSL g64-R1)) ≡ true
g64-sd1-just = refl

g64-cz1-no : is-just (cat-zero-pmp? g64-Lb (RE.ε∉fst RE.ε∉$) 3189 3190
  g64-R1) ≡ false
g64-cz1-no = refl

-- the right has NO related pair at all, from the engine's `rp?`:
g64-just-↓ : { A : Set } → ( ma : Maybe A )
  → ( p : is-just ma ≡ true ) → A
g64-just-↓ ( just a ) _ = a
g64-just-↓ nothing ()

g64-¬dec : { A : Set } → ( d : Dec A ) → ( is-yes? d ≡ false ) → ¬ A
g64-¬dec ( yes a ) ()
g64-¬dec ( no ¬a ) _ = ¬a

g64-¬rp1 : RP g64-R1 → ⊥
g64-¬rp1 = g64-¬dec (rp? g64-R1) g64-rpR1-no

g64-¬zero1 : ( Σ[ q′ ∈ NRP g64-R1 ] ( keyN { g64-R1 } q′ ≡ zero ) ) → ⊥
g64-¬zero1 ( ( u , ( v , ( der , _ ) ) ) , k0 ) = g64-¬rp1 ( u , ( v , der ) )

-- (62)'s FULL zero decision, driven by the COMPUTED descriptor bound
-- and the engine's `rp?`: it says NO — agreeing with the `just 2`
g64-sd1 : Side (lenSL g64-R1)
g64-sd1 = g64-just-↓ (Sem-side (lenSL g64-R1)) g64-sd1-just

g64-no1 : is-yes? (cat-zero-side? { g64-Lb } { g64-R1 }
  { RE.ε∉fst RE.ε∉$ } { 3189 } { 3190 }
  g64-nopair g64-lbounds (no g64-¬zero1) g64-sd1) ≡ false
g64-no1 = refl

-- the engine at the bounded-right node: the §6.2 star-scan publishes 2
g64-m1-is : mgapSC g64-n1 ≡ just 2
g64-m1-is = refl

-- the PERIODIC right with a POSITIVE own record: no zero arm reads it
g64-rzR3-no : zm? (KnownM? g64-R3) ≡ false
g64-rzR3-no = refl

g64-sd3-just : is-just (Sem-side (lenSL g64-R3)) ≡ true
g64-sd3-just = refl

-- the criterion, ALL data computed, CONSTRUCTS the zero pair
g64-cz3-yes : is-just (cat-zero-pmp? g64-Lb (RE.ε∉fst RE.ε∉$) 3189 3191
  g64-R3) ≡ true
g64-cz3-yes = refl

-- and the search publishes it: the meet is the node's minimum
g64-m3-is : mgapSC g64-n3 ≡ just 0
g64-m3-is = refl

-- the zero record, as a theorem from the constructed pair: the
-- search's published minimum IS 0 at the node
g64-zr? : ( r : RE ) → Bool
g64-zr? r with KnownM? r
...   | nothing = false
...   | just ks = is-just (zeroMin? ks)

g64-min0 : g64-zr? g64-n3 ≡ true
g64-min0 = refl

-- the periodic right carrying its OWN zero: the zero arm pre-empts,
-- the rule is not the only route (measured)
g64-rzR5-yes : zm? (KnownM? g64-R5) ≡ true
g64-rzR5-yes = refl

g64-m5-is : mgapSC g64-n5 ≡ just 0
g64-m5-is = refl

-- THE NINE-RULE ATTRIBUTION AT EACH NODE. A SET BIT IS A DECLINE:
--   bit 0 the NEW rule `●-min-★meet-go`, 1 `●-min-★`, 2 `★seq`,
--   3 `★tail`, 4 `★spine`, 5 `●-min-pair` (pool), 6 `●-dist`
--   (exact-distance), 7 the right's zero arm, 8 the left's zero arm.
g64-kr : ( r : RE ) → ( p : is-just (KnownM? r) ≡ true ) → KGap r
g64-kr r p with KnownM? r
g64-kr r p | just k = k
g64-kr r () | nothing

g64-rp✓ : ( r : RE ) → ( p : is-yes? (rp? r) ≡ true ) → RP r
g64-rp✓ r p with rp? r
g64-rp✓ r p | yes rp = rp
g64-rp✓ r () | no ¬rp

g64-pic : ( l s : RE ) ( loc : ℕ ) → ( ks : KGap s ) → ( rp : RP l ) → ℕ
g64-pic l s loc ks rp = bit (●-min-★meet-go {s = s} {loc} l ks) * 1
  + bit (●-min-★-go {s = s} {loc} l ks) * 2
  + bit (●-min-★seq-go {s = s} {loc} l ks) * 4
  + bit (●-min-★tail-go {s = s} {loc} l ks) * 8
  + bit (●-min-★spine-go {s = s} {loc} l ks) * 16
  + bit (●-min-pair-go {s = s} {loc} l (KnownM? l) ks) * 32
  + bit (●-goM-d {l = l} {s = s} {loc} (KnownM? l) rp) * 64
  + zbit (zm? (KnownM? s)) * 128
  + zbit (zm? (KnownM? l)) * 256
  where
  bit : {A : Set} → Maybe A → ℕ
  bit (just _) = 0
  bit nothing  = 1
  zbit : Bool → ℕ
  zbit true  = 0
  zbit false = 1

g64-ks1 : KGap g64-R1
g64-ks1 = g64-kr g64-R1 refl

g64-ks3b : KGap g64-R3
g64-ks3b = g64-kr g64-R3 refl

g64-ks5b : KGap g64-R5
g64-ks5b = g64-kr g64-R5 refl

g64-rpLb : RP g64-L★
g64-rpLb = g64-rp✓ g64-L★ g64-rpL★-yes

g64-pic1 : ℕ
g64-pic1 = g64-pic g64-L★ g64-R1 3190 g64-ks1 g64-rpLb

g64-pic1-is : g64-pic1 ≡ 509
g64-pic1-is = refl

g64-pic3 : ℕ
g64-pic3 = g64-pic g64-L★ g64-R3 3191 g64-ks3b g64-rpLb

g64-pic3-is : g64-pic3 ≡ 446
g64-pic3-is = refl

g64-pic5 : ℕ
g64-pic5 = g64-pic g64-L★ g64-R5 3192 g64-ks5b g64-rpLb

g64-pic5-is : g64-pic5 ≡ 318
g64-pic5-is = refl
```

```agda
-- ## (65) THE FIRST PUBLISHER: A NODE THE SEARCH COULD NOT DECIDE
--   WITHOUT THE CRITERION RULE. (64) named the class where its new
--   rule would be the only route — a right `Sem-side` describes WITH
--   A PERIOD while the earlier rules decline on it — and this
--   increment FINDS it, by way of a SIDE-THEORY discovery: the
--   descriptor's own merge rules decide which sides are REACHABLE.
--   `∪-merge` MERGES two pumps into one `sdd-pmp` (product period),
--   and `⊕-merge` passes a pump through a bounded factor — so a bare
--   `sdd-pmp` right is answered by `●-goM-★`'s pmp clause, which
--   builds the SAME meet (`repl b₀ q` + `rp-★-list`): at every node
--   tried in (64) and here (bare stars, star ● pair, cats of stars)
--   the block or a zero arm reaches the node first. The escape is
--   `sdd-cat` — the ⊕-merge CATCH-ALL, reachable exactly when one
--   factor's side is an `sdd-sum`, i.e. a BOUNDED beside a PUMP
--   under a concatenation — which `●-mult` DECLINES by construction
--   ("a CONCATENATION side is not a union", §6.1) while `side-form?`
--   lifts its period through `⊕-lift`. THE WITNESS: the right
--   ` ( ( a ) + ( b ⋯ g )★ ) ● ( h i j ) ` with the SAME star left
--   ` ( p q )★ ` as (64). Its Side is `sdd-cat(sdd-sum(bdd 1,
--   pmp 6), bdd 3)` — described, period 6; its trees have lengths
--   {3,4} ∪ {3,9,15,…}, so the distance the left's pair asks for
--   (balance 2) is UNREALIZABLE as a difference of right trees —
--   which the battery reads as the DECLINE of `●-dist`. THE PICTURE,
--   all measured: descriptor SUCCEEDS; `●-dist` DECLINES; `●-goM-★`
--   DECLINES (the `sdd-cat` clause); the whole block DECLINES; the
--   four star scans, the pair pool and BOTH zero arms DECLINE (the
--   right's own minimum is POSITIVE — `mgapSC` of the right is
--   `just 1`); the mask is 510 = every rule declines EXCEPT the new
--   one, and the node PUBLISHES `just 0` with a zero-minimum record.
--   `●-min-★meet-go` is the FIRST rule to fire — and the probe's
--   DISABLEMENT experiment (not pinned here, measured during
--   development) says the node is otherwise `KnownM? ≡ nothing`: a
--   DON'T-KNOW that the criterion's construction decides. THE
--   BOUNDARY pinned too: the same class with an `sdd-pmp` top side
--   (` ( ( a b c ) + ( d e )★ ) ● ( f g ) `, dense right distances)
--   is answered by `●-dist` first — the union's two length families
--   make the difference spectrum dense. What stays open: the general
--   completeness of the nine-rule list (the CONVERSE of (35)), and
--   the headline totality `●-Row★`.
g65-one : RE
g65-one = ( $ 'a' ` 3336 )

g65-fg : RE
g65-fg = ( ( $ 'f' ` 3337 ) ● ( $ 'g' ` 3338 ) ` 3339 )

g65-efg : RE
g65-efg = ( ( $ 'e' ` 3340 ) ● g65-fg ` 3341 )

g65-defg : RE
g65-defg = ( ( $ 'd' ` 3342 ) ● g65-efg ` 3343 )

g65-cdefg : RE
g65-cdefg = ( ( $ 'c' ` 3344 ) ● g65-defg ` 3345 )

g65-b6 : RE
g65-b6 = ( ( $ 'b' ` 3346 ) ● g65-cdefg ` 3347 )

g65-st6 : RE
g65-st6 = ( g65-b6 * (RE.ε∉fst RE.ε∉$) ` 3348 )

g65-ij : RE
g65-ij = ( ( $ 'i' ` 3349 ) ● ( $ 'j' ` 3350 ) ` 3351 )

g65-hij : RE
g65-hij = ( ( $ 'h' ` 3352 ) ● g65-ij ` 3353 )

g65-U : RE
g65-U = ( g65-one + g65-st6 ` 3354 )

g65-K : RE
g65-K = ( g65-U ● g65-hij ` 3355 )

g65-nK : RE
g65-nK = g64-L★ ● g65-K ` 3356

-- the right: record PRESENT, POSITIVE minimum, no zero arm:
g65-kK : KGap g65-K
g65-kK = g64-kr g65-K refl

g65-mR-is : mgapSC g65-K ≡ just 1
g65-mR-is = refl

g65-zr-no : zm? (KnownM? g65-K) ≡ false
g65-zr-no = refl

-- the Side exists and carries a period (the meet rule answers):
g65-sd-just : is-just (Sem-side (lenSL g65-K)) ≡ true
g65-sd-just = refl

g65-met-just : is-just (●-min-★meet-go {s = g65-K} {3356}
  g64-L★ g65-kK) ≡ true
g65-met-just = refl

-- the exact-distance leg DECLINES: the balance 2 of the left's star
--   pair is not a difference of this right's trees:
g65-dist-no : is-just (●-dist {l = g64-L★} {s = g65-K} {3356}
  (KnownM? g64-L★) g64-rpLb) ≡ false
g65-dist-no = refl

-- the spectrum scan and the whole block DECLINE (`sdd-cat`):
g65-sp-no : is-just (●-goM-★ {s = g65-K} {3356} g64-L★) ≡ false
g65-sp-no = refl

g65-blk-no : is-just (●-goM-d {l = g64-L★} {s = g65-K} {3356}
  (KnownM? g64-L★) g64-rpLb) ≡ false
g65-blk-no = refl

-- the full mask: EVERY rule declines except the new one:
g65-pic-iso : g64-pic g64-L★ g65-K 3356 g65-kK g64-rpLb ≡ 510
g65-pic-iso = refl

-- and the node publishes the criterion's zero, first:
g65-min-is : mgapSC g65-nK ≡ just 0
g65-min-is = refl

g65-zn-yes : g64-zr? g65-nK ≡ true
g65-zn-yes = refl
```

```agda
-- ## (66) CALIBRATION: WHAT THE CRITERION RULE ACTUALLY EXTENDS.
--   The headline `Dec (Iso r)` is RUN at the (65) node and the
--   measurement LOCALIZES the (64) rule precisely. THE HEADLINE
--   headline DECIDES: `dec-Short?` answers YES (a DEFICIT pair
--   exists — the witness is not extracted; the right's two length
--   families {3,4} and {3,9,15,…} make unequal padding unsurprising),
--   `dec-Long?` answers YES, and `dec-Iso?` publishes NO through
--   `short→noniso₁`. BUT — measured during development with the
--   rule's body replaced by `nothing`, at a standalone copy of the
--   same shape — the Iso verdict is UNCHANGED: the pair-form
--   machinery reaches this node WITHOUT the M record (the D side is
--   total, `KnownD-known`). So the honest scope of (65)'s
--   "don't-know decided" is THE MINIMUM RECORD: `KnownM?`,
--   `mgapSC`, `zeroMin?` — the published minimum — which is what
--   the rule alone produces (the (65) mask 510 pins it) and what
--   the disablement probe measured as `nothing`. THE RECORD AND THE
--   PAIR-FORMS AGREE at the node: minimum `0`, a deficit pair
--   (ShortPair), a LongPair — the three coexist without tension
--   (a zero-minimum record does not refute the order-defect
--   witnesses; `noniso₁` reads their ORDER, not the gap). What
--   stays exactly as named: the completeness of the nine-rule list
--   (the CONVERSE of (35)) and the headline `●-Row★`.
g66-dec? : { A : Set } → Maybe ( Dec A ) → Bool
g66-dec? ( just ( yes _ ) ) = true
g66-dec? ( just ( no  _ ) ) = false
g66-dec?   nothing          = false

-- the Short/Long halves of the headline, both POSITIVE at (65)'s
--   node:
g66-sh-yes : g66-dec? (dec-Short? g65-nK) ≡ true
g66-sh-yes = refl

g66-lg-yes : g66-dec? (dec-Long? g65-nK) ≡ true
g66-lg-yes = refl

-- the full verdict: NOT isomorphic, via the short witness:
g66-hd-just : is-just (dec-Iso? g65-nK) ≡ true
g66-hd-just = refl

g66-hd-no : dec-no? (dec-Iso? g65-nK) ≡ true
g66-hd-no = refl

-- and the record the RULE alone publishes (agreement, no tension):
g66-rec-just : is-just (KnownM? g65-nK) ≡ true
g66-rec-just = refl
```

```agda
-- ## (67) THE ROW REDUCED TO ONE NAMED RESIDUAL — AND THAT
--   RESIDUAL'S SHAPE PINNED. `SumDriver Row★-core` +
--   `●-row★-reduce : Row★-core → ●-Row★`: unfolding `KnownM?`'s `●`
--   clause ONE with-level at a time, everything before the scan rules
--   is a THEOREM — at an UNRELATED left the derivation-free `●-go`
--   clause is TOTAL at a published right record (both polarities),
--   and an unknown child record refutes itself against `hl`/`hs`.
--   What remains is ONE case: related left with a record, right with
--   a record, and BOTH the record-level list `●-goM` AND the
--   re-association bridge `●-min-★rn-go` declining. THE PINNING at
--   the (65) node: BOTH residual hypotheses were true there
--   pre-rule — the (65) disablement probe measured `●-goM ≡ nothing`
--   AND the bridge declining (the engine's `nothing` needs both);
--   now BOTH are false — `●-goM` answers through the meet arm, and
--   the bridge answers too because its inner list `●-goM-r0` (run
--   with a weaker left status, `kl ≡ nothing`) CONTAINS the same
--   arm. One rule closes the residual on both routes at its whole
--   class. Proving `Row★-core`,
--   or finding a node where it fails, is now the single remaining
--   question for the headline `dec-Iso?`.
g67-kL : KGap g64-L★
g67-kL = g64-kr g64-L★ refl

-- the bridge route: ANSWERS now — only through the meet arm inside
--   it (mask 510 at the direct list said the arm is the sole
--   answerer there):
g67-rn-yes : is-just (●-min-★rn-go {s = g65-K} {3356} g64-L★
  (just g65-kK)) ≡ true
g67-rn-yes = refl

-- the list hypothesis: FALSE now — the meet arm answers inside
--   `●-goM` (the (65) mask 510 said the answer is that arm alone):
g67-goM-yes : is-just (●-goM {l = g64-L★} {s = g65-K} {3356}
  (just g67-kL) (just g65-kK) g64-rpLb) ≡ true
g67-goM-yes = refl
```

```agda
-- ## (68) THE RESIDUAL RUNS WITHOUT THE LEFT'S RECORD. `SumDriver
--   Row★-core-free` + `●-row★-reduce-free`: the headline open item with
--   ONE hypothesis, the re-association bridge declining. The
--   sharpening is legitimate arm by arm: the bridge never receives the
--   left record, and its base clause and `+` fallback both run
--   `●-goM-r0 … nothing ks rl`, the record-level list at NO record; and
--   in that list the left record reaches only (i) the left zero arm
--   `zeroMin? kl` (`●-row★-0ˡ` shape), (ii) the single-valued-right
--   lift `●-goM-flat` (`●-row★-flat` shape), and (iii) `●-dist` pair
--   pool, where `min-rp kl` only puts one more pair IN FRONT —
--   `●-or-second` shows the witness pair the `RP` proof carries is
--   always tried, so a record can only ADD answers. The pair-set pool
--   scan is record-free outright (`●-min-pair-go-record-free`), as are
--   `●-goM-★` and the five record rules of §6.2 by signature.
--   MEASUREMENT at the (64) family (left ` ( p q )★ ` throughout, a
--   non-`●`-spine left, so the bridge IS the record-free chain): the
--   bridge ANSWERS at all three nodes, `g68-rn ≡ 7` — which matches the
--   (64) arm masks 509/446/318, whose non-declining bits are the
--   star-spectrum lift at `g64-n1`, the pair-set pool scan at
--   `g64-n3` and the (63) meet criterion at `g64-n5`: every one of them
--   a RECORD-FREE arm. The (65) node is the same story (`g67-rn-yes`).
g68-rn? : ( l s : RE ) ( loc : ℕ ) → Bool
g68-rn? l s loc = is-just (●-min-★rn-go {s = s} {loc = loc} l (KnownM? s))

g68-rn : ℕ
g68-rn = r32-bit (g68-rn? g64-L★ g64-R1 3190) * 1
  + r32-bit (g68-rn? g64-L★ g64-R3 3191) * 2
  + r32-bit (g68-rn? g64-L★ g64-R5 3192) * 4

g68-rn-is : g68-rn ≡ 7
g68-rn-is = refl

-- the pool scan, record-free at a node where it IS the answerer (the
--   (64) mask 446 pins that arm at `g64-n3`): the same value with and
--   without the left record.
g68-pool : ●-min-pair-go {s = g64-R3} {3191} g64-L★ nothing g64-ks3b
  ≡ ●-min-pair-go {s = g64-R3} {3191} g64-L★ (just g67-kL) g64-ks3b
g68-pool = refl
```

```agda
-- ## (69) THE RESIDUAL DISCHARGED ON A NODE CLASS: a bare-star left
--   over a BOUNDED right. `SumDriver ●-min-★rn-base★` is the entry:
--   at `(m ★) ` loc₂` the bridge does NOT recurse, its value IS the
--   record-free chain at the STRUCTURAL pair the star always offers.
--   Of that chain two arms are now discharged IN GENERAL (`SumDriver
--   ●-min-★rn★-zero`, `●-min-★rn★-block`: a gap-zero record on the
--   right, or a publishing exact-distance block, makes the bridge
--   publish), and the third arm — §6.2's star-spectrum scan — is total
--   ON ITS CLASS: over a bounded right `●-min-★` publishes for EVERY
--   body, whatever the body and whatever the right's status
--   (`g69-★over`), gate included (`g69-go`). The class boundary is
--   COMPUTED, not assumed: `g69-bnd?` reads `bounds`, and it says the
--   (64) right `g64-R1` is bounded while the two starred rights of the
--   same family are NOT (`g69-bnd3 ≡ false`, `g69-bnd5 ≡ false`) —
--   there other rules answer (the pair-set pool at `g64-n3`; the (63)
--   meet and the exact-distance block at `g64-n5`, whose mask 318
--   clears both bits) and the residual is untouched. AT THE BOUNDED
--   NODE the single hypothesis `Row★-core-free` asks for — the bridge
--   declining — is FALSE (`g69-free1`): the first node class where the
--   residual is DISCHARGED. WHAT DID NOT MOVE: the family statement one
--   level up, `is-just (●-min-★rn-go …) ≡ true` for every body over
--   this right. The chain re-evaluates its arms' decision terms from
--   their own definitions, so a split in the caller does not feed into
--   them (measured: the goal stays `with-17750 nothing … ks`), and
--   §6.2's internal `with (bounds s)` cannot be pinned from outside at
--   all.

-- the class boundary, computed by the engine's own `bounds`:
g69-bnd? : ( r : RE ) → Bool
g69-bnd? r with bounds r
...   | inj₁ _ = false
...   | inj₂ _ = true

g69-bnd1 : g69-bnd? g64-R1 ≡ true
g69-bnd1 = refl

g69-bnd3 : g69-bnd? g64-R3 ≡ false
g69-bnd3 = refl

g69-bnd5 : g69-bnd? g64-R5 ≡ false
g69-bnd5 = refl

-- THE RULE IS TOTAL ON ITS CLASS: §6.2's pool search over this bounded
--   right publishes for EVERY body `m`, at every right status.
g69-★over : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( ¬rp : ¬ RP m )
  ( ks : KGap g64-R1 )
  → is-just (●-min-★ m nε loc₂ loc ¬rp g64-R1 ks) ≡ true
g69-★over m nε loc₂ loc ¬rp ks = refl

--   the rule READY FOR THE DISPATCH, at any body the engine's `rp?`
--   calls pair-free:
g69-go : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( ¬rp : ¬ RP m )
  → rp? m ≡ no ¬rp
  → ( ks : KGap g64-R1 )
  → is-just (●-min-★-go {s = g64-R1} {loc} ( m * nε ` loc₂ ) ks) ≡ true
g69-go m nε loc₂ loc ¬rp rp-eq ks with rp? m
...   | no ¬rp′ = refl
...   | yes rp′ with rp-eq
...     | ()

-- AT THE NODE: the bridge publishes at the shape `Row★-core-free`
--   asks about (`just ks`, not the engine's own `KnownM?`), and its
--   don't-know is refuted.
g69-rn1 : is-just (●-min-★rn-go {s = g64-R1} {3190} g64-L★
  (just g64-ks1)) ≡ true
g69-rn1 = refl

g69-free1 : ( e : ●-min-★rn-go {s = g64-R1} {3190} g64-L★ (just g64-ks1)
             ≡ nothing ) → ⊥
g69-free1 e =
  ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g69-rn1))

--   the bridge ANSWERS at the two UNBOUNDED nodes of the (64) family
--   too — by other arms (masks 446, 318: the pair-set pool at `n3`, the
--   meet and the block at `n5`). So the don't-know is not a feature of
--   these nodes; what stays open is `Row★-core-free` in general.
g69-rn3 : is-just (●-min-★rn-go {s = g64-R3} {3191} g64-L★
  (just g64-ks3b)) ≡ true
g69-rn3 = refl

g69-rn5 : is-just (●-min-★rn-go {s = g64-R5} {3192} g64-L★
  (just g64-ks5b)) ≡ true
g69-rn5 = refl

--   at `g64-n5` the exact-distance block is one of the answering arms
--   (mask 318 clears its bit) and it is the FIRST one the list reaches,
--   so the GENERAL `SumDriver ●-min-★rn★-block` covers that node: its
--   hypothesis holds there, at the pair the bridge itself carries.
g69-block5 : is-just (●-goM-d {l = g64-L★} {g64-R5} {3192} nothing
  ( ListU (anyTree g64-Lb List.∷ List.[]) , ListU List.[]
  , GreedyOrder.sub GreedyOrder.star-cons-nil )) ≡ true
g69-block5 = refl
```

```agda
-- ## (70) THE TWO GENERAL LEMMAS COVER THE OTHER TWO NODES: the
--   residual of `Row★-core-free` is DISCHARGED at every node of the
--   (64) family, and at the two UNBOUNDED ones the discharge is a
--   THEOREM, not an engine computation. (69) proved `●-min-★rn★-zero`
--   and `●-min-★rn★-block` for every body and every right, with the
--   arm's OWN decision as the hypothesis; here those hypotheses are
--   VERIFIED at the two nodes whose rights are unbounded - `g64-R3`
--   (a star, `g69-bnd3 ≡ false`) and `g64-R5` - and the conclusions
--   follow from the lemmas. This is what the (64) masks said
--   (bit 6 clear at `n3`, bit 7 clear at `n5`), now as a derivation:
--   `Row★-core-free`'s single hypothesis - the bridge declining - is
--   FALSE at all three nodes of the family.

-- the star's STRUCTURAL pair at the (64) left, named once:
g70-p★ : RP g64-L★
g70-p★ = ( ListU (anyTree g64-Lb List.∷ List.[]) , ListU List.[]
         , GreedyOrder.sub GreedyOrder.star-cons-nil )

-- AT `g64-n3`, over the UNBOUNDED pump right: the exact-distance
--   block publishes at that pair, for this body - the hypothesis of
--   the general `SumDriver ●-min-★rn★-block`:
g70-bl3-just : is-just (●-goM-d {l = g64-L★} {g64-R3} {3191} nothing g70-p★)
                 ≡ true
g70-bl3-just = refl

g70-k3 : KGap ( g64-L★ ● g64-R3 ` 3191 )
g70-k3 = g64-just-↓ (●-goM-d {l = g64-L★} {g64-R3} {3191} nothing g70-p★)
                     g70-bl3-just

g70-bl3 : ●-goM-d {l = g64-L★} {g64-R3} {3191} nothing g70-p★
          ≡ just g70-k3
g70-bl3 = refl

--   THEREFORE the bridge publishes at `g64-n3` - the general lemma,
--   not a computation (contrast `g69-rn3`, the same proposition by
--   `refl`):
g70-rn3 : is-just (●-min-★rn-go {s = g64-R3} {3191} g64-L★
                   (just g64-ks3b)) ≡ true
g70-rn3 = ●-min-★rn★-block g64-Lb (RE.ε∉fst RE.ε∉$) 3189 3191 g64-ks3b
                                 g70-k3 g70-bl3

g70-free3 : ( e : ●-min-★rn-go {s = g64-R3} {3191} g64-L★ (just g64-ks3b)
             ≡ nothing ) → ⊥
g70-free3 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g70-rn3))

-- AT `g64-n5`: the right `g64-R5` carries its OWN gap-zero minimum
--   (`g64-rzR5-yes ≡ true`) - the datum of the general lemma, read
--   off the engine's record:
g70-z5 : Σ[ q ∈ ( NRP g64-R5 ) ] ( keyN { g64-R5 } q ≡ zero )
g70-z5 = g64-just-↓ (zeroMin? g64-ks5b) refl

g70-zm5 : zeroMin? g64-ks5b ≡ just g70-z5
g70-zm5 = refl

--   THEREFORE the bridge publishes at `g64-n5`, again by the lemma:
g70-rn5 : is-just (●-min-★rn-go {s = g64-R5} {3192} g64-L★
                   (just g64-ks5b)) ≡ true
g70-rn5 = ●-min-★rn★-zero g64-Lb (RE.ε∉fst RE.ε∉$) 3189 3192 g64-ks5b
                                (proj₁ g70-z5) (proj₂ g70-z5) g70-zm5

g70-free5 : ( e : ●-min-★rn-go {s = g64-R5} {3192} g64-L★ (just g64-ks5b)
             ≡ nothing ) → ⊥
g70-free5 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g70-rn5))

-- WHAT DOES NOT EXTEND TO THE UNBOUNDED RIGHTS, measured: the third
--   arm's CLASS totality. (69)'s `g69-★over` was `refl` over a
--   bounded right because §6.2's pool is FINITE there and independent
--   of the body; over the pump right §6.1's scan decides through
--   `●-pad-sem`, whose question is the PAIR DIFFERENCE of the body -
--   `lenU` of a schematic tree, a neutral - so no `refl` for a
--   schematic body (measured: the goal stays `with-3124 … | sdd-pmp`,
--   the arm's own with-application). Likewise the chain-level form of
--   the hypothesis - `●-goM-r0 … ≡ just k`, ONE predicate for all
--   arms - does not rewrite: after the first split the goal carries
--   the arm as `(●-goM-d … | ●-or (with-3124 …))`, a
--   with-APPLICATION, and a with-application is not a source term at
--   all (Agda: `NotImplemented: type checking of with application`).
--   The ARM-LEVEL hypothesis, which (69) and this section use, is the
--   finest form the machine can state - and at these nodes it is
--   enough.
```

```agda
-- ## (71) THE DISCHARGE COMPOSES ALONG A SPINE: everything up to (70)
--   discharges ONE node at a time. The bridge, however, IS a
--   recursion: its `●` clause peels the last spine factor, runs
--   itself at the smaller left, over an ACCUMULATED right. That
--   clause is now a law — `SumDriver ●-min-★rn-spine`: two
--   publishing LEGS make the spined left publish. With it the
--   discharge stops being per-node: here it covers a NEW node class,
--   the PADDED-STAR lefts — a bare star with one, then two, spine
--   factors — and their inner legs run at the right the bridge's own
--   recursion BUILT, not at a hand-written right. The class boundary
--   travels with the recursion: the built right is bounded
--   (`g71-bnd-A ≡ true`), and §6.2's scan is total over it for every
--   body (`g71-★over`), exactly as over `g64-R1` in (69).

-- the padding factor, fresh letters:
g71-P : RE
g71-P = ( $ 'r' ` 3401 ) ● ( $ 's' ` 3402 ) ` 3403

-- the one-spine left `(g64-L★ ● g71-P)`, its node, and the right the
--   recursion builds under the spine factor:
g71-L1 : RE
g71-L1 = ( g64-L★ ● g71-P ` 3404 )

g71-A : RE
g71-A = ( g71-P ● g64-R1 ` 3405 )

g71-bnd-A : g69-bnd? g71-A ≡ true
g71-bnd-A = refl

-- LEG 1, the padding over `g64-R1`: star-free, publishes:
g71-ksr : KGap g71-A
g71-ksr = g64-just-↓ (●-min-★rn-go {s = g64-R1} {3405} g71-P
                                   (just g64-ks1)) refl

g71-in1 : ●-min-★rn-go {s = g64-R1} {3405} g71-P (just g64-ks1)
          ≡ just g71-ksr
g71-in1 = refl

-- LEG 2, the bare star over the BUILT right `g71-A`:
g71-k1 : KGap ( g64-L★ ● g71-A ` 3404 )
g71-k1 = g64-just-↓ (●-min-★rn-go {s = g71-A} {3404} g64-L★
                                 (just g71-ksr)) refl

g71-in2 : ●-min-★rn-go {s = g71-A} {3404} g64-L★ (just g71-ksr)
          ≡ just g71-k1
g71-in2 = refl

-- COMPOSED by the law: the bridge publishes at the PADDED-STAR left:
g71-rn1 : is-just (●-min-★rn-go {s = g64-R1} {3405} g71-L1
                     (just g64-ks1)) ≡ true
g71-rn1 = ●-min-★rn-spine g64-L★ g71-P 3404 (just g64-ks1) g71-ksr g71-in1
                        g71-k1 g71-in2

g71-free1 : ( e : ●-min-★rn-go {s = g64-R1} {3405} g71-L1
              (just g64-ks1) ≡ nothing ) → ⊥
g71-free1 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g71-rn1))

-- WHAT ANSWERS LEG 2, measured, not assumed: all THREE general-arm
--   hypotheses of (69)/(70) FAIL at the built right — §6.2's pool
--   scan over a PAIR-FREE body (`g71-★over` is the scan's class
--   theorem and it HOLDS at `g71-A`, but this body `g64-Lb` is a
--   pair, and `rp?` answers at the BODY while the (70) probe
--   `g71-rp-L★` asked at the star: `yes`, the pair route); the
--   block arm declines (`g71-blk-A` measured `false ≡ true` —
--   padding moves the exact distance, the structural pair no longer
--   matches); the built right has no gap-zero minimum (`g71-zm-A`
--   measured `false ≡ true`). The (64) picture function says which
--   arm answers: mask 509, the SAME picture as `g64-n1` — the meet
--   and the star-scan arm. The don't-know is still empty; it is
--   answered by the scan's PAIR branch at this node:
g71-pic : ℕ
g71-pic = g64-pic g64-L★ g71-A 3404 g71-ksr g70-p★

g71-mask : g71-pic ≡ 509
g71-mask = refl

g71-blkA-no : is-just (●-goM-d {l = g64-L★} {g71-A} {3404} nothing g70-p★)
                ≡ false
g71-blkA-no = refl

g71-zmA-no : is-just (zeroMin? g71-ksr) ≡ false
g71-zmA-no = refl

--   the scan arm's CLASS theorem, at the built right: total for every
--   body, whatever its pair status (this is (69)'s statement moved to
--   the right the recursion built — `bounds` computes there, which is
--   why it is `refl`):
g71-★over : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( ¬rp : ¬ RP m )
  → is-just (●-min-★ m nε loc₂ loc ¬rp g71-A g71-ksr) ≡ true
g71-★over m nε loc₂ loc ¬rp = refl

-- THE LAW ITERATES: a two-factor padding spine, discharged by
--   applying it twice — the discharge of a WHOLE GRAMMAR of lefts,
--   not a node:
g71-P2 : RE
g71-P2 = ( $ 't' ` 3406 ) ● ( $ 'u' ` 3407 ) ` 3408

g71-L2 : RE
g71-L2 = ( g71-L1 ● g71-P2 ` 3409 )

g71-A2 : RE
g71-A2 = ( g71-P2 ● g64-R1 ` 3405 )

g71-q1 : KGap g71-A2
g71-q1 = g64-just-↓ (●-min-★rn-go {s = g64-R1} {3405} g71-P2
                               (just g64-ks1)) refl

g71-e1 : ●-min-★rn-go {s = g64-R1} {3405} g71-P2 (just g64-ks1)
         ≡ just g71-q1
g71-e1 = refl

g71-A3 : RE
g71-A3 = ( g71-P ● g71-A2 ` 3409 )

g71-q2 : KGap g71-A3
g71-q2 = g64-just-↓ (●-min-★rn-go {s = g71-A2} {3409} g71-P
                               (just g71-q1)) refl

g71-e2 : ●-min-★rn-go {s = g71-A2} {3409} g71-P (just g71-q1)
         ≡ just g71-q2
g71-e2 = refl

g71-q3 : KGap ( g64-L★ ● g71-A3 ` 3409 )
g71-q3 = g64-just-↓ (●-min-★rn-go {s = g71-A3} {3409} g64-L★
                                 (just g71-q2)) refl

g71-e3 : ●-min-★rn-go {s = g71-A3} {3409} g64-L★ (just g71-q2)
         ≡ just g71-q3
g71-e3 = refl

g71-rn-l1 : is-just (●-min-★rn-go {s = g71-A2} {3409} g71-L1
                                  (just g71-q1)) ≡ true
g71-rn-l1 = ●-min-★rn-spine g64-L★ g71-P 3409 (just g71-q1) g71-q2 g71-e2
                                 g71-q3 g71-e3

g71-q4 : KGap ( g71-L1 ● g71-A2 ` 3409 )
g71-q4 = g64-just-↓ (●-min-★rn-go {s = g71-A2} {3409} g71-L1
                                  (just g71-q1)) g71-rn-l1

g71-e4 : ●-min-★rn-go {s = g71-A2} {3409} g71-L1 (just g71-q1)
         ≡ just g71-q4
g71-e4 = refl

g71-rn2 : is-just (●-min-★rn-go {s = g64-R1} {3405} g71-L2
                     (just g64-ks1)) ≡ true
g71-rn2 = ●-min-★rn-spine g71-L1 g71-P2 3409 (just g64-ks1) g71-q1 g71-e1
                        g71-q4 g71-e4

g71-free2 : ( e : ●-min-★rn-go {s = g64-R1} {3405} g71-L2
              (just g64-ks1) ≡ nothing ) → ⊥
g71-free2 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g71-rn2))

-- CONTROL, honest: the one-spine node is ALSO provable by `refl` of
--   the engine — the law adds the DERIVATION and the class (any
--   padding, any depth, legs read off the recursion), not a fact at
--   this node:
g71-rn1-direct : is-just (●-min-★rn-go {s = g64-R1} {3405} g71-L1
                            (just g64-ks1)) ≡ true
g71-rn1-direct = refl

-- WHAT THE LAW DOES NOT COVER, measured: the bridge's `+` clause.
--   Mirroring its case tree (split `rp?` at its own level, then the
--   two branch bridges, then the window fold `+-goM`) is NOT enough:
--   the fold's `nothing` branch continues into the whole chain
--   `●-goM-r0 {(a + b) …}` whose arms are further with-levels, and
--   Agda answers `Missing with-clauses` however many branches are
--   mirrored. And the DESCENT form of the spine law — a decline at a
--   `●` left is WITNESSED at a smaller left — does not typecheck
--   directly: after the legs are split, the hypothesis about the
--   whole node is refined to the chain's with-APPLICATION
--   `with-18162 … | ●-min-★rn-go x …`, which is not a function value
--   one can apply (`just≢nothing h` gives `UnequalTerms`, `h | ()`
--   gives `NotAnExpression`); the contrapositive of the law as
--   stated carries the same content from the other side. Sum nodes
--   and the general statement stay open terrain.
```

```agda
-- ## (72) THE ONE-HYPOTHESIS FORM AT A NEW LEFT CLASS: (71) ended
--   with "the `+` clause has no two-leg law", and that is TRUE of
--   the ARMS - but the wall was never about arms. The bridge is
--   Maybe-valued, so a publication at ANY left is carried by ONE
--   equation, the top-level one (`SumDriver ●-min-★rn-witness`):
--   `●-min-★rn-go l ks ≡ just r` for a produced record `r`. This is
--   `Row★-core-free`'s hypothesis `h` read the OTHER way, with no
--   bare-star restriction and no arm structure to name. The whole
--   content of a discharge moved into PRODUCING `r` - which at this
--   new class, SUM-node lefts `(a + b) ● s`, the engine does by
--   computation. The nine-rule picture says what answers where, and
--   at no node is the answer "nothing".

-- the family: sum left over three rights (bounded; starred; bounded
--   with branch lengths 2,3 - no zero pair):
g72-a : RE
g72-a = ( $ 'a' ` 3501 ) ● ( $ 'b' ` 3502 ) ` 3503

g72-b : RE
g72-b = ( $ 'c' ` 3504 ) ● ( $ 'd' ` 3505 ) ` 3506

g72-L+ : RE
g72-L+ = ( g72-a + g72-b ` 3507 )

g72-S : RE
g72-S = ( ( $ 'e' ` 3508 ) ● ( $ 'f' ` 3509 ) ` 3510 )
  + ( ( $ 'g' ` 3511 ) ● ( $ 'h' ` 3512 ) ` 3513 ) ` 3514

g72-S2 : RE
g72-S2 = ( ( $ 'e' ` 3508 ) ● ( $ 'f' ` 3509 ) ` 3510 )
  * (RE.ε∉fst RE.ε∉$) ` 3514

g72-h3 : RE
g72-h3 = ( ( ( $ 'h' ` 3512 ) ● ( $ 'i' ` 3516 ) ` 3517 )
         ● ( $ 'j' ` 3518 ) ` 3519 )

g72-S3 : RE
g72-S3 = ( ( $ 'e' ` 3508 ) ● ( $ 'f' ` 3509 ) ` 3510 )
  + ( ( $ 'g' ` 3511 ) ● g72-h3 ` 3513 ) ` 3514

g72-ks : KGap g72-S
g72-ks = g64-kr g72-S refl

g72-L+-yes : is-yes? (rp? g72-L+) ≡ true
g72-L+-yes = refl

g72-rp1 : RP g72-L+
g72-rp1 = g64-rp✓ g72-L+ g72-L+-yes

-- NODE 1 (bounded right): the witness EXISTS (the engine computes
--   it), the top-level equation is `refl`, and the discharge is the
--   ONE-HYPOTHESES lemma, at a sum left, exactly as at a bare star:
g72-w1 : KGap ( g72-L+ ● g72-S ` 3515 )
g72-w1 = g64-just-↓ (●-min-★rn-go {s = g72-S} {3515} g72-L+
                                  (just g72-ks)) refl

g72-eq1 : ●-min-★rn-go {s = g72-S} {3515} g72-L+ (just g72-ks)
          ≡ just g72-w1
g72-eq1 = refl

g72-rn1 : is-just (●-min-★rn-go {s = g72-S} {3515} g72-L+
                     (just g72-ks)) ≡ true
g72-rn1 = ●-min-★rn-witness g72-L+ (just g72-ks) g72-w1 g72-eq1

g72-free1 : ( e : ●-min-★rn-go {s = g72-S} {3515} g72-L+ (just g72-ks)
             ≡ nothing ) → ⊥
g72-free1 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g72-rn1))

-- the nine-rule picture at the three nodes (set = decline): n1 is
--   answered by the EXACT-DISTANCE BLOCK (bit 6 clear, mask 63: the
--   zero arms and all star arms decline at a sum left — they need
--   the star shape — and the right has no gap-zero pair to offer):
g72-pic : ( l s : RE ) ( loc : ℕ ) → ( ks : KGap s ) → ( rp : RP l ) → ℕ
g72-pic l s loc ks rp = g64-pic l s loc ks rp

g72-mask1 : g72-pic g72-L+ g72-S 3515 g72-ks g72-rp1 ≡ 63
g72-mask1 = refl

-- NODE 2 (starred, UNBOUNDED right): publishes; class decider says
--   unbounded; the picture shifts (seq and tail arms answer):
g72-ks2 : KGap g72-S2
g72-ks2 = g64-kr g72-S2 refl

g72-rn2 : is-just (●-min-★rn-go {s = g72-S2} {3515} g72-L+
                     (just g72-ks2)) ≡ true
g72-rn2 = refl

g72-free2 : ( e : ●-min-★rn-go {s = g72-S2} {3515} g72-L+
              (just g72-ks2) ≡ nothing ) → ⊥
g72-free2 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g72-rn2))

g72-bnd-S2 : g69-bnd? g72-S2 ≡ false
g72-bnd-S2 = refl

g72-mask2 : g72-pic g72-L+ g72-S2 3515 g72-ks2 g72-rp1 ≡ 159
g72-mask2 = refl

-- NODE 3 (bounded right, branch lengths 2 and 3): the right has NO
--   gap-zero minimum (`g72-zm3`) and six arms decline (mask 191) -
--   the star-spectrum, seq and tail arms answer:
g72-ks3 : KGap g72-S3
g72-ks3 = g64-kr g72-S3 refl

g72-rn3 : is-just (●-min-★rn-go {s = g72-S3} {3515} g72-L+
                     (just g72-ks3)) ≡ true
g72-rn3 = refl

g72-free3 : ( e : ●-min-★rn-go {s = g72-S3} {3515} g72-L+
              (just g72-ks3) ≡ nothing ) → ⊥
g72-free3 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g72-rn3))

g72-bnd-S3 : g69-bnd? g72-S3 ≡ true
g72-bnd-S3 = refl

g72-zm3 : is-just (zeroMin? g72-ks3) ≡ false
g72-zm3 = refl

g72-mask3 : g72-pic g72-L+ g72-S3 3515 g72-ks3 g72-rp1 ≡ 191
g72-mask3 = refl

-- WHAT (72) DOES NOT CLAIM, measured: this is NOT the `+` clause
--   working as a law - the discharge here has no leg structure, it
--   is the witness equation at the node. The with-AGGREGATION form
--   was probed (probe P72): `with call | h` DOES destructure a
--   refined equality hypothesis - the absurd branch `| ()`
--   typechecks, and it also cleans the extraction idiom (`with rp? r
--   | p` makes the `no` clause absurd without a filler) - but at the
--   REAL chain the refined `h` has a with-APPLICATION in its type
--   and with-matching it answers `just is not a constructor of the
--   datatype _≡_`: the machine cannot see through the application to
--   the equation, and the DESCENT form of (71)'s spine law stays
--   unreachable (both readings measured). `●-row★-reduce` is not a
--   Maybe-valued engine either - it IS the reduction from the two
--   declines to absurdity - so the witness form applies to the
--   BRIDGE, not to the row list.
```

```agda
-- ## (73) THE `+` CLAUSE, AS A LAW - AND THE FIRST DESCEND-TREE
--   DISCHARGE. (71) recorded the `+` clause as lawless: mirroring
--   its tree answered `Missing with-clauses` "however many branches
--   one mirrors". Measured now, that was a FORMATTING artifact: the
--   wrapped scrutinee line began with `...`, which Agda reads as the
--   CLAUSE marker, so the scrutinee parsed as a clause and the real
--   clauses were orphaned. With the scrutinee on one line the clause
--   mirrors in three branches and the fold call splits at its own
--   level - calls to with-DEFINED functions split routinely; the
--   (69)/(71) restriction was about with-applications as TERMS only.
--   The law is `SumDriver ●-min-★rn-sum`. With it in hand the (72)
--   family's sum nodes are discharged a SECOND way, top-down:
--   letter-leaf theorems (the general `●-go-publish`), the (71)
--   SPINE law for the legs, the `+` law at the node. No evaluation
--   of the node goes into `g73-rn1` below - it is the same propos-
--   ition `g72-rn1` proves by computation, now derived FROM its
--   children. This is the DESCENT DIRECTION (71)/(72) lacked; the
--   decline direction stays where (72) left it.

-- the never-asked side of the clause, at the family and in general:
--   a `+` node is always related (`rn?-+-yes`, proved by refl for
--   SCHEMATIC sides - the pair is `choice-lr` on the two min-trees).
g73-rp+-gen : ( a b : RE ) ( loc₂ : ℕ )
  → is-yes? (rp? ( a + b ` loc₂ )) ≡ true
g73-rp+-gen = rn?-+-yes

-- MEASURED NEGATIVES, recorded not coded. (i) The bridge is not
--   IDENTIFIABLE with the derivation-free rule `●-go` at a SCHEMATIC
--   pair-free left: `●-min-★rn-go l (just ks) ≡ ●-go ¬rp (just ks)`
--   is stuck at a variable l (the bridge dispatches on the left's
--   shape). (ii) Even at a CONCRETE spine the identification fails:
--   both sides publish, but by DIFFERENT derivation paths, and the
--   records they build differ (an UnequalTerms in the gap arith-
--   metics). Only the DECISION agrees - which is all the laws ask.
--   (iii) The nine-rule picture cannot be read at a BRANCH node
--   like g72-a: `rp? g72-a ≡ no` (the spine is pair-free) and the
--   picture's block arm asks for that witness. The branch legs are
--   instead run as theorems below. The picture IS readable at the
--   sum NODES (72) measured - now explained: `rp?` is always yes
--   there.

-- the LEG of the descent, in full: g72-a is a two-factor spine, so
--   its letters are the leaves. Leaf 1: the letter over the right -
--   pair-free (`rp?` answers no, extracted with `g64-¬dec`), so the
--   GENERAL lemma publishes it over ANY known right status:
g73-α : RE
g73-α = $ 'a' ` 3501

g73-β : RE
g73-β = $ 'b' ` 3502

g73-lf1 : is-just (●-min-★rn-go {s = g72-S} {3515} g73-β
                     (just g72-ks)) ≡ true
g73-lf1 = ●-go-publish {l = g73-β} {s = g72-S} {loc = 3515}
                        (g64-¬dec (rp? g73-β) refl) g72-ks

-- the record leaf 1 produces, and its equation - the spine law's
--   first leg hypothesis:
g73-ksr1 : KGap ( g73-β ● g72-S ` 3515 )
g73-ksr1 = g64-just-↓ (●-min-★rn-go {s = g72-S} {3515} g73-β
                              (just g72-ks)) g73-lf1

g73-e1 : ●-min-★rn-go {s = g72-S} {3515} g73-β (just g72-ks)
         ≡ just g73-ksr1
g73-e1 = refl

-- Leaf 2: the next letter over the ACCUMULATED right the recursion
--   itself builds - again the general lemma, never the engine at the
--   node:
g73-acc : RE
g73-acc = ( g73-β ● g72-S ` 3515 )

g73-lf2 : is-just (●-min-★rn-go {s = g73-acc} {3503} g73-α
                     (just g73-ksr1)) ≡ true
g73-lf2 = ●-go-publish {l = g73-α} {s = g73-acc} {loc = 3503}
                       (g64-¬dec (rp? g73-α) refl) g73-ksr1

g73-kA : KGap ( g73-α ● g73-acc ` 3503 )
g73-kA = g64-just-↓ (●-min-★rn-go {s = g73-acc} {3503} g73-α
                            (just g73-ksr1)) g73-lf2

g73-e2 : ●-min-★rn-go {s = g73-acc} {3503} g73-α (just g73-ksr1)
         ≡ just g73-kA
g73-e2 = refl

-- the (71) SPINE LAW composes the tree into the leg of the WHOLE
--   branch - leg a published from its letters:
g73-lega : is-just (●-min-★rn-go {s = g72-S} {3515} g72-a
                      (just g72-ks)) ≡ true
g73-lega = ●-min-★rn-spine {s = g72-S} {3515} g73-α g73-β 3503
                             (just g72-ks) g73-ksr1 g73-e1
                             g73-kA g73-e2

-- leg b, by the GENERAL lemma directly at the pair-free spine (the
--   decision-side identification the negatives above allow: both
--   sides only ever ask `is-just`):
g73-legb : is-just (●-min-★rn-go {s = g72-S} {3516} g72-b
                      (just g72-ks)) ≡ true
g73-legb = ●-go-publish {l = g72-b} {s = g72-S} {loc = 3516}
                        (g64-¬dec (rp? g72-b) refl) g72-ks

-- the fold's inputs, named; its verdict, measured (the legs' records
--   carry gap-zero minima - the fold publishes through its ZERO
--   arms; a general law for the fold stays open):
g73-qa : Maybe ( KGap ( g72-a ● g72-S ` 3515 ) )
g73-qa = ●-min-★rn-go {s = g72-S} {3515} g72-a (just g72-ks)

g73-qb : Maybe ( KGap ( g72-b ● g72-S ` 3516 ) )
g73-qb = ●-min-★rn-go {s = g72-S} {3516} g72-b (just g72-ks)

g73-h1 : ●-min-★rn-go {s = g72-S} {3515} g72-a (just g72-ks)
         ≡ g73-qa
g73-h1 = refl

g73-h2 : ●-min-★rn-go {s = g72-S} {3516} g72-b (just g72-ks)
         ≡ g73-qb
g73-h2 = refl

g73-qa-just : is-just g73-qa ≡ true
g73-qa-just = g73-lega

g73-qb-just : is-just g73-qb ≡ true
g73-qb-just = g73-legb

g73-zqa : is-just (zeroMin? (g64-just-↓ g73-qa g73-qa-just))
          ≡ true
g73-zqa = refl

g73-zqb : is-just (zeroMin? (g64-just-↓ g73-qb g73-qb-just))
          ≡ true
g73-zqb = refl

g73-hfold : is-just (+-goM {l = ( g72-a ● g72-S ` 3515 )}
                             {s = ( g72-b ● g72-S ` 3516 )} {3517}
                             g73-qa g73-qb) ≡ true
g73-hfold = refl

-- THE NODE, as a theorem of the DESCENT TREE: `●-min-★rn-sum` over
--   the two published legs - compare `g72-rn1`, the same propo-
--   sition by the witness equation at the node:
g73-rn1 : is-just (●-min-★rn-go {s = g72-S} {3515} g72-L+
                     (just g72-ks)) ≡ true
g73-rn1 = ●-min-★rn-sum g72-a g72-b 3507 (just g72-ks)
                          g72-rp1 refl g73-qa g73-h1 g73-qb g73-h2
                          g73-hfold

g73-free1 : ( e : ●-min-★rn-go {s = g72-S} {3515} g72-L+
              (just g72-ks) ≡ nothing ) → ⊥
g73-free1 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true)
                                  e g73-rn1))

-- the SECOND node of the family (zero-free right): the law consumes
--   legs from ANY source - here the equations, as (72) measured;
--   the right has no gap-zero minimum there (g72-zm3) yet the fold
--   still publishes:
g73-qa3 : Maybe ( KGap ( g72-a ● g72-S3 ` 3515 ) )
g73-qa3 = ●-min-★rn-go {s = g72-S3} {3515} g72-a (just g72-ks3)

g73-qb3 : Maybe ( KGap ( g72-b ● g72-S3 ` 3516 ) )
g73-qb3 = ●-min-★rn-go {s = g72-S3} {3516} g72-b (just g72-ks3)

g73-h13 : ●-min-★rn-go {s = g72-S3} {3515} g72-a (just g72-ks3)
          ≡ g73-qa3
g73-h13 = refl

g73-h23 : ●-min-★rn-go {s = g72-S3} {3516} g72-b (just g72-ks3)
          ≡ g73-qb3
g73-h23 = refl

g73-hfold3 : is-just (+-goM {l = ( g72-a ● g72-S3 ` 3515 )}
                              {s = ( g72-b ● g72-S3 ` 3516 )} {3517}
                              g73-qa3 g73-qb3) ≡ true
g73-hfold3 = refl

g73-rn3 : is-just (●-min-★rn-go {s = g72-S3} {3515} g72-L+
                     (just g72-ks3)) ≡ true
g73-rn3 = ●-min-★rn-sum g72-a g72-b 3507 (just g72-ks3)
                          g72-rp1 refl g73-qa3 g73-h13 g73-qb3
                          g73-h23 g73-hfold3

g73-free3 : ( e : ●-min-★rn-go {s = g72-S3} {3515} g72-L+
              (just g72-ks3) ≡ nothing ) → ⊥
g73-free3 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true)
                                  e g73-rn3))
```

```agda
-- ## (74) THE FOLD'S VERDICT AS THEOREM: the (73) descent tree,
--   finished. Its last computation was `g73-hfold` - the fold's
--   `is-just` fed to `●-min-★rn-sum` as a computed refl. The
--   `SumDriver` laws `+-goM-zˡ`/`+-goM-zʳ`/`+-goM-ε` derive that
--   verdict from READABLE data: a gap-zero minimum in a leg record
--   (the `zeroMin?` datum of (69)'s arm lemmas, at the `+` side),
--   or ε on both sides. Corrected mechanism (the (73) probes failed
--   on THIS, not on the fold's depth): a with-application never
--   unsticks behind a split it did not make, so a law about the
--   fold must mirror its LEADING `at-dec` tests - the (69)
--   one-scrutinee shortcut only applies to engines that lead with
--   the tested call, as the bridge's chain does.

-- the leg records of (73), and the gap-zero minimum of the LEFT
--   one - datum readable by test, not by evaluating the fold:
g74-kqa : KGap ( g72-a ● g72-S ` 3515 )
g74-kqa = g64-just-↓ g73-qa g73-qa-just

g74-krb : KGap ( g72-b ● g72-S ` 3516 )
g74-krb = g64-just-↓ g73-qb g73-qb-just

g74-zw : Σ[ q ∈ NRP ( g72-a ● g72-S ` 3515 ) ]
           ( keyN { g72-a ● g72-S ` 3515 } q ≡ zero )
g74-zw = g64-just-↓ (zeroMin? g74-kqa) g73-zqa

-- THE FOLD, as a theorem of its zero arm (contrast g73-hfold: the
--   same proposition by computation):
g74-hfold : is-just (+-goM {l = ( g72-a ● g72-S ` 3515 )}
                            {s = ( g72-b ● g72-S ` 3516 )} {3517}
                            g73-qa g73-qb) ≡ true
g74-hfold = +-goM-zˡ {l = ( g72-a ● g72-S ` 3515 )}
                       {s = ( g72-b ● g72-S ` 3516 )} {3517}
                       g74-kqa g74-krb
                       (proj₁ g74-zw) (proj₂ g74-zw) refl

-- THE NODE, fully by law: leaf theorems -> spine law (legs) -> `+`
--   law (node) -> fold law (the one hypothesis). NO evaluation of
--   the node AND no evaluation of the fold: the only computations
--   left are the leaves' `rp?` answers and the records' own
--   `zeroMin?` - readable data, as in (69). The same proposition
--   now has three routes: engine refl (g72-rn1), tree + computed
--   fold (g73-rn1), tree + fold THEOREM (below):
g74-rn1 : is-just (●-min-★rn-go {s = g72-S} {3515} g72-L+
                     (just g72-ks)) ≡ true
g74-rn1 = ●-min-★rn-sum g72-a g72-b 3507 (just g72-ks)
            g72-rp1 refl g73-qa g73-h1 g73-qb g73-h2 g74-hfold

g74-free1 : ( e : ●-min-★rn-go {s = g72-S} {3515} g72-L+
              (just g72-ks) ≡ nothing ) → ⊥
g74-free1 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true)
                                  e g74-rn1))

-- the ε law, run: NON-vacuous - the records are the computed ε
--   minima and the side tests answer yes by computation:
g74-kε : KGap ε
g74-kε = g64-kr ε refl

g74-εi : is-just (+-goM {l = ε} {ε} {3601} (just g74-kε)
                                         (just g74-kε)) ≡ true
g74-εi = +-goM-ε {l = ε} {s = ε} {loc = 3601} g74-kε g74-kε
                  refl refl

-- WHAT (74) DOES NOT REACH, measured: the laws cover the fold's
--   three ZERO arms only. Node 3 (g72-S3) keeps its computed
--   `g73-hfold3` - whether its leg records carry zero minima was
--   not measured, and the fold's remaining arm is the `+-go`
--   bounds scan, whose hypothesis is about BOUNDS: `+-row`-terrain
--   (that row mirrors the whole tree for KNOWN children - a
--   records-version of it is the next general form there, not here).
```

```agda
-- ## (75) THE BOUNDS SCAN, AT A RECORD THAT CARRIES A MINIMUM. The
--   (74) laws stop at a gap-ZERO minimum; `SumDriver`'s
--   `+-go-pubˡ`/`+-go-pubʳ` (arms `+-lb-pubˡ`/`+-rb-pubˡ`/
--   `+-lb-pubʳ`/`+-rb-pubʳ`/`+-ub-pub`) and the fold's
--   `+-goM-pubˡ`/`+-goM-pubʳ`/`+-goM-pub⊎` reach ANY minimum, and
--   `●-min-★rn-sum-pub` is the `+` law with that record hypothesis in
--   place of `hfold`. THE BOUNDARY FIRST, measured: the scan's
--   `nothing` IS reachable at two PRESENT records, and no law about
--   records removes it.

g75-a : RE
g75-a = $ 'a' ` 3801

g75-b : RE
g75-b = ( $ 'c' ` 3802 ) ● ( $ 'd' ` 3803 ) ` 3804

g75-S : RE
g75-S = g75-a + g75-b ` 3805

-- reads `true` = the record carries a minimum (`inj₁`), `false` = it
--   is the EMPTY verdict (`inj₂`):
g75-min? : { r : RE } → KGap r → Bool
g75-min? (inj₁ _) = true
g75-min? (inj₂ _) = false

g75-ka : KGap g75-a
g75-ka = g64-kr g75-a refl

g75-kb : KGap g75-b
g75-kb = g64-kr g75-b refl

g75-sha : g75-min? {g75-a} g75-ka ≡ false
g75-sha = refl

g75-shb : g75-min? {g75-b} g75-kb ≡ false
g75-shb = refl

-- THE FOLD DECLINES AT TWO PRESENT RECORDS: `hfold` is NOT derivable
--   from "both legs publish". Both records are empty verdicts, there
--   is no pair inside either side and no CROSS pair (`Pair₂` empty:
--   every right tree is longer than the left's maximum), so `+-lb`
--   answers its "all three families empty" `nothing`:
g75-fold-decl : is-just (+-goM {l = g75-a} {g75-b} {3805} (just g75-ka)
                                 (just g75-kb)) ≡ false
g75-fold-decl = refl

-- The gap is in the scan's ANCHOR, not in the truth: the ENGINE
--   answers that node, and its verdict is exactly the empty one the
--   scan could not produce.
g75-node : is-just (KnownM? g75-S) ≡ true
g75-node = refl

g75-node-empty : g75-min? {g75-S} (g64-just-↓ (KnownM? g75-S) g75-node)
                   ≡ false
g75-node-empty = refl

-- η: read a published leg as `just` of its own record (the (72)
--   pattern-variable step), and read the minimum out of a record's
--   SHAPE:
g75-η : { A : Set } → ( ma : Maybe A ) → ( p : is-just ma ≡ true )
  → ma ≡ just (g64-just-↓ ma p)
g75-η ( just a ) _ = refl
g75-η nothing ()

g75-mgp : { r : RE } → ( kr : KGap r ) → ( p : g75-min? kr ≡ true )
  → MGP r
g75-mgp (inj₁ pL) _ = pL
g75-mgp (inj₂ ¬n) ()

-- NODE 2 OF THE (72) FAMILY (star right `g72-S2`: its minimum is the
--   star's, gap 2, NO zero minimum - the (74) laws do NOT reach it).
--   The right's record carries a minimum and no zero one:
g75-ks2-shape : g75-min? g72-ks2 ≡ true
g75-ks2-shape = refl

g75-ks2-zero : is-just (zeroMin? g72-ks2) ≡ false
g75-ks2-zero = refl

-- and BOTH legs carry it (the `●` chain lifts the right's minimum by
--   `mgp-●ʳ`; again no zero minimum, so nothing here is (74)'s case):
g75-qa2 : Maybe ( KGap ( g72-a ● g72-S2 ` 3515 ) )
g75-qa2 = ●-min-★rn-go {s = g72-S2} {3515} g72-a (just g72-ks2)

g75-qb2 : Maybe ( KGap ( g72-b ● g72-S2 ` 3516 ) )
g75-qb2 = ●-min-★rn-go {s = g72-S2} {3516} g72-b (just g72-ks2)

g75-qa2-just : is-just g75-qa2 ≡ true
g75-qa2-just = refl

g75-qb2-just : is-just g75-qb2 ≡ true
g75-qb2-just = refl

g75-ka2 : KGap ( g72-a ● g72-S2 ` 3515 )
g75-ka2 = g64-just-↓ g75-qa2 g75-qa2-just

g75-kb2 : KGap ( g72-b ● g72-S2 ` 3516 )
g75-kb2 = g64-just-↓ g75-qb2 g75-qb2-just

g75-sha2 : g75-min? { g72-a ● g72-S2 ` 3515 } g75-ka2 ≡ true
g75-sha2 = refl

g75-shb2 : g75-min? { g72-b ● g72-S2 ` 3516 } g75-kb2 ≡ true
g75-shb2 = refl

g75-za2 : is-just (zeroMin? g75-ka2) ≡ false
g75-za2 = refl

g75-h2a : ●-min-★rn-go {s = g72-S2} {3515} g72-a (just g72-ks2)
          ≡ just g75-ka2
g75-h2a = g75-η g75-qa2 g75-qa2-just

g75-h2b : ●-min-★rn-go {s = g72-S2} {3516} g72-b (just g72-ks2)
          ≡ just g75-kb2
g75-h2b = g75-η g75-qb2 g75-qb2-just

g75-pa2 : MGP ( g72-a ● g72-S2 ` 3515 )
g75-pa2 = g75-mgp g75-ka2 refl

-- THE NODE, with the fold hypothesis REPLACED by record data: legs by
--   equation, one leg record carrying a minimum. No evaluation of the
--   node, no evaluation of the fold, and no zero minimum anywhere -
--   contrast `g72-rn2` (engine refl) and `g73-rn1`/`g74-rn1` at node
--   1, where the fold published through its ZERO arm:
g75-rn2 : is-just (●-min-★rn-go {s = g72-S2} {3515} g72-L+
                     (just g72-ks2)) ≡ true
g75-rn2 = ●-min-★rn-sum-pub g72-a g72-b 3507 (just g72-ks2) g72-rp1 refl
            g75-ka2 g75-h2a g75-kb2 g75-h2b (inj₁ g75-pa2)

g75-free2 : ( e : ●-min-★rn-go {s = g72-S2} {3515} g72-L+
              (just g72-ks2) ≡ nothing ) → ⊥
g75-free2 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true)
                                  e g75-rn2))

-- WHAT (75) DOES NOT REACH, measured: node 3. Its legs publish, but
--   BOTH are EMPTY verdicts and neither carries a zero minimum -
--   exactly the record shape of `g75-fold-decl` - so neither the zero
--   laws nor the record law applies, and `g73-hfold3` stays a
--   computation. The two nodes differ OUTSIDE the records: at node 3
--   the cross-pair family is NON-empty and the scan finds an anchor,
--   at `g75-S` it is empty and the fold declines. A law that covers
--   node 3 must speak about PAIRS, not about records. (76) answers
--   exactly that: `g76-p3` is such a pair, `g76-hfold3`/`g76-rn3`
--   discharge node 3 from it, and `g76-¬pair` proves the pair family
--   here really is empty - the boundary stays where (75) put it.
g75-qa3-just : is-just g73-qa3 ≡ true
g75-qa3-just = refl

g75-qb3-just : is-just g73-qb3 ≡ true
g75-qb3-just = refl

g75-ka3 : KGap ( g72-a ● g72-S3 ` 3515 )
g75-ka3 = g64-just-↓ g73-qa3 g75-qa3-just

g75-kb3 : KGap ( g72-b ● g72-S3 ` 3516 )
g75-kb3 = g64-just-↓ g73-qb3 g75-qb3-just

g75-sha3 : g75-min? { g72-a ● g72-S3 ` 3515 } g75-ka3 ≡ false
g75-sha3 = refl

g75-shb3 : g75-min? { g72-b ● g72-S3 ` 3516 } g75-kb3 ≡ false
g75-shb3 = refl

g75-za3 : is-just (zeroMin? g75-ka3) ≡ false
g75-za3 = refl

g75-zb3 : is-just (zeroMin? g75-kb3) ≡ false
g75-zb3 = refl
```
```agda
-- ## (76) THE BOUNDS SCAN AT A CROSS PAIR: the shape (74) and (75)
--   both miss, reached. A record says what a side's MINIMUM is; the
--   scan only needs an ANCHOR - a pair of trees is weaker data and it
--   is exactly what the window searches for. `SumDriver`'s
--   `+-lb-pub×` (`gapped≤MaxLen`: at a bounded left a pair's gap is
--   below that left's own maximum) publishes `+-lb` on ANY records,
--   `+-go-pub×`/`+-goM-pub×` lift that to the dispatch and the fold
--   (a `MaxLen` evidence rules the unbounded arm out, `¬ub-of-ml`),
--   and `●-min-★rn-sum-pair` is the `+` law with pair data in place
--   of `hfold`. FIRST the strict extension, measured: two sides whose
--   records are both the EMPTY verdict - (75)'s record law does NOT
--   apply - and a cross pair of gap `0`.

g76-a : RE
g76-a = ( $ 'a' ` 3851 ) ● ( $ 'b' ` 3852 ) ` 3853

g76-c : RE
g76-c = ( $ 'c' ` 3854 ) ● ( $ 'd' ` 3855 ) ` 3856

g76-ka : KGap g76-a
g76-ka = g64-kr g76-a refl

g76-kc : KGap g76-c
g76-kc = g64-kr g76-c refl

-- NO minimum on either side (the (75) law's hypothesis fails here):
g76-sha : g75-min? {g76-a} g76-ka ≡ false
g76-sha = refl

g76-shc : g75-min? {g76-c} g76-kc ≡ false
g76-shc = refl

-- and the pair, at gap `0` (equal lengths), plus the maximum evidence
--   that says which arm of `bounds` the dispatch takes:
g76-ta : U g76-a
g76-ta = PairU (LetterU 'a') (LetterU 'b')

g76-tc : U g76-c
g76-tc = PairU (LetterU 'c') (LetterU 'd')

g76-p0 : Pair₂ g76-a g76-c
g76-p0 = g76-ta , ( g76-tc , ≤-refl )

g76-ml-ac : MaxLen g76-a 2
g76-ml-ac = StarBound.ml-● StarBound.ml-$ StarBound.ml-$

-- THE FOLD PUBLISHES, by the pair law alone:
g76-fold-pair : is-just (+-goM {l = g76-a} {s = g76-c} {3857}
                              (just g76-ka) (just g76-kc)) ≡ true
g76-fold-pair = +-goM-pub× {l = g76-a} {s = g76-c} {loc = 3857}
                          g76-ka g76-kc g76-ml-ac g76-p0

-- THE CAUSE OF THE (75) DECLINE, AS A THEOREM. `+-lb-¬pair` is the
--   other half of the pair law at two EMPTY verdicts: a `nothing`
--   there says the pair family is EMPTY - not merely unpopulated by
--   the witnesses one tried. Read at the (75) counterexample, that is
--   a statement about ALL of its tree pairs:
g76-¬rp : { r : RE } → ( kr : KGap r ) → ( p : g75-min? kr ≡ false )
  → ¬ NRP r
g76-¬rp (inj₁ pL) ()
g76-¬rp (inj₂ ¬n) _ = ¬n

g76-ml-a1 : MaxLen g75-a (suc zero)
g76-ml-a1 = StarBound.ml-$

g76-lb-decl : +-lb {l = g75-a} {s = g75-b} {loc = 3805} {suc zero}
                (inj₂ (g76-¬rp g75-ka refl)) (inj₂ (g76-¬rp g75-kb refl))
                g76-ml-a1
              ≡ nothing
g76-lb-decl = refl

g76-¬pair : ¬ Pair₂ g75-a g75-b
g76-¬pair = +-lb-¬pair (g76-¬rp g75-ka refl) (g76-¬rp g75-kb refl)
                       g76-ml-a1 g76-lb-decl

-- NODE 3 OF THE (72)/(73) FAMILY, the shape neither (74) nor (75)
--   reaches: its legs publish, both records are the EMPTY verdict
--   (`g75-sha3`/`g75-shb3`) and neither carries a zero minimum
--   (`g75-za3`/`g75-zb3`) - so `g73-hfold3` stayed a computation. The
--   pair data is available and cheap: one tree of each leg, of the
--   same length (`g72-S3`'s right branch, length 4, under both
--   letter-pairs), and the maximum evidence for the left leg.
g76-th3 : U g72-h3
g76-th3 = PairU (PairU (LetterU 'h') (LetterU 'i')) (LetterU 'j')

g76-tS3 : U g72-S3
g76-tS3 = RightU (PairU (LetterU 'g') g76-th3)

g76-u3 : U ( g72-a ● g72-S3 ` 3515 )
g76-u3 = PairU (PairU (LetterU 'a') (LetterU 'b')) g76-tS3

g76-v3 : U ( g72-b ● g72-S3 ` 3516 )
g76-v3 = PairU (PairU (LetterU 'c') (LetterU 'd')) g76-tS3

g76-p3 : Pair₂ ( g72-a ● g72-S3 ` 3515 ) ( g72-b ● g72-S3 ` 3516 )
g76-p3 = g76-u3 , ( g76-v3 , ≤-refl )

g76-ml-a3 : MaxLen g72-a 2
g76-ml-a3 = StarBound.ml-● StarBound.ml-$ StarBound.ml-$

g76-ml-h3 : MaxLen g72-h3 3
g76-ml-h3 = StarBound.ml-● (StarBound.ml-● StarBound.ml-$ StarBound.ml-$)
                      StarBound.ml-$

g76-ml-g : MaxLen ( ( $ 'g' ` 3511 ) ● g72-h3 ` 3513 ) 4
g76-ml-g = StarBound.ml-● StarBound.ml-$ g76-ml-h3

g76-ml-S3 : MaxLen g72-S3 4
g76-ml-S3 = StarBound.ml-+ (StarBound.ml-● StarBound.ml-$ StarBound.ml-$)
                            g76-ml-g

g76-ml3 : MaxLen ( g72-a ● g72-S3 ` 3515 ) 6
g76-ml3 = StarBound.ml-● g76-ml-a3 g76-ml-S3

-- THE FOLD AT NODE 3, as a theorem of the pair law (contrast
--   `g73-hfold3`: the same proposition by computing the fold, and
--   `g74-hfold`: node 1, by a zero minimum):
g76-hfold3 : is-just (+-goM {l = ( g72-a ● g72-S3 ` 3515 )}
                              {s = ( g72-b ● g72-S3 ` 3516 )} {3517}
                              g73-qa3 g73-qb3) ≡ true
g76-hfold3 = +-goM-pub× {l = ( g72-a ● g72-S3 ` 3515 )}
                          {s = ( g72-b ● g72-S3 ` 3516 )} {loc = 3517}
                          g75-ka3 g75-kb3 g76-ml3 g76-p3

-- THE NODE, with NO evaluation of the node and NO evaluation of the
--   fold: the legs are the (73) equations, the fold hypothesis is the
--   pair data. That leaves four routes to this node - engine refl
--   (`g72-rn3`), tree + computed fold (`g73-rn3`), tree + record law
--   at the minimum-carrying nodes (`g75-rn2`), tree + PAIR law here:
g76-rn3 : is-just (●-min-★rn-go {s = g72-S3} {3515} g72-L+
                     (just g72-ks3)) ≡ true
g76-rn3 = ●-min-★rn-sum-pair g72-a g72-b 3507 (just g72-ks3) g72-rp1 refl
                            g75-ka3 refl g75-kb3 refl g76-ml3 g76-p3

g76-free3 : ( e : ●-min-★rn-go {s = g72-S3} {3515} g72-L+
              (just g72-ks3) ≡ nothing ) → ⊥
g76-free3 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true)
                                  e g76-rn3))

-- WHAT (76) DOES NOT REACH, and it is the same boundary (75) measured,
--   now stated as a theorem: `g76-¬pair` says the (75) node has NO
--   cross pair, so no pair law can reach its fold either - while the
--   node's own verdict IS the empty one (`g75-node`, `g75-node-empty`).
--   The remaining open form is the DESCENT FOR A DECLINE: both legs
--   empty-verdict records, no minimum, no pair. And the pair law is
--   not the general one either: at a bounded RIGHT `+-rb` anchors at
--   `keyN` of a KNOWN child minimum (that is (75)'s hypothesis), and
--   at two unbounded sides `+-ub` builds its own pair (`pair₂-ub`).
```
```agda
-- ## (77) WHAT THE PAIR BOUNDARY MEANS. (75) declined and (76)
--   published at the same kind of node, and both hypotheses were
--   about a PAIR. `SumDriver`'s `inv-NRP-+` now says why: the ordered
--   pairs of a `+` node are EXACTLY the pairs of the two sides plus
--   the cross pairs (the lifts `nrp-+ˡ`/`nrp-+ʳ`/`nrp-+×` were already
--   there; the inversion is the four-shape head analysis), and
--   `¬NRP-+` is the emptiness form. So the (75) node's EMPTY verdict
--   is DERIVABLE from its legs - a record-level descent for an empty
--   verdict, with no evaluation of the node at all.

-- THE (75) COUNTEREXAMPLE'S VERDICT, AS A THEOREM. Its legs are empty
--   verdicts (measured `g75-sha`/`g75-shb`) and it has no cross pair
--   (derived `g76-¬pair`):
g77-¬nrp-S : ¬ NRP g75-S
g77-¬nrp-S = ¬NRP-+ {l = g75-a} {s = g75-b} {loc = 3805}
                (g76-¬rp g75-ka refl) (g76-¬rp g75-kb refl) g76-¬pair

-- and with no ordered pair at all there is no minimum either (contrast
--   `g75-node`/`g75-node-empty`: the same verdict read off the
--   engine's computation):
g77-no-min : ¬ MGP g75-S
g77-no-min = ¬MGP-¬NRP g77-¬nrp-S

-- THE INVERSION RUN ON AN ENGINE WITNESS: at the (76) paired node both
--   sides are single-tree languages, so the record's minimum can only
--   come from the cross family - measured by its SHAPE (the boolean
--   ignores the proof parts, as `g75-min?` does):
g77-kp : KGap ( g76-a + g76-c ` 3857 )
g77-kp = g64-kr ( g76-a + g76-c ` 3857 ) refl

g77-kp-min : g75-min? { g76-a + g76-c ` 3857 } g77-kp ≡ true
g77-kp-min = refl

g77-cross? : { l s : RE } → ( NRP l Sum.⊎ NRP s Sum.⊎ Pair₂ l s )
  → Bool
g77-cross? (inj₂ (inj₂ _)) = true
g77-cross? _               = false

g77-which : g77-cross? (inv-NRP-+ {l = g76-a} {s = g76-c} {loc = 3857}
                           (proj₁ (g75-mgp g77-kp g77-kp-min)))
              ≡ true
g77-which = refl

-- AND THE CONVERSE AT NODE 3: the (76) witness pair IS an ordered pair
--   at that node, and the fold's verdict there carries a minimum -
--   which is what the pair law of (76) claimed, now with its reason:
g77-nrp3 : NRP ( ( g72-a ● g72-S3 ` 3515 )
                + ( g72-b ● g72-S3 ` 3516 ) ` 3517 )
g77-nrp3 = nrp-+× {l = ( g72-a ● g72-S3 ` 3515 )}
                    {s = ( g72-b ● g72-S3 ` 3516 )} {loc = 3517} g76-p3

g77-fold3-min : g75-min?
                  { ( g72-a ● g72-S3 ` 3515 )
                  + ( g72-b ● g72-S3 ` 3516 ) ` 3517 }
                  (g64-just-↓ (+-goM {l = ( g72-a ● g72-S3 ` 3515 )}
                                     {s = ( g72-b ● g72-S3 ` 3516 )} {3517}
                                     g73-qa3 g73-qb3) g76-hfold3)
                ≡ true
g77-fold3-min = refl

-- MEASURED, AND IT MOVES THE OPEN FORM: (76) left "the descent for a
--   DECLINE" as the shape nothing reaches. At the BRIDGE it is not
--   open - the `●` chain over the (75) `+` node publishes TODAY, with
--   the EMPTY verdict, by its own route (no leg record of the `+` node
--   is needed):
g77-z : RE
g77-z = $ 'z' ` 3861

g77-kz : KGap g77-z
g77-kz = g64-kr g77-z refl

g77-bridge : is-just (●-min-★rn-go {s = g77-z} {3862} g75-S
                        (just g77-kz)) ≡ true
g77-bridge = refl

g77-bridge-empty : g75-min? { g75-S ● g77-z ` 3862 }
                     (g64-just-↓ (●-min-★rn-go {s = g77-z} {3862} g75-S
                                              (just g77-kz)) g77-bridge)
                   ≡ false
g77-bridge-empty = refl

-- So what IS left is narrow, and it is an ENGINE question, not a
--   missing theorem: `+-goM`'s answer at that shape is `nothing`
--   although the record is derivable (`g77-¬nrp-S`), i.e. `+-lb`'s
--   last branch could answer `just (inj₂ …)` from the data it already
--   holds (see the SumDriver engine note at `inv-NRP-+`). Changing it
--   would move `KnownM?` from its star-free fallback onto the fold
--   path; it publishes no new node, and (77) leaves it as a note.
```
```agda
-- ## (78)+(79) THE RIGHT-FACTOR CLASS, AT THE (34) BATTERY. §7 (34)
--   read two bits per node: `r34-rn?` (does the re-association bridge
--   publish) and `r34-dec?` (does the oracle decline). `SumDriver` now
--   makes both a CONSEQUENCE at every node whose right factor's record
--   carries a gap-ZERO minimum. Measured first: the class test at the
--   four right factors.

g78-z1 : zm? (KnownM? r34-S1) ≡ true
g78-z1 = refl
g78-z2 : zm? (KnownM? r34-S2) ≡ true
g78-z2 = refl
g78-z3 : zm? (KnownM? r34-S3) ≡ true
g78-z3 = refl
g78-z4 : zm? (KnownM? r34-S4) ≡ true
g78-z4 = refl

-- the records the test reads, as data, for the bridge-form instances:
g78-ks1 : KGap r34-S1
g78-ks1 = g64-kr r34-S1 refl

-- THE CLASS IN ITS SEMANTIC FORM, which is the form that COMPOSES:
--   `zeroMin?-witness` reads the ordered pair out of the positive test,
--   and `ZeroGap-●ʳ` pads it past ANY left factor — here the first
--   accumulator of the node `r34-N15`'s bridge, whose right factor the
--   engine BUILDS (` r34-o ● r34-S1 ` 2244 `), not one the battery
--   hands it. This is the step (78) could not state.
g79-zg1 : ZeroGap r34-S1
g79-zg1 = zeroMin?-witness g78-ks1 g78-z1
g79-zg-pad : ZeroGap ( r34-o ● r34-S1 ` 2244 )
g79-zg-pad = ZeroGap-●ʳ {l = r34-o} {s = r34-S1} {2244} g79-zg1

-- ALL TWENTY (34) NODES, AS CONSEQUENCES. `●-row★-rn-0` asks NOTHING
--   about the left factor - not even that its record exists - and takes
--   no `rn` bit: the class test on the right is the whole hypothesis.
--   (78) proved this for the sixteen `●`-free lefts and stopped at the
--   four whose left is itself a concatenation (`r34-L5 = r34-bc★ ●
--   r34-o ` 2212 `, nodes 15-18): there the bridge's SECOND call reads
--   the accumulator it produced as right factor. (79) proves that step
--   (`●-rn-go-0-closure`), so the same one-line instance covers those
--   four too. `r34-mask-is` (all twenty bits `≡ 0`) and `r34-rn-is`
--   (all twenty bridge bits set) stay as measurements of the machine
--   and are now implied at every node here.
g78-N01 : ( e : KnownM? r34-N01 ≡ nothing ) → ⊥
g78-N01 = ●-row★-rn-0 g78-z1
g78-N02 : ( e : KnownM? r34-N02 ≡ nothing ) → ⊥
g78-N02 = ●-row★-rn-0 g78-z2
g78-N03 : ( e : KnownM? r34-N03 ≡ nothing ) → ⊥
g78-N03 = ●-row★-rn-0 g78-z3
g78-N04 : ( e : KnownM? r34-N04 ≡ nothing ) → ⊥
g78-N04 = ●-row★-rn-0 g78-z4
g78-N05 : ( e : KnownM? r34-N05 ≡ nothing ) → ⊥
g78-N05 = ●-row★-rn-0 g78-z1
g78-N06 : ( e : KnownM? r34-N06 ≡ nothing ) → ⊥
g78-N06 = ●-row★-rn-0 g78-z2
g78-N07 : ( e : KnownM? r34-N07 ≡ nothing ) → ⊥
g78-N07 = ●-row★-rn-0 g78-z3
g78-N08 : ( e : KnownM? r34-N08 ≡ nothing ) → ⊥
g78-N08 = ●-row★-rn-0 g78-z4
g78-N09 : ( e : KnownM? r34-N09 ≡ nothing ) → ⊥
g78-N09 = ●-row★-rn-0 g78-z1
g78-N10 : ( e : KnownM? r34-N10 ≡ nothing ) → ⊥
g78-N10 = ●-row★-rn-0 g78-z2
g78-N11 : ( e : KnownM? r34-N11 ≡ nothing ) → ⊥
g78-N11 = ●-row★-rn-0 g78-z3
g78-N12 : ( e : KnownM? r34-N12 ≡ nothing ) → ⊥
g78-N12 = ●-row★-rn-0 g78-z4
g78-N13 : ( e : KnownM? r34-N13 ≡ nothing ) → ⊥
g78-N13 = ●-row★-rn-0 g78-z1
g78-N14 : ( e : KnownM? r34-N14 ≡ nothing ) → ⊥
g78-N14 = ●-row★-rn-0 g78-z3
g79-N15 : ( e : KnownM? r34-N15 ≡ nothing ) → ⊥
g79-N15 = ●-row★-rn-0 g78-z1
g79-N16 : ( e : KnownM? r34-N16 ≡ nothing ) → ⊥
g79-N16 = ●-row★-rn-0 g78-z2
g79-N17 : ( e : KnownM? r34-N17 ≡ nothing ) → ⊥
g79-N17 = ●-row★-rn-0 g78-z3
g79-N18 : ( e : KnownM? r34-N18 ≡ nothing ) → ⊥
g79-N18 = ●-row★-rn-0 g78-z4
g78-N19 : ( e : KnownM? r34-N19 ≡ nothing ) → ⊥
g78-N19 = ●-row★-rn-0 g78-z1
g78-N20 : ( e : KnownM? r34-N20 ≡ nothing ) → ⊥
g78-N20 = ●-row★-rn-0 g78-z3

-- AND THE BRIDGE ITSELF, in its own form, at node 1: the decline of
--   the ONE rule `Row★-core-free` still asks about, refuted at a class
--   right, with no hypothesis on the left `r34-L1`.
g78-rn1 : ( h : ●-min-★rn-go {s = r34-S1} {2230} r34-L1 (just g78-ks1)
                          ≡ nothing ) → ⊥
g78-rn1 = ●-rn-go-0 g78-ks1 g78-z1 r34-L1

-- THE CLOSURE STEP, AT THE `●`-ROOTED NODE 15. What (79) supplies: the
--   bridge's first call at that node produces the record of the
--   ACCUMULATOR ` r34-o ● r34-S1 ` 2244 ` — measured to publish — and
--   `●-rn-go-0-closure` now DERIVES that the produced record passes the
--   zero test, i.e. that the class survives the step. (78) could only
--   measure this fact (`g78-cl5` was `refl`); it is a consequence here.
g78-acc? : is-just (●-min-★rn-go {s = r34-S1} {2244} r34-o
                    (just g78-ks1)) ≡ true
g78-acc? = refl
g78-acc : KGap ( r34-o ● r34-S1 ` 2244 )
g78-acc = g64-just-↓ (●-min-★rn-go {s = r34-S1} {2244} r34-o
                       (just g78-ks1)) g78-acc?
g78-acc-just : ●-min-★rn-go {s = r34-S1} {2244} r34-o (just g78-ks1)
               ≡ just g78-acc
g78-acc-just = refl
g78-cl5 : is-just (zeroMin? g78-acc) ≡ true
g78-cl5 = ●-rn-go-0-closure {s = r34-S1} {2244} g78-ks1 g78-z1 r34-o
           g78-acc g78-acc-just

-- and the whole `●` clause of the class theorem, at that node: the
--   bridge does not decline at the `●`-rooted left `r34-L5` either.
g79-rn15 : ( h : ●-min-★rn-go {s = r34-S1} {2244} r34-L5 (just g78-ks1)
                           ≡ nothing ) → ⊥
g79-rn15 = ●-rn-go-0 g78-ks1 g78-z1 r34-L5

-- MEASURED, AND IT LIMITS THE CLASS: a star OVER a `+` IS in the class
--   (its two branches give a gap-0 pair); a bare star over a
--   concatenation is NOT - the test reads the minimum PAIR's key, not
--   the shortest word. A node over the second kind still publishes
--   (by the distance and scan rules), so the class is a SUFFICIENT
--   condition and no restriction on the engine.
g78-z-plus : zm? (KnownM? r34-bc★) ≡ true
g78-z-plus = refl
g78-z-bare : zm? (KnownM? r34-d2★) ≡ false
g78-z-bare = refl
g78-other : is-just (KnownM? ( r34-L1 ● r34-d2★ ` 2255 )) ≡ true
g78-other = refl
```

```agda
-- ## (80) THE OTHER RIGHT-FACTOR CLASS: PAIR-FREE AND SINGLE-VALUED.
--   (79)'s class is a TEST ON THE RECORD, so it cannot say anything
--   about a right whose verdict is `inj₂` — no related pair at all. That
--   is the second class, and SumDriver now states it without the right's
--   record hypothesis: the test builds star-freeness (`flat?-sf`) and the
--   star-free totality publishes the record (`flat?-known`).
--   CLASSIFIED FIRST. A right factor is kind 0 = no verdict, 1 = `inj₂`,
--   no related pair (this class), 2 = `inj₁` with a gap-ZERO minimum
--   ((79)'s class), 3 = `inj₁` with a POSITIVE minimum (the residual).
g80-kind : ( r : RE ) → ℕ
g80-kind r with KnownM? r
... | nothing               = 0
... | just (inj₂ _)         = 1
... | just (inj₁ ( p , _ )) with keyN { r } p Nat.≤? zero
...   | yes _ = 2
...   | no  _ = 3

g80-k-o : g80-kind r34-o ≡ 1
g80-k-o = refl
g80-k-d2 : g80-kind r34-d2 ≡ 1
g80-k-d2 = refl
g80-k-FL : g80-kind r32-FL ≡ 1
g80-k-FL = refl
g80-k-S1 : g80-kind r34-S1 ≡ 2
g80-k-S1 = refl
g80-k-S4 : g80-kind r34-S4 ≡ 2
g80-k-S4 = refl
g80-k-bc★ : g80-kind r34-bc★ ≡ 2
g80-k-bc★ = refl
g80-k-d2★ : g80-kind r34-d2★ ≡ 3
g80-k-d2★ = refl

-- THE CLASS TEST ITSELF, at a letter and at a concatenation of letters
--   (ONE tree, so no related pair; ONE word length, so `flatVal?`
--   answers). A star fails BOTH halves: many trees, and `flatVal?` has
--   no star clause.
g80-f-o : is-just (flatVal? r34-o) ≡ true
g80-f-o = refl
g80-nrp-o : is-yes? (rp? r34-o) ≡ false
g80-nrp-o = refl
g80-f-m : is-just (flatVal? r34-m) ≡ true
g80-f-m = refl
g80-nrp-m : is-yes? (rp? r34-m) ≡ false
g80-nrp-m = refl
g80-f-l : is-just (flatVal? r34-l) ≡ true
g80-f-l = refl
g80-nrp-l : is-yes? (rp? r34-l) ≡ false
g80-nrp-l = refl
g80-f-d2 : is-just (flatVal? r34-d2) ≡ true
g80-f-d2 = refl
g80-nrp-d2 : is-yes? (rp? r34-d2) ≡ false
g80-nrp-d2 = refl
g80-nf-bc★ : is-just (flatVal? r34-bc★) ≡ false
g80-nf-bc★ = refl
g80-rp-d2★ : is-yes? (rp? r34-d2★) ≡ true
g80-rp-d2★ = refl

-- AND THE TWO CLASSES DO NOT MEET: at a pair-free right the zero test
--   cannot even start, which is exactly why `●-row★-flat-0` keeps the
--   left's record hypothesis while (79)'s `●-row★-rn-0` does not.
g80-dj-o : zm? (KnownM? r34-o) ≡ false
g80-dj-o = flat?-¬zm {s = r34-o} g80-f-o g80-nrp-o
g80-dj-d2 : zm? (KnownM? r34-d2) ≡ false
g80-dj-d2 = flat?-¬zm {s = r34-d2} g80-f-d2 g80-nrp-d2

-- THE PAYOFF: THREE PUBLICATIONS THAT WERE MEASURED ARE NOW DERIVED.
--   `r34-S1` and `r34-S3` are right factors of the (34) battery whose
--   verdicts the (78)/(79) battery constructs by evaluation
--   (`g78-ks1 = g64-kr r34-S1 refl`); here they are consequences of the
--   class test on their right factor, at a left whose own verdict the
--   engine computes.
g80-S1 : ( e : KnownM? r34-S1 ≡ nothing ) → ⊥
g80-S1 = ●-row★-flat-0 just≢nothing g80-f-o g80-nrp-o
g80-S3 : ( e : KnownM? r34-S3 ≡ nothing ) → ⊥
g80-S3 = ●-row★-flat-0 just≢nothing g80-f-m g80-nrp-m
g80-bcs : ( e : KnownM? r34-bcs ≡ nothing ) → ⊥
g80-bcs = ●-row★-flat-0 just≢nothing g80-f-l g80-nrp-l
g80-dfs : ( e : KnownM? r34-dfs ≡ nothing ) → ⊥
g80-dfs = ●-row★-flat-0 just≢nothing g80-f-o g80-nrp-o
g80-Nd2 : ( e : KnownM? ( r34-bc★ ● r34-d2 ` 2262 ) ≡ nothing ) → ⊥
g80-Nd2 = ●-row★-flat-0 just≢nothing g80-f-d2 g80-nrp-d2

-- THE STRUCTURAL DIFFERENCE, MEASURED. (79)'s class survives padding by
--   ANY left (`ZeroGap-●ʳ`) — that is what closed the bridge's `●` step.
--   This one does not: `flatVal?` reads the WHOLE right spine, so a
--   non-flat left factor ends the test even when the right is a letter.
--   The class is local to a right factor, and that is the second reason
--   it cannot cover the bridge's accumulator step.
g80-pad-keep : is-just (flatVal? ( r34-i ● r34-l ` 2260 )) ≡ true
g80-pad-keep = refl
g80-pad-lose : is-just (flatVal? ( r34-bc★ ● r34-l ` 2261 )) ≡ false
g80-pad-lose = refl
```

```agda
-- ## (81) THE THIRD CLASS: A RIGHT WITH A PERIOD WINDOW SIDE.
--   (80) left one open cell: kind (iii), a right record whose minimum
--   is POSITIVE. The (63) criterion lives exactly there: a periodic
--   right under a star over a pair-free body gives the NODE a pair at
--   gap zero, i.e. puts the node in (79)'s class (SumDriver
--   `ZeroGap-★per`). Class membership is computed by `per?`, the two
--   calls the search rule `●-min-★meet-go` reads.
--   CLASSIFIED FIRST. Field per right, one digit: `kind * 2 + class`
--   with the (80) classifier `g80-kind` and the class bit of `per?`.
g81-bit : Bool → ℕ
g81-bit true  = 1
g81-bit false = 0

g81-field : ( r : RE ) → ℕ
g81-field r = g80-kind r Nat.* 2 Nat.+ g81-bit (is-just (per? r))

g81-clamp : ( n : ℕ ) → ℕ
g81-clamp n = n Nat.∸ ( n Nat.∸ 9 )

--   digit order: r32-d2★ r34-d2★ r34-bc★ r34-bcdf★ r32-mb★ g64-R3
--   g64-R5 g64-R1 r32-FL r34-d2 r34-o r32-S7
g81-map : ℕ
g81-map =
    g81-clamp (g81-field r32-d2★) Nat.* 100000000000
  Nat.+ g81-clamp (g81-field r34-d2★) Nat.* 10000000000
  Nat.+ g81-clamp (g81-field r34-bc★) Nat.* 1000000000
  Nat.+ g81-clamp (g81-field r34-bcdf★) Nat.* 100000000
  Nat.+ g81-clamp (g81-field r32-mb★) Nat.* 10000000
  Nat.+ g81-clamp (g81-field g64-R3) Nat.* 1000000
  Nat.+ g81-clamp (g81-field g64-R5) Nat.* 100000
  Nat.+ g81-clamp (g81-field g64-R1) Nat.* 10000
  Nat.+ g81-clamp (g81-field r32-FL) Nat.* 1000
  Nat.+ g81-clamp (g81-field r34-d2) Nat.* 100
  Nat.+ g81-clamp (g81-field r34-o) Nat.* 10
  Nat.+ g81-clamp (g81-field r32-S7)

g81-map-val : g81-map ≡ 775557522225
g81-map-val = refl

--   READ: `7` = kind (iii) AND in the class — the three starred rights
--   `r32-d2★`, `r34-d2★`, `g64-R3`, the whole kind-(iii) terrain the
--   (32)/(33)/(64) batteries run into; `5` = kind (ii) and in the
--   class (the classes OVERLAP: a gap-zero star is periodic too);
--   `2` = kind (i) and OUT of the class — the bounded and
--   single-valued rights, which is (69)'s and (80)'s terrain. So every
--   right the batteries use lies in one of the three discharge classes,
--   and `r32-S7` — a NODE used as a right factor — is itself in the
--   class, which is what makes the rule iterate.
g81-cls-d2★ : is-just (per? r32-d2★) ≡ true
g81-cls-d2★ = refl
g81-cls-r34-d2★ : is-just (per? r34-d2★) ≡ true
g81-cls-r34-d2★ = refl
g81-cls-R3 : is-just (per? g64-R3) ≡ true
g81-cls-R3 = refl
g81-cls-R5 : is-just (per? g64-R5) ≡ true
g81-cls-R5 = refl
g81-cls-S7 : is-just (per? r32-S7) ≡ true
g81-cls-S7 = refl

--   THE BOUNDARY, AND IT IS (69)'s: no period on a bounded window
--   language, so a bounded right is out — and the pair-free
--   single-valued rights of (80) are out too.
g81-no-R1 : is-just (per? g64-R1) ≡ false
g81-no-R1 = refl
g81-no-FL : is-just (per? r32-FL) ≡ false
g81-no-FL = refl
g81-no-d2 : is-just (per? r34-d2) ≡ false
g81-no-d2 = refl
g81-no-o : is-just (per? r34-o) ≡ false
g81-no-o = refl

-- THE CLASS RULE, AT WORK. Bodies pair-free (the rule's hypothesis,
--   read out of the engine's `rp?` by `¬rp-witness`), rights in the
--   class: the node gets a gap-zero PAIR. At the (32)/(33) family's
--   own nodes and at the (64) family's two UNBOUNDED nodes.
g81-¬r32-d2 : is-yes? (rp? r32-d2) ≡ false
g81-¬r32-d2 = refl
g81-¬r34-d2 : is-yes? (rp? r34-d2) ≡ false
g81-¬r34-d2 = refl
g81-¬Lb : is-yes? (rp? g64-Lb) ≡ false
g81-¬Lb = refl

g81-zg-S7 : ZeroGap r32-S7
g81-zg-S7 = ZeroGap-★per {m = r32-d2} {r32-d2★} {1710} {1746}
                nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                (per?-witness {s = r32-d2★} g81-cls-d2★)

g81-zg-S2 : ZeroGap r33-S2
g81-zg-S2 = ZeroGap-★per {m = r32-d2} {r32-d2★} {1710} {1931}
                nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                (per?-witness {s = r32-d2★} g81-cls-d2★)

g81-zg-r34 : ZeroGap ( r34-d2★ ● r34-d2★ ` 4401 )
g81-zg-r34 = ZeroGap-★per {m = r34-d2} {r34-d2★} {2205} {4401}
                 nε-r34-d2 (¬rp-witness (rp? r34-d2) g81-¬r34-d2)
                 (per?-witness {s = r34-d2★} g81-cls-r34-d2★)

g81-zg-n3 : ZeroGap g64-n3
g81-zg-n3 = ZeroGap-★per {m = g64-Lb} {g64-R3} {3189} {3191}
                (RE.ε∉fst RE.ε∉$) (¬rp-witness (rp? g64-Lb) g81-¬Lb)
                (per?-witness {s = g64-R3} g81-cls-R3)

g81-zg-n5 : ZeroGap g64-n5
g81-zg-n5 = ZeroGap-★per {m = g64-Lb} {g64-R5} {3189} {3192}
                (RE.ε∉fst RE.ε∉$) (¬rp-witness (rp? g64-Lb) g81-¬Lb)
                (per?-witness {s = g64-R5} g81-cls-R5)

-- THE ITERATION: (79)'s padding carries the zero pair through ANY
--   spine, so the node ABOVE is a gap-zero language too — and its
--   record, once published, passes the zero test (`zm?-class`), which
--   is the hypothesis (79)'s corollary needs. Nothing is asked about
--   the left of that node: the row is DISCHARGED there.
g81-zg-above : ZeroGap ( r34-bcs ● r32-S7 ` 4402 )
g81-zg-above = ZeroGap-●ʳ g81-zg-S7

g81-zm-S7 : zm? (KnownM? r32-S7) ≡ true
g81-zm-S7 = zm?-class g81-zg-S7 refl

g81-zm-above : zm? (KnownM? ( r34-d2★ ● r34-d2★ ` 4401 )) ≡ true
g81-zm-above = zm?-class g81-zg-r34 refl

g81-zm-n3 : zm? (KnownM? g64-n3) ≡ true
g81-zm-n3 = zm?-class g81-zg-n3 refl

g81-row-S7 : ( e : KnownM? ( r34-bcs ● r32-S7 ` 4402 ) ≡ nothing ) → ⊥
g81-row-S7 = ●-row★-rn-0 g81-zm-S7

g81-row-n3 : ( e : KnownM? ( r34-bcs ● g64-n3 ` 4403 ) ≡ nothing ) → ⊥
g81-row-n3 = ●-row★-rn-0 g81-zm-n3

-- THE SEARCH RULE IS TOTAL IN THE RIGHT'S STATUS — it never reads it,
--   so at a class right over a pair-free star body the (63) arm
--   publishes at EVERY right status. This is where these records come
--   from: the criterion's own construction, not a pool scan.
g81-arm-S7 : ( ks : KGap r32-d2★ )
  → is-just (●-min-★meet-go {s = r32-d2★} {1746} r32-d2★ ks) ≡ true
g81-arm-S7 ks = refl
g81-arm-n3 : ( ks : KGap g64-R3 )
  → is-just (●-min-★meet-go {s = g64-R3} {3191} g64-L★ ks) ≡ true
g81-arm-n3 ks = refl

-- AND THE LIMIT, MEASURED: the rule is NOT a right-factor class. The
--   SAME class right under a LETTER left — `r32-S3 = r32-f ● r32-d2★`,
--   a (32) node — is outside it: the arm's own verdict is `nothing`,
--   because its hypothesis is the LEFT's shape as much as the right's
--   class. So kind (iii) is discharged under a star left and stays
--   open elsewhere.
g81-arm-S3 : ( ks : KGap r32-d2★ )
  → is-just (●-min-★meet-go {s = r32-d2★} {1742} r32-f ks) ≡ false
g81-arm-S3 ks = refl
```

```agda
-- ## (82) THE CLASS IS CLOSED AND CREATABLE — THE RIGHTS THAT HAVE
--   NO SIDE (Semilinear §9). (81) introduced `Periodic` with a test,
--   `per?`, and every instance went through it. FIRST MEASURED HERE:
--   THAT TEST IS PARTIAL. `Sem-side` declines a star whose body's own
--   side was declined (Semilinear records this as `mc2-none`, §9), and
--   such a right is not bounded — `g82-codeB` computes the pair of
--   engine bits (side, bounded) for every right the batteries use and
--   the digit for NO SIDE AND NO BOUND is not empty: two rights read
--   it. Neither (69)'s class nor (81)'s test applies there, so the row
--   above such a node is still asked. WHAT REPLACES THE TEST IS THE
--   CLASS WITH ITS INTRODUCTION RULES (SumDriver): closed under `●`/`+`,
--   and CREATED at a star from the engine's positive-value decision
--   `posVal`, with no side anywhere. `ZeroGap-★★` composes the creation
--   with the (63) rule: at a star left over a pair-free body and ANY
--   star right whose body has a positive value, the node is in (79)'s
--   class, and `●-row★-rn-0` discharges the row above it.

-- the engine's positive-value decision, read as a witness: the package
--   `posVal` returns is the hypothesis of `Periodic-★`. Splitting the
--   call rewrites the hypothesis (the (81) mechanism).
g82-pos! : ∀ { m : RE } → ( e : is-just (posVal (lenSL m)) ≡ true )
  → Σ[ p ∈ ℕ ] ( Sem (lenSL m) p × zero Nat.< p )
g82-pos! {m} e with posVal (lenSL m)
... | just d  = d
... | nothing = ⊥-elim (¬f≡t e)

-- the two engine bits, as tests: does `Sem-side` produce a side, and is the
--   regex bounded (`bounds` answers `inj₂`)? Used by the scan below.
g82-side? : ( r : RE ) → Bool
g82-side? r with Sem-side (lenSL r)
... | nothing = false
... | just _  = true

g82-bnd? : ( r : RE ) → Bool
g82-bnd? r with bounds r
... | inj₁ _ = false
... | inj₂ _ = true


-- THE §9 NO-SIDE CASE, Semilinear's own: `mc2`, unbounded and with no
--   side, so `per?` declines and (69) does not apply either. The class
--   is nevertheless constructed — from the body's member at 3 — and the
--   whole chain follows: a gap-zero pair at the NODE, the record's zero
--   test, and the row above.
g82-mc2-nb : is-just (per? Semilinear.mc2) ≡ false
g82-mc2-nb = refl

g82-mc2-pos : is-just (posVal (lenSL Semilinear.mc2-b)) ≡ true
g82-mc2-pos = refl

g82-zg-mc2 : ZeroGap ( r32-d2★ ● Semilinear.mc2 ` 4420 )
g82-zg-mc2 = ZeroGap-★★ {m = r32-d2} {s = Semilinear.mc2-b}
                 nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                 (RE.ε∉snd (RE.ε∉fst RE.ε∉$))
                 (g82-pos! {Semilinear.mc2-b} g82-mc2-pos)

g82-mc2-node : is-just (KnownM? ( r32-d2★ ● Semilinear.mc2 ` 4420 ))
  ≡ true
g82-mc2-node = refl

g82-zm-mc2 : zm? (KnownM? ( r32-d2★ ● Semilinear.mc2 ` 4420 )) ≡ true
g82-zm-mc2 = zm?-class g82-zg-mc2 refl

g82-row-mc2 : ( e : KnownM? ( r34-bcs ● ( r32-d2★ ● Semilinear.mc2
                ` 4420 ) ` 4423 ) ≡ nothing ) → ⊥
g82-row-mc2 = ●-row★-rn-0 g82-zm-mc2

-- A SECOND NO-SIDE STAR, independent of the one Semilinear records:
--   `(( ( a b )★ + c ) ● ( d e ) )★`. The inner star's body does not
--   reach 1, so its side is declined and the union, the concatenation
--   and the outer star all lose their sides; and the outer body's
--   minimum is 2, so `mon-cat-1`/`hb-mon-1` do not fire either.
g82-R2a : RE
g82-R2a = ( ( $ 'a' ` 4440 ) ● ( $ 'b' ` 4441 ) ` 4442 )

g82-R2b : RE
g82-R2b = ( g82-R2a * ( RE.ε∉fst RE.ε∉$ ) ` 4443 )

g82-Lb2 : RE
g82-Lb2 = ( ( g82-R2b + ( $ 'c' ` 4444 ) ` 4445 )
          ● ( ( $ 'd' ` 4446 ) ● ( $ 'e' ` 4447 ) ` 4448 ) ` 4449 )

nε-g82-Lb2 : ε∉ g82-Lb2
nε-g82-Lb2 = RE.ε∉snd (RE.ε∉fst RE.ε∉$)

g82-R2★ : RE
g82-R2★ = ( g82-Lb2 * nε-g82-Lb2 ` 4450 )

g82-R2★-none : Sem-side (lenSL g82-R2★) ≡ nothing
g82-R2★-none = refl

g82-R2★-nb : is-just (per? g82-R2★) ≡ false
g82-R2★-nb = refl

g82-R2★-bnd : g82-bnd? g82-R2★ ≡ false
g82-R2★-bnd = refl

g82-zg-R2 : ZeroGap ( r32-d2★ ● g82-R2★ ` 4451 )
g82-zg-R2 = ZeroGap-★★ {m = r32-d2} {s = g82-Lb2}
                nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                nε-g82-Lb2 (g82-pos! {g82-Lb2} refl)

g82-R2-node : is-just (KnownM? ( r32-d2★ ● g82-R2★ ` 4451 )) ≡ true
g82-R2-node = refl

g82-zm-R2 : zm? (KnownM? ( r32-d2★ ● g82-R2★ ` 4451 )) ≡ true
g82-zm-R2 = zm?-class g82-zg-R2 refl

g82-row-R2 : ( e : KnownM? ( r34-bcs ● ( r32-d2★ ● g82-R2★ ` 4451 )
              ` 4452 ) ≡ nothing ) → ⊥
g82-row-R2 = ●-row★-rn-0 g82-zm-R2

-- THE RULE WITHOUT A NEW REGEX: the (34) family's star under a
--   DIFFERENT pair-free star left — no `per?`, no right verdict, just
--   the body's positive value.
g82-d2★-pos : is-just (posVal (lenSL r34-d2)) ≡ true
g82-d2★-pos = refl

g82-zg-r34 : ZeroGap ( r32-d2★ ● r34-d2★ ` 4453 )
g82-zg-r34 = ZeroGap-★★ {m = r32-d2} {s = r34-d2}
                 nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                 nε-r34-d2 (g82-pos! {r34-d2} g82-d2★-pos)

g82-zm-r34 : zm? (KnownM? ( r32-d2★ ● r34-d2★ ` 4453 )) ≡ true
g82-zm-r34 = zm?-class g82-zg-r34 refl

g82-row-r34 : ( e : KnownM? ( r34-bcs ● ( r32-d2★ ● r34-d2★ ` 4453 )
                ` 4454 ) ≡ nothing ) → ⊥
g82-row-r34 = ●-row★-rn-0 g82-zm-r34

-- THE CLASS OF A COMPOUND RIGHT IS BUILT FROM A FACTOR, not decided at
--   the right itself: `g64-R3 = g64-R3★ ● ( c ● d )`. (81) decided the
--   class at `g64-R3` by `per?`; here the period is TRANSPORTED, and
--   the (64) family's unbounded node gets its zero pair that way.
g82-P-R3★ : Periodic g64-R3★
g82-P-R3★ = per?-witness {s = g64-R3★} refl

g82-R3t : RE
g82-R3t = ( ( $ 'c' ` 3172 ) ● ( $ 'd' ` 3173 ) ` 3174 )

g82-P-R3 : Periodic g64-R3
g82-P-R3 = Periodic-●ˡ {l = g64-R3★} {s = g82-R3t} {loc = 3175} g82-P-R3★

g82-zg-n3-d : ZeroGap g64-n3
g82-zg-n3-d = ZeroGap-★per {m = g64-Lb} {g64-R3} {3189} {3191}
                  (RE.ε∉fst RE.ε∉$) (¬rp-witness (rp? g64-Lb) g81-¬Lb)
                  g82-P-R3

-- A RIGHT THAT IS A CONCATENATION CARRYING A STAR: the class of
--   `r32-S1 = r32-d2★ ● f` comes from its left factor.
g82-zg-cat : ZeroGap ( r32-d2★ ● r32-S1 ` 4421 )
g82-zg-cat = ZeroGap-★per {m = r32-d2} {r32-S1} {1710} {4421}
                 nε-r32-d2 (¬rp-witness (rp? r32-d2) g81-¬r32-d2)
                 (Periodic-●ˡ {l = r32-d2★} {s = r32-f} {loc = 1740}
                    (per?-witness {s = r32-d2★} g81-cls-d2★))

g82-cat-node : is-just (KnownM? ( r32-d2★ ● r32-S1 ` 4421 )) ≡ true
g82-cat-node = refl

g82-zm-cat : zm? (KnownM? ( r32-d2★ ● r32-S1 ` 4421 )) ≡ true
g82-zm-cat = zm?-class g82-zg-cat refl

g82-row-cat : ( e : KnownM? ( r34-bcs ● ( r32-d2★ ● r32-S1 ` 4421 )
                ` 4422 ) ≡ nothing ) → ⊥
g82-row-cat = ●-row★-rn-0 g82-zm-cat

-- MEASURED THE OTHER WAY, and the prediction was WRONG: `(( a b )★ ● d)★`
--   is NOT a blind spot. Its body is PUMPED, and `Sem-side`'s mon
--   clause for that case (`hb-mon-pmp`) decides a side, so `per?`
--   succeeds; the constructed class agrees with the decided one. So the
--   no-side case is narrow — a declined side inside a UNION or a `●`
--   under a star, with the star's own body not reaching 1 — but it is
--   not empty, and the two rights above are it.
g82-Nb : RE
g82-Nb = ( ( ( ( $ 'a' ` 4430 ) ● ( $ 'b' ` 4431 ) ` 4432 )
              * ( RE.ε∉fst RE.ε∉$ ) ` 4433 )
          ● ( $ 'd' ` 4434 ) ` 4435 )

g82-Nb★ : RE
g82-Nb★ = ( g82-Nb * ( RE.ε∉snd RE.ε∉$ ) ` 4436 )

g82-Nb★-side : is-just (Sem-side (lenSL g82-Nb★)) ≡ true
g82-Nb★-side = refl

g82-Nb★-per : is-just (per? g82-Nb★) ≡ true
g82-Nb★-per = refl

g82-Nb★-kind : g80-kind g82-Nb★ ≡ 2
g82-Nb★-kind = refl

g82-P-Nb★ : Periodic g82-Nb★
g82-P-Nb★ = Periodic-★ {m = g82-Nb} {loc = 4436} (RE.ε∉snd RE.ε∉$)
              (g82-pos! {g82-Nb} refl)

-- AND THE CLASS IS DISJOINT FROM A BOUND BY MEANING, not by
--   measurement: (81) measured that no bounded right passes `per?`;
--   `Periodic-¬bdd` is the reason. At the smallest bounded language —
--   one letter — no period exists.
g82-d : RE
g82-d = ( $ 'd' ` 4439 )

g82-d-bdd : Side-bdd (lenSL g82-d)
g82-d-bdd = ( suc zero
            , λ n eq → subst ( λ z → z Nat.≤ suc zero ) eq ≤-refl )

g82-¬d : ¬ Periodic g82-d
g82-¬d D = Periodic-¬bdd {g82-d} D g82-d-bdd

-- THE LIMIT, UNCHANGED AND MEASURED AGAIN: the new premise is the
--   RIGHT, but the rule is still about the NODE. The same no-side star
--   right under a LETTER left — the (32) node `r32-S3` — is outside it:
--   the (63) arm's own verdict is `nothing` (as at (81)'s `g81-arm-S3`).
g82-arm-R2 : ( ks : KGap g82-R2★ )
  → is-just (●-min-★meet-go {s = g82-R2★} {1742} r32-f ks) ≡ false
g82-arm-R2 ks = refl

-- THE SCAN, TWO TABLES, one digit per field, over the fifteen rights
--   the batteries use (plus the two no-side stars built here).
--   `g82-fieldA r = kind · 2 + (per? succeeds)` — as in (81);
--   `g82-fieldB r = (Sem-side produces) · 2 + (bounded)`.
--   order: r32-d2★ r34-d2★ r34-bc★ r34-bcdf★ r32-mb★ g64-R3 g64-R3★
--          g64-R5 g64-R1 r32-FL r34-d2 r34-o r32-S7 Semilinear.mc2
--          g82-R2★
g82-fieldA : ( r : RE ) → ℕ
g82-fieldA r = g80-kind r Nat.* 2 Nat.+ g81-bit (is-just (per? r))

g82-fieldB : ( r : RE ) → ℕ
g82-fieldB r = g81-bit (g82-side? r) Nat.* 2 Nat.+ g81-bit (g82-bnd? r)

g82-cl : ( n : ℕ ) → ℕ
g82-cl n = n Nat.∸ ( n Nat.∸ 9 )

g82-codeA : ℕ
g82-codeA =
    g82-cl (g82-fieldA r32-d2★) Nat.* 100000000000000
  Nat.+ g82-cl (g82-fieldA r34-d2★) Nat.* 10000000000000
  Nat.+ g82-cl (g82-fieldA r34-bc★) Nat.* 1000000000000
  Nat.+ g82-cl (g82-fieldA r34-bcdf★) Nat.* 100000000000
  Nat.+ g82-cl (g82-fieldA r32-mb★) Nat.* 10000000000
  Nat.+ g82-cl (g82-fieldA g64-R3) Nat.* 1000000000
  Nat.+ g82-cl (g82-fieldA g64-R3★) Nat.* 100000000
  Nat.+ g82-cl (g82-fieldA g64-R5) Nat.* 10000000
  Nat.+ g82-cl (g82-fieldA g64-R1) Nat.* 1000000
  Nat.+ g82-cl (g82-fieldA r32-FL) Nat.* 100000
  Nat.+ g82-cl (g82-fieldA r34-d2) Nat.* 10000
  Nat.+ g82-cl (g82-fieldA r34-o) Nat.* 1000
  Nat.+ g82-cl (g82-fieldA r32-S7) Nat.* 100
  Nat.+ g82-cl (g82-fieldA Semilinear.mc2) Nat.* 10
  Nat.+ g82-cl (g82-fieldA g82-R2★)

g82-codeA-val : g82-codeA ≡ 775557752222544
g82-codeA-val = refl

g82-codeB : ℕ
g82-codeB =
    g82-cl (g82-fieldB r32-d2★) Nat.* 100000000000000
  Nat.+ g82-cl (g82-fieldB r34-d2★) Nat.* 10000000000000
  Nat.+ g82-cl (g82-fieldB r34-bc★) Nat.* 1000000000000
  Nat.+ g82-cl (g82-fieldB r34-bcdf★) Nat.* 100000000000
  Nat.+ g82-cl (g82-fieldB r32-mb★) Nat.* 10000000000
  Nat.+ g82-cl (g82-fieldB g64-R3) Nat.* 1000000000
  Nat.+ g82-cl (g82-fieldB g64-R3★) Nat.* 100000000
  Nat.+ g82-cl (g82-fieldB g64-R5) Nat.* 10000000
  Nat.+ g82-cl (g82-fieldB g64-R1) Nat.* 1000000
  Nat.+ g82-cl (g82-fieldB r32-FL) Nat.* 100000
  Nat.+ g82-cl (g82-fieldB r34-d2) Nat.* 10000
  Nat.+ g82-cl (g82-fieldB r34-o) Nat.* 1000
  Nat.+ g82-cl (g82-fieldB r32-S7) Nat.* 100
  Nat.+ g82-cl (g82-fieldB Semilinear.mc2) Nat.* 10
  Nat.+ g82-cl (g82-fieldB g82-R2★)

g82-codeB-val : g82-codeB ≡ 222222223333200
g82-codeB-val = refl

-- READ. Table B: `3` = a side AND a bound (the bounded rights — a side
--   may be a BOUND, which is what `side-form?`'s `inj₂` answers), `2` =
--   a side and unbounded, `0` = NO SIDE and unbounded — and `0` OCCURS,
--   at `Semilinear.mc2` and at `g82-R2★`. `1` (bounded, no side) does
--   not occur among these: every bounded right here gets a side from the
--   engine. So the engine's two bits are not a case split, and the cell
--   the split misses is the one the two rights above cover. Table A: the
--   same two rights read `4` — a record at a ZERO key, and OUT of the
--   class as `per?` decides it. That is the gap this increment closes:
--   out of the test, in the class.
```

```agda
-- ## (83) THE CLASS REFLECTS THROUGH A PAIR-FREE LEFT — THE LIMIT OF
--   (81)/(82) IS A FACT, NOT A MISSING RULE. Both stopped at the same
--   place: the rule needs the left to be a star over a pair-free body,
--   and the stop was measured as a decline of the arm (`g81-arm-S3`,
--   `g82-arm-R2`). What that boundary IS is now a theorem, in two
--   halves. (79)'s `ZeroGap-●ʳ` pads a zero pair past ANY left. The
--   REVERSE holds at a pair-free left (`ZeroGap-●-inv`): MinGap's
--   `inv-NRP-●` reads any ordered pair at the node back as a pair of
--   the RIGHT factor with its gap NOT INCREASED, because the `seq₁`
--   branch would itself be a related pair of the left — so a pair at
--   gap zero reflects to a pair at gap zero. AT A PAIR-FREE LEFT THE
--   CLASS IS EXACTLY THE RIGHT'S.
--   THE CONSEQUENCE FOR THE RESIDUAL: a kind-(iii) right has NO zero
--   pair AT ALL — its test is false, and the test is false exactly when
--   no zero pair exists (`zeroMin?-no`, the negative of (79)'s
--   `zeroMin?-yes`) — so at a pair-free left such a node is PROVABLY outside (79)'s
--   class, and its engine test is provably false (`zeroMin?-no`,
--   `zm?-no`). The arm's decline there is the truth about the language:
--   no extension of the zero-pair construction reaches those nodes, so
--   their row can only be discharged by a rule that PUBLISHES a record
--   (the (80) route), never by a gap-zero pair.

-- NO ZERO PAIR AT A kind-(iii) RIGHT: from its record's own verdict,
--   whose minimum bounds every pair. Three of them: exactly the rights
--   the (81)/(82) rules use as star rights.
g83-¬d2★ : ¬ ZeroGap r32-d2★
g83-¬d2★ = zeroMin?-no (g64-kr r32-d2★ refl) refl

g83-¬r34-d2★ : ¬ ZeroGap r34-d2★
g83-¬r34-d2★ = zeroMin?-no (g64-kr r34-d2★ refl) refl

g83-¬R3★ : ¬ ZeroGap g64-R3★
g83-¬R3★ = zeroMin?-no (g64-kr g64-R3★ refl) refl

-- THE LIMIT NODES, DERIVED OUTSIDE THE CLASS: a letter left, and
--   another letter left over a kind-(iii) right; and a thin
--   right of (80)'s class, whose no-zero-pair is its own. (84) measures
--   these three lefts: all are letters, and all are pair-free.
g83-ltr : RE
g83-ltr = ( $ 'g' ` 4460 )

g83-¬ZG-letter : ¬ ZeroGap ( g83-ltr ● r32-d2★ ` 4461 )
g83-¬ZG-letter zg = g83-¬d2★
                      (ZeroGap-●-inv (¬rp-witness (rp? g83-ltr) refl) zg)

g83-¬ZG-letter2 : ¬ ZeroGap ( r32-f ● g64-R3★ ` 4462 )
g83-¬ZG-letter2 zg = g83-¬R3★
                       (ZeroGap-●-inv (¬rp-witness (rp? r32-f) refl) zg)

g83-rp-o : is-yes? (rp? r34-o) ≡ false
g83-rp-o = refl

g83-¬ZG-cat : ¬ ZeroGap ( r34-o ● r34-d2★ ` 4464 )
g83-¬ZG-cat zg = g83-¬r34-d2★
                   (ZeroGap-●-inv (¬rp-witness (rp? r34-o) g83-rp-o) zg)

g83-¬ZG-thin : ¬ ZeroGap ( r32-f ● r34-d2 ` 4465 )
g83-¬ZG-thin zg = zeroMin?-no (g64-kr r34-d2 refl) refl
                    (ZeroGap-●-inv (¬rp-witness (rp? r32-f) refl) zg)

-- AND THE ENGINE TEST AT THOSE NODES, DERIVED — the (81)/(82) arm
--   declines were measurements; these are consequences of the language.
g83-zm-letter : zm? (KnownM? ( g83-ltr ● r32-d2★ ` 4461 )) ≡ false
g83-zm-letter = zm?-no (KnownM? ( g83-ltr ● r32-d2★ ` 4461 )) g83-¬ZG-letter

g83-zm-letter2 : zm? (KnownM? ( r32-f ● g64-R3★ ` 4462 )) ≡ false
g83-zm-letter2 = zm?-no (KnownM? ( r32-f ● g64-R3★ ` 4462 )) g83-¬ZG-letter2

-- THE OTHER DIRECTION, SO THE BOUNDARY IS NOT "EXOTIC RIGHT": the (82)
--   no-side star HAS a zero pair of its own (its record's minimum is at
--   gap zero), so it is IN the class, and padding puts every node over
--   it in the class too — at ANY left, pair-free or not. The rule's
--   hypothesis is about the RIGHT'S class, and `ZeroGap-●-inv` says
--   nothing more can be true at a pair-free left.
g83-zg-R2★ : ZeroGap g82-R2★
g83-zg-R2★ = zeroMin?-witness (g64-kr g82-R2★ refl) refl

g83-zg-R2-node : ZeroGap ( g83-ltr ● g82-R2★ ` 4466 )
g83-zg-R2-node = ZeroGap-●ʳ g83-zg-R2★

g83-zm-R2-node : zm? (KnownM? ( g83-ltr ● g82-R2★ ` 4466 )) ≡ true
g83-zm-R2-node = zm?-class g83-zg-R2-node refl

-- THE ROUND TRIP, at a pair-free left: padding then reflecting is the
--   class of the right — the equivalence SumDriver states in two
--   lemmas, run at a concrete node.
g83-zg-pad : ZeroGap ( r32-f ● r32-S7 ` 4463 )
g83-zg-pad = ZeroGap-●ʳ g81-zg-S7

g83-zg-back : ZeroGap r32-S7
g83-zg-back = ZeroGap-●-inv (¬rp-witness (rp? r32-f) refl) g83-zg-pad

g83-zm-pad : zm? (KnownM? ( r32-f ● r32-S7 ` 4463 )) ≡ true
g83-zm-pad = zm?-class g83-zg-pad refl

-- THE TABLE THE THEOREM PREDICTS, computed: at ONE pair-free left (a
--   letter), the node's zero test over the rights the earlier blocks
--   use. order: r32-d2★ r34-d2★ g64-R3★ r34-d2 g82-R2★ mc2 r32-S7.
g83-node : ( s : RE ) → RE
g83-node s = ( r32-f ● s ` 4470 )

g83-zmbit : ( s : RE ) → Bool
g83-zmbit s = zm? (KnownM? (g83-node s))

g83-code : ℕ
g83-code =
    g81-bit (g83-zmbit r32-d2★) Nat.* 1000000
  Nat.+ g81-bit (g83-zmbit r34-d2★) Nat.* 100000
  Nat.+ g81-bit (g83-zmbit g64-R3★) Nat.* 10000
  Nat.+ g81-bit (g83-zmbit r34-d2) Nat.* 1000
  Nat.+ g81-bit (g83-zmbit g82-R2★) Nat.* 100
  Nat.+ g81-bit (g83-zmbit Semilinear.mc2) Nat.* 10
  Nat.+ g81-bit (g83-zmbit r32-S7)

-- the leading `1` is a place marker: the seven digits are
--   0 0 0 0 1 1 1. At a LETTER left the node's test is the right's own
--   class, in both directions — kind-(iii) and thin rights give `0`
--   (derived above), and the class rights, INCLUDING the (82) no-side
--   star, give `1` (padding, then `zm?-class`). The left's shape is not
--   the boundary; the right's class is.
g83-code-val : g83-code + 10000000 ≡ 10000111
g83-code-val = refl
```

```agda
-- ## (84) THE PUBLICATION QUESTION (83) LEAVES IS ANSWERED AT A
--   PAIR-FREE LEFT, AND THE VERDICT'S KIND TRAVELS THROUGH SUCH A LEFT.
--   (83) closed the CLASS question at those nodes — no zero-pair rule
--   reaches them — and named what remains: a rule that PUBLISHES a
--   record at a language with no gap-zero pair. Such a rule is the
--   `●` clause's FIRST arm, and it was always there: at a left the
--   engine's `rp?` declines, the node is evaluated as `●-go ¬rl
--   (KnownM? s)` (SumCompose §6, `KnownM?`'s `●` clause), which
--   publishes at EITHER polarity
--   of the right's verdict (`mgp-●ʳ` lifts an `inj₁` record past the
--   left, `inv-NRP-●` composes an `inj₂` verdict). So the right's
--   MINIMUM never enters the computation: the hypothesis is only that
--   its verdict EXISTS. That is `●-row★-¬rp` in SumDriver, and it is
--   exactly the complementary case of `●-row★-rn-0` — that one asks the
--   ZERO TEST and is good at ANY left, this one asks no test and is
--   good only at a pair-free left. Consequence, computed here: the four
--   (83) limit nodes PUBLISH records, their rows are discharged with no
--   zero pair in sight, and the (80) KIND of the right is reproduced at
--   the node digit for digit — through a pair-free left the verdict
--   travels unchanged, kind (iii) included. The `3` digits are the new
--   objects: records whose minimum is POSITIVE, at nodes (83) proved have
--   no gap-zero pair. What the lemma does NOT reach is a left WITH an
--   ordered pair (its hypothesis fails there, measured at `g84-rp-L1`);
--   those nodes are settled by the record-level rules, and the value is
--   measured at `g84-kind-L1`, not derived.

-- THE (83) LEFTS ARE PAIR-FREE, from the engine's own test (`rp?` is
--   complete) — and the test's value, measured: all three are letters.
g84-rp-letter : is-yes? (rp? g83-ltr) ≡ false
g84-rp-letter = refl

g84-rp-f : is-yes? (rp? r32-f) ≡ false
g84-rp-f = refl

g84-rp-o : is-yes? (rp? r34-o) ≡ false
g84-rp-o = refl

g84-¬rp-letter : ¬ RP g83-ltr
g84-¬rp-letter = ¬rp-witness (rp? g83-ltr) g84-rp-letter

g84-¬rp-f : ¬ RP r32-f
g84-¬rp-f = ¬rp-witness (rp? r32-f) g84-rp-f

g84-¬rp-o : ¬ RP r34-o
g84-¬rp-o = ¬rp-witness (rp? r34-o) g84-rp-o

-- THE HYPOTHESIS, measured: the kind-(iii) and thin rights of (83) all
--   carry a verdict. (83) proved the class question is empty at those
--   nodes; it said nothing about their records — this is the half that
--   was missing.
g84-rec-d2★ : is-just (KnownM? r32-d2★) ≡ true
g84-rec-d2★ = refl

g84-rec-R3★ : is-just (KnownM? g64-R3★) ≡ true
g84-rec-R3★ = refl

g84-rec-r34-d2★ : is-just (KnownM? r34-d2★) ≡ true
g84-rec-r34-d2★ = refl

g84-rec-r34-d2 : is-just (KnownM? r34-d2) ≡ true
g84-rec-r34-d2 = refl

-- THE FOUR (83) LIMIT ROWS, DISCHARGED — no zero test, no class, no
--   hypothesis about the left's own record.
g84-row-letter : ( e : KnownM? ( g83-ltr ● r32-d2★ ` 4461 ) ≡ nothing ) → ⊥
g84-row-letter = ●-row★-¬rp g84-¬rp-letter refl

g84-row-letter2 : ( e : KnownM? ( r32-f ● g64-R3★ ` 4462 ) ≡ nothing ) → ⊥
g84-row-letter2 = ●-row★-¬rp g84-¬rp-f refl

g84-row-cat : ( e : KnownM? ( r34-o ● r34-d2★ ` 4464 ) ≡ nothing ) → ⊥
g84-row-cat = ●-row★-¬rp g84-¬rp-o refl

g84-row-thin : ( e : KnownM? ( r32-f ● r34-d2 ` 4465 ) ≡ nothing ) → ⊥
g84-row-thin = ●-row★-¬rp g84-¬rp-f refl

-- AND THE RECORDS THEMSELVES, computed at the four nodes. Read with
--   (83), which at 4461 and 4462 derives the engine's zero test FALSE
--   (`g83-zm-letter`, `g83-zm-letter2`) and at 4464 derives the node
--   OUTSIDE the class (`g83-¬ZG-cat`): the engine holds a record at
--   those nodes AND its minimum is POSITIVE. That is the object (83)
--   said no zero-pair rule could ever produce. The fourth node,
--   `r32-f ● r34-d2`, is the kind-(i) case — the table below gives the
--   digit `1` on both sides of it, and the pair-freeness that decides
--   that digit is derived a few lines further down.
g84-rec-node-letter : is-just (KnownM? ( g83-ltr ● r32-d2★ ` 4461 )) ≡ true
g84-rec-node-letter = refl

g84-rec-node-R3 : is-just (KnownM? ( r32-f ● g64-R3★ ` 4462 )) ≡ true
g84-rec-node-R3 = refl

g84-rec-node-cat : is-just (KnownM? ( r34-o ● r34-d2★ ` 4464 )) ≡ true
g84-rec-node-cat = refl

g84-rec-node-thin : is-just (KnownM? ( r32-f ● r34-d2 ` 4465 )) ≡ true
g84-rec-node-thin = refl

-- THE KIND TABLE, one digit per field, at the (83) nodes: the left is
--   the pair-free `r32-f`, the rights are (83)'s seven, in (83)'s order.
--   Same digits on both sides — 3 3 3 1 2 2 2 — so through a pair-free
--   left the (80) classification is PRESERVED, including the positive
--   minimum. (83) computed the CLASS bit at these nodes; here the whole
--   verdict, not just the class, is what travels.
g84-codeR : ℕ
g84-codeR =
    g80-kind r32-d2★ Nat.* 1000000
  Nat.+ g80-kind r34-d2★ Nat.* 100000
  Nat.+ g80-kind g64-R3★ Nat.* 10000
  Nat.+ g80-kind r34-d2 Nat.* 1000
  Nat.+ g80-kind g82-R2★ Nat.* 100
  Nat.+ g80-kind Semilinear.mc2 Nat.* 10
  Nat.+ g80-kind r32-S7

g84-codeN : ℕ
g84-codeN =
    g80-kind (g83-node r32-d2★) Nat.* 1000000
  Nat.+ g80-kind (g83-node r34-d2★) Nat.* 100000
  Nat.+ g80-kind (g83-node g64-R3★) Nat.* 10000
  Nat.+ g80-kind (g83-node r34-d2) Nat.* 1000
  Nat.+ g80-kind (g83-node g82-R2★) Nat.* 100
  Nat.+ g80-kind (g83-node Semilinear.mc2) Nat.* 10
  Nat.+ g80-kind (g83-node r32-S7)

g84-codeR-val : g84-codeR ≡ 3331222
g84-codeR-val = refl

g84-codeN-val : g84-codeN ≡ 3331222
g84-codeN-val = refl

-- THE KIND-(i) HALF, DERIVED rather than measured: pair-freeness itself
--   composes through a `●` — Descend's `inv-●-der`, read by its own
--   `RP-●¬`, sends any ordered pair of the node to a pair of one of the
--   two factors, so two pair-free factors give a pair-free node. That is
--   why the `1` digit above is not an accident of the scan.
g84-¬rp-node : ¬ RP ( r32-f ● r34-o ` 4480 )
g84-¬rp-node p = RP-●¬ p g84-¬rp-f g84-¬rp-o

-- THE LIMIT OF THE LEMMA, MEASURED: at a left WITH an ordered pair the
--   hypothesis fails, and nothing above applies. The node is settled
--   anyway, with a POSITIVE minimum — which arm answers there is not
--   read in this battery — so this is not a counterexample to the row:
--   it is the case the lemma does not speak about, and it is what
--   `Row★-core-free` keeps being asked at.
g84-rp-L1 : is-yes? (rp? r32-L1) ≡ true
g84-rp-L1 = refl

g84-kind-L1 : g80-kind ( r32-L1 ● r32-d2★ ` 4481 ) ≡ 3
g84-kind-L1 = refl
```

```agda
-- ## (85) AT A RELATED LEFT THE CLASS IS NOT A FACTOR PROPERTY, AND
--   THE COMPENSATION IS A RULE. (83) proved the REFLECTION: at a
--   PAIR-FREE left a node is in (79)'s class exactly when its right
--   is. Its hypothesis is not decoration — `inv-NRP-●` reads a node
--   pair back as a pair OF THE RIGHT because the other branch of the
--   order derivation would be a related pair of the LEFT. This block
--   is what happens when that branch is OPEN: a node whose left is
--   RELATED, whose right has NO ordered pair at all, and which is
--   NONETHELESS in the class. Neither factor is (`g85-¬zg-l`: the
--   left's own minimum sits at gap 1, kind (iii); `g85-¬zg-s`: the
--   right has no pair to test, kind (i)) — so no factor carries a
--   zero pair — and all three regexes are STAR-FREE (`g85-sf-*`), so
--   no star rule of (79)/(81)/(82) is anywhere near this node and the
--   engine's search there is the COMPLETE enumeration of a finite
--   tree-pair space. The class bit at the node is (ii): the engine
--   sees the zero pair too (`g85-zm-n`), and the left's positive
--   minimum is the number of the pair written below (`g85-min-l`).
--   THE MECHANISM is exactly the branch `seq₁` leaves open:
--   `GreedyOrder.seq₁` orders the LEFT components and puts NO
--   condition on the right ones, so a left pair at gap g reaches the
--   node at gap (left gap) + (first right tree) ∸ (second right tree).
--   Here the two node trees are 2+1 and 1+2, so the gap is 0. That is
--   not an accident of this example, it
--   is a rule: MinGap `nrp-●ˡ-fit`/`gap-●ˡ-fit` and the class rule
--   `SumDriver ZeroGap-●-fit` — the MGP twin of the long-gap fit rule
--   `dgp-●-fit` (SumCompose §6), and the first class rule of this
--   criterion that reads a PAIR OF THE LEFT (the DGP side has had its
--   twin since §6). `g85-fit` runs
--   it at this node and `g85-fit-pair` checks that the pair it builds
--   IS the one written by hand above, tree for tree. Read against (83):
--   the branch `¬ RP l` rules out is exactly the branch that can CARRY
--   a gap, so at a related left the node's class is neither the left's
--   nor the right's.

-- LEFT: ` ( (b●b) + b ) ` — star-free, RELATED (`g85-rp-l`), and its
--   one ordered pair sits at gap 1: a tree of length 2 (the `b●b`
--   branch) beating a tree of length 1 (the `b` branch).
g85-bb : RE
g85-bb = ( ( $ 'b' ` 4490 ) ● ( $ 'b' ` 4491 ) ` 4492 )

g85-l : RE
g85-l = ( g85-bb + ( $ 'b' ` 4493 ) ` 4494 )

-- RIGHT: ` ( d + (d●d) ) ` — star-free and PAIR-FREE: `choice-lr`
--   puts the SHORT tree first and `NRP` asks the second tree to be no
--   longer than the first, so the two trees it has (lengths 1 and 2)
--   are no ordered pair of it at all.
g85-dd : RE
g85-dd = ( ( $ 'd' ` 4496 ) ● ( $ 'd' ` 4497 ) ` 4498 )

g85-s : RE
g85-s = ( ( $ 'd' ` 4495 ) + g85-dd ` 4499 )

g85-n : RE
g85-n = ( g85-l ● g85-s ` 4500 )

-- the left's pair: lengths 2 and 1
g85-t1 : U g85-bb
g85-t1 = PairU {l = ( $ 'b' ` 4490 )} {r = ( $ 'b' ` 4491 )} {loc = 4492}
           (LetterU 'b') (LetterU 'b')

g85-u₁ : U g85-l
g85-u₁ = LeftU {l = g85-bb} {r = ( $ 'b' ` 4493 )} {loc = 4494} g85-t1

g85-v₁ : U g85-l
g85-v₁ = RightU {l = g85-bb} {r = ( $ 'b' ` 4493 )} {loc = 4494}
           (LetterU 'b')

-- two trees of the right: lengths 1 and 2 — NOT an ordered pair of the
--   right, only two trees of it
g85-u₂ : U g85-s
g85-u₂ = LeftU {l = ( $ 'd' ` 4495 )} {r = g85-dd} {loc = 4499}
           (LetterU 'd')

g85-v₂ : U g85-s
g85-v₂ = RightU {l = ( $ 'd' ` 4495 )} {r = g85-dd} {loc = 4499}
           (PairU {l = ( $ 'd' ` 4496 )} {r = ( $ 'd' ` 4497 )} {loc = 4498}
              (LetterU 'd') (LetterU 'd'))

-- the NODE pair: a `seq₁`-lift of the left's ordered pair at right
--   components that are DIFFERENT — `seq₁` asks nothing of them, and
--   the ∸1 they contribute cancels the left's gap, so both node trees
--   have length 3.
g85-u : U g85-n
g85-u = PairU {l = g85-l} {r = g85-s} {loc = 4500} g85-u₁ g85-u₂

g85-v : U g85-n
g85-v = PairU {l = g85-l} {r = g85-s} {loc = 4500} g85-v₁ g85-v₂

g85-der : g85-n ⊢ g85-u >ᵍ g85-v
g85-der
    = GreedyOrder.sub
      (GreedyOrder.seq₁ {l = g85-l} {r = g85-s} {loc = 4500}
        {v₁ = g85-u₁} {v₁' = g85-v₁} {v₂ = g85-u₂} {v₂' = g85-v₂}
        (GreedyOrder.sub
          (GreedyOrder.choice-lr {l = g85-bb} {r = ( $ 'b' ` 4493 )}
             {loc = 4494} {v₁ = g85-t1} {v₂ = (LetterU 'b')})))

g85-le : List.length (proj₁ (flat g85-v))
         Nat.≤ List.length (proj₁ (flat g85-u))
g85-le = ≤-refl

g85-pair : NRP g85-n
g85-pair = g85-u , ( g85-v , ( g85-der , g85-le ) )

-- THE NODE IS IN THE CLASS, by hand and by the engine: kind (ii), the
--   zero test true.
g85-zg : ZeroGap g85-n
g85-zg = g85-pair , refl

g85-rec-n : is-just (KnownM? g85-n) ≡ true
g85-rec-n = refl

g85-zm-n : zm? (KnownM? g85-n) ≡ true
g85-zm-n = refl

g85-kind-n : g80-kind g85-n ≡ 2
g85-kind-n = refl

-- NEITHER FACTOR IS. The left's verdict is kind (iii) — a pair exists
--   and its minimum is POSITIVE — and the negative test is the
--   negative of the class (`zeroMin?-no`).
g85-rec-l : is-just (KnownM? g85-l) ≡ true
g85-rec-l = refl

g85-zm-l : zm? (KnownM? g85-l) ≡ false
g85-zm-l = refl

g85-kind-l : g80-kind g85-l ≡ 3
g85-kind-l = refl

g85-¬zg-l : ¬ ZeroGap g85-l
g85-¬zg-l = zeroMin?-no (g64-kr g85-l refl) refl

-- The right is out the other way: no ordered pair, the EMPTY verdict,
--   kind (i).
g85-rec-s : is-just (KnownM? g85-s) ≡ true
g85-rec-s = refl

g85-kind-s : g80-kind g85-s ≡ 1
g85-kind-s = refl

g85-¬zg-s : ¬ ZeroGap g85-s
g85-¬zg-s = zeroMin?-no (g64-kr g85-s refl) refl

-- AND NOTHING ELSE IS TRUE ABOUT THIS NODE EITHER: the left is RELATED,
--   so (83)'s reflection does not apply to it — and as a statement
--   about FACTORS that reflection is simply FALSE, which is what the
--   four items above measure. All three regexes are star-free, so no
--   star rule of (79)/(81)/(82) is involved and the node's own search
--   is the complete finite one.
g85-rp-l : is-yes? (rp? g85-l) ≡ true
g85-rp-l = refl

g85-sf-l : is-yes? (sf? g85-l) ≡ true
g85-sf-l = refl

g85-sf-s : is-yes? (sf? g85-s) ≡ true
g85-sf-s = refl

g85-sf-n : is-yes? (sf? g85-n) ≡ true
g85-sf-n = refl
```

```agda
-- THE COMPENSATION, AS A RULE. The arithmetic of the node pair, read
--   off the trees: the left's pair is at gap 1 and the two right trees
--   differ by 1, and `ZeroGap-●-fit` asks for exactly that equation.
g85-nrp-l : NRP g85-l
g85-nrp-l = g85-u₁ , ( g85-v₁
  , ( GreedyOrder.sub
      (GreedyOrder.choice-lr {l = g85-bb} {r = ( $ 'b' ` 4493 )}
         {loc = 4494} {v₁ = g85-t1} {v₂ = (LetterU 'b')})
    , s≤s z≤n ) )

g85-gap-l : gapP g85-l ( proj₁ g85-nrp-l , proj₁ (proj₂ g85-nrp-l) )
            ≡ 1
g85-gap-l = refl

-- AND THE NUMBER IS THE ENGINE'S OWN: the minimum it publishes at the
--   left is 1. This regex has TWO trees, so the pair written above is
--   its only ordered pair, and the exact search at a star-free regex
--   agrees with it.
g85-mgp-l : MGP g85-l
g85-mgp-l with g64-kr g85-l refl
... | inj₁ m = m
... | inj₂ ¬m = ⊥-elim (¬m g85-nrp-l)

g85-min-l : keyN { g85-l } (proj₁ g85-mgp-l) ≡ 1
g85-min-l = refl

g85-len-u₂ : List.length (proj₁ (flat g85-u₂)) ≡ 1
g85-len-u₂ = refl

g85-len-v₂ : List.length (proj₁ (flat g85-v₂)) ≡ 2
g85-len-v₂ = refl

-- THE NODE'S ZERO PAIR, DERIVED from the left's PAIR (not its minimum,
--   which is not in the class) and the right's TWO TREES (which are not
--   an ordered pair of the right). This is the rule; the node above is
--   its instance.
g85-fit : ZeroGap g85-n
g85-fit = ZeroGap-●-fit g85-nrp-l g85-u₂ g85-v₂ refl

-- AND THE PAIR IT BUILDS IS THE ONE WRITTEN BY HAND above: the fit is
--   not a different witness, it is this one, produced by the rule.
g85-fit-pair : proj₁ (proj₁ g85-fit) ≡ g85-u
g85-fit-pair = refl
```

```agda
-- THE (84) LIMIT NOTE, READ AT LAST. (84) measured that the node
--   `r32-L1 ● r32-d2★ ` 4481` under the RELATED left `r32-L1` publishes
--   with a POSITIVE minimum, and said "which arm answers there is not
--   read in this battery". It is read here, and so is the bridge, which
--   is what `Row★-core-free` asks about.
--   (i) The bridge PUBLISHES at that node — measured (`g85-rn`) and
--   DERIVED (`g85-rn-L1`, through the §6.2-sexies DIST law
--   `●-min-★rn-sum-pub`: the left is a `+`, its two legs are pair-free
--   regexes over a star, and there `mgp-●ʳ` publishes, which is the
--   `hrec` hypothesis of that law). So the row's `h` is FALSE at that
--   node (`g85-free`) and the row itself is discharged (`g85-row-L1`).
--   (ii) The nine-rule picture at the node is `479`: EVERY arm of the
--   record-level chain declines — both zero tests (the two minima are
--   POSITIVE: kind 3 at the node, and kind 3 at both legs), the
--   exact-distance block, the (63) criterion arm, and all four star
--   scans — and ONE arm answers: `●-min-pair-go`, the §6.3 PAIR-SET
--   pool. That is the rule (84) left unnamed, and it is a publisher, not
--   a zero-pair rule: (83) proved this node's language has no gap-zero
--   pair, and the (84) reading of the row as a publication question
--   holds.

g85-ksr : KGap r32-d2★
g85-ksr = g64-kr r32-d2★ refl

g85-rpL1 : RP r32-L1
g85-rpL1 = g64-rp✓ r32-L1 g84-rp-L1

g85-w : KGap ( r32-L1 ● r32-d2★ ` 4481 )
g85-w = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4481} r32-L1
                                (just g85-ksr)) refl

g85-eq : ●-min-★rn-go {s = r32-d2★} {4481} r32-L1 (just g85-ksr)
         ≡ just g85-w
g85-eq = refl

g85-rn : is-just (●-min-★rn-go {s = r32-d2★} {4481} r32-L1
                  (just g85-ksr)) ≡ true
g85-rn = ●-min-★rn-witness r32-L1 (just g85-ksr) g85-w g85-eq

g85-free : ( e : ●-min-★rn-go {s = r32-d2★} {4481} r32-L1
               (just g85-ksr) ≡ nothing ) → ⊥
g85-free e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g85-rn))

-- THE (84) ROW, DISCHARGED — the first row of this battery at a left
--   WITH an ordered pair.
g85-rec-L1 : is-just (KnownM? ( r32-L1 ● r32-d2★ ` 4481 )) ≡ true
g85-rec-L1 = refl

g85-row-L1 : ( e : KnownM? ( r32-L1 ● r32-d2★ ` 4481 ) ≡ nothing ) → ⊥
g85-row-L1 e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g85-rec-L1))

-- THE ARMS, ONE DIGIT EACH: the pair pool (bit 5) is the only clear
--   one; every other arm, including both zero tests, declines.
g85-mask-L1 : ℕ
g85-mask-L1 = g64-pic r32-L1 r32-d2★ 4481 g85-ksr g85-rpL1

g85-mask-L1-is : g85-mask-L1 ≡ 479
g85-mask-L1-is = refl

g85-kind-leg1 : g80-kind ( r32-b2 ● r32-d2★ ` 4481 ) ≡ 3
g85-kind-leg1 = refl

g85-kind-leg2 : g80-kind ( r32-b ● r32-d2★ ` 4482 ) ≡ 3
g85-kind-leg2 = refl

-- THE DERIVATION OF THE PUBLICATION, from the legs: a pair-free regex
--   over a star publishes by the MIN rule at ANY location, so the DIST
--   law's record hypothesis holds at both legs and the bridge cannot
--   decline at their `+`.
g85-mgp-r : MGP r32-d2★
g85-mgp-r = g64-just-↓ (mgpZ? r32-d2★) refl

g85-¬rp-b2 : ¬ RP r32-b2
g85-¬rp-b2 = ¬rp-witness (rp? r32-b2) refl

g85-¬rp-b : ¬ RP r32-b
g85-¬rp-b = ¬rp-witness (rp? r32-b) refl

g85-kl : KGap ( r32-b2 ● r32-d2★ ` 4481 )
g85-kl = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4481} r32-b2
                                 (just g85-ksr)) refl

g85-kz : KGap ( r32-b ● r32-d2★ ` 4482 )
g85-kz = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4482} r32-b
                                 (just g85-ksr)) refl

g85-hrec : MGP ( r32-b2 ● r32-d2★ ` 4481 )
           Sum.⊎ MGP ( r32-b ● r32-d2★ ` 4482 )
g85-hrec = inj₁ (mgp-●ʳ {l = r32-b2} {s = r32-d2★} {4481}
                     g85-¬rp-b2 g85-mgp-r)

g85-rn-L1 : is-just (●-min-★rn-go {s = r32-d2★} {4481} r32-L1
                     (just g85-ksr)) ≡ true
g85-rn-L1 = ●-min-★rn-sum-pub r32-b2 r32-b 1720 (just g85-ksr)
              g85-rpL1 refl g85-kl refl g85-kz refl g85-hrec
```

```agda
-- ## (86) THE BRIDGE AT A PAIR-FREE LEFT IS A LAW: NO MEASUREMENT AT
--   THE LEGS IS NEEDED, ONLY THE ABSENCE OF THEIR PAIRS. Every bridge
--   law so far is HYPOTHESIS-INDEXED: `●-min-★rn-sum` takes the fold
--   result as a bit, (75) replaced it with RECORD data at the legs
--   (`●-min-★rn-sum-pub`), (76) with PAIR data (`●-min-★rn-sum-pair`).
--   `SumDriver` now proves `●-min-★rn-go-¬rp`: over a left that
--   carries NO ordered pair the bridge forwards the right's OWN
--   minimum through `mgp-●ʳ`/`mgp-inv-assoc` and publishes it - at
--   EVERY location, for EVERY right status with a minimum. The
--   induction has no `+` or `*` case because there is none to make:
--   `rp?` answers `yes` at every `+` (cross pair) and every `*`
--   (star-cons-nil pair), and the two clauses are closed by exactly
--   those witnesses. The battery below reads the (84) family's left
--   as CLASS data instead of record data, and runs the unmetered
--   half of the law - a `●`-chain of two pair-free factors - at a
--   NEW location.

-- THE (84) NODE, DERIVED FROM CLASS DATA. `r32-L1 = r32-b2 + r32-b`
--   IS related - always: the cross pair is its pair, `rp?` answers
--   `yes` at EVERY `+` (`g86-rp-L1`); but (85) measured that its two
--   LEGS carry NO ordered pair (`g85-¬rp-b2`, `g85-¬rp-b`). That is
--   exactly the hypothesis of `●-min-★rn-go-+¬rp`, and its conclusion
--   is the (84) publication bit `g85-rn` - the SAME fact, with the
--   records `g85-kl`/`g85-kz`/`g85-hrec` of the (75) law REPLACED by
--   the absence of pairs. A star left is related the same way
--   (`g86-rp-d2★`): the law's hypothesis NEVER holds there, which is
--   why the proof's star and `+` clauses are refuted, not run.
g86-rp-L1 : is-yes? (rp? r32-L1) ≡ true
g86-rp-L1 = refl

g86-rp-d2★ : is-yes? (rp? r32-d2★) ≡ true
g86-rp-d2★ = refl

g86-rn-L1 : is-just (●-min-★rn-go {s = r32-d2★} {4481} r32-L1
                     (just g85-ksr)) ≡ true
g86-rn-L1 = ●-min-★rn-go-+¬rp {s = r32-d2★} {4481} r32-b2 r32-b 1720
              g85-ksr g85-mgp-r g85-¬rp-b2 g85-¬rp-b

-- and the `nothing` hypothesis, REFUTED at the (84) node by the class
--   rule directly (`Row★-core-free`'s `h` cannot hold here):
g86-free-L1 : ( e : ●-min-★rn-go {s = r32-d2★} {4481} r32-L1
                 (just g85-ksr) ≡ nothing ) → ⊥
g86-free-L1 e = ⊥-elim (●-row★-rn-+ {s = r32-d2★} {4481} r32-b2 r32-b
                                  1720 g85-ksr g85-mgp-r g85-¬rp-b2
                                  g85-¬rp-b e)

-- THE UNMETERED CLASS: a left whose OWN structure carries no pair -
--   the `●` of two pair-free factors, at a fresh location. The
--   machine agrees: `rp? (x ● y)` runs the factors' decisions and
--   answers `no`, so `¬ RP g86-l2` is read off, not assumed.
g86-l2 : RE
g86-l2 = ( r32-b2 ● r32-b ` 1721 )

g86-¬rp-l2 : ¬ RP g86-l2
g86-¬rp-l2 = ¬rp-witness (rp? g86-l2) refl

-- THE NEW NODE: this left under the same star right. The FULL
--   machine publishes end-to-end (`g86-kr` - at a derivation-free
--   left the `●-go` clause composes the star's own status), and the
--   BRIDGE publishes by the law with NO measurement at all:
g86-kr : is-just (KnownM? ( g86-l2 ● r32-d2★ ` 4483 )) ≡ true
g86-kr = refl

g86-rn : is-just (●-min-★rn-go {s = r32-d2★} {4483} g86-l2
                  (just g85-ksr)) ≡ true
g86-rn = ●-min-★rn-go-¬rp-pub {s = r32-d2★} {4483} g86-l2 g85-ksr
           g85-mgp-r g86-¬rp-l2

-- the machine's OWN value at the bridge call - it does not merely
--   publish, it publishes a RECORD with a POSITIVE minimum (the
--   star's own minimum is positive, and the law's witness is built
--   from it):
g86-w : KGap ( g86-l2 ● r32-d2★ ` 4483 )
g86-w = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4483} g86-l2
                                 (just g85-ksr)) refl

g86-eq : ●-min-★rn-go {s = r32-d2★} {4483} g86-l2 (just g85-ksr)
         ≡ just g86-w
g86-eq = refl

g86-kind : g80-kind ( g86-l2 ● r32-d2★ ` 4483 ) ≡ 3
g86-kind = refl

-- THE LAW IS WITNESS-EQUAL AT THIS NODE: the record the induction
--   BUILDS (`mgp-●ʳ` twice and `mgp-inv-assoc` twice over the
--   star's own minimum) IS the record the bridge prints.
g86-mq : MGP ( g86-l2 ● r32-d2★ ` 4483 )
g86-mq = proj₁ (●-min-★rn-go-¬rp {s = r32-d2★} {4483} g86-l2 g85-ksr
                    g85-mgp-r g86-¬rp-l2)

g86-agree : ●-min-★rn-go {s = r32-d2★} {4483} g86-l2 (just g85-ksr)
            ≡ just (inj₁ g86-mq)
g86-agree = proj₂ (●-min-★rn-go-¬rp {s = r32-d2★} {4483} g86-l2
                                 g85-ksr g85-mgp-r g86-¬rp-l2)

-- WHAT REMAINS OPEN, SHRUNKEN. `Row★-core-free` asked whether the
--   bridge declines ANYWHERE. It cannot at a pair-free left, and it
--   cannot at a `+`-rooted left with pair-free legs - both classes
--   are now laws. The remaining class is a left related THROUGH ITS
--   OWN STRUCTURE: a `●` with a related factor, or a `+` with a
--   related leg. No node in ANY battery declines there either; the
--   general law for those lefts is still the open question.
```

```agda
-- ## (87) THE (85) FIT IS ALREADY RUNNING: THE BRIDGE'S BASE CLAUSE
--   IS THE PLAIN CHAIN, AND AT BOTH ENDS OF THE FAMILY THE CHAIN
--   PRINTS THE FIT PAIR. (85) left `ZeroGap-●-fit` as theory: the
--   rule that balances a left pair against two right trees. (87)
--   measures where that PAIR already comes from: the bridge's base
--   clause (a left that is no longer `●` or `+`) is the plain record
--   chain `●-goM-r0` run with the left's status DON'T-KNOW - that is
--   the clause verbatim, and spelled at an instance it is a `refl`
--   (`g87-base-i`). MEASURED MECHANISM NOTE: the GENERAL form of that
--   equation - with an ARBITRARY pair-witness for the chain - is
--   FALSE: at the auxiliary-function level the chain reads its witness
--   and the two sides differ (`UnequalTerms` in the probe). Only the
--   witness `rp?` itself builds makes the two sides one value.
--   STAR OVER STAR (`g87-star-n`): the chain does NOT decline - the
--   exact-distance arm of `●-goM-d` runs the FIT (the left's pair at
--   gap 2 against right trees at length difference 2, a `seq₁`-swap
--   pair at gap 0) - the bridge publishes, its record has key 0
--   (`g87-min`), and the full machine agrees at the node: kind (ii),
--   the zero test true (`g87-kind ≡ 2`). The (85) CLASS, at a
--   star-containing node, found by the engine, not by hand.
--   THE (85) NODE ITSELF (`g85-n`), through the BRIDGE - not the
--   full search: the left is a `+`, its legs are pair-free, their
--   verdicts are EMPTY (the (85) right), and the (76) fold publishes
--   on that PAIR data. The record the bridge prints has key 0
--   (`g87-min85`) and its pair is the hand-written node pair
--   (`g87-fit-run`) - the very one the fit rule builds
--   (`g87-fit-same`). So the fit's OUTPUT is produced today by two
--   arms: `●-dist` at a bare related left, the §6.2-sexies fold at a
--   `+` root. What remains open for the RULE is only its own wiring
--   as a search arm, and its added value is limited to shapes those
--   arms miss.
--   `Row★-core-free`: NO counterexample either time - the bridge
--   declines at NEITHER node (`g87-h✗`, `g87-h85✗`). What (87) does
--   change is the SHAPE of the question at base-clause lefts: by the
--   equation above, the bridge declining there IS the plain chain
--   declining with a don't-know status - the bridge adds nothing, as
--   its own code comment says; it exists for the recursion.

-- (A) THE BASE CLAUSE, SPELLED OUT. The star's own pair, the one
--   `rp?` builds, and the equation: bridge = chain.
g87-rp-d2★ : RP r32-d2★
g87-rp-d2★ = ( ListU {r = r32-d2} {nε-r32-d2} {loc = 1710}
                 (anyTree r32-d2 ∷ [])
               , ( ListU {r = r32-d2} {nε-r32-d2} {loc = 1710} []
                 , GreedyOrder.sub (GreedyOrder.star-cons-nil
                     {r32-d2} {1710} {nε-r32-d2} {anyTree r32-d2} {[]}) ) )

g87-star-n : RE
g87-star-n = ( r32-d2★ ● r32-d2★ ` 4510 )

g87-base-i : ●-min-★rn-go {s = r32-d2★} {4510} r32-d2★ (just g85-ksr)
             ≡ ●-goM-r0 {l = r32-d2★} {s = r32-d2★} {4510} nothing
                 (just g85-ksr) g87-rp-d2★
g87-base-i = refl

-- (B) THE NODE PUBLISHES A ZERO RECORD, BY THE BRIDGE. The pair the
--   chain found, written by hand for the absurd branches: the
--   `seq₁`-SWAP of the star's own pair across the two factors, both
--   node trees at length 2.
g87-nt1 : U r32-d2★
g87-nt1 = ListU {r = r32-d2} {nε-r32-d2} {loc = 1710}
            ( PairU {l = r32-d} {r = r32-d} {loc = 1707}
                (LetterU 'd') (LetterU 'd') ∷ [])

g87-nt0 : U r32-d2★
g87-nt0 = ListU {r = r32-d2} {nε-r32-d2} {loc = 1710} []

g87-nu : U g87-star-n
g87-nu = PairU {l = r32-d2★} {r = r32-d2★} {loc = 4510} g87-nt1 g87-nt0

g87-nv : U g87-star-n
g87-nv = PairU {l = r32-d2★} {r = r32-d2★} {loc = 4510} g87-nt0 g87-nt1

g87-nd : g87-star-n ⊢ g87-nu >ᵍ g87-nv
g87-nd = GreedyOrder.sub
         (GreedyOrder.seq₁ {l = r32-d2★} {r = r32-d2★} {loc = 4510}
           {v₁ = g87-nt1} {v₁' = g87-nt0} {v₂ = g87-nt0} {v₂' = g87-nt1}
           (GreedyOrder.sub (GreedyOrder.star-cons-nil
              {r32-d2} {1710} {nε-r32-d2}
              {PairU {l = r32-d} {r = r32-d} {loc = 1707}
                  (LetterU 'd') (LetterU 'd')} {[]})))

g87-nrp : NRP g87-star-n
g87-nrp = g87-nu , ( g87-nv , ( g87-nd , ≤-refl ) )

g87-w : KGap g87-star-n
g87-w = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4510} r32-d2★
                                 (just g85-ksr)) refl

g87-eq : ●-min-★rn-go {s = r32-d2★} {4510} r32-d2★ (just g85-ksr)
         ≡ just g87-w
g87-eq = refl

g87-rec : MGP g87-star-n
g87-rec with g87-w
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g87-nrp)

g87-min : keyN { g87-star-n } (proj₁ g87-rec) ≡ 0
g87-min = refl

-- and the FULL machine at the node: the class is real, not an
--   artifact of the don't-know chain.
g87-kind : g80-kind g87-star-n ≡ 2
g87-kind = refl

-- the `nothing` hypothesis, REFUTED at the node (the shape
--   `Row★-core-free`'s `h` would need):
g87-h✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4510} r32-d2★
             (just g85-ksr) ≡ nothing ) → ⊥
g87-h✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e
                          (subst (λ z → is-just z ≡ true) g87-eq refl)))

-- (C) THE (85) NODE THROUGH THE BRIDGE.
g87-ks-s : KGap g85-s
g87-ks-s = g64-kr g85-s refl

g87-w85 : KGap g85-n
g87-w85 = g64-just-↓ (●-min-★rn-go {s = g85-s} {4500} g85-l
                                   (just g87-ks-s)) refl

g87-eq85 : ●-min-★rn-go {s = g85-s} {4500} g85-l (just g87-ks-s)
           ≡ just g87-w85
g87-eq85 = refl

g87-rec85 : MGP g85-n
g87-rec85 with g87-w85
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g85-pair)

g87-min85 : keyN { g85-n } (proj₁ g87-rec85) ≡ 0
g87-min85 = refl

-- THE WITNESS IDENTITY: the pair the bridge prints IS (85)'s hand
--   pair - and it is what the fit RULE builds, so engine, rule and
--   hand all agree at this node.
g87-fit-run : proj₁ (proj₁ g87-rec85) ≡ g85-u
g87-fit-run = refl

g87-fit-same : proj₁ (proj₁ g85-fit) ≡ proj₁ (proj₁ g87-rec85)
g87-fit-same = refl

g87-h85✗ : ( e : ●-min-★rn-go {s = g85-s} {4500} g85-l
              (just g87-ks-s) ≡ nothing ) → ⊥
g87-h85✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e
                           (subst (λ z → is-just z ≡ true) g87-eq85
                              refl)))
```

```agda
-- ## (88) THE RESIDUAL CELL INSTANCE BY INSTANCE: WHAT THE EXISTING
--   LAWS ALREADY DERIVE, AND WHAT ONLY THE MACHINE ANSWERS. The cell
--   `Row★-core-free` was narrowed by (86) to lefts RELATED THROUGH
--   THEIR OWN STRUCTURE and by (87) to the plain don't-know chain at
--   base-clause lefts. Here the shapes inside that cell are run one
--   by one. THREE PUBLISH BY DERIVATION: the (86) `●`-helper needs
--   NOTHING but two leg equations, so its bit form
--   `●-min-★rn-go-●-pub` composes a computed star-base record (87's)
--   with the (86) law at a letter - a `●`-chain over a star beyond a
--   letter left publishes with NO measurement (`g88-rn-a`); a `+`
--   root with a STAR leg publishes through (75)'s record law, which
--   asks for leg RECORDS, not pair-freeness (`g88-rn-c`); and at a
--   STAR left over a bounded right whose minimum is POSITIVE the
--   §6.2 scan answers at right AND node (`g88-mb-pos`,
--   `g88-mbN-pos`) - a kind-(iii) node with a star left, the full
--   machine agreeing (`g88-kind-mb`). ONE publishes by MEASUREMENT
--   only: the same chain with the star at the FAR LEFT - its star
--   leg reads the record the recursion just produced, and projected
--   Σ-records do not force, so no composition law covers it
--   (`g88-bit-b`). At every instance the `nothing` hypothesis of the
--   open law is REFUTED.

-- (A) ` ( b ● (d2★) ) ● (d2★) `: DERIVED, end to end. The far-right
--   chain value is (87)'s record at its OWN node (`g87-star-n`, loc
--   4510); (86)'s law forwards it through the letter at 4541; the
--   `●`-bit law composes the two. Nothing is measured here.
g88-2a : RE
g88-2a = ( r32-b ● r32-d2★ ` 4541 )

g88-2n : RE
g88-2n = ( g88-2a ● r32-d2★ ` 4510 )

g88-rn-a : is-just (●-min-★rn-go {s = r32-d2★} {4510} g88-2a
                      (just g85-ksr)) ≡ true
g88-rn-a with ●-min-★rn-go-¬rp {s = g87-star-n} {4541} r32-b
                     (inj₁ g87-rec) g87-rec g85-¬rp-b
...   | ( m₃ , h2 ) = ●-min-★rn-go-●-pub {s = r32-d2★} {4510} r32-b
                        r32-d2★ 4541 g85-ksr g87-rec g87-eq m₃ h2

g88-ha✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4510} g88-2a
              (just g85-ksr) ≡ nothing ) → ⊥
g88-ha✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g88-rn-a))

-- the full machine agrees at the node (control):
g88-kr-a : is-just (KnownM? g88-2n) ≡ true
g88-kr-a = refl

-- (B) THE STAR AT THE FAR LEFT: ` ( (d2★) ● b ) ● (d2★) ` - the
--   letter leg is (86)'s, but the star leg's chain runs over the
--   ACCUMULATED right with the record the letter step produced; the
--   bit is MEASURED.
g88-2b : RE
g88-2b = ( r32-d2★ ● r32-b ` 4543 )

g88-2nB : RE
g88-2nB = ( g88-2b ● r32-d2★ ` 4544 )

g88-bit-b : is-just (●-min-★rn-go {s = r32-d2★} {4544} g88-2b
                       (just g85-ksr)) ≡ true
g88-bit-b = refl

g88-hb✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4544} g88-2b
              (just g85-ksr) ≡ nothing ) → ⊥
g88-hb✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g88-bit-b))

g88-kr-b : is-just (KnownM? g88-2nB) ≡ true
g88-kr-b = refl

-- (C) A `+` ROOT WITH A STAR LEG: ` ( (d2★) + b ) ● (d2★) ` at the
--   (87) node's location - (75)'s law consumes the leg RECORDS: the
--   star leg's is (87)'s zero record verbatim (`g87-w`, `g87-eq`,
--   and `g87-rec` as `hrec`), the letter leg's reduces at loc 4511 =
--   suc 4510. NEITHER leg is pair-free in its own right - the star
--   carries its own pair - and none is asked to be.
g88-2c : RE
g88-2c = ( r32-d2★ + r32-b ` 4545 )

g88-rp-+ : RP g88-2c
g88-rp-+ = g64-rp✓ g88-2c refl

g88-kz-b : KGap ( r32-b ● r32-d2★ ` 4511 )
g88-kz-b = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4511} r32-b
                                  (just g85-ksr)) refl

g88-rn-c : is-just (●-min-★rn-go {s = r32-d2★} {4510} g88-2c
                      (just g85-ksr)) ≡ true
g88-rn-c = ●-min-★rn-sum-pub {s = r32-d2★} {4510} r32-d2★ r32-b
               4545 (just g85-ksr) g88-rp-+ refl g87-w g87-eq
               g88-kz-b refl (inj₁ g87-rec)

g88-hc✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4510} g88-2c
              (just g85-ksr) ≡ nothing ) → ⊥
g88-hc✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g88-rn-c))

-- (D) A kind-(iii) node with a STAR LEFT: ` (d2★) ● ( b + (b●b) ) `.
--   The right is BOUNDED with a POSITIVE minimum - `zeroMin?` says
--   `nothing` - and the chain's answer at the node is POSITIVE too:
--   the §6.2 scan, not a zero balance. The pair below is the
--   refutation input for extracting the record; `seq₁` orders the
--   node pair with EQUAL second components.
g88-mb : RE
g88-mb = ( r32-b + r32-b2 ` 4546 )

g88-ks-mb : KGap g88-mb
g88-ks-mb = g64-kr g88-mb refl

g88-mb-pos : zeroMin? { g88-mb } g88-ks-mb ≡ nothing
g88-mb-pos = refl

g88-nd-mb : RE
g88-nd-mb = ( r32-d2★ ● g88-mb ` 4547 )

g88-rn-mb : is-just (●-min-★rn-go {s = g88-mb} {4547} r32-d2★
                       (just g88-ks-mb)) ≡ true
g88-rn-mb = refl

g88-w-mb : KGap g88-nd-mb
g88-w-mb = g64-just-↓ (●-min-★rn-go {s = g88-mb} {4547} r32-d2★
                                   (just g88-ks-mb)) refl

g88-bbt : U g88-mb
g88-bbt = RightU (PairU {l = r32-b} {r = r32-b} {loc = 1705}
                     (LetterU 'b') (LetterU 'b'))

g88-u-mb : U g88-nd-mb
g88-u-mb = PairU {l = r32-d2★} {r = g88-mb} {loc = 4547} g87-nt1 g88-bbt

g88-v-mb : U g88-nd-mb
g88-v-mb = PairU {l = r32-d2★} {r = g88-mb} {loc = 4547} g87-nt0 g88-bbt

g88-d-mb : g88-nd-mb ⊢ g88-u-mb >ᵍ g88-v-mb
g88-d-mb = GreedyOrder.sub
           (GreedyOrder.seq₁ {l = r32-d2★} {r = g88-mb} {loc = 4547}
             {v₁ = (g87-nt1)} {v₁' = (g87-nt0)} {v₂ = (g88-bbt)}
             {v₂' = (g88-bbt)}
             (GreedyOrder.sub (GreedyOrder.star-cons-nil
                {r32-d2} {1710} {nε-r32-d2}
                {PairU {l = r32-d} {r = r32-d} {loc = 1707}
                    (LetterU 'd') (LetterU 'd')} {[]})))

g88-nrp-mb : NRP g88-nd-mb
g88-nrp-mb = g88-u-mb , ( g88-v-mb , ( g88-d-mb , s≤s (s≤s z≤n) ) )

g88-rec-mb : MGP g88-nd-mb
g88-rec-mb with g88-w-mb
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g88-nrp-mb)

g88-mbN-pos : zeroMin? { g88-nd-mb } (inj₁ g88-rec-mb) ≡ nothing
g88-mbN-pos = refl

-- and the FULL machine at the node: kind (iii), a POSITIVE minimum -
--   the first such node of this line whose left is a star.
g88-kind-mb : g80-kind g88-nd-mb ≡ 3
g88-kind-mb = refl

g88-hd✗ : ( e : ●-min-★rn-go {s = g88-mb} {4547} r32-d2★
              (just g88-ks-mb) ≡ nothing ) → ⊥
g88-hd✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g88-rn-mb))
```

```agda
-- ## (89) THE RESIDUAL TYPE REFUTED — AND THE ONE THAT SURVIVES.
--   (87)/(88) closed every instance of `Row★-core-free` they could
--   build and recorded "no counterexample". (89) FINDS ONE: the star
--   over a RELATED body, ` ( (b + (b●b))★ ) `, over a letter right.
--   All the premises hold there - the pair `rp?` builds at the star,
--   both machine verdicts are published records - and the don't-know
--   bridge DECLINES (`g89-bridge-nothing`). Applying the type to the
--   instance refutes it (`g89-cex✗`). THE TWO-HYPOTHESIS FORM
--   SURVIVES the same node: the record list `●-goM`, WITH the left's
--   own verdict, ANSWERS (the star's zero-minimum record forwards
--   through `mgp-●-0` - a related-body star's lift-swap pair sits at
--   gap 0, (32)'s `r32-mb★` observation), and the full machine
--   publishes (`g89-list-answers`, `g89-machine`). The (34) reduce
--   through `Row★-core` is the path. TWO MORE MEASUREMENTS: at a
--   RELATED star-free left whose every pair fails the length test
--   (` c + (c●d) ` - ordered by `choice-lr`, lengths 1 < 2) over a
--   no-slack letter right, the chain does NOT decline either: its
--   `sfM` arm - the COMPLETE star-free machine - answers
--   (`g89-sf-chain`); the residual, if it exists, sits at STAR
--   lefts, where related bodies carry zero records the list
--   forwards. And (88)'s measured-only node ` ( (d2★) ● b ) ● (d2★)
--   ` is now DERIVED (below): with the leg verdicts taken by
--   projection-from-concrete (the ↓ pattern, not a Σ-lemma
--   projection), the equations are `refl`s and the (88) bit-law
--   composes them - the opacity was a probe artifact, not a property
--   of the shape.

-- (A) THE COUNTEREXAMPLE. The left is (32)'s `r32-mb★` verbatim:
--   the star over ` b + (b●b) `, related through its body; the right
--   is the letter `b`.
g89-ks-b : KGap r32-b
g89-ks-b = g64-kr r32-b refl

g89-bridge-nothing : ●-min-★rn-go {s = r32-b} {4613} r32-mb★
                       (just g89-ks-b) ≡ nothing
g89-bridge-nothing = refl

g89-rp★ : RP r32-mb★
g89-rp★ = g64-rp✓ r32-mb★ refl

g89-kr★ : is-just (KnownM? r32-mb★) ≡ true
g89-kr★ = refl

g89-kl★ : KGap r32-mb★
g89-kl★ = g64-kr r32-mb★ refl

g89-cex✗ : Row★-core-free → ⊥
g89-cex✗ row = row {l = r32-mb★} {s = r32-b} {4613}
                 g89-rp★ g89-kl★ g89-ks-b g89-bridge-nothing

-- WHAT HOLDS AT THE NODE: the list WITH the left's record answers,
--   and the machine publishes. `Row★-core` is untouched.
g89-list-answers : is-just (●-goM {l = r32-mb★} {s = r32-b} {4613}
                              (just g89-kl★) (just g89-ks-b)
                              g89-rp★) ≡ true
g89-list-answers = refl

g89-machine : is-just (KnownM? ( r32-mb★ ● r32-b ` 4613 )) ≡ true
g89-machine = refl

-- (B) THE `sfM` ARM, MEASURED: a related star-free left with NO
--   length-slack pair over a no-slack right - the shape (89) first
--   tried for the counterexample - publishes through the complete
--   star-free arm, not through luck.
g89-cd : RE
g89-cd = ( r32-c ● r32-d ` 4618 )

g89-rx : RE
g89-rx = ( r32-c + g89-cd ` 4619 )

g89-sf-chain : is-just (●-min-★rn-go {s = r32-b} {4620} g89-rx
                          (just g89-ks-b)) ≡ true
g89-sf-chain = refl

g89-sf-node : is-just (KnownM? ( g89-rx ● r32-b ` 4621 )) ≡ true
g89-sf-node = refl

-- (C) (88)'s MEASURED-ONLY NODE, NOW DERIVED: ` ( (d2★) ● b ) ●
--   (d2★) `. The leg verdicts are extracted by ↓ from CONCRETE
--   bridge calls (they reduce), the records by with-split on those
--   values, the equations by `refl` - and `●-min-★rn-go-●-pub`
--   composes. The NRP pairs below only feed the refuted branches.
g89-1n : RE
g89-1n = ( r32-b ● r32-d2★ ` 4615 )

g89-bt : U r32-b
g89-bt = LetterU 'b'

g89-nrp1 : NRP g89-1n
g89-nrp1 = ( PairU {l = r32-b} {r = r32-d2★} {loc = 4615} g89-bt g87-nt1
           , ( PairU {l = r32-b} {r = r32-d2★} {loc = 4615} g89-bt g87-nt0
             , ( GreedyOrder.sub (GreedyOrder.seq₂ {l = r32-b}
                       {r = r32-d2★} {loc = 4615}
                       {v₁ = (g89-bt)} {v₁' = (g89-bt)}
                       {v₂ = (g87-nt1)} {v₂' = (g87-nt0)} refl
                       (GreedyOrder.sub (GreedyOrder.star-cons-nil
                          {r32-d2} {1710} {nε-r32-d2}
                          {PairU {l = r32-d} {r = r32-d} {loc = 1707}
                              (LetterU 'd') (LetterU 'd')} {[]})))
               , s≤s z≤n ) ) )

g89-bit1 : is-just (●-min-★rn-go {s = r32-d2★} {4615} r32-b
                      (just g85-ksr)) ≡ true
g89-bit1 = refl

g89-w1 : KGap g89-1n
g89-w1 = g64-just-↓ (●-min-★rn-go {s = r32-d2★} {4615} r32-b
                               (just g85-ksr)) refl

g89-m2 : MGP g89-1n
g89-m2 with g89-w1
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g89-nrp1)

g89-h1 : ●-min-★rn-go {s = r32-d2★} {4615} r32-b (just g85-ksr)
           ≡ just (inj₁ g89-m2)
g89-h1 = refl

g89-2n : RE
g89-2n = ( r32-d2★ ● g89-1n ` 4614 )

g89-u2 : U g89-2n
g89-u2 = PairU {l = r32-d2★} {r = g89-1n} {loc = 4614} g87-nt1
           (PairU {l = r32-b} {r = r32-d2★} {loc = 4615} g89-bt g87-nt0)

g89-v2 : U g89-2n
g89-v2 = PairU {l = r32-d2★} {r = g89-1n} {loc = 4614} g87-nt0
           (PairU {l = r32-b} {r = r32-d2★} {loc = 4615} g89-bt g87-nt0)

g89-d2p : g89-2n ⊢ g89-u2 >ᵍ g89-v2
g89-d2p = GreedyOrder.sub
          (GreedyOrder.seq₁ {l = r32-d2★} {r = g89-1n} {loc = 4614}
            {v₁ = (g87-nt1)} {v₁' = (g87-nt0)}
            {v₂ = (PairU {l = r32-b} {r = r32-d2★} {loc = 4615}
                g89-bt g87-nt0)}
            {v₂' = (PairU {l = r32-b} {r = r32-d2★} {loc = 4615}
                g89-bt g87-nt0)}
            (GreedyOrder.sub (GreedyOrder.star-cons-nil
               {r32-d2} {1710} {nε-r32-d2}
               {PairU {l = r32-d} {r = r32-d} {loc = 1707}
                   (LetterU 'd') (LetterU 'd')} {[]})))

g89-nrp2 : NRP g89-2n
g89-nrp2 = g89-u2 , ( g89-v2 , ( g89-d2p , s≤s z≤n ) )

g89-bit2 : is-just (●-min-★rn-go {s = g89-1n} {4614} r32-d2★
                      (just (inj₁ g89-m2))) ≡ true
g89-bit2 = refl

g89-w2 : KGap g89-2n
g89-w2 = g64-just-↓ (●-min-★rn-go {s = g89-1n} {4614} r32-d2★
                       (just (inj₁ g89-m2))) refl

g89-m3 : MGP g89-2n
g89-m3 with g89-w2
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g89-nrp2)

g89-h2 : ●-min-★rn-go {s = g89-1n} {4614} r32-d2★
           (just (inj₁ g89-m2)) ≡ just (inj₁ g89-m3)
g89-h2 = refl

g89-2b : RE
g89-2b = ( r32-d2★ ● r32-b ` 4614 )

g89-derived : is-just (●-min-★rn-go {s = r32-d2★} {4615} g89-2b
                         (just g85-ksr)) ≡ true
g89-derived = ●-min-★rn-go-●-pub {s = r32-d2★} {4615} r32-d2★
                r32-b 4614 g85-ksr g89-m2 g89-h1 g89-m3 g89-h2
```

```agda
-- ## (90) THE STAR CASE OF THE RESIDUAL, CLOSED IN GENERAL.
--   The new SumDriver laws read the ONE difference between the two
--   machines: `●-goM` reads the left's record, and the minimality
--   field of ANY record bounds it ABOVE by every pair of the regex —
--   in particular by the key-0 pair `star-zeroPair-RP` builds from a
--   body ORDER pair (the very pair `mgpZ?` publishes through
--   `lift-swap`), so the record's zero test is YES (`zeroMin?-min`)
--   and the list's first arm publishes through `mgp-●-0` —
--   `●-goM-pub★`: at a star left with a RELATED body the list NEVER
--   declines, over ANY right status and whatever record the left
--   carries. The bridge reads no such record — that is why (89)
--   declined and answered — and `●-row★-core-★` closes the whole
--   family at `Row★-core` without touching the bridge side. The
--   hypothesis is a body `RP`, not an `NRP`: the swap asks NO length
--   condition (its sides are EQUAL), so this is exactly the data
--   `rp?` publishes at a `+`.

-- (A) THE (89) NODE, from the law. The body pair is the cross pair
--   of ` b + (b●b) ` that `rp?` itself prints — ORDER data: its
--   lengths are 1 < 2, so it is NOT an `NRP` (that is the shape
--   (89)-(B) needed `sfM` for at a star-free left); at the star no
--   such condition is asked anywhere.
g90-rp-mb : RP ( r32-b + r32-b2 ` 1711 )
g90-rp-mb = g64-rp✓ ( r32-b + r32-b2 ` 1711 ) refl

g90-pub★ : is-just (●-goM {l = r32-mb★} {s = r32-b} {4613}
                     (just g89-kl★) (just g89-ks-b) g89-rp★) ≡ true
g90-pub★ = ●-goM-pub★ {s = r32-b} {4613}
             ( r32-b + r32-b2 ` 1711 )
             (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
             g90-rp-mb g89-kl★ (just g89-ks-b) g89-rp★

-- THE PAIR OF HYPOTHESES `Row★-core` ASKS IS REFUTED at that node —
--   and the (89) bridge decline is the SECOND hypothesis: it is the
--   list side that closes, always, whatever the bridge does.
g90-core✗ : ( g : ●-goM {l = r32-mb★} {s = r32-b} {4613}
                  (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
            → ⊥
g90-core✗ g = ●-row★-core-★ {s = r32-b} {4613}
                ( r32-b + r32-b2 ` 1711 )
                (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
                g90-rp-mb g89-rp★ g89-kl★ g89-ks-b g g89-bridge-nothing

-- (B) A NEW FACT the batteries never measured: STAR over STAR, both
--   factors UNBOUNDED — no right hypothesis is read, so the law
--   covers it; the full machine agrees, at kind (ii) (the node's own
--   minimum is ZERO, `mgp-●-0` through the first arm).
g90-nd-★★ : RE
g90-nd-★★ = ( r32-mb★ ● r32-mb★ ` 4623 )

g90-pub★★ : is-just (●-goM {l = r32-mb★} {s = r32-mb★} {4623}
                       (just g89-kl★) (just g89-kl★) g89-rp★) ≡ true
g90-pub★★ = ●-goM-pub★ {s = r32-mb★} {4623}
              ( r32-b + r32-b2 ` 1711 )
              (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
              g90-rp-mb g89-kl★ (just g89-kl★) g89-rp★

g90-machine★★ : is-just (KnownM? g90-nd-★★) ≡ true
g90-machine★★ = refl

g90-kind★★ : g80-kind g90-nd-★★ ≡ 2
g90-kind★★ = refl

-- (C) THE CONTROL: the hypothesis FAILS at a star over a PAIR-FREE
--   body — no ORDER pair of the body exists at all (`RP-●¬` at two
--   letters), and the record there is `lift-min`, with the zero test
--   provably NO (the (83) `g83-¬d2★`). That family is NOT closed
--   here: its star carries no zero pair (`★-min-bound` — the minimum
--   is the body's `minLen`), and the row is still asked there.
g90-¬rp-d2 : ¬ RP ( r32-d ● r32-d ` 1707 )
g90-¬rp-d2 q = RP-●¬ q (λ ( u , ( v , d ) ) → no-RP-$ u v d)
                  (λ ( u , ( v , d ) ) → no-RP-$ u v d)
```

```agda
-- ## (91) THE ORACLE IS TOTAL AT THE STAR FAMILY — NO RIGHT HYPOTHESIS.
--   (90)'s list-law lifts through `KnownM?`'s OWN `●` clause
--   (SumDriver `KnownM?-★rel`): at a node whose left is a star over
--   a body with an ORDER pair, the oracle NEVER declines. The mirror
--   runs the clause one with-level at a time: `rp?`-no at the star
--   is absurd (structural pair); a declining left record is
--   `★-knownM`'s contradiction; past the published record the clause
--   EXPOSES `●-goM`'s first scrutinee, whose decline
--   `zeroMin?≢no-★rel` refutes — so the clause's BRIDGE arm, the
--   (89) decline, is never REACHED. The right's record, its
--   decidability, its shape: none is read. The star-with-related-
--   body family is OFF the row's open list entirely.

-- (A) THE (89) NODE: the don't-know PREDICATE there is now REFUTED
--   BY LAW, letter right and measured bridge decline where (89) left
--   them; and the HEADLINE verdict at that node, printed for the
--   first time.
g91-row-mb : ( e : KnownM? ( r32-mb★ ● r32-b ` 4613 ) ≡ nothing ) → ⊥
g91-row-mb = KnownM?-★rel {s = r32-b} {4613}
               ( r32-b + r32-b2 ` 1711 )
               (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712 g90-rp-mb

g91-dec-mb : is-just (dec-Iso? ( r32-mb★ ● r32-b ` 4613 )) ≡ true
g91-dec-mb = refl

-- (B) A NODE THE BATTERIES NEVER SAW: the same star left over the
--   (89)-(B) related star-free regex ` c + (c●d) ` — a right whose
--   every pair FAILS the length test, the shape that made (89)'s
--   star-free left need the `sfM` arm. The law reads no right
--   hypothesis; the machine agrees; the headline answers.
g91-row-rx : ( e : KnownM? ( r32-mb★ ● g89-rx ` 4624 ) ≡ nothing ) → ⊥
g91-row-rx = KnownM?-★rel {s = g89-rx} {4624}
               ( r32-b + r32-b2 ` 1711 )
               (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712 g90-rp-mb

g91-machine-rx : is-just (KnownM? ( r32-mb★ ● g89-rx ` 4624 )) ≡ true
g91-machine-rx = refl

g91-dec-rx : is-just (dec-Iso? ( r32-mb★ ● g89-rx ` 4624 )) ≡ true
g91-dec-rx = refl

-- (C) THE LIMIT, AGAIN IN THE HYPOTHESIS: at the PAIR-FREE-body star
--   ` d2★ ` the body pair does not exist (the (90) control
--   `g90-¬rp-d2`), its record's zero test is provably NO
--   (`g83-¬d2★`), and `★-min-bound` says such a star carries NO zero
--   pair at all — this law does not speak there, and the row at
--   pair-free-body star lefts stays ON the open list.
```

```agda
-- ## (92) THE `●`-ROOTED BRIDGE DESCENDS TO A LEG; THE OPEN
--   FAMILIES MEASURED. PINNING FIRST: the bridge declining at
--   ` ( x ● y ) ● s ` is EXACTLY a LEG declining (SumDriver
--   `●-rn-●-desc`) — the row's `h` bit at a left-nested `●` spine
--   always SITS AT A LEG: the far factor at the original right, or
--   the near factor at the ACCUMULATED right. MEASUREMENTS SECOND,
--   at the two families the case map still lists OPEN (`+`/`●` roots
--   whose factor is related through its own structure): at EVERY
--   node formed, the oracle AND the bridge publish. The (89) decline
--   extends NEITHER WAY: at a `●` root it would have to sit at a
--   leg, and the star-over-the-(89)-body leg over a right that
--   CARRIES pairs (` L1 `, bounded positive) PUBLISHES
--   (`g92-leg-rn-bit`) — the (89) decline is a STAR-OVER-LETTER-
--   RIGHT effect. What stays open at these families is the PROOF,
--   not the machine: a row law at the spine needs the induction
--   hypothesis at the leg, and the row's claim is about ONE concrete
--   residual pair, which does not decompose (recorded).

-- (A) THE DESCENT PINNED at the (89) shape PADDED by one factor: at
--   ` ( b ● (mb★) ) ● b ` — the (89) right at the node, the (89)
--   star one factor DEEP — the bridge DECLINES (the computation
--   runs the clause to the (89) leg-bit), and the lemma turns ANY
--   such decline into a leg decline.
g92-n5 : RE
g92-n5 = ( ( r32-b ● r32-mb★ ` 4612 ) ● r32-b ` 4613 )

g92-n5✗ : ●-min-★rn-go {s = r32-b} {4613} ( r32-b ● r32-mb★ ` 4612 )
            (just g89-ks-b) ≡ nothing
g92-n5✗ = refl

g92-pin : Sum._⊎_
            ( ●-min-★rn-go {s = r32-b} {4613} r32-mb★ (just g89-ks-b)
              ≡ nothing )
            ( Σ[ ksr ∈ KGap ( r32-mb★ ● r32-b ` 4613 ) ]
                ( ( ●-min-★rn-go {s = r32-b} {4613} r32-mb★
                      (just g89-ks-b) ≡ just ksr )
                × ( ●-min-★rn-go {s = ( r32-mb★ ● r32-b ` 4613 )}
                      {4612} r32-b (just ksr) ≡ nothing ) ) )
g92-pin = ●-rn-●-desc {s = r32-b} {4613} r32-b r32-mb★ 4612
                      (just g89-ks-b) g92-n5✗

-- (B) THE OPEN FAMILIES: the machine and the bridge at every node
--   measured. Rights are the two kind-(iii) regexes of (80)/(83):
--   ` d2★ ` UNBOUNDED with a POSITIVE record, ` L1 ` BOUNDED with a
--   POSITIVE record. (i) `+` ROOT with the RELATED star leg over
--   ` d2★ `:
g92-lx : RE
g92-lx = ( r32-b + r32-mb★ ` 4630 )

g92-n1 : RE
g92-n1 = ( g92-lx ● r32-d2★ ` 4631 )

g92-n1-machine : is-just (KnownM? g92-n1) ≡ true
g92-n1-machine = refl

g92-n1-rn : is-just (●-min-★rn-go {s = r32-d2★} {4631} g92-lx
                     (just (g64-kr r32-d2★ refl))) ≡ true
g92-n1-rn = refl

-- (ii) `●` ROOT with the RELATED `+` as far factor, over ` L1 `:
g92-ly : RE
g92-ly = ( ( r32-b + r32-b2 ` 1711 ) ● r32-b ` 4632 )

g92-n2 : RE
g92-n2 = ( g92-ly ● r32-L1 ` 4633 )

g92-n2-machine : is-just (KnownM? g92-n2) ≡ true
g92-n2-machine = refl

g92-n2-rn : is-just (●-min-★rn-go {s = r32-L1} {4633} g92-ly
                     (just (g64-kr r32-L1 refl))) ≡ true
g92-n2-rn = refl

-- (iii) CONTROL, pair-free `●` spine (the (84)/(86) family):
g92-l3 : RE
g92-l3 = ( r32-d2 ● r32-b ` 4634 )

g92-n3-machine : is-just (KnownM? ( g92-l3 ● r32-d2★ ` 4635 )) ≡ true
g92-n3-machine = refl

-- (iv) `●` ROOT whose FAR leg is the (89) star, over ` L1 ` — the
--   (89) shape one level under the descent. Node PUBLISHES; the
--   leg's own bridge bit shows the (89) decline does NOT reach the
--   pair-carrying right:
g92-l4 : RE
g92-l4 = ( r32-b ● r32-mb★ ` 4636 )

g92-n4 : RE
g92-n4 = ( g92-l4 ● r32-L1 ` 4637 )

g92-n4-machine : is-just (KnownM? g92-n4) ≡ true
g92-n4-machine = refl

g92-n4-rn : is-just (●-min-★rn-go {s = r32-L1} {4637} g92-l4
                     (just (g64-kr r32-L1 refl))) ≡ true
g92-n4-rn = refl

g92-leg : RE
g92-leg = ( r32-mb★ ● r32-L1 ` 4637 )

g92-leg-machine : is-just (KnownM? g92-leg) ≡ true
g92-leg-machine = refl

g92-leg-rn-bit : is-just (●-min-★rn-go {s = r32-L1} {4637} r32-mb★
                          (just (g64-kr r32-L1 refl))) ≡ true
g92-leg-rn-bit = refl

-- (C) THE CONTRAPOSITIVE RULE at the (iv) node, from the DESCENT:
--   both legs publish, so the don't-know of the bridge there is
--   REFUTED — the first row-shaped fact at a `●` spine whose legs
--   are complete. (The leg values are pinned through `g64-just-↓`
--   and `just-inj`, the (89) extraction pattern.)
g92-ksr2 : KGap ( r32-mb★ ● r32-L1 ` 4637 )
g92-ksr2 = g64-just-↓ ( ●-min-★rn-go {s = r32-L1} {4637} r32-mb★
                          (just (g64-kr r32-L1 refl)) ) g92-leg-rn-bit

g92-n4-leg2 : is-just ( ●-min-★rn-go
                   {s = ( r32-mb★ ● r32-L1 ` 4637 )} {4636}
                   r32-b (just g92-ksr2) ) ≡ true
g92-n4-leg2 = refl

g92-n4-law : ( e : ●-min-★rn-go {s = r32-L1} {4637} g92-l4
                (just (g64-kr r32-L1 refl)) ≡ nothing ) → ⊥
g92-n4-law e = g92-case (●-rn-●-desc {s = r32-L1} {4637} r32-b r32-mb★
                           4636 (just (g64-kr r32-L1 refl)) e)
  where
  -- NOTE (measured): consuming the descent through a `with`-split
  -- would hand back the REFINED witness equations (the occurrences
  -- get substituted by the split values — the P92 mechanism again);
  -- an ordinary pattern-matching definition keeps the DECLARED
  -- types, and the bit contradiction runs on the real calls.
  g92-case : Sum._⊎_
             ( ●-min-★rn-go {s = r32-L1} {4637} r32-mb★
                 (just (g64-kr r32-L1 refl)) ≡ nothing )
             ( Σ[ ksr ∈ KGap ( r32-mb★ ● r32-L1 ` 4637 ) ]
                 ( ( ●-min-★rn-go {s = r32-L1} {4637} r32-mb★
                       (just (g64-kr r32-L1 refl)) ≡ just ksr )
                 × ( ●-min-★rn-go {s = ( r32-mb★ ● r32-L1 ` 4637 )}
                       {4636} r32-b (just ksr) ≡ nothing ) ) )
         → ⊥
  g92-case (inj₁ q)
    = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) q g92-leg-rn-bit))
  g92-case (inj₂ ( ksr , ( q , q₂ ) )) with just-inj q
  ... | eqk = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) q₂
              (subst (λ v → is-just (●-min-★rn-go
                          {s = ( r32-mb★ ● r32-L1 ` 4637 )} {4636}
                          r32-b (just v)) ≡ true) eqk g92-n4-leg2)))
```

```agda
-- ## (93) THE (92) FAMILY BY ASCENT — FIRST DERIVATIONS WITH A
--   STAR LEG OVER A RELATED BODY. The (92) measurements become
--   COMPOSITIONS of the EXISTING laws (no new lemma). FIRST the
--   star legs BY VALUE: the bridge at the (89) star ` mb★ `
--   publishes over BOTH kind-(iii) rights (` L1 ` at 4637, ` d2★ `
--   at 4632 and 4641) — the (89) decline reaches NEITHER. Each
--   extraction's discarding branch is closed by a HAND pair at the
--   star-node: `star-cons-nil` seq₁-lifted at EQUAL right
--   components (polarity note: `seq₁` is a rule of the raw `>ⁱ`
--   and asks the OUTER `>` as its premise — the raw constructor
--   needs its own `sub`). THEN the compositions: `●-min-★rn-go-●-pub`
--   with (86)'s pair-free law at the NEAR factor publishes the
--   (92)-(iv) spine (the star sits at the FAR leg);
--   `●-min-★rn-sum-pub` publishes the (92)-(i) `+` root from the
--   two leg RECORDS — neither leg asked pair-free; and a
--   NEVER-BUILT node ` ( b ● (mb★) ) ● (d2★) ` is published the
--   same way. Machine agreement at both `●` nodes; the FULL VERDICT
--   prints at the new one. AT EVERY one of these nodes the
--   `Row★-core-free` RESIDUAL is REFUTED — the bridge's `nothing`
--   (`h`) is impossible at these residuals, pinned to the machine
--   records. What stays open is the LAW only (the (92) note): the
--   row induction would need its claim AT the legs, which does not
--   decompose.
-- (M) the star leg machinery: the bridge at the (89) star publishes
--   over BOTH kind-(iii) rights, at 4632 and 4641 as well as 4637.
g93-ksL1 : KGap r32-L1
g93-ksL1 = g64-kr r32-L1 refl

g93-ksD : KGap r32-d2★
g93-ksD = g64-kr r32-d2★ refl

g93-pnD★ : NRP r32-d2★
g93-pnD★ = ( ListU {r = r32-d2} {nε-r32-d2} {loc = 1710}
               (anyTree r32-d2 ∷ [])
           , ( ListU {r = r32-d2} {nε-r32-d2} {loc = 1710} []
             , ( GreedyOrder.sub (GreedyOrder.star-cons-nil
                    {r32-d2} {1710} {nε-r32-d2} {anyTree r32-d2} {[]})
               , z≤n ) ) )

g93-md : MGP r32-d2★
g93-md with g93-ksD
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g93-pnD★)

-- the star-cons pair, seq₁-lifted at EQUAL right components:
g93-mb : RE
g93-mb = ( r32-b + r32-b2 ` 1711 )

g93-nε : ε∉ g93-mb
g93-nε = RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)

g93-★u : U r32-mb★
g93-★u = ListU {r = g93-mb} {nε = g93-nε} {loc = 1712} (anyTree g93-mb ∷ [])

g93-★v : U r32-mb★
g93-★v = ListU {r = g93-mb} {nε = g93-nε} {loc = 1712} []

g93-ndL : RE
g93-ndL = ( r32-mb★ ● r32-L1 ` 4637 )

g93-lvL : ℕ
g93-lvL = List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-L1} {loc = 4637}
                            g93-★v (anyTree r32-L1))))
g93-leL : g93-lvL Nat.≤ List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-L1} {loc = 4637}
                            g93-★u (anyTree r32-L1))))
g93-leL = m≤m+n g93-lvL (suc zero)

g93-pnL : NRP g93-ndL
g93-pnL =
  ( PairU {l = r32-mb★} {r = r32-L1} {loc = 4637} g93-★u (anyTree r32-L1)
  , ( PairU {l = r32-mb★} {r = r32-L1} {loc = 4637} g93-★v (anyTree r32-L1)
    , ( GreedyOrder.sub (GreedyOrder.seq₁
          {l = r32-mb★} {r = r32-L1} {loc = 4637}
          {v₁ = g93-★u} {v₁' = g93-★v} {v₂ = anyTree r32-L1}
          {v₂' = anyTree r32-L1}
          (GreedyOrder.sub (GreedyOrder.star-cons-nil
            {g93-mb} {1712} {g93-nε} {anyTree g93-mb} {[]})))
    , g93-leL ) ) )

g93-wL : KGap g93-ndL
g93-wL = g64-just-↓ ( ●-min-★rn-go {s = r32-L1} {4637} r32-mb★
                        (just g93-ksL1) ) g92-leg-rn-bit

g93-recL : MGP g93-ndL
g93-recL with g93-wL
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g93-pnL)

g93-h1L : ●-min-★rn-go {s = r32-L1} {4637} r32-mb★ (just g93-ksL1)
            ≡ just (inj₁ g93-recL)
g93-h1L = refl

-- (D1) THE (92)-(iv) SPINE, BY LAW: the near factor is pair-free —
--   (86)'s law supplies h2 — the far leg is the value above. The
--   (92) node-level measurement becomes a COMPOSITION.
g93-¬rb : ¬ RP r32-b
g93-¬rb ( u , ( v , d ) ) = no-RP-$ u v d

g93-n4pub : is-just (●-min-★rn-go {s = r32-L1} {4637}
                       ( r32-b ● r32-mb★ ` 4636 ) (just g93-ksL1))
              ≡ true
g93-n4pub with ●-min-★rn-go-¬rp {s = g93-ndL} {4636}
                   r32-b (inj₁ g93-recL) g93-recL g93-¬rb
...   | ( m₃ , h2 ) = ●-min-★rn-go-●-pub {s = r32-L1} {4637}
                        r32-b r32-mb★ 4636 g93-ksL1 g93-recL g93-h1L
                        m₃ h2

g93-n4✗ : ( e : ●-min-★rn-go {s = r32-L1} {4637}
              ( r32-b ● r32-mb★ ` 4636 ) (just g93-ksL1)
            ≡ nothing ) → ⊥
g93-n4✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g93-n4pub))

g93-n4res : ( rp : RP ( r32-b ● r32-mb★ ` 4636 ) )
  → ( kl : KGap ( r32-b ● r32-mb★ ` 4636 ) )
  → ( h : ●-min-★rn-go {s = r32-L1} {4637}
            ( r32-b ● r32-mb★ ` 4636 ) (just g93-ksL1) ≡ nothing )
  → ⊥
g93-n4res rp kl h = g93-n4✗ h

-- the full machine agrees at the node (control):
g93-kr4 : is-just (KnownM? ( ( r32-b ● r32-mb★ ` 4636 ) ● r32-L1 ` 4637 ))
              ≡ true
g93-kr4 = refl

-- (M2) the star leg over ` d2★ ` at 4632, and its value (the `+`
--   clause of (92)-(i) reads the branch at suc 4631 = 4632):
g93-bitD : is-just ( ●-min-★rn-go {s = r32-d2★} {4632} r32-mb★
                       (just g93-ksD) ) ≡ true
g93-bitD = refl

g93-wD : KGap ( r32-mb★ ● r32-d2★ ` 4632 )
g93-wD = g64-just-↓ ( ●-min-★rn-go {s = r32-d2★} {4632} r32-mb★
                        (just g93-ksD) ) g93-bitD

-- (C) THE (92)-(i) `+` ROOT, BY (75)'s RECORD LAW: the pair-free
--   leg by (86), the star leg by its value; NEITHER leg is asked to
--   be pair-free.
g93-rp+ : RP ( r32-b + r32-mb★ ` 4630 )
g93-rp+ = g64-rp✓ ( r32-b + r32-mb★ ` 4630 ) refl

g93-n1pub : is-just (●-min-★rn-go {s = r32-d2★} {4631}
                       ( r32-b + r32-mb★ ` 4630 ) (just g93-ksD))
              ≡ true
g93-n1pub with ●-min-★rn-go-¬rp {s = r32-d2★} {4631}
                   r32-b g93-ksD g93-md g93-¬rb
...   | ( mq , h1 ) = ●-min-★rn-sum-pub {s = r32-d2★} {4631}
                        r32-b r32-mb★ 4630 (just g93-ksD) g93-rp+ refl
                        (inj₁ mq) h1 g93-wD refl (inj₁ mq)

g93-n1✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4631}
              ( r32-b + r32-mb★ ` 4630 ) (just g93-ksD)
            ≡ nothing ) → ⊥
g93-n1✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g93-n1pub))

g93-n1res : ( rp : RP ( r32-b + r32-mb★ ` 4630 ) )
  → ( kl : KGap ( r32-b + r32-mb★ ` 4630 ) )
  → ( h : ●-min-★rn-go {s = r32-d2★} {4631}
            ( r32-b + r32-mb★ ` 4630 ) (just g93-ksD) ≡ nothing )
  → ⊥
g93-n1res rp kl h = g93-n1✗ h

-- (D2) A NEW `●` NODE OVER ` d2★ `: ` ( b ● (mb★) ) ● (d2★) ` at
--   4640/4641 — the same composition.
g93-lvD : ℕ
g93-lvD = List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-d2★} {loc = 4641}
                            g93-★v (anyTree r32-d2★))))
g93-leD : g93-lvD Nat.≤ List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-d2★} {loc = 4641}
                            g93-★u (anyTree r32-d2★))))
g93-leD = m≤m+n g93-lvD (suc zero)

g93-pnD41 : NRP ( r32-mb★ ● r32-d2★ ` 4641 )
g93-pnD41 =
  ( PairU {l = r32-mb★} {r = r32-d2★} {loc = 4641} g93-★u (anyTree r32-d2★)
  , ( PairU {l = r32-mb★} {r = r32-d2★} {loc = 4641} g93-★v (anyTree r32-d2★)
    , ( GreedyOrder.sub (GreedyOrder.seq₁
          {l = r32-mb★} {r = r32-d2★} {loc = 4641}
          {v₁ = g93-★u} {v₁' = g93-★v} {v₂ = anyTree r32-d2★}
          {v₂' = anyTree r32-d2★}
          (GreedyOrder.sub (GreedyOrder.star-cons-nil
            {g93-mb} {1712} {g93-nε} {anyTree g93-mb} {[]})))
    , g93-leD ) ) )

g93-bitD41 : is-just ( ●-min-★rn-go {s = r32-d2★} {4641} r32-mb★
                         (just g93-ksD) ) ≡ true
g93-bitD41 = refl

g93-wD41 : KGap ( r32-mb★ ● r32-d2★ ` 4641 )
g93-wD41 = g64-just-↓ ( ●-min-★rn-go {s = r32-d2★} {4641} r32-mb★
                          (just g93-ksD) ) g93-bitD41

g93-recD : MGP ( r32-mb★ ● r32-d2★ ` 4641 )
g93-recD with g93-wD41
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g93-pnD41)

g93-h1D : ●-min-★rn-go {s = r32-d2★} {4641} r32-mb★ (just g93-ksD)
            ≡ just (inj₁ g93-recD)
g93-h1D = refl

g93-ndD : RE
g93-ndD = ( ( r32-b ● r32-mb★ ` 4640 ) ● r32-d2★ ` 4641 )

g93-nDpub : is-just (●-min-★rn-go {s = r32-d2★} {4641}
                       ( r32-b ● r32-mb★ ` 4640 ) (just g93-ksD))
              ≡ true
g93-nDpub with ●-min-★rn-go-¬rp
                   {s = ( r32-mb★ ● r32-d2★ ` 4641 )} {4640}
                   r32-b (inj₁ g93-recD) g93-recD g93-¬rb
...   | ( m₃ , h2 ) = ●-min-★rn-go-●-pub {s = r32-d2★} {4641}
                        r32-b r32-mb★ 4640 g93-ksD g93-recD g93-h1D
                        m₃ h2

g93-nD✗ : ( e : ●-min-★rn-go {s = r32-d2★} {4641}
              ( r32-b ● r32-mb★ ` 4640 ) (just g93-ksD)
            ≡ nothing ) → ⊥
g93-nD✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e g93-nDpub))

g93-nDres : ( rp : RP ( r32-b ● r32-mb★ ` 4640 ) )
  → ( kl : KGap ( r32-b ● r32-mb★ ` 4640 ) )
  → ( h : ●-min-★rn-go {s = r32-d2★} {4641}
            ( r32-b ● r32-mb★ ` 4640 ) (just g93-ksD) ≡ nothing )
  → ⊥
g93-nDres rp kl h = g93-nD✗ h

-- the full machine agrees at the new node (control):
g93-krD : is-just (KnownM? g93-ndD) ≡ true
g93-krD = refl

-- and the FULL VERDICT prints at a node reached only by the
--   composition above:
g93-decD : is-just (dec-Iso? g93-ndD) ≡ true
g93-decD = refl
```

```agda
-- ## (94) THE (93) FAMILY CLOSED UNDER SPINE PADDING — POSITIVE
--   HALF BY LAW, NEGATIVE HALF PINNED AT THE CARRYING LEG.
--   POSITIVE: ` ( ( b ● b ) ● (mb★) ) ● L1 ` PUBLISHES BY LAW —
--   (93)'s outer `●-min-★rn-go-●-pub` plus the NEW leg kind: the
--   PAIR-FREE PREFIX ` b ● b ` discharged by (86)'s law (its `●`
--   clause runs the two letter peels INSIDE the composition), the
--   prefix's `¬ RP` read off the machine's `rp?` (`¬rp-witness`,
--   the `g86-¬rp-l2` idiom). The star leg is RE-VALUED at the
--   outer loc (4646: bit, record, equation; the hand pair is (93)'s
--   at the new loc). Machine agreement, the FULL VERDICT prints at
--   the deep node, and the `Row★-core-free` residual is refuted
--   there. NEGATIVE: ` ( ( b ● b ) ● (mb★) ) ● b ` declines — the
--   computation peels the two pair-free factors and falls to the
--   (89) leg at the ORIGINAL right (fresh loc 4649). THE PIN ONE
--   LEVEL DEEPER THAN `g92-pin`: `●-rn-●-desc` at this spine gives
--   the leg-disjunction, and its NEAR alternative is refuted
--   UNCONDITIONALLY — the alternative's own first component
--   contradicts the star leg's decline (`just≢nothing`). The deep
--   decline sits EXACTLY at the star leg at the original right.
--   What stays open is UNCHANGED: the row LAW at these lefts (the
--   (92) non-decomposition note), and the pair-free-body star
--   family (`★-min-bound`).
-- (A) THE POSITIVE CLOSURE: ` ( ( b ● b ) ● (mb★) ) ● L1 ` — the
--   (93) spine with one MORE pair-free factor. The outer law
--   application is (93)'s; the NEW leg is the pair-free PREFIX
--   ` b ● b ` — (86)'s law at a MULTI-FACTOR pair-free left, read
--   off `rp?` (the g86-¬rp-l2 idiom).

-- the star leg at the OUTER loc (a fresh value of the same shape):
g94-bitL46 : is-just ( ●-min-★rn-go {s = r32-L1} {4646} r32-mb★
                         (just g93-ksL1) ) ≡ true
g94-bitL46 = refl

g94-wL46 : KGap ( r32-mb★ ● r32-L1 ` 4646 )
g94-wL46 = g64-just-↓ ( ●-min-★rn-go {s = r32-L1} {4646} r32-mb★
                          (just g93-ksL1) ) g94-bitL46

g94-lvL46 : ℕ
g94-lvL46 = List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-L1} {loc = 4646}
                            g93-★v (anyTree r32-L1))))
g94-leL46 : g94-lvL46 Nat.≤ List.foldr (λ _ → suc) 0
            (proj₁ (flat (PairU {l = r32-mb★} {r = r32-L1} {loc = 4646}
                            g93-★u (anyTree r32-L1))))
g94-leL46 = m≤m+n g94-lvL46 (suc zero)

g94-pnL46 : NRP ( r32-mb★ ● r32-L1 ` 4646 )
g94-pnL46 =
  ( PairU {l = r32-mb★} {r = r32-L1} {loc = 4646} g93-★u (anyTree r32-L1)
  , ( PairU {l = r32-mb★} {r = r32-L1} {loc = 4646} g93-★v (anyTree r32-L1)
    , ( GreedyOrder.sub (GreedyOrder.seq₁
          {l = r32-mb★} {r = r32-L1} {loc = 4646}
          {v₁ = g93-★u} {v₁' = g93-★v} {v₂ = anyTree r32-L1}
          {v₂' = anyTree r32-L1}
          (GreedyOrder.sub (GreedyOrder.star-cons-nil
            {g93-mb} {1712} {g93-nε} {anyTree g93-mb} {[]})))
    , g94-leL46 ) ) )

g94-recL46 : MGP ( r32-mb★ ● r32-L1 ` 4646 )
g94-recL46 with g94-wL46
...   | inj₁ m = m
...   | inj₂ ¬m = ⊥-elim (¬m g94-pnL46)

g94-h1L46 : ●-min-★rn-go {s = r32-L1} {4646} r32-mb★ (just g93-ksL1)
              ≡ just (inj₁ g94-recL46)
g94-h1L46 = refl

-- the pair-free PREFIX (the (86) `●`-clause runs INSIDE the law —
--   the machine's `no` answer read off, not assumed):
g94-p2 : RE
g94-p2 = ( r32-b ● r32-b ` 4644 )

g94-¬rp2 : ¬ RP g94-p2
g94-¬rp2 = ¬rp-witness (rp? g94-p2) refl

g94-n4c : RE
g94-n4c = ( ( g94-p2 ● r32-mb★ ` 4645 ) ● r32-L1 ` 4646 )

-- THE DEEP SPINE PUBLISHES BY LAW: outer `●-pub` + the prefix leg
--   by (86)'s law at right ` mb★ ● L1 `:
g94-n4c-pub : is-just ( ●-min-★rn-go {s = r32-L1} {4646}
                          ( ( r32-b ● r32-b ` 4644 )
                          ● r32-mb★ ` 4645 ) (just g93-ksL1) )
                ≡ true
g94-n4c-pub with ●-min-★rn-go-¬rp {s = ( r32-mb★ ● r32-L1 ` 4646 )}
                     {4645} g94-p2 (inj₁ g94-recL46) g94-recL46 g94-¬rp2
...   | ( m₃ , h2 ) = ●-min-★rn-go-●-pub {s = r32-L1} {4646}
                        g94-p2 r32-mb★ 4645 g93-ksL1 g94-recL46 g94-h1L46
                        m₃ h2

-- machine agreement and the FULL VERDICT at the deep node:
g94-kr4c : is-just (KnownM? g94-n4c) ≡ true
g94-kr4c = refl

g94-dec4c : is-just (dec-Iso? g94-n4c) ≡ true
g94-dec4c = refl

-- residual refuted at the deep node (`Row★-core-free`'s shape):
g94-n4c✗ : ( e : ●-min-★rn-go {s = r32-L1} {4646}
                ( ( r32-b ● r32-b ` 4644 ) ● r32-mb★ ` 4645 )
                (just g93-ksL1) ≡ nothing ) → ⊥
g94-n4c✗ e = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) e
                            g94-n4c-pub))

g94-n4cres : ( rp : RP ( ( r32-b ● r32-b ` 4644 ) ● r32-mb★ ` 4645 ) )
  → ( kl : KGap ( ( r32-b ● r32-b ` 4644 ) ● r32-mb★ ` 4645 ) )
  → ( h : ●-min-★rn-go {s = r32-L1} {4646}
            ( ( r32-b ● r32-b ` 4644 ) ● r32-mb★ ` 4645 )
            (just g93-ksL1) ≡ nothing )
  → ⊥
g94-n4cres rp kl h = g94-n4c✗ h

-- (B) THE NEGATIVE CLOSURE, PINNED: ` ( ( b ● b ) ● (mb★) ) ● b `
--   over the letter — the (89) shape TWO pads deeper. The star leg
--   at the ORIGINAL right declines (fresh loc):
g94-star✗ : ●-min-★rn-go {s = r32-b} {4649} r32-mb★ (just g89-ks-b)
              ≡ nothing
g94-star✗ = refl

-- the WHOLE spine declines (the computation peels the two pair-free
--   factors and falls to the star leg):
g94-neg✗ : ●-min-★rn-go {s = r32-b} {4649}
             ( ( r32-b ● r32-b ` 4647 ) ● r32-mb★ ` 4648 )
             (just g89-ks-b) ≡ nothing
g94-neg✗ = refl

-- THE PIN: the (92) descent at this spine — the near alternative
--   is refuted UNCONDITIONALLY, so the decline sits EXACTLY at the
--   star leg at the original right:
g94-pin : Sum._⊎_
            ( ●-min-★rn-go {s = r32-b} {4649} r32-mb★ (just g89-ks-b)
              ≡ nothing )
            ( Σ[ ksr ∈ KGap ( r32-mb★ ● r32-b ` 4649 ) ]
                ( ( ●-min-★rn-go {s = r32-b} {4649} r32-mb★
                      (just g89-ks-b) ≡ just ksr )
                × ( ●-min-★rn-go {s = ( r32-mb★ ● r32-b ` 4649 )}
                      {4648} ( r32-b ● r32-b ` 4647 ) (just ksr)
                    ≡ nothing ) ) )
g94-pin = ●-rn-●-desc {s = r32-b} {4649} ( r32-b ● r32-b ` 4647 )
                        r32-mb★ 4648 (just g89-ks-b) g94-neg✗

g94-pin✗ : ( Σ[ ksr ∈ KGap ( r32-mb★ ● r32-b ` 4649 ) ]
              ( ( ●-min-★rn-go {s = r32-b} {4649} r32-mb★
                    (just g89-ks-b) ≡ just ksr )
              × ( ●-min-★rn-go {s = ( r32-mb★ ● r32-b ` 4649 )}
                    {4648} ( r32-b ● r32-b ` 4647 ) (just ksr)
                  ≡ nothing ) ) )
         → ⊥
g94-pin✗ ( ksr , ( q , q₂ ) ) =
  ⊥-elim (just≢nothing (trans (sym q) g94-star✗))
```

```agda
-- ## (95) THE LAST CASE-MAP FAMILY MEASURED: STAR OVER A
--   PAIR-FREE BODY. The left ` d2★ `: its `RP` is YES (the
--   star-cons pair — the row's `rp` HYPOTHESIS holds here), its
--   record is `lift-min` POSITIVE (kind 3), and its zero test is
--   provably NO (`g83-¬d2★`, `★-min-bound`) — so unlike the (91)
--   family the BRIDGE ARM IS REACHED, and its outcome was the
--   open fact. MEASURED at six right kinds — letter, pair-carrying
--   positive, the OTHER star, the zero-class right, the (89)-(B)
--   no-slack regex, and a pair-free plain right (its `inj₂` KGap
--   fed in): the bridge AND the oracle PUBLISH at EVERY node.
--   CLASSES recorded (kind bits): POSITIVE records over the
--   letter, ` L1 `, the regex and the pair-free right; ZERO
--   records over the two stars — ★ over ★ with BOTH bodies
--   pair-free sits at ZERO, no related body needed (contrast (90),
--   which asked one). THE ISOLATION: over the letter ` b ` a star
--   with a PAIR-CARRYING body DECLINES (`g89-bridge-nothing`) and
--   a star with a PAIR-FREE body PUBLISHES (`g95-n1-rn`); at the
--   pair-carrying star every OTHER right publishes ((92),(93)).
--   The (89) decline is neither a star effect nor a right effect
--   — it is a BODY×RIGHT interaction, pinned between the two
--   measured shapes. Full verdicts print at the family's sharpest
--   nodes. What stays open: NO LAW covers these lefts
--   (`KnownM?-★rel` and `●-row★-core-★` both ask exactly the body
--   pair that is ABSENT) — after (95) the machine is silent
--   NOWHERE on the case map; every remaining open item is a
--   PROOF.
-- The left: ` d2★ ` — star over a PAIR-FREE body. Its record is
--   `lift-min` with a POSITIVE key (`g84-rec-d2★`, kind 3 by
--   `g80-k-d2★`-style), its `RP` is YES (the star-cons pair — the
--   row's `rp` hypothesis holds here), and its zero test is
--   provably NO (`g83-¬d2★`, `★-min-bound`). So unlike the (91)
--   family, the BRIDGE ARM IS REACHED: the outcome is the open
--   fact. MEASURE, both polarities honestly.

g95-rp★ : RP r32-d2★
g95-rp★ = g64-rp✓ r32-d2★ refl

g95-ks★ : KGap r32-d2★
g95-ks★ = g64-kr r32-d2★ refl

-- (i) over the LETTER ` b ` — the (89) comparison point (there a
--   RELATED-body star DECLINED over this right):
g95-n1 : RE
g95-n1 = ( r32-d2★ ● r32-b ` 4660 )

g95-n1-rn : is-just ( ●-min-★rn-go {s = r32-b} {4660} r32-d2★
                        (just g89-ks-b) ) ≡ true
g95-n1-rn = refl

g95-n1-mach : is-just (KnownM? g95-n1) ≡ true
g95-n1-mach = refl

-- (ii) over the PAIR-CARRYING bounded-positive ` L1 `:
g95-n2 : RE
g95-n2 = ( r32-d2★ ● r32-L1 ` 4661 )

g95-n2-rn : is-just ( ●-min-★rn-go {s = r32-L1} {4661} r32-d2★
                        (just g93-ksL1) ) ≡ true
g95-n2-rn = refl

g95-n2-mach : is-just (KnownM? g95-n2) ≡ true
g95-n2-mach = refl

-- (iii) over the UNBOUNDED-POSITIVE star ` d2★ ` (★ over ★, both
--   pair-free-body — (90)'s ★★ fact needed related bodies):
g95-n3 : RE
g95-n3 = ( r32-d2★ ● r32-d2★ ` 4662 )

g95-n3-rn : is-just ( ●-min-★rn-go {s = r32-d2★} {4662} r32-d2★
                        (just g93-ksD) ) ≡ true
g95-n3-rn = refl

g95-n3-mach : is-just (KnownM? g95-n3) ≡ true
g95-n3-mach = refl

-- (iv) over a ZERO-class right (` r34-S1 `, kind 2 by `g80-k-S1`):
g95-n4 : RE
g95-n4 = ( r32-d2★ ● r34-S1 ` 4663 )

g95-n4-rn : is-just ( ●-min-★rn-go {s = r34-S1} {4663} r32-d2★
                        (just (g64-kr r34-S1 refl)) ) ≡ true
g95-n4-rn = refl

g95-n4-mach : is-just (KnownM? g95-n4) ≡ true
g95-n4-mach = refl

-- (v) over the (89)-(B) NO-SLACK regex ` c + (c●d) ` (the (91)
--   right, pair-carrying):
g95-n5 : RE
g95-n5 = ( r32-d2★ ● g89-rx ` 4664 )

g95-n5-rn : is-just ( ●-min-★rn-go {s = g89-rx} {4664} r32-d2★
                        (just (g64-kr g89-rx refl)) ) ≡ true
g95-n5-rn = refl

g95-n5-mach : is-just (KnownM? g95-n5) ≡ true
g95-n5-mach = refl

-- (vi) over a PAIR-FREE plain right (` r32-d2 ` — its KGap is the
--   `inj₂` ¬NRP option):
g95-n6 : RE
g95-n6 = ( r32-d2★ ● r32-d2 ` 4665 )

g95-n6-rn : is-just ( ●-min-★rn-go {s = r32-d2} {4665} r32-d2★
                        (just (g64-kr r32-d2 refl)) ) ≡ true
g95-n6-rn = refl

g95-n6-mach : is-just (KnownM? g95-n6) ≡ true
g95-n6-mach = refl

-- CLASS CAPTURE, measured (the probe device read them all at once):
--   over the letter and over the pair-carrying/positive rights the
--   node record is POSITIVE (kind 3); over the star and over the
--   zero-class right the node record is ZERO (kind 2) — ★ over ★
--   with BOTH bodies pair-free still sits at ZERO, no related body
--   needed (contrast (90), which required one):
g95-n1-kind : g80-kind g95-n1 ≡ 3
g95-n1-kind = refl

g95-n2-kind : g80-kind g95-n2 ≡ 3
g95-n2-kind = refl

g95-n3-kind : g80-kind g95-n3 ≡ 2
g95-n3-kind = refl

g95-n4-kind : g80-kind g95-n4 ≡ 2
g95-n4-kind = refl

g95-n5-kind : g80-kind g95-n5 ≡ 3
g95-n5-kind = refl

g95-n6-kind : g80-kind g95-n6 ≡ 3
g95-n6-kind = refl

-- HEADLINES at the two sharpest nodes — the full verdict prints
--   for the first time at a pair-free-body star left:
g95-dec1 : is-just (dec-Iso? g95-n1) ≡ true
g95-dec1 = refl

g95-dec3 : is-just (dec-Iso? g95-n3) ≡ true
g95-dec3 = refl
```

```agda
-- ## (96) THE (95) FAMILY NOW PROVED: THE LAW RESTATES THE
--   BATTERY. Both laws from SumDriver, instantiated at the (95)
--   nodes: the row-claim `h` (the bridge declines) is REFUTED BY
--   LAW at every node the laws reach. The bounded law asks only
--   that the right carries NO star (`Unbounded` has exactly the
--   star/●/+ constructors — a star-free shape refutes it by
--   pattern matching, `g96-¬U*`); the zero-min law asks only the
--   measured zero bit. THE LIMIT, stated: ` d2★ ● d2★ ` — its
--   right is UNBOUNDED (no `¬U`: `u-⋆` inhabits) and its record
--   is POSITIVE (the measured zero test is NO) — neither
--   hypothesis applies; the chain answers there at a LATER arm
--   (the node publishes, kind 2, `g95-n3-rn`/`g95-n3-kind`), and
--   a law for that arm is the family's remaining edge.

-- The boundedness refutations, READ OFF the shapes:
g96-¬U$ : ∀ { c loc } → Unbounded ( $ c ` loc ) → ⊥
g96-¬U$ ()

g96-¬U-● : ∀ { l s loc } → ( Unbounded l → ⊥ ) → ( Unbounded s → ⊥ )
  → Unbounded ( l ● s ` loc ) → ⊥
g96-¬U-● ¬Ul _ (StarBound.u-●l u) = ¬Ul u
g96-¬U-● _ ¬Us (StarBound.u-●r u) = ¬Us u

g96-¬U-+ : ∀ { l s loc } → ( Unbounded l → ⊥ ) → ( Unbounded s → ⊥ )
  → Unbounded ( l + s ` loc ) → ⊥
g96-¬U-+ ¬Ul _ (StarBound.u-+l u) = ¬Ul u
g96-¬U-+ _ ¬Us (StarBound.u-+r u) = ¬Us u

g96-¬U-b2 : Unbounded r32-b2 → ⊥
g96-¬U-b2 = g96-¬U-● g96-¬U$ g96-¬U$

g96-¬U-L1 : Unbounded r32-L1 → ⊥
g96-¬U-L1 = g96-¬U-+ g96-¬U-b2 g96-¬U$

g96-¬U-rx : Unbounded g89-rx → ⊥
g96-¬U-rx = g96-¬U-+ g96-¬U$ (g96-¬U-● g96-¬U$ g96-¬U$)

g96-¬U-d2 : Unbounded r32-d2 → ⊥
g96-¬U-d2 = g96-¬U-● g96-¬U$ g96-¬U$

-- (i) over the LETTER — the (89) right: there a RELATED-body star
--   declines (`g89-bridge-nothing`); with a PAIR-FREE body the
--   bridge publishes BY LAW:
g96-row-n1 : ( h : ●-min-★rn-go {s = r32-b} {4660} r32-d2★
                 (just g89-ks-b) ≡ nothing ) → ⊥
g96-row-n1 h = ●-rn-★¬rp r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g89-ks-b
                 g96-¬U$ h

-- (ii) over ` L1 ` (bounded, pair-carrying):
g96-row-n2 : ( h : ●-min-★rn-go {s = r32-L1} {4661} r32-d2★
                 (just g93-ksL1) ≡ nothing ) → ⊥
g96-row-n2 h = ●-rn-★¬rp r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g93-ksL1
                 g96-¬U-L1 h

-- (iv) over the ZERO-class right ` r34-S1 ` — UNBOUNDED, the
--   bounded law silent; the zero-min law answers on the measured
--   zero bit (kind 2, `g95-n4-kind`):
g96-row-n4 : ( h : ●-min-★rn-go {s = r34-S1} {4663} r32-d2★
                 (just (g64-kr r34-S1 refl)) ≡ nothing ) → ⊥
g96-row-n4 h = ●-rn-★0ʳ r32-d2 nε-r32-d2 1710 (g64-kr r34-S1 refl)
                 refl h

-- (v) over the (89)-(B) NO-SLACK regex ` c + (c●d) `:
g96-row-n5 : ( h : ●-min-★rn-go {s = g89-rx} {4664} r32-d2★
                 (just (g64-kr g89-rx refl)) ≡ nothing ) → ⊥
g96-row-n5 h = ●-rn-★¬rp r32-d2 nε-r32-d2 1710 g90-¬rp-d2
                 (g64-kr g89-rx refl) g96-¬U-rx h

-- (vi) over the PAIR-FREE plain right ` d2 ` (the `inj₂` KGap —
--   NO minimum asked anywhere):
g96-row-n6 : ( h : ●-min-★rn-go {s = r32-d2} {4665} r32-d2★
                 (just (g64-kr r32-d2 refl)) ≡ nothing ) → ⊥
g96-row-n6 h = ●-rn-★¬rp r32-d2 nε-r32-d2 1710 g90-¬rp-d2
                 (g64-kr r32-d2 refl) g96-¬U-d2 h

-- THE GAP, pinned at node (iii) ` d2★ ● d2★ `: both law
--   hypotheses FAIL there —
g96-✗-U3 : ( Unbounded r32-d2★ → ⊥ ) → ⊥
g96-✗-U3 ¬U = ⊥-elim (¬U StarBound.u-⋆)

g96-✗-z3 : is-just (zeroMin? g93-ksD) ≡ false
g96-✗-z3 = refl
```

```agda
-- ## (97) THE (96) GAP CLOSED BY LAW: node (iii) ` d2★ ● d2★ ` —
--   the only battery node NEITHER (96) law reached (unbounded
--   right, zero test NO) — falls to the MEET-ARM law `●-rn-★pmp`.
--   The hypothesis is the meet DECISION `cat-zero-pmp?` — the (64)
--   mechanism, run here at the battery's own pair: at a PAIR-FREE
--   body the right's PUMP DESCRIPTOR is the whole input, and a
--   star right carries one ALWAYS (Semilinear: a period leaf
--   anywhere → the construction, always YES) whatever its body.
--   Together the three laws — bounded right (`●-rn-★¬rp`), zero-min
--   right (`●-rn-★0ʳ`), pump-descriptor right (`●-rn-★pmp`) —
--   cover EVERY node of the (95) battery: the whole case-map
--   family of star-over-pair-free-body lefts is now DERIVED, not
--   just measured.

g97-pmp : is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 4662 r32-d2★)
            ≡ true
g97-pmp = refl

-- (iii) `g95-n3-rn` restated as a COROLLARY (compare `g96-row-n*`):
g97-row-n3 : ( h : ●-min-★rn-go {s = r32-d2★} {4662} r32-d2★
                 (just g93-ksD) ≡ nothing ) → ⊥
g97-row-n3 h = ●-rn-★pmp r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g93-ksD
                 g97-pmp h

-- THE LAW BEYOND THE BATTERY — a NEVER-MEASURED node: star over a
--   PAIR-FREE body over a star over a RELATED body ` mb★ ` (the
--   (89) left's own body!): the arm asks NOTHING of the right's
--   body, and the (91)/(89) machinery supplies its record. Law +
--   measurement + oracle all agree at the new shape:
g97-n7 : RE
g97-n7 = ( r32-d2★ ● r32-mb★ ` 4666 )

g97-ksmb★ : KGap r32-mb★
g97-ksmb★ = g64-kr r32-mb★ g89-kr★

g97-pmp7 : is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 4666 r32-mb★)
             ≡ true
g97-pmp7 = refl

g97-n7-law : ( h : ●-min-★rn-go {s = r32-mb★} {4666} r32-d2★
                 (just g97-ksmb★) ≡ nothing ) → ⊥
g97-n7-law h = ●-rn-★pmp r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g97-ksmb★
                 g97-pmp7 h

g97-n7-rn : is-just ( ●-min-★rn-go {s = r32-mb★} {4666} r32-d2★
                        (just g97-ksmb★) ) ≡ true
g97-n7-rn = refl

g97-n7-mach : is-just (KnownM? g97-n7) ≡ true
g97-n7-mach = refl

-- CLASS AGREEMENT: the meet arm publishes a ZERO record — the
--   machine's own class read at the new node matches (compare
--   `g95-n3-kind`, same arm at node (iii)):
g97-n7-kind : g80-kind g97-n7 ≡ 2
g97-n7-kind = refl
```

```agda
-- ## (98) THE ORACLE SIDE OF THE FAMILY, NOW BY LAW: (95) MEASURED
--   `KnownM?` publishing at every battery node, but the only star
--   law (91) had, `KnownM?-★rel`, asked the BODY ORDER PAIR these
--   lefts do not have, so those bits stood as measurements. The
--   three transfer laws discharge the ORACLE hypothesis directly:
--   behind the oracle prefix they run the (96)/(97) chain mirror AT
--   THE STRENGTHENED RECORDS (`just kL`, `just ks₁` — the values
--   the oracle's own clause computed); every arm closes by the
--   same hypotheses as the bridge law, and the right-known bit is
--   discharged by the very measurement that built the right's
--   KGap. The measured `g95-n*-mach` bits become corollaries.

g98-hs : ∀ { r : RE } → ( p : is-just (KnownM? r) ≡ true )
       → ( KnownM? r ≡ nothing ) → ⊥
g98-hs {r} p q = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) q p))

-- (i) the (89) right ` b ` with a PAIR-FREE body — contrast the
--   (89) node ` d2●★ ● b ` where the oracle DECLINES; the SAME
--   right under a pair-free-body star publishes by law:
g98-row-n1 : ( h : KnownM? g95-n1 ≡ nothing ) → ⊥
g98-row-n1 h = KnownM?-★¬rp r32-d2 nε-r32-d2 1710 (g98-hs refl)
                 g90-¬rp-d2 g96-¬U$ h

-- (ii) over ` L1 `:
g98-row-n2 : ( h : KnownM? g95-n2 ≡ nothing ) → ⊥
g98-row-n2 h = KnownM?-★¬rp r32-d2 nε-r32-d2 1710 (g98-hs refl)
                 g90-¬rp-d2 g96-¬U-L1 h

-- (iii) ★ over ★ — the (97) pump route lifted to the oracle:
g98-row-n3 : ( h : KnownM? g95-n3 ≡ nothing ) → ⊥
g98-row-n3 h = KnownM?-★pmp r32-d2 nε-r32-d2 1710 (g98-hs refl)
                 g90-¬rp-d2 g97-pmp h

-- (iv) over the zero-class right — the value-level zero bit (the
--   `●-row★-0ʳ` form; the machine's own record answers):
g98-row-n4 : ( h : KnownM? g95-n4 ≡ nothing ) → ⊥
g98-row-n4 h = KnownM?-★0ʳ r32-d2 nε-r32-d2 1710 g80-S1 refl h

-- (v) the (89)-(B) no-slack regex:
g98-row-n5 : ( h : KnownM? g95-n5 ≡ nothing ) → ⊥
g98-row-n5 h = KnownM?-★¬rp r32-d2 nε-r32-d2 1710 (g98-hs refl)
                 g90-¬rp-d2 g96-¬U-rx h

-- (vi) the pair-free plain right:
g98-row-n6 : ( h : KnownM? g95-n6 ≡ nothing ) → ⊥
g98-row-n6 h = KnownM?-★¬rp r32-d2 nε-r32-d2 1710 (g98-hs refl)
                 g90-¬rp-d2 g96-¬U-d2 h

-- and the never-measured node (iii′) ` d2★ ● mb★ ` of (97),
--   oracle half — its bit `g89-kr★` is the (89) star-record bit:
g98-n7-law : ( h : KnownM? g97-n7 ≡ nothing ) → ⊥
g98-n7-law h = KnownM?-★pmp r32-d2 nε-r32-d2 1710 (g98-hs g89-kr★)
                 g90-¬rp-d2 g97-pmp7 h

-- THE (95) FAMILY IS NOW CLOSED ON BOTH SIDES: bridge AND oracle
--   published by LAW at every node of the case map — the kind bits
--   `g95-*-kind`/`g97-n7-kind` record WHICH arm publishes; the
--   measured `g95-n*-mach`/`g97-n7-mach` bits are now IMPLIED,
--   each a specialisation of a law.
```
```agda
-- ## (99) THE RESIDUAL HUNT AT THE PAIR-FREE-BODY-STAR FAMILY — A
--   MEASURED NEGATIVE (ten nodes). The (96)/(97)/(98) laws close the
--   node ` d2★ ● s ` whenever ONE of three facts about the right
--   holds: the right is BOUNDED (the (96) hypothesis `¬Us`), its
--   record's zero test PASSES (the value-level zero arm), or its
--   meet DECISION `cat-zero-pmp?` PUBLISHES (the (97) pump, no
--   boundedness asked). The row's residual is a right REFUTING ALL
--   THREE at once. This battery hunts it with ten adversarial rights:
--   a bare star, a star as each child of `●`, a `+` into a star, a
--   star over a `●` body (with and without an order pair), `●` of
--   stars, and a BOUNDED positive-record right as the control.
--   Locations 5100–5116, 5201–5213 are fresh in the `r32` family.

g99-S1 : RE
g99-S1 = ( r32-b * RE.ε∉$ ` 5101 )
g99-S2 : RE
g99-S2 = ( r32-d2★ ● r32-b ` 5102 )
g99-S3 : RE
g99-S3 = ( r32-b + g99-S1 ` 5103 )
g99-S4 : RE
g99-S4 = ( r32-d2 ● r32-d2★ ` 5104 )
g99-S5 : RE
g99-S5 = ( g99-S1 ● g99-S1 ` 5105 )
g99-S6 : RE
g99-S6 = ( ( r32-b ● r32-c ` 5100 ) * (RE.ε∉fst RE.ε∉$) ` 5106 )
g99-S7 : RE
g99-S7 = ( ( r32-d2 ● r32-d ` 5110 ) * (RE.ε∉snd RE.ε∉$) ` 5111 )
g99-S8 : RE
g99-S8 = ( g99-S6 ● r32-d ` 5112 )
g99-S9 : RE
g99-S9 = ( ( r32-b * RE.ε∉$ ` 5113 ) ● r32-d2★ ` 5114 )
g99-S10 : RE
g99-S10 = ( r32-d + ( r32-c ● r32-d ` 5115 ) ` 5116 )

g99-n1 : RE
g99-n1 = ( r32-d2★ ● g99-S1 ` 5201 )
g99-n2 : RE
g99-n2 = ( r32-d2★ ● g99-S2 ` 5202 )
g99-n3 : RE
g99-n3 = ( r32-d2★ ● g99-S3 ` 5203 )
g99-n4 : RE
g99-n4 = ( r32-d2★ ● g99-S4 ` 5204 )
g99-n5 : RE
g99-n5 = ( r32-d2★ ● g99-S5 ` 5205 )
g99-n6 : RE
g99-n6 = ( r32-d2★ ● g99-S6 ` 5206 )
g99-n7 : RE
g99-n7 = ( r32-d2★ ● g99-S7 ` 5210 )
g99-n8 : RE
g99-n8 = ( r32-d2★ ● g99-S8 ` 5211 )
g99-n9 : RE
g99-n9 = ( r32-d2★ ● g99-S9 ` 5212 )
g99-n10 : RE
g99-n10 = ( r32-d2★ ● g99-S10 ` 5213 )

-- The (96) hypothesis `¬Us` FAILS at the nine unbounded rights —
--   the witnesses inhabit `Unbounded`; it HOLDS at the control
--   (built from the (96) refutation combinators).
g99-u1 : Unbounded g99-S1
g99-u1 = StarBound.u-⋆
g99-u2 : Unbounded g99-S2
g99-u2 = StarBound.u-●l StarBound.u-⋆
g99-u3 : Unbounded g99-S3
g99-u3 = StarBound.u-+r StarBound.u-⋆
g99-u4 : Unbounded g99-S4
g99-u4 = StarBound.u-●r StarBound.u-⋆
g99-u5 : Unbounded g99-S5
g99-u5 = StarBound.u-●l StarBound.u-⋆
g99-u6 : Unbounded g99-S6
g99-u6 = StarBound.u-⋆
g99-u7 : Unbounded g99-S7
g99-u7 = StarBound.u-⋆
g99-u8 : Unbounded g99-S8
g99-u8 = StarBound.u-●l StarBound.u-⋆
g99-u9 : Unbounded g99-S9
g99-u9 = StarBound.u-●r StarBound.u-⋆
g99-¬U10 : Unbounded g99-S10 → ⊥
g99-¬U10 = g96-¬U-+ g96-¬U$ (g96-¬U-● g96-¬U$ g96-¬U$)

-- THE MEASUREMENT. Each vector is, in order: the node publishes;
--   the BRIDGE `●-min-★rn-go` publishes at the right's record (the
--   `●-row★-rn` hypothesis); the right's zero test; the pump
--   decision `cat-zero-pmp?`; the node's record kind is ZERO; the
--   right's record kind is ZERO. THE RESIDUAL IS NOT REALIZED at
--   any of the ten: the BRIDGE bit is TRUE everywhere — at all
--   nine UNBOUNDED rights the PUMP also fires (it declines only at
--   the bounded control), and the three rights whose zero test
--   PASSES (S3, S5, S9 — star structure forcing a zero record) are
--   zero-arm cases anyway; no right defeats all three hypotheses
--   at once. The vectors are the EXACT measured normal forms
--   (probe rounds 1–2, P99, corrected in-file).

g99-b1 : List Bool
g99-b1 =
    is-just (KnownM? g99-n1) ∷
    is-just (●-min-★rn-go {s = g99-S1} {5201} r32-d2★
               (KnownM? g99-S1)) ∷
    is-just (zeroMin? (g64-kr g99-S1 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5201 g99-S1) ∷
    (is-yes? (g80-kind g99-n1 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S1 Nat.≟ 2)) ∷ []
g99-b1✓ : g99-b1 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b1✓ = refl
g99-b2 : List Bool
g99-b2 =
    is-just (KnownM? g99-n2) ∷
    is-just (●-min-★rn-go {s = g99-S2} {5202} r32-d2★
               (KnownM? g99-S2)) ∷
    is-just (zeroMin? (g64-kr g99-S2 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5202 g99-S2) ∷
    (is-yes? (g80-kind g99-n2 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S2 Nat.≟ 2)) ∷ []
g99-b2✓ : g99-b2 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b2✓ = refl
g99-b3 : List Bool
g99-b3 =
    is-just (KnownM? g99-n3) ∷
    is-just (●-min-★rn-go {s = g99-S3} {5203} r32-d2★
               (KnownM? g99-S3)) ∷
    is-just (zeroMin? (g64-kr g99-S3 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5203 g99-S3) ∷
    (is-yes? (g80-kind g99-n3 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S3 Nat.≟ 2)) ∷ []
g99-b3✓ : g99-b3 ≡ ( true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [] )
g99-b3✓ = refl
g99-b4 : List Bool
g99-b4 =
    is-just (KnownM? g99-n4) ∷
    is-just (●-min-★rn-go {s = g99-S4} {5204} r32-d2★
               (KnownM? g99-S4)) ∷
    is-just (zeroMin? (g64-kr g99-S4 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5204 g99-S4) ∷
    (is-yes? (g80-kind g99-n4 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S4 Nat.≟ 2)) ∷ []
g99-b4✓ : g99-b4 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b4✓ = refl
g99-b5 : List Bool
g99-b5 =
    is-just (KnownM? g99-n5) ∷
    is-just (●-min-★rn-go {s = g99-S5} {5205} r32-d2★
               (KnownM? g99-S5)) ∷
    is-just (zeroMin? (g64-kr g99-S5 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5205 g99-S5) ∷
    (is-yes? (g80-kind g99-n5 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S5 Nat.≟ 2)) ∷ []
g99-b5✓ : g99-b5 ≡ ( true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [] )
g99-b5✓ = refl
g99-b6 : List Bool
g99-b6 =
    is-just (KnownM? g99-n6) ∷
    is-just (●-min-★rn-go {s = g99-S6} {5206} r32-d2★
               (KnownM? g99-S6)) ∷
    is-just (zeroMin? (g64-kr g99-S6 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5206 g99-S6) ∷
    (is-yes? (g80-kind g99-n6 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S6 Nat.≟ 2)) ∷ []
g99-b6✓ : g99-b6 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b6✓ = refl
g99-b7 : List Bool
g99-b7 =
    is-just (KnownM? g99-n7) ∷
    is-just (●-min-★rn-go {s = g99-S7} {5210} r32-d2★
               (KnownM? g99-S7)) ∷
    is-just (zeroMin? (g64-kr g99-S7 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5210 g99-S7) ∷
    (is-yes? (g80-kind g99-n7 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S7 Nat.≟ 2)) ∷ []
g99-b7✓ : g99-b7 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b7✓ = refl
g99-b8 : List Bool
g99-b8 =
    is-just (KnownM? g99-n8) ∷
    is-just (●-min-★rn-go {s = g99-S8} {5211} r32-d2★
               (KnownM? g99-S8)) ∷
    is-just (zeroMin? (g64-kr g99-S8 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5211 g99-S8) ∷
    (is-yes? (g80-kind g99-n8 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S8 Nat.≟ 2)) ∷ []
g99-b8✓ : g99-b8 ≡ ( true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ [] )
g99-b8✓ = refl
g99-b9 : List Bool
g99-b9 =
    is-just (KnownM? g99-n9) ∷
    is-just (●-min-★rn-go {s = g99-S9} {5212} r32-d2★
               (KnownM? g99-S9)) ∷
    is-just (zeroMin? (g64-kr g99-S9 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5212 g99-S9) ∷
    (is-yes? (g80-kind g99-n9 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S9 Nat.≟ 2)) ∷ []
g99-b9✓ : g99-b9 ≡ ( true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [] )
g99-b9✓ = refl
g99-b10 : List Bool
g99-b10 =
    is-just (KnownM? g99-n10) ∷
    is-just (●-min-★rn-go {s = g99-S10} {5213} r32-d2★
               (KnownM? g99-S10)) ∷
    is-just (zeroMin? (g64-kr g99-S10 refl)) ∷
    is-just (cat-zero-pmp? r32-d2 nε-r32-d2 1710 5213 g99-S10) ∷
    (is-yes? (g80-kind g99-n10 Nat.≟ 2)) ∷
    (is-yes? (g80-kind g99-S10 Nat.≟ 2)) ∷ []
g99-b10✓ : g99-b10 ≡ ( true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ [] )
g99-b10✓ = refl

-- EVERY NODE BY LAW: the measured bridge bits ARE the hypothesis of
--   `●-row★-rn`, so each node's decline is refuted by the bridge
--   law itself — the child-known bits are `refl` (every ` KnownM? `
--   call here answers `just`). The row's residual remains
--   MEASURED-EMPTY over the enlarged family: no right at this
--   family's left defeats all three law hypotheses at once.

g99-row-n1 : ( h : KnownM? g99-n1 ≡ nothing ) → ⊥
g99-row-n1 h = ●-row★-rn {l = r32-d2★} {g99-S1} {5201}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n2 : ( h : KnownM? g99-n2 ≡ nothing ) → ⊥
g99-row-n2 h = ●-row★-rn {l = r32-d2★} {g99-S2} {5202}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n3 : ( h : KnownM? g99-n3 ≡ nothing ) → ⊥
g99-row-n3 h = ●-row★-rn {l = r32-d2★} {g99-S3} {5203}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n4 : ( h : KnownM? g99-n4 ≡ nothing ) → ⊥
g99-row-n4 h = ●-row★-rn {l = r32-d2★} {g99-S4} {5204}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n5 : ( h : KnownM? g99-n5 ≡ nothing ) → ⊥
g99-row-n5 h = ●-row★-rn {l = r32-d2★} {g99-S5} {5205}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n6 : ( h : KnownM? g99-n6 ≡ nothing ) → ⊥
g99-row-n6 h = ●-row★-rn {l = r32-d2★} {g99-S6} {5206}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n7 : ( h : KnownM? g99-n7 ≡ nothing ) → ⊥
g99-row-n7 h = ●-row★-rn {l = r32-d2★} {g99-S7} {5210}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n8 : ( h : KnownM? g99-n8 ≡ nothing ) → ⊥
g99-row-n8 h = ●-row★-rn {l = r32-d2★} {g99-S8} {5211}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n9 : ( h : KnownM? g99-n9 ≡ nothing ) → ⊥
g99-row-n9 h = ●-row★-rn {l = r32-d2★} {g99-S9} {5212}
                 (g98-hs refl) (g98-hs refl) refl h
g99-row-n10 : ( h : KnownM? g99-n10 ≡ nothing ) → ⊥
g99-row-n10 h = ●-row★-rn {l = r32-d2★} {g99-S10} {5213}
                  (g98-hs refl) (g98-hs refl) refl h
```

```agda
-- ## (100) THE (34) LOCATION CAVEAT RE-MEASURED (settles `Row★-core-
--   free`). §7 (34)'s CAVEAT claims the identical battery at source
--   locations 200-249 has the bridge DECLINING at two nodes — which
--   would REFUTE `Row★-core-free` (the row's one-decline sharpening:
--   the bridge never declines at a related left over a published
--   right record). But the caveat's arithmetic does not reconcile:
--   `r34-rn` weights node 12 by `2248` (a typo for `2048`), so the
--   full-location all-published value is `1048775`, and `1048575` is
--   all-published at CORRECT weights — not a two-bit clearing under
--   either weighting. The lowered probe was never kept in the file.
--   This block rebuilds the (34) battery EXACTLY, shifted by −2000
--   (letters to 200-203, internals to 204-226, nodes to 230-249 —
--   identical ASTs, shifted sources), and re-measures the bridge mask
--   and the residual mask at CORRECT weights.

lo34-i : RE
lo34-i = $ 'i' ` 200
lo34-l : RE
lo34-l = $ 'l' ` 201
lo34-m : RE
lo34-m = $ 'm' ` 202
lo34-o : RE
lo34-o = $ 'o' ` 203
lo34-d2 : RE
lo34-d2 = ( lo34-m ● lo34-m ` 204 )
nε-lo34-d2 : ε∉ lo34-d2
nε-lo34-d2 = RE.ε∉snd RE.ε∉$
lo34-d2★ : RE
lo34-d2★ = ( lo34-d2 * nε-lo34-d2 ` 205 )
lo34-bc : RE
lo34-bc = ( RE._+_`_ lo34-i lo34-l 206 )
nε-lo34-bc : ε∉ lo34-bc
nε-lo34-bc = RE.ε∉_+_ RE.ε∉$ RE.ε∉$
lo34-bc★ : RE
lo34-bc★ = ( lo34-bc * nε-lo34-bc ` 207 )
lo34-bcs : RE
lo34-bcs = ( lo34-i ● lo34-l ` 208 )
lo34-dfs : RE
lo34-dfs = ( lo34-m ● lo34-o ` 224 )
lo34-bcdf : RE
lo34-bcdf = ( RE._+_`_ lo34-bcs lo34-dfs 225 )
nε-lo34-bcdf : ε∉ lo34-bcdf
nε-lo34-bcdf = RE.ε∉_+_ (RE.ε∉fst RE.ε∉$) (RE.ε∉fst RE.ε∉$)
lo34-bcdf★ : RE
lo34-bcdf★ = ( lo34-bcdf * nε-lo34-bcdf ` 226 )
lo34-L1 : RE
lo34-L1 = lo34-bc★
lo34-L2 : RE
lo34-L2 = lo34-bcdf★
lo34-L3 : RE
lo34-L3 = ( ( lo34-d2★ ● lo34-o ` 209 ) * RE.ε∉snd RE.ε∉$ ` 210 )
lo34-L4 : RE
lo34-L4 = ( RE._+_`_ lo34-bc★ lo34-m 211 )
lo34-L5 : RE
lo34-L5 = ( lo34-bc★ ● lo34-o ` 212 )
nε-lo34-d2cc : ε∉ ( RE._+_`_ lo34-d2 ( lo34-l ● lo34-l ` 213 ) 213 )
nε-lo34-d2cc = RE.ε∉_+_ nε-lo34-d2 (RE.ε∉fst RE.ε∉$)
lo34-L6 : RE
lo34-L6 = ( ( RE._+_`_ lo34-d2 ( lo34-l ● lo34-l ` 213 ) 213 )
              * nε-lo34-d2cc ` 214 )
lo34-S1 : RE
lo34-S1 = ( lo34-bc★ ● lo34-o ` 220 )
lo34-S2 : RE
lo34-S2 = ( lo34-o ● lo34-bc★ ` 221 )
lo34-S3 : RE
lo34-S3 = ( lo34-bcdf★ ● lo34-m ` 222 )
lo34-S4 : RE
lo34-S4 = ( RE._+_`_ lo34-bc★ lo34-d2★ 223 )
lo34-N01 : RE
lo34-N01 = ( lo34-L1 ● lo34-S1 ` 230 )
lo34-N02 : RE
lo34-N02 = ( lo34-L1 ● lo34-S2 ` 231 )
lo34-N03 : RE
lo34-N03 = ( lo34-L1 ● lo34-S3 ` 232 )
lo34-N04 : RE
lo34-N04 = ( lo34-L1 ● lo34-S4 ` 233 )
lo34-N05 : RE
lo34-N05 = ( lo34-L2 ● lo34-S1 ` 234 )
lo34-N06 : RE
lo34-N06 = ( lo34-L2 ● lo34-S2 ` 235 )
lo34-N07 : RE
lo34-N07 = ( lo34-L2 ● lo34-S3 ` 236 )
lo34-N08 : RE
lo34-N08 = ( lo34-L2 ● lo34-S4 ` 237 )
lo34-N09 : RE
lo34-N09 = ( lo34-L3 ● lo34-S1 ` 238 )
lo34-N10 : RE
lo34-N10 = ( lo34-L3 ● lo34-S2 ` 239 )
lo34-N11 : RE
lo34-N11 = ( lo34-L3 ● lo34-S3 ` 240 )
lo34-N12 : RE
lo34-N12 = ( lo34-L3 ● lo34-S4 ` 241 )
lo34-N13 : RE
lo34-N13 = ( lo34-L4 ● lo34-S1 ` 242 )
lo34-N14 : RE
lo34-N14 = ( lo34-L4 ● lo34-S3 ` 243 )
lo34-N15 : RE
lo34-N15 = ( lo34-L5 ● lo34-S1 ` 244 )
lo34-N16 : RE
lo34-N16 = ( lo34-L5 ● lo34-S2 ` 245 )
lo34-N17 : RE
lo34-N17 = ( lo34-L5 ● lo34-S3 ` 246 )
lo34-N18 : RE
lo34-N18 = ( lo34-L5 ● lo34-S4 ` 247 )
lo34-N19 : RE
lo34-N19 = ( lo34-L6 ● lo34-S1 ` 248 )
lo34-N20 : RE
lo34-N20 = ( lo34-L6 ● lo34-S3 ` 249 )

-- the two masks, CORRECT weights (bit k = 2^k): bridge publication,
--   and the residual conjunction (instance ∧ `●-goM` ∧ bridge all
--   declining). THE RESULT, MEASURED: `lo34-rn ≡ 1048575` — ALL
--   TWENTY bridge bits publish at the shifted battery — and the
--   residual is empty there too. The (34) CAVEAT was an artifact:
--   the `r34-rn` mask weights node 12 by `2248`, so its
--   all-published value is `1048775`; `1048575` is the CORRECT
--   all-published value, not a two-bit clearing. The bridge gate
--   of (34) therefore holds at BOTH AST layouts, and `Row★-core-
--   free` — the row's one-decline sharpening — stands UNREFUTED:
--   no measured node anywhere declines the bridge at a related
--   left over a published right record. It remains the row's open
--   question (and, per the (80) kind-split, it is only needed at
--   POSITIVE-record rights). (CORRECTION, (103) below: the
--   unscoped clauses overreach — the (89) node measures exactly
--   that decline and refutes the bare form; what this battery
--   establishes is the ABSENCE of such a decline at its own nodes.)
lo34-rn : ℕ
lo34-rn = r34-bit (r34-rn? lo34-L1 lo34-S1 230) * 1 + r34-bit (r34-rn? lo34-L1 lo34-S2 231) * 2
  + r34-bit (r34-rn? lo34-L1 lo34-S3 232) * 4 + r34-bit (r34-rn? lo34-L1 lo34-S4 233) * 8
  + r34-bit (r34-rn? lo34-L2 lo34-S1 234) * 16 + r34-bit (r34-rn? lo34-L2 lo34-S2 235) * 32
  + r34-bit (r34-rn? lo34-L2 lo34-S3 236) * 64 + r34-bit (r34-rn? lo34-L2 lo34-S4 237) * 128
  + r34-bit (r34-rn? lo34-L3 lo34-S1 238) * 256 + r34-bit (r34-rn? lo34-L3 lo34-S2 239) * 512
  + r34-bit (r34-rn? lo34-L3 lo34-S3 240) * 1024 + r34-bit (r34-rn? lo34-L3 lo34-S4 241) * 2048
  + r34-bit (r34-rn? lo34-L4 lo34-S1 242) * 4096 + r34-bit (r34-rn? lo34-L4 lo34-S3 243) * 8192
  + r34-bit (r34-rn? lo34-L5 lo34-S1 244) * 16384 + r34-bit (r34-rn? lo34-L5 lo34-S2 245) * 32768
  + r34-bit (r34-rn? lo34-L5 lo34-S3 246) * 65536 + r34-bit (r34-rn? lo34-L5 lo34-S4 247) * 131072
  + r34-bit (r34-rn? lo34-L6 lo34-S1 248) * 262144 + r34-bit (r34-rn? lo34-L6 lo34-S3 249) * 524288
lo34-rn-is : lo34-rn ≡ 1048575
lo34-rn-is = refl
lo34-resid : ℕ
lo34-resid = r34-bit (r34-resid? lo34-L1 lo34-S1 230) * 1 + r34-bit (r34-resid? lo34-L1 lo34-S2 231) * 2
  + r34-bit (r34-resid? lo34-L1 lo34-S3 232) * 4 + r34-bit (r34-resid? lo34-L1 lo34-S4 233) * 8
  + r34-bit (r34-resid? lo34-L2 lo34-S1 234) * 16 + r34-bit (r34-resid? lo34-L2 lo34-S2 235) * 32
  + r34-bit (r34-resid? lo34-L2 lo34-S3 236) * 64 + r34-bit (r34-resid? lo34-L2 lo34-S4 237) * 128
  + r34-bit (r34-resid? lo34-L3 lo34-S1 238) * 256 + r34-bit (r34-resid? lo34-L3 lo34-S2 239) * 512
  + r34-bit (r34-resid? lo34-L3 lo34-S3 240) * 1024 + r34-bit (r34-resid? lo34-L3 lo34-S4 241) * 2048
  + r34-bit (r34-resid? lo34-L4 lo34-S1 242) * 4096 + r34-bit (r34-resid? lo34-L4 lo34-S3 243) * 8192
  + r34-bit (r34-resid? lo34-L5 lo34-S1 244) * 16384 + r34-bit (r34-resid? lo34-L5 lo34-S2 245) * 32768
  + r34-bit (r34-resid? lo34-L5 lo34-S3 246) * 65536 + r34-bit (r34-resid? lo34-L5 lo34-S4 247) * 131072
  + r34-bit (r34-resid? lo34-L6 lo34-S1 248) * 262144 + r34-bit (r34-resid? lo34-L6 lo34-S3 249) * 524288
lo34-resid-is : lo34-resid ≡ zero
lo34-resid-is = refl
```

```agda
-- ## (103) SCOPE CORRECTION FOR (100)-(102): THE REFUTATION EXISTS,
--   AND IT IS THE (89) NODE. (100) closed with "no measured node
--   anywhere declines the bridge at a related left over a published
--   right record" and (101)/(102) recorded the base claim as
--   UNREFUTED - both FALSE as stated: the (89) counterexample is
--   exactly that measurement (`g89-bridge-nothing`, related star
--   `r32-mb★`, published letter record `g89-ks-b`), and at a star
--   left the bridge IS the base chain call (`●-min-★rn-base★`), so
--   (89) refutes `Row★-core-free`, `Row★-rn-never`, `Row★-rn-base`
--   AND `Row★-rn-arms` - all eight arms decline TOGETHER there.
--   The claims stand only SCOPED to the (33)/(34)-style battery
--   nodes (`lo34-rn ≡ 1048575`, `g99-*`: no decline at THOSE
--   nodes). THE SURVIVING FORM IS THE TWO-HYPOTHESIS `Row★-core`:
--   at (89) the record list with the left's record ANSWERS
--   (`g89-list-answers`), so the residual "list AND bridge
--   declining" stays measured-empty everywhere ((99)/(100) masks
--   `≡ 0`), exactly as the (34) reduce has always used it. The
--   (101)/(102) reductions remain valid implications but have a
--   REFUTED antecedent - `Row★-rn-complete` is vacuous. Direct
--   measurements at the (89) node, no conversion work needed (all
--   `refl`):

g103-chain-nothing : ●-goM-r0 {l = r32-mb★} {s = r32-b} {4613}
                      nothing (just g89-ks-b) (rp?✓ r32-mb★ refl)
                    ≡ nothing
g103-chain-nothing = refl

g103-rn-base✗ : Row★-rn-base → ⊥
g103-rn-base✗ rowbase = rowbase {l = r32-mb★} {r32-b} {4613}
                          refl g89-ks-b g103-chain-nothing

g103-rn-never✗ : Row★-rn-never → ⊥
g103-rn-never✗ never = never {l = r32-mb★} {r32-b} {4613}
                         g89-ks-b g89-bridge-nothing

-- All eight (102) arm bits at the node, each computed `refl` - the
--   octuple decline that (102)'s entry claimed unmeasured:
g103-rn-arms✗ : Row★-rn-arms → ⊥
g103-rn-arms✗ arms = arms {l = r32-mb★} {r32-b} {4613}
                       refl g89-ks-b
                       refl refl refl refl refl refl refl refl
```

```agda
-- ## (104) THE RECORD-BEARING CHAIN AT THE (89) NODE — the live
--   antecedent of `Row★-chain-rec`. (103) measured all eight arms of
--   the RECORD-FREE chain OFF at (89); (104) re-runs the two arms
--   that the left's record arms (`●-goM-d`, `●-min-pair-go`) with
--   `just g89-kl★`: the distance lift PUBLISHES (`g104-arm1`) — it
--   is the arm that answers — the pair-set arm still declines
--   (`g104-arm7`, measured bit `false`). So the armed chain
--   PUBLISHES at (89) (`g104-klc`): the record-armed localization
--   survives the one node that killed the record-free claim. The
--   left's own zero test is ON (`g104-klz`) — the list's zero arm,
--   what `g89-list-answers` runs through.

g104-klz : is-just (zeroMin? g89-kl★) ≡ true
g104-klz = refl

g104-klc : is-just (●-goM-r0 {l = r32-mb★} {s = r32-b} {4613}
                      (just g89-kl★) (just g89-ks-b) g89-rp★) ≡ true
g104-klc = refl

g104-arm1 : is-just (●-goM-d {l = r32-mb★} {s = r32-b} {4613}
                       (just g89-kl★) g89-rp★) ≡ true
g104-arm1 = refl

g104-arm7 : is-just (●-min-pair-go {s = r32-b} {4613} r32-mb★
                       (just g89-kl★) g89-ks-b) ≡ false
g104-arm7 = refl
```

```agda
-- ## (105) THE CLASS ROUTER `●-row★-core-★-cls`, INSTANTIATED ON
--   ITS BRANCHES — the `Row★-core` hypothesis pair refuted at
--   bare-star lefts by ONE call, the family chosen by the router's
--   own `rp? m` split. The class argument is a pattern (bit or
--   refutation), never an equation: at a `⊥` goal no with-split
--   abstracts occurrences, so the (102) bridging is unavailable
--   here (measured); patterns carry data and the proof needs none.

-- Branch 1, the (90) path — the (89) node itself: the router's
--   split finds the RELATED body; the class argument is never read.
--   (The list side closes at this node ALWAYS — restating
--   `g90-core✗` through the router.)
g105-core-n89 : ( g : ●-goM {l = r32-mb★} {s = r32-b} {4613}
                    (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
              → ⊥
g105-core-n89 g = ●-row★-core-★-cls {s = r32-b} {4613}
                    ( r32-b + r32-b2 ` 1711 )
                    (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
                    g89-rp★ g89-kl★ g89-ks-b g g89-bridge-nothing
                    (inj₂ (inj₁ g96-¬U$))

-- Branch 2, the (96) bounded path — (95)-node (i): pair-free body
--   over the BOUNDED letter right.
g105-core-n1 : ( g : ●-goM {l = r32-d2★} {s = r32-b} {4660}
                   (just g93-ksD) (just g89-ks-b) (g64-rp✓ r32-d2★ refl)
                   ≡ nothing )
             → ( h : ●-min-★rn-go {s = r32-b} {4660} r32-d2★
                       (just g89-ks-b) ≡ nothing )
             → ⊥
g105-core-n1 g h = ●-row★-core-★-cls {s = r32-b} {4660}
                     r32-d2 nε-r32-d2 1710 (g64-rp✓ r32-d2★ refl)
                     g93-ksD g89-ks-b g h (inj₂ (inj₁ g96-¬U$))

-- Branch 3, the (97) meet-decision path — node (iii): pair-free
--   body over the star right, UNBOUNDED, answered by the (64)
--   computed decision bit `g97-pmp`.
g105-core-n3 : ( g : ●-goM {l = r32-d2★} {s = r32-d2★} {4662}
                   (just g93-ksD) (just g93-ksD) (g64-rp✓ r32-d2★ refl)
                   ≡ nothing )
             → ( h : ●-min-★rn-go {s = r32-d2★} {4662} r32-d2★
                       (just g93-ksD) ≡ nothing )
             → ⊥
g105-core-n3 g h = ●-row★-core-★-cls {s = r32-d2★} {4662}
                     r32-d2 nε-r32-d2 1710 (g64-rp✓ r32-d2★ refl)
                     g93-ksD g93-ksD g h (inj₂ (inj₂ g97-pmp))
```

```agda
-- ## (106) FRONTIER CELL 2, MEASURED — A MEASURED-EMPTY HUNT.
--   (105) left one star-left cell without law: an UNBOUNDED right
--   whose meet decision `cat-zero-pmp?` DECLINES and whose record
--   zero test declines. Reading `cat-zero-pmp?` structurally: the
--   meet arm declines at BOUNDED descriptors and EXACTLY at
--   DESCRIPTOR-UNDECIDABLE rights (`Sem-side (lenSL s) ≡ nothing`)
--   — the (80)/§9 terrain. The hunt: (a) the §9 measured
--   undecidable regex ` mc2 ` completes the row INSTANCE (its
--   record EXISTS) but NOT the cell — its record carries a ZERO
--   minimum, so the right-zero arm (the (79) class) answers at
--   ` d2★ ● mc2 `: every bit of the octad beyond arm 0 is moot,
--   and the bridge, the ARMED chain and the full machine all
--   publish. (b) The cell needs kind (iii) (ZERO-free record) =
--   one word per length; the constructed zero-free unbounded
--   language (parity-shifted pumps, one word per length) turns
--   out DESCRIBABLE — the descriptor merges the union — and its
--   node is answered by the meet arm. (c) Grammar note: nested
--   stars cannot even be written — ` _*_`_ asks `ε∉ r` and any
--   inner star contains ε — so the exotic-pump syntax that could
--   break the descriptor over a single-word pump does not exist.
--   MEASURED CONCLUSION: no constructed right inhabits the cell;
--   every undecidable right found carries same-length collisions
--   (a zero minimum, answered at arm 0), and every zero-free
--   unbounded right found is pump-describable (the meet arm
--   publishes). The cell remains a legal open shape, not a
--   measured one.

g106-S : RE
g106-S = Semilinear.mc2

g106-nd : is-just (Sem-side (lenSL g106-S)) ≡ false
g106-nd = refl

g106-ub : Unbounded g106-S
g106-ub = StarBound.u-⋆

g106-pmp : is-just ( cat-zero-pmp? r32-d2 nε-r32-d2 1710 5301 g106-S )
             ≡ false
g106-pmp = refl

-- the right's own record: does the oracle stall at it?
g106-hs? : is-just (KnownM? g106-S) ≡ true
g106-hs? = refl
```

```agda
-- the record EXISTS (`g106-hs?`) — so the row instance is complete.
g106-ks : KGap g106-S
g106-ks = g64-kr g106-S g106-hs?

-- the zero test, the bridge, and the ARMED chain at the node —
--   guesses of `true` below; measured values read from the errors.
g106-zm : is-just (zeroMin? g106-ks) ≡ true
g106-zm = refl

g106-rn : is-just ( ●-min-★rn-go {s = g106-S} {5301} r32-d2★
                      (just g106-ks) ) ≡ true
g106-rn = refl

g106-klc : is-just ( ●-goM-r0 {l = r32-d2★} {s = g106-S} {5301}
                       (just g93-ksD) (just g106-ks)
                       (g64-rp✓ r32-d2★ refl) ) ≡ true
g106-klc = refl

-- and the full machine at the node:
g106-mach : is-just (KnownM? ( r32-d2★ ● g106-S ` 5301 )) ≡ true
g106-mach = refl
```

```agda
-- mc2 does NOT complete the cell: its record carries a ZERO minimum
--   (`g106-zm` = ON) — the (79) value-level class answers the row
--   instance there, at the RIGHT-zero arm (`g106-rn`, `g106-klc`,
--   `g106-mach` all ON). The cell needs kind (iii): a ZERO-FREE
--   record. Zero-free = ONE word per length. Construction (b):
--   even-length powers of ` a a ` plus odd-length ` b ( a a )ᵏ ` —
--   disjoint length sets, one word per length, pumps parity-shifted
--   (the merge the descriptor would have to do).

g106-A : RE
g106-A = ( ( $ 'a' ` 5310 ) ● ( $ 'a' ` 5311 ) ` 5312 )

g106-A★ : RE
g106-A★ = ( g106-A * ( RE.ε∉fst RE.ε∉$ ) ` 5313 )

g106-B : RE
g106-B = ( ( $ 'b' ` 5314 ) ● g106-A★ ` 5315 )

g106-S2 : RE
g106-S2 = ( g106-A★ + g106-B ` 5316 )

g106-nd2 : is-just (Sem-side (lenSL g106-S2)) ≡ true
g106-nd2 = refl

g106-ub2 : Unbounded g106-S2
g106-ub2 = StarBound.u-+l StarBound.u-⋆

-- does the oracle publish its record? (MEASURED, the guess flipped:
--   the descriptor DOES merge the parity-shifted pumps — a negative
--   for the construction search: the zero-free unbounded languages
--   built here are all DESCRIBABLE.)
g106-hs2? : is-just (KnownM? g106-S2) ≡ true
g106-hs2? = refl

-- and the meet arm publishes at a node over S2 — the (97) law
--   covers this shape too:
g106-pmp2 : is-just ( cat-zero-pmp? r32-d2 nε-r32-d2 1710 5317 g106-S2 )
              ≡ true
g106-pmp2 = refl
```

```agda
-- ## (107) THE RESIDUAL PAIR REFUTED BY THE LEFT'S CLASS — THE
--   COMPOSITE-LEFT FRONTIER, CELL 1'S ZERO-GAP FAMILY. The (105)
--   router closed star lefts through the RIGHT side (zero bit /
--   boundedness / meet decision). The mirror resource is the LEFT's
--   own (79) class: at a left that IS a gap-zero language AND
--   carries a published record, the record's zero test cannot
--   decline (`zeroMin?-yes` / the class refutes an `inj₂` verdict)
--   — and the passed test fires the list's first arm (`●-row★-
--   core-0ˡ-cls`), so no residual PAIR assembles there whatever
--   the right or the bridge does. The class calculus (driver, same
--   increment) now covers COMPOSITE lefts: a related-body star is
--   in the class (`ZeroGap-★rel`, (90)'s pair rule as a class
--   rule), and the class passes through `●` on EITHER side and
--   through `+` from EITHER leg (`ZeroGap-●ˡ`/`-+ˡ`/`-+ʳ`, with
--   `ZeroGap-●ʳ` from (79)). §7 (107) runs the law at the (89)
--   node through a SECOND route and at the (92) open family — the
--   (92)-(A) padded node is the headline: its bridge decline is
--   LIVE (`g92-n5✗`, the one measured decline outside (89)), so
--   its residual pair was never refuted by any bridge-side law —
--   the left-class rule is the first law at that node.

-- THE CLASS at the (89) star and up/through the composites.
g107-zc1 : ZeroGap r32-mb★
g107-zc1 = ZeroGap-★rel g90-rp-mb

g107-zc2 : ZeroGap ( r32-b ● r32-mb★ ` 4612 )
g107-zc2 = ZeroGap-●ʳ g107-zc1

g107-zc3 : ZeroGap ( r32-mb★ ● r32-b ` 4740 )
g107-zc3 = ZeroGap-●ˡ g107-zc1

g107-zc4 : ZeroGap ( r32-b + r32-mb★ ` 4630 )
g107-zc4 = ZeroGap-+ʳ g107-zc1

-- the class, reflected on the records (what the (79) corollary
--   consumes): these lefts' zero tests pass — no measurement, a
--   CONSEQUENCE of the class.
g107-zm2 : zm? (KnownM? ( r32-b ● r32-mb★ ` 4612 )) ≡ true
g107-zm2 = zm?-class g107-zc2 refl

-- The (89) node again — the ONE node with a measured bridge
--   decline — refuted through the list side and the left's class:
--   a SECOND, independent route (the (105) one used the (90)
--   related-body law; the two read different hypotheses).
g107-core-n89 : ( g : ●-goM {l = r32-mb★} {s = r32-b} {4613}
                     (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
               → ⊥
g107-core-n89 g = ●-row★-core-0ˡ-cls r32-mb★ g89-rp★ g89-kl★ g89-ks-b
                    g g89-bridge-nothing g107-zc1

-- THE (92)-(A) PADDED NODE — the headline. Its bridge DECLINES
--   (`g92-n5✗`), so no bridge-side law ever applied to its
--   residual; the left-class rule refutes the pair. The left's
--   record exists (the `refl` in `g107-klR` below MEASURES that
--   bit), its pair too.
g107-klR : KGap ( r32-b ● r32-mb★ ` 4612 )
g107-klR = g64-kr ( r32-b ● r32-mb★ ` 4612 ) refl

g107-rpR : RP ( r32-b ● r32-mb★ ` 4612 )
g107-rpR = g64-rp✓ ( r32-b ● r32-mb★ ` 4612 ) refl

g107-core-n5 : ( g : ●-goM {l = r32-b ● r32-mb★ ` 4612} {s = r32-b}
                    {4613}
                    (just g107-klR) (just g89-ks-b) g107-rpR ≡ nothing )
             → ⊥
g107-core-n5 g = ●-row★-core-0ˡ-cls ( r32-b ● r32-mb★ ` 4612 )
                   g107-rpR g107-klR g89-ks-b g g92-n5✗ g107-zc2

-- THE (92)-(B) OPEN FAMILY, two shapes over the kind-(iii) right
--   ` d2★ ` (UNBOUNDED, POSITIVE record — the (105) routers do
--   not reach these lefts at all): a `●` spine with the star at
--   the NEAR factor (class by `ZeroGap-●ˡ`), and the (92)-(i)
--   `+` root (class by `ZeroGap-+ʳ`). The hypotheses `g`, `h` are
--   taken as given — the law shows NO such pair can be assembled.
g107-klS : KGap ( r32-mb★ ● r32-b ` 4740 )
g107-klS = g64-kr ( r32-mb★ ● r32-b ` 4740 ) refl

g107-rpS : RP ( r32-mb★ ● r32-b ` 4740 )
g107-rpS = g64-rp✓ ( r32-mb★ ● r32-b ` 4740 ) refl

g107-core-n6 : ( g : ●-goM {l = r32-mb★ ● r32-b ` 4740}
                    {s = r32-d2★} {4741}
                    (just g107-klS) (just g93-ksD) g107-rpS ≡ nothing )
             → ( h : ●-min-★rn-go {s = r32-d2★} {4741}
                       ( r32-mb★ ● r32-b ` 4740 ) (just g93-ksD)
                       ≡ nothing )
             → ⊥
g107-core-n6 g h = ●-row★-core-0ˡ-cls ( r32-mb★ ● r32-b ` 4740 )
                     g107-rpS g107-klS g93-ksD g h g107-zc3

g107-klX : KGap ( r32-b + r32-mb★ ` 4630 )
g107-klX = g64-kr ( r32-b + r32-mb★ ` 4630 ) refl

g107-rpX : RP ( r32-b + r32-mb★ ` 4630 )
g107-rpX = g64-rp✓ ( r32-b + r32-mb★ ` 4630 ) refl

g107-core-n7 : ( g : ●-goM {l = r32-b + r32-mb★ ` 4630}
                    {s = r32-d2★} {4631}
                    (just g107-klX) (just g93-ksD) g107-rpX ≡ nothing )
             → ( h : ●-min-★rn-go {s = r32-d2★} {4631}
                       ( r32-b + r32-mb★ ` 4630 ) (just g93-ksD)
                       ≡ nothing )
             → ⊥
g107-core-n7 g h = ●-row★-core-0ˡ-cls ( r32-b + r32-mb★ ` 4630 )
                     g107-rpX g107-klX g93-ksD g h g107-zc4
```

```agda
-- ## (108) THE BRIDGE-SIDE DESCENT ROUTER AT `●` SPINES — THE
--   FRONTIER FAMILY'S REMAINING HALF. (107) closed composite
--   lefts with a gap-zero FACTOR. What remains there: composite
--   lefts all of whose factors are zero-pair-free, over
--   kind-(iii) rights — exactly the family (83) proved no
--   zero-pair rule reaches. The (92) note ("the pair claim does
--   not decompose") is sidestepped by the higher-order form:
--   `●-row★-core-●-never` refutes the residual at ` x ● y ` if
--   given REFUTER FUNCTIONS for the two leg bridges — the far leg
--   at the original right (refuter: (86) at a pair-free leg, the
--   (97) meet-decision law at a classed star leg), the near leg
--   at the PRODUCED record ` kr ` (refuter: the same laws at the
--   accumulator). All hypotheses are locally computable; the
--   chain side and `g` are never read. The `+` root runs on
--   (75)'s existing record law (its clause falls through to the
--   plain chain — the fold is refuted from a leg record carrying
--   a MINIMUM, which the (86) leg supplies).

-- Class bits at the new locations (computed; guesses of `true`
--   below are MEASURED claims).
g108-pmp50 : is-just ( cat-zero-pmp? r32-d2 nε-r32-d2 1710 4750
                        ( r32-b ● r32-d2★ ` 4751 ) )
              ≡ true
g108-pmp50 = refl

g108-pmp53 : is-just ( cat-zero-pmp? r32-d2 nε-r32-d2 1710 4753
                        r32-d2★ )
              ≡ true
g108-pmp53 = refl

-- (A) `( d2★ ● b ) ● d2★ ` at 4750/4751 — star at the NEAR
--   factor: the far leg (the letter) is refuted by (86); the
--   near star leg by the (97) law at the accumulator — the
--   accumulator NODE is the near-bridge position, location 4750,
--   and the bit `g108-pmp50` is computed there.
g108-hyA : ●-min-★rn-go {s = r32-d2★} {4751} r32-b (just g93-ksD)
           ≡ nothing → ⊥
g108-hyA e with ●-min-★rn-go-¬rp {s = r32-d2★} {4751}
                   r32-b g93-ksD g93-md g93-¬rb
...   | ( mq , hq ) = ⊥-elim (just≢nothing (trans (sym hq) e))

g108-hxA : ( kr : KGap ( r32-b ● r32-d2★ ` 4751 ) )
         → ( e : ●-min-★rn-go {s = r32-d2★} {4751} r32-b
                  (just g93-ksD) ≡ just kr )
         → ( h : ●-min-★rn-go {s = r32-b ● r32-d2★ ` 4751} {4750}
                  r32-d2★ (just kr) ≡ nothing )
         → ⊥
g108-hxA kr e h = ●-rn-★pmp {s = r32-b ● r32-d2★ ` 4751} {4750}
                    r32-d2 nε-r32-d2 1710 g90-¬rp-d2 kr g108-pmp50 h

g108-core-A : ( rp : RP ( r32-d2★ ● r32-b ` 4750 ) )
            → ( kl : KGap ( r32-d2★ ● r32-b ` 4750 ) )
            → ( g : ●-goM {l = r32-d2★ ● r32-b ` 4750} {s = r32-d2★}
                      {4751} (just kl) (just g93-ksD) rp ≡ nothing )
            → ( h : ●-min-★rn-go {s = r32-d2★} {4751}
                      ( r32-d2★ ● r32-b ` 4750 ) (just g93-ksD)
                      ≡ nothing )
            → ⊥
g108-core-A rp kl g h = ●-row★-core-●-never r32-d2★ r32-b 4750 rp kl
                          g93-ksD g h g108-hyA g108-hxA
```

```agda
-- (B) `( b ● d2★ ) ● d2★ ` at 4752/4753 — star at the FAR
--   factor: the far leg (the star over ` d2★ `) is refuted by the
--   (97) law at the ORIGINAL right, bit `g108-pmp53`; the near
--   leg (the letter) by (86) at the accumulator — the near
--   refuter splits the produced record `kr` by pattern, and its
--   `inj₂` clause needs no record at all: the bridge at a letter
--   IS the `●-go` clause, which publishes at BOTH polarities.
g108-hyB : ●-min-★rn-go {s = r32-d2★} {4753} r32-d2★ (just g93-ksD)
           ≡ nothing → ⊥
g108-hyB e = ●-rn-★pmp {s = r32-d2★} {4753} r32-d2 nε-r32-d2 1710
               g90-¬rp-d2 g93-ksD g108-pmp53 e

g108-hxB : ( kr : KGap ( r32-d2★ ● r32-d2★ ` 4753 ) )
         → ( e : ●-min-★rn-go {s = r32-d2★} {4753} r32-d2★
                  (just g93-ksD) ≡ just kr )
         → ( h : ●-min-★rn-go {s = r32-d2★ ● r32-d2★ ` 4753} {4752}
                  r32-b (just kr) ≡ nothing )
         → ⊥
g108-hxB (inj₁ m′) e h with ●-min-★rn-go-¬rp
                             {s = r32-d2★ ● r32-d2★ ` 4753} {4752}
                             r32-b (inj₁ m′) m′ g93-¬rb
...   | ( mq , hq ) = ⊥-elim (just≢nothing (trans (sym hq) h))
g108-hxB (inj₂ n′) e h
    with ●-min-★rn-go {s = r32-d2★ ● r32-d2★ ` 4753} {4752}
         r32-b (just (inj₂ n′))
...   | just m₃ = just≢nothing h

g108-core-B : ( rp : RP ( r32-b ● r32-d2★ ` 4752 ) )
            → ( kl : KGap ( r32-b ● r32-d2★ ` 4752 ) )
            → ( g : ●-goM {l = r32-b ● r32-d2★ ` 4752} {s = r32-d2★}
                      {4753} (just kl) (just g93-ksD) rp ≡ nothing )
            → ( h : ●-min-★rn-go {s = r32-d2★} {4753}
                      ( r32-b ● r32-d2★ ` 4752 ) (just g93-ksD)
                      ≡ nothing )
            → ⊥
g108-core-B rp kl g h = ●-row★-core-●-never r32-b r32-d2★ 4752 rp kl
                          g93-ksD g h g108-hyB g108-hxB

-- (C) THE `+` ROOT `( d2★ + b ) ● d2★ ` at 4754/4755 — NO new
--   law: the (75) record composition, with the star leg's value
--   taken by with-split (its decline refuted by the (97) law at
--   4755, bit `g108-pmp55`) and the letter leg by (86) — the
--   leg record carrying a minimum is exactly what (75) asks.
g108-pmp55 : is-just ( cat-zero-pmp? r32-d2 nε-r32-d2 1710 4755
                        r32-d2★ )
              ≡ true
g108-pmp55 = refl

g108-rp+ : RP ( r32-d2★ + r32-b ` 4754 )
g108-rp+ = g64-rp✓ ( r32-d2★ + r32-b ` 4754 ) refl

g108-pubC : is-just (●-min-★rn-go {s = r32-d2★} {4755}
                      ( r32-d2★ + r32-b ` 4754 ) (just g93-ksD))
            ≡ true
g108-pubC with (●-min-★rn-go {s = r32-d2★} {4755} r32-d2★
                  (just g93-ksD)) in q
        | ●-min-★rn-go-¬rp {s = r32-d2★} {4756} r32-b g93-ksD
                             g93-md g93-¬rb
... | nothing        | ( mq , h2 )
    = ⊥-elim (●-rn-★pmp {s = r32-d2★} {4755} r32-d2 nε-r32-d2
                1710 g90-¬rp-d2 g93-ksD g108-pmp55 q)
... | just (inj₁ m₁) | ( mq , h2 )
    = ●-min-★rn-sum-pub {s = r32-d2★} {4755} r32-d2★ r32-b 4754
        (just g93-ksD) g108-rp+ refl (inj₁ m₁) q (inj₁ mq) h2
        (inj₁ m₁)
... | just (inj₂ n₁) | ( mq , h2 )
    = ●-min-★rn-sum-pub {s = r32-d2★} {4755} r32-d2★ r32-b 4754
        (just g93-ksD) g108-rp+ refl (inj₂ n₁) q (inj₁ mq) h2
        (inj₂ mq)

g108-core-C : ( rp : RP ( r32-d2★ + r32-b ` 4754 ) )
            → ( kl : KGap ( r32-d2★ + r32-b ` 4754 ) )
            → ( g : ●-goM {l = r32-d2★ + r32-b ` 4754} {s = r32-d2★}
                      {4755} (just kl) (just g93-ksD) rp ≡ nothing )
            → ( h : ●-min-★rn-go {s = r32-d2★} {4755}
                      ( r32-d2★ + r32-b ` 4754 ) (just g93-ksD)
                      ≡ nothing )
            → ⊥
g108-core-C rp kl g h = ⊥-elim (¬f≡t
                                  (subst (λ z → is-just z ≡ true) h
                                         g108-pubC))
```

```agda
-- ## (109) THE DESCRIPTOR DICHOTOMY, NAMED — `Dich` DISCHARGED AT
--   ALL THREE RIGHT KINDS; UNDER THE CLAIM THE STAR SIDE CLOSES BY
--   LAW. (A) half of the decomposition as a THEOREM at a closed
--   unbounded right: a bounded descriptor form is IMPOSSIBLE at
--   ` d2★ ` — no `Side-bdd` witness exists (`sd-bdd-¬ub`: the
--   length-set bound is refuted by the tree `bigTree` grows past
--   it). This is not a measurement: no `side-form?` split is
--   needed — the nonexistence is proved.
g109-ub-d2★ : Unbounded r32-d2★
g109-ub-d2★ = StarBound.u-⋆

g109-β-d2★ : ( b : Semilinear.Side-bdd (lenSL r32-d2★) ) → ⊥
g109-β-d2★ b = sd-bdd-¬ub b g109-ub-d2★

-- (B) the claim DISCHARGED at a DESCRIPTOR-PUBLISHED right —
--   node (iii) of the (95) family (` d2★ ● d2★ `): the meet bit
--   computes ON (`g97-pmp`), so a declining decision is absurd
--   immediately; the pair is then refuted by the law
--   `●-row★-core-★-Dich`, which never asks which class the node
--   is in. The leg's class argument — what (96)/(97)/(105) take
--   by pattern and the (108) router consumes — is now COMPUTED
--   (`★-cls-Dich`), not carried by hand.
g109-dich-n3 : Dich r32-d2 nε-r32-d2 1710 4662 r32-d2★ g93-ksD
g109-dich-n3 hl eq z = ⊥-elim (¬f≡t (subst (λ x → is-just x ≡ true)
                                             eq g97-pmp))

g109-n3✗ : ( g : ●-goM {l = r32-d2★} {s = r32-d2★} {4662}
               (just g93-ksD) (just g93-ksD) (g64-rp✓ r32-d2★ refl)
               ≡ nothing )
         → ( h : ●-min-★rn-go {s = r32-d2★} {4662} r32-d2★
                   (just g93-ksD) ≡ nothing )
         → ⊥
g109-n3✗ g h = ●-row★-core-★-Dich {s = r32-d2★} {4662} r32-d2
                 nε-r32-d2 1710 (g64-rp✓ r32-d2★ refl)
                 g93-ksD g93-ksD g h g109-dich-n3

g109-cls-n3 : ( is-just ( zeroMin? {r = r32-d2★} g93-ksD ) ≡ true )
            Sum.⊎ ( ( Unbounded r32-d2★ → ⊥ )
                  Sum.⊎ ( is-just ( cat-zero-pmp? r32-d2 nε-r32-d2
                                    1710 4662 r32-d2★ ) ≡ true ) )
g109-cls-n3 = ★-cls-Dich {s = r32-d2★} {4662} r32-d2 nε-r32-d2 1710
                g90-¬rp-d2 g93-ksD g109-dich-n3

-- (C) the claim DISCHARGED at the UNDECIDABLE right `mc2` — the
--   descriptor DECLINES there (`g106-nd` = OFF) and the meet bit
--   declines (`g106-pmp` = OFF), yet the record carries a ZERO
--   minimum (`g106-zm` = ON): the dichotomy's other half holds at
--   the one undecidable right on file, and the pair is refuted at
--   ` d2★ ● mc2 ` by the law. (110): the discharge now runs BY
--   LAW from the zero-pair CLASS (`ZeroGap→Dich` + the (83)
--   witness lemma), not from a hand-carried bit.
g109-dich-mc : Dich r32-d2 nε-r32-d2 1710 5301 g106-S g106-ks
g109-dich-mc = ZeroGap→Dich {m = r32-d2} nε-r32-d2 1710 5301
                 g106-S g106-ks (zeroMin?-witness g106-ks g106-zm)

g109-mc✗ : ( rp★ : RP r32-d2★ ) → ( kl : KGap r32-d2★ )
         → ( g : ●-goM {l = r32-d2★} {s = g106-S} {5301}
                   (just kl) (just g106-ks) rp★ ≡ nothing )
         → ( h : ●-min-★rn-go {s = g106-S} {5301} r32-d2★
                   (just g106-ks) ≡ nothing )
         → ⊥
g109-mc✗ rp★ kl g h = ●-row★-core-★-Dich {s = g106-S} {5301} r32-d2
                        nε-r32-d2 1710 rp★ kl g106-ks g h g109-dich-mc

-- (D) the claim DISCHARGED at a BOUNDED right — the (89) node:
--   `Unbounded` of a LETTER is absurd, so the claim is vacuous and
--   the law routes the node through the `bounds` dichotomy and the
--   (90) path without ever reading the claim.
g109-dich-b : Dich ( r32-b + r32-b2 ` 1711 )
                 (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712 4613 r32-b
                 g89-ks-b
g109-dich-b ()

g109-n89✗ : ( g : ●-goM {l = r32-mb★} {s = r32-b} {4613}
                (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
          → ( h : ●-min-★rn-go {s = r32-b} {4613} r32-mb★
                    (just g89-ks-b) ≡ nothing )
          → ⊥
g109-n89✗ g h = ●-row★-core-★-Dich {s = r32-b} {4613}
                  ( r32-b + r32-b2 ` 1711 )
                  (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
                  g89-rp★ g89-kl★ g89-ks-b g h g109-dich-b

-- MEASURED: the claim discharges at all three right kinds — the
--   bounded one by an absurd `Unbounded`, the descriptor-published
--   one by the ON decision bit, the undecidable one by its
--   zero-minimum record. The open content of `Dich` is exactly
--   the half (106) could only state as a pattern: an unbounded
--   right whose descriptor declines must carry a zero minimum.

-- (110) THE CLASS AS A LAW — TWO TERMS. (i) the zero-pair CLASS
--   witness at the undecidable right, PACKAGED from the measured
--   positive test — the (83) `zeroMin?-witness` reads it out of
--   the ON bit `g106-zm`; the class, not the bit, is what
--   discharges the claim ((C) above now runs on it). (ii) the law
--   COMPOSES with the (81)/(82) class constructors: the padded
--   right ` d2★ ● mc2 ` of (82) carries its zero pair by
--   `ZeroGap-★★`, takes its record from the (64) oracle readback
--   (`g82-mc2-node` = ON), and the claim holds at an outer node
--   over it WITHOUT one measured bit read — `Dich` for EVERY
--   zero-pair-carrying right, at EVERY record form.
g110-q : ZeroGap g106-S
g110-q = zeroMin?-witness g106-ks g106-zm

g110-dich-mcr : Dich r32-d2 nε-r32-d2 1710 5302
                  ( r32-d2★ ● Semilinear.mc2 ` 4420 )
                  (g64-kr ( r32-d2★ ● Semilinear.mc2 ` 4420 )
                     g82-mc2-node)
g110-dich-mcr = ZeroGap→Dich {m = r32-d2} nε-r32-d2 1710 5302
                  ( r32-d2★ ● Semilinear.mc2 ` 4420 )
                  (g64-kr ( r32-d2★ ● Semilinear.mc2 ` 4420 )
                     g82-mc2-node)
                  g82-zg-mc2

-- (111) THE CLAIM IS NOT TRUE UNQUALIFIED — THE DECLINE HAS THREE
--   REASONS AND THE THIRD IS THE LEFT'S FAULT. `cat-zero-pmp?`
--   declines at: descriptor-less, bounded side (absurd under
--   `Unbounded`, `sd-bdd-¬ub`), or `rp? m ≡ yes` — the last reads
--   the BODY, not the right. At the (90) paired body
--   ` b + b·b ` over the zero-free star ` d2★ ` the THIRD reason
--   fires with every hypothesis of `Dich` inhabited: the right's
--   descriptor is FOUND (`g111-side` = ON), the body's pair test
--   answers YES (`g111-rp-bit` = ON, the witness `g90-rp-mb`),
--   the right is UNBOUNDED (`u-⋆`), and its record's zero test is
--   OFF (`g111-z` = the bit inside `g83-¬d2★`). So no PROOF of
--   unqualified `Dich` exists — and no consumer needs one:
--   `●-row★-core-★-Dich` splits `rp? m` and routes the `yes`
--   polarity to the (90) path, and `★-cls-Dich` carries `¬rm` as
--   a parameter. The residual for the unconditional headline is
--   exactly the RESTRICTED claim at the `no ¬rp` polarity — where
--   the decline can only be the descriptor-less mode.
g111-m₀ : RE
g111-m₀ = ( r32-b + r32-b2 ` 1711 )

g111-nε : ε∉ g111-m₀
g111-nε = RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)

g111-side : is-just (Sem-side (lenSL r32-d2★)) ≡ true
g111-side = refl

g111-rp-bit : is-yes? (rp? g111-m₀) ≡ true
g111-rp-bit = refl

g111-bit : cat-zero-pmp? g111-m₀ g111-nε 1712 9999 r32-d2★
             ≡ nothing
g111-bit = refl

g111-z : zeroMin? g93-ksD ≡ nothing
g111-z = refl

g111-ub : Unbounded r32-d2★
g111-ub = StarBound.u-⋆

-- the instance holds its hypotheses and `⊥` does not follow:
g111-¬Dich : Dich g111-m₀ g111-nε 1712 9999 r32-d2★ g93-ksD → ⊥
g111-¬Dich d = d g111-ub g111-bit g111-z

-- (112) THE RESTRICTED CLAIM IS A THEOREM — THE SEMILINEAR CORE,
--   APPLIED. The (111) counterexample is exactly the PAIRED body;
--   at a PAIR-FREE body a descriptor-less description carries a
--   ZERO PAIR (`noSide-ZeroGap`) and the claim HOLDS (`Dich-pf`).
--   A NEW descriptor-less right, an mc2-SHAPED chain from LETTERS
--   only (the unary star makes the union MIXED; over ` d·d ` the
--   body's values start at 2, so the star's `mon` arm declines —
--   the same boundary as `mc2-none`, NEW grammar). The decisive
--   bits first: the unary star and the body both carry a related
--   pair — the reason the `+` and `★` arms of the helper are
--   ABSURD, not a decline.
g112-b : RE
g112-b = $ 'b' ` 5400

g112-c : RE
g112-c = $ 'c' ` 5401

g112-d : RE
g112-d = $ 'd' ` 5402

g112-d2 : RE
g112-d2 = ( g112-d ● g112-d ` 5403 )

g112-u★ : RE
g112-u★ = ( g112-b * RE.ε∉$ ` 5404 )

g112-mix : RE
g112-mix = ( g112-u★ + g112-c ` 5405 )

g112-bod : RE
g112-bod = ( g112-mix ● g112-d2 ` 5406 )

g112-nε : ε∉ g112-bod
g112-nε = RE.ε∉snd { l = g112-mix } { r = g112-d2 } { loc = 5406 }
          ( RE.ε∉fst { l = g112-d } { r = g112-d } { loc = 5403 }
            RE.ε∉$ )

g112-s★ : RE
g112-s★ = ( g112-bod * g112-nε ` 5407 )

g112-rp-uni : is-yes? (rp? g112-u★) ≡ true
g112-rp-uni = refl

g112-rp-bod : is-yes? (rp? g112-bod) ≡ true
g112-rp-bod = refl

-- the new right is DESCRIPTOR-LESS, by construction (the mc2 arm):
g112-noside : Sem-side (lenSL g112-s★) ≡ nothing
g112-noside = refl

-- THE CORE APPLIED: no bit read, no record assumed — a zero pair
--   EXISTS at this descriptor-less right:
g112-zg : ZeroGap g112-s★
g112-zg = noSide-ZeroGap g112-s★ g112-noside

-- the helper at a pair-free regex: the descriptor search
--   SUCCEEDS, its bound carried INSIDE the proof:
g112-c-d2 : is-just (Sem-side (lenSL r32-d2)) ≡ true
g112-c-d2 = cong is-just
              (proj₂ (proj₂ (¬rp-Side-bdd r32-d2 g90-¬rp-d2)))

-- THE CLAIM AT ITS TRUE (QUALIFIED) FORM, at the (109) star leg:
--   the LAW, replacing the measured ON-bit argument of
--   `g109-dich-n3` — its only content beyond the (90) path is
--   `¬ RP` of the body, and `g90-¬rp-d2` HAS it.
g112-dich-n3 : Dich r32-d2 nε-r32-d2 1710 4662 r32-d2★ g93-ksD
g112-dich-n3 = Dich-pf r32-d2 nε-r32-d2 1710 4662 r32-d2★
                 g93-ksD g90-¬rp-d2

-- (113) THE TWO FORMS COMPLETING THE CLAIM: the honest WEAKENING
--   and the DISJUNCTIVE headline. The claim's `Unbounded`
--   argument is consumed by exactly one arm — refuting the
--   bounded-descriptor decline; asking for THAT refutation
--   directly (`Dich-β`) is strictly weaker — and at ` d2★ ` the
--   refutation is already a THEOREM (`g109-β-d2★`, (109)(A)):
--   the claim PROVES there with the word `Unbounded` never
--   spoken. The unconditional form is a CASE SUM — a declined
--   meet either READS THE LEFT or REFUTES the record
--   (`Dich-rp⊎`); at the (111) counterexample the LEFT disjunct
--   is the inhabited one, by the (90) witness.
g113-β-pf-n3 : Dich-β r32-d2 nε-r32-d2 1710 4662 r32-d2★ g93-ksD
g113-β-pf-n3 = Dich-β-pf r32-d2 nε-r32-d2 1710 4662 r32-d2★
                 g93-ksD g90-¬rp-d2

-- fully instantiated, the witness-absence field fed by the (109)
--   THEOREM: the claim AT the star leg, decided from `g90-¬rp-d2`
--   and `g109-β-d2★` alone:
g113-β-n3 : ( eq : cat-zero-pmp? r32-d2 nε-r32-d2 1710 4662 r32-d2★
                 ≡ nothing )
          → ( z₀ : zeroMin? g93-ksD ≡ nothing ) → ⊥
g113-β-n3 eq z₀ = Dich-β-pf r32-d2 nε-r32-d2 1710 4662 r32-d2★
                    g93-ksD g90-¬rp-d2 g109-β-d2★ eq z₀

-- the chain back to the NAMED claim, through the weakening lemma
--   (same endpoint as `g112-dich-n3`, NEW hypothesis route):
g113-β-use : Dich r32-d2 nε-r32-d2 1710 4662 r32-d2★ g93-ksD
g113-β-use = Dich-β→Dich r32-d2 nε-r32-d2 1710 4662 r32-d2★
               g93-ksD g113-β-pf-n3

-- the disjunction AT the (111) counterexample — every hypothesis
--   of the FALSE unqualified claim is kept, and what is TRUE is
--   the case sum:
g113-or : RP g111-m₀ Sum.⊎ ( zeroMin? g93-ksD ≡ nothing → ⊥ )
g113-or = Dich-rp⊎ g111-m₀ g111-nε 1712 9999 r32-d2★ g93-ksD
            g111-ub g111-bit

-- the disjunct that HOLDS there: the decline reads the left
--   (the (90) witness), exactly as (111) measured:
g113-or-left : RP g111-m₀
g113-or-left = g90-rp-mb

-- (114) DOMINATION: the record-armed chain is NEVER WEAKER than the
--   record-free one — `goM-r0-armed→free` turns any ARMED decline
--   into a FREE decline at the SAME node, with the SAME witness and
--   right record. The (89) measurement, promoted to the general
--   shape: the free chain's decline there does NOT depend on which
--   `RP` witness it is given — with `rp?`'s own it is
--   `g103-chain-nothing`, with the EXPLICIT witness the same `refl`
--   — so (89) refutes the witness-quantified base `Row★-rn-base-w`
--   in BOTH forms. The transfer `Row★-rn-wbase→chain-rec` therefore
--   has a REFUTED antecedent (VALID BUT VACUOUS, honest as (103)
--   marked `Row★-rn-complete`); what survives is the LOCALIZATION: a
--   counterexample of the open `Row★-chain-rec` must first be a
--   counterexample of `Row★-rn-base-w` — and the battery measures
--   exactly ONE node where the free chain declines, (89), where the
--   armed chain PUBLISHES (`g104-klc`).

-- the free chain declines at (89) with the EXPLICIT witness too:
g114-chain★ : ●-goM-r0 {l = r32-mb★} {s = r32-b} {4613}
                  nothing (just g89-ks-b) g89-rp★
                ≡ nothing
g114-chain★ = refl

-- (89) refutes the witness-form base — with rp?'s own witness, the
--   (103) measurement reused verbatim:
g114-base-w✗ : Row★-rn-base-w → ⊥
g114-base-w✗ base-w = base-w {l = r32-mb★} {r32-b} {4613}
                        (rp?✓ r32-mb★ refl) g89-ks-b g103-chain-nothing

-- and with the explicit witness — exactly the instance shape the
--   transfer would receive from a `Row★-chain-rec` counterexample
--   (its OWN p):
g114-base-w✗★ : Row★-rn-base-w → ⊥
g114-base-w✗★ base-w = base-w {l = r32-mb★} {r32-b} {4613}
                         g89-rp★ g89-ks-b g114-chain★

-- the domination at the live data of the program: a hypothetical
--   ARMED decline at (89) would PRODUCE the measured FREE decline —
--   the lemma instantiated at the one node in the free chain's
--   decline territory, where its own hypothesis is refuted by the
--   (104) measurement `g104-klc` and its conclusion is the `refl`
--   above:
g114-dn-89 : ( e : ●-goM-r0 {l = r32-mb★} {s = r32-b} {4613}
                 (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
           → ●-goM-r0 {l = r32-mb★} {s = r32-b} {4613}
                 nothing (just g89-ks-b) g89-rp★ ≡ nothing
g114-dn-89 e = goM-r0-armed→free g89-kl★ g89-ks-b g89-rp★ e

-- (115) THE STAR CASE OF THE ROW CLAIM, UNCONDITIONAL. (109) named
--   the last missing datum (`Dich`), (111)–(113) settled its status,
--   and `●-row★-core-★-closed` now assembles the star case of
--   `Row★-core` from LANDED theorems only — one machine `rp?` split
--   at the body: a RELATED body takes the (90) path, a PAIR-FREE
--   body the (112) `Dich-pf`. The instances below are the (109)
--   node pair with the claim hypothesis ABSENT: compare `g109-n89✗`
--   and `g109-mc✗`, which carried `Dich`/`ZeroGap→Dich` data by
--   hand; these take NO claim, NO class, NO bit — at ` d2★ ● mc2 `
--   (the (106) cell-2 shape, the one right kind no law reached) the
--   (112) core `noSide-ZeroGap` supplies the zero pair INSIDE the
--   proof. The (105) open sentence — "star lefts over
--   non-descriptor rights" — is CLOSED BY LAW.

-- (89) at the CORE level: the same node as `g109-n89✗`, the claim
--   gone (the split reads `rp? (r32-b + r32-b2)` = YES, the (90)
--   witness route — the same walk (91) runs at the oracle level):
g115-n89 : ( g : ●-goM {l = r32-mb★} {s = r32-b} {4613}
               (just g89-kl★) (just g89-ks-b) g89-rp★ ≡ nothing )
         → ( h : ●-min-★rn-go {s = r32-b} {4613} r32-mb★
                   (just g89-ks-b) ≡ nothing )
         → ⊥
g115-n89 g h = ●-row★-core-★-closed ( r32-b + r32-b2 ` 1711 )
                 (RE.ε∉_+_ RE.ε∉$ (RE.ε∉snd RE.ε∉$)) 1712
                 g89-rp★ g89-kl★ g89-ks-b g h

-- THE CELL: ` d2★ ● mc2 ` — pair-free body, UNBOUNDED right, no
--   descriptor (`g106-nd`), declined meet (`g106-pmp`): the (109)
--   instance `g109-mc✗` verbatim, minus its hand-carried
--   `g109-dich-mc` — the claim is now BUILT by `Dich-pf` from the
--   pair-freeness the machine itself decides:
g115-mc✗ : ( rp★ : RP r32-d2★ ) → ( kl : KGap r32-d2★ )
         → ( g : ●-goM {l = r32-d2★} {s = g106-S} {5301}
                   (just kl) (just g106-ks) rp★ ≡ nothing )
         → ( h : ●-min-★rn-go {s = g106-S} {5301} r32-d2★
                   (just g106-ks) ≡ nothing )
         → ⊥
g115-mc✗ rp★ kl g h = ●-row★-core-★-closed r32-d2 nε-r32-d2 1710
                        rp★ kl g106-ks g h

-- the (109) star leg ` d2★ ● d2★ `: the PAIR of engine calls
--   declining, refuted with no claim parameter anywhere:
g115-core-n3 : ( g : ●-goM {r32-d2★} {r32-d2★} {4662}
                    (just g93-ksD) (just g93-ksD) (g64-rp✓ r32-d2★ refl)
                  ≡ nothing )
             → ( h : ●-min-★rn-go {s = r32-d2★} {4662} r32-d2★
                        (just g93-ksD) ≡ nothing )
             → ⊥
g115-core-n3 g h = ●-row★-core-★-closed r32-d2 nε-r32-d2 1710
                     (g64-rp✓ r32-d2★ refl) g93-ksD g93-ksD g h

-- NOTE (measured): no ORACLE-shaped twin of these instances exists
--   with the bits computed INSIDE one law — the (96)–(98) legs take
--   their cell bits as hypotheses, and the δ-tree of
--   `KnownM? ( m★ ● s )` (`rp? m` through `mgpZ?`, and `KnownM? s`)
--   forbids the dispatch splits (SumDriver (115) notes). The
--   row-level totality therefore proceeds through `Row★-core`, and
--   `●-row★-reduce` cannot consume a star-restricted core (it
--   quantifies the left over ALL regexes) — the open case of
--   `Row★-core` is now EXACTLY the composite left.

-- (116) THE (108) FAMILY WITHOUT A SINGLE COMPUTED BIT.
--   `●-rn-★-pf` (SumDriver): the FREE CHAIN never declines at a
--   star left over a PAIR-FREE BODY, at EVERY right whose record
--   is in hand. The (96)+(97)+(98)+(105) case map is ONE walk
--   through the chain's own with-tree, and the bottom cell —
--   unbounded right, declined meet, zero-free record — is refuted
--   by the (112) `Dich-pf` APPLIED AS DATA: `dich` is a context
--   value, its codomain's bit occurrences ARE rewritten by the
--   walk's own splits (the (113) `★-cls-Dich` idiom — the (115)
--   wall was only against CALLEE-signature occurrences), so both
--   bits arrive as `refl`. The related-body mode needs no argument
--   either: the walk's `rp? m` arm fires YES and dies on `¬rm`.
--   The (108) open sentence — a pair-free-body star FACTOR over
--   an unbounded right whose meet decision declines, cell 2 AT A
--   FACTOR — is CLOSED. The (108) spine instances reappear with
--   NO bit, NO class, NO claim: compare `g108-hxA`/`g108-hyB`
--   (which fed the measured ON-bits `g108-pmp50`/`g108-pmp53`)
--   with the refuters below.

-- THE (106) CELL at the bridge level — the chain at ` d2★ ● mc2 `
--   never declines; the trichotomy UNIFIED, and `g106-pmp` (the
--   meet OFF) is no longer an exception, it is the `Dich-pf` arm:
g116-rn-mc : ( h : ●-min-★rn-go {s = g106-S} {5301} r32-d2★
                 (just g106-ks) ≡ nothing ) → ⊥
g116-rn-mc = ●-rn-★-pf r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g106-ks

-- the (108)-(A) spine, near star leg refuted WITHOUT the
--   accumulator bit `g108-pmp50` (the letter leg `g108-hyA` needs
--   no bit in the first place):
g116-hxA : ( kr : KGap ( r32-b ● r32-d2★ ` 4751 ) )
         → ( e : ●-min-★rn-go {s = r32-d2★} {4751} r32-b
                  (just g93-ksD) ≡ just kr )
         → ( h : ●-min-★rn-go {s = r32-b ● r32-d2★ ` 4751} {4750}
                  r32-d2★ (just kr) ≡ nothing )
         → ⊥
g116-hxA kr e h = ●-rn-★-pf {s = r32-b ● r32-d2★ ` 4751} {4750}
                    r32-d2 nε-r32-d2 1710 g90-¬rp-d2 kr h

g116-core-A : ( rp : RP ( r32-d2★ ● r32-b ` 4750 ) )
            → ( kl : KGap ( r32-d2★ ● r32-b ` 4750 ) )
            → ( g : ●-goM {l = r32-d2★ ● r32-b ` 4750} {s = r32-d2★}
                      {4751} (just kl) (just g93-ksD) rp ≡ nothing )
            → ( h : ●-min-★rn-go {s = r32-d2★} {4751}
                      ( r32-d2★ ● r32-b ` 4750 ) (just g93-ksD)
                      ≡ nothing )
            → ⊥
g116-core-A rp kl g h = ●-row★-core-●-never r32-d2★ r32-b 4750 rp kl
                          g93-ksD g h g108-hyA g116-hxA

-- the (108)-(B) spine, far star leg refuted WITHOUT the bit
--   `g108-pmp53` (the near letter leg `g108-hxB` needs none):
g116-hyB : ●-min-★rn-go {s = r32-d2★} {4753} r32-d2★ (just g93-ksD)
           ≡ nothing → ⊥
g116-hyB = ●-rn-★-pf r32-d2 nε-r32-d2 1710 g90-¬rp-d2 g93-ksD

g116-core-B : ( rp : RP ( r32-b ● r32-d2★ ` 4752 ) )
            → ( kl : KGap ( r32-b ● r32-d2★ ` 4752 ) )
            → ( g : ●-goM {l = r32-b ● r32-d2★ ` 4752} {s = r32-d2★}
                      {4753} (just kl) (just g93-ksD) rp ≡ nothing )
            → ( h : ●-min-★rn-go {s = r32-d2★} {4753}
                      ( r32-b ● r32-d2★ ` 4752 ) (just g93-ksD)
                      ≡ nothing )
            → ⊥
g116-core-B rp kl g h = ●-row★-core-●-never r32-b r32-d2★ 4752 rp kl
                          g93-ksD g h g116-hyB g108-hxB

-- (117) THE (103) OPEN CLASS CLOSED: the row claim at ANY
--   pair-free `●`-tree is ONE call (`●-row★-core-NoRel`,
--   SumDriver). The shape data is pure structure — `Unit.tt` at
--   letters, the (90) refutation `g90-¬rp-d2` at the star BODY —
--   and the whole (108) leg plumbing (hyA/hxA/hyB/hxB, and the
--   (116) restatements) disappears. Compare `g117-a` with
--   `g116-core-A` (three lemma calls, two hand-built legs) and
--   `g117-b` with `g116-core-B`: same nodes, same hypothesis
--   lists, one line each. The trees here have depth TWO in `●`
--   (` d2★ ● ( b ● d2★ ) ` reading at 4750/4751) — the recursion
--   through the accumulator right with the PRODUCED record `kr`
--   is what the (92) note said the induction could not do; with
--   the shape data invariant under the right, it now does.
nr-d2 : SumDriver.NoRel★ true r32-d2
nr-d2 = ( Unit.tt , Unit.tt )

nr-d2★ : SumDriver.NoRel★ true r32-d2★
nr-d2★ = ( g90-¬rp-d2 , nr-d2 )

nr-b : SumDriver.NoRel★ true r32-b
nr-b = Unit.tt

g117-a : ( rp : RP ( r32-d2★ ● r32-b ` 4750 ) )
       → ( kl : KGap ( r32-d2★ ● r32-b ` 4750 ) )
       → ( g : ●-goM {l = r32-d2★ ● r32-b ` 4750} {s = r32-d2★}
                 {4751} (just kl) (just g93-ksD) rp ≡ nothing )
       → ( h : ●-min-★rn-go {s = r32-d2★} {4751}
                 ( r32-d2★ ● r32-b ` 4750 ) (just g93-ksD)
                 ≡ nothing )
       → ⊥
g117-a rp kl g h = ●-row★-core-NoRel ( r32-d2★ ● r32-b ` 4750 )
                     ( nr-d2★ , nr-b ) rp kl g93-ksD g h

g117-b : ( rp : RP ( r32-b ● r32-d2★ ` 4752 ) )
       → ( kl : KGap ( r32-b ● r32-d2★ ` 4752 ) )
       → ( g : ●-goM {l = r32-b ● r32-d2★ ` 4752} {s = r32-d2★}
                 {4753} (just kl) (just g93-ksD) rp ≡ nothing )
       → ( h : ●-min-★rn-go {s = r32-d2★} {4753}
                 ( r32-b ● r32-d2★ ` 4752 ) (just g93-ksD)
                 ≡ nothing )
       → ⊥
g117-b rp kl g h = ●-row★-core-NoRel ( r32-b ● r32-d2★ ` 4752 )
                     ( nr-b , nr-d2★ ) rp kl g93-ksD g h

-- the bridge theorem at the star factor of the same spine (the
--   (116)-leg restatement `g116-hxA`, now shape-dispatched):
g117-bridge : ( kr : KGap ( r32-b ● r32-d2★ ` 4751 ) )
            → ( h : ●-min-★rn-go {s = r32-b ● r32-d2★ ` 4751}
                     {4750} r32-d2★ (just kr) ≡ nothing )
            → ⊥
g117-bridge kr h = ●-rn-never-NoRel r32-d2★ nr-d2★ kr h

-- (118) THE COMPOSITE CASE AS ONE CALL: `RowCover` dispatches the
--   row claim between the (117) bridge route and the (107) class
--   route by SHAPE DATA alone (`RelPos` = the body pair of a
--   related-body star at a factor position). The three (107)
--   nodes, restated with the `ZeroGap` terms and the router call
--   REPLACED by the shape term — compare `g118-n5` with
--   `g107-core-n5` (hand-built `g107-zc2`, explicit router),
--   `g118-n7` with `g107-core-n7` (the `+` root: its cover IS
--   the position data). The last one is NEW: a spine whose far
--   factor is itself a spine mixing a pair-free star and a
--   related-body star — `RelPos` finds the related-body star at
--   DEPTH, through two spine steps, and the class route closes a
--   node no bridge route reaches (its star factor ` d2★ ` has
--   `¬ RP` — but the class comes from the OTHER star).
g118-n5 : ( g : ●-goM {l = r32-b ● r32-mb★ ` 4612} {s = r32-b}
                {4613} (just g107-klR) (just g89-ks-b) g107-rpR
                ≡ nothing )
        → ⊥
g118-n5 g = ●-row★-core-RowCover ( r32-b ● r32-mb★ ` 4612 )
                  (inj₂ (inj₂ g90-rp-mb)) g107-rpR g107-klR g89-ks-b
                  g g92-n5✗

g118-n6 : ( g : ●-goM {l = r32-mb★ ● r32-b ` 4740} {s = r32-d2★}
                {4741} (just g107-klS) (just g93-ksD) g107-rpS
                ≡ nothing )
        → ( h : ●-min-★rn-go {s = r32-d2★} {4741}
                 ( r32-mb★ ● r32-b ` 4740 ) (just g93-ksD)
                 ≡ nothing )
        → ⊥
g118-n6 g h = ●-row★-core-RowCover ( r32-mb★ ● r32-b ` 4740 )
                  (inj₂ (inj₁ g90-rp-mb)) g107-rpS g107-klS g93-ksD
                  g h

g118-n7 : ( g : ●-goM {l = r32-b + r32-mb★ ` 4630} {s = r32-d2★}
                {4631} (just g107-klX) (just g93-ksD) g107-rpX
                ≡ nothing )
        → ( h : ●-min-★rn-go {s = r32-d2★} {4631}
                 ( r32-b + r32-mb★ ` 4630 ) (just g93-ksD)
                 ≡ nothing )
        → ⊥
g118-n7 g h = ●-row★-core-RowCover ( r32-b + r32-mb★ ` 4630 )
                  (inj₂ (inj₂ g90-rp-mb)) g107-rpX g107-klX g93-ksD g h

-- the deep node: ` b ● ( d2★ ● mb★ ) ` at 4758 over ` d2★ ` at
--   4759 — hypothetical pair/bridge, class data found at depth.
g118-deep : ( rp : RP ( r32-b ● ( r32-d2★ ● r32-mb★ ` 4757 ) ` 4758 ) )
          → ( kl : KGap ( r32-b ● ( r32-d2★ ● r32-mb★ ` 4757 ) ` 4758 ) )
          → ( g : ●-goM {l = r32-b ● ( r32-d2★ ● r32-mb★ ` 4757 ) ` 4758}
                    {s = r32-d2★} {4759} (just kl) (just g93-ksD) rp
                    ≡ nothing )
          → ( h : ●-min-★rn-go {s = r32-d2★} {4759}
                   ( r32-b ● ( r32-d2★ ● r32-mb★ ` 4757 ) ` 4758 )
                   (just g93-ksD) ≡ nothing )
          → ⊥
g118-deep rp kl g h =
    ●-row★-core-RowCover ( r32-b ● ( r32-d2★ ● r32-mb★ ` 4757 ) ` 4758 )
      (inj₂ (inj₂ (inj₂ g90-rp-mb))) rp kl g93-ksD g h

-- (119) THE FIRST MACHINE-CHECKED `¬ Iso` VERDICT — AT A BARE-`+`
--   NODE, AND THE ENGINE ANSWERS `no`. This entry also RETRACTS a
--   claim made in discussion: an earlier probe at this node was
--   written WITHOUT ```agda fences, so Agda checked an empty file
--   and its "counterexample to `Row★-core`" was never checked at
--   all. The measurements below ARE checked (this file's fence).
--   At ` lC = b + d2★ ` the pair ` uL = LeftU b ` (length 1) and
--   ` vL = RightU [dd] ` (length 2) is a `ShortPair`: greedy
--   prefers the left alternative (`choice-lr`) although it is
--   STRICTLY SHORTER — POSIX compares word lengths first
--   (`len->`/`len-≡`), so no POSIX derivation exists. Hence
--   `¬ Iso lC`, and the same pair padded through the `●` root
--   (` uC = "bb" ` length 2, ` vC = "ddb" ` length 3) gives
--   `¬ Iso rC`. The engine's own decision procedure FINDS the
--   verdict: `dec-Iso?` is `just` at both nodes (by soundness +
--   `¬ Iso`, the answer is `no`). And the record side does NOT
--   decline here either: `g119-scan`/`g119-chain` publish at the
--   `+` left, `g119-oracle` publishes at the row — so this node
--   is NOT a `Row★-core` residual. The bare-`+` class stays OPEN
--   (unproven), not falsified.
g119-lC : RE
g119-lC = ( r32-b + r32-d2★ ` 4760 )

g119-rC : RE
g119-rC = ( g119-lC ● r32-b ` 4761 )

g119-kl : KGap g119-lC
g119-kl = g64-kr g119-lC refl

g119-rp : RP g119-lC
g119-rp = g64-rp✓ g119-lC refl

g119-scan : is-just ( ●-goM {l = g119-lC} {s = r32-b} {4761}
                      (just g119-kl) (just g89-ks-b) g119-rp ) ≡ true
g119-scan = refl

g119-chain : is-just ( ●-min-★rn-go {s = r32-b} {4761} g119-lC
                       (just g89-ks-b) ) ≡ true
g119-chain = refl

g119-oracle : is-just ( KnownM? g119-rC ) ≡ true
g119-oracle = refl

g119-u : U g119-rC
g119-u = PairU (LeftU (LetterU 'b')) (LetterU 'b')

g119-v : U g119-rC
g119-v = PairU (RightU (ListU (PairU (LetterU 'd') (LetterU 'd') ∷ [])))
                (LetterU 'b')

g119-greedy : g119-rC ⊢ g119-u >ᵍ g119-v
g119-greedy = GreedyOrder.sub
                (GreedyOrder.seq₁ (GreedyOrder.sub GreedyOrder.choice-lr))

g119-short : ShortPair g119-rC
g119-short = ( g119-u , ( g119-v , ( g119-greedy , s≤s (s≤s (s≤s z≤n)) ) ) )

g119-¬iso : ¬ IsoMod.Iso g119-rC
g119-¬iso = noniso₁→¬iso (short→noniso₁ g119-short)

g119-dec : is-just ( dec-Iso? g119-rC ) ≡ true
g119-dec = refl

-- the same verdict at the `+` root alone:
g119-uL : U g119-lC
g119-uL = LeftU (LetterU 'b')

g119-vL : U g119-lC
g119-vL = RightU (ListU (PairU (LetterU 'd') (LetterU 'd') ∷ []))

g119-greedyL : g119-lC ⊢ g119-uL >ᵍ g119-vL
g119-greedyL = GreedyOrder.sub GreedyOrder.choice-lr

g119-shortL : ShortPair g119-lC
g119-shortL = ( g119-uL , ( g119-vL , ( g119-greedyL , s≤s (s≤s z≤n) ) ) )

g119-¬isoL : ¬ IsoMod.Iso g119-lC
g119-¬isoL = noniso₁→¬iso (short→noniso₁ g119-shortL)

g119-decL : is-just ( dec-Iso? g119-lC ) ≡ true
g119-decL = refl

-- (120) THE BARE-`+` RESIDUAL SURVEY — CLEAN. Five shapes of the
--   (118) open class (pair-free trees with `+`), each measured for
--   the `Row★-core` residual: the residual scan `●-goM` and the
--   free chain `●-min-★rn-go` PUBLISH at every one, and `dec-Iso?`
--   answers at every row. N1: both legs pair-free NON-STAR over a
--   pair-free right, cross gap 1 (the riskiest cell: both leg
--   records are `inj₂`); N5: equal-length letter legs (cross gap
--   0); N6: the longer leg on the LEFT; N3: the N1 left over a
--   pair-CARRYING right (` d2★ `); N7: a SPINE whose near factor
--   is the bare `+` (the other open shape). NO residual exists at
--   any of them. CONSEQUENCE FOR THE NEXT STEP: at a bare-`+`
--   left the free chain never declined in this survey — the (100)
--   induction's `base` at the `+-goM` merge decline is never
--   reached here, which points at the missing lemma being
--   `+-goM` PUBLISHING whenever both leg records are `just`
--   (then the bare-`+` row case follows from the (117) leg
--   recursion alone). Compare (119): at the bare-`+` node there
--   both publish too.
g120-l1 : RE
g120-l1 = ( r32-b + r32-d2 ` 4762 )

g120-kl1 : KGap g120-l1
g120-kl1 = g64-kr g120-l1 refl

g120-rp1 : RP g120-l1
g120-rp1 = g64-rp✓ g120-l1 refl

g120-scan1 : is-just ( ●-goM {l = g120-l1} {s = r32-b} {4763}
                       (just g120-kl1) (just g89-ks-b) g120-rp1 ) ≡ true
g120-scan1 = refl

g120-chain1 : is-just ( ●-min-★rn-go {s = r32-b} {4763} g120-l1
                        (just g89-ks-b) ) ≡ true
g120-chain1 = refl

g120-oracle1 : is-just ( KnownM? ( g120-l1 ● r32-b ` 4763 ) ) ≡ true
g120-oracle1 = refl

g120-dec1 : is-just ( dec-Iso? ( g120-l1 ● r32-b ` 4763 ) ) ≡ true
g120-dec1 = refl

g120-l5 : RE
g120-l5 = ( r32-b + r32-d ` 4764 )

g120-kl5 : KGap g120-l5
g120-kl5 = g64-kr g120-l5 refl

g120-rp5 : RP g120-l5
g120-rp5 = g64-rp✓ g120-l5 refl

g120-scan5 : is-just ( ●-goM {l = g120-l5} {s = r32-b} {4765}
                       (just g120-kl5) (just g89-ks-b) g120-rp5 ) ≡ true
g120-scan5 = refl

g120-chain5 : is-just ( ●-min-★rn-go {s = r32-b} {4765} g120-l5
                        (just g89-ks-b) ) ≡ true
g120-chain5 = refl

g120-dec5 : is-just ( dec-Iso? ( g120-l5 ● r32-b ` 4765 ) ) ≡ true
g120-dec5 = refl

g120-l6 : RE
g120-l6 = ( r32-d2 + r32-b ` 4766 )

g120-kl6 : KGap g120-l6
g120-kl6 = g64-kr g120-l6 refl

g120-rp6 : RP g120-l6
g120-rp6 = g64-rp✓ g120-l6 refl

g120-scan6 : is-just ( ●-goM {l = g120-l6} {s = r32-b} {4767}
                       (just g120-kl6) (just g89-ks-b) g120-rp6 ) ≡ true
g120-scan6 = refl

g120-chain6 : is-just ( ●-min-★rn-go {s = r32-b} {4767} g120-l6
                        (just g89-ks-b) ) ≡ true
g120-chain6 = refl

g120-dec6 : is-just ( dec-Iso? ( g120-l6 ● r32-b ` 4767 ) ) ≡ true
g120-dec6 = refl

g120-l3 : RE
g120-l3 = ( r32-b + r32-d2 ` 4768 )

g120-kl3 : KGap g120-l3
g120-kl3 = g64-kr g120-l3 refl

g120-rp3 : RP g120-l3
g120-rp3 = g64-rp✓ g120-l3 refl

g120-scan3 : is-just ( ●-goM {l = g120-l3} {s = r32-d2★} {4769}
                       (just g120-kl3) (just g93-ksD) g120-rp3 ) ≡ true
g120-scan3 = refl

g120-chain3 : is-just ( ●-min-★rn-go {s = r32-d2★} {4769} g120-l3
                        (just g93-ksD) ) ≡ true
g120-chain3 = refl

g120-dec3 : is-just ( dec-Iso? ( g120-l3 ● r32-d2★ ` 4769 ) ) ≡ true
g120-dec3 = refl

g120-l7 : RE
g120-l7 = ( ( r32-b + r32-d2 ` 4770 ) ● r32-b ` 4771 )

g120-kl7 : KGap g120-l7
g120-kl7 = g64-kr g120-l7 refl

g120-rp7 : RP g120-l7
g120-rp7 = g64-rp✓ g120-l7 refl

g120-scan7 : is-just ( ●-goM {l = g120-l7} {s = r32-b} {4772}
                       (just g120-kl7) (just g89-ks-b) g120-rp7 ) ≡ true
g120-scan7 = refl

g120-chain7 : is-just ( ●-min-★rn-go {s = r32-b} {4772} g120-l7
                        (just g89-ks-b) ) ≡ true
g120-chain7 = refl

g120-dec7 : is-just ( dec-Iso? ( g120-l7 ● r32-b ` 4772 ) ) ≡ true
g120-dec7 = refl

-- (121) THE (75) MERGE DECLINE IS NOT A RESIDUAL — the naive
--   lemma "`+-goM` publishes on `just` inputs" is FALSE in general
--   (the (75) note's `$ a + ($ c ● $ d) `: both records present,
--   both empty, no cross NRP — the merge declines), but at a
--   bare-`+` LEFT in a row the decline is always rescued. N8: the
--   exact (75) shape as a row — ` $a + ($c ● $d) ` over a letter:
--   the residual scan PUBLISHES the empty verdict (inj₂) and the
--   free chain PUBLISHES TOO, via the exact star-free search
--   `sfM` (the row is star-free); `dec-Iso?` answers. N9: the
--   same left over ` d2★ ` — now NON-star-free, so no exact-search
--   rescue exists and the merge must publish by itself (padded
--   star pairs give both leg-rights an NRP): it does. N10: a star
--   in the right `+` leg over a letter: the chain publishes. So
--   the bare-`+` row case is a BRIDGE law — the free chain never
--   declines at a `+` left whose legs are pair-free over a record
--   right — with two rescue routes: `sfM` at star-free rows,
--   `+-goM-pub⊎` at non-star-free rows (some leg-right has an
--   NRP, so some leg record is `inj₁`).
g121-la : RE
g121-la = $ 'a' ` 4780

g121-lcd : RE
g121-lcd = ( ( $ 'c' ` 4781 ) ● ( $ 'd' ` 4782 ) ` 4783 )

g121-l8 : RE
g121-l8 = ( g121-la + g121-lcd ` 4784 )

g121-kl8 : KGap g121-l8
g121-kl8 = g64-kr g121-l8 refl

g121-rp8 : RP g121-l8
g121-rp8 = g64-rp✓ g121-l8 refl

g121-scan8 : is-just ( ●-goM {l = g121-l8} {s = r32-b} {4785}
                       (just g121-kl8) (just g89-ks-b) g121-rp8 ) ≡ true
g121-scan8 = refl

g121-chain8 : is-just ( ●-min-★rn-go {s = r32-b} {4785} g121-l8
                        (just g89-ks-b) ) ≡ true
g121-chain8 = refl

g121-oracle8 : is-just ( KnownM? ( g121-l8 ● r32-b ` 4785 ) ) ≡ true
g121-oracle8 = refl

g121-dec8 : is-just ( dec-Iso? ( g121-l8 ● r32-b ` 4785 ) ) ≡ true
g121-dec8 = refl

g121-scan9 : is-just ( ●-goM {l = g121-l8} {s = r32-d2★} {4786}
                       (just g121-kl8) (just g93-ksD) g121-rp8 ) ≡ true
g121-scan9 = refl

g121-chain9 : is-just ( ●-min-★rn-go {s = r32-d2★} {4786} g121-l8
                        (just g93-ksD) ) ≡ true
g121-chain9 = refl

g121-oracle9 : is-just ( KnownM? ( g121-l8 ● r32-d2★ ` 4786 ) ) ≡ true
g121-oracle9 = refl

g121-l10 : RE
g121-l10 = ( g121-la + ( g121-lcd * ( RE.ε∉fst RE.ε∉$ ) ` 4787 ) ` 4788 )

g121-kl10 : KGap g121-l10
g121-kl10 = g64-kr g121-l10 refl

g121-rp10 : RP g121-l10
g121-rp10 = g64-rp✓ g121-l10 refl

g121-chain10 : is-just ( ●-min-★rn-go {s = r32-b} {4789} g121-l10
                         (just g89-ks-b) ) ≡ true
g121-chain10 = refl

-- (122) THE BARE-`+` BRIDGE LAW AT WORK (`●-rn-never-sum-nsf`,
--   SumDriver): at a NON-STAR-FREE row with pair-free legs, the
--   free chain never declines at a `+` left. The two (121) nodes
--   restated as ONE call each — N9 (star in the RIGHT factor, so
--   the `s`-case of the pair-data argument) and N10 (a star in the
--   right `+` leg, the `b`-case). The `¬sf` side conditions are
--   constructor-absurd (a star is never star-free); the NoRel★
--   data is pure structure plus the pair-free refutation below.
g122-¬RP-lcd : ¬ RP g121-lcd
g122-¬RP-lcd p = RP-●¬ p (λ ( u , ( v , d ) ) → no-RP-$ u v d)
                         (λ ( u , ( v , d ) ) → no-RP-$ u v d)

g122-h9 : ( h : ●-min-★rn-go {s = r32-d2★} {4786} g121-l8
                (just g93-ksD) ≡ nothing ) → ⊥
g122-h9 = ●-rn-never-sum-nsf {s = r32-d2★} {4786} g121-la g121-lcd 4784
            (λ { (sf-● _ ()) }) Unit.tt (Unit.tt , Unit.tt) g93-ksD

g122-h10 : ( h : ●-min-★rn-go {s = r32-b} {4789} g121-l10
                 (just g89-ks-b) ≡ nothing ) → ⊥
g122-h10 = ●-rn-never-sum-nsf {s = r32-b} {4789}
             g121-la ( g121-lcd * ( RE.ε∉fst RE.ε∉$ ) ` 4787 ) 4788
             (λ { (sf-● (sf-+ _ ()) _) })
             Unit.tt ( g122-¬RP-lcd , ( Unit.tt , Unit.tt ) ) g89-ks-b

-- (123) THE BARE-`+` NODES ENTER THE SHAPE CAPSTONE
--   (`RowCover (+)`, `●-row★-core-RowCover`, SumDriver): a `+`
--   root whose legs carry the strict pair-free data is COVERED —
--   the (118) honest gap "a tree carrying a BARE `+` factor" is
--   closed for the pair-free-legs shape, at EVERY row: star-free
--   rows through the exact search, non-star-free rows through the
--   (122) bridge law (the induction's `+` clause). N8 (star-free
--   row over a letter) is the new branch; N9/N10 (121) restated
--   through ONE capstone call each. The bridge law itself is now
--   a direct call of the extended induction at a `+` root (N8).
g123-n8 : ( g : ●-goM {l = g121-l8} {s = r32-b} {4785}
                 (just g121-kl8) (just g89-ks-b) g121-rp8 ≡ nothing )
        → ( h : ●-min-★rn-go {s = r32-b} {4785} g121-l8
                 (just g89-ks-b) ≡ nothing )
        → ⊥
g123-n8 g h = ●-row★-core-RowCover g121-l8
                  (inj₁ ( Unit.tt , ( Unit.tt , Unit.tt ) ))
                  g121-rp8 g121-kl8 g89-ks-b g h

g123-n9 : ( g : ●-goM {l = g121-l8} {s = r32-d2★} {4786}
                 (just g121-kl8) (just g93-ksD) g121-rp8 ≡ nothing )
        → ( h : ●-min-★rn-go {s = r32-d2★} {4786} g121-l8
                 (just g93-ksD) ≡ nothing )
        → ⊥
g123-n9 g h = ●-row★-core-RowCover g121-l8
                  (inj₁ ( Unit.tt , ( Unit.tt , Unit.tt ) ))
                  g121-rp8 g121-kl8 g93-ksD g h

g123-n10 : ( g : ●-goM {l = g121-l10} {s = r32-b} {4789}
                  (just g121-kl10) (just g89-ks-b) g121-rp10
                  ≡ nothing )
         → ( h : ●-min-★rn-go {s = r32-b} {4789} g121-l10
                  (just g89-ks-b) ≡ nothing )
         → ⊥
g123-n10 g h = ●-row★-core-RowCover g121-l10
                   (inj₁ ( Unit.tt , ( g122-¬RP-lcd
                                    , ( Unit.tt , Unit.tt ) ) ) )
                   g121-rp10 g121-kl10 g89-ks-b g h

g123-h8 : ( h : ●-min-★rn-go {s = r32-b} {4785} g121-l8
                (just g89-ks-b) ≡ nothing ) → ⊥
g123-h8 = ●-rn-never-NoRel {s = r32-b} {4785} g121-l8
            ( Unit.tt , ( Unit.tt , Unit.tt ) ) g89-ks-b

-- (124) THE HEADLINE AS A DECISION PROCEDURE (`dec-Iso`,
--   SumDriver): the shape dispatch makes `Row★-core` a theorem
--   for EVERY tree, `●-row★-reduce` turns it into the oracle's
--   one missing hypothesis, and `dec-Iso : ( r ) → Dec (Iso r)`
--   extracts `dec-Iso?`'s answer at every input — the `nothing`
--   branch is absurd BY THE DISPATCH, not by inspection of the
--   node. Battery: the decision computes at derived-free nodes,
--   at the (31) class node (YES), and at the (119) node — whose
--   `¬ Iso` verdict was a HAND-BUILT witness there and is here
--   COMPUTED by the procedure.
g124-ε : Nullary.isYes (dec-Iso ε) ≡ true
g124-ε = refl
g124-$ : Nullary.isYes (dec-Iso ( $ 'q' ` 480 )) ≡ true
g124-$ = refl
g124-492 : Nullary.isYes (dec-Iso ( A1 ● rM2 ` 492 )) ≡ true
g124-492 = refl
g124-rC : Nullary.isNo (dec-Iso g119-rC) ≡ true
g124-rC = refl

-- (125) THE DECISION SWEEP (`dec-Iso` on every measured node,
--   (124) headline): the decision procedure answers at EVERY node
--   of the three open-item batteries — 52 nodes, all of them
--   once don't-know territory — and at the bare-`+` nodes of
--   (119)/(121)/(123). The PICTURE records each verdict (bit = 1
--   means `Iso` YES); the `refl`s only typecheck if every
--   `dec-Iso` call evaluates to a concrete `yes`/`no` — the
--   dispatch never reaches the absurd branch. Style as `r32-mask`.
g125-pic32 : ℕ
g125-pic32 =
          r32-bit (Nullary.isYes (dec-Iso r32-N01)) * 1
          + r32-bit (Nullary.isYes (dec-Iso r32-N02)) * 2
          + r32-bit (Nullary.isYes (dec-Iso r32-N03)) * 4
          + r32-bit (Nullary.isYes (dec-Iso r32-N04)) * 8
          + r32-bit (Nullary.isYes (dec-Iso r32-N05)) * 16
          + r32-bit (Nullary.isYes (dec-Iso r32-N06)) * 32
          + r32-bit (Nullary.isYes (dec-Iso r32-N07)) * 64
          + r32-bit (Nullary.isYes (dec-Iso r32-N08)) * 128
          + r32-bit (Nullary.isYes (dec-Iso r32-N09)) * 256
          + r32-bit (Nullary.isYes (dec-Iso r32-N10)) * 512
          + r32-bit (Nullary.isYes (dec-Iso r32-N11)) * 1024
          + r32-bit (Nullary.isYes (dec-Iso r32-N12)) * 2048
          + r32-bit (Nullary.isYes (dec-Iso r32-N13)) * 4096
          + r32-bit (Nullary.isYes (dec-Iso r32-N14)) * 8192
          + r32-bit (Nullary.isYes (dec-Iso r32-N15)) * 16384
          + r32-bit (Nullary.isYes (dec-Iso r32-N16)) * 32768
          + r32-bit (Nullary.isYes (dec-Iso r32-N17)) * 65536
          + r32-bit (Nullary.isYes (dec-Iso r32-N18)) * 131072

g125-pic32-is : g125-pic32 ≡ 128
g125-pic32-is = refl
g125-pic33 : ℕ
g125-pic33 =
          r32-bit (Nullary.isYes (dec-Iso r33-N01)) * 1
          + r32-bit (Nullary.isYes (dec-Iso r33-N02)) * 2
          + r32-bit (Nullary.isYes (dec-Iso r33-N03)) * 4
          + r32-bit (Nullary.isYes (dec-Iso r33-N04)) * 8
          + r32-bit (Nullary.isYes (dec-Iso r33-N05)) * 16
          + r32-bit (Nullary.isYes (dec-Iso r33-N06)) * 32
          + r32-bit (Nullary.isYes (dec-Iso r33-N07)) * 64
          + r32-bit (Nullary.isYes (dec-Iso r33-N08)) * 128
          + r32-bit (Nullary.isYes (dec-Iso r33-N09)) * 256
          + r32-bit (Nullary.isYes (dec-Iso r33-N10)) * 512
          + r32-bit (Nullary.isYes (dec-Iso r33-N11)) * 1024
          + r32-bit (Nullary.isYes (dec-Iso r33-N12)) * 2048
          + r32-bit (Nullary.isYes (dec-Iso r33-N13)) * 4096
          + r32-bit (Nullary.isYes (dec-Iso r33-N14)) * 8192

g125-pic33-is : g125-pic33 ≡ 0
g125-pic33-is = refl
g125-pic34 : ℕ
g125-pic34 =
          r32-bit (Nullary.isYes (dec-Iso r34-N01)) * 1
          + r32-bit (Nullary.isYes (dec-Iso r34-N02)) * 2
          + r32-bit (Nullary.isYes (dec-Iso r34-N03)) * 4
          + r32-bit (Nullary.isYes (dec-Iso r34-N04)) * 8
          + r32-bit (Nullary.isYes (dec-Iso r34-N05)) * 16
          + r32-bit (Nullary.isYes (dec-Iso r34-N06)) * 32
          + r32-bit (Nullary.isYes (dec-Iso r34-N07)) * 64
          + r32-bit (Nullary.isYes (dec-Iso r34-N08)) * 128
          + r32-bit (Nullary.isYes (dec-Iso r34-N09)) * 256
          + r32-bit (Nullary.isYes (dec-Iso r34-N10)) * 512
          + r32-bit (Nullary.isYes (dec-Iso r34-N11)) * 1024
          + r32-bit (Nullary.isYes (dec-Iso r34-N12)) * 2048
          + r32-bit (Nullary.isYes (dec-Iso r34-N13)) * 4096
          + r32-bit (Nullary.isYes (dec-Iso r34-N14)) * 8192
          + r32-bit (Nullary.isYes (dec-Iso r34-N15)) * 16384
          + r32-bit (Nullary.isYes (dec-Iso r34-N16)) * 32768
          + r32-bit (Nullary.isYes (dec-Iso r34-N17)) * 65536
          + r32-bit (Nullary.isYes (dec-Iso r34-N18)) * 131072
          + r32-bit (Nullary.isYes (dec-Iso r34-N19)) * 262144
          + r32-bit (Nullary.isYes (dec-Iso r34-N20)) * 524288

g125-pic34-is : g125-pic34 ≡ 0
g125-pic34-is = refl
g125-picN : ℕ
g125-picN =
          r32-bit (Nullary.isYes (dec-Iso g119-rC)) * 1
          + r32-bit (Nullary.isYes (dec-Iso g121-l8)) * 2
          + r32-bit (Nullary.isYes (dec-Iso ( g121-l8 ● r32-b ` 4785 ))) * 4
          + r32-bit (Nullary.isYes (dec-Iso ( g121-l8 ● r32-d2★ ` 4786 ))) * 8
          + r32-bit (Nullary.isYes (dec-Iso ( g121-l10 ● r32-b ` 4789 ))) * 16

g125-picN-is : g125-picN ≡ 0
g125-picN-is = refl
```
