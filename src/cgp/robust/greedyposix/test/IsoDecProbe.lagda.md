# IsoDecProbe: the machine checks for `dec-Iso`

The DECISION-LAYER probes, moved with `dec-Iso` from `SumTests` §7
(127) and SCOPED DOWN by (146) to what the no-`Maybe` decision actually
is: the `g119-*` hand-built `¬ Iso` witnesses (the counterexamples the
COMPUTED verdict must agree with), the `dec-Iso` verdict checks and the
picture sweeps, and the (143)-(145) agreement readings that measure
`dec-Short?2`/`dec-Long?2`/`dec-MGP` against the partial tests they
replace. The ENGINE-layer families that were here — the
`●-goM`/`●-min-★rn-go`/`KnownM?` publications, the bare-`+` residual
surveys and the bridge-law readings — are GONE: those are engine
measurements, and engine measurements belong to the engine's own
document and battery. Numbered `(n)` references in
the prose below point at the same-numbered batteries of
`cgp.robust.greedyposix.SumTests` (the §7 document); the inputs those
probes share with it (`A1`, `rM3`, the `r32/r33/r34` node families,
the `dec-yes?`/`dec-no?` helpers) are imported from it UNQUALIFIED.
The decision procedures themselves live in
`cgp.robust.greedyposix.IsoCheck`.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.test.IsoDecProbe where

import cgp.robust.greedyposix.test.SumTests as SumTests
open SumTests

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver
import cgp.robust.greedyposix.test.SumBattery as SumBattery
open SumBattery

import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso
  using ( tri; ShortPair; short→noniso₁; noniso₁→¬iso; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.IsoCheck as IsoMod
open IsoMod using ( dec-Short?; dec-Long?; dec-Iso
        ; dec-Short?2; dec-Long?2; dec-MGP)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( b2b; star-b2b; len≥1; dnp-★)

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf?; is-yes?; sf-$)

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( rp?; RP; dnp?; nrp?; dnp-●?; dnp-★?; sp-+←×; lp-+←×; crossShort?
        ; no-RP-$; RP-●¬)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; ¬nrp; ¬dnp; mgpZ?; dgpZ?; allTrees∈; allPairs∈; ★-min-bound
        ; ★-der-diff; none; ∈l-ˡ; ∈l-ʳ; ∈l-map; uniq?; uniq-$; ∸-ext
        ; flatVal?; resid-●?; residLP-●?; residLP-fit?)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear
  using ( Sem; WindowSide?; minDiff-ub?; minDiff-ub?-just; exact-∀; Dist?
        ; handle?; len∈; _∪_; _⊕_; d≤p*d; ★-pair-at; ∪-pairˡ
        ; two∪-zero-pair; two∪-min-zero; ★-pair-len; two∪-MGP; ●ˡ; ●ʳ; +ˡ
        ; +ʳ; noPair-$; flatLen-$; ★-mix-zero; ★-neq-len; ★-nozero
        ; ★-★-zero; ★-zero-if; ★-zero-cases; ★-gap-sem; ★-zero-none
        ; cat-zero-bdd?; side-form?; cat-zero-side?; cat-zero-pmp?)

import Data.Bool as Bool
open Bool using ( Bool; true)

import Data.List as List
open List using (List; []; _∷_)

import Data.Maybe as Maybe
open Maybe using ( Maybe; just; nothing)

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

import Data.Product as Product
open Product using ( _×_; _,_; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using ( Dec; yes; no; ¬_)

import Relation.Binary.PropositionalEquality as Eq
open Eq using ( _≡_; refl; trans; sym)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

-- (119) THE HAND-BUILT `¬ Iso` WITNESSES, KEPT AS WITNESSES. At
--   ` lC = b + d2★ ` the pair ` uL = LeftU b ` (length 1) and
--   ` vL = RightU [dd] ` (length 2) is a `ShortPair`: greedy
--   prefers the left alternative (`choice-lr`) although it is
--   STRICTLY SHORTER — POSIX compares word lengths first
--   (`len->`/`len-≡`), so no POSIX derivation exists. Hence
--   `¬ Iso lC`, and the same pair padded through the `●` root
--   (` uC = "bb" ` length 2, ` vC = "ddb" ` length 3) gives
--   `¬ Iso rC`. THESE TWO NODES are inputs of the decision probes
--   below (`g124-rC`, `g125-picN`, `sp2-agree-rC`, `lp2-agree-rC`),
--   where the SAME verdict is COMPUTED by `dec-Iso` on the no-`Maybe`
--   legs, and the hand-built term is the CHECK that the computation
--   agrees with. (146): this section's ENGINE readings — the
--   `●-goM`/`●-min-★rn-go`/`KnownM?` publications and the `dec-Iso?`
--   don't-know checks — were removed. This file is the DECISION probe;
--   at this node the publication is a THEOREM (`Row★-core-all`, the
--   shape dispatch), not a measurement.
g119-lC : RE
g119-lC = ( r32-b + r32-d2★ ` 4760 )

g119-rC : RE
g119-rC = ( g119-lC ● r32-b ` 4761 )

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

-- (121) THE BARE-`+` LEFTS, KEPT AS INPUTS. ` l8 = ($a + ($c ● $d)) `
--   is the (75) merge shape used as a ROW left, and ` l10 ` puts a
--   `★` in its right `+` leg. Their engine-layer readings — the
--   `●-goM` scan, the `●-min-★rn-go` free chain, the `KnownM?`
--   publication and the `dec-Iso?` verdicts — were removed by (146):
--   the free chain at a `+` left whose legs are pair-free over a
--   record right is a THEOREM now (`●-rn-never-sum-nsf`), not a
--   measurement. THE REGEXES STAY: ` l8 ● b `, ` l8 ● d2★ ` and
--   ` l10 ● b ` are inputs of the (124)/(125) decision probes below.
g121-la : RE
g121-la = $ 'a' ` 4780

g121-lcd : RE
g121-lcd = ( ( $ 'c' ` 4781 ) ● ( $ 'd' ` 4782 ) ` 4783 )

g121-l8 : RE
g121-l8 = ( g121-la + g121-lcd ` 4784 )

g121-l10 : RE
g121-l10 = ( g121-la + ( g121-lcd * ( RE.ε∉fst RE.ε∉$ ) ` 4787 ) ` 4788 )

-- (124) THE HEADLINE AS A DECISION PROCEDURE (`dec-Iso` of
--   `IsoCheck`): the shape dispatch makes `Row★-core` a theorem
--   for EVERY tree, `●-row★-reduce` turns it into the oracle's
--   one missing hypothesis, and `dec-Iso : ( r ) → Dec (Iso r)`
--   computes `dec-Iso?`'s answer at every input — since (145) via
--   the NO-`Maybe` legs `dec-Short?2`/`dec-Long?2`, whose case trees
--   have no `nothing` arm AT ALL (the declines are refuted by the
--   instantiated status oracles, not absorbed).
--   Battery: the decision computes at derived-free nodes,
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
--   (119)/(121). The PICTURE records each verdict (bit = 1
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

-- (143)/(145) THE SHORT LEG WITH NO `Maybe`, AGREEMENT MEASURED.
--   `dec-Short?2` (IsoCheck) builds its verdict at the TOTAL status
--   oracle: `knownM` is `KnownM?` read through `KnownM-known` — the
--   driver `KnownM-known-sf` at the CLOSED row (`●-row★-reduce
--   Row★-core-all`, the (124) dispatch) — so its case tree has NO
--   `nothing` arm and no `⊥-elim`. The comparator since (145) is the
--   ENGINE'S OWN partial test `dec-Short?` (read with §7's `dec-yes?`):
--   the absorbed wrapper `dec-Short` is GONE, and this is the STRONGER
--   measurement — `sp-pol` is 1 only where the engine PUBLISHES a
--   verdict of the same polarity (a don't-know scores 0), and `sp-ans`
--   is 1 wherever the engine publishes at all. Over the 18 nodes of the
--   (32) battery — every one of them former don't-know territory — BOTH
--   sums are 18: the engine publishes at every node and the constructed
--   leg agrees at every node.
--   `dec-MGP` is the SAME oracle as `Dec (MGP r)` — the honest form of
--   the retired `mgpZ?2` stub: NO at a single-tree regex, YES at a star
--   root.

sp-pol : {A : Set} → Maybe ( Dec A ) → Dec A → ℕ
sp-pol (just (yes _)) (yes _) = suc zero
sp-pol (just (no _)) (no _) = suc zero
sp-pol _ _ = zero

sp-ans : {A : Set} → Maybe ( Dec A ) → ℕ
sp-ans (just _) = suc zero
sp-ans nothing = zero

sp2-agree-ε : Nullary.isYes (dec-Short?2 ε) ≡ dec-yes? (dec-Short? ε)
sp2-agree-ε = refl
sp2-agree-$ : Nullary.isYes (dec-Short?2 ( $ 'q' ` 480 ))
          ≡ dec-yes? (dec-Short? ( $ 'q' ` 480 ))
sp2-agree-$ = refl
sp2-agree-492 : Nullary.isYes (dec-Short?2 ( A1 ● rM2 ` 492 ))
            ≡ dec-yes? (dec-Short? ( A1 ● rM2 ` 492 ))
sp2-agree-492 = refl
sp2-agree-rC : Nullary.isYes (dec-Short?2 g119-rC)
           ≡ dec-yes? (dec-Short? g119-rC)
sp2-agree-rC = refl

sp2-agree32 : ℕ
sp2-agree32 =
          sp-pol (dec-Short? r32-N01) (dec-Short?2 r32-N01)
          + sp-pol (dec-Short? r32-N02) (dec-Short?2 r32-N02)
          + sp-pol (dec-Short? r32-N03) (dec-Short?2 r32-N03)
          + sp-pol (dec-Short? r32-N04) (dec-Short?2 r32-N04)
          + sp-pol (dec-Short? r32-N05) (dec-Short?2 r32-N05)
          + sp-pol (dec-Short? r32-N06) (dec-Short?2 r32-N06)
          + sp-pol (dec-Short? r32-N07) (dec-Short?2 r32-N07)
          + sp-pol (dec-Short? r32-N08) (dec-Short?2 r32-N08)
          + sp-pol (dec-Short? r32-N09) (dec-Short?2 r32-N09)
          + sp-pol (dec-Short? r32-N10) (dec-Short?2 r32-N10)
          + sp-pol (dec-Short? r32-N11) (dec-Short?2 r32-N11)
          + sp-pol (dec-Short? r32-N12) (dec-Short?2 r32-N12)
          + sp-pol (dec-Short? r32-N13) (dec-Short?2 r32-N13)
          + sp-pol (dec-Short? r32-N14) (dec-Short?2 r32-N14)
          + sp-pol (dec-Short? r32-N15) (dec-Short?2 r32-N15)
          + sp-pol (dec-Short? r32-N16) (dec-Short?2 r32-N16)
          + sp-pol (dec-Short? r32-N17) (dec-Short?2 r32-N17)
          + sp-pol (dec-Short? r32-N18) (dec-Short?2 r32-N18)

sp2-agree32-is : sp2-agree32 ≡ 18
sp2-agree32-is = refl

sp2-answers32 : ℕ
sp2-answers32 =
          sp-ans (dec-Short? r32-N01)
          + sp-ans (dec-Short? r32-N02)
          + sp-ans (dec-Short? r32-N03)
          + sp-ans (dec-Short? r32-N04)
          + sp-ans (dec-Short? r32-N05)
          + sp-ans (dec-Short? r32-N06)
          + sp-ans (dec-Short? r32-N07)
          + sp-ans (dec-Short? r32-N08)
          + sp-ans (dec-Short? r32-N09)
          + sp-ans (dec-Short? r32-N10)
          + sp-ans (dec-Short? r32-N11)
          + sp-ans (dec-Short? r32-N12)
          + sp-ans (dec-Short? r32-N13)
          + sp-ans (dec-Short? r32-N14)
          + sp-ans (dec-Short? r32-N15)
          + sp-ans (dec-Short? r32-N16)
          + sp-ans (dec-Short? r32-N17)
          + sp-ans (dec-Short? r32-N18)

sp2-answers32-is : sp2-answers32 ≡ 18
sp2-answers32-is = refl

mgpD-b2b : Nullary.isNo (dec-MGP b2b) ≡ true
mgpD-b2b = refl
mgpD-star : Nullary.isYes (dec-MGP star-b2b) ≡ true
mgpD-star = refl

-- (144)/(145) THE LONG LEG WITH NO `Maybe`, AGREEMENT MEASURED. Same
--   reading of the D-side oracle: `knownD` is `KnownD?` through
--   `KnownD-known` (NO row — the D chain closed outright, `SumDriver`
--   §3), and `dec-Long?2` builds its verdict under the left child's own
--   `no` witness, the hypothesis `lp-●-resid?-¬LP` asks for at the (31)
--   stall. The comparator since (145) is the ENGINE'S OWN partial test
--   `dec-Long?` (the absorbed wrapper `dec-Long` is GONE): the polarity
--   bits agree at EVERY node of both batteries — 18/18 on (32) and
--   14/14 on (33), the family that produced the (31) don't-knows —
--   AND the engine answers at every one of them (the `sp-ans` sums are
--   18 and 14), plus the (124) headline nodes one by one.

lp2-agree-ε : Nullary.isYes (dec-Long?2 ε) ≡ dec-yes? (dec-Long? ε)
lp2-agree-ε = refl
lp2-agree-$ : Nullary.isYes (dec-Long?2 ( $ 'q' ` 480 ))
          ≡ dec-yes? (dec-Long? ( $ 'q' ` 480 ))
lp2-agree-$ = refl
lp2-agree-492 : Nullary.isYes (dec-Long?2 ( A1 ● rM2 ` 492 ))
            ≡ dec-yes? (dec-Long? ( A1 ● rM2 ` 492 ))
lp2-agree-492 = refl
lp2-agree-rC : Nullary.isYes (dec-Long?2 g119-rC)
           ≡ dec-yes? (dec-Long? g119-rC)
lp2-agree-rC = refl

lp2-agree32 : ℕ
lp2-agree32 =
          sp-pol (dec-Long? r32-N01) (dec-Long?2 r32-N01)
          + sp-pol (dec-Long? r32-N02) (dec-Long?2 r32-N02)
          + sp-pol (dec-Long? r32-N03) (dec-Long?2 r32-N03)
          + sp-pol (dec-Long? r32-N04) (dec-Long?2 r32-N04)
          + sp-pol (dec-Long? r32-N05) (dec-Long?2 r32-N05)
          + sp-pol (dec-Long? r32-N06) (dec-Long?2 r32-N06)
          + sp-pol (dec-Long? r32-N07) (dec-Long?2 r32-N07)
          + sp-pol (dec-Long? r32-N08) (dec-Long?2 r32-N08)
          + sp-pol (dec-Long? r32-N09) (dec-Long?2 r32-N09)
          + sp-pol (dec-Long? r32-N10) (dec-Long?2 r32-N10)
          + sp-pol (dec-Long? r32-N11) (dec-Long?2 r32-N11)
          + sp-pol (dec-Long? r32-N12) (dec-Long?2 r32-N12)
          + sp-pol (dec-Long? r32-N13) (dec-Long?2 r32-N13)
          + sp-pol (dec-Long? r32-N14) (dec-Long?2 r32-N14)
          + sp-pol (dec-Long? r32-N15) (dec-Long?2 r32-N15)
          + sp-pol (dec-Long? r32-N16) (dec-Long?2 r32-N16)
          + sp-pol (dec-Long? r32-N17) (dec-Long?2 r32-N17)
          + sp-pol (dec-Long? r32-N18) (dec-Long?2 r32-N18)

lp2-agree32-is : lp2-agree32 ≡ 18
lp2-agree32-is = refl

lp2-answers32 : ℕ
lp2-answers32 =
          sp-ans (dec-Long? r32-N01)
          + sp-ans (dec-Long? r32-N02)
          + sp-ans (dec-Long? r32-N03)
          + sp-ans (dec-Long? r32-N04)
          + sp-ans (dec-Long? r32-N05)
          + sp-ans (dec-Long? r32-N06)
          + sp-ans (dec-Long? r32-N07)
          + sp-ans (dec-Long? r32-N08)
          + sp-ans (dec-Long? r32-N09)
          + sp-ans (dec-Long? r32-N10)
          + sp-ans (dec-Long? r32-N11)
          + sp-ans (dec-Long? r32-N12)
          + sp-ans (dec-Long? r32-N13)
          + sp-ans (dec-Long? r32-N14)
          + sp-ans (dec-Long? r32-N15)
          + sp-ans (dec-Long? r32-N16)
          + sp-ans (dec-Long? r32-N17)
          + sp-ans (dec-Long? r32-N18)

lp2-answers32-is : lp2-answers32 ≡ 18
lp2-answers32-is = refl

lp2-agree33 : ℕ
lp2-agree33 =
          sp-pol (dec-Long? r33-N01) (dec-Long?2 r33-N01)
          + sp-pol (dec-Long? r33-N02) (dec-Long?2 r33-N02)
          + sp-pol (dec-Long? r33-N03) (dec-Long?2 r33-N03)
          + sp-pol (dec-Long? r33-N04) (dec-Long?2 r33-N04)
          + sp-pol (dec-Long? r33-N05) (dec-Long?2 r33-N05)
          + sp-pol (dec-Long? r33-N06) (dec-Long?2 r33-N06)
          + sp-pol (dec-Long? r33-N07) (dec-Long?2 r33-N07)
          + sp-pol (dec-Long? r33-N08) (dec-Long?2 r33-N08)
          + sp-pol (dec-Long? r33-N09) (dec-Long?2 r33-N09)
          + sp-pol (dec-Long? r33-N10) (dec-Long?2 r33-N10)
          + sp-pol (dec-Long? r33-N11) (dec-Long?2 r33-N11)
          + sp-pol (dec-Long? r33-N12) (dec-Long?2 r33-N12)
          + sp-pol (dec-Long? r33-N13) (dec-Long?2 r33-N13)
          + sp-pol (dec-Long? r33-N14) (dec-Long?2 r33-N14)

lp2-agree33-is : lp2-agree33 ≡ 14
lp2-agree33-is = refl

lp2-answers33 : ℕ
lp2-answers33 =
          sp-ans (dec-Long? r33-N01)
          + sp-ans (dec-Long? r33-N02)
          + sp-ans (dec-Long? r33-N03)
          + sp-ans (dec-Long? r33-N04)
          + sp-ans (dec-Long? r33-N05)
          + sp-ans (dec-Long? r33-N06)
          + sp-ans (dec-Long? r33-N07)
          + sp-ans (dec-Long? r33-N08)
          + sp-ans (dec-Long? r33-N09)
          + sp-ans (dec-Long? r33-N10)
          + sp-ans (dec-Long? r33-N11)
          + sp-ans (dec-Long? r33-N12)
          + sp-ans (dec-Long? r33-N13)
          + sp-ans (dec-Long? r33-N14)

lp2-answers33-is : lp2-answers33 ≡ 14
lp2-answers33-is = refl
```
