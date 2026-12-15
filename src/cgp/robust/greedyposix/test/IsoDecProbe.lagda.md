# IsoDecProbe: the machine checks for `dec-Iso`

The DECISION-LAYER probes, moved with `dec-Iso` from `SumTests` §7
(127): the machine-checked `¬ Iso` verdicts, the bare-`+` residual
surveys, the bridge-law and shape-capstone readings, the `dec-Iso`
verdict checks and the picture sweeps. Numbered `(n)` references in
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
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso
  using ( tri; ShortPair; LongPair
        ; short→noniso₁; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.IsoCheck as IsoMod
open IsoMod using ( dec-Short?; dec-Long?; dec-Iso?; dec-Iso
        ; dec-Short?2; dec-Long?2; dec-MGP
        ; dec-Short?-known; dec-Long?-total; dec-Short?-sf
        ; dec-Iso?-sf; dec-Iso?-known)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; mb2; star-b2b; nε-b2b
        ; anyTree; wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; sp-★-←nrp; lp-★-←dnp; inv-★-der; tree-≟; dnp-★ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; is-yes? ; sf-$; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; dnp?; nrp?
        ; dnp-+; dnp-●?; dnp-★?
        ; sp-●-right
        ; sp-+→; sp-+←ˡ; sp-+←ʳ; sp-+←×
        ; lp-+→; lp-+←ˡ; lp-+←ʳ; lp-+←×
        ; CrossShort; crossShort?; descend-●; descend-●-narrow
        ; TopShort●; sp-●-←top; topShort→crossSS
        ; descendLP-●; descendLP-●-narrow
        ; TopLong●; lp-●-←top; topLong→crossSS
        ; sp-●-←ˡ; sp-●-←ʳ; lp-●-←ˡ; lp-●-←ʳ
        ; sp-★-←ˡ; lp-★-←ˡ; no-ᵍ-nil-nil; no-RP-ε; no-RP-$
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
