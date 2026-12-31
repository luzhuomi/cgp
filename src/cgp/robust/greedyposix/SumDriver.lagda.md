# SumDriver: composition, engine, and headline decision

MinGap computes `MGP`/`DGP` at star-free regexes (§3), at star roots
and at `●` over a derivation-free left factor (§6). This module adds
the remaining composition it can close: the `+` node, plus the missing
`●` case where the right factor has NO ordered pair at all. MinGap
cannot host either — `WindowDecide` (the window/min-diff decisions)
already depends on MinGap — so they live here, on top of both.

At `(l + s)` the NRP families are complete by head shape
(`der-+LL`/`der-+RR`/`choice-lr`/`no-ᵍ-+RL`, Descend §2):

    NRP (l + s)  =  liftₗ(NRP l)  ⊎  liftᵣ(NRP s)  ⊎  Pair₂ l s

so with each child's status KNOWN (`KGap r = MGP r ⊎ ¬ NRP r`) the
node value needs one more number: the cross minimum `min { |u| ∸ |v| :
u ∈ l , v ∈ s , |v| ≤ |u| }` — exactly `WindowDecide`'s `MinD`,
decidable whenever either side is bounded (`minDiff⊎-lb?` /
`minDiff⊎-rb?`). The DNP families differ in one point: the `choice-lr`
cross is ALWAYS ordered (so it never feeds DNP), but the reversed
`RightU/LeftU` pair is NEVER ordered (`no-ᵍ-+RL`) — an unconditional
DNP family, whose minimum is realized by the `maxLen`-witness of `s`
against the `minTree` of `l` (0 when `s` is unbounded). Hence
`DGP (l + s)` exists UNCONDITIONALLY once both child statuses are
known.

The `KnownM-go`/`KnownD-go` chains below are measurement searches:
`nothing` is a don't-know, not an exact negative verdict. The total decision
layer is assembled in `cgp.robust.greedyposix.IsoCheck`; the §7 batteries
remain in `cgp.robust.greedyposix.test.SumTests` and
`cgp.robust.greedyposix.test.SumBattery`.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumDriver where
```

```agda
import cgp.RE as RE
open RE using (
  RE; ε; $_`_; _●_`_
        ; _+_`_; _*_`_; ε∉ )

import cgp.ParseTree as ParseTree
open ParseTree using (
  U; EmptyU; LetterU; LeftU
        ; RightU; PairU; ListU; flat
        ; _⊢_≟_ )

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (
  tri; ShortPair; LongPair; short→noniso₁
        ; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso )

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound using (
  MaxLen; MinLen; Unbounded; len-MaxLen
        ; len-MinLen; bounds; minTree; bigTree
        ; b2b; anyTree; wlen; len-ListU
        ; len≥1; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; inv-★-der; tree-≟ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using (
  StarFree; sf?; is-yes?; case-ᵍ-LL
        ; case-ᵍ-RR; case-ᵍ-Pair; sf-ε; sf-$
        ; sf-+; sf-●; dec-ᵍ )

import cgp.robust.greedyposix.Descend as Descend
open Descend using (
  nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR
        ; no-ᵍ-+RL; rp?; RP; NRP
        ; DNP; dnp-go; nrp-go; dnp-+
        ; dnp-●-go; dnp-★-go; sp-★-←nrp; lp-★-←dnp
        ; dnp-★; sp-●-right; sp-+→; sp-+←ˡ
        ; sp-+←ʳ; sp-+←×; lp-+→; lp-+←ˡ
        ; lp-+←ʳ; lp-+←×; CrossShort; crossShort?
        ; descend-●; descend-●-narrow; ShortResid●; sp-●-←resid
        ; shortResid→crossSS; descendLP-●; descendLP-●-narrow; LongResid●
        ; lp-●-←resid; longResid→crossSS; sp-●-←ˡ; sp-●-←ʳ
        ; lp-●-←ˡ; lp-●-←ʳ; sp-★-←ˡ; lp-★-←ˡ
        ; no-ᵍ-nil-nil; no-RP-ε; no-RP-$; len-single
        ; rp-●ˡ; rp-●ʳ )

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using (
  MGP; DGP; mgpSR; dgpSR
        ; ¬nrp; ¬dnp; mgpZ-go; dgpZ-go
        ; allTrees; allTrees∈; allPairs; allPairs∈
        ; b2b★; mgp-●ʳ; nrp-●ʳ-pad; gap-●-pad
        ; nrp-●ˡ-pad; nrp-●ˡ-fit; gap-●ˡ-fit; inv-NRP-●
        ; inv-NRP-●ˢ; ★-min-bound; ★-der-diff; srch
        ; SR; found; none; ∈l-ˡ
        ; ∈l-ʳ; ∈l-map; dgp-●ʳ; inv-DNP-●
        ; uniq?; gapP; dgapP; lb-DNP-●
        ; Uniq; uniq-ε; uniq-$; uniq-●
        ; dnp-●ˡ-pad; lb-DNP-●-pairR; ∸-ext; dnp-●ʳ-pad-self
        ; dgap-●-pad-self; dnp-●ˡ-pad²; dgap-●-pad²; flatVal
        ; flatVal-go; mgp-●ˡ-flat; inv-NRP-●ˡ-flat; dgp-●ˡ-uniq
        ; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0; resid-●?; residLP-●-go
        ; residLP-●-go-ok; residLP-fit? )

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide using (
  Window; Pair₂; gapped; MinD
        ; pair-of-win; minDiff⊎-lb?; minDiff⊎-rb? )

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using (
  at-dec; lenU; ≤-sep )

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear using (
  lenSL; Sem; Sem-side; WindowSide-go
        ; pair₂-ub; minDiff-ub-go; minDiff-ub-go-just; posVal
        ; posVal-lenSL-known; exact-∀; ok; fail
        ; Dist-go; realize; realize-Tot; Sem-dec
        ; minVal; repl; AllP-repl; Tot-repl
        ; len∈; Tot-unique; Tot-wlen; SL
        ; Side; sdd-bdd; sdd-pmp; sdd-sum
        ; sdd-cat; _∪_; _⊕_; Closed
        ; head-bdd; dist-ub; dist-ge; d≤p*d
        ; cat-zero-pmp-go; Side-pmp; Side-bdd; side-form?
        ; meet-cat-pair; meet-pmp; lb-minVal; ⊕-liftˡ
        ; ⊕-liftʳ; ∪-liftˡ; ∪-liftʳ; mon
        ; pt; AllP; Tot; addP≡*
        ; suc-*-≡; zero-MGP )

import Data.Bool as Bool
open Bool using (
  Bool; true; false )

import Data.List as List
open List using (
  List; length; []; _∷_ )

import Data.Maybe as Maybe
open Maybe using (
  Maybe; just; nothing; is-just )

import Data.Nat as Nat
open Nat using (
  ℕ; _<_; _+_; suc
        ; zero; z≤n; s≤s; _∸_
        ; _≤_; _≟_ )

import Data.Nat.Properties as NatProperties
open NatProperties using (
  ≤-refl; ≤-trans; <⇒≤; <-trans
        ; <-≤-trans; <-irrefl; ∸-monoˡ-≤; ∸-monoʳ-≤
        ; m∸n≤m; ≤-antisym; ≤-<-trans; ≰⇒>
        ; _≤?_; n∸n≡0; m≤n⇒m≤1+n; m≤n⇒m∸n≡0
        ; m≤n⇒m≤n+o; m≤m+n; m≤n+m; m≤n+m∸n
        ; +-comm; +-monoˡ-≤; +-monoʳ-≤; +-mono-≤
        ; [m+n]∸[m+o]≡n∸o; +-assoc; +-suc; +-identityʳ
        ; +-cancelˡ-≤; +-cancelˡ-<; m∸n+n≡m; m+n∸n≡m
        ; m+n∸m≡n; m+[n∸m]≡n; ∸-+-assoc; *-monoʳ-≤
        ; *-comm; ∸-monoˡ-<; m≤m⊔n; m≤n⊔m
        ; ⊔-lub; +-∸-assoc )

import Data.Sum as Sum
open Sum using (
  _⊎_; inj₁; inj₂ )

import Data.Product as Product
open Product using (
  _×_; _,_; proj₁; proj₂
        ; Σ-syntax )

import Relation.Nullary as Nullary
open Nullary using (
  ¬_; Dec; yes; no )

import Relation.Binary.PropositionalEquality as Eq
open Eq using (
  _≡_; refl; sym; trans
        ; cong; cong₂; subst; subst₂
        ; _≢_ )

import Data.Empty as Empty
open Empty using (
  ⊥; ⊥-elim )

import Data.Unit as Unit
open Unit using (
  ⊤; tt )
```

## 1. Known statuses and candidate pools

```agda
-- Purpose: the KNOWN status of one child factor for the MGP-side
--   composition: a minimal-gap ordered pair, or the exact statement
--   that no ordered pair exists.
-- Used by: mgp-3f, mgp-noL, mgp-noR, KnownM-go.
KGap : RE → Set
KGap r = MGP r ⊎ ( ¬ NRP r )

-- the DGP-side dual (both verdicts are computable for star-free
--   regexes — MinGap's `dgpSF?` decides exactly this shape at a supplied
--   star-free evidence; every star HAS a DGP pair, so the no-case only
--   arises star-free).
-- Used by: dgp-+, KnownD-go.
KLong : RE → Set
KLong r = DGP r ⊎ ( ¬ DNP r )

-- the key functionals of MinGap §2/§7, on PAIR records (the MGP/DGP
--   minimality fields unfold to exactly these forms).
-- Used by: every construction below.
keyN : ∀ { r : RE } → ( q : NRP r ) → ℕ
keyN {r} q = length (proj₁ (flat {r} (proj₁ q))) Nat.∸
             length (proj₁ (flat {r} (proj₁ (proj₂ q))))

keyD : ∀ { r : RE } → ( q : DNP r ) → ℕ
keyD {r} q = length (proj₁ (flat {r} (proj₁ (proj₂ q)))) Nat.∸
             length (proj₁ (flat {r} (proj₁ q)))

-- Purpose: a candidate for the minimal pair of a node: a witness, its
--   key value, and the identifying equation. The composition folds
--   the candidates that EXIST; families without a candidate only
--   contribute lower bounds (through the status / MinD records).
-- Used by: mgp-3f, mgp-noL, mgp-noR, dgp-+.
CandG : ( A : Set ) → ( A → ℕ ) → Set
CandG A key = Σ[ w ∈ A ] Σ[ g ∈ ℕ ] ( key w ≡ g )

numG : ∀ { A : Set } { key : A → ℕ } → CandG A key → ℕ
numG ( _ , ( g , _ ) ) = g

-- the fact "not above the candidate pool" (nothing = no constraint).
belowG : ∀ { A : Set } { key : A → ℕ } → Maybe ( CandG A key ) → ℕ → Set
belowG {key = key} nothing g = ⊤
belowG {key = key} (just a) g = g Nat.≤ numG {key = key} a

below-mp : ∀ { A : Set } { key : A → ℕ } { a? : Maybe ( CandG A key ) }
  { g : ℕ }
  → belowG a? g → ( a : CandG A key ) → a? ≡ just a → g Nat.≤ numG a
below-mp {a? = nothing} tt a ()
below-mp {a? = just a} le .a refl = le

-- fold-in of a candidate (if any) over a base candidate: the result
--   realizes a witness with value below BOTH pools.
-- Used by: mgp-3f, mgp-noL, mgp-noR, dgp-+.
pick₁m : ∀ { A : Set } { key : A → ℕ }
  → ( a? : Maybe ( CandG A key ) ) → ( b : CandG A key )
  → Σ[ c ∈ CandG A key ]
      ( belowG a? (numG c) × numG c Nat.≤ numG b )
pick₁m {key = key} nothing b = b , ( tt , ≤-refl )
pick₁m {key = key} (just a) b with tri ( numG a ) ( numG b )
... | inj₁ lt = a , ( ≤-refl , <⇒≤ lt )
... | inj₂ (inj₁ eq) = a , ( ≤-refl , subst (numG a Nat.≤_) eq ≤-refl )
... | inj₂ (inj₂ lt) = b , ( <⇒≤ lt , ≤-refl )

-- the two instances.
NRP-Cand : ( r : RE ) → Set
NRP-Cand r = CandG ( NRP r ) ( keyN {r} )

Long-Cand : ( r : RE ) → Set
Long-Cand r = CandG ( DNP r ) ( keyD {r} )
```

## 2. The NRP decomposition and lifts at `+`

```agda
-- helper: the cross pair is an ordered pair at (l + s) (choice-lr is
--   unguarded; the length side embeds through the flat-lemmas).
-- Used by: md-cand.
nrp-+× : ∀ { l s : RE } { loc : ℕ } → ( p : Pair₂ l s )
  → NRP ( l + s ` loc )
nrp-+× {l} {s} {loc} ( u , ( v , le ) )
  = LeftU u , ( RightU v , ( GreedyOrder.sub
          (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
      , subst₂ _≤_ (sym (flat-RightU-len {l} {s} {loc} {v}))
                   (sym (flat-LeftU-len {l} {s} {loc} {u})) le ) )

-- the key equations of the three lifts (the congruence form reused by
--   the candidate constructors).
gap-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( q : NRP l )
  → keyN {l + s ` loc} (nrp-+ˡ {l} {s} {loc} q) ≡ keyN {l} q
gap-+ˡ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {u})
              (flat-LeftU-len {l} {s} {loc} {v})

gap-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( q : NRP s )
  → keyN {l + s ` loc} (nrp-+ʳ {l} {s} {loc} q) ≡ keyN {s} q
gap-+ʳ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {u})
              (flat-RightU-len {l} {s} {loc} {v})

gap-+× : ∀ { l s : RE } { loc : ℕ } → ( p : Pair₂ l s )
  → keyN {l + s ` loc} (nrp-+× {l} {s} {loc} p) ≡ gapped {l} {s} p
gap-+× {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {u})
              (flat-RightU-len {l} {s} {loc} {v})

-- the candidate forms of the lifts (the known-minimum record of a
--   child contributes its realizer + key + equation).
liftCand : ∀ { l s : RE } { loc : ℕ } → ( p : MGP l )
  → NRP-Cand ( l + s ` loc )
liftCand {l} {s} {loc} p = nrp-+ˡ (proj₁ p) , ( keyN {l} (proj₁ p)
                                           , gap-+ˡ {l} {s} {loc} (proj₁ p) )

liftCandˢ : ∀ { l s : RE } { loc : ℕ } → ( p : MGP s )
  → NRP-Cand ( l + s ` loc )
liftCandˢ {l} {s} {loc} p = nrp-+ʳ (proj₁ p) , ( keyN {s} (proj₁ p)
                                            , gap-+ʳ {l} {s} {loc} (proj₁ p) )

liftC : ∀ { l s : RE } { loc : ℕ } → ( kl : KGap l )
  → Maybe ( NRP-Cand ( l + s ` loc ) )
liftC {l} {s} {loc} (inj₁ p) = just ( liftCand {l} {s} {loc} p )
liftC (inj₂ ¬n) = nothing

liftCˢ : ∀ { l s : RE } { loc : ℕ } → ( ks : KGap s )
  → Maybe ( NRP-Cand ( l + s ` loc ) )
liftCˢ {l} {s} {loc} (inj₁ p) = just ( liftCandˢ {l} {s} {loc} p )
liftCˢ (inj₂ ¬n) = nothing
```

## 3. The cross minimum as data

```agda
-- helper: the key of an ordered pair of a BOUNDED regex is bounded
--   (used to move the scan bound up to a child minimum).
keyN≤MaxLen : ∀ { r : RE } { jl : ℕ } → ( m : MaxLen r jl )
  → ( q : NRP r ) → keyN {r} q Nat.≤ jl
keyN≤MaxLen {r} m q = ≤-trans
  (m∸n≤m (length (proj₁ (flat {r} (proj₁ q))))
          (length (proj₁ (flat {r} (proj₁ (proj₂ q))))))
  (len-MaxLen m (proj₁ q))

-- helper: the exact arithmetic step, no case split at all: the gap
--   exceeds k (not≤gt), and b ≤ k (≤-<-trans). (A `tri`/`<?`/`≤?`
--   whose scrutinee REDUCES (a stuck ∸) cut-rewrites its indices
--   with a spurious suc; pure lemma composition does not. not≤gt is
--   the pointwise form of ≰⇒> : the relation-implicit form will not
--   unify against a plain negation hypothesis.)
-- Used by: x≤-below.
not≤gt : ( q k : ℕ ) → ¬ ( q Nat.≤ k ) → k Nat.< q
not≤gt q k ¬q≤k = ≰⇒> {q} {k} ¬q≤k

nat-step : ∀ { k b q : ℕ } → ¬ ( q Nat.≤ k )
  → b Nat.≤ k → b Nat.≤ q
nat-step {k} {b} {q} ¬q≤k b≤k
  = <⇒≤ (≤-<-trans b≤k (not≤gt q k ¬q≤k))

-- Purpose: from the no-side of the min-diff scan (no pair reaches the
--   bound K) the LOWER bound b for every pair gap follows: the gap
--   exceeds K, and b ≤ K. No case split on the gap value itself: a
--   `tri`/`<?`/`≤?` whose scrutinee reduces gets cut-rewritten with
--   a spurious suc (nat-step decides on the rigid b instead).
-- Used by: the + case of KnownM-go.
x≤-below : ∀ { r₁ r₂ : RE } { K : ℕ }
  → ( P : ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → ⊥ )
  → ( b : ℕ ) → b Nat.≤ K
  → ( p : Pair₂ r₁ r₂ ) → b Nat.≤ gapped p
x≤-below P b b≤K p = nat-step (P p) b≤K

-- the same when the LEFT side is bounded: EVERY pair gap is at most
--   the bound (the first projection is bounded), so the scan no-side
--   is a CONTRADICTION and anything follows. (m∸n≤m is indexed: n is
--   supplied explicitly, m inferred from the goal spine.)
-- Used by: the + case of KnownM-go (left-bounded no-verdict).
x≤-empty : ∀ { r₁ r₂ : RE } { jl : ℕ }
  → ( m : MaxLen r₁ jl )
  → ( P : ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ jl → ⊥ )
  → ( p : Pair₂ r₁ r₂ ) → ⊥
x≤-empty {r₁} {r₂} {jl} m P p
  = P p (≤-trans
      (m∸n≤m (length (proj₁ (flat {r₁} (proj₁ p))))
              (length (proj₁ (flat {r₂} (proj₁ (proj₂ p))))))
      (len-MaxLen m (proj₁ p)))

-- helper: transport the LEFT side of an inequality along an equation
-- (the motive is internal, so the call never mentions the with-
--   abstracted scrutinee variables).
-- Used by: the min-q functions.
ineqA : ∀ { c a b : ℕ } → a ≡ b → b Nat.≤ c → a Nat.≤ c
ineqA {c} eq le = subst ( λ z → z Nat.≤ c ) (sym eq) le

-- the list helpers of the pool constructions (§6.2, §6.3): the scan
--   range 0..n with MinGap membership, the product list with its two
--   append lemmas, and the total tree-choice function `atT` (the
--   complete existence test `at-dec` at a realised length, `anyTree`
--   elsewhere) with its exactness on realised lengths.
-- Used by: ●-min-★ (§6.2), ●-min-pair (§6.3).
nums : ( n : ℕ ) → List ℕ
nums zero    = zero List.∷ List.[]
nums (suc n) = suc n List.∷ nums n
∈-nums : ( k n : ℕ ) → k Nat.≤ n → k MinGap.∈l nums n
∈-nums zero    zero    z≤n       = ∈l-ˡ
∈-nums zero    (suc n) z≤n       = ∈l-ʳ (∈-nums zero n z≤n)
∈-nums (suc k) (suc n) (s≤s {m = k} k≤n) with k ≟ n
...   | yes refl = ∈l-ˡ
...   | no ¬e    = ∈l-ʳ (∈-nums (suc k) n (≤-sep k≤n ¬e))
z∈-nums : ( n : ℕ ) → zero MinGap.∈l nums n
z∈-nums zero    = ∈l-ˡ
z∈-nums (suc n) = ∈l-ʳ (z∈-nums n)
∈l-++ˡ : ∀ { A : Set } { xs ys : List A } { x }
  → x MinGap.∈l xs → x MinGap.∈l (xs List.++ ys)
∈l-++ˡ ∈l-ˡ          = ∈l-ˡ
∈l-++ˡ (∈l-ʳ x∈)     = ∈l-ʳ (∈l-++ˡ x∈)
∈l-++ʳ : ∀ { A : Set } { xs ys : List A } { x }
  → x MinGap.∈l ys → x MinGap.∈l (xs List.++ ys)
∈l-++ʳ {xs = List.[]}            x∈ = x∈
∈l-++ʳ {xs = y List.∷ ys}       x∈ = ∈l-ʳ (∈l-++ʳ {xs = ys} x∈)
pr : ∀ { A B : Set } → ( as : List A ) → ( bs : List B )
  → List ( A × B )
pr List.[] bs     = List.[]
pr (x List.∷ as) bs = List.map (λ y → ( x , y )) bs List.++ pr as bs
∈-pr : ∀ { A B : Set } ( as : List A ) → ( bs : List B )
  → ( a : A ) → ( b : B )
  → a MinGap.∈l as → b MinGap.∈l bs
  → ( a , b ) MinGap.∈l pr as bs
∈-pr List.[] bs a b () b∈
∈-pr (x List.∷ as) bs .x b ∈l-ˡ b∈
  = ∈l-++ˡ (∈l-map (λ y → ( x , y )) bs b∈)
∈-pr (x List.∷ as) bs c b (∈l-ʳ c∈) b∈
  = ∈l-++ʳ {xs = List.map (λ y → ( x , y )) bs} (∈-pr as bs c b c∈ b∈)
atT : ( r : RE ) → ( a : ℕ ) → U r
atT r a with at-dec r a
...   | no ¬at      = anyTree r
...   | yes ( w , _ ) = w
atT-eq : ( r : RE ) → ( a : ℕ ) → ( u : U r ) → lenU {r} u ≡ a
  → lenU {r} (atT r a) ≡ a
atT-eq r a u eu with at-dec r a
...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
...   | yes ( w , ew ) = ew

-- helper: a MinD record is a GLOBAL lower bound for the cross family
--   (pairs at/over the scan bound lose through g ≤ K). The decision
--   runs on the stuck gap as the FIRST argument of _≤?_ (a stuck
--   scrutinee is abstracted rigidly: hypotheses match the goal
--   verbatim; a decision that reduces, or a split with the literal
--   bound on the left, cut-rewrites indices with a spurious suc).
-- Used by: md-cand, mgp-3f.
md-lower : ∀ { r₁ r₂ : RE } { K : ℕ } → ( md : MinD r₁ r₂ K )
  → ( p : Pair₂ r₁ r₂ ) → proj₁ md Nat.≤ gapped p
md-lower {K = K} ( g , ( g≤K , ( W , minfn ) ) ) p
    with gapped p Nat.≤? K
... | yes q≤K = minfn p q≤K
... | no ¬q≤K = <⇒≤ (≤-<-trans g≤K (not≤gt (gapped p) K ¬q≤K))

-- the cross CANDIDATE: the realizing pair is the MinD window read
--   through pair-of-win; its gap is squeezed to the recorded value g
--   (at most K, and g bounds it below).
-- Used by: mgp-3f.
md-cand : ∀ { l s : RE } { loc : ℕ } { K : ℕ } → ( md : MinD l s K )
  → NRP-Cand ( l + s ` loc )
md-cand {l} {s} {loc} md = nrp-+× {l} {s} {loc} p× , ( g , eq )
  where
  g : ℕ
  g = proj₁ md
  W : Window l s (suc g)
  W = proj₁ (proj₂ (proj₂ md))
  p× : Pair₂ l s
  p× = proj₁ (pair-of-win {l} {s} {j = g} W)
  eq : keyN {l + s ` loc} (nrp-+× {l} {s} {loc} p×) ≡ g
  eq = trans (gap-+× {l} {s} {loc} p×)
       (≤-antisym (proj₂ (pair-of-win {l} {s} {j = g} W))
                  (md-lower md p×))
```

## 4. The MGP compositions at `+`

```agda
-- Purpose: MGP at (l + s) when the cross family is REALIZED (a MinD
--   record at any bound K): the fold of the three family candidates;
--   minimality by the head-shape case analysis of the winner q (cross
--   pairs beyond the scan bound lose through the winner ≤ g ≤ K chain).
-- Used by: KnownM-go.
mgp-3f : ∀ { l s : RE } { loc : ℕ } { K : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( md : MinD l s K )
  → MGP ( l + s ` loc )
mgp-3f {l} {s} {loc} kl ks md =
  proj₁ w , (λ q → min-q kl ks w₁ fS w fL eq-w q)
  where
  cX : NRP-Cand ( l + s ` loc )
  cX = md-cand {l} {s} {loc} md
  pkS : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftCˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cX )
  pkS = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftCˢ {l} {s} {loc} ks) cX
  w₁ : NRP-Cand ( l + s ` loc )
  w₁ = proj₁ pkS
  fS : belowG (liftCˢ {l} {s} {loc} ks) (numG w₁)
         × numG w₁ Nat.≤ numG cX
  fS = proj₂ pkS
  pkL : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftC {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG w₁ )
  pkL = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftC {l} {s} {loc} kl) w₁
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftC {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG w₁
  fL = proj₂ pkL
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  -- (the child statuses and the fold facts are parameters here: a
  --   where-function cannot with-abstract a variable of the parent
  --   clause, and a local parameter shadowing a captured variable
  --   breaks the type identity of the captured facts. The split is on
  --   q ITSELF: a split through a separate inversion function would
  --   not refine q, so no equation about keyN q could reach the goal.
  --   (Agda leaves the with-scrutinee unreduced in the branch: the
  --   below-mp pool argument must be written with the REFINED status,
  --   `liftC (inj₁ pL)`, and the fold facts are parameters whose
  --   types mention those parameter names.) Each branch builds
  --   the child / cross member from the refined q, chains the fold
  --   result to ITS key at the child level, then transports the pair
  --   of lengths up through the embedding equations.)
  min-q : ( klc : KGap l ) → ( ksc : KGap s )
    → ( w₁c : NRP-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCˢ {l} {s} {loc} ksc) (numG w₁c)
             × numG w₁c Nat.≤ numG (md-cand {l} {s} {loc} md) )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftC {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG w₁c )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q klc ksc w₁c fSc wc fLc eq-c
   ( u , ( v , ( d , le ) ) )
   with u | v | klc | ksc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (below-mp {a? = liftC {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc) (liftCand {l} {s} {loc} pL) refl)
              (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                  , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                               (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl | _
      = ⊥-elim (¬nl ( u₁ , ( v₁ , ( der-+LL d
          , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                       (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))
  ... | LeftU u₁ | RightU v₂ | _ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (≤-trans (proj₂ fLc) (proj₂ fSc))
                (md-lower md ( u₁ , ( v₂
                  , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                               (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | _ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (≤-trans (below-mp {a? = liftCˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG w₁c}
                           (proj₁ fSc) (liftCandˢ {l} {s} {loc} pS) refl)
                 (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                     , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                  (flat-RightU-len {l} {s} {loc} {u₂}) le )
                   ) )))))
  ... | RightU u₂ | RightU v₂ | _ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂ , ( der-+RR d
          , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                       (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))

-- Purpose: MGP at (l + s) when the scan NO verdict lands at the bound
--   of the LEFT factor's minimum: the x≤ hypothesis puts every cross
--   gap at or above that minimum, so the fold of the two SUMMAND
--   families bounds every family.
-- Used by: KnownM-go.
mgp-noL : ∀ { l s : RE } { loc : ℕ }
  → ( pL : MGP l ) → ( ks : KGap s )
  → ( x≤ : ( p : Pair₂ l s ) → keyN {l} (proj₁ pL) Nat.≤ gapped p )
  → MGP ( l + s ` loc )
mgp-noL {l} {s} {loc} pL ks x≤ =
  proj₁ w , (λ q → min-q ks w fS eq-w q)
  where
  cL : NRP-Cand ( l + s ` loc )
  cL = liftCand {l} {s} {loc} pL
  pkS : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftCˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cL )
  pkS = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftCˢ {l} {s} {loc} ks) cL
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkS
  fS : belowG (liftCˢ {l} {s} {loc} ks) (numG w)
         × numG w Nat.≤ numG cL
  fS = proj₂ pkS
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  min-q : ( ksc : KGap s )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCˢ {l} {s} {loc} ksc) (numG wc)
             × numG wc Nat.≤ numG (liftCand {l} {s} {loc} pL) )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q ksc wc fSc eq-c ( u , ( v , ( d , le ) ) )
   with u | v | ksc
  ... | LeftU u₁ | LeftU v₁ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (proj₂ fSc)
               (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                   , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                                (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fSc)
               (x≤ ( u₁ , ( v₂
                 , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                              (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (below-mp {a? = liftCˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG wc}
                           (proj₁ fSc) (liftCandˢ {l} {s} {loc} pS) refl)
               (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                   , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                (flat-RightU-len {l} {s} {loc} {u₂}) le )
                 ) ))))
  ... | RightU u₂ | RightU v₂ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂ , ( der-+RR d
          , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                       (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))

-- the mirror, anchored at the RIGHT factor's minimum.
-- Used by: KnownM-go.
mgp-noR : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( pS : MGP s )
  → ( x≤ : ( p : Pair₂ l s ) → keyN {s} (proj₁ pS) Nat.≤ gapped p )
  → MGP ( l + s ` loc )
mgp-noR {l} {s} {loc} kl pS x≤ =
  proj₁ w , (λ q → min-q kl w fL eq-w q)
  where
  cS : NRP-Cand ( l + s ` loc )
  cS = liftCandˢ {l} {s} {loc} pS
  pkL : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftC {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG cS )
  pkL = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftC {l} {s} {loc} kl) cS
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftC {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG cS
  fL = proj₂ pkL
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  min-q : ( klc : KGap l )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftC {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG (liftCandˢ {l} {s} {loc} pS) )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q klc wc fLc eq-c ( u , ( v , ( d , le ) ) )
   with u | v | klc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (below-mp {a? = liftC {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc) (liftCand {l} {s} {loc} pL) refl)
               (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                   , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                                (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl
      = ⊥-elim (¬nl ( u₁ , ( v₁ , ( der-+LL d
          , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                       (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))
  ... | LeftU u₁ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (x≤ ( u₁ , ( v₂
                 , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                              (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                   , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))))
```

## 5. The DGP composition at `+` (the RL family is unconditional)

```agda
-- injectivities of the sum embeddings (constructor-headed).
LeftU-inj : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → LeftU {l} {s} {loc} u ≡ LeftU v → u ≡ v
LeftU-inj refl = refl

RightU-inj : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → RightU {l} {s} {loc} u ≡ RightU v → u ≡ v
RightU-inj refl = refl

-- helpers: DNP lifts through the sum embeddings (choice-ll/rr carry
--   the derivation; distinctness transports by injectivity).
dnp-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( p : DNP l )
  → DNP ( l + s ` loc )
dnp-+ˡ {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = LeftU u , ( LeftU v
    , ( ( λ eq → ¬e (LeftU-inj eq) ) , ( λ d → ¬d (der-+LL d) ) ) )

dnp-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( p : DNP s )
  → DNP ( l + s ` loc )
dnp-+ʳ {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = RightU u , ( RightU v
    , ( ( λ eq → ¬e (RightU-inj eq) ) , ( λ d → ¬d (der-+RR d) ) ) )

-- Purpose: the REVERSED cross pair (RightU u , LeftU v): choice-lr
--   never derives RightU >ᵍ LeftU (no-ᵍ-+RL) and the heads differ by
--   constructor — an UNCONDITIONAL DNP family at every sum node.
-- Used by: rl-cand, dgp-+.
dnp-RL : ∀ { l s : RE } { loc : ℕ } → ( u : U s ) → ( v : U l )
  → DNP ( l + s ` loc )
dnp-RL {l} {s} {loc} u v
  = RightU u , ( LeftU v , ( ( λ () ) , ( λ d → ⊥-elim (no-ᵍ-+RL d) ) ) )

dgap-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( q : DNP l )
  → keyD {l + s ` loc} (dnp-+ˡ {l} {s} {loc} q) ≡ keyD {l} q
dgap-+ˡ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
              (flat-LeftU-len {l} {s} {loc} {u})

dgap-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( q : DNP s )
  → keyD {l + s ` loc} (dnp-+ʳ {l} {s} {loc} q) ≡ keyD {s} q
dgap-+ʳ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {v})
              (flat-RightU-len {l} {s} {loc} {u})

liftCd : ∀ { l s : RE } { loc : ℕ } → ( kl : KLong l )
  → Maybe ( Long-Cand ( l + s ` loc ) )
liftCd {l} {s} {loc} (inj₁ p) = just ( dnp-+ˡ {l} {s} {loc} (proj₁ p)
                                   , ( keyD {l} (proj₁ p)
                                     , dgap-+ˡ {l} {s} {loc} (proj₁ p) ) )
liftCd (inj₂ ¬n) = nothing

liftCdˢ : ∀ { l s : RE } { loc : ℕ } → ( ks : KLong s )
  → Maybe ( Long-Cand ( l + s ` loc ) )
liftCdˢ {l} {s} {loc} (inj₁ p) = just ( dnp-+ʳ {l} {s} {loc} (proj₁ p)
                                     , ( keyD {s} (proj₁ p)
                                       , dgap-+ʳ {l} {s} {loc} (proj₁ p) ) )
liftCdˢ (inj₂ ¬n) = nothing
```

The RL minimum, from the StarBound witnesses:

```agda
-- arithmetic helpers for the RL minimum.
≤0⇒≡0 : ( n : ℕ ) → n Nat.≤ zero → n ≡ zero
≤0⇒≡0 zero _ = refl
≤0⇒≡0 ( suc n ) ()


-- Purpose: the minimum of the reversed cross family: the long-gap of
--   (RightU u , LeftU v) is minimized by the max-witness of s against
--   the min-witness of l (unbounded s ⇒ value 0: bigTree outranks
--   every fixed minimum).
-- Used by: dgp-+.
rl-cand : ∀ { l s : RE } { loc : ℕ }
  → Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
      ( ( u : U s ) → ( v : U l )
      → numG c Nat.≤ keyD {l + s ` loc} (dnp-RL {l} {s} {loc} u v) )
rl-cand {l} {s} {loc} with bounds s | minTree l
... | inj₁ h | ( i , ( v , ( mi , ev ) ) )
    = ( ( dnp-RL {l} {s} {loc} w v , ( zero , eq0 ) )
      , ( λ u v → z≤n ) )
  where
  w : U s
  w = proj₁ (bigTree s h i)
  sw : suc i Nat.≤ length (proj₁ (flat {s} w))
  sw = proj₂ (bigTree s h i)
  --   the min-witness of l is smaller than the big witness of s
  --   (|v| = i and suc i ≤ |w|), so the reversed long-gap IS zero.
  le≤ : length (proj₁ (flat {l} v)) Nat.≤ length (proj₁ (flat {s} w))
  le≤ = ≤-trans (subst ( λ z → z Nat.≤ suc i ) (sym ev)
                         (m≤n⇒m≤1+n ≤-refl))
                sw
  bound : ( length (proj₁ (flat {l} v)) Nat.∸
            length (proj₁ (flat {s} w)) ) Nat.≤ zero
  bound = subst ( λ z → z Nat.≤ zero ) (sym (m≤n⇒m∸n≡0 le≤)) z≤n
  eq0 : keyD {l + s ` loc} (dnp-RL {l} {s} {loc} w v) ≡ zero
  eq0 = trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
                         (flat-RightU-len {l} {s} {loc} {w}))
              (≤0⇒≡0 _ bound)
... | inj₂ ( j , ( w , ( mj , ew ) ) ) | ( i , ( v , ( mi , ev ) ) )
    = ( ( dnp-RL {l} {s} {loc} w v , ( i Nat.∸ j , eqB ) )
      , ( λ u v → ≤-trans (∸-monoˡ-≤ j (len-MinLen mi v))
                           (∸-monoʳ-≤ (length (proj₁ (flat {l} v)))
                              (len-MaxLen mj u)) ) )
  where
  eqB : keyD {l + s ` loc} (dnp-RL {l} {s} {loc} w v)
      ≡ i Nat.∸ j
  eqB = trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
                         (flat-RightU-len {l} {s} {loc} {w}))
              (cong₂ _∸_ ev ew)

-- Purpose: DGP at (l + s), ONCE BOTH child statuses are known: the
--   fold of the two lift-families over the (always realized) RL
--   candidate. The DGP of a sum EXISTS unconditionally.
-- Used by: KnownD-go.
dgp-+ : ∀ { l s : RE } { loc : ℕ } → ( kl : KLong l ) → ( ks : KLong s )
  → DGP ( l + s ` loc )
dgp-+ {l} {s} {loc} kl ks =
  proj₁ w , (λ q → min-q kl ks w₁ fS w fL eq-w q)
  where
  cRL : Long-Cand ( l + s ` loc )
  cRL = proj₁ (rl-cand {l} {s} {loc})
  rl≤ : ( u : U s ) → ( v : U l )
    → numG cRL Nat.≤ keyD {l + s ` loc} (dnp-RL {l} {s} {loc} u v)
  rl≤ = proj₂ (rl-cand {l} {s} {loc})
  pkS : Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
          ( belowG (liftCdˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cRL )
  pkS = pick₁m {A = DNP (l + s ` loc)}
          {key = keyD {l + s ` loc}} (liftCdˢ {l} {s} {loc} ks) cRL
  w₁ : Long-Cand ( l + s ` loc )
  w₁ = proj₁ pkS
  fS : belowG (liftCdˢ {l} {s} {loc} ks) (numG w₁)
         × numG w₁ Nat.≤ numG cRL
  fS = proj₂ pkS
  pkL : Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
          ( belowG (liftCd {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG w₁ )
  pkL = pick₁m {A = DNP (l + s ` loc)}
          {key = keyD {l + s ` loc}} (liftCd {l} {s} {loc} kl) w₁
  w : Long-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftCd {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG w₁
  fL = proj₂ pkL
  eq-w : keyD {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  -- (split on q itself, as in mgp-3f: the LR shape is never a DNP
  --   pair (choice-lr always derives), the RL shape IS one (no-ᵍ-+RL
  --   makes the non-derivation trivial) and is bounded by the
  --   unconditional candidate rl-cand.)
  min-q : ( klc : KLong l ) → ( ksc : KLong s )
    → ( w₁c : Long-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCdˢ {l} {s} {loc} ksc) (numG w₁c)
             × numG w₁c Nat.≤ numG (proj₁ (rl-cand {l} {s} {loc})) )
    → ( wc : Long-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftCd {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG w₁c )
    → ( eq-c : keyD {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : DNP ( l + s ` loc ) )
    → keyD {l + s ` loc} (proj₁ wc) Nat.≤ keyD {l + s ` loc} q
  min-q klc ksc w₁c fSc wc fLc eq-c
   ( u , ( v , ( ¬e , ¬d ) ) )
   with u | v | klc | ksc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (≤-trans (below-mp {a? = liftCd {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc)
                         ( dnp-+ˡ {l} {s} {loc} (proj₁ pL) ,
                           ( keyD {l} (proj₁ pL) , dgap-+ˡ {l} {s} {loc} (proj₁ pL) ) )
                         refl)
               (proj₂ pL ( u₁ , ( v₁
                 , ( ( λ e → ¬e (cong (LeftU {l} {s} {loc}) e) ) ,
                     ( λ d₁ → ¬d (GreedyOrder.sub
                         (GreedyOrder.choice-ll {l} {s} {loc} {u₁} {v₁} d₁))) )
                   ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl | _
      = ⊥-elim (¬nl ( u₁ , ( v₁
          , ( ( λ e → ¬e (cong (LeftU {l} {s} {loc}) e) ) ,
              ( λ d₁ → ¬d (GreedyOrder.sub
                  (GreedyOrder.choice-ll {l} {s} {loc} {u₁} {v₁} d₁))) ) ) ))
  ... | LeftU u₁ | RightU v₂ | _ | _
      = ⊥-elim (¬d (GreedyOrder.sub
          (GreedyOrder.choice-lr {l} {s} {loc} {u₁} {v₂})))
  ... | RightU u₂ | LeftU v₁ | _ | _
      = ineqA eq-c
          (≤-trans (≤-trans (proj₂ fLc) (proj₂ fSc)) (rl≤ u₂ v₁))
  ... | RightU u₂ | RightU v₂ | _ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (≤-trans (proj₂ fLc)
               (≤-trans (below-mp {a? = liftCdˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG w₁c}
                           (proj₁ fSc)
                           ( dnp-+ʳ {l} {s} {loc} (proj₁ pS) ,
                             ( keyD {s} (proj₁ pS) , dgap-+ʳ {l} {s} {loc} (proj₁ pS) ) )
                           refl)
                 (proj₂ pS ( u₂ , ( v₂
                   , ( ( λ e → ¬e (cong (RightU {l} {s} {loc}) e) ) ,
                       ( λ d₁ → ¬d (GreedyOrder.sub
                           (GreedyOrder.choice-rr {l} {s} {loc} {u₂} {v₂} d₁)))
                     ) ) )))))
  ... | RightU u₂ | RightU v₂ | _ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂
          , ( ( λ e → ¬e (cong (RightU {l} {s} {loc}) e) ) ,
              ( λ d₁ → ¬d (GreedyOrder.sub
                  (GreedyOrder.choice-rr {l} {s} {loc} {u₂} {v₂} d₁))) ) ) ))
```

## 6. The computed statuses

```agda
-- the left-bounded scan: the window is closed by the bound of l, so a
--   no-verdict there already contradicts the existence of a pair.
-- Used by: +-go.
+-lb : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₁ : MaxLen l jl )
  → Maybe ( KGap ( l + s ` loc ) )
+-lb {l} {s} {loc} {jl} kl ks m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s}
  {jl = jl} m₁
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P with kl
...   | inj₁ pL
      = just ( inj₁ ( mgp-noL {l} {s} {loc} pL ks
                 (x≤-below {r₁ = l} {r₂ = s} P (keyN {l} (proj₁ pL))
                    (keyN≤MaxLen {r = l} {jl = jl} m₁ (proj₁ pL))) ) )
...   | inj₂ ¬nl with ks
...     | inj₁ pS
        = just ( inj₁ ( mgp-noR {l} {s} {loc} kl pS
                   (λ p → ⊥-elim
                     (x≤-empty {r₁ = l} {r₂ = s} m₁ P p)) ) )
...     | inj₂ ¬ns = nothing      -- exact: all three families empty

+-rbL : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → ( pL : MGP l ) → Maybe ( KGap ( l + s ` loc ) )
+-rbL {l} {s} {loc} {js} kl ks m₂ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P
    = just ( inj₁ ( mgp-noL {l} {s} {loc} pL ks
               (x≤-below {r₁ = l} {r₂ = s} P (keyN {l} (proj₁ pL)) ≤-refl)))

+-rbR : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → ( pS : MGP s ) → Maybe ( KGap ( l + s ` loc ) )
+-rbR {l} {s} {loc} {js} kl ks m₂ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P
    = just ( inj₁ ( mgp-noR {l} {s} {loc} kl pS
               (x≤-below {r₁ = l} {r₂ = s} P (keyN {s} (proj₁ pS)) ≤-refl)))

-- the right-bounded scan: the anchor is a KNOWN child minimum (the
--   search window of WindowDecide starts there).
-- Used by: +-go.
+-rb : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → Maybe ( KGap ( l + s ` loc ) )
+-rb {l} {s} {loc} {js} kl ks m₂ with kl
... | inj₁ pL = +-rbL {l} {s} {loc} kl ks m₂ pL
... | inj₂ ¬nl with ks
...   | inj₁ pS = +-rbR {l} {s} {loc} kl ks m₂ pS
...   | inj₂ ¬ns = nothing   -- exact: the RL pair exists, so this shape
                             -- is unreachable for KNOWN statuses at +;
                             -- kept as a don't-know.

-- the two-UNBOUNDED-sides scan: there is no `MaxLen` to anchor a
--   WindowDecide scan, so the window decision comes from the LENGTH
--   DESCRIPTIONS (Semilinear §8: `Sem-side` and `WindowSide-go`) and
--   the scan bound from the pair `pair₂-ub` constructs — its gap
--   bounds the minimum, so the scan of `minDiff-ub-go` covers it. The
--   no-side is unreachable (the constructed pair IS a pair at that
--   bound). A `nothing` is the honest gap: a side that is not
--   computable ONLY — the WINDOW question is never declined on sides
--   in hand (`minDiff-ub-go-just`: `WindowS-go` answers on EVERY pair of
--   sides, `WindowS-go-just`, and the scan is complete by
--   `below-go-just`, Semilinear §8/§9). After the
--   Semilinear §8 closures (bounded bodies by the Apéry head bound,
--   pumped bodies by the two-moduli bound, union spines of any depth —
--   mixed included — by the spine view at the largest leaf cap, and
--   the `●` nodes of `lenSL` by the `⊕` arm, which now composes ANY
--   two sides into a concatenation side) two causes remain on the
--   SIDE side: a body with NO positive value (never an ε-free star
--   body — `posVal-lenSL-known`) and a `mon` over a CONCATENATION
--   body (`mon-side`, pinned by §7 `sd-cat-mon`). The third cause —
--   a window at a PAIR of concatenation sides — is CLOSED: every
--   side carries a descent datum (`desc-cls`) and `win-cc` decides
--   the window round at the PRODUCT of the two periods (Semilinear
--   §8); and the whole window leaf is now a THEOREM, not an audit:
--   `WindowS-go` answers on every pair of sides (`WindowS-go-just`) and
--   `minDiff-ub-go` never declines at published sides
--   (`WindowSide-go-just`, `below-go-just`, `minDiff-ub-go-just`,
--   Semilinear §9). No constructed shape reaches a `nothing` at this node: §7
--   (24) publishes (window answered componentwise) and so does the
--   pair of those shapes, §7 (25) — both sides published as
--   concatenation sides, both minima `1`, no zero arm, and the
--   (cat,cat) window answers; the node reads `0`.
-- Used by: +-go.
+-ub : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → Maybe ( KGap ( l + s ` loc ) )
+-ub {l} {s} {loc} kl ks hl hs with Sem-side (lenSL l) | Sem-side (lenSL s)
...   | nothing | _ = nothing
...   | just sl | nothing = nothing
...   | just sl | just ss
    with minDiff-ub-go {r₁ = l} {r₂ = s} hl hs (WindowSide-go l s sl ss)
...     | nothing           = nothing
...     | just (inj₁ md)    = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
...     | just (inj₂ P)     = ⊥-elim (P (pair₂-ub l s hl hs) ≤-refl)

-- the + dispatch: left-bounded anchors the scan at the max; else the
--   right-bounded scan anchors at a KNOWN child minimum; two
--   unbounded sides go through the description engine (`+-ub`).
-- Used by: KnownM-go.
+-go : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → Maybe ( KGap ( l + s ` loc ) )
+-go {l} {s} {loc} kl ks with bounds l
... | inj₂ ( jl , ( _ , ( m₁ , _ ) ) ) = +-lb {l} {s} {loc} kl ks m₁
... | inj₁ hl with bounds s
...   | inj₂ ( js , ( _ , ( m₂ , _ ) ) ) = +-rb {l} {s} {loc} kl ks m₂
...   | inj₁ hs = +-ub {l} {s} {loc} kl ks hl hs

-- ===== ZERO MINIMA: exact answers with NO window question. =====

-- Purpose: an ordered pair whose gap is ZERO is automatically a
--   MINIMUM (no gap is negative), so one witness settles the whole
--   family. This section makes ZERO computable data: the ε-cross pair
--   of a `+` node, and the propagation of a child's zero minimum
--   through `+` and `●` (every lift preserves the gap exactly).
-- Used by: mgp-+-0, mgp-+ˡ0, mgp-+ʳ0, mgp-●-0.
mgp-from0 : ∀ { r : RE } → ( q : NRP r )
  → keyN {r} q ≡ zero → MGP r
mgp-from0 {r} q eq
  = q , ( λ q' → subst ( λ z → z Nat.≤ gapP r
                             ( proj₁ q' , proj₁ (proj₂ q') ) )
                  (sym eq′) z≤n )
  where
  eq′ : gapP r ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero
  eq′ = eq

-- helper: padding CANCELS in the gap: (m + n) ∸ (k + n) = m ∸ k
--   (the stdlib left-cancellation read through +-comm).
-- Used by: gap-●-padˡ.
+-distrib-∸ʳ : ∀ m k n → m + n ∸ ( k + n ) ≡ m ∸ k
+-distrib-∸ʳ m k n
  = trans (cong₂ _∸_ (+-comm m n) (+-comm k n))
          ([m+n]∸[m+o]≡n∸o n m k)

-- helper: the length side of the padding (appending the SAME forest to
--   both sides preserves the inequality).
-- Used by: nrp-●-padˡ.
pad-≤ : ∀ { l s : RE } { loc : ℕ } { w : U s } → ( q : NRP l )
  → length (proj₁ (flat {l ● s ` loc} (PairU (proj₁ (proj₂ q)) w)))
      Nat.≤ length (proj₁ (flat {l ● s ` loc} (PairU (proj₁ q) w)))
pad-≤ {l} {s} {loc} {w} ( u , ( v , ( _ , le ) ) )
  = subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
               (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
               (+-monoˡ-≤ (length (proj₁ (flat {s} w))) le)

-- helper: seq₁-lift of a related pair through `●` at ANY right tree:
--   seq₁ needs NO equality premise (unlike seq₂), so padding both
--   components with one tree is legal.
-- Used by: gap-●-padˡ, mgp-●-0.
nrp-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( q : NRP l ) → NRP ( l ● s ` loc )
nrp-●-padˡ {l} {s} {loc} {w} ( u , ( v , ( d , le ) ) )
  = PairU u w , ( PairU v w
      , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w} d)
      , pad-≤ {l} {s} {loc} {w} ( u , ( v , ( d , le ) ) ) ) )

-- helper: the padding preserves the gap EXACTLY.
-- Used by: mgp-●-0.
gap-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( q : NRP l )
  → gapP ( l ● s ` loc )
      ( proj₁ (nrp-●-padˡ {l} {s} {loc} {w} q)
      , proj₁ (proj₂ (nrp-●-padˡ {l} {s} {loc} {w} q)) )
    ≡ gapP l ( proj₁ q , proj₁ (proj₂ q) )
gap-●-padˡ {l} {s} {loc} {w} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {w})
                      (flat-PairU-len {l} {s} {loc} {v} {w}))
          (+-distrib-∸ʳ (length (proj₁ (flat {l} u)))
             (length (proj₁ (flat {l} v))) (length (proj₁ (flat {s} w))))

-- NAMING of the certificate searchers of this module (`zeroMin-go`,
--   `zeroDMin-go`, `CT-go`, `bnd-go`, `mix-union-go`,
--   `●-min-pair-∪-go`): `-go`, never `?` — their result is `Maybe` of a
--   RECORD, so `nothing` means "no certificate in hand", which the
--   engines read as "try the next rule". Three different reasons, and
--   each header carries its own:
--     DECIDED-BEHIND-A-WRAPPER  `zeroMin-go`/`zeroDMin-go` test a
--       COMPUTED number (`keyN ≤? zero`, `dgapP ≟ zero`) on a PUBLISHED
--       status, and (166) split them: the DECISION is total and lives in
--       `zeroMin?`/`zeroDMin?` (no-side discharged by the record's own
--       minimality field, then by `¬ NRP`/`¬ DNP` at the `inj₂` verdict),
--       the `-go` names are one-line wrappers that keep the `Maybe` shape
--       the dispatches read. `zeroDMin-go` is the ONE case where a wrapper
--       cannot be retired: its input is `Maybe (KLong r)`, the
--       observation shape of the D-side chain, so one of its clauses
--       inherits uncertainty instead of refuting. Same split as `sfM`/
--       `sfM-go` and `sfD`/`sfD-go`: total decision above, observable
--       shape below.
--     DOMAIN  `CT-go` answers `nothing` EXACTLY at the star-free regexes
--       (structural induction over its own search).
--     CONSERVATIVE  `bnd-go` declines on a side the description engine
--       never published, has no bound to report for a PUMP, and does not
--       look inside `⊎`/`⊕` sides; `mix-union-go` and
--       `●-min-pair-∪-go` answer at the flat and one-nested mixed shapes
--       only. None of these refutes the record.
-- helper: does a KNOWN status carry a minimum of gap ZERO? The key of
--   a pair is a COMPUTED number, so this is a test, not a hypothesis
--   (a number ≤ 0 is 0). DECIDED, not `Maybe` (166): the record's OWN
--   minimality field discharges the no-side — at `inj₁ ( p , minp )`, a
--   hypothetical zero pair `q` would give `keyN p ≤ keyN q ≡ 0`, refuting
--   the `no` of `keyN p ≤? zero`; at `inj₂` there is no pair at all. The
--   record is `ZeroGap` (SumDriver §6.7), spelled out here because that
--   name lives one level UP.
-- Used by: zeroMin-go (the observable wrapper the engines call).
zeroMin? : ∀ { r : RE } → ( k : KGap r )
  → Dec ( Σ[ q ∈ NRP r ] ( keyN {r} q ≡ zero ) )
zeroMin? {r} (inj₁ ( p , minp )) with keyN {r} p ≤? zero
... | yes p0 = yes ( p , ≤-antisym p0 z≤n )
... | no ¬p0 = no ( λ { ( q , eq ) → ¬p0 (subst (keyN {r} p Nat.≤_) eq (minp q)) } )
zeroMin? {r} (inj₂ ¬nrp) = no ( λ { ( q , _ ) → ¬nrp q } )

-- the same test on the OBSERVABLE status, which is what the dispatch
--   reads: `just` is the certificate, and `nothing` is EXACTLY the `no`
--   side of `zeroMin?` — never a stall, never a decline. The name keeps
--   `-go` because the shape the chain reads is `Maybe`.
-- Used by: +-goM, ●-goM.
zeroMin-go : ∀ { r : RE } → KGap r
  → Maybe ( Σ[ q ∈ NRP r ] ( keyN {r} q ≡ zero ) )
zeroMin-go {r} k with zeroMin? {r} k
... | yes q = just q
... | no ¬q = nothing

-- Purpose: a `+` node whose sides BOTH have an ε-tree: the cross pair
--   of the two length-0 trees is related (choice-lr is unguarded) and
--   its gap is `0 ∸ 0 = 0`. Every star has such a tree (the empty
--   forest, `minTree`) and `at-dec r zero` decides the test.
-- Used by: +-goM.
mgp-+-0 : ∀ { l s : RE } { loc : ℕ }
  → ( u₀ : LenSearch.At l zero ) → ( v₀ : LenSearch.At s zero )
  → MGP ( l + s ` loc )
mgp-+-0 {l} {s} {loc} ( u₀ , eu ) ( v₀ , ev )
  = mgp-from0 ( nrp-+× {l} {s} {loc} ( u₀ , ( v₀ , len≤ ) ) )
      (trans (gap-+× {l} {s} {loc} ( u₀ , ( v₀ , len≤ ) ))
              (cong₂ _∸_ eu ev))
  where
  len≤ : lenU {s} v₀ Nat.≤ lenU {l} u₀
  len≤ = subst₂ _≤_ (sym ev) (sym eu) ≤-refl

-- Purpose: a child whose KNOWN minimum is 0 propagates through `+`
--   along the injection lifts (gaps preserved by gap-+ˡ/gap-+ʳ) and
--   through `●` by the seq₁-padding at any tree of the right factor.
--   The `●` rule is the new one for item 1(b): a left with a related
--   pair is never derivation-free, so `●-go` cannot see it — e.g.
--   (b + b) has the zero-gap cross pair (b, b).
-- Used by: +-goM, ●-goM.
mgp-+ˡ0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP l ) → keyN {l} q ≡ zero → MGP ( l + s ` loc )
mgp-+ˡ0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-+ˡ {l} {s} {loc} q )
      (trans (gap-+ˡ {l} {s} {loc} q) eq)

mgp-+ʳ0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP s ) → keyN {s} q ≡ zero → MGP ( l + s ` loc )
mgp-+ʳ0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-+ʳ {l} {s} {loc} q )
      (trans (gap-+ʳ {l} {s} {loc} q) eq)

mgp-●-0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP l ) → keyN {l} q ≡ zero → MGP ( l ● s ` loc )
mgp-●-0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-●-padˡ {l} {s} {loc} {anyTree s} q )
      (trans (gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq)

-- Purpose: ● over ANY left factor whose RIGHT factor has an ordered
--   pair of gap ZERO: the seq₂-lift of that pair (MinGap `nrp-●ʳ-pad`,
--   its gap preserved by `gap-●-pad`) is a node pair of gap 0, and NO
--   node pair has a smaller gap — the length field of an NRP bounds
--   its own gap below by 0 (`z≤n`). The mirror of MinGap `mgp-●-0`.
-- Used by: ●-goM.
mgp-●-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP s ) → keyN {s} q ≡ zero → MGP ( l ● s ` loc )
mgp-●-0ʳ {l} {s} {loc} q eq
  = nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
    , (λ q′ → subst (λ z → z Nat.≤ gapP ( l ● s ` loc )
                        ( proj₁ q′ , proj₁ (proj₂ q′) ) )
             (trans (sym eq) (sym (gap-●-pad {l} {s} {loc} {anyTree l} q)))
             z≤n)

-- helper: does a KNOWN status carry a minimum at LONG-GAP ZERO? The
--   long side of `zeroMin?`: the long-gap of a pair is a COMPUTED number
--   (`dgapP`), so this too is a test, not a hypothesis. DECIDED for the
--   same reason — the record's minimality field bounds its own long-gap by
--   the zero pair, and `inj₂` of `KLong` is `¬ DNP`, no pair at all.
-- Used by: zeroDMin-go (the observable wrapper).
zeroDMin? : ∀ { r : RE } → ( k : KLong r )
  → Dec ( Σ[ q ∈ DNP r ]
          ( dgapP r ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero ) )
zeroDMin? {r} (inj₁ ( p , minp ))
    with dgapP r ( proj₁ p , proj₁ (proj₂ p) ) Nat.≟ zero
... | yes eq = yes ( p , eq )
... | no ¬nz = no ( λ { ( q , eq ) → ¬nz (≤-antisym
                  (subst (λ z → dgapP r ( proj₁ p , proj₁ (proj₂ p) ) Nat.≤ z)
                         eq (minp q)) z≤n) } )
zeroDMin? {r} (inj₂ ¬dnp) = no ( λ { ( q , _ ) → ¬dnp q } )

-- the observable wrapper, and here the taxonomy matters: TWO reasons give
--   `nothing`, and only ONE is a verdict. On a status that IS supplied,
--   `nothing` is the `no` side of `zeroDMin?` — exact. On a MISSING status
--   it is INHERITED uncertainty: the D-side dispatch threads
--   `Maybe (KLong …)` as its observation shape (§7 reads that `nothing` as
--   "the chain stopped here"), so this wrapper cannot be better than its
--   input. In the engine the second case never occurs — `KnownD-known`
--   proves `KnownD-go r ≡ nothing → ⊥` — but this function does not know
--   that, so it stays `-go` and its input stays `Maybe`.
-- Used by: ●-goD-0ʳ.
zeroDMin-go : ∀ { r : RE } → Maybe ( KLong r )
  → Maybe ( Σ[ q ∈ DNP r ]
            ( dgapP r ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero ) )
zeroDMin-go {r} (just k) with zeroDMin? {r} k
... | yes q = just q
... | no ¬q = nothing
zeroDMin-go nothing = nothing

-- Purpose: the DGP twin of `mgp-●-0ʳ` — a zero minimum of the RIGHT
--   factor settles the node's DGP at 0 and asks NOTHING of the left:
--   the pair survives being padded at ANY left tree
--   (`dnp-●ʳ-pad-self`: the seq₁ case would relate that tree to
--   ITSELF, `no-ᵍ-self`), the equal padding CANCELS in the long-gap
--   (`dgap-●-pad-self`) whatever the pair's own lengths are, and 0 is
--   the least long-gap there is. So this reaches the `●` shapes the
--   other D rules cannot: `dgp-●ʳ` asks `¬ RP l` AND `Uniq l` (no star
--   is unique), `●-goD-flat` asks a SINGLE-VALUED right, and the exact
--   enumeration needs a tree list, which a star-containing node has
--   not.
--   There is deliberately NO left-side twin `dgp-●-0`: a DNP pair of
--   the LEFT lifts through `●` at ANY pair of right trees (MinGap
--   `dnp-●ˡ-pad²`), so for such a pair the question is never whether
--   its long-gap is 0 but whether the right factor's TREE-LENGTH RANGE
--   absorbs it — the FIT rule below, of which the zero difference is
--   the trivial case. Only the right side needs this rule, because the
--   node's long-gap subtracts in the other direction there: padding a
--   right pair at left trees needs the PADDING pair to be DNP too.
-- Used by: ●-goD-0ʳ.
dgp-●-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( q : DNP s ) → dgapP s ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero
  → DGP ( l ● s ` loc )
dgp-●-0ʳ {l} {s} {loc} q eq
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} q
    , (λ q′ → subst (λ z → z Nat.≤ dgapP ( l ● s ` loc )
                        ( proj₁ q′ , proj₁ (proj₂ q′) ) )
             (trans (sym eq)
                (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l} q)))
             z≤n)

-- ===== EXACT DISTANCE across the two factors (§6.1) =====
--
-- The `seq₁` premise is ONLY the left derivation — it places no
-- condition on the padding at all — and the record's length field of a
-- `●` pair is an inequality between the TOTALS. So a related pair of
-- the left and ANY pair of right trees whose totals are NUMERICALLY
-- EQUAL is an ordered pair of the node with gap `m ∸ m ≡ 0`, hence a
-- MINIMUM. This is the balance equation of §6.1 read as a SEARCH:
-- `●-pad-sem` asks the pair-distance decision over the right
-- factor's LENGTH DESCRIPTION (Semilinear §8 `Dist-go`) and realizes
-- the witnesses as trees; `●-pad-up`/`●-pad-dn` are the fallback
-- anchors (fix one right tree at `minTree s`, ask the complete tree
-- test `at-dec` for the other at the compensating length).

-- Purpose: the balance test: a related pair of the left and two right
--   trees with EQUAL TOTALS build, through seq₁, an ordered node pair
--   (the length field is the balance equation read through ≤-refl)
--   whose key is `m ∸ m ≡ 0` — a minimum by mgp-from0. The equality
--   is TESTED on computed numbers (`_≟_`); the tree lengths run
--   through the bridge `flat-PairU-len`.
-- Used by: ●-pad-sem, ●-pad-up, ●-pad-dn.
●-bal : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( w w′ : U s ) → Maybe ( MGP ( l ● s ` loc ) )
●-bal {l} {s} {loc} ( u , ( v , d ) ) w w′
    with (lenU {l} u + lenU {s} w) ≟ (lenU {l} v + lenU {s} w′)
... | yes eq
    = just ( mgp-from0
        ( PairU u w , ( PairU v w′
            , ( GreedyOrder.sub
                  (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w′} d)
            , subst₂ _≤_
                (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
                (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                (subst (λ z → (lenU {l} v + lenU {s} w′) ≤ z) (sym eq) ≤-refl) ) ) )
        (trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {w})
                          (flat-PairU-len {l} {s} {loc} {v} {w′}))
               (trans (cong (λ z → z ∸ (lenU {l} v + lenU {s} w′)) eq)
                      (m≤n⇒m∸n≡0 (≤-refl {lenU {l} v + lenU {s} w′}))) ))
... | no ¬eq = nothing

-- helpers: the two directions of the balance search at a related pair
--   whose left difference is the NON-NEGATIVE number g (the ordered
--   direction) or d (the DEFICIT direction, len v > len u — excluded
--   from every published minimum yet legal through seq₁): fix the
--   FIRST right tree at `anyTree s` and search the second UP by the
--   difference (●-pad-up), or fix the SECOND and search the first UP
--   (●-pad-dn — covering both signs from one template). A `no` from
--   at-dec means NO tree of that length exists, so that candidate is
--   genuinely out of reach.
-- Used by: ●-dist.
●-pad-up : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-up {l} {s} {loc} p g with at-dec s (lenU {s} (anyTree s) + g)
... | yes ( w′ , _ ) = ●-bal {l} {s} {loc} p (anyTree s) w′
... | no ¬at = nothing

●-pad-dn : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-dn {l} {s} {loc} p g with at-dec s (lenU {s} (anyTree s) + g)
... | yes ( w , _ ) = ●-bal {l} {s} {loc} p w (anyTree s)
... | no ¬at = nothing

-- helper: the published minimum of a KNOWN status as a BARE related
--   pair (minimality and length field dropped); nothing for an unknown
--   or EMPTY status. Used by: ●-dist.
min-rp : ∀ { r } → ( kl : Maybe ( KGap r ) ) → Maybe ( RP r )
min-rp (just (inj₁ ( ( u , ( v , ( d , _ ) ) ) , _ ))) = just ( u , ( v , d ) )
min-rp _ = nothing

-- helper: keep the first answer. Used by: ●-dist.
●-or : ∀ { a } { A : Set a } → Maybe A → Maybe A → Maybe A
●-or (just q) _ = just q
●-or nothing  q = q

-- helper: the PAIR-DISTANCE search over the right factor's length
--   DESCRIPTION (Semilinear §8 `Dist-go`): when the side data realises
--   the pair (n, n + g), `realize` returns trees of exactly those
--   lengths and ●-bal runs on them. This subsumes the fixed anchors
--   whenever the right factor's side data is computable (bounded or
--   a single pump: the pair search is COMPLETE there).
-- Used by: ●-try.
●-pad-sem : ∀ { l s : RE } { loc : ℕ }
  → ( q : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-sem {l} {s} {loc} q g with Sem-side (lenSL s)
... | nothing = nothing
... | just sA with Dist-go (lenSL s) g sA
...   | nothing = nothing
...   | just ( n , ( m₁ , m₂ ) )
      = let ( w , _ ) = realize s n m₁
            ( w′ , _ ) = realize s (n + g) m₂
        in ●-bal {l} {s} {loc} q w w′

-- helper: the direction test for one left witness — the signed
--   difference of the pair is TESTED (both `lenU`s are computed
--   numbers); the description search runs FIRST, the fixed-anchor
--   searches are the fallback. Used by: ●-dist.
●-try : ∀ { l s : RE } { loc : ℕ }
  → ( q : RP l ) → Maybe ( MGP ( l ● s ` loc ) )
●-try {l} {s} {loc} q with lenU {l} (proj₁ (proj₂ q)) ≤? lenU {l} (proj₁ q)
... | yes _ = ●-or (●-pad-sem {l} {s} {loc} q
                      (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q))))
                   (●-or (●-pad-up {l} {s} {loc} q
                        (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q))))
                         (●-pad-dn {l} {s} {loc} q
                        (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q)))))
... | no  _ = ●-or (●-pad-sem {l} {s} {loc} q
                      (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q)))
                   (●-or (●-pad-dn {l} {s} {loc} q
                        (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q)))
                         (●-pad-up {l} {s} {loc} q
                        (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q))))

-- Purpose: the exact-distance search at a RELATED left: run the
--   balance for BOTH left witnesses — the published minimum (always
--   an ordered pair) and the structural `rp?` witness (which may be a
--   DEFICIT pair no minimum carries). The signed difference is TESTED
--   (`lenU` of a pair is a computed number), not hypothesised. Per
--   difference the description search `●-pad-sem` runs FIRST (complete
--   at a bounded right factor, exact-period multiples at a star); the
--   fixed-anchor `at-dec` searches are the fallback. A `nothing` here
--   means neither search found a witness — it does NOT refute the
--   rule (other paddings may exist: §8).
-- Used by: ●-goM-d.
●-dist : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → Maybe ( MGP ( l ● s ` loc ) )
●-dist {l} {s} {loc} kl p with p | min-rp kl
... | ( u , ( v , d ) ) | just ( u₁ , ( v₁ , d₁ ) )
    = ●-or (●-try {l} {s} {loc} ( u₁ , ( v₁ , d₁ ) ))
           (●-try {l} {s} {loc} ( u , ( v , d ) ))
... | ( u , ( v , d ) ) | nothing = ●-try {l} {s} {loc} ( u , ( v , d ) )

-- Purpose: the star-free exact search, in status form: TOTAL by
--   construction — the search either FINDS the minimum or proves that
--   no pair of the (complete) tree list passes the predicate, and that
--   proof IS the `inj₂` verdict (`¬nrp`). There is no don't-know here.
-- Used by: KnownM-go, KnownD-go (also through the fallback sfM-go/sfD-go).
sfM : ( r : RE ) → ( sf : StarFree r ) → KGap r
sfM r sf with mgpSR r sf
... | MinGap.none noq = inj₂ ( ¬nrp r sf noq )
... | MinGap.found ( u , v ) m∈ q best
    = inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) )

-- the DGP-side dual of sfM, total by the same argument (`¬dnp`).
sfD : ( r : RE ) → ( sf : StarFree r ) → KLong r
sfD r sf with dgpSR r sf
... | MinGap.none noq = inj₂ ( ¬dnp r sf noq )
... | MinGap.found ( u , v ) m∈ q best
    = inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) )

-- Purpose: the exact star-free searches as a FALLBACK: whenever a
--   structural dispatch declines, the node is still decided EXACTLY
--   when `sf?` says it is star-free. `●-go`, `●-goD`, `●-goD-flat`,
--   `●-goM-d` and the `+` clauses of KnownM-go/KnownD-go run it as their
--   last case, so a star-free regex never ends in a don't-know.
-- Used by: ●-go, ●-goD, ●-goD-flat, ●-goM-d, KnownM-go, KnownD-go.
sfM-go : ( r : RE ) → Maybe ( KGap r )
sfM-go r with sf? r
... | yes sf = just ( sfM r sf )
... | no ¬sf = nothing

sfD-go : ( r : RE ) → Maybe ( KLong r )
sfD-go r with sf? r
... | yes sf = just ( sfD r sf )
... | no ¬sf = nothing

-- the Maybe-lifting of the `+` dispatch: the node is KNOWN only when
--   both children are. The ZERO tests run FIRST — the ε-cross pair of
--   two ε-trees, then the propagation of a child minimum of 0 — both
--   settle the node WITHOUT any window question; the general case is
--   the window fold `+-go`.
-- Used by: KnownM-go.
+-goM : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KGap l ) → Maybe ( KGap s )
  → Maybe ( KGap ( l + s ` loc ) )
+-goM {l} {s} {loc} (just kl) (just ks)
    with at-dec l zero | at-dec s zero | zeroMin-go kl | zeroMin-go ks
... | yes u₀ | yes v₀ | _ | _
    = just ( inj₁ ( mgp-+-0 {l} {s} {loc} u₀ v₀ ) )
... | _ | _ | just ( q , eq ) | _
    = just ( inj₁ ( mgp-+ˡ0 {l} {s} {loc} q eq ) )
... | _ | _ | nothing | just ( q , eq )
    = just ( inj₁ ( mgp-+ʳ0 {l} {s} {loc} q eq ) )
... | _ | _ | nothing | nothing = +-go {l} {s} {loc} kl ks
+-goM _ _ = nothing

-- Purpose: ● with a derivation-free LEFT factor: the right status composes when
--   it carries a minimum (mgp-●ʳ, MinGap); when it only says the right
--   family is EMPTY the node family is empty too — inv-NRP-● re-reads
--   any ordered pair at (l ● s) as one at s (the seq₁ case would be a
--   related pair of l, excluded by ¬rl). An UNKNOWN right status is
--   answered by the exact star-free search — the last case, so a
--   star-free node never ends in a don't-know.
●-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KGap s ) )
  → Maybe ( KGap ( l ● s ` loc ) )
●-go {l} {s} {loc} ¬rl (just (inj₁ qs))
    = just ( inj₁ ( mgp-●ʳ {l} {s} {loc} ¬rl qs ) )
●-go {l} {s} {loc} ¬rl (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-NRP-● ¬rl q₂) ) ) )
●-go {l} {s} {loc} ¬rl nothing = sfM-go ( l ● s ` loc )

-- Purpose: ● with a derivation-free LEFT factor, DGP side: the right
--   status composes through the seq₂-lift (`dgp-●ʳ`, MinGap) and a
--   right EMPTY verdict composes to a node EMPTY verdict (`inv-DNP-●`).
--   Both hypotheses the composition asks for — `¬ RP l` (the complete
--   `rp?`) and `Uniq l` (MinGap `uniq?`) — are computed data, so the
--   only remaining don't-know here is an unknown right status; at a
--   NON-unique left the exact star-free search answers instead (the
--   `no ¬ul` case), which settles every star-free node.
-- Used by: KnownD-go.
●-goD-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ul : MinGap.Uniq l )
  → ( ks : Maybe ( KLong s ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₁ pS))
    = just ( inj₁ ( dgp-●ʳ {l} {s} {loc} ¬rl ul pS ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-DNP-● {l} {s} {loc} ¬rl ul q₂) ) ) )
●-goD-go _ _ _ = nothing

-- Purpose: the `●` dispatch with NO hypothesis on the OTHER factor, DGP
--   side: when the RIGHT factor's KNOWN minimum sits at LONG-GAP 0 the
--   node has that minimum seq₂-lifted past ANY left tree
--   (`dgp-●-0ʳ`) — the padding cancels in the long-gap and 0 is the
--   least long-gap a pair can have. The test reads a COMPUTED number
--   (`zeroDMin-go`, which is the wrapper of the decision `zeroDMin?`), so
--   it is a decision, not a hypothesis; §7 (11)
--   ablates it at a factor whose minimum is POSITIVE. The rules below
--   cannot reach these shapes: `dgp-●ʳ` asks `Uniq l` as well as
--   `¬ RP l` — every STAR-containing left is non-unique (a forest
--   against its own extension) — and `●-goD-flat` asks for a
--   SINGLE-VALUED right; the exact enumeration needs a tree list, which
--   a star-containing node does not have. The left factor's zero
--   minimum needs no separate rule: it is the trivial case of the FIT
--   rule (`●-goD-fit`), which the same dispatch runs.
-- Used by: KnownD-go (the `yes rp` branch of the `●` clause — the branch
--   a star-containing left ALWAYS arrives at: every star root carries
--   an ordered pair (`mgpZ-go`/`dgpZ-go`, MinGap) and the `●`/`+` lifts
--   carry it outward, so `rp?` says yes wherever a star occurs).
●-goD-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( ks : Maybe ( KLong s ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-0ʳ {l} {s} {loc} ks with zeroDMin-go ks
... | just ( q , eq ) = just ( inj₁ ( dgp-●-0ʳ {l} {s} {loc} q eq ) )
... | nothing = nothing

●-goD : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KLong s ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD {l} {s} {loc} ¬rl ks with uniq? l
... | yes ul = ●-goD-go {l} {s} {loc} ¬rl ul ks
... | no ¬ul = sfD-go ( l ● s ` loc )

-- Purpose: the DGP-side companion of `●-goM-flat`: `●` over a
--   SINGLE-VALUED right factor (`flatVal-go s` — every tree of `s` has
--   one flat length). Two disjoint cases, both exact:
--   * the right factor HAS a DNP pair (`dnp-go s`): the node's DGP is
--     `zero` — that pair, padded by the same left tree, is a DNP pair
--     of the node and its long-gap is n ∸ n = 0, the least possible
--     (`dgp-●ˡ-flat0`); no min-gap scan, no window;
--   * the right factor has AT MOST ONE tree (`uniq? s`): the node's
--     DNP pairs are exactly the seq₁-lifts of the left's, so the left
--     DGP transports and a left EMPTY verdict composes
--     (`dgp-●ˡ-uniq`, `dgp-●ˡ-uniq-no`).
--   A right factor that is NOT single-valued ends at the exact
--   star-free search (the last clause). A single-valued one whose two
--   tests decline goes through `●-goD-uniq`, and that is enough for a
--   STAR-FREE node: a star-free `s` with more than one tree HAS a DNP
--   pair (`dnp-go` is complete there), with at most one tree `uniq? s`
--   answers, and a star-free left always carries a status.
-- the second case of ●-goD-flat (the right factor is single-tree); the
--   first case is in ●-goD-flat. Used by: ●-goD-flat.
●-goD-uniq : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-uniq {l} {s} {loc} kl with uniq? s
... | yes uq with kl
...   | just (inj₁ q)  = just ( inj₁ ( dgp-●ˡ-uniq {l} {s} {loc} q uq ) )
...   | just (inj₂ ¬q) = just ( inj₂ ( dgp-●ˡ-uniq-no {l} {s} {loc} ¬q uq ) )
...   | nothing        = nothing
●-goD-uniq {l} {s} {loc} kl | no ¬uq = nothing

-- Used by: KnownD-go.
●-goD-flat : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-flat {l} {s} {loc} kl (just ( n , fv )) with dnp-go s
... | just p = just ( inj₁ ( dgp-●ˡ-flat0 {l} {s} {loc} {n} fv p ) )
... | nothing = ●-goD-uniq {l} {s} {loc} kl
●-goD-flat {l} {s} {loc} kl nothing = sfD-go ( l ● s ` loc )


-- ===== the FIT rule: a left DNP pair absorbed by the right's lengths =====

-- Purpose: a `●` whose LEFT factor carries a DNP pair publishes a node
--   DGP at LONG-GAP 0 as SOON as the right factor has two trees whose
--   length difference absorbs that pair's long-gap: padding the pair's
--   SHORTER tree with the LONGER right tree and its longer tree with
--   the shorter one makes the two differences cancel. The node pair is
--   still DNP (`dnp-●ˡ-pad²`, MinGap: seq₁ reads the left pair, seq₂
--   equates its own trees — NOTHING is asked of the padding), its
--   long-gap is the pair's difference PLUS the padding difference
--   (`dgap-●-pad²`), and that sum is 0 by `fit` — the least long-gap
--   a pair can have, so the minimality is free and the node's pair
--   family is never inverted. Only the PAIR is used, not its
--   minimality: the caller passes the record's MINIMAL pair, which
--   makes the test as permissive as this shape allows. Unlike
--   `dgp-●-0ʳ` nothing cancels here, so the hypothesis is arithmetic —
--   decidable only because the caller supplies both trees by
--   COMPUTATION (`●-goD-fit`).
-- Used by: ●-goD-fit.
dgp-●-fit : ∀ { l s : RE } { loc : ℕ } { wh wl : U s }
  → ( q : DNP l )
  → ( fit : keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
          Nat.≤ length (proj₁ (flat {s} wh)) )
  → DGP ( l ● s ` loc )
dgp-●-fit {l} {s} {loc} {wh} {wl} q fit
  = dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q
    , ( λ q′ → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q′ , proj₁ (proj₂ q′) ) )
               (sym z0) z≤n )
  where
  lv = length (proj₁ (flat {l} (proj₁ (proj₂ q))))
  lu = length (proj₁ (flat {l} (proj₁ q)))
  lw = length (proj₁ (flat {s} wl))
  hw = length (proj₁ (flat {s} wh))
  -- the pair is at most as long as its own difference plus its first
  --   tree (`m≤n+m∸n`), and `fit` bounds that difference by the
  --   padding difference.
  le-fit : lv Nat.+ lw Nat.≤ lu Nat.+ hw
  le-fit = ≤-trans (subst ( λ z → lv Nat.+ lw Nat.≤ z )
                          (+-assoc lu (lv Nat.∸ lu) lw)
                          (+-monoˡ-≤ lw (m≤n+m∸n lv lu)))
                   (+-monoʳ-≤ lu fit)
  z0 : dgapP ( l ● s ` loc )
         ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q)
         , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q) ) )
     ≡ zero
  z0 = trans (dgap-●-pad² {l} {s} {loc} {wh} {wl} q)
             (m≤n⇒m∸n≡0 le-fit)

-- helpers: the two COMPUTED inputs of the dispatch — the range question
--   at a BOUNDED right, and a tree of an UNBOUNDED right that absorbs
--   the difference against the factor's MIN tree.
-- Used by: ●-goD-fit.
fit-test? : ∀ { l s : RE } → ( q : DNP l ) → ( wh wl : U s )
  → Dec ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
        Nat.≤ length (proj₁ (flat {s} wh)) )
fit-test? {l} {s} q wh wl
  = ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl)) )
      Nat.≤? length (proj₁ (flat {s} wh))

absorb-tree : ∀ { l s : RE } → ( q : DNP l ) → ( h : Unbounded s )
  → ( wl : U s )
  → Σ[ wh ∈ U s ] ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
                  Nat.≤ length (proj₁ (flat {s} wh)) )
absorb-tree {l} {s} q h wl
  = let ( wh , sw ) = bigTree s h
                          (keyD {l} q Nat.+ length (proj₁ (flat {s} wl)))
    in wh , (≤-trans (m≤n⇒m≤1+n ≤-refl) sw)

-- Purpose: run the FIT rule on COMPUTED data — the right factor's tree
--   length range (`bounds s`, StarBound). Bounded (`inj₂`): take the
--   factor's MAX tree and its MIN tree, the widest range the factor
--   has, and ask the numeric question `pair difference + min length ≤
--   max length` (`fit-test?`). Unbounded (`inj₁`): the range is
--   unlimited, so `absorb-tree` (`bigTree`, StarBound) supplies a tree
--   that absorbs the difference and NO question is asked. Nothing else
--   is asked of the right factor — no single value, no status, no tree
--   list — so this is the D rule that reaches a `●` over a
--   STAR-CONTAINING left and a MULTI-VALUED right, which `dgp-●ʳ`
--   cannot (`Uniq l`: no star is unique) and `●-goD-flat` cannot
--   (SINGLE-VALUED right). The left record contributes ONLY its PAIR,
--   so a factor whose status is known at all is enough.
-- Used by: KnownD-go (both `●` clauses, after the zero test and the
--   single-valued-right dispatch, which is also where the exact
--   star-free search runs — so the search is never skipped for a
--   star-free node).
●-goD-fit : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-fit {l} {s} {loc} (just (inj₁ ( q , _ ))) (inj₁ h) ( _ , ( wl , _ ) )
    with absorb-tree q h wl
... | ( wh , fit ) = just ( inj₁ ( dgp-●-fit {l} {s} {loc} {wh} {wl} q fit ) )
●-goD-fit {l} {s} {loc} (just (inj₁ ( q , _ ))) (inj₂ ( _ , ( wh , _ ) ) )
              ( _ , ( wl , _ ) ) with fit-test? q wh wl
... | yes fit = just ( inj₁ ( dgp-●-fit {l} {s} {loc} {wh} {wl} q fit ) )
... | no ¬fit = nothing
●-goD-fit _ _ _ = nothing


-- ===== the MIN rule: the smaller of the two D families wins at a
--   BOUNDED right (the first NON-ZERO publication at `●`) =====

-- Purpose: a `●` over a BOUNDED right factor whose OWN DGP is the
--   SMALLER of the two families publishes that value: the right pair
--   seq₂-lifted past ANY left tree (`dnp-●ʳ-pad-self`, its long-gap
--   unchanged by `dgap-●-pad-self`) is the node's minimum. Why nothing
--   else can beat it: every node DNP pair is either an unrelated LEFT
--   pair padded by two right trees — then its long-gap is at least the
--   left family's minimum MINUS the right factor's MAX length, which by
--   the hypothesis is at least `R` — or an equal-left-tree lift of a
--   DNP pair of the right, which is at least `R` by the right record
--   (MinGap `lb-DNP-●`: no hypothesis on either regex, because `DNP`
--   already rules out both premises of a node derivation). `dgp-●ʳ`
--   cannot do this at all: naming the surviving family needs `¬ RP l`
--   and `Uniq l`, while a bound only has to cover the two cases.
-- Used by: ●-goD-min.
dgp-●-min : ∀ { l s : RE } { loc : ℕ } { M : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( smaller : keyD {s} (proj₁ pS) Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ M ) )
  → DGP ( l ● s ` loc )
dgp-●-min {l} {s} {loc} {M} pL pS mlen smaller
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)
    , ( λ q → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q , proj₁ (proj₂ q) ) )
               (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)))
               (lb-DNP-● {l} {s} {loc} q (proj₂ pL) (proj₂ pS) mlen smaller) )

-- Purpose: run the MIN rule on the two KNOWN records and the right
--   factor's MAX length (`bounds s`, StarBound). The test
--   `R ≤ L ∸ M` is a decision on the two published numbers and the
--   computed bound; a BOUNDED right is required, and correctly so — an
--   UNBOUNDED right makes the left family's infimum `0`, which is the
--   case the FIT rule already answers exactly.
-- Used by: ●-goD-tail.
●-goD-min : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) ) → ( ks : Maybe ( KLong s ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-min {l} {s} {loc} (just (inj₁ pL)) (just (inj₁ pS))
              (inj₂ ( M , ( _ , ( mj , _ ) ) ) )
    with ( keyD {s} (proj₁ pS) ) Nat.≤? ( keyD {l} (proj₁ pL) Nat.∸ M )
... | yes smaller
    = just ( inj₁ ( dgp-●-min {l} {s} {loc} {M} pL pS (len-MaxLen mj)
               smaller ) )
... | no ¬smaller = nothing
●-goD-min _ _ _ = nothing

-- Purpose: the `●` rule that closes the MIN rule's window
--   `M < L ∧ L ∸ M < R`: the published value is the smaller of the
--   right minimum `R` and the left minimum MINUS the right factor's
--   WHOLE RANGE `M ∸ m` (MinGap `lb-DNP-●-pairR` — the left pair's
--   gap can be cancelled by at most the RANGE, not by `M` itself,
--   because both right trees carry lengths, the SHORTER one's being
--   the MIN length). The witness is the achieving side's: when
--   `R ≤ L ∸ (M ∸ m)` the right pair self-padded past ANY left tree
--   (as in `dgp-●-min`); otherwise the left record pair padded at the
--   right factor's EXTREME trees, whose gap is EXACTLY the published
--   value (`∸-ext`, the extreme lengths coming from `bounds s` and
--   `minTree s`). The MIN rule's test `R ≤ L ∸ M` is the case
--   `m ≡ 0` of the comparison run here, so the two rules agree where
--   both fire.
-- Used by: ●-goD-pairR.
dgp-●-pairR : ∀ { l s : RE } { loc : ℕ } { M m : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( nlen : ( w : U s ) → m Nat.≤ length (proj₁ (flat {s} w)) )
  → ( smaller : keyD {s} (proj₁ pS)
              Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) ) )
  → DGP ( l ● s ` loc )
dgp-●-pairR {l} {s} {loc} {M} {m} pL pS mlen nlen smaller
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)
    , ( λ q → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q , proj₁ (proj₂ q) ) )
               (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l}
                                 (proj₁ pS)))
               (lb-DNP-●-pairR {l} {s} {loc} q (proj₂ pL) (proj₂ pS)
                    mlen nlen ≤-refl smaller) )

-- the left case: the EXTREME-TREE padding achieves the published
--   value EXACTLY, and the declined comparison says no right pair
--   beats it.
dgp-●-pairRˡ : ∀ { l s : RE } { loc : ℕ } { M m : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( nlen : ( w : U s ) → m Nat.≤ length (proj₁ (flat {s} w)) )
  → ( wM : U s )
  → ( eM : length (proj₁ (flat {s} wM)) ≡ M )
  → ( wm : U s )
  → ( em : length (proj₁ (flat {s} wm)) ≡ m )
  → ( bigger : ¬ ( keyD {s} (proj₁ pS)
                 Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) ) ) )
  → DGP ( l ● s ` loc )
dgp-●-pairRˡ {l} {s} {loc} {M} {m} pL pS mlen nlen wM eM wm em bigger
  = dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p , min-q
  where
  p = proj₁ pL
  lv = length (proj₁ (flat {l} (proj₁ (proj₂ p))))
  lu = length (proj₁ (flat {l} (proj₁ p)))
  m≤M = ≤-trans (nlen (anyTree s)) (mlen (anyTree s))
  eq : dgapP ( l ● s ` loc )
         ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p)
         , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p) ) )
     ≡ dgapP l ( proj₁ p , proj₁ (proj₂ p) ) Nat.∸ ( M Nat.∸ m )
  eq = trans (dgap-●-pad² {l} {s} {loc} {wM} {wm} p)
       (trans (cong ( λ h → ( lv Nat.+ h ) Nat.∸
                        ( lu Nat.+ length (proj₁ (flat {s} wM)) ) ) em)
          (trans (cong ( λ h → ( lv Nat.+ m ) Nat.∸ ( lu Nat.+ h ) ) eM)
             (sym (∸-ext lu lv m M m≤M))))
  min-q : ( q : DNP ( l ● s ` loc ) )
    → dgapP ( l ● s ` loc )
        ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p)
        , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p) ) )
      Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                        ( proj₁ q , proj₁ (proj₂ q) ) )
              (sym eq)
              (lb-DNP-●-pairR {l} {s} {loc} q (proj₂ pL) (proj₂ pS)
                 mlen nlen (<⇒≤ (≰⇒> bigger)) ≤-refl)

-- Purpose: run the PAIR rule on the two KNOWN records and the right
--   factor's EXTREME TREES (`bounds s` gives the MAX tree and its
--   upper bound, `minTree s` the MIN tree and its lower bound). The
--   comparison `R ≤? L ∸ (M ∸ m)` decides which side's witness is
--   published; BOTH answers are given, so this rule is exactly what
--   `●-goD-min`'s decline at `L ∸ M < R` leaves.
-- Used by: ●-goD-tail.
●-goD-pairR : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KLong l ) → Maybe ( KLong s )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-pairR {l} {s} {loc} (just (inj₁ pL)) (just (inj₁ pS))
              (inj₂ ( M , ( wM , ( mj , eM ) ) ))
              ( m , ( wm , ( mi , em ) ) )
    with keyD {s} (proj₁ pS) Nat.≤?
           ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) )
... | yes smaller
    = just ( inj₁ ( dgp-●-pairR {l} {s} {loc} {M} {m} pL pS
                      (len-MaxLen mj) (len-MinLen mi) smaller ) )
... | no bigger
    = just ( inj₁ ( dgp-●-pairRˡ {l} {s} {loc} {M} {m} pL pS
                      (len-MaxLen mj) (len-MinLen mi)
                      wM eM wm em bigger ) )
●-goD-pairR _ _ _ _ = nothing

-- Purpose: the tail BOTH `●` clauses of `KnownD-go` share once their own
--   dispatch has declined: the single-valued-right rule (which is also
--   where the exact star-free search runs), then the FIT rule, then the
--   MIN rule. The two records are read from the SAME `KnownD-go` calls
--   the clauses already evaluate for their own dispatch. The order is:
--   single-valued, FIT, MIN, then PAIR (which only fires where MIN
--   declined). The three COMPUTED inputs of the right factor
--   (`flatVal-go s`, `bounds s`, `minTree s`, MinGap/StarBound) are
--   PARAMETERS, each passed to every rule that reads it — the rules
--   never recompute them, so the whole tail reads each number of the
--   right factor at most once.
-- Used by: KnownD-go.
●-goD-tail : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KLong l ) → Maybe ( KLong s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-tail {l} {s} {loc} kl ks fvs bs ms
  with ●-goD-flat {l} {s} {loc} kl fvs
... | just k = just k
... | nothing with ●-goD-fit {l} {s} {loc} kl bs ms
...   | just k  = just k
...   | nothing with ●-goD-min {l} {s} {loc} kl ks bs
...     | just k  = just k
...     | nothing = ●-goD-pairR {l} {s} {loc} kl ks bs ms


-- ===== the PAIR-SET SPECTRUM at `●`: walking the left's differences =====

-- helper: run the balance search on a computed witness, when there is
--   one (the description can decide a length is realised and still
--   leave the EMPTY forest, which carries no related pair).
-- Used by: ●-mult.
●-try-w : ∀ { l s loc } → ( mq : Maybe ( RP l ) )
  → Maybe ( MGP ( l ● s ` loc ) )
●-try-w {l} {s} {loc} (just q) = ●-try {l} {s} {loc} q
●-try-w {l} {s} {loc} nothing  = nothing

-- helper: a NON-EMPTY FOREST witness at the star: any list of body
--   trees is related to the EMPTY forest by `star-cons-nil` (which has
--   no premise). The difference of that related pair is the forest
--   WEIGHT — a length of the star. (The EMPTY forest has no derivation
--   to itself — the order has no reflexivity constructor — so the
--   difference 0 at the star is left to the rules that run published
--   witnesses.)
-- Used by: ●-mult.
rp-★-list : ∀ { m nε loc } → ( ws : List (U m) ) → Maybe ( RP ( m * nε ` loc ) )
rp-★-list {m} {nε} {loc} List.[] = nothing
rp-★-list {m} {nε} {loc} (x List.∷ xs)
  = just ( ListU {m} {nε} {loc} (x List.∷ xs)
         , ( ListU {m} {nε} {loc} List.[]
           , GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}) ) )

-- helper: an RP of a factor is an RP of a `●` NODE when BOTH sides are
--   padded with the SAME tree — `seq₁` places no condition on the
--   padding, and the padding CANCELS in the pair's difference
--   (|u|+|t| ∸ |v|+|t| ≡ |u| ∸ |v|). This carries a star's witnesses
--   through a right-hand factor of the LEFT, which is where the
--   differences of the star are still available.
-- Used by: CT-go.
rp-●-pad : ∀ { l r loc } → ( t : U r ) → ( mq : Maybe ( RP l ) )
  → Maybe ( RP ( l ● r ` loc ) )
rp-●-pad {l} {r} {loc} t (just ( u , ( v , d ) ))
  = just ( PairU {l} {r} {loc} u t
         , ( PairU {l} {r} {loc} v t
           , GreedyOrder.sub (GreedyOrder.seq₁ {l} {r} {loc} {u} {v} {t} {t} d) ) )
rp-●-pad {l} {r} {loc} t nothing = nothing

-- the SAME transport through a factor on the LEFT of the star: `seq₂`
--   at EQUAL padding trees, so NOTHING is asked of that factor — any
--   single tree of it pads both sides and cancels in the difference.
--   This carries a star's witnesses out of a TRAILING position
--   `X ● (m ★)` (the `●-min-★tail` shape on the spectrum side).
-- Used by: CT-go.
rp-●-padˡ : ∀ { r l loc } → ( t : U r ) → ( mq : Maybe ( RP l ) )
  → Maybe ( RP ( r ● l ` loc ) )
rp-●-padˡ {r} {l} {loc} t (just ( u , ( v , d ) ))
  = just ( PairU {r} {l} {loc} t u
         , ( PairU {r} {l} {loc} t v
           , GreedyOrder.sub (GreedyOrder.seq₂ {r} {l} {loc} {t} {t} {u} {v}
                                refl d) ) )
rp-●-padˡ {r} {l} {loc} t nothing = nothing

-- the lifts through a SUM branch (`choice-ll`/`choice-rr`): a pair of
--   one branch is a pair of the sum, the injection adds nothing to the
--   lengths, so the difference is EXACTLY preserved.
-- Used by: CT-go.
rp-+ˡ : ∀ { l s loc } → ( mq : Maybe ( RP l ) ) → Maybe ( RP ( l + s ` loc ) )
rp-+ˡ {l} {s} {loc} (just ( u , ( v , d ) ))
  = just ( LeftU {l} {s} {loc} u
         , ( LeftU {l} {s} {loc} v
           , GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} d) ) )
rp-+ˡ {l} {s} {loc} nothing = nothing

-- Used by: CT-go.
rp-+ʳ : ∀ { l s loc } → ( mq : Maybe ( RP s ) ) → Maybe ( RP ( l + s ` loc ) )
rp-+ʳ {l} {s} {loc} (just ( u , ( v , d ) ))
  = just ( RightU {l} {s} {loc} u
         , ( RightU {l} {s} {loc} v
           , GreedyOrder.sub (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} d) ) )
rp-+ʳ {l} {s} {loc} nothing = nothing

-- the STAR-CORE search: does the regex reach a star `m ★` through a
--   spine of `●`s and `+`s, and if so it returns the core AND the
--   transport of the core's related pairs into the WHOLE regex: at a
--   `●` the pair of the reached side is padded on the other side with
--   ONE TREE of the sibling (`anyTree`, no hypothesis); at a `+` it is
--   injected. Every transport preserves the pair's DIFFERENCE exactly
--   (equal padding / injection), so any witness built at the core is
--   a witness at the whole regex with the same difference. LEFT-MOST
--   search: the first core found (in the left spine, else the right
--   factor) is used — any core is sound. The search answers `nothing`
--   exactly for the STAR-FREE regexes (structural induction: the
--   `●`/`+` clauses recurse into both factors before declining).
-- Used by: ●-goM-★.
CT-go : ( l : RE ) → Maybe ( Σ[ m ∈ RE ] Σ[ nε ∈ ε∉ m ] Σ[ loc₂ ∈ ℕ ]
        ( Maybe ( RP ( m * nε ` loc₂ ) ) → Maybe ( RP l ) ) )
CT-go ( m * nε ` loc₂ ) = just ( m , ( nε , ( loc₂ , λ mq → mq ) ) )
CT-go ( l₁ ● r₁ ` loc₃ ) with CT-go l₁
... | just ( m , ( nε , ( loc₂ , up ) ) )
    = just ( m , ( nε , ( loc₂
      , λ mq → rp-●-pad {l = l₁} {r₁} {loc₃} (anyTree r₁) (up mq) ) ) )
... | nothing with CT-go r₁
...   | just ( m , ( nε , ( loc₂ , up ) ) )
          = just ( m , ( nε , ( loc₂
            , λ mq → rp-●-padˡ {r = l₁} {l = r₁} {loc = loc₃}
                       (anyTree l₁) (up mq) ) ) )
...   | nothing = nothing
CT-go ( l₁ + r₁ ` loc₃ ) with CT-go l₁
... | just ( m , ( nε , ( loc₂ , up ) ) )
    = just ( m , ( nε , ( loc₂
      , λ mq → rp-+ˡ {l = l₁} {s = r₁} {loc = loc₃} (up mq) ) ) )
... | nothing with CT-go r₁
...   | just ( m , ( nε , ( loc₂ , up ) ) )
          = just ( m , ( nε , ( loc₂
            , λ mq → rp-+ʳ {l = l₁} {s = r₁} {loc = loc₃} (up mq) ) ) )
...   | nothing = nothing
CT-go RE.ε              = nothing
CT-go ( $ c ` loc₂ )    = nothing









-- Purpose: the SPECTRUM scan at a `●` node whose LEFT reaches a star
--   `m ★` through any spine of `●`s and `+`s (the core and transport
--   come from `CT-go` — see `up` and `●-goM-★`): the differences the
--   balance equation
--   (§6.1) could use are length DIFFERENCES of related pairs of the
--   left, and a related pair of the star that reaches the EMPTY forest
--   differs exactly by a FOREST of body trees, i.e. by a LENGTH of the
--   star. The length set of the star is exactly what the length
--   description computes (`lenSL (m ★) = mon (lenSL m)`), so the scan
--   walks the DESCRIPTION rather than the multiples of one body length:
--   a single-valued body is the special case where that set happens to
--   be the multiples of `suc p`.
--   * a BOUNDED right side (`sdd-bdd u`): a realised distance is at
--     most `u`, and the scan tries every ℓ ≤ `u` the star REALISES —
--     `Sem-dec` gives the forest lengths, `realize-Tot` turns them
--     into a forest of body trees, `rp-★-list` makes that a related
--     pair — over the star-length differences the balance question is
--     DECIDED;
--   * a PUMPED right side (period `q`): `q` copies of the SHORTEST
--     body tree — a star length `addP q b₀` which IS a multiple of
--     `q` — as a related pair against the empty forest; `Dist-go`'s
--     iteration branch realises the distance, no scan;
--   * a UNION side: scanned component-wise.
-- `up` transports the star witness into the actual LEFT — it comes
--   from the core search `CT-go`, which walks the left's `●`/`+` spine
--   to the star: the identity at the bare star, `rp-●-pad`/`rp-●-padˡ`
--   through a `●` factor (equal padding, the difference cancels),
--   `rp-+ˡ`/`rp-+ʳ` through a sum branch (injection, the difference
--   is untouched).
-- Soundness needs nothing but the witness (`●-bal` proves the equal-
--   ity). SCOPE, and it is WIDER than it looks: `star-head` puts NO
--   condition on the tails, so if the BODY has a related pair `( u >ᵍ
--   v )` then `( u ∷ v ∷ [] ) >ᵍ ( v ∷ u ∷ [] )` is a gap-0 pair of
--   the star (`lift-swap`, MinGap §3, published by `mgpZ-go`) and the
--   node is settled at 0 by the zero rules before this scan runs (§7
--   `mgap-●-bodypair`). The scan therefore matters precisely when the
--   BODY has NO related pair — and there MinGap's `★-min-bound` (the
--   star inversion) says every star derivation is a `star-tail` spine
--   of EQUAL heads ending in `star-cons-nil`, so its difference IS a
--   non-empty forest weight: the walked set is then the whole
--   difference set of the star, and at a bounded right side the scan
--   is EXHAUSTIVE. A refutation still does not settle the node: with
--   no gap-0 balance the minimum is POSITIVE; §6.2 computes that
--   value when the left is EXACTLY the bare star and the right is
--   BOUNDED, nothing else.
-- Used by: ●-goM-★.
●-mult : ∀ { m nε loc₂ s loc₁ L }
  → ( up : Maybe ( RP ( m * nε ` loc₂ ) ) → Maybe ( RP L ) )
  → ( A : SL ) → ( sA : Side A )
  → Maybe ( MGP ( L ● s ` loc₁ ) )
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-bdd u _)
  = ●-scan u
  where
  B = lenSL ( m * nε ` loc₂ )
  ●-scan : ( n : ℕ ) → Maybe ( MGP ( L ● s ` loc₁ ) )
  -- one candidate: the description DECIDES whether the star realises
  --   n; the witness list of body lengths becomes a forest of body
  --   trees (`realize-Tot`), and `rp-★-list` a related pair of the
  --   star whose difference is n.
  ●-scan zero with Sem-dec B zero
  ...   | no ¬p = nothing
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...   | ws , _ = ●-try-w (up (rp-★-list {m} {nε} {loc₂} ws))
  ●-scan (suc n) with Sem-dec B (suc n)
  ...   | no ¬p = ●-scan n
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...   | ws , _ = ●-or (●-try-w (up (rp-★-list {m} {nε} {loc₂} ws)))
                     (●-scan n)
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-pmp q _ _ _)
  -- `q` copies of a SHORTEST BODY TREE: the forest is a multiset of
  -- `q` copies of the body's minimum value, so its weight is
  -- `addP b₀ q ≡ q · b₀` — a MULTIPLE of the right's period `q`,
  -- which the pair-distance decision realises through its iteration
  -- branch (a star body is ε-free, so the body minimum is positive
  -- and the forest is non-empty).
  = let b₀ , ( hb , _ ) = minVal (lenSL m)
        ws , _ = realize-Tot m (realize m) (repl b₀ q) (AllP-repl b₀ q hb)
                                            (Tot-repl b₀ q)
    in ●-try-w (up (rp-★-list {m} {nε} {loc₂} ws))
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-sum A₁ A₂ s₁ s₂)
  = ●-or (●-mult {m} {nε} {loc₂} {s} {loc₁} up A₁ s₁)
         (●-mult {m} {nε} {loc₂} {s} {loc₁} up A₂ s₂)
-- A CONCATENATION side is not a union: its values are SUMS of one
--   value of each component, so neither branch's lengths are lengths
--   of the node and the split above is unsound here; no single spine
--   or pump view drives the scan either. Honest DON'T-KNOW (§8 audit).
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-cat _ _ _ _)
  = nothing

-- the `●` dispatch arm that runs the spectrum scan: it applies when the
--   LEFT reaches a star through ANY spine of `●`s and `+`s — the core
--   search `CT-go` returns the core and its transport (padding through a
--   `●` with one sibling tree, injection through a `+`; every step
--   preserves the pair difference), and the scan runs at that core.
--   This subsumes the former three hardcoded shapes (bare star, star
--   followed by ONE factor, star preceded by ONE factor).
-- Used by: ●-goM-d.
●-goM-★ : ∀ { s : RE } { loc : ℕ } → ( l : RE )
  → Maybe ( MGP ( l ● s ` loc ) )
●-goM-★ {s} {loc} l with CT-go l | Sem-side (lenSL s)
... | just ( m , ( nε , ( loc₂ , up ) ) ) | just sA
    = ●-mult {m} {nε} {loc₂} {s} {loc₁ = loc} {L = l} up (lenSL s) sA
... | _ | _ = nothing

-- ===== THE POSITIVE MINIMUM at ● over a star (§6.2) =====

-- §6.1 and the spectrum scan answer a `●` node when a gap-0 balance
-- exists. When they REFUTE it the node's minimum is POSITIVE, and at a
-- left factor that is exactly the star `m ★` over a pair-free body that
-- value is computable — with no length set to search over, because the
-- candidates are PAIRS OF TREES of the right factor.
--
-- An ordered pair of `m ★ ● s` splits two ways (Descend `inv-●-der`):
--   * seq₂: an ordered pair of `s` — the right KNOWN status bounds it;
--   * seq₁: a star pair ( ListU xs , ListU ys ) with ARBITRARY right
--     trees ( u₂ , v₂ ). Under `¬ RP m` the star inversion (MinGap
--     `★-der-diff`) collapses that pair's difference to the weight of
--     ONE non-empty forest of body trees, and `★-min-bound` puts the
--     left forest at least as heavy as the right one — so the equal
--     weights cancel and the pair's gap is EXACTLY
--         (wlen ws + lenU u₂) ∸ lenU v₂
--     for that forest ws.
-- So the seq₁ gaps are exactly the VALUES OF RECORDS: a forest of body
-- trees plus two trees of `s`. A record whose value does not truncate
-- already IS an ordered pair of the node (seq₁ over `star-cons-nil`,
-- the tree pair as the padding), so a minimum over a pool of records is
-- ATTAINED. The pool is finite: a pair whose forest weighs more than
-- `minLen m + maxLen s` has its gap above the record at
-- `minLen m`, so forests up to that bound suffice — `Sem-dec` decides
-- those weights and `realize-Tot` turns them into trees — and both
-- right trees are at most `maxLen s` long, listed with the complete
-- `at-dec`. Minimality over the pool is MinGap's generic `srch`
-- (its `best`), and the two families are folded by `pick₁m`.
-- SCOPE, honestly: the left must be the BARE star. A left `(m ★) ● r`
-- adds a third family (the pairs of `r`) and moves to the flagged
-- scan of §6.2-bis; an UNBOUNDED right factor has no finite pool and
-- stays with the other rules. A pair-free body
-- is required only because `★-der-diff` and `★-min-bound` ask for it —
-- with a body that HAS a related pair the node is settled at 0 long
-- before this runs (§6.1, `mgap-●-bodypair`).

-- Purpose: the POSITIVE minimum at `m ★ ● s` (§6.2): the minimum over
--   the pool of records, folded against the right factor's KNOWN status.
--   `nothing` exactly when `s` is UNBOUNDED (`bounds`), where no finite
--   pool exists.
-- Used by: ●-min-★-go.
●-min-★ : ( m : RE ) → ( nε : ε∉ m ) → ( loc₂ loc : ℕ )
  → ( ¬rp : ¬ RP m ) → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( m * nε ` loc₂ ) ● s ` loc ) )
●-min-★ m nε loc₂ loc ¬rp s ks with bounds s
... | inj₁ u¬ = nothing
... | inj₂ ( j , ( _ , ( mj , _ ) ) )
    with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
      = just ( build (srch Rec rec-val rec-adm rec-adm? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  node : RE
  node = ★ ● s ` loc

  -- the body's minimum forest (the scan seed) and the scan bound: a
  --   forest heavier than `minLen m + maxLen s` has its gap above the
  --   seed value even after the worst truncation. (`b₀` is stated as
  --   the WEIGHT OF THAT FOREST, not as `proj₁ (minTree m)`: `flat`
  --   of the minimum tree never evaluates — the regex is a variable —
  --   so the seed equations below must run FROM this stuck form.)
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb : length (proj₁ (flat {m} vb)) Nat.+ wlen {m} List.[] ≡ b₀
  evb = refl
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ j

  -- the scan witnesses: a forest of body trees per scanned weight, a
  --   tree of `s` per scanned length. The defaults (the seed forest,
  --   `anyTree`) keep the pool TOTAL; they stand only at lengths the
  --   factor does not realise, and `fc-lt`/`tl-eq` below keep every
  --   REALISED length exact.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew

  -- the pool: every scanned forest against every PAIR of scanned
  --   trees; the value is the seq₁ gap of the record, admissibility
  --   is its length field.
  Rec : Set
  Rec = Σ[ fg ∈ Fc ] ( Σ[ w ∈ U s ] ( U s ) )
  rec-val : Rec → ℕ
  rec-val ( fg , ( w , w′ ) ) = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  rec-adm : Rec → Set
  rec-adm ( fg , ( w , w′ ) ) = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  rec-adm? : ( r : Rec ) → Dec (rec-adm r)
  rec-adm? ( fg , ( w , w′ ) ) = lenU {s} w′ ≤? (fc-l fg Nat.+ lenU {s} w)
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr flist (pr tlist tlist)
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the pool is NOT empty: the record at the body's minimum forest
  --   and the right factor's own minimum-length tree, both directions.
  --   Its value is b₀ — the number the out-of-range bound is measured
  --   against. (i ≤ j: the min-tree of `s` is a tree of `s`, so its
  --   length is within the max bound.)
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = ( fc zero , ( tl i , tl i ) )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr flist (pr tlist tlist) (fc zero) ( tl i , tl i )
            (∈-flist zero (z∈-nums nmax))
            (∈-pr tlist tlist (tl i) (tl i)
               (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  -- (the statements are written at the point where evaluation STOPs:
  --   `flat` of the minimum tree never evaluates — the regex is a
  --   variable — so `b₀` IS this stuck weight form and `evb` is
  --   reflexive by definition.)
  seed-w : length (proj₁ (flat {m} vb)) Nat.+ wlen {m} List.[] ≡ b₀
  seed-w = evb
  seed-adm : rec-adm seedR
  seed-adm = subst ( λ z → lenU {s} (tl i) Nat.≤ z Nat.+ lenU {s} (tl i) )
             (sym evb) (m≤n+m (lenU {s} (tl i)) b₀)
  seed-val : rec-val seedR ≡ b₀
  seed-val = trans (cong₂ ( Nat._∸_ )
                      (cong₂ ( Nat._+_ ) evb
                         (refl {x = lenU {s} (tl i)}))
                      (refl {x = lenU {s} (tl i)}))
                   (m+n∸n≡m b₀ (lenU {s} (tl i)))

  -- the ordered pair a record builds at the node: seq₁ over the
  --   star-cons-nil pair of its forest, padded by the record's tree
  --   pair (seq₁ places NO condition on the padding); the record's
  --   admissibility is exactly that pair's length field.
  -- the length of a record's LEFT pair projection IS the record value
  --   without the truncation (the left forest embedded, plus the
  --   record's first tree).
  rec-pair-len : ( v : U m ) → ( ts : List ( U m ) ) → ( w : U s )
    → length (proj₁ (flat {node}
               (PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} (v List.∷ ts)) w)))
        ≡ fc-l ( v , ts ) Nat.+ lenU {s} w
  rec-pair-len v ts w
    = trans (flat-PairU-len {★} {s} {loc} {ListU {m} {nε} {loc₂} (v List.∷ ts)} {w})
        (cong ( _+ lenU {s} w )
              (len-ListU {m} {nε} {loc₂} (v List.∷ ts)))

  rec-nrp : ( r : Rec ) → ( rec-adm r ) → NRP node
  rec-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} (v List.∷ ts)) w
      , ( PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} List.[]) w′
        , ( GreedyOrder.sub
              (GreedyOrder.seq₁ {★} {s} {loc}
                 {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} {w} {w′}
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {v} {ts})))
          , ineqA
              (trans (flat-PairU-len {★} {s} {loc}
                        {ListU {m} {nε} {loc₂} List.[]} {w′})
                     (cong₂ _+_ (len-ListU {m} {nε} {loc₂} List.[])
                        (refl {x = lenU {s} w′})))
              (subst ( λ z → lenU {s} w′ Nat.≤ z )
                 (sym (rec-pair-len v ts w)) ad) ) )
  rec-gap : ( r : Rec ) → ( ad : rec-adm r )
    → keyN {node} (rec-nrp r ad) ≡ rec-val r
  rec-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_
                (flat-PairU-len {★} {s} {loc}
                   {ListU {m} {nε} {loc₂} (v List.∷ ts)} {w})
                (flat-PairU-len {★} {s} {loc}
                   {ListU {m} {nε} {loc₂} List.[]} {w′}))
              (trans (cong₂ _∸_
                        (cong ( _+ lenU {s} w )
                              (len-ListU {m} {nε} {loc₂} (v List.∷ ts)))
                        (cong₂ _+_ (len-ListU {m} {nε} {loc₂} List.[])
                           (refl {x = lenU {s} w′})))
                   (refl {x = wlen {m} (v List.∷ ts) Nat.+ lenU {s} w
                            Nat.∸ lenU {s} w′ }))

  -- arithmetic: the equal left weights CANCEL (the left forest is the
  --   heavier one, which `★-min-bound` supplies), so a seq₁ pair's
  --   gap is the record value of the cancelled forest.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b ) ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤A
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤A)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the record a pair points at: the pool forest at the pair's
  --   (cancelled) weight, with the pair's OWN right trees.
  rw-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → Rec
  rw-rec w ts u₂ v₂ = ( fc (wlen {m} (w List.∷ ts))
                     , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) )
  rw-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rw-rec w ts u₂ v₂ MinGap.∈l pool
  rw-∈ w ts u₂ v₂ w≤
    = ∈-pr flist (pr tlist tlist) (fc G) ( tl a , tl b)
        (∈-flist G (∈-nums G nmax w≤))
        (∈-pr tlist tlist (tl a) (tl b)
           (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
           (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  -- the record IS admissible: the pair's own length field, cancelled,
  --   is exactly the admissibility inequality.
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  rw-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
            Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
    → rec-adm (rw-rec w ts u₂ v₂)
  rw-adm xs ys w ts u₂ v₂ eqd B≤ leN
    = subst (λ z → z Nat.≤ fc-l (fc G) Nat.+ lenU {s} (tl a))
        (sym (tl-eq b v₂ refl))
        (subst (λ z → b Nat.≤ z Nat.+ lenU {s} (tl a))
           (sym (fc-lt G (sem-of w ts) (≥1-of w ts)))
           (subst (λ z → b Nat.≤ G Nat.+ z) (sym (tl-eq a u₂ refl))
              (+-cancelˡ-≤ wsY b (G Nat.+ a)
                 (subst ( λ z → (wsY Nat.+ b) Nat.≤ z )
                    (trans (cong ( _+ lenU {s} u₂ )
                               (sym (trans (sym (+-comm G wsY))
                                     (trans (cong ( _+ wsY ) (sym eqd))
                                            (m∸n+n≡m {wsX} {wsY} B≤)))))
                           (+-assoc wsY G (lenU {s} u₂)))
                    leN))))
    where
    wsX = wlen {m} xs
    wsY = wlen {m} ys
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  -- the value of that record, in the pair's own numbers.
  rw-val : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → rec-val (rw-rec w ts u₂ v₂)
        ≡ ( ( wlen {m} xs Nat.∸ wlen {m} ys ) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
  rw-val xs ys w ts u₂ v₂ eqd
    = trans (cong₂ ( λ p q → (p Nat.+ q) Nat.∸ lenU {s} (tl b) )
               (fc-lt G (sem-of w ts) (≥1-of w ts)) (tl-eq a u₂ refl))
            (trans (cong ( λ z → (G Nat.+ a) Nat.∸ z ) (tl-eq b v₂ refl))
                   (sym (cong ( λ z → (z Nat.+ a) Nat.∸ b ) eqd)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂

  build : SR rec-val rec-adm pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = ★} {s} {loc} {anyTree ★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = ★} {s} {loc} {anyTree ★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁ family at a star pair: the pair's CANCELLED forest
    --   (MinGap `★-der-diff`) points at a pool record; within the
    --   scan that record's value IS the pair's gap, beyond the scan
    --   the pair beats even the seed value, which the winner is
    --   below. The cancellation direction (`★-min-bound`) feeds
    --   `cancel-gap`.
    fam1 : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
              Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ lenU {s} u₂ )
                      Nat.∸ ( wlen {m} ys Nat.+ lenU {s} v₂ ) )
    fam1 xs ys u₂ v₂ w ts eqd B≤ leN
      with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {s} u₂) (lenU {s} v₂) B≤)
                   (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                 Nat.∸ lenU {s} v₂ ) eqd)))
            (≤-trans
              (subst (numG wg Nat.≤_) seed-val
                 (≤-trans f₁ (best seedR seed∈ seed-adm)))
              (≤-trans
                (subst ( λ z → z Nat.≤ (wlen {m} (w List.∷ ts))
                                       Nat.∸ j )
                   (m+n∸n≡m b₀ j)
                   (∸-monoˡ-≤ j
                     (≤-trans (m≤n⇒m≤1+n (≤-refl {b₀ Nat.+ j}))
                        (≰⇒> ¬w≤))))
                (≤-trans
                  (∸-monoˡ-≤ j (m≤m+n (wlen {m} (w List.∷ ts))
                                    (lenU {s} u₂)))
                  (∸-monoʳ-≤ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
                     (len-MaxLen mj v₂)))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (trans (rw-val xs ys w ts u₂ v₂ eqd)
                   (sym (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {s} u₂) (lenU {s} v₂) B≤)))
            (≤-trans f₁ (best (rw-rec w ts u₂ v₂)
                          (rw-∈ w ts u₂ v₂ w≤)
                          (rw-adm xs ys w ts u₂ v₂ eqd B≤ leN)))
    fam1-sp : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( sp : ★ ⊢ ListU {m} {nε} {loc₂} xs
                 >ᵍ ListU {m} {nε} {loc₂} ys )
      → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
              Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ lenU {s} u₂ )
                      Nat.∸ ( wlen {m} ys Nat.+ lenU {s} v₂ ) )
    fam1-sp xs ys u₂ v₂ sp leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = fam1 xs ys u₂ v₂ w ts eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the
    --   node pair's own length field read through the embedding
    --   equations.
    inv2 : ( e e′ : U ★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node} (PairU {★} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node} (PairU {★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {★} {s} {loc} e u₂
                          , PairU {★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = ★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair: seq₁ over the star (the family above;
    --   lengths transported through the embedding equations) or seq₂
    --   (the right factor's own pair, bounded by ITS winner through
    --   the fold fact — or contradicted when `s` has no pairs). The
    --   split is on the DERIVATION: at a `●` the tree shapes do not
    --   determine the rule (a seq₂ pair may sit on two equal star
    --   forests, and inv-NRP-●ˢ covers exactly that case).
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {★} {s} {loc}
                {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys}
                {u₂} {v₂} sp)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (trans (flat-PairU-len {★} {s} {loc}
                            {ListU {m} {nε} {loc₂} xs} {u₂})
                          (cong₂ _+_ (len-ListU {m} {nε} {loc₂} xs) refl)))
              (sym (trans (flat-PairU-len {★} {s} {loc}
                            {ListU {m} {nε} {loc₂} ys} {v₂})
                          (cong₂ _+_ (len-ListU {m} {nε} {loc₂} ys) refl)))
              (ineqA eq-c
                 (fam1-sp xs ys u₂ v₂ sp
                    (subst₂ _≤_
                       (trans (flat-PairU-len {★} {s} {loc}
                                 {ListU {m} {nε} {loc₂} ys} {v₂})
                              (cong₂ _+_ (len-ListU {m} {nε} {loc₂} ys)
                                 refl))
                       (trans (flat-PairU-len {★} {s} {loc}
                                 {ListU {m} {nε} {loc₂} xs} {u₂})
                              (cong₂ _+_ (len-ListU {m} {nε} {loc₂} xs)
                                 refl))
                       le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                          f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2 rule READY FOR THE DISPATCH: the left is matched against
--   the BARE star shape and the body's pair-freeness decided by the
--   complete `rp?`; every other left is left to the other rules.
-- Used by: ●-goM-r0.
●-min-★-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks with rp? m
...   | no ¬rp = ●-min-★ m nε loc₂ loc ¬rp s ks
...   | yes rp = nothing
●-min-★-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a PADDED STAR `(m ★) ● r` (§6.2-bis) =====

-- Purpose: §6.2's record scan at the PADDED star left. The node is
--   `((m ★) ● r) ● s`: the body is pair-free (`¬ RP m` — the star
--   inversion is then `★-der-diff`/`★-min-bound` as in §6.2), the
--   padding `r` is BOUNDED (`bounds r`) and STAR-FREE (its tree
--   pairs are listed completely by `allPairs`/`dec-ᵍ`), and the right
--   factor is BOUNDED with KNOWN status (`bounds s`, `ks`).
--   The top seq₁ inversion of a node pair lands at `● r`, and THAT
--   node has TWO rules, so the family splits in two:
--   * seq₁ at `● r`: an ordered PAIR OF THE STAR with ARBITRARY
--     r-trees (seq₁ places no condition on the padding). This is
--     §6.2's family: `★-der-diff` still collapses it to ONE
--     non-empty forest ws, and the pair's gap is
--     (wlen ws + |ρ₁| + |u₂|) ∸ (|ρ₂| + |v₂|) — the r-trees only
--     SHIFT the value, and `MaxLen r` bounds that shift, so the
--     out-of-range forests beat the seed at
--     `nmax = minLen-body + maxLen r + maxLen s`;
--   * seq₂ at `● r`: EQUAL star trees (their weight cancels) and an
--     ORDERED PAIR OF `r` — a THIRD family the bare-star scan never
--     sees, with gap (|ρ₁| + |u₂|) ∸ (|ρ₂| + |v₂|). Its records are
--     r-pairs from the complete list, at every scanned right length.
-- One search over flagged records; the flag selects the constructed
--   node pair (empty right forest + arbitrary r-trees, or the
--   SHORTEST star tree on BOTH sides + an r derivation from the
--   record). Every admissible record builds a real node pair whose
--   gap IS the record value; every node pair points at the record of
--   its own data; the right factor's own status covers the seq₂
--   family at the top.
-- Used by: ●-min-★seq-go, ●-goM-r0.
-- Proof idea: as §6.2 — an exhaustive pool of records with a seed,
--   plus the two-branch inversion of the left `● r` node.
●-min-★seq : ( m : RE ) → ( nε : ε∉ m ) → ( loc₂ loc₃ loc : ℕ )
  → ( ¬rp : ¬ RP m ) → ( r : RE ) → ( sf : StarFree r )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( ( m * nε ` loc₂ ) ● r ` loc₃ ) ● s ` loc ) )
●-min-★seq m nε loc₂ loc₃ loc ¬rp r sf s ks
    with bounds r | bounds s
...   | inj₁ _ | _ = nothing
...   | _ | inj₁ _ = nothing
...   | inj₂ ( jr , ( _ , ( mr , _ ) ) )
      | inj₂ ( j , ( _ , ( mj , _ ) ) )
      with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
      = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  ★r : RE
  ★r = ★ ● r ` loc₃
  node : RE
  node = ★r ● s ` loc

  -- the body's minimum forest (the scan seed) and its weight, exactly
  --   as §6.2; the scan bound ADDS `maxLen r`: the arbitrary r-trees
  --   shift a seq₁ gap by at most that much.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ (jr Nat.+ j)

  -- the scan witnesses, as §6.2: a forest per scanned weight, a tree
  --   of `s` per scanned length; the r-trees come from the COMPLETE
  --   star-free list.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew
  rlist : List ( U r )
  rlist = allTrees r sf
  ∈-rlist : ( u : U r ) → u MinGap.∈l rlist
  ∈-rlist u = allTrees∈ r sf u
  rppool : List ( U r × U r )
  rppool = allPairs rlist
  ∈-rppool : ( u v : U r ) → ( u , v ) MinGap.∈l rppool
  ∈-rppool u v = allPairs∈ rlist (∈-rlist u) (∈-rlist v)

  -- the records. The flag picks the constructed pair: false = the
  --   seq₁-at-`● r` record (star-cons-nil forest on the left, EMPTY
  --   right forest, the r-trees and right trees carried); true = the
  --   seq₂-at-`● r` record (the SAME SHORTEST star tree both sides,
  --   weight cancelled, an ordered r-pair — its derivation lives IN
  --   the admissibility).
  Rec : Set
  Rec = Bool × ( Fc × ( ( U r × U r ) × ( U s × U s ) ) )
  rec-val : Rec → ℕ
  rec-val ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = (fc-l fg Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w))
        Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)
  rec-val ( true  , ( _  , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = (lenU {r} ρ₁ Nat.+ lenU {s} w)
        Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)
  rec-P : Rec → Set
  rec-P ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = lenU {r} ρ₂ Nat.+ lenU {s} w′
        Nat.≤ fc-l fg Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w)
  rec-P ( true  , ( _  , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = Σ[ d ∈ ( r ⊢ ρ₁ >ᵍ ρ₂ ) ]
        ( lenU {r} ρ₂ Nat.+ lenU {s} w′
            Nat.≤ lenU {r} ρ₁ Nat.+ lenU {s} w )
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
      with ( lenU {r} ρ₂ Nat.+ lenU {s} w′ ) Nat.≤?
           ( fc-l fg Nat.+ ( lenU {r} ρ₁ Nat.+ lenU {s} w ) )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le
  rec-P? ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
      with dec-ᵍ r sf ρ₁ ρ₂
  ...   | no ¬d = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with ( lenU {r} ρ₂ Nat.+ lenU {s} w′ ) Nat.≤?
                       ( lenU {r} ρ₁ Nat.+ lenU {s} w )
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ ( _ , le₁ ) → ¬le le₁ )
  blist : List Bool
  blist = false List.∷ true List.∷ List.[]
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr blist (pr flist (pr rppool (pr tlist tlist)))
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the length of a record pair projection: the node tree of a star
  --   forest carried through BOTH paddings (r and s).
  -- Used by: rec-nrp, rec-gap, famR/famA transports, min-q.
  len-sp : ( xs : List ( U m ) ) → ( ρ : U r ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {★r} {s} {loc}
             (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ) w)))
        ≡ wlen {m} xs Nat.+ (lenU {r} ρ Nat.+ lenU {s} w)
  len-sp xs ρ w
    = trans (flat-PairU-len {★r} {s} {loc}
               {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ} {w})
        (trans (cong ( _+ lenU {s} w )
          (trans (flat-PairU-len {★} {r} {loc₃}
                    {ListU {m} {nε} {loc₂} xs} {ρ})
                 (cong ( _+ lenU {r} ρ ) (len-ListU {m} {nε} {loc₂} xs))))
          (+-assoc (wlen {m} xs) (lenU {r} ρ) (lenU {s} w)))

  rec-nrp : ( rq : Rec ) → ( rec-P rq ) → NRP node
  rec-nrp ( false , ( ( v , ts ) , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = PairU {★r} {s} {loc}
        (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (v List.∷ ts)) ρ₁) w
      , ( PairU {★r} {s} {loc}
            (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} List.[]) ρ₂) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
              {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (v List.∷ ts)) ρ₁}
              {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} List.[]) ρ₂}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₁ {★} {r} {loc₃}
                 {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} {ρ₁} {ρ₂}
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ _≤_ (sym (len-sp List.[] ρ₂ w′))
              (sym (len-sp (v List.∷ ts) ρ₁ w)) ad ) )
  rec-nrp ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ( d₂ , ad )
    = PairU {★r} {s} {loc}
        (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₁)
        w
      , ( PairU {★r} {s} {loc}
            (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (vb List.∷ List.[]))
               ρ₂) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
              {PairU {★} {r} {loc₃}
                 (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₁}
              {PairU {★} {r} {loc₃}
                 (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₂}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {★} {r} {loc₃}
                 {ListU {m} {nε} {loc₂} (vb List.∷ List.[])}
                 {ListU {m} {nε} {loc₂} (vb List.∷ List.[])}
                 {ρ₁} {ρ₂} refl d₂)))
          , subst₂ _≤_ (sym (len-sp (vb List.∷ List.[]) ρ₂ w′))
              (sym (len-sp (vb List.∷ List.[]) ρ₁ w))
              (+-monoʳ-≤ (wlen {m} (vb List.∷ List.[])) ad) ) )
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap ( false , ( ( v , ts ) , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) ρ₁ w)
               (len-sp List.[] ρ₂ w′))
        (refl {x = (wlen {m} (v List.∷ ts)
                     Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w))
                  Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)})
  rec-gap ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = trans (cong₂ _∸_ (len-sp (vb List.∷ List.[]) ρ₁ w)
               (len-sp (vb List.∷ List.[]) ρ₂ w′))
        ([m+n]∸[m+o]≡n∸o (wlen {m} (vb List.∷ List.[]))
           (lenU {r} ρ₁ Nat.+ lenU {s} w) (lenU {r} ρ₂ Nat.+ lenU {s} w′))

  -- arithmetic: the equal left weights CANCEL (`★-min-bound` puts the
  --   left forest heavier), exactly as §6.2.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b ) ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤A
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤A)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the seed: a false-flagged record at the body's minimum forest,
  --   the SAME r-tree both sides (the padding difference cancels) and
  --   the right factor's minimum-length tree twice. Its value is b₀.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = false , ( fc zero , ( ( anyTree r , anyTree r )
                              , ( tl i , tl i ) ) )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
            false ( ( fc zero , ( ( anyTree r , anyTree r )
                                , ( tl i , tl i ) ) ) )
            ∈l-ˡ
            (∈-pr flist (pr rppool (pr tlist tlist))
               (fc zero) ( ( anyTree r , anyTree r ) , ( tl i , tl i ) )
               (∈-flist zero (z∈-nums nmax))
               (∈-pr rppool (pr tlist tlist)
                  ( anyTree r , anyTree r ) ( tl i , tl i )
                  (∈-rppool (anyTree r) (anyTree r))
                  (∈-pr tlist tlist (tl i) (tl i)
                     (∈-tlist i (∈-nums i j i≤j))
                     (∈-tlist i (∈-nums i j i≤j)))))
  seed-adm : rec-P seedR
  seed-adm = m≤n+m ( lenU {r} (anyTree r) Nat.+ lenU {s} (tl i) )
               (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]))
               ( lenU {r} (anyTree r) Nat.+ lenU {s} (tl i) )

  -- the record of the seq₁-at-`● r` branch: the pool forest at the
  --   pair's CANCELLED weight, the pair's OWN r-trees (they are in
  --   the complete list), the trees `tl` picks at the pair's own
  --   right lengths. As §6.2's rw-* family, with the r-trees carried.
  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
    → ( u₂ v₂ : U s ) → Rec
  rwA-rec w ts ρ₁ ρ₂ u₂ v₂
    = false , ( fc (wlen {m} (w List.∷ ts))
              , ( ( ρ₁ , ρ₂ ) , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
    → ( u₂ v₂ : U s ) → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rwA-rec w ts ρ₁ ρ₂ u₂ v₂ MinGap.∈l pool
  rwA-∈ w ts ρ₁ ρ₂ u₂ v₂ w≤
    = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
        false ( ( fc G , ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) ) ) )
        ∈l-ˡ
        (∈-pr flist (pr rppool (pr tlist tlist))
           (fc G) ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) )
           (∈-flist G (∈-nums G nmax w≤))
           (∈-pr rppool (pr tlist tlist)
              ( ρ₁ , ρ₂ ) ( tl a , tl b )
              (∈-rppool ρ₁ ρ₂)
              (∈-pr tlist tlist (tl a) (tl b)
                 (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
                 (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
            Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
    → rec-P (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
  rwA-adm xs ys w ts ρ₁ ρ₂ u₂ v₂ eqd B≤ leN
    = subst (λ z → (lenU {r} ρ₂ Nat.+ z)
               Nat.≤ fc-l (fc G) Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} (tl a)))
        (sym (tl-eq b v₂ refl))
        (subst (λ z → (lenU {r} ρ₂ Nat.+ b)
                   Nat.≤ z Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} (tl a)))
           (sym (fc-lt G (sem-of w ts) (≥1-of w ts)))
           (subst (λ z → (lenU {r} ρ₂ Nat.+ b)
                      Nat.≤ G Nat.+ (lenU {r} ρ₁ Nat.+ z))
              (sym (tl-eq a u₂ refl))
              (+-cancelˡ-≤ wsY (lenU {r} ρ₂ Nat.+ b)
                 (G Nat.+ (lenU {r} ρ₁ Nat.+ a))
                 (subst ( λ z → (wsY Nat.+ (lenU {r} ρ₂ Nat.+ b)) Nat.≤ z )
                    (trans (cong ( _+ (lenU {r} ρ₁ Nat.+ a) )
                               (sym (trans (sym (+-comm G wsY))
                                     (trans (cong ( _+ wsY ) (sym eqd))
                                            (m∸n+n≡m {wsX} {wsY} B≤)))))
                           (+-assoc wsY G (lenU {r} ρ₁ Nat.+ a)))
                    leN))))
    where
    wsX = wlen {m} xs
    wsY = wlen {m} ys
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-val : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → rec-val (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
        ≡ ( ( wlen {m} xs Nat.∸ wlen {m} ys )
              Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
            Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} v₂)
  rwA-val xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd
    = trans (cong₂ ( λ p q → (p Nat.+ (lenU {r} ρ₁ Nat.+ q))
                            Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} (tl b)) )
               (fc-lt G (sem-of w ts) (≥1-of w ts)) (tl-eq a u₂ refl))
            (trans (cong ( λ z → (G Nat.+ (lenU {r} ρ₁ Nat.+ a))
                              Nat.∸ (lenU {r} ρ₂ Nat.+ z) )
                       (tl-eq b v₂ refl))
                   (sym (cong ( λ z → (z Nat.+ (lenU {r} ρ₁ Nat.+ a))
                                     Nat.∸ (lenU {r} ρ₂ Nat.+ b) ) eqd)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂

  -- the record of the seq₂-at-`● r` branch: the pair's OWN r-pair and
  --   the trees at its own right lengths; the forest component is the
  --   seed's (never read — the flag drops it from the value).
  rwB-rec : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s ) → Rec
  rwB-rec ρ₁ ρ₂ u₂ v₂
    = true , ( fc zero , ( ( ρ₁ , ρ₂ )
                         , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
  rwB-∈ : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → rwB-rec ρ₁ ρ₂ u₂ v₂ MinGap.∈l pool
  rwB-∈ ρ₁ ρ₂ u₂ v₂
    = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
        true ( ( fc zero , ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) ) ) )
        (∈l-ʳ {y = false} ∈l-ˡ)
        (∈-pr flist (pr rppool (pr tlist tlist))
           (fc zero) ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) )
           (∈-flist zero (z∈-nums nmax))
           (∈-pr rppool (pr tlist tlist)
              ( ρ₁ , ρ₂ ) ( tl a , tl b )
              (∈-rppool ρ₁ ρ₂)
              (∈-pr tlist tlist (tl a) (tl b)
                 (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
                 (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwB-adm : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( d₂ : r ⊢ ρ₁ >ᵍ ρ₂ )
    → ( ws : ℕ )
    → ( leN : ( ws Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
            Nat.≤ ( ws Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
    → rec-P (rwB-rec ρ₁ ρ₂ u₂ v₂)
  rwB-adm ρ₁ ρ₂ u₂ v₂ d₂ ws leN
    = d₂ , (subst₂ (λ X Y → lenU {r} ρ₂ Nat.+ Y Nat.≤ lenU {r} ρ₁ Nat.+ X)
             (sym (tl-eq (lenU {s} u₂) u₂ refl))
             (sym (tl-eq (lenU {s} v₂) v₂ refl))
             (+-cancelˡ-≤ ws (lenU {r} ρ₂ Nat.+ lenU {s} v₂)
                (lenU {r} ρ₁ Nat.+ lenU {s} u₂) leN))
  rwB-val : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → rec-val (rwB-rec ρ₁ ρ₂ u₂ v₂)
        ≡ ( lenU {r} ρ₁ Nat.+ lenU {s} u₂ )
            Nat.∸ ( lenU {r} ρ₂ Nat.+ lenU {s} v₂ )
  rwB-val ρ₁ ρ₂ u₂ v₂
    = trans (cong₂ ( λ p q → (lenU {r} ρ₁ Nat.+ p)
                          Nat.∸ (lenU {r} ρ₂ Nat.+ q) )
               (tl-eq (lenU {s} u₂) u₂ refl) (tl-eq (lenU {s} v₂) v₂ refl))
        refl

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = ★r} {s} {loc} {anyTree ★r} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = ★r} {s} {loc} {anyTree ★r} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁-at-`● r` family: as §6.2's fam1 — the cancelled forest
    --   points at a pool record whose value IS the pair's gap
    --   (in-range), or the pair beats the seed (out of range, the
    --   r-trees and right trees together shift by at most jr + j).
    famA-core : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
      → ( u₂ v₂ : U s ) → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famA-core xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                            (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                            (lenU {r} ρ₂ Nat.+ lenU {s} v₂) B≤)
                   (cong ( λ z → (z Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂))
                                  Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
                         eqd)))
            (≤-trans
              (subst (numG wg Nat.≤_) seed-val
                 (≤-trans f₁ (best seedR seed∈ seed-adm)))
              (≤-trans
                (subst ( λ z → z Nat.≤ wlen {m} (w List.∷ ts)
                                       Nat.∸ (jr Nat.+ j) )
                   (m+n∸n≡m b₀ (jr Nat.+ j))
                   (∸-monoˡ-≤ (jr Nat.+ j)
                     (≤-trans (m≤n⇒m≤1+n (≤-refl {x = b₀ Nat.+ (jr Nat.+ j)}))
                        (≰⇒> ¬w≤))))
                (≤-trans
                  (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                    (+-mono-≤ (len-MaxLen mr ρ₂) (len-MaxLen mj v₂)))
                  (∸-monoˡ-≤ ( lenU {r} ρ₂ Nat.+ lenU {s} v₂ )
                     (m≤m+n (wlen {m} (w List.∷ ts))
                        ( lenU {r} ρ₁ Nat.+ lenU {s} u₂ ))))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (trans (rwA-val xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd)
                   (sym (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                              (lenU {r} ρ₂ Nat.+ lenU {s} v₂) B≤)))
            (≤-trans f₁
               (best (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
                 (rwA-∈ w ts ρ₁ ρ₂ u₂ v₂ w≤)
                 (rwA-adm xs ys w ts ρ₁ ρ₂ u₂ v₂ eqd B≤ leN)))

    famA : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( sp : ★ ⊢ ListU {m} {nε} {loc₂} xs
                 >ᵍ ListU {m} {nε} {loc₂} ys )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famA xs ys ρ₁ ρ₂ u₂ v₂ sp leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂-at-`● r` family: equal star trees cancel, the record
    --   carries the pair's OWN r-pair and right lengths, and its
    --   value is the gap exactly (no range condition — the forest
    --   component is never read).
    len-eq : ( xs xs′ : List ( U m ) )
      → ( eq : ListU {m} {nε} {loc₂} xs ≡ ListU {m} {nε} {loc₂} xs′ )
      → wlen {m} xs ≡ wlen {m} xs′
    len-eq xs xs′ eq
      = trans (sym (len-ListU {m} {nε} {loc₂} xs))
          (trans (cong (lenU {★}) eq) (len-ListU {m} {nε} {loc₂} xs′))
    famB : ( xs xs′ : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( eq : ListU {m} {nε} {loc₂} xs ≡ ListU {m} {nε} {loc₂} xs′ )
      → ( d₂ : r ⊢ ρ₁ >ᵍ ρ₂ )
      → ( leN : ( wlen {m} xs′ Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} xs′
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famB xs xs′ ρ₁ ρ₂ u₂ v₂ eq d₂ leN
      = subst (λ z → numG wg Nat.≤
                  ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                  Nat.∸ ( z Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) ) )
          (len-eq xs xs′ eq)
          (subst (numG wg Nat.≤_)
             (trans (rwB-val ρ₁ ρ₂ u₂ v₂)
                    (sym ([m+n]∸[m+o]≡n∸o (wlen {m} xs)
                       (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                       (lenU {r} ρ₂ Nat.+ lenU {s} v₂))))
             (≤-trans f₁
                (best (rwB-rec ρ₁ ρ₂ u₂ v₂)
                  (rwB-∈ ρ₁ ρ₂ u₂ v₂)
                  (rwB-adm ρ₁ ρ₂ u₂ v₂ d₂ (wlen {m} xs)
                    (subst (λ z → (z Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂))
                                Nat.≤
                                (wlen {m} xs
                                Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂)))
                       (sym (len-eq xs xs′ eq)) leN)))))

    -- the split at the left `● r` node: seq₁ carries the STAR pair
    --   (arbitrary r-trees), seq₂ the r-pair (equal star trees).
    famR : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( dR : ★r ⊢ PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ₁
                 >ᵍ PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} ys) ρ₂ )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famR xs ys ρ₁ ρ₂ u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {★} {r} {loc₃}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys}
            {ρ₁} {ρ₂} sp))
        leN
      = famA xs ys ρ₁ ρ₂ u₂ v₂ sp leN
    famR xs ys ρ₁ ρ₂ u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {★} {r} {loc₃}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} xs′}
            {ρ₁} {ρ₂} eq d₂))
        leN
      = famB xs xs′ ρ₁ ρ₂ u₂ v₂ eq d₂ leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`).
    inv2 : ( e e′ : U ★r ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {★r} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node}
                    (PairU {★r} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {★r} {s} {loc} e u₂
                          , PairU {★r} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = ★r} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {★r} {s} {loc} {e′} {v₂})
             (flat-PairU-len {★r} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famR` (which splits the left `● r` node),
    --   seq₂ is the right factor's own pair (its winner, or a
    --   contradiction at `inj₂ ¬rs`) — as §6.2.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
                {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ₁}
                {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} ys) ρ₂}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (sym (len-sp xs ρ₁ u₂))
                  (sym (len-sp ys ρ₂ v₂))
                  (ineqA eq-c
                    (famR xs ys ρ₁ ρ₂ u₂ v₂ dR
                      (subst₂ _≤_ (len-sp ys ρ₂ v₂)
                         (len-sp xs ρ₁ u₂) le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★r} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★r} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-bis rule READY FOR THE DISPATCH: the left is matched
--   against the PADDED-STAR shape; the body's pair-freeness, the
--   padding's star-freeness and both bounds are decided on the spot.
-- Used by: ●-goM-r0.
●-min-★seq-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★seq-go {s} {loc} ( ( m * nε ` loc₂ ) ● r ` loc₃ ) ks
    with rp? m | sf? r
...   | no ¬rp | yes sf = ●-min-★seq m nε loc₂ loc₃ loc ¬rp r sf s ks
...   | _      | _      = nothing
●-min-★seq-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a TRAILING STAR `X ● (m ★)` whose
--   spine `X` has NO related pair (§6.2-ter) =====

-- Purpose: the node is `(X ● (m ★)) ● s`: the star is the RIGHT
--   factor of the left spine — neither the whole left (§6.2) nor a
--   padded one (§6.2-bis). The left spine's pair status splits its
--   own derivations: `rp? X = no` makes the seq₁-at-`X ● ★` shape
--   impossible (its premise IS a pair of `X`), so EVERY related pair
--   of `X ● (m ★)` is a seq₂ over EQUAL spine trees and a star pair.
--   `★-der-diff` collapses that star pair to ONE non-empty forest
--   (as §6.2), and the equal spine cancels through `[m+n]∸[m+o]`:
--     records = (star forests) × (right trees at 0..maxLen s)
--     value   = (wlen ws + |u₂|) ∸ |v₂|
--   An out-of-range forest BEATS the seed: the record value is at
--   least `wlen ws ∸ maxLen s`, and §6.2's seed (the body's minimum
--   forest, value `b₀`) sits inside the range `b₀ + maxLen s`. The
--   seq₂ family at the top is the right's KNOWN status, as everywhere
--   at `●`.
-- SCOPE: BOUNDED right with KNOWN status, pair-free star body — and
--   a pair-free spine `X`. With a RELATED pair of `X` the seq₁
--   records at the spine carry TWO INDEPENDENT star forests (seq₁
--   places no condition on the right components), and the minimum
--   over PAIRS of forest lengths is exactly the pair-set question of
--   open item 1(b); the record scan does not reach it, so the rule
--   refuses that input. (This rule does NOT decide the padded-star
--   left at an unbounded right either: §6.2-bis requires a BOUNDED
--   right factor and only the zero-minimum rule `mgp-●-0ʳ` settles
--   such nodes when the right's own minimum is 0.)
-- Used by: ●-min-★tail-go, ●-goM-r0.
-- Proof idea: as §6.2: one exhaustive record pool with a seed, plus
--   the pair-status inversion of the left spine.
●-min-★tail : ( X : RE ) → ( ¬rpX : ¬ RP X ) → ( m : RE ) → ( nε : ε∉ m )
  → ( loc₂ loc₃ loc : ℕ ) → ( ¬rp : ¬ RP m )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ● s ` loc ) )
●-min-★tail X ¬rpX m nε loc₂ loc₃ loc ¬rp s ks with bounds s
...   | inj₁ _ = nothing
...   | inj₂ ( j , ( _ , ( mj , _ ) ) )
    with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
    = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  X★ : RE
  X★ = X ● ★ ` loc₃
  node : RE
  node = X★ ● s ` loc

  -- the body's minimum forest (the scan seed), exactly as §6.2; the
  --   scan bound only ADDS `maxLen s` — the spine trees cancel, there
  --   is no padding shift term.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ j

  -- the scan witnesses: a forest per scanned weight, a tree of `s`
  --   per scanned length (both as §6.2).
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew

  -- a spine tree for the constructed pairs — ANY tree of `X` works,
  --   the value does not read it (equal both sides).
  x₀ : U X
  x₀ = anyTree X

  -- the records: one non-empty star forest against the right trees.
  Rec : Set
  Rec = Fc × ( U s × U s )
  rec-val : Rec → ℕ
  rec-val ( fg , ( w , w′ ) )
    = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  rec-P : Rec → Set
  rec-P ( fg , ( w , w′ ) )
    = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? ( fg , ( w , w′ ) )
    with lenU {s} w′ Nat.≤? ( fc-l fg Nat.+ lenU {s} w )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr flist (pr tlist tlist)
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the length of a record pair projection: the node tree of a star
  --   forest over the fixed spine tree, through the right factor.
  -- Used by: rec-nrp, rec-gap, famA transports, min-q.
  len-sp : ( xs : List ( U m ) ) → ( x : U X ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {X★} {s} {loc}
             (PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)) w)))
        ≡ (lenU {X} x Nat.+ wlen {m} xs) Nat.+ lenU {s} w
  len-sp xs x w
    = trans (flat-PairU-len {X★} {s} {loc}
               {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)} {w})
        (cong ( λ p → p Nat.+ lenU {s} w )
           (trans (flat-PairU-len {X} {★} {loc₃}
                     {x} {ListU {m} {nε} {loc₂} xs})
                  (cong ( lenU {X} x Nat.+_ )
                     (len-ListU {m} {nε} {loc₂} xs))))

  -- the record admissibility, PADDED through the spine tree and the
  --   empty forest (the spine terms and the zero weight cancel).
  -- Used by: rec-nrp.
  sp-ad : ( A : ℕ ) → ( w w′ : U s )
    → ( lenU {s} w′ Nat.≤ A Nat.+ lenU {s} w )
    → ( ( lenU {X} x₀ Nat.+ wlen {m} List.[] ) Nat.+ lenU {s} w′ )
      Nat.≤ ( ( lenU {X} x₀ Nat.+ A ) Nat.+ lenU {s} w )
  sp-ad A w w′ ad
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (trans (cong ( lenU {X} x₀ Nat.+_ )
                 (sym (NatProperties.+-identityˡ (lenU {s} w′))))
           (sym (+-assoc (lenU {X} x₀) (wlen {m} List.[]) (lenU {s} w′))))
        (sym (+-assoc (lenU {X} x₀) A (lenU {s} w)))
        (+-mono-≤ ≤-refl ad)
  rec-nrp : ( rq : Rec ) → ( rec-P rq ) → NRP node
  rec-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃}
                 {x₀} {x₀} {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} refl
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (sym (len-sp List.[] x₀ w′))
              (sym (len-sp (v List.∷ ts) x₀ w))
              (sp-ad (wlen {m} (v List.∷ ts)) w w′ ad) ) )
  cancel-sp : ( A a b : ℕ )
    → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ ((lenU {X} x₀ Nat.+ 0) Nat.+ b)
      ≡ (A Nat.+ a) Nat.∸ b
  cancel-sp A a b
    = trans (cong ( λ z → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ z )
             (cong ( λ z → z Nat.+ b ) (+-identityʳ (lenU {X} x₀))))
        (trans (cong ( λ z → z Nat.∸ (lenU {X} x₀ Nat.+ b) )
                 (+-assoc (lenU {X} x₀) A a))
               ([m+n]∸[m+o]≡n∸o (lenU {X} x₀) (A Nat.+ a) b))
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) x₀ w) (len-sp List.[] x₀ w′))
        (cancel-sp (wlen {m} (v List.∷ ts)) (lenU {s} w) (lenU {s} w′))

  -- the seed: the body's minimum forest against the right factor's
  --   minimum-length tree TWICE (the right shift cancels). Its value
  --   is b₀ — same as §6.2.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = fc zero , ( tl i , tl i )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr flist (pr tlist tlist) (fc zero) ( tl i , tl i )
            (∈-flist zero (z∈-nums nmax))
            (∈-pr tlist tlist (tl i) (tl i)
               (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  seed-adm : rec-P seedR
  seed-adm = m≤n+m (lenU {s} (tl i)) (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]) ) (lenU {s} (tl i))

  -- the record of a node pair: the collapsed forest at its own
  --   weight, the trees `tl` picks at the pair's OWN right lengths.
  -- arithmetic: the equal left weights CANCEL (as §6.2-bis), and the
  --   collapsed star difference substitutes in.
  -- Used by: gap-sp.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b )
      ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the gap of a spine pair: the equal spine trees cancel through
  --   `[m+n]∸[m+o]`, the star pair collapses through `eqd`.
  gap-sp : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
            ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
        Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
      ≡ ( ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
          Nat.∸ lenU {s} v₂ )
  gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤
    = trans (cong ( λ z → (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂))
                      Nat.∸ (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)) )
               (sym eqx))
        (trans ([m+n]∸[m+o]≡n∸o (lenU {X} x)
                  (wlen {m} xs Nat.+ lenU {s} u₂)
                  (wlen {m} ys Nat.+ lenU {s} v₂))
               (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                          (lenU {s} u₂) (lenU {s} v₂) B≤)
                      (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                    Nat.∸ lenU {s} v₂ ) eqd)))

  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → Rec
  rwA-rec w ts u₂ v₂ = fc (wlen {m} (w List.∷ ts))
                       , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rwA-rec w ts u₂ v₂ MinGap.∈l pool
  rwA-∈ w ts u₂ v₂ w≤
    = ∈-pr flist (pr tlist tlist) (fc G) ( tl a , tl b )
        (∈-flist G (∈-nums G nmax w≤))
        (∈-pr tlist tlist (tl a) (tl b)
           (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
           (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-P (rwA-rec w ts u₂ v₂)
  rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (sym (tl-eq (lenU {s} v₂) v₂ refl))
        (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                 (sym (fc-lt G (sem-of w ts) (≥1-of w ts))))
           (cong ( fc-l (fc G) Nat.+_ )
              (sym (tl-eq (lenU {s} u₂) u₂ refl))))
        (subst ( λ z → lenU {s} v₂ Nat.≤ z Nat.+ lenU {s} u₂ ) eqd
           (ad-core xs ys u₂ v₂ B≤
              (subst ( λ z → (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂))
                           Nat.≤
                           (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂)) )
                 (sym eqx) leN)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    -- admissibility, read as the DEFICIT bound `v₂ ≤ (xs ∸ ys) + u₂`.
    ad-core : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( lenU {X} x Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
      → lenU {s} v₂ Nat.≤ (wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂
    ad-core xs ys u₂ v₂ B≤ leN
      = +-cancelˡ-≤ (wlen {m} ys) (lenU {s} v₂)
          ((wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂)
          (subst (λ z → (wlen {m} ys Nat.+ lenU {s} v₂) Nat.≤ z)
             (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                      (trans (sym (m∸n+n≡m B≤))
                         (+-comm (wlen {m} xs Nat.∸ wlen {m} ys)
                            (wlen {m} ys))))
                    (+-assoc (wlen {m} ys)
                       (wlen {m} xs Nat.∸ wlen {m} ys) (lenU {s} u₂)))
             (+-cancelˡ-≤ (lenU {X} x)
                (wlen {m} ys Nat.+ lenU {s} v₂)
                (wlen {m} xs Nat.+ lenU {s} u₂) leN))
  rwA-val : ( xs ys : List ( U m ) ) → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-val (rwA-rec w ts u₂ v₂)
        ≡ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
  rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx
    = trans rwL (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
    where
    rwL : rec-val (rwA-rec w ts u₂ v₂)
        ≡ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
    rwL
      = trans (cong₂ ( λ p q → (p Nat.+ q)
                          Nat.∸ lenU {s} (tl (lenU {s} v₂)) )
                 (fc-lt (wlen {m} (w List.∷ ts)) (sem-of w ts) (≥1-of w ts))
                 (tl-eq (lenU {s} u₂) u₂ refl))
          (cong ( (wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂) Nat.∸_ )
             (tl-eq (lenU {s} v₂) v₂ refl))

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁-at-the-top family, split at the left spine: seq₁ at
    --   `X ● ★` is refuted by ¬rpX; seq₂ carries the star pair,
    --   collapsed by `★-der-diff` into ONE forest — in range the
    --   record reproduces the gap, out of range the pair beats the
    --   seed (the forest weight dominates the right shift `j`).
    famA-core : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqx : lenU {X} x ≡ lenU {X} x′ )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA-core x x′ xs ys u₂ v₂ w ts eqx eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
            (≤-trans
              (≤-trans
                (subst (numG wg Nat.≤_) seed-val
                   (≤-trans f₁ (best seedR seed∈ seed-adm)))
                (≤-trans
                  (subst ( λ z → z Nat.≤ wlen {m} (w List.∷ ts) Nat.∸ j )
                     (m+n∸n≡m b₀ j)
                     (∸-monoˡ-≤ j
                       (≤-trans (m≤n⇒m≤1+n (≤-refl {x = b₀ Nat.+ j}))
                          (≰⇒> ¬w≤))))
                  (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                     (len-MaxLen mj v₂))))
              (∸-monoˡ-≤ (lenU {s} v₂)
                 (m≤m+n (wlen {m} (w List.∷ ts)) (lenU {s} u₂))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx)
            (≤-trans f₁
               (best (rwA-rec w ts u₂ v₂)
                 (rwA-∈ w ts u₂ v₂ w≤)
                 (rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx)))

    famA : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dR : X★ ⊢ PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)
                 >ᵍ PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys) )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA x y xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃} {x} {y}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} dX))
        leN
      = ⊥-elim (¬rpX ( x , ( y , dX ) ))
    famA x x′ xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃} {x} {x′}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} eq sp))
        leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core x x′ xs ys u₂ v₂ w ts (cong (lenU {X}) eq) eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`).
    inv2 : ( e e′ : U X★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {X★} {s} {loc} e u₂
                          , PairU {X★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = X★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {X★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {X★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famA` (which splits the left spine), seq₂
    --   is the right factor's own pair (its winner, or a
    --   contradiction at `inj₂ ¬rs`) — as §6.2.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
                {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)}
                {PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys)}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (trans (sym (+-assoc (lenU {X} x) (wlen {m} xs)
                              (lenU {s} u₂)))
                     (sym (len-sp xs x u₂)))
                  (trans (sym (+-assoc (lenU {X} y) (wlen {m} ys)
                              (lenU {s} v₂)))
                     (sym (len-sp ys y v₂)))
                  (ineqA eq-c
                    (famA x y xs ys u₂ v₂ dR
                      (subst₂ _≤_
                         (trans (len-sp ys y v₂)
                            (+-assoc (lenU {X} y) (wlen {m} ys)
                               (lenU {s} v₂)))
                         (trans (len-sp xs x u₂)
                            (+-assoc (lenU {X} x) (wlen {m} xs)
                               (lenU {s} u₂)))
                         le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-ter rule READY FOR THE DISPATCH: the left is matched
--   against the TRAILING-STAR shape; both pair-freenesses are decided
--   on the spot.
-- Used by: ●-goM-r0.
●-min-★tail-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★tail-go {s} {loc} ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ks
    with rp? X | rp? m
...   | no ¬rpX | no ¬rp = ●-min-★tail X ¬rpX m nε loc₂ loc₃ loc ¬rp s ks
...   | _       | _      = nothing
●-min-★tail-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a TRAILING STAR `X ● (m ★)` whose
--   spine `X` is STAR-FREE and HAS related pairs (§6.2-quater) =====

-- Purpose: the second open shape of §8 at a BOUNDED KNOWN right. The
--   node is `((X ● (m ★)) ● s)` and the spine `X` is star-free WITH
--   related pairs — exactly the input §6.2-ter refuses. seq₁ at
--   `X ● ★` now APPLIES, and its records carry an ordered pair (u, v)
--   of `X` and TWO INDEPENDENT star forests (seq₁ places no condition
--   on the right components):
--     records = (pairs of `X`) × (forests at 0..F)² × (right trees at 0..j)
--     value   = (|u| + A₁ + |x|) ∸ (|v| + A₂ + |y|)
--   The pair list is COMPLETE (`allTrees`/`allPairs` list every tree
--   and pair of a star-free regex, `dec-ᵍ` decides every pair — §6.3's
--   shape). A forest pair matters only through its DIFFERENCE: a pair
--   of forests at difference g DESCENDS by `dist-ub` over the star's
--   length description (`Sem-side (lenSL (m ★))` is a pump — the mon
--   period is positive because `ε ∉ m`) to a forest pair at the SAME
--   difference with the SMALLER weight at most the head bound `hb`,
--   and the record at the descended witnesses reproduces the pair's
--   gap EXACTLY. The difference is bounded: admissibility caps
--   `A₂ ∸ A₁` by `jX + j` (the pair's own length field), and an
--   `A₁ ∸ A₂` above
--     G = suc b₀ + (jX + j)
--   only ever BEATS the §6.2-ter seed (the body's minimum forest at
--   the right's minimum tree twice, value b₀) — so
--     F = hb + G
--   loses no gap, and it also covers §6.2-ter's range `b₀ + j`. The
--   seq₂ family at the spine (EQUAL spine, ONE collapsed forest,
--   `★-der-diff`) is §6.2-ter's pool verbatim; the seq₂ family at
--   the top is the right's KNOWN status, folded through `pick₁m` as
--   everywhere.
-- SCOPE: a STAR-FREE spine `X` WITH related pairs (the pair-free
--   spine is §6.2-ter, which the dispatch runs FIRST); a pair-free
--   star body `m`; a BOUNDED right with a KNOWN status. A
--   star-shaped spine keeps the item open — `dec-ᵍ` has no pair
--   decision there, so the pair list cannot even be enumerated.
-- Used by: ●-min-★spine-go, ●-goM-r0.
-- Proof idea: one exhaustive record pool (the pair-set family plus
--   §6.2-ter's collapsed-forest family) with §6.2-ter's seed; the
--   derivation split at the spine routes seq₁ records to the descent
--   (`famP`) and seq₂ records to §6.2-ter's `famA` argument verbatim.
●-min-★spine : ( X : RE ) → ( sfX : StarFree X ) → ( m : RE )
  → ( nε : ε∉ m ) → ( loc₂ loc₃ loc : ℕ ) → ( ¬rp : ¬ RP m )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ● s ` loc ) )
●-min-★spine X sfX m nε loc₂ loc₃ loc ¬rp s ks
    with bounds X | bounds s | Sem-side (lenSL (m * nε ` loc₂))
...   | inj₁ _ | _ | _ = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) ) | inj₁ _ | _ = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) )
          | inj₂ ( j , ( _ , ( mj , _ ) ) ) | nothing = nothing
...   | _ | _ | just (sdd-bdd _ _) = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) )
          | inj₂ ( j , ( _ , ( mj , _ ) ) )
          | just (sdd-pmp per ( p+ , cl ) hb hA) with minTree s
...       | ( i , ( sb , ( mi , esb ) ) )
          = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  X★ : RE
  X★ = X ● ★ ` loc₃
  node : RE
  node = X★ ● s ` loc

  -- the body's minimum forest (the seed's forest), exactly as §6.2.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))

  -- the scan bounds: `G` caps every forest difference a pair-set
  --   record can need, and `F = hb + G` covers the descended
  --   witnesses (smaller weight at most `hb`) plus the collapsed
  --   forests of §6.2-ter up to `b₀ + j` (anything larger beats the
  --   seed, see `bigF` and `bigG` below).
  G : ℕ
  G = suc b₀ Nat.+ (jX Nat.+ j)
  F : ℕ
  F = ((hb Nat.+ suc b₀) Nat.+ jX) Nat.+ j
  FG : hb Nat.+ G ≡ F
  FG = trans (sym (+-assoc hb (suc b₀) (jX Nat.+ j)))
             (sym (+-assoc (hb Nat.+ suc b₀) jX j))

  -- the scan witnesses. `fc` is §6.2-ter's NON-EMPTY forest witness
  --   (the seed and the collapsed seq₂ differences read it); `fw` is
  --   the pair-set witness — it also realizes the EMPTY forest
  --   (weight zero), which the pair-set records genuinely use.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)

  -- every forest of body trees denotes its own weight (the EMPTY one
  --   included — the pair-set records use it).
  -- Used by: famP (the descent inputs).
  sem-ofL : ( ts : List ( U m ) ) → Sem (lenSL ★) (wlen {m} ts)
  sem-ofL ts = subst (Sem (lenSL ★))
                 (len-ListU {m} {nε} {loc₂} ts)
                 (len∈ {★} (ListU {m} {nε} {loc₂} ts))
  fw : ( n : ℕ ) → List ( U m )
  fw zero = List.[]
  fw (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | ws , _ = ws
  fw-lt : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
    → wlen {m} (fw n) ≡ n
  fw-lt zero _ = refl
  fw-lt (suc n) p with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | ws , tot′ = sym (Tot-unique tot′ (Tot-wlen ws))

  -- a tree of `s` per scanned length, and a spine tree for the
  --   §6.2-ter records (the value does not read it, equal both sides).
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew
  x₀ : U X
  x₀ = anyTree X

  -- the length of a record pair projection through the spine
  --   (ARBITRARY spine tree and forest, as §6.2-ter's `len-sp`).
  -- Used by: recA-nrp, recB-nrp transports, famA in min-q.
  len-sp : ( xs : List ( U m ) ) → ( x : U X ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {X★} {s} {loc}
             (PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)) w)))
        ≡ (lenU {X} x Nat.+ wlen {m} xs) Nat.+ lenU {s} w
  len-sp xs x w
    = trans (flat-PairU-len {X★} {s} {loc}
               {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)} {w})
        (cong ( λ p → p Nat.+ lenU {s} w )
           (trans (flat-PairU-len {X} {★} {loc₃}
                     {x} {ListU {m} {nε} {loc₂} xs})
                  (cong ( lenU {X} x Nat.+_ )
                     (len-ListU {m} {nε} {loc₂} xs))))

  -- the §6.2-ter records verbatim: ONE non-empty collapsed forest
  --   against the empty forest over the fixed spine tree, against the
  --   right trees (the seq₂-at-the-spine family, `★-der-diff`).
  RecB : Set
  RecB = Fc × ( U s × U s )
  recB-val : RecB → ℕ
  recB-val ( fg , ( w , w′ ) )
    = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  recB-P : RecB → Set
  recB-P ( fg , ( w , w′ ) )
    = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  recB-P? : ( rq : RecB ) → Dec (recB-P rq)
  recB-P? ( fg , ( w , w′ ) )
    with lenU {s} w′ Nat.≤? ( fc-l fg Nat.+ lenU {s} w )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le

  -- the pair-set records: a spine PAIR (the derivation is data,
  --   decided by `dec-ᵍ`), two INDEPENDENT forests, and the right
  --   trees; P carries the spine pair plus the admissibility (the
  --   pair's own length field).
  RecA : Set
  RecA = Σ[ p ∈ ( U X × U X ) ]
           ( ( List (U m) × List (U m) ) × ( U s × U s ) )
  recA-val : RecA → ℕ
  recA-val ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
    = ( lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
        Nat.∸ ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′) )
  recA-P : RecA → Set
  recA-P ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
    = Σ[ d ∈ ( X ⊢ u >ᵍ v ) ]
        ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′)
            Nat.≤ lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
  recA-P? : ( r : RecA ) → Dec (recA-P r)
  recA-P? ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
      with dec-ᵍ X sfX u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′) )
                         Nat.≤? ( lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )

  -- the pair list is COMPLETE (`allTrees∈`/`allPairs∈` — §6.3).
  llist : List ( U X )
  llist = allTrees X sfX
  ppool : List ( U X × U X )
  ppool = allPairs llist
  ∈-ppool : ( u v : U X ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ X sfX u) (allTrees∈ X sfX v)
  flistB : List Fc
  flistB = List.map fc (nums F)
  ∈-flistB : ( n : ℕ ) → n MinGap.∈l nums F → fc n MinGap.∈l flistB
  ∈-flistB n n∈ = ∈l-map fc (nums F) n∈
  flistA : List ( List (U m) )
  flistA = List.[] List.∷ List.map fw (nums F)
  ∈-fw : ( n : ℕ ) → n MinGap.∈l nums F → fw n MinGap.∈l flistA
  ∈-fw n n∈ = ∈l-ʳ (∈l-map fw (nums F) n∈)
  z∈-flistA : List.[] {A = U m} MinGap.∈l flistA
  z∈-flistA = ∈l-ˡ
  tlist : List (U s)
  tlist = List.map tl (nums j)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈
  poolB : List RecB
  poolB = pr flistB (pr tlist tlist)
  poolA : List RecA
  poolA = pr ppool (pr (pr flistA flistA) (pr tlist tlist))

  -- the combined pool: §6.2-ter's records FIRST (the seed is one of
  --   them), then the pair-set records.
  Rec : Set
  Rec = RecB ⊎ RecA
  rec-val : Rec → ℕ
  rec-val (inj₁ rq) = recB-val rq
  rec-val (inj₂ rq) = recA-val rq
  rec-P : Rec → Set
  rec-P (inj₁ rq) = recB-P rq
  rec-P (inj₂ rq) = recA-P rq
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? (inj₁ rq) with recB-P? rq
  ...   | yes ad = yes ad
  ...   | no ¬ad = no ¬ad
  rec-P? (inj₂ rq) with recA-P? rq
  ...   | yes ad = yes ad
  ...   | no ¬ad = no ¬ad
  pool : List Rec
  pool = List.map inj₁ poolB List.++ List.map inj₂ poolA

  -- the seed: §6.2-ter's record — the body's minimum forest against
  --   the right's minimum tree TWICE (the right shift cancels, value
  --   b₀). The pool winner is bounded by it, and both out-of-range
  --   cases (`bigF`, `bigG`) are measured against it.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedB : RecB
  seedB = fc zero , ( tl i , tl i )
  seedR : Rec
  seedR = inj₁ seedB
  seedB∈ : seedB MinGap.∈l poolB
  seedB∈ = ∈-pr flistB (pr tlist tlist) (fc zero) ( tl i , tl i )
             (∈-flistB zero (z∈-nums F))
             (∈-pr tlist tlist (tl i) (tl i)
                (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  seed∈ : seedR MinGap.∈l pool
  seed∈ = MinGap.∈l-++ˡ (List.map inj₁ poolB) (List.map inj₂ poolA)
            (∈l-map inj₁ poolB seedB∈)
  seed-adm : rec-P seedR
  seed-adm = m≤n+m (lenU {s} (tl i)) (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]) ) (lenU {s} (tl i))

  -- the ordered pair a §6.2-ter record builds (spine tree, collapsed
  --   forest against the empty one, `star-cons-nil`), verbatim.
  sp-ad : ( A : ℕ ) → ( w w′ : U s )
    → ( lenU {s} w′ Nat.≤ A Nat.+ lenU {s} w )
    → ( ( lenU {X} x₀ Nat.+ wlen {m} List.[] ) Nat.+ lenU {s} w′ )
      Nat.≤ ( ( lenU {X} x₀ Nat.+ A ) Nat.+ lenU {s} w )
  sp-ad A w w′ ad
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (trans (cong ( lenU {X} x₀ Nat.+_ )
                 (sym (NatProperties.+-identityˡ (lenU {s} w′))))
           (sym (+-assoc (lenU {X} x₀) (wlen {m} List.[]) (lenU {s} w′))))
        (sym (+-assoc (lenU {X} x₀) A (lenU {s} w)))
        (+-mono-≤ ≤-refl ad)
  recB-nrp : ( rq : RecB ) → ( recB-P rq ) → NRP node
  recB-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃}
                 {x₀} {x₀} {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} refl
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (sym (len-sp List.[] x₀ w′))
              (sym (len-sp (v List.∷ ts) x₀ w))
              (sp-ad (wlen {m} (v List.∷ ts)) w w′ ad) ) )
  cancel-sp : ( A a b : ℕ )
    → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ ((lenU {X} x₀ Nat.+ 0) Nat.+ b)
      ≡ (A Nat.+ a) Nat.∸ b
  cancel-sp A a b
    = trans (cong ( λ z → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ z )
             (cong ( λ z → z Nat.+ b ) (+-identityʳ (lenU {X} x₀))))
        (trans (cong ( λ z → z Nat.∸ (lenU {X} x₀ Nat.+ b) )
                 (+-assoc (lenU {X} x₀) A a))
               ([m+n]∸[m+o]≡n∸o (lenU {X} x₀) (A Nat.+ a) b))
  recB-gap : ( rq : RecB ) → ( ad : recB-P rq )
    → keyN {node} (recB-nrp rq ad) ≡ recB-val rq
  recB-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) x₀ w) (len-sp List.[] x₀ w′))
        (cancel-sp (wlen {m} (v List.∷ ts)) (lenU {s} w) (lenU {s} w′))

  -- the ordered pair a pair-set record builds (seq₁ at the top, seq₁
  --   at the spine — no condition on the forests or the right trees).
  recA-nrp : ( r : RecA ) → recA-P r → NRP node
  recA-nrp ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) ) ( d , le )
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} u (ListU {m} {nε} {loc₂} xs)) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} v (ListU {m} {nε} {loc₂} ys)) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} u (ListU {m} {nε} {loc₂} xs)}
              {PairU {X} {★} {loc₃} v (ListU {m} {nε} {loc₂} ys)}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃}
                  {u} {v} {ListU {m} {nε} {loc₂} xs}
                  {ListU {m} {nε} {loc₂} ys} d)))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (trans (sym (+-assoc (lenU {X} v) (wlen {m} ys)
                             (lenU {s} w′)))
                 (sym (len-sp ys v w′)))
              (trans (sym (+-assoc (lenU {X} u) (wlen {m} xs)
                             (lenU {s} w)))
                 (sym (len-sp xs u w)))
              le ) )
  recA-gap : ( r : RecA ) → ( ad : recA-P r )
    → keyN {node} (recA-nrp r ad) ≡ recA-val r
  recA-gap ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (trans (len-sp xs u w) (+-assoc (lenU {X} u) (wlen {m} xs)
                                              (lenU {s} w)))
              (trans (len-sp ys v w′) (+-assoc (lenU {X} v) (wlen {m} ys)
                                              (lenU {s} w′))))
             refl

  rec-nrp : ( rq : Rec ) → rec-P rq → NRP node
  rec-nrp (inj₁ rq) ad = recB-nrp rq ad
  rec-nrp (inj₂ rq) ad = recA-nrp rq ad
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap (inj₁ rq) ad = recB-gap rq ad
  rec-gap (inj₂ rq) ad = recA-gap rq ad

  -- the collapsed-forest record of a spine pair at its own weight and
  --   lengths — §6.2-ter's `rwA-*` verbatim, with the pool bound `F`
  --   in place of `nmax`.
  gap-sp : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
            ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
        Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
      ≡ ( ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
          Nat.∸ lenU {s} v₂ )
  gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤
    = trans (cong ( λ z → (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂))
                      Nat.∸ (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)) )
               (sym eqx))
        (trans ([m+n]∸[m+o]≡n∸o (lenU {X} x)
                  (wlen {m} xs Nat.+ lenU {s} u₂)
                  (wlen {m} ys Nat.+ lenU {s} v₂))
               (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                          (lenU {s} u₂) (lenU {s} v₂) B≤)
                      (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                    Nat.∸ lenU {s} v₂ ) eqd)))
    where
    cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
      → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b )
        ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
    cancel-gap A B a b B≤
      = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
          ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
      where
      E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
      E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤)))
          (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
                 (+-assoc B ( A Nat.∸ B ) a))
  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → RecB
  rwA-rec w ts u₂ v₂ = fc (wlen {m} (w List.∷ ts))
                       , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ F )
    → inj₁ (rwA-rec w ts u₂ v₂) MinGap.∈l pool
  rwA-∈ w ts u₂ v₂ w≤
    = MinGap.∈l-++ˡ (List.map inj₁ poolB) (List.map inj₂ poolA)
        (∈l-map inj₁ poolB
          (∈-pr flistB (pr tlist tlist) (fc Gw) ( tl a , tl b )
           (∈-flistB Gw (∈-nums Gw F w≤))
           (∈-pr tlist tlist (tl a) (tl b)
              (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
              (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    Gw : ℕ
    Gw = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → recB-P (rwA-rec w ts u₂ v₂)
  rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (sym (tl-eq (lenU {s} v₂) v₂ refl))
        (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                 (sym (fc-lt Wg (sem-of w ts) (≥1-of w ts))))
           (cong ( fc-l (fc Wg) Nat.+_ )
              (sym (tl-eq (lenU {s} u₂) u₂ refl))))
        (subst ( λ z → lenU {s} v₂ Nat.≤ z Nat.+ lenU {s} u₂ ) eqd
           (ad-core xs ys u₂ v₂ B≤
              (subst ( λ z → (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂))
                           Nat.≤
                           (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂)) )
                  (sym eqx) leN)))
    where
    Wg : ℕ
    Wg = wlen {m} (w List.∷ ts)
    -- admissibility, read as the DEFICIT bound `v₂ ≤ (xs ∸ ys) + u₂`.
    ad-core : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( lenU {X} x Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
      → lenU {s} v₂ Nat.≤ (wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂
    ad-core xs ys u₂ v₂ B≤ leN
      = +-cancelˡ-≤ (wlen {m} ys) (lenU {s} v₂)
          ((wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂)
          (subst (λ z → (wlen {m} ys Nat.+ lenU {s} v₂) Nat.≤ z)
             (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                      (trans (sym (m∸n+n≡m B≤))
                         (+-comm (wlen {m} xs Nat.∸ wlen {m} ys)
                            (wlen {m} ys))))
                    (+-assoc (wlen {m} ys)
                       (wlen {m} xs Nat.∸ wlen {m} ys) (lenU {s} u₂)))
             (+-cancelˡ-≤ (lenU {X} x)
                (wlen {m} ys Nat.+ lenU {s} v₂)
                (wlen {m} xs Nat.+ lenU {s} u₂) leN))
  rwA-val : ( xs ys : List ( U m ) ) → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-val (inj₁ (rwA-rec w ts u₂ v₂))
        ≡ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
  rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx
    = trans rwL (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
    where
    rwL : rec-val (inj₁ (rwA-rec w ts u₂ v₂))
        ≡ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
    rwL
      = trans (cong₂ ( λ p q → (p Nat.+ q)
                          Nat.∸ lenU {s} (tl (lenU {s} v₂)) )
                 (fc-lt (wlen {m} (w List.∷ ts)) (sem-of w ts) (≥1-of w ts))
                 (tl-eq (lenU {s} u₂) u₂ refl))
           (cong ( (wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂) Nat.∸_ )
              (tl-eq (lenU {s} v₂) v₂ refl))

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                          eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the two out-of-range comparisons, against the seed: a collapsed
    --   forest above `F` costs at least `b₀` MORE than the seed (its
    --   weight survives the right shift `j`), and a pair-set forest
    --   difference above `G` does the same through `jX + j`.
    bigF : ( W : ℕ ) → suc F Nat.≤ W → b₀ Nat.≤ W Nat.∸ j
    bigF W W≥ = ≤-trans b₀F (∸-monoˡ-≤ j ≤F)
      where
      ≤F : F Nat.≤ W
      ≤F = ≤-trans (m≤n⇒m≤1+n (≤-refl {F})) W≥
      b₀F : b₀ Nat.≤ F Nat.∸ j
      b₀F = subst ( λ z → b₀ Nat.≤ z )
              (sym (m+n∸n≡m ((hb Nat.+ suc b₀) Nat.+ jX) j))
              (≤-trans (m≤n⇒m≤1+n (≤-refl {b₀}))
                 (≤-trans (m≤n+m (suc b₀) hb) (m≤m+n (hb Nat.+ suc b₀) jX)))
    bigG : ( W : ℕ ) → suc G Nat.≤ W → b₀ Nat.≤ W Nat.∸ (jX Nat.+ j)
    bigG W W≥ = ≤-trans b₀G (∸-monoˡ-≤ (jX Nat.+ j) ≤G)
      where
      ≤G : G Nat.≤ W
      ≤G = ≤-trans (m≤n⇒m≤1+n (≤-refl {G})) W≥
      b₀G : b₀ Nat.≤ G Nat.∸ (jX Nat.+ j)
      b₀G = subst ( λ z → b₀ Nat.≤ z )
              (sym (m+n∸n≡m (suc b₀) (jX Nat.+ j)))
              (m≤n⇒m≤1+n (≤-refl {b₀}))

    -- the seq₂-at-the-spine family, §6.2-ter's argument verbatim
    --   with the wider scan bound: in range the collapsed-forest
    --   record reproduces the gap, out of range the pair beats the
    --   seed (`bigF` — the forest weight dominates the right
    --   shift `j`).
    famA-core : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqx : lenU {X} x ≡ lenU {X} x′ )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA-core x x′ xs ys u₂ v₂ w ts eqx eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? F
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
            (≤-trans
              (≤-trans
                (subst (numG wg Nat.≤_) seed-val
                   (≤-trans f₁ (best seedR seed∈ seed-adm)))
                (bigF (wlen {m} (w List.∷ ts)) (≰⇒> ¬w≤)))
              (≤-trans (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                         (len-MaxLen mj v₂))
                       (∸-monoˡ-≤ (lenU {s} v₂)
                          (m≤m+n (wlen {m} (w List.∷ ts))
                             (lenU {s} u₂)))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx)
            (≤-trans f₁
               (best (inj₁ (rwA-rec w ts u₂ v₂))
                 (rwA-∈ w ts u₂ v₂ w≤)
                 (rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx)))

    -- arithmetic: the two summands of a monus argument may be swapped.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    -- the shared rearrangement: the common addend `n` moves INSIDE,
    --   to the left of the difference summand.
    -- Used by: nf₁, nf₂.
    eqA : ( a b c n : ℕ )
      → ( ( a Nat.+ b ) Nat.+ c ) Nat.+ n
        ≡ a Nat.+ ( ( n Nat.+ c ) Nat.+ b )
    eqA a b c n
      = trans (cong ( λ z → z Nat.+ n ) (+-assoc a b c))
          (trans (+-assoc a (b Nat.+ c) n)
             (cong ( a Nat.+_ )
                (trans (trans (+-assoc b c n) (swp b c n))
                   (trans (cong ( c Nat.+_ ) (+-comm b n))
                      (trans (sym (+-assoc c n b))
                         (cong ( λ z → z Nat.+ b ) (+-comm c n)))))))
    -- shifting BOTH forest weights of a record by the same amount
    --   preserves its value (the difference is what survives); the
    --   difference sits on the RIGHT (`valS`) or the LEFT (`valS2`).
    valS : ( lx ly u v g s : ℕ )
      → ( lx Nat.+ (s Nat.+ u) ) Nat.∸ ( ly Nat.+ ((s Nat.+ g) Nat.+ v) )
        ≡ ( lx Nat.+ u ) Nat.∸ ( ly Nat.+ (g Nat.+ v) )
    valS lx ly u v g s
      = trans (cong₂ ( Nat._∸_ ) (swp lx s u)
                (trans (cong ( ly Nat.+_ ) (+-assoc s g v))
                       (swp ly s (g Nat.+ v))))
                ([m+n]∸[m+o]≡n∸o s (lx Nat.+ u) (ly Nat.+ (g Nat.+ v)))
    valS2 : ( lx ly u v g s : ℕ )
      → ( lx Nat.+ ((s Nat.+ g) Nat.+ u) ) Nat.∸ ( ly Nat.+ (s Nat.+ v) )
        ≡ ( lx Nat.+ (g Nat.+ u) ) Nat.∸ ( ly Nat.+ v )
    valS2 lx ly u v g s
      = trans (cong₂ ( Nat._∸_ )
                (trans (cong ( lx Nat.+_ ) (+-assoc s g u))
                       (swp lx s (g Nat.+ u)))
                (swp ly s v))
                ([m+n]∸[m+o]≡n∸o s (lx Nat.+ (g Nat.+ u)) (ly Nat.+ v))

    -- the pair of forests the pair-set record is built FROM at index
    --   pair (aL, aR), against the pair's own right lengths.
    recP2 : ( x y : U X ) → ( aL aR : ℕ ) → ( u₂ v₂ : U s ) → RecA
    recP2 x y aL aR u₂ v₂
      = ( ( x , y ) , ( ( fw aL , fw aR )
                      , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
    recP2∈ : ( x y : U X ) → ( aL aR : ℕ ) → ( u₂ v₂ : U s )
      → aL MinGap.∈l nums F → aR MinGap.∈l nums F
      → inj₂ (recP2 x y aL aR u₂ v₂) MinGap.∈l pool
    recP2∈ x y aL aR u₂ v₂ aL∈ aR∈
      = MinGap.∈l-++ʳ (List.map inj₁ poolB) (List.map inj₂ poolA)
          (∈l-map inj₂ poolA
            (∈-pr ppool (pr (pr flistA flistA) (pr tlist tlist))
               ( x , y )
               ( ( fw aL , fw aR )
               , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) )
               (∈-ppool x y)
               (∈-pr (pr flistA flistA) (pr tlist tlist)
                  ( fw aL , fw aR ) ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
                  (∈-pr flistA flistA (fw aL) (fw aR)
                     (∈-fw aL aL∈) (∈-fw aR aR∈))
                  (∈-pr tlist tlist (tl (lenU {s} u₂)) (tl (lenU {s} v₂))
                     (∈-tlist (lenU {s} u₂)
                        (∈-nums (lenU {s} u₂) j (len-MaxLen mj u₂)))
                     (∈-tlist (lenU {s} v₂)
                        (∈-nums (lenU {s} v₂) j (len-MaxLen mj v₂)))))))

    -- an admissible difference never exceeds the opposite span.
    -- Used by: famP (the descent bound).
    ∸-cross : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a
            → b Nat.∸ a Nat.≤ m Nat.∸ n
    ∸-cross n m a b le with b Nat.≤? a
    ...   | yes b≤a = subst ( λ z → z Nat.≤ m Nat.∸ n )
                      (sym (m≤n⇒m∸n≡0 b≤a)) z≤n
    ...   | no ¬b≤a
        = subst ( λ z → z Nat.≤ m Nat.∸ n ) (m+n∸n≡m δ n)
            (∸-monoˡ-≤ n
               (subst ( λ z → z Nat.≤ m ) (sym (+-comm δ n)) step3))
      where
      δ : ℕ
      δ = b Nat.∸ a
      a≤b : a Nat.≤ b
      a≤b = <⇒≤ (≰⇒> ¬b≤a)
      eqδ : a Nat.+ δ ≡ b
      eqδ = trans (+-comm a δ) (m∸n+n≡m a≤b)
      step1 : n Nat.+ (a Nat.+ δ) Nat.≤ m Nat.+ a
      step1 = subst ( λ z → n Nat.+ z Nat.≤ m Nat.+ a ) (sym eqδ) le
      step2 : (a Nat.+ n) Nat.+ δ Nat.≤ a Nat.+ m
      step2 = subst₂ ( λ P Q → P Nat.≤ Q )
                (sym (trans (cong ( λ w → w Nat.+ δ ) (+-comm a n))
                            (+-assoc n a δ)))
                (+-comm m a) step1
      step3 : n Nat.+ δ Nat.≤ m
      step3 = +-cancelˡ-≤ a (n Nat.+ δ) m
                (subst ( λ z → z Nat.≤ a Nat.+ m ) (+-assoc a n δ) step2)

    -- CASE 1: the RIGHT forest is the larger one. Its difference is
    --   capped by `jX + j` (`∸-cross` on the pair's length field), so
    --   the descended witnesses are inside the scan range.
    famP₁ : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → ( x≤y : wlen {m} xs Nat.≤ wlen {m} ys )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP₁ x y xs ys u₂ v₂ dX leN x≤y
      with dist-ub (lenSL ★) per p+ cl hb hA
          (wlen {m} ys Nat.∸ wlen {m} xs) (wlen {m} xs) (sem-ofL xs)
          (subst (Sem (lenSL ★))
             (sym (trans (+-comm (wlen {m} xs)
                        (wlen {m} ys Nat.∸ wlen {m} xs))
                    (m∸n+n≡m x≤y)))
             (sem-ofL ys))
    ...   | ( n′ , ( nm , ( ng , n≤hb ) ) )
          = subst ( numG wg Nat.≤_ ) (valP₁ n′ nm ng)
              (≤-trans f₁
                 (best (inj₂ (recP2 x y n′ (n′ Nat.+ g₁) u₂ v₂))
                    (recP2∈ x y n′ (n′ Nat.+ g₁) u₂ v₂ n′∈ n′g∈)
                    (dX , adP₁ n′ nm ng)))
      where
      g₁ : ℕ
      g₁ = wlen {m} ys Nat.∸ wlen {m} xs
      eqW₁ : wlen {m} xs Nat.+ g₁ ≡ wlen {m} ys
      eqW₁ = trans (+-comm (wlen {m} xs) g₁) (m∸n+n≡m x≤y)
      semR₁ : Sem (lenSL ★) (wlen {m} xs Nat.+ g₁)
      semR₁ = subst (Sem (lenSL ★)) (sym eqW₁) (sem-ofL ys)
      assoc₁ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
             Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      assoc₁ = subst₂ ( λ P Q → P Nat.≤ Q )
                 (sym (trans (+-assoc (lenU {X} y) (lenU {s} v₂)
                                 (wlen {m} ys))
                        (cong ( lenU {X} y Nat.+_ )
                          (+-comm (lenU {s} v₂) (wlen {m} ys)))))
                 (sym (trans (+-assoc (lenU {X} x) (lenU {s} u₂)
                                 (wlen {m} xs))
                        (cong ( lenU {X} x Nat.+_ )
                          (+-comm (lenU {s} u₂) (wlen {m} xs)))))
                 leN
      g₁≤ : g₁ Nat.≤ jX Nat.+ j
      g₁≤ = ≤-trans
              (∸-cross (lenU {X} y Nat.+ lenU {s} v₂)
                 (lenU {X} x Nat.+ lenU {s} u₂)
                 (wlen {m} xs) (wlen {m} ys) assoc₁)
              (≤-trans (m∸n≤m (lenU {X} x Nat.+ lenU {s} u₂)
                          (lenU {X} y Nat.+ lenU {s} v₂))
                       (+-mono-≤ (len-MaxLen MX x) (len-MaxLen mj u₂)))
      n′∈ : n′ MinGap.∈l nums F
      n′∈ = ∈-nums n′ F
              (≤-trans n≤hb (≤-trans (m≤m+n hb G)
                 (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl)))
      n′g∈ : (n′ Nat.+ g₁) MinGap.∈l nums F
      n′g∈ = ∈-nums (n′ Nat.+ g₁) F
               (≤-trans (+-mono-≤ n≤hb g₁≤)
                  (subst ( λ z → hb Nat.+ (jX Nat.+ j) Nat.≤ z ) FG
                     (+-monoʳ-≤ hb
                        (m≤n+m (jX Nat.+ j) (suc b₀)))))
      -- strip the common `wlen xs` from the rearranged length field
      --   (after substituting `wlen ys ≡ wlen xs + g₁`).
      eqL₁ : wlen {m} xs
              Nat.+ ( ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁ )
             ≡ ( lenU {X} y Nat.+ lenU {s} v₂ )
                 Nat.+ ( wlen {m} xs Nat.+ g₁ )
      eqL₁ = trans (sym (+-assoc (wlen {m} xs)
                     (lenU {X} y Nat.+ lenU {s} v₂) g₁))
               (trans (cong ( λ z → z Nat.+ g₁ )
                        (+-comm (wlen {m} xs)
                           (lenU {X} y Nat.+ lenU {s} v₂)))
                      (+-assoc ( lenU {X} y Nat.+ lenU {s} v₂ )
                         (wlen {m} xs) g₁))
      eqR₁ : wlen {m} xs Nat.+ ( lenU {X} x Nat.+ lenU {s} u₂ )
           ≡ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      eqR₁ = +-comm (wlen {m} xs) ( lenU {X} x Nat.+ lenU {s} u₂ )
      core₁ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁
            Nat.≤ lenU {X} x Nat.+ lenU {s} u₂
      core₁ = +-cancelˡ-≤ (wlen {m} xs)
                ( ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁ )
                ( lenU {X} x Nat.+ lenU {s} u₂ )
                (subst₂ ( λ P Q → P Nat.≤ Q )
                   (trans (cong ( λ z → ( lenU {X} y Nat.+ lenU {s} v₂ )
                                          Nat.+ z )
                              (sym eqW₁))
                          (sym eqL₁))
                   (sym eqR₁)
                   assoc₁)
      nf₁ : ( n : ℕ )
        → lenU {X} y Nat.+ ((n Nat.+ g₁) Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (n Nat.+ lenU {s} u₂)
      nf₁ n
        = subst₂ ( λ P Q → P Nat.≤ Q )
            (eqA (lenU {X} y) (lenU {s} v₂) g₁ n)
            (trans (+-assoc (lenU {X} x) (lenU {s} u₂) n)
               (cong ( lenU {X} x Nat.+_ )
                  (+-comm (lenU {s} u₂) n)))
            (+-monoˡ-≤ n core₁)
      adP₁ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₁) )
        → lenU {X} y Nat.+ (wlen {m} (fw (n Nat.+ g₁))
                            Nat.+ lenU {s} (tl (lenU {s} v₂)))
          Nat.≤ lenU {X} x Nat.+ (wlen {m} (fw n)
                                  Nat.+ lenU {s} (tl (lenU {s} u₂)))
      adP₁ n p q
        = subst₂ ( λ P Q → lenU {X} y Nat.+ P Nat.≤ lenU {X} x Nat.+ Q )
            (sym (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₁) q)
                            (tl-eq (lenU {s} v₂) v₂ refl)))
            (sym (cong₂ ( Nat._+_ ) (fw-lt n p)
                            (tl-eq (lenU {s} u₂) u₂ refl)))
            (nf₁ n)
      valP₁ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₁) )
        → recA-val (recP2 x y n (n Nat.+ g₁) u₂ v₂)
            ≡ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
      valP₁ n p q
        = trans (trans
              (cong₂ ( Nat._∸_ )
                (cong ( lenU {X} x Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt n p)
                     (tl-eq (lenU {s} u₂) u₂ refl)))
                (cong ( lenU {X} y Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₁) q)
                     (tl-eq (lenU {s} v₂) v₂ refl))))
              (valS (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                 (lenU {s} v₂) g₁ n))
            (trans (sym (valS (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                          (lenU {s} v₂) g₁ (wlen {m} xs)))
                   (cong₂ ( Nat._∸_ ) refl
                     (cong ( lenU {X} y Nat.+_ )
                       (cong ( λ z → z Nat.+ lenU {s} v₂ ) eqW₁))))

    -- CASE 2: the LEFT forest is the larger one. Its difference is
    --   capped only by the seed comparison: above `G` the pair's own
    --   value dominates `b₀` (`bigG`); inside `G` the descended
    --   witnesses reproduce the gap EXACTLY, the big weight first.
    famP₂ : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → ( x<y : wlen {m} ys Nat.< wlen {m} xs )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP₂ x y xs ys u₂ v₂ dX leN x<y
        with (wlen {m} xs Nat.∸ wlen {m} ys) Nat.≤? G
    ...   | no ¬g≤G
        = subst ( numG wg Nat.≤_ ) (sym eqT₂)
            (≤-trans
              (≤-trans (subst ( numG wg Nat.≤_ ) seed-val
                         (≤-trans f₁ (best seedR seed∈ seed-adm)))
                       (bigG g₂ (≰⇒> ¬g≤G)))
              (≤-trans (∸-monoʳ-≤ g₂ yb≤)
                 (∸-monoˡ-≤ ( lenU {X} y Nat.+ lenU {s} v₂ ) g₂≤)))
      where
      g₂ : ℕ
      g₂ = wlen {m} xs Nat.∸ wlen {m} ys
      y≤x : wlen {m} ys Nat.≤ wlen {m} xs
      y≤x = <⇒≤ x<y
      eqW₂ : wlen {m} ys Nat.+ g₂ ≡ wlen {m} xs
      eqW₂ = trans (+-comm (wlen {m} ys) g₂) (m∸n+n≡m y≤x)
      eqT₂ : ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            ≡ ( lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqT₂ = trans (cong₂ ( Nat._∸_ )
                    (cong ( lenU {X} x Nat.+_ )
                      (cong ( λ z → z Nat.+ lenU {s} u₂ ) (sym eqW₂)))
                    (refl {x = lenU {X} y
                              Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)}))
                 (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                    (lenU {s} v₂) g₂ (wlen {m} ys))
      yb≤ : lenU {X} y Nat.+ lenU {s} v₂ Nat.≤ jX Nat.+ j
      yb≤ = +-mono-≤ (len-MaxLen MX y) (len-MaxLen mj v₂)
      g₂≤ : g₂ Nat.≤ lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂)
      g₂≤ = subst ( g₂ Nat.≤_ )
                (trans (+-assoc (lenU {X} x) (lenU {s} u₂) g₂)
                   (cong ( lenU {X} x Nat.+_ )
                      (+-comm (lenU {s} u₂) g₂)))
                (m≤n+m g₂ ( lenU {X} x Nat.+ lenU {s} u₂ ))
    ...   | yes g≤G
        with dist-ub (lenSL ★) per p+ cl hb hA
            (wlen {m} xs Nat.∸ wlen {m} ys) (wlen {m} ys) (sem-ofL ys)
            (subst (Sem (lenSL ★))
               (sym (trans (+-comm (wlen {m} ys)
                          (wlen {m} xs Nat.∸ wlen {m} ys))
                      (m∸n+n≡m (<⇒≤ x<y))))
               (sem-ofL xs))
    ...     | ( n′ , ( nm , ( ng , n≤hb ) ) )
          = subst ( numG wg Nat.≤_ ) (valP₂ n′ nm ng)
              (≤-trans f₁
                 (best (inj₂ (recP2 x y (n′ Nat.+ g₂) n′ u₂ v₂))
                    (recP2∈ x y (n′ Nat.+ g₂) n′ u₂ v₂ n′g∈ n′∈)
                    (dX , adP₂ n′ nm ng)))
      where
      g₂ : ℕ
      g₂ = wlen {m} xs Nat.∸ wlen {m} ys
      y≤x : wlen {m} ys Nat.≤ wlen {m} xs
      y≤x = <⇒≤ x<y
      eqW₂ : wlen {m} ys Nat.+ g₂ ≡ wlen {m} xs
      eqW₂ = trans (+-comm (wlen {m} ys) g₂) (m∸n+n≡m y≤x)
      assoc₂ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
             Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      assoc₂ = subst₂ ( λ P Q → P Nat.≤ Q )
                 (sym (trans (+-assoc (lenU {X} y) (lenU {s} v₂)
                                 (wlen {m} ys))
                        (cong ( lenU {X} y Nat.+_ )
                          (+-comm (lenU {s} v₂) (wlen {m} ys)))))
                 (sym (trans (+-assoc (lenU {X} x) (lenU {s} u₂)
                                 (wlen {m} xs))
                        (cong ( lenU {X} x Nat.+_ )
                          (+-comm (lenU {s} u₂) (wlen {m} xs)))))
                 leN
      eqT₂ : ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            ≡ ( lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqT₂ = trans (cong₂ ( Nat._∸_ )
                    (cong ( lenU {X} x Nat.+_ )
                      (cong ( λ z → z Nat.+ lenU {s} u₂ ) (sym eqW₂)))
                    (refl {x = lenU {X} y
                              Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)}))
                 (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                    (lenU {s} v₂) g₂ (wlen {m} ys))
      n′∈ : n′ MinGap.∈l nums F
      n′∈ = ∈-nums n′ F
              (≤-trans n≤hb (≤-trans (m≤m+n hb G)
                 (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl)))
      n′g∈ : (n′ Nat.+ g₂) MinGap.∈l nums F
      n′g∈ = ∈-nums (n′ Nat.+ g₂) F
               (≤-trans (+-mono-≤ n≤hb g≤G)
                  (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl))
      eqL₂ : wlen {m} ys Nat.+ ( lenU {X} y Nat.+ lenU {s} v₂ )
           ≡ ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
      eqL₂ = +-comm (wlen {m} ys) ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqR₂ : wlen {m} ys
              Nat.+ ( ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂ )
             ≡ ( lenU {X} x Nat.+ lenU {s} u₂ )
                 Nat.+ ( wlen {m} ys Nat.+ g₂ )
      eqR₂ = sym
                 (trans (sym (+-assoc ( lenU {X} x Nat.+ lenU {s} u₂ )
                            (wlen {m} ys) g₂))
                    (trans (cong ( λ z → z Nat.+ g₂ )
                             (+-comm ( lenU {X} x Nat.+ lenU {s} u₂ )
                                (wlen {m} ys)))
                           (+-assoc (wlen {m} ys)
                              ( lenU {X} x Nat.+ lenU {s} u₂ ) g₂)))
      core₂ : lenU {X} y Nat.+ lenU {s} v₂
            Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂
      core₂ = +-cancelˡ-≤ (wlen {m} ys)
                ( lenU {X} y Nat.+ lenU {s} v₂ )
                ( ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂ )
                (subst₂ ( λ P Q → P Nat.≤ Q )
                   (sym eqL₂)
                   (trans (cong ( λ z → ( lenU {X} x Nat.+ lenU {s} u₂ )
                                          Nat.+ z )
                              (sym eqW₂))
                          (sym eqR₂))
                   assoc₂)
      nf₂ : ( n : ℕ )
        → lenU {X} y Nat.+ (n Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ ((n Nat.+ g₂) Nat.+ lenU {s} u₂)
      nf₂ n
        = subst₂ ( λ P Q → P Nat.≤ Q )
            (trans (+-assoc (lenU {X} y) (lenU {s} v₂) n)
               (cong ( lenU {X} y Nat.+_ )
                  (+-comm (lenU {s} v₂) n)))
            (eqA (lenU {X} x) (lenU {s} u₂) g₂ n)
            (+-monoˡ-≤ n core₂)
      adP₂ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₂) )
        → lenU {X} y Nat.+ (wlen {m} (fw n)
                            Nat.+ lenU {s} (tl (lenU {s} v₂)))
          Nat.≤ lenU {X} x Nat.+ (wlen {m} (fw (n Nat.+ g₂))
                                  Nat.+ lenU {s} (tl (lenU {s} u₂)))
      adP₂ n p q
        = subst₂ ( λ P Q → lenU {X} y Nat.+ P Nat.≤ lenU {X} x Nat.+ Q )
            (sym (cong₂ ( Nat._+_ ) (fw-lt n p)
                            (tl-eq (lenU {s} v₂) v₂ refl)))
            (sym (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₂) q)
                            (tl-eq (lenU {s} u₂) u₂ refl)))
            (nf₂ n)
      valP₂ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₂) )
        → recA-val (recP2 x y (n Nat.+ g₂) n u₂ v₂)
            ≡ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
      valP₂ n p q
        = trans (trans
              (cong₂ ( Nat._∸_ )
                (cong ( lenU {X} x Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₂) q)
                     (tl-eq (lenU {s} u₂) u₂ refl)))
                (cong ( lenU {X} y Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt n p)
                     (tl-eq (lenU {s} v₂) v₂ refl))))
              (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                 (lenU {s} v₂) g₂ n))
            (sym eqT₂)

    -- the pair-set family: a spine pair (x, y) with an INDEPENDENT
    --   forest pair, against the pair's own right lengths; the split
    --   on which forest is the larger one lives in `famP₁`/`famP₂`.
    famP : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP x y xs ys u₂ v₂ dX leN with wlen {m} xs Nat.≤? wlen {m} ys
    ...   | yes x≤y = famP₁ x y xs ys u₂ v₂ dX leN x≤y
    ...   | no ¬x≤y = famP₂ x y xs ys u₂ v₂ dX leN (≰⇒> ¬x≤y)

    -- the seq₁-at-the-spine split: seq₁ is the PAIR-SET family
    --   (`famP`), seq₂ carries the star pair and collapses
    --   (`★-der-diff`) to ONE forest — §6.2-ter's `famA` shape.
    famA : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dR : X★ ⊢ PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)
                 >ᵍ PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys) )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA x y xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃} {x} {y}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} dX))
        leN
      = famP x y xs ys u₂ v₂ dX leN
    famA x x′ xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃} {x} {x′}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} eq sp))
        leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core x x′ xs ys u₂ v₂ w ts (cong (lenU {X}) eq) eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`), the
    --   pair's own length field read through the embedding equations —
    --   §6.2-ter verbatim.
    inv2 : ( e e′ : U X★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e′ v₂)))
               Nat.≤
               length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {X★} {s} {loc} e u₂
                          , PairU {X★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = X★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {X★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {X★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famA` (which splits at the spine), seq₂ is
    --   the right factor's own pair (its winner, or a contradiction at
    --   `inj₂ ¬rs`) — as §6.2-ter.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
                {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)}
                {PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys)}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (trans (sym (+-assoc (lenU {X} x) (wlen {m} xs)
                              (lenU {s} u₂)))
                     (sym (len-sp xs x u₂)))
                  (trans (sym (+-assoc (lenU {X} y) (wlen {m} ys)
                              (lenU {s} v₂)))
                     (sym (len-sp ys y v₂)))
                  (ineqA eq-c
                    (famA x y xs ys u₂ v₂ dR
                      (subst₂ _≤_
                         (trans (len-sp ys y v₂)
                            (+-assoc (lenU {X} y) (wlen {m} ys)
                               (lenU {s} v₂)))
                         (trans (len-sp xs x u₂)
                            (+-assoc (lenU {X} x) (wlen {m} xs)
                               (lenU {s} u₂)))
                         le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-quater rule READY FOR THE DISPATCH: the left is matched
--   against the TRAILING-STAR shape; the star body's pair-freeness
--   and the spine's star-freeness are decided on the spot, and the
--   spine is required to HAVE an ordered pair — the PAIR-FREE spine
--   is §6.2-ter, which the dispatch runs FIRST.
-- Used by: ●-goM-r0.
●-min-★spine-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★spine-go {s} {loc} ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ks
    with rp? m | sf? X | rp? X
...   | no ¬rp | yes sfX | yes rpX
        = ●-min-★spine X sfX m nε loc₂ loc₃ loc ¬rp s ks
...   | _      | _       | _       = nothing
●-min-★spine-go {s} {loc} l ks = nothing

-- ===== RE-ASSOCIATION of a left-nested `●` spine (§6.2-quinquies) =====

-- The record-scan engines read the left factor by SHAPE, and the
-- shapes they cover stop at ONE padding factor. A spine `((x ● y) ● z)`
-- is however the same regex as `(x ● (y ● z))` up to PARENTHESES: the
-- tree maps `rn3`/`ln3` are a length-preserving bijection (the flat
-- word is unchanged: `flat-PairU-len` + `+-assoc`) and an order
-- isomorphism (three constructor cases each way — the case split of
-- ExtendedOrder's `inv-assoc->`, copied locally through the qualified
-- constructors). An MGP record computed at the RIGHT-nested form —
-- where the left is a BARE star over a bigger right factor, exactly
-- §6.2 — therefore transfers back to the left-nested form, and
-- iterating the step covers ANY number of padding factors.
rn3 : ∀ { x y z loc₁ loc₂ }
  → U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) → U ( x ● ( y ● z ` loc₂ ) ` loc₁ )
rn3 (PairU (PairU u₁ u₂) u₃) = PairU u₁ (PairU u₂ u₃)

-- the inverse direction (PDInstance's `inv-assoc`, local copy)
ln3 : ∀ { x y z loc₁ loc₂ }
  → U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) → U ( ( x ● y ` loc₁ ) ● z ` loc₂ )
ln3 (PairU u₁ (PairU u₂ u₃)) = PairU (PairU u₁ u₂) u₃


rn3-len : ∀ { x y z loc₁ loc₂ }
  → ( u : U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) )
  → length (proj₁ (flat (rn3 u))) ≡ length (proj₁ (flat u))
rn3-len {x} {y} {z} {loc₁} {loc₂} (PairU {l = .( x ● y ` loc₁ )} {z} {loc₂}
    (PairU {x} {y} {loc₁} u₁ u₂) u₃)
  = trans (trans
             (flat-PairU-len {x} {( y ● z ` loc₂ )} {loc₁} {u₁} {(PairU u₂ u₃)})
             (cong (length (proj₁ (flat u₁)) +_)
                   (flat-PairU-len {y} {z} {loc₂} {u₂} {u₃})))
          (trans (sym (+-assoc (length (proj₁ (flat u₁)))
                               (length (proj₁ (flat u₂)))
                               (length (proj₁ (flat u₃)))))
                 (sym (trans
                        (flat-PairU-len {( x ● y ` loc₁ )} {z} {loc₂}
                                        {(PairU u₁ u₂)} {u₃})
                        (cong (_+ length (proj₁ (flat u₃)))
                              (flat-PairU-len {x} {y} {loc₁} {u₁} {u₂})))))

ln3-len : ∀ { x y z loc₁ loc₂ }
  → ( u : U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) )
  → length (proj₁ (flat (ln3 u))) ≡ length (proj₁ (flat u))
ln3-len {x} {y} {z} {loc₁} {loc₂} (PairU {x} {.( y ● z ` loc₂ )} {loc₁}
    u₁ (PairU {y} {z} {loc₂} u₂ u₃))
  = trans (trans
             (flat-PairU-len {( x ● y ` loc₁ )} {z} {loc₂} {(PairU u₁ u₂)}
                             {u₃})
             (cong (_+ length (proj₁ (flat u₃)))
                   (flat-PairU-len {x} {y} {loc₁} {u₁} {u₂})))
          (trans (+-assoc (length (proj₁ (flat u₁))) (length (proj₁ (flat u₂)))
                          (length (proj₁ (flat u₃))))
                 (trans (cong (length (proj₁ (flat u₁)) +_)
                              (sym (flat-PairU-len {y} {z} {loc₂} {u₂} {u₃})))
                        (sym (flat-PairU-len {x} {( y ● z ` loc₂ )} {loc₁}
                                             {u₁} {(PairU u₂ u₃)}))))

-- the order maps: the `seq₁`/`seq₂` case split, both directions.
rn3-> : ∀ { x y z loc₁ loc₂ }
  → { p q : U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) }
  → ( ( x ● y ` loc₁ ) ● z ` loc₂ ) ⊢ p >ᵍ q
  → ( x ● ( y ● z ` loc₂ ) ` loc₁ ) ⊢ rn3 p >ᵍ rn3 q
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
        (GreedyOrder.sub (GreedyOrder.seq₁ {x} {y} {loc₁} {u₁} {w₁}
            {u₂} {w₂} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {x} {( y ● z ` loc₂ )} {loc₁} {u₁}
      {w₁} {PairU u₂ u₃} {PairU w₂ w₃} d)
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
        (GreedyOrder.sub (GreedyOrder.seq₂ {x} {y} {loc₁} {u₁} {w₁}
            {u₂} {w₂} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {x} {y ● z ` loc₂} {loc₁} {u₁} {w₁}
      {PairU u₂ u₃} {PairU w₂ w₃} e
      (GreedyOrder.sub (GreedyOrder.seq₁ {y} {z} {loc₂} {u₂} {w₂}
          {u₃} {w₃} d)))
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃} eq d))
  = GreedyOrder.sub (GreedyOrder.seq₂ {x} {y ● z ` loc₂} {loc₁} {u₁} {w₁}
      {PairU u₂ u₃} {PairU w₂ w₃}
      (proj₁ (ParseTree.inv-pairU {l = x} {r = y} {loc = loc₁} u₁ u₂ w₁ w₂ eq))
      (GreedyOrder.sub (GreedyOrder.seq₂ {y} {z} {loc₂} {u₂} {w₂} {u₃} {w₃}
          (proj₂ (ParseTree.inv-pairU {l = x} {r = y} {loc = loc₁}
             u₁ u₂ w₁ w₂ eq))
          d)))

ln3-> : ∀ { x y z loc₁ loc₂ }
  → { p q : U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) }
  → ( x ● ( y ● z ` loc₂ ) ` loc₁ ) ⊢ p >ᵍ q
  → ( ( x ● y ` loc₁ ) ● z ` loc₂ ) ⊢ ln3 p >ᵍ ln3 q
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₁ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} d))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
      (GreedyOrder.sub (GreedyOrder.seq₁ {x} {y} {loc₁} {u₁} {w₁}
          {u₂} {w₂} d)))
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₂ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} e₁
        (GreedyOrder.sub (GreedyOrder.seq₁ {y} {z} {loc₂} {u₂} {w₂}
            {u₃} {w₃} d₂))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
      (GreedyOrder.sub (GreedyOrder.seq₂ {x} {y} {loc₁} {u₁} {w₁}
          {u₂} {w₂} e₁ d₂)))
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₂ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} e₁
        (GreedyOrder.sub (GreedyOrder.seq₂ {y} {z} {loc₂} {u₂} {w₂}
            {u₃} {w₃} e₂ d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃} (cong₂ PairU e₁ e₂) d)

-- the MGP transport through the bridge: an MGP of the RIGHT-nested
--   node is an MGP of the left-nested one. The witness goes through
--   `ln3->`; minimality reads any left-nested pair back through
--   `rn3->` — and the gap of a pair is INVARIANT across the bridge
--   (`gapP` is built from lengths, `ln3-len`/`rn3-len`).
-- Used by: ●-min-★rn-go.
mgp-inv-assoc : ∀ { x y z loc₁ loc₂ }
  → MGP ( x ● ( y ● z ` loc₂ ) ` loc₁ ) → MGP ( ( x ● y ` loc₁ ) ● z ` loc₂ )
mgp-inv-assoc {x} {y} {z} {loc₁} {loc₂} ( ( u , ( v , ( d , le ) ) ) , min )
  = ( ln3 u , ( ln3 v , ( ln3-> d , le′ ) ) ) , min′
  where
  ln : RE
  ln = ( x ● y ` loc₁ ) ● z ` loc₂
  rn : RE
  rn = x ● ( y ● z ` loc₂ ) ` loc₁
  le′ : length (proj₁ (flat {ln} (ln3 v))) Nat.≤
        length (proj₁ (flat {ln} (ln3 u)))
  le′ = subst₂ _≤_ (sym (ln3-len {x} {y} {z} {loc₁} {loc₂} v))
                   (sym (ln3-len {x} {y} {z} {loc₁} {loc₂} u)) le
  gap≡ : ( a b : U rn ) → gapP ln ( ln3 a , ln3 b ) ≡ gapP rn ( a , b )
  gap≡ a b = cong₂ _∸_ (ln3-len {x} {y} {z} {loc₁} {loc₂} a)
                        (ln3-len {x} {y} {z} {loc₁} {loc₂} b)
  min′ : ( q : NRP ln ) → gapP ln ( ln3 u , ln3 v )
                      Nat.≤ gapP ln ( proj₁ q , proj₁ (proj₂ q) )
  min′ ( a , ( b , ( d₁ , le₁ ) ) )
    = subst₂ _≤_ (sym (gap≡ u v))
        (trans (sym (gap≡ (rn3 a) (rn3 b)))
               (cong₂ ( λ A B → gapP ln ( A , B ) )
                      (ln3-rn3 a) (ln3-rn3 b)))
        (min ( rn3 a , ( rn3 b , ( rn3-> d₁
                , subst₂ _≤_ (sym (rn3-len b)) (sym (rn3-len a)) le₁ ) ) ))
    where
    ln3-rn3 : ( w : U ln ) → ln3 (rn3 w) ≡ w
    ln3-rn3 (PairU (PairU w₁ w₂) w₃) = refl

-- the related-PAIR transport through the bridge (both verdicts of a
--   KGap ride it: the record `mgp-inv-assoc` and the emptiness below).
-- Used by: ●-min-★rn-go.
rn3-NRP : ∀ { x y z loc₁ loc₂ }
  → NRP ( ( x ● y ` loc₁ ) ● z ` loc₂ ) → NRP ( x ● ( y ● z ` loc₂ ) ` loc₁ )
rn3-NRP ( u , ( v , ( d , le ) ) )
  = rn3 u , ( rn3 v , ( rn3-> d , subst₂ _≤_ (sym (rn3-len v))
                                                 (sym (rn3-len u)) le ) )

-- ===== RIGHT-DISTRIBUTION of a `+` far left over the right factor (§6.2-sexies) =====

-- The §6.2-quinquies BRIDGE peels `●` factors; the shape it leaves is
-- a far left that is itself a `+`, ` ( a + b ` loc₁ ) ` — none of the
-- scans reads that shape. But the two regexes
--     ( ( a + b ` loc₁ ) ● s ` loc₂ )   and
--     ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅
-- have the same trees up to a PATH RELABELING: `PairU (LeftU u) w`
-- maps to `LeftU (PairU u w)` and `PairU (RightU v) w` to
-- `RightU (PairU v w)` — `rdist`, inverted by `ldist`, a constructor
-- bijection, and the flat word's LENGTH is unchanged (the three
-- StarBound length lemmas, no `+-assoc` needed: the concatenation
-- bracketing does not move). The ORDER is preserved in both
-- directions by the mirrored case split (`seq₁` over `choice-ll`/
-- `choice-lr`/`choice-rr`, and the two `seq₂` cases through
-- `inv-leftU`/`inv-rightU`; the `RightU`/`LeftU` cross is RELATED at
-- NEITHER node to begin with — `no-ᵍ-+RL`), so the PAIR SETS are
-- isomorphic and a status of the DISTRIBUTED node — computed by the
-- `+` dispatch itself (`+-goM`, the proven window fold over the two
-- branch statuses) — is a status of the original node
-- (`mgp-ldist` carries a record back, `rdist-NRP` carries a pair
-- across for the emptiness verdict).
rdist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → U ( ( a + b ` loc₁ ) ● s ` loc₂ )
  → U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
rdist (PairU (LeftU u) w) = LeftU (PairU u w)
rdist (PairU (RightU v) w) = RightU (PairU v w)

ldist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
  → U ( ( a + b ` loc₁ ) ● s ` loc₂ )
ldist (LeftU (PairU u w)) = PairU (LeftU u) w
ldist (RightU (PairU v w)) = PairU (RightU v) w

ldist-rdist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) )
  → ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
      (rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} u) ≡ u
ldist-rdist (PairU (LeftU u) w) = refl
ldist-rdist (PairU (RightU v) w) = refl

-- the length congruences (every gap, and every `NRP` bound, rides them)
rdist-len : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) )
  → length (proj₁ (flat (rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                     {loc₅} u)))
      ≡ length (proj₁ (flat u))
rdist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (PairU {l = .( a + b ` loc₁ )} {s} {loc₂} (LeftU {a} {b} {loc₁} u) w)
  = trans (flat-LeftU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )} {loc₅}
            {(PairU u w)})
          (trans (flat-PairU-len {a} {s} {loc₃} {u} {w})
                 (sym (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂}
                                         {(LeftU u)} {w})
                             (cong (_+ length (proj₁ (flat w)))
                                   (flat-LeftU-len {a} {b} {loc₁} {u})))))
rdist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (PairU {l = .( a + b ` loc₁ )} {s} {loc₂} (RightU {a} {b} {loc₁} v) w)
  = trans (flat-RightU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )} {loc₅}
            {(PairU v w)})
          (trans (flat-PairU-len {b} {s} {loc₄} {v} {w})
                 (sym (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂}
                                         {(RightU v)} {w})
                             (cong (_+ length (proj₁ (flat w)))
                                   (flat-RightU-len {a} {b} {loc₁} {v})))))

ldist-len : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) )
  → length (proj₁ (flat (ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                     {loc₅} u)))
      ≡ length (proj₁ (flat u))
ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (LeftU {l = .( a ● s ` loc₃ )} {r = .( b ● s ` loc₄ )} {loc₅}
      (PairU {a} {s} {loc₃} u w))
  = trans (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂} {(LeftU u)} {w})
                 (cong (_+ length (proj₁ (flat w)))
                       (flat-LeftU-len {a} {b} {loc₁} {u})))
          (sym (trans (flat-LeftU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
                                {loc₅} {(PairU u w)})
                      (flat-PairU-len {a} {s} {loc₃} {u} {w})))
ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (RightU {l = .( a ● s ` loc₃ )} {r = .( b ● s ` loc₄ )} {loc₅}
      (PairU {b} {s} {loc₄} v w))
  = trans (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂} {(RightU v)} {w})
                 (cong (_+ length (proj₁ (flat w)))
                       (flat-RightU-len {a} {b} {loc₁} {v})))
          (sym (trans (flat-RightU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
                                {loc₅} {(PairU v w)})
                      (flat-PairU-len {b} {s} {loc₄} {v} {w})))

-- the order maps: `seq₁` over the three reachable choice rules, and
--   the two `seq₂` cases (the equal left trees read by
--   `inv-leftU`/`inv-rightU`); five clauses each way, the
--   `RightU`/`LeftU` cross deriving at NEITHER node (`no-ᵍ-+RL`).
rdist-> : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → { p q : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) }
  → ( ( a + b ` loc₁ ) ● s ` loc₂ ) ⊢ p >ᵍ q
  → ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) ⊢ rdist p >ᵍ rdist q
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (LeftU u₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {LeftU u₁} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-ll {a} {b} {loc₁} {u} {u₁} d))))
  = GreedyOrder.sub (GreedyOrder.choice-ll {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU u₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₁ {a} {s} {loc₃} {u} {u₁} {w} {w₁} d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (RightU v) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {RightU v} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₁} {u} {v}))))
  = GreedyOrder.sub (GreedyOrder.choice-lr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU v w₁})
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (RightU v) w)} {q = (PairU (RightU v₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {RightU v} {RightU v₁} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-rr {a} {b} {loc₁} {v} {v₁} d))))
  = GreedyOrder.sub (GreedyOrder.choice-rr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU v w} {PairU v₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₁ {b} {s} {loc₄} {v} {v₁} {w} {w₁} d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (LeftU u₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {LeftU u₁} {w} {w₁} eq d))
  = GreedyOrder.sub (GreedyOrder.choice-ll {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU u₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₂ {a} {s} {loc₃} {u} {u₁} {w} {w₁}
          (ParseTree.inv-leftU {a} {b} {loc₁} u u₁ eq) d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (RightU v) w)} {q = (PairU (RightU v₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( a + b ` loc₁ )} {s} {loc₂}
        {RightU v} {RightU v₁} {w} {w₁} eq d))
  = GreedyOrder.sub (GreedyOrder.choice-rr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU v w} {PairU v₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₂ {b} {s} {loc₄} {v} {v₁} {w} {w₁}
          (ParseTree.inv-rightU {a} {b} {loc₁} v v₁ eq) d)))

ldist-> : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → { p q : U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) }
  → ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) ⊢ p >ᵍ q
  → ( ( a + b ` loc₁ ) ● s ` loc₂ ) ⊢ ldist p >ᵍ ldist q
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (LeftU (PairU u₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-ll {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU u₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₁ {a} {s} {loc₃} {u} {u₁} {w} {w₁} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {LeftU u₁} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-ll {a} {b} {loc₁} {u} {u₁} d)))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (LeftU (PairU u₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-ll {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU u₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₂ {a} {s} {loc₃} {u} {u₁} {w} {w₁} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {LeftU u₁} {w} {w₁} (cong LeftU e) d)
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (RightU (PairU v w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-lr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU v w₁}))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {RightU v} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₁} {u} {v})))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (RightU (PairU v w))} {q = (RightU (PairU v₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-rr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU v w} {PairU v₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₁ {b} {s} {loc₄} {v} {v₁} {w} {w₁} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {RightU v} {RightU v₁} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-rr {a} {b} {loc₁} {v} {v₁} d)))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (RightU (PairU v w))} {q = (RightU (PairU v₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-rr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU v w} {PairU v₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₂ {b} {s} {loc₄} {v} {v₁} {w} {w₁} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( a + b ` loc₁ )} {s} {loc₂}
      {RightU v} {RightU v₁} {w} {w₁} (cong RightU e) d)

-- the related-PAIR transport across the bridge (the emptiness verdict
--   reads it: a pair at the ORIGINAL node is a pair at the distributed
--   one). Used by: ●-min-★rn-go.
rdist-NRP : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → NRP ( ( a + b ` loc₁ ) ● s ` loc₂ )
  → NRP ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
rdist-NRP ( u , ( v , ( d , le ) ) )
  = rdist u , ( rdist v , ( rdist-> d
      , subst₂ _≤_ (sym (rdist-len v)) (sym (rdist-len u)) le ) )

-- the MGP transport back: a record of the DISTRIBUTED node is a
--   record of the original one — witness through `ldist->`, minimality
--   reads any original pair forward through `rdist-NRP`, gaps
--   invariant by `ldist-len`.
-- Used by: ●-min-★rn-go.
mgp-ldist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → MGP ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
  → MGP ( ( a + b ` loc₁ ) ● s ` loc₂ )
mgp-ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    ( ( u , ( v , ( d , le ) ) ) , min )
  = ( ldist u , ( ldist v , ( ldist-> d , le′ ) ) ) , min′
  where
  or : RE
  or = ( a + b ` loc₁ ) ● s ` loc₂
  ds : RE
  ds = ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅
  le′ : length (proj₁ (flat {or} (ldist v))) Nat.≤
        length (proj₁ (flat {or} (ldist u)))
  le′ = subst₂ _≤_ (sym (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} v))
                   (sym (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} u)) le
  gap≡ : ( x y : U ds ) → gapP or ( ldist x , ldist y ) ≡ gapP ds ( x , y )
  gap≡ x y = cong₂ _∸_ (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} x)
                        (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} y)
  min′ : ( q : NRP or ) → gapP or ( ldist u , ldist v )
                      Nat.≤ gapP or ( proj₁ q , proj₁ (proj₂ q) )
  min′ ( x , ( y , ( d₁ , le₁ ) ) )
    = subst₂ _≤_ (sym (gap≡ u v))
        (trans (sym (gap≡ (rdist x) (rdist y)))
               (cong₂ ( λ A B → gapP or ( A , B ) )
                      (ldist-rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} x)
                      (ldist-rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} y)))
        (min ( rdist-NRP ( x , ( y , ( d₁ , le₁ ) ) ) ))

-- ===== POSITIVE MINIMUM at ● over a STAR-FREE left: the PAIR SET (§6.3) =====

-- §6.2 gets away with a scan over LENGTHS because the bare star's
-- pair set collapses into forest weights. The honest item-1(b) object
-- is the PAIR SET of the left factor — the pairs (u, v) with a
-- derivation. For a STAR-FREE left that set is completely enumerable
-- (`allTrees` lists every tree of `l`, `dec-ᵍ` decides every pair) and
-- the pool needs no inversion at all:
--     records = (pairs of left trees) × (right trees at 0..B)
--     value   = (|u| + |x|) ∸ (|v| + |y|)
-- every ADMISSIBLE record being an ordered pair of the node (`seq₁`
-- places no condition on the right trees, and admissibility is exactly
-- the pair's own length field). The seq₂ family is bounded by the
-- right's KNOWN status exactly as in §6.2, every node derivation is
-- one of the two, so the record minimum folded with that bound IS the
-- node minimum.
-- The right factor is UNBOUNDED here: with a star-free left and a
-- bounded right the whole node is star-free, and the §5 enumeration
-- already answers it. An unbounded factor has no finite tree list, so
-- the scan bound comes from its LENGTH DESCRIPTION instead. Over a
-- PUMP side (period p, head bound hb — `Sem-side`), a pair of right
-- trees at DIFFERENCE c descends by `dist-ub` to a pair at the SAME
-- difference whose SMALLER value is at most hb, and that difference is
-- bounded by the left's `maxLen` through the pair's own
-- admissibility. Hence
--     B = hb + p · (suc (maxLen l))
-- loses no gap. A LENGTH-ORDERED left pair (|v| ≤ |u|): its right
-- trees sit at (a, b) with a ≤ b and are matched EXACTLY (same gap) by
-- the descended record (x ≤ hb, x + c); with a > b its gap is at least
-- the left pair's own, which the same left pair at EQUAL right padding
-- realises. A DEFICIT pair (|v| = |u| + suc δ) can only be padded
-- TOWARD the deficit: its right trees sit at (a + e, a) with
-- e ≥ suc δ, and its gap is `e ∸ suc δ` — independent of WHERE the
-- pair sits. Either the descended pair is inside the scan range and the
-- record again reproduces the gap exactly, or e is above the range, and
-- then it is above the distance `p · suc δ` that `Semilinear` `dist-ge`
-- realizes at the head bound for this very pair — an admissible record
-- whose value is smaller. The scan bound covers that distance, and no
-- KNOWN status for the LEFT is needed: the seed is built from the
-- `rp?` witness itself.
-- SCOPE: a star-free left and ANY of its ordered pairs — the
-- length-ordered ones (|v| ≤ |u|) and the DEFICIT ones (|v| > |u|, a
-- shape no other ● rule reaches: a deficit pair is no pair of the LEFT
-- at all, so the left's own status says nothing about it); a right
-- whose side is a PUMP, or a MIXED UNION — ONE pumped branch beside
-- one bounded one, or NESTED along the `+` spine with one pumped LEAF
-- and every other branch bounded (the union clause: `Sem-side` merges
-- two pumps into one pump and two bounds into one bound, so a nested
-- union of computable branches is one of PUMP, BOUND, MIXED, a
-- single-pumped-leaf `sdd-sum` of that shape — which runs the same
-- search at the LARGER bound through `●-min-pair-∪` below — or a
-- `sdd-sum` with TWO pumped leaves, which never needs a scan: both
-- halves of its top union are stars with an ε-tree, the right's own
-- status is 0 (`mgp-+-0`) and the zero rule `mgp-●-0ʳ` settles the
-- node first — §7 `mgap-●-mix₅`); and a KNOWN status for the
-- right factor. A
-- star-shaped left has no pair decision at all (`dec-ᵍ` needs the
-- star-free proof).

-- helper: the TWO shapes an ordered pair of the left factor can have,
--   read off the pair's own lengths (both are computed numbers): the
--   LENGTH-ORDERED case is the comparison itself, the DEFICIT case
--   states how much MORE its second tree measures.
-- Used by: ●-min-pair (the seed and the seq₁ family).
prk : ( l : RE ) → ( u v : U l )
    → ( lenU {l} v Nat.≤ lenU {l} u )
      ⊎ ( Σ[ δ ∈ ℕ ] ( lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) )
prk l u v with lenU {l} v Nat.≤? lenU {l} u
...   | yes le = inj₁ le
...   | no ¬le
    = inj₂ ( ( lenU {l} v Nat.∸ suc (lenU {l} u) )
           , trans (sym (m+[n∸m]≡n (≰⇒> ¬le)))
               (sym (+-suc (lenU {l} u)
                   ( lenU {l} v Nat.∸ suc (lenU {l} u) ))) )

-- Purpose: the PUMP data of a side description (period, its closure,
--   head bound), if it has one: a bounded or MIXED-UNION side has no
--   such descent bound.
-- Used by: ●-min-pair.
pmp-side : ( A : SL ) → ( sd : Side A )
  → Maybe ( Σ[ p ∈ ℕ ] Σ[ hb ∈ ℕ ] ( zero < p × Closed A p
                                  × head-bdd A p hb ) )
pmp-side A (sdd-bdd _ _)                 = nothing
pmp-side A (sdd-sum _ _ _ _)             = nothing
pmp-side A (sdd-cat _ _ _ _)             = nothing
pmp-side A (sdd-pmp p ( p+ , cl ) hb hA) = just ( p , ( hb , ( p+ , ( cl , hA ) ) ) )

-- helper: the BOUNDED side data of a side description: a computed upper
--   bound on every realised length, if it has one. The `sdd-cat` arm
--   declines: the component bounds would add, but no instance needs
--   that sum yet, so it stays unimplemented (§8 audit).
-- Used by: mix2 (the mixed-side decision below reads the bounded side
--   here). The `Maybe`-side wrapper `bnd-go` under it has NO caller: the
--   (163) audit checked it, and that wrapper's own header records it.
bnd-side : ( A : SL ) → ( sd : Side A )
  → Maybe ( Σ[ u ∈ ℕ ] ( ( n : ℕ ) → Sem A n → n Nat.≤ u ) )
bnd-side A (sdd-bdd u b)     = just ( u , b )
bnd-side A (sdd-pmp _ _ _ _) = nothing
bnd-side A (sdd-sum _ _ _ _) = nothing
bnd-side A (sdd-cat _ _ _ _) = nothing

-- the same on a MAYBE side (the `Sem-side` result).
-- NO CALLER (the (163) audit checked every module): the mixed-union scan
--   is `mix-union-go`/`●-min-pair-∪`, and it reaches `bnd-side` through
--   `mix2`, not through this wrapper. Kept as the `Maybe`-side form of
--   `bnd-side`; nothing reads it.
bnd-go : ( A : SL ) → ( sd : Maybe ( Side A ) )
  → Maybe ( Σ[ u ∈ ℕ ] ( ( n : ℕ ) → Sem A n → n Nat.≤ u ) )
bnd-go A (just sd) = bnd-side A sd
bnd-go A nothing   = nothing

-- the PUMP data of a description, the shape `pmp-side` computes.
-- Used by: mix-side, mix-union-go, ●-min-pair-∪.
PMPD : SL → Set
PMPD A = Σ[ p ∈ ℕ ] Σ[ hb ∈ ℕ ] ( zero < p × Closed A p × head-bdd A p hb )

-- Purpose: the DATA of a MIXED UNION side: one branch PUMPED (its
--   description with period, closure and head bound), the other branch
--   bounded (every realised length at most `ub`). `Sem-side` merges two
--   pumped branches into ONE pump and two bounds into ONE bound, so a
--   mixed union side (`sdd-sum` from two computable sides) is exactly
--   this shape. The `mi-pb`/`mi-bp` injection marks which branch is
--   pumped.
-- Used by: mix-side, mix-union-go (the flat case).
data MixD : ( A₁ A₂ : SL ) → Set where
  mi-pb : ∀ { A₁ A₂ } → ( pd : PMPD A₁ ) → ( ub : ℕ )
    → ( ( n : ℕ ) → Sem A₂ n → n Nat.≤ ub ) → MixD A₁ A₂
  mi-bp : ∀ { A₁ A₂ } → ( ub : ℕ )
    → ( ( n : ℕ ) → Sem A₁ n → n Nat.≤ ub ) → ( pd : PMPD A₂ )
    → MixD A₁ A₂

-- the MIXED-side decision on two computed sides (pumped + bounded,
--   either way round); nothing for two bounds, two pumps (merged
--   already by `Sem-side`) or a side that is itself a union.
-- Used by: mix-union-go (the flat case).
mix2 : ( A₁ A₂ : SL ) → ( sd₁ : Side A₁ ) → ( sd₂ : Side A₂ )
     → Maybe ( MixD A₁ A₂ )
mix2 A₁ A₂ sd₁ sd₂ with pmp-side A₁ sd₁ | pmp-side A₂ sd₂
                     | bnd-side A₁ sd₁ | bnd-side A₂ sd₂
...   | just pd₁ | nothing | _       | just ( ub , b ) = just ( mi-pb pd₁ ub b )
...   | nothing  | just pd₂ | just ( ub , b ) | _      = just ( mi-bp ub b pd₂ )
...   | _ | _ | _ | _ = nothing

mix-side : ( A₁ A₂ : SL ) → ( sd₁ : Maybe ( Side A₁ ) )
         → ( sd₂ : Maybe ( Side A₂ ) ) → Maybe ( MixD A₁ A₂ )
mix-side A₁ A₂ (just sd₁) (just sd₂) = mix2 A₁ A₂ sd₁ sd₂
mix-side A₁ A₂ nothing    _         = nothing
mix-side A₁ A₂ _          nothing   = nothing

-- Purpose: a BRANCH VIEW of the membership of a union right factor:
--   which branch a realised length comes from (`brk`), and the reading
--   of a branch member back as a member of the whole (`useA`, `useB`)
--   — the trees `atT` are built from those. `brk∪`/`brk∪swap` are the
--   two flat orientations, `nest∪ˡ`/`nest∪ʳ` below glue a branch's
--   view into the larger union.
-- Used by: ●-min-pair-∪ (its branch parameter), mix-union-go.
record SplitOf ( s : RE ) : Set₁ where
  field
    A    : SL
    B    : SL
    brk  : ( n : ℕ ) → Sem (lenSL s) n → Sem A n ⊎ Sem B n
    useA : ( n : ℕ ) → Sem A n → Sem (lenSL s) n
    useB : ( n : ℕ ) → Sem B n → Sem (lenSL s) n

brk∪ : ( s₁ s₂ : RE ) → ( loc : ℕ ) → SplitOf ( s₁ + s₂ ` loc )
brk∪ s₁ s₂ loc = record
  { A    = lenSL s₁
  ; B    = lenSL s₂
  ; brk  = λ { n (inj₁ m) → inj₁ m ; n (inj₂ m) → inj₂ m }
  ; useA = λ n m → inj₁ m
  ; useB = λ n m → inj₂ m }

brk∪swap : ( s₁ s₂ : RE ) → ( loc : ℕ ) → SplitOf ( s₁ + s₂ ` loc )
brk∪swap s₁ s₂ loc = record
  { A    = lenSL s₂
  ; B    = lenSL s₁
  ; brk  = λ { n (inj₁ m) → inj₂ m ; n (inj₂ m) → inj₁ m }
  ; useA = λ n m → inj₂ m
  ; useB = λ n m → inj₁ m }

-- the NESTED branch view: given a view of the LEFT (resp. RIGHT)
--   branch of a union, the view of the WHOLE with the SAME pumped
--   branch and the whole complement — the other branch plus the inner
--   bounded one. `brk` composes the inner case split with the
--   injection.
-- Used by: mix-union-go.
brk-∪ˡ : ( t s₂ : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → ( n : ℕ ) → Sem (lenSL ( t + s₂ ` loc )) n
  → Sem (SplitOf.A tv) n ⊎ Sem (SplitOf.B tv ∪ lenSL s₂) n
brk-∪ˡ t s₂ loc tv n (inj₁ m) with SplitOf.brk tv n m
... | inj₁ a = inj₁ a
... | inj₂ b = inj₂ (inj₁ b)
brk-∪ˡ t s₂ loc tv n (inj₂ m) = inj₂ (inj₂ m)

brk-∪ʳ : ( s₁ t : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → ( n : ℕ ) → Sem (lenSL ( s₁ + t ` loc )) n
  → Sem (SplitOf.A tv) n ⊎ Sem (lenSL s₁ ∪ SplitOf.B tv) n
brk-∪ʳ s₁ t loc tv n (inj₁ m) = inj₂ (inj₁ m)
brk-∪ʳ s₁ t loc tv n (inj₂ m) with SplitOf.brk tv n m
... | inj₁ a = inj₁ a
... | inj₂ b = inj₂ (inj₂ b)

nest∪ˡ : ( t s₂ : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → SplitOf ( t + s₂ ` loc )
nest∪ˡ t s₂ loc tv = record
  { A    = SplitOf.A tv
  ; B    = SplitOf.B tv ∪ lenSL s₂
  ; brk  = brk-∪ˡ t s₂ loc tv
  ; useA = λ n a → inj₁ (SplitOf.useA tv n a)
  ; useB = λ { n (inj₁ b) → inj₁ (SplitOf.useB tv n b)
            ; n (inj₂ m) → inj₂ m } }

nest∪ʳ : ( s₁ t : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → SplitOf ( s₁ + t ` loc )
nest∪ʳ s₁ t loc tv = record
  { A    = SplitOf.A tv
  ; B    = lenSL s₁ ∪ SplitOf.B tv
  ; brk  = brk-∪ʳ s₁ t loc tv
  ; useA = λ n a → inj₂ (SplitOf.useA tv n a)
  ; useB = λ { n (inj₁ m) → inj₁ m
            ; n (inj₂ b) → inj₂ (SplitOf.useB tv n b) } }

-- Purpose: the PUMP-BOUNDED view of a (possibly NESTED) union: ONE
--   leaf branch PUMPED (its pump data) with every OTHER branch
--   BOUNDED (a common bound on the complement `SplitOf.B`). `Sem-side`
--   merges two bounds and two pumps at a node whose two sides merge,
--   so a side that is a `sdd-sum` of computable branches and is
--   neither ONE pump nor ONE bound has exactly this shape: exactly one
--   pumped leaf. `MixD` is the flat case; `mix-union-go` walks the `+`
--   spine and glues the nested views with `nest∪ˡ`/`nest∪ʳ`.
-- Used by: mix-union-go, ●-min-pair-∪-go.
data MixN : ( s : RE ) → Set₁ where
  mn : ∀ { s : RE } → ( sp : SplitOf s ) → ( pd : PMPD (SplitOf.A sp) )
    → ( ub : ℕ ) → ( ( n : ℕ ) → Sem (SplitOf.B sp) n → n Nat.≤ ub )
    → MixN s

-- the pump-bounded decision along the `+` spine: the FLAT mixed shape
--   (`mix-side` of the two branch sides) or ONE side NESTED
--   (`mix-union-go` of that branch) beside the other side BOUNDED
--   (`bnd-go`) — the views glue along the spine, the bounds merge by
--   `⊔`. A nested branch that is not mixed is bounded already
--   (`Sem-side` merged its bounded branches into one bound); any
--   other regex shape has none.
-- Used by: ●-min-pair-∪-go.
mix-union-go : ( s : RE ) → Maybe ( MixN s )
mix-union-go ( s₁ + s₂ ` loc )
    with mix-side (lenSL s₁) (lenSL s₂)
           (Sem-side (lenSL s₁)) (Sem-side (lenSL s₂))
     | mix-union-go s₁ | bnd-go (lenSL s₂) (Sem-side (lenSL s₂))
     | mix-union-go s₂ | bnd-go (lenSL s₁) (Sem-side (lenSL s₁))
...   | just (mi-pb pd ub bB) | _ | _ | _ | _
      = just ( mn (brk∪ s₁ s₂ loc) pd ub bB )
...   | just (mi-bp ub bB pd) | _ | _ | _ | _
      = just ( mn (brk∪swap s₁ s₂ loc) pd ub bB )
...   | nothing | just (mn sp pd ub bB) | just ( ub₂ , bnd₂ ) | _ | _
      = just ( mn (nest∪ˡ s₁ s₂ loc sp) pd (ub Nat.⊔ ub₂)
          λ { n (inj₁ m) → ≤-trans (bB n m) (m≤m⊔n ub ub₂)
            ; n (inj₂ k) → ≤-trans (bnd₂ n k) (m≤n⊔m ub ub₂) } )
...   | nothing | _ | _ | just (mn sp pd ub bB) | just ( ub₁ , bnd₁ )
      = just ( mn (nest∪ʳ s₁ s₂ loc sp) pd (ub₁ Nat.⊔ ub)
          λ { n (inj₁ k) → ≤-trans (bnd₁ n k) (m≤m⊔n ub₁ ub)
            ; n (inj₂ m) → ≤-trans (bB n m) (m≤n⊔m ub₁ ub) } )
...   | _ | _ | _ | _ | _ = nothing
mix-union-go _ = nothing

-- Purpose: the exact positive minimum at `l ● s` over a STAR-FREE left
--   and a right factor carrying a PUMP-BOUNDED view (`MixN`: one
--   pumped branch, every other branch BOUNDED — a flat MIXED UNION or
--   a NESTED one through a view glued by `nest∪ˡ`/`nest∪ʳ`): the same
--   record search as `●-min-pair`, at the bound
--   made from the LARGER of the branch bounds. Every node pair is
--   covered: inside the scan range by its own lengths (`fam-T`), at a
--   shared pumped branch by the §6.3 descent/pump argument AT THAT
--   BRANCH, and split across the branches by the bounded side's own
--   bound (which sits inside the scan) or, for a deficit pair, by the
--   record at the top pump distance (`fam-X`).
-- Used by: ●-min-pair (the union clause, through ●-min-pair-∪-go).
●-min-pair-∪ : (l s : RE) → (sf : StarFree l) → (loc : ℕ)
  → (rpW : RP l) → (ks : KGap s) → (j : ℕ) → (mj : MaxLen l j)
  → ( sp : SplitOf s )
  → ( pd : PMPD (SplitOf.A sp) )
  → ( ub : ℕ ) → ( bB : ( n : ℕ ) → Sem (SplitOf.B sp) n → n Nat.≤ ub )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-∪ l s sf loc rpW ks j mj sp
  ( per , ( hb , ( p+ , ( cl , hA ) ) ) ) ub bB
  = just ( buildP (srch RecP recP-val recP-P recP-P? poolP) )
  where
  node : RE
  node = l ● s ` loc

  -- the BRANCH view: the clause supplies the split of the union's
  --   membership (`brkV`) and the reading of a pumped-branch member
  --   back as a member of the whole (`uA`) — the trees `atT` are built
  --   from those. `Ap` is the PUMPED branch, `Ab` the bounded one.
  Ap : SL
  Ap = SplitOf.A sp
  Ab : SL
  Ab = SplitOf.B sp
  brkV : ( n : ℕ ) → Sem (lenSL s) n → Sem Ap n ⊎ Sem Ab n
  brkV = SplitOf.brk sp
  uA : ( n : ℕ ) → Sem Ap n → Sem (lenSL s) n
  uA = SplitOf.useA sp

  -- the scan bound: the LARGEST of the two branch bounds (the pumped
  --   branch's head bound, the bounded branch's length bound), plus the
  --   largest distance a record ever needs. `maxLen l` bounds every
  --   left tree, so a length-ordered pair's padding carries a
  --   difference of at most `j` (`gap-bd` below), the deficit pair at
  --   deficit δ is recorded at the pump distance `per · suc δ` with
  --   `suc δ ≤ suc j`, and a pair split across the branches keeps its
  --   bounded side inside the first term.
  B : ℕ
  B = (hb Nat.⊔ ub) Nat.+ (per Nat.* suc j)

  -- both branch bounds sit inside the scan range.
  -- Used by: fam-A, fam-C, fam-X, the branch contradictions in fam1P.
  hb≤B : hb Nat.≤ B
  hb≤B = ≤-trans (m≤m⊔n hb ub) (m≤m+n (hb Nat.⊔ ub) (per Nat.* suc j))
  ub≤B : ub Nat.≤ B
  ub≤B = ≤-trans (m≤n⊔m hb ub) (m≤m+n (hb Nat.⊔ ub) (per Nat.* suc j))
  hb+P≤B : hb Nat.+ (per Nat.* suc j) Nat.≤ B
  hb+P≤B = +-mono-≤ (m≤m⊔n hb ub) ≤-refl
  ub+P≤B : ub Nat.+ (per Nat.* suc j) Nat.≤ B
  ub+P≤B = +-mono-≤ (m≤n⊔m hb ub) ≤-refl

  -- the pump range covers `maxLen l` itself: the period is positive.
  -- Used by: fam-A (the padding difference is inside the scan range).
  j≤pj : j Nat.≤ per Nat.* suc j
  j≤pj = ≤-trans (m≤n⇒m≤1+n ≤-refl) (d≤p*d per p+ (suc j))

  -- the pair list and the tree list: the first is COMPLETE (`allTrees∈`
  --   and `allPairs∈` — a star-free regex has finitely many trees, all
  --   listed), the second carries a tree at every scanned length.
  llist : List ( U l )
  llist = allTrees l sf
  ppool : List ( U l × U l )
  ppool = allPairs llist
  ∈-ppool : ( u v : U l ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ l sf u) (allTrees∈ l sf v)
  tlist : List ( U s )
  tlist = List.map (atT s) (nums B)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums B → atT s a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map (atT s) (nums B) a∈

  -- the records: a left pair plus the two right trees; P carries the
  --   left PAIR (the derivation is data now, decided by `dec-ᵍ`) and
  --   the admissibility (the pair's length field).
  RecP : Set
  RecP = Σ[ p ∈ ( U l × U l ) ] ( ( U s × U s ) )
  recP-val : RecP → ℕ
  recP-val ( ( u , v ) , ( w , w′ ) )
    = ( lenU {l} u Nat.+ lenU {s} w ) Nat.∸ ( lenU {l} v Nat.+ lenU {s} w′ )
  recP-P : RecP → Set
  recP-P ( ( u , v ) , ( w , w′ ) )
    = Σ[ d ∈ ( l ⊢ u >ᵍ v ) ]
        ( lenU {l} v Nat.+ lenU {s} w′ Nat.≤ lenU {l} u Nat.+ lenU {s} w )
  recP-P? : ( r : RecP ) → Dec (recP-P r)
  recP-P? ( ( u , v ) , ( w , w′ ) ) with dec-ᵍ l sf u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with (lenU {l} v Nat.+ lenU {s} w′) Nat.≤?
                       (lenU {l} u Nat.+ lenU {s} w)
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )
  poolP : List RecP
  poolP = pr ppool (pr tlist tlist)

  -- the ordered pair a record builds at the node (seq₁, no condition
  --   on the right trees); its gap IS the record value.
  recP-nrp : ( r : RecP ) → recP-P r → NRP node
  recP-nrp ( ( u , v ) , ( w , w′ ) ) ( d , le )
    = PairU {l} {s} {loc} u w
      , ( PairU {l} {s} {loc} v w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                               {u} {v} {w} {w′} d)
          , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
              (sym (flat-PairU-len {l} {s} {loc} {u} {w})) le ) )
  recP-gap : ( r : RecP ) → ( ad : recP-P r )
    → keyN {node} (recP-nrp r ad) ≡ recP-val r
  recP-gap ( ( u , v ) , ( w , w′ ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (flat-PairU-len {l} {s} {loc} {u} {w})
              (flat-PairU-len {l} {s} {loc} {v} {w′}))
            refl

  -- the record of a left pair at two SCAN LENGTHS (`atT` picks the
  --   tree at each, and `atT-eq` reproduces a realised length exactly).
  recL : ( u v : U l ) → ( x y : ℕ ) → RecP
  recL u v x y = ( ( u , v ) , ( atT s x , atT s y ) )
  recL-∈ : ( u v : U l ) → ( x y : ℕ )
    → x MinGap.∈l nums B → y MinGap.∈l nums B
    → recL u v x y MinGap.∈l poolP
  recL-∈ u v x y x∈ y∈
    = ∈-pr ppool (pr tlist tlist) ( u , v ) ( atT s x , atT s y )
        (∈-ppool u v)
        (∈-pr tlist tlist (atT s x) (atT s y) (∈-tlist x x∈) (∈-tlist y y∈))
  recL-P : ( u v : U l ) → ( x y : ℕ ) → ( d : l ⊢ u >ᵍ v )
    → ( lenU {l} v Nat.+ lenU {s} (atT s y)
       Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x) )
    → recP-P (recL u v x y)
  recL-P u v x y d le = d , le

  -- the tree `atT` picks at a REALISED length measures exactly that
  --   length (`at-dec` is the complete existence test).
  atT-len : ( a : ℕ ) → ( m : Sem (lenSL s) a ) → lenU {s} (atT s a) ≡ a
  atT-len a m = atT-eq s a (proj₁ (realize s a m)) (proj₂ (realize s a m))

  -- the arithmetic of a DEFICIT padding: at a left pair with
  --   |v| = |u| + suc δ and right lengths (n + e, n) whose difference e
  --   covers the deficit, the record IS admissible.
  -- Used by: seed-▷, fam-C.
  rw-pad : ( a e n : ℕ ) → ( a Nat.+ e ) Nat.+ n
         ≡ a Nat.+ ( n Nat.+ e )
  rw-pad a e n = trans (+-assoc a e n) (cong ( a Nat.+_ ) (+-comm e n))
  ad-def : ( u v : U l ) → ( n e δ : ℕ )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
         → ( e≥ : suc δ Nat.≤ e )
         → lenU {l} v Nat.+ n Nat.≤ lenU {l} u Nat.+ ( n Nat.+ e )
  ad-def u v n e δ eq e≥
       = subst ( lenU {l} v Nat.+ n Nat.≤_ ) (rw-pad (lenU {l} u) e n)
           (+-mono-≤ (subst ( λ z → z Nat.≤ lenU {l} u Nat.+ e ) (sym eq)
                          (+-monoʳ-≤ (lenU {l} u) e≥))
                   ≤-refl)

  -- the seed: an admissible record for the left's own ordered pair (the
  --   `rp?` witness). A length-ordered pair takes EQUAL right padding —
  --   it cancels in the length field, so the record is always
  --   admissible. A DEFICIT pair must be padded TOWARD the deficit, and
  --   `dist-ge` realizes a distance of at least `suc δ` inside the head
  --   bound, hence inside the scan range. Either way the search never
  --   comes back `none`.
  SeedP : Set
  SeedP = Σ[ r ∈ RecP ] ( r MinGap.∈l poolP × recP-P r )

  seed-◁ : ( u v : U l ) → ( d : l ⊢ u >ᵍ v )
         → ( le : lenU {l} v Nat.≤ lenU {l} u ) → SeedP
  seed-◁ u v d le = recL u v zero zero
                  , ( recL-∈ u v zero zero (z∈-nums B) (z∈-nums B)
                    , ( d , +-mono-≤ le ≤-refl ) )

  seed-▷ : ( u v : U l ) → ( δ : ℕ ) → ( d : l ⊢ u >ᵍ v )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) → SeedP
  seed-▷ u v δ d eq = recL u v (k Nat.+ e) k
                    , ( recL-∈ u v (k Nat.+ e) k
                          (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
                      , ( d , subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                            Nat.≤ lenU {l} u Nat.+ Y )
                                (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                                (ad-def u v k e δ eq e≥) ) )
    where
    -- the pump distance at the pair's deficit and the facts that put it
    --   inside the scan range: the deficit is a difference of left
    --   trees, hence at most `maxLen l`.
    dge  = dist-ge Ap per p+ cl hb hA (suc δ)
    e    = proj₁ dge
    ed   = proj₂ dge
    e-def = proj₁ ed
    inn  = proj₂ ed
    k    = proj₁ inn
    e≥   = proj₁ (proj₂ inn)
    k∈   = uA k (proj₁ (proj₂ (proj₂ inn)))
    kg   = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
    k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
    -- the pair's deficit is no more than the second tree's length, and
    --   every left tree is at most `maxLen l`, so the pump distance
    --   `per · suc δ` is inside the scan range.
    δ≤v : suc δ Nat.≤ lenU {l} v
    δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
    δ≤j : suc δ Nat.≤ suc j
    δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))

    e≤ : e Nat.≤ per Nat.* suc j
    e≤ rewrite e-def = *-monoʳ-≤ per δ≤j
    k≤B : k Nat.≤ B
    k≤B = ≤-trans k≤hb hb≤B
    k+e≤B : k Nat.+ e Nat.≤ B
    k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤) hb+P≤B

  seed : SeedP
  seed with prk l ( proj₁ rpW ) ( proj₁ (proj₂ rpW) )
  ...   | inj₁ le
      = seed-◁ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) ( proj₂ (proj₂ rpW) ) le
  ...   | inj₂ ( δ , eq )
      = seed-▷ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) δ
               ( proj₂ (proj₂ rpW) ) eq
  seedR : RecP
  seedR = proj₁ seed
  seed∈ : seedR MinGap.∈l poolP
  seed∈ = proj₁ (proj₂ seed)
  seed-P : recP-P seedR
  seed-P = proj₂ (proj₂ seed)

  -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the pair's
  --   own length field read through the embedding equations.
  inv2P : ( e e′ : U l ) → ( u₂ v₂ : U s )
    → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
    → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} e′ v₂)))
           Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} e u₂))) )
    → Σ[ q₂ ∈ NRP s ]
        ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
        Nat.≤ gapP node ( PairU {l} {s} {loc} e u₂
                        , PairU {l} {s} {loc} e′ v₂ ) )
  inv2P e e′ u₂ v₂ d₂ eq le
    = inv-NRP-●ˢ {l = l} {s} {loc} {e} {e′} {u₂} {v₂}
        (subst₂ _≤_
           (flat-PairU-len {l} {s} {loc} {e′} {v₂})
           (flat-PairU-len {l} {s} {loc} {e} {u₂}) le)
        eq d₂

  buildP : SR recP-val recP-P poolP → MGP node
  buildP (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-qP ks f₂ f₁
                                                          eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = recP-nrp rwin adwin , ( recP-val rwin , recP-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- arithmetic: the two summands of a monus argument may be swapped,
    --   and a COMMON padding cancels on either side.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    cancelˡ : ( m n o : ℕ )
      → ( m Nat.+ n ) Nat.∸ ( m Nat.+ o ) ≡ n Nat.∸ o
    cancelˡ = [m+n]∸[m+o]≡n∸o
    cancelʳ : ( m n o : ℕ )
      → ( n Nat.+ m ) Nat.∸ ( o Nat.+ m ) ≡ n Nat.∸ o
    cancelʳ m n o = trans (cong₂ ( Nat._∸_ ) (+-comm n m) (+-comm o m))
                      (cancelˡ m n o)

    -- the difference of an admissible right padding is bounded by the
    --   left pair's OWN gap (which `maxLen l` then bounds).
    gap-bd : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a → n Nat.≤ m
      → b Nat.∸ a Nat.≤ m Nat.∸ n
    gap-bd n m a b le n≤m
      = subst₂ _≤_ eq₁ eq₂ (∸-monoˡ-≤ a (∸-monoˡ-≤ n le))
      where
      eq₁ : ( ( n Nat.+ b ) Nat.∸ n ) Nat.∸ a ≡ b Nat.∸ a
      eq₁ = cong ( λ w → w Nat.∸ a ) (m+n∸m≡n n b)
      rhs : ( m Nat.+ a ) Nat.∸ n ≡ ( m Nat.∸ n ) Nat.+ a
      rhs = trans (cong ( λ w → w Nat.∸ n )
                  (cong ( λ w → w Nat.+ a ) (sym (m+[n∸m]≡n n≤m))))
                (trans (cong ( λ w → w Nat.∸ n ) (+-assoc n (m Nat.∸ n) a))
                       (m+n∸m≡n n ((m Nat.∸ n) Nat.+ a)))
      eq₂ : ( ( m Nat.+ a ) Nat.∸ n ) Nat.∸ a ≡ m Nat.∸ n
      eq₂ = trans (cong ( λ w → w Nat.∸ a ) rhs) (m+n∸n≡m (m Nat.∸ n) a)

    -- equal right padding is CHEAPER for a pair whose own trees run
    --   the other way (|v₂| < |u₂|).
    pad-min : ( lu lv a b L : ℕ ) → lv Nat.≤ lu → b Nat.≤ a
      → ( lu Nat.+ L ) Nat.∸ ( lv Nat.+ L )
      Nat.≤ ( lu Nat.+ a ) Nat.∸ ( lv Nat.+ b )
    pad-min lu lv a b L lv≤lu b≤a
      = ≤-trans (subst₂ _≤_ (sym (cancelʳ L lu lv)) (sym (cancelʳ a lu lv))
                       ≤-refl)
                  (∸-monoʳ-≤ {m = lv Nat.+ b} {n = lv Nat.+ a}
                     ( lu Nat.+ a ) (+-mono-≤ ≤-refl b≤a))

    -- the pair's own length field, read through the embeddings.
    ad₀ : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → lenU {l} v Nat.+ lenU {s} v₂ Nat.≤ lenU {l} u Nat.+ lenU {s} u₂
    ad₀ u v u₂ v₂ le
      = subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v} {v₂})
          (flat-PairU-len {l} {s} {loc} {u} {u₂}) le

    -- the seq₁ family, CASE A: the pair's right padding sits at
    --   (a, b) with a ≤ b. That pair of right LENGTHS descends
    --   (`dist-ub`) to one inside the scan range at the SAME
    --   difference c, and the record built from it has EXACTLY the
    --   pair's gap — both paddings cancel to `|u| ∸ (|v| + c)`.
    fam-A : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( a≤b : lenU {s} u₂ Nat.≤ lenU {s} v₂ )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-A u v u₂ v₂ d le ord a≤b ma mb
        with dist-ub Ap per p+ cl hb hA
            ( lenU {s} v₂ Nat.∸ lenU {s} u₂ ) (lenU {s} u₂) ma
            ( subst ( Sem Ap ) (sym (m+[n∸m]≡n a≤b)) mb )
    ...   | x , ( xm , ( xmg , x≤hb ) )
        = subst ( numG wg Nat.≤_ ) val-A
            (≤-trans f₁
               (best (recL u v x y)
                  (recL-∈ u v x y (∈-nums x B x∈B) (∈-nums y B y∈B))
                  (recL-P u v x y d adm)))
      where
      c : ( u₂ v₂ : U s ) → ℕ
      c u₂ v₂ = lenU {s} v₂ Nat.∸ lenU {s} u₂
      y : ℕ
      y = x Nat.+ c u₂ v₂

      -- the descent stays inside the scan range: the difference of an
      --   admissible padding is at most the left pair's own gap, and
      --   that is at most `maxLen l`.
      c≤ : c u₂ v₂ Nat.≤ lenU {l} u Nat.∸ lenU {l} v
      c≤ = gap-bd (lenU {l} v) (lenU {l} u) (lenU {s} u₂) (lenU {s} v₂)
             (ad₀ u v u₂ v₂ le) ord
      c≤u : c u₂ v₂ Nat.≤ lenU {l} u
      c≤u = ≤-trans c≤ (m∸n≤m (lenU {l} u) (lenU {l} v))
      c≤j : c u₂ v₂ Nat.≤ j
      c≤j = ≤-trans c≤u (len-MaxLen mj u)
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb hb≤B
      y∈B : y Nat.≤ B
      y∈B = ≤-trans (+-mono-≤ x≤hb (≤-trans c≤j j≤pj)) hb+P≤B

      -- the record is admissible (the padding is no longer than the
      --   left pair's gap) and its value IS the pair's gap.
      atT-x : lenU {s} (atT s x) ≡ x
      atT-x = atT-eq s x (proj₁ (realize s x (uA x xm)))
                  (proj₂ (realize s x (uA x xm)))
      atT-y : lenU {s} (atT s y) ≡ y
      atT-y = atT-eq s y (proj₁ (realize s y (uA y xmg)))
                  (proj₂ (realize s y (uA y xmg)))
      aux : lenU {l} v Nat.+ c u₂ v₂ Nat.≤ lenU {l} u
      aux = subst ( lenU {l} v Nat.+ c u₂ v₂ Nat.≤_ )
              (m+[n∸m]≡n ord) (+-mono-≤ ≤-refl c≤)
      swl : lenU {l} v Nat.+ ( x Nat.+ c u₂ v₂ )
            ≡ ( lenU {l} v Nat.+ c u₂ v₂ ) Nat.+ x
      swl = trans (swp (lenU {l} v) x (c u₂ v₂))
              (+-comm x (lenU {l} v Nat.+ c u₂ v₂))
      adm : lenU {l} v Nat.+ lenU {s} (atT s y)
            Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x)
      adm = subst₂ ( λ A B → lenU {l} v Nat.+ A Nat.≤ lenU {l} u Nat.+ B )
              (sym atT-y) (sym atT-x)
              (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ x ) (sym swl)
                 (+-mono-≤ aux ≤-refl))
      val₁ : recP-val (recL u v x y)
             ≡ ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
      val₁ = cong₂ ( Nat._∸_ ) (cong ( λ w → lenU {l} u Nat.+ w ) atT-x)
               (cong ( λ w → lenU {l} v Nat.+ w ) atT-y)
      val₂ : ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₂ = trans (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) x)
                     (swp (lenU {l} v) x (c u₂ v₂)))
                     (cancelˡ x (lenU {l} u) (lenU {l} v Nat.+ c u₂ v₂))
      val₃ : ( lenU {l} u Nat.+ lenU {s} u₂ )
               Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₃ = trans
               (trans (cong₂ ( Nat._∸_ ) refl
                       (cong ( λ w → lenU {l} v Nat.+ w )
                          (sym (m+[n∸m]≡n a≤b))))
                      (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) (lenU {s} u₂))
                        (swp (lenU {l} v) (lenU {s} u₂) (c u₂ v₂))))
               (cancelˡ (lenU {s} u₂) (lenU {l} u)
                  (lenU {l} v Nat.+ c u₂ v₂))
      val-A : recP-val (recL u v x y)
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-A = trans (trans val₁ val₂) (sym val₃)

    -- the seq₁ family, CASE B: the padding runs the OTHER way
    --   (|v₂| < |u₂|), so the pair's gap is at least the left pair's
    --   own — and the equal-padding record of the SAME left pair
    --   realises that gap: the padding cancels, no special right tree
    --   is needed.
    fam-B : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬ab : ¬ ( lenU {s} u₂ Nat.≤ lenU {s} v₂ ) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-B u v u₂ v₂ d le ord ¬ab
      = ≤-trans (≤-trans f₁
                   (best (recL u v zero zero)
                      (recL-∈ u v zero zero (z∈-nums B) (z∈-nums B))
                      (recL-P u v zero zero d (+-mono-≤ ord ≤-refl))))
                  (pad-min ( lenU {l} u ) ( lenU {l} v ) ( lenU {s} u₂ )
                     ( lenU {s} v₂ ) ( lenU {s} (atT s zero) )
                     ord (<⇒≤ (≰⇒> ¬ab)))

    -- the DEFICIT padding difference: an admissible deficit pair is
    --   padded TOWARD the deficit, so its right padding has this
    --   positive difference.
    -- Used by: fam-C.
    fam-C-c : ( u₂ v₂ : U s ) → ℕ
    fam-C-c u₂ v₂ = lenU {s} u₂ Nat.∸ lenU {s} v₂

    -- an admissible DEFICIT pair's right padding difference covers its
    --   deficit: `suc δ + |v₂| ≤ |u₂|`.
    -- Used by: fam-C-ord, fam-C.
    ad-cov : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → suc δ Nat.+ lenU {s} v₂ Nat.≤ lenU {s} u₂
    ad-cov u v u₂ v₂ le δ eq
        = +-cancelˡ-≤ (lenU {l} u) ( suc δ Nat.+ lenU {s} v₂ ) (lenU {s} u₂)
            (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
               (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))
               (subst ( λ w → w Nat.+ lenU {s} v₂
                           Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
                  eq (ad₀ u v u₂ v₂ le)))

    -- the other padding direction is impossible: it would need
    --   `|v| ≤ |u|`, and a deficit pair has `|v| = |u| + suc δ`.
    -- Used by: fam-C.
    fam-C-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → lenU {s} v₂ Nat.≤ lenU {s} u₂
    fam-C-ord u v u₂ v₂ le δ eq with (lenU {s} v₂) Nat.≤? (lenU {s} u₂)
    ...   | yes v₂≤u₂ = v₂≤u₂
    ...   | no ¬v₂≤u₂
        = ⊥-elim (¬v₂≤u₂ (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                           (ad-cov u v u₂ v₂ le δ eq)))

    -- CASE C — the DEFICIT pair (`|v| = |u| + suc δ`). Its right
    --   padding must run TOWARD the deficit, and its gap is then
    --   EXACTLY `c ∸ suc δ` where `c` is the difference of the right
    --   lengths: no position of the pair changes it, so the record
    --   family has to contain a record at a SMALL difference. The
    --   descent (`dist-ub`) keeps the difference `c`; while the
    --   descended pair stays inside the scan range its OWN record
    --   reproduces the gap. When it does not, the pair sits far above
    --   the head bound — its difference `c` exceeds the whole pump
    --   range `per · suc (maxLen l)` — and the pump distance
    --   `per · suc δ`, which `Semilinear.dist-ge` realizes below the
    --   head bound, gives an admissible record of strictly smaller
    --   value.
    fam-C : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ )
      → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-C u v u₂ v₂ d le δ eq ma mb
        with dist-ub Ap per p+ cl hb hA (fam-C-c u₂ v₂)
            ( lenU {s} v₂ ) mb
            ( subst ( Sem Ap )
                (sym (m+[n∸m]≡n (fam-C-ord u v u₂ v₂ le δ eq))) ma )
    ...   | x , ( xm , ( xg , x≤hb ) )
        = case-≤ ( ( x Nat.+ c ) Nat.≤? B )
      where
      c : ℕ
      c = fam-C-c u₂ v₂

      -- the pump distance at the deficit: `dist-ge` states it (`e-def`)
      --   and realizes it with its first value at or below the head
      --   bound.
      dge = dist-ge Ap per p+ cl hb hA (suc δ)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      e≥ = proj₁ (proj₂ inn)
      k∈ = uA k (proj₁ (proj₂ (proj₂ inn)))
      kg = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))

      -- the pair's deficit is a difference of left trees, hence at most
      --   `maxLen l`, and the pump distance is inside the scan bound.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      e≤pd : e Nat.≤ per Nat.* suc j
      e≤pd rewrite e-def = *-monoʳ-≤ per δ≤j
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb hb≤B
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb hb≤B
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤pd) hb+P≤B

      -- admissibility bounds the padding difference BELOW by the deficit.
      δ≤c : suc δ Nat.≤ c
      δ≤c = subst ( λ w → w Nat.≤ c )
                (m+n∸n≡m (suc δ) (lenU {s} v₂))
                (∸-monoˡ-≤ (lenU {s} v₂) (ad-cov u v u₂ v₂ le δ eq))

      -- the DEFICIT length rewrite: the padding moves to the right side.
      rw-l : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
                 ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-l n = trans (cong ( λ w → w Nat.+ n ) eq)
               (trans (+-assoc (lenU {l} u) (suc δ) n)
                 (trans (cong ( lenU {l} u Nat.+_ ) (+-comm (suc δ) n))
                   (sym (+-assoc (lenU {l} u) n (suc δ)))))
      -- the node pair's gap is the difference MINUS the deficit.
      gap-C : ( lenU {l} u Nat.+ lenU {s} u₂ )
              Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
            ≡ c Nat.∸ suc δ
      gap-C = trans (cong₂ ( Nat._∸_ ) refl
                      (trans (rw-l (lenU {s} v₂))
                        (+-assoc (lenU {l} u) (lenU {s} v₂) (suc δ))))
                (trans (cancelˡ (lenU {l} u) (lenU {s} u₂)
                          (lenU {s} v₂ Nat.+ suc δ))
                  (sym (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))))

      -- INSIDE the scan range: the descended record, whose value IS the
      --   pair's gap.
      val-C : recP-val (recL u v (x Nat.+ c) x) ≡ c Nat.∸ suc δ
      val-C rewrite atT-len x (uA x xm) | atT-len (x Nat.+ c) (uA (x Nat.+ c) xg)
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) x c)) (rw-l x))
                (cancelˡ (lenU {l} u Nat.+ x) c (suc δ))
      ad-C : recP-P (recL u v (x Nat.+ c) x)
      ad-C = recL-P u v (x Nat.+ c) x d
               (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                  (sym (atT-len x (uA x xm)))
                  (sym (atT-len (x Nat.+ c) (uA (x Nat.+ c) xg)))
                  (ad-def u v x c δ eq δ≤c))
      yes-◁ : x Nat.+ c Nat.≤ B → numG wg Nat.≤ c Nat.∸ suc δ
      yes-◁ x≤B = subst ( numG wg Nat.≤_ ) val-C
                    (≤-trans f₁
                       (best (recL u v (x Nat.+ c) x)
                          (recL-∈ u v (x Nat.+ c) x
                             (∈-nums (x Nat.+ c) B x≤B)
                             (∈-nums x B (≤-trans (m≤m+n x c) x≤B))) ad-C))

      -- OUTSIDE it: the pair's own difference `c` is above the whole
      --   pump range, so the record at the pump distance wins.
      val-ge : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-ge rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-l k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq e≥))
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
      e-bd : ¬ ( x Nat.+ c Nat.≤ B ) → e Nat.∸ suc δ < c Nat.∸ suc δ
      e-bd ¬x≤B = ∸-monoˡ-< (≤-<-trans e≤pd
                        (+-cancelˡ-< x (per Nat.* suc j) c
                           (≤-<-trans (≤-trans (+-mono-≤ x≤hb ≤-refl) hb+P≤B) (≰⇒> ¬x≤B)))) e≥
      no-◁ : ¬ ( x Nat.+ c Nat.≤ B ) → numG wg Nat.≤ c Nat.∸ suc δ
      no-◁ ¬x≤B =
        <⇒≤ (≤-<-trans (subst ( numG wg Nat.≤_ ) val-ge
                        (≤-trans f₁
                           (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
                   (e-bd ¬x≤B))

      -- the two cases of the scan bound.
      case-≤ : Dec ( x Nat.+ c Nat.≤ B )
        → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                         Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      case-≤ (yes x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (yes-◁ x≤B)
      case-≤ (no ¬x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (no-◁ ¬x≤B)
    -- the LENGTH-ORDERED branch: which way the right padding runs.
    -- Used by: fam1P.
    fam1P-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ord u v u₂ v₂ d le ord ma mb
        with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes a≤b = fam-A u v u₂ v₂ d le ord a≤b ma mb
    ...   | no ¬ab  = fam-B u v u₂ v₂ d le ord ¬ab

    -- the seq₁ family AT THE PUMPED BRANCH (both right trees realized
    --   there): first the shape of the LEFT pair — length-ordered (then
    --   its padding runs one way, CASE A the descended record of the
    --   branch's own descent, or the other, CASE B the equal record) or
    --   DEFICIT (CASE C at the branch's pump data).
    -- Used by: fam1P.
    fam1P-b : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-b u v u₂ v₂ d le ma mb with prk l u v
    ...   | inj₁ ord        = fam1P-ord u v u₂ v₂ d le ord ma mb
    ...   | inj₂ ( δ , eq ) = fam-C u v u₂ v₂ d le δ eq ma mb

    -- the TRIVIAL arm: both right trees are at scanned lengths, so the
    --   pair's OWN lengths are in the pool and `atT` reproduces them
    --   exactly — a record with exactly the pair's gap, no matter which
    --   branches carry the lengths.
    -- Used by: fam1P.
    fam-T : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( u₂≤B : lenU {s} u₂ Nat.≤ B ) → ( v₂≤B : lenU {s} v₂ Nat.≤ B )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-T u v u₂ v₂ d le u₂≤B v₂≤B
        = subst ( numG wg Nat.≤_ ) val-T
            (≤-trans f₁
               (best (recL u v (lenU {s} u₂) (lenU {s} v₂))
                  (recL-∈ u v (lenU {s} u₂) (lenU {s} v₂)
                     (∈-nums (lenU {s} u₂) B u₂≤B)
                     (∈-nums (lenU {s} v₂) B v₂≤B))
                  (recL-P u v (lenU {s} u₂) (lenU {s} v₂) d
                     (subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                  Nat.≤ lenU {l} u Nat.+ Y )
                        (sym (atT-len (lenU {s} v₂) (len∈ v₂)))
                        (sym (atT-len (lenU {s} u₂) (len∈ u₂)))
                        (ad₀ u v u₂ v₂ le)))))
      where
      val-T : recP-val (recL u v (lenU {s} u₂) (lenU {s} v₂))
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-T = cong₂ ( Nat._∸_ )
                (cong ( λ w → lenU {l} u Nat.+ w )
                   (atT-len (lenU {s} u₂) (len∈ u₂)))
                (cong ( λ w → lenU {l} v Nat.+ w )
                   (atT-len (lenU {s} v₂) (len∈ v₂)))

    -- the arm for a DEFICIT pair whose right trees land in DIFFERENT
    --   branches: the first in the pumped branch OUTSIDE the scan, the
    --   second at a bounded length. Admissibility then makes its
    --   padding difference EXCEED the whole pump range (the first
    --   length is past the scan, the second inside the bound), and the
    --   record AT the pump distance `per · suc j` — realized by
    --   `dist-ge` below the head bound, admissible since `suc δ ≤
    --   suc j` — has value `per · suc j ∸ suc δ`, no more than the
    --   pair's gap `(|u₂| ∸ |v₂|) ∸ suc δ`.
    -- Used by: fam1P.
    fam-X : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → ( u₂>B : ¬ ( lenU {s} u₂ Nat.≤ B ) )
      → ( v₂≤u : lenU {s} v₂ Nat.≤ ub )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-X u v u₂ v₂ d le δ eq u₂>B v₂≤u
        = subst ( numG wg Nat.≤_ ) gap-eq
            (≤-trans (subst ( numG wg Nat.≤_ ) val-X
                       (≤-trans f₁
                          (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
               (∸-monoˡ-≤ (suc δ) e≤D))
      where
      -- the pump distance at the top of the range, with its witness
      --   below the head bound.
      dge = dist-ge Ap per p+ cl hb hA (suc j)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      sj≤e = proj₁ (proj₂ inn)
      k∈ = uA k (proj₁ (proj₂ (proj₂ inn)))
      kg = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
      e≤ : e Nat.≤ per Nat.* suc j
      e≤ rewrite e-def = ≤-refl
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb hb≤B
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤) hb+P≤B
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)

      -- the pair's deficit is at most `maxLen l`, so the pump distance
      --   covers it: the record is admissible.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      rw-lX : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
              ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-lX n = trans (cong ( λ w → w Nat.+ n ) eq)
                (trans (+-assoc (lenU {l} u) (suc δ) n)
                  (trans (cong ( λ z → lenU {l} u Nat.+ z )
                          (+-comm (suc δ) n))
                    (sym (+-assoc (lenU {l} u) n (suc δ)))))
      val-X : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-X rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-lX k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq (≤-trans δ≤j sj≤e)))

      -- the pair's own padding difference exceeds the pump range: the
      --   first length is beyond the scan and the second is bounded.
      ub≤⊔ : ub Nat.≤ hb Nat.⊔ ub
      ub≤⊔ = m≤n⊔m hb ub
      eq-sucB : suc (per Nat.* suc j) Nat.+ (hb Nat.⊔ ub) ≡ suc B
      eq-sucB = trans (+-comm (suc (per Nat.* suc j)) (hb Nat.⊔ ub))
                  (+-suc (hb Nat.⊔ ub) (per Nat.* suc j))
      e≤D : e Nat.≤ lenU {s} u₂ Nat.∸ lenU {s} v₂
      e≤D = ≤-trans
              (≤-trans (≤-trans e≤
                          (m≤n⇒m≤1+n (≤-refl {x = per Nat.* suc j})))
                 (m≤m+n (suc (per Nat.* suc j)) ((hb Nat.⊔ ub) Nat.∸ ub)))
              (≤-trans (subst ( suc (per Nat.* suc j)
                              Nat.+ ((hb Nat.⊔ ub) Nat.∸ ub) Nat.≤_ )
                         eq-sub ≤-refl)
                 (≤-trans (∸-monoʳ-≤ (suc B) v₂≤u)
                    (∸-monoˡ-≤ (lenU {s} v₂) (≰⇒> u₂>B))))
        where
        eq-sub : suc (per Nat.* suc j) Nat.+ ((hb Nat.⊔ ub) Nat.∸ ub)
               ≡ suc B Nat.∸ ub
        eq-sub = trans (sym (+-∸-assoc (suc (per Nat.* suc j)) ub≤⊔))
                   (cong ( λ w → w Nat.∸ ub ) eq-sucB)

      -- the pump record's value is the pair's gap with a smaller
      --   padding difference.
      gap-eq : ( lenU {s} u₂ Nat.∸ lenU {s} v₂ ) Nat.∸ suc δ
             ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                 Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      gap-eq = trans (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))
               (trans (cong ( lenU {s} u₂ Nat.∸_ )
                      (+-comm (lenU {s} v₂) (suc δ)))
                 (sym (trans
                   (cong ( λ w → ( lenU {l} u Nat.+ lenU {s} u₂ ) Nat.∸ w )
                     (trans (cong ( λ w → w Nat.+ lenU {s} v₂ ) eq)
                        (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))))
                   ([m+n]∸[m+o]≡n∸o (lenU {l} u) (lenU {s} u₂)
                      (suc δ Nat.+ lenU {s} v₂)))))

    -- the ordered PAIR in the bounded-first split: the padding
    --   difference `|v₂| ∸ |u₂|` is at most `|u| ∸ |v|`, hence at most
    --   `maxLen l`, inside the pump range; then the pumped length
    --   `|v₂| ≤ |u₂| + (|v₂| ∸ |u₂|)` is bounded after all.
    -- Used by: fam1P-ΔB.
    fam1P-ΔB-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( na : Sem Ab (lenU {s} u₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔB-ord u v u₂ v₂ d le ord ¬≤B na = ⊥-elim (¬≤B (⊔-lub u₂≤B v₂≤B))
      where
      u₂≤B : lenU {s} u₂ Nat.≤ B
      u₂≤B = ≤-trans (bB (lenU {s} u₂) na) ub≤B
      c≤ : lenU {s} v₂ Nat.∸ lenU {s} u₂ Nat.≤ per Nat.* suc j
      c≤ = ≤-trans (gap-bd (lenU {l} v) (lenU {l} u)
                        (lenU {s} u₂) (lenU {s} v₂)
                        (ad₀ u v u₂ v₂ le) ord)
                 (≤-trans (m∸n≤m (lenU {l} u) (lenU {l} v))
                    (≤-trans (len-MaxLen mj u) j≤pj))
      sum≤B : lenU {s} u₂ Nat.+ ( lenU {s} v₂ Nat.∸ lenU {s} u₂ )
              Nat.≤ B
      sum≤B = ≤-trans (+-mono-≤ (bB (lenU {s} u₂) na) c≤) ub+P≤B
      v₂≤B : lenU {s} v₂ Nat.≤ B
      v₂≤B with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
      ...   | yes u₂≤v₂ = subst ( λ w → w Nat.≤ B )
                        (m+[n∸m]≡n u₂≤v₂) sum≤B
      ...   | no ¬u₂≤v₂ = ≤-trans (<⇒≤ (≰⇒> ¬u₂≤v₂))
                      (≤-trans (bB (lenU {s} u₂) na) ub≤B)

    -- the SPLIT arm, BOUNDED branch first: IMPOSSIBLE. An ordered pair
    --   has its padding difference bounded by `maxLen l` (admissibility),
    --   so the pumped length is inside the scan after all; a DEFICIT
    --   pair has its SECOND tree the longer one (admissibility again),
    --   and that length is bounded.
    -- Used by: fam1P.
    fam1P-ΔB : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( na : Sem Ab (lenU {s} u₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔB u v u₂ v₂ d le ¬≤B na with prk l u v
    ...   | inj₁ ord        = fam1P-ΔB-ord u v u₂ v₂ d le ord ¬≤B na
    ...   | inj₂ ( δ , eq ) = ⊥-elim (¬≤B
            (⊔-lub (≤-trans (bB (lenU {s} u₂) na) ub≤B)
               (≤-trans (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                  (ad-cov u v u₂ v₂ le δ eq))
                  (≤-trans (bB (lenU {s} u₂) na) ub≤B))))

    -- the ordered PAIR in the pumped-first split: at most the bounded
    --   second length both lengths are bounded, against the split test;
    --   beyond it, the equal-padding arm `fam-B`.
    -- Used by: fam1P-ΔA.
    fam1P-ΔA-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( nb : Sem Ab (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔA-ord u v u₂ v₂ d le ord ¬≤B nb
        with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes u₂≤v₂ = ⊥-elim (¬≤B
                (⊔-lub (≤-trans u₂≤v₂ (≤-trans (bB (lenU {s} v₂) nb) ub≤B))
                       (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
    ...   | no ¬u₂≤v₂ = fam-B u v u₂ v₂ d le ord ¬u₂≤v₂

    -- the SPLIT arm, PUMPED branch first. A DEFICIT pair takes the
    --   pump-distance arm `fam-X` (its first length is beyond the scan:
    --   the split test failed and the second length is bounded). An
    --   ordered pair with the first length at most the second is
    --   contradicted (then both lengths are bounded); otherwise the
    --   equal-padding arm `fam-B`.
    -- Used by: fam1P.
    fam1P-ΔA : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( nb : Sem Ab (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔA u v u₂ v₂ d le ¬≤B nb with prk l u v
    ...   | inj₁ ord        = fam1P-ΔA-ord u v u₂ v₂ d le ord ¬≤B nb
    ...   | inj₂ ( δ , eq )
        = fam-X u v u₂ v₂ d le δ eq
            (λ u₂≤B → ¬≤B (⊔-lub u₂≤B
              (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
            (bB (lenU {s} v₂) nb)

    -- the seq₁ family at a PUMP-BOUNDED right (flat or nested view):
    --   first the trivial arm
    --   (both right lengths inside the scan range, any branches);
    --   otherwise the branch view of the two derivations. SAME pumped
    --   branch: the §6.3 argument at that branch's pump data. SAME
    --   bounded branch: contradicted, its bound sits inside the scan.
    --   SPLIT across the branches: a length-ordered pair either has
    --   both lengths bounded (contradicted again, admissibility bounds
    --   the padding difference by `maxLen l`) or takes the
    --   equal-padding arm; a DEFICIT pair takes the pump-distance arm
    --   `fam-X` (the other split direction is contradicted: an
    --   admissible deficit pair has its FIRST tree the longer one).
    -- Used by: min-qP.
    fam1P : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P u v u₂ v₂ d le
        with (lenU {s} u₂ Nat.⊔ lenU {s} v₂) Nat.≤? B
    ...   | yes ≤B
        = fam-T u v u₂ v₂ d le
            (≤-trans (m≤m⊔n (lenU {s} u₂) (lenU {s} v₂)) ≤B)
            (≤-trans (m≤n⊔m (lenU {s} u₂) (lenU {s} v₂)) ≤B)
    ...   | no ¬≤B with brkV (lenU {s} u₂) (len∈ u₂)
                      | brkV (lenU {s} v₂) (len∈ v₂)
    ...     | inj₁ ma | inj₁ mb = fam1P-b u v u₂ v₂ d le ma mb
    ...     | inj₂ na | inj₂ nb = ⊥-elim (¬≤B
            (⊔-lub (≤-trans (bB (lenU {s} u₂) na) ub≤B)
                   (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
    ...     | inj₁ ma | inj₂ nb = fam1P-ΔA u v u₂ v₂ d le ¬≤B nb
    ...     | inj₂ na | inj₁ mb = fam1P-ΔB u v u₂ v₂ d le ¬≤B na


    -- the split of a node pair on the DERIVATION: seq₁ (the pair,
    --   matched by a pool record) or seq₂ (the right factor's own
    --   pair, bounded by its KNOWN status, or contradicted when `s`
    --   has no pairs).
    min-qP : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-qP ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                {u₁} {v₁} {u₂} {v₂} d₁)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
              (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
              (ineqA eq-c (fam1P u₁ v₁ u₂ v₂ d₁ le))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                            f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2P e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
  buildP (none noq) = ⊥-elim (noq seedR seed∈ seed-P)
-- Purpose: dispatch the MIXED-UNION arms of §6.3: find the PUMP-BOUNDED
--   view of the right factor's side — FLAT (one pumped branch beside one
--   bounded one) or NESTED (one pumped leaf anywhere in the `+` spine,
--   every other branch bounded, the branch views glued by
--   `nest∪ˡ`/`nest∪ʳ`) — and run the mixed search with that view. A
--   side already merged to ONE pump (or one bound) is decided by
--   `●-min-pair` itself.
-- Used by: ●-min-pair (the union clause).
●-min-pair-∪-go : ( l s : RE ) → ( loc : ℕ )
  → ( sf : StarFree l ) → ( rpW : RP l )
  → ( ks : KGap s ) → ( j : ℕ ) → ( mj : MaxLen l j )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-∪-go l s loc sf rpW ks j mj with mix-union-go s
...   | just ( mn sp pd ub bB ) = ●-min-pair-∪ l s sf loc rpW ks j mj
                                    sp pd ub bB
...   | nothing = nothing

-- Purpose: the exact positive minimum at `l ● s` over a STAR-FREE left
--   (ordered pairs of EITHER length shape) and an unbounded right: a
--   PUMP side runs the record minimum over the pair-set pool here,
--   folded against the right factor's KNOWN status; a MIXED-UNION side
--   — one pumped branch beside a bounded one, or one pumped LEAF
--   anywhere in a NESTED `+` spine with the other branches bounded —
--   hands the same search to
--   `●-min-pair-∪` through the `●-min-pair-∪-go` dispatch, at the
--   LARGER of the branch bounds. `nothing` when the right's side has
--   neither shape (no computable description at all, or TWO pumped
--   leaves — immaterial there: the right's own status is 0 and the
--   zero rule `mgp-●-0ʳ` settles the node before this dispatch) or
--   the left has
--   no known maximum tree length. No status
--   for the LEFT is asked for: the pool covers every pair of it.
-- Used by: ●-min-pair-go.
●-min-pair : ( l s : RE ) → ( sf : StarFree l ) → ( loc : ℕ )
  → ( rpW : RP l ) → ( ks : KGap s )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair l s sf loc rpW ks with Sem-side (lenSL s) | bounds l
...   | nothing | _ = nothing
...   | _ | inj₁ u¬ = nothing
...   | just sd | inj₂ ( j , ( _ , ( mj , _ ) ) )
      with s | pmp-side (lenSL s) sd
...     | s@ ( _ + _ ` _ ) | nothing
          = ●-min-pair-∪-go l s loc sf rpW ks j mj
...     | _ | nothing = nothing
...     | s | just ( per , ( hb , ( p+ , ( cl , hA ) ) ) )
          = just ( buildP (srch RecP recP-val recP-P recP-P? poolP) )
  where
  node : RE
  node = l ● s ` loc

  -- the scan bound: the side's head bound, plus the largest distance a
  --   record ever needs. `maxLen l` bounds every left tree, so a
  --   length-ordered pair's padding carries a difference of at most `j`
  --   (`gap-bd` below), and the deficit pair at deficit δ is recorded at
  --   the pump distance `per · suc δ` with `suc δ ≤ suc j`.
  B : ℕ
  B = hb Nat.+ (per Nat.* suc j)

  -- the pump range covers `maxLen l` itself: the period is positive.
  -- Used by: fam-A (the padding difference is inside the scan range).
  j≤pj : j Nat.≤ per Nat.* suc j
  j≤pj = ≤-trans (m≤n⇒m≤1+n ≤-refl) (d≤p*d per p+ (suc j))

  -- the pair list and the tree list: the first is COMPLETE (`allTrees∈`
  --   and `allPairs∈` — a star-free regex has finitely many trees, all
  --   listed), the second carries a tree at every scanned length.
  llist : List ( U l )
  llist = allTrees l sf
  ppool : List ( U l × U l )
  ppool = allPairs llist
  ∈-ppool : ( u v : U l ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ l sf u) (allTrees∈ l sf v)
  tlist : List ( U s )
  tlist = List.map (atT s) (nums B)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums B → atT s a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map (atT s) (nums B) a∈

  -- the records: a left pair plus the two right trees; P carries the
  --   left PAIR (the derivation is data now, decided by `dec-ᵍ`) and
  --   the admissibility (the pair's length field).
  RecP : Set
  RecP = Σ[ p ∈ ( U l × U l ) ] ( ( U s × U s ) )
  recP-val : RecP → ℕ
  recP-val ( ( u , v ) , ( w , w′ ) )
    = ( lenU {l} u Nat.+ lenU {s} w ) Nat.∸ ( lenU {l} v Nat.+ lenU {s} w′ )
  recP-P : RecP → Set
  recP-P ( ( u , v ) , ( w , w′ ) )
    = Σ[ d ∈ ( l ⊢ u >ᵍ v ) ]
        ( lenU {l} v Nat.+ lenU {s} w′ Nat.≤ lenU {l} u Nat.+ lenU {s} w )
  recP-P? : ( r : RecP ) → Dec (recP-P r)
  recP-P? ( ( u , v ) , ( w , w′ ) ) with dec-ᵍ l sf u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with (lenU {l} v Nat.+ lenU {s} w′) Nat.≤?
                       (lenU {l} u Nat.+ lenU {s} w)
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )
  poolP : List RecP
  poolP = pr ppool (pr tlist tlist)

  -- the ordered pair a record builds at the node (seq₁, no condition
  --   on the right trees); its gap IS the record value.
  recP-nrp : ( r : RecP ) → recP-P r → NRP node
  recP-nrp ( ( u , v ) , ( w , w′ ) ) ( d , le )
    = PairU {l} {s} {loc} u w
      , ( PairU {l} {s} {loc} v w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                               {u} {v} {w} {w′} d)
          , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
              (sym (flat-PairU-len {l} {s} {loc} {u} {w})) le ) )
  recP-gap : ( r : RecP ) → ( ad : recP-P r )
    → keyN {node} (recP-nrp r ad) ≡ recP-val r
  recP-gap ( ( u , v ) , ( w , w′ ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (flat-PairU-len {l} {s} {loc} {u} {w})
              (flat-PairU-len {l} {s} {loc} {v} {w′}))
            refl

  -- the record of a left pair at two SCAN LENGTHS (`atT` picks the
  --   tree at each, and `atT-eq` reproduces a realised length exactly).
  recL : ( u v : U l ) → ( x y : ℕ ) → RecP
  recL u v x y = ( ( u , v ) , ( atT s x , atT s y ) )
  recL-∈ : ( u v : U l ) → ( x y : ℕ )
    → x MinGap.∈l nums B → y MinGap.∈l nums B
    → recL u v x y MinGap.∈l poolP
  recL-∈ u v x y x∈ y∈
    = ∈-pr ppool (pr tlist tlist) ( u , v ) ( atT s x , atT s y )
        (∈-ppool u v)
        (∈-pr tlist tlist (atT s x) (atT s y) (∈-tlist x x∈) (∈-tlist y y∈))
  recL-P : ( u v : U l ) → ( x y : ℕ ) → ( d : l ⊢ u >ᵍ v )
    → ( lenU {l} v Nat.+ lenU {s} (atT s y)
       Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x) )
    → recP-P (recL u v x y)
  recL-P u v x y d le = d , le

  -- the tree `atT` picks at a REALISED length measures exactly that
  --   length (`at-dec` is the complete existence test).
  atT-len : ( a : ℕ ) → ( m : Sem (lenSL s) a ) → lenU {s} (atT s a) ≡ a
  atT-len a m = atT-eq s a (proj₁ (realize s a m)) (proj₂ (realize s a m))

  -- the arithmetic of a DEFICIT padding: at a left pair with
  --   |v| = |u| + suc δ and right lengths (n + e, n) whose difference e
  --   covers the deficit, the record IS admissible.
  -- Used by: seed-▷, fam-C.
  rw-pad : ( a e n : ℕ ) → ( a Nat.+ e ) Nat.+ n
         ≡ a Nat.+ ( n Nat.+ e )
  rw-pad a e n = trans (+-assoc a e n) (cong ( a Nat.+_ ) (+-comm e n))
  ad-def : ( u v : U l ) → ( n e δ : ℕ )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
         → ( e≥ : suc δ Nat.≤ e )
         → lenU {l} v Nat.+ n Nat.≤ lenU {l} u Nat.+ ( n Nat.+ e )
  ad-def u v n e δ eq e≥
       = subst ( lenU {l} v Nat.+ n Nat.≤_ ) (rw-pad (lenU {l} u) e n)
           (+-mono-≤ (subst ( λ z → z Nat.≤ lenU {l} u Nat.+ e ) (sym eq)
                          (+-monoʳ-≤ (lenU {l} u) e≥))
                   ≤-refl)

  -- the seed: an admissible record for the left's own ordered pair (the
  --   `rp?` witness). A length-ordered pair takes EQUAL right padding —
  --   it cancels in the length field, so the record is always
  --   admissible. A DEFICIT pair must be padded TOWARD the deficit, and
  --   `dist-ge` realizes a distance of at least `suc δ` inside the head
  --   bound, hence inside the scan range. Either way the search never
  --   comes back `none`.
  SeedP : Set
  SeedP = Σ[ r ∈ RecP ] ( r MinGap.∈l poolP × recP-P r )

  seed-◁ : ( u v : U l ) → ( d : l ⊢ u >ᵍ v )
         → ( le : lenU {l} v Nat.≤ lenU {l} u ) → SeedP
  seed-◁ u v d le = recL u v zero zero
                  , ( recL-∈ u v zero zero (z∈-nums B) (z∈-nums B)
                    , ( d , +-mono-≤ le ≤-refl ) )

  seed-▷ : ( u v : U l ) → ( δ : ℕ ) → ( d : l ⊢ u >ᵍ v )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) → SeedP
  seed-▷ u v δ d eq = recL u v (k Nat.+ e) k
                    , ( recL-∈ u v (k Nat.+ e) k
                          (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
                      , ( d , subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                            Nat.≤ lenU {l} u Nat.+ Y )
                                (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                                (ad-def u v k e δ eq e≥) ) )
    where
    -- the pump distance at the pair's deficit and the facts that put it
    --   inside the scan range: the deficit is a difference of left
    --   trees, hence at most `maxLen l`.
    dge  = dist-ge (lenSL s) per p+ cl hb hA (suc δ)
    e    = proj₁ dge
    ed   = proj₂ dge
    e-def = proj₁ ed
    inn  = proj₂ ed
    k    = proj₁ inn
    e≥   = proj₁ (proj₂ inn)
    k∈   = proj₁ (proj₂ (proj₂ inn))
    kg   = proj₁ (proj₂ (proj₂ (proj₂ inn)))
    k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
    -- the pair's deficit is no more than the second tree's length, and
    --   every left tree is at most `maxLen l`, so the pump distance
    --   `per · suc δ` is inside the scan range.
    δ≤v : suc δ Nat.≤ lenU {l} v
    δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
    δ≤j : suc δ Nat.≤ suc j
    δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))

    e≤ : e Nat.≤ per Nat.* suc j
    e≤ rewrite e-def = *-monoʳ-≤ per δ≤j
    k≤B : k Nat.≤ B
    k≤B = ≤-trans k≤hb (m≤m+n hb (per Nat.* suc j))
    k+e≤B : k Nat.+ e Nat.≤ B
    k+e≤B = +-mono-≤ k≤hb e≤

  seed : SeedP
  seed with prk l ( proj₁ rpW ) ( proj₁ (proj₂ rpW) )
  ...   | inj₁ le
      = seed-◁ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) ( proj₂ (proj₂ rpW) ) le
  ...   | inj₂ ( δ , eq )
      = seed-▷ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) δ
               ( proj₂ (proj₂ rpW) ) eq
  seedR : RecP
  seedR = proj₁ seed
  seed∈ : seedR MinGap.∈l poolP
  seed∈ = proj₁ (proj₂ seed)
  seed-P : recP-P seedR
  seed-P = proj₂ (proj₂ seed)

  -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the pair's
  --   own length field read through the embedding equations.
  inv2P : ( e e′ : U l ) → ( u₂ v₂ : U s )
    → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
    → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} e′ v₂)))
           Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} e u₂))) )
    → Σ[ q₂ ∈ NRP s ]
        ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
        Nat.≤ gapP node ( PairU {l} {s} {loc} e u₂
                        , PairU {l} {s} {loc} e′ v₂ ) )
  inv2P e e′ u₂ v₂ d₂ eq le
    = inv-NRP-●ˢ {l = l} {s} {loc} {e} {e′} {u₂} {v₂}
        (subst₂ _≤_
           (flat-PairU-len {l} {s} {loc} {e′} {v₂})
           (flat-PairU-len {l} {s} {loc} {e} {u₂}) le)
        eq d₂

  buildP : SR recP-val recP-P poolP → MGP node
  buildP (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-qP ks f₂ f₁
                                                          eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = recP-nrp rwin adwin , ( recP-val rwin , recP-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- arithmetic: the two summands of a monus argument may be swapped,
    --   and a COMMON padding cancels on either side.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    cancelˡ : ( m n o : ℕ )
      → ( m Nat.+ n ) Nat.∸ ( m Nat.+ o ) ≡ n Nat.∸ o
    cancelˡ = [m+n]∸[m+o]≡n∸o
    cancelʳ : ( m n o : ℕ )
      → ( n Nat.+ m ) Nat.∸ ( o Nat.+ m ) ≡ n Nat.∸ o
    cancelʳ m n o = trans (cong₂ ( Nat._∸_ ) (+-comm n m) (+-comm o m))
                      (cancelˡ m n o)

    -- the difference of an admissible right padding is bounded by the
    --   left pair's OWN gap (which `maxLen l` then bounds).
    gap-bd : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a → n Nat.≤ m
      → b Nat.∸ a Nat.≤ m Nat.∸ n
    gap-bd n m a b le n≤m
      = subst₂ _≤_ eq₁ eq₂ (∸-monoˡ-≤ a (∸-monoˡ-≤ n le))
      where
      eq₁ : ( ( n Nat.+ b ) Nat.∸ n ) Nat.∸ a ≡ b Nat.∸ a
      eq₁ = cong ( λ w → w Nat.∸ a ) (m+n∸m≡n n b)
      rhs : ( m Nat.+ a ) Nat.∸ n ≡ ( m Nat.∸ n ) Nat.+ a
      rhs = trans (cong ( λ w → w Nat.∸ n )
                  (cong ( λ w → w Nat.+ a ) (sym (m+[n∸m]≡n n≤m))))
                (trans (cong ( λ w → w Nat.∸ n ) (+-assoc n (m Nat.∸ n) a))
                       (m+n∸m≡n n ((m Nat.∸ n) Nat.+ a)))
      eq₂ : ( ( m Nat.+ a ) Nat.∸ n ) Nat.∸ a ≡ m Nat.∸ n
      eq₂ = trans (cong ( λ w → w Nat.∸ a ) rhs) (m+n∸n≡m (m Nat.∸ n) a)

    -- equal right padding is CHEAPER for a pair whose own trees run
    --   the other way (|v₂| < |u₂|).
    pad-min : ( lu lv a b L : ℕ ) → lv Nat.≤ lu → b Nat.≤ a
      → ( lu Nat.+ L ) Nat.∸ ( lv Nat.+ L )
      Nat.≤ ( lu Nat.+ a ) Nat.∸ ( lv Nat.+ b )
    pad-min lu lv a b L lv≤lu b≤a
      = ≤-trans (subst₂ _≤_ (sym (cancelʳ L lu lv)) (sym (cancelʳ a lu lv))
                       ≤-refl)
                  (∸-monoʳ-≤ {m = lv Nat.+ b} {n = lv Nat.+ a}
                     ( lu Nat.+ a ) (+-mono-≤ ≤-refl b≤a))

    -- the pair's own length field, read through the embeddings.
    ad₀ : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → lenU {l} v Nat.+ lenU {s} v₂ Nat.≤ lenU {l} u Nat.+ lenU {s} u₂
    ad₀ u v u₂ v₂ le
      = subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v} {v₂})
          (flat-PairU-len {l} {s} {loc} {u} {u₂}) le

    -- the seq₁ family, CASE A: the pair's right padding sits at
    --   (a, b) with a ≤ b. That pair of right LENGTHS descends
    --   (`dist-ub`) to one inside the scan range at the SAME
    --   difference c, and the record built from it has EXACTLY the
    --   pair's gap — both paddings cancel to `|u| ∸ (|v| + c)`.
    fam-A : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( a≤b : lenU {s} u₂ Nat.≤ lenU {s} v₂ )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-A u v u₂ v₂ d le ord a≤b
        with dist-ub (lenSL s) per p+ cl hb hA
            ( lenU {s} v₂ Nat.∸ lenU {s} u₂ ) (lenU {s} u₂) (len∈ u₂)
            ( subst ( Sem (lenSL s) ) (sym (m+[n∸m]≡n a≤b)) (len∈ v₂) )
    ...   | x , ( xm , ( xmg , x≤hb ) )
        = subst ( numG wg Nat.≤_ ) val-A
            (≤-trans f₁
               (best (recL u v x y)
                  (recL-∈ u v x y (∈-nums x B x∈B) (∈-nums y B y∈B))
                  (recL-P u v x y d adm)))
      where
      c : ( u₂ v₂ : U s ) → ℕ
      c u₂ v₂ = lenU {s} v₂ Nat.∸ lenU {s} u₂
      y : ℕ
      y = x Nat.+ c u₂ v₂

      -- the descent stays inside the scan range: the difference of an
      --   admissible padding is at most the left pair's own gap, and
      --   that is at most `maxLen l`.
      c≤ : c u₂ v₂ Nat.≤ lenU {l} u Nat.∸ lenU {l} v
      c≤ = gap-bd (lenU {l} v) (lenU {l} u) (lenU {s} u₂) (lenU {s} v₂)
             (ad₀ u v u₂ v₂ le) ord
      c≤u : c u₂ v₂ Nat.≤ lenU {l} u
      c≤u = ≤-trans c≤ (m∸n≤m (lenU {l} u) (lenU {l} v))
      c≤j : c u₂ v₂ Nat.≤ j
      c≤j = ≤-trans c≤u (len-MaxLen mj u)
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb (m≤m+n hb (per Nat.* suc j))
      y∈B : y Nat.≤ B
      y∈B = +-mono-≤ x≤hb (≤-trans c≤j j≤pj)

      -- the record is admissible (the padding is no longer than the
      --   left pair's gap) and its value IS the pair's gap.
      atT-x : lenU {s} (atT s x) ≡ x
      atT-x = atT-eq s x (proj₁ (realize s x xm)) (proj₂ (realize s x xm))
      atT-y : lenU {s} (atT s y) ≡ y
      atT-y = atT-eq s y (proj₁ (realize s y xmg)) (proj₂ (realize s y xmg))
      aux : lenU {l} v Nat.+ c u₂ v₂ Nat.≤ lenU {l} u
      aux = subst ( lenU {l} v Nat.+ c u₂ v₂ Nat.≤_ )
              (m+[n∸m]≡n ord) (+-mono-≤ ≤-refl c≤)
      swl : lenU {l} v Nat.+ ( x Nat.+ c u₂ v₂ )
            ≡ ( lenU {l} v Nat.+ c u₂ v₂ ) Nat.+ x
      swl = trans (swp (lenU {l} v) x (c u₂ v₂))
              (+-comm x (lenU {l} v Nat.+ c u₂ v₂))
      adm : lenU {l} v Nat.+ lenU {s} (atT s y)
            Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x)
      adm = subst₂ ( λ A B → lenU {l} v Nat.+ A Nat.≤ lenU {l} u Nat.+ B )
              (sym atT-y) (sym atT-x)
              (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ x ) (sym swl)
                 (+-mono-≤ aux ≤-refl))
      val₁ : recP-val (recL u v x y)
             ≡ ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
      val₁ = cong₂ ( Nat._∸_ ) (cong ( λ w → lenU {l} u Nat.+ w ) atT-x)
               (cong ( λ w → lenU {l} v Nat.+ w ) atT-y)
      val₂ : ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₂ = trans (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) x)
                     (swp (lenU {l} v) x (c u₂ v₂)))
                     (cancelˡ x (lenU {l} u) (lenU {l} v Nat.+ c u₂ v₂))
      val₃ : ( lenU {l} u Nat.+ lenU {s} u₂ )
               Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₃ = trans
               (trans (cong₂ ( Nat._∸_ ) refl
                       (cong ( λ w → lenU {l} v Nat.+ w )
                          (sym (m+[n∸m]≡n a≤b))))
                      (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) (lenU {s} u₂))
                        (swp (lenU {l} v) (lenU {s} u₂) (c u₂ v₂))))
               (cancelˡ (lenU {s} u₂) (lenU {l} u)
                  (lenU {l} v Nat.+ c u₂ v₂))
      val-A : recP-val (recL u v x y)
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-A = trans (trans val₁ val₂) (sym val₃)

    -- the seq₁ family, CASE B: the padding runs the OTHER way
    --   (|v₂| < |u₂|), so the pair's gap is at least the left pair's
    --   own — and the equal-padding record of the SAME left pair
    --   realises that gap: the padding cancels, no special right tree
    --   is needed.
    fam-B : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬ab : ¬ ( lenU {s} u₂ Nat.≤ lenU {s} v₂ ) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-B u v u₂ v₂ d le ord ¬ab
      = ≤-trans (≤-trans f₁
                   (best (recL u v zero zero)
                      (recL-∈ u v zero zero (z∈-nums B) (z∈-nums B))
                      (recL-P u v zero zero d (+-mono-≤ ord ≤-refl))))
                  (pad-min ( lenU {l} u ) ( lenU {l} v ) ( lenU {s} u₂ )
                     ( lenU {s} v₂ ) ( lenU {s} (atT s zero) )
                     ord (<⇒≤ (≰⇒> ¬ab)))

    -- the DEFICIT padding difference: an admissible deficit pair is
    --   padded TOWARD the deficit, so its right padding has this
    --   positive difference.
    -- Used by: fam-C.
    fam-C-c : ( u₂ v₂ : U s ) → ℕ
    fam-C-c u₂ v₂ = lenU {s} u₂ Nat.∸ lenU {s} v₂

    -- an admissible DEFICIT pair's right padding difference covers its
    --   deficit: `suc δ + |v₂| ≤ |u₂|`.
    -- Used by: fam-C-ord, fam-C.
    ad-cov : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → suc δ Nat.+ lenU {s} v₂ Nat.≤ lenU {s} u₂
    ad-cov u v u₂ v₂ le δ eq
        = +-cancelˡ-≤ (lenU {l} u) ( suc δ Nat.+ lenU {s} v₂ ) (lenU {s} u₂)
            (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
               (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))
               (subst ( λ w → w Nat.+ lenU {s} v₂
                           Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
                  eq (ad₀ u v u₂ v₂ le)))

    -- the other padding direction is impossible: it would need
    --   `|v| ≤ |u|`, and a deficit pair has `|v| = |u| + suc δ`.
    -- Used by: fam-C.
    fam-C-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → lenU {s} v₂ Nat.≤ lenU {s} u₂
    fam-C-ord u v u₂ v₂ le δ eq with (lenU {s} v₂) Nat.≤? (lenU {s} u₂)
    ...   | yes v₂≤u₂ = v₂≤u₂
    ...   | no ¬v₂≤u₂
        = ⊥-elim (¬v₂≤u₂ (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                           (ad-cov u v u₂ v₂ le δ eq)))

    -- CASE C — the DEFICIT pair (`|v| = |u| + suc δ`). Its right
    --   padding must run TOWARD the deficit, and its gap is then
    --   EXACTLY `c ∸ suc δ` where `c` is the difference of the right
    --   lengths: no position of the pair changes it, so the record
    --   family has to contain a record at a SMALL difference. The
    --   descent (`dist-ub`) keeps the difference `c`; while the
    --   descended pair stays inside the scan range its OWN record
    --   reproduces the gap. When it does not, the pair sits far above
    --   the head bound — its difference `c` exceeds the whole pump
    --   range `per · suc (maxLen l)` — and the pump distance
    --   `per · suc δ`, which `Semilinear.dist-ge` realizes below the
    --   head bound, gives an admissible record of strictly smaller
    --   value.
    fam-C : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ )
      → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-C u v u₂ v₂ d le δ eq
        with dist-ub (lenSL s) per p+ cl hb hA (fam-C-c u₂ v₂)
            ( lenU {s} v₂ ) (len∈ v₂)
            ( subst ( Sem (lenSL s) )
                (sym (m+[n∸m]≡n (fam-C-ord u v u₂ v₂ le δ eq))) (len∈ u₂) )
    ...   | x , ( xm , ( xg , x≤hb ) )
        = case-≤ ( ( x Nat.+ c ) Nat.≤? B )
      where
      c : ℕ
      c = fam-C-c u₂ v₂

      -- the pump distance at the deficit: `dist-ge` states it (`e-def`)
      --   and realizes it with its first value at or below the head
      --   bound.
      dge = dist-ge (lenSL s) per p+ cl hb hA (suc δ)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      e≥ = proj₁ (proj₂ inn)
      k∈ = proj₁ (proj₂ (proj₂ inn))
      kg = proj₁ (proj₂ (proj₂ (proj₂ inn)))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))

      -- the pair's deficit is a difference of left trees, hence at most
      --   `maxLen l`, and the pump distance is inside the scan bound.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      e≤pd : e Nat.≤ per Nat.* suc j
      e≤pd rewrite e-def = *-monoʳ-≤ per δ≤j
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb (m≤m+n hb (per Nat.* suc j))
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb (m≤m+n hb (per Nat.* suc j))
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = +-mono-≤ k≤hb e≤pd

      -- admissibility bounds the padding difference BELOW by the deficit.
      δ≤c : suc δ Nat.≤ c
      δ≤c = subst ( λ w → w Nat.≤ c )
                (m+n∸n≡m (suc δ) (lenU {s} v₂))
                (∸-monoˡ-≤ (lenU {s} v₂) (ad-cov u v u₂ v₂ le δ eq))

      -- the DEFICIT length rewrite: the padding moves to the right side.
      rw-l : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
                 ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-l n = trans (cong ( λ w → w Nat.+ n ) eq)
               (trans (+-assoc (lenU {l} u) (suc δ) n)
                 (trans (cong ( lenU {l} u Nat.+_ ) (+-comm (suc δ) n))
                   (sym (+-assoc (lenU {l} u) n (suc δ)))))
      -- the node pair's gap is the difference MINUS the deficit.
      gap-C : ( lenU {l} u Nat.+ lenU {s} u₂ )
              Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
            ≡ c Nat.∸ suc δ
      gap-C = trans (cong₂ ( Nat._∸_ ) refl
                      (trans (rw-l (lenU {s} v₂))
                        (+-assoc (lenU {l} u) (lenU {s} v₂) (suc δ))))
                (trans (cancelˡ (lenU {l} u) (lenU {s} u₂)
                          (lenU {s} v₂ Nat.+ suc δ))
                  (sym (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))))

      -- INSIDE the scan range: the descended record, whose value IS the
      --   pair's gap.
      val-C : recP-val (recL u v (x Nat.+ c) x) ≡ c Nat.∸ suc δ
      val-C rewrite atT-len x xm | atT-len (x Nat.+ c) xg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) x c)) (rw-l x))
                (cancelˡ (lenU {l} u Nat.+ x) c (suc δ))
      ad-C : recP-P (recL u v (x Nat.+ c) x)
      ad-C = recL-P u v (x Nat.+ c) x d
               (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                  (sym (atT-len x xm)) (sym (atT-len (x Nat.+ c) xg))
                  (ad-def u v x c δ eq δ≤c))
      yes-◁ : x Nat.+ c Nat.≤ B → numG wg Nat.≤ c Nat.∸ suc δ
      yes-◁ x≤B = subst ( numG wg Nat.≤_ ) val-C
                    (≤-trans f₁
                       (best (recL u v (x Nat.+ c) x)
                          (recL-∈ u v (x Nat.+ c) x
                             (∈-nums (x Nat.+ c) B x≤B)
                             (∈-nums x B (≤-trans (m≤m+n x c) x≤B))) ad-C))

      -- OUTSIDE it: the pair's own difference `c` is above the whole
      --   pump range, so the record at the pump distance wins.
      val-ge : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-ge rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-l k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq e≥))
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
      e-bd : ¬ ( x Nat.+ c Nat.≤ B ) → e Nat.∸ suc δ < c Nat.∸ suc δ
      e-bd ¬x≤B = ∸-monoˡ-< (≤-<-trans e≤pd
                        (+-cancelˡ-< x (per Nat.* suc j) c
                           (≤-<-trans (+-mono-≤ x≤hb ≤-refl) (≰⇒> ¬x≤B)))) e≥
      no-◁ : ¬ ( x Nat.+ c Nat.≤ B ) → numG wg Nat.≤ c Nat.∸ suc δ
      no-◁ ¬x≤B =
        <⇒≤ (≤-<-trans (subst ( numG wg Nat.≤_ ) val-ge
                        (≤-trans f₁
                           (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
                   (e-bd ¬x≤B))

      -- the two cases of the scan bound.
      case-≤ : Dec ( x Nat.+ c Nat.≤ B )
        → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                         Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      case-≤ (yes x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (yes-◁ x≤B)
      case-≤ (no ¬x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (no-◁ ¬x≤B)
    -- the LENGTH-ORDERED branch: which way the right padding runs.
    -- Used by: fam1P.
    fam1P-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ord u v u₂ v₂ d le ord with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes a≤b = fam-A u v u₂ v₂ d le ord a≤b
    ...   | no ¬ab  = fam-B u v u₂ v₂ d le ord ¬ab

    -- the seq₁ family: first the shape of the LEFT pair — length-ordered
    --   (then its padding runs one way, CASE A the descended record, or
    --   the other, CASE B the equal record) or DEFICIT (CASE C).
    -- Used by: min-qP.
    fam1P : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P u v u₂ v₂ d le with prk l u v
    ...   | inj₁ ord        = fam1P-ord u v u₂ v₂ d le ord
    ...   | inj₂ ( δ , eq ) = fam-C u v u₂ v₂ d le δ eq

    -- the split of a node pair on the DERIVATION: seq₁ (the pair,
    --   matched by a pool record) or seq₂ (the right factor's own
    --   pair, bounded by its KNOWN status, or contradicted when `s`
    --   has no pairs).
    min-qP : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-qP ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                {u₁} {v₁} {u₂} {v₂} d₁)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
              (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
              (ineqA eq-c (fam1P u₁ v₁ u₂ v₂ d₁ le))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                            f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2P e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
  buildP (none noq) = ⊥-elim (noq seedR seed∈ seed-P)

-- the §6.3 rule READY FOR THE DISPATCH: the left factor is decided
--   star-free by `sf?` and DOES have an ordered pair (the `rp?` witness
--   is BOTH the seed and the completeness input — its trees range over
--   every pair of the left, `allPairs`); no status of the left is
--   asked for, and every other left is left to the other rules.
-- Used by: ●-goM-r0.
●-min-pair-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( kl : Maybe ( KGap l ) ) → ( ks : KGap s )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-go {s} {loc} l kl ks with sf? l | rp? l
...   | yes sf | yes rpW = ●-min-pair l s sf loc rpW ks
...   | _      | _       = nothing

-- the last structural clause at a related left: exact distance first,
--   the pair-set spectrum scan at a left built over a star, the
--   star-free enumeration last.
-- Used by: ●-goM-r0.
●-goM-d : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-d {l} {s} {loc} kl p with ●-dist {l} {s} {loc} kl p
... | just m = just ( inj₁ m )
... | nothing with ●-goM-★ {s} {loc} l
...   | just m = just ( inj₁ m )
...   | nothing with sfM-go ( l ● s ` loc )
...     | just k = just k
...     | nothing = nothing

-- the exact lift at a SINGLE-VALUED right factor (flatVal-go, MinGap):
-- when every tree of `s` has one flat length and `s` has NO related
-- pair (the complete `rp?`), the node's ordered pairs are exactly the
-- seq₁-lifts of the left's (inv-●-der + the cancelling padding):
-- the left status transports WHOLESALE (mgp-●ˡ-flat / inv-NRP-●ˡ-flat).
-- No window, no distance search, no enumeration. `nothing` only when
-- the left status is unknown — the old dispatch then continues.
-- Used by: ●-goM-r.
●-goM-flat : ∀ { l s : RE } { loc : ℕ } { n : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ¬rs : ¬ ( RP s ) ) → ( flatVal s n )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-flat {l} {s} {loc} {n} (just (inj₁ q)) ¬rs fv
  = just ( inj₁ ( mgp-●ˡ-flat {l} {s} {loc} {n} q ¬rs fv ) )
●-goM-flat {l} {s} {loc} {n} (just (inj₂ ¬ns)) ¬rs fv
  = just ( inj₂ ( λ q → ¬ns ( proj₁ (inv-NRP-●ˡ-flat {l} {s} {loc} {n} ¬rs fv q) ) ) )
●-goM-flat {l} {s} {loc} nothing ¬rs fv = nothing

-- the dispatch before the exact lift: the zero minimum of the RIGHT,
-- then the exact-distance search, the spectrum scan and the star-free
-- enumeration (in ●-goM-d), then the POSITIVE minimum over the
-- star-pair records (§6.2, a bare-star left with a pair-free body and
-- a KNOWN right status), at a PADDED-star left `(m ★) ● r` (§6.2-bis:
-- pair-free body, star-free BOUNDED padding, BOUNDED KNOWN right),
-- THE ZERO AT A PAIR-FREE STAR LEFT OVER ANY DESCRIPTOR-DESCRIBED,
--   PERIODIC RIGHT — THE (63) CRITERION AS A SEARCH RULE. The rule
--   list above reads a zero only through a PUBLISHED CHILD RECORD
--   (`zeroMin-go kl/ks`) or through a shape-specific scan; this one
--   CONSTRUCTS the node's zero pair from data: the RIGHT's `Sem-side`
--   descriptor (a period anywhere in its tree — `side-form?`), the
--   star body's pair-freeness (the negative answer of `rp?`), and the
--   engine's `len≥1` for the members-≥-1 bound. `Semilinear
--   cat-zero-pmp-go` builds the pair (the (63) meet at `p · d`), and
--   `zero-MGP` settles the record: a gap-0 pair is AUTOMATICALLY
--   minimal, so a criterion zero IS a published minimum — the first
--   search rule whose datum is the criterion's own construction.
--   At a BOUNDED descriptor it declines (the (62) decision is trusted
--   there — its NO needs the right's own zero question, not this
--   data), and at a body WITH pairs the theorem's hypothesis fails.
-- Used by: ●-goM-r0.
●-min-★meet-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★meet-go {s} {loc} ( m * nε ` loc₂ ) ks with cat-zero-pmp-go m nε loc₂ loc s
...   | just ( q , eq ) = just ( zero-MGP q eq )
...   | nothing         = nothing
●-min-★meet-go {s} {loc} l ks = nothing

-- at a TRAILING-STAR left `X ● (m ★)` (§6.2-ter: PAIR-FREE spine X,
-- pair-free body m, BOUNDED KNOWN right), at the same shape with a
-- STAR-FREE spine that HAS related pairs (§6.2-quater: pair-set pool
-- with INDEPENDENT star forests, descended by `dist-ub`, plus the
-- §6.2-ter family, BOUNDED KNOWN right) and over the PAIR-SET pool
-- (§6.3, any
-- star-free left with an ordered pair, against an unbounded right
-- with a PUMP side or a MIXED UNION — one pumped leaf beside
-- bounded branches, possibly nested in the `+` spine — the left's
-- own status is NOT an input there).
-- Used by: ●-goM-r.
●-goM-r0 : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-r0 {l} {s} {loc} kl (just ks) p with zeroMin-go ks
... | just ( q , eq ) = just ( inj₁ ( mgp-●-0ʳ {l} {s} {loc} q eq ) )
... | nothing with ●-goM-d {l} {s} {loc} kl p
...   | just k = just k
...   | nothing with ●-min-★-go {s} {loc} l ks
...     | just m  = just ( inj₁ m )
...     | nothing with ●-min-★seq-go {s} {loc} l ks
...       | just m  = just ( inj₁ m )
...       | nothing with ●-min-★tail-go {s} {loc} l ks
...         | just m  = just ( inj₁ m )
...         | nothing with ●-min-★spine-go {s} {loc} l ks
...           | just m  = just ( inj₁ m )
...           | nothing with ●-min-★meet-go {s = s} {loc = loc} l ks
...             | just m  = just ( inj₁ m )
...             | nothing with ●-min-pair-go {s} {loc} l kl ks
...             | just m  = just ( inj₁ m )
...             | nothing = nothing
●-goM-r0 {l} {s} {loc} kl nothing p = ●-goM-d {l} {s} {loc} kl p

-- the rest of the `●` dispatch at a related left: FIRST the exact
-- single-valued-right-factor lift; else the dispatch above.
-- Used by: ●-goM.
●-goM-r : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-r {l} {s} {loc} kl ks p with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv )
    with ●-goM-flat {l} {s} {loc} {n} kl ¬rs fv
...     | just k = just k
...     | nothing = ●-goM-r0 {l} {s} {loc} kl ks p
●-goM-r {l} {s} {loc} kl ks p | _ | _ = ●-goM-r0 {l} {s} {loc} kl ks p

-- the `●` dispatch at a RELATED left factor (the item-1(b) shape): a
-- zero minimum of the LEFT propagates through seq₁ (mgp-●-0), a zero
-- minimum of the RIGHT propagates through seq₂ (mgp-●-0ʳ), the
-- exact-distance rule (●-dist) balances a related left pair across the
-- right factor — all without a window and without the enumeration,
-- because a gap-0 pair is automatically minimal; otherwise the exact
-- star-free search answers the node when it is star-free. The child
-- statuses and the `rp?` witness are passed in (KnownM-go is not yet in
-- scope here).
-- Used by: KnownM-go.
●-goM : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM {l} {s} {loc} (just kl) ks p with zeroMin-go kl
... | just ( q , eq ) = just ( inj₁ ( mgp-●-0 {l} {s} {loc} q eq ) )
... | nothing = ●-goM-r {l} {s} {loc} (just kl) ks p
●-goM {l} {s} {loc} nothing ks p = ●-goM-r {l} {s} {loc} nothing ks p

-- the §6.2-quinquies DISPATCH RULE, ready for the oracle: at a
--   left-nested spine ` ( x ● y ` loc₂ ) ● s ` loc` the BRIDGE turns
--   the node into ` x ● ( y ● s ` loc ) ` loc₂` — one peel at a
--   time: the recursion first computes a status of the ACCUMULATOR
--   ` y ● s ` loc` (the new right factor at the inner step — the
--   right status is PRODUCED by the recursion, not an input), then
--   runs itself at ` x ● ( y ● s ) `, and both verdicts come back
--   through the bridge (`mgp-inv-assoc` for a record, `rn3-NRP` for
--   the empty verdict). When the far left is a `+`, ` ( a + b ` loc₂ ) `,
--   the §6.2-sexies BRIDGE instead distributes the right factor into
--   the branches: the rule recurses at ` a ● s ` and ` b ● s ` (the
--   far left strictly decreasing — the recursion's own descent), the
--   two statuses compose through the `+` dispatch `+-goM` (the proven
--   window fold — it contributes the CROSS pairs between the
--   branches), and the verdict comes back through `mgp-ldist`/
--   `rdist-NRP`; if the composition declines the plain chain runs at
--   this node anyway. When the left is NO LONGER a `●` or a `+` the
--   plain chain runs at the accumulated node with the accumulated
--   status — with the far left's OWN status DON'T-KNOW, so an inner
--   chain is weaker than the outer one. At a top-level non-`●` left
--   the rule repeats work the oracle's chain already did (with a
--   weaker left status): it adds nothing there, the base clause
--   exists for the recursion.
-- Used by: KnownM-go.
●-min-★rn-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : Maybe ( KGap s ) ) → Maybe ( KGap ( l ● s ` loc ) )
●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) ks with ●-min-★rn-go {s} {loc} y ks
...   | nothing = nothing
...   | just ksr with ●-min-★rn-go {s = ( y ● s ` loc )} {loc = loc₂} x (just ksr)
...     | nothing          = nothing
...     | just (inj₁ m)    = just (inj₁ (mgp-inv-assoc {x} {y} {s} {loc₂} {loc} m))
...     | just (inj₂ ¬nrp) =
          just (inj₂ (λ q → ¬nrp (rn3-NRP {x} {y} {s} {loc₂} {loc} q)))
●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) ks
    with rp? ( a + b ` loc₂ ) | ●-min-★rn-go {s} {loc} a ks
    | ●-min-★rn-go {s} {suc loc} b ks
...   | no ¬rl | _  | _
    = ●-go {( a + b ` loc₂ )} {s} {loc} ¬rl ks
...   | yes rl | qa | qb with +-goM {l = ( a ● s ` loc )}
                                   {s = ( b ● s ` suc loc )}
                                   {suc (suc loc)} qa qb
...   | just (inj₁ m)    =
        just (inj₁ (mgp-ldist {a} {b} {s} {loc₂} {loc} {loc} {suc loc}
                           {suc (suc loc)} m))
...   | just (inj₂ ¬nrp) =
        just (inj₂ (λ q → ¬nrp (rdist-NRP {a} {b} {s} {loc₂} {loc} {loc}
                                          {suc loc} {suc (suc loc)} q)))
...   | nothing = ●-goM-r0 {( a + b ` loc₂ )} {s} {loc} nothing ks rl
●-min-★rn-go {s} {loc} l ks with rp? l
...   | no ¬rl = ●-go {l} {s} {loc} ¬rl ks
...   | yes rl = ●-goM-r0 {l} {s} {loc} nothing ks rl

-- What this decides, clause by clause (the case tree below): the M-side
--   STATUS of a regex, `KGap r`, a two-verdict SUM:
--     inj₁ mgp  = the regex HAS a related pair, and `mgp` names one of
--                 MINIMAL gap (the record `MGP r`, MinGap §3/§6);
--     inj₂ ¬nrp = the regex has NO related pair — a PROVED negative.
--   `nothing` is a DON'T-KNOW. UNLIKE THE D SIDE it is NOT proved
--   impossible: it can live at exactly ONE row, the RELATED-left `●`
--   clause — every other case is CLOSED, see END OF NOTE.
--
--   WHY THIS IS CALLED `KnownM-go` AND RETURNS `Maybe ( KGap r )`: it is
--     the DISPATCH, and its `Maybe` is an OBSERVATION, not a result
--     carrier — §7 evaluates the engine and reads `nothing` as "the rule
--     chain STOPPED HERE" (a `yes` but declining scrutinee at this node),
--     a question no `Dec` answer can express. By the naming rule of this
--     repository a `?` suffix means a DECIDABLE result (`Dec`/sum-of-
--     verdicts, never `Maybe`), so the `Maybe` dispatch keeps the house
--     `-go` suffix (like `●-go`/`+-go`/`sfM-go`). The TOTAL read of the
--     same record is `IsoCheck` `knownM?`; its totality is `KnownM-known`
--     (star-free rows by `KnownM-go-sf`, star rows by `●-row★-reduce`).
--
--   ★   `mgpZ-go`: a star root ALWAYS has the star minimum (MinGap §6);
--       the clause never declines (`★-knownM`, TOTALITY-M).
--   ●   no ordered pair on the LEFT (`rp? l` says no): `●-go` composes
--       the two child statuses in BOTH right directions.
--   ●   a RELATED left, `●-goM` in two steps:
--         ZERO first: a zero minimum on EITHER factor settles the node,
--           through seq₁ (`mgp-●-0`) or seq₂ (`●-goM-r`/`mgp-●-0ʳ`);
--         then the EXACT-DISTANCE rule `●-dist` (§6.1): balance a
--           related left pair — INCLUDING a DEFICIT pair, which no
--           minimum carries — against a tree pair of the RIGHT factor
--           at the needed distance (the pair-distance decision over
--           the right's length description, Semilinear §8, else the
--           complete tree test `at-dec` at the fixed anchors).
--   ●   the BRIDGE, `●-min-★rn-go` (§6.2-quinquies/§6.2-sexies), which
--       exists to reach the two RECORD SCANS' shapes: it FIRST peels a
--       left-nested `●` spine one factor at a time — the tree maps
--       `rn3`/`ln3` are a length-preserving order ISOMORPHISM, a local
--       copy of PDInstance's `inv-assoc` — so the POSITIVE-minimum
--       record scan `●-min-★` (§6.2: a BARE STAR left with a pair-FREE
--       body and a BOUNDED known right) runs at the bare star over the
--       ACCUMULATED right factor, and the verdict — record or
--       emptiness — comes back through `mgp-inv-assoc`/`rn3-NRP` (§7
--       `mgap-rn-2p`, `mgap-rn-3p`: ANY number of padding factors);
--       at a `+` far left the DIST bridge `rdist`/`ldist` right-
--       distributes the accumulated factor into the branches, merges
--       the branch statuses through `+-goM` — the CROSS pairs between
--       branches enter there — and carries either verdict back
--       (`mgp-ldist`/`rdist-NRP`, §7 `mgap-dist-1`, `mgap-dist-2`).
--   ●   the PAIR-SET scan `●-min-pair` (§6.3): a STAR-FREE left —
--       EVERY one of its ordered pairs, LENGTH-ORDERED or DEFICIT —
--       against an UNBOUNDED right whose side is a PUMP, or a MIXED
--       UNION: one pumped leaf beside bounded branches, possibly nested
--       in the `+` spine, walked by `mix-union-go`. The scan is against
--       right trees up to `hb + per · suc (maxLen l)` at a single
--       pump, `(hb ⊔ ub) + per · suc (maxLen l)` at a mixed union (`ub`
--       the merged bound of the bounded branches) — complete by
--       `dist-ub` and `dist-ge`.
--   +   `+-goM` composes the children's statuses: the window decision
--       when EITHER side is bounded, and gap 0 from a ZERO minimum
--       whenever one is in reach (`mgp-+-0`: the ε-cross pair of two
--       ε-trees; `mgp-+ˡ0`/`mgp-+ʳ0`: lifting a child's zero). The
--       both-UNBOUNDED cross window is DECIDED too: `+-ub` runs the
--       window through the description engine (`WindowSide-go`, scan
--       bound `pair₂-ub` — Semilinear's wiring for two unbounded
--       sides), and at a PAIR of CONCATENATION sides `win-cc` decides
--       it from the sides' DESCENT DATA (`desc-cls`, Semilinear §8).
--   else the exact star-free search: `sf? r` says yes and `sfM` answers
--       with BOTH verdicts (MinGap §7).
--
-- END OF NOTE — WHERE a don't-know can still live. This is the
--   TOTALITY-M picture of the §6.5 block of the `SumDriver` module, in
--   one place:
--   CLOSED OUTRIGHT, with NO hypothesis: the star row (`★-knownM`),
--   the derivation-free-left `●` row, the star-free fallback, and the
--   `+` row — the blanket theorem `+-row` (`+-rowM` is its weakening):
--   the `+-ub` window leaf is total at EVERY pair of published sides
--   (`WindowS-go-just` → `minDiff-ub-go-just`, Semilinear §8/§9), and a
--   DECLINED-side child never reaches that leaf (the no-side theorem:
--   a declined side forces a star below, the star's swap pair reads
--   key 0, and the zero arms pre-empt the scan). The last pinned
--   don't-knows of earlier increments — the `⊕` sides of §7 (24) and
--   the concatenation-side window of §7 (25) — PUBLISH now. The §7
--   (21) battery runs EVERY constructor combination — `+` at pump×pump
--   sides with no zero minimum either side, `+` with an EMPTY-verdict
--   child, `●` over bare-pump, mixed-union and two-pump-union rights,
--   deep bridge peels into UNBOUNDED accumulated rights, stars inside
--   `+` branches and over pair-carrying `+` bodies, RP-free `●` lefts
--   over star-containing rights — and every one PUBLISHES a verdict,
--   several at EXACT values. NO constructed `+` node declines.
--   THE ONE OPEN CASE is the RELATED-left `●` row — exactly the
--   hypothesis of `KnownM-known-sf`/`●-Row★` (the star-position
--   analysis: the §7 (21)-(22) audit promoted to a PROOF). A node sits
--   in that open case only when ALL of this holds:
--     · its balance search (`●-dist`, fixed minTree anchors, §6.1)
--       found NO pair of right trees at the needed distance, AND the
--       pair-set spectrum scan (`●-mult`, §6.1) found none either —
--       the scan RUNS at every left that syntactically reaches a star
--       (the core search `CT-go`) and answers UNCONDITIONALLY at a PUMPED
--       side, so a refutation there needs a BOUNDED right;
--     · the node is not star-free, or the right status is UNKNOWN at a
--       `●` where no balance rule fires.
--   And NEITHER record scan applies to it:
--     · §6.2 needs a bare star over a pair-free body with a BOUNDED
--       right — the bridge reaches that shape through ANY `●` spine,
--       and the DIST bridge descends a `+` at the far end; what could
--       stall THERE is a branch whose OWN status declines, and NO such
--       branch is constructible at a BOUNDED right: star-free branches
--       are exact-decided, a star over a pair-CARRYING body reads 0
--       through its swap pair and the zero lifts through every rule
--       above, and a star over a pair-FREE body is §6.2 through the
--       recursion (§7 (22));
--     · §6.2-ter needs a PAIR-FREE spine beside a bare star over a
--       pair-free body, with a BOUNDED known right; §6.2-quater is
--       §6.2-ter with the spine's pair-freeness RELAXED to "carries
--       an ordered pair" (PAIR-SET records with two independent star
--       forests);
--     · §6.3 needs a star-free left and a right whose side is a PUMP
--       or a MIXED UNION with EXACTLY ONE pumped leaf per branch —
--       branches nested in a `+` spine are walked by `mix-union-go`.
--       A star at the HEAD of the right's `●`-spine (`m★ ● r`) is
--       FLATTENED to a PUMP by `Sem-side` (`mon-side`), so it is
--       COVERED (§7 `KnownM-●-monright` reads the POSITIVE minimum `1`
--       at exactly that shape); a side with TWO pumped leaves needs no
--       scan at all — its MGP is 0 and the zero rule settles the node
--       (§7 `mgap-●-mix₅`).
--   Two shapes LOOK open but are measured closed:
--     · a side with no computable description is not reached, and a
--       CONCATENATION side (`sdd-cat`, Semilinear's `⊕`) IS declined
--       by `●-mult` — its values are sums of one value per component,
--       so the union split the scan walks does not apply; and
--       `●-min-pair`'s union dispatch reads the right as a `+` REGEX,
--       so a mixed union UNDER a concatenation is not seen by it
--       either. That shape is NOT an open instance: the §7 (28) node
--       ` ( (b●b) + b ) ● ( ((d●d)★ + eee) ● f ) `, whose children
--       both publish with POSITIVE minima, answers through the
--       re-association/distribution bridge at FOUR taggings — the row
--       is SUPPLIED by `cgp.robust.greedyposix.test.SumBattery`. MEASURED at
--       six nodes of that right shape, §7 (44): `mix-union-go`
--       recognises the union at TOP level and declines the identical
--       one `●` deep (`g44-mu-is ≡ 4`), the scan follows suit
--       (`g44-pair-is ≡ 4`, the top-level control publishing where the
--       `●`-deep right declines it) — and the gap leaves NOTHING open:
--       `●-dist` is the FIRST rule to publish at all six
--       (`g44-rule-is ≡ 0`), the bridge publishes at the star-left
--       ones as well (`g44-rn-is ≡ 7`), and the residual conjunction
--       is false everywhere (`g44-resid-is ≡ 0`);
--     · a `●` over a right factor that is SINGLE-VALUED (every tree
--       has ONE FLAT LENGTH, `flatVal-go`) and has NO related pair never
--       fails this way: the node's ordered pairs are EXACTLY the
--       seq₁-lifts of the left's, so the left status transports
--       WHOLESALE (`●-goM-flat`) — unknown left status or not.
--   And NONE of this can be a STAR-FREE node: every declining dispatch
--   (`●-go`, `●-goM` through `●-goM-d`, the `+` clause) falls through
--   to the exact star-free search `sfM-go`, so a star-free regex
--   ALWAYS gets a verdict — the EMPTY-family one when no pair of its
--   (complete) tree list passes `nrp-go` (§7 `KnownM-sum₄?`,
--   `KnownM-chain`).
-- Used by: mgapSC, the §7 checks, the headline Dec (open).
KnownM-go : ( r : RE ) → Maybe ( KGap r )
KnownM-go ( m * nε ` loc ) with mgpZ-go ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownM-go ( l ● s ` loc ) with rp? l | KnownM-go l | KnownM-go s
... | no ¬rl | _ | ks = ●-go {l} {s} {loc} ¬rl ks
... | yes rp | kl | ks with ●-goM {l} {s} {loc} kl ks rp
...   | just k  = just k
...   | nothing = ●-min-★rn-go {s} {loc} l ks
KnownM-go ( l + s ` loc ) with +-goM (KnownM-go l) (KnownM-go s)
... | just k  = just k
... | nothing = sfM-go ( l + s ` loc )
KnownM-go r with sf? r
... | yes sf = just ( sfM r sf )
... | no ¬sf = nothing

-- What this decides, clause by clause (the case tree below): the D-side
--   STATUS of a regex, `KLong r`, a two-verdict SUM:
--     inj₁ dgp  = the regex HAS a DNP pair, and `dgp` names one whose
--                 long-gap |v| ∸ |u| is MINIMAL among its DNP pairs
--                 (the record `DGP r`, MinGap §6);
--     inj₂ ¬dnp = the regex has NO DNP pair — a PROVED negative, not a
--                 shrug: rules below read that proof as data.
--   `nothing` would mean "cannot answer". It NEVER happens — the
--   TOTALITY argument is at the END OF THIS NOTE.
--
--   WHY THIS IS CALLED `KnownD-go` AND RETURNS `Maybe ( KLong r )` even
--     though `nothing` never happens: the `Maybe` shape is what makes the
--     dispatch OBSERVABLE — the §7 D batteries evaluate the engine at a
--     node and attribute a verdict to the arm that fires FIRST, and the
--     D-side twin `KnownD-known` is a LITERAL COPY of this case tree, one
--     with-level per level; changing the shape would move those
--     measurements. Same naming rule as the M side: `?` = decidable, so
--     the `Maybe` dispatch is `-go`-named. The TOTAL read of this record
--     is `IsoCheck` `knownD?`.
--
--   ★   a star root always has a DGP: the body's pair or the star's
--       own (`dgpZ-go`, MinGap §6).
--   +   if both children's statuses are known, compose them
--       UNCONDITIONALLY (`dgp-+`); otherwise the exact star-free search
--       answers instead (`sfD-go`).
--   ●   no ordered pair on the LEFT (`rp? l` says no): try the seq₂-
--       lift `dgp-●ʳ` — its two hypotheses (¬ RP l and Uniq l) are
--       exactly what `rp?` and `uniq?` decide (`●-goD`); if that
--       declines, run the TAIL below.
--   ●   an ordered pair on the LEFT: first try `●-goD-0ʳ` — if the
--       RIGHT factor's own minimum sits at LONG-GAP 0, that pair
--       lifts past ANY left tree: the padding CANCELS and 0 bounds
--       every long-gap, so the node publishes 0 with NO related-pair
--       test, NO uniqueness and NO left status asked, reading the
--       computed number `dgapP` (`dgp-●-0ʳ`); if that declines, run
--       the TAIL below.
--   The TAIL (`●-goD-tail`) runs four probes on the RIGHT factor,
--   computed from `bounds` / `minTree` / `bigTree`, first hit wins:
--     FLAT   the right factor has ONE FLAT LENGTH (`flatVal-go`: every
--            tree flattens to the same n). Its DNP pair then settles
--            the node AT 0 (`dgp-●ˡ-flat0`); if it has no pair and
--            only ONE TREE, the left verdict TRANSPORTS as it stands
--            (`●-goD-uniq`: `dgp-●ˡ-uniq`, and `dgp-●ˡ-uniq-no` reads
--            a proved ¬ DNP left). A right that is NOT flat in length
--            exits the tail to the star-free search.
--     FIT    the LEFT carries a DNP pair whose long-gap is ABSORBED by
--            two right trees' length difference (padding the pair's
--            shorter tree with the longer right tree, and conversely,
--            makes both differences cancel). The node then publishes a
--            DGP AT 0: the pair lifts past ANY two right trees (MinGap
--            `dnp-●ˡ-pad²` — seq₁ reads the left pair, seq₂ equates
--            its own trees, NOTHING is asked of the padding), so the
--            left contributes its PAIR only, not its minimality, and
--            the right contributes only its LENGTHS: the test is
--            `pair difference + minLen ≤ maxLen` at a BOUNDED right,
--            automatic at an UNBOUNDED one (`●-goD-fit`/`dgp-●-fit`).
--     MIN    at a BOUNDED right whose OWN minimum `R` satisfies
--            `R ≤ L ∸ M` (`L` = the left's published minimum, `M` =
--            the right's maximum length from `bounds`), publish `R`:
--            the right pair lifts past any left tree with its gap
--            UNCHANGED, and a left pair padded by two right trees
--            loses at most `M` (MinGap `lb-DNP-●`, a two-case
--            inversion needing NO hypothesis on either regex)
--            (`●-goD-min`/`dgp-●-min`).
--     PAIR   the window MIN leaves open is closed by reading the
--            right's WHOLE LENGTH RANGE `M ∸ m` (`m` = its MINIMUM
--            length, `minTree`) instead of `M` — a left pair padded by
--            TWO right trees loses at most their DIFFERENCE — and
--            publishing the SMALLER family: when `R ≤ L ∸ (M ∸ m)`
--            the right pair past any left tree, else the left record's
--            pair padded at the right's two EXTREME trees, a gap
--            EXACTLY `L ∸ (M ∸ m)` (`●-goD-pairR`/`dgp-●-pairR`/
--            `dgp-●-pairRˡ`, MinGap `lb-DNP-●-pairR`, `∸-ext`,
--            `∸-spread`).
--   FIT, MIN and PAIR are the FIRST D rules that work at a `●` with a
--   STAR-CONTAINING left and a MULTI-VALUED right; together they make
--   the `●` family TOTAL at a BOUNDED right once BOTH child records
--   CARRY A PAIR (`inj₁`, not the empty one): either FIT fires or PAIR
--   fires. (The window PAIR finally closed was NUMERICALLY probed at
--   §7 `dgap-pair-a1`/`dgap-pair-a2`, at the reached value
--   `L ∸ (M ∸ m) = 1`; `dgap-pair-r`/`dgap-pair-l` bracket the new
--   comparison at 2 and 1.)
--
--   The EXACT star-free search (`sfD`/`sfD-go`, MinGap §7, BOTH
--   verdicts) is the fallback for EVERY declining dispatch — related
--   left, non-unique derivation-free left (`●-goD`), non-flat right
--   (`●-goD-flat`), a `+` whose children do not compose — so a
--   STAR-FREE regex always gets a verdict: a DGP record or the proved
--   "no DNP pair" (§7 `dgap-chain-+`, `dgap-chain`). FIT and MIN run
--   only where that search has ALREADY been ruled out: a single-valued
--   right whose `dnp-go`/`uniq?` tests declined carries an UNKNOWN left
--   status — hence a star.
--
-- END OF NOTE — why `nothing` never happens: `KnownD-known` (the
--   TOTALITY block of §6) proves `KnownD-go r ≡ nothing → ⊥` for EVERY
--   regex. Every clause publishes given that its CHILDREN publish, and
--   every answer of every test is covered: an EMPTY (`inj₂`) record is
--   a record like any other — the rules that read a left without a
--   pair read a PROVED ¬ DNP (`dgp-●ʳ`/`inv-DNP-●` at a derivation-
--   free left, `dgp-●ˡ-uniq-no` at a single-valued right) — and the
--   answers that would leave a gap CANNOT occur: an `inj₂` left WITH a
--   related pair (`RP→DNP`), a right without a pair at a NON-flat
--   factor (`not-flat→dnp`).
--   WHAT CALLERS MAY THEREFORE READ: `dgapSC r ≡ nothing` means
--   EXACTLY "the EMPTY record was published — this node has NO DNP
--   pair", never "the record is missing".
-- Used by: dgapSC, the §7 checks, lp-●-dgp inputs.
KnownD-go : ( r : RE ) → Maybe ( KLong r )
KnownD-go ( m * nε ` loc ) with dgpZ-go ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownD-go ( l + s ` loc ) with KnownD-go l | KnownD-go s
... | just kl | just ks = just ( inj₁ ( dgp-+ {l} {s} {loc} kl ks ) )
... | _ | _ = sfD-go ( l + s ` loc )
KnownD-go ( l ● s ` loc ) with rp? l | KnownD-go l | KnownD-go s
... | no ¬rl | kl | ks with ●-goD {l} {s} {loc} ¬rl ks
...   | just k = just k
...   | nothing = ●-goD-tail {l} {s} {loc} kl ks (flatVal-go s) (bounds s)
                                        (minTree s)
KnownD-go ( l ● s ` loc ) | yes rp | kl | ks with ●-goD-0ʳ {l} {s} {loc} ks
...   | just k  = just k
...   | nothing = ●-goD-tail {l} {s} {loc} kl ks (flatVal-go s) (bounds s)
                                        (minTree s)
KnownD-go r with sf? r
... | yes sf = just ( sfD r sf )
... | no ¬sf = nothing


```

## 6.1 `●` with a RELATED left factor: the balance equation (§8 item 1(b))

At `(l ● s)` the `seq₁` premise is ONLY a derivation `l ⊢ u > v` — it
places NO condition on the padding — and the record's length field of
the NODE pair is an inequality between the TOTALS. So the whole
`seq₁` family is described by one equation: for a related pair of `l`
(signed length difference `len u ∸ len v`, which may be a DEFICIT pair
`len v > len u` that no published minimum of `l` carries, or an
ordered pair) and ANY pair of trees of `s`,

    (PairU u w , PairU v w′) is an ordered node pair of gap 0
    exactly when   len u + len w ≡ len v + len w′  as numbers.

A gap-0 pair is automatically a MINIMUM (the length field of an `NRP`
bounds its own gap below by `0`), so the equation is the whole rule —
and it is NOT a fold of the children's published minima:

* `ε + (b●b)` has NO ordered pair at all (its only related pair, the
  ε-tree against the `b●b` tree, is a DEFICIT pair `0 < 2`), and
  `(b●b)★` has minimum `2` — yet the balance `0 + 2 = 2 + 0` over the
  star's own minimum pair gives a node pair of gap `0`
  (`mgap-●-def`); likewise `b2b★ ● b2b★` balances at `2 + 0 = 0 + 2`
  (`mgap-●-dist`). The node minimum is CREATED at the node.

The rule `●-bal` implements the equation with the equality TESTED on
computed numbers (`_≟_`, bridged by `flat-PairU-len`), and `●-dist`
SEARCHES for the witnesses — for both left witnesses (the published
minimum when known, and the structural `rp?` witness, which may be a
deficit pair), for each signed difference `g`: FIRST the pair-distance
decision over the right factor's LENGTH DESCRIPTION (`●-pad-sem` →
Semilinear §8 `Dist-go` + `realize`), then the fixed-anchor fallback
(one right tree at `minTree s`, the other sought by the complete
tree-existence test `at-dec`). The zero-minimum rules of §6
(`mgp-●-0` through `seq₁`, `mgp-●-0ʳ` through `seq₂`) are the `g = 0`
instances with constructive witnesses and run FIRST; they need no
search at all.

What the witness search does NOT close is the completeness of the
balance question: the balance exists exactly when the LENGTH SET of
`s` realises the PAIR `(n, n + g)` for some signed difference `g` of
a related pair of `l`. `Semilinear` §8 decides that PAIR-DISTANCE
question COMPLETELY at every computable side — bounded scan,
single-pump scan at the head bound (complete by `dist-ub`), and
union crosses by the full union scan (the bounded component's
bound, or the product-period head bound) — so at a right factor
with computable side data a `●-pad-sem` `nothing` is a REFUTATION
for that difference `g`. What keeps the balance question open is
ENUMERATING the differences: the signed differences range over the
PAIR sets of `l`, not its length set (item 1(b), MinGap §7; the
two-dimensional construction is named in Semilinear §9). Note that
the equation itself is ONE-DIMENSIONAL: it constrains only the number
`g = len u ∸ len v`, so a pair set enters only through the differences
it contains, and an enumeration of THOSE reduces the question to the
decidable one above. One such enumeration is implemented below.

One shape skips the enumeration entirely. If `s` is SINGLE-VALUED
(`flatVal-go`: one flat length `n` for EVERY tree of `s` — decided for
ε, letters, same-value sums and products; declined for a sum whose
branches disagree; NEVER for a star, whose empty forest and one-tree
forest differ) and has NO related pair (`rp? s = no`), then the
`seq₂` case of `inv-●-der` is impossible and every ordered pair of
the node is a `seq₁`-lift of an ordered pair of `l` — and the
padding CANCELS in the node's length field (`[m+n]∸[m+o]≡n∸o`), so
the node's gaps are exactly the left's. The left status therefore
transports wholesale: `inv-NRP-●ˡ-flat` (inversion, gap-preserving)
and `mgp-●ˡ-flat` (the MGP lifts), used by `●-goM-flat` before the
search. This is not a fold of a published number either — it moves
the whole status, and it decides a node whose left factor is itself
starful: `(b●b)★ ● b` has minimum exactly the star's `2`
(`mgap-●-lift`), which in turn settles the sum
`(b●b)★ ● b + (b + b●b)★` at `0` (`mgap-+-noε`). Its scope is
narrow by construction — a star right factor is never single-valued,
and `flatVal-go` declines a sum whose branches disagree on length —
but it decides concatenations over a one-length right factor, the
shape §7's `mgap-+-noε` needs.

The other half of the enumeration question — the PAIR SET of the
LEFT — is tractable for one shape: a star `m ★`, and the same star
followed by one more factor. A related pair of the star whose
derivation reaches the EMPTY forest differs exactly by a FOREST of
body trees, i.e. by a LENGTH of the star, and the length set of the
star is exactly what the length description computes
(`lenSL (m ★) = mon (lenSL m)`). So instead of enumerating the body's
derivations, `●-mult` walks the DESCRIPTION: for every `ℓ` the star
REALISES (`Sem-dec` on `lenSL (m ★)`) it turns a realising forest
into trees (`realize-Tot`), makes it a related pair against the empty
forest (`rp-★-list`, `star-cons-nil` has no premise) and asks the
complete pair-distance decision of the right. That covers every
difference of that form for ANY body, single-valued or not — an earlier
version of this scan could only walk the multiples of one body length
of a `flatVal` body, and it is gone. At a BOUNDED
side (`sdd-bdd u`) a realised distance is at most `u`, so trying all
`ℓ ≤ u` DECIDES the balance question; at a PUMPED side (period `q`)
`q` copies of the SHORTEST body tree is a star length and a multiple
of `q`, so `Dist-go`'s iteration branch realises it with no scan; a
UNION side is scanned component-wise. For the padded left
(`(m ★) ● r`) `rp-●-pad` transports the star's witnesses into the
node: both sides are padded with the SAME tree (`anyTree r`),
`seq₁` puts no condition on it, and the padding cancels in the
difference, so the star's differences stay available at the node.
For any deeper left the CORE SEARCH `CT-go` generalizes the transports:
it walks the left's `●`/`+` spine to a star (left-most), returns the
core, and builds the witness transport step by step — `rp-●-pad` or
`rp-●-padˡ` through a `●` factor (one `anyTree` of the sibling pads
BOTH sides, `seq₁`/`seq₂` put NO condition on it, the padding cancels
in the difference), `rp-+ˡ`/`rp-+ʳ` through a sum branch (injection,
the difference is untouched). Nothing of any factor on the path is
asked — no pair, no star-freeness — so `CT-go l ≡ nothing` exactly when
`l` is STAR-FREE (structural induction: the `●`/`+` clauses recurse
into BOTH factors before declining). The PUMP branch of the scan needs
no finite tree list, so a star-reaching left over an UNBOUNDED right
is now settled at `0` at ANY depth of padding and through any sum
spine (§7 (18) `mgap-●-core2`, `mgap-●-core+` — both answered
`nothing` before this increment; the one-factor shapes stay read back
as §7 (17) and (18)`mgap-●-core1`).

`mgap-●-spectrum` reads the bare-star case the earlier rules must
miss: `b2b★ ● (ε + (b●b)●(b●b))` — the right has lengths `{0,4}`, the
star's own minimum difference `2` is not realised there and the fixed
anchors find nothing, but difference `4` is realised at `(0,4)`, so
`4 + 0 ≡ 0 + 4` gives a node pair of gap `0` and the node minimum is
`0`. `mgap-●-spec-multi` reads the case the old single-length walk
could not even state: left `((b●b) + (b●b●b)) ★`, body lengths
`{2,3}`, against the right `ε + (b●b)●(b●b●b)` of lengths `{0,5}` — the
difference `5` is a forest of two DIFFERENT body trees, and the walk
over the description is what finds it. `mgap-●-spec-seq` and
`mgap-●-spec-seq2` read the padded left:
`(b●b)★ ● b` (and `((b●b) + b)` as the padding factor) against the
same right. The left's published pairs are `seq₁`-lifts of the star's
with difference `2`, which the right does not realise — only the
two-copy forest balances: with a padding tree of length `1` the pair
is `(5, 1)`, the distance `4` is realised at `(0,4)`, and
`5 + 0 ≡ 1 + 4`. Both nodes answered `nothing` before the transport.
What a REFUTATION buys is not a status: with no gap-`0` balance the
minimum is positive, and its value needs a minimum over the PAIR
records of the node. §6.2 implements that for one shape exactly: a
BARE star `m ★` with a pair-free body against a BOUNDED right with
KNOWN status — there the star inversion (`★-der-diff`, `★-min-bound`)
collapses every `seq₁` pair's difference to ONE non-empty forest
weight, so a finite scan over forest weights and right tree pairs is
EXHAUSTIVE and the `seq₂` family is bounded by the right status. The
general min-gap scan over pair sets for any other left is not
implemented. The other two star rules do NOT add a family of
differences to enumerate, and this is worth stating exactly.
`star-head` requires only a body derivation `v₁ >ᵍ v₂` and puts NO
condition on the tails, so `v₁ ∷ v₂ ∷ [] >ᵍ v₂ ∷ v₁ ∷ []` — a gap-`0`
pair (`lift-swap`, MinGap §3, published by `mgpZ-go`): a star whose BODY
has a related pair is settled at `0`, and so is any `●` over it
(`mgap-●-bodypair`). When the body has NO related pair, the star
inversion `★-min-bound` says every star derivation is a `star-tail`
spine of equal heads ending in `star-cons-nil` — so its difference IS
a forest weight, and the walked set is the whole difference set of the
star: at a bounded right side the scan is EXHAUSTIVE. What is left at
a star left is therefore only the POSITIVE value after a refutation,
and §6.2 computes exactly that value at the BARE star over a
pair-free body with a bounded right; a left factor that is not built
over a star has no length set to walk at all.

## 6.4 Min-gap fuel for the search's `ShortPair` residual

The `●` residual of the witness search (Descend §7, `sp-●-right`)
consumes an `NRP` pair of the LEFT factor as fuel and asks whether the
right factor's length range absorbs the head pair's gap: the bounded
test is `len u + minLen s < len v + maxLen s`. That test is MONOTONE
in the fuel's gap, but `Descend.nrp-go` returns the FIRST pair its
structural rules reach — a sum's inner pair before any outer cross
pair — so a large-gap pair can FAIL the test while another pair of
the same left factor would witness the node. The min-gap status
publishes exactly the better fuel: `KnownM-go l = just (inj₁ mgp)`
carries a pair MINIMIZING the gap at `l`, and the test on IT is the
test on every pair (if the minimum pair fails, all fail; and an
`inj₂` status is a COMPLETE refutation — no fuel exists). `minNrp-go`
serves the search that fuel, falling back to the structural search
only where the status is unknown; `sp-●-right-min` is the residual
leg using it. Scope: the leg, not the whole search — Descend cannot
import this module (the min-gap machinery imports Descend), so
re-wiring `sp-go`/`find-witness-go` behind this fuel stays open. The §7
checks exhibit the gap: at `lM = (d³ + d²) ● (e + e²)` the published
minimum is `0` (a `●-dist` balance, `mgap-lM`), the structural pair
has gap `1` and FAILS the bounds test at `rM = c + ε` (range `1`),
and the minimum pair passes it (`resid-lM-new` vs. `resid-lM-old`).

```agda

```



## 6.5 The headline: a decision procedure (assembly)

The engine in this module provides the observable search layer. The row
theorem `Row★-core-all` discharges the remaining M-side case, and
`KnownD-known` closes the D-side. `cgp.robust.greedyposix.IsoCheck` uses these
totality proofs to define `short?`, `long?`, and `dec-Iso` as total `Dec`
procedures. The constructive `ᵍ→ᵖ`/`ᵖ→ᵍ` bridges use `der-≟` for the
greedy-order case.

```agda
-- helper: a refutation of the node's ShortPair/LongPair restricts to
--   a factor (the converse embeddings read a factor's witness as a
--   node witness).
-- Used by: ᵍⁱ→ᵖⁱ, ᵖⁱ→ᵍⁱ.
sp-no-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l + s ` loc ) → ¬ ShortPair l
sp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (sp-+←ˡ {l} {s} {loc} w)
sp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l + s ` loc ) → ¬ ShortPair s
sp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (sp-+←ʳ {l} {s} {loc} w)
sp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair l
sp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (sp-●-←ˡ {l} {s} {loc} w)
sp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair s
sp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (sp-●-←ʳ {l} {s} {loc} w)
sp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ShortPair ( m * nε ` loc ) → ¬ ShortPair m
sp-no-★ {m} {nε} {loc} ¬w w = ¬w (sp-★-←ˡ {m} {nε} {loc} w)
lp-no-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair l
lp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (lp-+←ˡ {l} {s} {loc} w)
lp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair s
lp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (lp-+←ʳ {l} {s} {loc} w)
lp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair l
lp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (lp-●-←ˡ {l} {s} {loc} w)
lp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair s
lp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (lp-●-←ʳ {l} {s} {loc} w)
lp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ LongPair ( m * nε ` loc ) → ¬ LongPair m
lp-no-★ {m} {nε} {loc} ¬w w = ¬w (lp-★-←ˡ {m} {nε} {loc} w)

-- Purpose: the residual records project to the fuel of their leg: a
--   `ShortResid●` head pair IS an `NRP` of the left factor (its first
--   three fields), a `LongResid●` head pair IS a `DNP` of it — so a
--   refutation of the fuel refutes the residual.
-- Used by: sp-●-resid-go, lp-●-resid-go.
shortResid→nrp : ∀ { l s : RE } → ShortResid● l s → NRP l
shortResid→nrp ( u₁ , ( v₁ , ( d₁ , ( le , _ ) ) ) ) = u₁ , ( v₁ , ( d₁ , le ) )
longResid→dnp : ∀ { l s : RE } → LongResid● l s → DNP l
longResid→dnp ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , _ ) ) ) ) = u₁ , ( v₁ , ( ¬e , ¬d₁ ) )

-- helper: irreflexivity of the strict order on ℕ (the record length
--   fields are instantiated by the SAME tree in the equal-head case).
-- Used by: nl→dnp-t; the LONG LEG `long?` at ε and at a letter.
¬<-refl-ℕ : ∀ { n : ℕ } → ¬ ( n Nat.< n )
¬<-refl-ℕ {zero} ()
¬<-refl-ℕ {suc n} (s≤s h) = ¬<-refl-ℕ h

-- Purpose: the star normal forms carry their leg's fuel. A `NormShort`
--   head pair is either a STRICT pair of the body (a `ShortPair`) or
--   its winner is not shorter (the `NRP` fuel) — the trichotomy of the
--   two head lengths is the whole proof, the record's other fields are
--   not needed. A `NormLong` head pair is a `DNP` of the body: its
--   non-derivation is closed under `star-head`, and EQUAL heads either
--   contradict the record's length field (empty tail) or feed
--   `star-cons-nil` into the `star-tail` premise.
-- Used by: sp-★-no, lp-★-no.
ns→fuel : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NormShort m nε loc → ShortPair m ⊎ NRP m
ns→fuel {m} {nε} {loc} ( w₁ , ( w₂ , ( t , ( d₀ , _ ) ) ) )
  with tri (length (proj₁ (flat {m} w₁))) (length (proj₁ (flat {m} w₂)))
... | inj₁ h = inj₁ ( w₁ , ( w₂ , ( d₀ , h ) ) )
... | inj₂ (inj₁ eq)
    = inj₂ ( w₁ , ( w₂ , ( d₀ , subst (λ z → length (proj₁ (flat {m} w₂)) Nat.≤ z)
                                      (sym eq) ≤-refl ) ) )
... | inj₂ (inj₂ h) = inj₂ ( w₁ , ( w₂ , ( d₀ , <⇒≤ h ) ) )

nl→dnp-t : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  ( w₁ w₂ : U m ) ( t : List (U m) )
  → ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (w₁ ∷ t)
        >ᵍ ListU {m} {nε} {loc} (w₂ ∷ []) )
  → length (proj₁ (flat (ListU {m} {nε} {loc} (w₂ ∷ []))))
      Nat.< length (proj₁ (flat (ListU {m} {nε} {loc} (w₁ ∷ t))))
  → DNP m
nl→dnp-t {m} {nε} {loc} w₁ w₂ [] ¬der hlen = w₁ , ( w₂ , ( no-≡ , no-ᵍ ) )
  where
  no-ᵍ : ¬ ( m ⊢ w₁ >ᵍ w₂ )
  no-ᵍ d₀ = ¬der (GreedyOrder.sub
             (GreedyOrder.star-head {m} {loc} {nε} {w₁} {w₂} {[]} {[]} d₀))
  --   the record's field reads |w₂| < |w₁| at an empty tail (len-single),
  --   and equal heads instantiate it at the SAME tree.
  no-≡ : ¬ ( w₁ ≡ w₂ )
  no-≡ e = ¬<-refl-ℕ
    (subst (λ z → length (proj₁ (flat {m} w₂)) Nat.< length (proj₁ (flat {m} z)))
       e (subst₂ _<_ (len-single {m} {nε} {loc} w₂)
                     (len-single {m} {nε} {loc} w₁) hlen))
nl→dnp-t {m} {nε} {loc} w₁ w₂ ( x ∷ xs ) ¬der hlen = w₁ , ( w₂ , ( no-≡ , no-ᵍ ) )
  where
  no-ᵍ : ¬ ( m ⊢ w₁ >ᵍ w₂ )
  no-ᵍ d₀ = ¬der (GreedyOrder.sub
             (GreedyOrder.star-head {m} {loc} {nε} {w₁} {w₂} {x ∷ xs} {[]} d₀))
  --   equal heads feed `star-cons-nil` into the `star-tail` premise.
  no-≡ : ¬ ( w₁ ≡ w₂ )
  no-≡ e = ¬der (GreedyOrder.sub
             (GreedyOrder.star-tail {m} {loc} {nε} {w₁} {w₂} {x ∷ xs} {[]}
               e (GreedyOrder.sub
                   (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}))))

nl→dnp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NormLong m nε loc → DNP m
nl→dnp {m} {nε} {loc} ( w₁ , ( w₂ , ( t , ( ¬der , ( hlen , _ ) ) ) ) )
  = nl→dnp-t {m} {nε} {loc} w₁ w₂ t ¬der hlen

-- Purpose: the no-sides of the exact decompositions (the IFF
--   directions of Descend §2/§4 plus the star normal form).
-- Used by: the SHORT LEG `short?` and the LONG LEG `long?` (the
--   partial pair tests that also read these were removed in (148)).
sp-+-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ CrossShort l s
  → ¬ ShortPair ( l + s ` loc )
sp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with sp-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

sp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ ShortResid● l s
  → ¬ ShortPair ( l ● s ` loc )
sp-●-no {l} {s} {loc} ¬l ¬s ¬ts w with descend-● {l} {s} {loc} w
... | inj₁ w′          = ¬l w′
... | inj₂ (inj₁ w′)   = ¬s w′
... | inj₂ (inj₂ ts)   = ¬ts ts

sp-★-no : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ShortPair m → ¬ NRP m → ¬ ShortPair ( m * nε ` loc )
sp-★-no {m} {nε} {loc} ¬sm ¬nrp w with short-★-normalize {m} {nε} {loc} w
... | inj₁ w′ = ¬sm w′
... | inj₂ ns with ns→fuel {m} {nε} {loc} ns
...   | inj₁ w′ = ¬sm w′
...   | inj₂ n  = ¬nrp n

lp-+-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair l → ¬ LongPair s → ¬ CrossShort l s
  → ¬ LongPair ( l + s ` loc )
lp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with lp-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

lp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair l → ¬ LongPair s → ¬ LongResid● l s
  → ¬ LongPair ( l ● s ` loc )
lp-●-no {l} {s} {loc} ¬l ¬s ¬tl w with descendLP-● {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ tl) = ¬tl tl

lp-★-no : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ LongPair m → ¬ DNP m → ¬ LongPair ( m * nε ` loc )
lp-★-no {m} {nε} {loc} ¬lm ¬dnp w with long-★-normalize {m} {nε} {loc} w
... | inj₁ w′ = ¬lm w′
... | inj₂ nl = ¬dnp (nl→dnp {m} {nε} {loc} nl)

-- Purpose: the ● residual, DECIDED from the status of the left
--   factor: the min-gap record feeds the exact residual test
--   (`resid-●?`), an `inj₂` status refutes the residual through the
--   projection of its record. On the long side the SAME two legs run
--   through the exact dual test `residLP-●-go` (MinGap §6) — plus the
--   `inj₂` refutation. Where THAT test stalls — the minimal pair's
--   long-gap is BELOW the span of s, but the pair is itself LONGER
--   (|v₁| < |u₁|), a LongPair of the left factor and not a residual
--   head pair, so it builds no witness and says nothing about the
--   other pairs of l — the residual is decided a SECOND time from the
--   FIT record: at a STAR-FREE left the pair list is complete, so
--   `residLP-fit?` (MinGap §6) takes the minimal pair AMONG THE PAIRS
--   CARRYING THE RESIDUAL'S SHAPE (|u₁| ≤ |v₁|) and decides the
--   question with NO proviso. What stays open is a star-containing
--   left, whose pair list cannot be enumerated (`sf? l` says no):
--   the LONG LEG reaches that case through the left child's OWN
--   `yes` witness, not through the residual (148 removed the partial leg
--   `dec-Long?` and, with it, the `minDnp?` fuel probe it read at `★`,
--   carries no proviso in either leg (MinGap `residLP-no`).
-- NAMING (`-go`, not `?`, per the rule of `IsoCheck` §0): the INNER
--   result IS a `Dec` — `resid-●?` decides the residual whenever the
--   left's status is in hand — but this function asks for that status
--   first, and `nothing` reports WHERE the question could not be formed:
--   the left's `KnownM-go` declined. `sp-●-resid-go-known` proves that never
--   happens, which is exactly why the caller reads it through `from-just`.
-- Used by: `sp-●-resid-go-known`, and read through `from-just` by the
--   SHORT LEG `short?` (`cgp.robust.greedyposix.IsoCheck`, 143). The
--   partial leg `dec-Short?` and its `●` clause lemma read it too until
--   (148) removed them.
sp-●-resid-go : ∀ { l s : RE } → Maybe ( Dec ( ShortResid● l s ) )
sp-●-resid-go {l} {s} with KnownM-go l
... | just (inj₁ mgp) = just (resid-●? {l} {s} mgp (bounds s))
... | just (inj₂ ¬nrp) = just (no (λ ts → ¬nrp (shortResid→nrp ts)))
... | nothing = nothing

-- the min-gap record first (cheap), and where that exact test stalls
--   (a minimal pair WITHOUT the residual's shape) the FIT record at a
--   star-free left (see the header above).
lp-●-go : ∀ { l s : RE } → ( dgp : DGP l ) → Maybe ( Dec ( LongResid● l s ) )
lp-●-go {l} {s} dgp with residLP-●-go {l} {s} dgp (bounds s)
...   | just d = just d
...   | nothing with sf? l
...     | yes sf = just (residLP-fit? {l} {s} sf (bounds s))
...     | no ¬sf = nothing

-- the D-side TWIN of `sp-●-resid-go`: ask for the left's status, then
--   decide the residual from the record (`lp-●-go`, which tries the exact
--   test `residLP-●-go` and, where that stalls, the FIT one) or refute it
--   from the `inj₂` proof. Same `-go` shape, same reason: `nothing` says
--   `KnownD-go` declined, a position `KnownD-known` rules out.
-- Used by: `lp-●-resid-go-¬LP` and the LONG LEG `long?` (IsoCheck).
lp-●-resid-go : ∀ { l s : RE } → Maybe ( Dec ( LongResid● l s ) )
lp-●-resid-go {l} {s} with KnownD-go l
... | just (inj₁ dgp) = lp-●-go dgp
... | just (inj₂ ¬dnp) = just (no (λ tl → ¬dnp (longResid→dnp tl)))
... | nothing = nothing

-- helper: the star case of the pair-wise order decision (inv-★-der
--   lists the only two rules at a cons/cons pair) and the absurd
--   inversion at an empty LEFT forest.
-- Used by: der-≟ at ★.
case-ᵍ-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { x y : U m } { xs ys : List (U m) }
  → Dec ( m ⊢ x >ᵍ y )
  → Dec ( x ≡ y )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs >ᵍ ListU {m} {nε} {loc} ys )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
          >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (yes d) _ _
  = yes (GreedyOrder.sub (GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} d))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (yes d₂)
  = yes (GreedyOrder.sub (GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e d₂))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (no ¬e) _ = no ¬der-cons
  where
  ¬der-cons : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
                 >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  ¬der-cons dᵍ with inv-★-der {m} {nε} {loc} {x} {y} {xs} {ys} dᵍ
  ... | inj₁ d₀      = ¬d d₀
  ... | inj₂ (e , _) = ⊥-elim (¬e e)
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (no ¬d₂) = no ¬der-tail
  where
  ¬der-tail : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
                 >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  ¬der-tail dᵍ with inv-★-der {m} {nε} {loc} {x} {y} {xs} {ys} dᵍ
  ... | inj₁ d₀      = ¬d d₀
  ... | inj₂ (_ , d₂) = ¬d₂ d₂

no-ᵍ-nil-cons : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { y : U m } { ys : List (U m) }
  → ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} []
        >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
no-ᵍ-nil-cons (GreedyOrder.sub ())

-- Purpose: the GREEDY order on a FIXED pair of parse trees, decided at
--   every regex. StarFreeDecide `dec-ᵍ` needs a star-free proof
--   because it recurses on the regex; this decision recurses on the
--   TREE shapes — seq₁/choice-ll/choice-rr/star-head sit on the head
--   pair, seq₂/star-tail on tree equality (`_⊢_≟_`) and the tails —
--   and every premise sits on a strict subtree, so the star case is
--   covered. At a star a cons/nil pair is related by `star-cons-nil`
--   and a nil/cons or nil/nil pair by no rule (absurd inversion).
-- Used by: ᵖ→ᵍ (the posix→greedy half of the Iso certificate),
--   `¬DNP→Uniq` (THIS module), SumTests §7.
der-≟ : ( r : RE ) → ( u v : U r ) → Dec ( r ⊢ u >ᵍ v )
der-≟ ε EmptyU EmptyU = no (no-RP-ε EmptyU EmptyU)
der-≟ ( $ c ` loc ) (LetterU c) (LetterU .c)
  = no (no-RP-$ (LetterU c) (LetterU c))
der-≟ ( l + s ` loc ) (LeftU x) (LeftU y)
  = case-ᵍ-LL {l} {s} {loc} {x} {y} (der-≟ l x y)
der-≟ ( l + s ` loc ) (LeftU x) (RightU y)
  = yes (GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc} {x} {y}))
der-≟ ( l + s ` loc ) (RightU x) (LeftU y) = no no-ᵍ-+RL
der-≟ ( l + s ` loc ) (RightU x) (RightU y)
  = case-ᵍ-RR {l} {s} {loc} {x} {y} (der-≟ s x y)
der-≟ ( l ● s ` loc ) (PairU u₁ u₂) (PairU v₁ v₂)
  = case-ᵍ-Pair {l} {s} {loc} {u₁} {v₁} {u₂} {v₂}
      (der-≟ l u₁ v₁) (l ⊢ u₁ ≟ v₁) (der-≟ s u₂ v₂)
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} [])
  = yes (GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}))
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} []) (ListU {m} {nε} {loc} (y ∷ ys))
  = no (no-ᵍ-nil-cons {m} {nε} {loc} {y} {ys})
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} []) (ListU {m} {nε} {loc} [])
  = no (no-ᵍ-nil-nil {m} {nε} {loc})
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
  = case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys}
      (der-≟ m x y) (m ⊢ x ≟ y)
      (der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} xs)
                         (ListU {m} {nε} {loc} ys))

-- Purpose: the constructive half of the normal-form equivalence: a
--   refutation of BOTH counterexample normal forms builds an `Iso`
--   certificate. The greedy→posix half maps the derivation through
--   the identical inner rule sets (a strictly shorter winner is the
--   `ShortPair` witness, a strictly longer one is posix `len->`); the
--   posix→greedy half decides the greedy order at the `len->` branch,
--   where the absence of a derivation IS the `LongPair` witness, and
--   maps the inner derivation at the `len-≡` branch.
-- Used by: `dec-Iso` (`cgp.robust.greedyposix.IsoCheck`); the
--   partial headline `dec-Iso?` that also read these went in (148).
-- Proof idea: mutual structural recursion on the derivation; the
--   sub-regex refutations come from the factor transfers sp-no-*/
--   lp-no-*.
mutual
  ᵍ→ᵖ : ∀ { r : RE } → ( ¬sp : ¬ ShortPair r ) → ∀ { u v : U r }
    → ( r ⊢ u >ᵍ v ) → r ⊢ u >ᵖ v
  ᵍ→ᵖ {r} ¬sp {u} {v} (GreedyOrder.sub dⁱ)
    with tri (length (proj₁ (flat u))) (length (proj₁ (flat v)))
  ... | inj₁ h = ⊥-elim (¬sp (u , ( v , ( (GreedyOrder.sub dⁱ) , h ) ) ))
  ... | inj₂ (inj₁ eq) = PosixOrder.len-≡ eq (ᵍⁱ→ᵖⁱ ¬sp dⁱ)
  ... | inj₂ (inj₂ h)  = PosixOrder.len-> h

  ᵍⁱ→ᵖⁱ : ∀ { r : RE } → ( ¬sp : ¬ ShortPair r ) → ∀ { u v : U r }
    → GreedyOrder._⊢_>ⁱ_ r u v → PosixOrder._⊢_>ⁱ_ r u v
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {LeftU x} {LeftU y} (GreedyOrder.choice-ll d₁)
    = PosixOrder.choice-ll {l} {s} {loc} {x} {y} (ᵍ→ᵖ (sp-no-+ˡ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {LeftU x} {RightU y} GreedyOrder.choice-lr
    = PosixOrder.choice-lr {l} {s} {loc} {x} {y}
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {RightU x} {LeftU y} ()
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {RightU x} {RightU y} (GreedyOrder.choice-rr d₁)
    = PosixOrder.choice-rr {l} {s} {loc} {x} {y} (ᵍ→ᵖ (sp-no-+ʳ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l ● s ` loc} ¬sp {PairU u₁ u₂} {PairU v₁ v₂} (GreedyOrder.seq₁ d₁)
    = PosixOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} (ᵍ→ᵖ (sp-no-●ˡ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l ● s ` loc} ¬sp {PairU u₁ u₂} {PairU v₁ v₂} (GreedyOrder.seq₂ e d₂)
    = PosixOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e (ᵍ→ᵖ (sp-no-●ʳ ¬sp) d₂)
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} []}
      GreedyOrder.star-cons-nil
    = PosixOrder.star-cons-nil {m} {loc} {nε} {x} {xs}
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (GreedyOrder.star-head d₁)
    = PosixOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} (ᵍ→ᵖ (sp-no-★ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (GreedyOrder.star-tail e d₂)
    = PosixOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e (ᵍ→ᵖ ¬sp d₂)

mutual
  ᵖ→ᵍ : ∀ { r : RE } → ( ¬lp : ¬ LongPair r ) → ∀ { u v : U r }
    → ( r ⊢ u >ᵖ v ) → r ⊢ u >ᵍ v
  ᵖ→ᵍ {r} ¬lp {u} {v} (PosixOrder.len-> h) with der-≟ r u v
  ... | yes d = d
  ... | no ¬d = ⊥-elim (¬lp (u , ( v , ( ¬d , h ) ) ))
  ᵖ→ᵍ {r} ¬lp {u} {v} (PosixOrder.len-≡ eq dⁱ) = GreedyOrder.sub (ᵖⁱ→ᵍⁱ ¬lp dⁱ)

  ᵖⁱ→ᵍⁱ : ∀ { r : RE } → ( ¬lp : ¬ LongPair r ) → ∀ { u v : U r }
    → PosixOrder._⊢_>ⁱ_ r u v → GreedyOrder._⊢_>ⁱ_ r u v
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {LeftU x} {LeftU y} (PosixOrder.choice-ll d₁)
    = GreedyOrder.choice-ll {l} {s} {loc} {x} {y} (ᵖ→ᵍ (lp-no-+ˡ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {LeftU x} {RightU y} PosixOrder.choice-lr
    = GreedyOrder.choice-lr {l} {s} {loc} {x} {y}
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {RightU x} {LeftU y} ()
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {RightU x} {RightU y} (PosixOrder.choice-rr d₁)
    = GreedyOrder.choice-rr {l} {s} {loc} {x} {y} (ᵖ→ᵍ (lp-no-+ʳ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l ● s ` loc} ¬lp {PairU u₁ u₂} {PairU v₁ v₂} (PosixOrder.seq₁ d₁)
    = GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} (ᵖ→ᵍ (lp-no-●ˡ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l ● s ` loc} ¬lp {PairU u₁ u₂} {PairU v₁ v₂} (PosixOrder.seq₂ e d₂)
    = GreedyOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e (ᵖ→ᵍ (lp-no-●ʳ ¬lp) d₂)
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} []}
      PosixOrder.star-cons-nil
    = GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (PosixOrder.star-head d₁)
    = GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} (ᵖ→ᵍ (lp-no-★ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (PosixOrder.star-tail e d₂)
    = GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e (ᵖ→ᵍ ¬lp d₂)

```

### TOTALITY: every regex gets a D record (`KnownD-go r ≢ nothing`)

`KnownD-known` proves totality by structural induction on the regex. The
concatenation case uses the shared tail chain and the DNP chain; the star
case uses the corresponding body chain. The decision layer consumes this
theorem without a residual row hypothesis.

```agda
-- helper: the head of a `just` refutes an equation with `nothing`.
-- Used by: every `nothing`/`just` clash in this file, the battery, and
--   the decision layer (`dec-Iso?-known`).
just≢nothing : {A : Set} {x : A} → ¬ ( just x ≡ nothing )
just≢nothing ()

-- Purpose: a RELATED pair is an UNRELATED pair the other way round:
--   `v >ᵍ u` would join `u >ᵍ v` into a cycle, and transitivity plus
--   `>→¬≡` refutes a cycle at REFLEXIVITY (`>-asym`). So the EMPTY D
--   verdict of a `●`-left (the `inj₂` record) is a ¬ DNP witness, and
--   an `RP` witness always makes the left record an `inj₁`.
-- Used by: ¬DNP→Uniq, ●-known.
RP→DNP : ∀ { r : RE } → RP r → DNP r
RP→DNP {r} ( u , ( v , u>v ) )
  = ( v , ( u , ( ( λ e → GreedyOrder.>→¬≡ u>v (sym e) )
                , ( λ d → GreedyOrder.>→¬≡ (GreedyOrder.>-trans u>v d)
                            refl ) ) ) )

-- Purpose: the EMPTY D verdict means ONE TREE: decide the tree pair
--   (`tree-≟`); distinct trees with NO derivation are a DNP pair
--   directly, and two derivations between the same pair contradict
--   `>-asym`. The child verdicts are hypotheses, so this is plain
--   recursion — no equation about a stuck `dnp-go` call is ever asked.
-- Used by: ●-known (the `inj₂` left record at a derivation-free left).
¬DNP→Uniq : ( r : RE ) → ¬ DNP r → Uniq r
¬DNP→Uniq r ¬q u v with tree-≟ {r} u v
... | yes e = e
... | no ¬e with der-≟ r u v
...   | no ¬d = ⊥-elim (¬q ( u , ( v , ( ¬e , ¬d ) ) ))
...   | yes d with der-≟ r v u
...     | no ¬d′ = ⊥-elim (¬q (RP→DNP ( u , ( v , d ) )))
...     | yes d′ = ⊥-elim (GreedyOrder.>→¬≡ (GreedyOrder.>-trans d d′)
                                            refl)

-- Purpose: `dnp-go` says NOTHING only at a single-tree STAR-FREE regex:
--   the `+` and `★` steps never answer nothing, at `●` a CHILD pair
--   lifts (`dnp-●-go`), and two nothing verdicts compose (`uniq-●`,
--   `sf-●`). The pair is what the `●` D tail needs at the right, so
--   this closes the tail's `uniq?`-declined case (`huq`).
-- Used by: dnp-go-chain-● (THIS module).
dnp-●-go-neverˡ : ∀ { l s : RE } { loc : ℕ } ( p : DNP l ) ( vs : Maybe (DNP s) )
  → ¬ ( dnp-●-go {l} {s} {loc} (just p) vs ≡ nothing )
dnp-●-go-neverˡ ( u , ( v , ( ¬e , ¬d ) ) ) vs ()

dnp-●-go-neverʳ : ∀ { l s : RE } { loc : ℕ } ( q : DNP s )
  → ¬ ( dnp-●-go {l} {s} {loc} nothing (just q) ≡ nothing )
dnp-●-go-neverʳ ( u , ( v , ( ¬e , ¬d ) ) ) ()

dnp-★-go-never : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } ( v : Maybe (DNP m) )
  → ¬ ( dnp-★-go {m} {nε} {loc} v ≡ nothing )
dnp-★-go-never (just p) ()
dnp-★-go-never nothing ()

dnp-go-chain-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dnp-go l ≡ nothing ) → Uniq l × StarFree l )
  → ( hs : ( dnp-go s ≡ nothing ) → Uniq s × StarFree s )
  → ( en : dnp-go ( l ● s ` loc ) ≡ nothing )
  → Uniq ( l ● s ` loc ) × StarFree ( l ● s ` loc )
dnp-go-chain-● {l} {s} {loc} hl hs en with dnp-go l | dnp-go s
... | just p | _ = ⊥-elim (dnp-●-go-neverˡ p (dnp-go s) en)
... | nothing | just q = ⊥-elim (dnp-●-go-neverʳ q en)
... | nothing | nothing
    = ( uniq-● (proj₁ (hl refl)) (proj₁ (hs refl))
      , sf-● (proj₂ (hl refl)) (proj₂ (hs refl)) )

dnp-go-chain : ( r : RE ) → ( en : dnp-go r ≡ nothing ) → Uniq r × StarFree r
dnp-go-chain ε _ = ( uniq-ε , sf-ε )
dnp-go-chain ( $ c ` loc ) _ = ( uniq-$ , sf-$ )
dnp-go-chain ( l + s ` loc ) en = ⊥-elim (just≢nothing en)
dnp-go-chain ( l ● s ` loc ) en = dnp-go-chain-● (dnp-go-chain l) (dnp-go-chain s) en
dnp-go-chain ( m * nε ` loc ) en = ⊥-elim (dnp-★-go-never (dnp-go m) en)

-- Purpose: the exact decision form of `dnp-go`: `just` supplies a witness,
-- and `nothing` yields `Uniq`, contradicting the distinct trees in a DNP.
dnp? : (r : RE) → Dec (DNP r)
dnp? r with dnp-go r in eq
... | just p = yes p
... | nothing =
  no (λ { (u , (v , (¬e , _))) →
    ¬e (proj₁ (dnp-go-chain r eq) u v) })

-- Purpose: a factor WITHOUT one flat length carries a DNP pair: at `+`
--   unconditionally (`dnp-+`), at `●` by padding either factor's pair
--   (`dnp-●ˡ-pad`, `dnp-●ʳ-pad-self`), at `★` by the empty forest
--   against one tree (`dnp-★`). This is the EXACTNESS of `flatVal-go`:
--   its `nothing` is evidence, not a shrug.
-- Used by: not-flat→dnp (THIS module).
not-flat→dnp-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( flatVal-go l ≡ nothing ) → DNP l )
  → ( hs : ( flatVal-go s ≡ nothing ) → DNP s )
  → ( en : flatVal-go ( l ● s ` loc ) ≡ nothing )
  → DNP ( l ● s ` loc )
not-flat→dnp-● {l} {s} {loc} hl hs en with flatVal-go l | flatVal-go s
... | nothing | _ = dnp-●ˡ-pad {l} {s} {loc} {anyTree s} (hl refl)
... | just _ | nothing = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (hs refl)
... | just _ | just _ = ⊥-elim (just≢nothing en)

not-flat→dnp : ( r : RE ) → ( en : flatVal-go r ≡ nothing ) → DNP r
not-flat→dnp ε ()
not-flat→dnp ( $ c ` loc ) ()
not-flat→dnp ( l + s ` loc ) en = dnp-+ {l} {s} {loc}
not-flat→dnp ( l ● s ` loc ) en = not-flat→dnp-● (not-flat→dnp l)
                                                 (not-flat→dnp s) en
not-flat→dnp ( m * nε ` loc ) en = dnp-★ {m} {nε} {loc}

-- the minimality field of a DGP record, named so a tail lemma can
--   take the PAIR apart (the tail's tests read `keyD` of the pair
--   only, never this field).
-- Used by: ●-tail-pair, ●-tail-noR.
MinRec : ( r : RE ) → DNP r → Set
MinRec r p = ( q : DNP r ) → dgapP r ( proj₁ p , proj₁ (proj₂ p) )
                       Nat.≤ dgapP r ( proj₁ q , proj₁ (proj₂ q) )
```

```agda
-- Purpose: the D tail PUBLISHES whenever the LEFT record carries a
--   PAIR and the right record is an `inj₁`: every test the tail reads
--   answers and every answer is covered — the single-valued rule takes
--   the pair of `dnp-go s` or the YES of `uniq? s` (a single-valued
--   right whose search found nothing is SINGLE-TREE, and `huq` says
--   its NO contradicts `dnp-go-chain`); the star-free search takes the
--   YES of `sf? (l ● s)`; the FIT rule takes the UNBOUNDED range (the
--   `absorb-tree` exists) and the YES of `fit-test?`; the MIN rule
--   takes the YES of `R ≤? L ∸ M`; and the PAIR rule publishes at
--   BOTH answers of `R ≤? L ∸ (M ∸ m)`. The three computed inputs are
--   parameters, split ONCE here (see the section prologue).
-- Used by: KnownD-known (via ●-known).
●-tail-pair : ∀ { l s : RE } { loc : ℕ }
  → { pL : DNP l } → ( bL : MinRec l pL )
  → { pS : DNP s } → ( bS : MinRec s pS )
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₁ ( pS , bS ))) fvs bs ms ≡ nothing )
  → ⊥
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq (just ( n , fv )) bs ms e
  with dnp-go s
... | just _ = just≢nothing e
... | nothing with uniq? s
...   | yes _ = just≢nothing e
...   | no ¬uq = ¬uq (huq refl)
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  with sf? ( l ● s ` loc )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e | yes _
  = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e | no ¬sf
  with bs | ms
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) with absorb-tree {l} {s} pL h wl
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) | ( _ , _ ) = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  with fit-test? {l} {s} pL wM wm
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit with keyD {s} pS Nat.≤? ( keyD {l} pL Nat.∸ M )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller
  with keyD {s} pS Nat.≤? ( keyD {l} pL Nat.∸ ( M Nat.∸ m ) )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller | no _ = just≢nothing e

-- Purpose: the same tail at an EMPTY right record. MIN and PAIR
--   decline (both compare against the right minimum `R`), so the tail
--   publishes only through the single-valued rule (as above) or the
--   FIT rule; the one dead combination — FIT declining too — cannot
--   happen, because a NON-single-valued right carries a DNP pair
--   (`not-flat→dnp`) against the right record's `¬ DNP` (`¬ns`).
-- Used by: KnownD-known (via ●-known).
●-tail-noR : ∀ { l s : RE } { loc : ℕ }
  → { pL : DNP l } → ( bL : MinRec l pL )
  → ( ¬ns : ¬ DNP s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( hnf : ( fvs ≡ nothing ) → DNP s )
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₂ ¬ns)) fvs bs ms ≡ nothing )
  → ⊥
●-tail-noR {l} {s} {loc} {pL} bL ¬ns (just ( n , fv )) hnf huq bs ms e
  with dnp-go s
... | just _ = just≢nothing e
... | nothing with uniq? s
...   | yes _ = just≢nothing e
...   | no ¬uq = ¬uq (huq refl)
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  with sf? ( l ● s ` loc ) | bs | ms
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | yes _ | _ | _ = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) with absorb-tree {l} {s} pL h wl
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) | ( _ , _ ) = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  with fit-test? {l} {s} pL wM wm
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | yes _ = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit = ⊥-elim (¬ns (hnf refl))

-- the dispatch clauses, one per constructor, each closing EVERY
--   answer of the tests that constructor runs. The child records are
--   hypotheses: the induction is the structural recursion of
--   `KnownD-known` itself.
+-known : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownD-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD-go s ≡ nothing ) → ⊥ )
  → ( e : KnownD-go ( l + s ` loc ) ≡ nothing ) → ⊥
+-known {l} {s} {loc} hl hs e with KnownD-go l | KnownD-go s
... | nothing | _ = hl refl
... | just _ | nothing = hs refl
... | just _ | just _ = just≢nothing e

★-known : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( eh : ( dnp-go m ≡ nothing ) → StarFree m )
  → ( e : KnownD-go ( m * nε ` loc ) ≡ nothing ) → ⊥
★-known m nε loc eh e with sf? m
★-known m nε loc eh e | no ¬sf with dnp-go m
★-known m nε loc eh e | no ¬sf | nothing = ¬sf (eh refl)
★-known m nε loc eh e | no ¬sf | just _  = just≢nothing e
★-known m nε loc eh e | yes sf with dgpSR m sf
★-known m nε loc eh e | yes sf | found _ _ _ _ = just≢nothing e
★-known m nε loc eh e | yes sf | none _ = just≢nothing e

-- The case tree MIRRORS the dispatch level by level, matching only
--   terms the previous patterns have already EXPOSED: `KnownD-go s` is
--   deliberately NOT matched with the children (its occurrences must
--   stay visible for the tail, and its `nothing` answer is closed by
--   `hs` exactly where the dispatch asks for the record).
●-known : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownD-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD-go s ≡ nothing ) → ⊥ )
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( e : KnownD-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-known {l} {s} {loc} hl hs huq e with KnownD-go l
●-known {l} {s} {loc} hl hs huq e | nothing = hl refl
●-known {l} {s} {loc} hl hs huq e | just kl with rp? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl with kl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL )
    with uniq? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    with sfD-go ( l ● s ` loc )
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | just _ = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal-go s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal-go s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | just (inj₁ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | just (inj₂ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql with uniq? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | no ¬ul
  = ¬ul (¬DNP→Uniq l ¬ql)
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | just (inj₁ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | just (inj₂ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp with kl
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₂ ¬ql
  = ¬ql (RP→DNP rp)
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL )
    with ●-goD-0ʳ {l} {s} {loc} ( KnownD-go s )
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | just _
  = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal-go s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal-go s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e

-- Purpose: EVERY regex gets a D record: `KnownD-go r ≡ nothing` is
--   absurd for every `r`. This RETIRES the §7 (15) audit as a
--   question — the audit's five shapes are instances (SumTests §7 (16)) — and
--   it says what the DON'T-KNOW paragraph of the `KnownD-go` header used
--   to leave open: `nothing` is never the answer. A MISSING record
--   never happens; the EMPTY (`inj₂`) record is carried by the rules
--   that read it: at a UNIQUE left `●-goD-go` transports either right
--   verdict (`dgp-●ʳ`/`inv-DNP-●`), at a NON-unique left the shared
--   TAIL reads the right record directly (`●-tail-pair`/`●-tail-noR`),
--   and an `inj₂` LEFT with related pairs cannot happen (`RP→DNP`
--   makes those the `inj₁`; an `rp?`-free left that lacks a pair is
--   single-tree, `¬DNP→Uniq`). So `dgapSC r ≡ nothing` now means
--   EXACTLY "the record is the EMPTY one" — the node has NO DNP
--   pair — never a gap in the criterion.
-- Used by: `lp-●-resid-go-¬LP` (the decision module,
--   `cgp.robust.greedyposix.IsoCheck`) and THROUGH it the
--   LONG LEG `long?` there (144, via its `knownD?`),
--   the SumTests §7 (16) checks
--   and the §7 (31) `lp31-D*` anchors.
KnownD-known : ( r : RE ) → ( e : KnownD-go r ≡ nothing ) → ⊥
KnownD-known ε ()
KnownD-known ( $ c ` loc ) ()
KnownD-known ( l + s ` loc ) e = +-known (KnownD-known l) (KnownD-known s) e
KnownD-known ( l ● s ` loc ) e = ●-known (KnownD-known l) (KnownD-known s)
    ( λ en → proj₁ (dnp-go-chain s en) ) e
KnownD-known ( m * nε ` loc ) e
  = ★-known m nε loc ( λ en → proj₂ (dnp-go-chain m en) ) e

-- Purpose: decide DGP from the total D-status oracle. The positive arm
-- supplies the DGP record; the negative arm refutes any DNP witness.
-- The impossible `nothing` arm is refuted by KnownD-known.
-- Used by: downstream decision layers.
dgp? : (r : RE) → Dec (DGP r)
dgp? r with KnownD-go r in eq
... | just (inj₁ dgp) = yes dgp
... | just (inj₂ ¬dnp) = no (λ { (p , _) → ¬dnp p })
... | nothing = ⊥-elim (KnownD-known r eq)
```

### TOTALITY-M: the driver, the rows, and the row theorem

`KnownM-known-sf` handles the structural and star-free cases. The remaining
related-left concatenation row is discharged by `Row★-core-all` through
`●-row★-reduce`. `IsoCheck` instantiates these facts to obtain the total
M-status oracle and the total `short?`/`dec-Iso` decisions.

```agda
-- helper: the exact star-free search declines ONLY at a
--   star-containing regex.
-- Used by: `●-go-known`, `KnownM-go-sf`, `●-rn-never-sum-sf`,
--   `●-row★-core-sum-sf` (THIS module).
sfM-go-nothing : ( r : RE ) → ( e : sfM-go r ≡ nothing ) → ¬ StarFree r
sfM-go-nothing r e with sf? r
... | yes sf = λ ¬sf → just≢nothing e
... | no ¬sf = ¬sf

-- Lemma: a star-CONTAINING regex carries a length-ordered related
--   PAIR (NRP). At a STAR the pair is the canonical one — the star
--   derivation `star-cons-nil` relates a singleton forest to the
--   EMPTY forest (the ε-tree of the star), and the length side is
--   `z≤n` (the same witness `rp?`/`nrp-go` hardcode). It travels up
--   the spine through the transports the core search `CT-go` runs: at
--   a `+` an injection (`nrp-+ˡ`/`nrp-+ʳ`), at a `●` a padding with
--   one tree of the sibling (`nrp-●-padˡ`/`nrp-●ʳ-pad`, no property
--   of that tree needed). The recursion follows the regex; at a
--   `+`/`●` the `sf?` split picks the star-containing factor (both
--   factors star-free is absurd). This is the `CT-go` witness, stated
--   as a theorem: the EMPTY verdict `inj₂` is IMPOSSIBLE at a
--   star-containing regex.
-- Used by: `+-row`, `noSide-zeroPair`, `●-rn-never-NoRel` (THIS module).
-- Cited by: the TOTALITY-M analysis.
nrp-of-¬sf : ( r : RE ) → ( ¬sf : ¬ StarFree r ) → NRP r
nrp-of-¬sf ε ¬sf = ⊥-elim (¬sf sf-ε)
nrp-of-¬sf ( $ c ` loc ) ¬sf = ⊥-elim (¬sf sf-$)
nrp-of-¬sf ( m * nε ` loc ) ¬sf
    = ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , ( GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]})
      , z≤n ) )
nrp-of-¬sf ( l + s ` loc ) ¬sf with sf? l | sf? s
... | yes sf₁ | yes sf₂ = ⊥-elim (¬sf (sf-+ sf₁ sf₂))
... | yes sf₁ | no ¬sf₂ = nrp-+ʳ (nrp-of-¬sf s ¬sf₂)
... | no ¬sf₁ | _ = nrp-+ˡ (nrp-of-¬sf l ¬sf₁)
nrp-of-¬sf ( l ● s ` loc ) ¬sf with sf? l | sf? s
... | yes sf₁ | yes sf₂ = ⊥-elim (¬sf (sf-● sf₁ sf₂))
... | yes sf₁ | no ¬sf₂ = nrp-●ʳ-pad {l} {s} {loc}
                              {anyTree l} (nrp-of-¬sf s ¬sf₂)
... | no ¬sf₁ | _ = nrp-●-padˡ {l} {s} {loc}
                           {anyTree s} (nrp-of-¬sf l ¬sf₁)

-- ===== THE NO-SIDE THEOREM: THE DECLINED SIDE STILL FORCES ZERO =====

-- The `+-ub` window leaf is TOTAL on published sides
--   (`minDiff-ub-go-just`, Semilinear §8/§9); the ONE configuration it
--   does not cover is a child whose SIDE `Sem-side` declines.
--   Semilinear §8 pins that shape (a star over a body whose side is
--   a concatenation — `mon-side` declines `sdd-cat`; §7
--   `sd-cat-mon`), and the ∪/⊕ catch-arms propagate the `nothing`
--   upward. §7 (26) OBSERVED the engine pre-empting such a child at
--   every root it pinned — the `+-goM` zero arms read the child's
--   zero minimum before the scan runs. This section promotes that
--   observation to a theorem. The argument is the contrapositive
--   (`sfSide-bdd`): a DECLINED side needs a star below, and a
--   star's swapped pair reads ZERO; the both-published arms read
--   `just` because the merges are TOTAL on sides in hand
--   (`∪-merge`/`⊕-merge`, Semilinear). All side hypotheses are
--   carried as `in`-bound equations of the with-scrutinee — the
--   only form in which a split VALUE can name the term it computes.

-- helper: a VALUE-level witness that a `Sem-side` call published a
--   BOUND. The witness is indexed by the COMPUTED VALUE (a side
--   record alone would say nothing: every regex admits hand-made
--   `sdd-cat`/`sdd-sum` wrappers over its own side).
-- Used by: sfSide-bdd.
data BddVal : ( A : SL ) → Maybe ( Side A ) → Set where
  bv : ∀ { A u b } → BddVal A ( just ( sdd-bdd u b ) )

-- Lemma: a STAR-FREE regex publishes a BOUND — the merge arms of
--   `Sem-side` close the star-free shapes (∪: two bounds, ⊕: bounds
--   add), and a `nothing`/pump/sum value needs a star below
--   (induction). This is the exact contrapositive of the Semilinear
--   §8 shape audit.
-- Used by: noSide-zeroPair (the star clause).
sfSide-bdd : ( r : RE ) → ( sf : StarFree r )
  → { sv : Maybe ( Side (lenSL r) ) } → ( Sem-side (lenSL r) ≡ sv )
  → BddVal (lenSL r) sv
sfSide-bdd ε sf-ε refl = bv
sfSide-bdd ( $ c ` loc ) sf-$ refl = bv
sfSide-bdd ( l + s ` loc ) (sf-+ sf₁ sf₂) ev
  with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | sv₁ | sv₂ with sfSide-bdd l sf₁ e₁ | sfSide-bdd s sf₂ e₂
...   | bv | bv = subst (λ w → BddVal (lenSL l ∪ lenSL s) w) ev bv
sfSide-bdd ( l ● s ` loc ) (sf-● sf₁ sf₂) ev
  with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | sv₁ | sv₂ with sfSide-bdd l sf₁ e₁ | sfSide-bdd s sf₂ e₂
...   | bv | bv = subst (λ w → BddVal (lenSL l ⊕ lenSL s) w) ev bv
sfSide-bdd ( m * nε ` loc ) ()

-- helper: ANY ordered pair of a star BODY makes the STAR answer
--   ZERO: the swap-tail forests `([u , v] , [v , u])` are related
--   (star-head takes INDEPENDENT tails) and have EQUAL lengths.
--   This is `lift-swap`'s construction (MinGap §3) stated on bare
--   pairs (the pair, not the minimality record — the zero theorem
--   needs only the witness).
-- Used by: noSide-zeroPair (the star clause).
star-zeroPair : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : NRP m ) → Σ[ q ∈ NRP ( m * nε ` loc ) ]
      ( keyN {m * nε ` loc} q ≡ zero )
star-zeroPair {m} {nε} {loc} ( u , ( v , ( d , _ ) ) )
    = ( xs , ( ys , ( GreedyOrder.sub (GreedyOrder.star-head d)
                    , subst (λ z → length (proj₁ (flat {m * nε ` loc} ys)) Nat.≤ z)
                        (sym eq2) ≤-refl ) ) )
      , trans (cong₂ _∸_ eq2 (refl {x = length (proj₁ (flat {m * nε ` loc} ys))}))
              (n∸n≡0 (length (proj₁ (flat {m * nε ` loc} ys))))
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} ( u ∷ v ∷ [] )
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( v ∷ u ∷ [] )
  wl2 : ( t s : U m )
    → wlen {m} (t ∷ s ∷ [])
      ≡ length (proj₁ (flat {m} t)) + length (proj₁ (flat {m} s))
  wl2 t s = cong (length (proj₁ (flat {m} t)) +_)
             (+-identityʳ (length (proj₁ (flat {m} s))))
  eq-wl : wlen {m} (u ∷ v ∷ []) ≡ wlen {m} (v ∷ u ∷ [])
  eq-wl = trans (wl2 u v) (trans (sym (+-comm (length (proj₁ (flat {m} v)))
                                              (length (proj₁ (flat {m} u)))))
                                 (sym (wl2 v u)))
  eq2 : length (proj₁ (flat {m * nε ` loc} xs))
      ≡ length (proj₁ (flat {m * nε ` loc} ys))
  eq2 = trans (len-ListU {m} {nε} {loc} (u ∷ v ∷ []))
          (trans eq-wl (sym (len-ListU {m} {nε} {loc} (v ∷ u ∷ []))))

-- Lemma (THE NO-SIDE THEOREM): a regex whose LENGTH DESCRIPTION is
--   declined (`Sem-side (lenSL r) ≡ nothing`) ALWAYS carries an
--   ordered related pair of gap ZERO. At a STAR the body is never
--   star-free — `sfSide-bdd` refutes that reading — so the body has
--   a pair (`nrp-of-¬sf`) and `star-zeroPair` swaps it to the key-0
--   pair; at `+`/`●` the pair travels up through the key-preserving
--   lifts (`gap-+ˡ`/`gap-+ʳ`, `gap-●-padˡ`/`gap-●-pad` with
--   `anyTree` padding), and a BOTH-PUBLISHED arm reads `just` (the
--   merge is total on sides in hand) — absurd against `nothing`.
-- Used by: `noSide-zeroMin` (THIS module); the `noSide-*` anchors of
--   §7 (27) of `SumTests`.
noSide-zeroPair : ( r : RE )
  → ( Sem-side (lenSL r) ≡ nothing )
  → Σ[ q ∈ NRP r ] ( keyN {r} q ≡ zero )
noSide-zeroPair ε ns = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( $ c ` loc ) ns = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l + s ` loc ) ns
  with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
noSide-zeroPair ( l + s ` loc ) ns | just sl | just ss = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l + s ` loc ) ns | nothing | _ with noSide-zeroPair l eₗ
noSide-zeroPair ( l + s ` loc ) ns | nothing | _ | q , eq
    = ( nrp-+ˡ {l} {s} {loc} q , trans (gap-+ˡ {l} {s} {loc} q) eq )
noSide-zeroPair ( l + s ` loc ) ns | just sl | nothing with noSide-zeroPair s eₛ
noSide-zeroPair ( l + s ` loc ) ns | just sl | nothing | q , eq
    = ( nrp-+ʳ {l} {s} {loc} q , trans (gap-+ʳ {l} {s} {loc} q) eq )
noSide-zeroPair ( l ● s ` loc ) ns
  with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
noSide-zeroPair ( l ● s ` loc ) ns | just sl | just ss = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l ● s ` loc ) ns | nothing | _ with noSide-zeroPair l eₗ
noSide-zeroPair ( l ● s ` loc ) ns | nothing | _ | q , eq
    = ( nrp-●-padˡ {l} {s} {loc} {anyTree s} q
      , trans (gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq )
noSide-zeroPair ( l ● s ` loc ) ns | just sl | nothing with noSide-zeroPair s eₛ
noSide-zeroPair ( l ● s ` loc ) ns | just sl | nothing | q , eq
    = ( nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
      , trans (gap-●-pad {l} {s} {loc} {anyTree l} q) eq )
noSide-zeroPair ( m * nε ` loc ) ns
  with sf? m | posVal (lenSL m) in ep | Sem-side (lenSL m) in em
noSide-zeroPair ( m * nε ` loc ) ns | no ¬sf | _ | _
  = star-zeroPair (nrp-of-¬sf m ¬sf)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | nothing | _
  = ⊥-elim (posVal-lenSL-known m nε ep)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just pv | nothing
  with sfSide-bdd m sf em
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just pv | nothing | ()
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  with sfSide-bdd m sf em | exact-∀ (lenSL m) p
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  | bv | ok ex = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  | bv | fail = ⊥-elim (just≢nothing ns)

-- Theorem (the no-side pre-emption, promoted): a no-side regex with
--   a KNOWN status publishes its ZERO minimum — the key-0 pair
--   bounds the MINIMUM to `0` by the minimality field, and
--   `zeroMin-go` reads that number as a test. At the `+` dispatch the
--   zero arm (`mgp-+ˡ0`/`mgp-+ʳ0`) therefore fires before `+-ub` is
--   consulted: a DECLINED child side never declines the node.
-- Used by: the `+-row` clauses and `noSide-⊥` (THIS module); the
--   `noSide-node-min` anchor of §7 (27) of `SumTests`.
noSide-zeroMin : ∀ { r : RE } → ( kr : KGap r )
  → ( Sem-side (lenSL r) ≡ nothing ) → is-just (zeroMin-go kr) ≡ true
noSide-zeroMin {r} (inj₂ ¬nr) ns
  = ⊥-elim (¬nr (proj₁ (noSide-zeroPair r ns)))
noSide-zeroMin {r} (inj₁ ( p , minp )) ns with noSide-zeroPair r ns
... | q , eq with keyN {r} p ≤? zero
...   | yes p0 = refl
...   | no ¬p0 = ⊥-elim (¬p0 (subst (keyN {r} p Nat.≤_) eq (minp q)))

-- The BLANKET `+` row: the dispatch NEVER declines at KNOWN children
--   — no hypothesis at all. The case tree is `+-rowM`'s verbatim with
--   `nub` dropped; its chain binds the zero-minimum tests with `in`
--   (`zeroMin-go kl in gₗ | zeroMin-go ks in gₛ`), and the four `nub`
--   leaves become the scan leaf read TOTAL: at two PUBLISHED sides
--   `minDiff-ub-go` answers (`minDiff-ub-go-just` — the window oracle
--   `WindowSide-go` is total on sides, Semilinear §8/§9), and a
--   DECLINED side contradicts the child's own KNOWN status through
--   the no-side theorem (`noSide-zeroMin`: the declined side FORCES
--   a zero minimum — its `is-just (zeroMin-go kl) ≡ true` transports
--   along the chain equation `gₗ` to `false ≡ true`) — the §7 (26)
--   pre-emption, promoted. With this row the `KnownM-known` driver
--   needs ONLY the `●-row`.
-- Used by: `KnownM-known-sf` (the star half of the row bridge, THIS module).
-- Cited by: the TOTALITY-M discussion.
+-row : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( e : KnownM-go ( l + s ` loc ) ≡ nothing ) → ⊥
+-row {l} {s} {loc} hl hs e with KnownM-go l | KnownM-go s
+-row {l} {s} {loc} hl hs e | nothing | _ = hl refl
+-row {l} {s} {loc} hl hs e | _ | nothing = hs refl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    with at-dec l zero | at-dec s zero | zeroMin-go kl in gₗ | zeroMin-go ks in gₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)

-- the STAR row of the M oracle: at a STAR the status is NEVER
--   missing — `mgpZ-go` answers at every body (MinGap §3). The case
--   tree mirrors `mgpZ-go`'s single test (its two branches both
--   publish).
-- Used by: `KnownM-known-sf` (THIS module); the `KnownM-go-★*` battery
--   lemmas (test.SumBattery, read by the §7 (29)/(31) chains).
★-knownM : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( e : KnownM-go ( m * nε ` loc ) ≡ nothing ) → ⊥
★-knownM m nε loc e with rp? m
... | yes _ = just≢nothing e
... | no  _ = just≢nothing e

-- ===== THE ROW ON THE SHAPES ITS OWN DISPATCH READS OFF THE RECORDS ==

-- helpers: two constructors of `Bool` are not equal — what discharges
--   the arm a pinned polarity excludes.
-- Used by: `Maybe-polarity` (THIS module); the `false`/`true` clash
--   refuters in the battery and the §7 probes.
¬f≡t : ( e : false ≡ true ) → ⊥
¬f≡t ()

-- THREE SHAPES ON WHICH THE ROW IS A THEOREM. `●-Row★` is a hypothesis;
--   on these three it needs none, and they are exactly the shapes the
--   `●` clause of `KnownM-go` reads off its TWO records plus the engine
--   tests `flatVal-go`/`rp?`:
--   * the LEFT publishes a ZERO minimum — `mgp-●-0` propagates it
--     through seq₁, the first arm of `●-goM`;
--   * the RIGHT publishes a ZERO minimum — `mgp-●-0ʳ` propagates it
--     through seq₂, the first arm of `●-goM-r0` (a clause reached only
--     past the `rp? s`/`flatVal-go` short-circuit of `●-goM-r`, which the
--     proof mirrors);
--   * the RIGHT is SINGLE-VALUED (`flatVal-go` publishes) and carries NO
--     related pair — `mgp-●-flat` lifts the left's verdict, either
--     polarity.
--   Each proof runs the dispatch one with-level at a time, as `●-norowM`
--   and the `+-row` tree do: a publication at any level is absurd
--   against the row hypothesis, and the PINNED POLARITY of the shape is
--   what closes the arm the shape excludes — that is why the shape
--   hypotheses are written as Boolean equations.
--   A FOURTH PIECE IS `●-row★-rn` below: the row is discharged wherever
--   the re-association bridge `●-min-★rn-go` publishes, whatever the
--   record-level rules did.
--   WHAT STAYS OPEN is everything else: both records publish a POSITIVE
--   minimum and the right is multi-valued or pair-carrying. There the
--   answer can only come from the exact-distance rule `●-dist`, the five
--   §6.2 record scans, or the re-association bridge — and §7 (32)
--   measures exactly that region: at the eighteen star-containing nodes
--   it tries the row HOLDS, and at the fourteen that are genuine
--   instances of it (the other four have an UNRELATED left, so the
--   engine takes its derivation-free `●-go` branch there) one of
--   `●-dist`, `●-goM-★` or the §6.3 pair-set scan fires — the union of
--   the three is exactly those fourteen (`r32-cover-is`).
-- Used by: §7 (32) of `SumTests` (exercising the moved machinery).
-- Cited by: the §8 audit (this module; the shape the open row still has).

-- ===== THE FIRST STEP OF THE CHAIN, AS A THEOREM: A ZERO MINIMUM =====
--   ===== OF THE LEFT FACTOR IS ENOUGH — `●-goM` PUBLISHES =====
--
-- §7 (32)-(34) measure the dispatch chain piece by piece and the first
--   piece is the biggest: `r32-bothZ?` isolates the nodes where NEITHER
--   zero arm fires, and it is empty at every node of (33) and (34) and
--   at 44 of the 48 instances of (32). Here the LEFT half of that piece
--   is a THEOREM, so it stops being a measurement. Note this is NOT the
--   shape `●-row★-0ˡ` covers: that one concludes about the ORACLE; this
--   one concludes about the ENGINE, `●-goM` itself, and needs no
--   hypothesis about the right factor at all — the left's zero test is
--   the first action of the dispatch.

-- THE SECOND LINK — THE ZERO MINIMUM OF THE RIGHT FACTOR. `●-goM-r`
--   reaches `mgp-●-0ʳ` (seq₂) past the left's zero arm and past the
--   single-valued-right lift, and its complement is exactly what
--   `r32-bothZ?` measures (empty at every node of (33) and (34)). It is
--   a THEOREM below — but only in ONE shape of hypothesis, and the
--   difference is worth recording, because it is the same obstacle the
--   row itself will run into:
--
--   the arm lives INSIDE `●-goM-r0`, whose first action is
--   `with (zeroMin-go ks)`. For the `with` in the PROOF to refine the
--   goal, the scrutinee `zeroMin-go ks` must occur in the goal's normal
--   form — and it does, since `●-goM-r0` applied to a record is stuck
--   exactly there. So a hypothesis pinning `is-just (zeroMin-go ks)`
--   DIRECTLY works, while one pinned through `zm?` at the `Maybe` level
--   does NOT (the scrutinee is then hidden inside another definition and
--   no abstraction fires). The helper below is the arm, isolated;
--   `●-goM-0ʳ` mirrors the dispatch down to it.

-- ===== THE RIGHT-FACTOR CLASS: A GAP-ZERO RIGHT MINIMUM DISCHARGES
-- ===== THE BRIDGE, NOT JUST THE DISPATCH — §7 (78) + (79) =====

-- THE CLASS IS A TEST, NOT A HYPOTHESIS. A right RECORD whose minimum
--   sits at LONG-GAP ZERO (`zeroMin-go ks ≡ just _`, `zm?` at the `Maybe`
--   level) is decidable data, in the same style as `rp?`/`uniq?`/
--   `flatVal-go`. (35) proved the class settles the RECORD-LEVEL
--   dispatch (`goM-r0-0ʳ`, `●-goM-0ʳ`: the zero arm of `●-goM-r0` is
--   its first action). What was NOT known is the one rule the open row
--   still asks about — `Row★-core-free`'s hypothesis is a DECLINE OF
--   THE BRIDGE `●-min-★rn-go`, and the bridge's publications were only
--   ever MEASURED (`●-row★-rn` takes one as a hypothesis; §7 (33)/(34)
--   read the bits `r33-rn-is`/`r34-rn-is`). Here that measurement
--   becomes a theorem on the class: AT A GAP-ZERO RIGHT MINIMUM THE
--   BRIDGE NEVER DECLINES, AT ANY LEFT.
--   The proof recurses along the BRIDGE'S OWN clauses and each arm
--   ends where the engine lands: ε and a LETTER go to `●-go`, which
--   publishes at ANY published record (`●-go-≢nothing`/`●-go-publish` —
--   the class is not read there at all); a STAR and a `+` end in
--   `●-goM-r0`, whose first action is the zero test (`goM-r0-0ʳ`); a
--   `+` first descends into its two branches, and the class is
--   INVARIANT under that step — both calls read the same `s`. (78)
--   stopped at the `●` clause, whose second call reads the PRODUCED
--   accumulator `y ● s` as right factor, and named the one property
--   needed (`Closure-0`) after the syntactic route was seen to be
--   stuck: the produced witness is a symbolic padded/relabelled tree
--   (`mgp-●-0ʳ`, `mgp-inv-assoc`, `mgp-ldist`) and `keyN` of it does
--   not reduce — a symbolic `∸` (the obstruction the `stuck ∸` note in
--   `SumDriver` records). (79) PROVES it, and the proof is SEMANTIC,
--   not syntactic: state the class as `ZeroGap r` — the LANGUAGE has an
--   ordered pair at gap zero — then padding carries it across any factor
--   (`ZeroGap-●ʳ`: `nrp-●ʳ-pad` builds the pair, `gap-●-pad` says the
--   padding CANCELS, so no shape computation is asked), and a RECORD of
--   such a language passes the engine's test because the minimality
--   field bounds the record's own minimum by that pair (`zeroMin-go-yes`);
--   an `inj₂` verdict at such a language is absurd on the spot. The two
--   forms agree in both directions (`zeroMin-go-witness`), so the test IS
--   the class — and the left-shape restriction (78) had to state the
--   theorem under (a left with no top-level `●`), its predicate, and
--   the closure-consuming lemma are all discharged and GONE.
--   The payoff is the corollary `●-row★-rn-0`: at a `●` node whose
--   right factor publishes a gap-zero minimum, the ORACLE never
--   declines — with no hypothesis about the left, not even that its
--   record exists, and no `rn` measurement. §7 (78)/(79) instance it at
--   the (34) battery, whose four right factors are all in the class
--   (measured `g78-z1`…`g78-z4`): all twenty nodes, the four
--   `●`-rooted ones included, stop being bits. MEASURED, AND IT LIMITS
--   THE CLASS: a BARE star is NOT in it (`g78-z-bare`: the test reads
--   the minimum PAIR's key, not the shortest word) and a node over such
--   a right publishes all the same by other routes (`g78-other`), so
--   the class is a sufficient condition, never a restriction on the
--   engine. What the row still asks about is now ONE kind: a right
--   whose minimum is POSITIVE — see the block below (the (80) block) for
--   the other kind, a right with NO related pair, and for the
--   classification of every right factor into the three kinds.
-- Used by: SumTests §7 (78)/(79).
-- Cited by: the §6.5 audit (the row's residual, a single kind now).

-- THE CLASS SEMANTICALLY: the LANGUAGE carries an ordered pair at
--   long-gap zero. This is what the test decides — `zeroMin-go-witness`
--   reads the witness out of a POSITIVE answer, `zeroMin-go-yes` turns the
--   class back into the test — and it is the form that COMPOSES.
-- Used by: `ZeroGap-●ʳ`, `ZeroGap-●ˡ`, `ZeroGap-+ˡ`, `ZeroGap-+ʳ`,
--   `ZeroGap-★rel`, `noSide-ZeroGap`, `RelPos-zeroGap`,
--   `●-row★-core-0ˡ-cls` (THIS module); `zeroMin-go-witness`,
--   `zeroMin-go-no*`, `zm?-class`, `zm?-no`, the `ZeroGap-★*` battery
--   lemmas (test.SumBattery); the §7 (79)-(85)/(107)/(110)/(112) probes.
ZeroGap : RE → Set
ZeroGap r = Σ[ q ∈ NRP r ] ( keyN { r } q ≡ zero )

-- THE STEP (78) NEEDED, AND IT IS CHEAP IN THIS FORM: padding by ANY
--   left factor, at ANY location, preserves the class. No computation
--   about the witness's shape: `nrp-●ʳ-pad` builds the pair past any
--   tree of the left and `gap-●-pad` says the padding cancels — which
--   IS key-preservation, since `keyN` and `gapP` are the same number.
ZeroGap-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap s → ZeroGap ( l ● s ` loc )
ZeroGap-●ʳ {l} {s} {loc} ( q , eq )
    = nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
      , trans (gap-●-pad {l} {s} {loc} {anyTree l} q) eq

-- the other direction, at a RECORD: its minimality field (`minp`)
--   bounds its own minimum by the zero pair, so the engine's own `≤?`
--   answers YES. (The `no` arm is that bound refuted, the same shape as
--   `noSide-zeroMin` — and since (166) it is not only a shape: the same
--   discharge is the `no` SIDE of `zeroMin?` (`SumDriver` §4), which
--   decides the test the wrapper `zeroMin-go` only reports.)
-- Used by: `●-row★-core-0ˡ-cls`, `Dich-pf` (THIS module);
--   `●-rn-go-0-closure`, `zm?-class`, `zeroMin-go-no`, `ZeroGap→Dich`,
--   `Dich-β-pf` (test.SumBattery).
zeroMin-go-yes : ∀ { r : RE } ( p : MGP r ) → ZeroGap r
  → is-just (zeroMin-go (inj₁ p)) ≡ true
zeroMin-go-yes {r} ( q₀ , minp ) ( q , eq ) with keyN { r } q₀ ≤? zero
... | yes p₀  = refl
... | no ¬p₀  = ⊥-elim (¬p₀ (subst (keyN { r } q₀ Nat.≤_) eq (minp q)))

-- helper: the derivation-free rule publishes at ANY published record —
--   at ε and at a LETTER `rp?` answers `no`, so the bridge reaches
--   `●-go` and the class is not read at all. (Positive form:
--   `●-go-publish`, further below.)
-- Used by: `●-rn-never-NoRel` (THIS module); `●-rn-go-0`,
--   `●-row★-rn-0`, `●-row★-¬rp` (test.SumBattery).
●-go-≢nothing : ∀ { l s : RE } { loc : ℕ } ( ¬rl : ¬ RP l ) ( ks : KGap s )
  → ( e : ●-go {l} {s} {loc} ¬rl (just ks) ≡ nothing ) → ⊥
●-go-≢nothing ¬rl (inj₁ qs)  e = just≢nothing e
●-go-≢nothing ¬rl (inj₂ ¬ns) e = just≢nothing e

-- ===== THE STAR-FREE CASE OF THE ROW: THE CHAIN FALLS THROUGH =====

-- The chain at a RELATED left ENDS in the exact star-free search:
--   `●-goM` → `●-goM-r` → `●-goM-r0` → `●-goM-d` → `sfM-go
--   ( l ● s ` loc )`, and the five record scans of §6.2 run AFTER
--   that search, never INSTEAD of it. So a `nothing` out of ANY of
--   those four functions is a `nothing` out of `sfM-go`: the chain
--   never SKIPS the exact search. Each proof mirrors its function's
--   with-levels one at a time — the `just` arms are `just≢nothing`
--   against the row hypothesis `e` (whose type the with-abstraction
--   rewrites), and `in eq` names an intermediate result only where a
--   lemma below needs it as a hypothesis.
-- Used by: ●-goM-r0-sf (the next lemma), then ●-goM-sf; KnownM-go-sf.
●-goM-d-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → ( e : ●-goM-d {l} {s} {loc} kl p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-d-sf {l} {s} {loc} kl p e with ●-dist {l} {s} {loc} kl p
... | just m     = ⊥-elim (just≢nothing e)
... | nothing with ●-goM-★ {s} {loc} l
...   | just m   = ⊥-elim (just≢nothing e)
...   | nothing with sfM-go ( l ● s ` loc )
...     | just k = ⊥-elim (just≢nothing e)
...     | nothing = refl

●-goM-r0-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-r0-sf {l} {s} {loc} kl ks p e with ks
... | nothing = ●-goM-d-sf {l} {s} {loc} kl p e
... | just k₁ with zeroMin-go k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing with ●-goM-d {l} {s} {loc} kl p in d
...     | just k = ⊥-elim (just≢nothing e)
...     | nothing = ●-goM-d-sf {l} {s} {loc} kl p d

●-goM-r-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM-r {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-r-sf {l} {s} {loc} nothing ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv ) = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | yes rp | _               = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | no ¬rs | nothing         = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₁ q)) ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv )
    = ⊥-elim (just≢nothing e)
...   | yes rp | _
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
...   | no ¬rs | nothing
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv )
    = ⊥-elim (just≢nothing e)
...   | yes rp | _
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e
...   | no ¬rs | nothing
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e

●-goM-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-sf {l} {s} {loc} kl ks p e with kl
... | nothing   = ●-goM-r-sf {l} {s} {loc} nothing ks p e
... | just k₁ with zeroMin-go k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing = ●-goM-r-sf {l} {s} {loc} (just k₁) ks p e

-- THE STAR-FREE TOTALITY: `KnownM-go` publishes at EVERY star-free
--   regex. This promotes the docstring claim "a star-free regex
--   ALWAYS gets a verdict" to a theorem, and it is the STAR-FREE HALF
--   OF THE `●` ROW: at a node whose two factors are star-free the row
--   hypothesis is never needed — the chain's own fallback settles it.
--   The induction is on the regex. `ε` and `$` are the fallback's own
--   clauses (`e` absurd). At a `+`: the dispatch answers, or the node
--   is handed to `sfM-go ( l + s ` loc )` and its `nothing`
--   contradicts `sf-+`. At a `●` with a DERIVATION-FREE left the same
--   argument runs through `●-go`. At a RELATED left the oracle runs the
--   §6.2 chain FIRST, so a `just` out of it decides the node; when the
--   chain declines, the four lemmas above give a `nothing` out of
--   `sfM-go ( l ● s ` loc )`, contradicting `sf-●`. NOTE the shape of
--   the argument: the re-association dispatcher of §6.2-quinquies,
--   which the oracle consults only AFTER that chain, needs no argument
--   here — the chain's fall-through already rules the don't-know out.
--   (The dispatcher's own behaviour is not trivial to reason about from
--   outside: at a `+` left its value depends on `+-goM` of the two
--   RECURSIVE results, so any statement about it has to carry those
--   results as patterns. Dropped as unnecessary, not as false.) The
--   star constructor carries no star-free proof.
-- Used by: `KnownM-go-sf` (THIS module).

-- the same reading of the derivation-FREE-left clause of `●`: the
--   exact search is its last arm, so a don't-know there is exactly a
--   star-containing node. (Stated as a `⊥`, not as an equation: the
--   exact search's own verdict is a with-abstraction on `sf?`, and at
--   a VARIABLE node that is stuck — the equation cannot be produced.)
●-go-known : ∀ { l s : RE } { loc : ℕ } → ( ¬rl : ¬ ( RP l ) )
  → ( ks : Maybe ( KGap s ) )
  → ( e : ●-go {l} {s} {loc} ¬rl ks ≡ nothing )
  → ( sf : StarFree ( l ● s ` loc ) ) → ⊥
●-go-known {l} {s} {loc} ¬rl ks e sf with ks
... | just (inj₁ _) = ⊥-elim (just≢nothing e)
... | just (inj₂ _) = ⊥-elim (just≢nothing e)
... | nothing       = sfM-go-nothing ( l ● s ` loc ) e sf

KnownM-go-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-go-sf ε sf ()
KnownM-go-sf ( $ c ` loc ) sf ()
KnownM-go-sf ( l + s ` loc ) (sf-+ sf-l sf-s) e
    with +-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s)
...   | just k  = ⊥-elim (just≢nothing e)
...   | nothing = sfM-go-nothing ( l + s ` loc ) e (sf-+ sf-l sf-s)
KnownM-go-sf ( l ● s ` loc ) (sf-● sf-l sf-s) e
    with rp? l | KnownM-go l | KnownM-go s
...   | no ¬rl | _ | ks = ●-go-known ¬rl ks e (sf-● sf-l sf-s)
...   | yes rp | kl | ks with ●-goM {l} {s} {loc} kl ks rp in goM
...     | just k  = ⊥-elim (just≢nothing e)
...     | nothing = sfM-go-nothing ( l ● s ` loc )
                      (●-goM-sf {l} {s} {loc} kl ks rp goM) (sf-● sf-l sf-s)
KnownM-go-sf ( m * nε ` loc ) ()

-- ===== THE OTHER RIGHT-FACTOR CLASS: A PAIR-FREE, SINGLE-VALUED =====
-- ===== RIGHT, AND ITS RECORD HYPOTHESIS DISCHARGED — §7 (80) ========

-- (79) settled the row at a right whose record carries a gap-ZERO
--   minimum — a TEST on the record, so it says NOTHING about a right
--   whose verdict is the OTHER one, `inj₂ ¬ NRP s`: no related pair at
--   all. `●-row★-flat` already reaches such rights (SINGLE-VALUED:
--   `flatVal-go s ≡ just n`, and PAIR-FREE: `rp? s ≡ no`), but it asks
--   for that right's record as a hypothesis (`hs`). Here the hypothesis
--   is DISCHARGED: the class test itself builds a `StarFree` witness —
--   `flatVal-go` answers `just` only at `ε`, a letter, a `+` of two flat
--   parts or a `●` of two flat parts, and its star clause is a plain
--   `nothing`, i.e. exactly the star-free shapes (`flat?-sf`) — and the
--   star-free totality (`KnownM-go-sf`) then publishes the record
--   (`flat?-known`). So at this class the right-side content of the row
--   IS the test and nothing else.
--   WHAT REMAINS, AND WHY IT IS STRUCTURAL: the left's record (`hl`),
--   the row's standing hypothesis, which (79) does not need. The
--   asymmetry is not a gap in the proof: at a pair-free right the
--   record is an `inj₂`, the zero test cannot answer there
--   (`flat?-¬zm`), and the bridge (79) runs on exactly that test — so
--   the class that has no pairs cannot use it.
--   THE THREE KINDS a right factor can be, and what covers each:
--   (i) NO related pair — `flat?-known`, `●-row★-flat-0`, no right-side
--   hypothesis at all; (ii) `inj₁` with a gap-ZERO minimum — (79),
--   `●-rn-go-0`/`●-row★-rn-0`; (iii) `inj₁` with a POSITIVE minimum —
--   the row's residual, and now the ONLY kind left (the block BELOW,
--   (81), reaches into it from the node side: a PERIODIC right under a
--   star over a pair-free body gives the NODE a gap-zero pair, which
--   is (79)'s class (`Periodic`, `ZeroGap-★per`) — but a positive
--   minimum under a non-star left stays open. §7 (80) classifies
--   the battery's right factors with the computable `g80-kind`: a letter
--   and a letter concatenation are (i), a star over a `+` body is (ii),
--   a bare star is (iii); and it derives, instead of measuring, that
--   the (34) family's own right factors publish (`g80-S1`, `g80-S3`).
-- Used by: §7 (80) of `SumTests`.
-- Cited by: the §6.5 audit (the residual, ONE kind and no more).

-- ===== THE THIRD RIGHT-FACTOR CLASS: A RIGHT WITH A PERIOD WINDOW ====
-- ===== SIDE, AND THE ZERO PAIR IT GIVES UNDER A STAR — §7 (81) ======

-- (80) ended the case analysis of a right factor's verdict in one open
--   cell: kind (iii), an `inj₁` record at a POSITIVE minimum. That is
--   exactly where the (63) criterion lives — the battery's kind-(iii)
--   rights are all stars (`r32-d2★`, `r34-d2★`, `g64-R3`), and a star
--   is periodic. So the question is not whether the row can read a
--   zero minimum there: the RIGHT has none. It is whether the NODE
--   gets one, and (63) says when: the right's WINDOW LANGUAGE carries
--   a PERIOD with a member — the engine already computes that, as the
--   `inj₁` answer of `side-form?` on its own `Sem-side` verdict — and
--   the left is a star over a PAIR-FREE body. Then the construction
--   (`Semilinear meet-pmp`/`meet-cat-pair`) gives the node a pair at
--   gap ZERO: the node is IN (79)'s class. That is the composable form
--   of the criterion, and it is what a search rule cannot give: the
--   rule `●-min-★meet-go` publishes a record at the node, while this
--   says the node is a gap-zero language, which (79)'s `ZeroGap-●ʳ`
--   then pads through ANY spine above it and `zeroMin-go-yes` turns back
--   into the engine's test (`zm?-class`).
--   THE CLASS IS DECIDABLE AND IT IS THE ENGINE'S OWN: `per-go` packages
--   the two calls the rule reads. Its boundary is measured, and it is
--   DISJOINT from (69)'s class: a bounded right has no period, and a
--   class right is unbounded by meaning — so at a star left the two
--   classes cover the two halves of the right-status question in the
--   batteries, (69) bounded and (81) periodic, and no right is in
--   both. A right whose `Sem-side` produces NO side is in NEITHER test:
--   that is the §9 item the (63) block records. It is not a third class:
--   the block below reaches it, by CONSTRUCTING the period from the
--   right's own body instead of deciding it.
--   WHAT IT DOES NOT DO, and this is the honest limit: the rule needs
--   the LEFT to be ` m ★ ` with `m` pair-free, so it is a rule about a
--   NODE SHAPE plus a right class, not a right-factor class like (79)
--   and (80). It discharges the row at every node OVER such a node
--   (through (79)), and it does not reach a kind-(iii) right under a
--   non-star left. §7 (81) computes the class bit of every right the
--   batteries use: the three kind-(iii) rights are all in it, and the
--   pair-free single-valued rights of (80) are all outside it.
-- Used by: §7 (81) of `SumTests`.
-- Cited by: the §6.5 audit (the residual, and the class that reaches it).

-- ===== THE CLASS IS CLOSED, AND IT IS CREATED AT A STAR — THE ======
-- ===== RIGHTS THAT HAVE NO SIDE (Semilinear §9) — §7 (82) ==========

-- (81) introduced `Periodic` together with the test `per-go`, and every
--   §7 (81) instance went through that test. That emphasis was WRONG,
--   and (82) measures why: `per-go` is PARTIAL. `Sem-side` declines a
--   `mon` whose body's own side was declined (Semilinear §9, recorded
--   by its own `mc2-none`), and such a regex is not bounded either —
--   §7 (82)'s second table computes the pair of engine bits for every
--   right the batteries use and the digit for NO SIDE and NO BOUND is
--   NOT empty (two rights read it). Neither (69) nor (81) applies at
--   such a right, and the row above it is still asked.
--   WHAT REPLACES THE TEST IS A CLASS WITH INTRODUCTION RULES: it is
--   CLOSED under the constructors, and it is CREATED at a star from the
--   engine's positive-value decision `posVal`, without any side. In
--   composed form (`ZeroGap-★★`) this is a rule about NODE SHAPES: for
--   a pair-free body `m` and ANY star right ` s ★ ` whose body has a
--   positive value, the node ` m ★ ● s ★ ` is in (79)'s class — no
--   decision about the right is used anywhere in it.
-- Used by: §7 (82) of `SumTests`.
-- Cited by: the §6.5 audit.

-- ===== THE CLASS REFLECTS THROUGH A PAIR-FREE LEFT: THE LIMIT OF ====
-- ===== (81)/(82) IS A FACT, NOT A MISSING RULE — §7 (83) ===========

-- (81) and (82) both ended at the SAME place: the rule needs the left
--   to be a star over a pair-free body, measured as a decline of the
--   arm (`g81-arm-S3`, `g82-arm-R2`). (83) shows what that boundary
--   IS. (79)'s `ZeroGap-●ʳ` pads a zero pair past ANY left; the other
--   direction holds whenever the left is PAIR-FREE: MinGap's
--   `inv-NRP-●` reads any ordered pair at the node back as a pair of
--   the RIGHT factor with its gap NOT INCREASED — the `seq₁` branch
--   would itself be a related pair of the left, which is what `¬ RP l`
--   excludes. A pair at gap zero therefore reflects to a pair at gap
--   zero. AT A PAIR-FREE LEFT THE CLASS IS THE RIGHT'S, exactly:
--   `ZeroGap-●ʳ` one way with no hypothesis, `ZeroGap-●-inv` the other.
--   CONSEQUENCE, and it is the honest answer about the residual cell:
--   a kind-(iii) right has NO zero pair at all — its test is false, and
--   the test is false exactly when no zero pair exists (`zeroMin-go-no`
--   below, the negative of (79)'s `zeroMin-go-yes`) — so at a pair-free
--   left such a node is NOT in (79)'s class, and its engine test is
--   provably false (`zm?-no`). The arm's decline at those nodes is the
--   truth about the language, not a gap in the criterion: no extension
--   of the zero-pair construction reaches them, and a discharge of
--   `Row★-core-free` there must come from a rule that PUBLISHES a
--   record (the (80) route), not from a zero pair.
-- Used by: §7 (83) of `SumTests`.
-- Cited by: the §6.5 audit.

-- The reduction, SHARPENED: one hypothesis, and it is asked ONLY AT A
--   `●` NODE THAT CONTAINS A STAR. `KnownM-go-sf` closes every
--   star-free regex, `sf?` decides star-freeness, and the `+` row is
--   the theorem `+-row` — so the induction needs the related-left row
--   only where `sf? ( l ● s ` loc ) ≡ no ¬sf`. Read against the
--   star-position analysis of §8: a don't-know is a `●` node with a
--   RELATED left and A STAR SOMEWHERE IN IT, and nothing else.
-- Used by: the INSTANTIATED driver `KnownM-known` in this module,
--   defined after `Row★-core-all`; `IsoCheck` consumes that shared
--   theorem. §8 (the reduced open item); §7 (29) of
--   `SumTests` names the shape its row hypothesis has to cover.
KnownM-known-sf :
    ( ●-row★ : ∀ { l s : RE } { loc : ℕ }
      → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
      → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
      → ( ks : Maybe ( KGap s ) )
      → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
      → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
      → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥ )
  → ( r : RE ) → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-known-sf ●-row★ ε ()
KnownM-known-sf ●-row★ ( $ c ` loc ) ()
KnownM-known-sf ●-row★ ( l + s ` loc ) e
  = +-row (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( l ● s ` loc ) e with sf? ( l ● s ` loc )
... | yes sf = KnownM-go-sf ( l ● s ` loc ) sf e
... | no ¬sf = ●-row★ ¬sf (rp? l) (KnownM-go l) (KnownM-go s)
                 (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( m * nε ` loc ) e = ★-knownM m nε loc e

-- ===== THE BRIDGE: ORACLE TOTALITY ⟶ THE HEADLINE =====

-- The row, NAMED. Until now the hypothesis existed only as the inline
--   binder of `KnownM-known-sf`; writing it as a type makes it an
--   object one can quantify over, and this is verbatim that binder's
--   type. The UN-STAR-RESTRICTED instance of the driver — named
--   `KnownM-known` in the TOTALITY-M note above — IS DEFINED in this
--   module after `Row★-core-all`, as `KnownM-known-sf` applied to
--   `●-row★-reduce Row★-core-all`.
--   FOUR INSTANCES OF THIS TYPE ARE THEOREMS and need no argument:
--   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat` above, one per shape the
--   `●` clause reads off `kl`/`ks` and the tests `flatVal-go`/`rp?`
--   before any scan rule, and `●-row★-rn` for the re-association
--   bridge. What is left is ONE conjunction: `●-goM` IS the whole
--   record-level rule list and `KnownM-go`'s `●` clause runs the bridge
--   exactly when `●-goM` declines, so the row asks only about a node
--   where BOTH decline. §7 (32), (33) and (34) probe fifty-two nodes
--   across three shape families; forty-eight of them are row instances
--   and the counterexample predicate (`r32-row✗?`, `r32-cex`,
--   `r33-cex`, `r34-resid`) is ZERO at all of them.
-- Used by: `●-row★-reduce` and `KnownM-known` (THIS module), and
--   through them `knownM?`/`short?` in `cgp.robust.greedyposix.IsoCheck`.
●-Row★ : Set
●-Row★ = ∀ { l s : RE } { loc : ℕ }
  → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
  → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
  → ( ks : Maybe ( KGap s ) )
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥

-- THE ROW REDUCED TO ONE NAMED RESIDUAL (this increment). Unfolding
--   `KnownM-go`'s `●` clause ONE with-level at a time (the shape of
--   `●-row★-0ˡ`/`-rn`), everything the dispatch does BEFORE any scan
--   rule is a theorem, not a residual: at an UNRELATED left the
--   derivation-free `●-go` clause is TOTAL at a published right
--   record (both polarities, `mgp-●ʳ`/`inv-NRP-●` — the three `no`
--   clauses below), and an unknown child record is refuted by the
--   row's own `hl`/`hs`. What remains is exactly ONE case:
--   a RELATED left carrying a record, a right carrying a record, and
--   BOTH the record-level list `●-goM` and the re-association bridge
--   `●-min-★rn-go` declining. THE RESIDUAL AS A TYPE:
-- Row★-core : Set
Row★-core : Set
Row★-core = ∀ { l s : RE } { loc : ℕ }
  → ( rp : RP l )
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing )
  → ⊥

-- THE REDUCTION: the row follows from the residual. NOTE the residual
--   is NOT vacuous — it is exactly the shape every don't-know the
--   batteries ever measured takes. The (65) node BEFORE its rule was
--   a LIVE instance: both hypotheses true (the engine's `nothing`
--   requires the list AND the bridge to decline together — the (65)
--   disablement probe measured exactly that). And ONE rule closes
--   the residual there on BOTH routes at once: §7 (67) pins `●-goM`
--   ANSWERING now, and the bridge ANSWERING too, because its inner
--   `●-goM-r0` (run at a weaker left status, `kl ≡ nothing`)
--   CONTAINS the same meet arm. The (39) pair was the same shape,
--   closed by the `dist-cat` arm. Proving `Row★-core` — or finding
--   a node where it fails — is now the single remaining question for
--   the headline.
-- Used by: `●-row★-reduce` (THIS module) and its instance
--   `Row★-core-all`, the shape dispatch below the capstone; through
--   that reduce the bridge `dec-Short?-known`/`dec-Iso?-known` and the
--   driver instance `KnownM-known` in this module.
-- Cited by: the §8 audit (this module; the open item, one type —
--   CLOSED (124)).
--   THE SHARPENED FORM of this
--   residual — the same ask with ONE hypothesis, the bridge declining
--   — would be `Row★-core-free` with `●-row★-reduce-free`: the open
--   item's own open strengthening, NOT YET OPENED.
●-row★-reduce : Row★-core → ●-Row★
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    with rp? l | KnownM-go l | KnownM-go s
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | nothing = hs refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | nothing | _ = hl refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | nothing = hs refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS
      with ●-goM {l} {s} {loc} (just kL) (just kS) rp in g
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | just m = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing
      with ●-min-★rn-go {s} {loc} l (just kS) in h
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | just m = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | nothing
      = core rp kL kS g h

-- THE FOLD'S VERDICT, AS THEOREM (§7 (74)): the one hypothesis of
--   the law above stops being a computation exactly when the fold's
--   ZERO ARMS answer - a gap-zero minimum in a leg record. The
--   mechanism, measured (and it corrects the (73) probes): the (69)
--   one-scrutinee form works only when the engine's case tree
--   LEADS with that test — the bridge's chain does (at a bare star
--   the first thing it asks is `zeroMin-go` of the right), the fold
--   does NOT: its zero arms sit BEHIND the `at-dec` pair, and a
--   with-application never unsticks behind a split it did not make.
--   So these laws mirror the fold's LEADING tests; the refutable
--   branches stay wildcards, where an equation hypothesis refined by
--   the split closes them with no reduction at all (the usable half
--   of (72)'s aggregation lesson).

-- THE BOUNDS-SCAN ARM AT A RECORD THAT CARRIES A MINIMUM (§7 (75)).
--   The measurement FIRST: the fold's remaining `nothing` IS reachable
--   at two PRESENT records. `$ a` and `($ c ● $ d)` carry no pair
--   inside either side AND no CROSS pair (`Pair₂` empty: every right
--   tree is longer than the left's maximum), which is exactly the
--   "all three families empty" `nothing` of `+-lb`. So the `hfold`
--   hypothesis of the `+` law is NOT derivable from "both legs known".
--   It is a BOUNDS gap, not an unknown truth: at that shape the
--   node's OWN verdict is the empty one (§7 (75) measures
--   `KnownM-go (a + c●d)` = `just (inj₂ …)`) — the engine answers, only
--   the record composition does not.
--   What DOES publish the scan is a record carrying a minimum: the
--   `+-lb`/`+-rb` scans anchor at `keyN` of that minimum (`+-rbL`,
--   `+-rbR` answer on every window verdict), and `+-ub` needs the
--   ZERO arms to have declined — both `zeroMin-go`s `nothing`, which is
--   exactly what the fold's fourth arm says — after which its no-side
--   leaf contradicts `noSide-zeroMin` and its window leaf
--   `minDiff-ub-go-just` (the `+-row` closures, read back as a theorem).
--   MECHANISM, correcting the (74) note: a with-PATTERN supplies no
--   equation for a term written INSIDE the clause body — only the
--   context hypotheses are refined (the `km refl` idiom works because
--   `km`'s TYPE is context). `with … in e` names the equation, and
--   that is what closes these leaves. Nested levels repeat the parent
--   LHS (the `+-row` style): a `...` clause after a nested `with`
--   belongs to the INNER block, so a level-1 clause written with `...`
--   after a nested block is read as a missing case.
-- Used by: `+-ub-pub` (THIS module).

minDiff-ub-go-⊥ : ∀ { l s : RE } → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( sl : Side ( lenSL l ) ) → ( ss : Side ( lenSL s ) )
  → ( minDiff-ub-go { r₁ = l } { r₂ = s } hl hs (WindowSide-go l s sl ss)
        ≡ nothing )
  → ⊥
minDiff-ub-go-⊥ {l} {s} hl hs sl ss e
  = ¬f≡t (trans (sym (cong is-just e)) (minDiff-ub-go-just hl hs sl ss))

noSide-⊥ : ∀ { r : RE } → ( kr : KGap r )
  → ( zeroMin-go { r } kr ≡ nothing ) → ( Sem-side ( lenSL r ) ≡ nothing )
  → ⊥
noSide-⊥ {r} kr hn ns
  = ¬f≡t (trans (sym (cong is-just hn)) (noSide-zeroMin kr ns))

+-ub-pub : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( hn : zeroMin-go { l } kl ≡ nothing )
  → ( hz : zeroMin-go { s } ks ≡ nothing )
  → is-just (+-ub { l } { s } { loc } kl ks hl hs) ≡ true
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | nothing | _ = ⊥-elim (noSide-⊥ kl hn e₁)
... | just sl | nothing = ⊥-elim (noSide-⊥ ks hz e₂)
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hl hs (WindowSide-go l s sl ss) in em
... | nothing = ⊥-elim (minDiff-ub-go-⊥ hl hs sl ss em)
... | just (inj₁ md) = refl
... | just (inj₂ P) = ⊥-elim (P (pair₂-ub l s hl hs) ≤-refl)

+-lb-pubˡ : ∀ { l s : RE } { loc : ℕ } { jl : ℕ } { pL : MGP l }
  → ( ks : KGap s ) → ( m₁ : MaxLen l jl )
  → is-just (+-lb {l} {s} {loc} {jl} (inj₁ pL) ks m₁) ≡ true
+-lb-pubˡ {l} {s} {loc} {jl} {pL} ks m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = refl
... | inj₂ P = refl

+-rb-pubˡ : ∀ { l s : RE } { loc : ℕ } { js : ℕ } { pL : MGP l }
  → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → is-just (+-rb {l} {s} {loc} {js} (inj₁ pL) ks m₂) ≡ true
+-rb-pubˡ {l} {s} {loc} {js} {pL} ks m₂ with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
... | inj₁ md = refl
... | inj₂ P = refl

+-lb-pubʳ : ∀ { l s : RE } { loc : ℕ } { jl : ℕ } { pS : MGP s }
  → ( kl : KGap l ) → ( m₁ : MaxLen l jl )
  → is-just (+-lb {l} {s} {loc} {jl} kl (inj₁ pS) m₁) ≡ true
+-lb-pubʳ {l} {s} {loc} {jl} {pS} kl m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = refl
+-lb-pubʳ {l} {s} {loc} {jl} {pS} kl m₁ | inj₂ P with kl
... | inj₁ pL = refl
... | inj₂ ¬nl = refl

+-rb-pubʳ : ∀ { l s : RE } { loc : ℕ } { js : ℕ } { pS : MGP s }
  → ( kl : KGap l ) → ( m₂ : MaxLen s js )
  → is-just (+-rb {l} {s} {loc} {js} kl (inj₁ pS) m₂) ≡ true
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ with kl
... | inj₁ pL with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₁ pL | inj₁ md = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₁ pL | inj₂ P = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl | inj₁ md = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl | inj₂ P = refl

+-go-pubˡ : ∀ { l s : RE } { loc : ℕ } { pL : MGP l } ( ks : KGap s )
  → ( hn : zeroMin-go { l } (inj₁ pL) ≡ nothing )
  → ( hz : zeroMin-go { s } ks ≡ nothing )
  → is-just (+-go { l } { s } { loc } (inj₁ pL) ks) ≡ true
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubˡ {jl = jl} ks m₁
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubˡ {js = js} ks m₂
... | inj₁ hs = +-ub-pub (inj₁ pL) ks hl hs hn hz

+-go-pubʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) { pS : MGP s }
  → ( hn : zeroMin-go { l } kl ≡ nothing )
  → ( hz : zeroMin-go { s } (inj₁ pS) ≡ nothing )
  → is-just (+-go { l } { s } { loc } kl (inj₁ pS)) ≡ true
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubʳ {jl = jl} kl m₁
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubʳ {js = js} kl m₂
... | inj₁ hs = +-ub-pub kl (inj₁ pS) hl hs hn hz

-- THE FOLD'S `+` SCAN, AS A THEOREM: one leg record that carries a
--   minimum publishes the fold. The zero arms are the fold's own
--   first three clauses (`refl`), and the fourth arm hands the two
--   `zeroMin-go ≡ nothing` equations to the scan (`with … in hn/hz`).
+-goM-pubˡ : ∀ { l s : RE } { loc : ℕ } { pL : MGP l } ( ks : KGap s )
  → is-just (+-goM { l } { s } { loc } (just (inj₁ pL)) (just ks)) ≡ true
+-goM-pubˡ {l} {s} {loc} {pL} ks with at-dec l zero | at-dec s zero | zeroMin-go { l } (inj₁ pL) in hn | zeroMin-go { s } ks in hz
... | yes u₀ | yes v₀ | _ | _ = refl
... | yes u₀ | no ¬v | just ( q , eq ) | _ = refl
... | no ¬u | yes v₀ | just ( q , eq ) | _ = refl
... | no ¬u | no ¬v | just ( q , eq ) | _ = refl
... | yes u₀ | no ¬v | nothing | just ( q , eq ) = refl
... | no ¬u | yes v₀ | nothing | just ( q , eq ) = refl
... | no ¬u | no ¬v | nothing | just ( q , eq ) = refl
... | yes u₀ | no ¬v | nothing | nothing = +-go-pubˡ ks hn hz
... | no ¬u | yes v₀ | nothing | nothing = +-go-pubˡ ks hn hz
... | no ¬u | no ¬v | nothing | nothing = +-go-pubˡ ks hn hz

+-goM-pubʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) { pS : MGP s }
  → is-just (+-goM { l } { s } { loc } (just kl) (just (inj₁ pS))) ≡ true
+-goM-pubʳ {l} {s} {loc} kl {pS} with at-dec l zero | at-dec s zero | zeroMin-go { l } kl in hn | zeroMin-go { s } (inj₁ pS) in hz
... | yes u₀ | yes v₀ | _ | _ = refl
... | yes u₀ | no ¬v | just ( q , eq ) | _ = refl
... | no ¬u | yes v₀ | just ( q , eq ) | _ = refl
... | no ¬u | no ¬v | just ( q , eq ) | _ = refl
... | yes u₀ | no ¬v | nothing | just ( q , eq ) = refl
... | no ¬u | yes v₀ | nothing | just ( q , eq ) = refl
... | no ¬u | no ¬v | nothing | just ( q , eq ) = refl
... | yes u₀ | no ¬v | nothing | nothing = +-go-pubʳ kl hn hz
... | no ¬u | yes v₀ | nothing | nothing = +-go-pubʳ kl hn hz
... | no ¬u | no ¬v | nothing | nothing = +-go-pubʳ kl hn hz

+-goM-pub⊎ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  → ( MGP l ⊎ MGP s )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-pub⊎ {l} {s} {loc} kl ks (inj₁ pL) with kl
... | inj₁ pL₁ = +-goM-pubˡ {pL = pL₁} ks
... | inj₂ ¬nl = ⊥-elim (¬nl (proj₁ pL))
+-goM-pub⊎ {l} {s} {loc} kl ks (inj₂ pS) with kl
... | inj₁ pL = +-goM-pubˡ {pL = pL} ks
... | inj₂ ¬nl with ks
...   | inj₁ pS₁ = +-goM-pubʳ (inj₂ ¬nl) {pS = pS₁}
...   | inj₂ ¬ns = ⊥-elim (¬ns (proj₁ pS))

-- helper (§7 (90)): star body ORDER data swapped to a star pair of
--   key ZERO — `star-zeroPair` at an `RP` argument: the swap needs NO
--   length slack (its two sides have EQUAL lengths by construction),
--   exactly the data the `mgpZ-go` `lift-swap` arm consumes.
-- Used by: `●-goM-pub★`, `ZeroGap-★rel` (THIS module);
--   `zeroMin-go≢no-★rel` (test.SumBattery).
star-zeroPair-RP : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : RP m ) → Σ[ q ∈ NRP ( m * nε ` loc ) ]
      ( keyN {m * nε ` loc} q ≡ zero )
star-zeroPair-RP {m} {nε} {loc} ( u , ( v , d ) )
    = ( xs , ( ys , ( GreedyOrder.sub (GreedyOrder.star-head d)
                    , subst (λ z → length (proj₁ (flat {m * nε ` loc} ys)) Nat.≤ z)
                        (sym eq2) ≤-refl ) ) )
      , trans (cong₂ _∸_ eq2 (refl {x = length (proj₁ (flat {m * nε ` loc} ys))}))
              (n∸n≡0 (length (proj₁ (flat {m * nε ` loc} ys))))
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} ( u ∷ v ∷ [] )
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( v ∷ u ∷ [] )
  wl2 : ( t s : U m )
    → wlen {m} (t ∷ s ∷ [])
      ≡ length (proj₁ (flat {m} t)) + length (proj₁ (flat {m} s))
  wl2 t s = cong (length (proj₁ (flat {m} t)) +_)
             (+-identityʳ (length (proj₁ (flat {m} s))))
  eq-wl : wlen {m} (u ∷ v ∷ []) ≡ wlen {m} (v ∷ u ∷ [])
  eq-wl = trans (wl2 u v) (trans (sym (+-comm (length (proj₁ (flat {m} v)))
                                              (length (proj₁ (flat {m} u)))))
                                  (sym (wl2 v u)))
  eq2 : length (proj₁ (flat {m * nε ` loc} xs))
      ≡ length (proj₁ (flat {m * nε ` loc} ys))
  eq2 = trans (len-ListU {m} {nε} {loc} (u ∷ v ∷ []))
          (trans eq-wl (sym (len-ListU {m} {nε} {loc} (v ∷ u ∷ []))))

-- helper (§7 (90)): a record that bounds a ZERO pair PASSES its own
--   zero test: the minimality field transports the pair's equation to
--   `keyN ≤ zero`, and a YES test is a publication.
-- Used by: `●-goM-pub★` (THIS module); `zeroMin-go≢no-★rel`
--   (test.SumBattery).
zeroMin-go-min : ∀ { r : RE } ( p : MGP r ) → ( q : NRP r )
  → ( keyN {r} q ≡ zero )
  → is-just (zeroMin-go { r } (inj₁ p)) ≡ true
zeroMin-go-min {r} ( p , minp ) q q0 with keyN { r } p ≤? zero
... | yes p0 = refl
... | no ¬p0
    = ⊥-elim (¬p0 (subst (λ w → keyN { r } p Nat.≤ w) q0 (minp q)))

-- THE STAR LEFT WITH A RELATED BODY (§7 (90)): the record list
--   `●-goM` NEVER declines — over ANY right status, and whatever
--   record the left itself carries. The minimality field of ANY `kl`
--   bounds it by the swapped zero pair, so its zero test is YES, and
--   `●-goM`'s first arm publishes through `mgp-●-0`. The `inj₂` arm
--   is absurd: every star carries the structural pair (`star-cons-nil`).
-- Used by: ●-row★-core-★, SumTests §7 (90).
●-goM-pub★ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( kl : KGap ( m * nε ` loc₂ ) )
  → ( ks : Maybe ( KGap s ) )
  → ( p : RP ( m * nε ` loc₂ ) )
  → is-just (●-goM { l = ( m * nε ` loc₂ ) } {s} {loc} (just kl) ks p) ≡ true
●-goM-pub★ {s} {loc} m nε loc₂ rp kl ks p with kl
... | inj₂ ¬nl
    = ⊥-elim (¬nl ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , ( GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]})
                , z≤n ) ) ))
... | inj₁ q with zeroMin-go (inj₁ q) in z
...   | just ( q₀ , eq ) = refl
...   | nothing with star-zeroPair-RP {m} {nε} {loc₂} rp
...     | ( qz , z0 )
          = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) z
                     (zeroMin-go-min q qz z0)))

-- THE COROLLARY: the STAR case of `Row★-core` CLOSES — at such a
--   left the two hypotheses cannot both hold, whatever the bridge
--   does. This is exactly the (89) node, where the bridge DECLINED
--   and the list answered; the general form says the list ALWAYS does
--   (§7 (90)).
●-row★-core-★ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks) ≡ nothing )
  → ⊥
●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
    = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) g
              (●-goM-pub★ {s} {loc} m nε loc₂ rp kl (just ks) rp★)))

-- DESCENT PINNING at a `●` root (§7 (92)): the BRIDGE declining at
--   ` ( x ● y ) ● s ` is EXACTLY a leg declining — the second factor
--   at the original right, or the FIRST factor at the ACCUMULATED
--   right ` y ● s ` (the second leg's value pinned along). This is
--   the mirror of the bridge's own `●` clause and it says the row's
--   `h` bit, at a left-nested `●` spine, always SITS AT A LEG: the
--   (89) decline-shape recurring one level down. Mechanism note
--   (measured in the P92 probe): the with-split REFINES the goal's
--   occurrences of the SECOND-leg call (they are independent of the
--   Σ-binder), but it CANNOT generalise the FIRST-leg call — it
--   mentions the outer pattern variable under a Σ-binder — so that
--   equation comes from the `in q₂` binding instead of `refl`.
●-rn-●-desc : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( ks : Maybe ( KGap s ) )
  → ( e : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) ks ≡ nothing )
  → ( ●-min-★rn-go {s} {loc} y ks ≡ nothing )
    ⊎ ( Σ[ ksr ∈ KGap ( y ● s ` loc ) ]
        ( ( ●-min-★rn-go {s} {loc} y ks ≡ just ksr )
        × ( ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just ksr)
            ≡ nothing ) ) )
●-rn-●-desc {s} {loc} x y loc₂ ks e with (●-min-★rn-go {s} {loc} y ks)
... | nothing = inj₁ refl
... | just ksr with (●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just ksr)) in q₂
...   | nothing = inj₂ ( ksr , ( refl , q₂ ) )
...   | just (inj₁ m) = ⊥-elim (just≢nothing e)
...   | just (inj₂ ¬nrp) = ⊥-elim (just≢nothing e)

-- THE STAR OVER A PAIR-FREE BODY NEVER DECLINES AT THE BRIDGE
--   (§7 (96)). (95) MEASURED ` ( m★ ) ● s ` publishing at every
--   right kind; this is the PROOF. The chain `●-goM-r0` is mirrored
--   at the goal position, in evaluation order, one arm per split.
--   Mechanism (measured): case-tree refinement runs freely through
--   the ORDINARY definitions of the whole arm chain, but is INERT
--   at a clause's own WITH-application — so the BRIDGE clause is
--   not entered by case split: at a star the bridge step is pure
--   CONVERSION (`rp?` of a star IS the explicit pair `W`), and the
--   core runs at the plain `●-goM-r0` call. The star arm is decided
--   by splitting ITS internal scrutinees (`rp? m`, `bounds s`)
--   BEFORE the arm's result: under those the arm evaluates to a
--   CONSTRUCTOR (`●-min-★` builds the record for EVERY bounded
--   right — `inj₁ u¬` is its only fall-through, refuted by the
--   right's UNBOUNDED refutation), which closes the branch. No
--   hypothesis asks the right for a minimum: the (95) battery
--   included `inj₂` (no-minimum) rights.
-- Used by: `●-rn-★¬rp` (THIS module); SumTests §7 (96) (restating the
--   whole (95) battery as corollaries).

●-rn-★¬rp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★¬rp-core {s} {loc} m nε loc₂ r★ ¬rm ks ¬Us e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ ) in qd
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl = ⊥-elim (¬Us hl)
...         | inj₂ bb with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...           | just m′ = just≢nothing e

-- THE LAW at a BOUNDED right: the bridge at a star IS the chain
--   (the conversion step above), then the core.
●-rn-★¬rp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★¬rp {s} {loc} m nε loc₂ ¬rm ks ¬Us e
    = ●-rn-★¬rp-core m nε loc₂ W ¬rm ks ¬Us (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- The SECOND law of the family: at a ZERO-MIN right the chain's
--   FIRST arm answers — any left shape, any right shape, no
--   boundedness asked (contrast `●-rn-★¬rp`: disjoint hypotheses,
--   disjoint content; (95) covered both kinds of right).
●-rn-★0ʳ-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ks : KGap s )
  → ( zb : is-just (zeroMin-go ks) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★0ʳ-core {s} {loc} m nε loc₂ r★ ks zb e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing = ⊥-elim (¬f≡t zb)

●-rn-★0ʳ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ks : KGap s )
  → ( zb : is-just (zeroMin-go ks) ≡ true )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★0ʳ {s} {loc} m nε loc₂ ks zb e
    = ●-rn-★0ʳ-core m nε loc₂ W ks zb (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- THE THIRD LAW OF THE FAMILY (§7 (97)): the MEET ARM. (96) asked
--   the right BOUNDED; its gap was the UNBOUNDED right whose
--   record is POSITIVE — ` d2★ ● d2★ `, answered only by the
--   meet arm `●-min-★meet-go`, whose single decision
--   `cat-zero-pmp-go` (Semilinear: PUMP DESCRIPTOR of the right +
--   PAIR-FREE body of the left ⟹ the cat's zero pair, built).
--   The law takes that decision as the hypothesis; the right's
--   boundedness, its body, even its OWN zero status are NOT
--   asked. Proof mechanism adds one measured fact to (96): at the
--   UNBOUNDED branch the chain AUTO-REDUCES through the star arm
--   (engine declines under `inj₁`) and the three shape-failing
--   padding arms — no splits for them; only the neutral
--   `cat-zero-pmp-go` needs splitting (bit refutes its `nothing`;
--   its `just` makes the meet arm a CONSTRUCTOR). The bounded
--   branch keeps (96)'s forced star arm — and returning to it
--   after the nested chain needs (91)'s EXPLICIT full-LHS clause
--   style: the dot syntax mis-attaches a sibling branch to the
--   nearest with-group (measured twice).
-- Used by: `●-rn-★pmp` (THIS module); SumTests §7 (97) (node (iii) of
--   the (95) battery restated as a corollary; a never-measured
--   ★-over-★-related-body node).

●-rn-★pmp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( p0 : is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★pmp-core {s} {loc} m nε loc₂ r★ ¬rm ks p0 e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...           | nothing = ⊥-elim (¬f≡t p0)
...           | just ( p , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks )
...             | just m″ = just≢nothing e

●-rn-★pmp-core {s} {loc} m nε loc₂ r★ ¬rm ks p0 e
    | nothing | nothing | no ¬rp | inj₂ bb
    with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...   | just m′ = just≢nothing e

-- THE LAW: bridge = chain (the (96) conversion step), then core.
●-rn-★pmp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( p0 : is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★pmp {s} {loc} m nε loc₂ ¬rm ks p0 e
    = ●-rn-★pmp-core m nε loc₂ W ¬rm ks p0 (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- THE STAR-LEFT RESIDUAL CLOSED BY ONE CLASS ROUTER (this
--   increment). `Row★-core`'s hypothesis pair, AT A BARE-STAR LEFT,
--   is refuted WITHOUT knowing which family the node is in: the
--   split on `rp? m` chooses between the (90) related-body law
--   (`●-row★-core-★`, no right hypothesis at all) and the (96)/
--   (97) pair-free trichotomy — the right's own zero bit, the
--   boundedness refutation, or the (64) meet decision. The class
--   argument is the TRICHOTOMY ITSELF (a bit or a refutation, by
--   pattern — no with-split: at a goal of `⊥` no occurrence gets
--   abstracted, so pattern equations could not bridge the engine's
--   with-applications — measured, and unlike (102), where the
--   hypothesis being refined did the bridging). The remaining
--   cell — UNBOUNDED right, meet decision declining, zero-test
--   declining — is the (80) "rights the descriptor cannot describe"
--   terrain: no law reaches it, and no measured node is a don't-know
--   there (the (95) battery's rights all satisfy one class:
--   §7 (105) instantiates the router on branches 1-3).
●-row★-core-★-cls : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ( cls : ( is-just ( zeroMin-go {r = s} ks ) ≡ true )
          Sum.⊎ ( ( Unbounded s → ⊥ )
                  Sum.⊎ ( is-just ( cat-zero-pmp-go m nε loc₂ loc s )
                          ≡ true ) ) )
  → ⊥
●-row★-core-★-cls {s} {loc} m nε loc₂ rp★ kl ks g h cls with rp? m
... | yes rp = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
... | no ¬rm with cls
...   | inj₁ zb        = ●-rn-★0ʳ {s} {loc} m nε loc₂ ks zb h
...   | inj₂ (inj₁ ¬Us) = ●-rn-★¬rp {s} {loc} m nε loc₂ ¬rm ks ¬Us h
...   | inj₂ (inj₂ p0)  = ●-rn-★pmp {s} {loc} m nε loc₂ ¬rm ks p0 h

-- THE LEFT-CLASS RULES (this increment, §7 (107)). (79) built the
--   class `ZeroGap` and ran it through a RIGHT factor
--   (`ZeroGap-●ʳ`); the mirror rules for the LEFT side were used
--   only in batteries, one node at a time. They are three lines
--   each on machinery that already exists: a star with an ORDERED
--   pair body is a gap-zero language (`star-zeroPair-RP`, (90), as
--   a class rule); a zero pair pads PAST A NEAR factor as exactly
--   as it pads past a far one (MinGap `nrp-●ˡ-pad` +
--   `gap-●-padˡ`); a sum INHERITS the class of either leg
--   (Descend `nrp-+ˡ`/`nrp-+ʳ`, and `keyN` of an injected pair IS
--   the leg's key, `flat-LeftU-len`/`flat-RightU-len` cancelling).
-- With them the class calculus reaches every COMPOSITE left that
-- contains one gap-zero factor — the (92)/(93) family — upward
-- through `●` and `+` in any order.
ZeroGap-★rel : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : RP m ) → ZeroGap ( m * nε ` loc )
ZeroGap-★rel q = star-zeroPair-RP q

ZeroGap-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap l → ZeroGap ( l ● s ` loc )
ZeroGap-●ˡ {l} {s} {loc} ( q , eq )
    = nrp-●ˡ-pad {l} {s} {loc} {anyTree s} q
      , trans (MinGap.gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq

ZeroGap-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap l → ZeroGap ( l + s ` loc )
ZeroGap-+ˡ {l} {s} {loc} ( q , eq )
    = nrp-+ˡ {l} {s} {loc} q
      , trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {proj₁ q})
                          (flat-LeftU-len {l} {s} {loc} {proj₁ (proj₂ q)}))
              eq

ZeroGap-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap s → ZeroGap ( l + s ` loc )
ZeroGap-+ʳ {l} {s} {loc} ( q , eq )
    = nrp-+ʳ {l} {s} {loc} q
      , trans (cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {proj₁ q})
                          (flat-RightU-len {l} {s} {loc} {proj₁ (proj₂ q)}))
              eq

-- THE ROW'S RESIDUAL PAIR, REFUTED BY THE LEFT'S CLASS — the left-
--   side twin of the (105) router, and it needs NO case map on the
--   right: at a left in (79)'s class that OWNS a published record,
--   the record's zero test cannot decline — the argument is (79)'s
--   `zeroMin-go-yes` at the `inj₁` verdict and the class's pair
--   refuting the `inj₂` verdict on the spot — and a PASSED left
--   zero test fires the list's FIRST arm, mirroring the (104)
--   case walk. ORDER MATTERS, measured: match `kl` by CONSTRUCTOR
--   pattern in the clause left-hand side (its occurrences in `g`
--   refine), THEN split the engine's own scrutinee `zeroMin-go
--   (inj₁ p)` at the refined argument, so the `●-goM` clause
--   under `g` fires; the combined-group form `with zeroMin-go kl
--   in z₀ | kl` left that clause FROZEN as a with-application
--   (`UnequalTerms`). The class is passed AS DATA (a Σ) and
--   consumed at the two refutation branches; `h` is never read.
-- Used by: `●-row★-core-RowCover` (THIS module); §7 (107) of
--   `SumTests` (the (89) node through a SECOND
--   route, the (92)-(A) padded node — its bridge decline is LIVE,
--   `g92-n5✗` — so this is the first law at that node — and two
--   kind-(iii) nodes of the (92)-(B) family through `ZeroGap-●ˡ`
--   and `ZeroGap-+ʳ`).
●-row★-core-0ˡ-cls : ∀ { s : RE } { loc : ℕ } ( l : RE )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing )
  → ( zc : ZeroGap l )
  → ⊥
●-row★-core-0ˡ-cls {s} {loc} l rp (inj₁ p) ks g h zc
    with zeroMin-go {r = l} (inj₁ p) in z₀
... | just w  = just≢nothing g
... | nothing = ⊥-elim
                  (¬f≡t (subst (λ x → is-just x ≡ true) z₀
                               (zeroMin-go-yes p zc)))
●-row★-core-0ˡ-cls {s} {loc} l rp (inj₂ ¬nrp) ks g h zc
    = ⊥-elim (¬nrp (proj₁ zc))

-- THE BRIDGE-SIDE DESCENT ROUTER AT A `●` SPINE (this increment).
--   The (92) note said the row's induction is blocked because the
--   PAIR claim does not decompose at a spine. TRUE — but the
--   BRIDGE claim does: `●-rn-●-desc` (92) pins every spine decline
--   at a LEG decline, and the leg refuters that exist — (86) at a
--   pair-free leg (the right's MINIMUM is its only hypothesis),
--   the (96)/(97) trichotomy at a classed star leg — ask ONLY
--   data present at the leg: the right's record `ks` (the original
--   one at the far factor, the PRODUCED one `kr` at the near
--   factor) and a computed class bit. So a HIGHER-ORDER claim —
--   a pair of refuter FUNCTIONS, far and near, the near one a
--   family over the produced record — closes the spine, and it
--   composes: at a nested spine the leg refuters are the same
--   construction one level down. No new engine facts; the whole
--   content is the right INDUCTIVE FORM of a claim the (92) note
--   said had none. The `+` root needs no descent law: its clause
--   falls through to the plain chain, and (75)'s `●-min-★rn-sum-
--   pub` already refutes the fall-through risk from leg DATA
--   (a leg record carrying a minimum) — §7 (108) runs it there.
-- Used by: `●-row★-core-●-never`, `●-rn-never-NoRel` (THIS module);
--   §7 (108) of `SumTests`.
●-rn-go-never-● : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( ks : KGap s )
  → ( hy : ●-min-★rn-go {s} {loc} y (just ks) ≡ nothing → ⊥ )
  → ( hx : ( kr : KGap ( y ● s ` loc ) )
         → ( e : ●-min-★rn-go {s} {loc} y (just ks) ≡ just kr )
         → ( h : ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just kr)
                 ≡ nothing )
         → ⊥ )
  → ( h : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-go-never-● {s} {loc} x y loc₂ ks hy hx h
    with ●-rn-●-desc {s} {loc} x y loc₂ (just ks) h
... | inj₁ e₁              = hy e₁
... | inj₂ (kr , (e₁ , e₂)) = hx kr e₁ e₂

-- the pair form: the residual at a spine left is refuted given
--   the two leg refuters (the chain hypothesis `g` never read).
●-row★-core-●-never : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( rp : RP ( x ● y ` loc₂ ) )
  → ( kl : KGap ( x ● y ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( x ● y ` loc₂ )} {s} {loc} (just kl) (just ks) rp
          ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)
          ≡ nothing )
  → ( hy : ●-min-★rn-go {s} {loc} y (just ks) ≡ nothing → ⊥ )
  → ( hx : ( kr : KGap ( y ● s ` loc ) )
         → ( e : ●-min-★rn-go {s} {loc} y (just ks) ≡ just kr )
         → ( h : ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just kr)
                 ≡ nothing )
         → ⊥ )
  → ⊥
●-row★-core-●-never x y loc₂ rp kl ks g h hy hx
    = ●-rn-go-never-● x y loc₂ ks hy hx h

-- THE BOUNDS SCAN AT A CROSS PAIR (§7 (76)). (75) left one shape
--   uncovered: TWO EMPTY VERDICTS, no minimum anywhere, and there the
--   scan declined because NOTHING ANCHORED IT - no pair in either side
--   and no cross pair. So the third form of data is the pair itself:
--   weaker than a record (it asks no verdict at all) and it is exactly
--   what the scan searches for. At a bounded LEFT the window is closed
--   by the bound `jl` of `l`, so `minDiff⊎-lb?` cannot answer its
--   no-pair side (`gapped≤MaxLen`: a pair's gap is below the left's
--   own maximum, since the difference is dominated by the left
--   length), and `+-lb` publishes on ANY records - the two empty
--   verdicts of (75) included. The complement is exact at two empty
--   verdicts: declining there implies no pair (`+-lb-¬pair`), which is
--   the (75) counterexample read back.
--   NON-VACUOUS WHERE THE RECORD LAW IS NOT: `($ a ● $ b)` +
--   `($ c ● $ d)` carries the EMPTY verdict on both sides (so
--   `+-goM-pub⊎` does not apply, §7 (76) measures both shapes) and a
--   cross pair of gap `0`, and the fold publishes. A `MaxLen` evidence
--   is a hypothesis, not a decoration: it says which arm of `bounds`
--   the dispatch takes, and it is consistent - a maximum evidence and
--   unboundedness are exclusive (`¬ub-of-ml`: the growth pump of the
--   unbounded side outruns the bound). The right-bounded arm is NOT
--   covered by a pair: `+-rb` anchors at `keyN` of a KNOWN child
--   minimum, so there the (75) record hypothesis is the live one, and
--   at two unbounded sides `+-ub` builds its own pair (`pair₂-ub`).
-- Used by: `+-goM-pub×`, `●-min-★rn-sum-pair`, SumTests §7 (76).

-- a MAXIMUM evidence and unboundedness are exclusive: `bounds` really
--   does choose between them. Used by: `¬ub-of-ml`, `sd-bdd-¬ub`
--   (THIS module).
¬suc≤ : ∀ { n : ℕ } → suc n Nat.≤ n → ⊥
¬suc≤ {zero} ()
¬suc≤ {suc n} (s≤s le) = ¬suc≤ {n} le

¬ub-of-ml : ∀ { r : RE } { k : ℕ } → MaxLen r k → Unbounded r → ⊥
¬ub-of-ml {r} {k} m₁ h with bigTree r h k
... | v , le = ¬suc≤ (≤-trans le (len-MaxLen m₁ v))

-- THE DESCRIPTOR DICHOTOMY — THE LAST CELL, NAMED (this increment,
--   §7 (109)). After (96)/(97)/(105)/(108) the star side of the row
--   has ONE open shape: an UNBOUNDED right, a ZERO-FREE record, and
--   the meet decision DECLINING — cell 2 itself, and its avatars at
--   the factors of a composite left (the (108) legs). The refusal
--   modes of the meet decision separate: the PAIR-BODY mode is
--   refuted by the leg's class argument (the (90) path); the
--   BOUNDED-DESCRIPTOR mode is refuted by a theorem (`sd-bdd-¬ub`:
--   `bigTree` grows a tree past the descriptor's bound and `len∈`
--   describes its length in the descriptor's own `Sem`); only the
--   mode where the descriptor itself declines is open. At a VARIABLE
--   right the engine cannot decompose the decision call — measured:
--   `lenSL` recurses over the syntax, so `Sem-side (lenSL s)` is
--   STUCK at a variable and its internal values never become
--   equation-visible — so the residual claim is stated ONCE, and
--   NAMED: `Dich`. It is the (106) evidence pattern as a
--   proposition: at an unbounded right, a declining decision (at a
--   pair-free body) FORCES a zero-minimum record. The two laws
--   below show exactly what it buys: `●-row★-core-★-Dich` refutes
--   the bare-star pair given it, and `★-cls-Dich` COMPUTES the
--   class argument of every (108) star leg given it — under the
--   named claim every left shape closes. MEASURED status (battery):
--   the claim discharges at all three right kinds — bounded (its
--   `Unbounded` is absurd), descriptor-published (the decision bit
--   computes ON), and undecidable `mc2` (its record carries the
--   zero minimum, `g106-zm`); no right on file refutes it.

-- The bounded form of the descriptor and unboundedness are
--   exclusive: a bound `u` on the length set is refuted by the
--   tree `bigTree` grows past `u`. (Half of the decomposition
--   above — at a CLOSED right the bounded mode is decided away by
--   this line; §7 (109) exercises it at ` d2★ `.)
-- Used by: `Dich-pf` (THIS module); `Dich-β→Dich` (test.SumBattery),
--   the §7 (109) probes of `SumTests`.
sd-bdd-¬ub : ∀ { s : RE } → ( b : Side-bdd (lenSL s) ) → ( hl : Unbounded s )
  → ⊥
sd-bdd-¬ub {s} ( u , bA ) hl with bigTree s hl u
...   | ( v , lv ) = ⊥-elim (¬suc≤ (≤-trans (s≤s (bA (lenU {s} v)
                                                    (len∈ {s} v))) lv))

-- THE NAMED CLAIM: at an UNBOUNDED right, over a body with no
--   related pair (the leg's class argument lives in the CALLER —
--   see the two consumers), a declining meet decision is
--   incompatible with a zero-free record. (111) MEASURED: the
--   UNQUALIFIED statement is FALSE — §7 (111) inhabits every
--   hypothesis at a PAIRED body (the third decline reason reads
--   the left); both consumers guard the `no ¬rp` polarity, which
--   is the only mode the claim is asked in. (112): AT THAT MODE
--   the claim IS a theorem — `Dich-pf`, the semilinear core.
--   (113): the honest FORMS — `Dich-β` (witness-absence in place
--   of `Unbounded`, a strict generalization) and `Dich-rp⊎` (the
--   unconditional content as a CASE SUM).
Dich : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → Set
Dich m nε loc₂ loc s ks = ( hl : Unbounded s )
  → ( eq : cat-zero-pmp-go m nε loc₂ loc s ≡ nothing )
  → zeroMin-go {r = s} ks ≡ nothing → ⊥

-- THE CLAIM, DISCHARGED BY A CLASS. (110): a right whose
--   related-pair class CONTAINS a zero pair refutes zero-freeness
--   of EVERY record — the engine's zero test answers on all of
--   them, so `Dich` holds at every record FORM of such a right.
--   The class argument of the (105)/(107)/(109)
--   calculus was hand-carried at measured records; this makes the
--   discharge a LAW from a constructed pair. The `inj₁` form
--   needs ONE bridge, measured: the claim's third argument is a
--   `Maybe` equation (`zeroMin-go ks ≡ nothing`) while the (83)
--   pair of lemmas answers in `Bool` bits (`is-just … ≡ true`);
--   the two polarities meet through the head of `just`
--   (`Maybe-polarity` below, one `rewrite`). The `inj₂` form is
--   ABSURD in this hypothesis — the constructed pair inhabits the class the
--   verdict denies.
-- Used by: `Dich-pf` (THIS module); `ZeroGap→Dich`, `Dich-β-pf`
--   (test.SumBattery).
Maybe-polarity : {A : Set} {a : Maybe A}
  → is-just a ≡ true → a ≡ nothing → ⊥
Maybe-polarity {a = a} i j rewrite j = ¬f≡t i

-- THE COMPLEMENT OF THE (111) COUNTEREXAMPLE, PROVED (112): the
--   counterexample is exactly the PAIRED body, and at a PAIR-FREE
--   body the claim HOLDS. The reason is the SEMILINEAR CORE: a
--   descriptor-less description carries a ZERO PAIR. Helper C
--   first: at a pair-free regex the descriptor search SUCCEEDS
--   with a BOUND — a sum or a star is ABSURD (the constructed
--   pairs of `rp?`: `choice-lr`, `star-cons-nil`), a letter or ε
--   answers by its own bound, and a concatenation MERGES two
--   bounds into a bound.
-- Used by: `noSide-ZeroGap` (THIS module); the `g112-c-d2` anchor of
--   §7 (112) of `SumTests`.
¬rp-Side-bdd : ( t : RE ) → ( ¬rt : ¬ RP t )
  → Σ[ u ∈ ℕ ] Σ[ b ∈ ( ( n : ℕ ) → Sem (lenSL t) n → Nat._≤_ n u ) ]
      ( Sem-side (lenSL t) ≡ just (sdd-bdd u b) )
¬rp-Side-bdd ε ¬rt = ( zero , ( ( λ m eq → subst (m Nat.≤_) (sym eq) ≤-refl )
                              , refl ) )
¬rp-Side-bdd ( $ c ` loc ) ¬rt =
  ( suc zero , ( ( λ m eq → subst (m Nat.≤_) (sym eq) ≤-refl ) , refl ) )
¬rp-Side-bdd ( l + s ` loc ) ¬rt = ⊥-elim
  ( ¬rt ( LeftU (anyTree l) , ( RightU (anyTree s)
      , GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc}
                           {anyTree l} {anyTree s}) ) ) )
¬rp-Side-bdd ( l ● s ` loc ) ¬rt
    with ¬rp-Side-bdd l ( λ rp → ¬rt (rp-●ˡ rp) )
       | ¬rp-Side-bdd s ( λ rp → ¬rt (rp-●ʳ rp) )
...   | ( uA , ( bA , eqA ) ) | ( uB , ( bB , eqB ) )
      rewrite eqA | eqB =
      ( uA + uB , ( ( λ { m ( p , ( q , ( pa , ( qb , eq ) ) ) ) →
          subst (λ n → Nat._≤_ n (uA + uB)) eq
            (+-mono-≤ (bA p pa) (bB q qb)) } )
        , refl ) )
¬rp-Side-bdd ( m * nε ` loc ) ¬rt = ⊥-elim
  ( ¬rt ( ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε}
                           {anyTree m} {[]}) ) ) )

-- THE SEMILINEAR CORE: a descriptor-less description carries a
--   ZERO PAIR. Structural: both sub-searches present is absurd (the
--   merges `∪-merge`/`⊕-merge` are TOTAL, the engine's `nothing`
--   arm needs an absent child), one absent recurses and the pair
--   inherits through the node (`ZeroGap-+ˡ/ʳ`, `ZeroGap-●ˡ/ʳ`),
--   and at a star a PAIRED body gives the pair directly
--   (`ZeroGap-★rel`) while a pair-free body has a BOUND descriptor
--   (C) so `mon-side` answers with a pump in EITHER `exact-∀` arm
--   — the decline is impossible; a failed position search is the
--   (33) known-length law, absurd at a star.
-- Used by: `Dich-pf` (THIS module); `Dich-β-pf` (test.SumBattery),
--   the §7 (112) probes of `SumTests`.
noSide-ZeroGap : ( s : RE ) → ( p : Sem-side (lenSL s) ≡ nothing )
  → ZeroGap s
noSide-ZeroGap ε p = ⊥-elim (just≢nothing p)
noSide-ZeroGap ( $ c ` loc ) p = ⊥-elim (just≢nothing p)
noSide-ZeroGap ( l + s ` loc ) p
    with Sem-side (lenSL l) in sl | Sem-side (lenSL s) in ss
...   | just sa | just sb = ⊥-elim (just≢nothing p)
...   | nothing | _ = ZeroGap-+ˡ (noSide-ZeroGap l sl)
...   | just sa | nothing = ZeroGap-+ʳ (noSide-ZeroGap s ss)
noSide-ZeroGap ( l ● s ` loc ) p
    with Sem-side (lenSL l) in sl | Sem-side (lenSL s) in ss
...   | just sa | just sb = ⊥-elim (just≢nothing p)
...   | nothing | _ = ZeroGap-●ˡ (noSide-ZeroGap l sl)
...   | just sa | nothing = ZeroGap-●ʳ (noSide-ZeroGap s ss)
noSide-ZeroGap ( m * nε ` loc ) p with rp? m in r0
...   | yes rp = ZeroGap-★rel rp
...   | no ¬rm with posVal (lenSL m) in pv
...     | nothing = ⊥-elim (posVal-lenSL-known m nε pv)
...     | just ( p₀ , ( hp , p+ ) ) with ¬rp-Side-bdd m ¬rm
...       | ( u , ( b , e ) )
          rewrite e
          with exact-∀ (lenSL m) p₀
...         | ok ex = ⊥-elim (just≢nothing p)
...         | fail = ⊥-elim (just≢nothing p)

-- THE CLAIM, AT ITS TRUE (QUALIFIED) FORM (112): a pair-free body
--   rules out the (111) mode, so the claim IS a theorem there —
--   the descriptor-less polarity contradicts the core (the zero
--   pair at either record KIND: the (110) bridge at an `inj₁`,
--   the class verdict directly at an `inj₂`). The `just sd`
--   polarity descends the bit IN PLACE, in the house full-LHS
--   with-chain: the (in sa) abstraction already exposes the bit as
--   a with-application whose last arm is `side-form? sd`
--   SYNTACTICALLY (measured), so each clause tail rewrites the
--   next arm — the PMP arm's third search is rewritten by the
--   following clause tail and computes `just (meet-cat-pair …)`,
--   contradicting the declined bit; the bounded arm contradicts
--   `Unbounded` (`sd-bdd-¬ub`); a paired body contradicts the
--   hypothesis. TOOLCHAIN NOTE (measured, keep): a NAMED (`in`)
--   with-abstraction rewrites the bit one arm and then STOPS —
--   the hypothesis, now typed by a deeper with-application, no
--   longer unifies with the same call written syntactically
--   elsewhere, so the descent must continue in the SAME definition
--   through clause-tail splits; and a dot-style continuation
--   cannot resume an outer with when the inner chain has the same
--   column count (the pattern is attributed to the INNERMOST
--   with): the full-LHS form is the one that nests freely.
-- Used by: `●-row★-core-★-closed` (THIS module — the star clause of
--   the (124) shape dispatch: `Row★-core-all` → `●-row★-reduce` →
--   the ONE hypothesis of the decision chain, consumed by its
--   instance `KnownM-known` in this module),
--   `●-rn-★-pf` (the
--   the row's star readback); `Dich-rp⊎` (test.SumBattery, applied
--   AS DATA there, read by §7 (113)); SumTests §7 (112).
Dich-pf : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( ¬rm : ¬ RP m )
  → Dich m nε loc₂ loc s ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ with ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p
    with rp? m | Sem-side (lenSL s) in sa
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | nothing
    = Maybe-polarity (zeroMin-go-yes p (noSide-ZeroGap s sa)) z₀
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    with side-form? sd
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (sd-bdd-¬ub sb hl)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp
    with rp? m | Sem-side (lenSL s) in sa
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | nothing
    = ⊥-elim (¬nrp (proj₁ (noSide-ZeroGap s sa)))
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    with side-form? sd
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (sd-bdd-¬ub sb hl)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)

-- The bare-star pair, refuted GIVEN the named claim: the class
--   calculus (the `bounds` dichotomy through `¬ub-of-ml`, the (90)
--   path at a related body, the (97) computed decision) constructs
--   the (105) class argument everywhere `Dich` is not needed; at
--   the unbounded branch with a declining decision `Dich`
--   completes the refutation. ORDER and FORM (measured, two
--   facts): (i) the split on the right's zero test must come
--   LAST — `●-min-★rn-go` NORMALIZES to a chain whose first arm
--   is that test, so splitting it earlier rewrites the normal
--   form of the hypothesis `h` (the P92 refinement phenomenon)
--   and `h` can no longer be passed to the other laws; at the
--   final split nothing is passed on, and the `just` polarity
--   contradicts `h` right there (the (96) engine mechanism);
--   (ii) the bits feeding the EXTERNALLY-declared (105) router
--   are TRANSPORTS along the `in`-equation — `refl` at such a
--   goal is wrong at a `just` polarity (the occurrence unfolds
--   to the unresolved internal with-application:
--   `UnequalTerms`), the (102) bridging works. (At the
--   computer's OWN declared result type the occurrences DO
--   rewrite through the clause guard — `★-cls-Dich` uses `refl`
--   at its own polarities; the two regimes differ, measured.)
●-row★-core-★-Dich : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ⊥
●-row★-core-★-Dich {s} {loc} m nε loc₂ rp★ kl ks g h dich
    with bounds s | rp? m
...   | inj₂ ( _ , ( _ , ( mk , _ ) ) ) | _
      = ●-row★-core-★-cls m nε loc₂ rp★ kl ks g h
        (inj₂ (inj₁ (¬ub-of-ml mk)))
...   | inj₁ hl | yes rp
      = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
...   | inj₁ hl | no ¬rm with cat-zero-pmp-go m nε loc₂ loc s in p0
...     | just w₂ = ●-row★-core-★-cls m nε loc₂ rp★ kl ks g h
                    (inj₂ (inj₂ (subst (λ x → is-just x ≡ true)
                                       (sym p0) refl)))
...     | nothing with zeroMin-go {r = s} ks
...       | just w  = ⊥-elim (just≢nothing h)
...       | nothing = ⊥-elim (dich hl refl refl)

-- THE STAR SIDE OF THE ROW, CLOSED WITH NO HYPOTHESIS LEFT (this
--   increment). (109) stated the last missing datum ONCE, by name —
--   `Dich` — and (111)–(113) settled its status exactly: FALSE
--   unqualified, THEOREM at exactly the polarity the star consumer
--   asks (`Dich-pf` at `¬ RP m`; a RELATED body is the (90) path,
--   `●-row★-core-★`). Every datum the star case of `Row★-core`
--   ever asked for is therefore now a theorem, and the assembly is
--   ONE `rp?` split at the body.
●-row★-core-★-closed : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-row★-core-★-closed {s} {loc} m nε loc₂ rp★ kl ks g h
    with rp? m
...   | yes rp = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
...   | no ¬rm = ●-row★-core-★-Dich {s} {loc} m nε loc₂ rp★ kl ks g h
                   (Dich-pf m nε loc₂ loc s ks ¬rm)

-- WHY NO SPLIT-FREE ORACLE-SIDE ASSEMBLY EXISTS (measured THIS
--   increment, twice): assembling ONE law over the right modes by
--   splitting `bounds`/`cat-zero-pmp-go`/`KnownM-go s` INSIDE the
--   proof fails for TWO independent toolchain reasons. (A) THE
--   CASE BITS: at variable level a `refl` for a split bit is
--   accepted only where the occurrence sits in a CONTEXT type (the
--   (113) ★-cls-Dich pattern works that way); against a CALLEE
--   signature occurrence the term is never rewritten — `refl`
--   checked at `is-just (cat-zero-pmp-go m nε loc₂ loc s) ≡ true` read
--   the δ-unfolded stuck term `cat-zero-pmp-go … | Sem-side (lenSL s)`
--   and failed. That is exactly why every star-leg theorem of
--   (96)–(98) takes its cell bits as EXPLICIT hypotheses. (B) THE
--   Δ-TREE of `KnownM-go ( m★ ● s )` CONTAINS `rp? m` (through
--   `mgpZ-go` at a star) and `KnownM-go s`: splitting either rewrites
--   the δ-unfoldings of the hypothesis `e : KnownM-go (…) ≡ nothing`
--   in the context, and the legs expect `e` UNREWRITTEN — a split
--   of `rp? m` up front to reach the (91) leg failed exactly
--   there (`UnequalTerms`, two half-evaluated ●-goM spines
--   shown). So the case sum over the BODY pair cannot live inside
--   any law whose hypotheses are oracle-shaped: the related-body
--   branch stays its own theorem (`KnownM-go-★rel`, (91)), the
--   pair-free branches theirs ((96)–(98) + `Dich-pf`, (112)), and
--   the TOTALITY of the row runs through the CORE claim — whose
--   hypotheses are ENGINE-shaped (no `KnownM-go` anywhere) — where
--   ●-row★-core-★-closed above IS the star case, unconditional.
--   ●-row★-reduce cannot be fed a shape-restricted core either
--   (it quantifies the left over ALL regexes; the attempt read
--   `l ≡ m * nε ` loc₂`, `UnequalTerms`): the remaining work for
--   `Row★-core` is EXACTLY the composite-left case.
-- THE (105) OPEN SENTENCE — "star lefts over non-descriptor rights
--   (measured-empty, (106))" — IS CLOSED BY LAW: every star-left
--   node answers by ●-row★-core-★-closed (engine side) and
--   `KnownM-go-★rel` / (96)–(98) + `Dich-pf` (oracle side); at a
--   non-descriptor right the (112) core `noSide-ZeroGap` supplies
--   the zero pair and the (109) router reads the rest, with NO
--   claim parameter in sight.

-- THE FAMILY CLOSED AT THE BRIDGE LEVEL, NO BIT HYPOTHESIS (this
--   increment, §7 (116)). (96)+(97)+(98) each ask ONE cell bit;
--   (105)'s router asks the class DISJUNCTION as data; (108) named
--   the surviving open left-shape as a pair-free-body star FACTOR
--   whose right is unbounded with the meet decision declining —
--   cell 2 AT A FACTOR — and (109)–(112) settled exactly that
--   claim's status (`Dich-pf`). The four legs are now one law:
--   the FREE CHAIN never declines at a star left over a PAIR-FREE
--   BODY, at ANY right whose record is in hand — the case map
--   runs the chain's own with-tree (the (98) mechanism: splitting
--   the engine's own scrutinees, in order, fires the matching
--   clause), and the bottom cell — unbounded right, declined
--   meet, zero-free record — is refuted by APPLYING the (112)
--   `Dich-pf` AS DATA: `dich` is a CONTEXT value, its codomain's
--   occurrences of `cat-zero-pmp-go`/`zeroMin-go` ARE rewritten by the
--   walk's own splits (the (113) `★-cls-Dich` idiom), so the two
--   bits arrive as `refl` — the wall of (115) was only against
--   CALLEE-signature occurrences. The related-body mode needs NO
--   argument either: the walk's `rp? m` arm fires YES and dies on
--   `¬rm`. NO measured bit, NO class, NO claim parameter appears
--   anywhere — the (108) open sentence is CLOSED.
-- Used by: `●-rn-★-pf` (THIS module); §7 (116) of `SumTests` (the
--   (106) cell at the bridge level; and the (108) spine refuters
--   restated with NO bits).
●-rn-★-pf-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★-pf-core {s} {loc} m nε loc₂ r★ ¬rm ks dich e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...           | nothing = ⊥-elim (dich hl refl refl)
...           | just ( p , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks )
...             | just m″ = just≢nothing e

●-rn-★-pf-core {s} {loc} m nε loc₂ r★ ¬rm ks dich e
    | nothing | nothing | no ¬rp | inj₂ bb
    with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...   | just m′ = just≢nothing e

●-rn-★-pf : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★-pf {s} {loc} m nε loc₂ ¬rm ks h
    = ●-rn-★-pf-core m nε loc₂ W ¬rm ks
        (Dich-pf m nε loc₂ loc s ks ¬rm) (trans (sym step1) h)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- (117) THE ROW CLAIM AT ANY PAIR-FREE `●`-TREE — the (103) open
--   class ("composite lefts with all-pair-free factors") CLOSED BY
--   INDUCTION, with NO measured bit and no class data anywhere.
--   The shape predicate `NoRel★ b l` walks every `●`/`+` node and
--   every star BODY; `b = true` (the BRIDGE form) also demands
--   `¬ RP` at every star body — the exact hypothesis the (116) law
--   `●-rn-★-pf` consumes — and refuses `+` (the only measured
--   `+`-root refuter, (75) `●-min-★rn-sum-pub`, asks leg records
--   carrying MINIMA, which an `inj₂`-form record lacks — no
--   unconditional `+`-law on file); `b = false` (the ROW form)
--   asks NOTHING at a star body, because the row case at a star
--   left is (115) `●-row★-core-★-closed`, UNCONDITIONAL (it
--   splits `rp? m` inside). The bridge induction is the (100)
--   induction `●-rn-go-never-go` with the refuted `Row★-rn-base`
--   hypothesis REPLACED by the shape data: ε and `$ c ` legs die
--   on `no-RP-ε`/`no-RP-$` through `●-go-≢nothing` (ANY record
--   form — the (86) `●-min-★rn-go-¬rp` needs an `inj₁` record and
--   is not needed here); pair-free-body stars are the (116) law;
--   spines recurse through BOTH legs of `●-rn-go-never-●` (108),
--   the near leg at the accumulator right carrying the PRODUCED
--   record `kr` — the shape data never changes with the right.
--   NO with-abstraction in either proof: the shape data arrives by
--   PATTERN, so no hypothesis occurrence is ever rewritten (the
--   (115) walls are not touched).
-- Used by: `RowCover`, `shape-class`, `●-rn-never-NoRel`,
--   `●-rn-never-sum-sf`, `●-row★-core-sum-sf`, `●-row★-core-sum`,
--   `●-row★-core-NoRel` (THIS module);
--   `●-rn-never-sum-nsf` (test.SumBattery); §7 (117) of `SumTests`
--   (the (108) spine pair restated as ONE call each, the leg plumbing
--   deleted).
NoRel★ : ( b : Bool ) → RE → Set
NoRel★ b ε                  = Unit.⊤
NoRel★ b ( $ c ` l )        = Unit.⊤
NoRel★ true ( m * nε ` l )  = Σ[ _ ∈ ¬ RP m ] NoRel★ true m
NoRel★ false ( m * nε ` l ) = NoRel★ false m
NoRel★ b ( a₁ + a₂ ` l )    = Σ[ _ ∈ NoRel★ true a₁ ] NoRel★ true a₂
NoRel★ true ( x ● y ` l )   = Σ[ _ ∈ NoRel★ true x ] NoRel★ true y
NoRel★ false ( x ● y ` l )  = Σ[ _ ∈ NoRel★ true x ] NoRel★ true y

-- the bridge claim at a pair-free tree: the free chain NEVER
--   declines, at every right whose record is in hand.
-- (123) THE STAR-FREE HALF OF THE `+` CASE, as a helper with the
--   star-freeness as a HYPOTHESIS. TOOLCHAIN (this is where the
--   (115) wall (A) bites hardest): at a `sf?` split in MY proof the
--   engine's with-projection `sfM-go row | sf? row` does NOT reduce
--   in any NEW type I write — not in a `let`-equation, not against
--   `just≢nothing` — even with `sf : StarFree row` in the context.
--   The ONLY position where the equation refines is `sfM-go-nothing`'s
--   OWN parameter `e` (its first-line `with sf? r` is the same shape
--   as the engine's, so its split rewrites `e`'s type — (75)'s
--   mechanism, already machine-checked through `KnownM-go-sf`, which
--   passes `●-goM-sf`'s output exactly this way). So every star-free
--   refutation routes THROUGH `sfM-go-nothing`: the decline gives
--   `sfM-go row ≡ nothing` (`●-goM-r0-sf`), and `sfM-go-nothing`
--   applied to the `StarFree` witness returns ⊥. At a star-free row
--   the free chain never declines at a `+` left: a leg decline makes
--   the merge `nothing`, a merge decline falls through to
--   `●-goM-r0`. NO leg refuter is needed (the exact search answers
--   at star-free rows regardless of legs).
●-rn-never-sum-sf : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( sf : StarFree ( ( a + b ` loc₂ ) ● s ` loc ) )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b ) → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-rn-never-sum-sf {s} {loc} a b loc₂ sf nr-a nr-b ks h
    with rp? ( a + b ` loc₂ )
...   | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {loc₂} {anyTree a}
                  {anyTree b}) ) ))
...   | yes rl with ( ●-min-★rn-go {s} {loc} a (just ks) ) in qa
...     | nothing = ⊥-elim
          (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
             (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                nothing (just ks) _ h) sf)
...     | just ka with ( ●-min-★rn-go {s} {suc loc} b (just ks) ) in qb
...       | nothing = ⊥-elim
            (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
               (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                  nothing (just ks) _ h) sf)
...       | just kb with ( +-goM {l = ( a ● s ` loc )}
                              {s = ( b ● s ` suc loc )} {suc (suc loc)}
                              (just ka) (just kb) ) in em
...         | just (inj₁ m) = just≢nothing h
...         | just (inj₂ n) = just≢nothing h
...         | nothing = ⊥-elim
              (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
                 (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                    nothing (just ks) _ h) sf)

●-rn-never-NoRel : ∀ { s : RE } { loc : ℕ } ( l : RE )
  → ( nr : NoRel★ true l ) → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-rn-never-NoRel ε nr ks h
    = ●-go-≢nothing {l = ε} (λ ( u , ( v , d ) ) → no-RP-ε u v d) ks h
●-rn-never-NoRel ( $ c ` l₁ ) nr ks h
    = ●-go-≢nothing {l = ( $ c ` l₁ )} (λ ( u , ( v , d ) )
        → no-RP-$ u v d) ks h
●-rn-never-NoRel ( m * nε ` l₂ ) ( ¬rm , _ ) ks h
    = ●-rn-★-pf m nε l₂ ¬rm ks h
●-rn-never-NoRel {s} {loc} ( a + b ` loc₂ ) ( nr-a , nr-b ) ks h
    with sf? ( ( a + b ` loc₂ ) ● s ` loc )
...   | yes sf = ●-rn-never-sum-sf a b loc₂ sf nr-a nr-b ks h
...   | no ¬sf with rp? ( a + b ` loc₂ )
...     | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {loc₂} {anyTree a}
                  {anyTree b}) ) ))
...     | yes rl with ( ●-min-★rn-go {s} {loc} a (just ks) ) in qa
...       | nothing = ●-rn-never-NoRel a nr-a ks qa
...       | just ka with ( ●-min-★rn-go {s} {suc loc} b (just ks) ) in qb
...         | nothing = ●-rn-never-NoRel b nr-b ks qb
...         | just kb with ( +-goM {l = ( a ● s ` loc )}
                              {s = ( b ● s ` suc loc )} {suc (suc loc)}
                              (just ka) (just kb) ) in em
...           | just (inj₁ m) = just≢nothing h
...           | just (inj₂ n) = just≢nothing h
...           | nothing with ka | kb
...             | inj₁ pL | kb' = ⊥-elim (¬f≡t
                  (subst (λ z → is-just z ≡ true) em
                    (+-goM-pub⊎ (inj₁ pL) kb' (inj₁ pL))))
...             | inj₂ nL | inj₁ pS = ⊥-elim (¬f≡t
                  (subst (λ z → is-just z ≡ true) em
                    (+-goM-pub⊎ (inj₂ nL) (inj₁ pS) (inj₂ pS))))
...             | inj₂ ¬nl | inj₂ ¬ns with sf? a | sf? b | sf? s
...               | no ¬sfa | _ | _ = ⊥-elim (¬nl
                    (nrp-●ˡ-pad {a} {s} {loc} {anyTree s}
                      (nrp-of-¬sf a ¬sfa)))
...               | yes _ | no ¬sfb | _ = ⊥-elim (¬ns
                    (nrp-●ˡ-pad {b} {s} {suc loc} {anyTree s}
                      (nrp-of-¬sf b ¬sfb)))
...               | yes _ | yes _ | no ¬sfs = ⊥-elim (¬nl
                    (nrp-●ʳ-pad {a} {s} {loc} {anyTree a}
                      (nrp-of-¬sf s ¬sfs)))
...               | yes fa | yes fb | yes fs = ⊥-elim
                    (¬sf (sf-● (sf-+ fa fb) fs))

●-rn-never-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) ks h
    = ●-rn-go-never-● x y l₂ ks
        (●-rn-never-NoRel y nr₂ ks)
        (λ kr e₂ h₂ → ●-rn-never-NoRel x nr₁ kr h₂) h

-- the row claim at a `+` left with pair-free legs, ALL rows: at
--   star-free rows the recorded scan cannot decline (`●-goM-sf` +
--   the exact search answering), at non-star-free rows the free
--   chain cannot decline (the bridge induction's `+` clause).
●-row★-core-sum-sf : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( sf : StarFree ( ( a + b ` loc₂ ) ● s ` loc ) )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b )
  → ( rp : RP ( a + b ` loc₂ ) ) → ( kl : KGap ( a + b ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( a + b ` loc₂ )} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-row★-core-sum-sf {s} {loc} a b loc₂ sf nr-a nr-b rp kl ks g h
  = ⊥-elim (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
      (●-goM-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
         (just kl) (just ks) rp g) sf)

●-row★-core-sum : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b )
  → ( rp : RP ( a + b ` loc₂ ) ) → ( kl : KGap ( a + b ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( a + b ` loc₂ )} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-row★-core-sum {s} {loc} a b loc₂ nr-a nr-b rp kl ks g h
    with sf? ( ( a + b ` loc₂ ) ● s ` loc )
...   | yes sf = ●-row★-core-sum-sf a b loc₂ sf nr-a nr-b rp kl ks g h
...   | no ¬sf = ●-rn-never-NoRel {s} {loc} ( a + b ` loc₂ ) ( nr-a , nr-b ) ks h

-- the row claim at a tree whose factors are pair-free: ONE call.
--   The top star needs NO shape data ((115) is unconditional);
--   the factors carry the bridge form.
●-row★-core-NoRel : ∀ ( l : RE ) { s : RE } { loc : ℕ }
  → ( nr : NoRel★ false l )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-row★-core-NoRel ε nr rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-ε u v d) rp)
●-row★-core-NoRel ( $ c ` l₁ ) nr rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-$ u v d) rp)
●-row★-core-NoRel ( m * nε ` l₂ ) nr rp kl ks g h
    = ●-row★-core-★-closed m nε l₂ rp kl ks g h
●-row★-core-NoRel ( a₁ + a₂ ` l₂ ) ( nr-a , nr-b ) rp kl ks g h
    = ●-row★-core-sum a₁ a₂ l₂ nr-a nr-b rp kl ks g h
●-row★-core-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) rp kl ks g h
    = ●-row★-core-●-never x y l₂ rp kl ks g h
        (●-rn-never-NoRel y nr₂ ks)
        (λ kr e₂ h₂ → ●-rn-never-NoRel x nr₁ kr h₂)

-- (118) THE SHAPE CAPSTONE: `Row★-core` AT EVERY +-FREE TREE
--   whose shape is covered — the composite-left case of the row
--   claim CLOSED AS A CLASS, not node by node. Two shape
--   predicates: `RelPos l` = a RELATED-BODY star sits at a factor
--   position of l (decidable data: the body pair `RP m` at that
--   star); `RowCover l` = the row at l falls into one of the two
--   proven routes: an `inj₁` pair-free spine (the (117)+(108)+
--   (116) bridge route) or a spine/`+`-root carrying `RelPos`
--   (the (107) LEFT-CLASS route, the class built by induction
--   from `ZeroGap-★rel` through `ZeroGap-●ˡ/●ʳ/+ˡ/+ʳ` — (79)'s
--   calculus, now run AUTOMATICALLY instead of spelled per node).
--   A `+` root HAD no unconditional route (the bare `+`-law (75)
--   asks leg records carrying minima) — before (123): `CoverR (+)
--   = RelPos` only, exactly the (107) n7 pattern. The top star needs
--   nothing (the (115) law is unconditional); ε/`$ c` need
--   nothing (`rp` is absurd). What is NOT covered, honestly:
--   a tree carrying a BARE `+` factor (no related-body star
--   inside it) — the (103) open list minus everything closed by
--   (107)/(115)/(116)/(117) leaves exactly that shape, plus the
--   (109) half-open sentence inside `Dich`.
-- Used by: `RelPos-zeroGap`, `RelPos→RP`, `RowCover`, `shape-class`,
--   `RowCover?` (THIS module) — it is IN the decision chain:
--   `Row★-core-all` runs `RowCover?`, whose class feeds
--   `●-row★-reduce Row★-core-all`, the ONE hypothesis of the driver
--   chain — read by its instance `KnownM-known` and thence by
--   `short?`/`dec-MGP`/`dec-Iso` (`cgp.robust.greedyposix.IsoCheck`).
--   NOT measurement surface — the test layer is a leaf
--   (nothing above imports it), so this cannot live in test/.
-- Cited by: §7 (118) of `SumTests` (the three (107) nodes closed by
--   ONE call each — the probes apply `●-row★-core-RowCover` and reach
--   `RelPos` only through its TYPE).
RelPos : RE → Set
RelPos ε                 = ⊥
RelPos ( $ c ` l )       = ⊥
RelPos ( m * nε ` l )    = RP m
RelPos ( a₁ + a₂ ` l )   = RelPos a₁ ⊎ RelPos a₂
RelPos ( x ● y ` l )     = RelPos x ⊎ RelPos y

-- (79)'s calculus, run by induction on the position data: a
--   related-body star at ANY factor position makes the WHOLE
--   tree a gap-zero language (`ZeroGap`), no engine hypothesis
--   involved (no with-abstraction, no rewriting — the predicate
--   data arrives by pattern).
RelPos-zeroGap : ∀ ( l : RE ) → ( rc : RelPos l ) → ZeroGap l
RelPos-zeroGap ε ()
RelPos-zeroGap ( $ c ` l ) ()
RelPos-zeroGap ( m * nε ` l ) q = ZeroGap-★rel q
RelPos-zeroGap ( a₁ + a₂ ` l ) (inj₁ rc) = ZeroGap-+ˡ (RelPos-zeroGap a₁ rc)
RelPos-zeroGap ( a₁ + a₂ ` l ) (inj₂ rc) = ZeroGap-+ʳ (RelPos-zeroGap a₂ rc)
RelPos-zeroGap ( x ● y ` l ) (inj₁ rc) = ZeroGap-●ˡ (RelPos-zeroGap x rc)
RelPos-zeroGap ( x ● y ` l ) (inj₂ rc) = ZeroGap-●ʳ (RelPos-zeroGap y rc)

RowCover : RE → Set
RowCover ε                 = Unit.⊤
RowCover ( $ c ` l )       = Unit.⊤
RowCover ( m * nε ` l )    = Unit.⊤
RowCover ( a₁ + a₂ ` l )   = ( Σ[ _ ∈ NoRel★ true a₁ ] NoRel★ true a₂ )
                             ⊎ RelPos ( a₁ + a₂ ` l )
RowCover ( x ● y ` l )     = ( Σ[ _ ∈ NoRel★ true x ] NoRel★ true y )
                             ⊎ ( RelPos x ⊎ RelPos y )

-- THE COMPOSITE CASE: the row claim at every COVERED tree, at
--   every right whose record is in hand, in ONE call.
●-row★-core-RowCover : ∀ ( l : RE ) { s : RE } { loc : ℕ }
  → ( cv : RowCover l )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-row★-core-RowCover ε cv rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-ε u v d) rp)
●-row★-core-RowCover ( $ c ` l₁ ) cv rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-$ u v d) rp)
●-row★-core-RowCover ( m * nε ` l₂ ) cv rp kl ks g h
    = ●-row★-core-★-closed m nε l₂ rp kl ks g h
●-row★-core-RowCover ( a₁ + a₂ ` l₂ ) (inj₁ ( nr-a , nr-b )) rp kl ks g h
    = ●-row★-core-sum a₁ a₂ l₂ nr-a nr-b rp kl ks g h
●-row★-core-RowCover ( a₁ + a₂ ` l₂ ) (inj₂ rc) rp kl ks g h
    = ●-row★-core-0ˡ-cls ( a₁ + a₂ ` l₂ ) rp kl ks g h
        (RelPos-zeroGap ( a₁ + a₂ ` l₂ ) rc)
●-row★-core-RowCover ( x ● y ` l₂ ) (inj₁ ( nr₁ , nr₂ )) rp kl ks g h
    = ●-row★-core-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) rp kl ks g h
●-row★-core-RowCover ( x ● y ` l₂ ) (inj₂ rc) rp kl ks g h
    = ●-row★-core-0ˡ-cls ( x ● y ` l₂ ) rp kl ks g h
        (RelPos-zeroGap ( x ● y ` l₂ ) rc)

-- (124) SHAPE DISPATCH: THE RESIDUAL CLOSED AS A CLASS. The two
--   shape predicates are COMPLEMENTARY and DECIDABLE in one
--   structural pass: `rp?` is COMPLETE (a `+` and a `★` ALWAYS
--   carry the canonical pair, a `●` exactly when a side does), so
--   at a `★` the body's verdict IS the `RelPos` star case, and at
--   `+`/`●` the legs' classes re-inject into the sums. The only
--   unlisted combination — pair-free star body, but the body's
--   recursion lands in `RelPos` — is impossible: a related-body
--   star at ANY position is itself a related body pair at or
--   above it (`RelPos→RP`). With the class in hand the capstone
--   gives `Row★-core` at EVERY tree, and `●-row★-reduce` turns
--   it into the headline's ONE missing hypothesis.
RelPos→RP : ∀ ( l : RE ) → RelPos l → RP l
RelPos→RP ε ()
RelPos→RP ( $ c ` loc ) ()
RelPos→RP ( m * nε ` loc ) q
    = ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , GreedyOrder.sub
          (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]}) )
RelPos→RP ( a₁ + a₂ ` loc ) rc
    = LeftU (anyTree a₁) , ( RightU (anyTree a₂)
      , GreedyOrder.sub (GreedyOrder.choice-lr {a₁} {a₂} {loc}
          {anyTree a₁} {anyTree a₂}) )
RelPos→RP ( x ● y ` loc ) (inj₁ rc) = rp-●ˡ (RelPos→RP x rc)
RelPos→RP ( x ● y ` loc ) (inj₂ rc) = rp-●ʳ (RelPos→RP y rc)

shape-class : ( l : RE ) → NoRel★ true l ⊎ RelPos l
shape-class ε = inj₁ Unit.tt
shape-class ( $ c ` loc ) = inj₁ Unit.tt
shape-class ( m * nε ` loc ) with rp? m | shape-class m
...   | yes p | _ = inj₂ p
...   | no ¬rm | inj₁ d = inj₁ ( ¬rm , d )
...   | no ¬rm | inj₂ rc = ⊥-elim (¬rm (RelPos→RP m rc))
shape-class ( a₁ + a₂ ` loc ) with shape-class a₁ | shape-class a₂
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)
shape-class ( x ● y ` loc ) with shape-class x | shape-class y
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)

-- the cover, COMPUTED for every tree (the star root itself is the
--   unconditional `●-row★-core-★-closed` route: Unit data).
RowCover? : ( l : RE ) → RowCover l
RowCover? ε = Unit.tt
RowCover? ( $ c ` loc ) = Unit.tt
RowCover? ( m * nε ` loc ) = Unit.tt
RowCover? ( a₁ + a₂ ` loc ) with shape-class a₁ | shape-class a₂
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)
RowCover? ( x ● y ` loc ) with shape-class x | shape-class y
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)

-- THE RESIDUAL FOR EVERY TREE: dispatch, capstone, ONE call.
Row★-core-all : Row★-core
Row★-core-all {l} rp kl ks g h
    = ●-row★-core-RowCover l (RowCover? l) rp kl ks g h

-- THE M-STATUS DRIVER, INSTANCED. `KnownM-known-sf` supplies the structural
-- and star-free cases; the proved row `●-row★-reduce Row★-core-all`
-- discharges the remaining related-left concatenation case.
-- Used by: knownM?, mgp?, nrp?, and IsoCheck's decision layer.
KnownM-known : ( r : RE ) → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-known = KnownM-known-sf (●-row★-reduce Row★-core-all)

-- Purpose: decide MGP from the total M-status oracle. The positive arm
-- supplies the MGP record; the negative arm refutes any NRP witness.
-- The impossible `nothing` arm is refuted by the instantiated row theorem.
-- Used by: downstream decision layers.
mgp? : (r : RE) → Dec (MGP r)
mgp? r with KnownM-go r in eq
... | just (inj₁ mgp) = yes mgp
... | just (inj₂ ¬nrp) = no (λ { (p , _) → ¬nrp p })
... | nothing = ⊥-elim (KnownM-known r eq)

-- Purpose: decide NRP from the total M-status oracle. The positive arm
-- supplies an NRP pair through MGP; the negative arm is already ¬NRP.
-- The impossible `nothing` arm is refuted by the instantiated row theorem.
-- Used by: downstream decision layers.
nrp? : (r : RE) → Dec (NRP r)
nrp? r with KnownM-go r in eq
... | just (inj₁ mgp) = yes (proj₁ mgp)
... | just (inj₂ ¬nrp) = no ¬nrp
... | nothing = ⊥-elim (KnownM-known r eq)

-- WHAT A PAIR AT A `+` NODE MEANS (§7 (77)). (75) and (76) read one
--   boundary from two sides: the scan publishes when a cross pair
--   exists and declines when none does. The boundary is SEMANTIC —
--   the ordered pairs of a sum node are EXACTLY the ordered pairs of
--   the two sides plus the cross pairs. The lifts are already there
--   (`nrp-+ˡ`, `nrp-+ʳ`, `nrp-+×`); the inversion is the missing
--   half, and it is the head-shape analysis of the pair (Descend's
--   `sp-+→` runs the same split for the STRICT relation):
--     LeftU/LeftU    `der-+LL`   ⟹ a pair of the left side,
--     RightU/RightU  `der-+RR`   ⟹ a pair of the right side,
--     LeftU/RightU   `choice-lr` ⟹ a cross pair (`Pair₂`),
--     RightU/LeftU   `no-ᵍ-+RL`  ⟹ impossible.
--   The consequence is the record-level DESCENT FOR AN EMPTY VERDICT:
--   at two empty verdicts with no cross pair the node's own verdict
--   is DERIVED (`¬NRP-+`), so the (75) counterexample's `inj₂` is a
--   theorem and not a computation — and an empty verdict rules out a
--   minimum too (`¬MGP-¬NRP`).
--   ENGINE NOTE (not changed here): `+-lb`'s last branch answers
--   `nothing`, yet the data in that branch is exactly this lemma's
--   hypothesis — the scan's NO side is `¬ Pair₂` at that bound
--   (`gapped≤MaxLen`) — so it could return `just (inj₂ …)` instead.
--   Nothing at the bridge waits for it: the node is reached today by
--   `KnownM-go's` star-free fallback and by the `●` chain's own routes
--   (both measured §7 (77)).
-- Used by: SumTests §7 (77).

```

## 8. Status

The composition/engine split is complete: both composition and engine
declarations live in this module. The measurement batteries remain in
`test/SumTests`, `test/SumBattery`, and `test/IsoDecProbe`; the total decision
layer remains in `IsoCheck`. The pre-(100) research archive is in
`test/StatusArchive.md`.
