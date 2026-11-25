# Window decisions: the cross-family length questions between two regexes

MinGap §7 item 1, first step. At a `+` node the cross pair
`choice-lr` is UNGUARDED (cgp/greedy/Order: `choice-lr` has no
hypothesis), so an ordered cross pair at `l + s ` loc` is exactly a
pair of trees `u ∈ l , v ∈ s` with `|v| ≤ |u|`, and its gap is
`|u| ∸ |v|`. The minimal cross gap is therefore
`min { |u| ∸ |v| : u ∈ l , v ∈ s , |v| ≤ |u| }` — a question about
the LENGTH SETS only. The same shape reappears at `●` (the `seq₂`
families) and on the DGP side (the min-long-gap of `DNP` cross pairs
is the same window with the arguments swapped). This module decides
those windows whenever at least one side is BOUNDED (a `MaxLen`
witness), with LenSearch's `at-dec` as the membership atom: the window
`b ≤ a < b + k` itself bounds the search — at a bounded right side
`a < b + k ≤ js + k`, at a bounded left side `b ≤ a ≤ jl` — so the
scan is complete without any period arithmetic. What remains open is
recorded in §6 (both sides unbounded: a bounded-witness lemma for the
scan).

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.WindowDecide where
```

```agda
import cgp.RE as RE
open RE using ( RE; $_`_; _●_`_; _*_`_; ε∉; ε∉$; ε∉fst)

import cgp.ParseTree as ParseTree
open ParseTree using ( U)

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch
  using ( lenU; At; at-dec; is-yes; is-no
        ; _∈l_; ∈l-ˡ; ∈l-ʳ; ∈l[]; upto; ∈-upto; ∈l-upto≤)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( MaxLen; len-MaxLen; ml-$; ml-●; b2b)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using ( srch)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; _∸_; suc; zero; s≤s)

import Data.Nat.Properties as NP
open NP
  using ( ≤-refl; ≤-trans; n≤1+n; n<1+n; <⇒≤; <-≤-trans
        ; ≤-pred; _≤?_; _<?_; ∸-mono; m+n∸m≡n; m∸n≤m
        ; +-suc; +-identityʳ; +-monoˡ-≤; m+[n∸m]≡n
        ; *-zeroʳ; *-identityˡ; *-monoˡ-≤; m≤n+m )

import Data.List as List
open List using (List; _∷_; [])

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; subst; subst₂; cong₂)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Data.Unit as Unit
open Unit using (tt)
```

## 1. List searches with usable evidence

The SR pattern of MinGap §3 over a candidate LIST (the `upto` ranges
of LenSearch §1): `found` carries the member and its predicate value,
`none` carries the refutation of the whole bounded Σ. Every scan
below is an exact decision by construction — the `none` evidence IS
the no-verdict, so no separate search-correctness lemma is stated.

```agda
dec-× : { P Q : Set } → Dec P → Dec Q → Dec ( P × Q )
dec-× (yes p) (yes q) = yes ( p , q )
dec-× (yes p) (no ¬q) = no ( λ ( _ , q ) → ¬q q )
dec-× (no ¬p) _       = no ( λ ( p , _ ) → ¬p p )

data SRl ( P : ℕ → Set ) : ( xs : List ℕ ) → Set where
  found : ∀ { xs : List ℕ } { i : ℕ }
    → i ∈l xs → P i → SRl P xs
  none  : ∀ { xs : List ℕ }
    → ¬ ( Σ[ i ∈ ℕ ] ( i ∈l xs × P i ) ) → SRl P xs

srch-list : { P : ℕ → Set } → ( xs : List ℕ )
  → ( P? : ( i : ℕ ) → Dec ( P i ) ) → SRl P xs
srch-list [] P? = none ( λ ( i , ( i∈[] , _ ) ) → ∈l[] i∈[] )
srch-list ( x ∷ xs ) P? with P? x
... | yes p = found ∈l-ˡ p
... | no ¬p with srch-list xs P?
...   | found i∈ p = found (∈l-ʳ i∈) p
...   | none ¬q = none ( λ { ( i , ( ∈l-ˡ , p ) ) → ¬p p
                            ; ( i , ( ∈l-ʳ i∈ , p ) ) → ¬q ( i , ( i∈ , p ) ) } )

sr→dec : ∀ { P xs } → SRl P xs → Dec ( Σ[ i ∈ ℕ ] ( i ∈l xs × P i ) )
sr→dec (found {i = i} i∈ p) = yes ( i , ( i∈ , p ) )
sr→dec (none ¬q)            = no ¬q
```

## 2. The window relation and the gap bridge

```agda
-- Purpose: the cross-family window: some length a of r₁ and b of r₂
--   with b ≤ a < b + k. The gap of a witness pair is below k.
-- Used by: win-lb?, win-rb? (§3), the min-diff scan (§4).
Window : ( r₁ r₂ : RE ) → ( k : ℕ ) → Set
Window r₁ r₂ k = Σ[ a ∈ ℕ ] Σ[ b ∈ ℕ ]
  ( At r₁ a × At r₂ b × b Nat.≤ a × a Nat.< b Nat.+ k )

-- windows are monotone in k.
-- Used by: win-↑ⁿ.
win-step′ : ∀ { r₁ r₂ k } → Window r₁ r₂ k → Window r₁ r₂ ( suc k )
win-step′ {r₁} {r₂} {k} ( a , ( b , ( A₁ , ( A₂ , ( b≤a , a<bk ) ) ) ) )
  = a , ( b , ( A₁ , ( A₂ , ( b≤a , step ) ) ) )
  where
  step : a Nat.< b Nat.+ suc k
  step = subst ( a Nat.<_ ) (sym (+-suc b k))
           (<-≤-trans a<bk (n≤1+n (b Nat.+ k)))

-- k ≤ k′ lifting: iterate the step (k + (k′ ∸ k) ≡ k′ when k ≤ k′).
-- Used by: Pair₂? (a pair's own window lifted to the scan bound).
win-↑ⁿ : ∀ { r₁ r₂ k k′ } → k Nat.≤ k′ → Window r₁ r₂ k → Window r₁ r₂ k′
win-↑ⁿ {r₁} {r₂} {k} {k′} k≤k′ w
  = subst (Window r₁ r₂) (m+[n∸m]≡n k≤k′) (win-↑ⁿ-iterate (k′ Nat.∸ k) w)
  where
  win-↑ⁿ-iterate : ( n : ℕ ) → Window r₁ r₂ k → Window r₁ r₂ (k Nat.+ n)
  win-↑ⁿ-iterate zero    w = subst (Window r₁ r₂) (sym (+-identityʳ k)) w
  win-↑ⁿ-iterate (suc n) w
    = subst (Window r₁ r₂) (sym (+-suc k n)) (win-step′ (win-↑ⁿ-iterate n w))

-- Purpose: cross PAIRS of trees with the length side valid: exactly
--   the NRP cross pairs of a + node after erasing the (unguarded!)
--   derivation field, and exactly the witnesses whose gap feeds MGP.
-- Used by: gapped, win-of-pair, min-diff statements (§4).
Pair₂ : ( r₁ r₂ : RE ) → Set
Pair₂ r₁ r₂ = Σ[ u ∈ U r₁ ] Σ[ v ∈ U r₂ ]
  ( lenU {r₂} v Nat.≤ lenU {r₁} u )

-- the gap of such a pair (the number the window questions minimize).
gapped : ∀ { r₁ r₂ } → Pair₂ r₁ r₂ → ℕ
gapped {r₁} {r₂} ( u , ( v , _ ) ) = lenU {r₁} u Nat.∸ lenU {r₂} v

-- bridge: every pair is a window at its own gap (the a < b + suc ∸
--   step is the m+[n∸m]≡n cancellation, valid because b ≤ a).
-- Used by: md-lb?, md-rb? (minimality transfer to pairs).
win-of-pair : ∀ { r₁ r₂ } → ( p : Pair₂ r₁ r₂ )
  → Window r₁ r₂ ( suc ( gapped p ) )
win-of-pair {r₁} {r₂} ( u , ( v , le ) )
  = lenU u , ( lenU v , ( ( u , refl ) , ( ( v , refl ) , ( le , step ) ) ) )
  where
  step : lenU u Nat.< lenU v Nat.+ suc ( gapped ( u , ( v , le ) ) )
  step = subst₂ ( λ x y → x Nat.< y )
           (m+[n∸m]≡n le) (sym (+-suc (lenU v) (gapped ( u , ( v , le ) ))))
           (n<1+n (lenU v Nat.+ gapped ( u , ( v , le ) )))
```

## 3. The window decision at a bounded side

The window ITSELF bounds its witnesses: at a bounded left side
`b ≤ a ≤ jl`; at a bounded right side `a < b + k ≤ js + k`. So the
`upto` scans below are complete — no arithmetic on the OTHER
(unbounded) side is needed. `at-dec` decides every atom.

```agda
-- outer predicate for the left-bounded scan: a window AT this a.
outer-lb? : ( r₁ r₂ : RE ) ( k a : ℕ )
  → Dec ( At r₁ a
          × Σ[ b ∈ ℕ ] ( b ∈l upto a × ( At r₂ b × a Nat.< b Nat.+ k ) ) )
outer-lb? r₁ r₂ k a = dec-× (at-dec r₁ a) (sr→dec (srch-list (upto a) inner))
  where
  inner : ( b : ℕ ) → Dec ( At r₂ b × a Nat.< b Nat.+ k )
  inner b = dec-× (at-dec r₂ b) (a <? (b Nat.+ k))

-- Purpose: the window decided, given a MaxLen bound on the LEFT side.
-- Used by: minDiff-lb?, the + composition of MGP (next module).
win-lb? : ∀ { r₁ r₂ k jl } → ( m₁ : MaxLen r₁ jl ) → Dec ( Window r₁ r₂ k )
win-lb? {r₁} {r₂} {k} {jl} m₁ with srch-list (upto jl) (outer-lb? r₁ r₂ k)
... | found {i = a} a∈ ( A₁ , ( b , ( b∈ , ( A₂ , lt ) ) ) )
    = yes ( a , ( b , ( A₁ , ( A₂ , ( ∈l-upto≤ b∈ , lt ) ) ) ) )
... | none ¬q = no (λ { ( a , ( b , ( A₁ , ( A₂ , ( b≤a , lt ) ) ) ) ) →
    ¬q (a , ( ∈-upto (a≤jl A₁) , ( A₁ , ( b , ( ∈-upto b≤a , ( A₂ , lt ) ) ) ) ) ) })
  where
  a≤jl : ∀ { a } → At r₁ a → a Nat.≤ jl
  a≤jl {a} ( u , eqa ) = subst ( λ z → z Nat.≤ jl ) eqa (len-MaxLen m₁ u)

-- outer predicate for the right-bounded scan: a window AT this a
--   (a itself is bounded by js + k through the window).
outer-rb? : ( r₁ r₂ : RE ) ( k js a : ℕ )
  → Dec ( At r₁ a
          × Σ[ b ∈ ℕ ] ( b ∈l upto js
             × ( b Nat.≤ a × At r₂ b × a Nat.< b Nat.+ k ) ) )
outer-rb? r₁ r₂ k js a =
  dec-× (at-dec r₁ a) (sr→dec (srch-list (upto js) inner))
  where
  inner : ( b : ℕ ) → Dec ( b Nat.≤ a × At r₂ b × a Nat.< b Nat.+ k )
  inner b = dec-× (b ≤? a) (dec-× (at-dec r₂ b) (a <? (b Nat.+ k)))

-- Purpose: the window decided, given a MaxLen bound on the RIGHT side
--   (the scan of a stops at js + k: the window gives the rest).
-- Used by: minDiff-rb? (§4), the ● residual at unbounded left sides.
win-rb? : ∀ { r₁ r₂ k js } → ( m₂ : MaxLen r₂ js ) → Dec ( Window r₁ r₂ k )
win-rb? {r₁} {r₂} {k} {js} m₂ with srch-list (upto (js Nat.+ k)) (outer-rb? r₁ r₂ k js)
... | found {i = a} a∈ ( A₁ , ( b , ( b∈ , ( b≤a , ( A₂ , lt ) ) ) ) )
    = yes ( a , ( b , ( A₁ , ( A₂ , ( b≤a , lt ) ) ) ) )
... | none ¬q = no (λ { ( a , ( b , ( A₁ , ( A₂ , ( b≤a , lt ) ) ) ) ) →
    ¬q (a , ( ∈-upto (a≤js+k A₁ A₂ lt) , ( A₁ , ( b , ( ∈-upto (b≤js A₂) , ( b≤a , ( A₂ , lt ) ) ) ) ) ) ) })  where
  b≤js : ∀ { b } → At r₂ b → b Nat.≤ js
  b≤js {b} ( u , eqb ) = subst ( λ z → z Nat.≤ js ) eqb (len-MaxLen m₂ u)
  a≤js+k : ∀ { a b } → At r₁ a → At r₂ b → a Nat.< b Nat.+ k → a Nat.≤ js Nat.+ k
  a≤js+k {a} {b} A₁ A₂ lt = <⇒≤ (<-≤-trans lt (+-monoˡ-≤ k (b≤js A₂)))

-- bridge in the other direction: a window at suc j yields a valid
--   cross pair whose gap is at most j (the At components supply the
--   trees; the length side comes from b ≤ a transported).
-- Used by: Pair₂?, the min-diff scan (§4).
pair-of-win : ∀ { r₁ r₂ j } → Window r₁ r₂ (suc j)
  → Σ[ p ∈ Pair₂ r₁ r₂ ] gapped p Nat.≤ j
pair-of-win {r₁} {r₂} {j} ( a , ( b , ( A₁ , ( A₂ , ( b≤a , lt ) ) ) ) )
  = ( u , ( v , le′ ) ) , gapped≤j
  where
  uu : Σ[ u ∈ U r₁ ] (lenU {r₁} u ≡ a)
  vv : Σ[ v ∈ U r₂ ] (lenU {r₂} v ≡ b)
  uu = A₁
  vv = A₂
  u : U r₁
  v : U r₂
  eqa : lenU {r₁} u ≡ a
  eqb : lenU {r₂} v ≡ b
  u = proj₁ uu
  eqa = proj₂ uu
  v = proj₁ vv
  eqb = proj₂ vv
  le′ : lenU {r₂} v Nat.≤ lenU {r₁} u
  le′ = subst₂ ( λ x y → y Nat.≤ x ) (sym eqa) (sym eqb) b≤a
  -- the window a < b + suc j is the same as a ≤ b + j.
  a≤b+j : a Nat.≤ b Nat.+ j
  a≤b+j = ≤-pred (subst ( suc a Nat.≤_ ) (+-suc b j) lt)
  gapped≤j : gapped ( u , ( v , le′ ) ) Nat.≤ j
  gapped≤j =
    subst ( λ z → z Nat.≤ j ) (sym (cong₂ _∸_ eqa eqb))
      (≤-trans (∸-mono a≤b+j (≤-refl {b}))
         (subst ( λ w → w Nat.≤ j ) (sym (m+n∸m≡n b j)) (≤-refl {j})))

-- Purpose: cross pairs with the length side valid, DECIDED at a
--   bounded left side. At a + node these are EXACTLY the NRP cross
--   pairs (choice-lr carries no hypothesis, so only the length side
--   decides them).
-- Used by: the + composition of MGP (next module).
Pair₂? : ∀ { r₁ r₂ jl } → ( m₁ : MaxLen r₁ jl ) → Dec ( Pair₂ r₁ r₂ )
Pair₂? {r₁} {r₂} {jl} m₁ with win-lb? {r₁} {r₂} {k = suc jl} m₁
... | yes w = yes (proj₁ (pair-of-win w))
... | no ¬q = no (λ { ( u , ( v , le ) ) →
    ¬q (win-↑ⁿ (s≤s (≤-trans (m∸n≤m (lenU u) (lenU v)) (len-MaxLen m₁ u)))
           (win-of-pair ( u , ( v , le )))) })
```

## 4. The minimum gap over the scan range

The minimal-gap question `min { |u| ∸ |v| : pair }` is the same
`upto` scan, this time run through MinGap's `srch`: its `found`
carries the minimality FUNCTION over the list (the `best` field), so
the winner is minimal AMONG THE RANGE by construction, and the
pair-level minimality is transported through `win-of-pair` (every
pair is a window at its own gap). At a left bound `jl` the range
`g ≤ jl` is unrestricted — every gap is at most `jl`
(`m∸n≤m`) — so the verdict is the full min-gap answer; at a right
bound the scan parameter K must be supplied and minimality is only
claimed for gaps within K.

```agda
-- Purpose: the minimum-gap datum over pairs of r₁,r₂: a gap bound g
--   realised by a window at suc g, minimal among all PAIRS whose gap
--   is within the scan range.
-- Used by: minDiff?, the + composition of MGP (next module).
MinD : ( r₁ r₂ : RE ) → ( K : ℕ ) → Set
MinD r₁ r₂ K = Σ[ g ∈ ℕ ]
  ( g Nat.≤ K
  × Window r₁ r₂ (suc g)
  × ( ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → g Nat.≤ gapped p ) )

-- MinGap's SR carries minimality over MinGap's own _∈l_ (same shape
--   as LenSearch's, different datatype): two structural casts.
-- Used by: minDiff?.
∈l-cast# : ∀ { i : ℕ } { xs : List ℕ } → i MinGap.∈l xs → i ∈l xs
∈l-cast# MinGap.∈l-ˡ = ∈l-ˡ
∈l-cast# (MinGap.∈l-ʳ m) = ∈l-ʳ (∈l-cast# m)

∈l-cast : ∀ { i : ℕ } { xs : List ℕ } → i ∈l xs → i MinGap.∈l xs
∈l-cast ∈l-ˡ = MinGap.∈l-ˡ
∈l-cast (∈l-ʳ m) = MinGap.∈l-ʳ (∈l-cast m)

-- the scan, generic in the window decision (any exact w? will do).
-- Used by: minDiff-lb?, minDiff-rb?.
minDiff? : ∀ { r₁ r₂ } → ( w? : ( k : ℕ ) → Dec ( Window r₁ r₂ k ) )
  → ( K : ℕ ) → Dec ( MinD r₁ r₂ K )
minDiff? {r₁} {r₂} w? K with srch ℕ (λ d → d) (λ d → Window r₁ r₂ (suc d))
  (λ d → w? (suc d)) (upto K)
... | MinGap.found g g∈ W best
    = yes ( g , ( ∈l-upto≤ (∈l-cast# g∈)
        , ( W , ( λ p p≤K → best (gapped p) (∈l-cast (∈-upto p≤K))
                                       (win-of-pair p) ) ) ) )
... | MinGap.none noq
    = no (λ { ( g , ( g≤K , ( W , _ ) ) ) → noq g (∈l-cast (∈-upto g≤K)) W })

-- Purpose: the same scan in the verdict form the + COMPOSITION needs:
--   either the MinD record, or the exact statement that no pair of
--   either list reaches the scan bound (the none-evidence re-applied
--   through win-of-pair — the MinD negation alone carries no
--   pair-level fact).
-- Used by: minDiff⊎-lb?, minDiff⊎-rb?, SumCompose.
minDiff⊎? : ∀ { r₁ r₂ } → ( w? : ( k : ℕ ) → Dec ( Window r₁ r₂ k ) )
  → ( K : ℕ )
  → MinD r₁ r₂ K
  ⊎ ( ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → ⊥ )
minDiff⊎? {r₁} {r₂} w? K with srch ℕ (λ d → d) (λ d → Window r₁ r₂ (suc d))
  (λ d → w? (suc d)) (upto K)
... | MinGap.found g g∈ W best
    = inj₁ ( g , ( ∈l-upto≤ (∈l-cast# g∈)
        , ( W , ( λ p p≤K → best (gapped p) (∈l-cast (∈-upto p≤K))
                                       (win-of-pair p) ) ) ) )
... | MinGap.none noq
    = inj₂ (λ p p≤K → noq (gapped p) (∈l-cast (∈-upto p≤K)) (win-of-pair p))

-- the bounded-side wrappers, as for minDiff?.
-- Used by: SumCompose.
minDiff⊎-lb? : ∀ { r₁ r₂ jl } → ( m₁ : MaxLen r₁ jl )
  → MinD r₁ r₂ jl
  ⊎ ( ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ jl → ⊥ )
minDiff⊎-lb? {r₁} {r₂} {jl} m₁
  = minDiff⊎? {r₁} {r₂} (λ k → win-lb? {r₁} {r₂} {k = k} m₁) jl

minDiff⊎-rb? : ∀ { r₁ r₂ js } → ( m₂ : MaxLen r₂ js ) → ( K : ℕ )
  → MinD r₁ r₂ K
  ⊎ ( ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → ⊥ )
minDiff⊎-rb? {r₁} {r₂} {js} m₂ K
  = minDiff⊎? {r₁} {r₂} (λ k → win-rb? {r₁} {r₂} {k = k} m₂) K

-- Purpose: the full min-gap decision when the LEFT side is bounded:
--   every pair gap is at most jl, so the range clause is unrestricted.
-- Used by: the + composition of MGP (next module), the §5 checks.
minDiff-lb? : ∀ { r₁ r₂ jl } → ( m₁ : MaxLen r₁ jl )
  → Dec ( MinD r₁ r₂ jl )
minDiff-lb? {r₁} {r₂} {jl} m₁
  = minDiff? {r₁} {r₂} (λ k → win-lb? {r₁} {r₂} {k = k} m₁) jl

-- Purpose: the min-gap decision up to a GIVEN bound K when the RIGHT
--   side is bounded (left gaps are unbounded there, K must be stated).
-- Used by: the ● residual at unbounded left sides (next module).
minDiff-rb? : ∀ { r₁ r₂ js } → ( m₂ : MaxLen r₂ js ) → ( K : ℕ )
  → Dec ( MinD r₁ r₂ K )
minDiff-rb? {r₁} {r₂} {js} m₂ K
  = minDiff? {r₁} {r₂} (λ k → win-rb? {r₁} {r₂} {k = k} m₂) K
```

### Both sides unbounded: the cross family is realized, and bounds its own scan

```agda
-- Purpose: at two UNBOUNDED sides the cross family is NEVER empty, and
--   the witness is EFFECTIVE: the right pump at i = 0 has length o₂,
--   the left pump at i = o₂ has length o₁ + p₁·o₂ ≥ o₂ (p₁ ≥ 1).
--   Note what this buys for the min-gap question: a MinD claim at K is
--   minimal among ALL pairs whose gap is ≤ K, so ANY realised pair
--   (gap G) makes the scan at K = G exact — the true minimum is at
--   most G and is therefore inside the range. What stays open is the
--   scan's own hypothesis w? : Dec (Window r₁ r₂ k), which needs a
--   bounded search over BOTH length sets.
-- Used by: the §4 check, the open item of §6.
pair₂-uu : ∀ { r₁ r₂ } → ( h₁ : StarBound.Unbounded r₁ ) ( h₂ : StarBound.Unbounded r₂ )
  → Pair₂ r₁ r₂
pair₂-uu {r₁} {r₂} h₁ h₂
  = let p₁ , ( o₁ , ( h≥₁ , eq₁ ) ) = StarBound.pump r₁ h₁
        p₂ , ( o₂ , ( _    , eq₂ ) ) = StarBound.pump r₂ h₂
        u = StarBound.pumpTree r₁ h₁ o₂
        v = StarBound.pumpTree r₂ h₂ zero
        eqv : lenU v ≡ o₂
        eqv = trans (eq₂ zero)
                (trans (cong (o₂ Nat.+_) (*-zeroʳ p₂)) (+-identityʳ o₂))
        eqU : lenU u ≡ o₁ Nat.+ (p₁ Nat.* o₂)
        eqU = eq₁ o₂
        step : suc zero Nat.* o₂ Nat.≤ o₁ Nat.+ (p₁ Nat.* o₂)
        step = ≤-trans (*-monoˡ-≤ o₂ h≥₁) (m≤n+m (p₁ Nat.* o₂) o₁)
        core : o₂ Nat.≤ o₁ Nat.+ (p₁ Nat.* o₂)
        core = subst (λ z → z Nat.≤ (o₁ Nat.+ (p₁ Nat.* o₂)))
                 (*-identityˡ o₂) step
    in u , ( v , subst₂ _≤_ (sym eqv) (sym eqU) core )
```

```agda
-- the witness computes (StarBound's pump data at locations 300–304):
-- left = (b●b)★ has pump (p = 2, o = 0), right = (b●b)★ ● b has pump
-- (p = 2, o = 1): the pair is (a 2-letter tree , a 1-letter tree),
-- gap 2 ∸ 1 = 1 — a realised bound for the min-gap scan of §4.
gap-uu : gapped ( pair₂-uu { r₁ = StarBound.star-b2b }
                       { r₂ = StarBound.star-●-b1 }
                       StarBound.u-⋆ StarBound.u-●-b1 )
  ≡ suc zero
gap-uu = refl
```

## 5. Machine checks: windows between a bounded regex and a star

`b2b` (StarBound §9) has exactly one tree, of length 2; its star
`b2b★#` here is a DIFFERENT regex (fresh location 210 — MinGap §6's
star of `b2b` sits at 145) whose tree lengths are exactly
{0, 2, 4, …}. The windows of the pair are then decidable by hand —
and every hand verdict is confirmed by the scan:

| check | verdict | by hand |
|---|---|---|
| `Window b2b b2b★# 0` | no | `b ≤ a < b` is impossible |
| `Window b2b b2b★# 1` | yes | `a = 2` (the b2b tree), `b = 2` (one body) |
| `Window b2b★# b2b 1` | yes | same pair, decided from the RIGHT bound |
| `Pair₂ b2b b2b★#` | yes | the empty star-forest has length 0 ≤ 2 |
| `Pair₂ c1 b2b` | no | the only c1-tree has length 1 < 2 |
| min-gap over `b2b × b2b★#` | yes (g = 0) | the gap-0 pair above is minimal |
| min-gap over `b2b★# × b2b`, `K = 3` | yes (g = 0) | same pair, right-bound scan |
| min-gap over `b2b × b4` | no | b4-lengths are 4+, left has only 2 |

```agda
-- the demonstration: windows across a star, decided exactly because
--   ONE side is bounded (the scan range comes from the window itself,
--   see §3). Fresh locations 210-212 (MinGap uses 145-154).
nε-b2b# : ε∉ b2b
nε-b2b# = ε∉fst ε∉$

b2b★# : RE
b2b★# = b2b * nε-b2b# ` 210

ml-2b : MaxLen b2b 2
ml-2b = ml-● ml-$ ml-$

c1 : RE
c1 = $ 'c' ` 211

ml-1c : MaxLen c1 1
ml-1c = ml-$

-- the impossible window: no pair of lengths satisfies b ≤ a < b.
win0-no : is-no (win-lb? {b2b} {b2b★#} {0} ml-2b)
win0-no = tt

-- the gap-0 pair (two-tree vs one body): a window at suc 0 = 1.
win1-yes : is-yes (win-lb? {b2b} {b2b★#} {1} ml-2b)
win1-yes = tt

-- the same window decided from the RIGHT bound (b2b★ unbounded, b2b
--   bounded: the a-scan stops at js + k).
win1-rb : is-yes (win-rb? {b2b★#} {b2b} {1} ml-2b)
win1-rb = tt

-- cross pairs exist (b2b★ has the empty forest), decided at the left
--   bound through the bridge.
p2-yes : is-yes (Pair₂? {b2b} {b2b★#} ml-2b)
p2-yes = tt

-- but no cross pair at c1 beats… none: c1 is bounded, its only tree
--   is length 1, and PAIR₂ asks |v| ≤ 1 for v of b2b — b2b has one
--   tree of length 2. (The reverse order IS a pair, see p2 above.)
p2-no : is-no (Pair₂? {c1} {b2b} ml-1c)
p2-no = tt

-- the minimum gap over b2b × b2b★: found (gap 0: the b2b tree next
--   to a one-body star tree; minimality by construction of the scan).
md-yes : is-yes (minDiff-lb? {b2b} {b2b★#} ml-2b)
md-yes = tt

-- the same minimum gap decided from the RIGHT bound, stated bound 3:
--   found at once (g = 0: the star tree beside the b2b tree, a = b).
md-rb : is-yes (minDiff-rb? {b2b★#} {b2b} ml-2b 3)
md-rb = tt

-- the b2b × (b2b ● b2b) window: right lengths start at 4 > 2 = the
--   only left length; no pair exists, so the min-diff scan says no.
b4 : RE
b4 = b2b ● b2b ` 212

md-no : is-no (minDiff-lb? {b2b} {b4} ml-2b)
md-no = tt
```

## 6. Status

Closed here:

* `Window r₁ r₂ k` — the cross-family length question — is decided
  EXACTLY whenever either side carries a `MaxLen` witness (`win-lb?`,
  `win-rb?`). No period arithmetic: the window `b ≤ a < b + k` bounds
  its own witnesses at a bounded side (`b ≤ a ≤ jl` at the left,
  `a < b + k ≤ js + k` at the right), and `at-dec` (LenSearch §5)
  decides every atom; the `none` evidence of the scan IS the no-verdict
  via the bridges `win-of-pair` / `pair-of-win`;
* `Pair₂ r₁ r₂` — the `choice-lr` cross pairs of a `+` node after
  erasing the (unguarded) derivation field — is DECIDED at a bounded
  left side (`Pair₂?`);
* the MINIMUM GAP over the pair set is decided at a bounded left side
  (`minDiff-lb?`): every gap is at most `jl` (`m∸n≤m`), so the scan
  range `upto jl` is the full answer, and the minimality comes from
  MinGap's `srch` (its `found` carries the minimality function)
  transported to pairs through `win-of-pair`. At a right bound the
  bound `K` must be stated (`minDiff-rb?`), since left gaps are then
  unbounded;
* §5 evaluates all of this against hand-verified verdicts on
  `b2b` × `b2b★#` (gap 0 exists: the b2b tree beside a one-body star
  tree), `c1` × `b2b` (no pair), `b2b` × `b4` (no pair: the right
  lengths start above the single left length);
* at TWO unbounded sides the cross family is REALISED (`pair₂-uu`, §4):
  the right pump at `i = 0` and the left pump at `i = o₂` form a pair,
  and the §4 check reads its gap back (`1` for `(b●b)★` against
  `(b●b)★ ● b`). The gap of a realised pair is a legal scan bound for
  `MinD`, so the minimum-gap question at such a node is reduced to the
  window hypothesis, NOT to a missing witness bound.

Open (the remaining piece of MinGap §7 item 1):

* windows with BOTH sides unbounded: neither scan range is bounded by
  the window. What the growth/period ingredient now supplies (StarBound
  §8 `pump`/`pump`, used by `pair₂-uu` above) is the WITNESS half: the
  cross family of such a `+` node is realised effectively, and its gap
  is a legal scan bound `K` — a `MinD r₁ r₂ K` claim is minimal among
  all pairs with gap ≤ K, so a realised pair of gap G makes the scan at
  K = G return the exact minimum. What is still missing is the scan's
  OWN hypothesis `w? : Dec (Window r₁ r₂ k)`: at two unbounded sides
  neither length range is bounded, and a bounded search needs a bound
  that works for EVERY window (the semilinear length sets: a star body
  generates the whole additive monoid of its word lengths, one pump
  progression is only a subset of it);
* consuming these decisions: `Pair₂?` and `minDiff-lb?` feed the
  `choice-lr` cross families of `+` directly (the derivation there is
  free), and the `seq₂` families of `●` after re-labelling, but the
  COMPOSITION — comparing cross minima against the children's own
  minima to build `MGP`/`DGP` at the node — is the next module.


