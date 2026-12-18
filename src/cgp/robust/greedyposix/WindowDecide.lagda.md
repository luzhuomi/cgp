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
open Nat using (ℕ; _≤_; _∸_; suc; zero; s≤s)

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
open Empty using (⊥)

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
-- Used by: minDiff-ub-go (Semilinear §8 — a pair's own window lifted to
--   the scan bound). The wrapper `Pair₂?` that called this here was
--   deleted by (134) as a dead chain.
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
-- Used by: minDiff⊎? (both verdicts, this module) and minDiff-ub-go
--   (Semilinear §8, the form the `+` composition of MGP reads). The
--   wrappers `md-lb?`/`md-rb?` once named here were deleted by (134);
--   the bounded-side wrappers of this scan are `minDiff⊎-lb?`/`-rb?`.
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
-- Used by: minDiff⊎-lb? (this module), whose result the `+` composition
--   of MGP reads through SumCompose.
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
-- Used by: minDiff⊎-rb? (§4) and MinD; through them the compositions in
--   SumCompose. The wrapper `minDiff-rb?` was deleted by (134).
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
-- Used by: the min-diff scan (§4) and md-cand (SumCompose §6). The
--   wrapper `Pair₂?` was deleted by (134).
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
-- Used by: minDiff⊎?/minDiff⊎-lb?/minDiff⊎-rb? (this module),
--   md-lower/md-cand/mgp-3f (SumCompose), minDiff-ub-go (Semilinear).
MinD : ( r₁ r₂ : RE ) → ( K : ℕ ) → Set
MinD r₁ r₂ K = Σ[ g ∈ ℕ ]
  ( g Nat.≤ K
  × Window r₁ r₂ (suc g)
  × ( ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → g Nat.≤ gapped p ) )

-- MinGap's SR carries minimality over MinGap's own _∈l_ (same shape
--   as LenSearch's, different datatype): two structural casts.
-- Used by: minDiff⊎? (its `found` branch).
∈l-cast# : ∀ { i : ℕ } { xs : List ℕ } → i MinGap.∈l xs → i ∈l xs
∈l-cast# MinGap.∈l-ˡ = ∈l-ˡ
∈l-cast# (MinGap.∈l-ʳ m) = ∈l-ʳ (∈l-cast# m)

∈l-cast : ∀ { i : ℕ } { xs : List ℕ } → i ∈l xs → i MinGap.∈l xs
∈l-cast ∈l-ˡ = MinGap.∈l-ˡ
∈l-cast (∈l-ʳ m) = MinGap.∈l-ʳ (∈l-cast m)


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

-- the bounded-side wrappers of the same scan.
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


```

### Both sides unbounded: the cross family is realized, and bounds its own scan

```agda
```

```agda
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



c1 : RE
c1 = $ 'c' ` 211









-- the b2b × (b2b ● b2b) window: right lengths start at 4 > 2 = the
--   only left length; no pair exists, so the min-diff scan says no.
b4 : RE
b4 = b2b ● b2b ` 212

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
  left side, through `win-lb?` and `win-of-pair` (every pair is a window
  at its own gap) — the wrapper `Pair₂?` that used to state this was
  deleted by (134) as a dead chain;
* the MINIMUM GAP over the pair set is decided at a bounded left side
  (`minDiff⊎-lb?`): every gap is at most `jl` (`m∸n≤m`), so the scan
  range `upto jl` is the full answer, and the minimality comes from
  MinGap's `srch` (its `found` carries the minimality function)
  transported to pairs through `win-of-pair`. At a right bound the
  bound `K` must be stated (`minDiff⊎-rb?`), since left gaps are then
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
* consuming these decisions: `minDiff⊎-lb?`/`minDiff⊎-rb?` feed the
  `choice-lr` cross families of `+` directly (the derivation there is
  free), and the `seq₂` families of `●` after re-labelling, but the
  COMPOSITION — comparing cross minima against the children's own
  minima to build `MGP`/`DGP` at the node — is the next module.


