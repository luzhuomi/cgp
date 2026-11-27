# MonSearchOOM: a minimal reproduction of the 61 GB check-time explosion

Standalone: it imports nothing from `cgp`, so it can be shipped as a
reproduction. It reproduces the memory explosion measured in
`cgp/robust/greedyposix` — peak RSS 61 GB, process killed (the
`Semilinear` §6 note, commit `021865d`).

**The pattern.** Agda NORMALISES a `Dec` search while type-checking a
`refl` check against the value it computes, so the peak memory is set
by the SHAPE of the search tree, not by the size of the answer. Two
shapes multiply that tree, and both were in the original engine:

* `GAS` (the original `mon` search, `c4b07ce`): `MonF A ℓ m` = "a sum
  of AT MOST `ℓ` elements". The `inj₁` branch spends one unit of gas
  WITHOUT consuming a summand, so the same target `m` is re-searched at
  every gas level `ℓ`.
* `TEST-LAST` (the original `⊕` search): membership of `A ⊕ B` recurses
  on both sides for EVERY pair `( p , q )` in `( m + 1 )²` and only
  then tests `p + q ≟ m`, so the whole square is explored.

The current engine (`021865d`) removes both: the target IS the fuel (a
positive summand `suc h` is peeled off and the recursion runs on the
strictly smaller remainder `m ∸ h`, so the tree is exactly the
compositions the body accepts), and at `⊕` the sum test runs FIRST, so
only the pairs that add up recurse.

Both engines decide the SAME predicate and the four checks state the
SAME value; only the search shape differs. Measured (§4 and
`README.md`): neither shape alone is expensive here — the gas search by
itself is pruned by the body's own test — but the two TOGETHER (a sum
of two stars, the shape the window scan of `Semilinear` §8 runs) grow
about ×6 in peak RSS per +2 of the target: 9.7 GB at 18, 36 GB at 20,
against a flat 0.34 GB for the current engine.

**Run and measure** from the repository root:
`agda -i memexp memexp/MonSearchOOM.lagda.md`, and
`/usr/bin/time -v agda -i memexp memexp/MonSearchOOM.lagda.md` for the
peak RSS. `N` is the target of the checks.

```agda
module MonSearchOOM where

open import Data.Nat
  using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; _≟_; s≤s; z≤n)
open import Data.Nat.Properties
  using (m≤m+n; m≤n+m; n≤1+n; ≤-refl; ≤-trans; ≤-pred; m∸n≤m; m+n∸m≡n;
         m+[n∸m]≡n)
open import Data.List using (List; []; _∷_; length)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product
  using (Σ; _×_; _,_; proj₁; proj₂; Σ-syntax)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (Bool; true; false)
```

## 1. The language and the scan helpers

```agda
data SL : Set where
  pt  : ( k : ℕ ) → SL
  _⊕_ : ( A B : SL ) → SL
  mon : ( A : SL ) → SL

data AllP ( P : ℕ → Set ) : List ℕ → Set where
  []  : AllP P []
  _∷_ : ∀ { x xs } → P x → AllP P xs → AllP P ( x ∷ xs )

data Tot : List ℕ → ℕ → Set where
  nil  : Tot [] zero
  cons : ∀ { x xs m } → Tot xs m → Tot ( x ∷ xs ) ( x + m )

Sem : SL → ℕ → Set
Sem ( pt k )  m = k ≡ m
Sem ( A ⊕ B ) m = Σ[ p ∈ ℕ ] Σ[ q ∈ ℕ ] ( Sem A p × Sem B q × ( p + q ≡ m ) )
Sem ( mon A ) m = Σ[ xs ∈ List ℕ ] ( AllP (Sem A) xs × Tot xs m )

-- candidate ranges: upto n = 0 .. n, first hit wins
data _∈l_ : ( i : ℕ ) → ( xs : List ℕ ) → Set where
  ∈l-ˡ : ∀ { x xs } → x ∈l ( x ∷ xs )
  ∈l-ʳ : ∀ { y x xs } → x ∈l xs → x ∈l ( y ∷ xs )

upto : ( n : ℕ ) → List ℕ
upto zero      = zero ∷ []
upto ( suc n ) = suc n ∷ upto n

-- i ≤ n with i ≠ n forces suc i ≤ n
≤-sep : ∀ { i n } → i ≤ n → ¬ ( i ≡ n ) → suc i ≤ n
≤-sep {zero} {zero}   z≤n       ¬e = ⊥-elim ( ¬e refl )
≤-sep {zero} {suc n}  z≤n       ¬e = s≤s z≤n
≤-sep {suc i} {suc n} (s≤s i≤n) ¬e = s≤s ( ≤-sep i≤n ( λ e → ¬e ( cong suc e ) ) )

∈l[] : ∀ { i } → ¬ ( i ∈l [] )
∈l[] ()

∈-upto : ∀ { i n } → i ≤ n → i ∈l upto n
∈-upto {n = zero}        z≤n              = ∈l-ˡ
∈-upto {i = zero} {suc n} z≤n             = ∈l-ʳ (∈-upto {i = zero} {n} z≤n)
∈-upto {i = suc i} {suc n} (s≤s i≤n) with i ≟ n
... | yes refl = ∈l-ˡ
... | no ¬i≡n  = ∈l-ʳ (∈-upto (≤-sep i≤n ¬i≡n))

∈l-upto≤ : ∀ { i n } → i ∈l upto n → i ≤ n
∈l-upto≤ {n = zero}  ∈l-ˡ        = z≤n
∈l-upto≤ {n = suc n} ∈l-ˡ        = ≤-refl
∈l-upto≤ {n = suc n} (∈l-ʳ i∈l)  = ≤-trans (∈l-upto≤ i∈l) (n≤1+n n)

data SRl ( P : ℕ → Set ) : ( xs : List ℕ ) → Set where
  found : ∀ { xs : List ℕ } { i : ℕ } → i ∈l xs → P i → SRl P xs
  none  : ∀ { xs : List ℕ } → ¬ ( Σ[ i ∈ ℕ ] ( i ∈l xs × P i ) ) → SRl P xs

srch-list : { P : ℕ → Set } → ( xs : List ℕ )
  → ( P? : ( i : ℕ ) → Dec ( P i ) ) → SRl P xs
srch-list [] P? = none ( λ ( i , ( i∈[] , _ ) ) → ∈l[] i∈[] )
srch-list ( x ∷ xs ) P? with P? x
... | yes p = found ∈l-ˡ p
... | no ¬p with srch-list xs P?
...   | found i∈ p = found (∈l-ʳ i∈) p
...   | none ¬q    = none ( λ { ( i , ( ∈l-ˡ , p ) ) → ¬p p
                              ; ( i , ( ∈l-ʳ i∈ , p ) ) → ¬q ( i , ( i∈ , p ) ) } )

sr→dec : ∀ { P xs } → SRl P xs → Dec ( Σ[ i ∈ ℕ ] ( i ∈l xs × P i ) )
sr→dec (found {i = i} i∈ p) = yes ( i , ( i∈ , p ) )
sr→dec (none ¬q)            = no ¬q

dec-× : { P Q : Set } → Dec P → Dec Q → Dec ( P × Q )
dec-× (yes p) (yes q) = yes ( p , q )
dec-× (yes p) (no ¬q) = no ( λ ( _ , q ) → ¬q q )
dec-× (no ¬p) _       = no ( λ ( p , _ ) → ¬p p )

dec-→-bool : { P : Set } → Dec P → Bool
dec-→-bool (yes _) = true
dec-→-bool (no  _) = false
```

## 2. The GAS engine (the shape that exploded)

As in `c4b07ce`, with the regex machinery stripped away.

```agda
MonF : ( A : SL ) → ( ℓ m : ℕ ) → Set
MonF A zero      m = m ≡ zero
MonF A ( suc ℓ ) m = MonF A ℓ m
                   ⊎ Σ[ g ∈ ℕ ] ( g ≤ m × Sem A g × MonF A ℓ ( m ∸ g ) )

MonF-to-Sem : ( A : SL ) → ( ℓ m : ℕ ) → MonF A ℓ m → Sem ( mon A ) m
MonF-to-Sem A zero      m       eq
  = [] , ( [] , subst ( λ z → Tot [] z ) ( sym eq ) nil )
MonF-to-Sem A ( suc ℓ ) m       (inj₁ mf)      = MonF-to-Sem A ℓ m mf
MonF-to-Sem A ( suc ℓ ) m       (inj₂ ( g , ( le , ( p , mf ) ) ) )
    with MonF-to-Sem A ℓ ( m ∸ g ) mf
...   | ws , ( ap , tot )
    = ( g ∷ ws ) , ( p ∷ ap
                  , subst ( λ z → Tot ( g ∷ ws ) z ) ( m+[n∸m]≡n le ) ( cons tot ) )

MonF-exact : ( A : SL ) → ( xs : List ℕ ) → ( ap : AllP (Sem A) xs )
  → ∀ { m } → ( tot : Tot xs m ) → MonF A ( length xs ) m
MonF-exact A []        []                nil                 = refl
MonF-exact A ( x ∷ xs ) ( p ∷ ap )  (cons {m = n} tot)
  = inj₂ ( x , ( m≤m+n x n
               , ( p , subst ( MonF A ( length xs ) ) ( sym ( m+n∸m≡n x n ) )
                       ( MonF-exact A xs ap tot ) ) ) )

MonF-trim : ( A : SL ) → ( xs : List ℕ ) → ( ap : AllP (Sem A) xs )
  → ∀ { m } → ( tot : Tot xs m )
  → Σ[ ys ∈ List ℕ ] ( AllP (Sem A) ys × Tot ys m × length ys ≤ m )
MonF-trim A []         []           nil           = [] , ( [] , nil , z≤n )
MonF-trim A ( zero ∷ xs )  ( _ ∷ ap )  ( cons tot )
    with MonF-trim A xs ap tot
...   | ys , ( ap′ , tot′ , len ) = ys , ( ap′ , tot′ , len )
MonF-trim A ( suc x ∷ xs )  ( p ∷ ap )  ( cons {m = n} tot )
    with MonF-trim A xs ap tot
...   | ys , ( ap′ , tot′ , len )
    = ( suc x ∷ ys ) , ( p ∷ ap′ , cons tot′
                       , ≤-trans ( s≤s len ) ( s≤s ( m≤n+m n x ) ) )

MonF-dec : ( A : SL ) → ( ℓ m : ℕ ) → ( ( g : ℕ ) → Dec ( Sem A g ) )
  → Dec ( MonF A ℓ m )
MonF-dec A zero      m A? with m ≟ zero
...   | yes eq = yes eq
...   | no ¬eq = no ¬eq
MonF-dec A ( suc ℓ ) m A?
    with MonF-dec A ℓ m A?
       | srch-list ( upto m )
           ( λ g → dec-× ( A? g ) ( MonF-dec A ℓ ( m ∸ g ) A? ) )
...   | yes mf | _
    = yes ( inj₁ mf )
...   | no ¬mf | found {i = g} g∈ ( p , mf′ )
    = yes ( inj₂ ( g , ( ∈l-upto≤ g∈ , ( p , mf′ ) ) ) )
...   | no ¬mf | none ¬q
    = no ( λ { (inj₁ mf) → ¬mf mf
             ; (inj₂ (g , (le , (p , mf)))) → ¬q (g , (∈-upto le , (p , mf))) } )

Sem-dec-gas : ( A : SL ) → ( m : ℕ ) → Dec ( Sem A m )
Sem-dec-gas ( pt k )  m with k ≟ m
...   | yes eq = yes eq
...   | no ¬eq = no ¬eq
-- the sum test comes LAST: both recursive calls run for every pair
--   ( p , q ) in ( m + 1 )², whatever their sum is.
Sem-dec-gas ( A ⊕ B ) m with srch-list ( upto m )
    ( λ p → sr→dec ( srch-list ( upto m )
        ( λ q → dec-× ( Sem-dec-gas A p )
                  ( dec-× ( Sem-dec-gas B q ) ( ( p + q ) ≟ m ) ) ) ) )
...   | found {i = p} _ ( q , ( _ , ( pa , ( qb , eq ) ) ) )
    = yes ( p , ( q , ( pa , ( qb , eq ) ) ) )
...   | none ¬q = no ( λ { ( p , ( q , ( pa , ( qb , eq ) ) ) ) →
    ¬q ( p , ( ∈-upto ( subst ( p ≤_ ) eq ( m≤m+n p q ) )
       , ( q , ( ∈-upto ( subst ( q ≤_ ) eq ( m≤n+m q p ) )
                 , ( pa , ( qb , eq ) ) ) ) ) ) } )
-- the GAS scan: the level ℓ is tried for every ℓ ≤ m, and each level
--   re-searches the SAME target m.
Sem-dec-gas ( mon A ) m with m ≟ zero
...   | yes refl = yes ( [] , ( [] , nil ) )
...   | no ¬m0 with srch-list ( upto m )
      ( λ ℓ → MonF-dec A ℓ m ( Sem-dec-gas A ) )
...   | found {i = ℓ} ℓ∈ mf = yes ( MonF-to-Sem A ℓ m mf )
...   | none ¬q = no ( λ { ( xs , ( ap , tot ) ) →
      let ys , ( ap′ , tot′ , len ) = MonF-trim A xs ap tot
      in ¬q ( length ys , ( ∈-upto len , MonF-exact A ys ap′ tot′ ) ) } )
```

## 3. The TARGET engine (the shape that fits)

As in `Semilinear` §6 today: the target is the fuel, every branch
consumes the principal argument, and at `⊕` the sum test runs first.

```agda
Mon-head : ( A : SL ) → ( xs : List ℕ ) → ( ap : AllP (Sem A) xs )
  → ∀ { m } → ( tot : Tot xs m ) → ¬ ( m ≡ zero )
  → Σ[ g ∈ ℕ ] ( zero < g × Sem A g × Sem ( mon A ) ( m ∸ g ) × g ≤ m )
Mon-head A []           []          nil                  ¬m0
    = ⊥-elim ( ¬m0 refl )
Mon-head A ( zero ∷ xs )  ( _ ∷ ap )   ( cons tot )        ¬m0
    with Mon-head A xs ap tot ¬m0
...   | g , ( g>0 , ag , rest , g≤ ) = g , ( g>0 , ag , rest , g≤ )
Mon-head A ( suc x ∷ xs )  ( p ∷ ap )   ( cons {m = n} tot ) ¬m0
    = suc x , ( s≤s z≤n , p
              , subst ( Sem ( mon A ) ) ( sym ( m+n∸m≡n (suc x) n ) )
                      ( xs , ( ap , tot ) )
              , m≤m+n (suc x) n )

Mon-trim : ( A : SL ) → ( xs : List ℕ ) → ( ap : AllP (Sem A) xs )
  → ∀ { m } → ( tot : Tot xs m )
  → Σ[ ys ∈ List ℕ ] ( AllP (Sem A) ys × Tot ys m × length ys ≤ m )
Mon-trim A []          []           nil           = [] , ( [] , nil , z≤n )
Mon-trim A ( zero ∷ xs )  ( _ ∷ ap )  ( cons tot )
    with Mon-trim A xs ap tot
...   | ys , ( ap′ , tot′ , len ) = ys , ( ap′ , tot′ , len )
Mon-trim A ( suc x ∷ xs )  ( p ∷ ap )  ( cons {m = n} tot )
    with Mon-trim A xs ap tot
...   | ys , ( ap′ , tot′ , len )
    = ( suc x ∷ ys ) , ( p ∷ ap′ , cons tot′
                       , ≤-trans ( s≤s len ) ( s≤s ( m≤n+m n x ) ) )

≤-∸ˢ : ( m fuel h : ℕ ) → suc m ≤ suc fuel → m ∸ h ≤ fuel
≤-∸ˢ m fuel h prf = ≤-trans ( m∸n≤m m h ) ( ≤-pred prf )

Mon-complete : ( A : SL ) → ( m : ℕ )
  → ¬ ( Σ[ h ∈ ℕ ] ( h ∈l upto m × ( Sem A (suc h) × Sem ( mon A ) ( m ∸ h ) ) ) )
  → ( xs : List ℕ ) → ( ap : AllP (Sem A) xs ) → ( tot : Tot xs (suc m) )
  → ⊥
Mon-complete A m ¬q xs ap tot
    with Mon-head A xs ap tot ( λ ())
...   | zero  , ( () , _ , _ , _ )
...   | suc h , ( _ , ag , rest , g≤ )
    = ¬q ( h , ( ∈-upto ( ≤-pred g≤ ) , ( ag , rest ) ) )

Mon-dec : ( A : SL ) → ( fuel m : ℕ ) → m ≤ fuel
  → ( ( g : ℕ ) → Dec ( Sem A g ) ) → Dec ( Sem ( mon A ) m )
Mon-dec A zero      zero      _        A? = yes ( [] , ( [] , nil ) )
Mon-dec A zero      ( suc m ) ()       A?
Mon-dec A ( suc fuel ) zero   _        A? = yes ( [] , ( [] , nil ) )
Mon-dec A ( suc fuel ) ( suc m ) m≤1+fuel A?
    with srch-list ( upto m )
      ( λ h → dec-× ( A? (suc h) )
                 ( Mon-dec A fuel ( m ∸ h ) ( ≤-∸ˢ m fuel h m≤1+fuel ) A? ) )
...   | found {i = h} h∈ ( ag , ( xs , ( ap , tot ) ) )
    = yes ( ( suc h ∷ xs ) , ( ag ∷ ap
        , subst ( λ z → Tot ( suc h ∷ xs ) z )
                  ( m+[n∸m]≡n ( s≤s ( ∈l-upto≤ h∈ ) ) ) ( cons tot ) ) )
...   | none ¬q = no ( λ { ( xs , ( ap , tot ) ) →
        let ys , ( ap′ , tot′ , len ) = Mon-trim A xs ap tot
        in Mon-complete A m ¬q ys ap′ tot′ } )

Sem-dec-tgt : ( A : SL ) → ( m : ℕ ) → Dec ( Sem A m )
Sem-dec-tgt ( pt k )  m with k ≟ m
...   | yes eq = yes eq
...   | no ¬eq = no ¬eq
-- the sum test comes FIRST: it is the cheap one and the only one that
--   prunes — the recursive calls run just for the summands that add up.
Sem-dec-tgt ( A ⊕ B ) m with srch-list ( upto m )
    ( λ p → sr→dec ( srch-list ( upto m )
        ( λ q → dec-× ( ( p + q ) ≟ m )
                  ( dec-× ( Sem-dec-tgt A p ) ( Sem-dec-tgt B q ) ) ) ) )
...   | found {i = p} _ ( q , ( _ , ( eq , ( pa , qb ) ) ) )
    = yes ( p , ( q , ( pa , ( qb , eq ) ) ) )
...   | none ¬q = no ( λ { ( p , ( q , ( pa , ( qb , eq ) ) ) ) →
    ¬q ( p , ( ∈-upto ( subst ( p ≤_ ) eq ( m≤m+n p q ) )
       , ( q , ( ∈-upto ( subst ( q ≤_ ) eq ( m≤n+m q p ) )
                 , ( eq , ( pa , qb ) ) ) ) ) ) } )
Sem-dec-tgt ( mon A ) m = Mon-dec A m m ≤-refl ( Sem-dec-tgt A )
```

## 4. The checks

Both engines decide the same predicate, so each pair of checks states
the same `true`; the only difference is the search shape. `N` is the
target. Measured numbers are in `README.md`.

* `gas-1` / `tgt-1` — a star over a single value. The gas search is
  pruned here by the body's own test (`dec-×` short-circuits, so only
  the values the body accepts are recursed on): FLAT — 3 s / 0.34 GB
  at `N = 18` and at 20, 4.7 s / 0.44 GB at 24.
* `gas-2` / `tgt-2` — the shape the window scan of `Semilinear` §8
  runs: a sum of two stars. Here the `⊕` scan recurses on both sides
  for EVERY pair `(p , q)` before testing `p + q ≟ m`, and each of
  those calls is a gas search that re-searches the same target at every
  gas level. THIS is the combination that exhausted memory: peak RSS
  grows about ×6 per +2 of `N` (9.7 GB at 18, 36 GB at 20), while the
  target-directed engine stays at 0.34 GB and 3 s throughout.

So the two shapes MULTIPLY, and neither one alone is enough. This
refines the note in `Semilinear` §6 (and skill lesson 33), which
attributes the `m^ℓ` tree to the gas counter alone: a gas counter that
only counts steps does re-search the same target at every level, but
the scan under it is still pruned by the body's membership test, so it
stays cheap for a single-valued body. The tree only multiplies when
something removes that pruning — here the `⊕` scan that runs both
recursive calls before the sum test. The fix therefore has to remove
BOTH: fuel tied to the target, and the pruning test first.

```agda
N : ℕ
N = 18

gas-1 : dec-→-bool ( Sem-dec-gas ( mon ( pt 2 ) ) N ) ≡ true
gas-1 = refl

tgt-1 : dec-→-bool ( Sem-dec-tgt ( mon ( pt 2 ) ) N ) ≡ true
tgt-1 = refl

-- two stars summed: the shape the window scan of Semilinear §8 runs
gas-2 : dec-→-bool ( Sem-dec-gas ( mon ( pt 2 ) ⊕ mon ( pt 2 ) ) N ) ≡ true
gas-2 = refl

tgt-2 : dec-→-bool ( Sem-dec-tgt ( mon ( pt 2 ) ⊕ mon ( pt 2 ) ) N ) ≡ true
tgt-2 = refl
```
