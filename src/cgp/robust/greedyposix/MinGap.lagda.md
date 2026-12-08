# MinGap: the left factor of the `●` residual, as one computed number

`TopShort● l s` (Descend §4) already separates:

    TopShort● l s  =  Σ[ u₁ v₁ ]  (l ⊢ u₁ >ᵍ v₁) × |v₁| ≤ |u₁|
                       × ( Σ[ u₂ v₂ : U s ] . |u₁| + |u₂| < |v₁| + |v₂| )

The head pair IS an `NRP` pair of `l` (StarBound §9), and the second
factor — the RIGHT factor — ranges over ALL pairs at `s` (the `seq₁`
right components are rule-free). So the residual factors:

* the right factor is decided by the achieved extremes: the maximum of
  `|v| ∸ |u|` over all pairs of a BOUNDED `s` is `maxLen s ∸ minLen s`
  (`max-diff≤` here, realised by `minTree`/`bounds` of StarBound §8);
  at UNBOUNDED `s` it always holds (`bigTree`);
* the left factor then asks only whether SOME `NRP` pair of `l` has gap
  below that maximum — a single number per regex:

      minGapᵍ r = min { |u| ∸ |v| : r ⊢ u >ᵍ v ∧ |v| ≤ |u| }

One SAMPLED ordered pair is not enough (a subterm can have both
length-neutral and length-skewed ordered pairs), and §5 shows Descend's
sampled search missing a real witness exactly because it samples. This
module defines `MGP r` (an `NRP` pair of minimal gap), COMPUTES it for
star-free regexes by finite enumeration (`U r` is finite there, and
StarFreeDecide's `dec-ᵍ` makes the ordered-pair test effective), and
decides the full residual (`resid-●?`): given `MGP l` and the bounds of
`s`, `TopShort● l s` is decidable.

§6 carries the same construction to the DUAL: `DGP r` (the `DNP` pair
of minimal LONG gap `|v| ∸ |u|`) and `residLP-●?`, which decides
`TopLong● l s` from it. The comparison is mirrored — that residual
asks the RIGHT pair's difference to EXCEED the left pair's long-gap —
so its refutation needs no length assumption on the record, while its
witness needs the record to have the residual's shape `|u₁| ≤ |v₁|`. A
minimal pair that LACKS that shape (it is a LongPair of `l` itself) is
the documented stall of `residLP-●?`; `DGP-fit` and `residLP-fit?`
search the minimal pair AMONG THE PAIRS THAT CARRY THE SHAPE and, at a
star-free left (complete pair list), decide the residual with no
proviso at all.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.MinGap where
```

```agda
import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$; ε∉_+_; ε∉fst)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck using ( ShortPair; LongPair; tri)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; anyTree; len-ListU; wlen
        ; inv-★-der; no-ᵍ-nilL; mb2; b2b; star-★-mb2; nε-mb2
        ; flat-PairU-len; flat-LeftU-len; flat-RightU-len; tree-≟ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide
  using ( StarFree; sf-ε; sf-$; sf-+; sf-●; dec-ᵍ; sf?; U≟)

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( TopShort●; TopShort-●→; dec-Iso★; sp-●-right; nrp?
        ; lp-●-right; dnp?; rp?; RP; inv-●-der; TopLong●; no-ᵍ-self)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.Char as Char

import Data.List as List
open List using (List; _∷_; []; _++_; map; concatMap; length)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; _∸_; _≟_)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; <⇒≤; <-trans; <-irrefl
        ; +-mono-≤; +-monoˡ-<; +-monoʳ-<; +-cancelˡ-<
        ; +-cancelˡ-≤; [m+n]∸[m+o]≡n∸o
        ; +-assoc; +-comm; +-identityʳ; m≤m+n; m≤n+m; n≤1+n; n<1+n
        ; m≤n+m∸n; m∸n+n≡m; m+[n∸m]≡n; n∸n≡0; m+n∸m≡n; m∸n≤m
        ; ∸-monoˡ-≤; ∸-monoʳ-≤; +-monoʳ-≤; ∸-+-assoc; ≤-reflexive
        ; <-≤-trans; ≤-<-trans )

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

-- local: constructor disjointness of the length trichotomy tests
true≢false : ¬ ( true ≡ false )
true≢false ()

-- observable verdicts of the decisions below
is-yes : {A : Set} → Dec A → Bool
is-yes (yes _) = true
is-yes (no _) = false

is-no : {A : Set} → Dec A → Bool
is-no (yes _) = false
is-no (no _) = true
```

## 1. The min-gap ordered pair

```agda
-- Purpose: the gap of an ordered pair — a number depending on TREES
--   only (this is what makes the minimality statements proof-free).
-- Used by: MGP, OrdP/ordD/srch (§3), resid-●? (§4).
gapP : (r : RE) → (U r × U r) → ℕ
gapP r ( u , v ) = length (proj₁ (flat {r} u)) ∸ length (proj₁ (flat {r} v))

-- Purpose: an ordered pair (NRP, StarBound §9) of MINIMAL gap: the one
--   number the ● residual needs from the left factor. Minimality is
--   stated over tree pairs, so it never mentions derivations.
-- Used by: mgp? (§3), resid-●? (§4).
MGP : RE → Set
MGP r = Σ[ p ∈ NRP r ]
  ( (q : NRP r) → gapP r ( proj₁ p , proj₁ (proj₂ p) )
                  Nat.≤ gapP r ( proj₁ q , proj₁ (proj₂ q) ) )
```

## 2. Finite enumeration for star-free regexes

```agda
-- membership, local and proof-free in the elements
data _∈l_ {A : Set} : A → List A → Set where
  ∈l-ˡ : ∀ {x xs} → x ∈l (x ∷ xs)
  ∈l-ʳ : ∀ {y x xs} → x ∈l xs → x ∈l (y ∷ xs)

∈l-map : {A B : Set} (f : A → B) → (xs : List A)
  → {x : A} → x ∈l xs → f x ∈l map f xs
∈l-map f (x ∷ xs) ∈l-ˡ = ∈l-ˡ
∈l-map f (y ∷ xs) (∈l-ʳ m) = ∈l-ʳ (∈l-map f xs m)

∈l-++ˡ : {A : Set} (xs ys : List A) → {x : A}
  → x ∈l xs → x ∈l (xs ++ ys)
∈l-++ˡ (x ∷ xs) ys ∈l-ˡ = ∈l-ˡ
∈l-++ˡ (y ∷ xs) ys (∈l-ʳ m) = ∈l-ʳ (∈l-++ˡ xs ys m)

∈l-++ʳ : {A : Set} (xs ys : List A) → {x : A}
  → x ∈l ys → x ∈l (xs ++ ys)
∈l-++ʳ [] ys x∈ = x∈
∈l-++ʳ (y ∷ xs) ys x∈ = ∈l-ʳ (∈l-++ʳ xs ys x∈)

∈l-concatMap : {A B : Set} (f : A → List B) → (xs : List A)
  → {y : B} {x : A} → y ∈l f x → x ∈l xs → y ∈l concatMap f xs
∈l-concatMap f (x ∷ xs) y∈ ∈l-ˡ = ∈l-++ˡ (f x) (concatMap f xs) y∈
∈l-concatMap f (z ∷ xs) y∈ (∈l-ʳ x∈)
  = ∈l-++ʳ (f z) (concatMap f xs) (∈l-concatMap f xs y∈ x∈)

-- Purpose: enumerate ALL trees of a star-free regex (finitely many;
--   the star case is impossible).
-- Used by: mgp? (§3), its correctness proofs.
allTrees : (r : RE) → (sf : StarFree r) → List (U r)
allTrees RE.ε sf-ε = EmptyU ∷ []
allTrees ( $ c ` loc ) sf-$ = LetterU c ∷ []
allTrees ( l + s ` loc ) (sf-+ sfl sfs)
  = map LeftU (allTrees l sfl) ++ map RightU (allTrees s sfs)
allTrees ( l ● s ` loc ) (sf-● sfl sfs)
  = concatMap (λ u → map (PairU {l} {s} {loc} u) (allTrees s sfs))
      (allTrees l sfl)
allTrees ( m * nε ` loc ) ()

allTrees∈ : (r : RE) → (sf : StarFree r) → (u : U r) → u ∈l allTrees r sf
allTrees∈ RE.ε sf-ε EmptyU = ∈l-ˡ
allTrees∈ ( $ c ` loc ) sf-$ (LetterU .c) = ∈l-ˡ
allTrees∈ ( l + s ` loc ) (sf-+ sfl sfs) (LeftU x)
  = ∈l-++ˡ (map LeftU (allTrees l sfl)) (map RightU (allTrees s sfs))
      (∈l-map LeftU (allTrees l sfl) (allTrees∈ l sfl x))
allTrees∈ ( l + s ` loc ) (sf-+ sfl sfs) (RightU x)
  = ∈l-++ʳ (map LeftU (allTrees l sfl)) (map RightU (allTrees s sfs))
      (∈l-map RightU (allTrees s sfs) (allTrees∈ s sfs x))
allTrees∈ ( l ● s ` loc ) (sf-● sfl sfs) (PairU x y)
  = ∈l-concatMap (λ u → map (PairU {l} {s} {loc} u) (allTrees s sfs))
      (allTrees l sfl)
      (∈l-map (PairU {l} {s} {loc} x) (allTrees s sfs)
         (allTrees∈ s sfs y))
      (allTrees∈ l sfl x)
allTrees∈ ( m * nε ` loc ) ()

allPairs : {A : Set} → (ts : List A) → List (A × A)
allPairs ts = concatMap (λ u → map (λ v → (u , v)) ts) ts

allPairs∈ : {A : Set} (ts : List A) → {u v : A}
  → u ∈l ts → v ∈l ts → (u , v) ∈l allPairs ts
allPairs∈ [] () v∈
allPairs∈ (x ∷ ts) ∈l-ˡ v∈
  = ∈l-++ˡ (map (λ v → (x , v)) (x ∷ ts))
      (concatMap (λ u → map (λ v → (u , v)) (x ∷ ts)) ts)
      (∈l-map (λ v → (x , v)) (x ∷ ts) v∈)
allPairs∈ (x ∷ ts) {u = u} {v = v} (∈l-ʳ u∈) v∈
  = ∈l-++ʳ (map (λ v → (x , v)) (x ∷ ts))
      (concatMap (λ u → map (λ v → (u , v)) (x ∷ ts)) ts)
      (∈l-concatMap (λ u → map (λ v → (u , v)) (x ∷ ts)) ts
         (∈l-map (λ v → (u , v)) (x ∷ ts) v∈) u∈)
```

## 3. Deciding ordered pairs and picking the minimal gap

The predicate "this tree pair is ordered" is made DECIDABLE for
star-free regexes (`dec-ᵍ` for the derivation, `tri` for the lengths),
and the search below CARRIES ITS OWN EVIDENCE: a winner with its
proofs, or the function witnessing that no element passes. Every
evidence object is passed as a VALUE. No proof about the search's own
output is ever stated: for search functions defined with `with`, such
equations do not reduce at open arguments (verified against Agda
2.7.0.1 — the `no`-verdict can only ever be consumed by pattern
matching the decision VALUE, never an equation about it).

```agda
-- Purpose: the proposition "this tree pair is ordered at r": the two
--   data fields of an NRP record, as a predicate on the pair.
-- Used by: ordD, srch (as P).
OrdP : (r : RE) → (sf : StarFree r) → (U r × U r) → Set
OrdP r sf ( u , v ) = Σ[ d ∈ ( r ⊢ u >ᵍ v ) ]
  ( length (proj₁ (flat {r} v)) Nat.≤ length (proj₁ (flat {r} u)) )

-- Purpose: decide OrdP: derivation decision + length trichotomy.
-- Used by: srch (as the decision procedure).
ordD : (r : RE) → (sf : StarFree r) → (u v : U r)
  → Dec (OrdP r sf ( u , v ))
ordD r sf u v with dec-ᵍ r sf u v | tri (length (proj₁ (flat {r} v)))
                                     (length (proj₁ (flat {r} u)))
... | no ¬d | _ = no (λ ( d , le ) → ¬d d)
... | yes d | inj₁ lt = yes ( d , <⇒≤ lt )
... | yes d | inj₂ (inj₁ eq)
    = yes ( d , subst (length (proj₁ (flat {r} v)) Nat.≤_) eq
                  ≤-refl )
... | yes d | inj₂ (inj₂ lt)
    = no (λ ( _ , le ) → ⊥-elim (<-irrefl refl (<-≤-trans lt le)))

-- The search result, as evidence: a winner with membership, its
-- OrdP-proof, and the minimality function; or the function witnessing
-- that no element of the list passes OrdP.
data SR {A : Set} (key : A → ℕ) (P : A → Set) : List A → Set where
  found : ∀ {ps} (m : A) → m ∈l ps → P m
    → ((q : A) → q ∈l ps → P q → key m Nat.≤ key q)
    → SR key P ps
  none : ∀ {ps} → ((q : A) → q ∈l ps → P q → ⊥) → SR key P ps

-- helpers: the step cases, all arguments VALUES (no equations)
not-in-nil : (A : Set) → (P : A → Set) → (q : A) → q ∈l [] → P q → ⊥
not-in-nil A P q () q✓

not-pass : (A : Set) → (P : A → Set) → (x : A) → (xs : List A)
  → ((q : A) → q ∈l xs → P q → ⊥) → ¬ (P x)
  → (q : A) → q ∈l (x ∷ xs) → P q → ⊥
not-pass A P x xs noq ¬px q (∈l-ˡ {x = .q}) q✓ = ⊥-elim (¬px q✓)
not-pass A P x xs noq ¬px q (∈l-ʳ q∈) q✓ = noq q q∈ q✓

head-min : (A : Set) → (key : A → ℕ) → (P : A → Set) → (x : A)
  → (xs : List A)
  → ((q : A) → q ∈l xs → P q → ⊥)
  → (q : A) → q ∈l (x ∷ xs) → P q → key x Nat.≤ key q
head-min A key P x xs noq q (∈l-ˡ {x = .q}) q✓ = ≤-refl
head-min A key P x xs noq q (∈l-ʳ q∈) q✓ = ⊥-elim (noq q q∈ q✓)

keep-min : (A : Set) → (key : A → ℕ) → (P : A → Set) → (x : A)
  → (xs : List A) → (m : A)
  → ((q : A) → q ∈l xs → P q → key m Nat.≤ key q) → ¬ (P x)
  → (q : A) → q ∈l (x ∷ xs) → P q → key m Nat.≤ key q
keep-min A key P x xs m best ¬px q (∈l-ˡ {x = .q}) q✓
  = ⊥-elim (¬px q✓)
keep-min A key P x xs m best ¬px q (∈l-ʳ q∈) q✓ = best q q∈ q✓

beat-min : (A : Set) → (key : A → ℕ) → (P : A → Set) → (x : A)
  → (xs : List A) → (m : A)
  → ((q : A) → q ∈l xs → P q → key m Nat.≤ key q)
  → key x Nat.< key m
  → (q : A) → q ∈l (x ∷ xs) → P q → key x Nat.≤ key q
beat-min A key P x xs m best lt q (∈l-ˡ {x = .q}) q✓ = ≤-refl
beat-min A key P x xs m best lt q (∈l-ʳ q∈) q✓
  = ≤-trans (<⇒≤ lt) (best q q∈ q✓)

beat-eq : (A : Set) → (key : A → ℕ) → (P : A → Set) → (x : A)
  → (xs : List A) → (m : A)
  → ((q : A) → q ∈l xs → P q → key m Nat.≤ key q)
  → key x ≡ key m
  → (q : A) → q ∈l (x ∷ xs) → P q → key x Nat.≤ key q
beat-eq A key P x xs m best eq q (∈l-ˡ {x = .q}) q✓ = ≤-refl
beat-eq A key P x xs m best eq q (∈l-ʳ q∈) q✓
  = subst (λ z → z Nat.≤ key q) (sym eq) (best q q∈ q✓)

keep-2 : (A : Set) → (key : A → ℕ) → (P : A → Set) → (x : A)
  → (xs : List A) → (m : A)
  → ((q : A) → q ∈l xs → P q → key m Nat.≤ key q)
  → key m Nat.< key x
  → (q : A) → q ∈l (x ∷ xs) → P q → key m Nat.≤ key q
keep-2 A key P x xs m best lt q (∈l-ˡ {x = .q}) q✓ = <⇒≤ lt
keep-2 A key P x xs m best lt q (∈l-ʳ q∈) q✓ = best q q∈ q✓

-- the one list step, pattern matching the recursive result and the
-- decision at the head — all decisions consumed AS VALUES
combine : (A : Set) → (key : A → ℕ) → (P : A → Set)
  → ((a : A) → Dec (P a))
  → (x : A) → (xs : List A) → SR key P xs → SR key P (x ∷ xs)
combine A key P dec x xs (none noq) with dec x
... | yes px = found x ∈l-ˡ px (head-min A key P x xs noq)
... | no ¬px = none (not-pass A P x xs noq ¬px)
combine A key P dec x xs (found m m∈ mP best) with dec x
                                            | tri (key x) (key m)
... | no ¬px | _
    = found m (∈l-ʳ m∈) mP (keep-min A key P x xs m best ¬px)
... | yes px | inj₁ lt
    = found x ∈l-ˡ px (beat-min A key P x xs m best lt)
... | yes px | inj₂ (inj₁ eq)
    = found x ∈l-ˡ px (beat-eq A key P x xs m best eq)
... | yes px | inj₂ (inj₂ lt)
    = found m (∈l-ʳ m∈) mP (keep-2 A key P x xs m best lt)

-- Purpose: the min-gap ordered pair of a star-free regex: a winner of
--   MINIMAL key (with proofs) when one exists, `none` exactly when no
--   ordered pair exists. Structural recursion; `dec` supplies every
--   decision as a value.
-- Used by: mgp?, the §5 checks.
srch : (A : Set) → (key : A → ℕ) → (P : A → Set)
  → ((a : A) → Dec (P a)) → (ps : List A) → SR key P ps
srch A key P dec [] = none (not-in-nil A P)
srch A key P dec (x ∷ xs) = combine A key P dec x xs (srch A key P dec xs)

-- Purpose: the min-gap ordered pair of a star-free regex, as Maybe:
--   the none-evidence of `srch` is exactly the no-verdict, so nothing
--   further is claimed about this function's output.
-- Used by: the §5 checks and sp-●-full (§6).
mgp? : (r : RE) → (sf : StarFree r) → Maybe (MGP r)
mgp? r sf with srch (U r × U r) (gapP r) (OrdP r sf)
                    ((λ ( u , v ) → ordD r sf u v))
                    (allPairs (allTrees r sf))
... | none noq = nothing
... | found ( u , v ) m∈ ( d , le ) best
    = just ( ( u , ( v , ( d , le ) ) )
           , ( λ q → best ( proj₁ q , proj₁ (proj₂ q) )
                 (allPairs∈ (allTrees r sf)
                    (allTrees∈ r sf (proj₁ q))
                    (allTrees∈ r sf (proj₁ (proj₂ q))))
                 (proj₂ (proj₂ q)) ) )

-- Purpose: the search over the ORDERED pairs of a star-free regex, as
--   its SR value, so that the none-evidence stays USABLE: it says no
--   pair of the listed trees is ordered, i.e. ¬ NRP for a star-free
--   regex (allTrees∈ lists every tree).
-- Used by: ¬nrp, the + composition of MGP (SumCompose).
mgpSR : ( r : RE ) → ( sf : StarFree r )
  → SR ( gapP r ) ( OrdP r sf ) ( allPairs (allTrees r sf) )
mgpSR r sf = srch ( U r × U r ) ( gapP r ) ( OrdP r sf )
               ( (λ ( u , v ) → ordD r sf u v) ) ( allPairs (allTrees r sf) )

-- helper: the none-evidence of the ordered-pair search IS ¬ NRP at a
--   star-free regex (every tree of it is listed).
-- Used by: the + composition of MGP (SumCompose).
¬nrp : ( r : RE ) → ( sf : StarFree r )
  → ( ( q : U r × U r ) → q ∈l allPairs (allTrees r sf) → OrdP r sf q → ⊥ )
  → ¬ NRP r
¬nrp r sf noq ( u , ( v , q ) )
  = noq ( u , v ) (allPairs∈ (allTrees r sf) (allTrees∈ r sf u) (allTrees∈ r sf v))
       q

-- helper: the SWAP-TAIL lift. Any body derivation u >ᵍ v gives a
--   gap-0 forest pair at the star: star-head takes INDEPENDENT tails,
--   so ([u , v] , [v , u]) has equal lengths. Gap 0 is trivially
--   minimal, so the minimality is z≤n transported through len-ListU
--   and the +-bookkeeping (defined _+_ recurses on the LEFT, so the
--   wlen normal forms keep their trailing +0 propositionally).
lift-swap : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( u v : U m ) → ( m ⊢ u >ᵍ v )
  → MGP ( m * nε ` loc )
lift-swap m nε loc u v d
  = ( ( xs , ( ys , ( GreedyOrder.sub (GreedyOrder.star-head d)
                    , subst (λ z → length (proj₁ (flat ys)) Nat.≤ z)
                        (sym eq2) ≤-refl ) ) )
    , min-q )
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} ( u ∷ v ∷ [] )
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( v ∷ u ∷ [] )
  -- two-tree forest length
  wl2 : ( t s : U m )
    → wlen {m} (t ∷ s ∷ [])
      ≡ length (proj₁ (flat {m} t)) + length (proj₁ (flat {m} s))
  wl2 t s = cong (length (proj₁ (flat {m} t)) +_)
             (+-identityʳ (length (proj₁ (flat {m} s))))
  eq-wl : wlen {m} (u ∷ v ∷ []) ≡ wlen {m} (v ∷ u ∷ [])
  eq-wl = trans (wl2 u v) (trans (sym (+-comm (length (proj₁ (flat {m} v)))
                                              (length (proj₁ (flat {m} u)))))
                                 (sym (wl2 v u)))
  eq2 : length (proj₁ (flat xs)) ≡ length (proj₁ (flat ys))
  eq2 = trans (len-ListU {m} {nε} {loc} (u ∷ v ∷ []))
          (trans eq-wl (sym (len-ListU {m} {nε} {loc} (v ∷ u ∷ []))))
  eq-gap : gapP ( m * nε ` loc ) ( xs , ys ) ≡ zero
  eq-gap = trans (cong₂ _∸_ eq2
                    (refl {x = length (proj₁ (flat {m * nε ` loc} ys))}))
             (n∸n≡0 (length (proj₁ (flat {m * nε ` loc} ys))))
  min-q : ( q : NRP ( m * nε ` loc ) )
    → gapP ( m * nε ` loc ) ( xs , ys )
       Nat.≤ gapP ( m * nε ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst (λ z → z Nat.≤ gapP ( m * nε ` loc )
                                ( proj₁ q , proj₁ (proj₂ q) ))
              (sym eq-gap) z≤n

-- helper: the star-tail step (the SAME head on both sides cancels).
tail-step : ∀ { m : RE } { i : ℕ } { x : U m } { xs ys : List ( U m ) }
  → wlen {m} ys Nat.+ i Nat.≤ wlen {m} xs
  → wlen {m} (x ∷ ys) Nat.+ i Nat.≤ wlen {m} (x ∷ xs)
tail-step {m} {i} {x} {xs} {ys} h
  = subst₂ _≤_ (sym (+-assoc (length (proj₁ (flat {m} x))) (wlen {m} ys) i))
      refl (+-monoʳ-≤ (length (proj₁ (flat {m} x))) h)

-- Purpose: the star derivation INVERSION, in the useful form: when the
--   BODY has no derivation at all, every star derivation is a
--   star-tail spine ending in star-cons-nil, so the difference is a
--   non-empty forest sum — always at least minLen of the body.
-- Used by: lift-min.
-- Proof idea: induction through sub over the >ⁱ data; only the star
--   rules can match at a star index (an empty left forest fits none,
--   hence the absurd pattern); star-head is contradicted by ¬rp, and
--   star-tail uses the IH plus tail-step.
★-min-bound : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { i : ℕ }
  → ( mi : MinLen m i ) → ( ¬rp : ¬ RP m )
  → ( xs ys : List ( U m ) )
  → ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs
      >ᵍ ListU {m} {nε} {loc} ys )
  → wlen {m} ys Nat.+ i Nat.≤ wlen {m} xs
★-min-bound {m} {nε} {loc} mi ¬rp [] ys (GreedyOrder.sub ())
★-min-bound {m} {nε} {loc} {i} mi ¬rp (v₁ ∷ xs) (.v₁ ∷ ys)
  (GreedyOrder.sub (GreedyOrder.star-tail refl d₂))
  = tail-step {m} {i} {v₁} {xs} {ys}
      (★-min-bound {m = m} {i = i} mi ¬rp xs ys d₂)
★-min-bound {m} {nε} {loc} mi ¬rp (v₁ ∷ xs) (v₂ ∷ ys)
  (GreedyOrder.sub (GreedyOrder.star-head d₀))
  = ⊥-elim (¬rp ( v₁ , ( v₂ , d₀ ) ))
★-min-bound {m} {nε} {loc} mi ¬rp (v₁ ∷ xs) []
  (GreedyOrder.sub GreedyOrder.star-cons-nil)
  = ≤-trans (len-MinLen mi v₁)
      (m≤m+n (length (proj₁ (flat {m} v₁))) (wlen {m} xs))

-- helper: the star difference CANCELS into ONE forest: under ¬ RP m the
--   difference of any star pair is the weight of a NON-EMPTY forest of
--   body trees. Same spine as ★-min-bound (star-tail steps of EQUAL
--   heads, concluded by star-cons-nil), but read as an equation instead
--   of an inequality: the equal heads cancel through
--   [m+n]∸[m+o]≡n∸o, and at the conclusion the right weight is 0
--   (which reduces away).
-- Used by: ●-min-★ (SumCompose §6.2).
★-der-diff : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( ¬rp : ¬ RP m ) → ( xs ys : List ( U m ) )
  → ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs
      >ᵍ ListU {m} {nε} {loc} ys )
  → Σ[ v ∈ U m ] Σ[ ts ∈ List ( U m ) ]
      ( wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (v ∷ ts) )
★-der-diff {m} {nε} {loc} ¬rp [] ys (GreedyOrder.sub ())
★-der-diff {m} {nε} {loc} ¬rp (v ∷ xs) (.v ∷ ys)
  (GreedyOrder.sub (GreedyOrder.star-tail refl d₂))
  with ★-der-diff {m} {nε} {loc} ¬rp xs ys d₂
... | w , ( ts , eq )
    = w , ( ts , trans ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {m} v)))
                          (wlen {m} xs) (wlen {m} ys)) eq )
★-der-diff {m} {nε} {loc} ¬rp (v₁ ∷ xs) (v₂ ∷ ys)
  (GreedyOrder.sub (GreedyOrder.star-head d₀))
  = ⊥-elim (¬rp ( v₁ , ( v₂ , d₀ ) ))
★-der-diff {m} {nε} {loc} ¬rp (v ∷ xs) []
  (GreedyOrder.sub GreedyOrder.star-cons-nil)
  = v , ( xs , refl )

-- Purpose: MGP of a star whose body has NO derivation: the minimum is
--   minLen, realised by ( [minTree] , [] ) through star-cons-nil, and
--   minimal by the inversion above.
-- Used by: mgpZ? (the no-branch of rp?).
lift-min : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( ¬rp : ¬ RP m )
  → MGP ( m * nε ` loc )
lift-min m nε loc ¬rp with minTree m
... | ( i , ( v , ( mi , ev ) ) )
    = ( ( ListU {m} {nε} {loc} ( v ∷ [] )
        , ( ListU {m} {nε} {loc} []
          , ( GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc} {nε} {v} {[]})
            , z≤n ) ) )
      , min-q )
  where
  eqw : gapP ( m * nε ` loc ) ( ListU {m} {nε} {loc} ( v ∷ [] )
                              , ListU {m} {nε} {loc} [] )
        ≡ i
  eqw = trans (cong₂ _∸_ (len-ListU {m} {nε} {loc} (v ∷ []))
                         (len-ListU {m} {nε} {loc} []))
          (trans (+-identityʳ (length (proj₁ (flat {m} v)))) ev)
  min-q : ( q : NRP ( m * nε ` loc ) )
    → gapP ( m * nε ` loc ) ( ListU {m} {nε} {loc} ( v ∷ [] )
                             , ListU {m} {nε} {loc} [] )
       Nat.≤ gapP ( m * nε ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q ( ListU us , ( ListU vs , ( d , _ ) ) )
    = subst (λ z → z Nat.≤ gapP ( m * nε ` loc ) ( ListU us , ListU vs ))
        (sym eqw)
        ( subst (λ z → i Nat.≤ z)
            (sym (cong₂ _∸_ (len-ListU {m} {nε} {loc} us)
                            (len-ListU {m} {nε} {loc} vs)))
            ( subst (λ z → z Nat.≤ wlen {m} us Nat.∸ wlen {m} vs)
                (m+n∸m≡n (wlen {m} vs) i)
                (∸-monoˡ-≤ (wlen {m} vs)
                  (★-min-bound {m} {nε} {loc} mi ¬rp us vs d)) ) )

-- Purpose: MGP of a STAR whose body carries ANY derivation (rp? m,
--   decided COMPLETELY in Descend §7): the swap-tail pair is gap-0 and
--   gap 0 is trivially minimal. When the body has NO derivation (bodies
--   ε, $, and ● over such) the minimum is minLen via star-cons-nil
--   (lift-min). So the star MGP is COMPUTED for every body.
-- Used by: sp-●-full (starful left), the §6 checks.
mgpZ? : ( l : RE ) → Maybe ( MGP l )
mgpZ? ε = nothing
mgpZ? ( $ c ` loc ) = nothing
mgpZ? ( l + s ` loc ) = nothing
mgpZ? ( l ● s ` loc ) = nothing
mgpZ? ( m * nε ` loc ) with rp? m
... | no ¬rp = just ( lift-min m nε loc ¬rp )
... | yes ( u , ( v , d ) ) = just ( lift-swap m nε loc u v d )
```

## 4. The complete residual decider

```agda
-- helper: at bounded s the difference |v| ∸ |u| of ANY pair is at most
--   maxLen ∸ minLen (the achieved extremes bound every difference).
-- Used by: resid-no.
max-diff≤ : ∀ { s : RE } { j i : ℕ } → MaxLen s j → MinLen s i
  → (u v : U s)
  → (length (proj₁ (flat {s} v)) ∸ length (proj₁ (flat {s} u)))
      Nat.≤ (j Nat.∸ i)
max-diff≤ {s} {j} {i} mj mi u v
  = ≤-trans (∸-monoˡ-≤ (length (proj₁ (flat {s} u))) (len-MaxLen mj v))
            (∸-monoʳ-≤ j (len-MinLen mi u))

-- helper: the no-case arithmetic. Any residual head pair has gap at
--   least the minimal one; no pair of s beats maxLen ∸ minLen; so the
--   residual's length deficit can never be produced.
-- Used by: resid-●? (the two no-branches).
resid-no : ∀ { l s : RE } { j i : ℕ }
  → ( u₁ v₁ : U l )
  → ( best : (q : NRP l) → gapP l ( u₁ , v₁ ) Nat.≤
                              gapP l ( proj₁ q , proj₁ (proj₂ q) ) )
  → MaxLen s j → MinLen s i
  → ( j Nat.∸ i ) Nat.≤ gapP l ( u₁ , v₁ )
  → TopShort● l s → ⊥
resid-no {l} {s} {j} {i} u₁ v₁ best mj mi hge
  ( u₁′ , ( v₁′ , ( d′ , ( le′ , ( u₂ , ( v₂ , hraw ) ) ) ) ) )
  = let lv₁′ = length (proj₁ (flat {l} v₁′))
        lu₂  = length (proj₁ (flat {s} u₂))
        lv₂  = length (proj₁ (flat {s} v₂))
        g′   = gapP l ( u₁′ , v₁′ )
        X    = g′ Nat.+ lu₂
        h₁ : X Nat.< lv₂
        h₁ = +-cancelˡ-< lv₁′ X lv₂
               (subst₂ _<_ (+-assoc lv₁′ g′ lu₂) refl
                 (subst₂ _<_ (cong₂ _+_ (sym (m+[n∸m]≡n le′)) refl) refl
                    hraw))
        h₄ : lv₂ Nat.≤ X
        h₄ = subst (λ z → lv₂ Nat.≤ z) (+-comm lu₂ g′)
               (≤-trans (≤-trans (m≤n+m∸n lv₂ lu₂)
                          (+-mono-≤ (≤-refl {lu₂}) (max-diff≤ mj mi u₂ v₂)))
                 (+-mono-≤ (≤-refl {lu₂})
                    (≤-trans hge (best ( u₁′ , ( v₁′ , ( d′ , le′ ) ) )))))
    in ⊥-elim (<-irrefl refl (<-≤-trans h₁ h₄))

-- Purpose: THE RESIDUAL, DECIDED. Given an NRP pair of MINIMAL gap at
--   l and the bounds of s: TopShort● l s exists exactly when the min
--   gap is below the right side's maximum difference (at unbounded s:
--   always). The yes side realises the record with the minimal pair and
--   the achieved extremes (or bigTree); the no side puts minimality
--   against max-diff≤. The coupled difference-set question of
--   IsoCheck §4 item 1 is thus closed at this shape by ONE number.
-- Used by: the §5 checks and sp-●-full (§6).
resid-●? : ∀ { l s : RE }
  → ( mgp : MGP l )
  → ( bs : Unbounded s
         ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
               ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Dec (TopShort● l s)
resid-●? {l} {s} mgp (inj₁ uS) = yes (unbounded-witness mgp uS)
  where
  unbounded-witness : ( mgp : MGP l ) → Unbounded s → TopShort● l s
  unbounded-witness ( ( u₁ , ( v₁ , ( d₁ , le ) ) ) , best ) uS
    = let w = anyTree s
          k = length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} w))
          big , b≥ = bigTree s uS k
          hlow : k Nat.< length (proj₁ (flat {l} v₁))
                            Nat.+ length (proj₁ (flat {s} big))
          hlow = <-≤-trans (<-≤-trans (n<1+n k) b≥)
                   (m≤n+m (length (proj₁ (flat {s} big)))
                          (length (proj₁ (flat {l} v₁))))
      in u₁ , ( v₁ , ( d₁ , ( le , ( w , ( big , hlow ) ) ) ) )
resid-●? {l} {s} ( ( u₁ , ( v₁ , ( d₁ , le ) ) ) , best )
  (inj₂ ( j , ( vbig , ( mj , ev ) ) )) with minTree s
... | ( i , ( vmin , ( mi , ei ) ) )
    with tri (gapP l ( u₁ , v₁ )) (j Nat.∸ i)
...   | inj₁ lt = yes (below-witness lt)
    where
    i≤j : i Nat.≤ j
    i≤j = ≤-trans (len-MinLen mi vbig) (len-MaxLen mj vbig)
    g : ℕ
    g = gapP l ( u₁ , v₁ )
    lv₁ : ℕ
    lv₁ = length (proj₁ (flat {l} v₁))
    g+i<j : g Nat.+ i Nat.< j
    g+i<j = subst (λ z → g Nat.+ i Nat.< z)
              (trans (+-comm (j Nat.∸ i) i) (m+[n∸m]≡n i≤j))
              (+-monoˡ-< i lt)
    core : (lv₁ Nat.+ g) Nat.+ i Nat.< lv₁ Nat.+ j
    core = subst₂ _<_ (sym (+-assoc lv₁ g i)) refl (+-monoʳ-< lv₁ g+i<j)
    eq₁ : (lv₁ Nat.+ g) Nat.+ i ≡ length (proj₁ (flat {l} u₁))
                                Nat.+ length (proj₁ (flat {s} vmin))
    eq₁ = trans (cong₂ _+_ (m+[n∸m]≡n le) refl)
                (cong₂ _+_ refl (sym ei))
    eq₂ : lv₁ Nat.+ j ≡ length (proj₁ (flat {l} v₁))
                          Nat.+ length (proj₁ (flat {s} vbig))
    eq₂ = cong₂ _+_ refl (sym ev)
    below-witness : g Nat.< j Nat.∸ i → TopShort● l s
    below-witness lt
      = u₁ , ( v₁ , ( d₁ , ( le , ( vmin , ( vbig , hgap lt ) ) ) ) )
      where
      hgap : g Nat.< j Nat.∸ i
             → length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} vmin))
             Nat.< length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} vbig))
      hgap lt = subst₂ _<_ eq₁ eq₂ core
...   | inj₂ (inj₁ eq)
      = no (λ p → ⊥-elim (resid-no {l} {s} u₁ v₁ best mj mi
              (subst (λ z → (j Nat.∸ i) Nat.≤ z) (sym eq) ≤-refl) p))
...   | inj₂ (inj₂ gt)
      = no (λ p → ⊥-elim (resid-no {l} {s} u₁ v₁ best mj mi (<⇒≤ gt) p))


```

## 5. Checks

```agda
-- ===== the demonstration: min-gap decides what the sampled search
-- misses. Xl = b2b + mb2: the sampled NRP (the mb2 summand, gap 1) is
-- NOT minimal — the cross pair of two length-2 trees (related by
-- choice-lr) has gap 0. With the right side mb2 (maxLen 2 ∸ minLen 1 =
-- 1) the residual is inhabited, so X = Xl ● mb2 carries a real
-- ShortPair that the sampled search does not find. =====

Xl : RE
Xl = b2b + mb2 ` 97

X : RE
X = Xl ● mb2 ` 98

sf-mb2 : StarFree mb2
sf-mb2 = sf-+ (sf-● sf-$ sf-$) sf-$

sf-Xl : StarFree Xl
sf-Xl = sf-+ (sf-● sf-$ sf-$) sf-mb2

-- helpers: extract from a computed decision
from-just : {A : Set} → (m : Maybe A) → is-just m ≡ true → A
from-just (just x) _ = x
from-just nothing ()

from-yes : {A : Set} → (d : Dec A) → is-yes d ≡ true → A
from-yes (yes x) _ = x
from-yes (no ¬p) ()

-- the enumeration decides MGP existence at star-free regexes
mgp-Xl : is-just (mgp? Xl sf-Xl) ≡ true
mgp-Xl = refl

-- the current Descend §7 search answers `true` at X: both ● legs
-- sample one pair and both tests fail by exact equality — the witness
-- below is genuinely missed
old-misses-X : dec-Iso★ X ≡ true
old-misses-X = refl

-- the min-gap decider says YES (0 < 1 = the spread of mb2)…
resid-X : is-yes (resid-●? (from-just (mgp? Xl sf-Xl) refl) (bounds mb2))
             ≡ true
resid-X = refl

-- …and rebuilds the real ShortPair at X
sp-X : ShortPair X
sp-X = TopShort-●→
         (from-yes (resid-●? (from-just (mgp? Xl sf-Xl) refl) (bounds mb2))
            refl)

-- a NO verdict: min gap of mb2 is 1, the right side (a + a) has spread
-- 0 (min = max = 1)
ax : RE
ax = ( $ 'a' ` 120 ) + ( $ 'a' ` 121 ) ` 122

resid-ax : is-no (resid-●? (from-just (mgp? mb2 sf-mb2) refl) (bounds ax))
             ≡ true
resid-ax = refl

-- an unbounded right side always realises the right factor (bigTree)
resid-★ : is-yes (resid-●? (from-just (mgp? mb2 sf-mb2) refl)
                              (bounds star-★-mb2)) ≡ true
resid-★ = refl
```

## 6. The complete ● residual search

```agda
-- Purpose: the ● node's fallback search, COMPLETE when the left factor
--   is star-free. descend-● (Descend §4) splits every ShortPair at
--   (l ● s ` loc) into a lift from one subterm or a TopShort● record;
--   resid-●? decides those records completely from MGP l and the
--   bounds of s; and MGP l exists exactly when NRP l does (the
--   enumeration of §3 is complete, so mgp? l sf = nothing IS the
--   no-verdict). A star-free left factor therefore admits no further
--   residual witness; a star ROOT left is exact too (mgpZ? computes an
--   MGP for every star body); other starful lefts fall back to the
--   sampled test.
-- Used by: the headline Dec (open); replaces the sampled sp-●-right
--   of Descend §7 whenever the left factor is star-free.
-- the decision value of sf? is consumed by PLAIN clauses (with-splits
-- on the new Reflects-shaped Dec alias the no-constructor awkwardly).
sp-●-go : ∀ { l s : RE } { loc : ℕ }
  → Dec ( StarFree l ) → Maybe ( ShortPair ( l ● s ` loc ) )
sp-●-go {l} {s} {loc} (yes sf) with mgp? l sf
... | nothing = nothing
... | just mgp with resid-●? mgp (bounds s)
...   | yes ts = just ( TopShort-●→ {l} {s} {loc} ts )
...   | no ¬ts = nothing
sp-●-go {l} {s} {loc} (no ¬sf) with mgpZ? l
... | nothing = sp-●-right {l} {s} {loc} (nrp? l)
... | just mgp with resid-●? mgp (bounds s)
...   | yes ts = just ( TopShort-●→ {l} {s} {loc} ts )
...   | no ¬ts = nothing

sp-●-full : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( ShortPair ( l ● s ` loc ) )
sp-●-full {l} {s} {loc} = sp-●-go {l} {s} {loc} (sf? l)

-- the witness the SAMPLED search misses, now COMPUTED (X = Xl ● mb2,
-- the §5 demonstration): the complete fallback finds it.
full-X : is-just (sp-●-full {Xl} {mb2} { 98 }) ≡ true
full-X = refl

-- mb2 ● ax: min gap 1 is not below the spread 0 — nothing, and by the
-- completeness above this is the exact residual verdict.
full-no : is-just (sp-●-full {mb2} {ax} { 123 }) ≡ false
full-no = refl

-- ===== the DUAL: the LongPair residual at ●. A witness there needs a
-- DNP pair (u, v) of the left factor with |v| + minLen s < |u| +
-- maxLen s, i.e. gapᴸ = |v| ∸ |u| BELOW the spread (unbounded s: any
-- DNP pair realises). So the left factor's data is the MINIMUM-gapᴸ
-- DNP pair — the same srch/combine stepping with the key flipped. =====

-- Purpose: the DNP proposition at a tree pair (the two data fields of
--   DNP as a predicate on the pair).
-- Used by: dnpD, dgp?.
DNPP : (r : RE) → (sf : StarFree r) → (U r × U r) → Set
DNPP r sf ( u , v ) = ¬ ( u ≡ v ) × ¬ ( r ⊢ u >ᵍ v )

-- Purpose: decide DNPP: tree-equality decision (U≟) + derivation
--   decision (dec-ᵍ); each positive answer refutes half of the goal.
-- Used by: dgp?.
dnpD : (r : RE) → (sf : StarFree r) → (u v : U r) → Dec ( DNPP r sf ( u , v ) )
dnpD r sf u v with U≟ r sf u v | dec-ᵍ r sf u v
... | yes eq | _ = no ( λ ( ¬e , _ ) → ¬e eq )
... | no ¬e | yes d = no ( λ ( _ , ¬d ) → ¬d d )
... | no ¬e | no ¬d = yes ( ¬e , ¬d )

-- Purpose: the gap of a DNP pair in the LONG orientation: |v| ∸ |u|.
-- Used by: DGP, dgp?, lp-●-full.
dgapP : (r : RE) → (U r × U r) → ℕ
dgapP r ( u , v ) = length (proj₁ (flat {r} v)) ∸ length (proj₁ (flat {r} u))

-- Purpose: the DNP pair of MINIMAL long-gap: the one number the ●
--   LongPair residual needs from a star-free left factor.
-- Used by: dgp?, lp-●-full.
DGP : RE → Set
DGP r = Σ[ p ∈ DNP r ]
  ( (q : DNP r) → dgapP r ( proj₁ p , proj₁ (proj₂ p) )
                  Nat.≤ dgapP r ( proj₁ q , proj₁ (proj₂ q) ) )

-- Purpose: the search of dgp? as its SR value, so that the none-evidence
--   stays USABLE: it says no pair of the listed trees passes DNPP, i.e.
--   ¬ DNP for a star-free regex (allTrees∈ lists every tree).
-- Used by: dgp?, ¬dnp, dgpZ?.
dgpSR : ( r : RE ) → ( sf : StarFree r )
  → SR ( dgapP r ) ( DNPP r sf ) ( allPairs (allTrees r sf) )
dgpSR r sf = srch ( U r × U r ) ( dgapP r ) ( DNPP r sf )
               ( (λ ( u , v ) → dnpD r sf u v) ) ( allPairs (allTrees r sf) )

-- Purpose: compute the min-diff DGP of a star-free regex with the §3
--   search (P := DNPP, key := dgapP); none IS the no-verdict.
-- Used by: lp-●-full, the §6 checks.
dgp? : ( r : RE ) → ( sf : StarFree r ) → Maybe ( DGP r )
dgp? r sf with dgpSR r sf
... | none noq = nothing
... | found ( u , v ) m∈ ( ¬e , ¬d ) best
    = just ( ( u , ( v , ( ¬e , ¬d ) ) )
           , ( λ q → best ( proj₁ q , proj₁ (proj₂ q) )
                 (allPairs∈ (allTrees r sf)
                    (allTrees∈ r sf (proj₁ q))
                    (allTrees∈ r sf (proj₁ (proj₂ q))))
                 (proj₂ (proj₂ q)) ) )

-- Purpose: the star DGP when the BODY has a DNP pair (found by the §3
--   search over it): the SWAP forest pair
--   ([w₁ , w₂] , [w₂ , w₁]) has EQUAL total weight, so its long-gap
--   |v| ∸ |u| is 0 — the least possible — and it is NOT derivable,
--   because inv-★-der offers only star-head (needs w₁ >ᵍ w₂, refuted)
--   and star-tail (needs w₁ ≡ w₂, refuted).
-- Used by: dgpZ? (the yes-branch of dnp?), the §6 checks.
lift-d0 : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( w₁ w₂ : U m ) → ¬ ( w₁ ≡ w₂ ) → ¬ ( m ⊢ w₁ >ᵍ w₂ )
  → DGP ( m * nε ` loc )
lift-d0 m nε loc w₁ w₂ ¬e ¬d
  = ( ( xs , ( ys , ( ¬xy , ¬der ) ) ) , min-q )
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} ( w₁ ∷ w₂ ∷ [] )
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( w₂ ∷ w₁ ∷ [] )
  -- the swap is a different forest: its heads differ
  ¬xy : ¬ ( xs ≡ ys )
  ¬xy e = ¬e (proj₁ (ParseTree.inv-listU {m} {nε} {loc}
                       w₁ (w₂ ∷ []) w₂ (w₁ ∷ []) e))
  ¬der : ¬ ( ( m * nε ` loc ) ⊢ xs >ᵍ ys )
  ¬der d with inv-★-der {m} {nε} {loc} {w₁} {w₂} {w₂ ∷ []} {w₁ ∷ []} d
  ... | inj₁ d₀ = ¬d d₀
  ... | inj₂ ( e , _ ) = ¬e e
  -- equal forest weights (the same bookkeeping as lift-swap)
  wl2 : ( t s : U m )
    → wlen {m} (t ∷ s ∷ [])
      ≡ length (proj₁ (flat {m} t)) + length (proj₁ (flat {m} s))
  wl2 t s = cong (length (proj₁ (flat {m} t)) +_)
             (+-identityʳ (length (proj₁ (flat {m} s))))
  eq-wl : wlen {m} ( w₁ ∷ w₂ ∷ [] ) ≡ wlen {m} ( w₂ ∷ w₁ ∷ [] )
  eq-wl = trans (wl2 w₁ w₂)
          (trans (sym (+-comm (length (proj₁ (flat {m} w₂)))
                              (length (proj₁ (flat {m} w₁)))))
                 (sym (wl2 w₂ w₁)))
  eq2 : length (proj₁ (flat xs)) ≡ length (proj₁ (flat ys))
  eq2 = trans (len-ListU {m} {nε} {loc} (w₁ ∷ w₂ ∷ []))
          (trans eq-wl (sym (len-ListU {m} {nε} {loc} (w₂ ∷ w₁ ∷ []))))
  eq-gap : dgapP ( m * nε ` loc ) ( xs , ys ) ≡ zero
  eq-gap = trans (cong₂ _∸_ (refl {x = length (proj₁ (flat {m * nε ` loc} ys))})
                            eq2)
             (n∸n≡0 (length (proj₁ (flat {m * nε ` loc} ys))))
  min-q : ( q : DNP ( m * nε ` loc ) )
    → dgapP ( m * nε ` loc ) ( xs , ys )
       Nat.≤ dgapP ( m * nε ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst (λ z → z Nat.≤ dgapP ( m * nε ` loc )
                                  ( proj₁ q , proj₁ (proj₂ q) ))
              (sym eq-gap) z≤n

-- helper: at a NON-derivable, unequal forest pair over a body with no
--   DNP pair (and a decided body tree equality), the difference is a
--   non-empty forest sum: wlen xs + minLen ≤ wlen ys.
-- Used by: lift-dmin.
★-dnp-bound : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { i : ℕ }
  → ( mi : MinLen m i ) → ( ¬dnp : ¬ DNP m )
  → ( eq? : ( u v : U m ) → Dec ( u ≡ v ) )
  → ( xs ys : List ( U m ) )
  → ( ¬d : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs
             >ᵍ ListU {m} {nε} {loc} ys ) )
  → ( ¬e : ¬ ( ListU {m} {nε} {loc} xs ≡ ListU {m} {nε} {loc} ys ) )
  → wlen {m} xs Nat.+ i Nat.≤ wlen {m} ys
★-dnp-bound {m} {nε} {loc} mi ¬dnp eq? [] [] ¬d ¬e = ⊥-elim (¬e refl)
★-dnp-bound {m} {nε} {loc} mi ¬dnp eq? [] (y ∷ ys) ¬d ¬e
  = ≤-trans (len-MinLen mi y)
      (m≤m+n (length (proj₁ (flat {m} y))) (wlen {m} ys))
★-dnp-bound {m} {nε} {loc} mi ¬dnp eq? (x ∷ xs) [] ¬d ¬e
  = ⊥-elim (¬d (GreedyOrder.sub
                  (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs})))
★-dnp-bound {m} {nε} {loc} {i} mi ¬dnp eq? (x ∷ xs) (y ∷ ys) ¬d ¬e
  with eq? x y
... | yes e
    = subst (λ z → wlen {m} (x ∷ xs) Nat.+ i Nat.≤ wlen {m} z)
        (cong (λ w → w ∷ ys) e)
        (tail-step {m = m} {i = i} {x = x} {xs = ys} {ys = xs}
          (★-dnp-bound {m = m} {i = i} mi ¬dnp eq? xs ys
            (λ d → ¬d (GreedyOrder.sub (GreedyOrder.star-tail e d)))
            (λ d → ¬e (trans (cong (λ z → ListU {m} {nε} {loc} (x ∷ z))
                                   (ParseTree.inv-listU1 {m} {nε} {loc} xs ys d))
                             (cong (λ w → ListU {m} {nε} {loc} (w ∷ ys)) e)))))
... | no ¬xy
    = ⊥-elim (¬dnp ( x , ( y , ( ¬xy
                    , ( λ d₀ → ¬d (GreedyOrder.sub (GreedyOrder.star-head d₀)) )
                    ) ) ))

-- Purpose: the DGP of a star whose body has NO DNP pair (given as a
--   hypothesis, with a DECIDED body tree equality — U≟ at the star-free
--   body of §7's case): the minimum long-gap is minLen, realised by
--   ( [] , [minTree] ) — no star rule derives an empty LEFT forest.
-- Used by: dgpZ? (the none-branch of the body search).
-- Proof idea: ★-dnp-bound, induction on the forests: at a non-derivable
--   pair the heads are never ordered (star-head would derive it), so
--   with ¬ DNP m they cannot be UNEQUAL either; they are equal, the pair
--   reduces through star-tail, and the arithmetic is tail-step. The
--   endpoint is the empty left forest, where minLen bounds the non-empty
--   other side.
lift-dmin : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( ¬dnp : ¬ DNP m )
  → ( eq? : ( u v : U m ) → Dec ( u ≡ v ) )
  → DGP ( m * nε ` loc )
lift-dmin m nε loc ¬dnp eq? with minTree m
... | ( i , ( v , ( mi , ev ) ) )
    = ( ( xs , ( ys , ( ¬xy , ¬der ) ) ) , min-q )
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} []
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( v ∷ [] )
  ¬xy : ¬ ( xs ≡ ys )
  ¬xy ()
  ¬der : ¬ ( ( m * nε ` loc ) ⊢ xs >ᵍ ys )
  ¬der = no-ᵍ-nilL {m = m} {nε = nε} {loc = loc} {vs = v ∷ []}
  eq-gap : dgapP ( m * nε ` loc ) ( xs , ys ) ≡ i
  eq-gap = trans (cong₂ _∸_ (len-ListU {m} {nε} {loc} (v ∷ []))
                            (len-ListU {m} {nε} {loc} []))
             (trans (+-identityʳ (length (proj₁ (flat {m} v)))) ev)
  min-q : ( q : DNP ( m * nε ` loc ) )
    → dgapP ( m * nε ` loc ) ( xs , ys )
       Nat.≤ dgapP ( m * nε ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q ( ListU us , ( ListU vs , ( ¬e , ¬d ) ) )
    = subst (λ z → z Nat.≤ dgapP ( m * nε ` loc ) ( ListU us , ListU vs ))
        (sym eq-gap)
        ( subst (λ z → i Nat.≤ z)
            (sym (cong₂ _∸_ (len-ListU {m} {nε} {loc} vs)
                            (len-ListU {m} {nε} {loc} us)))
            ( subst (λ z → z Nat.≤ wlen {m} vs Nat.∸ wlen {m} us)
                (m+n∸m≡n (wlen {m} us) i)
                (∸-monoˡ-≤ (wlen {m} us)
                  (★-dnp-bound {m} {nε} {loc} mi ¬dnp eq? us vs ¬d ¬e)) ) )

-- helper: the none-evidence of the body search IS ¬ DNP at a star-free
--   regex (every tree of it is listed).
¬dnp : ( r : RE ) → ( sf : StarFree r )
  → ( ( q : U r × U r ) → q ∈l allPairs (allTrees r sf) → DNPP r sf q → ⊥ )
  → ¬ DNP r
¬dnp r sf noq ( u , ( v , q ) )
  = noq ( u , v ) (allPairs∈ (allTrees r sf) (allTrees∈ r sf u) (allTrees∈ r sf v))
       q

-- the decision value of sf? is consumed by PLAIN clauses (§6 style):
-- star-free bodies go through the finite search (both verdicts usable),
-- starful bodies take the DNP pair that dnp? always finds there.
dgpZ-★ : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → Dec ( StarFree m ) → Maybe ( DGP ( m * nε ` loc ) )
dgpZ-★ m nε loc (no ¬sf) with dnp? m
... | nothing = nothing
... | just ( w₁ , ( w₂ , ( ¬e , ¬d ) ) )
    = just ( lift-d0 m nε loc w₁ w₂ ¬e ¬d )
dgpZ-★ m nε loc (yes sf) with dgpSR m sf
... | found ( w₁ , w₂ ) _ ( ¬e , ¬d ) _
    = just ( lift-d0 m nε loc w₁ w₂ ¬e ¬d )
... | none noq
    = just ( lift-dmin m nε loc (¬dnp m sf noq) (U≟ m sf) )

-- Purpose: DGP of a star, for EVERY body. With a body DNP pair the
--   minimum long-gap is 0 (lift-d0) — and a starful body always HAS one
--   (dnp? is complete at stars: dnp-★ of StarBound §9). Over a
--   STAR-FREE body without one it is minLen (lift-dmin, the ¬ DNP
--   evidence read off the same search).
-- Used by: lp-●-full (star root left), the §6 checks.
dgpZ? : ( l : RE ) → Maybe ( DGP l )
dgpZ? ε = nothing
dgpZ? ( $ c ` loc ) = nothing
dgpZ? ( l + s ` loc ) = nothing
dgpZ? ( l ● s ` loc ) = nothing
dgpZ? ( m * nε ` loc ) = dgpZ-★ m nε loc (sf? m)

-- Purpose: the ● LongPair fallback, COMPLETE when the left factor is
--   star-free or a STAR root (any body): the MINIMAL-gapᴸ pair realises
--   the residual exactly when any pair does. At a left factor that is a
--   +/● node containing a star, dgpZ? computes nothing and the sampled
--   path is used — exactness there is §7 item 1.
-- Used by: the headline Dec (open); replaces lp-●-right of Descend §7
--   at those left factors.
-- the decision value of sf? is consumed by PLAIN clauses (as in §6).
lp-●-go : ∀ { l s : RE } { loc : ℕ }
  → Dec ( StarFree l ) → Maybe ( LongPair ( l ● s ` loc ) )
lp-●-go {l} {s} {loc} (yes sf) with dgp? l sf
... | nothing = nothing
... | just ( p , _ ) with lp-●-right {l} {s} {loc} (just p)
...   | nothing = nothing
...   | just w = just w
lp-●-go {l} {s} {loc} (no ¬sf) with dgpZ? l
... | nothing = lp-●-right {l} {s} {loc} (dnp? l)
... | just ( p , _ ) with lp-●-right {l} {s} {loc} (just p)
...   | nothing = nothing
...   | just w = just w

lp-●-full : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( LongPair ( l ● s ` loc ) )
lp-●-full {l} {s} {loc} = lp-●-go {l} {s} {loc} (sf? l)

-- Xl HAS a minimal-diff DNP pair: the two length-2 trees (diff 0)
dgp-Xl : is-just (dgp? Xl sf-Xl) ≡ true
dgp-Xl = refl

-- s1: minLen 2, maxLen 3 — spread 1. The SAMPLED dnp? at Xl picks the
-- shortest-tree pair (diff 1): 1 is not below the spread, so the
-- sampled fallback says nothing; the length-2/length-2 pair (diff 0)
-- realises the LongPair — the complete search computes it.
s1 : RE
s1 = ( ( $ 'p' ` 130 ) ● ( $ 'q' ` 131 ) ` 132 )
     + ( ( $ 'r' ` 133 ) ● ( ( $ 's' ` 134 ) ● ( $ 't' ` 135 ) ` 140 ) ` 136 )
     ` 137

fulllp-X : is-just (lp-●-full {Xl} {s1} { 138 }) ≡ true
fulllp-X = refl

old-misses-lp : is-just (lp-●-right {Xl} {s1} { 138 } (dnp? Xl)) ≡ false
old-misses-lp = refl

-- spread 0 (ax): min diff 0 is not below 0 — nothing, exactly
fulllp-no : is-just (lp-●-full {Xl} {ax} { 139 }) ≡ false
fulllp-no = refl

-- ===== the star DGP: star-★-mb2 has a body (mb2, a choice) with a DNP
--   pair, so its minimum long-gap is 0 (the swap forests). The sampled
--   dnp? at the star lifts the BODY pair ([u] , [v]) whose diff is 1 —
--   not below the spread 1 of s1 — while the exact value realises the
--   LongPair. =====

dgpZ-mb2★ : is-just (dgpZ? star-★-mb2) ≡ true
dgpZ-mb2★ = refl

fulllp-★ : is-just (lp-●-full {star-★-mb2} {s1} { 149 }) ≡ true
fulllp-★ = refl

old-misses-lp-★ : is-just ( lp-●-right {star-★-mb2} {s1} { 149 }
                              (dnp? star-★-mb2) ) ≡ false
old-misses-lp-★ = refl

-- spread 0 (ax): the diff-0 minimum is not below 0 — nothing, and now
-- by the minimality of the computed DGP, not by a failed sample.
fulllp-★-no : is-just (lp-●-full {star-★-mb2} {ax} { 150 }) ≡ false
fulllp-★-no = refl

-- ===== the star DGP over a DNP-FREE body: see the end of §6 (b2b★ is
--   introduced with the minLen MGP checks below). =====

-- ===== one star layer, exactly: XS = Xl * nε. The body Xl HAS a gap-0
-- ordered pair (the cross pair of §5), so the star's MGP is gap-0 by
-- lift-0; the sampled NRP at XS (star-cons-nil on the shortest tree)
-- has gap 1 and misses the residual against mb2 (spread 1). =====

nε-Xl : ε∉ Xl
nε-Xl = ε∉_+_ (ε∉fst ε∉$) nε-mb2

XS : RE
XS = Xl * nε-Xl ` 140

mgpZ-XS : is-just (mgpZ? XS) ≡ true
mgpZ-XS = refl

full-ZX : is-just (sp-●-full {XS} {mb2} { 141 }) ≡ true
full-ZX = refl

old-misses-ZX : is-just (sp-●-right {XS} {mb2} { 141 } (nrp? XS)) ≡ false
old-misses-ZX = refl

-- the general case: star-★-mb2 has a gap-1 body, no gap-0 body pair —
-- the swap-tail pair still gives the gap-0 MGP, so the residual is
-- decided while the sampled nrp? (gap minLen 1 versus spread 1) says
-- nothing.
mgpZ-★ : is-just (mgpZ? star-★-mb2) ≡ true
mgpZ-★ = refl

full-★ : is-just (sp-●-full {star-★-mb2} {mb2} { 142 }) ≡ true
full-★ = refl

old-misses-★ : is-just ( sp-●-right {star-★-mb2} {mb2} { 142 }
                           (nrp? star-★-mb2) ) ≡ false
old-misses-★ = refl

-- ===== the minLen case: a body with NO derivation (b2b: two letters in
--   series — neither factor has one, so rp? says no). The star minimum
--   is minLen b2b = 2, realised by ([minTree] , []), and the
--   minimality is carried by ★-min-bound. =====

nε-b2b : ε∉ b2b
nε-b2b = ε∉fst ε∉$

b2b★ : RE
b2b★ = b2b * nε-b2b ` 145

-- the computed minimum GAP is exactly minLen b2b
gapOf : ( r : RE ) → MGP r → ℕ
gapOf r p = gapP r ( proj₁ (proj₁ p) , proj₁ (proj₂ (proj₁ p)) )

mgapZ : ( l : RE ) → Maybe ℕ
mgapZ l with mgpZ? l
... | nothing = nothing
... | just p  = just ( gapOf l p )

mgap-b2b★ : mgapZ b2b★ ≡ just 2
mgap-b2b★ = refl

-- s1 ● over it: min gap 2 is not below the spread 1 of s1 — nothing,
-- and this time the verdict is EXACT (the minimality proof rules out
-- every other pair, not just the ones the search sampled).
full-b2b★ : is-just (sp-●-full {b2b★} {s1} { 148 }) ≡ false
full-b2b★ = refl

-- the DUAL of that case: b2b has ONE tree, so it has no DNP pair, and
-- the star minimum long-gap is minLen b2b = 2, realised by
-- ( [] , [minTree] ). s3 = s1 ● (s1 ● s1) has minLen 6, maxLen 9 —
-- spread 3 — so 2 IS below it and the LongPair is realised.
s3 : RE
s3 = s1 ● ( s1 ● s1 ` 152 ) ` 153

dgapOf : ( r : RE ) → DGP r → ℕ
dgapOf r p = dgapP r ( proj₁ (proj₁ p) , proj₁ (proj₂ (proj₁ p)) )

dgapZ : ( l : RE ) → Maybe ℕ
dgapZ l with dgpZ? l
... | nothing = nothing
... | just p  = just ( dgapOf l p )

dgap-b2b★ : dgapZ b2b★ ≡ just 2
dgap-b2b★ = refl

-- min long-gap 2 is not below the spread 1 of s1 — exact nothing
fulllp-b2b★ : is-just (lp-●-full {b2b★} {s1} { 154 }) ≡ false
fulllp-b2b★ = refl

-- and it IS below the spread 3 of s3: the minLen pair realises the
-- LongPair, while the sampled path has no body pair to lift at all.
fulllp-b2b★-yes : is-just (lp-●-full {b2b★} {s3} { 155 }) ≡ true
fulllp-b2b★-yes = refl

-- the sampled path at the star: dnp? is now complete there (dnp-★: a
-- forest and its own head repeated), so a pair exists and at s3 it even
-- realises a LongPair — its diff happens to equal the minimum here. The
-- exact value is what makes the s1 verdict above EXACT, not a sample.
sampled-pair-b2b★ : is-just ( lp-●-right {b2b★} {s3} { 155 }
                                (dnp? b2b★) ) ≡ true
sampled-pair-b2b★ = refl

-- ===== a star over a STARFUL body: m2 = b2b ● b2b★ (ε-free, not
--   star-free), so dnp? m2 finds the padded repetition pair and the
--   star minimum long-gap is 0. =====

nε-m2 : ε∉ ( b2b ● b2b★ ` 157 )
nε-m2 = ε∉fst nε-b2b

m2★ : RE
m2★ = ( b2b ● b2b★ ` 157 ) * nε-m2 ` 158

dgpZ-m2★ : is-just (dgpZ? m2★) ≡ true
dgpZ-m2★ = refl

dgap-m2★ : dgapZ m2★ ≡ just 0
dgap-m2★ = refl

-- the mirror on the NRP side: the star MGP over the same starful body
-- is 0 too (rp? is complete at ●/★, and lift-swap needs no
-- star-freeness), and the gap-0 NRP pair realises the ShortPair
-- residual at mb2 (spread 1).
mgap-m2★ : mgapZ m2★ ≡ just 0
mgap-m2★ = refl

fullsp-m2★ : is-just (sp-●-full {m2★} {mb2} { 159 }) ≡ true
fullsp-m2★ = refl

-- ===== MGP/DGP at ● over a left factor with NO related pair. The
-- seq₁ branch of an ordered pair at (l ● s) needs a related pair at
-- l, so with ¬ RP l the NRP pairs ARE exactly the seq₂-lifts of the
-- NRP pairs of s: the MGP follows from MGP s (padded by anyTree), and
-- likewise the DGP under a uniqueness hypothesis on the left trees.
-- rp? is complete at ●, so the hypothesis is a decision — the flagged
-- case m2 = b2b ● b2b★ (b2b has no derivation) is exactly this shape.
-- The right-factor residual then runs COMPLETELY on this data. =====

-- helper: right-injectivity of PairU (rigid left argument).
-- Used by: dnp-●ʳ-pad.
PairU-injʳ : ∀ { l s : RE } { loc : ℕ } { e : U l } { u v : U s }
  → PairU {l} {s} {loc} e u ≡ PairU e v → u ≡ v
PairU-injʳ refl = refl

-- helper: seq₂-lift of an NRP pair through ● at a FIXED left tree.
-- Used by: mgp-●ʳ.
nrp-●ʳ-pad : ∀ { l s : RE } { loc : ℕ } { e : U l } → ( p : NRP s )
  → NRP ( l ● s ` loc )
nrp-●ʳ-pad {l} {s} {loc} {e} ( u , ( v , ( d , le ) ) )
  = PairU {l} {s} {loc} e u , ( PairU {l} {s} {loc} e v
    , ( GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc} {e} {e} {u} {v} refl d)
      , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {e} {v}))
                   (sym (flat-PairU-len {l} {s} {loc} {e} {u}))
                   (+-mono-≤ ≤-refl le) ) )

-- helper: the gap of the padded pair IS the gap of the pair (the
--   equal left trees cancel).
-- Used by: mgp-●ʳ.
gap-●-pad : ∀ { l s : RE } { loc : ℕ } { e : U l } ( p : NRP s )
  → gapP ( l ● s ` loc )
      ( proj₁ (nrp-●ʳ-pad {l} {s} {loc} {e} p)
      , proj₁ (proj₂ (nrp-●ʳ-pad {l} {s} {loc} {e} p) ) )
    ≡ gapP s ( proj₁ p , proj₁ (proj₂ p) )
gap-●-pad {l} {s} {loc} {e} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {e} {u})
                           (flat-PairU-len {l} {s} {loc} {e} {v}))
          ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} e)))
             (length (proj₁ (flat {s} u))) (length (proj₁ (flat {s} v))))

-- helper: inversion of an ordered pair at ● under ¬ RP l: the seq₁
--   case would BE a related pair of l; the seq₂ case re-reads the
--   pair at s, with its gap below the gap of the original.
-- Used by: mgp-●ʳ.
inv-NRP-● : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ RP l ) → ( q : NRP ( l ● s ` loc ) )
  → Σ[ q₂ ∈ NRP s ]
      ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
      Nat.≤ gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
inv-NRP-● {l} {s} {loc} ¬rl ( u , ( v , ( d , le ) ) )
  with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d
...   | inj₁ d₁ = ⊥-elim (¬rl ( u₁ , ( v₁ , d₁ ) ))
...   | inj₂ ( e₁₂ , d₂ ) = ( u₂ , ( v₂ , ( d₂ , le₂ ) ) ) , gap≤
  where
  le₀ : ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
        Nat.≤
        ( length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} u₂)) )
  le₀ = subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                   (flat-PairU-len {l} {s} {loc} {u₁} {u₂}) le
  le₁ : ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
        Nat.≤
        ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} u₂)) )
  le₁ = subst ( λ z →
            ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
              Nat.≤ z Nat.+ length (proj₁ (flat {s} u₂)) )
            (cong ( λ x → length (proj₁ (flat {l} x)) ) e₁₂) le₀
  le₂ : length (proj₁ (flat {s} v₂)) Nat.≤ length (proj₁ (flat {s} u₂))
  le₂ = +-cancelˡ-≤ (length (proj₁ (flat {l} v₁)))
          (length (proj₁ (flat {s} v₂))) (length (proj₁ (flat {s} u₂))) le₁
  gap≤ : gapP s ( u₂ , v₂ )
    Nat.≤ gapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                               , PairU {l} {s} {loc} v₁ v₂ )
  gap≤ = subst ( λ z → gapP s ( u₂ , v₂ ) Nat.≤ z )
      (sym (trans (cong₂ _∸_
              (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
              (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
            (trans (cong ( λ w → ( length (proj₁ (flat {l} u₁))
                                  Nat.+ length (proj₁ (flat {s} u₂)) )
                              Nat.∸
                            ( w Nat.+ length (proj₁ (flat {s} v₂)) ) )
                   (cong ( λ x → length (proj₁ (flat {l} x)) ) (sym e₁₂)))
              ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} u₁)))
                 (length (proj₁ (flat {s} u₂)))
                 (length (proj₁ (flat {s} v₂)))))))
      ≤-refl

-- helper: the seq₂ branch of inv-●-der, kept as DATA: a `●` ordered
--   pair whose LEFT components are EQUAL re-reads as an ordered pair of
--   the RIGHT factor, with its gap below the node's. The same
--   computation as inv-NRP-● with the ¬ RP l premise replaced by the
--   branch equation — the caller has already chosen the branch, so the
--   seq₁ branch never appears.
-- Used by: ●-min-★ (SumCompose §6.2).
inv-NRP-●ˢ : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( le : ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
           Nat.≤
           ( length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} u₂)) ) )
  → ( e₁₂ : u₁ ≡ v₁ )
  → ( d₂ : s ⊢ u₂ >ᵍ v₂ )
  → Σ[ q₂ ∈ NRP s ]
      ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
      Nat.≤ gapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                                 , PairU {l} {s} {loc} v₁ v₂ ) )
inv-NRP-●ˢ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} le e₁₂ d₂
  = ( u₂ , ( v₂ , ( d₂ , le₂ ) ) ) , gap≤
  where
  le₁ : ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
        Nat.≤
        ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} u₂)) )
  le₁ = subst ( λ z →
            ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) )
              Nat.≤ z Nat.+ length (proj₁ (flat {s} u₂)) )
            (cong ( λ x → length (proj₁ (flat {l} x)) ) e₁₂) le
  le₂ : length (proj₁ (flat {s} v₂)) Nat.≤ length (proj₁ (flat {s} u₂))
  le₂ = +-cancelˡ-≤ (length (proj₁ (flat {l} v₁)))
          (length (proj₁ (flat {s} v₂))) (length (proj₁ (flat {s} u₂))) le₁
  gap≤ : gapP s ( u₂ , v₂ )
    Nat.≤ gapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                               , PairU {l} {s} {loc} v₁ v₂ )
  gap≤ = subst ( λ z → gapP s ( u₂ , v₂ ) Nat.≤ z )
      (sym (trans (cong₂ _∸_
              (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
              (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
            (trans (cong ( λ w → ( length (proj₁ (flat {l} u₁))
                                  Nat.+ length (proj₁ (flat {s} u₂)) )
                              Nat.∸
                            ( w Nat.+ length (proj₁ (flat {s} v₂)) ) )
                   (cong ( λ x → length (proj₁ (flat {l} x)) ) (sym e₁₂)))
              ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} u₁)))
                 (length (proj₁ (flat {s} u₂)))
                 (length (proj₁ (flat {s} v₂)))))))
      ≤-refl

-- Purpose: the MGP of a concatenation whose LEFT factor has no
--   related pair (rp? is complete at ●): exactly the seq₂-lift of
--   the MGP of the right factor, padded by anyTree.
-- Used by: mgpAny?, the checks below (m2 = b2b ● b2b★).
mgp-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ RP l ) → ( p : MGP s ) → MGP ( l ● s ` loc )
mgp-●ʳ {l} {s} {loc} ¬rl ( p , best )
  = nrp-●ʳ-pad {l} {s} {loc} {anyTree l} p , min-q
  where
  min-q : ( q : NRP ( l ● s ` loc ) )
    → gapP ( l ● s ` loc )
        ( proj₁ (nrp-●ʳ-pad {l} {s} {loc} {anyTree l} p)
        , proj₁ (proj₂ (nrp-●ʳ-pad {l} {s} {loc} {anyTree l} p) ) )
      Nat.≤ gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst ( λ z → z Nat.≤
                gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
    (sym (gap-●-pad {l} {s} {loc} {anyTree l} p))
    (≤-trans (best (proj₁ (inv-NRP-● ¬rl q)))
       (proj₂ (inv-NRP-● ¬rl q)))

-- ===== ● with a SINGLE-VALUED right factor: the seq₁ lift is EXACT =====

-- Purpose: every tree of r has the same flat length n. At such a
--   right factor the seq₁ padding CANCELS in both the NRP slack and
--   the gap, and (with ¬ RP s, decided by the complete `rp?`) the
--   inversion inv-●-der makes the node's ordered pairs exactly the
--   seq₁-lifts of the left's — so the left MGP transports.
-- Used by: flatVal?, mgp-●ˡ-flat, ●-goM-r (SumCompose).
flatVal : RE → ℕ → Set
flatVal r n = ( u : U r ) → length (proj₁ (flat {r} u)) ≡ n

-- helper: the flat length of the ε-tree is 0.  Used by: flatVal?.
fv-ε : flatVal RE.ε zero
fv-ε EmptyU = refl

-- helper: the flat length of a letter tree is 1.  Used by: flatVal?.
fv-$ : ∀ { c loc } → flatVal ( $ c ` loc ) (suc zero)
fv-$ (LetterU c) = refl

-- Purpose: compute a single flat length when one exists: ε (0), a
--   letter (1), a sum of two factors with the SAME value, a
--   concatenation (the sum of the values). A star is never
--   single-valued (the empty forest has length 0, a one-tree forest
--   has length ≥ 1) — reported as `nothing`. A sum whose factors
--   disagree or are unknown is conservatively `nothing`.
-- Used by: ●-goM-r (SumCompose).
flatVal? : ( r : RE ) → Maybe ( Σ[ n ∈ ℕ ] ( flatVal r n ) )
flatVal? RE.ε          = just ( zero , fv-ε )
flatVal? ( $ c ` loc ) = just ( suc zero , fv-$ )
flatVal? ( l + s ` loc ) with flatVal? l | flatVal? s
... | just ( n₁ , fl ) | just ( n₂ , fs ) with n₁ ≟ n₂
...   | yes refl = just ( n₁ , λ { (LeftU u)  → trans (flat-LeftU-len {l} {s} {loc} {u})
                                          (fl u)
                                ; (RightU v) → trans (flat-RightU-len {l} {s} {loc} {v})
                                          (fs v) } )
...   | no  _    = nothing
flatVal? ( l + s ` loc ) | _ | _ = nothing
flatVal? ( l ● s ` loc ) with flatVal? l | flatVal? s
... | just ( n₁ , fl ) | just ( n₂ , fs )
    = just ( n₁ + n₂
           , λ { (PairU u v) → trans (flat-PairU-len {l} {s} {loc} {u} {v})
                                      (cong₂ _+_ (fl u) (fs v)) } )
... | _ | _ = nothing
flatVal? ( m * nε ` loc ) = nothing

-- helper: seq₁-lift of an NRP pair through ● at a FIXED right tree.
-- Used by: mgp-●ˡ-flat.
nrp-●ˡ-pad : ∀ { l s : RE } { loc : ℕ } { w : U s } → ( p : NRP l )
  → NRP ( l ● s ` loc )
nrp-●ˡ-pad {l} {s} {loc} {w} ( u , ( v , ( d , le ) ) )
  = PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v w
    , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w} d)
      , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                   (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                   (+-mono-≤ le ≤-refl) ) )

-- helper: the gap of the seq₁-padded pair IS the gap of the pair
--   (the equal right trees cancel).  Used by: mgp-●ˡ-flat.
gap-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s } ( p : NRP l )
  → gapP ( l ● s ` loc )
      ( proj₁ (nrp-●ˡ-pad {l} {s} {loc} {w} p)
      , proj₁ (proj₂ (nrp-●ˡ-pad {l} {s} {loc} {w} p) ) )
    ≡ gapP l ( proj₁ p , proj₁ (proj₂ p) )
gap-●-padˡ {l} {s} {loc} {w} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {w})
                     (flat-PairU-len {l} {s} {loc} {v} {w}))
      (trans (cong₂ _∸_
          (+-comm (length (proj₁ (flat {l} u)))
                  (length (proj₁ (flat {s} w))))
          (+-comm (length (proj₁ (flat {l} v)))
                  (length (proj₁ (flat {s} w)))))
        ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {s} w)))
           (length (proj₁ (flat {l} u))) (length (proj₁ (flat {l} v)))))

-- helper: the length bookkeeping of the FIT construction: a pair of the
--   LEFT at gap g together with TWO trees of the RIGHT whose lengths
--   differ by g gives the two node trees the SAME length.
-- Used by: nrp-●ˡ-fit, gap-●ˡ-fit.
len-●-fit : ∀ { l s : RE } { u v : U l } { u₂ v₂ : U s }
  → ( le : length (proj₁ (flat {l} v)) Nat.≤ length (proj₁ (flat {l} u)) )
  → ( eq : length (proj₁ (flat {s} v₂))
           ≡ ( length (proj₁ (flat {l} u)) Nat.∸
               length (proj₁ (flat {l} v)) )
               Nat.+ length (proj₁ (flat {s} u₂)) )
  → length (proj₁ (flat {l} v)) Nat.+ length (proj₁ (flat {s} v₂))
    ≡ length (proj₁ (flat {l} u)) Nat.+ length (proj₁ (flat {s} u₂))
len-●-fit {l} {s} {u} {v} {u₂} {v₂} le eq
    = trans (cong ( λ z → length (proj₁ (flat {l} v)) Nat.+ z ) eq)
      (trans (sym (+-assoc (length (proj₁ (flat {l} v)))
                           (length (proj₁ (flat {l} u)) Nat.∸
                            length (proj₁ (flat {l} v)))
                           (length (proj₁ (flat {s} u₂)))))
        (cong ( λ z → z Nat.+ length (proj₁ (flat {s} u₂)) )
              (m+[n∸m]≡n le)))

-- helper: the seq₁-lift of a LEFT pair at TWO DIFFERENT trees of the
--   right. `seq₁` asks NOTHING of the right components — unlike
--   `nrp-●ˡ-pad`, which repeats one tree so that its length cancels,
--   this construction USES their difference: with `eq` the right's
--   extra length cancels the left pair's gap and the node pair sits at
--   gap zero. The MGP twin of the DGP rule `dgp-●-fit` (SumCompose §6).
-- Used by: ZeroGap-●-fit (SumDriver §6.5).
nrp-●ˡ-fit : ∀ { l s : RE } { loc : ℕ } { u₂ v₂ : U s }
  → ( p : NRP l )
  → ( eq : length (proj₁ (flat {s} v₂))
           ≡ gapP l ( proj₁ p , proj₁ (proj₂ p) )
               Nat.+ length (proj₁ (flat {s} u₂)) )
  → NRP ( l ● s ` loc )
nrp-●ˡ-fit {l} {s} {loc} {u₂} {v₂} ( u , ( v , ( d , le ) ) ) eq
  = PairU {l} {s} {loc} u u₂ , ( PairU {l} {s} {loc} v v₂
    , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {u₂} {v₂} d)
      , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {v₂}))
                   (sym (flat-PairU-len {l} {s} {loc} {u} {u₂}))
                   (subst₂ _≤_ (sym (len-●-fit {l} {s} {u} {v} {u₂} {v₂} le eq))
                               refl ≤-refl) ) )

-- helper: the gap of that pair is ZERO.  Used by: ZeroGap-●-fit.
gap-●ˡ-fit : ∀ { l s : RE } { loc : ℕ } { u₂ v₂ : U s }
  → ( p : NRP l )
  → ( eq : length (proj₁ (flat {s} v₂))
           ≡ gapP l ( proj₁ p , proj₁ (proj₂ p) )
               Nat.+ length (proj₁ (flat {s} u₂)) )
  → gapP ( l ● s ` loc )
      ( proj₁ (nrp-●ˡ-fit {l} {s} {loc} {u₂} {v₂} p eq)
      , proj₁ (proj₂ (nrp-●ˡ-fit {l} {s} {loc} {u₂} {v₂} p eq)) )
    ≡ zero
gap-●ˡ-fit {l} {s} {loc} {u₂} {v₂} ( u , ( v , ( _ , le ) ) ) eq
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {u₂})
                     (flat-PairU-len {l} {s} {loc} {v} {v₂}))
      (trans (cong ( λ z → ( length (proj₁ (flat {l} u))
                             Nat.+ length (proj₁ (flat {s} u₂)) )
                           Nat.∸ z )
                   (len-●-fit {l} {s} {u} {v} {u₂} {v₂} le eq))
        (n∸n≡0 ( length (proj₁ (flat {l} u)) Nat.+ length (proj₁ (flat {s} u₂)) )))

-- helper: inversion of an ordered pair at ● under a single-valued
--   right factor with NO related pair: the seq₂ case is excluded;
--   the seq₁ case re-reads the pair at l, its gap equal to the
--   node's (the padding cancels).
-- Used by: mgp-●ˡ-flat, ●-goM-r (the ¬NRP arm).
inv-NRP-●ˡ-flat : ∀ { l s : RE } { loc : ℕ } { n : ℕ }
  → ( ¬rs : ¬ RP s ) → ( fv : flatVal s n )
  → ( q : NRP ( l ● s ` loc ) )
  → Σ[ q₁ ∈ NRP l ]
      ( gapP l ( proj₁ q₁ , proj₁ (proj₂ q₁) )
      Nat.≤ gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
inv-NRP-●ˡ-flat {l} {s} {loc} {n} ¬rs fv ( u , ( v , ( d , le ) ) )
  with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d
...   | inj₁ d₁ = ( u₁ , ( v₁ , ( d₁ , le₁ ) ) ) , gap≤
  where
  le₁ : length (proj₁ (flat {l} v₁)) Nat.≤ length (proj₁ (flat {l} u₁))
  le₁ = +-cancelˡ-≤ n (length (proj₁ (flat {l} v₁)))
          (length (proj₁ (flat {l} u₁)))
          (subst₂ _≤_
             (trans (cong (length (proj₁ (flat {l} v₁)) +_) (fv v₂))
                    (+-comm (length (proj₁ (flat {l} v₁))) n))
             (trans (cong (length (proj₁ (flat {l} u₁)) +_) (fv u₂))
                    (+-comm (length (proj₁ (flat {l} u₁))) n))
             (subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                         (flat-PairU-len {l} {s} {loc} {u₁} {u₂}) le))
  gap≤ : gapP l ( u₁ , v₁ )
    Nat.≤ gapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                               , PairU {l} {s} {loc} v₁ v₂ )
  gap≤ = subst ( λ z → gapP l ( u₁ , v₁ ) Nat.≤ z )
      (sym (trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
                              (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
             (trans (cong₂ _∸_ (cong (length (proj₁ (flat {l} u₁)) +_) (fv u₂))
                                (cong (length (proj₁ (flat {l} v₁)) +_) (fv v₂)))
               (trans (cong₂ _∸_
                   (+-comm (length (proj₁ (flat {l} u₁))) n)
                   (+-comm (length (proj₁ (flat {l} v₁))) n))
                 ([m+n]∸[m+o]≡n∸o n (length (proj₁ (flat {l} u₁)))
                    (length (proj₁ (flat {l} v₁))))))))
      ≤-refl
...   | inj₂ ( e₁₂ , d₂ ) = ⊥-elim (¬rs ( u₂ , ( v₂ , d₂ ) ))

-- Purpose: the MGP of a concatenation whose RIGHT factor is
--   single-valued and has NO related pair: exactly the seq₁-lift of
--   the MGP of the LEFT factor (the rule of mgp-●ʳ, mirrored and
--   made EXACT by the cancelling padding).
-- Used by: ●-goM-r (SumCompose).
mgp-●ˡ-flat : ∀ { l s : RE } { loc : ℕ } { n : ℕ }
  → ( q : MGP l ) → ( ¬rs : ¬ RP s ) → ( fv : flatVal s n )
  → MGP ( l ● s ` loc )
mgp-●ˡ-flat {l} {s} {loc} {n} ( p , best ) ¬rs fv
  = nrp-●ˡ-pad {l} {s} {loc} {anyTree s} p , min-q
  where
  min-q : ( q : NRP ( l ● s ` loc ) )
    → gapP ( l ● s ` loc )
        ( proj₁ (nrp-●ˡ-pad {l} {s} {loc} {anyTree s} p)
        , proj₁ (proj₂ (nrp-●ˡ-pad {l} {s} {loc} {anyTree s} p) ) )
      Nat.≤ gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst ( λ z → z Nat.≤
                gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
    (sym (gap-●-padˡ {l} {s} {loc} {anyTree s} p))
    (≤-trans (best (proj₁ (inv-NRP-●ˡ-flat {l} {s} {loc} {n} ¬rs fv q)))
       (proj₂ (inv-NRP-●ˡ-flat {l} {s} {loc} {n} ¬rs fv q)))

-- helper: DNP pairs lift through ● at a FIXED left tree, under
--   ¬ RP l (no length fields; a derivation of the padded pair is a
--   derivation at l or at s).
-- Used by: dgp-●ʳ.
dnp-●ʳ-pad : ∀ { l s : RE } { loc : ℕ } { e : U l }
  → ( ¬rl : ¬ RP l ) → ( p : DNP s ) → DNP ( l ● s ` loc )
dnp-●ʳ-pad {l} {s} {loc} {e} ¬rl ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  = PairU {l} {s} {loc} e u , ( PairU {l} {s} {loc} e v
    , ( ( λ eq → ¬e₁ (PairU-injʳ eq) ) , ¬der ) )
  where
  ¬der : ¬ ( ( l ● s ` loc ) ⊢ PairU e u >ᵍ PairU e v )
  ¬der d with inv-●-der {l} {s} {loc} {e} {e} {u} {v} d
  ... | inj₁ d₁ = ⊥-elim (¬rl ( e , ( e , d₁ ) ))
  ... | inj₂ ( e₁₂ , d₂ ) = ¬d₁ d₂

-- helper: the long-gap of the padded pair IS the long-gap of the pair.
-- Used by: dgp-●ʳ.
dgap-●-pad : ∀ { l s : RE } { loc : ℕ } { e : U l }
  → ( ¬rl : ¬ RP l ) → ( p : DNP s )
  → dgapP ( l ● s ` loc )
      ( proj₁ (dnp-●ʳ-pad {l} {s} {loc} {e} ¬rl p)
      , proj₁ (proj₂ (dnp-●ʳ-pad {l} {s} {loc} {e} ¬rl p) ) )
    ≡ dgapP s ( proj₁ p , proj₁ (proj₂ p) )
dgap-●-pad {l} {s} {loc} {e} ¬rl ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {e} {v})
                           (flat-PairU-len {l} {s} {loc} {e} {u}))
          ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} e)))
             (length (proj₁ (flat {s} v))) (length (proj₁ (flat {s} u))))

-- ===== The uniqueness hypothesis of inv-DNP-●, COMPUTED. =====

-- Purpose: r has AT MOST ONE parse tree. Decided structurally: YES at
--   ε, at a letter and at ● over unique factors; NO at `+` (the two
--   injections are distinct) and at ★ (the empty forest against a
--   one-tree forest). Together with the complete `rp?` this makes the
--   hypothesis of `inv-DNP-●`/`dgp-●ʳ` computed data, so the DGP side
--   of a `●` composition is no longer an open item.
-- Used by: ●-goD (SumCompose), the §6 checks.
Uniq : RE → Set
Uniq r = ( u v : U r ) → u ≡ v

-- helper: left-injectivity of PairU (matching refl unifies the right
--   arguments too).
-- Used by: uniq?.
PairU-injˡ : ∀ { l s : RE } { loc : ℕ } { u v : U l } { w z : U s }
  → PairU {l} {s} {loc} u w ≡ PairU {l} {s} {loc} v z → u ≡ v
PairU-injˡ refl = refl

-- helper: the sum injections are distinct; a star forest is distinct
--   from its own extension (no-confusion at the index).
-- Used by: uniq?.
LeftU≢RightU : ∀ { l s : RE } { loc : ℕ } { u : U l } { v : U s }
  → ¬ ( LeftU {l} {s} {loc} u ≡ RightU {l} {s} {loc} v )
LeftU≢RightU ()

ListU-≢ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } ( w : U m )
  → ¬ ( ListU {m} {nε} {loc} [] ≡ ListU {m} {nε} {loc} (w ∷ []) )
ListU-≢ {m} {nε} {loc} w ()

-- helper: the YES cases, one per shape (constructor patterns need a
--   known index, so they are stated as top-level clauses, not as
--   lambda patterns).
-- Used by: uniq?.
uniq-ε : Uniq ε
uniq-ε EmptyU EmptyU = refl

uniq-$ : ∀ { c loc } → Uniq ( $ c ` loc )
uniq-$ (LetterU c) (LetterU c) = refl

uniq-● : ∀ { l s : RE } { loc : ℕ } → Uniq l → Uniq s → Uniq ( l ● s ` loc )
uniq-● {l} {s} {loc} ul us (PairU u₁ u₂) (PairU v₁ v₂)
  = cong₂ (PairU {l} {s} {loc}) (ul u₁ v₁) (us u₂ v₂)

uniq? : ( r : RE ) → Dec ( Uniq r )
uniq? ε = yes uniq-ε
uniq? ( $ c ` loc ) = yes uniq-$
uniq? ( l ● s ` loc ) with uniq? l | uniq? s
... | yes ul | yes us = yes (uniq-● {l} {s} {loc} ul us)
... | no ¬ul | _
    = no ( λ uq → ¬ul ( λ a b → PairU-injˡ
             (uq (PairU {l} {s} {loc} a (anyTree s))
                 (PairU {l} {s} {loc} b (anyTree s))) ) )
... | yes _ | no ¬us
    = no ( λ uq → ¬us ( λ a b → PairU-injʳ
             (uq (PairU {l} {s} {loc} (anyTree l) a)
                 (PairU {l} {s} {loc} (anyTree l) b))) )
uniq? ( l + s ` loc )
  = no ( λ uq → LeftU≢RightU
          (uq (LeftU {l} {s} {loc} (anyTree l))
              (RightU {l} {s} {loc} (anyTree s))) )
uniq? ( m * nε ` loc )
  = no ( λ uq → ListU-≢ {m} {nε} {loc} (anyTree m)
          (uq (ListU {m} {nε} {loc} [])
              (ListU {m} {nε} {loc} (anyTree m ∷ []))) )

-- helper: inversion of a long-gap pair at ● under ¬ RP l AND a
--   uniqueness hypothesis on the left trees (every left pair is
--   equal, so the components of the pair descend to the right factor
--   and the long-gap is preserved EXACTLY).
-- Used by: dgp-●ʳ.
inv-DNP-● : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ RP l ) → ( uniq : ( u v : U l ) → u ≡ v )
  → ( q : DNP ( l ● s ` loc ) )
  → Σ[ q₂ ∈ DNP s ]
      ( dgapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
      ≡ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
inv-DNP-● {l} {s} {loc} ¬rl uniq ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    = ( u₂ , ( v₂ , ( ¬e₂ , ¬d₂ ) ) ) , sym eg
  where
  e₁₂ : u₁ ≡ v₁
  e₁₂ = uniq u₁ v₁
  ¬e₂ : ¬ ( u₂ ≡ v₂ )
  ¬e₂ eq₂ = ¬e₁ (cong₂ (PairU {l} {s} {loc}) e₁₂ eq₂)
  ¬d₂ : ¬ ( s ⊢ u₂ >ᵍ v₂ )
  ¬d₂ d₂ = ¬d₁ (GreedyOrder.sub
            (GreedyOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e₁₂ d₂))
  eg : dgapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                             , PairU {l} {s} {loc} v₁ v₂ )
    ≡ dgapP s ( u₂ , v₂ )
  eg = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                              (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
      (trans (cong ( λ w → ( w Nat.+ length (proj₁ (flat {s} v₂)) )
                       Nat.∸
                     ( length (proj₁ (flat {l} u₁))
                       Nat.+ length (proj₁ (flat {s} u₂)) ) )
             (cong ( λ x → length (proj₁ (flat {l} x)) ) (sym e₁₂)))
        ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} u₁)))
           (length (proj₁ (flat {s} v₂)))
           (length (proj₁ (flat {s} u₂)))))

-- Purpose: the DGP of a concatenation whose left factor has NO
--   related pair AND at most one tree: the seq₂-lift of the DGP of
--   the right factor. Both hypotheses are DECIDED (rp? is complete at
--   ●, and `uniq?` above computes the uniqueness) — the §6 demo gives
--   the direct proof at b2b.
-- Used by: ●-goD (SumCompose), the m2 check below.
dgp-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ RP l ) → ( uniq : ( u v : U l ) → u ≡ v )
  → ( p : DGP s ) → DGP ( l ● s ` loc )
dgp-●ʳ {l} {s} {loc} ¬rl uniq ( p , best )
  = dnp-●ʳ-pad {l} {s} {loc} {anyTree l} ¬rl p , min-q
  where
  min-q : ( q : DNP ( l ● s ` loc ) )
    → dgapP ( l ● s ` loc )
        ( proj₁ (dnp-●ʳ-pad {l} {s} {loc} {anyTree l} ¬rl p)
        , proj₁ (proj₂ (dnp-●ʳ-pad {l} {s} {loc} {anyTree l} ¬rl p) ) )
      Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst ( λ z → z Nat.≤
                dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
    (sym (dgap-●-pad {l} {s} {loc} {anyTree l} ¬rl p))
    (≤-trans (best (proj₁ (inv-DNP-● ¬rl uniq q)))
       (subst ( λ z → dgapP s ( proj₁ (proj₁ (inv-DNP-● ¬rl uniq q))
                              , proj₁ (proj₂ (proj₁ (inv-DNP-● ¬rl uniq q))))
                   Nat.≤ z)
                (proj₂ (inv-DNP-● ¬rl uniq q)) ≤-refl))

-- helper: the seq₂-lift of a DNP pair through ● at a FIXED left tree,
--   with NO hypothesis on the left factor at all: the seq₁ case would
--   relate the padding tree to ITSELF (`no-ᵍ-self`), and the seq₂ case
--   re-reads the pair at s. The mirror of `dnp-●ˡ-pad`, factors swapped.
-- Used by: dgp-●-0ʳ (SumCompose, ZERO MINIMA).
dnp-●ʳ-pad-self : ∀ { l s : RE } { loc : ℕ } { e : U l }
  → ( p : DNP s ) → DNP ( l ● s ` loc )
dnp-●ʳ-pad-self {l} {s} {loc} {e} ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  = PairU {l} {s} {loc} e u , ( PairU {l} {s} {loc} e v
    , ( ( λ eq → ¬e₁ (PairU-injʳ eq) ) , ¬der ) )
  where
  ¬der : ¬ ( ( l ● s ` loc ) ⊢ PairU e u >ᵍ PairU e v )
  ¬der d with inv-●-der {l} {s} {loc} {e} {e} {u} {v} d
  ... | inj₁ d₁ = ⊥-elim (no-ᵍ-self e d₁)
  ... | inj₂ ( e₁₂ , d₂ ) = ¬d₁ d₂

-- helper: the long-gap of that pair IS the long-gap of the pair (the
--   equal left trees cancel) — the hypothesis-free form of
--   `dgap-●-pad`.
-- Used by: dgp-●-0ʳ (SumCompose, ZERO MINIMA).
dgap-●-pad-self : ∀ { l s : RE } { loc : ℕ } { e : U l }
  → ( p : DNP s )
  → dgapP ( l ● s ` loc )
      ( proj₁ (dnp-●ʳ-pad-self {l} {s} {loc} {e} p)
      , proj₁ (proj₂ (dnp-●ʳ-pad-self {l} {s} {loc} {e} p) ) )
    ≡ dgapP s ( proj₁ p , proj₁ (proj₂ p) )
dgap-●-pad-self {l} {s} {loc} {e} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {e} {v})
                           (flat-PairU-len {l} {s} {loc} {e} {u}))
          ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {l} e)))
             (length (proj₁ (flat {s} v))) (length (proj₁ (flat {s} u))))

-- ===== ● with a SINGLE-TREE right factor: the DGP side of ●-goM-flat =====

-- helper: a DNP pair lifts through ● at a FIXED right tree. No
--   hypothesis: the seq₁ case contradicts the pair itself, and the
--   seq₂ case would relate the right tree to ITSELF.
-- Used by: dgp-●ˡ-uniq (SumCompose).
dnp-●ˡ-pad : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( p : DNP l ) → DNP ( l ● s ` loc )
dnp-●ˡ-pad {l} {s} {loc} {w} ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  = PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v w
    , ( ( λ eq → ¬e₁ (PairU-injˡ eq) ) , ¬der ) )
  where
  ¬der : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u w >ᵍ PairU v w )
  ¬der d with inv-●-der {l} {s} {loc} {u} {v} {w} {w} d
  ... | inj₁ d₁ = ¬d₁ d₁
  ... | inj₂ ( e₁₂ , d₂ ) = ⊥-elim (GreedyOrder.>→¬≡ d₂ refl)

-- helper: the long-gap of the same-tree-padded pair IS the long-gap of
--   the pair (the equal right trees cancel).  Used by: dgp-●ˡ-uniq
--   (SumCompose).
dgap-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( p : DNP l )
  → dgapP ( l ● s ` loc )
      ( proj₁ (dnp-●ˡ-pad {l} {s} {loc} {w} p)
      , proj₁ (proj₂ (dnp-●ˡ-pad {l} {s} {loc} {w} p) ) )
    ≡ dgapP l ( proj₁ p , proj₁ (proj₂ p) )
dgap-●-padˡ {l} {s} {loc} {w} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v} {w})
                     (flat-PairU-len {l} {s} {loc} {u} {w}))
      (trans (cong₂ _∸_
          (+-comm (length (proj₁ (flat {l} v)))
                  (length (proj₁ (flat {s} w))))
          (+-comm (length (proj₁ (flat {l} u)))
                  (length (proj₁ (flat {s} w)))))
        ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {s} w)))
           (length (proj₁ (flat {l} v))) (length (proj₁ (flat {l} u)))))

-- helper: the SAME lift at TWO arbitrary right trees. Still nothing
--   asked of them: the seq₁ case reads the left pair, the seq₂ case
--   equates the left pair's own trees. What CHANGES is the arithmetic:
--   with different paddings nothing cancels, so the long-gap is the
--   SUM of the two differences below, and whether that sum still
--   reaches 0 is decided by the caller — which pads the pair's SHORTER
--   tree with the LONGER right tree (SumCompose `●-goD-fit`).
-- Used by: dgp-●-fit (SumCompose).
dnp-●ˡ-pad² : ∀ { l s : RE } { loc : ℕ } { w₁ w₂ : U s }
  → ( p : DNP l ) → DNP ( l ● s ` loc )
dnp-●ˡ-pad² {l} {s} {loc} {w₁} {w₂} ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  = PairU {l} {s} {loc} u w₁ , ( PairU {l} {s} {loc} v w₂
    , ( ( λ eq → ¬e₁ (PairU-injˡ eq) ) , ¬der ) )
  where
  ¬der : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u w₁ >ᵍ PairU v w₂ )
  ¬der d with inv-●-der {l} {s} {loc} {u} {v} {w₁} {w₂} d
  ... | inj₁ d₁ = ¬d₁ d₁
  ... | inj₂ ( e₁₂ , _ ) = ⊥-elim (¬e₁ e₁₂)

-- helper: the long-gap of that pair — the two differences ADDED, in
--   the pair's own orientation (the left pair's long-gap plus the
--   padding difference). No cancellation, no hypothesis.
-- Used by: dgp-●-fit (SumCompose).
dgap-●-pad² : ∀ { l s : RE } { loc : ℕ } { w₁ w₂ : U s }
  → ( p : DNP l )
  → dgapP ( l ● s ` loc )
      ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {w₁} {w₂} p)
      , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {w₁} {w₂} p) ) )
    ≡ ( length (proj₁ (flat {l} (proj₁ (proj₂ p))))
          Nat.+ length (proj₁ (flat {s} w₂)) )
      Nat.∸
      ( length (proj₁ (flat {l} (proj₁ p)))
          Nat.+ length (proj₁ (flat {s} w₁)) )
dgap-●-pad² {l} {s} {loc} {w₁} {w₂} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v} {w₂})
              (flat-PairU-len {l} {s} {loc} {u} {w₁})

-- helper (arithmetic): padding a pair at right trees of length ≤ M
--   costs at most M in the long-gap.
-- Used by: lb-DNP-●.
pad-lb : ( lu lv lu₂ lv₂ M : ℕ )
  → lu₂ Nat.≤ M
  → ( lv Nat.∸ lu ) Nat.∸ M
    Nat.≤ ( lv Nat.+ lv₂ ) Nat.∸ ( lu Nat.+ lu₂ )
pad-lb lu lv lu₂ lv₂ M lu₂≤M
  = ≤-trans (subst ( λ z → ( lv Nat.∸ lu ) Nat.∸ M Nat.≤ z )
                   (∸-+-assoc lv lu lu₂)
                   (∸-monoʳ-≤ (lv Nat.∸ lu) lu₂≤M))
            (∸-monoˡ-≤ (lu Nat.+ lu₂) (m≤m+n lv lv₂))

-- Purpose: the lower bound that closes the D family at `●` over a
--   BOUNDED right factor: the minimum of the right family bounds the
--   node from below as soon as it is at most the minimum of the LEFT
--   family MINUS the right factor's max length. Inverting the pair's
--   two trees gives exactly two shapes and needs NO hypothesis on either
--   regex — `DNP` already excludes both premises of a node derivation:
--   if the pair's LEFT trees are distinct they form a DNP pair of `l`
--   (a left derivation would lift by `seq₁`) and the padding can cost at
--   most `M`; if they are EQUAL the right trees form a DNP pair of `s`
--   (a right derivation would lift by `seq₂`) and the equal left trees
--   cancel (`dgap-●-pad-self`). This is the inversion `dgp-●ʳ` does not
--   have: that one needs `¬ RP l` and `Uniq l` because it must NAME the
--   surviving family, while a bound only has to cover the two cases.
-- Used by: dgp-●-min (SumCompose).
lb-DNP-● : ∀ { l s : RE } { loc : ℕ } { L R M : ℕ }
  → ( q : DNP ( l ● s ` loc ) )
  → ( lmin : ( p : DNP l )
           → L Nat.≤ dgapP l ( proj₁ p , proj₁ (proj₂ p) ) )
  → ( rmin : ( p : DNP s )
           → R Nat.≤ dgapP s ( proj₁ p , proj₁ (proj₂ p) ) )
  → ( maxlen : ( w : U s )
             → length (proj₁ (flat {s} w)) Nat.≤ M )
  → R Nat.≤ ( L Nat.∸ M )
  → R Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
lb-DNP-● {l} {s} {loc} {L} {R} {M} ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
           lmin rmin maxlen R≤L∸M with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = lb-pair ¬e₁ ¬d₁
  where
  lv = length (proj₁ (flat {l} v₁))
  lu = length (proj₁ (flat {l} u₁))
  lv₂ = length (proj₁ (flat {s} v₂))
  lu₂ = length (proj₁ (flat {s} u₂))
  eg : dgapP ( l ● s ` loc )
         ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
     ≡ ( lv Nat.+ lv₂ ) Nat.∸ ( lu Nat.+ lu₂ )
  eg = cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                 (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
  lb-pair : ( ¬e₁ : ¬ ( PairU {l} {s} {loc} u₁ u₂
                      ≡ PairU {l} {s} {loc} v₁ v₂ ) )
    → ( ¬d₁ : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂
                   >ᵍ PairU {l} {s} {loc} v₁ v₂ ) )
    → R Nat.≤ dgapP ( l ● s ` loc )
          ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
  lb-pair ¬e₁ ¬d₁ with tree-≟ {l} u₁ v₁
  ... | no ¬e
    = ≤-trans R≤L∸M (subst ( λ z → ( L Nat.∸ M ) Nat.≤ z ) (sym eg)
             (≤-trans (∸-monoˡ-≤ M (lmin p₁))
                (pad-lb lu lv lu₂ lv₂ M (maxlen u₂))))
    where
    ¬d₂ : ¬ ( l ⊢ u₁ >ᵍ v₁ )
    ¬d₂ d = ¬d₁ (GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                  {u₁} {v₁} {u₂} {v₂} d))
    -- the two left trees are the pair's first component, so `¬e` IS
    --   their inequality and `¬d₂` above is its non-derivability.
    p₁ : DNP l
    p₁ = ( u₁ , ( v₁ , ( ¬e , ¬d₂ ) ) )
  ... | yes e
    = subst ( λ z → R Nat.≤ dgapP ( l ● s ` loc ) z ) eqp
        (subst ( λ z → R Nat.≤ z )
           (sym (dgap-●-pad-self {l} {s} {loc} {u₁} p₂)) (rmin p₂))
    where
    e₂₁ : PairU {l} {s} {loc} u₁ v₂ ≡ PairU {l} {s} {loc} v₁ v₂
    e₂₁ = cong₂ (PairU {l} {s} {loc}) e refl
    eqp : ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} u₁ v₂ )
        ≡ ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
    eqp = cong ( λ t → ( PairU {l} {s} {loc} u₁ u₂ , t ) ) e₂₁
    ¬e₂ : ¬ ( u₂ ≡ v₂ )
    ¬e₂ eq = ¬e₁ (cong₂ (PairU {l} {s} {loc}) e eq)
    ¬d₂ : ¬ ( s ⊢ u₂ >ᵍ v₂ )
    ¬d₂ d = ¬d₁ (GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                  {u₁} {v₁} {u₂} {v₂} e d))
    p₂ : DNP s
    p₂ = ( u₂ , ( v₂ , ( ¬e₂ , ¬d₂ ) ) )

-- helpers (arithmetic): when `m ≤ M`, a left pair's difference MINUS
--   the right factor's WHOLE RANGE (`M ∸ m`) is EXACTLY the pair
--   padded at the factor's extreme tree lengths (`∸-ext`); hence it
--   lower-bounds the pair padded at ANY right trees whose lengths lie
--   in `[ m , M ]` (`∸-spread`).
-- Used by: lb-DNP-●-pairR.
∸-ext : ( lu lv m M : ℕ ) → m Nat.≤ M
  → ( ( lv Nat.∸ lu ) Nat.∸ ( M Nat.∸ m ) )
      ≡
    ( ( lv Nat.+ m ) Nat.∸ ( lu Nat.+ M ) )
∸-ext lu lv m M m≤M = trans (∸-+-assoc lv lu ( M ∸ m ))
  (trans (sym ([m+n]∸[m+o]≡n∸o m lv ( lu + ( M ∸ m ) )))
    (cong₂ _∸_ (+-comm m lv)
      (trans (sym (+-assoc m lu ( M ∸ m )))
        (trans (cong ( λ h → h + ( M ∸ m ) ) (+-comm m lu))
          (trans (+-assoc lu m ( M ∸ m ))
            (cong ( λ h → lu + h) (m+[n∸m]≡n m≤M)))))))

∸-spread : ( lu lv lu₂ lv₂ m M : ℕ )
  → m Nat.≤ lv₂
  → lu₂ Nat.≤ M
  → m Nat.≤ M
  → ( ( lv Nat.∸ lu ) Nat.∸ ( M Nat.∸ m ) )
      Nat.≤
    ( ( lv Nat.+ lv₂ ) Nat.∸ ( lu Nat.+ lu₂ ) )
∸-spread lu lv lu₂ lv₂ m M m≤lv₂ lu₂≤M m≤M
  = ≤-trans (≤-reflexive (∸-ext lu lv m M m≤M))
      (≤-trans (∸-monoˡ-≤ ( lu + M ) (+-monoʳ-≤ lv m≤lv₂))
         (∸-monoʳ-≤ ( lv + lv₂ ) (+-monoʳ-≤ lu lu₂≤M)))

-- Purpose: the lower bound that closes the D family at `●` over a
--   BOUNDED right factor whose length RANGE is known: any value at
--   most BOTH the right minimum `R` and the left minimum MINUS the
--   right factor's WHOLE RANGE (`L ∸ (M ∸ m)`) bounds every node
--   pair. Like `lb-DNP-●` the inversion needs no hypothesis on either
--   regex — `DNP` already excludes both premises of a node derivation:
--   distinct LEFT trees are a DNP pair of `l` padded by two right
--   trees, and both right lengths lie in `[ m , M ]`, so the padding
--   cancels at most the WHOLE RANGE (`∸-spread`); EQUAL left trees
--   lift a DNP pair of `s` with the gap unchanged
--   (`dgap-●-pad-self`). `lb-DNP-●` is the corollary `m ≡ 0`: this
--   version also reads the right factor's MIN length, and the smaller
--   range `M ∸ m` is exactly what closes the window
--   `M < L ∧ L ∸ M < R` where that test declines.
-- Used by: dgp-●-pairR (SumCompose).
lb-DNP-●-pairR : ∀ { l s : RE } { loc : ℕ } { L R M m V : ℕ }
  → ( q : DNP ( l ● s ` loc ) )
  → ( lmin : ( p : DNP l )
           → L Nat.≤ dgapP l ( proj₁ p , proj₁ (proj₂ p) ) )
  → ( rmin : ( p : DNP s )
           → R Nat.≤ dgapP s ( proj₁ p , proj₁ (proj₂ p) ) )
  → ( maxlen : ( w : U s )
             → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( minlen : ( w : U s )
             → m Nat.≤ length (proj₁ (flat {s} w)) )
  → V Nat.≤ R
  → V Nat.≤ ( L Nat.∸ ( M Nat.∸ m ) )
  → V Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
lb-DNP-●-pairR {l} {s} {loc} {L} {R} {M} {m} {V}
               ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
               lmin rmin maxlen minlen V≤R V≤L∸range with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = lb-pair ¬e₁ ¬d₁
  where
  lv₁ = length (proj₁ (flat {l} v₁))
  lu₁ = length (proj₁ (flat {l} u₁))
  lv₂ = length (proj₁ (flat {s} v₂))
  lu₂ = length (proj₁ (flat {s} u₂))
  m≤M = ≤-trans (minlen (anyTree s)) (maxlen (anyTree s))
  eg : dgapP ( l ● s ` loc )
         ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
     ≡ ( lv₁ Nat.+ lv₂ ) Nat.∸ ( lu₁ Nat.+ lu₂ )
  eg = cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                 (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
  lb-pair : ( ¬e₁ : ¬ ( PairU {l} {s} {loc} u₁ u₂
                      ≡ PairU {l} {s} {loc} v₁ v₂ ) )
    → ( ¬d₁ : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂
                   >ᵍ PairU {l} {s} {loc} v₁ v₂ ) )
    → V Nat.≤ dgapP ( l ● s ` loc )
          ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
  lb-pair ¬e₁ ¬d₁ with tree-≟ {l} u₁ v₁
  ... | no ¬e
    = ≤-trans V≤L∸range
        (subst ( λ z → ( L Nat.∸ ( M Nat.∸ m ) ) Nat.≤ z ) (sym eg)
           (≤-trans (∸-monoˡ-≤ ( M Nat.∸ m ) (lmin p₁))
              (∸-spread lu₁ lv₁ lu₂ lv₂ m M
                 (minlen v₂) (maxlen u₂) m≤M)))
    where
    ¬d₂ : ¬ ( l ⊢ u₁ >ᵍ v₁ )
    ¬d₂ d = ¬d₁ (GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                  {u₁} {v₁} {u₂} {v₂} d))
    p₁ : DNP l
    p₁ = ( u₁ , ( v₁ , ( ¬e , ¬d₂ ) ) )
  ... | yes e
    = ≤-trans V≤R
        (subst ( λ z → R Nat.≤ dgapP ( l ● s ` loc ) z ) eqp
           (subst ( λ z → R Nat.≤ z )
              (sym (dgap-●-pad-self {l} {s} {loc} {u₁} p₂)) (rmin p₂)))
    where
    e₂₁ : PairU {l} {s} {loc} u₁ v₂ ≡ PairU {l} {s} {loc} v₁ v₂
    e₂₁ = cong₂ (PairU {l} {s} {loc}) e refl
    eqp : ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} u₁ v₂ )
        ≡ ( PairU {l} {s} {loc} u₁ u₂ , PairU {l} {s} {loc} v₁ v₂ )
    eqp = cong ( λ t → ( PairU {l} {s} {loc} u₁ u₂ , t ) ) e₂₁
    ¬e₂ : ¬ ( u₂ ≡ v₂ )
    ¬e₂ eq = ¬e₁ (cong₂ (PairU {l} {s} {loc}) e eq)
    ¬d₂ : ¬ ( s ⊢ u₂ >ᵍ v₂ )
    ¬d₂ d = ¬d₁ (GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                  {u₁} {v₁} {u₂} {v₂} e d))
    p₂ : DNP s
    p₂ = ( u₂ , ( v₂ , ( ¬e₂ , ¬d₂ ) ) )

-- helper: inversion of a DNP pair at ● under a SINGLE-TREE right
--   factor: both components of an unequal pair must differ on the LEFT
--   (equal left trees would make the pair equal, since the right trees
--   are equal), and the left relation lifts through seq₁. The long-gap
--   is preserved EXACTLY (the equal right trees cancel).
-- Used by: dgp-●ˡ-uniq, dgp-●ˡ-uniq-no.
inv-DNP-●ˡ-uniq : ∀ { l s : RE } { loc : ℕ }
  → ( uniq : Uniq s )
  → ( q : DNP ( l ● s ` loc ) )
  → Σ[ q₁ ∈ DNP l ]
      ( dgapP l ( proj₁ q₁ , proj₁ (proj₂ q₁) )
      ≡ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ) )
inv-DNP-●ˡ-uniq {l} {s} {loc} uniq ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    = ( u₁ , ( v₁ , ( ¬e₂ , ¬d₂ ) ) ) , sym eg
  where
  e₂ : u₂ ≡ v₂
  e₂ = uniq u₂ v₂
  ¬e₂ : ¬ ( u₁ ≡ v₁ )
  ¬e₂ eq₁ = ¬e₁ (cong₂ (PairU {l} {s} {loc}) eq₁ e₂)
  ¬d₂ : ¬ ( l ⊢ u₁ >ᵍ v₁ )
  ¬d₂ d₁ = ¬d₁ (GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                     {u₁} {v₁} {u₂} {v₂} d₁))
  eg : dgapP ( l ● s ` loc ) ( PairU {l} {s} {loc} u₁ u₂
                             , PairU {l} {s} {loc} v₁ v₂ )
    ≡ dgapP l ( u₁ , v₁ )
  eg = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                        (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
      (trans (cong ( λ x → ( length (proj₁ (flat {l} v₁)) Nat.+ x )
                       Nat.∸
                     ( length (proj₁ (flat {l} u₁))
                       Nat.+ length (proj₁ (flat {s} u₂)) ) )
             (cong ( λ x → length (proj₁ (flat {s} x))) (sym e₂)))
        (trans (cong₂ _∸_
                  (+-comm (length (proj₁ (flat {l} v₁)))
                          (length (proj₁ (flat {s} u₂))))
                  (+-comm (length (proj₁ (flat {l} u₁)))
                          (length (proj₁ (flat {s} u₂)))))
          ([m+n]∸[m+o]≡n∸o (length (proj₁ (flat {s} u₂)))
             (length (proj₁ (flat {l} v₁))) (length (proj₁ (flat {l} u₁))))))

-- Purpose: the DGP of a concatenation whose RIGHT factor has at most
--   one tree (`Uniq`, decided by `uniq?`): exactly the seq₁-lift of the
--   left DGP — the mirror of `dgp-●ʳ` with the factors swapped, where
--   the uniqueness hypothesis sits on the RIGHT and the equal padding
--   cancels in the long-gap.
-- Used by: ●-goD-flat (SumCompose).
dgp-●ˡ-uniq : ∀ { l s : RE } { loc : ℕ }
  → ( q : DGP l ) → ( uniq : Uniq s ) → DGP ( l ● s ` loc )
dgp-●ˡ-uniq {l} {s} {loc} ( p , best ) uniq
  = dnp-●ˡ-pad {l} {s} {loc} {anyTree s} p , max-q
  where
  max-q : ( q : DNP ( l ● s ` loc ) )
    → dgapP ( l ● s ` loc )
        ( proj₁ (dnp-●ˡ-pad {l} {s} {loc} {anyTree s} p)
        , proj₁ (proj₂ (dnp-●ˡ-pad {l} {s} {loc} {anyTree s} p) ) )
      Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  max-q q = subst₂ _≤_ (sym (dgap-●-padˡ {l} {s} {loc} {anyTree s} p))
                       (proj₂ (inv-DNP-●ˡ-uniq {l} {s} {loc} uniq q))
                       (best (proj₁ (inv-DNP-●ˡ-uniq {l} {s} {loc} uniq q)))

-- the EMPTY verdict composes the same way: with no DNP pair at the
--   left, a single-tree right factor adds none.
-- Used by: ●-goD-flat (SumCompose).
dgp-●ˡ-uniq-no : ∀ { l s : RE } { loc : ℕ }
  → ( ¬nl : ¬ DNP l ) → ( uniq : Uniq s ) → ¬ DNP ( l ● s ` loc )
dgp-●ˡ-uniq-no {l} {s} {loc} ¬nl uniq q
  = ¬nl (proj₁ (inv-DNP-●ˡ-uniq {l} {s} {loc} uniq q))

-- helper: a DNP pair of the RIGHT factor at a FIXED left tree (no
--   hypothesis: the seq₁ case would relate that left tree to itself).
-- Used by: dgp-●ˡ-flat0.
dnp-●ʳ-pad0 : ∀ { l s : RE } { loc : ℕ } { e : U l }
  → ( p : DNP s ) → DNP ( l ● s ` loc )
dnp-●ʳ-pad0 {l} {s} {loc} {e} ( u , ( v , ( ¬e₁ , ¬d₁ ) ) )
  = PairU {l} {s} {loc} e u , ( PairU {l} {s} {loc} e v
    , ( ( λ eq → ¬e₁ (PairU-injʳ eq) ) , ¬der ) )
  where
  ¬der : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} e u >ᵍ PairU e v )
  ¬der d with inv-●-der {l} {s} {loc} {e} {e} {u} {v} d
  ... | inj₁ d₁ = ⊥-elim (GreedyOrder.>→¬≡ d₁ refl)
  ... | inj₂ ( e₁₂ , d₂ ) = ¬d₁ d₂

-- Purpose: a concatenation whose RIGHT factor is SINGLE-VALUED
--   (flatVal) has DGP `zero` as soon as the right factor has ANY DNP
--   pair: that pair, padded by the same left tree, is a DNP pair of
--   the node (above) and its long-gap is n ∸ n = 0 — the least a
--   long-gap can be, so no min-gap scan is needed. This is the DGP
--   companion of the single-valued-right-factor rule: where `Uniq s`
--   transports the left verdict, a multi-tree single-valued right
--   factor settles the node at 0.
-- Used by: ●-goD-flat (SumCompose).
dgp-●ˡ-flat0 : ∀ { l s : RE } { loc : ℕ } { n : ℕ }
  → ( fv : flatVal s n ) → ( p : DNP s ) → DGP ( l ● s ` loc )
dgp-●ˡ-flat0 {l} {s} {loc} {n} fv p
  = dnp-●ʳ-pad0 {l} {s} {loc} {anyTree l} p , max-q
  where
  p₊ = dnp-●ʳ-pad0 {l} {s} {loc} {anyTree l} p
  e = anyTree l
  eq0 : dgapP ( l ● s ` loc ) ( proj₁ p₊ , proj₁ (proj₂ p₊) ) ≡ zero
  eq0 = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {e} {proj₁ (proj₂ p)})
                         (flat-PairU-len {l} {s} {loc} {e} {proj₁ p}))
      (trans (cong₂ ( λ x y → ( length (proj₁ (flat {l} e)) Nat.+ x )
                        Nat.∸
                      ( length (proj₁ (flat {l} e)) Nat.+ y ) )
                    (fv (proj₁ (proj₂ p))) (fv (proj₁ p)))
             (n∸n≡0 ( length (proj₁ (flat {l} e)) Nat.+ n )))
  max-q : ( q : DNP ( l ● s ` loc ) )
    → dgapP ( l ● s ` loc ) ( proj₁ p₊ , proj₁ (proj₂ p₊) )
      Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  max-q q = subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                           ( proj₁ q , proj₁ (proj₂ q) ) )
              (sym eq0) z≤n

-- Purpose: MGP for EVERY regex of this computed shape: a star ROOT
--   (mgpZ?, every body) or a concatenation over a left factor with no
--   related pair (recursively). nothing here means NOT COMPUTED — it
--   is a don't-know, not the exact no-verdict of mgp?.
-- Used by: sp-●-goM, the checks below.
mgpAny? : ( r : RE ) → Maybe ( MGP r )
mgpAny? ε = nothing
mgpAny? ( $ c ` loc ) = nothing
mgpAny? ( l + s ` loc ) = nothing
mgpAny? ( m * nε ` loc ) = mgpZ? ( m * nε ` loc )
mgpAny? ( l ● s ` loc ) with rp? l
... | yes rl = nothing
... | no ¬rl with mgpAny? s
...   | nothing = nothing
...   | just p = just ( mgp-●ʳ ¬rl p )

-- the computed gap numbers, for the checks (mgapZ/dgapZ style).
mgapAny : ( l : RE ) → Maybe ℕ
mgapAny l with mgpAny? l
... | nothing = nothing
... | just p = just ( gapOf l p )

dgap-of : ∀ { l : RE } → Maybe ( DGP l ) → Maybe ℕ
dgap-of nothing = nothing
dgap-of {l} (just p) = just ( dgapP l ( proj₁ (proj₁ p)
                                , proj₁ (proj₂ (proj₁ p) ) ) )

-- b2b has exactly one tree (the two-letter series): the uniqueness
--   hypothesis of dgp-●ʳ at the m2 instance.
-- Used by: the m2 DGP check.
uniq-b2b : ( u v : U b2b ) → u ≡ v
uniq-b2b (PairU (LetterU b) (LetterU b)) (PairU (LetterU .b) (LetterU .b))
  = refl

m2body : RE
m2body = b2b ● b2b★ ` 157

-- the MGP of m2 exists and is the padded star-min pair: gap 2.
mgap-m2body : mgapAny m2body ≡ just 2
mgap-m2body = refl

-- the DGP of m2 (unique left factor): the long-gap is 2 as well.
dgp-m2body : Maybe ( DGP m2body )
dgp-m2body with rp? b2b
... | yes rl = nothing
... | no ¬rl with dgpZ? b2b★
...   | nothing = nothing
...   | just p = just ( dgp-●ʳ ¬rl uniq-b2b p )

dgap-m2body : dgap-of dgp-m2body ≡ just 2
dgap-m2body = refl

-- Purpose: the ● ShortPair fallback driven by MGP DATA instead of the
--   shape of the left factor: complete at any left factor whose MGP
--   is computed (resid-●? is exact from MGP and the bounds of s);
--   the sampled path otherwise. This is what sp-●-go does for
--   star-free lefts and star-root lefts — this form covers the
--   concatenation-over-derivation-free-left shape as well.
-- Used by: the checks below; the headline Dec (open).
sp-●-goM : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( MGP l ) → Maybe ( ShortPair ( l ● s ` loc ) )
sp-●-goM {l} {s} {loc} nothing = sp-●-right {l} {s} {loc} (nrp? l)
sp-●-goM {l} {s} {loc} (just mgp) with resid-●? mgp (bounds s)
... | yes ts = just ( TopShort-●→ {l} {s} {loc} ts )
... | no ¬ts = nothing

-- the m2 residuals, EXACT: the unbounded right factor realises
--   (gap 2 beats no spread), mb2 (spread 0) does not.
fullsp-m2-yes : is-just (sp-●-goM {m2body} {b2b★} { 161 } (mgpAny? m2body))
  ≡ true
fullsp-m2-yes = refl

fullsp-m2-no : is-just (sp-●-goM {m2body} {mb2} { 162 } (mgpAny? m2body))
  ≡ false
fullsp-m2-no = refl

-- Purpose: the ● LongPair fallback driven by DGP data (same reading
--   as lp-●-go: the minimal-long-gap pair realises the residual
--   exactly when any pair does).
-- Used by: the checks below; the headline Dec (open).
lp-●-dgp : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( DGP l ) → Maybe ( LongPair ( l ● s ` loc ) )
lp-●-dgp {l} {s} {loc} nothing = lp-●-right {l} {s} {loc} (dnp? l)
lp-●-dgp {l} {s} {loc} (just ( p , _ )) = lp-●-right {l} {s} {loc} (just p)

fulllp-m2-yes : is-just (lp-●-dgp {m2body} {b2b★} { 163 } dgp-m2body)
  ≡ true
fulllp-m2-yes = refl

fulllp-m2-no : is-just (lp-●-dgp {m2body} {mb2} { 164 } dgp-m2body)
  ≡ false
fulllp-m2-no = refl
```

```agda
-- ===== the LONG dual: the same decision for TopLong● (Descend §4)
--   from the DNP pair of MINIMAL long-gap (DGP, §1). The one
--   structural difference: a minimal pair that is itself LONGER
--   (|v₁| < |u₁|) is a LongPair witness of l — the FIRST disjunct of
--   descendLP-●, not of the residual — so when the record's long-gap
--   is BELOW the span of s and the record has no residual shape, it
--   can neither witness nor refute TopLong● and the answer is the
--   don't-know; the CALLER lifts the record itself. The no-side
--   carries no fit condition at all: minimality and the span bound
--   suffice for EVERY minimal record. That last case is decided
--   SEPARATELY at the end of this block: `DGP-fit`/`residLP-fit?`
--   search the minimal pair among the pairs that DO carry the shape,
--   which is a complete list at a star-free left.

-- helper: the unbounded right leg: anyTree as the right loser, the
--   pump bigTree above |v₁| + |w| as the right winner.
-- Used by: residLP-●?.
unbounded-witnessLP : ∀ { l s : RE }
  → ( u₁ v₁ : U l ) → ( ¬e : ¬ ( u₁ ≡ v₁ ) ) → ( ¬d : ¬ ( l ⊢ u₁ >ᵍ v₁ ) )
  → length (proj₁ (flat {l} u₁)) Nat.≤ length (proj₁ (flat {l} v₁))
  → Unbounded s → TopLong● l s
unbounded-witnessLP {l} {s} u₁ v₁ ¬e ¬d le uS
  = let w = anyTree s
        k = length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} w))
        big , b≥ = bigTree s uS k
        hlow : k Nat.< length (proj₁ (flat {l} u₁))
                          Nat.+ length (proj₁ (flat {s} big))
        hlow = <-≤-trans (<-≤-trans (n<1+n k) b≥)
                 (m≤n+m (length (proj₁ (flat {s} big)))
                        (length (proj₁ (flat {l} u₁))))
    in u₁ , ( v₁ , ( ¬d , ( ¬e , ( le , ( w , ( big , hlow ) ) ) ) ) )

-- helper: the bounded right leg: minTree as the right loser, the
--   maxLen-witness as the right winner; the deficit comparison is the
--   mirror of resid-●?'s `g+i<j` arithmetic.
-- Used by: residLP-●?.
below-witnessLP : ∀ { l s : RE } { j i : ℕ }
  → ( u₁ v₁ : U l ) → ( ¬e : ¬ ( u₁ ≡ v₁ ) ) → ( ¬d : ¬ ( l ⊢ u₁ >ᵍ v₁ ) )
  → ( le : length (proj₁ (flat {l} u₁)) Nat.≤ length (proj₁ (flat {l} v₁)) )
  → MaxLen s j → ( vbig : U s ) → length (proj₁ (flat {s} vbig)) ≡ j
  → MinLen s i → ( vmin : U s ) → length (proj₁ (flat {s} vmin)) ≡ i
  → dgapP l ( u₁ , v₁ ) Nat.< j Nat.∸ i
  → TopLong● l s
below-witnessLP {l} {s} {j} {i} u₁ v₁ ¬e ¬d le mj vbig ev mi vmin ei dl
  = u₁ , ( v₁ , ( ¬d , ( ¬e , ( le , ( vmin , ( vbig , hraw ) ) ) ) ) )
  where
  lu₁ = length (proj₁ (flat {l} u₁))
  D = dgapP l ( u₁ , v₁ )
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi vbig) (len-MaxLen mj vbig)
  D+i<j : D Nat.+ i Nat.< j
  D+i<j = subst (λ z → D Nat.+ i Nat.< z)
            (trans (+-comm (j Nat.∸ i) i) (m+[n∸m]≡n i≤j))
            (+-monoˡ-< i dl)
  core : (lu₁ Nat.+ D) Nat.+ i Nat.< lu₁ Nat.+ j
  core = subst₂ _<_ (sym (+-assoc lu₁ D i)) refl (+-monoʳ-< lu₁ D+i<j)
  eq₁ : (lu₁ Nat.+ D) Nat.+ i
      ≡ length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} vmin))
  eq₁ = trans (cong₂ _+_ (m+[n∸m]≡n le) refl)
              (sym (cong₂ _+_ refl ei))
  eq₂ : lu₁ Nat.+ j
      ≡ lu₁ Nat.+ length (proj₁ (flat {s} vbig))
  eq₂ = cong₂ _+_ refl (sym ev)
  hraw : length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} vmin))
       Nat.< lu₁ Nat.+ length (proj₁ (flat {s} vbig))
  hraw = subst₂ _<_ eq₁ eq₂ core

-- helper: the no-side. The polarity is the MIRROR of resid-no: the
--   residual asks the RIGHT pair's difference |u₂| ∸ |v₂| to EXCEED
--   the left pair's long-gap |v| ∸ |u|. The span bound (max-diff≤),
--   the test's own hypothesis `maxLen ∸ minLen ≤ δ` and the record's
--   minimality chain to `|u₂| ∸ |v₂| ≤ |v| ∸ |u|` for the CANDIDATE
--   itself; adding |u| to that bound and rewriting its right end with
--   the candidate's OWN fit field ((|v| ∸ |u|) + |u| = |v|), while
--   widening |u₂| by the trivial |u₂| ≤ |v₂| + (|u₂| ∸ |v₂|), bounds
--   |u| + |u₂| by |v| + |v₂| — and the candidate's strict field
--   demands the strict opposite. All additive: no truncated
--   subtraction is ever cancelled, and NOTHING is assumed about the
--   record's lengths beyond what its own fields state.
-- Used by: residLP-●? (the two no-branches), residLP-fit. NOTE the
--   shape hypothesis on `best`: the candidate's head pair carries
--   |u| ≤ |v| as its OWN field (le′ below), so the minimality is only
--   ever needed for the pairs that carry the residual's shape — a
--   `DGP` record supplies it for ALL pairs, `DGP-fit` for the shape.
residLP-no : ∀ { l s : RE } { j i : ℕ }
  → ( u₁ v₁ : U l )
  → ( best : ( u v : U l ) → ¬ ( u ≡ v ) → ¬ ( l ⊢ u >ᵍ v )
      → length (proj₁ (flat {l} u)) Nat.≤ length (proj₁ (flat {l} v))
      → dgapP l ( u₁ , v₁ ) Nat.≤ dgapP l ( u , v ) )
  → MaxLen s j → MinLen s i
  → ( j Nat.∸ i ) Nat.≤ dgapP l ( u₁ , v₁ )
  → TopLong● l s → ⊥
residLP-no {l} {s} {j} {i} u₁ v₁ best mj mi hge
  ( u , ( v , ( ¬d₁ , ( ¬e , ( le′ , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
  = let lu  = length (proj₁ (flat {l} u))
        lv  = length (proj₁ (flat {l} v))
        lu₂ = length (proj₁ (flat {s} u₂))
        lv₂ = length (proj₁ (flat {s} v₂))
        D   = lu₂ Nat.∸ lv₂
        -- the right pair's difference, bounded by the candidate's
        --   OWN long-gap, and turned into |v| at |u| by le′:
        hD : lu Nat.+ D Nat.≤ lv
        hD = subst (λ g → lu Nat.+ D Nat.≤ g) (m+[n∸m]≡n le′)
               (+-mono-≤ (≤-refl { lu })
                  (≤-trans (max-diff≤ mj mi v₂ u₂)
                     (≤-trans hge (best u v ¬e ¬d₁ le′))))
        -- hence |u| + |u₂| ≤ |v| + |v₂|, meeting the candidate's
        --   strict field |v| + |v₂| < |u| + |u₂| head on (the step
        --   only widens |u₂| by the always-valid |u₂| ≤
        --   |v₂| + (|u₂| ∸ |v₂|), never a cancellation):
        B₁ : lu Nat.+ lu₂ Nat.≤ lu Nat.+ (lv₂ Nat.+ D)
        B₁ = +-mono-≤ (≤-refl { lu }) (m≤n+m∸n lu₂ lv₂)
        B₂ : (lu Nat.+ D) Nat.+ lv₂ Nat.≤ lv Nat.+ lv₂
        B₂ = +-mono-≤ hD (≤-refl { lv₂ })
        eq : lu Nat.+ (lv₂ Nat.+ D) ≡ (lu Nat.+ D) Nat.+ lv₂
        eq = trans (cong₂ _+_ (refl {x = lu}) (+-comm lv₂ D))
                   (sym (+-assoc lu D lv₂))
        B : lu Nat.+ lu₂ Nat.≤ lv Nat.+ lv₂
        B = ≤-trans (subst (λ g → lu Nat.+ lu₂ Nat.≤ g) eq B₁) B₂
    in ⊥-elim (<-irrefl refl (<-≤-trans hraw B))

-- helper: does the pair carry the residual's LENGTH SHAPE — is it
--   short enough to be a ● LongPair head pair (|u₁| ≤ |v₁|)? `nothing`
--   exactly when it is LONGER (|v₁| < |u₁|): then the pair is a
--   LongPair of l ITSELF, the residual's own FIRST disjunct, and a
--   minimal-gap record says nothing about the OTHER pairs of l.
-- Used by: residLP-●? (both clauses).
LP-fit? : ( l : RE ) ( u v : U l )
  → Maybe ( length (proj₁ (flat {l} u)) Nat.≤
            length (proj₁ (flat {l} v)) )
LP-fit? l u v with tri (length (proj₁ (flat {l} u)))
                       (length (proj₁ (flat {l} v)))
... | inj₁ lt       = just (<⇒≤ lt)
... | inj₂ (inj₁ eq)
    = just (subst (λ z → length (proj₁ (flat {l} u)) Nat.≤ z) eq ≤-refl)
... | inj₂ (inj₂ _) = nothing

-- helper: the YES side of the bounded decision. Below the span of s
--   the record's own pair IS the residual head pair — provided it
--   carries the residual's length shape (LP-fit?); without that shape
--   this record builds no witness and says nothing.
-- Used by: residLP-●?.
residLP-yes : ∀ { l s : RE } { j i : ℕ }
  → ( u₁ v₁ : U l )
  → ( ¬e : ¬ ( u₁ ≡ v₁ ) ) → ( ¬d : ¬ ( l ⊢ u₁ >ᵍ v₁ ) )
  → MaxLen s j → ( vbig : U s ) → length (proj₁ (flat {s} vbig)) ≡ j
  → MinLen s i → ( vmin : U s ) → length (proj₁ (flat {s} vmin)) ≡ i
  → dgapP l ( u₁ , v₁ ) Nat.< j Nat.∸ i
  → Maybe ( length (proj₁ (flat {l} u₁)) Nat.≤
            length (proj₁ (flat {l} v₁)) )
  → Maybe ( Dec ( TopLong● l s ) )
residLP-yes {l} {s} {j} {i} u₁ v₁ ¬e ¬d mj vbig ev mi vmin ei dl (just le)
  = just (yes (below-witnessLP {l} {s} {j} {i} u₁ v₁ ¬e ¬d le
                mj vbig ev mi vmin ei dl))
residLP-yes {l} {s} {j} {i} u₁ v₁ ¬e ¬d mj vbig ev mi vmin ei dl nothing
  = nothing

-- Purpose: THE LONG RESIDUAL, DECIDED — the dual of resid-●?. Given
--   the DNP pair of MINIMAL long-gap at l and the bounds of s:
--   TopLong● l s is realized exactly when the minimal pair's long-gap
--   is below the right side's maximum difference AND the minimal pair
--   itself has the residual's length shape (|u₁| ≤ |v₁|, LP-fit?),
--   which is exactly the shape a residual head pair must have; at or
--   above the span it is REFUTED, with no proviso on the record's
--   lengths (resid-no's mirror). At an unbounded right: realized, as
--   the pump supplies the winner (again provided the shape). The one
--   DON'T-KNOW: the minimal pair's long-gap is below the span but the
--   pair is LONGER (|v₁| < |u₁|) — it is then a LongPair of l itself,
--   the FIRST disjunct of descendLP-●, and this record cannot say
--   whether some OTHER pair of l is short enough to carry the
--   residual: `nothing`. The block below (`residLP-fit?`) answers THAT
--   case outright at a star-free left.
-- Used by: SumCompose §6.5 (lp-●-go).
-- Proof idea: see residLP-no and the two witness helpers.
residLP-●? : ∀ { l s : RE }
  → ( dgp : DGP l )
  → ( bs : Unbounded s
         ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
               ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Maybe ( Dec ( TopLong● l s ) )
residLP-●? {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) (inj₁ uS)
  with LP-fit? l u₁ v₁
... | just fit = just (yes (unbounded-witnessLP {l} {s} u₁ v₁ ¬e ¬d fit uS))
... | nothing  = nothing
residLP-●? {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best )
  (inj₂ ( j , ( vbig , ( mj , ev ) ) ))
  with minTree s
... | ( i , ( vmin , ( mi , ei ) ) )
    with tri (dgapP l ( u₁ , v₁ )) (j Nat.∸ i)
...   | inj₁ dl
      = residLP-yes {l} {s} {j} {i} u₁ v₁ ¬e ¬d mj vbig ev mi vmin ei dl
                    (LP-fit? l u₁ v₁)
...   | inj₂ (inj₁ eq)
      = just (no (λ p → ⊥-elim (residLP-no {l} {s} {j} {i} u₁ v₁
              (λ u v ¬e₂ ¬d₂ _ → best ( u , ( v , ( ¬e₂ , ¬d₂ ) ) ))
              mj mi (subst (λ z → (j Nat.∸ i) Nat.≤ z) (sym eq) ≤-refl) p)))
...   | inj₂ (inj₂ gt)
      = just (no (λ p → ⊥-elim (residLP-no {l} {s} {j} {i} u₁ v₁
              (λ u v ¬e₂ ¬d₂ _ → best ( u , ( v , ( ¬e₂ , ¬d₂ ) ) ))
              mj mi (<⇒≤ gt) p)))

-- ===== THE STALL, READ: it needs a `LongPair` of the left ===========

-- helper: the head of a `just` refutes an equation with `nothing`.
-- Used by: residLP-●?-ok.
just≢nothing : {A : Set} {x : A} → ¬ ( just x ≡ nothing )
just≢nothing ()

-- THE DECLINE, READ. Every `nothing` out of the exact dual test runs
--   through `LP-fit? l u₁ v₁`, which answers `nothing` exactly when the
--   record's pair is LONGER (|v₁| < |u₁|). The record already carries
--   the pair's two negative facts, so a DNP pair of THAT shape is a
--   `LongPair` of the left factor — the proof below literally builds
--   `u₁ , v₁ , ¬d , gt` in its `gt` arms, and hands it to `¬l`. So the
--   decline is possible ONLY at a left that HAS a `LongPair`: it is the
--   residual's own FIRST disjunct (`descendLP-●`) showing up in the
--   min-gap record, not a hole in it. At the `●` clause of the headline
--   the driver reaches the residual only in the branch where the LEFT
--   HAS ALREADY ANSWERED `no` for `LongPair`, and that answer excludes
--   the shape — which is why the long leg needs no hypothesis and no
--   star-free proviso. (The star-free FIT record below is what the
--   ENGINE runs; it is not what the totality argument needs.)
-- Used by: SumDriver §6.5 (lp-●-go-¬LP, the totality of the long leg);
--   §7 (31) of `SumTests`, which forces the decline and pins the left's
--   OWN `yes` verdict — the `LongPair` the decline needs.
residLP-●?-ok : ∀ { l s : RE } → ( dgp : DGP l )
  → ( ¬l : ¬ LongPair l )
  → ( bs : Unbounded s
         ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
               ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( e : residLP-●? {l} {s} dgp bs ≡ nothing ) → ⊥
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e with bs
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₁ uS with tri (length (proj₁ (flat {l} u₁))) (length (proj₁ (flat {l} v₁)))
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₁ uS | inj₁ lt        = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₁ uS | inj₂ (inj₁ eq) = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₁ uS | inj₂ (inj₂ gt) = ¬l ( u₁ , ( v₁ , ( ¬d , gt ) ) )
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) with minTree s
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
      with tri (dgapP l ( u₁ , v₁ )) (j Nat.∸ i)
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₂ (inj₁ eq) = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₂ (inj₂ gt) = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₁ dl with tri (length (proj₁ (flat {l} u₁))) (length (proj₁ (flat {l} v₁)))
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₁ dl | inj₁ lt        = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₁ dl | inj₂ (inj₁ eq) = just≢nothing e
residLP-●?-ok {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ¬d ) ) ) , best ) ¬l bs e
    | inj₂ ( j , ( vbig , ( mj , ev ) ) ) | ( i , ( vmin , ( mi , ei ) ) )
    | inj₁ dl | inj₂ (inj₂ gt) = ¬l ( u₁ , ( v₁ , ( ¬d , gt ) ) )

-- ===== THE RESIDUAL WITHOUT THE PROVISO: the FIT record ============

-- Purpose: a DNP pair that CARRIES the LongPair residual's length
--   shape, |u| ≤ |v|. The minimal-gap record `DGP` need not carry it:
--   a minimal pair with |v| < |u| is a LongPair of `l` ITSELF (the
--   residual's first disjunct) and says nothing about the OTHER pairs
--   of `l` — the documented stall of `residLP-●?`. At a STAR-FREE left
--   the pair list is complete, so the minimal pair AMONG THE PAIRS OF
--   THE SHAPE can be searched for directly, and THAT record decides the
--   residual with no proviso.
-- Used by: DGP-fit.
DNP-fit : RE → Set
DNP-fit r = Σ[ u ∈ U r ] Σ[ v ∈ U r ]
  ( ¬ ( u ≡ v ) × ¬ ( r ⊢ u >ᵍ v )
  × ( length (proj₁ (flat {r} u)) Nat.≤ length (proj₁ (flat {r} v)) ) )

-- the same proposition on a tree PAIR (the shape `srch` needs).
-- Used by: dnpfD, dgpFitSR.
DNPF : ( r : RE ) → ( sf : StarFree r ) → ( U r × U r ) → Set
DNPF r sf ( u , v ) = DNPP r sf ( u , v )
  × ( length (proj₁ (flat {r} u)) Nat.≤ length (proj₁ (flat {r} v)) )

-- decide DNPF: `dnpD` for the DNP fields, `tri` for the shape.
-- Used by: dgpFitSR.
dnpfD : ( r : RE ) → ( sf : StarFree r ) → ( u v : U r )
  → Dec ( DNPF r sf ( u , v ) )
dnpfD r sf u v with dnpD r sf u v
                   | tri (length (proj₁ (flat {r} u)))
                       (length (proj₁ (flat {r} v)))
...   | no ¬p | _              = no ( λ ( ¬p₂ , _ ) → ¬p ¬p₂ )
...   | yes p | inj₁ lt        = yes ( p , <⇒≤ lt )
...   | yes p | inj₂ (inj₁ eq)
      = yes ( p , subst ( λ z → length (proj₁ (flat {r} u)) Nat.≤ z )
                    eq ≤-refl )
...   | yes p | inj₂ (inj₂ gt)
      = no ( λ ( _ , le ) → <-irrefl refl (<-≤-trans gt le) )

-- the fit pair of MINIMAL long-gap — the same `DGP` statement, its
--   minimality restricted to the pairs that CARRY THE SHAPE and written
--   in the CURRIED form `residLP-no` consumes (one pair at a time).
-- Used by: residLP-fit.
DGP-fit : RE → Set
DGP-fit r = Σ[ p ∈ DNP-fit r ]
  ( ( u v : U r ) → ¬ ( u ≡ v ) → ¬ ( r ⊢ u >ᵍ v )
    → length (proj₁ (flat {r} u)) Nat.≤ length (proj₁ (flat {r} v))
    → dgapP r ( proj₁ p , proj₁ (proj₂ p) ) Nat.≤ dgapP r ( u , v ) )

-- the search for the fit record: `dgpSR` with the predicate widened to
--   the shape. `none` IS the statement that NO pair of the shape
--   exists (`allPairs∈` lists every pair).
-- Used by: residLP-fit?.
dgpFitSR : ( r : RE ) → ( sf : StarFree r )
  → SR ( dgapP r ) ( DNPF r sf ) ( allPairs (allTrees r sf) )
dgpFitSR r sf = srch ( U r × U r ) ( dgapP r ) ( DNPF r sf )
                  ( λ ( u , v ) → dnpfD r sf u v ) ( allPairs (allTrees r sf) )

-- the record's minimality, restricted to the pairs of the shape: the
--   `srch` result feeds `residLP-no`'s `best` through the complete
--   membership `allPairs∈`.
-- Used by: residLP-fit?.
best-fit : ∀ { r : RE } → ( sf : StarFree r )
  → ( u₁ v₁ : U r )
  → ( (a : U r × U r) → a ∈l allPairs (allTrees r sf)
      → DNPF r sf a → dgapP r ( u₁ , v₁ ) Nat.≤ dgapP r a )
  → ( u v : U r ) → ¬ ( u ≡ v ) → ¬ ( r ⊢ u >ᵍ v )
  → length (proj₁ (flat {r} u)) Nat.≤ length (proj₁ (flat {r} v))
  → dgapP r ( u₁ , v₁ ) Nat.≤ dgapP r ( u , v )
best-fit {r} sf u₁ v₁ best u v ¬e ¬d le
  = best ( u , v )
      (allPairs∈ (allTrees r sf) (allTrees∈ r sf u) (allTrees∈ r sf v))
      ( ( ¬e , ¬d ) , le )

-- Purpose: THE LONG RESIDUAL FROM THE FIT RECORD — the statement of
--   `residLP-●?` with the record replaced by `DGP-fit`. NO PROVISO:
--   the record CARRIES the shape |u₁| ≤ |v₁| as a field, so both
--   witness legs apply unconditionally (below the span the record IS
--   the head pair and the maxTree/minTree pair of `s` completes the
--   witness — `below-witnessLP`; at an unbounded `s` the pump supplies
--   the winner — `unbounded-witnessLP`), and at or above the span the
--   candidate's own head pair carries the shape, so the fit minimality
--   is all `residLP-no` ever used.
-- Used by: residLP-fit?.
residLP-fit : ∀ { l s : RE }
  → ( dgp : DGP-fit l )
  → ( bs : Unbounded s
         ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
               ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Dec ( TopLong● l s )
residLP-fit {l} {s} ( ( u₁ , ( v₁ , ( ¬e , ( ¬d , le ) ) ) ) , best ) bs
  with bs
...   | inj₁ uS = yes (unbounded-witnessLP {l} {s} u₁ v₁ ¬e ¬d le uS)
...   | inj₂ ( j , ( vbig , ( mj , ev ) ) )
          with minTree s
...     | ( i , ( vmin , ( mi , ei ) ) )
            with tri (dgapP l ( u₁ , v₁ )) (j Nat.∸ i)
...       | inj₁ dl
            = yes (below-witnessLP {l} {s} {j} {i} u₁ v₁ ¬e ¬d le
                     mj vbig ev mi vmin ei dl)
...       | inj₂ (inj₁ eq)
            = no (λ tl → ⊥-elim (residLP-no {l} {s} {j} {i} u₁ v₁ best
                    mj mi (subst (λ z → (j Nat.∸ i) Nat.≤ z)
                           (sym eq) ≤-refl) tl))
...       | inj₂ (inj₂ gt)
            = no (λ tl → ⊥-elim (residLP-no {l} {s} {j} {i} u₁ v₁ best
                    mj mi (<⇒≤ gt) tl))

-- Purpose: THE LONG RESIDUAL AT A STAR-FREE LEFT — TOTAL, NO PROVISO.
--   The minimal FIT pair of the left factor decides `TopLong● l s`
--   (`residLP-fit`), and at a star-free left the pair list
--   `allPairs (allTrees l sf)` is COMPLETE, so that record is searched
--   for (`dgpFitSR`) — its `none` says NO pair of the shape exists,
--   which REFUTES the residual outright, the head pair of any candidate
--   carrying the shape itself. This is exactly the question
--   `residLP-●?` cannot answer from a `DGP` record whose minimal pair
--   is LONGER.
-- Used by: SumCompose §6.5 (lp-●-go).
residLP-fit? : ∀ { l s : RE }
  → ( sf : StarFree l )
  → ( bs : Unbounded s
         ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
               ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Dec ( TopLong● l s )
residLP-fit? {l} {s} sf bs with dgpFitSR l sf
... | none noq = no ¬top
  where
  ¬top : ¬ TopLong● l s
  ¬top ( u , ( v , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
    = ⊥-elim (noq ( u , v )
        (allPairs∈ (allTrees l sf) (allTrees∈ l sf u) (allTrees∈ l sf v))
        ( ( ¬e , ¬d₁ ) , le ))
... | found ( u₁ , v₁ ) m∈ ( ( ¬e , ¬d ) , le ) best
    = residLP-fit {l} {s}
        ( ( u₁ , ( v₁ , ( ¬e , ( ¬d , le ) ) ) )
        , ( best-fit sf u₁ v₁ best ) ) bs

```

## 7. Status

Closed here:

* `MGP r` — the minimal-gap ordered pair — is COMPUTED for star-free
  `r` by finite enumeration (`mgp?`). Completeness is CARRIED, not
  stated as an equation: `srch` returns either a winner with its
  membership, its proof and its minimality function, or a function
  witnessing that no listed pair passes — which IS the `nothing` verdict
  (no ordered pair exists then);
* `resid-●?`: given `MGP l`, the residual `TopShort● l s` is DECIDED
  for EVERY `s` (bounded: min gap versus `maxLen ∸ minLen`; unbounded:
  always realisable). The coupled difference-set question of IsoCheck
  §4 item 1 is reduced, at this shape, to the single number `minGapᵍ`;
* `sp-●-full`: the ● fallback search is COMPLETE for star-free left
  factors (computed witness at the §5 demonstration; `nothing` exact)
  and for left factors that are STAR roots (the next bullet; the §6
  demonstrations `XS` and `star-★-mb2` show the sampled `sp-●-right`
  missing real witnesses at both);
* the DUAL: `DGP r` (min-diff DNP pair) is COMPUTED for star-free `r`
  by the SAME search (`dgp?`: `srch` with `P := DNPP` decided by
  `U≟`/`dec-ᵍ`, key flipped), and `lp-●-full` decides the ● LongPair
  residual completely for star-free left factors — the §6 demo shows
  the sampled `lp-●-right` missing a real LongPair that `lp-●-full`
  computes;
* `residLP-●?`: the DUAL of `resid-●?`. Given `DGP l`, the residual
  `TopLong● l s` is DECIDED for every `s`: the record's long-gap
  `δ` is compared with the span `maxLen s ∸ minLen s`, and AT or
  ABOVE the span the residual is REFUTED — `residLP-no` needs no fit
  condition at all, only minimality plus the span bound, so the
  no-side is exact for EVERY minimal record (unlike the short case,
  whose no-branches need the record to fit). BELOW the span the
  record's own pair IS the head pair, so the YES side needs the
  residual's length shape `|u₁| ≤ |v₁|` (`LP-fit?`); at an unbounded
  `s` the pump supplies the winner and the shape is the only proviso.
  The one documented stall: below the span with a minimal pair that is
  LONGER (`|v₁| < |u₁|` — then it is a `LongPair` of `l` itself, the
  FIRST disjunct of `descendLP-●`, not of the residual): neither
  verdict follows from this record, so the answer is `nothing` and the
  caller lifts the record itself. FOR A STAR-FREE LEFT that stall is
  CLOSED by the FIT record: `DGP-fit` searches the minimal pair among
  the pairs that CARRY the shape (`dgpFitSR` over the complete
  `allPairs` list — its `none` IS the statement that no such pair
  exists), and `residLP-fit?` decides `TopLong● l s` TOTAL: below the
  span the fit record with the maxTree/minTree pair of `s` is the
  witness (the pump at an unbounded `s`); at or above the span, and
  with no fit pair at all, the candidate's OWN head pair carries the
  shape, so fit-minimality refutes it — which is why `residLP-no`
  states its minimality for the pairs OF THE SHAPE only. Open stays: a
  star-containing left, whose pair list is not enumerable. (SumCompose
  §7 reads all three outcomes, and the fit record's two verdicts at a star-free left:
  the refutation where NO pair carries the shape, the witness where the
  fit minimum sits below the span.) (Both legs are the mirror image of
  §4: the residual asks the RIGHT pair's difference to exceed the left
  pair's long-gap, so the comparison is `δ` versus `maxLen s ∸ minLen s`
  in the opposite direction from `resid-●?`.)
* the STAR `DGP` at the root, for EVERY body: the minimum long-gap is
  `0` when the body HAS a DNP pair and `minLen` when it has none (only
  star-free bodies can lack one). `lift-d0` uses the swap forests
  `([w₁ , w₂] , [w₂ , w₁])` — equal total weight, so the gap is 0, and
  `inv-★-der` cannot derive the pair (only `star-head`, needing
  `w₁ >ᵍ w₂`, and `star-tail`, needing `w₁ ≡ w₂`, and both are refuted)
  — the §6 demos `fulllp-★` vs `old-misses-lp-★`. `lift-dmin` realises
  the other case with `( [] , [minTree] )` (`no-ᵍ-nilL`), minimal by
  `★-dnp-bound`: at a NON-derivable forest pair the heads can never be
  ordered (`star-head` would derive it), so under `¬ DNP m` they cannot
  be unequal either — `eq?` decides, the pair descends through
  `star-tail`, and the endpoint is the empty left forest. `¬ DNP m` is
  read off the same body search (`dgpSR` keeps the `none` evidence,
  `¬dnp` turns it into the negation); the §6 checks `dgap-b2b★` and
  `dgap-m2★` read the two values back (`2 = minLen b2b` for the
  DNP-free body `b2b`, `0` for the starful body `b2b ● b2b★`). For a
  STARFUL body a DNP pair always exists — `dnp-★` of StarBound §9 (a
  forest and its own head repeated), which also COMPLETES `dnp?` at
  stars in Descend §7.
* the STAR `MGP` at the root, for EVERY body: the star min NRP gap is
  `0` when the body has a derivation and `minLen` when it has none.
  `lift-swap` turns ANY body derivation `u >ᵍ v` (found by the complete
  `rp?`) into the forest pair `([u , v] , [v , u])` — `star-head` takes
  INDEPENDENT tails, so the lengths cancel and the gap is exactly 0,
  whose minimality is free; `lift-min` realises the other case with
  `([minTree] , [])` through `star-cons-nil`, and its minimality is
  `★-min-bound`: with no body rule usable, a star derivation is a
  `star-tail` spine ending in `star-cons-nil`, so every difference is a
  NON-EMPTY forest sum, at least `minLen` (the §6 check `mgap-b2b★`
  reads the computed number back: `2 = minLen b2b`). The earlier
  "gap-monoid modulo the length-gcd" minimisation is thereby COLLAPSED.
* `MGP`/`DGP` at `●` over a left factor with NO related pair
  (`rp? l = no`, a complete decision at every node): under `¬ RP l`
  the `seq₁` family at `(l ● s)` is DEAD — `inv-NRP-●` shows every
  NRP pair is a `seq₂`-lift of an NRP pair of the RIGHT factor — so
  `mgp-●ʳ : MGP s → MGP (l ● s)` (the padded pair, gap preserved by
  `gap-●-pad`). The DUAL needs `¬ RP l` plus a uniqueness hypothesis
  on the left trees (`inv-DNP-●`; DNP carries no length field, so the
  left components must be EQUAL to transport the pair) — that hypothesis
  is now DECIDED: `Uniq r` = `( u v : U r ) → u ≡ v` with `uniq?`, a
  structural decision that says YES exactly at `ε`, at a letter and at
  `●` over unique factors, and NO at `+` (the two injections,
  `LeftU≢RightU`) and at `★` (the empty forest against a one-tree
  forest, `ListU-≢`); for star-free `r` one has `¬ RP r → Uniq r`, so
  the NO cases are exactly the star-containing lefts. `uniq-b2b`
  remains the direct proof at `b2b`. `mgpAny?` computes the
  MGP for every regex of the COMPOSED shape (star roots via `mgpZ?`;
  `●` over an `rp? = no` left, recursively) — its `nothing` is a
  don't-know, NOT the exact no-verdict of `mgp?`. The flagged case
  `m2 = b2b ● b2b★` is settled here: the gap and long-gap are both
  `2` (`mgap-m2body`, `dgap-m2body`), and `sp-●-goM`/`lp-●-dgp` run
  the ● residuals COMPLETELY on that data (realised at the unbounded
  right `b2b★`, rejected at `mb2` — §6 checks at loc 161–164).
* the two HYPOTHESIS-FREE pad lifts on the long side: `dnp-●ˡ-pad` /
  `dgap-●-padˡ` (a DNP pair at a FIXED RIGHT tree) and
  `dnp-●ʳ-pad-self` / `dgap-●-pad-self` (at a FIXED LEFT tree — the
  mirror, with the seq₁ case killed by relating the padding tree to
  ITSELF, `no-ᵍ-self` of `Descend`), plus `dnp-●ˡ-pad²` /
  `dgap-●-pad²` (a DNP pair of the LEFT at TWO arbitrary right trees —
  the only version whose long-gap does NOT cancel: it is the pair's own
  difference plus the padding difference). None of them asks anything
  of the other factor: `dgp-●ʳ`'s `Uniq l` hypothesis exists only
  because `DNP` carries no length field, and a same-tree padding
  cancels in the long-gap (`[m+n]∸[m+o]≡n∸o`) whatever the pair's own
  lengths are. `SumCompose` builds `dgp-●-0ʳ` (ZERO MINIMA) and
  `dgp-●-fit` (the FIT rule, which reads the sum) from them and reads
  the number at a star left in §7 (11): `dgapSC ((c●c)★ ● (b + b●b))
  = 0`.
* `lb-DNP-●` — the inversion BOUND at `●` (with the arithmetic helper
  `pad-lb`). Unlike `inv-DNP-●ˡ-uniq` it names no surviving family and
  asks NOTHING of either regex: inverting the pair's two trees through
  `tree-≟` gives exactly two shapes, and `DNP` already excludes both
  premises of a node derivation — different left trees are a DNP pair
  of the LEFT (else `seq₁` lifts) with their gap cost bounded by the
  right's max length, equal left trees are the lift of a DNP pair of
  the RIGHT (else `seq₂` lifts) with its gap unchanged
  (`dgap-●-pad-self`). `SumCompose` closes the D family at a BOUNDED
  right with it: `dgp-●-min` publishes the right's own minimum when it
  is the smaller family (`R ≤ L ∸ M`), §7 (13) there reads
  `dgapSC (((c●c)●(c●c))★ ● rM3) = 2`.
* `lb-DNP-●-pairR` — the same inversion with the right factor's LENGTH
  RANGE in place of its max length (arithmetic helpers `∸-ext`,
  `∸-spread`). Where `lb-DNP-●` charges a padded left pair the whole
  `M`, this version charges only `M ∸ m` (`m` the factor's MIN length):
  both trees of the padding carry length, and the shorter one is bounded
  BELOW by `m`, so at most their DIFFERENCE cancels — `∸-ext` rewrites
  `(lv ∸ lu) ∸ (M ∸ m)` as the gap of the pair padded at the extreme
  lengths, `∸-spread` makes it a bound for every pair of lengths in
  `[ m , M ]`. The published value is therefore the smaller of the two
  families, `min R (L ∸ (M ∸ m))`, and the caller gets the bound for
  ANY `V` below both. `SumCompose` closes the window `●-goD-min` leaves
  with it (`dgp-●-pairR`/`dgp-●-pairRˡ`, the second witnessing the left
  pair at the two EXTREME trees from `bounds s`/`minTree s`), §7 (14)
  there reads `dgapSC (star-c4 ● ((c⁴) + (c²))) = 2` and
  `dgapSC (star-c4 ● rM4) = 1`.

Open:

1. `MGP`/`DGP` at `+` and `●` nodes whose CHILDREN contain stars. At a
   star ROOT the values are settled (previous bullets), but they do not
   compose through `+`/`●` from min/max alone: the extra families are
   `min { |u| ∸ |v| : u ∈ l , v ∈ s , |v| ≤ |u| }` (the `choice-lr`
   cross pairs — UNGUARDED, so purely a length question) and the
   `seq₂` family at `●`. The window part of this is now CLOSED for one
   bounded side: `cgp.robust.greedyposix.WindowDecide` decides
   `Window`/`Pair₂`/the min-gap scan exactly whenever either side has
   a `MaxLen` witness (bounded scan ranges derived from the window
   itself; `at-dec` as the atom; the `b2b ● b2b★` cross window —
   `m2★`'s body — has a BOUNDED left factor, so it is decided there).
   The COMPOSITION part is CLOSED at `+` for one bounded side and for
   the whole DGP side (`cgp.robust.greedyposix.SumCompose`): with both
   child statuses KNOWN, the three NRP families are folded over the
   cross minimum — `mgp-3f` when `minDiff⊎-lb?`/`minDiff⊎-rb?`
   REALIZES it, `mgp-noL`/`mgp-noR` when the same scan says NO pair
   reaches that bound; `dgp-+` needs no window at all, because the
   reversed pair `(RightU u , LeftU v)` is never ordered
   (`no-ᵍ-+RL`) and is minimized by the `maxLen` witness of the right
   factor against the `minTree` of the left (`rl-cand`, value `0` at
   an unbounded right). The `●` composition over an `rp? = no` left is
   exactly the `seq₂`-only case and is settled (previous bullet; the
   residuals `sp-●-goM`/`lp-●-dgp` are EXACT there, and the right
   `¬ NRP` verdict composes through `inv-NRP-●`).
   Still open: (a) windows with BOTH sides unbounded — the growth/period
   pump is BUILT (`StarBound` §8: `pump` gives an EXACT progression
   `o + p ·i`, `p ≥ 1`, for every `Unbounded r`), and it REALISES the
   cross family of such a `+` node (`pair₂-uu` of `WindowDecide` §4,
   gap read back as `1` for `(b●b)★` against `(b●b)★ ● b)`; the gap of
   a realised pair is a legal scan bound, so the min-gap scan of
   `WindowDecide` §4 is exact at that bound. The scan hypothesis
   itself, `Dec (Window r₁ r₂ k)` at two unbounded sides, is now
   BUILT too: one pump progression is only a SUBSET of a regex's
   lengths (a star body generates the whole additive monoid of its
   word lengths), so the semilinear length sets enter HERE —
   `cgp.robust.greedyposix.Semilinear` has `lenSL` with an EXACT
   `mon` rule for stars (`m★` is the monoid generated by the lengths of
   `m` — not a list of offsets and body lengths, which is wrong, since
   a generator need not be a realizable body length), `len∈` for the
   universal half (every tree has a described length — what a lower
   bound ranges over) and `realize` for the witness half (a described
   value yields a real tree, checked to measure what it claims), the
   membership engine `Sem-dec` (Semilinear §6), and the WINDOW
   decisions (Semilinear §8: `Side`/`Sem-side` compute for each side a
   bound, or a period with a head bound, or a union decomposition;
   `WindowS?` scans completely under the bound `shrink` justifies;
   `WindowSide?`/`minDiff-ub?` are the regex-level form, and
   `SumCompose`'s `+-ub` runs it). The minimum DISTANCE between two
   descriptions is therefore decided — `mgapSC ((b●b)●(b●b)★ +
   (b●b)●(b●b)★) = 0` (SumCompose §7), the shape with no ε-tree and no
   zero minimum on either side. The honest remainder of that engine:
   `Sem-side` answers `nothing` only where a `mon`'s BODY has no
   positive value — no ε-free star body is one. The residuals are
   CLOSED: a body that
   is BOUNDED (`((b●b) + b)★`, lengths {1, 2}) has heads bounded by the
   APÉRY computation (`Semilinear` §7 `hb-mon-bdd`: a head above `p·u`
   has `suc p` positive summands, two prefix sums share a residue mod
   `p`, the block between them — a positive number of copies of `p` — is
   replaced by one fewer copy, a strict predecessor; read back as
   `Semilinear` §9 `sd-mb2`), and a body that is PUMPED
   (`((b●b) ● (b●b)★)★`, body lengths {2,4,6,…}) has heads bounded by
   the TWO-MODULI computation (`Semilinear` §7 `hb-mon-pmp`: the block
   argument caps a head at `p` summands, and a summand above the body's
   head bound `+ p` copies of the body's period descends `p` steps —
   `p · pA` being `pA` copies of the mon's own period; read back as
   `Semilinear` §9 `sd-★-pmp`, `win-★-pmp`), and a body that is a
   MIXED UNION (one branch bounded, one pumped) has heads bounded by
   the SAME two-moduli computation at the LARGER branch bound
   `u ⊔ (hbA + addP p pA)` (`Semilinear` §7 `hb-mon-∪`, `hb-mon-∪ᵖ`:
   a summand above that bound cannot come from the bounded branch; read
   back as `Semilinear` §9 `sd-∪ᵇᵖ`, `sd-∪ᵖᵇ`), and ANY deeper union
   spine by the SPINE VIEW at the largest leaf cap (`Semilinear` §7
   `spine-of?`, `hb-mon-∪ⁿ`: the descent follows whichever pumped leaf
   carries the big summand, any number of pump leaves allowed; read
   back as `Semilinear` §9 `sd-∪ⁿ`, `sd-∪ⁿ²`). (Only the MGP
   side of `+` needs a window — and it needs no window at all when one
   side has a ZERO minimum, which is TESTED (`keyN` is a computed
   number): the `mgp-from0`/`mgp-+ˡ0`/`mgp-+ʳ0` rules of `SumCompose`
   settle those sums (`mgapSC (b2b ● b2b★ + (mb2)★) = 0`).
   (b) `KnownM?` at `●`
   over an `RP` LEFT whose own minimum is NON-zero and whose node is
   NOT star-free (the `seq₁` family is alive there). CLOSED sub-shapes:
   a ZERO minimum on EITHER side settles the node with no window at
   all, because an `NRP` pair's own length field bounds its gap below
   by 0 — so a gap-0 pair is automatically minimal (`mgp-●-0`: a zero
   left minimum through `seq₁`; SumCompose §6.1 `mgp-●-0ʳ`: a zero
   right minimum through `seq₂`, read back as `mgapSC ((b2b★ + b3) ●
   (mb2)★) = 0` — a star over a derivable body always has minimum 0,
   its pair being the swapped forests `u∷v∷[]`/`v∷u∷[]` of
   `lift-swap`); a star-free node is answered by the exact
   enumeration (the `sfM-go` fallback, `mgapSC (mb2 ● b3) = 1`); a
   right factor that is SINGLE-VALUED (`flatVal?` — every tree of it
   has ONE flat length: ε, letters, same-value sums, products; never a
   star, since the empty forest and a one-tree forest differ) and has
   NO related pair transports the LEFT status WHOLE: `inv-●-der`
   refutes the `seq₂` case and the `seq₁` padding CANCELS in the
   node's length field (`[m+n]∸[m+o]≡n∸o`), so the node's ordered
   pairs and gaps ARE the left's (`inv-NRP-●ˡ-flat`, `mgp-●ˡ-flat`);
   that decides a node whose left factor is starful —
   `mgapSC ((b●b)★ ● b) = 2`, the star's own minimum (SumCompose §7
   `mgap-●-lift`), and from it `mgapSC ((b●b)★ ● b + (b + b●b)★) = 0`;
   and the EXACT-DISTANCE rule (`●-bal`/`●-dist`, SumCompose §6.1)
   settles
   the node whenever a related pair of the left — ordered OR a
   DEFICIT pair `len v > len u`, which no published minimum of the
   left carries — balances against a realisable tree pair of the
   right: `len u + len w ≡ len v + len w′` makes an ordered node pair
   of gap 0 (`mgapSC (b2b★ ● b2b★) = 0` at the stars' own minimum
   pairs; `mgapSC ((ε + b2b) ● b2b★) = 0` at a left factor with NO
   ordered pair at all). The witnesses are searched by `at-dec` from
   the fixed `minTree` anchors.
   What is NOT closed is the COMPLETENESS of that search: a node pair
   of gap 0 exists exactly when the length set of the right realises
   the PAIR `(n, n + g)` for a signed difference `g` of a related pair
   of the left. That pair-distance question is now DECIDED
   COMPLETELY at every computable side (`Semilinear` §8: bounded
   scan; a single pump — non-multiple distances decided by the scan
   at the head bound, complete by `dist-ub`; crosses by the full
   union scan; `realize` turns witnesses into trees), consumed by
   `●-pad-sem`. What is left open here is ENUMERATING the
   differences: which `g` a related pair of the left can have is a
   question about PAIR sets, not length sets — the two-dimensional
   construction named in Semilinear §9. Note that the balance equation
   constrains only the NUMBER `g = |u| ∸ |v|`, so an enumeration of the
   differences that occur suffices to reduce the question to the
   decidable one above. A PART of that enumeration is now built
   (`SumCompose` §6.1 `●-mult`/`●-goM-★`): at a star `m ★` a related
   pair whose derivation reaches the EMPTY forest differs by a FOREST
   of body trees, i.e. by a LENGTH of the star — and the length
   description of the star decides exactly which lengths occur
   (`lenSL (m ★) = mon (lenSL m)`, `Sem-dec`, `realize`). So the scan
   walks the DESCRIPTION, with no assumption about the body, against
   the complete pair-distance decision of the right: EXHAUSTIVE at a
   bounded side (the side bound caps the range), immediate at a pumped
   one (`q` copies of the shortest body tree is a star length and a
   multiple of the period, so `Dist?` realises it), component-wise at a
   union. At a left of the form `(m ★) ● r` the star's witnesses are
   carried through the extra factor by padding BOTH sides with the same
   tree (`rp-●-pad`: `seq₁` places no condition on the padding and it
   cancels in the difference). Read back in SumCompose §7 as
   `mgapSC (b2b★ ● (ε + (b●b)●(b●b))) = 0` — a balance at difference
   `4`, which NO minimum pair of the left carries and which the fixed
   anchors miss — as `mgapSC (((b2b + b3) ★) ● (ε + (b2b ● b3))) = 0`,
   where the body has lengths `{2, 3}` and the difference `5` is a
   forest of two DIFFERENT body trees, and as
   `mgapSC ((b2b★ ● b) ● (ε + (b●b)●(b●b))) = 0`, where that
   difference reaches the node only through the padding. The other two
   star rules add nothing to enumerate: `star-head` puts NO condition
   on the tails, so a body WITH a related pair gives the star a gap-0
   pair (`lift-swap` above) and the node is settled at `0` by the zero
   rules (`mgap-●-bodypair`); and when the body has NO related pair
   `★-min-bound` makes the walked set the star's WHOLE difference set,
   so at a bounded right side the scan is exhaustive. CLOSED since:
   the POSITIVE minimum of a `●` node with NO balance, when the left is
   the BARE star over a pair-free body and the right is BOUNDED with a
   KNOWN status — `★-der-diff` below collapses every `seq₁` pair's
   difference to one forest weight, and the record scan in SumCompose
   §6.2 (`●-min-★`, read back as `mgapSC (((b●b●b)★ ● ((b●b●b) + b)))
   = 1` and two more) is exhaustive over a finite pool. CLOSED since
   also for a left NOT built over a star that IS star-free: its pair set
   is a finite list (`allTrees`/`allPairs` above) and every pair is
   decided (`dec-ᵍ`, StarFreeDecide §4), so the record scan becomes the
   PAIR SET itself at an UNBOUNDED right with a PUMP side — SumCompose
   §6.3 (`●-min-pair`, read back as `mgapSC (mb2 ● b2b★) = 1` and
   `mgapSC (((b●b)●(b●b) + b) ● b2b★) = 1`): the pool is the left's
   pairs against right trees at the lengths
   `0..hb + per · suc (maxLen l)`, exhaustive because a pair of right
   LENGTHS descends at its own difference (`Semilinear` `dist-ub`) and
   that difference is bounded by the left's `maxLen`. A pair carrying
   the LONGER tree SECOND is included: it can only be padded TOWARD the
   deficit, its gap is the padding difference MINUS the deficit, and the
   record AT the pump distance `per · suc δ` — which `Semilinear`
   `dist-ge` realizes below the head bound — is admissible and
   strictly smaller whenever the pair's own padding sits above the scan
   range (read back as `mgapSC (((b●b) + (b●b)●b) ● b2b★) = 1`). The
   same scan covers a right whose side is a MIXED UNION — one pumped
   branch beside a bounded one, or ONE pumped LEAF anywhere in a NESTED
   `+` spine with every other branch bounded — SumCompose §6.3's union
   clause (`mix-union?` walks the spine, `●-min-pair-∪` scans at the
   LARGER bound `(hb ⊔ ub) + per · suc (maxLen l)` with `ub` the
   merged bound of the bounded branches, and a pair split
   across the branches is covered by the bounded side's own bound or,
   for a deficit pair, by the record at the top pump distance — read
   back as `mgapSC (((b2b●b2b)●b + b2b●b2b) ● (b2b + (b2b●b2b)★)) = 1`,
   the deficit shape at the same right, and the NESTED shape
   `mgapSC (mb2 ● (b2b + ((b2b●b2b)★ + b6))) = 1` with its deficit
   variant). (A
   star-free left with a BOUNDED right needs none of this: the node is
   star-free and §3's enumeration answers it.) Still open in `1(b)`:
   that scan at a PADDED left `(m ★) ● r` at an UNBOUNDED right — at a
   BOUNDED right it is closed: SumCompose §6.2-bis (`●-min-★seq`)
   splits the pool into the star-pair family with ARBITRARY paddings
   (a shift bounded by `maxLen r`) and a THIRD family, the pairs of
   `r` at equal star trees, read back as
   `mgapSC ((b3★ ● mb2) ● (b³ + b)) = 0` (at an UNBOUNDED right such
   a node is settled only when the right's own minimum is 0, by the
   zero rule); at a TRAILING-STAR left `X ● (m ★)` with PAIR-FREE
   spine `X` a BOUNDED known right is closed by SumCompose §6.2-ter
   (`●-min-★tail`: the spine cancels, one star forest per record),
   read back as `mgapSC (((c●c) ● (d●d)★) ● (b⁶ + b³)) = 1`, while a
   spine WITH related pairs is closed at a BOUNDED known right by
   SumCompose §6.2-quater (`●-min-★spine`: TWO independent star
   forests per record — the pair-set enumeration — with the two right
   trees independent and the forest difference capped by the spines'
   max lengths), read back as `mgapSC (((c²+c) ● (d●d)★)
   ● (b⁶ + b³)) = 0` and `… ● b³ = 1`; at an UNBOUNDED right such
   a spine stays open; and at a right with no
   computable description at all. (A union side with TWO pumped leaves
   needs no scan either: both halves of its top union are stars with
   an ε-tree, the right's status is `0` and the zero rule settles the
   node — read back as
   `mgapSC (mb2 ● (((b2b●b2b)★ + b2b) + (b6 + (b2b●b2b)★))) = 0`.)
   The DGP side of `●` is CLOSED in both directions that the computed
   data decides: both hypotheses of `dgp-●ʳ` are computed data (`rp?`,
   and `uniq?` for the uniqueness), read back in SumCompose §7 as
   `dgapSC (b2b ● b2b★) = 2` and as a published EMPTY verdict at
   `b2b ● c`; and symmetrically at a SINGLE-VALUED right factor
   (`flatVal?`), where a right DNP pair settles the node at long-gap
   `0` (`dgp-●ˡ-flat0`, `dnp-●ʳ-pad0`) or a single-tree right factor
   transports the left verdict (`inv-DNP-●ˡ-uniq`, `dgp-●ˡ-uniq`,
   `dgp-●ˡ-uniq-no`) — read back as `dgapSC ((b●b)★ ● b) = 2` and
   `dgapSC (b2b★ ● (b + b)) = 0`. The first is the DGP counterpart of
   the `mgp-●ˡ-flat` rule and is the FIRST DGP rule at a `●` whose left
   factor has related pairs. Star-free children need no such
   machinery (finite enumeration, §3).
2. The HEADLINE `Dec (Iso r)`: the recursion over the regex using
   `sp-●-full`/`lp-●-full` at `●` and `dec-Iso` (StarFreeDecide §5) at
   star-free roots — item 1(a) is CLOSED for descriptions with
   computable sides, and item 1(b) is closed whenever one child of the
   `●` is settled at a ZERO minimum, or the exact-distance search finds
   a balance, or the right factor is single-valued with no related pair
   (the left status transports through `mgp-●ˡ-flat`), or the left is
   built over a star — bare, or a star with one more factor on its
   right — and the right has computable side data (the spectrum scan
   `●-mult`; at a BARE star over a pair-free body even a REFUTATION is
   closed, by the positive-minimum record scan of SumCompose §6.2), or
   the left is STAR-FREE with ordered pairs of EITHER length shape
   against a right with a PUMP side, or a MIXED UNION with a single
   pumped leaf (the pair-set scan of SumCompose §6.3). What blocks
   it: ENUMERATING the differences of item
   1(b) (the pair-set spectrum above). The pair-distance DECISION is
   no longer a blocker — it is complete at computable sides, at any
   union nesting
   (`Semilinear` §8, `dist-ub` and the union-cross scan, closed at
   nested unions by `dist-ub-∪ⁿ`) and the side
   data now reaches a `mon` over a PUMPED body too (`Semilinear` §7
   `hb-mon-pmp`).
