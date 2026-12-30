```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.StableCheck where

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using (U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; unListU)

import cgp.Word as Word
open Word using (_∈⟦_⟧; _+L_; _+R_; _●_⧺_; _*)
  renaming (ε to ε-word; $_ to $-word)

import cgp.ambig.DescFinite as Finite
open Finite using (charsOf; ∈-map; ∈-concatMap; in-++ˡ; in-++ʳ)

import cgp.greedy.Order as GreedyOrder
import cgp.greedy.MaxWord as GreedyMax
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_; >→¬≡ to >ᵖ→¬≡)

import cgp.posix.PartialDerivative as PosixPD

import cgp.lne.PartialDerivative as LNEPD

import cgp.PDInstance as PDI

import cgp.Recons as Recons

import cgp.empty.AllEmptyParseTree as AllEmpty

import cgp.Utils as Utils
open Utils using (lookup-All; ≤suc-strengthen; NoDup; nd[]; nd∷)

import Data.Char as Char
open Char using (Char)

import Data.List as List
open List using (List; _∷_; []; _++_; length; concatMap; _∷ʳ_)

import Data.List.Properties as ListProperties
open ListProperties using (length-++; ++-assoc; ++-cancelˡ; ∷-injectiveˡ; ∷-injectiveʳ; ++-identityʳ)

import Data.List.Relation.Unary.Any as Any
open Any using (Any; here; there)

import Data.List.Relation.Unary.All as All
open All using (All)

import Data.List.Relation.Unary.All.Properties as AllProperties
open AllProperties using (++⁺)

import Data.Nat as Nat
open Nat using (ℕ; suc; zero; _<_; _>_; _≤_; _+_ ; s≤s; z≤n)

import Data.Nat.Properties as NatProperties
open NatProperties using
  (<-asym; <-irrefl; <⇒≢; +-suc; +-identityʳ; _≤?_
  ; ≤-trans; ≤-refl; n≤1+n; +-mono-≤; m≤m+n; <-≤-trans
  ; m≤m⊔n; m≤n⊔m)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using (Σ; _,_; _×_; proj₁; proj₂; Σ-syntax)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst; subst₂)

import Relation.Nullary as Nullary
open Nullary using (¬_)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Function as Function
open Function using (case_of_)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing)


import cgp.ambig.AmbigCheck as AmbigCheck
open AmbigCheck using
  (UnAmbig; _≈₀_; ≈₀-ε; ≈₀-$; ≈₀-●; ≈₀-+; ≈₀-*; Cast; Cast-pres-flat; ≈₀-sym)

import cgp.robust.greedyposix.Stable as Stable
open Stable using (Stable; stable)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (tri; no-ᵍ-rl; no-ᵖ-if-shorter; ShortPair; LongPair;
  noniso₁→short; noniso₂→long)

import cgp.robust.greedyposix.RobustCheck as RobustExamples

import cgp.robust.greedyposix.StarBound as StarBound

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using (allTrees; allTrees∈; allPairs; allPairs∈)

import cgp.robust.greedyposix.StarFreeDecide as Decide
open Decide using
  ( no-ᵍ-Empty; no-ᵍ-Letter; no-ᵖ-Empty; no-ᵖ-Letter
  ; no-ᵖ-RL
  ; case-ᵍ-LL; case-ᵍ-RR; case-ᵍ-Pair
  ; case-ᵖ-LL; case-ᵖ-RR; case-ᵖ-Pair
  ; StarFree; dec∀; dec⇔)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no; isYes; isNo)



```



open question, is stabiblity decidable?

The exact witness form of a stability failure. Unlike `OrderDiverge`, this
uses one-sided mismatches directly, so no trichotomy theorem is needed.

```agda
OrderMismatch : ∀ (r : RE) (u v : U r) → Set
OrderMismatch r u v =
  ((r ⊢ u >ᵍ v) × ¬ (r ⊢ u >ᵖ v))
  ⊎ ((r ⊢ u >ᵖ v) × ¬ (r ⊢ u >ᵍ v))

NonStable : RE → Set
NonStable r = Σ (U r) λ u → Σ (U r) λ v
  → (proj₁ (flat u) ≡ proj₁ (flat v)) × OrderMismatch r u v

stable→¬nonStable : ∀ { r : RE } → Stable r → ¬ NonStable r
stable→¬nonStable (stable ev) (u , v , eq , inj₁ (dᵍ , ¬dᵖ)) =
  ¬dᵖ (proj₁ (ev u v eq) dᵍ)
stable→¬nonStable (stable ev) (u , v , eq , inj₂ (dᵖ , ¬dᵍ)) =
  ¬dᵍ (proj₂ (ev u v eq) dᵖ)
```

The two orders are decidable on every fixed pair of trees. The recursive
calls are on strict subtrees or strict star tails, so no star-free premise
is needed.

```agda
no-ᵍ-nil-cons : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  { y : U m } { ys : List (U m) }
  → ¬ ((m * nε ` loc) ⊢ ListU [] >ᵍ ListU (y ∷ ys))
no-ᵍ-nil-cons (GreedyOrder.sub ())

case-ᵍ-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  { x y : U m } { xs ys : List (U m) }
  → Dec (m ⊢ x >ᵍ y) → Dec (x ≡ y)
  → Dec ((m * nε ` loc) ⊢ ListU xs >ᵍ ListU ys)
  → Dec ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (yes d) _ _ =
  yes (GreedyOrder.sub (GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} d))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (yes d₂) =
  yes (GreedyOrder.sub (GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e d₂))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (no ¬e) _ = no no-cons
  where
    no-cons : ¬ ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys))
    no-cons (GreedyOrder.sub (GreedyOrder.star-head d)) = ¬d d
    no-cons (GreedyOrder.sub (GreedyOrder.star-tail e _)) = ¬e e
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (no ¬d₂) = no no-tail
  where
    no-tail : ¬ ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys))
    no-tail (GreedyOrder.sub (GreedyOrder.star-head d)) = ¬d d
    no-tail (GreedyOrder.sub (GreedyOrder.star-tail _ d₂)) = ¬d₂ d₂

dec-ᵍ-all : (r : RE) → (u v : U r) → Dec (r ⊢ u >ᵍ v)
dec-ᵍ-all ε EmptyU EmptyU = no no-ᵍ-Empty
dec-ᵍ-all ($ c ` loc) (LetterU c) (LetterU .c) = no no-ᵍ-Letter
dec-ᵍ-all (l + s ` loc) (LeftU x) (LeftU y) =
  case-ᵍ-LL {l} {s} {loc} {x} {y} (dec-ᵍ-all l x y)
dec-ᵍ-all (l + s ` loc) (LeftU x) (RightU y) =
  yes (GreedyOrder.sub GreedyOrder.choice-lr)
dec-ᵍ-all (l + s ` loc) (RightU x) (LeftU y) = no no-ᵍ-rl
dec-ᵍ-all (l + s ` loc) (RightU x) (RightU y) =
  case-ᵍ-RR {l} {s} {loc} {x} {y} (dec-ᵍ-all s x y)
dec-ᵍ-all (l ● s ` loc) (PairU u₁ u₂) (PairU v₁ v₂) =
  case-ᵍ-Pair {l} {s} {loc} {u₁} {v₁} {u₂} {v₂}
    (dec-ᵍ-all l u₁ v₁) (ParseTree._⊢_≟_ l u₁ v₁) (dec-ᵍ-all s u₂ v₂)
dec-ᵍ-all (m * nε ` loc) (ListU []) (ListU []) = no (λ { (GreedyOrder.sub ()) })
dec-ᵍ-all (m * nε ` loc) (ListU []) (ListU (y ∷ ys)) = no no-ᵍ-nil-cons
dec-ᵍ-all (m * nε ` loc) (ListU (x ∷ xs)) (ListU []) =
  yes (GreedyOrder.sub GreedyOrder.star-cons-nil)
dec-ᵍ-all (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys)) =
  case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys}
    (dec-ᵍ-all m x y) (ParseTree._⊢_≟_ m x y)
    (dec-ᵍ-all (m * nε ` loc) (ListU xs) (ListU ys))

no-ᵖ-nil-nil : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ((m * nε ` loc) ⊢ ListU [] >ᵖ ListU [])
no-ᵖ-nil-nil (PosixOrder.len-≡ _ ())
no-ᵖ-nil-nil (PosixOrder.len-> n) = <-irrefl refl n

no-ᵖ-nil-cons-eq : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  { y : U m } { ys : List (U m) }
  → length (proj₁ (flat (ListU {m} {nε} {loc} [])))
    ≡ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → ¬ ((m * nε ` loc) ⊢ ListU [] >ᵖ ListU (y ∷ ys))
no-ᵖ-nil-cons-eq eq (PosixOrder.len-≡ _ ())
no-ᵖ-nil-cons-eq eq (PosixOrder.len-> n) = <⇒≢ n (sym eq)

case-ᵖ-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  { x y : U m } { xs ys : List (U m) }
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
    ≡ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → Dec (m ⊢ x >ᵖ y) → Dec (x ≡ y)
  → Dec ((m * nε ` loc) ⊢ ListU xs >ᵖ ListU ys)
  → Dec ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys))
case-ᵖ-★ {m} {nε} {loc} {x} {y} {xs} {ys} eq (yes d) _ _ =
  yes (PosixOrder.len-≡ eq (PosixOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} d))
case-ᵖ-★ {m} {nε} {loc} {x} {y} {xs} {ys} eq (no ¬d) (yes e) (yes d₂) =
  yes (PosixOrder.len-≡ eq (PosixOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e d₂))
case-ᵖ-★ {m} {nε} {loc} {x} {y} {xs} {ys} eq (no ¬d) (no ¬e) _ = no no-cons
  where
    no-cons : ¬ ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys))
    no-cons (PosixOrder.len-≡ _ (PosixOrder.star-head d)) = ¬d d
    no-cons (PosixOrder.len-≡ _ (PosixOrder.star-tail e _)) = ¬e e
    no-cons (PosixOrder.len-> n) = <⇒≢ n (sym eq)
case-ᵖ-★ {m} {nε} {loc} {x} {y} {xs} {ys} eq (no ¬d) (yes e) (no ¬d₂) = no no-tail
  where
    no-tail : ¬ ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys))
    no-tail (PosixOrder.len-≡ _ (PosixOrder.star-head d)) = ¬d d
    no-tail (PosixOrder.len-≡ _ (PosixOrder.star-tail _ d₂)) = ¬d₂ d₂
    no-tail (PosixOrder.len-> n) = <⇒≢ n (sym eq)

mutual
  dec-ᵖ-all : (r : RE) → (u v : U r) → Dec (r ⊢ u >ᵖ v)
  dec-ᵖ-all r u v with tri (length (proj₁ (flat u))) (length (proj₁ (flat v)))
  ... | inj₁ h = no (no-ᵖ-if-shorter h)
  ... | inj₂ (inj₁ eq) = inner-ᵖ-all r u v eq
  ... | inj₂ (inj₂ h) = yes (PosixOrder.len-> h)

  inner-ᵖ-all : (r : RE) → (u v : U r)
    → length (proj₁ (flat u)) ≡ length (proj₁ (flat v))
    → Dec (r ⊢ u >ᵖ v)
  inner-ᵖ-all ε EmptyU EmptyU eq = no no-ᵖ-Empty
  inner-ᵖ-all ($ c ` loc) (LetterU c) (LetterU .c) eq = no no-ᵖ-Letter
  inner-ᵖ-all (l + s ` loc) (LeftU x) (LeftU y) eq =
    case-ᵖ-LL {l} {s} {loc} {x} {y} eq (dec-ᵖ-all l x y)
  inner-ᵖ-all (l + s ` loc) (LeftU x) (RightU y) eq =
    yes (PosixOrder.len-≡ eq PosixOrder.choice-lr)
  inner-ᵖ-all (l + s ` loc) (RightU x) (LeftU y) eq = no (no-ᵖ-RL eq)
  inner-ᵖ-all (l + s ` loc) (RightU x) (RightU y) eq =
    case-ᵖ-RR {l} {s} {loc} {x} {y} eq (dec-ᵖ-all s x y)
  inner-ᵖ-all (l ● s ` loc) (PairU u₁ u₂) (PairU v₁ v₂) eq =
    case-ᵖ-Pair {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} eq
      (dec-ᵖ-all l u₁ v₁) (ParseTree._⊢_≟_ l u₁ v₁) (dec-ᵖ-all s u₂ v₂)
  inner-ᵖ-all (m * nε ` loc) (ListU []) (ListU []) eq = no no-ᵖ-nil-nil
  inner-ᵖ-all (m * nε ` loc) (ListU []) (ListU (y ∷ ys)) eq = no (no-ᵖ-nil-cons-eq eq)
  inner-ᵖ-all (m * nε ` loc) (ListU (x ∷ xs)) (ListU []) eq =
    yes (PosixOrder.len-≡ eq PosixOrder.star-cons-nil)
  inner-ᵖ-all (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys)) eq =
    case-ᵖ-★ {m} {nε} {loc} {x} {y} {xs} {ys} eq
      (dec-ᵖ-all m x y) (ParseTree._⊢_≟_ m x y)
      (dec-ᵖ-all (m * nε ` loc) (ListU xs) (ListU ys))
```

With decidable fixed-pair relations, absence of a one-sided mismatch is
exactly stability.

```agda
¬nonStable→stable : ∀ { r : RE } → ¬ NonStable r → Stable r
¬nonStable→stable {r} ¬ns = stable ev
  where
    ev : ∀ (u v : U r) → proj₁ (flat u) ≡ proj₁ (flat v)
      → ((r ⊢ u >ᵍ v → r ⊢ u >ᵖ v) × (r ⊢ u >ᵖ v → r ⊢ u >ᵍ v))
    ev u v eq = to-ev , from-ev
      where
        to-ev : r ⊢ u >ᵍ v → r ⊢ u >ᵖ v
        to-ev dᵍ with dec-ᵖ-all r u v
        ... | yes dᵖ = dᵖ
        ... | no ¬dᵖ = ⊥-elim (¬ns (u , v , eq , inj₁ (dᵍ , ¬dᵖ)))

        from-ev : r ⊢ u >ᵖ v → r ⊢ u >ᵍ v
        from-ev dᵖ with dec-ᵍ-all r u v
        ... | yes dᵍ = dᵍ
        ... | no ¬dᵍ = ⊥-elim (¬ns (u , v , eq , inj₂ (dᵖ , ¬dᵍ)))

dec-Stable-from-NonStable : ∀ { r : RE } → Dec (NonStable r) → Dec (Stable r)
dec-Stable-from-NonStable (yes ns) = no (λ st → stable→¬nonStable st ns)
dec-Stable-from-NonStable (no ¬ns) = yes (¬nonStable→stable ¬ns)
```

A word-indexed witness and a complete finite scan of its parse fiber.

```agda
NonStableAt : ∀ (r : RE) (w : List Char) → Set
NonStableAt r w = Σ (U r) λ u → Σ (U r) λ v
  → (proj₁ (flat u) ≡ w) × (proj₁ (flat v) ≡ w) × OrderMismatch r u v

RowNonStable : ∀ (r : RE) (u : U r) (us : List (U r)) → Set
RowNonStable r u us = Σ (U r) λ v
  → Any (_≡_ v) us × OrderMismatch r u v

ColumnNonStable : ∀ (r : RE) (v : U r) (us : List (U r)) → Set
ColumnNonStable r v us = Σ (U r) λ u
  → Any (_≡_ u) us × OrderMismatch r u v

ListNonStable : ∀ (r : RE) (us : List (U r)) → Set
ListNonStable r us = Σ (U r) λ u → Σ (U r) λ v
  → Any (_≡_ u) us × Any (_≡_ v) us × OrderMismatch r u v

orderMismatch? : ∀ (r : RE) (u v : U r) → Dec (OrderMismatch r u v)
orderMismatch? r u v with dec-ᵍ-all r u v | dec-ᵖ-all r u v
... | yes dᵍ | yes dᵖ = no λ
  { (inj₁ (_ , ¬dᵖ)) → ¬dᵖ dᵖ
  ; (inj₂ (_ , ¬dᵍ)) → ¬dᵍ dᵍ }
... | yes dᵍ | no ¬dᵖ = yes (inj₁ (dᵍ , ¬dᵖ))
... | no ¬dᵍ | yes dᵖ = yes (inj₂ (dᵖ , ¬dᵍ))
... | no ¬dᵍ | no ¬dᵖ = no λ
  { (inj₁ (dᵍ , _)) → ¬dᵍ dᵍ
  ; (inj₂ (dᵖ , _)) → ¬dᵖ dᵖ }

rowNonStable? : ∀ (r : RE) (u : U r) (us : List (U r))
  → Dec (RowNonStable r u us)
rowNonStable? r u [] = no (λ { (v , () , _) })
rowNonStable? r u (v ∷ vs) with orderMismatch? r u v
... | yes mm = yes (v , here refl , mm)
... | no ¬mm with rowNonStable? r u vs
...   | yes (w , w∈ , mm) = yes (w , there w∈ , mm)
...   | no ¬row = no λ
    { (w , here refl , mm) → ¬mm mm
    ; (w , there w∈ , mm) → ¬row (w , w∈ , mm) }

columnNonStable? : ∀ (r : RE) (v : U r) (us : List (U r))
  → Dec (ColumnNonStable r v us)
columnNonStable? r v [] = no (λ { (u , () , _) })
columnNonStable? r v (u ∷ us) with orderMismatch? r u v
... | yes mm = yes (u , here refl , mm)
... | no ¬mm with columnNonStable? r v us
...   | yes (w , w∈ , mm) = yes (w , there w∈ , mm)
...   | no ¬column = no λ
    { (w , here refl , mm) → ¬mm mm
    ; (w , there w∈ , mm) → ¬column (w , w∈ , mm) }

listNonStable? : ∀ (r : RE) (us : List (U r)) → Dec (ListNonStable r us)
listNonStable? r [] = no (λ { (u , v , () , _ , _) })
listNonStable? r (u ∷ us) with rowNonStable? r u (u ∷ us)
... | yes (v , v∈ , mm) = yes (u , v , here refl , v∈ , mm)
... | no ¬row with columnNonStable? r u us
...   | yes (w , w∈ , mm) = yes (w , u , there w∈ , here refl , mm)
...   | no ¬column with listNonStable? r us
...     | yes (w , z , w∈ , z∈ , mm) = yes (w , z , there w∈ , there z∈ , mm)
...     | no ¬rest = no λ
      { (w , z , here refl , z∈ , mm) → ¬row (z , z∈ , mm)
      ; (w , z , there w∈ , here refl , mm) → ¬column (w , w∈ , mm)
      ; (w , z , there w∈ , there z∈ , mm) → ¬rest (w , z , w∈ , z∈ , mm) }

∈-parseAllᵖ : ∀ { r : RE } (u : U r) (w : List Char)
  → proj₁ (flat u) ≡ w → Any (_≡_ u) PosixPD.parseAll[ r , w ]
∈-parseAllᵖ {r} u w flat-u≡w =
  subst (λ k → Any (_≡_ u) PosixPD.parseAll[ r , k ]) flat-u≡w
    (proj₂ (PosixPD.parseAll-complete {r} u))

listNonStable→NonStableAt : ∀ { r : RE } { w : List Char } { us : List (U r) }
  → All (λ u → proj₁ (flat u) ≡ w) us
  → ListNonStable r us → NonStableAt r w
listNonStable→NonStableAt sound (u , v , u∈ , v∈ , mm) =
  u , v , lookup-All sound u∈ , lookup-All sound v∈ , mm

nonStableAt→listNonStable : ∀ { r : RE } { w : List Char }
  → NonStableAt r w → ListNonStable r PosixPD.parseAll[ r , w ]
nonStableAt→listNonStable {r} {w} (u , v , flat-u≡w , flat-v≡w , mm) =
  u , v , ∈-parseAllᵖ u w flat-u≡w , ∈-parseAllᵖ v w flat-v≡w , mm

nonStableAt? : ∀ (r : RE) (w : List Char) → Dec (NonStableAt r w)
nonStableAt? r w with listNonStable? r PosixPD.parseAll[ r , w ]
... | yes ns = yes (listNonStable→NonStableAt (PosixPD.parseAll-sound {r} {w}) ns)
... | no ¬ns = no (λ at → ¬ns (nonStableAt→listNonStable at))

NonStableAt→NonStable : ∀ { r : RE } { w : List Char } → NonStableAt r w → NonStable r
NonStableAt→NonStable (u , v , flat-u≡w , flat-v≡w , mm) =
  u , v , trans flat-u≡w (sym flat-v≡w) , mm

NonStable→∃NonStableAt : ∀ { r : RE }
  → NonStable r → Σ (List Char) (NonStableAt r)
NonStable→∃NonStableAt {r} (u , v , eq , mm) =
  proj₁ (flat u) , (u , v , refl , sym eq , mm)
```

Every parse-tree word is over the finite alphabet of its regex.

```agda
word-chars : ∀ { r : RE } { w : List Char }
  → w ∈⟦ r ⟧ → All (λ c → Any (_≡_ c) (charsOf r)) w
word-chars ε-word = All.[]
word-chars ($-word c) = here refl All.∷ All.[]
word-chars {l ● s ` loc} (_●_⧺_ {xs} {ys} x∈ y∈ eq) =
  subst (λ z → All (λ c → Any (_≡_ c) (charsOf (l ● s ` loc))) z) eq
    (++⁺ (All.map (λ c∈ → in-++ˡ (charsOf l) c∈) (word-chars x∈))
         (All.map (λ c∈ → in-++ʳ (charsOf l) c∈) (word-chars y∈)))
word-chars {l + s ` loc} (s +L x∈) =
  All.map (λ c∈ → in-++ˡ (charsOf l) c∈) (word-chars x∈)
word-chars {l + s ` loc} (l +R y∈) =
  All.map (λ c∈ → in-++ʳ (charsOf l) c∈) (word-chars y∈)
word-chars {m * nε ` loc} ((_ +L ε-word) *) = All.[]
word-chars {m * nε ` loc} ((ε +R (_●_⧺_ {xs} {ys} x∈ y∈ eq)) *) =
  subst (λ z → All (λ c → Any (_≡_ c) (charsOf m)) z) eq
    (++⁺ (word-chars x∈) (word-chars y∈))

flat-chars : ∀ { r : RE } (u : U r)
  → All (λ c → Any (_≡_ c) (charsOf r)) (proj₁ (flat u))
flat-chars u = word-chars (proj₂ (flat u))
```

Finite enumeration of all words over an alphabet up to a supplied length.

```agda
wordsOfLength : ℕ → List Char → List (List Char)
wordsOfLength zero al = [] ∷ []
wordsOfLength (suc n) al =
  List.concatMap (λ c → List.map (c ∷_) (wordsOfLength n al)) al

wordsOfLength-complete : ∀ (al w : List Char)
  → All (λ c → Any (_≡_ c) al) w
  → Any (_≡_ w) (wordsOfLength (length w) al)
wordsOfLength-complete al [] hall = here refl
wordsOfLength-complete al (c ∷ w) (c∈ All.∷ hall) =
  ∈-concatMap c∈ (∈-map {f = λ ws → c ∷ ws} (wordsOfLength-complete al w hall))

wordsUpTo : List Char → ℕ → List (List Char)
wordsUpTo al zero = wordsOfLength zero al
wordsUpTo al (suc n) = wordsUpTo al n ++ wordsOfLength (suc n) al

wordsUpTo-complete : ∀ (al w : List Char) (n : ℕ)
  → All (λ c → Any (_≡_ c) al) w → length w ≤ n
  → Any (_≡_ w) (wordsUpTo al n)
wordsUpTo-complete al [] zero hall le = here refl
wordsUpTo-complete al (c ∷ w) zero hall ()
wordsUpTo-complete al w (suc n) hall le with Nat._≟_ (length w) (suc n)
... | yes eq = in-++ʳ (wordsUpTo al n)
    (subst (λ k → Any (_≡_ w) (wordsOfLength k al)) eq
      (wordsOfLength-complete al w hall))
... | no ¬eq = in-++ˡ (wordsUpTo al n)
    (wordsUpTo-complete al w n hall (≤suc-strengthen le ¬eq))

BoundedNonStable : ∀ (r : RE) (n : ℕ) → Set
BoundedNonStable r n = Σ (List Char) λ w
  → NonStableAt r w × length w ≤ n

ListBoundedNonStable : ∀ (r : RE) (n : ℕ) (ws : List (List Char)) → Set
ListBoundedNonStable r n ws = Σ (List Char) λ w
  → Any (_≡_ w) ws × NonStableAt r w × length w ≤ n

boundedAt? : ∀ (r : RE) (n : ℕ) (w : List Char)
  → Dec (NonStableAt r w × length w ≤ n)
boundedAt? r n w with nonStableAt? r w
... | no ¬at = no (λ { (at , _) → ¬at at })
... | yes at with length w ≤? n
...   | yes le = yes (at , le)
...   | no ¬le = no (λ { (_ , le) → ¬le le })

listBoundedNonStable? : ∀ (r : RE) (n : ℕ) (ws : List (List Char))
  → Dec (ListBoundedNonStable r n ws)
listBoundedNonStable? r n [] = no (λ { (w , () , _ , _) })
listBoundedNonStable? r n (w ∷ ws) with boundedAt? r n w
... | yes (at , le) = yes (w , here refl , at , le)
... | no ¬head with listBoundedNonStable? r n ws
...   | yes (z , z∈ , at , le) = yes (z , there z∈ , at , le)
...   | no ¬rest = no λ
    { (z , here refl , at , le) → ¬head (at , le)
    ; (z , there z∈ , at , le) → ¬rest (z , z∈ , at , le) }

boundedNonStable→List : ∀ { r : RE } { n : ℕ }
  → BoundedNonStable r n
  → ListBoundedNonStable r n (wordsUpTo (charsOf r) n)
boundedNonStable→List {r} {n} (w , (u , v , flat-u≡w , flat-v≡w , mm) , le) =
  w , wordsUpTo-complete (charsOf r) w n
        (subst (λ z → All (λ c → Any (_≡_ c) (charsOf r)) z) flat-u≡w (flat-chars u)) le
    , (u , v , flat-u≡w , flat-v≡w , mm) , le

boundedNonStable? : ∀ (r : RE) (n : ℕ) → Dec (BoundedNonStable r n)
boundedNonStable? r n with listBoundedNonStable? r n (wordsUpTo (charsOf r) n)
... | yes (w , _ , at , le) = yes (w , at , le)
... | no ¬scan = no (λ bns → ¬scan (boundedNonStable→List bns))

BoundedNonStable→NonStable : ∀ { r : RE } { n : ℕ }
  → BoundedNonStable r n → NonStable r
BoundedNonStable→NonStable (_ , at , _) = NonStableAt→NonStable at

CounterexampleBound : Set
CounterexampleBound = ∀ (r : RE)
  → Σ ℕ λ n → NonStable r → BoundedNonStable r n

stable-from-bound : CounterexampleBound → ∀ (r : RE) → Dec (Stable r)
stable-from-bound bound r with boundedNonStable? r (proj₁ (bound r))
... | yes bns = no (λ st → stable→¬nonStable st (BoundedNonStable→NonStable bns))
... | no ¬bns = yes (¬nonStable→stable (λ ns → ¬bns (proj₂ (bound r) ns)))
```

```agda
word-≟ : (w₁ w₂ : List Char) → Dec (w₁ ≡ w₂)
word-≟ [] [] = yes refl
word-≟ [] (_ ∷ _) = no (λ ())
word-≟ (_ ∷ _) [] = no (λ ())
word-≟ (c₁ ∷ w₁) (c₂ ∷ w₂) with Char._≟_ c₁ c₂
... | no ¬c = no (λ { refl → ¬c refl })
... | yes refl with word-≟ w₁ w₂
...   | no ¬w = no (λ { refl → ¬w refl })
...   | yes refl = yes refl
```

An exact bounded-path search over a finite vertex supply. This is independent
of the later divergence-graph representation.

```agda
module PathSearch {A : Set}
  (_≟A_ : (x y : A) → Dec (x ≡ y))
  (step : A → A → Set)
  (step? : ∀ x y → Dec (step x y))
  (vertices : List A) where

  data Path : A → A → Set where
    p-nil : ∀ {x} → Path x x
    p-cons : ∀ {x y z} → step x y → Path y z → Path x z

  pathEdges : ∀ {x y} → Path x y → ℕ
  pathEdges p-nil = zero
  pathEdges (p-cons _ p) = suc (pathEdges p)

  pathNodes : ∀ {x y} → Path x y → List A
  pathNodes p-nil = []
  pathNodes (p-cons {y = y} _ p) = y ∷ pathNodes p

  BoundedPath : ℕ → A → A → Set
  BoundedPath n x y = Σ (Path x y) λ p
    → pathEdges p ≤ n × All (λ z → Any (_≡_ z) vertices) (pathNodes p)

  NextPath : List A → ℕ → A → A → Set
  NextPath candidates n x y = Σ A λ z
    → Any (_≡_ z) candidates × step x z × BoundedPath n z y

  mkNextPath : ∀ {candidates n x y} (z : A)
    → Any (_≡_ z) candidates → step x z → BoundedPath n z y
    → NextPath candidates n x y
  mkNextPath z z∈ e (p , le , nodes) = z , z∈ , e , p , le , nodes

  liftNextPath : ∀ {candidates n x y z}
    → NextPath candidates n x y → NextPath (z ∷ candidates) n x y
  liftNextPath (w , w∈ , e , p , le , nodes) =
    mkNextPath w (there w∈) e (p , le , nodes)

  caseNext : ∀ {candidates n x y z}
    → Dec (step x z) → Dec (BoundedPath n z y)
    → Dec (NextPath candidates n x y)
    → Dec (NextPath (z ∷ candidates) n x y)
  caseNext {candidates} {n} {x} {y} {z} (yes e) (yes bp) _ =
    yes (mkNextPath z (here refl) e bp)
  caseNext (yes e) (no ¬bp) (yes rest) = yes (liftNextPath rest)
  caseNext {candidates} {n} {x} {y} {z} (yes e) (no ¬bp) (no ¬rest) = no no-witness
    where
      no-witness : NextPath (z ∷ candidates) n x y → Empty.⊥
      no-witness (w , here refl , _ , p , le , nodes) = ¬bp (p , le , nodes)
      no-witness (w , there w∈ , e' , p' , le' , nodes') =
        ¬rest (w , w∈ , e' , p' , le' , nodes')
  caseNext (no ¬e) _ (yes rest) = yes (liftNextPath rest)
  caseNext {candidates} {n} {x} {y} {z} (no ¬e) _ (no ¬rest) = no no-witness
    where
      no-witness : NextPath (z ∷ candidates) n x y → Empty.⊥
      no-witness (w , here refl , e , _ , _ , _) = ¬e e
      no-witness (w , there w∈ , e' , p' , le' , nodes') =
        ¬rest (w , w∈ , e' , p' , le' , nodes')

  member? : ∀ (x : A) (xs : List A) → Dec (Any (_≡_ x) xs)
  member? x [] = no (λ ())
  member? x (y ∷ ys) with x ≟A y
  ... | yes eq = yes (here eq)
  ... | no ¬xy with member? x ys
  ...   | yes y∈ = yes (there y∈)
  ...   | no ¬y∈ = no λ
    { (here eq) → ¬xy eq
    ; (there y∈) → ¬y∈ y∈ }

  nd-tail : ∀ {x : A} {xs : List A} → NoDup (x ∷ xs) → NoDup xs
  nd-tail (nd∷ _ nd) = nd

  not-cons : ∀ {x z : A} {xs : List A}
    → ¬ (x ≡ z) → (¬ Any (_≡_ x) xs) → ¬ Any (_≡_ x) (z ∷ xs)
  not-cons ¬xz ¬xs (here eq) = ¬xz eq
  not-cons ¬xz ¬xs (there x∈) = ¬xs x∈

  -- Return the suffix beginning at the LAST occurrence of z. The last
  -- occurrence makes z absent from the suffix's destination nodes.
  lastPath : ∀ {x y : A} (z : A) (p : Path x y)
    → All (λ v → Any (_≡_ v) vertices) (pathNodes p)
    → NoDup (pathNodes p) → Any (_≡_ z) (pathNodes p)
    → Σ (Path z y) λ q
      → (¬ Any (_≡_ z) (pathNodes q)) × NoDup (pathNodes q)
        × All (λ v → Any (_≡_ v) vertices) (pathNodes q)
  lastPath z p-nil all nd ()
  lastPath z (p-cons {y = w} e p) (w∈ All.∷ all) (nd∷ _ nd) z∈
    with member? z (pathNodes p)
  ... | yes z∈tail = lastPath z p all nd z∈tail
  ... | no ¬ztail with z∈
  ...   | here refl = p , ¬ztail , nd , all
  ...   | there z∈tail = ⊥-elim (¬ztail z∈tail)

  simpleLastPath : ∀ {x y : A}
    → (Σ (Path x y) λ r
      → (¬ Any (_≡_ x) (pathNodes r)) × NoDup (pathNodes r)
        × All (λ v → Any (_≡_ v) vertices) (pathNodes r))
    → Σ (Path x y) λ r
      → NoDup (x ∷ pathNodes r)
        × All (λ v → Any (_≡_ v) vertices) (pathNodes r)
  simpleLastPath (r , ¬xr , ndr , allr) = r , nd∷ ¬xr ndr , allr

  -- Remove every cycle whose repeated vertex is the current path head.
  shortenPath : ∀ {x y : A} (p : Path x y)
    → All (λ v → Any (_≡_ v) vertices) (pathNodes p)
    → Σ (Path x y) λ q
      → NoDup (x ∷ pathNodes q)
        × All (λ v → Any (_≡_ v) vertices) (pathNodes q)
  shortenPath p-nil all = p-nil , nd∷ (λ ()) nd[] , All.[]
  shortenPath {x} (p-cons {y = z} e p) (z∈ All.∷ all) with x ≟A z
  ... | yes refl = shortenPath p all
  ... | no ¬xz with shortenPath p all
  ...   | (q , ndq , allq) with member? x (pathNodes q)
  ...     | yes x∈ = simpleLastPath (lastPath x q allq (nd-tail ndq) x∈)
  ...     | no ¬xq = p-cons e q , nd∷ (not-cons ¬xz ¬xq) ndq , z∈ All.∷ allq

  remove : ∀ (x : A) (xs : List A) → List A
  remove x [] = []
  remove x (y ∷ ys) with x ≟A y
  ... | yes _ = ys
  ... | no _ = y ∷ remove x ys

  remove-other : ∀ {x y : A} {vs : List A}
    → ¬ (x ≡ y) → Any (_≡_ y) vs → Any (_≡_ y) (remove x vs)
  remove-other {x} {y} {[]} neq ()
  remove-other {x} {y} {v ∷ vs} neq y∈ with x ≟A v | y∈
  ... | yes xv | here vy = ⊥-elim (neq (trans xv (sym vy)))
  ... | yes _ | there y∈' = y∈'
  ... | no _ | here vy = here vy
  ... | no _ | there y∈' = there (remove-other neq y∈')

  remove-length< : ∀ {x : A} {vs : List A}
    → Any (_≡_ x) vs → suc (length (remove x vs)) ≤ length vs
  remove-length< {x} {[]} ()
  remove-length< {x} {v ∷ vs} x∈ with x ≟A v | x∈
  ... | yes _ | _ = ≤-refl
  ... | no ¬xv | here eq = ⊥-elim (¬xv eq)
  ... | no ¬xv | there x∈' = s≤s (remove-length< x∈')

  noDupLength : ∀ {xs : List A} (vs : List A)
    → NoDup xs → All (λ v → Any (_≡_ v) vs) xs
    → length xs ≤ length vs
  noDupLength vs nd[] all = z≤n
  noDupLength {x ∷ xs} vs (nd∷ x∉ ndxs) (x∈ All.∷ all) =
    ≤-trans (s≤s (noDupLength (remove x vs) ndxs reduced)) (remove-length< x∈)
    where
      reduced : All (λ y → Any (_≡_ y) (remove x vs)) xs
      reduced = All.tabulate
        (λ {y} y∈xs → remove-other
          (λ x≡y → x∉ (subst (λ z → Any (_≡_ z) xs) (sym x≡y) y∈xs))
          (lookup-All all y∈xs))

  pathEdges-length : ∀ {x y : A} (p : Path x y)
    → pathEdges p ≡ length (pathNodes p)
  pathEdges-length p-nil = refl
  pathEdges-length (p-cons e p) = cong suc (pathEdges-length p)

  simpleBoundedPath : ∀ {x y : A} (p : Path x y)
    → All (λ v → Any (_≡_ v) vertices) (pathNodes p)
    → Any (_≡_ x) vertices → BoundedPath (length vertices) x y
  simpleBoundedPath {x} p all x∈ with shortenPath p all
  ... | (q , ndq , allq) = q , bound , allq
    where
      full-all : All (λ v → Any (_≡_ v) vertices) (x ∷ pathNodes q)
      full-all = x∈ All.∷ allq

      full-bound : suc (length (pathNodes q)) ≤ length vertices
      full-bound = noDupLength vertices ndq full-all

      bound : pathEdges q ≤ length vertices
      bound = subst (λ n → n ≤ length vertices) (sym (pathEdges-length q))
        (≤-trans (n≤1+n (length (pathNodes q))) full-bound)

  Reachable : A → A → Set
  Reachable x y = Σ (Path x y) λ p
    → All (λ v → Any (_≡_ v) vertices) (pathNodes p)

  mutual
    boundedPath? : ∀ (n : ℕ) (x y : A) → Dec (BoundedPath n x y)
    boundedPath? zero x y with x ≟A y
    ... | yes refl = yes (p-nil , z≤n , All.[])
    ... | no ¬eq = no λ
      { (p-nil , _) → ¬eq refl
      ; (p-cons _ _ , () , _) }
    boundedPath? (suc n) x y with x ≟A y
    ... | yes refl = yes (p-nil , z≤n , All.[])
    ... | no ¬eq with nextPathFrom? vertices n x y
    ...   | yes (z , z∈ , e , p , le , nodes) =
            yes (p-cons e p , s≤s le , z∈ All.∷ nodes)
    ...   | no ¬next = no λ
      { (p-nil , _) → ¬eq refl
      ; (p-cons {y = z} e p , s≤s le , z∈ All.∷ nodes) →
          ¬next (z , z∈ , e , p , le , nodes) }

    nextPathFrom? : ∀ (candidates : List A) (n : ℕ) (x y : A)
      → Dec (NextPath candidates n x y)
    nextPathFrom? [] n x y = no (λ { (z , () , _ , _) })
    nextPathFrom? (z ∷ candidates) n x y =
      caseNext (step? x z) (boundedPath? n z y) (nextPathFrom? candidates n x y)

  path? : ∀ (x y : A) → Any (_≡_ x) vertices → Dec (Reachable x y)
  path? x y x∈ with boundedPath? (length vertices) x y
  ... | yes (p , _ , nodes) = yes (p , nodes)
  ... | no ¬bp = no (λ { (p , nodes) → ¬bp (simpleBoundedPath p nodes x∈) })

  pathWord : ∀ {x y : A}
    → (∀ {x y : A} → step x y → List Char) → Path x y → List Char
  pathWord label p-nil = []
  pathWord label (p-cons e p) = label e ++ pathWord label p

  pathWord-length≤ : ∀ {x y : A}
    → (label : ∀ {x y : A} → step x y → List Char)
    → (∀ {x y : A} (e : step x y) → length (label e) ≤ 1)
    → (p : Path x y) → length (pathWord label p) ≤ pathEdges p
  pathWord-length≤ label label≤1 p-nil = z≤n
  pathWord-length≤ label label≤1 (p-cons e p) =
    subst (λ n → n ≤ suc (pathEdges p)) (sym (length-++ (label e)))
      (+-mono-≤ (label≤1 e) (pathWord-length≤ label label≤1 p))
```

A parse-specific divergence graph supplies exactly the semantics needed to
turn a shortest accepting path into a bounded non-stability witness.

```agda
record DivergenceGraph (r : RE) : Set₁ where
  field
    State : Set
    _≟S_ : (x y : State) → Dec (x ≡ y)
    step : State → State → Set
    step? : ∀ x y → Dec (step x y)
    vertices : List State
    start : State
    start∈ : Any (_≡_ start) vertices
    label : ∀ {x y} → step x y → List Char
    label≤1 : ∀ {x y} (e : step x y) → length (label e) ≤ 1
    accept : State → Set
    accept? : ∀ y → Dec (accept y)
    accept-sound : ∀ {y}
      (p : PathSearch.Path _≟S_ step step? vertices start y)
      → accept y → NonStableAt r (PathSearch.pathWord _≟S_ step step? vertices label p)
    accept-complete : NonStable r
      → Σ State λ y
        → PathSearch.Reachable _≟S_ step step? vertices start y × accept y

  counterexampleBound : Σ ℕ λ n → NonStable r → BoundedNonStable r n
  counterexampleBound = length vertices , bound
    where
      bound : NonStable r → BoundedNonStable r (length vertices)
      bound ns with accept-complete ns
      ... | y , (p , nodes) , acc =
        let q , edge-bound , q-nodes =
              PathSearch.simpleBoundedPath _≟S_ step step? vertices p nodes start∈
            at = accept-sound q acc
         in (PathSearch.pathWord _≟S_ step step? vertices label q
          , at
          , ≤-trans (PathSearch.pathWord-length≤ _≟S_ step step? vertices label label≤1 q)
              edge-bound)

  open PathSearch _≟S_ step step? vertices

  AcceptReachable : List State → Set
  AcceptReachable candidates = Σ State λ y
    → Any (_≡_ y) candidates × accept y × Reachable start y

  liftAcceptReachable : ∀ {candidates : List State} {z : State}
    → AcceptReachable candidates → AcceptReachable (z ∷ candidates)
  liftAcceptReachable (y , y∈ , acc , reach) = y , there y∈ , acc , reach

  final-member : ∀ {x y} → Any (_≡_ x) vertices → (p : Path x y)
    → All (λ z → Any (_≡_ z) vertices) (pathNodes p) → Any (_≡_ y) vertices
  final-member x∈ p-nil _ = x∈
  final-member _ (p-cons {y = z} e p) (z∈ All.∷ nodes) = final-member z∈ p nodes

  caseAcceptReach : ∀ {candidates : List State} {z : State}
    → Dec (accept z) → Dec (Reachable start z)
    → Dec (AcceptReachable candidates)
    → Dec (AcceptReachable (z ∷ candidates))
  caseAcceptReach (yes acc) (yes reach) _ = yes (_ , here refl , acc , reach)
  caseAcceptReach _ _ (yes rest) = yes (liftAcceptReachable rest)
  caseAcceptReach {candidates} {z} (no ¬acc) _ (no ¬rest) = no no-witness
    where
      no-witness : AcceptReachable (z ∷ candidates) → Empty.⊥
      no-witness (y , here refl , acc , _) = ¬acc acc
      no-witness (y , there y∈ , acc , reach) = ¬rest (y , y∈ , acc , reach)
  caseAcceptReach {candidates} {z} (yes acc) (no ¬reach) (no ¬rest) = no no-witness
    where
      no-witness : AcceptReachable (z ∷ candidates) → Empty.⊥
      no-witness (y , here refl , _ , reach) = ¬reach reach
      no-witness (y , there y∈ , acc , reach) = ¬rest (y , y∈ , acc , reach)

  acceptReachable? : (candidates : List State) → Dec (AcceptReachable candidates)
  acceptReachable? [] = no (λ { (y , () , _ , _) })
  acceptReachable? (z ∷ candidates) =
    caseAcceptReach (accept? z) (path? start z start∈) (acceptReachable? candidates)

  nonStable? : Dec (NonStable r)
  nonStable? with acceptReachable? vertices
  ... | yes (y , _ , acc , p , nodes) = yes (NonStableAt→NonStable (accept-sound p acc))
  ... | no ¬found = no λ ns →
    let y , (p , nodes) , acc = accept-complete ns
     in ¬found (y , final-member start∈ p nodes , acc , p , nodes)

stable-from-graphs : (∀ (r : RE) → DivergenceGraph r) → CounterexampleBound
stable-from-graphs graphs r = DivergenceGraph.counterexampleBound (graphs r)

stable-from-graph : ∀ {r : RE} → DivergenceGraph r → Dec (Stable r)
stable-from-graph G = dec-Stable-from-NonStable (DivergenceGraph.nonStable? G)
```

A concrete instantiation for star-free regexes. A state contains a tree pair
and the suffix still to be consumed; only initialization chooses the pair.

```agda
module StarFreeGraph (r : RE) (sf : StarFree r) where

  Pair : Set
  Pair = U r × U r

  State : Set
  State = Maybe (Pair × List Char)

  treePair-≟ : (p q : Pair) → Dec (p ≡ q)
  treePair-≟ (u , v) (u' , v') with ParseTree._⊢_≟_ r u u' | ParseTree._⊢_≟_ r v v'
  ... | no ¬u | _ = no (λ { refl → ¬u refl })
  ... | _ | no ¬v = no (λ { refl → ¬v refl })
  ... | yes refl | yes refl = yes refl

  suffixState-≟ : (x y : Pair × List Char) → Dec (x ≡ y)
  suffixState-≟ (p , w) (q , z) with treePair-≟ p q | word-≟ w z
  ... | no ¬p | _ = no (λ { refl → ¬p refl })
  ... | _ | no ¬w = no (λ { refl → ¬w refl })
  ... | yes refl | yes refl = yes refl

  state-≟ : (x y : State) → Dec (x ≡ y)
  state-≟ nothing nothing = yes refl
  state-≟ nothing (just _) = no (λ ())
  state-≟ (just _) nothing = no (λ ())
  state-≟ (just x) (just y) with suffixState-≟ x y
  ... | no ¬xy = no (λ { refl → ¬xy refl })
  ... | yes refl = yes refl

  data Step : State → State → Set where
    init : (p : Pair) → Step nothing (just (p , proj₁ (flat (proj₁ p))))
    consume : (p : Pair) (c : Char) (cs : List Char)
      → Step (just (p , c ∷ cs)) (just (p , cs))

  step? : (x y : State) → Dec (Step x y)
  step? nothing nothing = no (λ ())
  step? nothing (just ((u , v) , w)) with word-≟ w (proj₁ (flat u))
  ... | no ¬w = no (λ { (init _) → ¬w refl })
  ... | yes refl = yes (init (u , v))
  step? (just _) nothing = no (λ ())
  step? (just (_ , [])) (just _) = no (λ ())
  step? (just (p , c ∷ cs)) (just (q , w)) with treePair-≟ p q | word-≟ w cs
  ... | no ¬p | _ = no (λ { (consume _ _ _) → ¬p refl })
  ... | _ | no ¬w = no (λ { (consume _ _ _) → ¬w refl })
  ... | yes refl | yes refl = yes (consume p c cs)

  pairVertices : List Pair
  pairVertices = allPairs (allTrees r sf)

  suffixes : List Char → List (List Char)
  suffixes [] = [] ∷ []
  suffixes (c ∷ cs) = (c ∷ cs) ∷ suffixes cs

  vertices : List State
  vertices = nothing ∷ List.concatMap
    (λ p → List.map (λ w → just (p , w)) (suffixes (proj₁ (flat (proj₁ p)))))
    pairVertices

  start : State
  start = nothing

  label : ∀ {x y} → Step x y → List Char
  label (init _) = []
  label (consume _ c _) = c ∷ []

  label≤1 : ∀ {x y} (e : Step x y) → length (label e) ≤ 1
  label≤1 (init _) = z≤n
  label≤1 (consume _ _ _) = ≤-refl

  Accept : State → Set
  Accept (just ((u , v) , [])) = proj₁ (flat u) ≡ proj₁ (flat v) × OrderMismatch r u v
  Accept _ = Empty.⊥

  accept? : ∀ y → Dec (Accept y)
  accept? (just ((u , v) , [])) with word-≟ (proj₁ (flat u)) (proj₁ (flat v)) | orderMismatch? r u v
  ... | no ¬eq | _ = no (λ { (eq , _) → ¬eq eq })
  ... | _ | no ¬mm = no (λ { (_ , mm) → ¬mm mm })
  ... | yes eq | yes mm = yes (eq , mm)
  accept? nothing = no (λ ())
  accept? (just (_ , _ ∷ _)) = no (λ ())

  open PathSearch state-≟ Step step? vertices

  ∈l→Any : ∀ {A : Set} {x : A} {xs : List A}
    → MinGap._∈l_ x xs → Any (_≡_ x) xs
  ∈l→Any MinGap.∈l-ˡ = here refl
  ∈l→Any (MinGap.∈l-ʳ m) = there (∈l→Any m)

  pair-membership : (u v : U r) → Any (_≡_ (u , v)) pairVertices
  pair-membership u v = ∈l→Any
    (allPairs∈ (allTrees r sf) (allTrees∈ r sf u) (allTrees∈ r sf v))

  suffixes-current : (w : List Char) → Any (_≡_ w) (suffixes w)
  suffixes-current [] = here refl
  suffixes-current (c ∷ cs) = here refl

  suffixes-tail : (c : Char) (cs : List Char)
    → Any (_≡_ cs) (suffixes (c ∷ cs))
  suffixes-tail c cs = there (suffixes-current cs)

  vertex-just : (p : Pair) (w : List Char)
    → Any (_≡_ p) pairVertices → Any (_≡_ w) (suffixes (proj₁ (flat (proj₁ p))))
    → Any (_≡_ (just (p , w))) vertices
  vertex-just p w p∈ w∈ = there (∈-concatMap p∈ (∈-map w∈))

  suffixes-after : ∀ {z : List Char} {c : Char} {cs : List Char}
    → Any (_≡_ (c ∷ cs)) (suffixes z) → Any (_≡_ cs) (suffixes z)
  suffixes-after {[]} (here ())
  suffixes-after {[]} (there ())
  suffixes-after {x ∷ xs} (here refl) = there (suffixes-current xs)
  suffixes-after {x ∷ xs} (there m) = there (suffixes-after m)

  consumeAll : (p : Pair) (w : List Char)
    → Any (_≡_ p) pairVertices
    → Any (_≡_ w) (suffixes (proj₁ (flat (proj₁ p))))
    → Σ (Path (just (p , w)) (just (p , []))) λ path
      → All (λ s → Any (_≡_ s) vertices) (pathNodes path)
  consumeAll p [] p∈ w∈ = p-nil , All.[]
  consumeAll p (c ∷ cs) p∈ w∈ with consumeAll p cs p∈ (suffixes-after w∈)
  ... | (rest , nodes) = p-cons (consume p c cs) rest
    , vertex-just p cs p∈ (suffixes-after w∈) All.∷ nodes

  accept-complete-graph : NonStable r
    → Σ State λ y → Reachable start y × Accept y
  accept-complete-graph (u , v , eq , mm) with consumeAll (u , v) (proj₁ (flat u))
    (pair-membership u v) (suffixes-current _)
  ... | (rest , nodes) = just ((u , v) , [])
    , (p-cons (init (u , v)) rest
      , vertex-just (u , v) (proj₁ (flat u)) (pair-membership u v)
          (suffixes-current _) All.∷ nodes)
    , (eq , mm)

  consume-sound : ∀ {y} (p : Pair) (prefix w : List Char)
    → (path : Path (just (p , w)) y)
    → proj₁ (flat (proj₁ p)) ≡ prefix ++ w
    → Accept y
    → NonStableAt r (prefix ++ pathWord label path)
  consume-sound (u , v) prefix [] p-nil pair-word (eq , mm) =
    u , v , pair-word , trans (sym eq) pair-word , mm
  consume-sound (u , v) prefix (c ∷ cs) p-nil pair-word acc = ⊥-elim acc
  consume-sound p prefix w (p-cons e rest) pair-word acc with e
  ... | consume _ c cs =
    subst (NonStableAt r) (++-assoc prefix (c ∷ []) (pathWord label rest))
      (consume-sound p (prefix ++ (c ∷ [])) cs rest rec-pw acc)
    where
      rec-pw : proj₁ (flat (proj₁ p)) ≡ (prefix ++ (c ∷ [])) ++ cs
      rec-pw = trans pair-word (sym (++-assoc prefix (c ∷ []) cs))

  accept-sound-graph : ∀ {y}
    → (path : Path start y) → Accept y → NonStableAt r (pathWord label path)
  accept-sound-graph p-nil ()
  accept-sound-graph (p-cons (init p) rest) acc =
    consume-sound p [] _ rest refl acc

  graph : DivergenceGraph r
  graph = record
    { State = State
    ; _≟S_ = state-≟
    ; step = Step
    ; step? = step?
    ; vertices = vertices
    ; start = start
    ; start∈ = here refl
    ; label = label
    ; label≤1 = label≤1
    ; accept = Accept
    ; accept? = accept?
    ; accept-sound = accept-sound-graph
    ; accept-complete = accept-complete-graph
    }

  stable-via-graph? : Dec (Stable r)
  stable-via-graph? = stable-from-graph graph
```

Finite regex positions. Star positions do not carry a repetition index, so
this supply is finite even though the parse-tree set is infinite.

```agda
data _≼RE_ (s : RE) : RE → Set where
  root : s ≼RE s
  fst : ∀ {l r loc} → s ≼RE l → s ≼RE (l ● r ` loc)
  snd : ∀ {l r loc} → s ≼RE r → s ≼RE (l ● r ` loc)
  left : ∀ {l r loc} → s ≼RE l → s ≼RE (l + r ` loc)
  right : ∀ {l r loc} → s ≼RE r → s ≼RE (l + r ` loc)
  star : ∀ {m nε loc} → s ≼RE m → s ≼RE (m * nε ` loc)

subterms : RE → List RE
subterms ε = ε ∷ []
subterms ($ c ` loc) = ($ c ` loc) ∷ []
subterms (l ● s ` loc) = (l ● s ` loc) ∷ (subterms l ++ subterms s)
subterms (l + s ` loc) = (l + s ` loc) ∷ (subterms l ++ subterms s)
subterms (m * nε ` loc) = (m * nε ` loc) ∷ subterms m

subterms-root : ∀ (r : RE) → Any (_≡_ r) (subterms r)
subterms-root ε = here refl
subterms-root ($ c ` loc) = here refl
subterms-root (l ● s ` loc) = here refl
subterms-root (l + s ` loc) = here refl
subterms-root (m * nε ` loc) = here refl

subterm-complete : ∀ {s r : RE} → s ≼RE r → Any (_≡_ s) (subterms r)
subterm-complete root = subterms-root _
subterm-complete (fst {l} p) = there (in-++ˡ (subterms l) (subterm-complete p))
subterm-complete (snd {l} p) = there (in-++ʳ (subterms l) (subterm-complete p))
subterm-complete (left {l} p) = there (in-++ˡ (subterms l) (subterm-complete p))
subterm-complete (right {l} p) = there (in-++ʳ (subterms l) (subterm-complete p))
subterm-complete (star p) = there (subterm-complete p)

re-≟ : (r s : RE) → Dec (r ≡ s)
re-≟ = Finite._≟ᴱ_

module TestPathSearch = PathSearch Nat._≟_
  (λ x y → y ≡ suc x) (λ x y → Nat._≟_ y (suc x))
  (zero ∷ suc zero ∷ suc (suc zero) ∷ [])

test-path-search-yes : isYes
  (TestPathSearch.path? zero (suc (suc zero)) (here refl)) ≡ true
test-path-search-yes = refl

test-path-search-no : isNo
  (TestPathSearch.path? (suc (suc zero)) (suc zero)
    (there (there (here refl)))) ≡ true
test-path-search-no = refl
```

The star-free special case gives an independent exhaustive oracle for later
graph experiments.

```agda
StablePairAtWord : ∀ (r : RE) (u v : U r) → Set
StablePairAtWord r u v = proj₁ (flat u) ≡ proj₁ (flat v)
  → ((r ⊢ u >ᵍ v → r ⊢ u >ᵖ v) × (r ⊢ u >ᵖ v → r ⊢ u >ᵍ v))

stablePairAtWord? : ∀ (r : RE) (u v : U r) → Dec (StablePairAtWord r u v)
stablePairAtWord? r u v with word-≟ (proj₁ (flat u)) (proj₁ (flat v))
... | no ¬eq = yes (λ eq → ⊥-elim (¬eq eq))
... | yes eq with dec⇔ (dec-ᵍ-all r u v) (dec-ᵖ-all r u v)
...   | yes f = yes (λ _ → f)
...   | no ¬f = no (λ f → ¬f (f eq))

AllStablePairs : (r : RE) → Set
AllStablePairs r = ∀ (u v : U r) → StablePairAtWord r u v

allStablePairsSf? : (r : RE) → (sf : StarFree r) → Dec (AllStablePairs r)
allStablePairsSf? r sf =
  dec∀ r sf (λ u → ∀ v → StablePairAtWord r u v)
    (λ u → dec∀ r sf (StablePairAtWord r u) (stablePairAtWord? r u))

stableSf? : (r : RE) → (sf : StarFree r) → Dec (Stable r)
stableSf? r sf with allStablePairsSf? r sf
... | yes f = yes (stable f)
... | no ¬f = no (λ { (stable f) → ¬f f })

-- Concrete checks of the complete fixed-word scan.
test-robex-detected : isYes (nonStableAt? RobustExamples.robex RobustExamples.robex-word) ≡ true
test-robex-detected = refl

test-sepx-detected : isYes (nonStableAt? RobustExamples.sepx ('a' ∷ 'a' ∷ 'b' ∷ [])) ≡ true
test-sepx-detected = refl

test-aa-fiber-clear : isNo (nonStableAt? Iso.aa ('a' ∷ [])) ≡ true
test-aa-fiber-clear = refl

test-b+b-fiber-clear : isNo (nonStableAt? Iso.b+b ('b' ∷ [])) ≡ true
test-b+b-fiber-clear = refl

sf-aa : StarFree Iso.aa
sf-aa = Decide.sf-+ Decide.sf-$ (Decide.sf-● Decide.sf-$ Decide.sf-$)

sf-b+b : StarFree Iso.b+b
sf-b+b = Decide.sf-+ Decide.sf-$ Decide.sf-$

test-aa-stable-via-graph : isYes (StarFreeGraph.stable-via-graph? Iso.aa sf-aa) ≡ true
test-aa-stable-via-graph = refl

test-b+b-stable-via-graph : isYes (StarFreeGraph.stable-via-graph? Iso.b+b sf-b+b) ≡ true
test-b+b-stable-via-graph = refl

sf-robex : StarFree RobustExamples.robex
sf-robex = Decide.sf-●
  (Decide.sf-+ Decide.sf-$ (Decide.sf-● Decide.sf-$ Decide.sf-$))
  (Decide.sf-+ (Decide.sf-● Decide.sf-$ Decide.sf-$) Decide.sf-$)

test-robex-unstable-via-graph : isNo
  (StarFreeGraph.stable-via-graph? RobustExamples.robex sf-robex) ≡ true
test-robex-unstable-via-graph = refl
```

```agda
-- Opposite-direction divergence gives a one-sided stability witness.
orderDiverge→nonStable : ∀ {r : RE} → RobustExamples.OrderDiverge r → NonStable r
orderDiverge→nonStable (u , v , (eq , (dᵍ , dᵖ))) =
  u , v , eq , inj₁ (dᵍ , λ dᵖ′ → PosixOrder.>-asym dᵖ dᵖ′)

-- A reusable one-sided witness, extracted from the existing tight
-- divergence certificate.  POSIX asymmetry refutes the reverse comparison.
nonStable-robex : NonStable RobustExamples.robex
nonStable-robex with RobustExamples.robex-crit
... | (u , v , w , (u≡w , (v≡w , (dᵍ , (dᵖ , _))))) =
  u , v , trans u≡w (sym v≡w) ,
    inj₁ (dᵍ , λ dᵖ′ → PosixOrder.>-asym dᵖ dᵖ′)

nonStable-sepx : NonStable RobustExamples.sepx
nonStable-sepx = orderDiverge→nonStable RobustExamples.sepx-diverge

¬stable-robex : ¬ Stable RobustExamples.robex
¬stable-robex st = stable→¬nonStable st nonStable-robex

¬stable-sepx : ¬ Stable RobustExamples.sepx
¬stable-sepx st = stable→¬nonStable st nonStable-sepx
```

```agda
-- Exact residuals of the non-distributive LNE derivative.  Unlike the
-- POSIX derivative, these transitions do not fuse or distribute sums.
emptyWitnesses : ∀ {l : RE} (ε∈l : RE.ε∈ l) →
  List (Σ[ e ∈ U l ] (AllEmpty.Flat-[] l e))
emptyWitnesses {l} ε∈l =
  PDI.zip-es-flat-[]-es {l} {ε∈l}
    (AllEmpty.mkAllEmptyU {l} ε∈l)
    (AllEmpty.mkAllEmptyU-sound {l} ε∈l)

lne-next : RE → Char → List RE
lne-next ε c = []
lne-next ($ c ` loc) c' with c Char.≟ c'
... | yes refl = ε ∷ []
... | no _ = []
lne-next (l + s ` loc) c = lne-next l c ++ lne-next s c
lne-next (m * nε ` loc) c =
  List.map (λ p → p ● (m * nε ` loc) ` loc) (lne-next m c)
lne-next (l ● s ` loc) c with RE.ε∈? l
... | no _ = List.map (λ p → p ● s ` loc) (lne-next l c)
... | yes ε∈l =
  List.map (λ p → p ● s ` loc) (lne-next l c) ++
    List.concatMap (λ _ → lne-next s c) (emptyWitnesses ε∈l)

data Residual : RE → RE → Set where
  root  : ∀ {r : RE} → Residual r r
  empty : ∀ {c : Char} {loc : ℕ} → Residual ($ c ` loc) ε
  left  : ∀ {l s : RE} {loc : ℕ} {q : RE}
    → Residual l q → Residual (l + s ` loc) q
  right : ∀ {l s : RE} {loc : ℕ} {q : RE}
    → Residual s q → Residual (l + s ` loc) q
  fst   : ∀ {l s : RE} {loc : ℕ} {p : RE}
    → Residual l p → Residual (l ● s ` loc) (p ● s ` loc)
  snd   : ∀ {l s : RE} {loc : ℕ} {q : RE}
    → Residual s q → Residual (l ● s ` loc) q
  star  : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {p : RE}
    → Residual m p → Residual (m * nε ` loc) (p ● (m * nε ` loc) ` loc)

Supply : RE → List RE
Supply ε = ε ∷ []
Supply ($ c ` loc) = ($ c ` loc) ∷ ε ∷ []
Supply (l + s ` loc) = (l + s ` loc) ∷ (Supply l ++ Supply s)
Supply (l ● s ` loc) =
  (l ● s ` loc) ∷ (List.map (λ p → p ● s ` loc) (Supply l) ++ Supply s)
Supply (m * nε ` loc) =
  (m * nε ` loc) ∷ List.map (λ p → p ● (m * nε ` loc) ` loc) (Supply m)

record MapWitness {A B : Set} (f : A → B) (y : B) (xs : List A) : Set where
  constructor map-witness
  field
    value : A
    member : Any (_≡_ value) xs
    equation : f value ≡ y

map-Any⁻ : ∀ {A B : Set} {f : A → B} {y : B} {xs : List A}
  → Any (_≡_ y) (List.map f xs) → MapWitness f y xs
map-Any⁻ {xs = []} ()
map-Any⁻ {f = f} {y = y} {x ∷ xs} (here eq) =
  map-witness x (here refl) (sym eq)
map-Any⁻ {f = f} {y = y} {x ∷ xs} (there m) =
  let w = map-Any⁻ m
  in map-witness (MapWitness.value w) (there (MapWitness.member w))
       (MapWitness.equation w)

any-++⁻ : ∀ {A : Set} {x : A} {xs ys : List A}
  → Any (_≡_ x) (xs ++ ys) → (Any (_≡_ x) xs) ⊎ (Any (_≡_ x) ys)
any-++⁻ {xs = []} m = inj₂ m
any-++⁻ {xs = x ∷ xs} (here eq) = inj₁ (here eq)
any-++⁻ {xs = x ∷ xs} (there m) with any-++⁻ m
... | inj₁ l = inj₁ (there l)
... | inj₂ r = inj₂ r

Residual→Any : ∀ {r q : RE} → Residual r q → Any (_≡_ q) (Supply r)
Residual→Any {r = ε} root = here refl
Residual→Any {r = $ c ` loc} root = here refl
Residual→Any {r = l + s ` loc} root = here refl
Residual→Any {r = l ● s ` loc} root = here refl
Residual→Any {r = m * nε ` loc} root = here refl
Residual→Any (empty {c} {loc}) = there (here refl)
Residual→Any (left {l} p) = there (in-++ˡ (Supply l) (Residual→Any p))
Residual→Any (right {l} p) = there (in-++ʳ (Supply l) (Residual→Any p))
Residual→Any (fst {l} {s} {loc} p) =
  there (in-++ˡ (List.map (λ p → p ● s ` loc) (Supply l))
    (Finite.∈-map {f = λ p → p ● s ` loc} (Residual→Any p)))
Residual→Any (snd {l} {s} {loc} p) =
  there (in-++ʳ (List.map (λ x → x ● s ` loc) (Supply l))
    (Residual→Any p))
Residual→Any (star {m} {nε} {loc} p) =
  there (Finite.∈-map {f = λ p → p ● (m * nε ` loc) ` loc}
    (Residual→Any p))

Any→Residual : ∀ {r q : RE} → Any (_≡_ q) (Supply r) → Residual r q
Any→Residual {r = ε} (here refl) = root
Any→Residual {r = ε} (there ())
Any→Residual {r = $ c ` loc} (here refl) = root
Any→Residual {r = $ c ` loc} (there (here refl)) = empty
Any→Residual {r = $ c ` loc} (there (there ()))
Any→Residual {r = l + s ` loc} (here refl) = root
Any→Residual {r = l + s ` loc} (there m) with any-++⁻ m
... | inj₁ l = left (Any→Residual l)
... | inj₂ r = right (Any→Residual r)
Any→Residual {r = l ● s ` loc} (here refl) = root
Any→Residual {r = l ● s ` loc} (there m) with any-++⁻ m
... | inj₁ mapped =
      let w = map-Any⁻ mapped
      in subst (λ t → Residual (l ● s ` loc) t)
           (MapWitness.equation w)
           (fst (Any→Residual (MapWitness.member w)))
... | inj₂ r = snd (Any→Residual r)
Any→Residual {r = m * nε ` loc} (here refl) = root
Any→Residual {r = m * nε ` loc} (there mapped) with map-Any⁻ mapped
... | map-witness p p∈ eq =
      subst (λ t → Residual (m * nε ` loc) t) eq (star (Any→Residual p∈))
```

```agda
map-cong : ∀ {A B : Set} {f g : A → B} {xs : List A}
  → (∀ x → f x ≡ g x) → List.map f xs ≡ List.map g xs
map-cong {xs = []} h = refl
map-cong {xs = x ∷ xs} h =
  cong₂ _∷_ (h x) (map-cong {xs = xs} (λ y → h y))

map-comp : ∀ {A B C : Set} (f : B → C) (g : A → B) (xs : List A)
  → List.map f (List.map g xs) ≡ List.map (λ x → f (g x)) xs
map-comp f g [] = refl
map-comp f g (x ∷ xs) = cong (f (g x) ∷_) (map-comp f g xs)

map-++ : ∀ {A B : Set} (f : A → B) (xs ys : List A)
  → List.map f (xs ++ ys) ≡ List.map f xs ++ List.map f ys
map-++ f [] ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

map-concatMap : ∀ {A B C : Set} (f : B → C) (g : A → List B)
  (xs : List A) →
  List.map f (List.concatMap g xs) ≡
    List.concatMap (λ x → List.map f (g x)) xs
map-concatMap f g [] = refl
map-concatMap f g (x ∷ xs) =
  trans (map-++ f (g x) (List.concatMap g xs))
    (cong (λ z → List.map f (g x) ++ z) (map-concatMap f g xs))

concatMap-cong : ∀ {A B : Set} {f g : A → List B} {xs : List A}
  → (∀ x → f x ≡ g x) → List.concatMap f xs ≡ List.concatMap g xs
concatMap-cong {xs = []} h = refl
concatMap-cong {xs = x ∷ xs} h =
  cong₂ _++_ (h x) (concatMap-cong {xs = xs} (λ y → h y))

pd-expr-left : ∀ {l s : RE} {loc : ℕ} {c : Char}
  (z : PDI.PDInstance l c) →
  AmbigCheck.pd-expr (PDI.pdinstance-left {l} {s} {loc} {c} z) ≡
    AmbigCheck.pd-expr z
pd-expr-left (PDI.pdinstance {p} _ _) = refl

pd-expr-right : ∀ {l s : RE} {loc : ℕ} {c : Char}
  (z : PDI.PDInstance s c) →
  AmbigCheck.pd-expr (PDI.pdinstance-right {l} {s} {loc} {c} z) ≡
    AmbigCheck.pd-expr z
pd-expr-right (PDI.pdinstance {p} _ _) = refl

pd-expr-fst : ∀ {l r : RE} {loc : ℕ} {c : Char}
  (z : PDI.PDInstance l c) →
  AmbigCheck.pd-expr (PDI.pdinstance-fst {l} {r} {loc} {c} z) ≡
    (AmbigCheck.pd-expr z ● r ` loc)
pd-expr-fst (PDI.pdinstance {p} _ _) = refl

pd-expr-star : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {c : Char}
  (z : PDI.PDInstance m c) →
  AmbigCheck.pd-expr (PDI.pdinstance-star {m} {nε} {loc} {c} z) ≡
    (AmbigCheck.pd-expr z ● (m * nε ` loc) ` loc)
pd-expr-star (PDI.pdinstance {p} _ _) = refl

pd-expr-snd : ∀ {l r : RE} {loc : ℕ} {c : Char}
  (ex : Σ[ e ∈ U l ] (AllEmpty.Flat-[] l e)) (z : PDI.PDInstance r c) →
  AmbigCheck.pd-expr (PDI.mk-snd-pdi {loc = loc} ex z) ≡ AmbigCheck.pd-expr z
pd-expr-snd {l} {r} {loc} {c} (e , AllEmpty.flat-[] _ _) (PDI.pdinstance {p} _ _) = refl

map-pd-expr-left : ∀ {l s : RE} {loc : ℕ} {c : Char}
  (pdis : List (PDI.PDInstance l c)) →
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-left {l} {s} {loc} {c}) pdis) ≡
  List.map AmbigCheck.pd-expr pdis
map-pd-expr-left {l} {s} {loc} {c} pdis =
  trans (map-comp AmbigCheck.pd-expr
           (PDI.pdinstance-left {l} {s} {loc} {c}) pdis)
    (map-cong (λ z → pd-expr-left z))

map-pd-expr-right : ∀ {l s : RE} {loc : ℕ} {c : Char}
  (pdis : List (PDI.PDInstance s c)) →
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-right {l} {s} {loc} {c}) pdis) ≡
  List.map AmbigCheck.pd-expr pdis
map-pd-expr-right {l} {s} {loc} {c} pdis =
  trans (map-comp AmbigCheck.pd-expr
           (PDI.pdinstance-right {l} {s} {loc} {c}) pdis)
    (map-cong (λ z → pd-expr-right z))

map-pd-expr-fst : ∀ {l r : RE} {loc : ℕ} {c : Char}
  (pdis : List (PDI.PDInstance l c)) →
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-fst {l} {r} {loc} {c}) pdis) ≡
  List.map (λ p → AmbigCheck.pd-expr p ● r ` loc) pdis
map-pd-expr-fst {l} {r} {loc} {c} pdis =
  trans (map-comp AmbigCheck.pd-expr
           (PDI.pdinstance-fst {l} {r} {loc} {c}) pdis)
    (map-cong (λ z → pd-expr-fst z))

map-pd-expr-star : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {c : Char}
  (pdis : List (PDI.PDInstance m c)) →
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-star {m} {nε} {loc} {c}) pdis) ≡
  List.map (λ p → AmbigCheck.pd-expr p ● (m * nε ` loc) ` loc) pdis
map-pd-expr-star {m} {nε} {loc} {c} pdis =
  trans (map-comp AmbigCheck.pd-expr
           (PDI.pdinstance-star {m} {nε} {loc} {c}) pdis)
    (map-cong (λ z → pd-expr-star z))

map-pd-expr-snd : ∀ {l r : RE} {loc : ℕ} {c : Char}
  (ex : Σ[ e ∈ U l ] (AllEmpty.Flat-[] l e))
  (pdis : List (PDI.PDInstance r c)) →
  List.map AmbigCheck.pd-expr (List.map (PDI.mk-snd-pdi {loc = loc} ex) pdis) ≡
  List.map AmbigCheck.pd-expr pdis
map-pd-expr-snd {l} {r} {loc} {c} ex pdis =
  trans (map-comp AmbigCheck.pd-expr (PDI.mk-snd-pdi {loc = loc} ex) pdis)
    (map-cong (λ z → pd-expr-snd {loc = loc} ex z))

snd-map-✓ : ∀ {l s : RE} {ε∈l : RE.ε∈ l} {loc : ℕ} (c : Char) →
  List.concatMap (λ _ → List.map AmbigCheck.pd-expr (LNEPD.pdU[ s , c ]))
      (emptyWitnesses ε∈l) ≡
  List.map AmbigCheck.pd-expr
    (PDI.concatmap-pdinstance-snd {l} {s} {ε∈l} {loc} {c}
      (LNEPD.pdU[ s , c ]))
snd-map-✓ {l} {s} {ε∈l} {loc} c =
  trans (concatMap-cong
          {f = λ _ → List.map AmbigCheck.pd-expr (LNEPD.pdU[ s , c ])}
          {g = λ ex → List.map AmbigCheck.pd-expr
                (PDI.pdinstance-snd {loc = loc} ex (LNEPD.pdU[ s , c ]))}
          {xs = emptyWitnesses ε∈l}
          (λ ex → sym (map-pd-expr-snd {l} {s} {loc} {c} ex
                    (LNEPD.pdU[ s , c ]))))
    (sym (map-concatMap AmbigCheck.pd-expr
           (λ ex → PDI.pdinstance-snd {loc = loc} ex (LNEPD.pdU[ s , c ]))
           (emptyWitnesses ε∈l)))

lne-next-fst-✓ : ∀ {l s : RE} {loc : ℕ} (c : Char)
  → (ih : lne-next l c ≡ List.map AmbigCheck.pd-expr (LNEPD.pdU[ l , c ])) →
  List.map (λ p → p ● s ` loc) (lne-next l c) ≡
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-fst {l} {s} {loc} {c}) (LNEPD.pdU[ l , c ]))
lne-next-fst-✓ {l} {s} {loc} c ih =
  trans (cong (List.map (λ p → p ● s ` loc)) ih) step
  where
    step : List.map (λ p → p ● s ` loc)
             (List.map AmbigCheck.pd-expr (LNEPD.pdU[ l , c ])) ≡
           List.map AmbigCheck.pd-expr
             (List.map (PDI.pdinstance-fst {l} {s} {loc} {c})
               (LNEPD.pdU[ l , c ]))
    step = trans (map-comp (λ p → p ● s ` loc) AmbigCheck.pd-expr
                    (LNEPD.pdU[ l , c ]))
      (sym (map-pd-expr-fst {l} {s} {loc} {c} (LNEPD.pdU[ l , c ])))

lne-next-star-✓ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} (c : Char)
  → (ih : lne-next m c ≡ List.map AmbigCheck.pd-expr (LNEPD.pdU[ m , c ])) →
  List.map (λ p → p ● (m * nε ` loc) ` loc) (lne-next m c) ≡
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-star {m} {nε} {loc} {c}) (LNEPD.pdU[ m , c ]))
lne-next-star-✓ {m} {nε} {loc} c ih =
  trans (cong (List.map (λ p → p ● (m * nε ` loc) ` loc)) ih)
    (trans (map-comp (λ p → p ● (m * nε ` loc) ` loc)
                           AmbigCheck.pd-expr (LNEPD.pdU[ m , c ]))
      (sym (map-pd-expr-star {m} {nε} {loc} {c} (LNEPD.pdU[ m , c ]))))

lne-next-add-✓ : ∀ {l s : RE} {loc : ℕ} (c : Char)
  → (ihl : lne-next l c ≡ List.map AmbigCheck.pd-expr (LNEPD.pdU[ l , c ]))
  → (ihr : lne-next s c ≡ List.map AmbigCheck.pd-expr (LNEPD.pdU[ s , c ])) →
  lne-next l c ++ lne-next s c ≡
  List.map AmbigCheck.pd-expr
    (List.map (PDI.pdinstance-left {l} {s} {loc} {c}) (LNEPD.pdU[ l , c ]) ++
     List.map (PDI.pdinstance-right {l} {s} {loc} {c}) (LNEPD.pdU[ s , c ]))
lne-next-add-✓ {l} {s} {loc} c ihl ihr =
  trans (cong₂ _++_ ihl ihr)
    (trans (cong₂ _++_
             (sym (map-pd-expr-left {l} {s} {loc} {c} (LNEPD.pdU[ l , c ])))
             (sym (map-pd-expr-right {l} {s} {loc} {c} (LNEPD.pdU[ s , c ]))))
      (sym (map-++ AmbigCheck.pd-expr
             (List.map (PDI.pdinstance-left {l} {s} {loc} {c})
               (LNEPD.pdU[ l , c ]))
             (List.map (PDI.pdinstance-right {l} {s} {loc} {c})
               (LNEPD.pdU[ s , c ])))))

lne-next-✓ : ∀ (r : RE) (c : Char) →
  lne-next r c ≡ List.map AmbigCheck.pd-expr (LNEPD.pdU[ r , c ])
lne-next-✓ ε c = refl
lne-next-✓ ($ c ` loc) c' with c Char.≟ c'
... | yes refl = refl
... | no _ = refl
lne-next-✓ (l + s ` loc) c =
  lne-next-add-✓ c (lne-next-✓ l c) (lne-next-✓ s c)
lne-next-✓ (m * nε ` loc) c =
  lne-next-star-✓ c (lne-next-✓ m c)
lne-next-✓ (l ● s ` loc) c with RE.ε∈? l
... | no _ = lne-next-fst-✓ c (lne-next-✓ l c)
... | yes ε∈l =
  trans (cong₂ _++_
          (lne-next-fst-✓ c (lne-next-✓ l c))
          (trans (cong (λ z → List.concatMap (λ _ → z) (emptyWitnesses ε∈l))
                  (lne-next-✓ s c))
            (snd-map-✓ {l} {s} {ε∈l} {loc} c)))
    (sym (map-++ AmbigCheck.pd-expr
           (List.map (PDI.pdinstance-fst {l} {s} {loc} {c})
             (LNEPD.pdU[ l , c ]))
           (PDI.concatmap-pdinstance-snd {l} {s} {ε∈l} {loc} {c}
             (LNEPD.pdU[ s , c ]))))

All-concatMap : ∀ {A B : Set} {P : B → Set} {f : A → List B} {xs : List A}
  → (∀ x → Any (_≡_ x) xs → All P (f x)) → All P (List.concatMap f xs)
All-concatMap {xs = []} h = All.[]
All-concatMap {xs = x ∷ xs} h =
  ++⁺ (h x (here refl))
    (All-concatMap {xs = xs} (λ y y∈ → h y (there y∈)))

All-map : ∀ {A B : Set} {P : B → Set} {f : A → B} {xs : List A}
  → All (λ x → P (f x)) xs → All P (List.map f xs)
All-map {xs = []} h = All.[]
All-map {xs = x ∷ xs} (All._∷_ h h') = h All.∷ All-map h'

-- Closure of the exact residual supply under one LNE transition.
Residual-closed : ∀ (r q : RE)
  → Residual r q → (c : Char) → All (λ p → Residual r p) (lne-next q c)
Residual-closed ε q root c = All.[]
Residual-closed ($ c ` loc) q root c' with c Char.≟ c'
... | yes refl = empty All.∷ All.[]
... | no _ = All.[]
Residual-closed ($ c ` loc) q empty c' = All.[]
Residual-closed (l + s ` loc) q root c =
  ++⁺ (All.map left (Residual-closed l l root c))
          (All.map right (Residual-closed s s root c))
Residual-closed (l + s ` loc) q (left p) c =
  All.map left (Residual-closed l q p c)
Residual-closed (l + s ` loc) q (right p) c =
  All.map right (Residual-closed s q p c)
Residual-closed (l ● s ` loc) q root c with RE.ε∈? l
... | no _ = All-map (All.map fst (Residual-closed l l root c))
... | yes ε∈l = ++⁺ (All-map (All.map fst (Residual-closed l l root c)))
                    (All-concatMap {f = λ _ → lne-next s c}
                      {xs = emptyWitnesses ε∈l}
                      (λ _ _ → All.map snd (Residual-closed s s root c)))
Residual-closed (l ● s ` loc) q (fst {p = p₀} p) c with RE.ε∈? p₀
... | no _ = All-map (All.map fst (Residual-closed l p₀ p c))
... | yes ε∈p₀ = ++⁺ (All-map (All.map fst (Residual-closed l p₀ p c)))
                    (All-concatMap {f = λ _ → lne-next s c}
                      {xs = emptyWitnesses ε∈p₀}
                      (λ _ _ → All.map snd (Residual-closed s s root c)))
Residual-closed (l ● s ` loc) q (snd p) c =
  All.map snd (Residual-closed s q p c)
Residual-closed (m * nε ` loc) q root c =
  All-map (All.map star (Residual-closed m m root c))
Residual-closed (m * nε ` loc) q (star {p = p₀} p) c with RE.ε∈? p₀
... | no _ = All-map (All.map star (Residual-closed m p₀ p c))
... | yes ε∈p₀ = ++⁺ (All-map (All.map star (Residual-closed m p₀ p c)))
                    (All-concatMap {f = λ _ → lne-next (m * nε ` loc) c}
                      {xs = emptyWitnesses ε∈p₀}
                      (λ _ _ → All-map (All.map star (Residual-closed m m root c))))
```

```agda
Residual-pdU : ∀ {r q : RE} {c : Char}
  → Residual r q → (z : PDI.PDInstance q c)
  → Any (_≡_ z) (LNEPD.pdU[ q , c ]) → Residual r (AmbigCheck.pd-expr z)
Residual-pdU {r} {q} {c} h z z∈ =
  lookup-All (Residual-closed r q h c)
    (subst (λ xs → Any (_≡_ (AmbigCheck.pd-expr z)) xs)
      (sym (lne-next-✓ q c)) (Finite.∈-map z∈))

Supply-closed : ∀ {r q : RE} {c : Char}
  → Any (_≡_ q) (Supply r) →
  All (λ p → Any (_≡_ p) (Supply r)) (lne-next q c)
Supply-closed {r} {q} {c} q∈ =
  All.map Residual→Any (Residual-closed r q (Any→Residual q∈) c)

pdU-closed : ∀ {r q : RE} {c : Char}
  → Any (_≡_ q) (Supply r) → (z : PDI.PDInstance q c)
  → Any (_≡_ z) (LNEPD.pdU[ q , c ]) →
  Any (_≡_ (AmbigCheck.pd-expr z)) (Supply r)
pdU-closed {r} {q} {c} q∈ z z∈ =
  Residual→Any (Residual-pdU (Any→Residual q∈) z z∈)
```

```agda
nextL : RE → Char → List RE
nextL r c = List.map AmbigCheck.pd-expr (LNEPD.pdU[ r , c ])

nextL-closed : ∀ {r q : RE} {c : Char}
  → Any (_≡_ q) (Supply r) →
  All (λ p → Any (_≡_ p) (Supply r)) (nextL q c)
nextL-closed {r} {q} {c} q∈ =
  subst (λ xs → All (λ p → Any (_≡_ p) (Supply r)) xs)
    (lne-next-✓ q c) (Supply-closed q∈)

nextL-member : ∀ {r : RE} {c : Char} (z : PDI.PDInstance r c)
  → Any (_≡_ z) (LNEPD.pdU[ r , c ]) →
  Any (_≡_ (AmbigCheck.pd-expr z)) (nextL r c)
nextL-member z z∈ = Finite.∈-map z∈

nextL-complete : ∀ {r : RE} {c : Char} {p : RE}
  → Any (_≡_ p) (nextL r c) →
  MapWitness AmbigCheck.pd-expr p (LNEPD.pdU[ r , c ])
nextL-complete {r} {c} {p} p∈ = map-Any⁻ p∈

any-RE? : ∀ (p : RE) (xs : List RE) → Dec (Any (_≡_ p) xs)
any-RE? p [] = no (λ ())
any-RE? p (x ∷ xs) with re-≟ p x
... | yes eq = yes (here eq)
... | no ¬eq with any-RE? p xs
...   | yes m = yes (there m)
...   | no ¬m = no λ
  { (here eq) → ¬eq eq
  ; (there m) → ¬m m }

data LStep : RE → RE → RE → RE → Char → Set where
  lstep : ∀ {p q p' q' : RE} {c : Char}
    → Any (_≡_ p') (nextL p c) → Any (_≡_ q') (nextL q c) →
    LStep p q p' q' c

LStep? : ∀ (p q p' q' : RE) (c : Char) → Dec (LStep p q p' q' c)
LStep? p q p' q' c with any-RE? p' (nextL p c) | any-RE? q' (nextL q c)
... | yes p∈ | yes q∈ = yes (lstep p∈ q∈)
... | yes p∈ | no ¬q∈ = no λ { (lstep _ q∈) → ¬q∈ q∈ }
... | no ¬p∈ | _ = no λ { (lstep p∈ _) → ¬p∈ p∈ }

LStep-sound : ∀ {p q p' q' : RE} {c : Char}
  → LStep p q p' q' c →
  MapWitness AmbigCheck.pd-expr p' (LNEPD.pdU[ p , c ]) ×
  MapWitness AmbigCheck.pd-expr q' (LNEPD.pdU[ q , c ])
LStep-sound (lstep p∈ q∈) = nextL-complete p∈ , nextL-complete q∈

LStep-complete : ∀ {p q : RE} {c : Char}
  (z₁ : PDI.PDInstance p c) (z₂ : PDI.PDInstance q c)
  → Any (_≡_ z₁) (LNEPD.pdU[ p , c ])
  → Any (_≡_ z₂) (LNEPD.pdU[ q , c ]) →
  LStep p q (AmbigCheck.pd-expr z₁) (AmbigCheck.pd-expr z₂) c
LStep-complete z₁ z₂ z₁∈ z₂∈ =
  lstep (nextL-member z₁ z₁∈) (nextL-member z₂ z₂∈)
```

```agda
-- Equal star heads force any derivation to use star-tail.
star-tail-ᵍ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys)
  → (m * nε ` loc) ⊢ ListU xs >ᵍ ListU ys
star-tail-ᵍ {m} {nε} {loc} {x} {y} {xs} {ys} e
  (GreedyOrder.sub (GreedyOrder.star-head d)) =
  ⊥-elim (>ᵍ→¬≡ d e)
star-tail-ᵍ {m} {nε} {loc} {x} {y} {xs} {ys} e
  (GreedyOrder.sub (GreedyOrder.star-tail _ d)) = d

star-tail-ᵖ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
    ≡ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys)
  → (m * nε ` loc) ⊢ ListU xs >ᵖ ListU ys
star-tail-ᵖ {m} {nε} {loc} {x} {y} {xs} {ys} e lenEq
  (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
star-tail-ᵖ {m} {nε} {loc} {x} {y} {xs} {ys} e lenEq
  (PosixOrder.len-≡ _ (PosixOrder.star-head d)) =
  ⊥-elim (>ᵖ→¬≡ d e)
star-tail-ᵖ {m} {nε} {loc} {x} {y} {xs} {ys} e lenEq
  (PosixOrder.len-≡ _ (PosixOrder.star-tail _ d)) = d

star-tail-word : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → proj₁ (flat (ListU {m} {nε} {loc} xs))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} ys))
star-tail-word {m} {nε} {loc} {x} {y} {xs} {ys} e h with e
... | refl with flat x | flat (ListU {m} {nε} {loc} xs)
       | flat (ListU {m} {nε} {loc} ys)
... | (wx , _) | (wxs , _) | (wys , _) =
  ++-cancelˡ wx wxs wys h

star-tail-order : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → OrderMismatch (m * nε ` loc) (ListU xs) (ListU ys)
star-tail-order {m} {nε} {loc} {x} {y} {xs} {ys} e h
  (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (star-tail-ᵍ e dᵍ ,
    λ dTailᵖ → ¬dᵖ
      (PosixOrder.len-≡ (cong length h)
        (PosixOrder.star-tail e dTailᵖ)))
star-tail-order {m} {nε} {loc} {x} {y} {xs} {ys} e h
  (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (star-tail-ᵖ e (cong length h) dᵖ ,
    λ dTailᵍ → ¬dᵍ
      (GreedyOrder.sub (GreedyOrder.star-tail e dTailᵍ)))

star-tail-nonStableAt : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → NonStableAt (m * nε ` loc) (proj₁ (flat (ListU {m} {nε} {loc} xs)))
star-tail-nonStableAt {m} {nε} {loc} {x} {y} {xs} {ys} e h mm =
  ListU xs , ListU ys , refl ,
    sym (star-tail-word {xs = xs} {ys = ys} e h) ,
    star-tail-order {xs = xs} {ys = ys} e h mm
```

```agda
star-word : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → proj₁ (flat (ListU {m} {nε} {loc} xs))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} ys))
star-word {m} {nε} {loc} {x} {y} {xs} {ys} hword hfull
  with flat x | flat y | flat (ListU {m} {nε} {loc} xs)
       | flat (ListU {m} {nε} {loc} ys)
... | (wx , _) | (wy , _) | (wxs , _) | (wys , _) =
  ++-cancelˡ wx wxs wys
    (subst (λ z → wx ++ wxs ≡ z)
      (sym (cong (λ w → w ++ wys) hword)) hfull)

star-agree-head-order : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → StablePairAtWord m x y → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → OrderMismatch (m * nε ` loc) (ListU xs) (ListU ys)
star-agree-head-order {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull
  (inj₁ ((GreedyOrder.sub (GreedyOrder.star-head dHead)) , ¬dᵖ)) =
  ⊥-elim (¬dᵖ
    (PosixOrder.len-≡ (cong length hfull)
      (PosixOrder.star-head (proj₁ (stagree hword) dHead))))
star-agree-head-order {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull
  (inj₁ ((GreedyOrder.sub (GreedyOrder.star-tail e dTail)) , ¬dᵖ)) =
  inj₁ (dTail , λ dTailᵖ → ¬dᵖ
    (PosixOrder.len-≡ (cong length hfull)
      (PosixOrder.star-tail e dTailᵖ)))
star-agree-head-order {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull (inj₂ ((PosixOrder.len-> hlen) , ¬dᵍ)) =
  ⊥-elim (<⇒≢ hlen (sym (cong length hfull)))
star-agree-head-order {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull
  (inj₂ ((PosixOrder.len-≡ _ (PosixOrder.star-head dHead)) , ¬dᵍ)) =
  ⊥-elim (¬dᵍ
    (GreedyOrder.sub
      (GreedyOrder.star-head (proj₂ (stagree hword) dHead))))
star-agree-head-order {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull
  (inj₂ ((PosixOrder.len-≡ _ (PosixOrder.star-tail e dTail)) , ¬dᵍ)) =
  inj₂ (dTail , λ dTailᵍ → ¬dᵍ
    (GreedyOrder.sub (GreedyOrder.star-tail e dTailᵍ)))

star-agree-head-nonStableAt : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → StablePairAtWord m x y → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → NonStableAt (m * nε ` loc) (proj₁ (flat (ListU {m} {nε} {loc} xs)))
star-agree-head-nonStableAt {m} {nε} {loc} {x} {y} {xs} {ys}
  stagree hword hfull mm =
  ListU xs , ListU ys , refl ,
    sym (star-word {xs = xs} {ys = ys} hword hfull) ,
    star-agree-head-order {xs = xs} {ys = ys} stagree hword hfull mm
```

```agda
listU-nil-length : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  length (proj₁ (flat (ListU {m} {nε} {loc} []))) ≡ zero
listU-nil-length {m} {nε} {loc} = refl

listU-cons-length≥1 : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {y : U m} {ys : List (U m)} →
  suc zero ≤ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
listU-cons-length≥1 {m} {nε} {loc} {y} {ys} =
  subst (λ n → suc zero ≤ n) (sym (StarBound.len-ListU (y ∷ ys)))
    (≤-trans (StarBound.len≥1 nε y)
      (NatProperties.m≤m+n (length (proj₁ (flat y))) (StarBound.wlen ys)))

star-nil-cons-length : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {y : U m} {ys : List (U m)} →
  length (proj₁ (flat (ListU {m} {nε} {loc} []))) <
  length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
star-nil-cons-length {m} {nε} {loc} {y} {ys} =
  subst (λ n → n < length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))))
    (sym (listU-nil-length {m} {nε} {loc}))
    (listU-cons-length≥1 {m} {nε} {loc} {y} {ys})

star-nil-cons-⊥ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {y : U m} {ys : List (U m)} {w : List Char}
  → proj₁ (flat (ListU {m} {nε} {loc} [])) ≡ w
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w
  → OrderMismatch (m * nε ` loc) (ListU []) (ListU (y ∷ ys)) → ⊥
star-nil-cons-⊥ {m} {nε} {loc} {y} {ys} _ _ (inj₁ (dᵍ , ¬dᵖ)) =
  no-ᵍ-nil-cons dᵍ
star-nil-cons-⊥ {m} {nε} {loc} {y} {ys} _ _ (inj₂ (dᵖ , ¬dᵍ)) =
  no-ᵖ-if-shorter (star-nil-cons-length {m} {nε} {loc} {y} {ys}) dᵖ

star-cons-nil-⊥ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {y : U m} {ys : List (U m)} {w : List Char}
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w
  → proj₁ (flat (ListU {m} {nε} {loc} [])) ≡ w
  → OrderMismatch (m * nε ` loc) (ListU (y ∷ ys)) (ListU []) → ⊥
star-cons-nil-⊥ {m} {nε} {loc} {y} {ys} _ _ (inj₁ (dᵍ , ¬dᵖ)) =
  ¬dᵖ (PosixOrder.len-> (star-nil-cons-length {m} {nε} {loc} {y} {ys}))
star-cons-nil-⊥ {m} {nε} {loc} {y} {ys} _ _ (inj₂ (dᵖ , ¬dᵍ)) =
  ¬dᵍ (GreedyOrder.sub GreedyOrder.star-cons-nil)
```

```agda
pair-agree-of-¬mm : ∀ {r : RE} {u v : U r}
  → ¬ OrderMismatch r u v → StablePairAtWord r u v
pair-agree-of-¬mm {r} {u} {v} ¬mm hword = to , from
  where
    to : r ⊢ u >ᵍ v → r ⊢ u >ᵖ v
    to dᵍ with dec-ᵖ-all r u v
    ... | yes dᵖ = dᵖ
    ... | no ¬dᵖ = ⊥-elim (¬mm (inj₁ (dᵍ , ¬dᵖ)))
    from : r ⊢ u >ᵖ v → r ⊢ u >ᵍ v
    from dᵖ with dec-ᵍ-all r u v
    ... | yes dᵍ = dᵍ
    ... | no ¬dᵍ = ⊥-elim (¬mm (inj₂ (dᵖ , ¬dᵍ)))

nonStableAt-of-¬StablePairAtWord : ∀ {r : RE} {u v : U r}
  → proj₁ (flat u) ≡ proj₁ (flat v) → ¬ StablePairAtWord r u v →
  NonStableAt r (proj₁ (flat u))
nonStableAt-of-¬StablePairAtWord {r} {u} {v} hword ¬stable =
  u , v , refl , sym hword , mm
  where
    mm : OrderMismatch r u v
    mm with orderMismatch? r u v
    ... | yes mm = mm
    ... | no ¬mm = ⊥-elim (¬stable (pair-agree-of-¬mm ¬mm))

data StarDecompose (m : RE) (nε : ε∉ m) (loc : ℕ)
  (x y : U m) (xs ys : List (U m)) : Set where
  stable-head : (hword : proj₁ (flat x) ≡ proj₁ (flat y)) →
    StablePairAtWord m x y →
    NonStableAt (m * nε ` loc) (proj₁ (flat (ListU {m} {nε} {loc} xs))) →
    StarDecompose m nε loc x y xs ys
  body-bad : (hword : proj₁ (flat x) ≡ proj₁ (flat y)) →
    ¬ StablePairAtWord m x y → NonStableAt m (proj₁ (flat x)) →
    StarDecompose m nε loc x y xs ys
  different-heads : proj₁ (flat x) ≢ proj₁ (flat y) →
    StarDecompose m nε loc x y xs ys

star-cons-nonStableAt-decompose : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {w : List Char}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → StarDecompose m nε loc x y xs ys
star-cons-nonStableAt-decompose {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hfull-u hfull-v mm with word-≟ (proj₁ (flat x)) (proj₁ (flat y))
... | no ¬hword = different-heads ¬hword
... | yes hword with stablePairAtWord? m x y
...   | yes stagree = stable-head hword stagree
      (star-agree-head-nonStableAt {xs = xs} {ys = ys} stagree hword
        (trans hfull-u (sym hfull-v)) mm)
...   | no ¬stagree = body-bad hword ¬stagree
      (nonStableAt-of-¬StablePairAtWord hword ¬stagree)
```

```agda
recons-residual : ∀ {r : RE} {c : Char} {u : U r}
  {z : PDI.PDInstance r c} → Recons.Recons u z →
  Σ[ p ∈ RE ] Σ[ u' ∈ U p ] Σ[ w ∈ List Char ]
    (proj₁ (flat u') ≡ w × proj₁ (flat u) ≡ c ∷ w)
recons-residual (Recons.recons {p} {r} {c} {w} {inj} {sound-ev} u
  (w∈p , inj-unflat≡u)) =
  p , ParseTree.unflat w∈p , w ,
    (cong proj₁ (ParseTree.flat∘unflat w∈p) ,
      trans (sym (cong (λ t → proj₁ (flat t)) inj-unflat≡u))
        (trans (sound-ev (ParseTree.unflat w∈p))
          (cong (c ∷_) (cong proj₁ (ParseTree.flat∘unflat w∈p)))))
```

```agda
record ReconsWitness {r : RE} {c : Char} (u : U r)
  (xs : List (PDI.PDInstance r c)) : Set where
  constructor recons-witness
  field
    pdi : PDI.PDInstance r c
    member : Any (_≡_ pdi) xs
    proof : Recons.Recons u pdi

any-recons : ∀ {r : RE} {c : Char} {u : U r}
  {xs : List (PDI.PDInstance r c)} →
  Any (Recons.Recons u) xs → ReconsWitness u xs
any-recons {xs = []} ()
any-recons {xs = z ∷ xs} (here h) = recons-witness z (here refl) h
any-recons {xs = z ∷ xs} (there m) =
  let w = any-recons m
  in recons-witness (ReconsWitness.pdi w)
       (there (ReconsWitness.member w)) (ReconsWitness.proof w)

lne-descent : ∀ {r : RE} {c : Char} {ws : List Char} {u v : U r}
  → proj₁ (flat u) ≡ c ∷ ws → proj₁ (flat v) ≡ c ∷ ws →
  Σ[ p ∈ RE ] Σ[ q ∈ RE ] Σ[ u' ∈ U p ] Σ[ v' ∈ U q ]
    (proj₁ (flat u') ≡ ws × proj₁ (flat v') ≡ ws)
lne-descent {r} {c} {ws} {u} {v} hu hv =
  let z₁ = any-recons (LNEPD.pdU-complete u hu)
      z₂ = any-recons (LNEPD.pdU-complete v hv)
      r₁ = recons-residual (ReconsWitness.proof z₁)
      r₂ = recons-residual (ReconsWitness.proof z₂)
      (p , u' , w₁ , (u'≡w₁ , u≡c∷w₁)) = r₁
      (q , v' , w₂ , (v'≡w₂ , v≡c∷w₂)) = r₂
      w₁≡ws = sym (ListProperties.∷-injectiveʳ (trans (sym hu) u≡c∷w₁))
      w₂≡ws = sym (ListProperties.∷-injectiveʳ (trans (sym hv) v≡c∷w₂))
  in p , q , u' , v' , (trans u'≡w₁ w₁≡ws , trans v'≡w₂ w₂≡ws)
```

```agda
concat-tail-word : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≡ y
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → proj₁ (flat z) ≡ proj₁ (flat w)
concat-tail-word {l} {s} {loc} {x} {y} {z} {w} e h with e
... | refl with flat x | flat z | flat w
... | (wx , _) | (wz , _) | (ww , _) =
  ++-cancelˡ wx wz ww h

concat-tail-ᵍ : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≡ y
  → (l ● s ` loc) ⊢ PairU x z >ᵍ PairU y w
  → s ⊢ z >ᵍ w
concat-tail-ᵍ {l} {s} {loc} {x} {y} {z} {w} e
  (GreedyOrder.sub (GreedyOrder.seq₁ d)) =
  ⊥-elim (>ᵍ→¬≡ d e)
concat-tail-ᵍ {l} {s} {loc} {x} {y} {z} {w} e
  (GreedyOrder.sub (GreedyOrder.seq₂ _ d)) = d

concat-tail-ᵖ : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≡ y
  → length (proj₁ (flat (PairU {l} {s} {loc} x z)))
    ≡ length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → (l ● s ` loc) ⊢ PairU x z >ᵖ PairU y w
  → s ⊢ z >ᵖ w
concat-tail-ᵖ {l} {s} {loc} {x} {y} {z} {w} e lenEq
  (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
concat-tail-ᵖ {l} {s} {loc} {x} {y} {z} {w} e lenEq
  (PosixOrder.len-≡ _ (PosixOrder.seq₁ d)) =
  ⊥-elim (>ᵖ→¬≡ d e)
concat-tail-ᵖ {l} {s} {loc} {x} {y} {z} {w} e lenEq
  (PosixOrder.len-≡ _ (PosixOrder.seq₂ _ d)) = d

concat-tail-order : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≡ y
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → OrderMismatch s z w
concat-tail-order {l} {s} {loc} {x} {y} {z} {w} e h
  (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (concat-tail-ᵍ e dᵍ ,
    λ dTailᵖ → ¬dᵖ
      (PosixOrder.len-≡ (cong length h)
        (PosixOrder.seq₂ e dTailᵖ)))
concat-tail-order {l} {s} {loc} {x} {y} {z} {w} e h
  (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (concat-tail-ᵖ e (cong length h) dᵖ ,
    λ dTailᵍ → ¬dᵍ
      (GreedyOrder.sub (GreedyOrder.seq₂ e dTailᵍ)))

concat-tail-nonStableAt : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {word : List Char}
  → x ≡ y
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ word
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ word
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → NonStableAt s (proj₁ (flat z))
concat-tail-nonStableAt {l} {s} {loc} {x} {y} {z} {w} {word}
  e hfull-u hfull-v mm =
  z , w , refl ,
    sym (concat-tail-word {l} {s} {loc} {x} {y} {z} {w} e
      (trans hfull-u (sym hfull-v))) ,
    concat-tail-order {l} {s} {loc} {x} {y} {z} {w} e
      (trans hfull-u (sym hfull-v)) mm
```

```agda
concat-word : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → proj₁ (flat z) ≡ proj₁ (flat w)
concat-word {l} {s} {loc} {x} {y} {z} {w} hword hfull
  with flat x | flat y | flat z | flat w
... | (wx , _) | (wy , _) | (wz , _) | (ww , _) =
  ++-cancelˡ wx wz ww
    (subst (λ t → wx ++ wz ≡ t)
      (sym (cong (λ w → w ++ ww) hword)) hfull)

concat-agree-left-order : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → StablePairAtWord l x y → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → OrderMismatch s z w
concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull
  (inj₁ ((GreedyOrder.sub (GreedyOrder.seq₁ dHead)) , ¬dᵖ)) =
  ⊥-elim (¬dᵖ
    (PosixOrder.len-≡ (cong length hfull)
      (PosixOrder.seq₁ (proj₁ (stagree hword) dHead))))
concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull
  (inj₁ ((GreedyOrder.sub (GreedyOrder.seq₂ e dTail)) , ¬dᵖ)) =
  inj₁ (dTail , λ dTailᵖ → ¬dᵖ
    (PosixOrder.len-≡ (cong length hfull)
      (PosixOrder.seq₂ e dTailᵖ)))
concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull (inj₂ ((PosixOrder.len-> hlen) , ¬dᵍ)) =
  ⊥-elim (<⇒≢ hlen (sym (cong length hfull)))
concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull
  (inj₂ ((PosixOrder.len-≡ _ (PosixOrder.seq₁ dHead)) , ¬dᵍ)) =
  ⊥-elim (¬dᵍ
    (GreedyOrder.sub
      (GreedyOrder.seq₁ (proj₂ (stagree hword) dHead))))
concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull
  (inj₂ ((PosixOrder.len-≡ _ (PosixOrder.seq₂ e dTail)) , ¬dᵍ)) =
  inj₂ (dTail , λ dTailᵍ → ¬dᵍ
    (GreedyOrder.sub (GreedyOrder.seq₂ e dTailᵍ)))

concat-agree-left-nonStableAt : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → StablePairAtWord l x y → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → NonStableAt s (proj₁ (flat z))
concat-agree-left-nonStableAt {l} {s} {loc} {x} {y} {z} {w}
  stagree hword hfull mm =
  z , w , refl ,
    sym (concat-word {l} {s} {loc} {x} {y} {z} {w} hword hfull) ,
    concat-agree-left-order {l} {s} {loc} {x} {y} {z} {w}
      stagree hword hfull mm
```

```agda
data ConcatDecompose (l s : RE) (loc : ℕ)
  (x y : U l) (z w : U s) : Set where
  stable-left : (hword : proj₁ (flat x) ≡ proj₁ (flat y)) →
    StablePairAtWord l x y → NonStableAt s (proj₁ (flat z)) →
    ConcatDecompose l s loc x y z w
  left-bad : (hword : proj₁ (flat x) ≡ proj₁ (flat y)) →
    ¬ StablePairAtWord l x y → NonStableAt l (proj₁ (flat x)) →
    ConcatDecompose l s loc x y z w
  different-left : proj₁ (flat x) ≢ proj₁ (flat y) →
    ConcatDecompose l s loc x y z w

concat-nonStableAt-decompose : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {word : List Char}
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ word
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ word
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → ConcatDecompose l s loc x y z w
concat-nonStableAt-decompose {l} {s} {loc} {x} {y} {z} {w} {word}
  hfull-u hfull-v mm with word-≟ (proj₁ (flat x)) (proj₁ (flat y))
... | no ¬hword = different-left ¬hword
... | yes hword with stablePairAtWord? l x y
...   | yes stagree = stable-left hword stagree
      (concat-agree-left-nonStableAt {l} {s} {loc} {x} {y} {z} {w}
        stagree hword (trans hfull-u (sym hfull-v)) mm)
...   | no ¬stagree = left-bad hword ¬stagree
      (nonStableAt-of-¬StablePairAtWord hword ¬stagree)
```

```agda
data DescentResult (r : RE) (w : List Char) : Set where
  residual : ∀ {p : RE} {w' : List Char} → NonStableAt p w' → DescentResult r w
  node : NonStableAt r w → DescentResult r w

residual-or-node : ∀ {r p : RE} {u v : U p} {wNode w : List Char}
  → NonStableAt r wNode → proj₁ (flat u) ≡ w → proj₁ (flat v) ≡ w →
  DescentResult r wNode
residual-or-node {r} {p} {u} {v} {wNode} {w} nodeWitness u≡w v≡w with orderMismatch? p u v
... | yes mm = residual (u , v , u≡w , v≡w , mm)
... | no ¬mm = node nodeWitness

descent-result-go : ∀ {r p q : RE} {u : U p} {v : U q} {wNode w : List Char}
  → NonStableAt r wNode → proj₁ (flat u) ≡ w → proj₁ (flat v) ≡ w →
  DescentResult r wNode
descent-result-go {r} {p} {q} {u} {v} {wNode} {w} nodeWitness u≡w v≡w with re-≟ p q
... | no ¬pq = node nodeWitness
... | yes refl = residual-or-node {r = r} {p = p} {u = u} {v = v}
      {wNode = wNode} {w = w} nodeWitness u≡w v≡w

different-left-descent : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {c : Char} {ws : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ c ∷ ws
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ c ∷ ws
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → DescentResult (l ● s ` loc) (c ∷ ws)
different-left-descent {l} {s} {loc} {x} {y} {z} {w} {c} {ws}
  _ hfull-u hfull-v mm with lne-descent {r = l ● s ` loc} {c = c} {ws = ws}
    {u = PairU x z} {v = PairU y w} hfull-u hfull-v
... | (p , q , u' , v' , (u'≡ws , v'≡ws)) =
  descent-result-go {r = l ● s ` loc} {p = p} {q = q} {u = u'} {v = v'}
    {wNode = c ∷ ws} {w = ws}
    (PairU x z , PairU y w , hfull-u , hfull-v , mm) u'≡ws v'≡ws
```

```agda
node-short-or-long : ∀ {r : RE} {w : List Char}
  → NonStableAt r w → ShortPair r ⊎ LongPair r
node-short-or-long {r} {w} (u , v , _ , _ , mm) with mm
... | inj₁ (dᵍ , ¬dᵖ) = inj₁ (noniso₁→short (u , v , dᵍ , ¬dᵖ))
... | inj₂ (dᵖ , ¬dᵍ) = inj₂ (noniso₂→long (u , v , dᵖ , ¬dᵍ))
```

```agda
node-star-cases : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {w : List Char}
  → NonStableAt (m * nε ` loc) w →
  (ShortPair m ⊎ StarBound.NormShort m nε loc) ⊎
  (LongPair m ⊎ StarBound.NormLong m nε loc)
node-star-cases {m} {nε} {loc} {w} ns with node-short-or-long ns
... | inj₁ sp = inj₁ (StarBound.short-★-normalize {m = m} {nε = nε} {loc = loc} sp)
... | inj₂ lp = inj₂ (StarBound.long-★-normalize {m = m} {nε = nε} {loc = loc} lp)
```

```agda
choice-ll-order : ∀ {l s : RE} {loc : ℕ} {x y : U l}
  → proj₁ (flat (LeftU {l} {s} {loc} x)) ≡ proj₁ (flat (LeftU {l} {s} {loc} y))
  → OrderMismatch (l + s ` loc) (LeftU x) (LeftU y) → OrderMismatch l x y
choice-ll-order {l} {s} {loc} {x} {y} hfull (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (choice-ll-ᵍ dᵍ ,
    λ dTailᵖ → ¬dᵖ
      (PosixOrder.len-≡ (cong length hfull) (PosixOrder.choice-ll dTailᵖ)))
  where
    choice-ll-ᵍ : (l + s ` loc) ⊢ LeftU x >ᵍ LeftU y → l ⊢ x >ᵍ y
    choice-ll-ᵍ (GreedyOrder.sub (GreedyOrder.choice-ll d)) = d
choice-ll-order {l} {s} {loc} {x} {y} hfull (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-ll-ᵖ (cong length hfull) dᵖ ,
    λ dTailᵍ → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-ll dTailᵍ)))
  where
    choice-ll-ᵖ : length (proj₁ (flat (LeftU {l} {s} {loc} x))) ≡
                  length (proj₁ (flat (LeftU {l} {s} {loc} y))) →
                  (l + s ` loc) ⊢ LeftU x >ᵖ LeftU y → l ⊢ x >ᵖ y
    choice-ll-ᵖ lenEq (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
    choice-ll-ᵖ _ (PosixOrder.len-≡ _ (PosixOrder.choice-ll d)) = d

choice-rr-order : ∀ {l s : RE} {loc : ℕ} {x y : U s}
  → proj₁ (flat (RightU {l} {s} {loc} x)) ≡ proj₁ (flat (RightU {l} {s} {loc} y))
  → OrderMismatch (l + s ` loc) (RightU x) (RightU y) → OrderMismatch s x y
choice-rr-order {l} {s} {loc} {x} {y} hfull (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (choice-rr-ᵍ dᵍ ,
    λ dTailᵖ → ¬dᵖ
      (PosixOrder.len-≡ (cong length hfull) (PosixOrder.choice-rr dTailᵖ)))
  where
    choice-rr-ᵍ : (l + s ` loc) ⊢ RightU x >ᵍ RightU y → s ⊢ x >ᵍ y
    choice-rr-ᵍ (GreedyOrder.sub (GreedyOrder.choice-rr d)) = d
choice-rr-order {l} {s} {loc} {x} {y} hfull (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-rr-ᵖ (cong length hfull) dᵖ ,
    λ dTailᵍ → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-rr dTailᵍ)))
  where
    choice-rr-ᵖ : length (proj₁ (flat (RightU {l} {s} {loc} x))) ≡
                  length (proj₁ (flat (RightU {l} {s} {loc} y))) →
                  (l + s ` loc) ⊢ RightU x >ᵖ RightU y → s ⊢ x >ᵖ y
    choice-rr-ᵖ lenEq (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
    choice-rr-ᵖ _ (PosixOrder.len-≡ _ (PosixOrder.choice-rr d)) = d

choice-nonStableAt-decompose : ∀ {l s : RE} {loc : ℕ} {w : List Char}
  → NonStableAt (l + s ` loc) w → NonStableAt l w ⊎ NonStableAt s w
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (LeftU x , LeftU y , hfull-u , hfull-v , mm) =
  inj₁ (x , y , hfull-u , hfull-v , choice-ll-order (trans hfull-u (sym hfull-v)) mm)
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (RightU x , RightU y , hfull-u , hfull-v , mm) =
  inj₂ (x , y , hfull-u , hfull-v , choice-rr-order (trans hfull-u (sym hfull-v)) mm)
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (LeftU x , RightU y , hfull-u , hfull-v , inj₁ (dᵍ , ¬dᵖ)) =
  ⊥-elim (¬dᵖ
    (PosixOrder.len-≡ (cong length (trans hfull-u (sym hfull-v)))
      PosixOrder.choice-lr))
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (LeftU x , RightU y , hfull-u , hfull-v , inj₂ (dᵖ , ¬dᵍ)) =
  ⊥-elim (¬dᵍ (GreedyOrder.sub GreedyOrder.choice-lr))
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (RightU x , LeftU y , hfull-u , hfull-v , inj₁ (dᵍ , ¬dᵖ)) =
  ⊥-elim (no-ᵍ-rl dᵍ)
choice-nonStableAt-decompose {l} {s} {loc} {w}
  (RightU x , LeftU y , hfull-u , hfull-v , inj₂ (dᵖ , ¬dᵍ)) =
  ⊥-elim (no-ᵖ-RL (cong length (trans hfull-u (sym hfull-v))) dᵖ)
```

```agda
concat-word-preserving : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {c : Char} {ws : List Char}
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ c ∷ ws
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ c ∷ ws
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → DescentResult (l ● s ` loc) (c ∷ ws)
concat-word-preserving {l} {s} {loc} {x} {y} {z} {w} {c} {ws}
  hfull-u hfull-v mm with concat-nonStableAt-decompose hfull-u hfull-v mm
... | stable-left _ _ ns = residual ns
... | left-bad _ _ ns = residual ns
... | different-left ¬hword =
  different-left-descent ¬hword hfull-u hfull-v mm
```

```agda
star-different-head-descent : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → DescentResult (m * nε ` loc) (c ∷ ws)
star-different-head-descent {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  _ hfull-u hfull-v mm with lne-descent {r = m * nε ` loc} {c = c} {ws = ws}
    {u = ListU (x ∷ xs)} {v = ListU (y ∷ ys)} hfull-u hfull-v
... | (p , q , u' , v' , (u'≡ws , v'≡ws)) =
  descent-result-go {r = m * nε ` loc} {p = p} {q = q} {u = u'} {v = v'}
    {wNode = c ∷ ws} {w = ws}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , hfull-u , hfull-v , mm) u'≡ws v'≡ws

star-word-preserving : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → DescentResult (m * nε ` loc) (c ∷ ws)
star-word-preserving {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  hfull-u hfull-v mm with star-cons-nonStableAt-decompose hfull-u hfull-v mm
... | stable-head _ _ ns = residual ns
... | body-bad _ _ ns = residual ns
... | different-heads ¬hword =
  star-different-head-descent ¬hword hfull-u hfull-v mm
```

```agda
orderMismatch-irrefl : ∀ {r : RE} {u : U r} → OrderMismatch r u u → ⊥
orderMismatch-irrefl (inj₁ (dᵍ , _)) = >ᵍ→¬≡ dᵍ refl
orderMismatch-irrefl (inj₂ (dᵖ , _)) = >ᵖ→¬≡ dᵖ refl

nonStableAt-descent : ∀ {r : RE} {c : Char} {ws : List Char}
  → NonStableAt r (c ∷ ws) → DescentResult r (c ∷ ws)
nonStableAt-descent {r = ε} {c} {ws} (EmptyU , EmptyU , _ , _ , mm) =
  ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent {r = $ c₀ ` loc} {c} {ws}
  (LetterU _ , LetterU _ , _ , _ , mm) =
  ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent {r = l + s ` loc} {c} {ws} ns with choice-nonStableAt-decompose ns
... | inj₁ child = residual child
... | inj₂ child = residual child
nonStableAt-descent {r = l ● s ` loc} {c} {ws}
  (PairU x z , PairU y w , hfull-u , hfull-v , mm) =
  concat-word-preserving hfull-u hfull-v mm
nonStableAt-descent {r = m * nε ` loc} {c} {ws}
  (ListU [] , ListU [] , _ , _ , mm) = ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent {r = m * nε ` loc} {c} {ws}
  (ListU [] , ListU (y ∷ ys) , hfull-u , hfull-v , mm) =
  ⊥-elim (star-nil-cons-⊥ hfull-u hfull-v mm)
nonStableAt-descent {r = m * nε ` loc} {c} {ws}
  (ListU (x ∷ xs) , ListU [] , hfull-u , hfull-v , mm) =
  ⊥-elim (star-cons-nil-⊥ hfull-u hfull-v mm)
nonStableAt-descent {r = m * nε ` loc} {c} {ws}
  (ListU (x ∷ xs) , ListU (y ∷ ys) , hfull-u , hfull-v , mm) =
  star-word-preserving hfull-u hfull-v mm
```

```agda
star-head-word-length≤ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} →
  length (proj₁ (flat x)) ≤
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
star-head-word-length≤ {m} {nε} {loc} {x} {xs} =
  subst (λ n → length (proj₁ (flat x)) ≤ n)
    (sym (length-++ (proj₁ (flat x)) {ys = proj₁ (flat (ListU {m} {nε} {loc} xs))}))
    (NatProperties.m≤m+n (length (proj₁ (flat x)))
      (length (proj₁ (flat (ListU {m} {nε} {loc} xs)))))

star-tail-word-length< : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} →
  length (proj₁ (flat (ListU {m} {nε} {loc} xs))) <
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
star-tail-word-length< {m} {nε} {loc} {x} {xs} =
  subst (λ n → length (proj₁ (flat (ListU {m} {nε} {loc} xs))) < n)
    (sym (length-++ (proj₁ (flat x)) {ys = proj₁ (flat (ListU {m} {nε} {loc} xs))}))
    (subst (λ n → length (proj₁ (flat (ListU {m} {nε} {loc} xs))) < n)
      (NatProperties.+-comm (length (proj₁ (flat (ListU {m} {nε} {loc} xs))))
        (length (proj₁ (flat x))))
      (NatProperties.m<m+n (length (proj₁ (flat (ListU {m} {nε} {loc} xs))))
        {n = length (proj₁ (flat x))} (StarBound.len≥1 nε x)))

reSize : RE → ℕ
reSize ε = 1
reSize ($ c ` loc) = 1
reSize (l + s ` loc) = suc (Nat._+_ (reSize l) (reSize s))
reSize (l ● s ` loc) = suc (Nat._+_ (reSize l) (reSize s))
reSize (m * nε ` loc) = suc (reSize m)

word-tail-length< : ∀ (c : Char) (ws : List Char) →
  length ws < length (c ∷ ws)
word-tail-length< c ws = NatProperties.≤-refl
```

```agda
data Measure< (r₁ r₂ : RE) (w₁ w₂ : List Char) : Set where
  word< : length w₁ < length w₂ → Measure< r₁ r₂ w₁ w₂
  size< : length w₁ ≤ length w₂ → reSize r₁ < reSize r₂ →
    Measure< r₁ r₂ w₁ w₂

data MeasuredDescent (r : RE) (w : List Char) : Set where
  residual : ∀ {p : RE} {w' : List Char} → NonStableAt p w' →
    Measure< p r w' w → MeasuredDescent r w
  node : NonStableAt r w → MeasuredDescent r w

star-stable-head-measured : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → StablePairAtWord m x y → proj₁ (flat x) ≡ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → MeasuredDescent (m * nε ` loc) (c ∷ ws)
star-stable-head-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  stagree hword hfull-u hfull-v mm =
  residual (star-agree-head-nonStableAt {m} {nε} {loc} {x} {y} {xs} {ys}
    stagree hword (trans hfull-u (sym hfull-v)) mm)
    (word< (subst (λ n → length (proj₁ (flat (ListU {m} {nε} {loc} xs))) < n)
      (cong length hfull-u) (star-tail-word-length< {m} {nε} {loc} {x} {xs})))

star-body-bad-measured : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → proj₁ (flat x) ≡ proj₁ (flat y) → ¬ StablePairAtWord m x y
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → MeasuredDescent (m * nε ` loc) (c ∷ ws)
star-body-bad-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  hword ¬stagree hfull-u hfull-v mm =
  residual (nonStableAt-of-¬StablePairAtWord {r = m} {u = x} {v = y}
    hword ¬stagree)
    (size< (subst (λ n → length (proj₁ (flat x)) ≤ n)
      (cong length hfull-u) (star-head-word-length≤ {m} {nε} {loc} {x} {xs}))
      NatProperties.≤-refl)
```

```agda
measured-descent-result-go : ∀ {r p q : RE} {u : U p} {v : U q}
  {wNode w : List Char} → NonStableAt r wNode →
  proj₁ (flat u) ≡ w → proj₁ (flat v) ≡ w → Measure< p r w wNode →
  MeasuredDescent r wNode
measured-descent-result-go {r} {p} {q} {u} {v} {wNode} {w}
  nodeWitness u≡w v≡w measure with re-≟ p q
... | no ¬pq = node nodeWitness
... | yes refl with orderMismatch? p u v
...   | yes mm = residual (u , v , u≡w , v≡w , mm) measure
...   | no ¬mm = node nodeWitness

star-different-head-measured : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → MeasuredDescent (m * nε ` loc) (c ∷ ws)
star-different-head-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  _ hfull-u hfull-v mm with lne-descent {r = m * nε ` loc} {c = c} {ws = ws}
    {u = ListU (x ∷ xs)} {v = ListU (y ∷ ys)} hfull-u hfull-v
... | (p , q , u' , v' , (u'≡ws , v'≡ws)) =
  measured-descent-result-go {r = m * nε ` loc} {p = p} {q = q}
    {u = u'} {v = v'} {wNode = c ∷ ws} {w = ws}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , hfull-u , hfull-v , mm)
    u'≡ws v'≡ws (word< (word-tail-length< c ws))

star-word-preserving-measured : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {c : Char} {ws : List Char}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ c ∷ ws
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ c ∷ ws
  → OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  → MeasuredDescent (m * nε ` loc) (c ∷ ws)
star-word-preserving-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
  hfull-u hfull-v mm with star-cons-nonStableAt-decompose hfull-u hfull-v mm
... | stable-head hword stagree _ =
  star-stable-head-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
    stagree hword hfull-u hfull-v mm
... | body-bad hword ¬stagree _ =
  star-body-bad-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
    hword ¬stagree hfull-u hfull-v mm
... | different-heads ¬hword =
  star-different-head-measured {m} {nε} {loc} {x} {y} {xs} {ys} {c} {ws}
    ¬hword hfull-u hfull-v mm
```

```agda
reSize-lt-+-l : ∀ {l s : RE} {loc : ℕ} → reSize l < reSize (l + s ` loc)
reSize-lt-+-l {l} {s} {loc} =
  s≤s (NatProperties.m≤m+n (reSize l) (reSize s))

reSize-lt-+-r : ∀ {l s : RE} {loc : ℕ} → reSize s < reSize (l + s ` loc)
reSize-lt-+-r {l} {s} {loc} =
  s≤s (NatProperties.m≤n+m (reSize s) (reSize l))

reSize-lt-●-l : ∀ {l s : RE} {loc : ℕ} → reSize l < reSize (l ● s ` loc)
reSize-lt-●-l {l} {s} {loc} =
  s≤s (NatProperties.m≤m+n (reSize l) (reSize s))

reSize-lt-●-r : ∀ {l s : RE} {loc : ℕ} → reSize s < reSize (l ● s ` loc)
reSize-lt-●-r {l} {s} {loc} =
  s≤s (NatProperties.m≤n+m (reSize s) (reSize l))

choice-word-preserving-measured : ∀ {l s : RE} {loc : ℕ}
  {c : Char} {ws : List Char} → NonStableAt (l + s ` loc) (c ∷ ws) →
  MeasuredDescent (l + s ` loc) (c ∷ ws)
choice-word-preserving-measured {l} {s} {loc} {c} {ws} ns
  with choice-nonStableAt-decompose ns
... | inj₁ child = residual child
    (size< NatProperties.≤-refl (reSize-lt-+-l {l} {s} {loc}))
... | inj₂ child = residual child
    (size< NatProperties.≤-refl (reSize-lt-+-r {l} {s} {loc}))

concat-left-word-length≤ : ∀ {l s : RE} {loc : ℕ}
  {x : U l} {z : U s} →
  length (proj₁ (flat x)) ≤ length (proj₁ (flat (PairU {l} {s} {loc} x z)))
concat-left-word-length≤ {l} {s} {loc} {x} {z} =
  subst (λ n → length (proj₁ (flat x)) ≤ n)
    (sym (StarBound.flat-PairU-len {l} {s} {loc} {x} {z}))
    (NatProperties.m≤m+n (length (proj₁ (flat x))) (length (proj₁ (flat z))))

concat-right-word-length≤ : ∀ {l s : RE} {loc : ℕ}
  {x : U l} {z : U s} →
  length (proj₁ (flat z)) ≤ length (proj₁ (flat (PairU {l} {s} {loc} x z)))
concat-right-word-length≤ {l} {s} {loc} {x} {z} =
  subst (λ n → length (proj₁ (flat z)) ≤ n)
    (sym (StarBound.flat-PairU-len {l} {s} {loc} {x} {z}))
    (NatProperties.m≤n+m (length (proj₁ (flat z))) (length (proj₁ (flat x))))

different-left-descent-measured : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {c : Char} {ws : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ c ∷ ws
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ c ∷ ws
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → MeasuredDescent (l ● s ` loc) (c ∷ ws)
different-left-descent-measured {l} {s} {loc} {x} {y} {z} {w} {c} {ws}
  _ hfull-u hfull-v mm with lne-descent {r = l ● s ` loc} {c = c} {ws = ws}
    {u = PairU x z} {v = PairU y w} hfull-u hfull-v
... | (p , q , u' , v' , (u'≡ws , v'≡ws)) =
  measured-descent-result-go {r = l ● s ` loc} {p = p} {q = q}
    {u = u'} {v = v'} {wNode = c ∷ ws} {w = ws}
    (PairU x z , PairU y w , hfull-u , hfull-v , mm)
    u'≡ws v'≡ws (word< (word-tail-length< c ws))

concat-word-preserving-measured : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {c : Char} {ws : List Char}
  → proj₁ (flat (PairU {l} {s} {loc} x z)) ≡ c ∷ ws
  → proj₁ (flat (PairU {l} {s} {loc} y w)) ≡ c ∷ ws
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → MeasuredDescent (l ● s ` loc) (c ∷ ws)
concat-word-preserving-measured {l} {s} {loc} {x} {y} {z} {w} {c} {ws}
  hfull-u hfull-v mm with concat-nonStableAt-decompose hfull-u hfull-v mm
... | stable-left _ _ ns = residual ns
    (size< (subst (λ n → length (proj₁ (flat z)) ≤ n)
      (cong length hfull-u) (concat-right-word-length≤ {l} {s} {loc} {x} {z}))
      (reSize-lt-●-r {l} {s} {loc}))
... | left-bad _ _ ns = residual ns
    (size< (subst (λ n → length (proj₁ (flat x)) ≤ n)
      (cong length hfull-u) (concat-left-word-length≤ {l} {s} {loc} {x} {z}))
      (reSize-lt-●-l {l} {s} {loc}))
... | different-left ¬hword =
  different-left-descent-measured {l} {s} {loc} {x} {y} {z} {w} {c} {ws}
    ¬hword hfull-u hfull-v mm
```

```agda
nonStableAt-descent-measured : ∀ {r : RE} {c : Char} {ws : List Char}
  → NonStableAt r (c ∷ ws) → MeasuredDescent r (c ∷ ws)
nonStableAt-descent-measured {r = ε} {c} {ws}
  (EmptyU , EmptyU , _ , _ , mm) = ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent-measured {r = $ c₀ ` loc} {c} {ws}
  (LetterU _ , LetterU _ , _ , _ , mm) = ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent-measured {r = l + s ` loc} {c} {ws} ns =
  choice-word-preserving-measured ns
nonStableAt-descent-measured {r = l ● s ` loc} {c} {ws}
  (PairU x z , PairU y w , hfull-u , hfull-v , mm) =
  concat-word-preserving-measured hfull-u hfull-v mm
nonStableAt-descent-measured {r = m * nε ` loc} {c} {ws}
  (ListU [] , ListU [] , _ , _ , mm) = ⊥-elim (orderMismatch-irrefl mm)
nonStableAt-descent-measured {r = m * nε ` loc} {c} {ws}
  (ListU [] , ListU (y ∷ ys) , hfull-u , hfull-v , mm) =
  ⊥-elim (star-nil-cons-⊥ hfull-u hfull-v mm)
nonStableAt-descent-measured {r = m * nε ` loc} {c} {ws}
  (ListU (x ∷ xs) , ListU [] , hfull-u , hfull-v , mm) =
  ⊥-elim (star-cons-nil-⊥ hfull-u hfull-v mm)
nonStableAt-descent-measured {r = m * nε ` loc} {c} {ws}
  (ListU (x ∷ xs) , ListU (y ∷ ys) , hfull-u , hfull-v , mm) =
  star-word-preserving-measured hfull-u hfull-v mm
```

```agda
starfree-node-bound : ∀ {r : RE} {w : List Char} {k : ℕ}
  → StarFree r → StarBound.MaxLen r k → NonStableAt r w →
  BoundedNonStable r k
starfree-node-bound {r} {w} {k} _ maxLen (u , v , flat-u≡w , flat-v≡w , mm) =
  w , (u , v , flat-u≡w , flat-v≡w , mm) ,
    subst (λ z → length z ≤ k) flat-u≡w (StarBound.len-MaxLen maxLen u)
```

```agda
starfree-not-unbounded : ∀ {r : RE} → StarFree r → StarBound.Unbounded r → ⊥
starfree-not-unbounded (Decide.sf-ε) ()
starfree-not-unbounded (Decide.sf-$) ()
starfree-not-unbounded (Decide.sf-+ sfl sfs) (StarBound.u-+l h) =
  starfree-not-unbounded sfl h
starfree-not-unbounded (Decide.sf-+ sfl sfs) (StarBound.u-+r h) =
  starfree-not-unbounded sfs h
starfree-not-unbounded (Decide.sf-● sfl sfs) (StarBound.u-●l h) =
  starfree-not-unbounded sfl h
starfree-not-unbounded (Decide.sf-● sfl sfs) (StarBound.u-●r h) =
  starfree-not-unbounded sfs h

boundStarFree : (r : RE) → (sf : StarFree r) →
  Σ ℕ λ n → NonStable r → BoundedNonStable r n
boundStarFree r sf with StarBound.bounds r
... | inj₁ u = ⊥-elim (starfree-not-unbounded sf u)
... | inj₂ (k , (v , (maxLen , _))) =
  k , λ ns → starfree-node-bound sf maxLen
    (proj₂ (NonStable→∃NonStableAt ns))
```

```agda
shortPair-bound : ∀ {r : RE} {k : ℕ} → StarFree r → StarBound.MaxLen r k →
  ShortPair r →
  Σ[ u ∈ U r ] Σ[ v ∈ U r ]
    (length (proj₁ (flat u)) ≤ k × length (proj₁ (flat v)) ≤ k)
shortPair-bound _ maxLen (u , v , _ , _) =
  u , v , StarBound.len-MaxLen maxLen u , StarBound.len-MaxLen maxLen v

longPair-bound : ∀ {r : RE} {k : ℕ} → StarFree r → StarBound.MaxLen r k →
  LongPair r →
  Σ[ u ∈ U r ] Σ[ v ∈ U r ]
    (length (proj₁ (flat u)) ≤ k × length (proj₁ (flat v)) ≤ k)
longPair-bound _ maxLen (u , v , _ , _) =
  u , v , StarBound.len-MaxLen maxLen u , StarBound.len-MaxLen maxLen v
```

```agda
open PDI using (PDInstance; PDInstance*; pdinstance; pdinstance*)
import Data.Nat.Induction as NatInd
import Induction.WellFounded as WF
{-# REWRITE ++-identityʳ #-}
import Data.Unit.Polymorphic.Base as Unit

map-Any : ∀ {A B : Set} {f : A → B} {x : A} {xs : List A}
  → Any (_≡_ x) xs → Any (_≡_ (f x)) (List.map f xs)
map-Any (here refl) = here refl
map-Any (there m) = there (map-Any m)

residual* = AmbigCheck.pd*-expr

residual₁ = AmbigCheck.pd-expr

precompose-pdi-with-aux : ∀ {r : RE} {c : Char} {pref : List Char}
  (z : PDInstance r c) (pdi : PDInstance* (residual₁ z) pref) →
  PDInstance* r (c ∷ pref)
precompose-pdi-with-aux {r} {c} {pref}
  (pdinstance {d} {r} {c} inj sound)
  (pdinstance* {p} {d} {pref} inj' sound') =
  pdinstance* {p} {r} {c ∷ pref} (λ u → inj (inj' u)) λ u →
    trans (sound (inj' u)) (cong (c ∷_) (sound' u))

precompose-pdi-with : ∀ {r d p : RE} {c : Char} {pref : List Char}
  (z : PDInstance r c) (pdi : PDInstance* d pref)
  → residual₁ z ≡ d → PDInstance* r (c ∷ pref)
precompose-pdi-with {pref = pref} z pdi eq =
  precompose-pdi-with-aux z (subst (λ r → PDInstance* r pref) (sym eq) pdi)

compose-pdi*-with-aux : ∀ {r : RE} {t w : List Char}
  (a : PDInstance* r t) (b : PDInstance* (residual* a) w) →
  PDInstance* r (t ++ w)
compose-pdi*-with-aux {r} {t} {w}
  (pdinstance* {q} {r} {t} inj sound)
  (pdinstance* {p} {q} {w} inj' sound') =
  pdinstance* {p} {r} {t ++ w} (λ u → inj (inj' u)) λ u →
    trans (sound (inj' u))
      (trans (cong (t ++_) (sound' u)) (sym (++-assoc t w (proj₁ (flat u)))))

compose-pdi*-with : ∀ {r q p : RE} {t w : List Char}
  (a : PDInstance* r t) (b : PDInstance* q w)
  → residual* a ≡ q → PDInstance* r (t ++ w)
compose-pdi*-with {t = t} {w = w} a b eq =
  compose-pdi*-with-aux a (subst (λ r → PDInstance* r w) (sym eq) b)

apply-pdi : ∀ {r : RE} {c : Char}
  (z : PDInstance r c) (u : U (residual₁ z)) → U r
apply-pdi (pdinstance {p} {r} {c} inj _) u = inj u

apply-pdi-sound : ∀ {r : RE} {c : Char}
  (z : PDInstance r c) (u : U (residual₁ z)) →
  proj₁ (flat (apply-pdi z u)) ≡ c ∷ proj₁ (flat u)
apply-pdi-sound (pdinstance {p} {r} {c} _ sound) u = sound u

anyRecons : ∀ {r : RE} {c : Char} {u : U r}
  (pdis : List (PDInstance r c)) → Any (Recons.Recons u) pdis →
  Σ[ z ∈ PDInstance r c ] (Any (_≡_ z) pdis × Recons.Recons u z)
anyRecons [] ()
anyRecons (pdi ∷ pdis) (here h) = pdi , here refl , h
anyRecons (pdi ∷ pdis) (there m) =
  let z , z∈ , h = anyRecons pdis m
  in z , there z∈ , h

pdU-step : ∀ {r : RE} {c : Char} {w : List Char}
  (u : U r) (hu : proj₁ (flat u) ≡ c ∷ w) →
  Σ[ z ∈ PDInstance r c ]
    (Any (_≡_ z) (LNEPD.pdU[ r , c ]) ×
     Σ[ u' ∈ U (residual₁ z) ]
       (proj₁ (flat u') ≡ w × apply-pdi z u' ≡ u))
pdU-step {r = r} {c = c} {w = w} u hu with anyRecons (LNEPD.pdU[ r , c ]) (LNEPD.pdU-complete u hu)
... | (z , z∈ , Recons.recons {p} {r} {c} {w'} {inj} {sound} _
      (w∈ , eq)) =
  let u' = ParseTree.unflat w∈
      hflat' = cong proj₁ (ParseTree.flat∘unflat w∈)
      hEq = trans (sym (apply-pdi-sound z u'))
        (trans (cong (λ t → proj₁ (flat t)) eq) hu)
      hEq' = trans (sym (cong (λ x → c ∷ x) hflat')) hEq
      hword = ListProperties.∷-injectiveʳ hEq'
  in z , z∈ , u' , (trans hflat' hword) , eq

apply-pdi* : ∀ {r : RE} {pref : List Char}
  (pdi : PDInstance* r pref) (u : U (residual* pdi)) → U r
apply-pdi* (pdinstance* {p} {r} {pref} inj _) u = inj u

apply-pdi*-sound : ∀ {r : RE} {pref : List Char}
  (pdi : PDInstance* r pref) (u : U (residual* pdi)) →
  proj₁ (flat (apply-pdi* pdi u)) ≡ pref ++ proj₁ (flat u)
apply-pdi*-sound (pdinstance* {p} {r} {pref} _ sound) u = sound u

flat-empty : ∀ {r : RE} {u : U r} → AllEmpty.Flat-[] r u →
  proj₁ (flat u) ≡ []
flat-empty (AllEmpty.flat-[] _ eq) = eq

apply-pdi*-flat-[] : ∀ {r : RE} {pref : List Char}
  (pdi : PDInstance* r pref) (u : U (residual* pdi))
  (hu : AllEmpty.Flat-[] (residual* pdi) u) →
  proj₁ (flat (apply-pdi* pdi u)) ≡ pref
apply-pdi*-flat-[] {pref = pref} pdi u hu =
  trans (apply-pdi*-sound pdi u)
    (trans (cong (λ z → pref ++ z) (flat-empty hu)) (++-identityʳ pref))

emptyTree : (r : RE) → RE.ε∈ r → U r
emptyTree r εr = proj₁ (AllEmpty.ε∈r→∃u r εr)

emptyTree-sound : ∀ (r : RE) (εr : RE.ε∈ r) →
  AllEmpty.Flat-[] r (emptyTree r εr)
emptyTree-sound r εr = proj₂ (AllEmpty.ε∈r→∃u r εr)

record ResidualPDI (r p : RE) (pref : List Char) : Set where
  constructor residual-pdi
  field
    pdi : PDInstance* r pref
    residual-eq : residual* pdi ≡ p

residual*-precompose : ∀ {r : RE} {c : Char} {pref : List Char}
  (z : PDInstance r c) (pdi : PDInstance* (residual₁ z) pref) →
  residual* (precompose-pdi-with-aux z pdi) ≡ residual* pdi
residual*-precompose (pdinstance {d} {r} {c} _ _)
  (pdinstance* {p} {d} {pref} _ _) = refl

precompose-residual-aux : ∀ {r final : RE} {c : Char} {pref : List Char}
  (z : PDInstance r c) (pdi : ResidualPDI (residual₁ z) final pref) →
  ResidualPDI r final (c ∷ pref)
precompose-residual-aux {r} {final} {c} {pref}
  (pdinstance {d} {r} {c} inj sound)
  (residual-pdi (pdinstance* {p} {d} {pref} inj' sound') eq) =
  residual-pdi (precompose-pdi-with-aux
    (pdinstance {d} {r} {c} inj sound)
    (pdinstance* {p} {d} {pref} inj' sound'))
    (trans (residual*-precompose
      (pdinstance {d} {r} {c} inj sound)
      (pdinstance* {p} {d} {pref} inj' sound')) eq)

precompose-residual : ∀ {r d final : RE} {c : Char} {pref : List Char}
  (z : PDInstance r c) (pdi : ResidualPDI d final pref)
  → residual₁ z ≡ d → ResidualPDI r final (c ∷ pref)
precompose-residual {final = final} {pref = pref} z pdi eq =
  precompose-residual-aux z
    (subst (λ r → ResidualPDI r final pref) (sym eq) pdi)

compose-residual-aux : ∀ {r final : RE} {t w : List Char}
  (a : PDInstance* r t) (b : ResidualPDI (residual* a) final w) →
  ResidualPDI r final (t ++ w)
compose-residual-aux {r} {final} {t} {w}
  (pdinstance* {q} {r} {t} inj sound)
  (residual-pdi (pdinstance* {p} {q} {w} inj' sound') eq) =
  residual-pdi (compose-pdi*-with-aux
    (pdinstance* {q} {r} {t} inj sound)
    (pdinstance* {p} {q} {w} inj' sound')) eq

compose-residual : ∀ {r q final : RE} {t w : List Char}
  (a : PDInstance* r t) (b : ResidualPDI q final w)
  → residual* a ≡ q → ResidualPDI r final (t ++ w)
compose-residual {final = final} {w = w} a b eq =
  compose-residual-aux a
    (subst (λ r → ResidualPDI r final w) (sym eq) b)

apply-residual-empty : ∀ {r final : RE} {pref : List Char}
  (pdi : ResidualPDI r final pref) (u : U final) (hu : AllEmpty.Flat-[] final u) →
  Σ (U r) λ u' → (proj₁ (flat u') ≡ pref)
apply-residual-empty {pref = pref} pdi u hu =
  let transported = subst (λ r → Σ (U r) λ x → AllEmpty.Flat-[] r x)
        (sym (ResidualPDI.residual-eq pdi)) (u , hu)
      u' = proj₁ transported
      hu' = proj₂ transported
  in apply-pdi* (ResidualPDI.pdi pdi) u' ,
     apply-pdi*-flat-[] (ResidualPDI.pdi pdi) u' hu'

lconcatMap-++ : ∀ {A B : Set} (f : A → List B) (xs ys : List A)
  → concatMap f (xs ++ ys) ≡ concatMap f xs ++ concatMap f ys
lconcatMap-++ f [] ys = refl
lconcatMap-++ f (x ∷ xs) ys = trans
  (cong (f x ++_) (lconcatMap-++ f xs ys))
  (sym (++-assoc (f x) (concatMap f xs) (concatMap f ys)))

lconcatMap-cong : ∀ {A B : Set} (zs : List A) (f g : A → List B)
  → (∀ x → f x ≡ g x) → concatMap f zs ≡ concatMap g zs
lconcatMap-cong [] f g f≡g = refl
lconcatMap-cong (z ∷ zs) f g f≡g =
  cong₂ _++_ (f≡g z) (lconcatMap-cong zs f g f≡g)

lconcatMap-compose : ∀ {A B C : Set} (f : B → List C) (g : A → List B)
  (zs : List A) → concatMap f (concatMap g zs) ≡
    concatMap (λ z → concatMap f (g z)) zs
lconcatMap-compose f g [] = refl
lconcatMap-compose f g (z ∷ zs) = trans
  (lconcatMap-++ f (g z) (concatMap g zs))
  (cong (concatMap f (g z) ++_) (lconcatMap-compose f g zs))

lconcatMap-single : ∀ {A : Set} (ys : List A)
  → concatMap (λ x → x ∷ []) ys ≡ ys
lconcatMap-single [] = refl
lconcatMap-single (y ∷ ys) = cong (y ∷_) (lconcatMap-single ys)

lmap-Any : ∀ {A B : Set} (f : A → B) {P : A → Set} {Q : B → Set}
  → (∀ x → P x → Q (f x)) → {xs : List A} → Any P xs → Any Q (List.map f xs)
lmap-Any f P→Q (here p) = here (P→Q _ p)
lmap-Any f P→Q (there p) = there (lmap-Any f P→Q p)

laux-concatMap : ∀ {r : RE} {pref : List Char} (suff : List Char)
  → {A : Set} (g : A → List (PDInstance* r pref)) (zs : List A)
  → LNEPD.pdUMany-aux {r} {pref} suff (concatMap g zs) ≡
    concatMap (λ z → LNEPD.pdUMany-aux {r} {pref} suff (g z)) zs
laux-concatMap {r} {pref} [] g zs rewrite ++-identityʳ pref = refl
laux-concatMap {r} {pref} (c ∷ cs) g zs = trans
  (cong (λ l → LNEPD.pdUMany-aux {r} {pref ∷ʳ c} cs l)
    (lconcatMap-compose (LNEPD.advance-pdi*-with-c {r} {pref} {c}) g zs))
  (trans (laux-concatMap {r} {pref ∷ʳ c} cs
      (λ z → concatMap (LNEPD.advance-pdi*-with-c {r} {pref} {c}) (g z)) zs)
    (lconcatMap-cong zs
      (λ z → LNEPD.pdUMany-aux {r} {pref ∷ʳ c} cs
        (concatMap (LNEPD.advance-pdi*-with-c {r} {pref} {c}) (g z)))
      (λ z → LNEPD.pdUMany-aux {r} {pref} (c ∷ cs) (g z))
      (λ z → refl)))

lchain* : ∀ {r : RE} {pref : List Char}
  → (pdi : PDInstance* r pref) → (suff : List Char)
  → List (PDInstance* r (pref ++ suff))
lchain* {r} {pref} pdi [] = pdi ∷ []
lchain* {r} {pref} pdi (c ∷ cs) =
  concatMap (λ x → lchain* {r} {pref ∷ʳ c} x cs)
    (LNEPD.advance-pdi*-with-c {r} {pref} {c} pdi)

lchain-aux : ∀ {r : RE} {pref : List Char} (pdi : PDInstance* r pref)
  (suff : List Char) → lchain* {r} {pref} pdi suff ≡
    LNEPD.pdUMany-aux {r} {pref} suff (pdi ∷ [])
lchain-aux {r} {pref} pdi [] rewrite ++-identityʳ pref = refl
lchain-aux {r} {pref} pdi (c ∷ cs) = trans
  (lconcatMap-cong (LNEPD.advance-pdi*-with-c {r} {pref} {c} pdi)
    (λ x → lchain* {r} {pref ∷ʳ c} x cs)
    (λ x → LNEPD.pdUMany-aux {r} {pref ∷ʳ c} cs (x ∷ []))
    (λ x → lchain-aux {r} {pref ∷ʳ c} x cs))
  (trans
    (sym (laux-concatMap {r} {pref ∷ʳ c} cs (λ x → x ∷ [])
      (LNEPD.advance-pdi*-with-c {r} {pref} {c} pdi)))
    (cong (λ l → LNEPD.pdUMany-aux {r} {pref ∷ʳ c} cs l)
      (lconcatMap-single (LNEPD.advance-pdi*-with-c {r} {pref} {c} pdi))))

data LPath (r : RE) : List Char → Set where
  lnil : LPath r []
  lcons : ∀ {c : Char} {ws : List Char}
    (z : PDInstance r c) → Any (_≡_ z) (LNEPD.pdU[ r , c ]) →
    LPath (AmbigCheck.pd-expr z) ws → LPath r (c ∷ ws)

lend : ∀ {r : RE} {w : List Char} → LPath r w → RE
lend {r} LPath.lnil = r
lend (LPath.lcons _ _ q) = lend q

lend-subst : ∀ {p q : RE} {y : List Char} (eq : p ≡ q)
  (hy : LPath p y) → lend (subst (λ r → LPath r y) eq hy) ≡ lend hy
lend-subst {y = y} refl hy = refl

lend-word-subst : ∀ {r : RE} {x y : List Char} (eq : x ≡ y)
  (p : LPath r x) → lend (subst (λ z → LPath r z) eq p) ≡ lend p
lend-word-subst refl p = refl

lcons-residual : ∀ {p q : RE} {c : Char} {y : List Char}
  (z : PDInstance p c) → Any (_≡_ z) (LNEPD.pdU[ p , c ]) →
  residual₁ z ≡ q → LPath q y → LPath p (c ∷ y)
lcons-residual {y = y} z z∈ eq hy =
  LPath.lcons z z∈ (subst (λ r → LPath r y) (sym eq) hy)

lcons-residual-null : ∀ {p q : RE} {c : Char} {y : List Char}
  (z : PDInstance p c) → (z∈ : Any (_≡_ z) (LNEPD.pdU[ p , c ])) →
  (eq : residual₁ z ≡ q) → (hy : LPath q y) → RE.ε∈ (lend hy) →
  RE.ε∈ (lend (lcons-residual z z∈ eq hy))
lcons-residual-null {y = y} z z∈ eq hy hnull =
  subst (λ r → RE.ε∈ r) (sym (lend-subst (sym eq) hy)) hnull

lpath-chain : ∀ {r : RE} {pref ws : List Char} (hd : PDInstance* r pref)
  → LPath (residual* hd) ws → PDInstance* r (pref ++ ws)
lpath-chain {r} {pref} hd LPath.lnil = hd
lpath-chain {r} {pref} (pdinstance* {d} {_} {_} d→r ev)
  (LPath.lcons {c = c} {ws = ws} z@(pdinstance {p} {_} {_} p→d evz) m q) =
  lpath-chain {r} {pref = pref ∷ʳ c}
    (PDI.compose-pdi-with {r} {d} {pref} {c} d→r ev z) q

lany-++₁ : ∀ {A : Set} {P : A → Set} (xs ys : List A)
  → Any P xs → Any P (xs ++ ys)
lany-++₁ [] ys ()
lany-++₁ (x ∷ xs) ys (here p) = here p
lany-++₁ (x ∷ xs) ys (there p) = there (lany-++₁ xs ys p)

lany-++₂ : ∀ {A : Set} (xs : List A) {ys : List A} {P : A → Set}
  → Any P ys → Any P (xs ++ ys)
lany-++₂ [] p = p
lany-++₂ (x ∷ xs) p = there (lany-++₂ xs p)

lany-concatMap : ∀ {A B : Set} (g : A → List B) {xs : List A}
  {P : B → Set} → Any (λ x → Any P (g x)) xs → Any P (concatMap g xs)
lany-concatMap g {xs = x ∷ xs} (here p) = lany-++₁ (g x) (concatMap g xs) p
lany-concatMap g {xs = x ∷ xs} (there m) =
  lany-++₂ (g x) (lany-concatMap g m)

lpath-chain∈ : ∀ {r : RE} {pref ws : List Char} (hd : PDInstance* r pref)
  (π : LPath (residual* hd) ws) →
  Any (_≡_ (lpath-chain hd π)) (lchain* {r} {pref} hd ws)
lpath-chain∈ hd LPath.lnil = here refl
lpath-chain∈ {r} {pref} (pdinstance* {d} {_} {_} d→r ev)
  (LPath.lcons {c = c} {ws = ws} z@(pdinstance {p} {_} {_} p→d evz) m q) =
  lany-concatMap
    (λ x → lchain* {r} {pref ∷ʳ c} x ws)
    (lmap-Any (PDI.compose-pdi-with {r} {d} {pref} {c} d→r ev)
      (λ a eq → subst (λ h →
        Any (_≡_ (lpath-chain (PDI.compose-pdi-with {r} {d} {pref} {c}
          d→r ev z) q)) (lchain* {r} {pref ∷ʳ c} h ws))
        (cong (PDI.compose-pdi-with {r} {d} {pref} {c} d→r ev) eq)
        (lpath-chain∈ (PDI.compose-pdi-with {r} {d} {pref} {c} d→r ev z) q))
      m)
lpath-chain-pd : ∀ {r : RE} {pref ws : List Char} (hd : PDInstance* r pref)
  (π : LPath (residual* hd) ws) → residual* (lpath-chain hd π) ≡ lend π
lpath-chain-pd hd LPath.lnil = refl
lpath-chain-pd {r} {pref} (pdinstance* {d} {_} {_} d→r ev)
  (LPath.lcons {c = c} {ws = ws} z@(pdinstance {p} {_} {_} p→d evz) m q) =
  lpath-chain-pd (PDI.compose-pdi-with {r} {d} {pref} {c} d→r ev z) q

all-tail : ∀ {A : Set} {P : A → Set} {c : A} {ws : List A}
  → All P (c ∷ ws) → All P ws
all-tail (_ All.∷ hall) = hall

treePath : ∀ {r : RE} {al w : List Char} (u : U r)
  → proj₁ (flat u) ≡ w → All (λ c → Any (_≡_ c) al) w → LPath r w
treePath {r = r} {al = al} {w = w} u hu hall with w
... | [] = LPath.lnil
... | c ∷ ws with pdU-step u hu
...   | (z , z∈ , u' , hflat , _) =
  LPath.lcons z z∈ (treePath u' hflat (all-tail hall))

treePathEnd : ∀ {r : RE} {al w : List Char} (u : U r)
  → proj₁ (flat u) ≡ w → All (λ c → Any (_≡_ c) al) w →
  Σ[ p ∈ LPath r w ] Σ[ u' ∈ U (lend p) ] AllEmpty.Flat-[] (lend p) u'
treePathEnd {r = r} {al = al} {w = w} u hu hall with w
... | [] = LPath.lnil , u , AllEmpty.flat-[] u hu
... | c ∷ ws with pdU-step u hu
...   | (z , z∈ , u' , hflat , _) =
  let p , u'' , hu'' = treePathEnd u' hflat (all-tail hall)
  in LPath.lcons z z∈ p , u'' , hu''

treePathNull : ∀ {r : RE} {al w : List Char} (u : U r)
  → proj₁ (flat u) ≡ w → All (λ c → Any (_≡_ c) al) w →
  Σ[ p ∈ LPath r w ] RE.ε∈ (lend p)
treePathNull {r = r} {al = al} {w = w} u hu hall with w
... | [] = LPath.lnil , AllEmpty.proj₁flat-v≡[]→ε∈r hu
... | c ∷ ws with pdU-step u hu
...   | (z , z∈ , u' , hflat , _) =
  let p , null = treePathNull u' hflat (all-tail hall)
  in LPath.lcons z z∈ p , null

splitPath : ∀ {r : RE} {t w : List Char} → LPath r (t ++ w) →
  Σ[ p ∈ LPath r t ] LPath (lend p) w
splitPath {t = []} p = LPath.lnil , p
splitPath {t = c ∷ ts} (LPath.lcons z z∈ rest) =
  let p , q = splitPath rest
  in LPath.lcons z z∈ p , q

splitPathEnd : ∀ {r : RE} {t w : List Char} (p : LPath r (t ++ w)) →
  Σ[ pref ∈ LPath r t ] Σ[ psuff ∈ LPath (lend pref) w ]
    (lend p ≡ lend psuff)
splitPathEnd {t = []} p = LPath.lnil , p , refl
splitPathEnd {t = c ∷ ts} (LPath.lcons z z∈ rest) =
  let pref , psuff , h = splitPathEnd rest
  in LPath.lcons z z∈ pref , psuff , h

all-map-mem : ∀ {A B : Set} {P : B → Set} {f : A → B} {xs : List A}
  → (∀ x → Any (_≡_ x) xs → P (f x)) → All P (List.map f xs)
all-map-mem {xs = []} h = All.[]
all-map-mem {xs = x ∷ xs} h =
  h x (here refl) All.∷ all-map-mem (λ y y∈ → h y (there y∈))

advance-supply : ∀ {r q : RE} {pref : List Char}
  (pdi : PDInstance* q pref)
  (pdi∈ : Any (_≡_ (residual* pdi)) (Supply r)) (c : Char) →
  All (λ z → Any (_≡_ (residual* z)) (Supply r))
    (LNEPD.advance-pdi*-with-c {c = c} pdi)
advance-supply {r = r} {q = q} {pref = pref} pdi pdi∈ c with pdi | pdi∈
... | pdinstance* {d} {q} {pref} d→r ev | pdi∈' =
  all-map-mem (λ z z∈ → advance-one z z∈)
  where
    advance-one : (z : PDInstance d c)
      → Any (_≡_ z) (LNEPD.pdU[ d , c ]) →
      Any (_≡_ (residual* (PDI.compose-pdi-with {r = q} {d = d}
        {pref = pref} {c = c} d→r ev z))) (Supply r)
    advance-one (pdinstance {p} {d} {c} inj sound) z∈ =
      Residual→Any
        (Residual-pdU (Any→Residual pdi∈')
          (pdinstance {p} {d} {c} inj sound) z∈)

pdUMany-aux-supply : ∀ {r q : RE} {pref t : List Char}
  {pdis : List (PDInstance* q pref)}
  (all : All (λ pdi → Any (_≡_ (residual* pdi)) (Supply r)) pdis)
  (pdi : PDInstance* q (pref ++ t))
  (pdi∈ : Any (_≡_ pdi) (LNEPD.pdUMany-aux {q} {pref} t pdis)) →
  Any (_≡_ (residual* pdi)) (Supply r)
pdUMany-aux-supply {pref = pref} {t = []} all pdi pdi∈ rewrite ++-identityʳ pref =
  Utils.lookup-All all pdi∈
pdUMany-aux-supply {r = r} {q = q} {t = c ∷ cs} all pdi pdi∈ =
  pdUMany-aux-supply {r = r} {q = q} {t = cs}
    (All-concatMap (λ pdi₀ pdi₀∈ →
      advance-supply pdi₀ (Utils.lookup-All all pdi₀∈) c)) pdi pdi∈

pdUMany-supply : ∀ {r q : RE} {t : List Char}
  (q∈ : Any (_≡_ q) (Supply r)) (pdi : PDInstance* q t)
  (pdi∈ : Any (_≡_ pdi) (LNEPD.pdUMany[ q , t ])) →
  Any (_≡_ (residual* pdi)) (Supply r)
pdUMany-supply {r} {q} {t} q∈ pdi pdi∈ =
  pdUMany-aux-supply {r = r} {q = q} {pref = []} {t = t}
    (q∈ All.∷ All.[]) pdi pdi∈

pair-≟ : (p q : RE × RE) → Dec (p ≡ q)
pair-≟ (p₁ , p₂) (q₁ , q₂) with re-≟ p₁ q₁ | re-≟ p₂ q₂
... | no ¬p | _ = no (λ { refl → ¬p refl })
... | _ | no ¬q = no (λ { refl → ¬q refl })
... | yes refl | yes refl = yes refl

module ConsCompletion (s : RE) (t : List Char) where

  State : Set
  State = RE × RE

  data Step : State → State → Set where
    cons : ∀ {p q p' q' : RE} {c : Char}
      → Any (_≡_ c) (Finite.charsOf s) → LStep p q p' q' c
      → Step (p , q) (p' , q')

  step-from? : (p q p' q' : RE) (cs : List Char) →
    Dec (Σ Char (λ c → Any (_≡_ c) cs × LStep p q p' q' c))
  step-from? p q p' q' [] = no (λ { (c , () , _) })
  step-from? p q p' q' (c ∷ cs) with LStep? p q p' q' c
  ... | yes lstepW = yes (c , here refl , lstepW)
  ... | no ¬lstepW with step-from? p q p' q' cs
  ...   | yes (c' , c'∈ , lstepW) = yes (c' , there c'∈ , lstepW)
  ...   | no ¬found = no λ
    { (c₁ , here eq , lstepW) → ¬lstepW (subst (λ d → LStep p q p' q' d) eq lstepW)
    ; (c₁ , there m , lstepW) → ¬found (c₁ , m , lstepW) }

  step? : (x y : State) → Dec (Step x y)
  step? (p , q) (p' , q') with step-from? p q p' q' (Finite.charsOf s)
  ... | no ¬step = no λ { (cons {c = c} c∈ lstepW) → ¬step (c , c∈ , lstepW) }
  ... | yes (c , c∈ , lstepW) = yes (cons c∈ lstepW)

  pairVertices : List State
  pairVertices = MinGap.allPairs (Supply s)

  ∈l→Any : ∀ {A : Set} {x : A} {xs : List A}
    → MinGap._∈l_ x xs → Any (_≡_ x) xs
  ∈l→Any MinGap.∈l-ˡ = here refl
  ∈l→Any (MinGap.∈l-ʳ m) = there (∈l→Any m)

  any→∈l : ∀ {A : Set} {x : A} {xs : List A}
    → Any (_≡_ x) xs → MinGap._∈l_ x xs
  any→∈l (here refl) = MinGap.∈l-ˡ
  any→∈l (there m) = MinGap.∈l-ʳ (any→∈l m)

  pair-membership : (p q : RE)
    → Any (_≡_ p) (Supply s) → Any (_≡_ q) (Supply s)
    → Any (_≡_ (p , q)) pairVertices
  pair-membership p q p∈ q∈ = ∈l→Any
    (MinGap.allPairs∈ (Supply s) (any→∈l p∈) (any→∈l q∈))

  vertices : List State
  vertices = pairVertices

  label : ∀ {x y} → Step x y → List Char
  label (cons {c = c} _ _) = c ∷ []

  label≤1 : ∀ {x y} (e : Step x y) → length (label e) ≤ 1
  label≤1 (cons _ _) = ≤-refl

  Accept : State → Set
  Accept (p , q) = RE.ε∈ p × RE.ε∈ q

  accept? : (y : State) → Dec (Accept y)
  accept? (p , q) with RE.ε∈? p | RE.ε∈? q
  ... | yes ep | yes eq = yes (ep , eq)
  ... | yes _ | no ¬eq = no (λ { (_ , eq) → ¬eq eq })
  ... | no ¬ep | _ = no (λ { (ep , _) → ¬ep ep })

  module PS = PathSearch pair-≟ Step step? vertices

  data CStep : RE → RE → RE → RE → Char → Set where
    cstep : ∀ {p q p' q' : RE} {c : Char}
      (z₁ : PDInstance p c) (z₂ : PDInstance q c)
      → AmbigCheck.pd-expr z₁ ≡ p' → AmbigCheck.pd-expr z₂ ≡ q'
      → CStep p q p' q' c

  cstep-of : ∀ {p q p' q' : RE} {c : Char}
    → LStep p q p' q' c → CStep p q p' q' c
  cstep-of {p} {q} {p'} {q'} {c} (lstep p∈ q∈) =
    let w₁ = nextL-complete p∈
        w₂ = nextL-complete q∈
    in cstep (MapWitness.value w₁) (MapWitness.value w₂)
         (MapWitness.equation w₁) (MapWitness.equation w₂)

  precompose-cstep : ∀ {p q p' q' final₁ final₂ : RE} {c : Char} {pref : List Char}
    → CStep p q p' q' c
    → ResidualPDI p' final₁ pref × ResidualPDI q' final₂ pref
    → ResidualPDI p final₁ (c ∷ pref) × ResidualPDI q final₂ (c ∷ pref)
  precompose-cstep {p = p} {q = q} {p' = p'} {q' = q'} {c = c} {pref = pref}
    (cstep (pdinstance {p₁} {p} {c} f₁ sound₁)
      (pdinstance {q₁} {q} {c} f₂ sound₂) eq₁ eq₂)
    (ih₁ , ih₂) =
    precompose-residual (pdinstance {p₁} {p} {c} f₁ sound₁) ih₁ eq₁ ,
    precompose-residual (pdinstance {q₁} {q} {c} f₂ sound₂) ih₂ eq₂

  pairPathPDI : ∀ {pair final : State}
    (p : PS.Path pair final) →
      ResidualPDI (proj₁ pair) (proj₁ final) (PS.pathWord label p) ×
      ResidualPDI (proj₂ pair) (proj₂ final) (PS.pathWord label p)
  pairPathPDI {pair} PS.p-nil =
    residual-pdi
      (PDI.pdinstance* {p = proj₁ pair} {r = proj₁ pair} {pref = []}
        (λ u → u) (λ _ → refl)) refl ,
    residual-pdi
      (PDI.pdinstance* {p = proj₂ pair} {r = proj₂ pair} {pref = []}
        (λ u → u) (λ _ → refl)) refl
  pairPathPDI {pair} (PS.p-cons (cons _ lstepW) rest) =
    precompose-cstep (cstep-of lstepW) (pairPathPDI rest)

  pairLPath : ∀ {p q : RE} {w : List Char}
    (h₁ : LPath p w) (h₂ : LPath q w)
    (hall : All (λ c → Any (_≡_ c) (Finite.charsOf s)) w) →
    PS.Path (p , q) (lend h₁ , lend h₂)
  pairLPath LPath.lnil LPath.lnil _ = PS.p-nil
  pairLPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (c∈ All.∷ hall) =
    PS.p-cons (cons c∈ (LStep-complete z₁ z₂ z₁∈ z₂∈))
      (pairLPath rest₁ rest₂ hall)

  StateSupply : State → Set
  StateSupply (p , q) = Any (_≡_ p) (Supply s) × Any (_≡_ q) (Supply s)

  step-supply : ∀ {x y : State} (sx : StateSupply x) (e : Step x y) →
    StateSupply y × Any (_≡_ y) vertices
  step-supply {p , q} {p' , q'} (p∈ , q∈) (cons c∈ (lstep pnext qnext)) =
    let p'∈ = Utils.lookup-All (nextL-closed p∈) pnext
        q'∈ = Utils.lookup-All (nextL-closed q∈) qnext
    in (p'∈ , q'∈) , pair-membership p' q' p'∈ q'∈

  path-nodes-vertices : ∀ {x y : State} (p : PS.Path x y) (sx : StateSupply x) →
    All (λ z → Any (_≡_ z) vertices) (PS.pathNodes p)
  path-nodes-vertices PS.p-nil _ = All.[]
  path-nodes-vertices (PS.p-cons e rest) sx =
    let sy , y∈ = step-supply sx e
    in y∈ All.∷ path-nodes-vertices rest sy

  CompletionWitness : Set
  CompletionWitness = Σ (List Char) λ w → Σ (U s) λ u → Σ (U s) λ v →
    (proj₁ (flat u) ≡ t ++ w × proj₁ (flat v) ≡ w)

  accept-sound : ∀ {q : RE} {final : State} (pdi₀ : ResidualPDI s q t)
    (p : PS.Path (q , s) final) (acc : Accept final) → CompletionWitness
  accept-sound {q} {final} pdi₀ p acc =
    let ih = pairPathPDI p
        w = PS.pathWord label p
        first = compose-residual (ResidualPDI.pdi pdi₀) (proj₁ ih)
          (ResidualPDI.residual-eq pdi₀)
        second = proj₂ ih
        left = apply-residual-empty first
          (emptyTree _ (proj₁ acc)) (emptyTree-sound _ _)
        right = apply-residual-empty second
          (emptyTree _ (proj₂ acc)) (emptyTree-sound _ _)
    in w , proj₁ left , proj₁ right , proj₂ left , proj₂ right

  accept-complete : CompletionWitness →
    Σ (RE) λ q → Σ (ResidualPDI s q t) λ pdi₀ →
    Any (_≡_ (ResidualPDI.pdi pdi₀)) (LNEPD.pdUMany[ s , t ]) ×
    Σ (State) λ y → (PS.Reachable (q , s) y × Accept y)
  accept-complete (w , u , v , hu , hv) =
    let huChars = subst (λ z → All (λ c → Any (_≡_ c) (Finite.charsOf s)) z)
          hu (flat-chars u)
        hvChars = subst (λ z → All (λ c → Any (_≡_ c) (Finite.charsOf s)) z)
          hv (flat-chars v)
        ue = treePathNull u hu huChars
        ve = treePathNull v hv hvChars
        upath = proj₁ ue
        vpath = proj₁ ve
        uacc = proj₂ ue
        vacc = proj₂ ve
        pref , psuff , hend = splitPathEnd upath
        hd₀ = PDI.pdinstance* {p = s} {r = s} {pref = []} (λ x → x) (λ _ → refl)
        pdi = lpath-chain hd₀ pref
        pdi∈ = subst (λ L → Any (_≡_ pdi) L) (lchain-aux hd₀ t)
          (lpath-chain∈ hd₀ pref)
        pdi₀ = residual-pdi pdi (lpath-chain-pd hd₀ pref)
        s∈ = Residual→Any root
        q∈ = subst (λ z → Any (_≡_ z) (Supply s))
          (ResidualPDI.residual-eq pdi₀) (pdUMany-supply s∈ pdi pdi∈)
        pairPath = pairLPath psuff vpath hvChars
        reach = pairPath , path-nodes-vertices pairPath (q∈ , s∈)
        acc = subst (λ r → RE.ε∈ r) hend uacc , vacc
    in lend pref , pdi₀ , pdi∈ , (lend psuff , lend vpath) , reach , acc

  counterexampleBound : Σ ℕ λ n → CompletionWitness →
    Σ (List Char) λ w → CompletionWitness × length w ≤ n
  counterexampleBound = length vertices , λ ns →
    let q , pdi₀ , pdi∈ , y , (p , nodes) , acc = accept-complete ns
        s∈ = Residual→Any root
        q∈ = subst (λ z → Any (_≡_ z) (Supply s))
          (ResidualPDI.residual-eq pdi₀)
          (pdUMany-supply s∈ (ResidualPDI.pdi pdi₀) pdi∈)
        start∈ = pair-membership q s q∈ s∈
        qPath , edgeBound , qNodes = PS.simpleBoundedPath p nodes start∈
        at = accept-sound pdi₀ qPath acc
        w = proj₁ at
        le = ≤-trans (PS.pathWord-length≤ label label≤1 qPath) edgeBound
    in w , at , le
Prefix : List Char → List Char → Set
Prefix x y = Σ (List Char) λ t → (y ≡ x ++ t)

prefix-refl : ∀ {x} → Prefix x x
prefix-refl = [] , refl

prefix-nil : ∀ {y} → Prefix [] y
prefix-nil = _ , refl

prefix-cons : ∀ {c x y} → Prefix x y → Prefix (c ∷ x) (c ∷ y)
prefix-cons {c = c} {x = x} {y = y} (t , eq) = t , cong (c ∷_) eq

prefix-transport : ∀ {x y u v : List Char}
  → Prefix x y → u ≡ x → v ≡ y → Prefix u v
prefix-transport (t , eq) hu hv =
  t , trans (trans hv eq) (cong (λ z → z ++ t) (sym hu))

prefix-length≤ : ∀ {x y : List Char} → Prefix x y → length x ≤ length y
prefix-length≤ {x = x} {y = y} (t , eq) =
  subst (λ w → length x ≤ length w) (sym eq)
    (subst (λ n → length x ≤ n) (sym (length-++ x {ys = t}))
      (NatProperties.m≤m+n (length x) (length t)))

module PrefixCompletion (l s : RE) where

  data PState : Set where
    both : RE → RE → PState
    leftDone : RE → PState
    done : PState

  pstate-≟ : (x y : PState) → Dec (x ≡ y)
  pstate-≟ (both p q) (both p' q') with re-≟ p p' | re-≟ q q'
  ... | no ¬p | _ = no (λ { refl → ¬p refl })
  ... | _ | no ¬q = no (λ { refl → ¬q refl })
  ... | yes refl | yes refl = yes refl
  pstate-≟ (both _ _) (leftDone _) = no (λ ())
  pstate-≟ (both _ _) done = no (λ ())
  pstate-≟ (leftDone _) (both _ _) = no (λ ())
  pstate-≟ (leftDone q) (leftDone q') with re-≟ q q'
  ... | no ¬q = no (λ { refl → ¬q refl })
  ... | yes refl = yes refl
  pstate-≟ (leftDone _) done = no (λ ())
  pstate-≟ done (both _ _) = no (λ ())
  pstate-≟ done (leftDone _) = no (λ ())
  pstate-≟ done done = yes refl

  data Step : PState → PState → Set where
    both-step : ∀ {p q p' q' : RE} {c : Char}
      → Any (_≡_ c) (Finite.charsOf l ++ Finite.charsOf s)
      → LStep p q p' q' c → Step (both p q) (both p' q')
    left-end : ∀ {p q : RE} → RE.ε∈ p → Step (both p q) (leftDone q)
    both-end : ∀ {p q : RE} → RE.ε∈ p × RE.ε∈ q → Step (both p q) done
    right-step : ∀ {q q' : RE} {c : Char}
      → Any (_≡_ c) (Finite.charsOf s) → LStep q q q' q' c
      → Step (leftDone q) (leftDone q')
    right-end : ∀ {q : RE} → RE.ε∈ q → Step (leftDone q) done

  step-from? : (p q p' q' : RE) (cs : List Char) →
    Dec (Σ Char (λ c → Any (_≡_ c) cs × LStep p q p' q' c))
  step-from? p q p' q' [] = no (λ { (c , () , _) })
  step-from? p q p' q' (c ∷ cs) with LStep? p q p' q' c
  ... | yes lstepW = yes (c , here refl , lstepW)
  ... | no ¬lstepW with step-from? p q p' q' cs
  ...   | yes (c' , c'∈ , lstepW) = yes (c' , there c'∈ , lstepW)
  ...   | no ¬found = no λ
    { (c₁ , here eq , lstepW) → ¬lstepW (subst (λ d → LStep p q p' q' d) eq lstepW)
    ; (c₁ , there m , lstepW) → ¬found (c₁ , m , lstepW) }

  step? : (x y : PState) → Dec (Step x y)
  step? (both p q) (both p' q') with step-from? p q p' q'
    (Finite.charsOf l ++ Finite.charsOf s)
  ... | no ¬step = no λ { (both-step {c = c} c∈ lstepW) → ¬step (c , c∈ , lstepW) }
  ... | yes (c , c∈ , lstepW) = yes (both-step {c = c} c∈ lstepW)
  step? (both p q) (leftDone q') with re-≟ q q'
  ... | no ¬qq = no (λ { (left-end _) → ¬qq refl })
  ... | yes refl with RE.ε∈? p
  ...   | yes ep = yes (left-end ep)
  ...   | no ¬ep = no (λ { (left-end ep) → ¬ep ep })
  step? (both p q) done with RE.ε∈? p | RE.ε∈? q
  ... | yes ep | yes eq = yes (both-end (ep , eq))
  ... | yes _ | no ¬eq = no (λ { (both-end (ep , eq)) → ¬eq eq })
  ... | no ¬ep | _ = no (λ { (both-end (ep , _)) → ¬ep ep })
  step? (leftDone q) (leftDone q') with step-from? q q q' q' (Finite.charsOf s)
  ... | no ¬step = no λ { (right-step {c = c} c∈ lstepW) → ¬step (c , c∈ , lstepW) }
  ... | yes (c , c∈ , lstepW) = yes (right-step {c = c} c∈ lstepW)
  step? (leftDone q) done with RE.ε∈? q
  ... | yes eq = yes (right-end eq)
  ... | no ¬eq = no (λ { (right-end eq) → ¬eq eq })
  step? done _ = no (λ ())
  -- step? (both _ _) (both _ _) = step? (both _ _) (both _ _) -- commented out as unreachable branch
  step? (leftDone _) (both _ _) = no (λ ())
  -- step? (leftDone _) (leftDone _) = step? (leftDone _) (leftDone _) -- commented out as unreachable branch
  -- step? (leftDone _) done = step? (leftDone _) done -- commented out as unreachable branch
  -- step? done _ = no (λ ()) -- commented out as unreachable branch

  pairVertices : List (RE × RE)
  pairVertices = MinGap.allPairs (Supply l ++ Supply s)

  ∈l→Any : ∀ {A : Set} {x : A} {xs : List A}
    → MinGap._∈l_ x xs → Any (_≡_ x) xs
  ∈l→Any MinGap.∈l-ˡ = here refl
  ∈l→Any (MinGap.∈l-ʳ m) = there (∈l→Any m)

  any→∈l : ∀ {A : Set} {x : A} {xs : List A}
    → Any (_≡_ x) xs → MinGap._∈l_ x xs
  any→∈l (here refl) = MinGap.∈l-ˡ
  any→∈l (there m) = MinGap.∈l-ʳ (any→∈l m)

  supply-l : (p : RE) → Any (_≡_ p) (Supply l) →
    Any (_≡_ p) (Supply l ++ Supply s)
  supply-l p p∈ = lany-++₁ (Supply l) (Supply s) p∈

  supply-s : (q : RE) → Any (_≡_ q) (Supply s) →
    Any (_≡_ q) (Supply l ++ Supply s)
  supply-s q q∈ = lany-++₂ (Supply l) q∈

  both-vertices : List PState
  both-vertices = List.map (λ pq → both (proj₁ pq) (proj₂ pq)) pairVertices

  left-vertices : List PState
  left-vertices = List.map leftDone (Supply s)

  vertices : List PState
  vertices = List._++_ both-vertices (List._++_ left-vertices (done ∷ []))

  label : ∀ {x y} → Step x y → List Char
  label (both-step {c = c} _ _) = c ∷ []
  label (left-end _) = []
  label (both-end _) = []
  label (right-step {c = c} _ _) = c ∷ []
  label (right-end _) = []

  label≤1 : ∀ {x y} (e : Step x y) → length (label e) ≤ 1
  label≤1 (both-step _ _) = ≤-refl
  label≤1 (left-end _) = z≤n
  label≤1 (both-end _) = z≤n
  label≤1 (right-step _ _) = ≤-refl
  label≤1 (right-end _) = z≤n

  Accept : PState → Set
  Accept done = Unit.⊤
  Accept _ = ⊥

  accept? : (y : PState) → Dec (Accept y)
  accept? done = yes Unit.tt
  accept? (both _ _) = no (λ ())
  accept? (leftDone _) = no (λ ())

  module PS = PathSearch pstate-≟ Step step? vertices

  data CStep : RE → RE → RE → RE → Char → Set where
    cstep : ∀ {p q p' q' : RE} {c : Char}
      (z₁ : PDInstance p c) (z₂ : PDInstance q c)
      → AmbigCheck.pd-expr z₁ ≡ p' → AmbigCheck.pd-expr z₂ ≡ q'
      → CStep p q p' q' c

  cstep-of : ∀ {p q p' q' : RE} {c : Char}
    → LStep p q p' q' c → CStep p q p' q' c
  cstep-of {p} {q} {p'} {q'} {c} (lstep p∈ q∈) =
    let w₁ = nextL-complete p∈
        w₂ = nextL-complete q∈
    in cstep (MapWitness.value w₁) (MapWitness.value w₂)
         (MapWitness.equation w₁) (MapWitness.equation w₂)

  StateSupply : PState → Set
  StateSupply (both p q) =
    Any (_≡_ p) (Supply l) × Any (_≡_ q) (Supply s)
  StateSupply (leftDone q) = Any (_≡_ q) (Supply s)
  StateSupply done = Unit.⊤

  both-member : ∀ {p q : RE}
    → Any (_≡_ p) (Supply l) → Any (_≡_ q) (Supply s) →
    Any (_≡_ (both p q)) both-vertices
  both-member {p} {q} p∈ q∈ =
    map-Any {f = λ pq → both (proj₁ pq) (proj₂ pq)}
      (∈l→Any (MinGap.allPairs∈ (Supply l ++ Supply s)
        (any→∈l (supply-l p p∈)) (any→∈l (supply-s q q∈))))

  left-member : ∀ {q : RE} → Any (_≡_ q) (Supply s) →
    Any (_≡_ (leftDone q)) left-vertices
  left-member q∈ = map-Any {f = leftDone} q∈

  done-member : Any (_≡_ done) vertices
  done-member = lany-++₂ both-vertices
    (lany-++₂ left-vertices (here refl))

  step-supply : ∀ {x y : PState} (sx : StateSupply x) (e : Step x y) →
    StateSupply y × Any (_≡_ y) vertices
  step-supply {both p q} {both p' q'} (p∈ , q∈)
    (both-step {c = c} c∈ (lstep pnext qnext)) =
    let p'∈ = Utils.lookup-All (nextL-closed p∈) pnext
        q'∈ = Utils.lookup-All (nextL-closed q∈) qnext
    in (p'∈ , q'∈) , lany-++₁ both-vertices (List._++_ left-vertices (done ∷ []))
      (both-member p'∈ q'∈)
  step-supply {both p q} {leftDone q} (_ , q∈) (left-end _) =
    q∈ , lany-++₂ both-vertices
      (lany-++₁ left-vertices (done ∷ []) (left-member q∈))
  step-supply {both p q} {done} _ (both-end _) = Unit.tt , done-member
  step-supply {leftDone q} {leftDone q'} q∈
    (right-step {c = c} c∈ (lstep qnext qnext')) =
    let q'∈ = Utils.lookup-All (nextL-closed q∈) qnext'
    in q'∈ , lany-++₂ both-vertices
      (lany-++₁ left-vertices (done ∷ []) (left-member q'∈))
  step-supply {leftDone q} {done} _ (right-end _) = Unit.tt , done-member
  step-supply {done} _ () -- = ⊥-elim (λ {()}) -- right hand side omitted since it is an absurd pattern. 

  path-nodes-vertices : ∀ {x y : PState} (p : PS.Path x y) (sx : StateSupply x) →
    All (λ z → Any (_≡_ z) vertices) (PS.pathNodes p)
  path-nodes-vertices PS.p-nil _ = All.[]
  path-nodes-vertices (PS.p-cons e rest) sx =
    let sy , y∈ = step-supply sx e
    in y∈ All.∷ path-nodes-vertices rest sy

  path-append : ∀ {x y z : PState} → PS.Path x y → PS.Path y z → PS.Path x z
  path-append PS.p-nil q = q
  path-append (PS.p-cons e p) q = PS.p-cons e (path-append p q)

  all-++⁻ : ∀ {A : Set} {P : A → Set} {xs ys : List A}
    → All P (xs ++ ys) → All P xs × All P ys
  all-++⁻ {xs = []} hall = All.[] , hall
  all-++⁻ {xs = x ∷ xs} (h All.∷ hall) =
    let l , r = all-++⁻ hall in h All.∷ l , r

  pairLPath : ∀ {p q : RE} {x : List Char}
    (h₁ : LPath p x) (h₂ : LPath q x)
    (hall₁ : All (λ c → Any (_≡_ c) (Finite.charsOf l)) x)
    (hall₂ : All (λ c → Any (_≡_ c) (Finite.charsOf s)) x) →
    PS.Path (both p q) (both (lend h₁) (lend h₂))
  pairLPath LPath.lnil LPath.lnil _ _ = PS.p-nil
  pairLPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    hall₁ hall₂ with hall₁
  ... | All._∷_ {x = c} c∈ hall₁' =
    PS.p-cons (both-step {c = c}
      (lany-++₁ (Finite.charsOf l) (Finite.charsOf s) c∈)
      (LStep-complete z₁ z₂ z₁∈ z₂∈))
      (pairLPath rest₁ rest₂ hall₁' (all-tail hall₂))

  rightPath : ∀ {q : RE} {y : List Char} (h : LPath q y)
    (null : RE.ε∈ (lend h)) (hall : All (λ c → Any (_≡_ c) (Finite.charsOf s)) y) →
    PS.Path (leftDone q) done
  rightPath LPath.lnil null _ = PS.p-cons (right-end null) PS.p-nil
  rightPath (LPath.lcons z z∈ rest) null hall with hall
  ... | All._∷_ {x = c} c∈ hall' =
    PS.p-cons (right-step {c = c} c∈ (LStep-complete z z z∈ z∈))
      (rightPath rest null hall')

  record RunLeftResult (p q : RE) (path : PS.Path (leftDone q) done) : Set where
    constructor run-left-result
    field
      y : List Char
      hy : LPath q y
      hprefix : Prefix [] y
      hnull : RE.ε∈ (lend hy)
      lenY : length y ≤ PS.pathEdges path

  record RunBothResult (p q : RE) (path : PS.Path (both p q) done) : Set where
    constructor run-both-result
    field
      x : List Char
      y : List Char
      hx : LPath p x
      hy : LPath q y
      hpref : Prefix x y
      hnull : RE.ε∈ (lend hx)
      hnull' : RE.ε∈ (lend hy)
      lenX : length x ≤ PS.pathEdges path
      lenY : length y ≤ PS.pathEdges path

  runLeftDone : ∀ {p q : RE} (leftNull : RE.ε∈ p)
    (path : PS.Path (leftDone q) done) → RunLeftResult p q path
  runLeftDone leftNull (PS.p-cons (right-end eq) PS.p-nil) =
    run-left-result [] LPath.lnil prefix-nil eq z≤n
  runLeftDone leftNull (PS.p-cons (right-step {q = q} {q' = q'} {c = c} c∈ (lstep qnext qnext')) rest)
    with runLeftDone leftNull rest
  ... | run-left-result y hy hprefix hnull lenY =
    let w = nextL-complete qnext
        z = MapWitness.value w
        z∈ = MapWitness.member w
        eq = MapWitness.equation w
    in run-left-result (c ∷ y)
      (lcons-residual {p = q} {q = q'} {c = c} {y = y} z z∈ eq hy)
      prefix-nil
      (lcons-residual-null {p = q} {q = q'} {c = c} {y = y} z z∈ eq hy hnull)
      (s≤s lenY)

  runBoth : ∀ {p q : RE} (path : PS.Path (both p q) done) → RunBothResult p q path
  runBoth (PS.p-cons (both-step {p = p} {q = q} {p' = p'} {q' = q'} {c = c} c∈ (lstep pnext qnext)) rest)
    with runBoth rest
  ... | run-both-result x y hx hy hpref hnull hnull' lenX lenY =
    let w₁ = nextL-complete pnext
        w₂ = nextL-complete qnext
        z₁ = MapWitness.value w₁
        z₂ = MapWitness.value w₂
        z₁∈ = MapWitness.member w₁
        z₂∈ = MapWitness.member w₂
        eq₁ = MapWitness.equation w₁
        eq₂ = MapWitness.equation w₂
    in run-both-result (c ∷ x) (c ∷ y)
      (lcons-residual {p = p} {q = p'} {c = c} {y = x} z₁ z₁∈ eq₁ hx)
      (lcons-residual {p = q} {q = q'} {c = c} {y = y} z₂ z₂∈ eq₂ hy)
      (prefix-cons {c = c} {x = x} {y = y} hpref)
      (lcons-residual-null {p = p} {q = p'} {c = c} {y = x} z₁ z₁∈ eq₁ hx hnull)
      (lcons-residual-null {p = q} {q = q'} {c = c} {y = y} z₂ z₂∈ eq₂ hy hnull')
      (s≤s lenX) (s≤s lenY)
  runBoth (PS.p-cons (left-end ep) rest) with runLeftDone ep rest
  ... | run-left-result y hy hprefix hnull lenY =
    run-both-result [] y LPath.lnil hy prefix-nil ep hnull z≤n
      (≤-trans lenY (n≤1+n _))
  runBoth (PS.p-cons (both-end (ep , eq)) PS.p-nil) =
    run-both-result [] [] LPath.lnil LPath.lnil prefix-refl ep eq z≤n z≤n

  runLeftDoneY : ∀ {p q : RE} (leftNull : RE.ε∈ p)
    (path : PS.Path (leftDone q) done) → List Char
  runLeftDoneY leftNull (PS.p-cons (right-end _) PS.p-nil) = []
  runLeftDoneY leftNull (PS.p-cons (right-step {c = c} c∈ (lstep qnext qnext')) rest) =
    c ∷ runLeftDoneY leftNull rest

  runBothY : ∀ {p q : RE} (path : PS.Path (both p q) done) → List Char
  runBothY (PS.p-cons (both-step {c = c} c∈ (lstep pnext qnext)) rest) =
    c ∷ runBothY rest
  runBothY (PS.p-cons (left-end ep) rest) = runLeftDoneY ep rest
  runBothY (PS.p-cons (both-end _) PS.p-nil) = []

  runLeftDone-y : ∀ {p q : RE} (leftNull : RE.ε∈ p)
    (path : PS.Path (leftDone q) done) →
    RunLeftResult.y (runLeftDone leftNull path) ≡ runLeftDoneY leftNull path
  runLeftDone-y leftNull (PS.p-cons (right-end _) PS.p-nil) = refl
  runLeftDone-y leftNull (PS.p-cons (right-step {c = c} c∈ (lstep qnext qnext')) rest) =
    cong (c ∷_) (runLeftDone-y leftNull rest)

  runBoth-y : ∀ {p q : RE} (path : PS.Path (both p q) done) →
    RunBothResult.y (runBoth path) ≡ runBothY path
  runBoth-y (PS.p-cons (both-step {c = c} c∈ (lstep pnext qnext)) rest) =
    cong (c ∷_) (runBoth-y rest)
  runBoth-y (PS.p-cons (left-end ep) rest) = runLeftDone-y ep rest
  runBoth-y (PS.p-cons (both-end _) PS.p-nil) = refl

  runLeftDone-word : ∀ {p q : RE} (leftNull : RE.ε∈ p)
    (path : PS.Path (leftDone q) done) →
    PS.pathWord label path ≡ runLeftDoneY leftNull path
  runLeftDone-word leftNull (PS.p-cons (right-end _) PS.p-nil) = refl
  runLeftDone-word leftNull (PS.p-cons (right-step {c = c} c∈ (lstep qnext qnext')) rest) =
    cong (c ∷_) (runLeftDone-word leftNull rest)

  runBoth-word : ∀ {p q : RE} (path : PS.Path (both p q) done) →
    PS.pathWord label path ≡ runBothY path
  runBoth-word (PS.p-cons (both-step {c = c} c∈ (lstep pnext qnext)) rest) =
    cong (c ∷_) (runBoth-word rest)
  runBoth-word (PS.p-cons (left-end ep) rest) = runLeftDone-word ep rest
  runBoth-word (PS.p-cons (both-end _) PS.p-nil) = refl

  PrefixWitness : Set
  PrefixWitness = Σ (U l) λ u → Σ (U s) λ v → Prefix (proj₁ (flat u)) (proj₁ (flat v))

  accept-sound : (path : PS.Path (both l s) done) → PrefixWitness
  accept-sound path with runBoth path
  ... | run-both-result x y hx hy hpref hnull hnull' lenX lenY =
    let hdL = PDI.pdinstance* {p = l} {r = l} {pref = []} (λ x → x) (λ _ → refl)
        hdS = PDI.pdinstance* {p = s} {r = s} {pref = []} (λ x → x) (λ _ → refl)
        left = residual-pdi (lpath-chain hdL hx) (lpath-chain-pd hdL hx)
        right = residual-pdi (lpath-chain hdS hy) (lpath-chain-pd hdS hy)
        left' = apply-residual-empty left (emptyTree _ hnull)
          (emptyTree-sound _ _)
        right' = apply-residual-empty right (emptyTree _ hnull')
          (emptyTree-sound _ _)
        u = proj₁ left'
        v = proj₁ right'
    in u , v , prefix-transport hpref (proj₂ left') (proj₂ right')

  BoundedPrefixWitness : Set
  BoundedPrefixWitness = Σ (U l) λ u → Σ (U s) λ v →
    Prefix (proj₁ (flat u)) (proj₁ (flat v)) ×
    (length (proj₁ (flat u)) ≤ length vertices ×
     length (proj₁ (flat v)) ≤ length vertices)

  accept-sound-bounded : (path : PS.Path (both l s) done) →
    Σ (U l) λ u → Σ (U s) λ v →
    Prefix (proj₁ (flat u)) (proj₁ (flat v)) ×
    (length (proj₁ (flat u)) ≤ PS.pathEdges path ×
     length (proj₁ (flat v)) ≤ PS.pathEdges path)
  accept-sound-bounded path with runBoth path
  ... | run-both-result x y hx hy hpref hnull hnull' lenX lenY =
    let hdL = PDI.pdinstance* {p = l} {r = l} {pref = []} (λ x → x) (λ _ → refl)
        hdS = PDI.pdinstance* {p = s} {r = s} {pref = []} (λ x → x) (λ _ → refl)
        left = residual-pdi (lpath-chain hdL hx) (lpath-chain-pd hdL hx)
        right = residual-pdi (lpath-chain hdS hy) (lpath-chain-pd hdS hy)
        left' = apply-residual-empty left (emptyTree _ hnull)
          (emptyTree-sound _ _)
        right' = apply-residual-empty right (emptyTree _ hnull')
          (emptyTree-sound _ _)
        u = proj₁ left'
        v = proj₁ right'
        leftLen = subst (λ n → n ≤ PS.pathEdges path) (sym (cong length (proj₂ left')))
          lenX
        rightLen' = subst (λ n → n ≤ PS.pathEdges path) (sym (cong length (proj₂ right')))
          lenY
    in u , v , prefix-transport hpref (proj₂ left') (proj₂ right') ,
       leftLen , rightLen'

  accept-complete : PrefixWitness → PS.Path (both l s) done
  accept-complete (u , v , t , eq) =
    let huChars = flat-chars u
        hvChars = flat-chars v
        ue = treePathNull u refl huChars
        ve = treePathNull v refl hvChars
        upath = proj₁ ue
        vpath = proj₁ ve
        uacc = proj₂ ue
        vacc = proj₂ ve
        vpath' = subst (λ z → LPath s z) eq vpath
        pref , psuff , hend = splitPathEnd {t = proj₁ (flat u)} {w = t} vpath'
        chars = subst (λ z → All (λ c → Any (_≡_ c) (Finite.charsOf s)) z)
          eq hvChars
        prefChars , psuffChars = all-++⁻ chars
        pair = pairLPath upath pref huChars prefChars
        vacc' = subst (λ r → RE.ε∈ r) (sym (lend-word-subst eq vpath)) vacc
        psuffNull = subst (λ r → RE.ε∈ r) hend vacc'
        right = rightPath psuff psuffNull psuffChars
    in path-append pair (PS.p-cons (left-end uacc) right)

  counterexampleBound : Σ ℕ λ n → PrefixWitness →
    Σ (U l) λ u → Σ (U s) λ v →
    Prefix (proj₁ (flat u)) (proj₁ (flat v)) ×
      (length (proj₁ (flat u)) ≤ n × length (proj₁ (flat v)) ≤ n)
  counterexampleBound = length vertices , λ ns →
    let path = accept-complete ns
        startSupply = Residual→Any root , Residual→Any root
        start∈ = lany-++₁ both-vertices (List._++_ left-vertices (done ∷ []))
          (both-member (proj₁ startSupply) (proj₂ startSupply))
        qPath , edgeBound , qNodes =
          PS.simpleBoundedPath path (path-nodes-vertices path startSupply) start∈
        bounded = accept-sound-bounded qPath
        u = proj₁ bounded
        v = proj₁ (proj₂ bounded)
        prefix = proj₁ (proj₂ (proj₂ bounded))
        bounds = proj₂ (proj₂ (proj₂ bounded))
    in u , v , prefix ,
       (≤-trans (proj₁ bounds) edgeBound , ≤-trans (proj₂ bounds) edgeBound)

  prefixWitness? : Dec PrefixWitness
  prefixWitness? with PS.path? (both l s) done
    (lany-++₁ both-vertices (List._++_ left-vertices (done ∷ []))
      (both-member (Residual→Any root) (Residual→Any root)))
  ... | yes (p , _) = yes (accept-sound p)
  ... | no ¬p = no λ w → ¬p
    (accept-complete w , path-nodes-vertices (accept-complete w)
      (Residual→Any root , Residual→Any root))
```

```agda
PrefixComparable : List Char → List Char → Set
PrefixComparable x y = Prefix x y ⊎ Prefix y x

PrefixMismatch : (r : RE) → Set
PrefixMismatch r = Σ (U r) λ u → Σ (U r) λ v →
  OrderMismatch r u v × PrefixComparable (proj₁ (flat u)) (proj₁ (flat v))

BoundedPrefixMismatch : (r : RE) (n : ℕ) → Set
BoundedPrefixMismatch r n = Σ (U r) λ u → Σ (U r) λ v →
  PrefixMismatch r ×
  (length (proj₁ (flat u)) ≤ n × length (proj₁ (flat v)) ≤ n)

canonicalLen : RE → ℕ
canonicalLen r = length (proj₁ (flat (StarBound.anyTree r)))

completionBound : (s : RE) (t : List Char) → ℕ
completionBound s t = length (ConsCompletion.vertices s t)

emptyWord : List Char
emptyWord = []

completionBound-independent : ∀ (s : RE) (t : List Char) →
  completionBound s t ≡ completionBound s emptyWord
completionBound-independent s t = refl

prefixPairBound : (l s : RE) → ℕ
prefixPairBound l s = length (PrefixCompletion.vertices l s)

prefixBound : RE → ℕ
prefixBound ε = zero
prefixBound ($ c ` loc) = suc zero
prefixBound (l + s ` loc) =
  Nat._⊔_ (Nat._⊔_ (prefixBound l) (prefixBound s)) (prefixPairBound l s)
prefixBound (l ● s ` loc) =
  Nat._⊔_ (Nat._⊔_ (prefixBound l Nat.+ canonicalLen s)
                    (canonicalLen l Nat.+ prefixBound s))
                  (prefixBound l Nat.+ completionBound s emptyWord)
prefixBound (m * nε ` loc) =
  Nat._⊔_ (prefixBound m) (completionBound (m * nε ` loc) emptyWord)

eqBound : RE → ℕ
eqBound ε = zero
eqBound ($ c ` loc) = suc zero
eqBound (l + s ` loc) = Nat._⊔_ (eqBound l) (eqBound s)
eqBound (l ● s ` loc) =
  Nat._⊔_ (Nat._⊔_ (eqBound l Nat.+ canonicalLen s)
                    (canonicalLen l Nat.+ eqBound s))
                  (prefixBound l Nat.+ completionBound s emptyWord)
eqBound (m * nε ` loc) =
  Nat._⊔_ (eqBound m) (prefixBound m Nat.+ completionBound (m * nε ` loc) emptyWord)

data BoundGoal (r : RE) : Set where
  eqGoal : ∀ {w : List Char} → NonStableAt r w → BoundGoal r
  prefixGoal : PrefixMismatch r → BoundGoal r

goalBound : ∀ {r : RE} → BoundGoal r → Set
goalBound {r = r} (eqGoal ns) = BoundedNonStable r (eqBound r)
goalBound {r = r} (prefixGoal pm) = BoundedPrefixMismatch r (prefixBound r)

wordLength : ∀ {r : RE} → BoundGoal r → ℕ
wordLength {r = r} (eqGoal {w} _) = length w
wordLength {r = r} (prefixGoal (u , v , _)) =
  length (proj₁ (flat u)) Nat.+ length (proj₁ (flat v))

data MismatchLength (r : RE) (u v : U r) : Set where
  short : (r ⊢ u >ᵍ v) × ¬ (r ⊢ u >ᵖ v) ×
    length (proj₁ (flat u)) < length (proj₁ (flat v)) → MismatchLength r u v
  long : (r ⊢ u >ᵖ v) × ¬ (r ⊢ u >ᵍ v) ×
    length (proj₁ (flat v)) < length (proj₁ (flat u)) → MismatchLength r u v
  equal : length (proj₁ (flat u)) ≡ length (proj₁ (flat v)) ×
    OrderMismatch r u v → MismatchLength r u v

mismatch-length-cases : ∀ {r : RE} {u v : U r} →
  OrderMismatch r u v → MismatchLength r u v
mismatch-length-cases {r} {u} {v} (inj₁ (dᵍ , ¬dᵖ)) with tri
  (length (proj₁ (flat u))) (length (proj₁ (flat v)))
... | inj₁ h = short (dᵍ , ¬dᵖ , h)
... | inj₂ (inj₁ eq) = equal (eq , inj₁ (dᵍ , ¬dᵖ))
... | inj₂ (inj₂ h) = ⊥-elim (¬dᵖ (Iso.pos-long-wins h))
mismatch-length-cases {r} {u} {v} (inj₂ (dᵖ , ¬dᵍ)) with tri
  (length (proj₁ (flat u))) (length (proj₁ (flat v)))
... | inj₁ h = ⊥-elim (no-ᵖ-if-shorter h dᵖ)
... | inj₂ (inj₁ eq) = equal (eq , inj₂ (dᵖ , ¬dᵍ))
... | inj₂ (inj₂ h) = long (dᵖ , ¬dᵍ , h)
```

```agda
orderMismatch-≢ : ∀ {r : RE} {u v : U r} →
  OrderMismatch r u v → u ≢ v
orderMismatch-≢ (inj₁ (dᵍ , _)) = >ᵍ→¬≡ dᵍ
orderMismatch-≢ (inj₂ (dᵖ , _)) = >ᵖ→¬≡ dᵖ

choice-ll-ᵍ-inv : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  (l + s ` loc) ⊢ LeftU x >ᵍ LeftU y → l ⊢ x >ᵍ y
choice-ll-ᵍ-inv (GreedyOrder.sub (GreedyOrder.choice-ll d)) = d

choice-ll-ᵖ-inv : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  (l + s ` loc) ⊢ LeftU x >ᵖ LeftU y → l ⊢ x >ᵖ y
choice-ll-ᵖ-inv (PosixOrder.len-≡ _ (PosixOrder.choice-ll d)) = d
choice-ll-ᵖ-inv (PosixOrder.len-> h) = PosixOrder.len-> h

choice-ll-ᵖ-lift : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  l ⊢ x >ᵖ y → (l + s ` loc) ⊢ LeftU x >ᵖ LeftU y
choice-ll-ᵖ-lift {l} {s} {loc} {x} {y} d with tri
  (length (proj₁ (flat x))) (length (proj₁ (flat y)))
... | inj₁ h = ⊥-elim (no-ᵖ-if-shorter h d)
... | inj₂ (inj₁ eq) = PosixOrder.len-≡ eq (PosixOrder.choice-ll d)
... | inj₂ (inj₂ h) = PosixOrder.len-> h

choice-ll-lift : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  OrderMismatch l x y → OrderMismatch (l + s ` loc) (LeftU x) (LeftU y)
choice-ll-lift (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.choice-ll dᵍ) ,
    λ dp → ¬dᵖ (choice-ll-ᵖ-inv dp))
choice-ll-lift (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-ll-ᵖ-lift dᵖ , λ dg → ¬dᵍ (choice-ll-ᵍ-inv dg))

choice-rr-ᵍ-inv : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  (l + s ` loc) ⊢ RightU x >ᵍ RightU y → s ⊢ x >ᵍ y
choice-rr-ᵍ-inv (GreedyOrder.sub (GreedyOrder.choice-rr d)) = d

choice-rr-ᵖ-inv : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  (l + s ` loc) ⊢ RightU x >ᵖ RightU y → s ⊢ x >ᵖ y
choice-rr-ᵖ-inv (PosixOrder.len-≡ _ (PosixOrder.choice-rr d)) = d
choice-rr-ᵖ-inv (PosixOrder.len-> h) = PosixOrder.len-> h

choice-rr-ᵖ-lift : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  s ⊢ x >ᵖ y → (l + s ` loc) ⊢ RightU x >ᵖ RightU y
choice-rr-ᵖ-lift {l} {s} {loc} {x} {y} d with tri
  (length (proj₁ (flat x))) (length (proj₁ (flat y)))
... | inj₁ h = ⊥-elim (no-ᵖ-if-shorter h d)
... | inj₂ (inj₁ eq) = PosixOrder.len-≡ eq (PosixOrder.choice-rr d)
... | inj₂ (inj₂ h) = PosixOrder.len-> h

choice-rr-lift : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  OrderMismatch s x y → OrderMismatch (l + s ` loc) (RightU x) (RightU y)
choice-rr-lift (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.choice-rr dᵍ) ,
    λ dp → ¬dᵖ (choice-rr-ᵖ-inv dp))
choice-rr-lift (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-rr-ᵖ-lift dᵖ , λ dg → ¬dᵍ (choice-rr-ᵍ-inv dg))
```

```agda
pairLen-eq : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  length (proj₁ (flat x)) ≡ length (proj₁ (flat y)) →
  length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
  length (proj₁ (flat (PairU {l} {s} {loc} y z)))
pairLen-eq {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} eq = trans (StarBound.flat-PairU-len {l} {s} {loc} {x} {z})
  (trans (cong₂ Nat._+_ eq refl)
    (sym (StarBound.flat-PairU-len {l} {s} {loc} {y} {z})))

pairLen-lt : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  length (proj₁ (flat x)) < length (proj₁ (flat y)) →
  length (proj₁ (flat (PairU {l} {s} {loc} x z))) <
  length (proj₁ (flat (PairU {l} {s} {loc} y z)))
pairLen-lt {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} h =
  Iso.PairR-< {l = l} {s = s} {loc = loc} {x = x} {y = y} {w = z} h

seq₁-short-refute : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  x ≢ y → ¬ (l ⊢ x >ᵖ y) → length (proj₁ (flat x)) < length (proj₁ (flat y)) →
  (l ● s ` loc) ⊢ PairU x z >ᵖ PairU y z → ⊥
seq₁-short-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ h (PosixOrder.len-> h') = <-asym h' (pairLen-lt {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} h)
seq₁-short-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ h (PosixOrder.len-≡ _ (PosixOrder.seq₁ d)) = ¬dᵖ d
seq₁-short-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ h (PosixOrder.len-≡ _ (PosixOrder.seq₂ e _)) = x≢y e

seq₁-long-refute : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  x ≢ y → ¬ (l ⊢ x >ᵍ y) → (l ● s ` loc) ⊢ PairU x z >ᵍ PairU y z → ⊥
seq₁-long-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₁ d)) = ¬dᵍ d
seq₁-long-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e _)) = x≢y e

seq₁-equal-refute : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  x ≢ y → ¬ (l ⊢ x >ᵖ y) → length (proj₁ (flat x)) ≡ length (proj₁ (flat y)) →
  (l ● s ` loc) ⊢ PairU x z >ᵖ PairU y z → ⊥
seq₁-equal-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ eq (PosixOrder.len-> h') =
  ⊥-elim (<⇒≢ h' (sym (pairLen-eq {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} eq)))
seq₁-equal-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ eq (PosixOrder.len-≡ _ (PosixOrder.seq₁ d)) = ¬dᵖ d
seq₁-equal-refute {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} x≢y ¬dᵖ eq (PosixOrder.len-≡ _ (PosixOrder.seq₂ e _)) = x≢y e

seq₁-lift : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z : U s} →
  OrderMismatch l x y → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y z)
seq₁-lift {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} mm with mismatch-length-cases mm
... | short (dᵍ , ¬dᵖ , h) =
  inj₁ (GreedyOrder.sub (GreedyOrder.seq₁ dᵍ) ,
    seq₁-short-refute (orderMismatch-≢ mm) ¬dᵖ h)
... | long (dᵖ , ¬dᵍ , h) =
  inj₂ (PosixOrder.len-> (pairLen-lt {l = l} {s = s} {loc = loc} {x = y} {y = x} {z = z} h) ,
    seq₁-long-refute (orderMismatch-≢ mm) ¬dᵍ)
... | equal (eq , mm') with mm'
...   | inj₁ (dᵍ , ¬dᵖ) =
  inj₁ (GreedyOrder.sub (GreedyOrder.seq₁ dᵍ) ,
    seq₁-equal-refute (orderMismatch-≢ mm') ¬dᵖ eq)
...   | inj₂ (dᵖ , ¬dᵍ) =
  inj₂ (PosixOrder.len-≡ (pairLen-eq {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} eq) (PosixOrder.seq₁ dᵖ) ,
    seq₁-long-refute (orderMismatch-≢ mm') ¬dᵍ)
```



```agda
module CompletionGraph where

import cgp.RE
open cgp.RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∈; ε∈?)
import cgp.ParseTree
open cgp.ParseTree using (U; flat; unflat; flat∘unflat; r-∃u)
import cgp.Word
open cgp.Word using (_∈⟦_⟧; []∈⟦r⟧→ε∈r)
import cgp.empty.AllEmptyParseTree
import cgp.ambig.AmbigCheck
import cgp.ambig.DescFinite
import cgp.lne.PartialDerivative
import cgp.PDInstance

import Data.Char
open Data.Char using (Char)
import Data.List
open Data.List using (List; _∷_; []; _++_; length; map; concatMap)
import Data.List.Properties
open Data.List.Properties using (∷-injectiveˡ; ∷-injectiveʳ; ++-identityʳ; ++-assoc)
import Data.List.Relation.Unary.Any
open Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.All
open Data.List.Relation.Unary.All using (All)
import Data.Nat
open Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties
open Data.Nat.Properties using (≤-trans; ≤-refl; m≤m+n; <-≤-trans)
import Data.Sum
open Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Product
open Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality
open Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
import Relation.Nullary
open Relation.Nullary using (¬_; Dec; yes; no)
import Data.Empty
open Data.Empty using (⊥; ⊥-elim)

-- Transport helpers for indexed words and parse trees.
flat-resp : ∀ {r r' : RE} (eq : r ≡ r') (u : U r) →
  proj₁ (flat {r'} (subst (λ e → U e) eq u)) ≡ proj₁ (flat {r} u)
flat-resp refl u = refl

member-resp : ∀ {r r' : RE} {w : List Char} (eq : r ≡ r') →
  w ∈⟦ r ⟧ → w ∈⟦ r' ⟧
member-resp refl h = h

empty-word : ∀ (r : RE) → cgp.RE.ε∈ r → [] ∈⟦ r ⟧
empty-word r εr =
  let u = emptyTree r εr
      hu = flat-empty (emptyTree-sound r εr)
  in subst (λ w → w ∈⟦ r ⟧) hu (proj₂ (flat u))

-- The finite residual supply is also a language-derivative supply.
lne-next-sound : ∀ {q p : RE} {c : Char} {w : List Char}
  → Any (_≡_ p) (nextL q c) → (w ∈⟦ p ⟧) → ((c ∷ w) ∈⟦ q ⟧)
lne-next-sound {q} {p} {c} {w} p∈ hw =
  let witness = nextL-complete p∈
      z = MapWitness.value witness
      z∈ = MapWitness.member witness
      eq = MapWitness.equation witness
      u₀ = cgp.ParseTree.unflat hw
      u = subst (λ r → U r) (sym eq) u₀
      full = apply-pdi z u
      hfull = apply-pdi-sound z u
      hflat = trans (flat-resp (sym eq) u₀) (cong proj₁ (cgp.ParseTree.flat∘unflat hw))
  in subst (λ k → k ∈⟦ q ⟧) (trans hfull (cong (c ∷_) hflat)) (proj₂ (flat full))

lne-next-complete : ∀ {q : RE} {c : Char} {ws : List Char}
  → ((c ∷ ws) ∈⟦ q ⟧) →
  Σ (RE) λ p → Any (_≡_ p) (nextL q c) × (ws ∈⟦ p ⟧)
lne-next-complete {q} {c} {ws} hw =
  let u = cgp.ParseTree.unflat hw
      hu = cong proj₁ (cgp.ParseTree.flat∘unflat hw)
      step = pdU-step u hu
      z = proj₁ step
      z∈ = proj₁ (proj₂ step)
      rest = proj₂ (proj₂ step)
      u' = proj₁ rest
      hrest = proj₂ rest
      p = cgp.ambig.AmbigCheck.pd-expr z
      p∈ = nextL-member z z∈
      hflat = proj₁ hrest
  in p , p∈ , subst (λ k → k ∈⟦ p ⟧) hflat (proj₂ (flat u'))

-- A side is either a fixed prefix still to be consumed, or a residual
-- regular expression.  The fixed prefix is always completed by L(s).
data Side : Set where
  fixed : List Char → Side
  residual : RE → Side

SideLang : RE → Side → List Char → Set
SideLang s (fixed cs) w = Σ (List Char) λ p → p ∈⟦ s ⟧ × cs ++ p ≡ w
SideLang s (residual q) w = w ∈⟦ q ⟧

data SideStep (s : RE) : Side → Side → Char → Set where
  fixed-step : ∀ {c cs} → SideStep s (fixed (c ∷ cs)) (fixed cs) c
  start-step : ∀ {p c} → Any (_≡_ p) (nextL s c) →
    SideStep s (fixed []) (residual p) c
  residual-step : ∀ {q p c} → Any (_≡_ p) (nextL q c) →
    SideStep s (residual q) (residual p) c

side-step-sound : ∀ {s a b c w} → SideStep s a b c →
  SideLang s b w → SideLang s a (c ∷ w)
side-step-sound {s} {a = fixed (c ∷ cs)} {b = fixed cs} {c = c} {w}
  fixed-step (p , hp , eq) =
  p , hp , cong (c ∷_) eq
side-step-sound {s} {a = fixed []} {b = residual p} {c = c} {w}
  (start-step p∈) hw =
  c ∷ w , lne-next-sound p∈ hw , refl
side-step-sound {s} {a = residual q} {b = residual p} {c = c} {w}
  (residual-step p∈) hw =
  lne-next-sound p∈ hw

side-step-complete : ∀ {s a c ws} → SideLang s a (c ∷ ws) →
  Σ Side λ b → SideStep s a b c × SideLang s b ws
side-step-complete {s} {a = fixed (d ∷ cs)} {c = c} {ws}
  (p , hp , eq) =
  let dc , eq' = ∷-injectiveˡ eq , ∷-injectiveʳ eq
  in subst (λ k → Σ Side λ b → SideStep s (fixed (d ∷ cs)) b k ×
                    SideLang s b ws) dc
       (fixed cs , fixed-step , p , hp , eq')
side-step-complete {s} {a = fixed []} {c = c} {ws}
  (p , hp , eq) =
  let step = lne-next-complete (subst (λ k → k ∈⟦ s ⟧) eq hp)
      q = proj₁ step
      q∈ = proj₁ (proj₂ step)
      hws = proj₂ (proj₂ step)
  in residual q , start-step q∈ , hws
side-step-complete {s} {a = residual q} {c = c} {ws} hw =
  let step = lne-next-complete hw
      p = proj₁ step
      p∈ = proj₁ (proj₂ step)
      hws = proj₂ (proj₂ step)
  in residual p , residual-step p∈ , hws

side-≟ : (a b : Side) → Dec (a ≡ b)
side-≟ (fixed xs) (fixed ys) with word-≟ xs ys
... | no ¬xs = no (λ { refl → ¬xs refl })
... | yes refl = yes refl
side-≟ (fixed _) (residual _) = no (λ ())
side-≟ (residual _) (fixed _) = no (λ ())
side-≟ (residual p) (residual q) with re-≟ p q
... | no ¬p = no (λ { refl → ¬p refl })
... | yes refl = yes refl

side-step? : ∀ (s : RE) (a b : Side) (c : Char) → Dec (SideStep s a b c)
side-step? s (fixed (d ∷ cs)) (fixed ds) c with Data.Char._≟_ d c
... | no ¬d = no (λ { fixed-step → ¬d refl })
... | yes refl with word-≟ cs ds
...   | no ¬cs = no (λ { fixed-step → ¬cs refl })
...   | yes refl = yes fixed-step
side-step? s (fixed (d ∷ cs)) (residual p) c = no (λ ())
side-step? s (fixed []) (fixed ds) c = no (λ ())
side-step? s (fixed []) (residual p) c with any-RE? p (nextL s c)
... | yes p∈ = yes (start-step p∈)
... | no ¬p = no (λ { (start-step q∈) → ¬p q∈ })
side-step? s (residual q) (fixed ds) c = no (λ ())
side-step? s (residual q) (residual p) c with any-RE? p (nextL q c)
... | yes p∈ = yes (residual-step p∈)
... | no ¬p = no (λ { (residual-step q∈) → ¬p q∈ })

all-head : ∀ {A : Set} {P : A → Set} {c : A} {xs : List A}
  → All P (c ∷ xs) → P c
all-head (Data.List.Relation.Unary.All._∷_ h _) = h

nextL-char : ∀ {q p : RE} {c : Char}
  → Any (_≡_ p) (nextL q c) → Any (_≡_ c) (cgp.ambig.DescFinite.charsOf q)
nextL-char {q} {p} {c} p∈ =
  let u = proj₁ (cgp.ParseTree.r-∃u p)
      h = lne-next-sound p∈ (proj₂ (flat u))
  in all-head (word-chars h)

suffixes : List Char → List (List Char)
suffixes [] = [] ∷ []
suffixes (c ∷ cs) = (c ∷ cs) ∷ suffixes cs

suffix-current : ∀ (x : List Char) → Any (_≡_ x) (suffixes x)
suffix-current [] = here refl
suffix-current (c ∷ cs) = here refl

suffix-tail : ∀ {x cs : List Char} {c : Char} → Any (_≡_ (c ∷ cs)) (suffixes x) →
  Any (_≡_ cs) (suffixes x)
suffix-tail {x = []} (here ())
suffix-tail {x = []} (there ())
suffix-tail {x = d ∷ xs} {cs = cs} (here eq) =
  subst (λ z → Any (_≡_ z) (suffixes (d ∷ xs)))
    (sym (∷-injectiveʳ eq)) (there (suffix-current xs))
suffix-tail {x = d ∷ xs} {cs = cs} (there m) = there (suffix-tail m)

suffix-head-member : ∀ {x cs : List Char} {d : Char}
  → Any (_≡_ (d ∷ cs)) (suffixes x) → Any (_≡_ d) x
suffix-head-member {x = []} (here ())
suffix-head-member {x = []} (there ())
suffix-head-member {x = d' ∷ xs} (here eq) =
  here (∷-injectiveˡ eq)
suffix-head-member {x = d' ∷ xs} (there m) =
  there (suffix-head-member m)

SideWellFormed : List Char → RE → Side → Set
SideWellFormed x s (fixed cs) = Any (_≡_ cs) (suffixes x)
SideWellFormed x s (residual q) = Any (_≡_ q) (Supply s)

cons-++-≢-nil : ∀ {A : Set} {c : A} {cs p : List A} → ¬ ((c ∷ cs) ++ p ≡ [])
cons-++-≢-nil ()

any-++-left : ∀ {A : Set} (x : A) (xs ys : List A)
  → Any (_≡_ x) xs → Any (_≡_ x) (xs ++ ys)
any-++-left x (u ∷ xs) ys (here eq) = here eq
any-++-left x (u ∷ xs) ys (there m) = there (any-++-left x xs ys m)

any-++-right : ∀ {A : Set} (x : A) (xs ys : List A)
  → Any (_≡_ x) ys → Any (_≡_ x) (xs ++ ys)
any-++-right x [] ys m = m
any-++-right x (u ∷ xs) ys m = there (any-++-right x xs ys m)

any-map : ∀ {A B : Set} (f : A → B) (x : A) (xs : List A)
  → Any (_≡_ x) xs → Any (_≡_ (f x)) (Data.List.map f xs)
any-map f x (u ∷ xs) (here eq) = here (cong f eq)
any-map f x (u ∷ xs) (there m) = there (any-map f x xs m)

any-concatMap : ∀ {A B : Set} (f : A → List B) (y : A) (ys : List A) (p : B)
  → Any (_≡_ y) ys → Any (_≡_ p) (f y) → Any (_≡_ p) (Data.List.concatMap f ys)
any-concatMap f y (x ∷ xs) p (here eq) p∈ =
  any-++-left p (f x) (Data.List.concatMap f xs)
    (subst (λ z → Any (_≡_ p) (f z)) eq p∈)
any-concatMap f y (x ∷ xs) p (there m) p∈ =
  any-++-right p (f x) (Data.List.concatMap f xs) (any-concatMap f y xs p m p∈)

side-vertices : List Char → RE → List Side
side-vertices x s =
  Data.List.map fixed (suffixes x) ++ Data.List.map residual (Supply s)

side-vertex-fixed : ∀ {x cs} {s : RE} → Any (_≡_ cs) (suffixes x) →
  Any (_≡_ (fixed cs)) (side-vertices x s)
side-vertex-fixed {x = x} {cs} {s = s} cs∈ =
  any-++-left (fixed cs) (Data.List.map fixed (suffixes x))
    (Data.List.map residual (Supply s)) (any-map fixed cs (suffixes x) cs∈)

side-vertex-residual : ∀ {x q} {s : RE} → Any (_≡_ q) (Supply s) →
  Any (_≡_ (residual q)) (side-vertices x s)
side-vertex-residual {x = x} {q} {s = s} q∈ =
  any-++-right (residual q) (Data.List.map fixed (suffixes x))
    (Data.List.map residual (Supply s)) (any-map residual q (Supply s) q∈)

side-step-char : ∀ {x s a b c} → SideWellFormed x s a →
  SideStep s a b c →
  Any (_≡_ c) x ⊎ Any (_≡_ c) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
side-step-char {x = x} {s = s} {a = fixed (d ∷ cs)} {b = fixed cs} {c = c}
  a∈ fixed-step = inj₁ (suffix-head-member a∈)
side-step-char {x = x} {s = s} {a = fixed []} {b = residual p} {c = c}
  _ (start-step p∈) =
  inj₂ (any-concatMap cgp.ambig.DescFinite.charsOf s (Supply s) c
    (Residual→Any root) (nextL-char p∈))
side-step-char {x = x} {s = s} {a = residual q} {b = residual p} {c = c}
  q∈ (residual-step p∈) =
  inj₂ (any-concatMap cgp.ambig.DescFinite.charsOf q (Supply s) c q∈ (nextL-char p∈))

char-left : ∀ {x y : List Char} {s : RE} {c : Char}
  → Any (_≡_ c) x ⊎ Any (_≡_ c) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
  → Any (_≡_ c) ((x ++ y) ++ Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
char-left {x = x} {y = y} {s = s} {c = c} (inj₁ hx) =
  any-++-left c (x ++ y) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
    (any-++-left c x y hx)
char-left {x = x} {y = y} {s = s} {c = c} (inj₂ hk) =
  any-++-right c (x ++ y) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s)) hk

char-right : ∀ {x y : List Char} {s : RE} {c : Char}
  → Any (_≡_ c) y ⊎ Any (_≡_ c) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
  → Any (_≡_ c) ((x ++ y) ++ Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
char-right {x = x} {y = y} {s = s} {c = c} (inj₁ hy) =
  any-++-left c (x ++ y) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s))
    (any-++-right c x y hy)
char-right {x = x} {y = y} {s = s} {c = c} (inj₂ hk) =
  any-++-right c (x ++ y) (Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s)) hk
```

```agda
module CompletionGraph2 where

open CompletionGraph

import cgp.RE
open cgp.RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∈; ε∈?)
import cgp.ambig.DescFinite
import cgp.Word
open cgp.Word using (_∈⟦_⟧; []∈⟦r⟧→ε∈r)

import Data.Char
open Data.Char using (Char)
import Data.List
open Data.List using (List; _∷_; []; _++_; length; map; concatMap)
import Data.List.Relation.Unary.Any
open Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.All
open Data.List.Relation.Unary.All using (All)
import Data.Nat
open Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties
open Data.Nat.Properties using (≤-refl)
import Data.Product
open Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality
open Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
import Relation.Nullary
open Relation.Nullary using (¬_; Dec; yes; no)
import Data.Empty
open Data.Empty using (⊥; ⊥-elim)
import Data.Bool
open Data.Bool using (true; false)

all-lookup : ∀ {A : Set} {P : A → Set} {x : A} {xs : List A}
  → All P xs → Any (_≡_ x) xs → P x
all-lookup (h Data.List.Relation.Unary.All.∷ _) (here refl) = h
all-lookup (_ Data.List.Relation.Unary.All.∷ hs) (there m) = all-lookup hs m

module FixedCompletion (x y : List Char) (s : RE) where

  State : Set
  State = Side × Side

  alphabet : List Char
  alphabet = (x ++ y) ++ Data.List.concatMap cgp.ambig.DescFinite.charsOf (Supply s)

  PairStep : State → State → Set
  PairStep (a , b) (a' , b') = Σ (Char) λ c →
    Any (_≡_ c) alphabet × SideStep s a a' c × SideStep s b b' c

  state-≟ : (p q : State) → Dec (p ≡ q)
  state-≟ (a , b) (a' , b') with side-≟ a a' | side-≟ b b'
  ... | no ¬a | _ = no (λ { refl → ¬a refl })
  ... | _ | no ¬b = no (λ { refl → ¬b refl })
  ... | yes refl | yes refl = yes refl

  step? : (p q : State) → Dec (PairStep p q)
  step? (a , b) (a' , b') = go alphabet
    where
      go : (cs : List Char) → Dec (Σ (Char) λ c →
        Any (_≡_ c) cs × SideStep s a a' c × SideStep s b b' c)
      go [] = no (λ { (c , () , _ , _) })
      go (c ∷ cs) with side-step? s a a' c | side-step? s b b' c | go cs
      ... | yes l | yes r | _ = yes (c , here refl , l , r)
      ... | yes l | no ¬r | yes (d , d∈ , l' , r') =
        yes (d , there d∈ , l' , r')
      ... | yes l | no ¬r | no ¬rest = no no-step
        where
          no-step : (Σ (Char) λ d → Any (_≡_ d) (c ∷ cs) ×
            SideStep s a a' d × SideStep s b b' d) → ⊥
          no-step (d , here eq , l' , r') =
            ¬r (subst (λ k → SideStep s b b' k) eq r')
          no-step (d , there d∈ , l' , r') = ¬rest (d , d∈ , l' , r')
      ... | no ¬l | yes r | yes (d , d∈ , l' , r') =
        yes (d , there d∈ , l' , r')
      ... | no ¬l | yes r | no ¬rest = no no-step
        where
          no-step : (Σ (Char) λ d → Any (_≡_ d) (c ∷ cs) ×
            SideStep s a a' d × SideStep s b b' d) → ⊥
          no-step (d , here eq , l' , r') =
            ¬l (subst (λ k → SideStep s a a' k) eq l')
          no-step (d , there d∈ , l' , r') = ¬rest (d , d∈ , l' , r')
      ... | no ¬l | no ¬r | yes (d , d∈ , l' , r') =
        yes (d , there d∈ , l' , r')
      ... | no ¬l | no ¬r | no ¬rest = no no-step
        where
          no-step : (Σ (Char) λ d → Any (_≡_ d) (c ∷ cs) ×
            SideStep s a a' d × SideStep s b b' d) → ⊥
          no-step (d , here eq , l' , r') =
            ¬l (subst (λ k → SideStep s a a' k) eq l')
          no-step (d , there d∈ , l' , r') = ¬rest (d , d∈ , l' , r')

  label : ∀ {p q} → PairStep p q → List Char
  label (c , _ , _ , _) = c ∷ []

  label≤1 : ∀ {p q} (e : PairStep p q) → length (label e) ≤ 1
  label≤1 _ = ≤-refl

  side-vertices-x = side-vertices x s
  side-vertices-y = side-vertices y s

  vertices : List State
  vertices = Data.List.concatMap
    (λ a → Data.List.map (λ b → (a , b)) side-vertices-y) side-vertices-x

  pair-membership : ∀ {a b} → Any (_≡_ a) side-vertices-x →
    Any (_≡_ b) side-vertices-y → Any (_≡_ (a , b)) vertices
  pair-membership {a = a} {b = b} a∈ b∈ =
    any-concatMap
      (λ a → Data.List.map (λ b → (a , b)) side-vertices-y)
      a side-vertices-x (a , b) a∈
      (any-map (λ b → (a , b)) b side-vertices-y b∈)

  start : State
  start = (fixed x , fixed y)

  start∈ : Any (_≡_ start) vertices
  start∈ = pair-membership
    (side-vertex-fixed {s = s} (suffix-current x))
    (side-vertex-fixed {s = s} (suffix-current y))

  open PathSearch state-≟ PairStep step? vertices

  SideAccept : Side → Set
  SideAccept (fixed []) = cgp.RE.ε∈ s
  SideAccept (fixed (c ∷ cs)) = ⊥
  SideAccept (residual q) = cgp.RE.ε∈ q

  side-accept? : (a : Side) → Dec (SideAccept a)
  side-accept? (fixed []) with cgp.RE.ε∈? s
  ... | yes e = yes e
  ... | no ¬e = no ¬e
  side-accept? (fixed (c ∷ cs)) = no (λ ())
  side-accept? (residual q) with cgp.RE.ε∈? q
  ... | yes e = yes e
  ... | no ¬e = no ¬e

  Accept : State → Set
  Accept (a , b) = SideAccept a × SideAccept b

  accept? : (p : State) → Dec (Accept p)
  accept? (a , b) with side-accept? a | side-accept? b
  ... | yes aacc | yes bacc = yes (aacc , bacc)
  ... | yes aacc | no ¬bacc = no (λ { (_ , bacc) → ¬bacc bacc })
  ... | no ¬aacc | _ = no (λ { (aacc , _) → ¬aacc aacc })

  accept-sound-side : ∀ {a} → SideAccept a → SideLang s a []
  accept-sound-side {a = fixed []} εs =
    [] , empty-word s εs , refl
  accept-sound-side {a = fixed (c ∷ cs)} ()
  accept-sound-side {a = residual q} εq =
    empty-word q εq

  accept-complete-side : ∀ {a} → SideLang s a [] → SideAccept a
  accept-complete-side {a = fixed []} (p , hp , eq) =
    cgp.Word.[]∈⟦r⟧→ε∈r (subst (λ k → k ∈⟦ s ⟧) eq hp)
  accept-complete-side {a = fixed (c ∷ cs)} (p , hp , eq) =
    ⊥-elim (cons-++-≢-nil {A = Char} {c = c} {cs = cs} {p = p} eq)
  accept-complete-side {a = residual q} hq = cgp.Word.[]∈⟦r⟧→ε∈r hq

  accept-sound : ∀ {p} → Accept p →
    SideLang s (proj₁ p) [] × SideLang s (proj₂ p) []
  accept-sound {p = (a , b)} (aacc , bacc) =
    accept-sound-side aacc , accept-sound-side bacc

  accept-complete : ∀ {p} →
    SideLang s (proj₁ p) [] × SideLang s (proj₂ p) [] → Accept p
  accept-complete {p = (a , b)} (al , bl) =
    accept-complete-side al , accept-complete-side bl

  pair-step-complete : ∀ {a b a' b' c}
    → SideWellFormed x s a → SideWellFormed y s b
    → SideStep s a a' c → SideStep s b b' c
    → PairStep (a , b) (a' , b')
  pair-step-complete {a = a} {b = b} {a' = a'} {b' = b'} {c = c}
    a∈ b∈ l r =
    c , char-left {x = x} {y = y} {s = s} {c = c}
      (side-step-char a∈ l) , l , r

  side-step-target : ∀ {x s a b c} → SideWellFormed x s a →
    SideStep s a b c → SideWellFormed x s b
  side-step-target {x = x} {s = s} {a = fixed (d ∷ cs)}
    {b = fixed cs} a∈ fixed-step = suffix-tail a∈
  side-step-target {x = x} {s = s} {a = fixed []} {b = residual p}
    _ (start-step p∈) =
    all-lookup (nextL-closed (Residual→Any root)) p∈
  side-step-target {x = x} {s = s} {a = residual q} {b = residual p}
    q∈ (residual-step p∈) =
    all-lookup (nextL-closed q∈) p∈

  path-sound : ∀ {p q} → (path : Path p q) → Accept q →
    SideLang s (proj₁ p) (pathWord label path) ×
    SideLang s (proj₂ p) (pathWord label path)
  path-sound p-nil acc = accept-sound acc
  path-sound (p-cons (c , c∈ , l , r) rest) acc =
    let ih = path-sound rest acc
        hl = side-step-sound l (proj₁ ih)
        hr = side-step-sound r (proj₂ ih)
    in hl , hr

  pair-path-complete : ∀ {p w}
    → SideWellFormed x s (proj₁ p) → SideWellFormed y s (proj₂ p)
    → SideLang s (proj₁ p) w → SideLang s (proj₂ p) w →
    Σ State λ q → Σ (Path p q) λ path → Accept q × pathWord label path ≡ w
  pair-path-complete {p = (a , b)} {w = []} a∈ b∈ al bl =
    (a , b) , p-nil , accept-complete (al , bl) , refl
  pair-path-complete {p = (a , b)} {w = c ∷ ws} a∈ b∈ al bl =
    let alStep = side-step-complete al
        a' = proj₁ alStep
        l = proj₁ (proj₂ alStep)
        al' = proj₂ (proj₂ alStep)
        blStep = side-step-complete bl
        b' = proj₁ blStep
        r = proj₁ (proj₂ blStep)
        bl' = proj₂ (proj₂ blStep)
        targetL = side-step-target a∈ l
        targetR = side-step-target b∈ r
        rec = pair-path-complete {p = (a' , b')} {w = ws}
          targetL targetR al' bl'
        q = proj₁ rec
        path = proj₁ (proj₂ rec)
        acc = proj₁ (proj₂ (proj₂ rec))
        eq = proj₂ (proj₂ (proj₂ rec))
        step = pair-step-complete a∈ b∈ l r
    in q , p-cons step path , acc , cong (c ∷_) eq

  well-formed-vertex : ∀ {a} → SideWellFormed x s a →
    Any (_≡_ a) side-vertices-x
  well-formed-vertex {a = fixed cs} cs∈ =
    side-vertex-fixed {x = x} {s = s} cs∈
  well-formed-vertex {a = residual q} q∈ =
    side-vertex-residual {x = x} {s = s} q∈

  well-formed-vertex-y : ∀ {a} → SideWellFormed y s a →
    Any (_≡_ a) side-vertices-y
  well-formed-vertex-y {a = fixed cs} cs∈ =
    side-vertex-fixed {x = y} {s = s} cs∈
  well-formed-vertex-y {a = residual q} q∈ =
    side-vertex-residual {x = y} {s = s} q∈

  path-nodes-vertices : ∀ {p q}
    → SideWellFormed x s (proj₁ p) → SideWellFormed y s (proj₂ p)
    → (path : Path p q) →
    All (λ v → Any (_≡_ v) vertices) (pathNodes path)
  path-nodes-vertices a∈ b∈ p-nil = Data.List.Relation.Unary.All.[]
  path-nodes-vertices {p = (a , b)} a∈ b∈
    (p-cons (c , c∈ , l , r) rest) =
    let targetL = side-step-target a∈ l
        targetR = side-step-target b∈ r
        head = pair-membership (well-formed-vertex targetL)
          (well-formed-vertex-y targetR)
    in head Data.List.Relation.Unary.All.∷ path-nodes-vertices targetL targetR rest

  final-member : ∀ {p q} → Any (_≡_ p) vertices → (path : Path p q) →
    All (λ v → Any (_≡_ v) vertices) (pathNodes path) →
    Any (_≡_ q) vertices
  final-member p∈ p-nil _ = p∈
  final-member _ (p-cons _ rest) (head∈ Data.List.Relation.Unary.All.∷ nodes) =
    final-member head∈ rest nodes

  Completion : Set
  Completion = Σ (List Char) λ w →
    SideLang s (proj₁ start) w × SideLang s (proj₂ start) w

  found-candidates : List State → Set
  found-candidates candidates = Σ State λ q →
    Any (_≡_ q) candidates × Accept q × Reachable start q

  lift-found : ∀ {candidates q} → found-candidates candidates →
    found-candidates (q ∷ candidates)
  lift-found {q = q} (z , z∈ , acc , reach) = z , there z∈ , acc , reach

  case-found : ∀ {candidates q}
    → Dec (Accept q) → Dec (Reachable start q)
    → Dec (found-candidates candidates) → Dec (found-candidates (q ∷ candidates))
  case-found {q = q} (yes acc) (yes reach) _ = yes (q , here refl , acc , reach)
  case-found {q = q} _ _ (yes rest) = yes (lift-found rest)
  case-found {candidates = candidates} {q = q} (no ¬acc) _ (no ¬rest) =
    no no-found
    where
      no-found : found-candidates (q ∷ candidates) → ⊥
      no-found (z , here refl , acc , _) = ¬acc acc
      no-found (z , there z∈ , acc , reach) = ¬rest (z , z∈ , acc , reach)
  case-found {candidates = candidates} {q = q} (yes acc) (no ¬reach) (no ¬rest) =
    no no-found
    where
      no-found : found-candidates (q ∷ candidates) → ⊥
      no-found (z , here refl , acc , reach) = ¬reach reach
      no-found (z , there z∈ , acc , reach) = ¬rest (z , z∈ , acc , reach)

  found-scan : (candidates : List State) → Dec (found-candidates candidates)
  found-scan [] = no (λ { (q , ()) })
  found-scan (q ∷ candidates) =
    case-found (accept? q) (path? start q start∈) (found-scan candidates)

  found→Completion : found-candidates vertices → Completion
  found→Completion (q , q∈ , acc , path , nodes) =
    pathWord label path , proj₁ (path-sound path acc) , proj₂ (path-sound path acc)

  completion→found : Completion → found-candidates vertices
  completion→found (w , al , bl) =
    let startL = suffix-current x
        startR = suffix-current y
        rec = pair-path-complete {p = start} {w = w} startL startR al bl
        q = proj₁ rec
        path = proj₁ (proj₂ rec)
        acc = proj₁ (proj₂ (proj₂ rec))
        nodes = path-nodes-vertices startL startR path
    in q , final-member start∈ path nodes , acc , path , nodes

  completion? : Dec Completion
  completion? with found-scan vertices
  ... | yes found = yes (found→Completion found)
  ... | no ¬found = no (λ comp → ¬found (completion→found comp))

  WordCompletion : Set
  WordCompletion = Σ (List Char) λ p → Σ (List Char) λ q →
    p ∈⟦ s ⟧ × q ∈⟦ s ⟧ × x ++ p ≡ y ++ q

  completion→words : Completion → WordCompletion
  completion→words (w , (p , hp , eqp) , (q , hq , eqq)) =
    p , q , hp , hq , trans eqp (sym eqq)

  words→completion : WordCompletion → Completion
  words→completion (p , q , hp , hq , eq) =
    x ++ p , (p , hp , refl) , (q , hq , sym eq)

  wordCompletion? : Dec WordCompletion
  wordCompletion? with completion?
  ... | yes c = yes (completion→words c)
  ... | no ¬c = no (λ wc → ¬c (words→completion wc))

  -- The accepting path spells the whole common word.  Shortening it
  -- therefore bounds the word, while the fixed prefixes stay unchanged.
  counterexampleBound : Σ ℕ λ n → Completion →
    Σ (List Char) λ w → Completion × length w ≤ n
  counterexampleBound = length vertices , λ c →
    let f , f∈ , acc , path , nodes = completion→found c
        qPath , edgeBound , qNodes =
          simpleBoundedPath path nodes start∈
        at = found→Completion
          (f , final-member start∈ path nodes , acc , qPath , qNodes)
        w = proj₁ at
        le = ≤-trans (pathWord-length≤ label label≤1 qPath) edgeBound
    in w , at , le

  boundedWordCompletion : Σ ℕ λ n → WordCompletion →
    Σ (List Char) λ p → Σ (List Char) λ q →
    p ∈⟦ s ⟧ × q ∈⟦ s ⟧ × x ++ p ≡ y ++ q ×
    length (x ++ p) ≤ n × length (y ++ q) ≤ n
  boundedWordCompletion = length vertices , λ wc →
    let c = words→completion wc
        w , at , le = proj₂ (counterexampleBound) c
        p , hp , eqp = proj₁ (proj₂ at)
        q , hq , eqq = proj₂ (proj₂ at)
        eq = trans eqp (sym eqq)
        lep = subst (λ k → length k ≤ length vertices) (sym eqp) le
        leq = subst (λ k → length k ≤ length vertices) (sym eqq) le
    in p , q , hp , hq , eq , lep , leq

```

```agda
module StarOne where

open CompletionGraph2
open CompletionGraph

import cgp.RE
open cgp.RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∈; ε∈?)
import cgp.ParseTree
open cgp.ParseTree using (U; flat; ListU; PairU; LeftU; RightU; LetterU; EmptyU)
import cgp.Word
open cgp.Word using (_∈⟦_⟧)
import cgp.robust.greedyposix.Stable
import cgp.greedy.Order
open cgp.greedy.Order renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡)
open cgp.robust.greedyposix.Stable using (Stable)
import cgp.posix.Order
open cgp.posix.Order renaming (_⊢_>_ to _⊢_>ᵖ_; >→¬≡ to >ᵖ→¬≡)
import cgp.robust.greedyposix.StarFreeDecide
import cgp.robust.greedyposix.StarBound
import cgp.robust.greedyposix.MinGap
import cgp.ambig.DescFinite

import Data.Char
open Data.Char using (Char)
import Data.List
open Data.List using (List; _∷_; []; _++_; length; map; concatMap)
import Data.List.Relation.Unary.Any
open Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.All
open Data.List.Relation.Unary.All using (All)
import Data.Nat
open Data.Nat using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties
open Data.Nat.Properties using (≤-trans; ≤-refl; <-asym; <-irrefl; <⇒≢)
import Data.Sum
open Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Product
open Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality
open Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst; subst₂)
import Relation.Nullary
open Relation.Nullary using (¬_; Dec; yes; no)
import Data.Empty
open Data.Empty using (⊥; ⊥-elim)
import Data.Bool
open Data.Bool using (true; false)
import Data.Nat.Induction as NatInd

-- A finite existential with its membership proof built in.
ExistsIn : ∀ {A : Set} (P : A → Set) → List A → Set
ExistsIn {A = A} P xs = Σ A λ x → Any (_≡_ x) xs × P x

exists? : ∀ {A : Set} (P : A → Set) → (∀ x → Dec (P x)) →
  (xs : List A) → Dec (ExistsIn P xs)
exists? P P? [] = no (λ { (x , ()) })
exists? P P? (x ∷ xs) with P? x | exists? P P? xs
... | yes px | _ = yes (x , here refl , px)
... | no ¬px | yes (y , y∈ , py) = yes (y , there y∈ , py)
... | no ¬px | no ¬rest = no no-exists
  where
    no-exists : ExistsIn P (x ∷ xs) → ⊥
    no-exists (z , here eq , pz) = ¬px (subst P eq pz)
    no-exists (z , there z∈ , pz) = ¬rest (z , z∈ , pz)

∈l→Any : ∀ {A : Set} {x : A} {xs : List A} →
  cgp.robust.greedyposix.MinGap._∈l_ x xs → Any (_≡_ x) xs
∈l→Any cgp.robust.greedyposix.MinGap.∈l-ˡ = here refl
∈l→Any (cgp.robust.greedyposix.MinGap.∈l-ʳ m) = there (∈l→Any m)

and? : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
and? (yes a) (yes b) = yes (a , b)
and? (yes a) (no ¬b) = no (λ { (a , b) → ¬b b })
and? (no ¬a) _ = no (λ { (a , _) → ¬a a })

HeadBad : (m : RE) → (nε : ε∉ m) → (loc : ℕ) →
  List (U m × U m) → Set
HeadBad m nε loc candidates = ExistsIn
  (λ p → OrderMismatch m (proj₁ p) (proj₂ p) ×
    FixedCompletion.WordCompletion
      (proj₁ (flat (proj₁ p))) (proj₁ (flat (proj₂ p)))
      (m * nε ` loc)) candidates

headBad? : (m : RE) (sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m)
  (nε : ε∉ m) (loc : ℕ) →
  Dec (HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf)))
headBad? m sf nε loc = exists?
  (λ p → OrderMismatch m (proj₁ p) (proj₂ p) ×
    FixedCompletion.WordCompletion
      (proj₁ (flat (proj₁ p))) (proj₁ (flat (proj₂ p)))
      (m * nε ` loc))
  (λ p → and? (orderMismatch? m (proj₁ p) (proj₂ p))
    (FixedCompletion.wordCompletion?
      (proj₁ (flat (proj₁ p))) (proj₁ (flat (proj₂ p)))
      (m * nε ` loc)))
  (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))

star-head-ᵍ-of-different : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys)
  → m ⊢ x >ᵍ y
star-head-ᵍ-of-different {m} {nε} {loc} {x} {y} {xs} {ys}
  hne (cgp.greedy.Order.sub (cgp.greedy.Order.star-head d)) = d
star-head-ᵍ-of-different {m} {nε} {loc} {x} {y} {xs} {ys}
  hne (cgp.greedy.Order.sub (cgp.greedy.Order.star-tail e _)) =
  ⊥-elim (hne (cong (λ t → proj₁ (flat t)) e))

star-head-ᵖ-of-different : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {w : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w
  → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys)
  → m ⊢ x >ᵖ y
star-head-ᵖ-of-different {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hne hu hv (cgp.posix.Order.len-≡ _ (cgp.posix.Order.star-head d)) = d
star-head-ᵖ-of-different {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hne hu hv (cgp.posix.Order.len-> h) =
  ⊥-elim (<⇒≢ h (sym (cong length (trans hu (sym hv)))))
star-head-ᵖ-of-different {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hne hu hv (cgp.posix.Order.len-≡ _ (cgp.posix.Order.star-tail e _)) =
  ⊥-elim (hne (cong (λ t → proj₁ (flat t)) e))

star-different-head-order : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {w : List Char}
  → proj₁ (flat x) ≢ proj₁ (flat y)
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w
  → proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w
  → OrderMismatch (m * nε ` loc)
      (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
  → OrderMismatch m x y
star-different-head-order {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hne hu hv (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (star-head-ᵍ-of-different hne dᵍ , λ headᵖ → ¬dᵖ
    (cgp.posix.Order.len-≡ (cong length (trans hu (sym hv)))
      (cgp.posix.Order.star-head headᵖ)))
star-different-head-order {m} {nε} {loc} {x} {y} {xs} {ys} {w}
  hne hu hv (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (star-head-ᵖ-of-different hne hu hv dᵖ , λ headᵍ → ¬dᵍ
    (cgp.greedy.Order.sub (cgp.greedy.Order.star-head headᵍ)))

body-bad-completion : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} → proj₁ (flat x) ≡ proj₁ (flat y) →
  FixedCompletion.WordCompletion (proj₁ (flat x)) (proj₁ (flat y))
    (m * nε ` loc)
body-bad-completion {m} {nε} {loc} {x} {y} hword =
  [] , [] , empty-word (m * nε ` loc) cgp.RE.ε∈* ,
    empty-word (m * nε ` loc) cgp.RE.ε∈* , cong (λ z → z ++ []) hword

different-heads-completion : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) →
  FixedCompletion.WordCompletion (proj₁ (flat x)) (proj₁ (flat y))
    (m * nε ` loc)
different-heads-completion {m} {nε} {loc} {x} {y} {xs} {ys} hfull =
  proj₁ (flat (ListU {m} {nε} {loc} xs)) ,
    proj₁ (flat (ListU {m} {nε} {loc} ys)) ,
    proj₂ (flat (ListU {m} {nε} {loc} xs)) ,
    proj₂ (flat (ListU {m} {nε} {loc} ys)) , hfull

headBad-member : ∀ {m : RE} {sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} →
  cgp.robust.greedyposix.MinGap._∈l_ (x , y) (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf)) →
  OrderMismatch m x y →
  FixedCompletion.WordCompletion (proj₁ (flat x)) (proj₁ (flat y))
    (m * nε ` loc) →
  HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))
headBad-member {m} {sf} {nε} {loc} {x} {y} xyp∈ mm comp =
  (x , y) , ∈l→Any xyp∈ , mm , comp

body-bad-headBad : ∀ {m : RE} {sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m} {nε : ε∉ m} {loc : ℕ}
  {w : List Char} → NonStableAt m w →
  HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))
body-bad-headBad {m} {sf} {nε} {loc} {w}
  (x' , y' , hx' , hy' , mm) =
  let hxy = trans hx' (sym hy')
      xyp∈ = cgp.robust.greedyposix.MinGap.allPairs∈ (cgp.robust.greedyposix.MinGap.allTrees m sf)
        (cgp.robust.greedyposix.MinGap.allTrees∈ m sf x') (cgp.robust.greedyposix.MinGap.allTrees∈ m sf y')
  in headBad-member xyp∈ mm (body-bad-completion hxy)

star-tail-lt : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {w : List Char} {n : ℕ}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w → length w ≡ n →
  length (proj₁ (flat (ListU {m} {nε} {loc} xs))) < n
star-tail-lt {m} {nε} {loc} {x} {xs} {w} {n} hu eq =
  subst (λ k → length (proj₁ (flat (ListU {m} {nε} {loc} xs))) < k)
    (trans (cong length hu) eq)
    (star-tail-word-length< {m} {nε} {loc} {x} {xs})

noNonStableAt : ∀ {m : RE} {sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m} {nε : ε∉ m} {loc : ℕ}
  → ¬ HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))
  → ∀ (n : ℕ) {w : List Char} → length w ≡ n →
    NonStableAt (m * nε ` loc) w → ⊥
noNonStableAt {m} {sf} {nε} {loc} noHead =
  NatInd.<-rec
    (λ n → ∀ {w} → length w ≡ n → NonStableAt (m * nε ` loc) w → ⊥)
    step
  where
    mutual
      step : ∀ (n : ℕ) →
        (∀ {m' : ℕ} → m' < n → ∀ {w : List Char} → length w ≡ m' →
          NonStableAt (m * nε ` loc) w → ⊥) →
        ∀ {w : List Char} → length w ≡ n →
          NonStableAt (m * nε ` loc) w → ⊥
      step n ih {w} eq (ListU [] , ListU [] , hu , hv , mm) =
        ⊥-elim (orderMismatch-irrefl mm)
      step n ih {w} eq (ListU [] , ListU (y ∷ ys) , hu , hv , mm) =
        ⊥-elim (star-nil-cons-⊥ hu hv mm)
      step n ih {w} eq (ListU (x ∷ xs) , ListU [] , hu , hv , mm) =
        ⊥-elim (star-cons-nil-⊥ hu hv mm)
      step n ih {w} eq (ListU (x ∷ xs) , ListU (y ∷ ys) , hu , hv , mm) =
        step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
          eq hu hv mm (star-cons-nonStableAt-decompose hu hv mm)

      step-cons : ∀ (n : ℕ) →
        (∀ {m' : ℕ} → m' < n → ∀ {w : List Char} → length w ≡ m' →
          NonStableAt (m * nε ` loc) w → ⊥) →
        {x y : U m} {xs ys : List (U m)} {w : List Char} →
        length w ≡ n →
        proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w →
        proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w →
        OrderMismatch (m * nε ` loc)
          (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys)) →
        StarDecompose m nε loc x y xs ys → ⊥
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (stable-head hword stagree tailNS) =
        ih {m' = length (proj₁ (flat (ListU {m} {nε} {loc} xs)))}
          (star-tail-lt {m = m} {nε = nε} {loc = loc} {x = x} {xs = xs}
          {w = w} {n = n} hu eq) {w = proj₁ (flat (ListU {m} {nε} {loc} xs))}
          refl tailNS
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (body-bad hword ¬stagree bodyNS) =
        noHead (body-bad-headBad {m = m} {sf = sf} {nε = nε} {loc = loc}
          bodyNS)
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (different-heads hne) =
        noHead (headBad-member
          (cgp.robust.greedyposix.MinGap.allPairs∈ (cgp.robust.greedyposix.MinGap.allTrees m sf)
            (cgp.robust.greedyposix.MinGap.allTrees∈ m sf x) (cgp.robust.greedyposix.MinGap.allTrees∈ m sf y))
          (star-different-head-order {m = m} {nε = nε} {loc = loc}
            {x = x} {y = y} {xs = xs} {ys = ys} {w = w} hne hu hv mm)
          (different-heads-completion {m = m} {nε = nε} {loc = loc}
            {x = x} {y = y} {xs = xs} {ys = ys} (trans hu (sym hv))))

star-head-ᵍ-of-≢ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≢ y → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys)
  → m ⊢ x >ᵍ y
star-head-ᵍ-of-≢ {m} {nε} {loc} {x} {y} {xs} {ys}
  hne (cgp.greedy.Order.sub (cgp.greedy.Order.star-head d)) = d
star-head-ᵍ-of-≢ {m} {nε} {loc} {x} {y} {xs} {ys}
  hne (cgp.greedy.Order.sub (cgp.greedy.Order.star-tail e _)) = ⊥-elim (hne e)

star-head-ᵖ-of-≢ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≢ y
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
    ≡ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys)
  → m ⊢ x >ᵖ y
star-head-ᵖ-of-≢ {m} {nε} {loc} {x} {y} {xs} {ys}
  hne hlen (cgp.posix.Order.len-≡ _ (cgp.posix.Order.star-head d)) = d
star-head-ᵖ-of-≢ {m} {nε} {loc} {x} {y} {xs} {ys}
  hne hlen (cgp.posix.Order.len-> h) = ⊥-elim (<⇒≢ h (sym hlen))
star-head-ᵖ-of-≢ {m} {nε} {loc} {x} {y} {xs} {ys}
  hne hlen (cgp.posix.Order.len-≡ _ (cgp.posix.Order.star-tail e _)) = ⊥-elim (hne e)

star-head-lift-ᵍ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → m ⊢ x >ᵍ y → ¬ (m ⊢ x >ᵖ y)
  → proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} xs))
    ≡ proj₁ (flat y) ++ proj₁ (flat (ListU {m} {nε} {loc} ys))
  → OrderMismatch (m * nε ` loc)
      (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
star-head-lift-ᵍ {m} {nε} {loc} {x} {y} {xs} {ys} dᵍ ¬dᵖ hfull =
  inj₁ (cgp.greedy.Order.sub (cgp.greedy.Order.star-head dᵍ) , λ rootᵖ →
    ¬dᵖ (star-head-ᵖ-of-≢ (>ᵍ→¬≡ dᵍ) (cong length hfull) rootᵖ))

star-head-lift-ᵖ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → m ⊢ x >ᵖ y → ¬ (m ⊢ x >ᵍ y)
  → proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} xs))
    ≡ proj₁ (flat y) ++ proj₁ (flat (ListU {m} {nε} {loc} ys))
  → OrderMismatch (m * nε ` loc)
      (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
star-head-lift-ᵖ {m} {nε} {loc} {x} {y} {xs} {ys} dᵖ ¬dᵍ hfull =
  inj₂ (cgp.posix.Order.len-≡ (cong length hfull) (cgp.posix.Order.star-head dᵖ) ,
    λ rootᵍ → ¬dᵍ (star-head-ᵍ-of-≢ (>ᵖ→¬≡ dᵖ) rootᵍ))

star-head-lift : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → OrderMismatch m x y
  → proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} xs))
    ≡ proj₁ (flat y) ++ proj₁ (flat (ListU {m} {nε} {loc} ys))
  → OrderMismatch (m * nε ` loc)
      (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
star-head-lift (inj₁ (dᵍ , ¬dᵖ)) hfull = star-head-lift-ᵍ dᵍ ¬dᵖ hfull
star-head-lift (inj₂ (dᵖ , ¬dᵍ)) hfull = star-head-lift-ᵖ dᵖ ¬dᵍ hfull

starForest : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {p : List Char}
  → p ∈⟦ m * nε ` loc ⟧ → List (U m)
starForest {m} {nε} {loc} {p} hp = cgp.ParseTree.unListU (cgp.ParseTree.unflat hp)

starForest-flat : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {p : List Char}
  → (hp : p ∈⟦ m * nε ` loc ⟧) →
  proj₁ (flat (ListU {m} {nε} {loc} (starForest {m} {nε} {loc} {p} hp))) ≡ p
starForest-flat {m} {nε} {loc} {p} hp =
  trans (cong (λ t → proj₁ (flat t))
    (cgp.ParseTree.listU∘unListU {u = cgp.ParseTree.unflat hp}))
    (cong proj₁ (cgp.ParseTree.flat∘unflat hp))

headBad→NonStable : ∀ {m : RE} {sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m} {nε : ε∉ m} {loc : ℕ}
  → HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))
  → NonStable (m * nε ` loc)
headBad→NonStable {m} {sf} {nε} {loc}
  ((x , y) , xyp∈ , mm , (p , q , hp , hq , eq)) =
  let u = ListU {m} {nε} {loc} (x ∷ starForest {m} {nε} {loc} {p} hp)
      v = ListU {m} {nε} {loc} (y ∷ starForest {m} {nε} {loc} {q} hq)
      hu = cong (λ z → proj₁ (flat x) ++ z) (starForest-flat {m} {nε} {loc} {p} hp)
      hv = cong (λ z → proj₁ (flat y) ++ z) (starForest-flat {m} {nε} {loc} {q} hq)
      eqFull = trans hu (trans eq (sym hv))
  in u , v , eqFull , star-head-lift {m} {nε} {loc} {x} {y}
    {xs = starForest {m} {nε} {loc} {p} hp}
    {ys = starForest {m} {nε} {loc} {q} hq} mm eqFull

stableStarOfNoHead : ∀ {m : RE} {sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m} {nε : ε∉ m} {loc : ℕ}
  → ¬ HeadBad m nε loc (cgp.robust.greedyposix.MinGap.allPairs (cgp.robust.greedyposix.MinGap.allTrees m sf))
  → Stable (m * nε ` loc)
stableStarOfNoHead {m} {sf} {nε} {loc} noHead =
  ¬nonStable→stable (λ ns →
    let w , at = NonStable→∃NonStableAt ns
    in noNonStableAt {m = m} {sf = sf} {nε = nε} {loc = loc} noHead
      (length w) refl at)

stableStarStarFree? : (m : RE) (sf : cgp.robust.greedyposix.StarFreeDecide.StarFree m)
  (nε : ε∉ m) (loc : ℕ) → Dec (Stable (m * nε ` loc))
stableStarStarFree? m sf nε loc with headBad? m sf nε loc
... | yes bad = no (λ st → stable→¬nonStable st (headBad→NonStable bad))
... | no noHead = yes (stableStarOfNoHead noHead)

```

```agda
module ShiftCompletion (l s t : RE) where
  open CompletionGraph

  data Phase : Set where
    X : Phase
    P : Phase
    W : Phase

  phase-≟ : (a b : Phase) → Dec (a ≡ b)
  phase-≟ X X = yes refl
  phase-≟ X P = no (λ ())
  phase-≟ X W = no (λ ())
  phase-≟ P X = no (λ ())
  phase-≟ P P = yes refl
  phase-≟ P W = no (λ ())
  phase-≟ W X = no (λ ())
  phase-≟ W P = no (λ ())
  phase-≟ W W = yes refl

  record State : Set where
    constructor state
    field
      phase : Phase
      seen : Bool
      lr : RE
      sr : RE
      tr : RE
      ur : RE

  state-≟ : (a b : State) → Dec (a ≡ b)
  state-≟ (state ph₁ b₁ l₁ s₁ t₁ u₁) (state ph₂ b₂ l₂ s₂ t₂ u₂)
    with phase-≟ ph₁ ph₂ | b₁ Bool.≟ b₂ | re-≟ l₁ l₂ | re-≟ s₁ s₂
       | re-≟ t₁ t₂ | re-≟ u₁ u₂
  ... | no ¬ph | _ | _ | _ | _ | _ = no (λ { refl → ¬ph (refl) })
  ... | _ | no ¬b | _ | _ | _ | _ = no (λ { refl → ¬b (refl) })
  ... | _ | _ | no ¬l | _ | _ | _ = no (λ { refl → ¬l (refl) })
  ... | _ | _ | _ | no ¬s | _ | _ = no (λ { refl → ¬s (refl) })
  ... | _ | _ | _ | _ | no ¬t | _ = no (λ { refl → ¬t (refl) })
  ... | _ | _ | _ | _ | _ | no ¬u = no (λ { refl → ¬u (refl) })
  ... | yes refl | yes refl | yes refl | yes refl | yes refl | yes refl = yes refl

  alphabet : List Char
  alphabet = List.concatMap Finite.charsOf (Supply l ++ Supply s ++ Supply t)

  data Step : State → State → Set where
    x-char : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ : RE} {c : Char}
      → Any (_≡_ c) alphabet
      → Any (_≡_ l₂) (nextL l₁ c) → Any (_≡_ s₂) (nextL s₁ c)
      → Step (state X false l₁ s₁ t₁ u₁) (state X false l₂ s₂ t₁ u₁)
    x-end : ∀ {l₁ s₁ t₁ u₁ : RE} → RE.ε∈ l₁
      → Step (state X false l₁ s₁ t₁ u₁) (state P false l₁ s₁ t₁ u₁)
    p-char : ∀ {b : Bool} {l₁ s₁ t₁ u₁ s₂ t₂ : RE} {c : Char}
      → Any (_≡_ c) alphabet
      → Any (_≡_ s₂) (nextL s₁ c) → Any (_≡_ t₂) (nextL t₁ c)
      → Step (state P b l₁ s₁ t₁ u₁) (state P true l₁ s₂ t₂ u₁)
    p-end : ∀ {l₁ s₁ t₁ u₁ : RE} → RE.ε∈ s₁
      → Step (state P true l₁ s₁ t₁ u₁) (state W true l₁ s₁ t₁ u₁)
    w-char : ∀ {l₁ s₁ t₁ u₁ t₂ u₂ : RE} {c : Char}
      → Any (_≡_ c) alphabet
      → Any (_≡_ t₂) (nextL t₁ c) → Any (_≡_ u₂) (nextL u₁ c)
      → Step (state W true l₁ s₁ t₁ u₁) (state W true l₁ s₁ t₂ u₂)

  label : ∀ {a b} → Step a b → List Char
  label (x-char {c = c} _ _ _) = c ∷ []
  label (x-end _) = []
  label (p-char {c = c} _ _ _) = c ∷ []
  label (p-end _) = []
  label (w-char {c = c} _ _ _) = c ∷ []

  label≤1 : ∀ {a b} (e : Step a b) → length (label e) ≤ 1
  label≤1 (x-char _ _ _) = ≤-refl
  label≤1 (x-end _) = z≤n
  label≤1 (p-char _ _ _) = ≤-refl
  label≤1 (p-end _) = z≤n
  label≤1 (w-char _ _ _) = ≤-refl

  quadVertices : Phase → Bool → List State
  quadVertices ph b = List.concatMap (λ l₁ →
    List.concatMap (λ s₁ →
      List.concatMap (λ t₁ → List.map (λ u₁ → state ph b l₁ s₁ t₁ u₁) (Supply t))
        (Supply t)) (Supply s)) (Supply l)

  vertices : List State
  vertices = quadVertices X false ++ quadVertices X true ++
    quadVertices P false ++ quadVertices P true ++
    quadVertices W false ++ quadVertices W true

  StateSupply : State → Set
  StateSupply a =
    Any (_≡_ (State.lr a)) (Supply l) × Any (_≡_ (State.sr a)) (Supply s) ×
    Any (_≡_ (State.tr a)) (Supply t) × Any (_≡_ (State.ur a)) (Supply t)

  root-supply : ∀ {r : RE} → Any (_≡_ r) (Supply r)
  root-supply = Residual→Any root

  start : State
  start = state X false l s t t

  start-supply : StateSupply start
  start-supply = root-supply , root-supply , root-supply , root-supply

  quad-member : ∀ {ph : Phase} {b : Bool} {l₁ s₁ t₁ u₁ : RE}
    → Any (_≡_ l₁) (Supply l) → Any (_≡_ s₁) (Supply s)
    → Any (_≡_ t₁) (Supply t) → Any (_≡_ u₁) (Supply t)
    → Any (_≡_ (state ph b l₁ s₁ t₁ u₁)) (quadVertices ph b)
  quad-member {ph = ph} {b = b} {l₁ = l₁} {s₁ = s₁} {t₁ = t₁} {u₁ = u₁}
    l∈ s∈ t∈ u∈ =
    any-concatMap (λ l₂ → List.concatMap (λ s₂ →
      List.concatMap (λ t₂ → List.map (λ u₂ → state ph b l₂ s₂ t₂ u₂) (Supply t))
        (Supply t)) (Supply s)) l₁ (Supply l) (state ph b l₁ s₁ t₁ u₁) l∈
    (any-concatMap (λ s₂ → List.concatMap (λ t₂ →
      List.map (λ u₂ → state ph b l₁ s₂ t₂ u₂) (Supply t)) (Supply t))
      s₁ (Supply s) (state ph b l₁ s₁ t₁ u₁) s∈
    (any-concatMap (λ t₂ → List.map (λ u₂ → state ph b l₁ s₁ t₂ u₂) (Supply t))
      t₁ (Supply t) (state ph b l₁ s₁ t₁ u₁) t∈
      (any-map (λ u₂ → state ph b l₁ s₁ t₁ u₂) u₁ (Supply t) u∈)))

  vertex : ∀ {a : State} → StateSupply a → Any (_≡_ a) vertices
  vertex {a = state ph b l₁ s₁ t₁ u₁} (l∈ , s∈ , t∈ , u∈) with ph | b
  ... | X | false = any-++-left (state X false l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (quad-member l∈ s∈ t∈ u∈)
  ... | X | true = any-++-right (state X true l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (any-++-left (state X true l₁ s₁ t₁ u₁) (quadVertices X true)
      (quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
      (quad-member l∈ s∈ t∈ u∈))
  ... | P | false = any-++-right (state P false l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (any-++-right (state P false l₁ s₁ t₁ u₁) (quadVertices X true)
      (quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
      (any-++-left (state P false l₁ s₁ t₁ u₁) (quadVertices P false)
        (quadVertices P true ++ quadVertices W false ++ quadVertices W true)
        (quad-member l∈ s∈ t∈ u∈)))
  ... | P | true = any-++-right (state P true l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (any-++-right (state P true l₁ s₁ t₁ u₁) (quadVertices X true)
      (quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
      (any-++-right (state P true l₁ s₁ t₁ u₁) (quadVertices P false)
        (quadVertices P true ++ quadVertices W false ++ quadVertices W true)
        (any-++-left (state P true l₁ s₁ t₁ u₁) (quadVertices P true)
          (quadVertices W false ++ quadVertices W true) (quad-member l∈ s∈ t∈ u∈))))
  ... | W | false = any-++-right (state W false l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (any-++-right (state W false l₁ s₁ t₁ u₁) (quadVertices X true)
      (quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
      (any-++-right (state W false l₁ s₁ t₁ u₁) (quadVertices P false)
        (quadVertices P true ++ quadVertices W false ++ quadVertices W true)
        (any-++-right (state W false l₁ s₁ t₁ u₁) (quadVertices P true)
          (quadVertices W false ++ quadVertices W true)
          (any-++-left (state W false l₁ s₁ t₁ u₁) (quadVertices W false)
            (quadVertices W true) (quad-member l∈ s∈ t∈ u∈)))))
  ... | W | true = any-++-right (state W true l₁ s₁ t₁ u₁)
    (quadVertices X false)
    (quadVertices X true ++ quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
    (any-++-right (state W true l₁ s₁ t₁ u₁) (quadVertices X true)
      (quadVertices P false ++ quadVertices P true ++ quadVertices W false ++ quadVertices W true)
      (any-++-right (state W true l₁ s₁ t₁ u₁) (quadVertices P false)
        (quadVertices P true ++ quadVertices W false ++ quadVertices W true)
        (any-++-right (state W true l₁ s₁ t₁ u₁) (quadVertices P true)
          (quadVertices W false ++ quadVertices W true)
          (any-++-right (state W true l₁ s₁ t₁ u₁) (quadVertices W false)
            (quadVertices W true) (quad-member l∈ s∈ t∈ u∈)))))

  start∈ : Any (_≡_ start) vertices
  start∈ = vertex start-supply

  char-step? : (p q p' q' : RE) (cs : List Char) →
    Dec (Σ Char λ c → Any (_≡_ c) cs × LStep p q p' q' c)
  char-step? p q p' q' [] = no (λ { (c , () , _) })
  char-step? p q p' q' (c ∷ cs) with LStep? p q p' q' c
  ... | yes h = yes (c , here refl , h)
  ... | no ¬h with char-step? p q p' q' cs
  ...   | yes (c' , c'∈ , h') = yes (c' , there c'∈ , h')
  ...   | no ¬found = no λ
    { (c₁ , here eq , h') → ¬h (subst (λ d → LStep p q p' q' d) eq h')
    ; (c₁ , there m , h') → ¬found (c₁ , m , h') }

  one-step? : (q q' : RE) (cs : List Char) →
    Dec (Σ Char λ c → Any (_≡_ c) cs × Any (_≡_ q') (nextL q c))
  one-step? q q' [] = no (λ { (c , () , _) })
  one-step? q q' (c ∷ cs) with any-RE? q' (nextL q c)
  ... | yes h = yes (c , here refl , h)
  ... | no ¬h with one-step? q q' cs
  ...   | yes (c' , c'∈ , h') = yes (c' , there c'∈ , h')
  ...   | no ¬found = no λ
    { (c₁ , here eq , h') → ¬h (subst (λ d → Any (_≡_ q') (nextL q d)) eq h')
    ; (c₁ , there m , h') → ¬found (c₁ , m , h') }

  data HeadCases (t u t' u' : RE) (c : Char) : Set where
    both : Any (_≡_ t') (nextL t c) → Any (_≡_ u') (nextL u c) → HeadCases t u t' u' c
    onlyT : Any (_≡_ t') (nextL t c) → ¬ Any (_≡_ u') (nextL u c) → HeadCases t u t' u' c
    onlyU : ¬ Any (_≡_ t') (nextL t c) → Any (_≡_ u') (nextL u c) → HeadCases t u t' u' c
    neither : ¬ Any (_≡_ t') (nextL t c) → ¬ Any (_≡_ u') (nextL u c) → HeadCases t u t' u' c

  bothT-head? : ∀ {t u t' u' : RE} {c : Char}
    → Any (_≡_ t') (nextL t c) → HeadCases t u t' u' c
  bothT-head? {t = t} {u = u} {t' = t'} {u' = u'} {c = c} ht
    with any-RE? u' (nextL u c)
  ... | yes hu = both ht hu
  ... | no ¬hu = onlyT ht ¬hu

  onlyU-head? : ∀ {t u t' u' : RE} {c : Char}
    → ¬ Any (_≡_ t') (nextL t c) → HeadCases t u t' u' c
  onlyU-head? {t = t} {u = u} {t' = t'} {u' = u'} {c = c} ¬ht
    with any-RE? u' (nextL u c)
  ... | yes hu = onlyU ¬ht hu
  ... | no ¬hu = neither ¬ht ¬hu

  both-head? : (t u t' u' : RE) (c : Char) → HeadCases t u t' u' c
  both-head? t u t' u' c with any-RE? t' (nextL t c)
  ... | yes ht = bothT-head? ht
  ... | no ¬ht = onlyU-head? ¬ht

  both-step?-tail : (t u t' u' : RE) (c : Char) (cs : List Char)
    → HeadCases t u t' u' c
    → Dec (Σ Char λ d → Any (_≡_ d) cs × Any (_≡_ t') (nextL t d) ×
      Any (_≡_ u') (nextL u d))
    → Dec (Σ Char λ d → Any (_≡_ d) (c ∷ cs) × Any (_≡_ t') (nextL t d) ×
      Any (_≡_ u') (nextL u d))
  both-step?-tail t u t' u' c cs (both ht hu) _ =
    yes (c , here refl , ht , hu)
  both-step?-tail t u t' u' c cs (onlyT ht ¬hu) (yes (c' , c'∈ , ht' , hu')) =
    yes (c' , there c'∈ , ht' , hu')
  both-step?-tail t u t' u' c cs (onlyT ht ¬hu) (no ¬found) = no λ
    { (c₁ , here eq , ht₁ , hu₁) → ¬hu (subst (λ d → Any (_≡_ u') (nextL u d)) eq hu₁)
    ; (c₁ , there m , ht₁ , hu₁) → ¬found (c₁ , m , ht₁ , hu₁) }
  both-step?-tail t u t' u' c cs (onlyU ¬ht hu) (yes (c' , c'∈ , ht' , hu')) =
    yes (c' , there c'∈ , ht' , hu')
  both-step?-tail t u t' u' c cs (onlyU ¬ht hu) (no ¬found) = no λ
    { (c₁ , here eq , ht₁ , hu₁) → ¬ht (subst (λ d → Any (_≡_ t') (nextL t d)) eq ht₁)
    ; (c₁ , there m , ht₁ , hu₁) → ¬found (c₁ , m , ht₁ , hu₁) }
  both-step?-tail t u t' u' c cs (neither ¬ht ¬hu) (yes (c' , c'∈ , ht' , hu')) =
    yes (c' , there c'∈ , ht' , hu')
  both-step?-tail t u t' u' c cs (neither ¬ht ¬hu) (no ¬found) = no λ
    { (c₁ , here eq , ht₁ , hu₁) → ¬ht (subst (λ d → Any (_≡_ t') (nextL t d)) eq ht₁)
    ; (c₁ , there m , ht₁ , hu₁) → ¬found (c₁ , m , ht₁ , hu₁) }

  both-step? : (t u t' u' : RE) (cs : List Char) →
    Dec (Σ Char λ c → Any (_≡_ c) cs × Any (_≡_ t') (nextL t c) ×
      Any (_≡_ u') (nextL u c))
  both-step? t u t' u' [] = no (λ { (c , () , _) })
  both-step? t u t' u' (c ∷ cs) =
    both-step?-tail t u t' u' c cs (both-head? t u t' u' c) (both-step? t u t' u' cs)

  lstep-next : ∀ {p q p' q' : RE} {c : Char}
    → LStep p q p' q' c → Any (_≡_ p') (nextL p c) × Any (_≡_ q') (nextL q c)
  lstep-next (lstep p∈ q∈) = p∈ , q∈

  x-x-go : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ t₂ u₂ : RE}
    → Dec (t₁ ≡ t₂) → Dec (u₁ ≡ u₂)
    → Dec (Σ Char λ c → Any (_≡_ c) alphabet × LStep l₁ s₁ l₂ s₂ c)
    → Dec (Step (state X false l₁ s₁ t₁ u₁) (state X false l₂ s₂ t₂ u₂))
  x-x-go (no ¬t) _ _ = no (λ { (x-char _ _ _) → ¬t refl })
  x-x-go _ (no ¬u) _ = no (λ { (x-char _ _ _) → ¬u refl })
  x-x-go (yes refl) (yes refl) (no ¬step) = no λ
    { (x-char {c = c} c∈ l∈ s∈) → ¬step (c , c∈ , lstep l∈ s∈) }
  x-x-go (yes refl) (yes refl) (yes (c , c∈ , h)) =
    yes (x-char c∈ (proj₁ (lstep-next h)) (proj₂ (lstep-next h)))

  x-p-go : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ t₂ u₂ : RE} {b : Bool}
    → Dec (b ≡ false) → Dec (l₁ ≡ l₂) → Dec (s₁ ≡ s₂)
    → Dec (t₁ ≡ t₂) → Dec (u₁ ≡ u₂) → Dec (RE.ε∈ l₁)
    → Dec (Step (state X false l₁ s₁ t₁ u₁) (state P b l₂ s₂ t₂ u₂))
  x-p-go (no ¬b) _ _ _ _ _ = no (λ { (x-end _) → ¬b refl })
  x-p-go _ (no ¬l) _ _ _ _ = no (λ { (x-end _) → ¬l refl })
  x-p-go _ _ (no ¬s) _ _ _ = no (λ { (x-end _) → ¬s refl })
  x-p-go _ _ _ (no ¬t) _ _ = no (λ { (x-end _) → ¬t refl })
  x-p-go _ _ _ _ (no ¬u) _ = no (λ { (x-end _) → ¬u refl })
  x-p-go (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (no ¬h) =
    no (λ { (x-end h') → ¬h h' })
  x-p-go (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (yes h) =
    yes (x-end h)

  p-p-go : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ t₂ u₂ : RE} {b b₂ : Bool}
    → Dec (b₂ ≡ true) → Dec (l₁ ≡ l₂) → Dec (u₁ ≡ u₂)
    → Dec (Σ Char λ c → Any (_≡_ c) alphabet × LStep s₁ t₁ s₂ t₂ c)
    → Dec (Step (state P b l₁ s₁ t₁ u₁) (state P b₂ l₂ s₂ t₂ u₂))
  p-p-go (no ¬b₂) _ _ _ = no (λ { (p-char _ _ _) → ¬b₂ refl })
  p-p-go _ (no ¬l) _ _ = no (λ { (p-char _ _ _) → ¬l refl })
  p-p-go _ _ (no ¬u) _ = no (λ { (p-char _ _ _) → ¬u refl })
  p-p-go (yes refl) (yes refl) (yes refl) (no ¬step) = no λ
    { (p-char {c = c} c∈ s∈ t∈) → ¬step (c , c∈ , lstep s∈ t∈) }
  p-p-go (yes refl) (yes refl) (yes refl) (yes (c , c∈ , h)) =
    yes (p-char c∈ (proj₁ (lstep-next h)) (proj₂ (lstep-next h)))

  p-w-go : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ t₂ u₂ : RE} {b b₂ : Bool}
    → Dec (b ≡ true) → Dec (b₂ ≡ true) → Dec (l₁ ≡ l₂) → Dec (s₁ ≡ s₂)
    → Dec (t₁ ≡ t₂) → Dec (u₁ ≡ u₂) → Dec (RE.ε∈ s₁)
    → Dec (Step (state P b l₁ s₁ t₁ u₁) (state W b₂ l₂ s₂ t₂ u₂))
  p-w-go (no ¬b) _ _ _ _ _ _ = no (λ { (p-end _) → ¬b refl })
  p-w-go _ (no ¬b₂) _ _ _ _ _ = no (λ { (p-end _) → ¬b₂ refl })
  p-w-go _ _ (no ¬l) _ _ _ _ = no (λ { (p-end _) → ¬l refl })
  p-w-go _ _ _ (no ¬s) _ _ _ = no (λ { (p-end _) → ¬s refl })
  p-w-go _ _ _ _ (no ¬t) _ _ = no (λ { (p-end _) → ¬t refl })
  p-w-go _ _ _ _ _ (no ¬u) _ = no (λ { (p-end _) → ¬u refl })
  p-w-go (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (no ¬h) =
    no (λ { (p-end h') → ¬h h' })
  p-w-go (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (yes refl) (yes h) =
    yes (p-end h)

  w-w-go : ∀ {l₁ s₁ t₁ u₁ l₂ s₂ t₂ u₂ : RE} {b b₂ : Bool}
    → Dec (b ≡ true) → Dec (b₂ ≡ true) → Dec (l₁ ≡ l₂) → Dec (s₁ ≡ s₂)
    → Dec (Σ Char λ c → Any (_≡_ c) alphabet × Any (_≡_ t₂) (nextL t₁ c) ×
      Any (_≡_ u₂) (nextL u₁ c))
    → Dec (Step (state W b l₁ s₁ t₁ u₁) (state W b₂ l₂ s₂ t₂ u₂))
  w-w-go (no ¬b) _ _ _ _ = no (λ { (w-char _ _ _) → ¬b refl })
  w-w-go _ (no ¬b₂) _ _ _ = no (λ { (w-char _ _ _) → ¬b₂ refl })
  w-w-go _ _ (no ¬l) _ _ = no (λ { (w-char _ _ _) → ¬l refl })
  w-w-go _ _ _ (no ¬s) _ = no (λ { (w-char _ _ _) → ¬s refl })
  w-w-go (yes refl) (yes refl) (yes refl) (yes refl) (no ¬step) = no λ
    { (w-char {c = c} c∈ t∈ u∈) → ¬step (c , c∈ , t∈ , u∈) }
  w-w-go (yes refl) (yes refl) (yes refl) (yes refl) (yes (c , c∈ , h , h')) =
    yes (w-char c∈ h h')

  step? : (a b : State) → Dec (Step a b)
  step? (state X false l₁ s₁ t₁ u₁) (state X false l₂ s₂ t₂ u₂) =
    x-x-go (re-≟ t₁ t₂) (re-≟ u₁ u₂)
      (char-step? l₁ s₁ l₂ s₂ alphabet)
  step? (state X false l₁ s₁ t₁ u₁) (state P b l₂ s₂ t₂ u₂) =
    x-p-go (b Bool.≟ false) (re-≟ l₁ l₂) (re-≟ s₁ s₂)
      (re-≟ t₁ t₂) (re-≟ u₁ u₂) (RE.ε∈? l₁)
  step? (state X false _ _ _ _) (state X true _ _ _ _) = no (λ ())
  step? (state X false _ _ _ _) (state W _ _ _ _ _) = no (λ ())
  step? (state X true _ _ _ _) _ = no (λ ())
  step? (state P b l₁ s₁ t₁ u₁) (state X _ _ _ _ _) = no (λ ())
  step? (state P b l₁ s₁ t₁ u₁) (state P b₂ l₂ s₂ t₂ u₂) =
    p-p-go (b₂ Bool.≟ true) (re-≟ l₁ l₂) (re-≟ u₁ u₂)
      (char-step? s₁ t₁ s₂ t₂ alphabet)
  step? (state P b l₁ s₁ t₁ u₁) (state W b₂ l₂ s₂ t₂ u₂) =
    p-w-go (b Bool.≟ true) (b₂ Bool.≟ true) (re-≟ l₁ l₂) (re-≟ s₁ s₂)
      (re-≟ t₁ t₂) (re-≟ u₁ u₂) (RE.ε∈? s₁)
  step? (state W b l₁ s₁ t₁ u₁) (state X _ _ _ _ _) = no (λ ())
  step? (state W b l₁ s₁ t₁ u₁) (state P _ _ _ _ _) = no (λ ())
  step? (state W b l₁ s₁ t₁ u₁) (state W b₂ l₂ s₂ t₂ u₂) =
    w-w-go (b Bool.≟ true) (b₂ Bool.≟ true) (re-≟ l₁ l₂) (re-≟ s₁ s₂)
      (both-step? t₁ u₁ t₂ u₂ alphabet)

  module PS = PathSearch state-≟ Step step? vertices

  Accept : State → Set
  Accept (state W _ l₁ s₁ t₁ u₁) = RE.ε∈ l₁ × RE.ε∈ s₁ × RE.ε∈ t₁ × RE.ε∈ u₁
  Accept _ = ⊥

  accept? : (a : State) → Dec (Accept a)
  accept? (state W _ l₁ s₁ t₁ u₁) with RE.ε∈? l₁ | RE.ε∈? s₁ | RE.ε∈? t₁ | RE.ε∈? u₁
  ... | yes hl | yes hs | yes ht | yes hu = yes (hl , hs , ht , hu)
  ... | yes _ | yes _ | yes _ | no ¬u = no (λ { (_ , _ , _ , hu) → ¬u hu })
  ... | yes _ | yes _ | no ¬t | _ = no (λ { (_ , _ , ht , _) → ¬t ht })
  ... | yes _ | no ¬s | _ | _ = no (λ { (_ , hs , _ , _) → ¬s hs })
  ... | no ¬l | _ | _ | _ = no (λ { (hl , _ , _ , _) → ¬l hl })
  accept? (state X _ _ _ _ _) = no (λ ())
  accept? (state P _ _ _ _ _) = no (λ ())

  AcceptReachable : List State → Set
  AcceptReachable candidates = Σ State λ y →
    Any (_≡_ y) candidates × Accept y × PS.Reachable start y

  liftAcceptReachable : ∀ {candidates : List State} {z : State} {y : State}
    → AcceptReachable candidates → AcceptReachable (z ∷ candidates)
  liftAcceptReachable (y , y∈ , acc , reach) = y , there y∈ , acc , reach

  caseAcceptReach : ∀ {candidates : List State} {z : State}
    → Dec (Accept z) → Dec (PS.Reachable start z)
    → Dec (AcceptReachable candidates) → Dec (AcceptReachable (z ∷ candidates))
  caseAcceptReach {z = z} (yes acc) (yes reach) _ = yes (z , here refl , acc , reach)
  caseAcceptReach {candidates = candidates} {z = z} _ _ (yes rest) =
    yes (liftAcceptReachable {candidates = candidates} {z = z} {y = proj₁ rest} rest)
  caseAcceptReach {candidates} {z} (no ¬acc) _ (no ¬rest) = no no-witness
    where
      no-witness : AcceptReachable (z ∷ candidates) → ⊥
      no-witness (y , here refl , acc , _) = ¬acc acc
      no-witness (y , there y∈ , acc , reach) = ¬rest (y , y∈ , acc , reach)
  caseAcceptReach {candidates} {z} (yes acc) (no ¬reach) (no ¬rest) = no no-witness
    where
      no-witness : AcceptReachable (z ∷ candidates) → ⊥
      no-witness (y , here refl , _ , reach) = ¬reach reach
      no-witness (y , there y∈ , acc , reach) = ¬rest (y , y∈ , acc , reach)

  acceptReachable? : (candidates : List State) → Dec (AcceptReachable candidates)
  acceptReachable? [] = no (λ { (y , () , _) })
  acceptReachable? (z ∷ candidates) =
    caseAcceptReach (accept? z) (PS.path? start z start∈) (acceptReachable? candidates)

  shift? : Dec (AcceptReachable vertices)
  shift? = acceptReachable? vertices

  stateL : State → RE
  stateL (state _ _ l _ _ _) = l
  stateS : State → RE
  stateS (state _ _ _ s _ _) = s
  stateT : State → RE
  stateT (state _ _ _ _ t _) = t
  stateU : State → RE
  stateU (state _ _ _ _ _ u) = u

  id-residual : ∀ {r : RE} → ResidualPDI r r []
  id-residual {r = r} = residual-pdi
    (PDI.pdinstance* {p = r} {r = r} {pref = []} (λ u → u) (λ _ → refl)) refl

  one-cstep : ∀ {q q' : RE} {c : Char}
    → Any (_≡_ q') (nextL q c)
    → Σ (PDI.PDInstance q c) λ z → residual₁ z ≡ q'
  one-cstep q∈ =
    let w = nextL-complete q∈
    in MapWitness.value w , MapWitness.equation w

  isXState : State → Bool
  isXState (state X _ _ _ _ _) = true
  isXState _ = false

  isWState : State → Bool
  isWState (state W _ _ _ _ _) = true
  isWState _ = false

  record Run (a f : State) : Set where
    constructor run
    field
      s0 t0 u0 : RE
      x p w : List Char
      lPDI : ResidualPDI (stateL a) (stateL f) x
      sX : ResidualPDI (stateS a) s0 x
      sP : ResidualPDI s0 (stateS f) p
      tP : ResidualPDI (stateT a) t0 p
      tW : ResidualPDI t0 (stateT f) w
      uPDI : ResidualPDI u0 (stateU f) w
      x-empty : isXState a ≡ false → x ≡ []
      s0-eq : isXState a ≡ false → s0 ≡ stateS a
      t0-eq : isWState a ≡ true → t0 ≡ stateT a
      u0-eq : isWState a ≡ true → u0 ≡ stateU a
      p-empty : isWState a ≡ true → p ≡ []

  prefix-subst : ∀ {r q : RE} {xs ys : List Char}
    → ResidualPDI r q xs → xs ≡ ys → ResidualPDI r q ys
  prefix-subst {r = r} {q = q} pdi eq = subst (λ zs → ResidualPDI r q zs) eq pdi

  start-subst : ∀ {r q q' : RE} {xs : List Char}
    → ResidualPDI r q xs → r ≡ q' → ResidualPDI q' q xs
  start-subst {r = r} {q = q} {xs = xs} pdi eq = subst (λ z → ResidualPDI z q xs) eq pdi

  run-step : ∀ {a b f : State} → Step a b → Run b f → Run a f
  run-step {a = a} (x-char {c = c} c∈ l∈ s∈) r =
    run (Run.s0 r) (Run.t0 r) (Run.u0 r) (c ∷ Run.x r) (Run.p r) (Run.w r)
      (precompose-residual (proj₁ (one-cstep l∈)) (Run.lPDI r)
        (proj₂ (one-cstep l∈)))
      (precompose-residual (proj₁ (one-cstep s∈)) (Run.sX r)
        (proj₂ (one-cstep s∈)))
      (Run.sP r) (Run.tP r) (Run.tW r) (Run.uPDI r)
      (λ { () }) (λ { () }) (λ { () }) (λ { () }) (λ { () })
  run-step {a = a} (x-end _) r =
    run (Run.s0 r) (Run.t0 r) (Run.u0 r) (Run.x r) (Run.p r) (Run.w r)
      (Run.lPDI r) (Run.sX r) (Run.sP r) (Run.tP r) (Run.tW r) (Run.uPDI r)
      (λ { () }) (λ { () }) (λ { () }) (λ { () }) (λ { () })
  run-step {a = a} {b = b} {f = f} (p-char {c = c} c∈ s∈ t∈) r =
    run (State.sr a) (Run.t0 r) (Run.u0 r) (Run.x r) (c ∷ Run.p r) (Run.w r)
      (Run.lPDI r)
      (prefix-subst id-residual (sym (Run.x-empty r refl)))
      (precompose-residual (proj₁ (one-cstep s∈))
        (start-subst (Run.sP r) (Run.s0-eq r refl)) (proj₂ (one-cstep s∈)))
      (precompose-residual (proj₁ (one-cstep t∈)) (Run.tP r)
        (proj₂ (one-cstep t∈)))
      (Run.tW r) (Run.uPDI r)
      (λ _ → Run.x-empty r refl) (λ _ → refl) (λ { () }) (λ { () }) (λ { () })
  run-step {a = a} {b = b} (p-end _) r =
    run (Run.s0 r) (Run.t0 r) (Run.u0 r) (Run.x r) (Run.p r) (Run.w r)
      (Run.lPDI r) (Run.sX r) (Run.sP r) (Run.tP r) (Run.tW r) (Run.uPDI r)
      (λ _ → Run.x-empty r refl) (λ _ → Run.s0-eq r refl)
      (λ { () }) (λ { () }) (λ { () })
  run-step {a = a} {b = b} (w-char {c = c} c∈ t∈ u∈) r =
    run (Run.s0 r) (State.tr a) (State.ur a) (Run.x r) (Run.p r) (c ∷ Run.w r)
      (Run.lPDI r) (Run.sX r) (Run.sP r)
      (prefix-subst id-residual (sym (Run.p-empty r refl)))
      (precompose-residual (proj₁ (one-cstep t∈))
        (start-subst (Run.tW r) (Run.t0-eq r refl)) (proj₂ (one-cstep t∈)))
      (precompose-residual (proj₁ (one-cstep u∈))
        (start-subst (Run.uPDI r) (Run.u0-eq r refl)) (proj₂ (one-cstep u∈)))
      (λ _ → Run.x-empty r refl) (λ _ → Run.s0-eq r refl)
      (λ _ → refl) (λ _ → refl) (λ _ → Run.p-empty r refl)

  runPath : ∀ {a f : State} → PS.Path a f → Accept f → Run a f
  runPath {a = state X _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath {a = state P _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath {a = state W _ l₁ s₁ t₁ u₁} PS.p-nil acc =
    run s₁ t₁ u₁ [] [] []
      id-residual id-residual id-residual id-residual id-residual id-residual
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl)
  runPath {a = a} {f = f} (PS.p-cons e rest) acc =
    run-step e (runPath rest acc)

  step-p-label : ∀ {a b} → Step a b → List Char
  step-p-label (p-char {c = c} _ _ _) = c ∷ []
  step-p-label _ = []

  path-p-label : ∀ {a b} → PS.Path a b → List Char
  path-p-label PS.p-nil = []
  path-p-label (PS.p-cons e rest) = step-p-label e ++ path-p-label rest

  runPath-p-label : ∀ {a f : State} (path : PS.Path a f) (acc : Accept f) →
    Run.p (runPath path acc) ≡ path-p-label path
  runPath-p-label {a = state X _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath-p-label {a = state P _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath-p-label {a = state W _ _ _ _ _} PS.p-nil acc = refl
  runPath-p-label (PS.p-cons (x-char _ _ _) rest) acc =
    runPath-p-label rest acc
  runPath-p-label (PS.p-cons (x-end _) rest) acc =
    runPath-p-label rest acc
  runPath-p-label (PS.p-cons (p-char {c = c} _ _ _) rest) acc =
    cong (c ∷_) (runPath-p-label rest acc)
  runPath-p-label (PS.p-cons (p-end _) rest) acc =
    runPath-p-label rest acc
  runPath-p-label (PS.p-cons (w-char _ _ _) rest) acc =
    runPath-p-label rest acc

  Seen : State → Set
  Seen (state P true _ _ _ _) = Unit.⊤
  Seen (state W _ _ _ _ _) = Unit.⊤
  Seen _ = ⊥

  SeenStep : ∀ {a b} → Step a b → Set
  SeenStep (p-char _ _ _) = Unit.⊤
  SeenStep _ = ⊥

  SeenPath : ∀ {a b} → PS.Path a b → Set
  SeenPath PS.p-nil = ⊥
  SeenPath (PS.p-cons e rest) = SeenStep e ⊎ SeenPath rest

  seen-path-cons : ∀ {a b c : State} (e : Step a b) (rest : PS.Path b c)
    → (Seen b ⊎ SeenPath rest) → Seen a ⊎ SeenPath (PS.p-cons e rest)
  seen-path-cons (p-char _ _ _) _ (inj₁ _) = inj₂ (inj₁ Unit.tt)
  seen-path-cons (p-char _ _ _) _ (inj₂ seenRest) = inj₂ (inj₂ seenRest)
  seen-path-cons (x-char _ _ _) _ (inj₁ seenB) = inj₁ (⊥-elim seenB)
  seen-path-cons (x-char _ _ _) _ (inj₂ seenRest) = inj₂ (inj₂ seenRest)
  seen-path-cons (x-end _) _ (inj₁ seenB) = inj₁ (⊥-elim seenB)
  seen-path-cons (x-end _) _ (inj₂ seenRest) = inj₂ (inj₂ seenRest)
  seen-path-cons (p-end _) _ (inj₁ _) = inj₁ Unit.tt
  seen-path-cons (p-end _) _ (inj₂ seenRest) = inj₂ (inj₂ seenRest)
  seen-path-cons (w-char _ _ _) _ (inj₁ _) = inj₁ Unit.tt
  seen-path-cons (w-char _ _ _) _ (inj₂ seenRest) = inj₂ (inj₂ seenRest)

  seen-path : ∀ {a b} (path : PS.Path a b) → Seen b → Seen a ⊎ SeenPath path
  seen-path PS.p-nil seen = inj₁ seen
  seen-path (PS.p-cons e rest) seen =
    seen-path-cons e rest (seen-path rest seen)

  seenPath-label : ∀ {a b} (path : PS.Path a b) → SeenPath path →
    path-p-label path ≢ []
  seenPath-label PS.p-nil () -- = λ { () }
  seenPath-label (PS.p-cons (p-char _ _ _) rest) (inj₁ _) = λ { () }
  seenPath-label (PS.p-cons (p-char _ _ _) rest) (inj₂ _) = λ { () }
  seenPath-label (PS.p-cons (x-char _ _ _) rest) (inj₁ h) = ⊥-elim h
  seenPath-label (PS.p-cons (x-char _ _ _) rest) (inj₂ ih) = seenPath-label rest ih
  seenPath-label (PS.p-cons (x-end _) rest) (inj₁ h) = ⊥-elim h
  seenPath-label (PS.p-cons (x-end _) rest) (inj₂ ih) = seenPath-label rest ih
  seenPath-label (PS.p-cons (p-end _) rest) (inj₁ h) = ⊥-elim h
  seenPath-label (PS.p-cons (p-end _) rest) (inj₂ ih) = seenPath-label rest ih
  seenPath-label (PS.p-cons (w-char _ _ _) rest) (inj₁ h) = ⊥-elim h
  seenPath-label (PS.p-cons (w-char _ _ _) rest) (inj₂ ih) = seenPath-label rest ih

  accept-seen : ∀ {f : State} → Accept f → Seen f
  accept-seen {f = state W _ _ _ _ _} _ = Unit.tt
  accept-seen {f = state X _ _ _ _ _} acc = ⊥-elim acc
  accept-seen {f = state P _ _ _ _ _} acc = ⊥-elim acc

  accept-path-seen : ∀ {f : State} (path : PS.Path start f) (acc : Accept f) →
    SeenPath path
  accept-path-seen path acc with seen-path path (accept-seen acc)
  ... | inj₁ h = ⊥-elim h
  ... | inj₂ h = h

  beforeW : State → Bool
  beforeW (state X _ _ _ _ _) = true
  beforeW (state P _ _ _ _ _) = true
  beforeW (state W _ _ _ _ _) = false

  run-u0-root : ∀ {a f : State} (path : PS.Path a f) (acc : Accept f)
    (hroot : stateU a ≡ t) (hphase : beforeW a ≡ true) →
    Run.u0 (runPath path acc) ≡ t
  run-u0-root {a = state X _ _ _ _ _} PS.p-nil acc _ _ = ⊥-elim acc
  run-u0-root {a = state P _ _ _ _ _} PS.p-nil acc _ _ = ⊥-elim acc
  run-u0-root {a = state W _ _ _ _ _} PS.p-nil acc _ () -- = refl -- rhs is not needed for absurd pattern 
  run-u0-root (PS.p-cons (x-char _ _ _) rest) acc hroot _ =
    run-u0-root rest acc hroot refl
  run-u0-root (PS.p-cons (x-end _) rest) acc hroot _ =
    run-u0-root rest acc hroot refl
  run-u0-root (PS.p-cons (p-char _ _ _) rest) acc hroot _ =
    run-u0-root rest acc hroot refl
  run-u0-root (PS.p-cons (p-end _) rest) acc hroot _ =
    trans (Run.u0-eq (runPath rest acc) refl) hroot
  run-u0-root (PS.p-cons (w-char _ _ _) rest) acc _ () -- = refl -- rhs is not needed for absurd pattern 

  cons-append-char : ∀ {x p w : List Char} {c : Char} → x ≡ [] →
    c ∷ (x ++ p ++ w) ≡ x ++ (c ∷ p) ++ w
  cons-append-char {x = []} refl = refl

  w-char-word : ∀ {x p w : List Char} {c : Char} → x ≡ [] → p ≡ [] →
    c ∷ (x ++ p ++ w) ≡ x ++ p ++ (c ∷ w)
  w-char-word {x = []} {p = []} refl refl = refl

  runPath-word : ∀ {a f : State} (path : PS.Path a f) (acc : Accept f) →
    PS.pathWord label path ≡
      Run.x (runPath path acc) ++ Run.p (runPath path acc) ++ Run.w (runPath path acc)
  runPath-word {a = state X _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath-word {a = state P _ _ _ _ _} PS.p-nil acc = ⊥-elim acc
  runPath-word {a = state W _ _ _ _ _} PS.p-nil acc = refl
  runPath-word (PS.p-cons (x-char {c = c} _ _ _) rest) acc =
    cong (c ∷_) (runPath-word rest acc)
  runPath-word (PS.p-cons (x-end _) rest) acc = runPath-word rest acc
  runPath-word (PS.p-cons (p-char {c = c} _ _ _) rest) acc =
    let r = runPath rest acc
        hx = Run.x-empty r refl
    in trans (cong (c ∷_) (runPath-word rest acc)) (cons-append-char {x = Run.x r} {p = Run.p r} {w = Run.w r} {c = c} hx)
  runPath-word (PS.p-cons (p-end _) rest) acc = runPath-word rest acc
  runPath-word (PS.p-cons (w-char {c = c} _ _ _) rest) acc =
    let r = runPath rest acc
        hx = Run.x-empty r refl
        hp = Run.p-empty r refl
    in trans (cong (c ∷_) (runPath-word rest acc)) (w-char-word {x = Run.x r} {p = Run.p r} {w = Run.w r} {c = c} hx hp)

  common-eq : ∀ {pathWord xw zw xz z : List Char}
    → pathWord ≡ xw ++ zw → xz ≡ xw → z ≡ zw → xz ++ z ≡ pathWord
  common-eq hword hx hz =
    sym (trans hword (cong₂ _++_ (sym hx) (sym hz)))

  record ShiftWitness : Set where
    constructor shift-witness
    field
      xTree : U l
      yTree : U s
      zTree : U t
      wTree : U t
      p : List Char
      hp : p ≢ []
      hxy : proj₁ (flat yTree) ≡ proj₁ (flat xTree) ++ p
      hzw : proj₁ (flat zTree) ≡ p ++ proj₁ (flat wTree)

  commonWord : ShiftWitness → List Char
  commonWord w = proj₁ (flat (ShiftWitness.xTree w)) ++ proj₁ (flat (ShiftWitness.zTree w))

  accept-sound-core : ∀ {f : State} (path : PS.Path start f) (acc : Accept f) →
    Σ (ShiftWitness) λ w → commonWord w ≡ PS.pathWord label path
  accept-sound-core {f = state X _ _ _ _ _} path acc = ⊥-elim acc
  accept-sound-core {f = state P _ _ _ _ _} path acc = ⊥-elim acc
  accept-sound-core {f = state W _ l₁ s₁ t₁ u₁} path (hl , hs , ht , hu) =
    let acc' = hl , hs , ht , hu
        r = runPath path acc'
        hp0 = seenPath-label path (accept-path-seen path acc')
        hp = λ eq → hp0 (trans (sym (runPath-p-label path acc')) eq)
        u0root = run-u0-root path acc' refl refl
        uPDIroot = start-subst (Run.uPDI r) u0root
        sComp = compose-residual (ResidualPDI.pdi (Run.sX r)) (Run.sP r)
          (ResidualPDI.residual-eq (Run.sX r))
        tComp = compose-residual (ResidualPDI.pdi (Run.tP r)) (Run.tW r)
          (ResidualPDI.residual-eq (Run.tP r))
        left = apply-residual-empty (Run.lPDI r)
          (emptyTree _ hl) (emptyTree-sound _ hl)
        sRight = apply-residual-empty sComp
          (emptyTree _ hs) (emptyTree-sound _ hs)
        zRight = apply-residual-empty tComp
          (emptyTree _ ht) (emptyTree-sound _ ht)
        wRight = apply-residual-empty uPDIroot
          (emptyTree _ hu) (emptyTree-sound _ hu)
        hxy = trans (proj₂ sRight)
          (cong (λ z → z ++ Run.p r) (sym (proj₂ left)))
        hzw = trans (proj₂ zRight)
          (cong (λ z → Run.p r ++ z) (sym (proj₂ wRight)))
        wordEq = common-eq (runPath-word path acc') (proj₂ left) (proj₂ zRight)
    in (shift-witness (proj₁ left) (proj₁ sRight) (proj₁ zRight) (proj₁ wRight)
      (Run.p r) hp hxy hzw , wordEq)

  accept-sound : ∀ {f : State} (path : PS.Path start f) (acc : Accept f) →
    ShiftWitness
  accept-sound path acc = proj₁ (accept-sound-core path acc)

  accept-sound-word : ∀ {f : State} (path : PS.Path start f) (acc : Accept f) →
    commonWord (accept-sound path acc) ≡ PS.pathWord label path
  accept-sound-word path acc = proj₂ (accept-sound-core path acc)

  step-supply : ∀ {a b : State} (sa : StateSupply a) (e : Step a b) →
    StateSupply b × Any (_≡_ b) vertices
  step-supply {a = state X false l₁ s₁ t₁ u₁} {b = state X false l₂ s₂ t₁ u₁}
    (l∈ , s∈ , t∈ , u∈) (x-char {c = c} c∈ lnext snext) =
    let l' = Utils.lookup-All (nextL-closed l∈) lnext
        s' = Utils.lookup-All (nextL-closed s∈) snext
    in (l' , s' , t∈ , u∈) , vertex (l' , s' , t∈ , u∈)
  step-supply {a = state X false l₁ s₁ t₁ u₁} {b = state P false l₂ s₂ t₂ u₂}
    sa (x-end _) = sa , vertex sa
  step-supply {a = state P b l₁ s₁ t₁ u₁} {b = state P true l₂ s₂ t₂ u₁}
    (l∈ , s∈ , t∈ , u∈) (p-char {c = c} c∈ snext tnext) =
    let s' = Utils.lookup-All (nextL-closed s∈) snext
        t' = Utils.lookup-All (nextL-closed t∈) tnext
    in (l∈ , s' , t' , u∈) , vertex (l∈ , s' , t' , u∈)
  step-supply {a = state P true l₁ s₁ t₁ u₁} {b = state W true l₂ s₂ t₂ u₂}
    sa (p-end _) = sa , vertex sa
  step-supply {a = state W true l₁ s₁ t₁ u₁} {b = state W true l₂ s₂ t₂ u₂}
    (l∈ , s∈ , t∈ , u∈) (w-char {c = c} c∈ tnext unext) =
    let t' = Utils.lookup-All (nextL-closed t∈) tnext
        u' = Utils.lookup-All (nextL-closed u∈) unext
    in (l∈ , s∈ , t' , u') , vertex (l∈ , s∈ , t' , u')

  path-supply : ∀ {a b : State} (path : PS.Path a b) (sa : StateSupply a) →
    StateSupply b
  path-supply PS.p-nil sa = sa
  path-supply (PS.p-cons e rest) sa =
    let sb , _ = step-supply sa e
    in path-supply rest sb

  path-nodes-vertices : ∀ {a b : State} (path : PS.Path a b) (sa : StateSupply a) →
    All (λ z → Any (_≡_ z) vertices) (PS.pathNodes path)
  path-nodes-vertices PS.p-nil _ = All.[]
  path-nodes-vertices (PS.p-cons e rest) sa =
    let sb , b∈ = step-supply sa e
    in b∈ All.∷ path-nodes-vertices rest sb

  path-append : ∀ {a b c : State} → PS.Path a b → PS.Path b c → PS.Path a c
  path-append PS.p-nil q = q
  path-append (PS.p-cons e p) q = PS.p-cons e (path-append p q)

  alphabet-char-l : ∀ {c : Char} → Any (_≡_ c) (Finite.charsOf l) → Any (_≡_ c) alphabet
  alphabet-char-l {c = c} c∈ =
    any-concatMap Finite.charsOf l (Supply l ++ Supply s ++ Supply t) c
      (lany-++₁ (Supply l) (Supply s ++ Supply t) root-supply) c∈

  alphabet-char-s : ∀ {c : Char} → Any (_≡_ c) (Finite.charsOf s) → Any (_≡_ c) alphabet
  alphabet-char-s {c = c} c∈ =
    any-concatMap Finite.charsOf s (Supply l ++ Supply s ++ Supply t) c
      (lany-++₂ (Supply l)
        (lany-++₁ (Supply s) (Supply t) root-supply)) c∈

  alphabet-char-t : ∀ {c : Char} → Any (_≡_ c) (Finite.charsOf t) → Any (_≡_ c) alphabet
  alphabet-char-t {c = c} c∈ =
    any-concatMap Finite.charsOf t (Supply l ++ Supply s ++ Supply t) c
      (lany-++₂ (Supply l)
        (lany-++₂ (Supply s) root-supply)) c∈

  all-alphabet-l : ∀ {u : U l} → All (λ c → Any (_≡_ c) alphabet) (proj₁ (flat u))
  all-alphabet-l {u = u} = All.map alphabet-char-l (flat-chars u)

  all-alphabet-s : ∀ {u : U s} → All (λ c → Any (_≡_ c) alphabet) (proj₁ (flat u))
  all-alphabet-s {u = u} = All.map alphabet-char-s (flat-chars u)

  all-alphabet-t : ∀ {u : U t} → All (λ c → Any (_≡_ c) alphabet) (proj₁ (flat u))
  all-alphabet-t {u = u} = All.map alphabet-char-t (flat-chars u)

  all-subst : ∀ {A : Set} (pred : A → Set) {xs ys : List A}
    → xs ≡ ys → All pred xs → All pred ys
  all-subst pred eq hall = subst (λ z → All pred z) eq hall

  alphabet-next-l : ∀ {q p : RE} {c : Char}
    → Any (_≡_ q) (Supply l) → Any (_≡_ p) (nextL q c) → Any (_≡_ c) alphabet
  alphabet-next-l {q = q} {p = p} {c = c} q∈ p∈ =
    any-concatMap Finite.charsOf q (Supply l ++ Supply s ++ Supply t) c
      (lany-++₁ (Supply l) (Supply s ++ Supply t) q∈)
      (nextL-char p∈)

  alphabet-next-s : ∀ {q p : RE} {c : Char}
    → Any (_≡_ q) (Supply s) → Any (_≡_ p) (nextL q c) → Any (_≡_ c) alphabet
  alphabet-next-s {q = q} {p = p} {c = c} q∈ p∈ =
    any-concatMap Finite.charsOf q (Supply l ++ Supply s ++ Supply t) c
      (lany-++₂ (Supply l)
        (lany-++₁ (Supply s) (Supply t) q∈)) (nextL-char p∈)

  alphabet-next-t : ∀ {q p : RE} {c : Char}
    → Any (_≡_ q) (Supply t) → Any (_≡_ p) (nextL q c) → Any (_≡_ c) alphabet
  alphabet-next-t {q = q} {p = p} {c = c} q∈ p∈ =
    any-concatMap Finite.charsOf q (Supply l ++ Supply s ++ Supply t) c
      (lany-++₂ (Supply l)
        (lany-++₂ (Supply s) q∈)) (nextL-char p∈)

  xPath : ∀ {l₁ s₁ t₁ u₁ : RE} {x : List Char}
    (h₁ : LPath l₁ x) (h₂ : LPath s₁ x)
    (sa : StateSupply (state X false l₁ s₁ t₁ u₁)) →
    PS.Path (state X false l₁ s₁ t₁ u₁)
      (state X false (lend h₁) (lend h₂) t₁ u₁)
  xPath LPath.lnil LPath.lnil sa = PS.p-nil
  xPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (l∈ , s∈ , t∈ , u∈) =
    let lnext = nextL-member z₁ z₁∈
        snext = nextL-member z₂ z₂∈
        c∈ = alphabet-next-l l∈ lnext
        l' = Utils.lookup-All (nextL-closed l∈) lnext
        s' = Utils.lookup-All (nextL-closed s∈) snext
    in PS.p-cons (x-char c∈ lnext snext)
      (xPath rest₁ rest₂ (l' , s' , t∈ , u∈))

  pPath : ∀ {l₁ s₁ t₁ u₁ : RE} {x : List Char}
    (h₁ : LPath s₁ x) (h₂ : LPath t₁ x)
    (sa : StateSupply (state P true l₁ s₁ t₁ u₁)) →
    PS.Path (state P true l₁ s₁ t₁ u₁)
      (state P true l₁ (lend h₁) (lend h₂) u₁)
  pPath LPath.lnil LPath.lnil sa = PS.p-nil
  pPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (l∈ , s∈ , t∈ , u∈) =
    let snext = nextL-member z₁ z₁∈
        tnext = nextL-member z₂ z₂∈
        c∈ = alphabet-next-s s∈ snext
        s' = Utils.lookup-All (nextL-closed s∈) snext
        t' = Utils.lookup-All (nextL-closed t∈) tnext
    in PS.p-cons (p-char c∈ snext tnext)
      (pPath rest₁ rest₂ (l∈ , s' , t' , u∈))

  pPath-start : ∀ {l₁ s₁ t₁ u₁ : RE} {x : List Char}
    (h₁ : LPath s₁ x) (h₂ : LPath t₁ x)
    (sa : StateSupply (state P false l₁ s₁ t₁ u₁)) (hp : x ≢ []) →
    PS.Path (state P false l₁ s₁ t₁ u₁)
      (state P true l₁ (lend h₁) (lend h₂) u₁)
  pPath-start LPath.lnil LPath.lnil sa hp = ⊥-elim (hp refl)
  pPath-start (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (l∈ , s∈ , t∈ , u∈) hp =
    let snext = nextL-member z₁ z₁∈
        tnext = nextL-member z₂ z₂∈
        c∈ = alphabet-next-s s∈ snext
        s' = Utils.lookup-All (nextL-closed s∈) snext
        t' = Utils.lookup-All (nextL-closed t∈) tnext
    in PS.p-cons (p-char c∈ snext tnext)
      (pPath rest₁ rest₂ (l∈ , s' , t' , u∈))

  wPath : ∀ {l₁ s₁ t₁ u₁ : RE} {x : List Char}
    (h₁ : LPath t₁ x) (h₂ : LPath u₁ x)
    (sa : StateSupply (state W true l₁ s₁ t₁ u₁)) →
    PS.Path (state W true l₁ s₁ t₁ u₁)
      (state W true l₁ s₁ (lend h₁) (lend h₂))
  wPath LPath.lnil LPath.lnil sa = PS.p-nil
  wPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (l∈ , s∈ , t∈ , u∈) =
    let tnext = nextL-member z₁ z₁∈
        unext = nextL-member z₂ z₂∈
        c∈ = alphabet-next-t t∈ tnext
        t' = Utils.lookup-All (nextL-closed t∈) tnext
        u' = Utils.lookup-All (nextL-closed u∈) unext
    in PS.p-cons (w-char c∈ tnext unext)
      (wPath rest₁ rest₂ (l∈ , s∈ , t' , u'))

  accept-complete : (witness : ShiftWitness) →
    Σ State λ f → PS.Reachable start f × Accept f
  accept-complete (shift-witness xTree yTree zTree wTree p hp hxy hzw) =
    let xPath0 , xNull = treePathNull xTree refl (all-alphabet-l {u = xTree})
        yPath0 , yNull = treePathNull yTree hxy
          (all-subst (λ c → Any (_≡_ c) alphabet) hxy (all-alphabet-s {u = yTree}))
        zPath0 , zNull = treePathNull zTree hzw
          (all-subst (λ c → Any (_≡_ c) alphabet) hzw (all-alphabet-t {u = zTree}))
        wPath0 , wNull = treePathNull wTree refl (all-alphabet-t {u = wTree})
        yPref , ySuff , yEnd = splitPathEnd
          {t = proj₁ (flat xTree)} {w = p} yPath0
        zPref , zSuff , zEnd = splitPathEnd
          {t = p} {w = proj₁ (flat wTree)} zPath0
        ySuffNull = subst (λ r → RE.ε∈ r) yEnd yNull
        zSuffNull = subst (λ r → RE.ε∈ r) zEnd zNull
        xPathResult = xPath xPath0 yPref start-supply
        xSupply = path-supply xPathResult start-supply
        pPathResult = pPath-start ySuff zPref xSupply hp
        pSupply = path-supply pPathResult xSupply
        wPathResult = wPath zSuff wPath0 pSupply
        fullPath = path-append xPathResult
          (PS.p-cons (x-end xNull)
            (path-append pPathResult
              (PS.p-cons (p-end ySuffNull) wPathResult)))
        final = state W true (lend xPath0) (lend ySuff)
          (lend zSuff) (lend wPath0)
        acc = xNull , ySuffNull , zSuffNull , wNull
    in final , (fullPath , path-nodes-vertices fullPath start-supply) , acc

  BoundedShiftWitness : ℕ → Set
  BoundedShiftWitness n = Σ (ShiftWitness) λ w → length (commonWord w) ≤ n

  counterexampleBound : Σ ℕ λ n → ShiftWitness → BoundedShiftWitness n
  counterexampleBound = length vertices , λ witness →
    let f , (path , nodes) , acc = accept-complete witness
        qPath , edgeBound , qNodes = PS.simpleBoundedPath path nodes start∈
        at = accept-sound-core qPath acc
        w = proj₁ at
        wordEq = proj₂ at
        lePath = PS.pathWord-length≤ label label≤1 qPath
        le0 = subst (λ n → length n ≤ PS.pathEdges qPath) (sym wordEq) lePath
        le = ≤-trans le0 edgeBound
    in w , le

  final-member : ∀ {a b : State} → Any (_≡_ a) vertices → (path : PS.Path a b) →
    All (λ v → Any (_≡_ v) vertices) (PS.pathNodes path) → Any (_≡_ b) vertices
  final-member a∈ PS.p-nil _ = a∈
  final-member _ (PS.p-cons _ rest) (head∈ All.∷ nodes) =
    final-member head∈ rest nodes

  shiftWitness? : Dec (ShiftWitness)
  shiftWitness? with shift?
  ... | yes (y , y∈ , acc , (path , nodes)) = yes (accept-sound path acc)
  ... | no ¬found = no λ witness →
    let f , (path , nodes) , acc = accept-complete witness
    in ¬found (f , final-member start∈ path nodes , acc , path , nodes)

```

```agda
-- POSIX trichotomy and a positive reverse-pair form of mismatch.
data PosixTri (r : RE) (u v : U r) : Set where
  posix-gt : r ⊢ u >ᵖ v → PosixTri r u v
  posix-lt : r ⊢ v >ᵖ u → PosixTri r u v
  posix-eq : u ≡ v → PosixTri r u v

posix-len->-of-< : ∀ {a b x y : ℕ} → a ≡ x → b ≡ y → a Nat.< b → y Nat.> x
posix-len->-of-< ha hb h = subst₂ _<_ ha hb h

posix-len-≡-of : ∀ {a b x y : ℕ} → a ≡ x → b ≡ y → a ≡ b → x ≡ y
posix-len-≡-of ha hb eq = trans (sym ha) (trans eq hb)

posix-left-len : ∀ {l s : RE} {loc : ℕ} {x : U l} →
  length (proj₁ (flat (LeftU {l} {s} {loc} x))) ≡ length (proj₁ (flat x))
posix-left-len {l = l} {s = s} {loc = loc} {x = x} =
  StarBound.flat-LeftU-len {l = l} {s = s} {loc = loc} {u = x}

posix-right-len : ∀ {l s : RE} {loc : ℕ} {x : U s} →
  length (proj₁ (flat (RightU {l} {s} {loc} x))) ≡ length (proj₁ (flat x))
posix-right-len {l = l} {s = s} {loc = loc} {x = x} =
  StarBound.flat-RightU-len {l = l} {s = s} {loc = loc} {u = x}

posix-left-of-> : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  l ⊢ x >ᵖ y → (l + s ` loc) ⊢ LeftU x >ᵖ LeftU y
posix-left-of-> {l = l} {s = s} {loc = loc} {x = x} {y = y}
  (PosixOrder.len-> h) =
  PosixOrder.len-> (subst₂ _>_ (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = x})) (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = y})) h)
posix-left-of-> {l = l} {s = s} {loc = loc} {x = x} {y = y}
  (PosixOrder.len-≡ eq d) =
  PosixOrder.len-≡
    (trans (posix-left-len {l = l} {s = s} {loc = loc} {x = x}) (trans eq (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = y}))))
    (PosixOrder.choice-ll (PosixOrder.len-≡ eq d))

posix-right-of-> : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  s ⊢ x >ᵖ y → (l + s ` loc) ⊢ RightU x >ᵖ RightU y
posix-right-of-> {l = l} {s = s} {loc = loc} {x = x} {y = y}
  (PosixOrder.len-> h) =
  PosixOrder.len-> (subst₂ _>_ (sym (posix-right-len {l = l} {s = s} {loc = loc} {x = x})) (sym (posix-right-len {l = l} {s = s} {loc = loc} {x = y})) h)
posix-right-of-> {l = l} {s = s} {loc = loc} {x = x} {y = y}
  (PosixOrder.len-≡ eq d) =
  PosixOrder.len-≡
    (trans (posix-right-len {l = l} {s = s} {loc = loc} {x = x}) (trans eq (sym (posix-right-len {l = l} {s = s} {loc = loc} {x = y}))))
    (PosixOrder.choice-rr (PosixOrder.len-≡ eq d))

posix-choice-left-right : ∀ {l s : RE} {loc : ℕ} {x : U l} {y : U s} →
  PosixTri (l + s ` loc) (LeftU x) (RightU y)
posix-choice-left-right {l = l} {s = s} {loc = loc} {x = x} {y = y} =
  posix-choice-left-right-go
    (length (proj₁ (flat (LeftU {l} {s} {loc} x))))
    (length (proj₁ (flat (RightU {l} {s} {loc} y)))) refl refl
  where
    posix-choice-left-right-go : (a b : ℕ) →
      a ≡ length (proj₁ (flat (LeftU {l} {s} {loc} x))) →
      b ≡ length (proj₁ (flat (RightU {l} {s} {loc} y))) →
      PosixTri (l + s ` loc) (LeftU x) (RightU y)
    posix-choice-left-right-go a b ha hb with tri a b
    ... | inj₁ h = posix-lt (PosixOrder.len-> (posix-len->-of-< ha hb h))
    ... | inj₂ (inj₁ eq) = posix-gt (PosixOrder.len-≡ (posix-len-≡-of ha hb eq) PosixOrder.choice-lr)
    ... | inj₂ (inj₂ h) = posix-gt (PosixOrder.len-> (posix-len->-of-< hb ha h))

posix-choice-right-left : ∀ {l s : RE} {loc : ℕ} {x : U s} {y : U l} →
  PosixTri (l + s ` loc) (RightU x) (LeftU y)
posix-choice-right-left {l = l} {s = s} {loc = loc} {x = x} {y = y} =
  posix-choice-right-left-go
    (length (proj₁ (flat (RightU {l} {s} {loc} x))))
    (length (proj₁ (flat (LeftU {l} {s} {loc} y)))) refl refl
  where
    posix-choice-right-left-go : (a b : ℕ) →
      a ≡ length (proj₁ (flat (RightU {l} {s} {loc} x))) →
      b ≡ length (proj₁ (flat (LeftU {l} {s} {loc} y))) →
      PosixTri (l + s ` loc) (RightU x) (LeftU y)
    posix-choice-right-left-go a b ha hb with tri a b
    ... | inj₁ h = posix-lt (PosixOrder.len-> (posix-len->-of-< ha hb h))
    ... | inj₂ (inj₁ eq) = posix-lt (PosixOrder.len-≡
      (sym (posix-len-≡-of {a = a} {b = b}
        {x = length (proj₁ (flat (RightU {l} {s} {loc} x)))}
        {y = length (proj₁ (flat (LeftU {l} {s} {loc} y)))} ha hb eq))
      PosixOrder.choice-lr)
    ... | inj₂ (inj₂ h) = posix-gt (PosixOrder.len-> (posix-len->-of-< hb ha h))

mutual
  posix-tri : ∀ {r : RE} (u v : U r) → PosixTri r u v
  posix-tri {r = ε} EmptyU EmptyU = posix-eq refl
  posix-tri {r = $ c ` loc} (LetterU _) (LetterU _) = posix-eq refl
  posix-tri {r = l + s ` loc} (LeftU x) (LeftU y) with posix-tri x y
  ... | posix-gt d = posix-gt (posix-left-of-> d)
  ... | posix-lt d = posix-lt (posix-left-of-> d)
  ... | posix-eq e = posix-eq (cong LeftU e)
  posix-tri {r = l + s ` loc} (RightU x) (RightU y) with posix-tri x y
  ... | posix-gt d = posix-gt (posix-right-of-> d)
  ... | posix-lt d = posix-lt (posix-right-of-> d)
  ... | posix-eq e = posix-eq (cong RightU e)
  posix-tri {r = l + s ` loc} (LeftU x) (RightU y) = posix-choice-left-right
  posix-tri {r = l + s ` loc} (RightU x) (LeftU y) = posix-choice-right-left
  posix-tri {r = l ● s ` loc} (PairU x z) (PairU y w) =
    posix-pair-go
      (length (proj₁ (flat (PairU {l} {s} {loc} x z))))
      (length (proj₁ (flat (PairU {l} {s} {loc} y w))))
      x z y w refl refl
    where
      posix-pair-go : (a b : ℕ) →
        (x : U l) (z : U s) (y : U l) (w : U s) →
        a ≡ length (proj₁ (flat (PairU {l} {s} {loc} x z))) →
        b ≡ length (proj₁ (flat (PairU {l} {s} {loc} y w))) →
        PosixTri (l ● s ` loc) (PairU x z) (PairU y w)
      posix-pair-go a b x z y w ha hb with tri a b
      ... | inj₁ h = posix-lt (PosixOrder.len->
        (posix-len->-of-< {a = a} {b = b}
          {x = length (proj₁ (flat (PairU {l} {s} {loc} x z)))}
          {y = length (proj₁ (flat (PairU {l} {s} {loc} y w)))} ha hb h))
      ... | inj₂ (inj₂ h) = posix-gt (PosixOrder.len->
        (posix-len->-of-< {a = b} {b = a}
          {x = length (proj₁ (flat (PairU {l} {s} {loc} y w)))}
          {y = length (proj₁ (flat (PairU {l} {s} {loc} x z)))} hb ha h))
      ... | inj₂ (inj₁ eq) = posix-pair-equal {x = x} {y = y} {z = z} {w = w}
        (posix-len-≡-of ha hb eq)
  posix-tri {r = m * nε ` loc} (ListU xs) (ListU ys) =
    posix-star-go
      (length (proj₁ (flat (ListU {m} {nε} {loc} xs))))
      (length (proj₁ (flat (ListU {m} {nε} {loc} ys))))
      xs ys refl refl
    where
      posix-star-go : (a b : ℕ) →
        (xs : List (U m)) (ys : List (U m)) →
        a ≡ length (proj₁ (flat (ListU {m} {nε} {loc} xs))) →
        b ≡ length (proj₁ (flat (ListU {m} {nε} {loc} ys))) →
        PosixTri (m * nε ` loc) (ListU xs) (ListU ys)
      posix-star-go a b xs ys ha hb with tri a b
      ... | inj₁ h = posix-lt (PosixOrder.len-> (posix-len->-of-< ha hb h))
      ... | inj₂ (inj₂ h) = posix-gt (PosixOrder.len-> (posix-len->-of-< hb ha h))
      ... | inj₂ (inj₁ eq) = posix-list-equal {m = m} {nε = nε} {loc = loc} {xs = xs} {ys = ys} (posix-len-≡-of ha hb eq)

  posix-pair-equal : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z w : U s}
    → length (proj₁ (flat (PairU {l} {s} {loc} x z)))
      ≡ length (proj₁ (flat (PairU {l} {s} {loc} y w)))
    → PosixTri (l ● s ` loc) (PairU x z) (PairU y w)
  posix-pair-equal {l = l} {s = s} {loc = loc} {x = x} {y = y} {z = z} {w = w}
    eq with posix-tri x y
  ... | posix-gt d = posix-gt (PosixOrder.len-≡ eq (PosixOrder.seq₁ d))
  ... | posix-lt d = posix-lt (PosixOrder.len-≡ (sym eq) (PosixOrder.seq₁ d))
  ... | posix-eq e with posix-tri z w
  ...   | posix-gt d = posix-gt (PosixOrder.len-≡ eq (PosixOrder.seq₂ e d))
  ...   | posix-lt d = posix-lt (PosixOrder.len-≡ (sym eq) (PosixOrder.seq₂ (sym e) d))
  ...   | posix-eq e₂ = posix-eq (cong₂ PairU e e₂)

  posix-list-equal : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
    {xs ys : List (U m)}
    → length (proj₁ (flat (ListU {m} {nε} {loc} xs)))
      ≡ length (proj₁ (flat (ListU {m} {nε} {loc} ys)))
    → PosixTri (m * nε ` loc) (ListU xs) (ListU ys)
  posix-list-equal {m = m} {nε = nε} {loc = loc} {xs = []} {ys = []} eq =
    posix-eq refl
  posix-list-equal {m = m} {nε = nε} {loc = loc} {xs = []} {ys = y ∷ ys} eq =
    posix-lt (PosixOrder.len-≡ (sym eq) PosixOrder.star-cons-nil)
  posix-list-equal {m = m} {nε = nε} {loc = loc} {xs = x ∷ xs} {ys = []} eq =
    posix-gt (PosixOrder.len-≡ eq PosixOrder.star-cons-nil)
  posix-list-equal {m = m} {nε = nε} {loc = loc}
    {xs = x ∷ xs} {ys = y ∷ ys} eq with posix-tri x y
  ... | posix-gt d = posix-gt (PosixOrder.len-≡ eq (PosixOrder.star-head d))
  ... | posix-lt d = posix-lt (PosixOrder.len-≡ (sym eq) (PosixOrder.star-head d))
  ... | posix-eq e = posix-list-tail-equal {m = m} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} e eq

  posix-list-tail-equal : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
    {x y : U m} {xs ys : List (U m)}
    → x ≡ y
    → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))))
      ≡ length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
    → PosixTri (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  posix-list-tail-equal {m = m} {nε = nε} {loc = loc}
    {x = x} {y = y} {xs = xs} {ys = ys} e eq with posix-list-tri xs ys
  ... | posix-gt d = posix-gt (PosixOrder.len-≡ eq (PosixOrder.star-tail e d))
  ... | posix-lt d = posix-lt (PosixOrder.len-≡ (sym eq) (PosixOrder.star-tail (sym e) d))
  ... | posix-eq e₂ = posix-eq (cong ListU (cong₂ _∷_ e (cong unListU e₂)))

  posix-list-tri : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
    (xs ys : List (U m)) → PosixTri (m * nε ` loc) (ListU xs) (ListU ys)
  posix-list-tri {m = m} {nε = nε} {loc = loc} xs ys =
    posix-list-go
      (length (proj₁ (flat (ListU {m} {nε} {loc} xs))))
      (length (proj₁ (flat (ListU {m} {nε} {loc} ys))))
      xs ys refl refl
    where
      posix-list-go : (a b : ℕ) →
        (xs : List (U m)) (ys : List (U m)) →
        a ≡ length (proj₁ (flat (ListU {m} {nε} {loc} xs))) →
        b ≡ length (proj₁ (flat (ListU {m} {nε} {loc} ys))) →
        PosixTri (m * nε ` loc) (ListU xs) (ListU ys)
      posix-list-go a b xs ys ha hb with tri a b
      ... | inj₁ h = posix-lt (PosixOrder.len-> (posix-len->-of-< ha hb h))
      ... | inj₂ (inj₂ h) = posix-gt (PosixOrder.len-> (posix-len->-of-< hb ha h))
      ... | inj₂ (inj₁ eq) = posix-list-equal {m = m} {nε = nε} {loc = loc} {xs = xs} {ys = ys} (posix-len-≡-of ha hb eq)


data ReverseMismatch (r : RE) (u v : U r) : Set where
  greedy-first : (r ⊢ u >ᵍ v) → (r ⊢ v >ᵖ u) → ReverseMismatch r u v
  posix-first : (r ⊢ u >ᵖ v) → (r ⊢ v >ᵍ u) → ReverseMismatch r u v

greedy-tri : ∀ {r : RE} (u v : U r) →
  (r ⊢ u >ᵍ v) ⊎ (r ⊢ v >ᵍ u) ⊎ (u ≡ v)
greedy-tri u v = GreedyMax.≽-to-⊎ (GreedyMax.>-trichotomy _ u v)

reverse-of-posix : ∀ {r : RE} {u v : U r}
  → (r ⊢ u >ᵍ v) → ¬ (r ⊢ u >ᵖ v) → PosixTri r u v → ReverseMismatch r u v
reverse-of-posix dg ndp t with t
... | posix-gt dp = ⊥-elim (ndp dp)
... | posix-lt dp = greedy-first dg dp
... | posix-eq e = ⊥-elim (GreedyOrder.>→¬≡ dg e)

reverse-of-greedy : ∀ {r : RE} {u v : U r}
  → (r ⊢ u >ᵖ v) → ¬ (r ⊢ u >ᵍ v)
  → ((r ⊢ u >ᵍ v) ⊎ (r ⊢ v >ᵍ u) ⊎ (u ≡ v)) → ReverseMismatch r u v
reverse-of-greedy dp ndg t with t
... | inj₁ dg = ⊥-elim (ndg dg)
... | inj₂ (inj₁ dg) = posix-first dp dg
... | inj₂ (inj₂ e) = ⊥-elim (PosixOrder.>→¬≡ dp e)

orderMismatch→reverse : ∀ {r : RE} {u v : U r} →
  OrderMismatch r u v → ReverseMismatch r u v
orderMismatch→reverse (inj₁ (dg , ndp)) =
  reverse-of-posix dg ndp (posix-tri _ _)
orderMismatch→reverse (inj₂ (dp , ndg)) =
  reverse-of-greedy dp ndg (greedy-tri _ _)

nonStable→orderDiverge : ∀ {r : RE} → NonStable r → RobustExamples.OrderDiverge r
nonStable→orderDiverge {r} (u , v , eq , mm) with orderMismatch→reverse mm
... | greedy-first dg dp = u , v , eq , dg , dp
... | posix-first dp dg = v , u , sym eq , dg , dp

stable→¬orderDiverge : ∀ {r : RE} → Stable r → ¬ RobustExamples.OrderDiverge r
stable→¬orderDiverge st od = stable→¬nonStable st (orderDiverge→nonStable od)

¬orderDiverge→stable : ∀ {r : RE} → ¬ RobustExamples.OrderDiverge r → Stable r
¬orderDiverge→stable ¬od = ¬nonStable→stable (λ ns → ¬od (nonStable→orderDiverge ns))

reverse→orderMismatch : ∀ {r : RE} {u v : U r} →
  ReverseMismatch r u v → OrderMismatch r u v
reverse→orderMismatch (greedy-first dg dp) =
  inj₁ (dg , λ dp′ → PosixOrder.>-asym dp dp′)
reverse→orderMismatch (posix-first dp dg) =
  inj₂ (dp , λ dg′ → GreedyOrder.u>v→¬v>u dg dg′)

reverseMismatch? : ∀ (r : RE) (u v : U r) → Dec (ReverseMismatch r u v)
reverseMismatch? r u v with orderMismatch? r u v
... | yes mm = yes (orderMismatch→reverse mm)
... | no ¬mm = no (λ rm → ¬mm (reverse→orderMismatch rm))

```

```agda
-- A continuation-aware mismatch.  The two trees of r are completed by
-- trees of t so that their flattened words become equal.
Bad : (r t : RE) → Set
Bad r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat u) ++ proj₁ (flat z) ≡
     proj₁ (flat v) ++ proj₁ (flat w)) × OrderMismatch r u v

-- Keeping the two `r`-trees fixed, replace only the `t`-completions
-- by a bounded pair.  The order and length evidence on `u` and `v`
-- is unchanged.
BoundedBadFixed : (r t : RE) (u v : U r) → ℕ → Set
BoundedBadFixed r t u v n = Σ (U t) λ z → Σ (U t) λ w →
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) × OrderMismatch r u v ×
  length (proj₁ (flat u) ++ proj₁ (flat z)) ≤ n ×
  length (proj₁ (flat v) ++ proj₁ (flat w)) ≤ n

badBound-fixed : (r t : RE) (u v : U r) (z w : U t) →
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) →
  OrderMismatch r u v →
  Σ ℕ λ n → BoundedBadFixed r t u v n
badBound-fixed r t u v z w eq mm =
  let x = proj₁ (flat u)
      y = proj₁ (flat v)
      wc = proj₁ (flat z) , proj₁ (flat w) ,
           proj₂ (flat z) , proj₂ (flat w) , eq
      n , boundF = FixedCompletion.boundedWordCompletion x y t
      bounded = boundF wc
      p , q , hp , hq , hEq , leP , leQ = bounded
      z' = ParseTree.unflat hp
      w' = ParseTree.unflat hq
      hz = cong proj₁ (ParseTree.flat∘unflat hp)
      hw = cong proj₁ (ParseTree.flat∘unflat hq)
      hEq' = trans (cong (λ q₀ → x ++ q₀) hz)
        (trans hEq (cong (λ q₀ → y ++ q₀) (sym hw)))
      le1 = subst (λ k → length k ≤ n)
        (cong (λ q₀ → x ++ q₀) (sym hz)) leP
      le2 = subst (λ k → length k ≤ n)
        (cong (λ q₀ → y ++ q₀) (sym hw)) leQ
  in n , z' , w' , hEq' , mm , le1 , le2

nonStable→bad-ε : ∀ {r : RE} → NonStable r → Bad r ε
nonStable→bad-ε (u , v , eq , mm) =
  u , v , EmptyU , EmptyU ,
    (cong (λ q → q ++ []) eq , mm)

bad-ε→nonStable : ∀ {r : RE} → Bad r ε → NonStable r
bad-ε→nonStable (u , v , EmptyU , EmptyU , h , mm) =
  u , v ,
    (trans (sym (++-identityʳ (proj₁ (flat u))))
      (trans h (sym (++-identityʳ (proj₁ (flat v))))) , mm)

-- Finite enumeration of Bad for star-free regexes.  A quadruple contains
-- the two trees of r and the two completion trees of t.
Quad : (r t : RE) → Set
Quad r t = U r × U r × U t × U t

quadBad : (r t : RE) → Quad r t → Set
quadBad r t (u , v , z , w) =
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) × OrderMismatch r u v

quads : (r : RE) → (sf : StarFree r) →
  (t : RE) → (st : StarFree t) → List (Quad r t)
quads r sf t st =
  List.concatMap
    (λ p → List.map (λ q → (proj₁ p , proj₂ p , proj₁ q , proj₂ q))
      (MinGap.allPairs (MinGap.allTrees t st)))
    (MinGap.allPairs (MinGap.allTrees r sf))

quadBad? : (r t : RE) → (q : Quad r t) → Dec (quadBad r t q)
quadBad? r t (u , v , z , w) =
  and? (word-≟ (proj₁ (flat u) ++ proj₁ (flat z))
              (proj₁ (flat v) ++ proj₁ (flat w)))
    (orderMismatch? r u v)

quad-member : ∀ {r t : RE} {sf : StarFree r} {st : StarFree t}
  {u v : U r} {z w : U t} →
  MinGap._∈l_ u (MinGap.allTrees r sf) →
  MinGap._∈l_ v (MinGap.allTrees r sf) →
  MinGap._∈l_ z (MinGap.allTrees t st) →
  MinGap._∈l_ w (MinGap.allTrees t st) →
  Any (_≡_ (u , v , z , w)) (quads r sf t st)
quad-member {r} {t} {sf} {st} {u} {v} {z} {w} hu hv hz hw =
  let puv = ∈l→Any (MinGap.allPairs∈ (MinGap.allTrees r sf) hu hv)
      pzw = ∈l→Any (MinGap.allPairs∈ (MinGap.allTrees t st) hz hw)
      mapped = Finite.∈-map pzw
  in Finite.∈-concatMap puv mapped

badStarFree-sound : ∀ {r t : RE} {sf : StarFree r} {st : StarFree t} →
  ExistsIn (quadBad r t) (quads r sf t st) → Bad r t
badStarFree-sound ((u , v , z , w) , _ , (eq , mm)) =
  u , v , z , w , eq , mm

badStarFree-complete : ∀ {r t : RE} {sf : StarFree r} {st : StarFree t} →
  Bad r t → ExistsIn (quadBad r t) (quads r sf t st)
badStarFree-complete {r} {t} {sf} {st} (u , v , z , w , eq , mm) =
  (u , v , z , w) ,
    quad-member (MinGap.allTrees∈ r sf u) (MinGap.allTrees∈ r sf v)
      (MinGap.allTrees∈ t st z) (MinGap.allTrees∈ t st w) , eq , mm

badStarFree? : (r : RE) → (sf : StarFree r) →
  (t : RE) → (st : StarFree t) → Dec (Bad r t)
badStarFree? r sf t st with exists? (quadBad r t) (quadBad? r t) (quads r sf t st)
... | yes q = yes (badStarFree-sound q)
... | no ¬e = no (λ b → ¬e (badStarFree-complete b))

-- A finite length-driven example.  The root mismatch comes from POSIX's
-- top-level len-> rule, not from either child.  Thus a decomposition of
-- Bad (l ● s) t using only Bad l (s ● t) and Bad s t is incomplete.
badExample-b1 : RE
badExample-b1 = $ 'b' ` 1
badExample-b2 : RE
badExample-b2 = $ 'b' ` 2
badExample-bb : RE
badExample-bb = badExample-b1 ● badExample-b2 ` 3
badExample-l : RE
badExample-l = badExample-b1 + badExample-b2 ` 4
badExample-s : RE
badExample-s = badExample-bb + badExample-b1 ` 5
badExample-t : RE
badExample-t = ε + badExample-b1 ` 6
badExample-r : RE
badExample-r = badExample-l ● badExample-s ` 7
badExample-sct : RE
badExample-sct = badExample-s ● badExample-t ` 8

badExample-sf-b1 : StarFree badExample-b1
badExample-sf-b1 = Decide.sf-$
badExample-sf-b2 : StarFree badExample-b2
badExample-sf-b2 = Decide.sf-$
badExample-sf-bb : StarFree badExample-bb
badExample-sf-bb = Decide.sf-● badExample-sf-b1 badExample-sf-b2
badExample-sf-l : StarFree badExample-l
badExample-sf-l = Decide.sf-+ badExample-sf-b1 badExample-sf-b2
badExample-sf-s : StarFree badExample-s
badExample-sf-s = Decide.sf-+ badExample-sf-bb badExample-sf-b1
badExample-sf-t : StarFree badExample-t
badExample-sf-t = Decide.sf-+ Decide.sf-ε badExample-sf-b1
badExample-sf-r : StarFree badExample-r
badExample-sf-r = Decide.sf-● badExample-sf-l badExample-sf-s
badExample-sf-sct : StarFree badExample-sct
badExample-sf-sct = Decide.sf-● badExample-sf-s badExample-sf-t

badExample-x : U badExample-l
badExample-x = RightU (LetterU 'b')
badExample-y : U badExample-l
badExample-y = LeftU (LetterU 'b')
badExample-z : U badExample-s
badExample-z = LeftU (PairU (LetterU 'b') (LetterU 'b'))
badExample-w : U badExample-s
badExample-w = RightU (LetterU 'b')
badExample-z' : U badExample-t
badExample-z' = LeftU EmptyU
badExample-w' : U badExample-t
badExample-w' = RightU (LetterU 'b')
badExample-u : U badExample-r
badExample-u = PairU badExample-x badExample-z
badExample-v : U badExample-r
badExample-v = PairU badExample-y badExample-w

badExample-no-greedy-root : ¬ (badExample-r ⊢ badExample-u >ᵍ badExample-v)
badExample-no-greedy-root (GreedyOrder.sub (GreedyOrder.seq₁ d)) = no-ᵍ-rl d
badExample-no-greedy-root (GreedyOrder.sub (GreedyOrder.seq₂ e _)) =
  ParseTree.RightU≢LeftU _ _ e

badExample-root-mm : OrderMismatch badExample-r badExample-u badExample-v
badExample-root-mm = inj₂
  (PosixOrder.len-> (s≤s (s≤s (s≤s z≤n))) , badExample-no-greedy-root)

badExample-root-word : proj₁ (flat badExample-u) ++ proj₁ (flat badExample-z') ≡
  proj₁ (flat badExample-v) ++ proj₁ (flat badExample-w')
badExample-root-word = refl

badExample-witness : Bad badExample-r badExample-t
badExample-witness =
  badExample-u , badExample-v , badExample-z' , badExample-w' ,
    badExample-root-word , badExample-root-mm

test-bad-root : isYes
  (badStarFree? badExample-r badExample-sf-r badExample-t badExample-sf-t) ≡ true
test-bad-root = refl

test-no-left : isNo
  (badStarFree? badExample-l badExample-sf-l badExample-sct badExample-sf-sct) ≡ true
test-no-left = refl

test-no-right : isNo
  (badStarFree? badExample-s badExample-sf-s badExample-t badExample-sf-t) ≡ true
test-no-right = refl

no-of-isNo : ∀ {A : Set} {d : Dec A} → isNo d ≡ true → ¬ A
no-of-isNo {d = no ¬a} _ = ¬a
no-of-isNo {d = yes a} ()

badExample-no-left : ¬ Bad badExample-l badExample-sct
badExample-no-left = no-of-isNo {A = Bad badExample-l badExample-sct}
  {d = badStarFree? badExample-l badExample-sf-l badExample-sct badExample-sf-sct}
  test-no-left

badExample-no-right : ¬ Bad badExample-s badExample-t
badExample-no-right = no-of-isNo {A = Bad badExample-s badExample-t}
  {d = badStarFree? badExample-s badExample-sf-s badExample-t badExample-sf-t}
  test-no-right

naive-concat-decompose-counterexample :
  ¬ ((Bad badExample-r badExample-t) →
     (Bad badExample-l badExample-sct ⊎ Bad badExample-s badExample-t))
naive-concat-decompose-counterexample f with f badExample-witness
... | inj₁ b = badExample-no-left b
... | inj₂ b = badExample-no-right b

-- The missing case is visible as an unequal-length root mismatch.
LengthBad : (r t : RE) → Set
LengthBad r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat u) ++ proj₁ (flat z) ≡
     proj₁ (flat v) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat u)) ≢ length (proj₁ (flat v))) ×
    OrderMismatch r u v

lengthBad-witness : LengthBad badExample-r badExample-t
lengthBad-witness =
  badExample-u , badExample-v , badExample-z' , badExample-w' ,
    badExample-root-word , (λ ()) , badExample-root-mm

lengthBad→bad : ∀ {r t : RE} → LengthBad r t → Bad r t
lengthBad→bad (u , v , z , w , eq , _ , mm) =
  u , v , z , w , eq , mm

-- Equal-length completion witnesses are the case needed at ε.  ShortBad
-- is the positive, unequal-length leaf: only a greedy derivation and a
-- strict length inequality remain, in either orientation.
EqualBad : (r t : RE) → Set
EqualBad r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat u) ++ proj₁ (flat z) ≡
     proj₁ (flat v) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat u)) ≡ length (proj₁ (flat v))) ×
    OrderMismatch r u v

ShortBad : (r t : RE) → Set
ShortBad r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat u) ++ proj₁ (flat z) ≡
     proj₁ (flat v) ++ proj₁ (flat w)) ×
    ((length (proj₁ (flat u)) < length (proj₁ (flat v)) ×
      (r ⊢ u >ᵍ v)) ⊎
     (length (proj₁ (flat v)) < length (proj₁ (flat u)) ×
      (r ⊢ v >ᵍ u)))

equalBad→bad : ∀ {r t : RE} → EqualBad r t → Bad r t
equalBad→bad (u , v , z , w , eq , _ , mm) = u , v , z , w , eq , mm

bad-split : ∀ {r t : RE} → Bad r t → LengthBad r t ⊎ EqualBad r t
bad-split {r} {t} (u , v , z , w , eq , mm) with tri
  (length (proj₁ (flat u))) (length (proj₁ (flat v)))
... | inj₁ h = inj₁ (u , v , z , w , eq , (λ e → <⇒≢ h e) , mm)
... | inj₂ (inj₁ e) = inj₂ (u , v , z , w , eq , e , mm)
... | inj₂ (inj₂ h) = inj₁
  (u , v , z , w , eq , (λ e → <⇒≢ h (sym e)) , mm)

lengthBad→shortBad : ∀ {r t : RE} → LengthBad r t → ShortBad r t
lengthBad→shortBad {r} {t} (u , v , z , w , eq , ne , mm) with tri
  (length (proj₁ (flat u))) (length (proj₁ (flat v)))
... | inj₂ (inj₁ e) = ⊥-elim (ne e)
... | inj₁ h with mm
...   | inj₁ (dg , _) = u , v , z , w , eq , inj₁ (h , dg)
...   | inj₂ (dp , _) = ⊥-elim (no-ᵖ-if-shorter h dp)
lengthBad→shortBad {r} {t} (u , v , z , w , eq , ne , mm)
    | inj₂ (inj₂ h) with mm
... | inj₁ (_ , ¬dp) = ⊥-elim (¬dp (Iso.pos-long-wins h))
... | inj₂ (_ , ¬dg) with greedy-tri v u
...   | inj₁ dvg = u , v , z , w , eq , inj₂ (h , dvg)
...   | inj₂ (inj₁ dug) = ⊥-elim (¬dg dug)
...   | inj₂ (inj₂ evu) = ⊥-elim
    (ne (cong (λ q → length (proj₁ (flat q))) (sym evu)))

shortBad→lengthBad : ∀ {r t : RE} → ShortBad r t → LengthBad r t
shortBad→lengthBad (u , v , z , w , eq , inj₁ (h , dg)) =
  u , v , z , w , eq , (λ e → <⇒≢ h e) , inj₁ (dg , no-ᵖ-if-shorter h)
shortBad→lengthBad (u , v , z , w , eq , inj₂ (h , dvg)) =
  u , v , z , w , eq , (λ e → <⇒≢ h (sym e)) ,
    inj₂ (Iso.pos-long-wins h , λ dug → GreedyOrder.u>v→¬v>u dvg dug)

-- If the two root words have equal length, a completed-word equality
-- already implies equality of the root words themselves.  This local
-- helper is kept separate from the later arithmetic development.
equalLengthCompletion-early : ∀ {A : Set} {x y a b : List A}
  → x ++ a ≡ y ++ b → length x ≡ length y → x ≡ y × a ≡ b
equalLengthCompletion-early {x = []} {y = []} eq _ = refl , eq
equalLengthCompletion-early {x = []} {y = _ ∷ _} _ () -- = ⊥-elim (λ { () }) -- rhs is not needed for absurd pattern
equalLengthCompletion-early {x = _ ∷ _} {y = []} _ () -- = ⊥-elim (λ { () }) -- rhs is not needed for absurd pattern  
equalLengthCompletion-early {x = c ∷ xs} {y = d ∷ ys} eq h
  with ListProperties.∷-injectiveˡ eq | ListProperties.∷-injectiveʳ eq
... | c≡d | eq' =
  let tail = equalLengthCompletion-early eq' (NatProperties.suc-injective h)
  in cong₂ _∷_ c≡d (proj₁ tail) , proj₂ tail

equalBad→nonStable : ∀ {r t : RE} → EqualBad r t → NonStable r
equalBad→nonStable {r} {t} (u , v , z , w , eq , hlen , mm) =
  u , v , proj₁ (equalLengthCompletion-early
    {x = proj₁ (flat u)} {y = proj₁ (flat v)}
    {a = proj₁ (flat z)} {b = proj₁ (flat w)} eq hlen) , mm

nonStable→equalBad : ∀ {r t : RE} → NonStable r → EqualBad r t
nonStable→equalBad {r} {t} (u , v , eq , mm) =
  u , v , StarBound.anyTree t , StarBound.anyTree t ,
    (cong (λ q → q ++ proj₁ (flat {s = t} (StarBound.anyTree t))) eq) ,
    (cong length eq) , mm

-- The continuation-aware Bad predicate is exactly the union of its
-- strict-length leaf and an ordinary same-word stability failure.
bad-split-short-nonStable : ∀ {r t : RE} → Bad r t → ShortBad r t ⊎ NonStable r
bad-split-short-nonStable {r} {t} b with bad-split b
... | inj₁ lb = inj₁ (lengthBad→shortBad lb)
... | inj₂ eb = inj₂ (equalBad→nonStable eb)

short-nonStable→bad : ∀ {r t : RE} → ShortBad r t ⊎ NonStable r → Bad r t
short-nonStable→bad {r} {t} (inj₁ b) = lengthBad→bad (shortBad→lengthBad b)
short-nonStable→bad {r} {t} (inj₂ ns) = equalBad→bad (nonStable→equalBad ns)

choice-ll-order-len : ∀ {l s : RE} {loc : ℕ} {x y : U l}
  → length (proj₁ (flat x)) ≡ length (proj₁ (flat y))
  → OrderMismatch (l + s ` loc) (LeftU x) (LeftU y) → OrderMismatch l x y
choice-ll-order-len {l} {s} {loc} {x} {y} hlen (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (choice-ll-ᵍ dᵍ , λ dTailᵖ → ¬dᵖ
    (PosixOrder.len-≡ hlen (PosixOrder.choice-ll dTailᵖ)))
  where
    choice-ll-ᵍ : (l + s ` loc) ⊢ LeftU x >ᵍ LeftU y → l ⊢ x >ᵍ y
    choice-ll-ᵍ (GreedyOrder.sub (GreedyOrder.choice-ll d)) = d
choice-ll-order-len {l} {s} {loc} {x} {y} hlen (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-ll-ᵖ hlen dᵖ ,
    λ dTailᵍ → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-ll dTailᵍ)))
  where
    choice-ll-ᵖ : length (proj₁ (flat x)) ≡ length (proj₁ (flat y)) →
      (l + s ` loc) ⊢ LeftU x >ᵖ LeftU y → l ⊢ x >ᵖ y
    choice-ll-ᵖ lenEq (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
    choice-ll-ᵖ _ (PosixOrder.len-≡ _ (PosixOrder.choice-ll d)) = d

choice-rr-order-len : ∀ {l s : RE} {loc : ℕ} {x y : U s}
  → length (proj₁ (flat x)) ≡ length (proj₁ (flat y))
  → OrderMismatch (l + s ` loc) (RightU x) (RightU y) → OrderMismatch s x y
choice-rr-order-len {l} {s} {loc} {x} {y} hlen (inj₁ (dᵍ , ¬dᵖ)) =
  inj₁ (choice-rr-ᵍ dᵍ , λ dTailᵖ → ¬dᵖ
    (PosixOrder.len-≡ hlen (PosixOrder.choice-rr dTailᵖ)))
  where
    choice-rr-ᵍ : (l + s ` loc) ⊢ RightU x >ᵍ RightU y → s ⊢ x >ᵍ y
    choice-rr-ᵍ (GreedyOrder.sub (GreedyOrder.choice-rr d)) = d
choice-rr-order-len {l} {s} {loc} {x} {y} hlen (inj₂ (dᵖ , ¬dᵍ)) =
  inj₂ (choice-rr-ᵖ hlen dᵖ ,
    λ dTailᵍ → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-rr dTailᵍ)))
  where
    choice-rr-ᵖ : length (proj₁ (flat x)) ≡ length (proj₁ (flat y)) →
      (l + s ` loc) ⊢ RightU x >ᵖ RightU y → s ⊢ x >ᵖ y
    choice-rr-ᵖ lenEq (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym lenEq))
    choice-rr-ᵖ _ (PosixOrder.len-≡ _ (PosixOrder.choice-rr d)) = d

equalBad-choice : ∀ {l s t : RE} {loc : ℕ} →
  EqualBad (l + s ` loc) t → EqualBad l t ⊎ EqualBad s t
equalBad-choice (LeftU x , LeftU y , z , w , eq , hlen , mm) =
  inj₁ (x , y , z , w , eq , hlen , choice-ll-order-len hlen mm)
equalBad-choice (RightU x , RightU y , z , w , eq , hlen , mm) =
  inj₂ (x , y , z , w , eq , hlen , choice-rr-order-len hlen mm)
equalBad-choice (LeftU x , RightU y , z , w , eq , hlen , inj₁ (_ , ¬dp)) =
  ⊥-elim (¬dp (PosixOrder.len-≡ hlen PosixOrder.choice-lr))
equalBad-choice (LeftU x , RightU y , z , w , eq , hlen , inj₂ (_ , ¬dg)) =
  ⊥-elim (¬dg (GreedyOrder.sub GreedyOrder.choice-lr))
equalBad-choice (RightU x , LeftU y , z , w , eq , hlen , inj₁ (dg , _)) =
  ⊥-elim (no-ᵍ-rl dg)
equalBad-choice (RightU x , LeftU y , z , w , eq , hlen , inj₂ (dp , _)) =
  ⊥-elim (no-ᵖ-RL hlen dp)

pair-completion-word : ∀ {x y a b p q : List Char} →
  (x ++ a) ++ p ≡ (y ++ b) ++ q → x ++ (a ++ p) ≡ y ++ (b ++ q)
pair-completion-word {x} {y} {a} {b} {p} {q} eq =
  trans (sym (++-assoc x a p)) (trans eq (++-assoc y b q))

pair-cancel-word : ∀ {x y a b p q : List Char} →
  x ≡ y → (x ++ a) ++ p ≡ (y ++ b) ++ q → a ++ p ≡ b ++ q
pair-cancel-word {x} {a = a} {b} {p} {q} refl eq =
  ++-cancelˡ x (a ++ p) (b ++ q)
    (trans (sym (++-assoc x a p)) (trans eq (++-assoc x b q)))

bad-pair-right-len : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z w : U s}
  → x ≡ y
  → length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
    length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → length (proj₁ (flat z)) ≡ length (proj₁ (flat w))
bad-pair-right-len {l} {s} {loc} {x} {z = z} {w = w} refl hlen =
  NatProperties.+-cancelˡ-≡ (length (proj₁ (flat x)))
    (length (proj₁ (flat z))) (length (proj₁ (flat w)))
    (trans (sym (StarBound.flat-PairU-len {l} {s} {loc} {x} {z}))
      (trans hlen (StarBound.flat-PairU-len {l} {s} {loc} {x} {w})))

bad-star-tail-len : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) ≡
    length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → length (proj₁ (flat (ListU {m} {nε} {loc} xs))) ≡
    length (proj₁ (flat (ListU {m} {nε} {loc} ys)))
bad-star-tail-len {m} {nε = nε} {loc} {x} {xs = xs} {ys = ys} refl hlen =
  trans (StarBound.len-ListU {m} {nε} {loc} xs)
    (trans
      (NatProperties.+-cancelˡ-≡ (length (proj₁ (flat x)))
        (StarBound.wlen xs) (StarBound.wlen ys)
        (trans (sym (StarBound.len-ListU {m} {nε} {loc} (x ∷ xs)))
          (trans hlen (StarBound.len-ListU {m} {nε} {loc} (x ∷ ys)))))
      (sym (StarBound.len-ListU {m} {nε} {loc} ys)))

bad-concat-left-word : ∀ {l s t : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {z' w' : U t} →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
  proj₁ (flat (PairU {l} {s} {loc} y w)) ++ proj₁ (flat w') →
  proj₁ (flat x) ++
    proj₁ (flat (PairU {s} {t} {loc} z z')) ≡
  proj₁ (flat y) ++
    proj₁ (flat (PairU {s} {t} {loc} w w'))
bad-concat-left-word {x = x} {y} {z} {w} {z'} {w'} eq
  with flat x | flat y | flat z | flat w | flat z' | flat w'
... | (wx , _) | (wy , _) | (wz , _) | (ww , _) | (wz' , _) | (ww' , _) =
  pair-completion-word {x = wx} {y = wy} {a = wz} {b = ww}
    {p = wz'} {q = ww'} eq

bad-concat-right-word : ∀ {l s t : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {z' w' : U t} →
  x ≡ y →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
  proj₁ (flat (PairU {l} {s} {loc} y w)) ++ proj₁ (flat w') →
  proj₁ (flat z) ++ proj₁ (flat z') ≡
  proj₁ (flat w) ++ proj₁ (flat w')
bad-concat-right-word {x = x} {z = z} {w} {z'} {w'} refl eq
  with flat x | flat z | flat w | flat z' | flat w'
... | (wx , _) | (wz , _) | (ww , _) | (wz' , _) | (ww' , _) =
  pair-cancel-word {x = wx} {y = wx} {a = wz} {b = ww}
    {p = wz'} {q = ww'} refl eq

bad-star-body-word : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z' w' : U t} →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z') ≡
  proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ++ proj₁ (flat w') →
  proj₁ (flat x) ++
    proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU xs) z')) ≡
  proj₁ (flat y) ++
    proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU ys) w'))
bad-star-body-word {m} {nε = nε} {loc} {x} {y} {xs} {ys} {z'} {w'} eq
  with flat x | flat y | flat (ListU {m} {nε} {loc} xs) |
       flat (ListU {m} {nε} {loc} ys) | flat z' | flat w'
... | (wx , _) | (wy , _) | (wxs , _) | (wys , _) | (wz' , _) | (ww' , _) =
  pair-completion-word {x = wx} {y = wy} {a = wxs} {b = wys}
    {p = wz'} {q = ww'} eq

bad-star-tail-word : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z' w' : U t} →
  x ≡ y →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z') ≡
  proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ++ proj₁ (flat w') →
  proj₁ (flat (ListU {m} {nε} {loc} xs)) ++ proj₁ (flat z') ≡
  proj₁ (flat (ListU {m} {nε} {loc} ys)) ++ proj₁ (flat w')
bad-star-tail-word {m} {nε = nε} {loc} {x} {xs = xs} {ys} {z'} {w'} refl eq
  with flat x | flat (ListU {m} {nε} {loc} xs) |
       flat (ListU {m} {nε} {loc} ys) | flat z' | flat w'
... | (wx , _) | (wxs , _) | (wys , _) | (wz' , _) | (ww' , _) =
  pair-cancel-word {x = wx} {y = wx} {a = wxs} {b = wys}
    {p = wz'} {q = ww'} refl eq

equalBad-concat : ∀ {l s t : RE} {loc : ℕ} →
  EqualBad (l ● s ` loc) t → Bad l (s ● t ` loc) ⊎ EqualBad s t
equalBad-concat {l} {s} {t} {loc}
    (PairU x z , PairU y w , z' , w' , eq , hlen ,
     inj₁ (GreedyOrder.sub (GreedyOrder.seq₁ d) , ¬dp)) =
  inj₁ (x , y , PairU {s} {t} {loc} z z' , PairU {s} {t} {loc} w w' ,
    bad-concat-left-word {l} {s} {t} {loc} eq ,
    inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.seq₁ p))))
equalBad-concat {l} {s} {t} {loc}
    (PairU x z , PairU y w , z' , w' , eq , hlen ,
     inj₁ (GreedyOrder.sub (GreedyOrder.seq₂ e d) , ¬dp)) =
  inj₂ (z , w , z' , w' , bad-concat-right-word {l} {s} {t} {loc} e eq ,
    bad-pair-right-len {l} {s} {loc} {x} {y} {z} {w} e hlen ,
    inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.seq₂ e p))))
equalBad-concat (PairU x z , PairU y w , z' , w' , eq , hlen ,
    inj₂ (PosixOrder.len-> h , _)) =
  ⊥-elim (<⇒≢ h (sym hlen))
equalBad-concat {l} {s} {t} {loc}
    (PairU x z , PairU y w , z' , w' , eq , hlen ,
     inj₂ (PosixOrder.len-≡ _ (PosixOrder.seq₁ d) , ¬dg)) =
  inj₁ (x , y , PairU {s} {t} {loc} z z' , PairU {s} {t} {loc} w w' ,
    bad-concat-left-word {l} {s} {t} {loc} eq ,
    inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.seq₁ g))))
equalBad-concat {l} {s} {t} {loc}
    (PairU x z , PairU y w , z' , w' , eq , hlen ,
     inj₂ (PosixOrder.len-≡ _ (PosixOrder.seq₂ e d) , ¬dg)) =
  inj₂ (z , w , z' , w' , bad-concat-right-word {l} {s} {t} {loc} e eq ,
    bad-pair-right-len {l} {s} {loc} {x} {y} {z} {w} e hlen ,
    inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.seq₂ e g))))

equalBad-star : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} →
  EqualBad (m * nε ` loc) t →
  Bad m ((m * nε ` loc) ● t ` loc) ⊎ EqualBad (m * nε ` loc) t
equalBad-star (ListU [] , ListU [] , z , w , eq , hlen , mm) =
  ⊥-elim (orderMismatch-irrefl mm)
equalBad-star {m} {nε = nε} {loc}
    (ListU [] , ListU (y ∷ ys) , z , w , eq , hlen , mm) =
  ⊥-elim (<⇒≢ (star-nil-cons-length {m} {nε} {loc} {y} {ys}) hlen)
equalBad-star {m} {nε = nε} {loc}
    (ListU (x ∷ xs) , ListU [] , z , w , eq , hlen , mm) =
  ⊥-elim (<⇒≢ (star-nil-cons-length {m} {nε} {loc} {x} {xs}) (sym hlen))
equalBad-star {m} {t} {nε} {loc}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eq , hlen ,
     inj₁ (GreedyOrder.sub (GreedyOrder.star-head d) , ¬dp)) =
  inj₁ (x , y , PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z' ,
    PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} ys) w' ,
    bad-star-body-word {m} {t} {nε} {loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z'} {w' = w'} eq ,
    inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.star-head p))))
equalBad-star {m} {t} {nε} {loc}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eq , hlen ,
     inj₁ (GreedyOrder.sub (GreedyOrder.star-tail e d) , ¬dp)) =
  inj₂ (ListU {m} {nε} {loc} xs , ListU {m} {nε} {loc} ys , z' , w' ,
    bad-star-tail-word {m} {t} {nε} {loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z'} {w' = w'} e eq ,
    bad-star-tail-len {m} {nε} {loc} {x} {y} {xs} {ys} e hlen ,
    inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.star-tail e p))))
equalBad-star (ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eq , hlen ,
    inj₂ (PosixOrder.len-> h , _)) =
  ⊥-elim (<⇒≢ h (sym hlen))
equalBad-star {m} {t} {nε} {loc}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eq , hlen ,
     inj₂ (PosixOrder.len-≡ _ (PosixOrder.star-head d) , ¬dg)) =
  inj₁ (x , y , PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z' ,
    PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} ys) w' ,
    bad-star-body-word {m} {t} {nε} {loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z'} {w' = w'} eq ,
    inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.star-head g))))
equalBad-star {m} {t} {nε} {loc}
    (ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eq , hlen ,
     inj₂ (PosixOrder.len-≡ _ (PosixOrder.star-tail e d) , ¬dg)) =
  inj₂ (ListU {m} {nε} {loc} xs , ListU {m} {nε} {loc} ys , z' , w' ,
    bad-star-tail-word {m} {t} {nε} {loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z'} {w' = w'} e eq ,
    bad-star-tail-len {m} {nε} {loc} {x} {y} {xs} {ys} e hlen ,
    inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.star-tail e g))))
```

The indexed list form makes each recursive call decrease the star witnesses,
so stripping equal heads is total even when `m` itself contains stars.

```agda
EqualBadLists : (m t : RE) → (nε : ε∉ m) → (loc : ℕ)
  → List (U m) → List (U m) → Set
EqualBadLists m t nε loc xs ys =
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat (ListU {m} {nε} {loc} xs)) ++ proj₁ (flat z) ≡
     proj₁ (flat (ListU {m} {nε} {loc} ys)) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) ≡
     length (proj₁ (flat (ListU {m} {nε} {loc} ys)))) ×
    OrderMismatch (m * nε ` loc) (ListU {m} {nε} {loc} xs)
      (ListU {m} {nε} {loc} ys)

equalBad-star-normalize-go : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  (xs ys : List (U m)) →
  EqualBadLists m t nε loc xs ys →
  Bad m ((m * nε ` loc) ● t ` loc)
equalBad-star-normalize-go {m} {t} {nε} {loc} [] []
  (z , w , eq , hlen , mm) =
  ⊥-elim (orderMismatch-irrefl mm)
equalBad-star-normalize-go {m} {t} {nε} {loc} []
  (y ∷ ys) (z , w , eq , hlen , mm) =
  ⊥-elim (<⇒≢ (star-nil-cons-length {m} {nε} {loc} {y} {ys}) hlen)
equalBad-star-normalize-go {m} {t} {nε} {loc}
  (x ∷ xs) [] (z , w , eq , hlen , mm) =
  ⊥-elim (<⇒≢ (star-nil-cons-length {m} {nε} {loc} {x} {xs}) (sym hlen))
equalBad-star-normalize-go {m} {t} {nε} {loc}
  (x ∷ xs) (y ∷ ys) (z , w , eq , hlen , mm)
  with mm
... | inj₁ (GreedyOrder.sub (GreedyOrder.star-head d) , ¬dp) =
  x , y , PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z ,
    PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} ys) w ,
    bad-star-body-word {m} {t} {nε} {loc}
      {x} {y} {xs} {ys} {z} {w} eq ,
    inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.star-head p)))
... | inj₁ (GreedyOrder.sub (GreedyOrder.star-tail e d) , ¬dp) =
  equalBad-star-normalize-go {m} {t} {nε} {loc} xs ys
    (z , w ,
     bad-star-tail-word {m} {t} {nε} {loc}
       {x} {y} {xs} {ys} {z} {w} e eq ,
     bad-star-tail-len {m} {nε} {loc} {x} {y} {xs} {ys} e hlen ,
     inj₁ (d , λ p → ¬dp (PosixOrder.len-≡ hlen (PosixOrder.star-tail e p))))
... | inj₂ (PosixOrder.len-> h , _) =
  ⊥-elim (<⇒≢ h (sym hlen))
... | inj₂ (PosixOrder.len-≡ _ (PosixOrder.star-head d) , ¬dg) =
  x , y , PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z ,
    PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} ys) w ,
    bad-star-body-word {m} {t} {nε} {loc}
      {x} {y} {xs} {ys} {z} {w} eq ,
    inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.star-head g)))
... | inj₂ (PosixOrder.len-≡ _ (PosixOrder.star-tail e d) , ¬dg) =
  equalBad-star-normalize-go {m} {t} {nε} {loc} xs ys
    (z , w ,
     bad-star-tail-word {m} {t} {nε} {loc}
       {x} {y} {xs} {ys} {z} {w} e eq ,
     bad-star-tail-len {m} {nε} {loc} {x} {y} {xs} {ys} e hlen ,
     inj₂ (d , λ g → ¬dg (GreedyOrder.sub (GreedyOrder.star-tail e g))))

equalBad-star-normalize : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} →
  EqualBad (m * nε ` loc) t →
  Bad m ((m * nε ` loc) ● t ` loc)
equalBad-star-normalize {m} {t} {nε} {loc}
  (ListU {m} {nε} {loc} xs , ListU {m} {nε} {loc} ys , z , w , eq , hlen , mm) =
  equalBad-star-normalize-go {m} {t} {nε} {loc} xs ys
    (z , w , eq , hlen , mm)
```

```agda
equalBad-choice-left : ∀ {l s t : RE} {loc : ℕ} →
  EqualBad l t → EqualBad (l + s ` loc) t
equalBad-choice-left {l} {s} {t} {loc} (x , y , z , w , eq , hlen , mm) =
  LeftU x , LeftU y , z , w , eq , hlen , choice-ll-lift mm

equalBad-choice-right : ∀ {l s t : RE} {loc : ℕ} →
  EqualBad s t → EqualBad (l + s ` loc) t
equalBad-choice-right {l} {s} {t} {loc} (x , y , z , w , eq , hlen , mm) =
  RightU x , RightU y , z , w , eq , hlen , choice-rr-lift mm

concat-tail-mismatch : ∀ {l s : RE} {loc : ℕ} {x : U l} {z w : U s}
  → length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
    length (proj₁ (flat (PairU {l} {s} {loc} x w)))
  → OrderMismatch s z w → OrderMismatch (l ● s ` loc) (PairU x z) (PairU x w)
concat-tail-mismatch {l} {s} {loc} {x} {z} {w} parentLen (inj₁ (dg , ndp)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.seq₂ refl dg) ,
    λ parentp → ndp (concat-tail-ᵖ refl parentLen parentp))
concat-tail-mismatch {l} {s} {loc} {x} {z} {w} parentLen (inj₂ (dp , ndg)) =
  inj₂ (PosixOrder.len-≡ parentLen (PosixOrder.seq₂ refl dp) ,
    λ parentg → ndg (concat-tail-ᵍ refl parentg))

equalBad-concat-tail : ∀ {l s t : RE} {loc : ℕ} (x : U l) →
  EqualBad s t → EqualBad (l ● s ` loc) t
equalBad-concat-tail {l} {s} {t} {loc} x
    (z , w , z' , w' , eq , hlen , mm) =
  PairU x z , PairU x w , z' , w' , word , parentLen , mm-tail
  where
    word = trans (++-assoc (proj₁ (flat x)) (proj₁ (flat z)) (proj₁ (flat z')))
      (trans (cong (λ q → proj₁ (flat x) ++ q) eq)
        (sym (++-assoc (proj₁ (flat x)) (proj₁ (flat w)) (proj₁ (flat w')))))
    parentLen = trans (StarBound.flat-PairU-len {l} {s} {loc} {x} {z})
      (trans (cong₂ Nat._+_ refl hlen)
        (sym (StarBound.flat-PairU-len {l} {s} {loc} {x} {w})))
    mm-tail = concat-tail-mismatch parentLen mm

star-tail-mismatch : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs ys : List (U m)}
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) ≡
    length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ ys))))
  → OrderMismatch (m * nε ` loc) (ListU xs) (ListU ys) →
    OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (x ∷ ys))
star-tail-mismatch {m} {nε = nε} {loc} {x} {xs} {ys} parentLen (inj₁ (dg , ndp)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.star-tail refl dg) ,
    λ parentp → ndp (star-tail-ᵖ refl parentLen parentp))
star-tail-mismatch {m} {nε = nε} {loc} {x} {xs} {ys} parentLen (inj₂ (dp , ndg)) =
  inj₂ (PosixOrder.len-≡ parentLen (PosixOrder.star-tail refl dp) ,
    λ parentg → ndg (star-tail-ᵍ refl parentg))

equalBad-star-tail : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} (x : U m) →
  EqualBad (m * nε ` loc) t → EqualBad (m * nε ` loc) t
equalBad-star-tail {m} {t} {nε} {loc} x
    (ListU xs , ListU ys , z' , w' , eq , hlen , mm) =
  ListU (x ∷ xs) , ListU (x ∷ ys) , z' , w' , word , parentLen , mm-tail
  where
    word = trans (++-assoc (proj₁ (flat x))
        (proj₁ (flat (ListU {m} {nε} {loc} xs))) (proj₁ (flat z')))
      (trans (cong (λ q → proj₁ (flat x) ++ q) eq)
        (sym (++-assoc (proj₁ (flat x))
          (proj₁ (flat (ListU {m} {nε} {loc} ys))) (proj₁ (flat w')))))
    tailWlen = trans (sym (StarBound.len-ListU {m} {nε} {loc} xs))
      (trans hlen (StarBound.len-ListU {m} {nε} {loc} ys))
    parentLen = trans (StarBound.len-ListU {m} {nε} {loc} (x ∷ xs))
      (trans (cong₂ Nat._+_ refl tailWlen)
        (sym (StarBound.len-ListU {m} {nε} {loc} (x ∷ ys))))
    mm-tail = star-tail-mismatch parentLen mm

concat-head-mismatch : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z w : U s}
  → length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
    length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → OrderMismatch l x y → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
concat-head-mismatch {l} {s} {loc} {x} {y} {z} {w} parentLen (inj₁ (dg , ndp)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.seq₁ dg) , no-parent-posix)
  where
    no-parent-posix : (l ● s ` loc) ⊢ PairU x z >ᵖ PairU y w → ⊥
    no-parent-posix (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym parentLen))
    no-parent-posix (PosixOrder.len-≡ _ (PosixOrder.seq₁ dp)) = ndp dp
    no-parent-posix (PosixOrder.len-≡ _ (PosixOrder.seq₂ e _)) =
      GreedyOrder.>→¬≡ dg e
concat-head-mismatch {l} {s} {loc} {x} {y} {z} {w} parentLen (inj₂ (dp , ndg)) =
  inj₂ (PosixOrder.len-≡ parentLen (PosixOrder.seq₁ dp) , no-parent-greedy)
  where
    no-parent-greedy : ¬ ((l ● s ` loc) ⊢ PairU x z >ᵍ PairU y w)
    no-parent-greedy (GreedyOrder.sub (GreedyOrder.seq₁ dg)) = ndg dg
    no-parent-greedy (GreedyOrder.sub (GreedyOrder.seq₂ e _)) =
      PosixOrder.>→¬≡ dp e

equalBad-concat-head : ∀ {l s t : RE} {loc : ℕ} {x y : U l}
  {z w : U s} {z' w' : U t}
  → length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
    length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → proj₁ (flat x) ++ proj₁ (flat (PairU {s} {t} {loc} z z')) ≡
    proj₁ (flat y) ++ proj₁ (flat (PairU {s} {t} {loc} w w'))
  → OrderMismatch l x y → EqualBad (l ● s ` loc) t
equalBad-concat-head {l} {s} {t} {loc} {x} {y} {z} {w} {z'} {w'}
    parentLen eq mm =
  PairU x z , PairU y w , z' , w' , word , parentLen , mm-head
  where
    word = trans (++-assoc (proj₁ (flat x)) (proj₁ (flat z)) (proj₁ (flat z')))
      (trans eq (sym (++-assoc (proj₁ (flat y)) (proj₁ (flat w)) (proj₁ (flat w')))))
    mm-head = concat-head-mismatch parentLen mm

star-head-mismatch : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) ≡
    length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → OrderMismatch m x y →
    OrderMismatch (m * nε ` loc) (ListU (x ∷ xs)) (ListU (y ∷ ys))
star-head-mismatch {m} {nε = nε} {loc} {x} {y} {xs} {ys} parentLen (inj₁ (dg , ndp)) =
  inj₁ (GreedyOrder.sub (GreedyOrder.star-head dg) , no-parent-posix)
  where
    no-parent-posix : (m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵖ ListU (y ∷ ys) → ⊥
    no-parent-posix (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym parentLen))
    no-parent-posix (PosixOrder.len-≡ _ (PosixOrder.star-head dp)) = ndp dp
    no-parent-posix (PosixOrder.len-≡ _ (PosixOrder.star-tail e _)) =
      GreedyOrder.>→¬≡ dg e
star-head-mismatch {m} {nε = nε} {loc} {x} {y} {xs} {ys} parentLen (inj₂ (dp , ndg)) =
  inj₂ (PosixOrder.len-≡ parentLen (PosixOrder.star-head dp) , no-parent-greedy)
  where
    no-parent-greedy : ¬ ((m * nε ` loc) ⊢ ListU (x ∷ xs) >ᵍ ListU (y ∷ ys))
    no-parent-greedy (GreedyOrder.sub (GreedyOrder.star-head dg)) = ndg dg
    no-parent-greedy (GreedyOrder.sub (GreedyOrder.star-tail e _)) =
      PosixOrder.>→¬≡ dp e

equalBad-star-head : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z' w' : U t}
  → length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) ≡
    length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
  → proj₁ (flat x) ++
      proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU xs) z')) ≡
    proj₁ (flat y) ++
      proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU ys) w'))
  → OrderMismatch m x y → EqualBad (m * nε ` loc) t
equalBad-star-head {m} {t} {nε} {loc} {x} {y} {xs} {ys} {z'} {w'}
    parentLen eq mm =
  ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , word , parentLen , mm-head
  where
    word = trans (++-assoc (proj₁ (flat x))
        (proj₁ (flat (ListU {m} {nε} {loc} xs))) (proj₁ (flat z')))
      (trans eq (sym (++-assoc (proj₁ (flat y))
        (proj₁ (flat (ListU {m} {nε} {loc} ys))) (proj₁ (flat w')))))
    mm-head = star-head-mismatch parentLen mm

bad-ε→equalBad : ∀ {r : RE} → Bad r ε → EqualBad r ε
bad-ε→equalBad (u , v , EmptyU , EmptyU , h , mm) =
  u , v , EmptyU , EmptyU , h ,
    (cong length (trans (sym (++-identityʳ (proj₁ (flat u))))
      (trans h (sym (++-identityʳ (proj₁ (flat v)))))) , mm)

nonStable→equalBad-ε : ∀ {r : RE} → NonStable r → EqualBad r ε
nonStable→equalBad-ε ns = bad-ε→equalBad (nonStable→bad-ε ns)

equalBad-ε→nonStable : ∀ {r : RE} → EqualBad r ε → NonStable r
equalBad-ε→nonStable eb = bad-ε→nonStable (equalBad→bad eb)

lengthBad-ε→⊥ : ∀ {r : RE} → LengthBad r ε → ⊥
lengthBad-ε→⊥ (u , v , EmptyU , EmptyU , h , ne , mm) =
  ne (cong length (trans (sym (++-identityʳ (proj₁ (flat u))))
    (trans h (sym (++-identityʳ (proj₁ (flat v)))))))

-- The remaining decision problem is exactly EqualBad r ε, not a
-- continuation-aware search with a possible LengthBad root.
stable-from-equalBad? : (∀ (r : RE) → Dec (EqualBad r ε)) →
  ∀ (r : RE) → Dec (Stable r)
stable-from-equalBad? decide r with decide r
... | yes eb = no (λ st → stable→¬nonStable st (equalBad-ε→nonStable eb))
... | no ¬eb = yes (¬nonStable→stable
    (λ ns → ¬eb (nonStable→equalBad-ε ns)))

-- Base cases and an independent finite oracle for star-free inputs.
quadEqualBad : (r t : RE) → Quad r t → Set
quadEqualBad r t (u , v , z , w) =
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) ×
  (length (proj₁ (flat u)) ≡ length (proj₁ (flat v))) ×
  OrderMismatch r u v

quadEqualBad? : (r t : RE) → (q : Quad r t) → Dec (quadEqualBad r t q)
quadEqualBad? r t (u , v , z , w) =
  and? (word-≟ (proj₁ (flat u) ++ proj₁ (flat z))
              (proj₁ (flat v) ++ proj₁ (flat w)))
    (and? (Nat._≟_ (length (proj₁ (flat u))) (length (proj₁ (flat v))))
      (orderMismatch? r u v))

equalBadStarFree-sound : ∀ {r t : RE} {sf : StarFree r} {st : StarFree t} →
  ExistsIn (quadEqualBad r t) (quads r sf t st) → EqualBad r t
equalBadStarFree-sound ((u , v , z , w) , _ , (eq , hlen , mm)) =
  u , v , z , w , eq , hlen , mm

equalBadStarFree-complete : ∀ {r t : RE} {sf : StarFree r} {st : StarFree t} →
  EqualBad r t → ExistsIn (quadEqualBad r t) (quads r sf t st)
equalBadStarFree-complete {r} {t} {sf} {st} (u , v , z , w , eq , hlen , mm) =
  (u , v , z , w) ,
    quad-member (MinGap.allTrees∈ r sf u) (MinGap.allTrees∈ r sf v)
      (MinGap.allTrees∈ t st z) (MinGap.allTrees∈ t st w) , eq , hlen , mm

equalBadStarFree? : (r : RE) → (sf : StarFree r) →
  (t : RE) → (st : StarFree t) → Dec (EqualBad r t)
equalBadStarFree? r sf t st with
  exists? (quadEqualBad r t) (quadEqualBad? r t) (quads r sf t st)
... | yes q = yes (equalBadStarFree-sound q)
... | no ¬e = no (λ b → ¬e (equalBadStarFree-complete b))

stableSfEqualBad? : (r : RE) → (sf : StarFree r) → Dec (Stable r)
stableSfEqualBad? r sf with equalBadStarFree? r sf ε Decide.sf-ε
... | yes eb = no (λ st → stable→¬nonStable st (equalBad-ε→nonStable eb))
... | no ¬eb = yes (¬nonStable→stable
    (λ ns → ¬eb (nonStable→equalBad-ε ns)))

test-aa-equalBad-new : isNo (equalBadStarFree? Iso.aa sf-aa ε Decide.sf-ε) ≡ true
test-aa-equalBad-new = refl

test-b+b-equalBad-new : isNo (equalBadStarFree? Iso.b+b sf-b+b ε Decide.sf-ε) ≡ true
test-b+b-equalBad-new = refl

test-aa-stable-new : isYes (stableSfEqualBad? Iso.aa sf-aa) ≡ true
test-aa-stable-new = refl

test-b+b-stable-new : isYes (stableSfEqualBad? Iso.b+b sf-b+b) ≡ true
test-b+b-stable-new = refl

test-robex-stable-new : isNo (stableSfEqualBad? RobustExamples.robex sf-robex) ≡ true
test-robex-stable-new = refl

equalBad-ε-base : ∀ {t : RE} → EqualBad ε t → ⊥
equalBad-ε-base (EmptyU , EmptyU , z , w , eq , hlen , mm) =
  orderMismatch-irrefl mm

equalBad-$-base : ∀ {c : Char} {loc : ℕ} {t : RE} →
  EqualBad ($ c ` loc) t → ⊥
equalBad-$-base (LetterU _ , LetterU _ , z , w , eq , hlen , mm) =
  orderMismatch-irrefl mm

```

```agda
-- Exact word-equality completion between two regexes.  The finite
-- residual-pair graph reconstructs bounded equal-word tree pairs.
module EqualCompletion (l s : RE) where

  State : Set
  State = RE × RE

  data Step : State → State → Set where
    cons : ∀ {p q p' q' : RE} {c : Char}
      → Any (_≡_ c) (Finite.charsOf l ++ Finite.charsOf s)
      → LStep p q p' q' c
      → Step (p , q) (p' , q')

  step-from? : (p q p' q' : RE) (cs : List Char) →
    Dec (Σ Char (λ c → Any (_≡_ c) cs × LStep p q p' q' c))
  step-from? p q p' q' [] = no (λ { (c , () , _) })
  step-from? p q p' q' (c ∷ cs) with LStep? p q p' q' c
  ... | yes lstepW = yes (c , here refl , lstepW)
  ... | no ¬lstepW with step-from? p q p' q' cs
  ...   | yes (c' , c'∈ , lstepW) = yes (c' , there c'∈ , lstepW)
  ...   | no ¬found = no λ
    { (c₁ , here eq , lstepW) → ¬lstepW (subst (λ d → LStep p q p' q' d) eq lstepW)
    ; (c₁ , there m , lstepW) → ¬found (c₁ , m , lstepW) }

  step? : (x y : State) → Dec (Step x y)
  step? (p , q) (p' , q') with step-from? p q p' q'
    (Finite.charsOf l ++ Finite.charsOf s)
  ... | no ¬step = no λ { (cons {c = c} c∈ lstepW) → ¬step (c , c∈ , lstepW) }
  ... | yes (c , c∈ , lstepW) = yes (cons c∈ lstepW)

  pairVertices : List State
  pairVertices = List.concatMap
    (λ p → List.map (λ q → (p , q)) (Supply s)) (Supply l)

  pair-membership : ∀ {p q : RE}
    → Any (_≡_ p) (Supply l) → Any (_≡_ q) (Supply s)
    → Any (_≡_ (p , q)) pairVertices
  pair-membership {p = p} {q = q} p∈ q∈ =
    Finite.∈-concatMap p∈ (Finite.∈-map q∈)

  vertices : List State
  vertices = pairVertices

  label : ∀ {x y} → Step x y → List Char
  label (cons {c = c} _ _) = c ∷ []

  label≤1 : ∀ {x y} (e : Step x y) → length (label e) ≤ 1
  label≤1 (cons _ _) = ≤-refl

  Accept : State → Set
  Accept (p , q) = RE.ε∈ p × RE.ε∈ q

  accept? : (y : State) → Dec (Accept y)
  accept? (p , q) with RE.ε∈? p | RE.ε∈? q
  ... | yes ep | yes eq = yes (ep , eq)
  ... | yes _ | no ¬eq = no (λ { (_ , eq) → ¬eq eq })
  ... | no ¬ep | _ = no (λ { (ep , _) → ¬ep ep })

  module PS = PathSearch pair-≟ Step step? vertices

  data CStep : RE → RE → RE → RE → Char → Set where
    cstep : ∀ {p q p' q' : RE} {c : Char}
      (z₁ : PDInstance p c) (z₂ : PDInstance q c)
      → AmbigCheck.pd-expr z₁ ≡ p' → AmbigCheck.pd-expr z₂ ≡ q'
      → CStep p q p' q' c

  cstep-of : ∀ {p q p' q' : RE} {c : Char}
    → LStep p q p' q' c → CStep p q p' q' c
  cstep-of {p} {q} {p'} {q'} {c} (lstep p∈ q∈) =
    let w₁ = nextL-complete p∈
        w₂ = nextL-complete q∈
    in cstep (MapWitness.value w₁) (MapWitness.value w₂)
         (MapWitness.equation w₁) (MapWitness.equation w₂)

  precompose-cstep : ∀ {p q p' q' final₁ final₂ : RE} {c : Char} {pref : List Char}
    → CStep p q p' q' c
    → ResidualPDI p' final₁ pref × ResidualPDI q' final₂ pref
    → ResidualPDI p final₁ (c ∷ pref) × ResidualPDI q final₂ (c ∷ pref)
  precompose-cstep {p = p} {q = q} {p' = p'} {q' = q'} {c = c} {pref = pref}
    (cstep (pdinstance {p₁} {p} {c} f₁ sound₁)
      (pdinstance {q₁} {q} {c} f₂ sound₂) eq₁ eq₂)
    (ih₁ , ih₂) =
    precompose-residual (pdinstance {p₁} {p} {c} f₁ sound₁) ih₁ eq₁ ,
    precompose-residual (pdinstance {q₁} {q} {c} f₂ sound₂) ih₂ eq₂

  pairPathPDI : ∀ {pair final : State}
    (p : PS.Path pair final) →
      ResidualPDI (proj₁ pair) (proj₁ final) (PS.pathWord label p) ×
      ResidualPDI (proj₂ pair) (proj₂ final) (PS.pathWord label p)
  pairPathPDI {pair} PS.p-nil =
    residual-pdi
      (PDI.pdinstance* {p = proj₁ pair} {r = proj₁ pair} {pref = []}
        (λ u → u) (λ _ → refl)) refl ,
    residual-pdi
      (PDI.pdinstance* {p = proj₂ pair} {r = proj₂ pair} {pref = []}
        (λ u → u) (λ _ → refl)) refl
  pairPathPDI {pair} (PS.p-cons (cons _ lstepW) rest) =
    precompose-cstep (cstep-of lstepW) (pairPathPDI rest)

  pairLPath : ∀ {p q : RE} {w : List Char}
    (h₁ : LPath p w) (h₂ : LPath q w)
    (hall : All (λ c → Any (_≡_ c) (Finite.charsOf l ++ Finite.charsOf s)) w) →
    PS.Path (p , q) (lend h₁ , lend h₂)
  pairLPath LPath.lnil LPath.lnil _ = PS.p-nil
  pairLPath (LPath.lcons z₁ z₁∈ rest₁) (LPath.lcons z₂ z₂∈ rest₂)
    (c∈ All.∷ hall) =
    PS.p-cons (cons c∈ (LStep-complete z₁ z₂ z₁∈ z₂∈))
      (pairLPath rest₁ rest₂ hall)

  StateSupply : State → Set
  StateSupply (p , q) = Any (_≡_ p) (Supply l) × Any (_≡_ q) (Supply s)

  step-supply : ∀ {x y : State} (sx : StateSupply x) (e : Step x y) →
    StateSupply y × Any (_≡_ y) vertices
  step-supply {p , q} {p' , q'} (p∈ , q∈) (cons c∈ (lstep pnext qnext)) =
    let p'∈ = Utils.lookup-All (nextL-closed p∈) pnext
        q'∈ = Utils.lookup-All (nextL-closed q∈) qnext
    in (p'∈ , q'∈) , pair-membership {p = p'} {q = q'} p'∈ q'∈

  path-nodes-vertices : ∀ {x y : State} (p : PS.Path x y) (sx : StateSupply x) →
    All (λ z → Any (_≡_ z) vertices) (PS.pathNodes p)
  path-nodes-vertices PS.p-nil _ = All.[]
  path-nodes-vertices (PS.p-cons e rest) sx =
    let sy , y∈ = step-supply sx e
    in y∈ All.∷ path-nodes-vertices rest sy

  EqualWitness : Set
  EqualWitness = Σ (U l) λ u → Σ (U s) λ v →
    proj₁ (flat u) ≡ proj₁ (flat v)

  BoundedEqualWitness : ℕ → Set
  BoundedEqualWitness n = Σ (U l) λ u → Σ (U s) λ v →
    proj₁ (flat u) ≡ proj₁ (flat v) ×
    length (proj₁ (flat u)) ≤ n × length (proj₁ (flat v)) ≤ n

  accept-sound : ∀ {final : State}
    (p : PS.Path (l , s) final) (acc : Accept final) →
    Σ (U l) λ u → Σ (U s) λ v →
      proj₁ (flat u) ≡ proj₁ (flat v) ×
      proj₁ (flat u) ≡ PS.pathWord label p ×
      length (proj₁ (flat u)) ≤ PS.pathEdges p ×
      length (proj₁ (flat v)) ≤ PS.pathEdges p
  accept-sound {final = final} p acc =
    let ih = pairPathPDI p
        w = PS.pathWord label p
        left = apply-residual-empty (proj₁ ih)
          (emptyTree _ (proj₁ acc)) (emptyTree-sound _ _)
        right = apply-residual-empty (proj₂ ih)
          (emptyTree _ (proj₂ acc)) (emptyTree-sound _ _)
        u = proj₁ left
        v = proj₁ right
        hu = proj₂ left
        hv = proj₂ right
        le = PS.pathWord-length≤ label label≤1 p
    in u , v , (trans hu (sym hv)) , hu ,
       (subst (λ n → length n ≤ PS.pathEdges p) (sym hu) le) ,
       (subst (λ n → length n ≤ PS.pathEdges p) (sym hv) le)

  start-supply : StateSupply (l , s)
  start-supply = Residual→Any root , Residual→Any root

  start∈ : Any (_≡_ (l , s)) vertices
  start∈ = pair-membership {p = l} {q = s}
    (proj₁ start-supply) (proj₂ start-supply)

  accept-complete : EqualWitness →
    Σ State λ f → PS.Reachable (l , s) f × Accept f
  accept-complete (u , v , eq) =
    let hallU = All.map
          (λ c∈ → Finite.in-++ˡ {ys = Finite.charsOf s}
            (Finite.charsOf l) c∈) (flat-chars {r = l} u)
        hallV = All.map
          (λ c∈ → Finite.in-++ʳ (Finite.charsOf l)
            {ys = Finite.charsOf s} c∈) (flat-chars {r = s} v)
        hallV' = subst
          (λ z → All (λ c → Any (_≡_ c)
            (Finite.charsOf l ++ Finite.charsOf s)) z) (sym eq) hallV
        ue = treePathNull {r = l} u refl hallU
        ve = treePathNull {r = s} v (sym eq) hallV'
        path = pairLPath (proj₁ ue) (proj₁ ve) hallU
        final = (lend (proj₁ ue) , lend (proj₁ ve))
        acc = proj₂ ue , proj₂ ve
        nodes = path-nodes-vertices path start-supply
    in final , (path , nodes) , acc

  counterexampleBound : Σ ℕ λ n → EqualWitness → BoundedEqualWitness n
  counterexampleBound = length vertices , λ ew →
    let f , (path , nodes) , acc = accept-complete ew
        qPath , edgeBound , qNodes =
          PS.simpleBoundedPath path nodes start∈
        u , v , eq , hu , leU , leV = accept-sound qPath acc
    in u , v , eq ,
       (≤-trans leU edgeBound) , (≤-trans leV edgeBound)

```

```agda
-- Greedy mismatches with equal completed words admit a computable
-- counterexample bound.  These declarations are independent of the
-- earlier one-sided `Bad` development.
flat-LeftU-word : ∀ {l s : RE} {loc : ℕ} {x : U l} →
  proj₁ (flat (LeftU {l} {s} {loc} x)) ≡ proj₁ (flat x)
flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x} with flat x
... | _ = refl

flat-RightU-word : ∀ {l s : RE} {loc : ℕ} {x : U s} →
  proj₁ (flat (RightU {l} {s} {loc} x)) ≡ proj₁ (flat x)
flat-RightU-word {l = l} {s = s} {loc = loc} {x = x} with flat x
... | _ = refl

flat-PairU-word : ∀ {l s : RE} {loc : ℕ} {x : U l} {z : U s} →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ≡
    proj₁ (flat x) ++ proj₁ (flat z)
flat-PairU-word {x = x} {z = z} with flat x | flat z
... | _ | _ = refl

flat-ListU-cons-word : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡
    proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} xs))
flat-ListU-cons-word {m = m} {nε = nε} {loc = loc} {x = x} {xs = xs}
  with flat x | flat (ListU {m} {nε} {loc} xs)
... | _ | _ = refl

flat-ListU-nil-word : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  proj₁ (flat (ListU {m} {nε} {loc} [])) ≡ []
flat-ListU-nil-word = refl

GBad : (r t : RE) → Set
GBad r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) × (r ⊢ u >ᵍ v)

BoundedGBad : (r t : RE) → ℕ → Set
BoundedGBad r t n = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) × (r ⊢ u >ᵍ v) ×
  length (proj₁ (flat u) ++ proj₁ (flat z)) ≤ n ×
  length (proj₁ (flat v) ++ proj₁ (flat w)) ≤ n

pair-completion-eq : ∀ {l s t : RE} {loc : ℕ}
  {x : U l} {y : U l} {z w : U s} {z' w' : U t} →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
  proj₁ (flat (PairU {l} {s} {loc} y w)) ++ proj₁ (flat w') →
  proj₁ (flat x) ++ proj₁ (flat (PairU {s} {t} {loc} z z')) ≡
  proj₁ (flat y) ++ proj₁ (flat (PairU {s} {t} {loc} w w'))
pair-completion-eq {x = x} {y} {z} {w} {z'} {w'} eq
  with flat x | flat y | flat z | flat w | flat z' | flat w'
... | (wx , _) | (wy , _) | (wz , _) | (ww , _) | (wz' , _) | (ww' , _) =
  pair-completion-word {x = wx} {y = wy} {a = wz} {b = ww}
    {p = wz'} {q = ww'} eq

star-completion-eq : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z' w' : U t} →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z') ≡
  proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ++ proj₁ (flat w') →
  proj₁ (flat x) ++
    proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z')) ≡
  proj₁ (flat y) ++
    proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} ys) w'))
star-completion-eq {m = m} {nε = nε} {loc = loc}
  {x = x} {y} {xs} {ys} {z'} {w'} eq
  with flat x | flat y | flat (ListU {m} {nε} {loc} xs) |
       flat (ListU {m} {nε} {loc} ys) | flat z' | flat w'
... | (wx , _) | (wy , _) | (wxs , _) | (wys , _) | (wz' , _) | (ww' , _) =
  pair-completion-word {x = wx} {y = wy} {a = wxs} {b = wys}
    {p = wz'} {q = ww'} eq

left-completion-word : ∀ {l s t : RE} {loc : ℕ} {x : U l} {z : U t}
  → proj₁ (flat (LeftU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
    proj₁ (flat x) ++ proj₁ (flat z)
left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} =
  cong (λ q → q ++ proj₁ (flat z)) (flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x})

right-completion-word : ∀ {l s t : RE} {loc : ℕ} {x : U s} {z : U t}
  → proj₁ (flat (RightU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
    proj₁ (flat x) ++ proj₁ (flat z)
right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} =
  cong (λ q → q ++ proj₁ (flat z)) (flat-RightU-word {l = l} {s = s} {loc = loc} {x = x})

pair-head-completion-word : ∀ {l s t : RE} {loc : ℕ}
  {x : U l} {z : U s} {z' : U t} →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
  proj₁ (flat x) ++ proj₁ (flat (PairU {s} {t} {loc} z z'))
pair-head-completion-word {l = l} {s = s} {t = t} {loc = loc}
  {x = x} {z = z} {z' = z'}
  with flat x | flat z | flat z'
... | (wx , _) | (wz , _) | (wz' , _) = ++-assoc wx wz wz'

pair-tail-completion-word : ∀ {l s t : RE} {loc : ℕ}
  {x : U l} {z : U s} {z' : U t} →
  proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
  proj₁ (flat x) ++ (proj₁ (flat z) ++ proj₁ (flat z'))
pair-tail-completion-word {l = l} {s = s} {t = t} {loc = loc}
  {x = x} {z = z} {z' = z'}
  with flat x | flat z | flat z'
... | (wx , _) | (wz , _) | (wz' , _) = ++-assoc wx wz wz'

star-head-completion-word : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z' : U t} →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z') ≡
  proj₁ (flat x) ++
    proj₁ (flat (PairU {m * nε ` loc} {t} {loc} (ListU {m} {nε} {loc} xs) z'))
star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z' = z'}
  with flat x | flat (ListU {m} {nε} {loc} xs) | flat z'
... | (wx , _) | (wxs , _) | (wz' , _) = ++-assoc wx wxs wz'

gbad-choice-left : ∀ {l s t : RE} {loc : ℕ} {n : ℕ} →
  BoundedGBad l t n → BoundedGBad (l + s ` loc) t n
gbad-choice-left {l} {s} {t} {loc} {n}
  (x , y , z , w , eq , dg , le₁ , le₂) =
  LeftU x , LeftU y , z , w , eqParent ,
    GreedyOrder.sub (GreedyOrder.choice-ll dg) , leParent₁ , leParent₂
  where
    eqParent = trans (left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})
      (trans eq (sym (left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w})) le₂

gbad-choice-right : ∀ {l s t : RE} {loc : ℕ} {n : ℕ} →
  BoundedGBad s t n → BoundedGBad (l + s ` loc) t n
gbad-choice-right {l} {s} {t} {loc} {n}
  (x , y , z , w , eq , dg , le₁ , le₂) =
  RightU x , RightU y , z , w , eqParent ,
    GreedyOrder.sub (GreedyOrder.choice-rr dg) , leParent₁ , leParent₂
  where
    eqParent = trans (right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})
      (trans eq (sym (right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w})) le₂

gbad-concat-head : ∀ {l s t : RE} {loc : ℕ} {n : ℕ} →
  BoundedGBad l (s ● t ` loc) n → BoundedGBad (l ● s ` loc) t n
gbad-concat-head {l} {s} {t} {loc} {n}
  (x , y , PairU z z' , PairU w w' , eq , dg , le₁ , le₂) =
  PairU x z , PairU y w , z' , w' , eqParent ,
    GreedyOrder.sub (GreedyOrder.seq₁ dg) , leParent₁ , leParent₂
  where
    eqParent = trans (pair-head-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} {z' = z'})
      (trans eq (sym (pair-head-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w} {z' = w'})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (pair-head-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} {z' = z'})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (pair-head-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y} {z = w} {z' = w'})) le₂

length-append≤ : ∀ {A : Set} (xs ys : List A) {n : ℕ} →
  length ys ≤ n → length (xs ++ ys) ≤ length xs + n
length-append≤ [] ys le = le
length-append≤ (c ∷ xs) ys le = s≤s (length-append≤ xs ys le)

length-pair-tail≤ : ∀ {l s t : RE} {loc : ℕ}
  (x : U l) (z : U s) (z' : U t) {n : ℕ} →
  length (proj₁ (flat z) ++ proj₁ (flat z')) ≤ n →
  length (proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z')) ≤
    length (proj₁ (flat x)) + n
length-pair-tail≤ {l = l} {s = s} {t = t} {loc = loc}
  x z z' {n = n} le =
  subst (λ k → length k ≤ length (proj₁ (flat x)) + n)
    (sym (pair-tail-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} {z' = z'}))
    (length-append≤ (proj₁ (flat x))
      (proj₁ (flat z) ++ proj₁ (flat z')) le)

gbad-concat-tail : ∀ {l s t : RE} {loc : ℕ} {n : ℕ} →
  BoundedGBad s t n → BoundedGBad (l ● s ` loc) t (canonicalLen l + n)
gbad-concat-tail {l} {s} {t} {loc} {n}
  (z , w , z' , w' , eq , dg , le₁ , le₂) =
  PairU x₀ z , PairU x₀ w , z' , w' , eqParent ,
    GreedyOrder.sub (GreedyOrder.seq₂ refl dg) , leParent₁ , leParent₂
  where
    x₀ = StarBound.anyTree l
    eqParent = trans (pair-tail-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x₀} {z = z} {z' = z'})
      (trans (cong (λ q → proj₁ (flat x₀) ++ q) eq)
        (sym (pair-tail-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x₀} {z = w} {z' = w'})))
    leParent₁ = length-pair-tail≤ {l = l} {s = s} {t = t} {loc = loc}
      x₀ z z' {n = n} le₁
    leParent₂ = length-pair-tail≤ {l = l} {s = s} {t = t} {loc = loc}
      x₀ w w' {n = n} le₂

left-pair-completion-word : ∀ {l s t : RE} {loc : ℕ}
  {x : U l} {z : U t} →
  proj₁ (flat (LeftU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
  proj₁ (flat (PairU {l} {t} {loc} x z))
left-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} =
  trans (left-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})
    (sym (flat-PairU-word {l = l} {s = t} {loc = loc} {x = x} {z = z}))

right-pair-completion-word : ∀ {l s t : RE} {loc : ℕ}
  {x : U s} {z : U t} →
  proj₁ (flat (RightU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
  proj₁ (flat (PairU {s} {t} {loc} x z))
right-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z} =
  trans (right-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x} {z = z})
    (sym (flat-PairU-word {l = s} {s = t} {loc = loc} {x = x} {z = z}))

gbad-choice-cross : ∀ {l s t : RE} {loc : ℕ} {n : ℕ} →
  EqualCompletion.BoundedEqualWitness (l ● t ` loc) (s ● t ` loc) n →
  BoundedGBad (l + s ` loc) t n
gbad-choice-cross {l} {s} {t} {loc} {n}
  (PairU x' z' , PairU y' w' , eq' , le₁ , le₂) =
  LeftU x' , RightU y' , z' , w' , eqParent ,
    GreedyOrder.sub GreedyOrder.choice-lr , leParent₁ , leParent₂
  where
    eqParent = trans (left-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x'} {z = z'})
      (trans eq' (sym (right-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y'} {z = w'})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (left-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = x'} {z = z'})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (right-pair-completion-word {l = l} {s = s} {t = t} {loc = loc} {x = y'} {z = w'})) le₂

gbad-bound-lift : ∀ (r t : RE) {n N : ℕ} → n ≤ N →
  BoundedGBad r t n → BoundedGBad r t N
gbad-bound-lift r t {n = n} {N = N} h
  (u , v , z , w , eq , dg , le₁ , le₂) =
  u , v , z , w , eq , dg , ≤-trans le₁ h , ≤-trans le₂ h

data StarGBad (m : RE) (nε : ε∉ m) (loc : ℕ) (t : RE) : Set where
  head : GBad m ((m * nε ` loc) ● t ` loc) → StarGBad m nε loc t
  pure : EqualCompletion.EqualWitness
    (m ● ((m * nε ` loc) ● t ` loc) ` loc) (ε ● t ` loc) → StarGBad m nε loc t

star-pure-eq : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z w : U t} →
  proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z) ≡
  proj₁ (flat (ListU {m} {nε} {loc} [])) ++ proj₁ (flat w) →
  proj₁ (flat (PairU {m} {(m * nε ` loc) ● t ` loc} {loc} x
    (PairU {(m * nε ` loc)} {t} {loc} (ListU {m} {nε} {loc} xs) z))) ≡
  proj₁ (flat (PairU {ε} {t} {loc} EmptyU w))
star-pure-eq {m = m} {t = t} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} {w = w} eq
  with flat x | flat (ListU {m} {nε} {loc} xs) | flat z | flat w
... | (wx , _) | (wxs , _) | (wz , _) | (ww , _) =
  trans (sym (++-assoc wx wxs wz)) eq

normalizeStarGBad : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {t : RE}
  {xs ys : List (U m)} {z w : U t} →
  (proj₁ (flat (ListU {m} {nε} {loc} xs)) ++ proj₁ (flat z) ≡
   proj₁ (flat (ListU {m} {nε} {loc} ys)) ++ proj₁ (flat w)) →
  ((m * nε ` loc) ⊢ ListU xs >ᵍ ListU ys) → StarGBad m nε loc t
normalizeStarGBad {xs = []} {ys = []} eq (GreedyOrder.sub ()) -- = -- rhs is not needed for absurd pattern
  -- ⊥-elim (λ { () })
normalizeStarGBad {xs = []} {ys = y ∷ ys} eq dg =
  ⊥-elim (no-ᵍ-nil-cons dg)
normalizeStarGBad {m = m} {nε = nε} {loc = loc} {t = t}
  {xs = x ∷ xs} {ys = []} {z = z} {w = w} eq
  (GreedyOrder.sub GreedyOrder.star-cons-nil) =
  pure (PairU x (PairU (ListU xs) z) , PairU EmptyU w ,
    star-pure-eq {m = m} {t = t} {nε = nε} {loc = loc}
      {x = x} {xs = xs} {z = z} {w = w} eq)
normalizeStarGBad {m = m} {nε = nε} {loc = loc} {t = t}
  {xs = x ∷ xs} {ys = y ∷ ys} {z = z} {w = w} eq
  (GreedyOrder.sub (GreedyOrder.star-head d)) =
  head (x , y , PairU (ListU xs) z , PairU (ListU ys) w ,
    star-completion-eq {m = m} {t = t} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z} {w' = w} eq , d)
normalizeStarGBad {m = m} {nε = nε} {loc = loc} {t = t}
  {xs = x ∷ xs} {ys = y ∷ ys} {z = z} {w = w} eq
  (GreedyOrder.sub (GreedyOrder.star-tail e d)) =
  normalizeStarGBad
    (bad-star-tail-word {m = m} {t = t} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z} {w' = w} e eq) d

gbad-star-head : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {n : ℕ} →
  BoundedGBad m ((m * nε ` loc) ● t ` loc) n →
  BoundedGBad (m * nε ` loc) t n
gbad-star-head {m} {t} {nε} {loc} {n}
  (x , y , PairU (ListU xs) z' , PairU (ListU ys) w' ,
    eq , dg , le₁ , le₂) =
  ListU (x ∷ xs) , ListU (y ∷ ys) , z' , w' , eqParent ,
    GreedyOrder.sub (GreedyOrder.star-head dg) , leParent₁ , leParent₂
  where
    eqParent = trans
      (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z' = z'})
      (trans eq
        (sym (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
          {x = y} {xs = ys} {z' = w'})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z' = z'})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z' = w'})) le₂

star-nil-completion-word : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {w : U t} →
  proj₁ (flat (ListU {m} {nε} {loc} [])) ++ proj₁ (flat w) ≡
  proj₁ (flat (PairU {ε} {t} {loc} EmptyU w))
star-nil-completion-word {w = w} with flat w
... | _ = refl

gbad-star-pure : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {n : ℕ} →
  EqualCompletion.BoundedEqualWitness
    (m ● ((m * nε ` loc) ● t ` loc) ` loc) (ε ● t ` loc) n →
  BoundedGBad (m * nε ` loc) t n
gbad-star-pure {m} {t} {nε} {loc} {n}
  (PairU x (PairU (ListU xs) z') , PairU EmptyU w' , eq' , le₁ , le₂) =
  ListU (x ∷ xs) , ListU [] , z' , w' , eqParent ,
    GreedyOrder.sub GreedyOrder.star-cons-nil , leParent₁ , leParent₂
  where
    eqParent = trans
      (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z' = z'})
      (trans eq' (sym (star-nil-completion-word {m = m} {t = t} {nε = nε} {loc = loc} {w = w'})))
    leParent₁ = subst (λ k → length k ≤ n)
      (sym (star-head-completion-word {m = m} {t = t} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z' = z'})) le₁
    leParent₂ = subst (λ k → length k ≤ n)
      (sym (star-nil-completion-word {m = m} {t = t} {nε = nε} {loc = loc} {w = w'})) le₂

gbad-star : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {nHead nPure : ℕ} →
  (GBad m ((m * nε ` loc) ● t ` loc) →
    BoundedGBad m ((m * nε ` loc) ● t ` loc) nHead) →
  (EqualCompletion.EqualWitness
    (m ● ((m * nε ` loc) ● t ` loc) ` loc) (ε ● t ` loc) →
    EqualCompletion.BoundedEqualWitness
      (m ● ((m * nε ` loc) ● t ` loc) ` loc) (ε ● t ` loc) nPure) →
  GBad (m * nε ` loc) t → BoundedGBad (m * nε ` loc) t (nHead Nat.⊔ nPure)
gbad-star {m} {t} {nε} {loc} {nHead} {nPure} bHead f
  (ListU xs , ListU ys , z , w , eq , dg)
  with normalizeStarGBad eq dg
... | head child =
  gbad-bound-lift (m * nε ` loc) t (m≤m⊔n nHead nPure)
    (gbad-star-head {m = m} {t = t} {nε = nε} {loc = loc} {n = nHead}
      (bHead child))
... | pure ew =
  gbad-bound-lift (m * nε ` loc) t (m≤n⊔m nHead nPure)
    (gbad-star-pure {m = m} {t = t} {nε = nε} {loc = loc} {n = nPure}
      (f ew))

gbBound : (r t : RE) → Σ ℕ λ n → GBad r t → BoundedGBad r t n
gbBound ε t = zero , λ { (EmptyU , EmptyU , z , w , eq , dg) →
  ⊥-elim (GreedyOrder.>→¬≡ dg refl) }
gbBound ($ c ` loc) t = zero , λ { (LetterU _ , LetterU _ , z , w , eq , dg) →
  ⊥-elim (GreedyOrder.>→¬≡ dg refl) }
gbBound (l + s ` loc) t with gbBound l t | gbBound s t |
  EqualCompletion.counterexampleBound (l ● t ` loc) (s ● t ` loc)
... | (n₁ , b₁) | (n₂ , b₂) | (nEq , f) =
  Nat._⊔_ (Nat._⊔_ n₁ n₂) nEq , λ {
    (LeftU x , LeftU y , z , w , eq , GreedyOrder.sub (GreedyOrder.choice-ll d)) →
      gbad-bound-lift (l + s ` loc) t
        (≤-trans (m≤m⊔n n₁ n₂) (m≤m⊔n (n₁ Nat.⊔ n₂) nEq))
        (gbad-choice-left (b₁ (x , y , z , w , eq , d)))
  ; (RightU x , RightU y , z , w , eq , GreedyOrder.sub (GreedyOrder.choice-rr d)) →
      gbad-bound-lift (l + s ` loc) t
        (≤-trans (m≤n⊔m n₁ n₂) (m≤m⊔n (n₁ Nat.⊔ n₂) nEq))
        (gbad-choice-right (b₂ (x , y , z , w , eq , d)))
  ; (LeftU x , RightU y , z , w , eq , dg) →
      gbad-bound-lift (l + s ` loc) t (m≤n⊔m (n₁ Nat.⊔ n₂) nEq)
        (gbad-choice-cross (f (PairU x z , PairU y w , eq)))
  ; (RightU x , LeftU y , z , w , eq , dg) →
      ⊥-elim (no-ᵍ-rl dg) }
gbBound (l ● s ` loc) t with gbBound l (s ● t ` loc) | gbBound s t
... | (n₁ , b₁) | (n₂ , b₂) =
  Nat._⊔_ n₁ (canonicalLen l + n₂) , λ {
    (PairU x z , PairU y w , z' , w' , eq ,
      GreedyOrder.sub (GreedyOrder.seq₁ d)) →
      gbad-bound-lift (l ● s ` loc) t (m≤m⊔n n₁ (canonicalLen l + n₂))
        (gbad-concat-head {l = l} {s = s} {t = t} {loc = loc} {n = n₁}
          (b₁ (x , y , PairU z z' , PairU w w' ,
            pair-completion-eq {l = l} {s = s} {t = t} {loc = loc} eq , d)))
  ; (PairU x z , PairU y w , z' , w' , eq ,
      GreedyOrder.sub (GreedyOrder.seq₂ e d)) →
      gbad-bound-lift (l ● s ` loc) t (m≤n⊔m n₁ (canonicalLen l + n₂))
        (gbad-concat-tail {l = l} {s = s} {t = t} {loc = loc} {n = n₂}
          (b₂ (z , w , z' , w' ,
            bad-concat-right-word {l = l} {s = s} {t = t} {loc = loc}
              {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} e eq , d))) }
gbBound (m * nε ` loc) t with gbBound m ((m * nε ` loc) ● t ` loc) |
  EqualCompletion.counterexampleBound
    (m ● ((m * nε ` loc) ● t ` loc) ` loc) (ε ● t ` loc)
... | (nHead , bHead) | (nPure , f) =
  Nat._⊔_ nHead nPure , λ witness → gbad-star bHead f witness

nonStable→gbad-ε : ∀ {r : RE} → NonStable r → GBad r ε
nonStable→gbad-ε {r} (u , v , eq , mm) with orderMismatch→reverse mm
... | greedy-first dg dp =
  u , v , EmptyU , EmptyU , cong (λ q → q ++ []) eq , dg
... | posix-first dp dg =
  v , u , EmptyU , EmptyU , cong (λ q → q ++ []) (sym eq) , dg

```

```agda
-- Transport of both orders along location-insensitive regex equality.
-- These lemmas are independent of the bounded-witness development above.
cast-length : ∀ {r s : RE} (p : r ≈₀ s) (u : U r) →
  length (proj₁ (flat (Cast p u))) ≡ length (proj₁ (flat u))
cast-length p u = cong length (Cast-pres-flat p u)

cast-len-> : ∀ {r s : RE} (p : r ≈₀ s) (u v : U r) →
  length (proj₁ (flat u)) Nat.> length (proj₁ (flat v)) →
  length (proj₁ (flat (Cast p u))) Nat.> length (proj₁ (flat (Cast p v)))
cast-len-> p u v h rewrite (Cast-pres-flat p u) | (Cast-pres-flat p v) = h

cast-len-≡ : ∀ {r s : RE} (p : r ≈₀ s) (u v : U r) →
  length (proj₁ (flat u)) ≡ length (proj₁ (flat v)) →
  length (proj₁ (flat (Cast p u))) ≡ length (proj₁ (flat (Cast p v)))
cast-len-≡ p u v eq rewrite (Cast-pres-flat p u) | (Cast-pres-flat p v) = eq

cast-len->-pair : ∀ {l₁ s₁ l₂ s₂ : RE} {loc₁ loc₂ : ℕ}
  (pq : l₁ ≈₀ l₂) (ps : s₁ ≈₀ s₂)
  (u v : U (l₁ ● s₁ ` loc₁)) →
  length (proj₁ (flat u)) Nat.> length (proj₁ (flat v)) →
  length (proj₁ (flat (Cast (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) u))) Nat.>
  length (proj₁ (flat (Cast (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) v)))
cast-len->-pair {l₁ = l₁} {s₁ = s₁} {l₂ = l₂} {s₂ = s₂} {loc₁ = loc₁} {loc₂ = loc₂}
  pq ps u v h =
  subst (λ n → length (proj₁ (flat (Cast (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) u))) Nat.> n)
    (sym (cong length (Cast-pres-flat (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) v)))
    (subst (λ n → n Nat.> length (proj₁ (flat v)))
      (sym (cong length (Cast-pres-flat (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) u))) h)

cast-ᵍ : ∀ {r s : RE} (p : r ≈₀ s) {u v : U r}
    → (r ⊢ u >ᵍ v) → (s ⊢ Cast p u >ᵍ Cast p v)
cast-ᵍ ≈₀-ε {u = EmptyU} (GreedyOrder.sub ())
cast-ᵍ (≈₀-$ _ _ _) {u = LetterU _} (GreedyOrder.sub ())
cast-ᵍ (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) {u = PairU u₁ u₂} {v = PairU v₁ v₂}
  (GreedyOrder.sub (GreedyOrder.seq₁ d)) =
  GreedyOrder.sub (GreedyOrder.seq₁ (cast-ᵍ pq d))
cast-ᵍ (≈₀-● {loc₁ = loc₁} {loc₂ = loc₂} pq ps) {u = PairU u₁ u₂} {v = PairU v₁ v₂}
  (GreedyOrder.sub (GreedyOrder.seq₂ e d)) =
  GreedyOrder.sub (GreedyOrder.seq₂ (cong (Cast pq) e) (cast-ᵍ ps d))
cast-ᵍ (≈₀-+ pq ps) {u = LeftU u} {v = RightU v}
  (GreedyOrder.sub GreedyOrder.choice-lr) =
  GreedyOrder.sub GreedyOrder.choice-lr
cast-ᵍ (≈₀-+ pq ps) {u = LeftU u} {v = LeftU v}
  (GreedyOrder.sub (GreedyOrder.choice-ll d)) =
  GreedyOrder.sub (GreedyOrder.choice-ll (cast-ᵍ pq d))
cast-ᵍ (≈₀-+ pq ps) {u = RightU u} {v = RightU v}
  (GreedyOrder.sub (GreedyOrder.choice-rr d)) =
  GreedyOrder.sub (GreedyOrder.choice-rr (cast-ᵍ ps d))
cast-ᵍ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) {u = ListU (u ∷ us)} {v = ListU []}
  (GreedyOrder.sub GreedyOrder.star-cons-nil) =
  GreedyOrder.sub GreedyOrder.star-cons-nil
cast-ᵍ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) {u = ListU (u₁ ∷ us₁)} {v = ListU (u₂ ∷ us₂)}
  (GreedyOrder.sub (GreedyOrder.star-head d)) =
  GreedyOrder.sub (GreedyOrder.star-head (cast-ᵍ p d))
cast-ᵍ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) {u = ListU (u₁ ∷ us₁)} {v = ListU (u₂ ∷ us₂)}
  (GreedyOrder.sub (GreedyOrder.star-tail e d)) =
  GreedyOrder.sub (GreedyOrder.star-tail (cong (Cast p) e) (cast-ᵍ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) d))

cast-ᵖ : ∀ {r s : RE} (p : r ≈₀ s) (u v : U r)
  → (r ⊢ u >ᵖ v) → (s ⊢ Cast p u >ᵖ Cast p v)
cast-ᵖ ≈₀-ε EmptyU EmptyU (PosixOrder.len-≡ _ ())
cast-ᵖ ≈₀-ε EmptyU EmptyU (PosixOrder.len-> h) = ⊥-elim (NatProperties.<-irrefl refl h)
cast-ᵖ (≈₀-$ _ _ _) (LetterU _) (LetterU _) (PosixOrder.len-≡ _ ())
cast-ᵖ (≈₀-$ _ _ _) (LetterU _) (LetterU _) (PosixOrder.len-> h) = ⊥-elim (NatProperties.<-irrefl refl h)
cast-ᵖ p@(≈₀-● {l₁ = l₁} {s₁ = s₁} {l₂ = l₂} {s₂ = s₂} {loc₁ = loc₁} {loc₂ = loc₂} pq ps) u v
  (PosixOrder.len-> h) =
  PosixOrder.len-> (cast-len->-pair {l₁ = l₁} {s₁ = s₁} {l₂ = l₂} {s₂ = s₂} {loc₁ = loc₁} {loc₂ = loc₂} pq ps u v h)
cast-ᵖ p@(≈₀-● {l₁ = l₁} {s₁ = s₁} {l₂ = l₂} {s₂ = s₂} {loc₁ = loc₁} {loc₂ = loc₂} pq ps) (PairU u₁ u₂) (PairU v₁ v₂)
  (PosixOrder.len-≡ eq (PosixOrder.seq₁ d)) =
  PosixOrder.len-≡
    (cast-len-≡ p (PairU {l = l₁} {r = s₁} {loc = loc₁} u₁ u₂) (PairU {l = l₁} {r = s₁} {loc = loc₁} v₁ v₂) eq)
    (PosixOrder.seq₁ (cast-ᵖ pq _ _ d))
cast-ᵖ p@(≈₀-● {l₁ = l₁} {s₁ = s₁} {l₂ = l₂} {s₂ = s₂} {loc₁ = loc₁} {loc₂ = loc₂} pq ps) (PairU u₁ u₂) (PairU v₁ v₂)
  (PosixOrder.len-≡ eq (PosixOrder.seq₂ e d)) =
  PosixOrder.len-≡
    (cast-len-≡ p (PairU {l = l₁} {r = s₁} {loc = loc₁} u₁ u₂) (PairU {l = l₁} {r = s₁} {loc = loc₁} v₁ v₂) eq)
    (PosixOrder.seq₂ (cong (Cast pq) e) (cast-ᵖ ps _ _ d))
cast-ᵖ p@(≈₀-+ pq ps) (LeftU u) (RightU v)
  (PosixOrder.len-≡ eq PosixOrder.choice-lr) =
  PosixOrder.len-≡ (cast-len-≡ p (LeftU u) (RightU v) eq) PosixOrder.choice-lr
cast-ᵖ p@(≈₀-+ pq ps) (LeftU u) (LeftU v)
  (PosixOrder.len-≡ eq (PosixOrder.choice-ll d)) =
  PosixOrder.len-≡ (cast-len-≡ p (LeftU u) (LeftU v) eq) (PosixOrder.choice-ll (cast-ᵖ pq _ _ d))
cast-ᵖ p@(≈₀-+ pq ps) (RightU u) (RightU v)
  (PosixOrder.len-≡ eq (PosixOrder.choice-rr d)) =
  PosixOrder.len-≡ (cast-len-≡ p (RightU u) (RightU v) eq) (PosixOrder.choice-rr (cast-ᵖ ps _ _ d))
cast-ᵖ p@(≈₀-+ pq ps) u v (PosixOrder.len-> h) =
  PosixOrder.len-> (cast-len-> p u v h)
cast-ᵖ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU us) (ListU [])
  (PosixOrder.len-> h) =
  PosixOrder.len-> (cast-len-> (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU us) (ListU []) h)
cast-ᵖ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u ∷ us)) (ListU [])
  (PosixOrder.len-≡ eq PosixOrder.star-cons-nil) =
  PosixOrder.len-≡ (cast-len-≡ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u ∷ us)) (ListU []) eq) PosixOrder.star-cons-nil
cast-ᵖ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂))
  (PosixOrder.len-≡ eq (PosixOrder.star-head d)) =
  PosixOrder.len-≡ (cast-len-≡ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂)) eq) (PosixOrder.star-head (cast-ᵖ p _ _ d))
cast-ᵖ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂))
  (PosixOrder.len-≡ eq (PosixOrder.star-tail e d)) =
  PosixOrder.len-≡ (cast-len-≡ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂)) eq) (PosixOrder.star-tail (cong (Cast p) e) (cast-ᵖ (≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) _ _ d))
cast-ᵖ r@(≈₀-* {nεr = nεr} {nεs = nεs} {loc₁ = loc₁} {loc₂ = loc₂} p) (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂))
  (PosixOrder.len-> h) =
  let q = cast-len-> r (ListU (u₁ ∷ us₁)) (ListU (u₂ ∷ us₂)) h
  in PosixOrder.len-> q

map-cast-inv-sym : ∀ {r s : RE} (p : r ≈₀ s)
  (inv : ∀ {u : U s} → Cast p (Cast (≈₀-sym p) u) ≡ u)
  (us : List (U s)) →
  List.map (Cast p) (List.map (Cast (≈₀-sym p)) us) ≡ us
map-cast-inv-sym p inv [] = refl
map-cast-inv-sym p inv (u ∷ us) =
  cong₂ _∷_ (inv {u = u}) (map-cast-inv-sym p inv us)

cast-inv-sym : ∀ {r s : RE} (p : r ≈₀ s) (u : U s) →
  Cast p (Cast (≈₀-sym p) u) ≡ u
cast-inv-sym ≈₀-ε EmptyU = refl
cast-inv-sym (≈₀-$ _ _ _) (LetterU _) = refl
cast-inv-sym (≈₀-● pq ps) (PairU u₁ u₂) =
  cong₂ PairU (cast-inv-sym pq u₁) (cast-inv-sym ps u₂)
cast-inv-sym (≈₀-+ pq ps) (LeftU u) = cong LeftU (cast-inv-sym pq u)
cast-inv-sym (≈₀-+ pq ps) (RightU u) = cong RightU (cast-inv-sym ps u)
cast-inv-sym (≈₀-* {r = r₀} {s = s₀} p) (ListU us) =
  cong (ListU {r = s₀}) (map-cast-inv-sym p (λ {u} → cast-inv-sym p u) us)

cast-ᵍ-inv : ∀ {r s : RE} (p : r ≈₀ s) {u v : U s} →
  (r ⊢ Cast (≈₀-sym p) u >ᵍ Cast (≈₀-sym p) v) → (s ⊢ u >ᵍ v)
cast-ᵍ-inv {r = r} {s = s} p {u} {v} d =
  subst₂ (λ u v → s ⊢ u >ᵍ v)
    (cast-inv-sym p u) (cast-inv-sym p v) (cast-ᵍ p d)

cast-ᵖ-inv : ∀ {r s : RE} (p : r ≈₀ s) {u v : U s} →
  (r ⊢ Cast (≈₀-sym p) u >ᵖ Cast (≈₀-sym p) v) → (s ⊢ u >ᵖ v)
cast-ᵖ-inv {r = r} {s = s} p {u} {v} d =
  subst₂ (λ u v → s ⊢ u >ᵖ v)
    (cast-inv-sym p u) (cast-inv-sym p v) (cast-ᵖ p _ _ d)

stable-cast-ev : ∀ {r s₀ : RE} (p : r ≈₀ s₀)
  (ev : ∀ (u v : U r)
    → proj₁ (flat u) ≡ proj₁ (flat v)
    → ((r ⊢ u >ᵍ v → r ⊢ u >ᵖ v) × (r ⊢ u >ᵖ v → r ⊢ u >ᵍ v)))
  (u v : U s₀) → proj₁ (flat u) ≡ proj₁ (flat v) →
  ((s₀ ⊢ u >ᵍ v → s₀ ⊢ u >ᵖ v) × (s₀ ⊢ u >ᵖ v → s₀ ⊢ u >ᵍ v))
stable-cast-ev p ev u v eq =
  ((λ d → cast-ᵖ-inv p
    (proj₁ (ev (Cast (≈₀-sym p) u) (Cast (≈₀-sym p) v)
      (trans (Cast-pres-flat (≈₀-sym p) u)
        (trans eq (sym (Cast-pres-flat (≈₀-sym p) v)))))
      (cast-ᵍ (≈₀-sym p) d))),
   (λ d → cast-ᵍ-inv p
    (proj₂ (ev (Cast (≈₀-sym p) u) (Cast (≈₀-sym p) v)
      (trans (Cast-pres-flat (≈₀-sym p) u)
        (trans eq (sym (Cast-pres-flat (≈₀-sym p) v)))))
      (cast-ᵖ (≈₀-sym p) _ _ d))))

stable-cast : ∀ {r s₀ : RE} (p : r ≈₀ s₀) → Stable r → Stable s₀
stable-cast p (stable ev) = stable (stable-cast-ev p ev)

```

```agda
-- Strict-prefix completion: a completed equality with a strict length
-- inequality yields a nonempty shifted split.
length-cons-<nil : ∀ {A : Set} {c : A} {xs : List A} →
  length (c ∷ xs) Nat.< zero → ⊥
length-cons-<nil ()

mutual
  strictPrefixOfCompletion : ∀ {x y z w : List Char}
    → x ++ z ≡ y ++ w
    → length x Nat.< length y
    → Σ (List Char) λ p → (p ≢ []) × (y ≡ x ++ p) × (z ≡ p ++ w)
  strictPrefixOfCompletion {x = x} {y = y} {z = z} {w = w} eq h with x | y
  ... | [] | [] = ⊥-elim (<-irrefl refl h)
  ... | [] | y ∷ ys =
    y ∷ ys , (λ { () }) , refl , eq
  ... | x ∷ xs | [] = ⊥-elim (length-cons-<nil {c = x} {xs = xs} h)
  ... | x ∷ xs | y ∷ ys = strictPrefixCons {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w} eq h

  strictPrefixCons-go : ∀ {x y : Char} {xs ys z w : List Char}
    (gap : List Char) → (x ≡ y) → (ys ≡ xs ++ gap) →
    ((y ∷ ys) ≡ (x ∷ xs) ++ gap)
  strictPrefixCons-go {x = x} {y = y} {xs = xs} {ys = ys} gap
    c≡d hxy =
    trans (cong (λ q → y ∷ q) hxy)
      (cong (λ q → q ∷ (xs ++ gap)) (sym c≡d))

  strictPrefixCons : ∀ {x y : Char} {xs ys z w : List Char}
    → (x ∷ xs) ++ z ≡ (y ∷ ys) ++ w
    → length (x ∷ xs) Nat.< length (y ∷ ys)
    → Σ (List Char) λ p → (p ≢ []) × ((y ∷ ys) ≡ (x ∷ xs) ++ p) × (z ≡ p ++ w)
  strictPrefixCons {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w} eq h with ListProperties.∷-injectiveˡ eq | ListProperties.∷-injectiveʳ eq
  ... | c≡d | eq' with strictPrefixOfCompletion {x = xs} {y = ys} {z = z} {w = w} eq' (Nat.s<s⁻¹ h)
  ...   | p , hp , hxy , hzw = p , hp , strictPrefixCons-go
    {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w} p c≡d hxy , hzw

strictPrefixOfCompletion' : (x y z w : List Char) →
  x ++ z ≡ y ++ w → length x Nat.< length y →
  Σ (List Char) λ p → (p ≢ []) × (y ≡ x ++ p) × (z ≡ p ++ w)
strictPrefixOfCompletion' x y z w eq h =
  strictPrefixOfCompletion {x = x} {y = y} {z = z} {w = w} eq h

shortCompletion→shiftWitness : ∀ {l s t : RE} {u : U l} {v : U s} {z w : U t}
  → proj₁ (flat u) ++ proj₁ (flat z) ≡ proj₁ (flat v) ++ proj₁ (flat w)
  → length (proj₁ (flat u)) Nat.< length (proj₁ (flat v))
  → ShiftCompletion.ShiftWitness l s t
shortCompletion→shiftWitness {l} {s} {t} {u} {v} {z} {w} eq h =
  let p , hp , hxy , hzw = strictPrefixOfCompletion' (proj₁ (flat u)) (proj₁ (flat v)) (proj₁ (flat z)) (proj₁ (flat w)) eq h
  in ShiftCompletion.shift-witness u v z w p hp hxy hzw

```

```agda
length-positive : ∀ {A : Set} {p : List A} → p ≢ [] → 1 Nat.≤ length p
length-positive {p = []} hp = ⊥-elim (hp refl)
length-positive {p = c ∷ p} _ = s≤s z≤n

choiceShortBad : ∀ {l s t : RE} {loc : ℕ}
  → ShiftCompletion.ShiftWitness l s t → ShortBad (l + s ` loc) t
choiceShortBad {l = l} {s = s} {t = t} {loc = loc}
  (ShiftCompletion.shift-witness x y z w p hp hxy hzw) =
  LeftU x , RightU y , z , w , wordEq , inj₁ (hlen , greedy)
  where
    left-word : proj₁ (flat (LeftU {l} {s} {loc} x)) ≡ proj₁ (flat x)
    left-word = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x}

    right-word : proj₁ (flat (RightU {l} {s} {loc} y)) ≡ proj₁ (flat y)
    right-word = flat-RightU-word {l = l} {s = s} {loc = loc} {x = y}

    wordEq : proj₁ (flat (LeftU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
      proj₁ (flat (RightU {l} {s} {loc} y)) ++ proj₁ (flat w)
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) left-word)
      (trans (cong (λ q → proj₁ (flat x) ++ q) hzw)
        (trans (sym (++-assoc (proj₁ (flat x)) p (proj₁ (flat w))))
          (trans (sym (cong (λ q → q ++ proj₁ (flat w)) hxy))
            (cong (λ q → q ++ proj₁ (flat w)) (sym right-word)))))

    hlen : length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.<
      length (proj₁ (flat (RightU {l} {s} {loc} y)))
    hlen = subst₂ (λ a b → a Nat.< b) (sym (cong length left-word))
      (sym (trans (cong length right-word)
        (trans (cong length hxy) (length-++ (proj₁ (flat x)) {ys = p}))))
      (NatProperties.m<m+n (length (proj₁ (flat x))) (length-positive hp))

    greedy : (l + s ` loc) ⊢ LeftU {l} {s} {loc} x >ᵍ
      RightU {l} {s} {loc} y
    greedy = GreedyOrder.sub GreedyOrder.choice-lr

CrossShortBad : (l s t : RE) (loc : ℕ) → Set
CrossShortBad l s t loc = Σ (U l) λ x → Σ (U s) λ y → Σ (U t) λ z → Σ (U t) λ w →
  (proj₁ (flat x) ++ proj₁ (flat z) ≡ proj₁ (flat y) ++ proj₁ (flat w)) ×
  (length (proj₁ (flat x)) Nat.< length (proj₁ (flat y)) ×
    ((l + s ` loc) ⊢ LeftU {l} {s} {loc} x >ᵍ RightU {l} {s} {loc} y))

choiceCrossShortBad : ∀ {l s t : RE} {loc : ℕ}
  → ShiftCompletion.ShiftWitness l s t → CrossShortBad l s t loc
choiceCrossShortBad {l = l} {s = s} {t = t} {loc = loc}
  (ShiftCompletion.shift-witness x y z w p hp hxy hzw) =
  x , y , z , w , wordEq , hlen , greedy
  where
    left-word : proj₁ (flat (LeftU {l} {s} {loc} x)) ≡ proj₁ (flat x)
    left-word = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x}

    right-word : proj₁ (flat (RightU {l} {s} {loc} y)) ≡ proj₁ (flat y)
    right-word = flat-RightU-word {l = l} {s = s} {loc = loc} {x = y}

    wordEq : proj₁ (flat x) ++ proj₁ (flat z) ≡ proj₁ (flat y) ++ proj₁ (flat w)
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) left-word)
      (trans (cong (λ q → proj₁ (flat x) ++ q) hzw)
        (trans (sym (++-assoc (proj₁ (flat x)) p (proj₁ (flat w))))
          (trans (sym (cong (λ q → q ++ proj₁ (flat w)) hxy))
            (cong (λ q → q ++ proj₁ (flat w)) (sym right-word)))))

    hlen : length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))
    hlen = subst₂ (λ a b → a Nat.< b) (sym (cong length left-word))
      (sym (trans (cong length right-word)
        (trans (cong length hxy) (length-++ (proj₁ (flat x)) {ys = p}))))
      (NatProperties.m<m+n (length (proj₁ (flat x))) (length-positive hp))

    greedy : (l + s ` loc) ⊢ LeftU {l} {s} {loc} x >ᵍ RightU {l} {s} {loc} y
    greedy = GreedyOrder.sub GreedyOrder.choice-lr

crossShortBad→shiftWitness : ∀ {l s t : RE} {loc : ℕ}
  → CrossShortBad l s t loc → ShiftCompletion.ShiftWitness l s t
crossShortBad→shiftWitness {l = l} {s = s} {t = t} {loc = loc}
  (x , y , z , w , eq , hlen , greedy) =
  shortCompletion→shiftWitness {l = l} {s = s} {t = t}
    {u = x} {v = y} {z = z} {w = w} eq hlen

crossShortBad? : ∀ {l s t : RE} {loc : ℕ}
  → Dec (ShiftCompletion.ShiftWitness l s t) → Dec (CrossShortBad l s t loc)
crossShortBad? {l = l} {s = s} {t = t} {loc = loc} d with d
... | yes w = yes (choiceCrossShortBad w)
... | no ¬w = no (λ cw → ¬w (crossShortBad→shiftWitness cw))

```

```agda
length-transport : ∀ {r q : RE} {u v : U r}
  (f : U r → U q)
  (efa : proj₁ (flat (f u)) ≡ proj₁ (flat u))
  (efb : proj₁ (flat (f v)) ≡ proj₁ (flat v)) →
  length (proj₁ (flat u)) Nat.< length (proj₁ (flat v)) → length (proj₁ (flat (f u))) Nat.< length (proj₁ (flat (f v)))
length-transport {u = u} {v = v} f efa efb h =
  subst (λ n → n Nat.< length (proj₁ (flat (f v)))) (sym (cong length efa))
    (subst (λ n → length (proj₁ (flat u)) Nat.< n) (sym (cong length efb)) h)

length-transport-inv : ∀ {r q : RE} {u v : U r}
  (f : U r → U q)
  (efa : proj₁ (flat (f u)) ≡ proj₁ (flat u))
  (efb : proj₁ (flat (f v)) ≡ proj₁ (flat v)) →
  length (proj₁ (flat (f u))) Nat.< length (proj₁ (flat (f v))) →
  length (proj₁ (flat u)) Nat.< length (proj₁ (flat v))
length-transport-inv {u = u} {v = v} f efa efb h =
  subst (λ n → length (proj₁ (flat u)) Nat.< n) (cong length efb)
    (subst (λ n → n Nat.< length (proj₁ (flat (f v)))) (cong length efa) h)

length-transport-inv₂ : ∀ {r₁ r₂ q₁ q₂ : RE} {u : U r₁} {v : U r₂}
  (f : U r₁ → U q₁) (g : U r₂ → U q₂)
  (efa : proj₁ (flat (f u)) ≡ proj₁ (flat u))
  (efb : proj₁ (flat (g v)) ≡ proj₁ (flat v)) →
  length (proj₁ (flat (f u))) Nat.< length (proj₁ (flat (g v))) →
  length (proj₁ (flat u)) Nat.< length (proj₁ (flat v))
length-transport-inv₂ {u = u} {v = v} f g efa efb h =
  subst (λ n → length (proj₁ (flat u)) Nat.< n) (cong length efb)
    (subst (λ n → n Nat.< length (proj₁ (flat (g v)))) (cong length efa) h)

shortBad-choice-left : ∀ {l s t : RE} {loc : ℕ}
  → ShortBad l t → ShortBad (l + s ` loc) t
shortBad-choice-left {l = l} {s = s} {t = t} {loc = loc}
  (u , v , z , w , eq , inj₁ (h , dg)) =
  LeftU u , LeftU v , z , w , wordEq , inj₁ (hlen , GreedyOrder.sub (GreedyOrder.choice-ll dg))
  where
    lw-u = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = u}
    lw-v = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) lw-u)
      (trans eq (sym (cong (λ q → q ++ proj₁ (flat w)) lw-v)))
    hlen = length-transport {r = l} {q = l + s ` loc} {u = u} {v = v} (LeftU {l} {s} {loc}) lw-u lw-v h
shortBad-choice-left {l = l} {s = s} {t = t} {loc = loc}
  (u , v , z , w , eq , inj₂ (h , dvg)) =
  LeftU u , LeftU v , z , w , wordEq , inj₂ (hlen , GreedyOrder.sub (GreedyOrder.choice-ll dvg))
  where
    lw-u = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = u}
    lw-v = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) lw-u)
      (trans eq (sym (cong (λ q → q ++ proj₁ (flat w)) lw-v)))
    hlen = length-transport {r = l} {q = l + s ` loc} {u = v} {v = u} (LeftU {l} {s} {loc}) lw-v lw-u h

shortBad-choice-right : ∀ {l s t : RE} {loc : ℕ}
  → ShortBad s t → ShortBad (l + s ` loc) t
shortBad-choice-right {l = l} {s = s} {t = t} {loc = loc}
  (u , v , z , w , eq , inj₁ (h , dg)) =
  RightU u , RightU v , z , w , wordEq , inj₁ (hlen , GreedyOrder.sub (GreedyOrder.choice-rr dg))
  where
    rw-u = flat-RightU-word {l = l} {s = s} {loc = loc} {x = u}
    rw-v = flat-RightU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) rw-u)
      (trans eq (sym (cong (λ q → q ++ proj₁ (flat w)) rw-v)))
    hlen = length-transport {r = s} {q = l + s ` loc} {u = u} {v = v} (RightU {l} {s} {loc}) rw-u rw-v h
shortBad-choice-right {l = l} {s = s} {t = t} {loc = loc}
  (u , v , z , w , eq , inj₂ (h , dvg)) =
  RightU u , RightU v , z , w , wordEq , inj₂ (hlen , GreedyOrder.sub (GreedyOrder.choice-rr dvg))
  where
    rw-u = flat-RightU-word {l = l} {s = s} {loc = loc} {x = u}
    rw-v = flat-RightU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (cong (λ q → q ++ proj₁ (flat z)) rw-u)
      (trans eq (sym (cong (λ q → q ++ proj₁ (flat w)) rw-v)))
    hlen = length-transport {r = s} {q = l + s ` loc} {u = v} {v = u} (RightU {l} {s} {loc}) rw-v rw-u h

data ShortBadCase (l s t : RE) (loc : ℕ) : Set where
  left : ShortBad l t → ShortBadCase l s t loc
  right : ShortBad s t → ShortBadCase l s t loc
  cross : ShiftCompletion.ShiftWitness l s t → ShortBadCase l s t loc

shortBadCase : ∀ {l s t : RE} {loc : ℕ}
  → ShortBad (l + s ` loc) t → ShortBadCase l s t loc
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (LeftU u , LeftU v , z , w , eq , inj₁ (h , GreedyOrder.sub (GreedyOrder.choice-ll dg))) =
  left (u , v , z , w , wordEq , inj₁ (hlen , dg))
  where
    lw-u = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = u}
    lw-v = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat z)) lw-u))
      (trans eq (cong (λ q → q ++ proj₁ (flat w)) lw-v))
    hlen = length-transport-inv {r = l} {q = l + s ` loc} {u = u} {v = v}
      (LeftU {l} {s} {loc}) lw-u lw-v h
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (LeftU u , LeftU v , z , w , eq , inj₂ (h , GreedyOrder.sub (GreedyOrder.choice-ll dvg))) =
  left (u , v , z , w , wordEq , inj₂ (hlen , dvg))
  where
    lw-u = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = u}
    lw-v = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat z)) lw-u))
      (trans eq (cong (λ q → q ++ proj₁ (flat w)) lw-v))
    hlen = length-transport-inv {r = l} {q = l + s ` loc} {u = v} {v = u}
      (LeftU {l} {s} {loc}) lw-v lw-u h
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (RightU u , RightU v , z , w , eq , inj₁ (h , GreedyOrder.sub (GreedyOrder.choice-rr dg))) =
  right (u , v , z , w , wordEq , inj₁ (hlen , dg))
  where
    rw-u = flat-RightU-word {l = l} {s = s} {loc = loc} {x = u}
    rw-v = flat-RightU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat z)) rw-u))
      (trans eq (cong (λ q → q ++ proj₁ (flat w)) rw-v))
    hlen = length-transport-inv {r = s} {q = l + s ` loc} {u = u} {v = v}
      (RightU {l} {s} {loc}) rw-u rw-v h
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (RightU u , RightU v , z , w , eq , inj₂ (h , GreedyOrder.sub (GreedyOrder.choice-rr dvg))) =
  right (u , v , z , w , wordEq , inj₂ (hlen , dvg))
  where
    rw-u = flat-RightU-word {l = l} {s = s} {loc = loc} {x = u}
    rw-v = flat-RightU-word {l = l} {s = s} {loc = loc} {x = v}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat z)) rw-u))
      (trans eq (cong (λ q → q ++ proj₁ (flat w)) rw-v))
    hlen = length-transport-inv {r = s} {q = l + s ` loc} {u = v} {v = u}
      (RightU {l} {s} {loc}) rw-v rw-u h
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (LeftU x , RightU y , z , w , eq , inj₁ (h , GreedyOrder.sub GreedyOrder.choice-lr)) =
  cross (crossShortBad→shiftWitness {l = l} {s = s} {t = t} {loc = loc}
    (x , y , z , w , wordEq , hlen , GreedyOrder.sub GreedyOrder.choice-lr))
  where
    lw-x = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x}
    rw-y = flat-RightU-word {l = l} {s = s} {loc = loc} {x = y}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat z)) lw-x))
      (trans eq (cong (λ q → q ++ proj₁ (flat w)) rw-y))
    hlen = length-transport-inv₂ {r₁ = l} {r₂ = s} {q₁ = l + s ` loc} {q₂ = l + s ` loc}
      {u = x} {v = y} (LeftU {l} {s} {loc}) (RightU {l} {s} {loc}) lw-x rw-y h
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (LeftU x , RightU y , z , w , eq , inj₂ (h , GreedyOrder.sub ())) -- = -- rhs is not needed for absurd pattern
  -- ⊥-elim (λ { () })
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (RightU x , LeftU y , z , w , eq , inj₁ (h , GreedyOrder.sub ())) -- = -- rhs is not needed for absurd pattern
  -- ⊥-elim (λ { () })
shortBadCase {l = l} {s = s} {t = t} {loc = loc}
  (RightU x , LeftU y , z , w , eq , inj₂ (h , GreedyOrder.sub GreedyOrder.choice-lr)) =
  cross (crossShortBad→shiftWitness {l = l} {s = s} {t = t} {loc = loc}
    (y , x , w , z , wordEq , hlen , GreedyOrder.sub GreedyOrder.choice-lr))
  where
    lw-y = flat-LeftU-word {l = l} {s = s} {loc = loc} {x = y}
    rw-x = flat-RightU-word {l = l} {s = s} {loc = loc} {x = x}
    wordEq = trans (sym (cong (λ q → q ++ proj₁ (flat w)) lw-y))
      (trans (sym eq) (cong (λ q → q ++ proj₁ (flat z)) rw-x))
    hlen = length-transport-inv₂ {r₁ = l} {r₂ = s} {q₁ = l + s ` loc} {q₂ = l + s ` loc}
      {u = y} {v = x} (LeftU {l} {s} {loc}) (RightU {l} {s} {loc}) lw-y rw-x h

shortBadCase-no : ∀ {l s t : RE} {loc : ℕ}
  → ShortBadCase l s t loc → (¬ ShortBad l t) → (¬ ShortBad s t)
  → (¬ ShiftCompletion.ShiftWitness l s t) → ⊥
shortBadCase-no (left b) ¬l _ _ = ¬l b
shortBadCase-no (right b) _ ¬s _ = ¬s b
shortBadCase-no (cross w) _ _ ¬w = ¬w w

shortBadChoice? : ∀ (l s t : RE) (loc : ℕ)
  → Dec (ShortBad l t) → Dec (ShortBad s t)
  → Dec (ShortBad (l + s ` loc) t)
shortBadChoice? l s t loc dl ds with dl | ds
... | yes b | _ = yes (shortBad-choice-left b)
... | no ¬l | yes b = yes (shortBad-choice-right b)
... | no ¬l | no ¬s with ShiftCompletion.shiftWitness? l s t
...   | yes w = yes (choiceShortBad w)
...   | no ¬w = no λ parent → shortBadCase-no (shortBadCase parent) ¬l ¬s ¬w

```

```agda
ShortCondition : ∀ (r : RE) (u v : U r) → Set
ShortCondition r u v =
  (length (proj₁ (flat u)) Nat.< length (proj₁ (flat v)) × (r ⊢ u >ᵍ v)) ⊎
   (length (proj₁ (flat v)) Nat.< length (proj₁ (flat u)) × (r ⊢ v >ᵍ u))

shortBadCondition-lt : ∀ (r : RE) (u v : U r)
  → length (proj₁ (flat u)) Nat.< length (proj₁ (flat v)) → Dec (ShortCondition r u v)
shortBadCondition-lt r u v h with dec-ᵍ-all r u v
... | yes dg = yes (inj₁ (h , dg))
... | no ¬dg = no λ {
  (inj₁ (h' , dg)) → ¬dg dg
  ; (inj₂ (h' , dvg)) → ⊥-elim (<-asym h h') }

shortBadCondition-eq : ∀ (r : RE) (u v : U r)
  → length (proj₁ (flat u)) ≡ length (proj₁ (flat v)) → Dec (ShortCondition r u v)
shortBadCondition-eq r u v eq = no λ {
  (inj₁ (h , dg)) → ⊥-elim (<⇒≢ h eq)
  ; (inj₂ (h , dvg)) → ⊥-elim (<⇒≢ h (sym eq)) }

shortBadCondition-gt : ∀ (r : RE) (u v : U r)
  → length (proj₁ (flat v)) Nat.< length (proj₁ (flat u)) → Dec (ShortCondition r u v)
shortBadCondition-gt r u v h with dec-ᵍ-all r v u
... | yes dvg = yes (inj₂ (h , dvg))
... | no ¬dvg = no λ {
  (inj₁ (h' , dg)) → ⊥-elim (<-asym h h')
  ; (inj₂ (h' , dvg')) → ¬dvg dvg' }

shortBadCondition? : ∀ (r : RE) (u v : U r) → Dec (ShortCondition r u v)
shortBadCondition? r u v with Iso.tri (length (proj₁ (flat u))) (length (proj₁ (flat v)))
... | inj₁ h = shortBadCondition-lt r u v h
... | inj₂ (inj₁ eq) = shortBadCondition-eq r u v eq
... | inj₂ (inj₂ h) = shortBadCondition-gt r u v h

quadShortBad : (r t : RE) → Quad r t → Set
quadShortBad r t (u , v , z , w) =
  (proj₁ (flat u) ++ proj₁ (flat z) ≡ proj₁ (flat v) ++ proj₁ (flat w)) ×
  ShortCondition r u v

quadShortBad? : (r t : RE) → (q : Quad r t) → Dec (quadShortBad r t q)
quadShortBad? r t (u , v , z , w) with word-≟ (proj₁ (flat u) ++ proj₁ (flat z))
  (proj₁ (flat v) ++ proj₁ (flat w)) | shortBadCondition? r u v
... | yes eq | yes cond = yes (eq , cond)
... | no ¬eq | _ = no λ { (eq , cond) → ¬eq eq }
... | yes eq | no ¬cond = no λ { (eq , cond) → ¬cond cond }

quadShortBad-sound : ∀ {r t : RE} {sf : Decide.StarFree r} {st : Decide.StarFree t} →
  ExistsIn (quadShortBad r t) (quads r sf t st) → ShortBad r t
quadShortBad-sound ((u , v , z , w) , _ , (eq , cond)) = u , v , z , w , eq , cond

quadShortBad-complete : ∀ {r t : RE} {sf : Decide.StarFree r} {st : Decide.StarFree t} →
  ShortBad r t → ExistsIn (quadShortBad r t) (quads r sf t st)
quadShortBad-complete {r} {t} {sf} {st} (u , v , z , w , eq , cond) =
  (u , v , z , w) ,
    quad-member (MinGap.allTrees∈ r sf u) (MinGap.allTrees∈ r sf v)
      (MinGap.allTrees∈ t st z) (MinGap.allTrees∈ t st w) , eq , cond

shortBadStarFree? : (r : RE) → (sf : Decide.StarFree r) →
  (t : RE) → (st : Decide.StarFree t) → Dec (ShortBad r t)
shortBadStarFree? r sf t st with exists? (quadShortBad r t)
  (quadShortBad? r t) (quads r sf t st)
... | yes q = yes (quadShortBad-sound q)
... | no ¬e = no (λ b → ¬e (quadShortBad-complete b))

sf-of-yes : ∀ {r : RE} (d : Dec (Decide.StarFree r)) → isYes d ≡ true → Decide.StarFree r
sf-of-yes (yes sf) _ = sf
sf-of-yes (no ¬sf) ()

sf-sepx : Decide.StarFree RobustExamples.sepx
sf-sepx = sf-of-yes (Decide.sf? RobustExamples.sepx) refl

test-shortBad-aa : isNo (shortBadStarFree? Iso.aa sf-aa ε Decide.sf-ε) ≡ true
test-shortBad-aa = refl

test-shortBad-b+b : isNo (shortBadStarFree? Iso.b+b sf-b+b ε Decide.sf-ε) ≡ true
test-shortBad-b+b = refl

test-shortBad-robex : isNo (shortBadStarFree? RobustExamples.robex sf-robex ε Decide.sf-ε) ≡ true
test-shortBad-robex = refl

test-shortBad-sepx : isNo (shortBadStarFree? RobustExamples.sepx sf-sepx ε Decide.sf-ε) ≡ true
test-shortBad-sepx = refl

test-shortBad-example : isYes
  (shortBadStarFree? badExample-r badExample-sf-r badExample-t badExample-sf-t) ≡ true
test-shortBad-example = refl

```

```agda
-- A total decision procedure for greedy completion witnesses.  The bound
-- from `gbBound` is used only to select a finite set of words; every parse
-- tree of each such word is then enumerated by the LNE derivative.

gbQuadList4 : ∀ {A B C D : Set} → List A → List B → List C → List D →
  List (A × B × C × D)
gbQuadList4 as bs cs ds = concatMap (λ a →
  concatMap (λ b →
    concatMap (λ c → List.map (λ d → (a , b , c , d)) ds) cs) bs) as

gbQuadList4-member : ∀ {A B C D : Set} {a : A} {b : B} {c : C} {d : D}
  {as : List A} {bs : List B} {cs : List C} {ds : List D}
  → Any (_≡_ a) as → Any (_≡_ b) bs → Any (_≡_ c) cs → Any (_≡_ d) ds
  → Any (_≡_ (a , b , c , d)) (gbQuadList4 as bs cs ds)
gbQuadList4-member ha hb hc hd =
  Finite.∈-concatMap ha
    (Finite.∈-concatMap hb
      (Finite.∈-concatMap hc (Finite.∈-map hd)))

gbTreesUpTo : (r : RE) → ℕ → List (U r)
gbTreesUpTo r n = concatMap (λ w → LNEPD.parseAll[ r , w ])
  (wordsUpTo (Finite.charsOf r) n)

gbTreeUpTo-member : ∀ {r : RE} {n : ℕ} {u : U r}
  → length (proj₁ (flat u)) ≤ n → Any (_≡_ u) (gbTreesUpTo r n)
gbTreeUpTo-member {r} {n} {u} hu =
  let w = proj₁ (flat u)
      hwords = wordsUpTo-complete (Finite.charsOf r) w n (flat-chars u) hu
      hparse : Any (_≡_ u) (LNEPD.parseAll[ r , w ])
      hparse = proj₂ (LNEPD.parseAll-complete u)
  in Finite.∈-concatMap hwords hparse

gbQuadTrees : (r t : RE) → ℕ → List (U r × U r × U t × U t)
gbQuadTrees r t n = gbQuadList4 (gbTreesUpTo r n) (gbTreesUpTo r n)
  (gbTreesUpTo t n) (gbTreesUpTo t n)

gbQuadGBad : (r t : RE) → (U r × U r × U t × U t) → Set
gbQuadGBad r t (u , v , z , w) =
  (proj₁ (flat u) ++ proj₁ (flat z) ≡
   proj₁ (flat v) ++ proj₁ (flat w)) × (r ⊢ u >ᵍ v)

gbQuadGBad? : (r t : RE) → (q : U r × U r × U t × U t) → Dec (gbQuadGBad r t q)
gbQuadGBad? r t (u , v , z , w) with word-≟
    (proj₁ (flat u) ++ proj₁ (flat z))
    (proj₁ (flat v) ++ proj₁ (flat w)) | dec-ᵍ-all r u v
... | yes eq | yes dg = yes (eq , dg)
... | no ¬eq | _ = no λ { (eq , dg) → ¬eq eq }
... | yes eq | no ¬dg = no λ { (eq , dg) → ¬dg dg }

GBadExists : (r t : RE) → ℕ → Set
GBadExists r t n = Σ (U r × U r × U t × U t) λ q →
  Any (_≡_ q) (gbQuadTrees r t n) × gbQuadGBad r t q

gbExistsQuad? : ∀ {A : Set} (P : A → Set) → (∀ x → Dec (P x)) →
  (xs : List A) → Dec (Σ A λ x → Any (_≡_ x) xs × P x)
gbExistsQuad? P P? [] = no (λ { (x , ()) })
gbExistsQuad? P P? (x ∷ xs) with P? x | gbExistsQuad? P P? xs
... | yes px | _ = yes (x , here refl , px)
... | no ¬px | yes (y , y∈ , py) = yes (y , there y∈ , py)
... | no ¬px | no ¬rest = no λ
  { (z , here eq , pz) → ¬px (subst P eq pz)
  ; (z , there z∈ , pz) → ¬rest (z , z∈ , pz) }

gbadExists? : (r t : RE) → (n : ℕ) → Dec (GBadExists r t n)
gbadExists? r t n = gbExistsQuad? (gbQuadGBad r t) (gbQuadGBad? r t) (gbQuadTrees r t n)

gbadExists→GBad : ∀ {r t : RE} {n : ℕ} → GBadExists r t n → GBad r t
gbadExists→GBad {r} {t} {n} ((u , v , z , w) , _ , (eq , dg)) =
  u , v , z , w , eq , dg

gbLengthLeft≤ : ∀ {A : Set} {n : ℕ} (xs ys : List A)
  → length (xs ++ ys) ≤ n → length xs ≤ n
gbLengthLeft≤ {A = A} {n = n} xs ys le =
  NatProperties.m+n≤o⇒m≤o (length xs)
    (subst (λ k → k ≤ n) (ListProperties.length-++ xs {ys = ys}) le)

gbLengthRight≤ : ∀ {A : Set} {n : ℕ} (xs ys : List A)
  → length (xs ++ ys) ≤ n → length ys ≤ n
gbLengthRight≤ {A = A} {n = n} xs ys le =
  NatProperties.m+n≤o⇒n≤o (length xs)
    (subst (λ k → k ≤ n) (ListProperties.length-++ xs {ys = ys}) le)

gbBoundedGBad→Exists : ∀ {r t : RE} {n : ℕ} → BoundedGBad r t n → GBadExists r t n
gbBoundedGBad→Exists {r} {t} {n} (u , v , z , w , eq , dg , le1 , le2) =
  (u , v , z , w) ,
    gbQuadList4-member
      (gbTreeUpTo-member (gbLengthLeft≤ (proj₁ (flat u)) (proj₁ (flat z)) le1))
      (gbTreeUpTo-member (gbLengthLeft≤ (proj₁ (flat v)) (proj₁ (flat w)) le2))
      (gbTreeUpTo-member (gbLengthRight≤ (proj₁ (flat u)) (proj₁ (flat z)) le1))
      (gbTreeUpTo-member (gbLengthRight≤ (proj₁ (flat v)) (proj₁ (flat w)) le2)) ,
    eq , dg

gbad? : (r t : RE) → Dec (GBad r t)
gbad? r t with gbBound r t
... | n , b with gbadExists? r t n
...   | yes e = yes (gbadExists→GBad {n = n} e)
...   | no ¬e = no λ g → ¬e (gbBoundedGBad→Exists (b g))

```

The concatenation case split below keeps the parent length inequality together
with the head derivation.  In particular, the second head-length alternative
is the compensated `seq₁` case; it cannot be discarded or replaced by a child
witness without additional word-and-length evidence.

```agda
ShortBadForward : (r t : RE) → Set
ShortBadForward r t = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat u) ++ proj₁ (flat z) ≡
     proj₁ (flat v) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat u)) Nat.< length (proj₁ (flat v)) ×
      (r ⊢ u >ᵍ v))

shortBad→forward : ∀ {r t : RE} → ShortBad r t → ShortBadForward r t
shortBad→forward (u , v , z , w , eq , inj₁ (h , dg)) =
  u , v , z , w , eq , (h , dg)
shortBad→forward (u , v , z , w , eq , inj₂ (h , dg)) =
  v , u , w , z , sym eq , (h , dg)

forward→shortBad : ∀ {r t : RE} → ShortBadForward r t → ShortBad r t
forward→shortBad (u , v , z , w , eq , (h , dg)) =
  u , v , z , w , eq , inj₁ (h , dg)

Seq1ShortBad : (l s t : RE) → (loc : ℕ) → Set
Seq1ShortBad l s t loc = Σ (U l) λ x → Σ (U l) λ y →
  Σ (U s) λ z → Σ (U s) λ w → Σ (U t) λ z' → Σ (U t) λ w' →
    (l ⊢ x >ᵍ y) ×
    ((length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))) ⊎
     (length (proj₁ (flat y)) Nat.≤ length (proj₁ (flat x)))) ×
    (proj₁ (flat (PairU {l} {s} {loc} x z)) ++ proj₁ (flat z') ≡
     proj₁ (flat (PairU {l} {s} {loc} y w)) ++ proj₁ (flat w')) ×
    (length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.<
     length (proj₁ (flat (PairU {l} {s} {loc} y w))))

seq1ShortBad→forward : ∀ {l s t : RE} {loc : ℕ} →
  Seq1ShortBad l s t loc → ShortBadForward (l ● s ` loc) t
seq1ShortBad→forward {l} {s} {t} {loc}
  (x , y , z , w , z' , w' , d , _ , eq , h) =
  PairU {l} {s} {loc} x z , PairU {l} {s} {loc} y w , z' , w' ,
    eq , (h , GreedyOrder.sub (GreedyOrder.seq₁ d))

seq1ShortBad→shortBad : ∀ {l s t : RE} {loc : ℕ} →
  Seq1ShortBad l s t loc → ShortBad (l ● s ` loc) t
seq1ShortBad→shortBad b = forward→shortBad (seq1ShortBad→forward b)

bad-pair-right-len< : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z w : U s}
  → x ≡ y →
  length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.<
  length (proj₁ (flat (PairU {l} {s} {loc} y w))) →
  length (proj₁ (flat z)) Nat.< length (proj₁ (flat w))
bad-pair-right-len< {l = l} {s = s} {loc = loc} {x = x} {z = z} {w = w} refl h =
  NatProperties.+-cancelˡ-< (length (proj₁ (flat x)))
    (length (proj₁ (flat z))) (length (proj₁ (flat w)))
    (subst₂ Nat._<_
      (StarBound.flat-PairU-len {l} {s} {loc} {x} {z})
      (StarBound.flat-PairU-len {l} {s} {loc} {x} {w}) h)

shortBadForward-tail-lift : ∀ {l s t : RE} {loc : ℕ} →
  ShortBadForward s t → ShortBadForward (l ● s ` loc) t
shortBadForward-tail-lift {l} {s} {t} {loc}
  (z , w , z' , w' , eq , (h , dg)) =
  let x = StarBound.anyTree l
  in PairU {l} {s} {loc} x z , PairU {l} {s} {loc} x w , z' , w' ,
    word , (parentLen , GreedyOrder.sub (GreedyOrder.seq₂ refl dg))
  where
    word : proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) z)) ++
      proj₁ (flat z') ≡
      proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) w)) ++
      proj₁ (flat w')
    word = trans (ListProperties.++-assoc
        (proj₁ (flat (StarBound.anyTree l)))
        (proj₁ (flat z)) (proj₁ (flat z')))
      (trans (cong (λ q → proj₁ (flat (StarBound.anyTree l)) ++ q) eq)
        (sym (ListProperties.++-assoc (proj₁ (flat (StarBound.anyTree l)))
          (proj₁ (flat w)) (proj₁ (flat w')))))
    parentLen : length (proj₁ (flat (PairU {l} {s} {loc}
        (StarBound.anyTree l) z))) Nat.<
      length (proj₁ (flat (PairU {l} {s} {loc}
        (StarBound.anyTree l) w)))
    parentLen = Iso.PairL-< {l = l} {s = s} {loc = loc}
      {x = z} {y = w} {w = StarBound.anyTree l} h

shortBad-tail-lift : ∀ {l s t : RE} {loc : ℕ} →
  ShortBad s t → ShortBad (l ● s ` loc) t
shortBad-tail-lift b =
  forward→shortBad (shortBadForward-tail-lift (shortBad→forward b))

shortBadForward-concat : ∀ {l s t : RE} {loc : ℕ} →
  ShortBadForward (l ● s ` loc) t →
  ShortBad s t ⊎ Seq1ShortBad l s t loc
shortBadForward-concat {l} {s} {t} {loc}
  (PairU x z , PairU y w , z' , w' , eq , (h ,
    GreedyOrder.sub (GreedyOrder.seq₁ d))) =
  inj₂ (x , y , z , w , z' , w' , d ,
    headRelation , eq , h)
  where
    headRelation :
      (length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))) ⊎
      (length (proj₁ (flat y)) Nat.≤ length (proj₁ (flat x)))
    headRelation with Iso.tri (length (proj₁ (flat x))) (length (proj₁ (flat y)))
    ... | inj₁ hxy = inj₁ hxy
    ... | inj₂ (inj₁ exy) =
      inj₂ (subst (λ n → length (proj₁ (flat y)) Nat.≤ n)
        (sym exy) NatProperties.≤-refl)
    ... | inj₂ (inj₂ hyx) = inj₂ (NatProperties.<⇒≤ hyx)
shortBadForward-concat {l} {s} {t} {loc}
  (PairU x z , PairU y w , z' , w' , eq , (h ,
    GreedyOrder.sub (GreedyOrder.seq₂ e dg))) =
  inj₁ (forward→shortBad
    (z , w , z' , w' ,
      bad-concat-right-word {l} {s} {t} {loc} e eq ,
      (bad-pair-right-len< {l = l} {s = s} {loc = loc}
        {x = x} {y = y} {z = z} {w = w} e h , dg)))

shortBad-concat : ∀ {l s t : RE} {loc : ℕ} →
  ShortBad (l ● s ` loc) t → ShortBad s t ⊎ Seq1ShortBad l s t loc
shortBad-concat b = shortBadForward-concat (shortBad→forward b)

shortBadConcatCase→shortBad : ∀ {l s t : RE} {loc : ℕ} →
  (ShortBad s t ⊎ Seq1ShortBad l s t loc) →
  ShortBad (l ● s ` loc) t
shortBadConcatCase→shortBad (inj₁ b) = shortBad-tail-lift b
shortBadConcatCase→shortBad (inj₂ b) = seq1ShortBad→shortBad b
```

The compensated word decomposition below is a normal form, not by itself a
decision procedure.  It separates the short-head and compensated cases and
also handles an empty head gap by using the other nonempty shift.

```agda
equalLengthCompletion : ∀ {A : Set} {x y a b : List A}
  → x ++ a ≡ y ++ b → length x ≡ length y → x ≡ y × a ≡ b
equalLengthCompletion {x = []} {y = []} eq h = refl , eq
equalLengthCompletion {x = []} {y = _ ∷ _} _ () -- = ⊥-elim (λ { () }) -- rhs is not needed for absurd pattern 
equalLengthCompletion {x = _ ∷ _} {y = []} _ () -- = ⊥-elim (λ { () }) -- rhs is not needed for absurd pattern 
equalLengthCompletion {x = c ∷ xs} {y = d ∷ ys} eq h
  with ListProperties.∷-injectiveˡ eq | ListProperties.∷-injectiveʳ eq
... | c≡d | eq' =
  let tail = equalLengthCompletion eq' (NatProperties.suc-injective h)
  in cong₂ _∷_ c≡d (proj₁ tail) , proj₂ tail

strictPrefixSwap : ∀ {x y a b : List Char}
  → x ++ a ≡ y ++ b → length y Nat.< length x →
  Σ (List Char) λ p → (x ≡ y ++ p) × (b ≡ p ++ a)
strictPrefixSwap {x = x} {y = y} {a = a} {b = b} eq h =
  proj₁ r , proj₁ (proj₂ (proj₂ r)) , proj₂ (proj₂ (proj₂ r))
  where
    r = strictPrefixOfCompletion' y x b a (sym eq) h

equalLengthPrefix : ∀ {x y a b : List Char}
  → x ++ a ≡ y ++ b → length y ≡ length x →
  Σ (List Char) λ p → (x ≡ y ++ p) × (b ≡ p ++ a)
equalLengthPrefix {x = x} {y = y} {a = a} {b = b} eq eqLen =
  let hxy , hab = equalLengthCompletion eq (sym eqLen)
  in [] , trans hxy (sym (ListProperties.++-identityʳ y)) , sym hab

prefixOfCompletion : ∀ {x y a b : List Char}
  → x ++ a ≡ y ++ b → length y Nat.≤ length x →
  Σ (List Char) λ p → (x ≡ y ++ p) × (b ≡ p ++ a)
prefixOfCompletion {x = x} {y = y} {a = a} {b = b} eq hle
  with Iso.tri (length y) (length x)
... | inj₁ hyx =
  strictPrefixSwap {x = x} {y = y} {a = a} {b = b} eq hyx
... | inj₂ (inj₁ eqLen) =
  equalLengthPrefix {x = x} {y = y} {a = a} {b = b} eq eqLen
... | inj₂ (inj₂ hxy) =
  ⊥-elim (NatProperties.<-irrefl refl
    (NatProperties.<-≤-trans hxy hle))

compensated-shift : ∀ {x y z w z' w' : List Char}
  → x ++ (z ++ z') ≡ y ++ (w ++ w') →
  length y Nat.≤ length x →
  length x Nat.+ length z Nat.< length y Nat.+ length w →
  Σ (List Char) λ q → Σ (List Char) λ p →
    (p ≢ []) × (x ≡ y ++ q) ×
    (w ≡ (q ++ z) ++ p) × (z' ≡ p ++ w')
compensated-shift {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'}
  eq hle h =
  q , proj₁ result , proj₁ (proj₂ result) , hxy , proj₁ (proj₂ (proj₂ result)) , proj₂ (proj₂ (proj₂ result))
  where
    r0 : Σ (List Char) λ p →
      (x ≡ y ++ p) × ((w ++ w') ≡ p ++ (z ++ z'))
    r0 = prefixOfCompletion {x = x} {y = y}
      {a = z ++ z'} {b = w ++ w'} eq hle
    q : List Char
    q = proj₁ r0
    hxy : x ≡ y ++ q
    hxy = proj₁ (proj₂ r0)
    hb : w ++ w' ≡ q ++ (z ++ z')
    hb = proj₂ (proj₂ r0)
    hb' : w ++ w' ≡ (q ++ z) ++ z'
    hb' = trans hb (sym (++-assoc q z z'))
    eq2 : (q ++ z) ++ z' ≡ w ++ w'
    eq2 = sym hb'
    hxlen : length x ≡ length y + length q
    hxlen = trans (cong length hxy) (ListProperties.length-++ y {ys = q})
    h' : length y + length q + length z Nat.< length y + length w
    h' = subst₂ Nat._<_ (cong₂ _+_ hxlen refl) refl h
    h'' : length y + (length q + length z) Nat.< length y + length w
    h'' = subst₂ Nat._<_
      (NatProperties.+-assoc (length y) (length q) (length z)) refl h'
    qlen0 : length q + length z Nat.< length w
    qlen0 = NatProperties.+-cancelˡ-< (length y)
      (length q + length z) (length w) h''
    qlen : length (q ++ z) Nat.< length w
    qlen = subst (λ n → n Nat.< length w)
      (sym (ListProperties.length-++ q {ys = z})) qlen0
    result : Σ (List Char) λ p →
      (p ≢ []) × (w ≡ (q ++ z) ++ p) × (z' ≡ p ++ w')
    result = strictPrefixOfCompletion' (q ++ z) w z' w' eq2 qlen

data HeadShiftWords (x y z w z' w' : List Char) : Set where
  shortWord : ∀ {q : List Char} → q ≢ [] → y ≡ x ++ q →
    z ++ z' ≡ q ++ (w ++ w') → HeadShiftWords x y z w z' w'
  compensatedWords : ∀ {q p : List Char} → p ≢ [] → x ≡ y ++ q →
    w ≡ (q ++ z) ++ p → z' ≡ p ++ w' → HeadShiftWords x y z w z' w'

shortHeadShiftWords : ∀ {x y z w z' w' : List Char}
  → x ++ z ++ z' ≡ y ++ w ++ w' → length x Nat.< length y →
  Σ (List Char) λ q → (q ≢ []) × (y ≡ x ++ q) ×
    (z ++ z' ≡ q ++ (w ++ w'))
shortHeadShiftWords {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'}
  eq h =
  strictPrefixOfCompletion' x y (z ++ z') (w ++ w') eq h

compensatedHeadShiftWords : ∀ {x y z w z' w' : List Char}
  → x ++ z ++ z' ≡ y ++ w ++ w' → length y Nat.≤ length x →
  length x Nat.+ length z Nat.< length y Nat.+ length w →
  HeadShiftWords x y z w z' w'
compensatedHeadShiftWords {x = x} {y = y} {z = z} {w = w}
  {z' = z'} {w' = w'} eq hle h =
  case compensated-shift {x = x} {y = y} {z = z} {w = w}
    {z' = z'} {w' = w'} eq hle h of λ {
    (q , p , hp , hxy , hw , hz') →
      compensatedWords {q = q} {p = p} hp hxy hw hz'
  }

headShiftWords : ∀ {x y z w z' w' : List Char}
  → x ++ z ++ z' ≡ y ++ w ++ w' →
  length x Nat.+ length z Nat.< length y Nat.+ length w →
  HeadShiftWords x y z w z' w'
headShiftWords {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'}
  eq h with Iso.tri (length x) (length y)
... | inj₁ hxy =
  case shortHeadShiftWords {x = x} {y = y} {z = z} {w = w}
    {z' = z'} {w' = w'} eq hxy of λ {
    (q , hp , hxy' , hzw) → shortWord {q = q} hp hxy' hzw
  }
... | inj₂ (inj₁ eqLen) =
  compensatedHeadShiftWords eq
    (subst (λ n → length y Nat.≤ n) (sym eqLen) NatProperties.≤-refl) h
... | inj₂ (inj₂ hyx) =
  compensatedHeadShiftWords eq (NatProperties.<⇒≤ hyx) h

shortPairWord : ∀ {s t : RE} {loc : ℕ}
  {z w : U s} {z' w' : U t} {q : List Char}
  → proj₁ (flat z) ++ proj₁ (flat z') ≡
    q ++ (proj₁ (flat w) ++ proj₁ (flat w')) →
  proj₁ (flat (PairU {l = s} {r = t} {loc = loc} z z')) ≡
    q ++ proj₁ (flat (PairU {l = s} {r = t} {loc = loc} w w'))
shortPairWord {s = s} {t = t} {loc = loc} {z = z} {w = w}
  {z' = z'} {w' = w'} {q = q} hzw =
  trans (flat-PairU-word {l = s} {s = t} {loc = loc} {x = z} {z = z'})
    (trans hzw (cong (λ a → q ++ a)
      (sym (flat-PairU-word {l = s} {s = t} {loc = loc} {x = w} {z = w'}))))

compensatedPairWord : ∀ {s t : RE} {loc : ℕ}
  {z w : U s} {z' w' : U t} {q p : List Char}
  → proj₁ (flat w) ≡ (q ++ proj₁ (flat z)) ++ p →
    proj₁ (flat z') ≡ p ++ proj₁ (flat w') →
  proj₁ (flat (PairU {l = s} {r = t} {loc = loc} w w')) ≡
    q ++ proj₁ (flat (PairU {l = s} {r = t} {loc = loc} z z'))
compensatedPairWord {s = s} {t = t} {loc = loc}
  {z = z} {w = w} {z' = z'} {w' = w'} {q = q} {p = p} hw hz' =
  trans (flat-PairU-word {l = s} {s = t} {loc = loc} {x = w} {z = w'})
    (trans (trans (cong (λ a → a ++ proj₁ (flat w')) hw)
      (++-assoc (q ++ proj₁ (flat z)) p (proj₁ (flat w'))))
      (trans (cong (λ a → (q ++ proj₁ (flat z)) ++ a) (sym hz'))
        (trans (++-assoc q (proj₁ (flat z)) (proj₁ (flat z')))
          (cong (λ a → q ++ a)
            (sym (flat-PairU-word {l = s} {s = t} {loc = loc}
              {x = z} {z = z'}))))))

Seq1Shift : (l s t : RE) → (loc : ℕ) → Set
Seq1Shift l s t loc =
  ShiftCompletion.ShiftWitness l l (s ● t ` loc) ⊎
  ShiftCompletion.ShiftWitness s s t

compensatedSeq1Shift : ∀ {l s t : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {z' w' : U t} {q p : List Char}
  → p ≢ [] → proj₁ (flat x) ≡ proj₁ (flat y) ++ q →
    proj₁ (flat w) ≡ (q ++ proj₁ (flat z)) ++ p →
    proj₁ (flat z') ≡ p ++ proj₁ (flat w') →
  Seq1Shift l s t loc
compensatedSeq1Shift {l = l} {s = s} {t = t} {loc}
  {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'}
  {q = q} {p = p} hp hxy hw hz' =
  case word-≟ q [] of λ {
    (yes eq) →
      inj₂ (ShiftCompletion.shift-witness z w z' w' p hp
        (trans hw (cong (λ a → (a ++ proj₁ (flat z)) ++ p) eq)) hz') ;
    (no hq) →
      inj₁ (ShiftCompletion.shift-witness y x
        (PairU {l = s} {r = t} {loc = loc} w w')
        (PairU {l = s} {r = t} {loc = loc} z z') q hq hxy
        (compensatedPairWord {s = s} {t = t} {loc = loc}
          {z = z} {w = w} {z' = z'} {w' = w'} {q = q} {p = p} hw hz'))
  }

seq1ShortBad→seq1Shift : ∀ {l s t : RE} {loc : ℕ} →
  Seq1ShortBad l s t loc → Seq1Shift l s t loc
seq1ShortBad→seq1Shift {l = l} {s = s} {t = t} {loc}
  (x , y , z , w , z' , w' , d , rel , eq , h) =
  case headShiftWords {x = proj₁ (flat x)} {y = proj₁ (flat y)}
    {z = proj₁ (flat z)} {w = proj₁ (flat w)}
    {z' = proj₁ (flat z')} {w' = proj₁ (flat w')}
    (pair-completion-word {x = proj₁ (flat x)} {y = proj₁ (flat y)}
      {a = proj₁ (flat z)} {b = proj₁ (flat w)}
      {p = proj₁ (flat z')} {q = proj₁ (flat w')} eq)
    (subst₂ Nat._<_
      (StarBound.flat-PairU-len {l = l} {s = s} {loc = loc} {u = x} {v = z})
      (StarBound.flat-PairU-len {l = l} {s = s} {loc = loc} {u = y} {v = w}) h)
  of λ {
    (shortWord {q = q} hp hxy hzw) →
      inj₁ (ShiftCompletion.shift-witness x y
        (PairU {l = s} {r = t} {loc = loc} z z')
        (PairU {l = s} {r = t} {loc = loc} w w') q hp hxy
        (shortPairWord {s = s} {t = t} {loc = loc}
          {z = z} {w = w} {z' = z'} {w' = w'} {q = q} hzw)) ;
    (compensatedWords {q = q} {p = p} hp hxy hw hz') →
      compensatedSeq1Shift {l = l} {s = s} {t = t} {loc}
        {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'}
        {q = q} {p = p} hp hxy hw hz'
  }
```

For star witnesses, equal heads can be removed without losing the strict
length relation.  The indexed list predicate keeps the recursive calls
structural, and the lifting lemma puts an equal head back around a tail
witness.

```agda
ShortBadForwardLists : (m t : RE) → (nε : ε∉ m) → (loc : ℕ)
  → List (U m) → List (U m) → Set
ShortBadForwardLists m t nε loc xs ys =
  Σ (U t) λ z → Σ (U t) λ w →
    (proj₁ (flat (ListU {m} {nε} {loc} xs)) ++ proj₁ (flat z) ≡
     proj₁ (flat (ListU {m} {nε} {loc} ys)) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.<
     length (proj₁ (flat (ListU {m} {nε} {loc} ys))) ×
    ((m * nε ` loc) ⊢ ListU {m} {nε} {loc} xs >ᵍ
      ListU {m} {nε} {loc} ys))

shortBadForwardLists→forward : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {xs ys : List (U m)} →
  ShortBadForwardLists m t nε loc xs ys → ShortBadForward (m * nε ` loc) t
shortBadForwardLists→forward {m} {t} {nε} {loc} {xs} {ys}
  (z , w , eq , (h , dg)) =
  ListU {m} {nε} {loc} xs , ListU {m} {nε} {loc} ys , z , w , eq , (h , dg)

bad-star-tail-len< : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y →
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.<
  length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))) →
  length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.<
  length (proj₁ (flat (ListU {m} {nε} {loc} ys)))
bad-star-tail-len< {m = m} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {ys = ys} refl h =
  subst₂ Nat._<_
    (sym (StarBound.len-ListU {m} {nε} {loc} xs))
    (sym (StarBound.len-ListU {m} {nε} {loc} ys))
    (NatProperties.+-cancelˡ-< (length (proj₁ (flat x)))
      (StarBound.wlen xs) (StarBound.wlen ys)
      (subst₂ Nat._<_
        (StarBound.len-ListU {m} {nε} {loc} (x ∷ xs))
        (StarBound.len-ListU {m} {nε} {loc} (x ∷ ys)) h))

star-cons-lift-lists : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → x ≡ y → ShortBadForwardLists m t nε loc xs ys →
  ShortBadForwardLists m t nε loc (x ∷ xs) (y ∷ ys)
star-cons-lift-lists {m = m} {t = t} {nε = nε} {loc = loc}
  {x = x} {y = x} {xs = xs} {ys = ys}
  refl (z , w , eq , (h , dg)) =
  z , w , word , (parentLen , GreedyOrder.sub (GreedyOrder.star-tail refl dg))
  where
    word : proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z) ≡
      proj₁ (flat (ListU {m} {nε} {loc} (x ∷ ys))) ++ proj₁ (flat w)
    word = trans (ListProperties.++-assoc (proj₁ (flat x))
        (proj₁ (flat (ListU {m} {nε} {loc} xs))) (proj₁ (flat z)))
      (trans (cong (λ q → proj₁ (flat x) ++ q) eq)
        (sym (ListProperties.++-assoc (proj₁ (flat x))
          (proj₁ (flat (ListU {m} {nε} {loc} ys))) (proj₁ (flat w)))))
    tailLen : StarBound.wlen xs Nat.< StarBound.wlen ys
    tailLen = subst₂ Nat._<_
      (StarBound.len-ListU {m} {nε} {loc} xs)
      (StarBound.len-ListU {m} {nε} {loc} ys) h
    parentLen : length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.<
      length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ ys))))
    parentLen = subst₂ Nat._<_
      (sym (StarBound.len-ListU {m} {nε} {loc} (x ∷ xs)))
      (sym (StarBound.len-ListU {m} {nε} {loc} (x ∷ ys)))
      (NatProperties.+-monoʳ-< (length (proj₁ (flat x))) tailLen)
```

The normalized star form records a head mismatch and the equal-head tail
steps that led to it.  Its soundness direction lifts those steps back to a
`ShortBadForward` witness.

```agda
StarShortHead : (m t : RE) → (nε : ε∉ m) → (loc : ℕ)
  → (x y : U m) → List (U m) → List (U m) → Set
StarShortHead m t nε loc x y xs ys =
  Σ (U t) λ z → Σ (U t) λ w →
    (m ⊢ x >ᵍ y) ×
    ((length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))) ⊎
     (length (proj₁ (flat y)) Nat.≤ length (proj₁ (flat x)))) ×
    (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ++ proj₁ (flat z) ≡
     proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ++ proj₁ (flat w)) ×
    (length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.<
     length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))))

data StarShortNormal (m t : RE) (nε : ε∉ m) (loc : ℕ) :
  List (U m) → List (U m) → Set where
  head : ∀ {x y xs ys} → StarShortHead m t nε loc x y xs ys →
    StarShortNormal m t nε loc (x ∷ xs) (y ∷ ys)
  tail : ∀ {x y xs ys} → x ≡ y →
    StarShortNormal m t nε loc xs ys →
    StarShortNormal m t nε loc (x ∷ xs) (y ∷ ys)

starShortHead→lists : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} →
  StarShortHead m t nε loc x y xs ys →
  ShortBadForwardLists m t nε loc (x ∷ xs) (y ∷ ys)
starShortHead→lists {m} {t} {nε} {loc} {x} {y} {xs} {ys}
  (z , w , d , _ , eq , h) =
  z , w , eq , (h , GreedyOrder.sub (GreedyOrder.star-head d))

starShortNormal→lists : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {xs ys : List (U m)}
  → StarShortNormal m t nε loc xs ys → ShortBadForwardLists m t nε loc xs ys
starShortNormal→lists (head {x = x} {y = y} {xs = xs} {ys = ys} b) =
  starShortHead→lists {x = x} {y = y} {xs = xs} {ys = ys} b
starShortNormal→lists {m = m} {t = t} {nε = nε} {loc = loc}
  {xs = xs} {ys = ys} (tail e n) =
  star-cons-lift-lists e (starShortNormal→lists n)

starShortNormal→forward : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {xs ys : List (U m)}
  → StarShortNormal m t nε loc xs ys → ShortBadForward (m * nε ` loc) t
starShortNormal→forward n =
  shortBadForwardLists→forward (starShortNormal→lists n)

shortBad-star-normalize-go : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ}
  (xs ys : List (U m)) →
  ShortBadForwardLists m t nε loc xs ys →
  StarShortNormal m t nε loc xs ys
shortBad-star-normalize-go {m} {t} {nε} {loc} [] []
  (z , w , eq , (h , GreedyOrder.sub ())) -- = -- rhs is not needed for absurd pattern 
  -- ⊥-elim (λ { () })
shortBad-star-normalize-go {m} {t} {nε} {loc} []
  (y ∷ ys) (z , w , eq , (h , dg)) =
  ⊥-elim (no-ᵍ-nil-cons dg)
shortBad-star-normalize-go {m} {t} {nε} {loc}
  (x ∷ xs) [] (z , w , eq , (h , dg)) =
  ⊥-elim (NatProperties.<-asym h
    (star-nil-cons-length {m} {nε} {loc} {x} {xs}))
shortBad-star-normalize-go {m} {t} {nε} {loc}
  (x ∷ xs) (y ∷ ys) (z , w , eq , (h ,
    GreedyOrder.sub (GreedyOrder.star-head d))) =
  head (z , w , d , headRelation , eq , h)
  where
    headRelation :
      (length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))) ⊎
      (length (proj₁ (flat y)) Nat.≤ length (proj₁ (flat x)))
    headRelation with Iso.tri (length (proj₁ (flat x))) (length (proj₁ (flat y)))
    ... | inj₁ hxy = inj₁ hxy
    ... | inj₂ (inj₁ exy) =
      inj₂ (subst (λ n → length (proj₁ (flat y)) Nat.≤ n)
        (sym exy) NatProperties.≤-refl)
    ... | inj₂ (inj₂ hyx) = inj₂ (NatProperties.<⇒≤ hyx)
shortBad-star-normalize-go {m} {t} {nε} {loc}
  (x ∷ xs) (y ∷ ys) (z , w , eq , (h ,
    GreedyOrder.sub (GreedyOrder.star-tail e d))) =
  tail e (shortBad-star-normalize-go xs ys
    (z , w , bad-star-tail-word {m} {t} {nε} {loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z' = z} {w' = w} e eq ,
    (bad-star-tail-len< {m = m} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} e h , d)))

shortBad-star-normalize : ∀ {m t : RE} {nε : ε∉ m} {loc : ℕ} {xs ys : List (U m)}
  → ShortBadForwardLists m t nε loc xs ys →
  StarShortNormal m t nε loc xs ys
shortBad-star-normalize {m = m} {t = t} {nε = nε} {loc = loc}
  {xs = xs} {ys = ys} b = shortBad-star-normalize-go xs ys b
```

```agda
-- Recurrence forms for root stability failures.  These are decomposition
-- lemmas, not a decision procedure for the remaining continuation-aware
-- witnesses.
reverse-concat-head-order : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≢ y
  → length (proj₁ (flat (PairU {l} {s} {loc} x z)))
    ≡ length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → ReverseMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → OrderMismatch l x y
reverse-concat-head-order {l} {s} {loc} {x} {y} {z} {w} ne hlen
  (greedy-first (GreedyOrder.sub (GreedyOrder.seq₁ d)) dpRev) =
  inj₁ ((_,_) {A = l ⊢ x >ᵍ y} {B = λ _ → ¬ (l ⊢ x >ᵖ y)}
    d (λ dp → PosixOrder.>-asym dpRev
      (PosixOrder.len-≡ hlen (PosixOrder.seq₁ dp))))
reverse-concat-head-order {l} {s} {loc} {x} {y} {z} {w} ne hlen
  (greedy-first (GreedyOrder.sub (GreedyOrder.seq₂ e _)) _) =
  ⊥-elim (ne e)
reverse-concat-head-order {l} {s} {loc} {x} {y} {z} {w} ne hlen
  (posix-first (PosixOrder.len-> h) _) =
  ⊥-elim (<⇒≢ h (sym hlen))
reverse-concat-head-order {l} {s} {loc} {x} {y} {z} {w} ne hlen
  (posix-first (PosixOrder.len-≡ _ (PosixOrder.seq₁ dp)) dgRev) =
  inj₂ ((_,_) {A = l ⊢ x >ᵖ y} {B = λ _ → ¬ (l ⊢ x >ᵍ y)}
    dp (λ dg → GreedyOrder.u>v→¬v>u
      (GreedyOrder.sub (GreedyOrder.seq₁ dg)) dgRev))
reverse-concat-head-order {l} {s} {loc} {x} {y} {z} {w} ne hlen
  (posix-first (PosixOrder.len-≡ _ (PosixOrder.seq₂ e _)) _) =
  ⊥-elim (ne e)

concat-head-order-of-≠ : ∀ {l s : RE} {loc : ℕ}
  {x y : U l} {z w : U s}
  → x ≢ y
  → length (proj₁ (flat (PairU {l} {s} {loc} x z)))
    ≡ length (proj₁ (flat (PairU {l} {s} {loc} y w)))
  → OrderMismatch (l ● s ` loc) (PairU x z) (PairU y w)
  → OrderMismatch l x y
concat-head-order-of-≠ {l} {s} {loc} {x} {y} {z} {w} ne hlen mm =
  reverse-concat-head-order {l = l} {s = s} {loc = loc} {x = x} {y = y}
    {z = z} {w = w} ne hlen (orderMismatch→reverse mm)

pair-flat-eq : ∀ {l s : RE} {loc : ℕ} {x y : U l} {z w : U s}
  → proj₁ (flat (PairU {l} {s} {loc} x z))
    ≡ proj₁ (flat (PairU {l} {s} {loc} y w))
  → proj₁ (flat x) ++ proj₁ (flat z) ≡ proj₁ (flat y) ++ proj₁ (flat w)
pair-flat-eq {l = l} {s = s} {loc = loc} {x = x} {y} {z} {w} h =
  trans (flat-PairU-word {l = l} {s = s} {loc = loc} {x = x} {z = z})
    (trans h (sym (flat-PairU-word {l = l} {s = s} {loc = loc} {x = y} {z = w})))

bad-concat-head-ε : ∀ {l s : RE} {loc : ℕ} → Bad l s → NonStable (l ● s ` loc)
bad-concat-head-ε {l} {s} {loc} (x , y , z , w , eq , mm) =
  PairU {l} {s} {loc} x z , PairU {l} {s} {loc} y w , rootEq ,
    concat-head-mismatch {l = l} {s = s} {loc = loc} {x = x} {y = y}
      {z = z} {w = w} parentLen mm
  where
    rootEq : proj₁ (flat (PairU {l} {s} {loc} x z)) ≡
      proj₁ (flat (PairU {l} {s} {loc} y w))
    rootEq = trans (flat-PairU-word {l = l} {s = s} {loc = loc} {x = x} {z = z})
      (trans eq (sym (flat-PairU-word {l = l} {s = s} {loc = loc} {x = y} {z = w})))
    parentLen : length (proj₁ (flat (PairU {l} {s} {loc} x z))) ≡
      length (proj₁ (flat (PairU {l} {s} {loc} y w)))
    parentLen = cong length rootEq

nonStable-concat-tail : ∀ {l s : RE} {loc : ℕ} → NonStable s → NonStable (l ● s ` loc)
nonStable-concat-tail {l} {s} {loc} ns =
  equalBad-ε→nonStable
    (equalBad-concat-tail {l = l} {s = s} {t = ε} {loc = loc}
      (StarBound.anyTree l) (nonStable→equalBad-ε ns))

nonStable-concat-at : ∀ {l s : RE} {loc : ℕ} (w : List Char) →
  NonStableAt (l ● s ` loc) w → NonStable s ⊎ Bad l s
nonStable-concat-at {l} {s} {loc} w
  (PairU x z , PairU y w' , hu , hv , mm) =
  case (ParseTree._⊢_≟_ l x y) of λ {
    (yes e) → inj₁ (NonStableAt→NonStable
      (concat-tail-nonStableAt {l = l} {s = s} {loc = loc} {x = x} {y = y}
        {z = z} {w = w'} {word = w} e hu hv mm)) ;
    (no ne) → inj₂ (x , y , z , w' , pair-flat-eq {l = l} {s = s} {loc = loc}
        {x = x} {y = y} {z = z} {w = w'} (trans hu (sym hv)) ,
      concat-head-order-of-≠ {l = l} {s = s} {loc = loc} {x = x} {y = y}
        {z = z} {w = w'} ne (cong length (trans hu (sym hv))) mm)
  }

nonStable-concat : ∀ {l s : RE} {loc : ℕ} →
  NonStable (l ● s ` loc) → NonStable s ⊎ Bad l s
nonStable-concat {l} {s} {loc} ns =
  let w , at = NonStable→∃NonStableAt ns
  in nonStable-concat-at {l = l} {s = s} {loc = loc} w at

nonStable-choice : ∀ {l s : RE} {loc : ℕ} →
  NonStable (l + s ` loc) → NonStable l ⊎ NonStable s
nonStable-choice {l} {s} {loc} ns with NonStable→∃NonStableAt ns
... | w , at with choice-nonStableAt-decompose at
... | inj₁ child = inj₁ (NonStableAt→NonStable child)
... | inj₂ child = inj₂ (NonStableAt→NonStable child)

nonStable-choice-left : ∀ {l s : RE} {loc : ℕ} → NonStable l → NonStable (l + s ` loc)
nonStable-choice-left {l} {s} {loc} ns =
  equalBad-ε→nonStable
    (equalBad-choice-left {l = l} {s = s} {t = ε} {loc = loc}
      (nonStable→equalBad-ε ns))

nonStable-choice-right : ∀ {l s : RE} {loc : ℕ} → NonStable s → NonStable (l + s ` loc)
nonStable-choice-right {l} {s} {loc} ns =
  equalBad-ε→nonStable
    (equalBad-choice-right {l = l} {s = s} {t = ε} {loc = loc}
      (nonStable→equalBad-ε ns))

list-flat-eq : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)}
  → proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))
    ≡ proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
  → proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} xs)) ≡
    proj₁ (flat y) ++ proj₁ (flat (ListU {m} {nε} {loc} ys))
list-flat-eq {m = m} {nε = nε} {loc = loc} {x = x} {y} {xs} {ys} h =
  trans (flat-ListU-cons-word {m = m} {nε = nε} {loc = loc} {x = x} {xs = xs})
    (trans h (sym (flat-ListU-cons-word {m = m} {nε = nε} {loc = loc} {x = y} {xs = ys})))

bad-star-head-ε : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  Bad m (m * nε ` loc) → NonStable (m * nε ` loc)
bad-star-head-ε {m} {nε} {loc}
  (x , y , (ListU {m} {nε} {loc} xs) , (ListU {m} {nε} {loc} ys) , eq , mm) =
  (ListU {m} {nε} {loc} (x ∷ xs)) , (ListU {m} {nε} {loc} (y ∷ ys)) , rootEq ,
    star-head-mismatch {m = m} {nε = nε} {loc = loc} {x = x} {y = y}
      {xs = xs} {ys = ys} parentLen mm
  where
    rootEq : proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡
      proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))
    rootEq = trans (flat-ListU-cons-word {m = m} {nε = nε} {loc = loc} {x = x} {xs = xs})
      (trans eq (sym (flat-ListU-cons-word {m = m} {nε = nε} {loc = loc} {x = y} {xs = ys})))
    parentLen : length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) ≡
      length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))))
    parentLen = cong length rootEq

body-bad→bad : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} {w : List Char} →
  NonStableAt m w → Bad m (m * nε ` loc)
body-bad→bad {m} {nε} {loc} {w} (x , y , hx , hy , mm) =
  x , y , (ListU {m} {nε} {loc} []) , (ListU {m} {nε} {loc} []) , eq , mm
  where
    eq : proj₁ (flat x) ++ proj₁ (flat (ListU {m} {nε} {loc} [])) ≡
      proj₁ (flat y) ++ proj₁ (flat (ListU {m} {nε} {loc} []))
    eq = cong (λ q → q ++ proj₁ (flat (ListU {m} {nε} {loc} [])))
      (trans hx (sym hy))

noNonStableStar : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  ¬ Bad m (m * nε ` loc) →
  ∀ (n : ℕ) {w : List Char} → length w ≡ n →
  NonStableAt (m * nε ` loc) w → ⊥
noNonStableStar {m} {nε} {loc} noBad =
  NatInd.<-rec
    (λ n → ∀ {w} → length w ≡ n → NonStableAt (m * nε ` loc) w → ⊥)
    step
  where
    mutual
      step : ∀ (n : ℕ) →
        (∀ {m' : ℕ} → m' < n → ∀ {w : List Char} → length w ≡ m' →
          NonStableAt (m * nε ` loc) w → ⊥) →
        ∀ {w : List Char} → length w ≡ n → NonStableAt (m * nε ` loc) w → ⊥
      step n ih {w} eq (ListU [] , ListU [] , hu , hv , mm) =
        ⊥-elim (orderMismatch-irrefl mm)
      step n ih {w} eq (ListU [] , ListU (y ∷ ys) , hu , hv , mm) =
        ⊥-elim (star-nil-cons-⊥ hu hv mm)
      step n ih {w} eq (ListU (x ∷ xs) , ListU [] , hu , hv , mm) =
        ⊥-elim (star-cons-nil-⊥ hu hv mm)
      step n ih {w} eq (ListU (x ∷ xs) , ListU (y ∷ ys) , hu , hv , mm) =
        step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
          eq hu hv mm (star-cons-nonStableAt-decompose hu hv mm)

      step-cons : ∀ (n : ℕ) →
        (∀ {m' : ℕ} → m' < n → ∀ {w : List Char} → length w ≡ m' →
          NonStableAt (m * nε ` loc) w → ⊥) →
        {x y : U m} {xs ys : List (U m)} {w : List Char} →
        length w ≡ n →
        proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs))) ≡ w →
        proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys))) ≡ w →
        OrderMismatch (m * nε ` loc)
          (ListU (x ∷ xs)) (ListU (y ∷ ys)) →
        StarDecompose m nε loc x y xs ys → ⊥
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (stable-head hword stagree tailNS) =
        ih (star-tail-lt {m = m} {nε = nε} {loc = loc}
          {x = x} {xs = xs} {w = w} {n = n} hu eq) refl tailNS
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (body-bad hword ¬stagree bodyNS) =
        noBad (body-bad→bad {m = m} {nε = nε} {loc = loc} bodyNS)
      step-cons n ih {x = x} {y = y} {xs = xs} {ys = ys} {w = w}
        eq hu hv mm (different-heads hne) =
        noBad (x , y , (ListU {m} {nε} {loc} xs) , (ListU {m} {nε} {loc} ys) ,
          list-flat-eq {m = m} {nε = nε} {loc = loc} {x = x} {y = y}
            {xs = xs} {ys = ys} (trans hu (sym hv)) ,
          star-different-head-order {m = m} {nε = nε} {loc = loc}
            {x = x} {y = y} {xs = xs} {ys = ys} {w = w} hne hu hv mm)
```

## Choice-node recurrence for `Bad`

A same-branch choice mismatch descends to the corresponding child.  A
cross-branch mismatch has a strict length gap and is exactly a shift witness;
the reverse direction uses the greedy `choice-lr` rule.  This gives a total
choice-node decision wrapper once the two child decisions are available.

```agda
shortBad→bad : ∀ {r t : RE} → ShortBad r t → Bad r t
shortBad→bad b = lengthBad→bad (shortBad→lengthBad b)

choice-ll-order-bad : ∀ {l s : RE} {loc : ℕ} {x y : U l} →
  OrderMismatch (l + s ` loc) (LeftU x) (LeftU y) → OrderMismatch l x y
choice-ll-order-bad {l = l} {s = s} {loc = loc}
  {x = x} {y = y} (inj₁ (GreedyOrder.sub (GreedyOrder.choice-ll dg) , ndp)) =
  inj₁ (dg , λ dp → ndp (choice-ll-ᵖ-lift dp))
choice-ll-order-bad {l = l} {s = s} {loc = loc}
  {x = x} {y = y} (inj₂ (dp , ndg)) =
  inj₂ (choice-ll-ᵖ-inv dp ,
    λ dg → ndg (GreedyOrder.sub
      (GreedyOrder.choice-ll {l = l} {r = s} {loc = loc} {v₁ = x} {v₁' = y} dg)))

choice-rr-order-bad : ∀ {l s : RE} {loc : ℕ} {x y : U s} →
  OrderMismatch (l + s ` loc) (RightU x) (RightU y) → OrderMismatch s x y
choice-rr-order-bad {l = l} {s = s} {loc = loc}
  {x = x} {y = y} (inj₁ (GreedyOrder.sub (GreedyOrder.choice-rr dg) , ndp)) =
  inj₁ (dg , λ dp → ndp (choice-rr-ᵖ-lift dp))
choice-rr-order-bad {l = l} {s = s} {loc = loc}
  {x = x} {y = y} (inj₂ (dp , ndg)) =
  inj₂ (choice-rr-ᵖ-inv dp ,
    λ dg → ndg (GreedyOrder.sub
      (GreedyOrder.choice-rr {l = l} {r = s} {loc = loc} {v₂ = x} {v₂' = y} dg)))

choice-lr-short : ∀ {l s : RE} {loc : ℕ} {x : U l} {y : U s} →
  ¬ ((l + s ` loc) ⊢ LeftU {l} {s} {loc} x >ᵖ RightU {l} {s} {loc} y) →
  length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))
choice-lr-short {l = l} {s = s} {loc = loc} {x = x} {y = y} ndp with
  tri (length (proj₁ (flat x))) (length (proj₁ (flat y)))
... | inj₁ h = h
... | inj₂ (inj₁ eq) = ⊥-elim (ndp (PosixOrder.len-≡
  (subst₂ _≡_ (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = x}))
    (sym (posix-right-len {l = l} {s = s} {loc = loc} {x = y})) eq)
  PosixOrder.choice-lr))
... | inj₂ (inj₂ h) = ⊥-elim (ndp (PosixOrder.len->
  (subst₂ Nat._>_ (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = x}))
    (sym (posix-right-len {l = l} {s = s} {loc = loc} {x = y})) h)))

choice-rl-long : ∀ {l s : RE} {loc : ℕ} {x : U s} {y : U l} →
  (l + s ` loc) ⊢ RightU {l} {s} {loc} x >ᵖ LeftU {l} {s} {loc} y →
  length (proj₁ (flat y)) Nat.< length (proj₁ (flat x))
choice-rl-long {l = l} {s = s} {loc = loc} {x = x} {y = y} dp with
  tri (length (proj₁ (flat y))) (length (proj₁ (flat x)))
... | inj₁ h = h
... | inj₂ (inj₁ eq) = ⊥-elim (no-ᵖ-RL eq' dp)
  where
    eq' : length (proj₁ (flat (RightU {l} {s} {loc} x))) ≡
      length (proj₁ (flat (LeftU {l} {s} {loc} y)))
    eq' = trans (posix-right-len {l = l} {s = s} {loc = loc} {x = x})
      (trans (sym eq) (sym (posix-left-len {l = l} {s = s} {loc = loc} {x = y})))
... | inj₂ (inj₂ h) = ⊥-elim (no-ᵖ-if-shorter h' dp)
  where
    h' : length (proj₁ (flat (RightU {l} {s} {loc} x))) Nat.<
      length (proj₁ (flat (LeftU {l} {s} {loc} y)))
    h' = subst₂ Nat._<_ (posix-right-len {l = l} {s = s} {loc = loc} {x = x})
      (posix-left-len {l = l} {s = s} {loc = loc} {x = y}) h

cross-lr-shift : ∀ {l s t : RE} {loc : ℕ}
  {x : U l} {y : U s} {z w : U t} →
  (proj₁ (flat (LeftU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
   proj₁ (flat (RightU {l} {s} {loc} y)) ++ proj₁ (flat w)) →
  ¬ ((l + s ` loc) ⊢ LeftU {l} {s} {loc} x >ᵖ RightU {l} {s} {loc} y) →
  ShiftCompletion.ShiftWitness l s t
cross-lr-shift {l = l} {s = s} {t = t} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} eq ndp =
  shortCompletion→shiftWitness {l = l} {s = s} {t = t}
    {u = x} {v = y} {z = z} {w = w} eq' h
  where
    eq' : proj₁ (flat x) ++ proj₁ (flat z) ≡
      proj₁ (flat y) ++ proj₁ (flat w)
    eq' = trans
      (cong (λ q → q ++ proj₁ (flat z))
        (flat-LeftU-word {l = l} {s = s} {loc = loc} {x = x}))
      (trans eq (sym (cong (λ q → q ++ proj₁ (flat w))
        (flat-RightU-word {l = l} {s = s} {loc = loc} {x = y}))))
    h : length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))
    h = choice-lr-short {l = l} {s = s} {loc = loc} {x = x} {y = y} ndp

cross-rl-shift : ∀ {l s t : RE} {loc : ℕ}
  {x : U s} {y : U l} {z w : U t} →
  (proj₁ (flat (RightU {l} {s} {loc} x)) ++ proj₁ (flat z) ≡
   proj₁ (flat (LeftU {l} {s} {loc} y)) ++ proj₁ (flat w)) →
  (l + s ` loc) ⊢ RightU {l} {s} {loc} x >ᵖ LeftU {l} {s} {loc} y →
  ShiftCompletion.ShiftWitness l s t
cross-rl-shift {l = l} {s = s} {t = t} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} eq dp =
  shortCompletion→shiftWitness {l = l} {s = s} {t = t}
    {u = y} {v = x} {z = w} {w = z} eq' h
  where
    eq' : proj₁ (flat y) ++ proj₁ (flat w) ≡
      proj₁ (flat x) ++ proj₁ (flat z)
    eq' = trans
      (cong (λ q → q ++ proj₁ (flat w))
        (flat-LeftU-word {l = l} {s = s} {loc = loc} {x = y}))
      (trans (sym eq) (sym (cong (λ q → q ++ proj₁ (flat z))
        (flat-RightU-word {l = l} {s = s} {loc = loc} {x = x}))))
    h : length (proj₁ (flat y)) Nat.< length (proj₁ (flat x))
    h = choice-rl-long {l = l} {s = s} {loc = loc} {x = x} {y = y} dp

data BadChoiceCase (l s t : RE) (loc : ℕ) : Set where
  left : Bad l t → BadChoiceCase l s t loc
  right : Bad s t → BadChoiceCase l s t loc
  cross : ShiftCompletion.ShiftWitness l s t → BadChoiceCase l s t loc

bad-choice : ∀ {l s t : RE} {loc : ℕ} →
  Bad (l + s ` loc) t → BadChoiceCase l s t loc
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (LeftU x , LeftU y , z , w , eq , mm) =
  left (x , y , z , w , eq , choice-ll-order-bad mm)
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (RightU x , RightU y , z , w , eq , mm) =
  right (x , y , z , w , eq , choice-rr-order-bad mm)
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (LeftU x , RightU y , z , w , eq , inj₁ (GreedyOrder.sub GreedyOrder.choice-lr , ndp)) =
  cross (cross-lr-shift {l = l} {s = s} {t = t} {loc = loc} {x = x} {y = y}
    {z = z} {w = w} eq ndp)
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (LeftU x , RightU y , z , w , eq , inj₂ (dp , ndg)) =
  ⊥-elim (ndg (GreedyOrder.sub GreedyOrder.choice-lr))
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (RightU x , LeftU y , z , w , eq , inj₁ (GreedyOrder.sub () , ndp))  -- = -- rhs is not needed for absurd pattern 
  -- ⊥-elim (λ { () })
bad-choice {l = l} {s = s} {t = t} {loc = loc}
  (RightU x , LeftU y , z , w , eq , inj₂ (dp , ndg)) =
  cross (cross-rl-shift {l = l} {s = s} {t = t} {loc = loc} {x = x} {y = y}
    {z = z} {w = w} eq dp)

bad-choice-left : ∀ {l s t : RE} {loc : ℕ} → Bad l t → Bad (l + s ` loc) t
bad-choice-left {l = l} {s = s} {t = t} {loc = loc}
  (x , y , z , w , eq , mm) =
  LeftU x , LeftU y , z , w , eq , choice-ll-lift mm

bad-choice-right : ∀ {l s t : RE} {loc : ℕ} → Bad s t → Bad (l + s ` loc) t
bad-choice-right {l = l} {s = s} {t = t} {loc = loc}
  (x , y , z , w , eq , mm) =
  RightU x , RightU y , z , w , eq , choice-rr-lift mm

bad-choice-cross : ∀ {l s t : RE} {loc : ℕ} →
  ShiftCompletion.ShiftWitness l s t → Bad (l + s ` loc) t
bad-choice-cross {l = l} {s = s} {t = t} {loc = loc} w =
  shortBad→bad (choiceShortBad {l = l} {s = s} {t = t} {loc = loc} w)

badChoiceCase→bad : ∀ {l s t : RE} {loc : ℕ} →
  BadChoiceCase l s t loc → Bad (l + s ` loc) t
badChoiceCase→bad (left b) = bad-choice-left b
badChoiceCase→bad (right b) = bad-choice-right b
badChoiceCase→bad (cross w) = bad-choice-cross w

bad-choice-case-no : ∀ {l s t : RE} {loc : ℕ} →
  BadChoiceCase l s t loc → (¬ Bad l t) → (¬ Bad s t) →
  (¬ ShiftCompletion.ShiftWitness l s t) → ⊥
bad-choice-case-no (left b) ¬l _ _ = ¬l b
bad-choice-case-no (right b) _ ¬s _ = ¬s b
bad-choice-case-no (cross w) _ _ ¬w = ¬w w

badChoice? : ∀ (l s t : RE) (loc : ℕ) →
  Dec (Bad l t) → Dec (Bad s t) → Dec (Bad (l + s ` loc) t)
badChoice? l s t loc dl ds with dl | ds
... | yes b | _ = yes (bad-choice-left b)
... | no ¬l | yes b = yes (bad-choice-right b)
... | no ¬l | no ¬s with ShiftCompletion.shiftWitness? l s t
...   | yes w = yes (bad-choice-cross w)
...   | no ¬w = no λ parent →
  bad-choice-case-no (bad-choice parent) ¬l ¬s ¬w
```

```agda
-- A greedy head derivation with two continuations.  The first continuation
-- contributes to the strict length inequality; the second is only needed to
-- make the two completed words equal.  `ShortBadForward r t` is `HB r ε t`.
hbWord : ∀ {r a b : RE} → U r → U a → U b → List Char
hbWord u z z' = (proj₁ (flat u) ++ proj₁ (flat z)) ++ proj₁ (flat z')

HB : (r a b : RE) → Set
HB r a b = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U a) λ z → Σ (U a) λ w → Σ (U b) λ z' → Σ (U b) λ w' →
  (r ⊢ u >ᵍ v) × (hbWord u z z' ≡ hbWord v w w') ×
  (length (proj₁ (flat u)) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat v)) Nat.+ length (proj₁ (flat w)))

BoundedHB : (r a b : RE) → ℕ → Set
BoundedHB r a b n = Σ (U r) λ u → Σ (U r) λ v →
  Σ (U a) λ z → Σ (U a) λ w → Σ (U b) λ z' → Σ (U b) λ w' →
  (r ⊢ u >ᵍ v) × (hbWord u z z' ≡ hbWord v w w') ×
  (length (proj₁ (flat u)) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat v)) Nat.+ length (proj₁ (flat w))) ×
  length (hbWord u z z') Nat.≤ n × length (hbWord v w w') Nat.≤ n

-- The same predicate with star forests kept indexed by their lists.  This
-- makes the equal-head tail recursion structural.
HBLists : (m a b : RE) → (nε : ε∉ m) → (loc : ℕ) →
  List (U m) → List (U m) → Set
HBLists m a b nε loc xs ys =
  Σ (U a) λ z → Σ (U a) λ w → Σ (U b) λ z' → Σ (U b) λ w' →
  ((m * nε ` loc) ⊢ ListU {m} {nε} {loc} xs >ᵍ ListU {m} {nε} {loc} ys) ×
  (hbWord (ListU {m} {nε} {loc} xs) z z' ≡
   hbWord (ListU {m} {nε} {loc} ys) w w') ×
  (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (ListU {m} {nε} {loc} ys))) Nat.+
     length (proj₁ (flat w)))

BoundedHBLists : (m a b : RE) → (nε : ε∉ m) → (loc : ℕ) →
  List (U m) → List (U m) → ℕ → Set
BoundedHBLists m a b nε loc xs ys n =
  Σ (U a) λ z → Σ (U a) λ w → Σ (U b) λ z' → Σ (U b) λ w' →
  ((m * nε ` loc) ⊢ ListU {m} {nε} {loc} xs >ᵍ ListU {m} {nε} {loc} ys) ×
  (hbWord (ListU {m} {nε} {loc} xs) z z' ≡
   hbWord (ListU {m} {nε} {loc} ys) w w') ×
  (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (ListU {m} {nε} {loc} ys))) Nat.+
     length (proj₁ (flat w))) ×
  length (hbWord (ListU {m} {nε} {loc} xs) z z') Nat.≤ n ×
  length (hbWord (ListU {m} {nε} {loc} ys) w w') Nat.≤ n

hbLists→hb : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ} {xs ys : List (U m)} →
  HBLists m a b nε loc xs ys → HB (m * nε ` loc) a b
hbLists→hb {m = m} {nε = nε} {loc = loc} {xs = xs} {ys = ys}
  (z , w , z' , w' , dg , eq , h) =
  ListU {m} {nε} {loc} xs , ListU {m} {nε} {loc} ys , z , w , z' , w' ,
    dg , eq , h

hb→hbLists : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  → HB (m * nε ` loc) a b →
    Σ (List (U m)) λ xs → Σ (List (U m)) λ ys → HBLists m a b nε loc xs ys
hb→hbLists (ListU {nε = nε} {loc = loc} xs , ListU ys , z , w , z' , w' , dg , eq , h) =
  xs , ys , (z , w , z' , w' , dg , eq , h)

hb-bound-lift : ∀ (r a b : RE) {n N : ℕ} → n Nat.≤ N →
  BoundedHB r a b n → BoundedHB r a b N
hb-bound-lift r a b h (u , v , z , w , z' , w' , dg , eq , hl , le₁ , le₂) =
  u , v , z , w , z' , w' , dg , eq , hl , ≤-trans le₁ h , ≤-trans le₂ h

hb-bound-lift-lists : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {xs ys : List (U m)} {n N : ℕ} → n Nat.≤ N →
  BoundedHBLists m a b nε loc xs ys n → BoundedHBLists m a b nε loc xs ys N
hb-bound-lift-lists h (z , w , z' , w' , dg , eq , hl , le₁ , le₂) =
  z , w , z' , w' , dg , eq , hl , ≤-trans le₁ h , ≤-trans le₂ h

hbWord-left : ∀ {l s a b : RE} {loc : ℕ} {x : U l} {z : U a} {z' : U b} →
  hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord x z z'
hbWord-left {x = x} {z = z} {z' = z'} with flat x | flat z | flat z'
... | (wx , _) | (wz , _) | (wz' , _) = refl

hbWord-right : ∀ {l s a b : RE} {loc : ℕ} {x : U s} {z : U a} {z' : U b} →
  hbWord (RightU {l} {s} {loc} x) z z' ≡ hbWord x z z'
hbWord-right {x = x} {z = z} {z' = z'} with flat x | flat z | flat z'
... | (wx , _) | (wz , _) | (wz' , _) = refl

hbWord-pair-head : ∀ {l s a b : RE} {loc : ℕ}
  {x : U l} {z : U s} {zA : U a} {z' : U b} →
  hbWord (PairU {l} {s} {loc} x z) zA z' ≡ hbWord x (PairU {s} {a} {loc} z zA) z'
hbWord-pair-head {x = x} {z = z} {zA = zA} {z' = z'} with
  flat x | flat z | flat zA | flat z'
... | (wx , _) | (wz , _) | (wzA , _) | (wz' , _) =
  cong (λ q → q ++ wz') (++-assoc wx wz wzA)

hbWord-pair-tail : ∀ {l s a b : RE} {loc : ℕ}
  {x : U l} {z : U s} {zA : U a} {z' : U b} →
  hbWord (PairU {l} {s} {loc} x z) zA z' ≡
    proj₁ (flat x) ++ hbWord z zA z'
hbWord-pair-tail {x = x} {z = z} {zA = zA} {z' = z'} with
  flat x | flat z | flat zA | flat z'
... | (wx , _) | (wz , _) | (wzA , _) | (wz' , _) =
  trans (cong (λ q → q ++ wz') (++-assoc wx wz wzA))
    (++-assoc wx (wz ++ wzA) wz')

hbWord-list-head : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} {z' : U b} →
  hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
    hbWord x (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z) z'
hbWord-list-head {m = m} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} {z' = z'} with
  flat x | flat (ListU {m} {nε} {loc} xs) | flat z | flat z'
... | (wx , _) | (wxs , _) | (wz , _) | (wz' , _) =
  cong (λ q → q ++ wz') (++-assoc wx wxs wz)

hbWord-list-tail : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} {z' : U b} →
  hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
    proj₁ (flat x) ++ hbWord (ListU {m} {nε} {loc} xs) z z'
hbWord-list-tail {m = m} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} {z' = z'} with
  flat x | flat (ListU {m} {nε} {loc} xs) | flat z | flat z'
... | (wx , _) | (wxs , _) | (wz , _) | (wz' , _) =
  trans (cong (λ q → q ++ wz') (++-assoc wx wxs wz))
    (++-assoc wx (wxs ++ wz) wz')

hbLengthLeft≤ : ∀ {A : Set} {n : ℕ} (x y z : List A) →
  length ((x ++ y) ++ z) Nat.≤ n → length x Nat.≤ n
hbLengthLeft≤ x y z le = gbLengthLeft≤ x y (gbLengthLeft≤ (x ++ y) z le)

hbLengthMiddle≤ : ∀ {A : Set} {n : ℕ} (x y z : List A) →
  length ((x ++ y) ++ z) Nat.≤ n → length y Nat.≤ n
hbLengthMiddle≤ x y z le = gbLengthRight≤ x y (gbLengthLeft≤ (x ++ y) z le)

hbLengthRight≤ : ∀ {A : Set} {n : ℕ} (x y z : List A) →
  length ((x ++ y) ++ z) Nat.≤ n → length z Nat.≤ n
hbLengthRight≤ x y z le = gbLengthRight≤ (x ++ y) z le

hb-u≤ : ∀ {r a b : RE} {n : ℕ} {u : U r} {z : U a} {z' : U b} →
  length (hbWord u z z') Nat.≤ n → length (proj₁ (flat u)) Nat.≤ n
hb-u≤ {u = u} {z = z} {z' = z'} le =
  hbLengthLeft≤ (proj₁ (flat u)) (proj₁ (flat z)) (proj₁ (flat z')) le

hb-z≤ : ∀ {r a b : RE} {n : ℕ} {u : U r} {z : U a} {z' : U b} →
  length (hbWord u z z') Nat.≤ n → length (proj₁ (flat z)) Nat.≤ n
hb-z≤ {u = u} {z = z} {z' = z'} le =
  hbLengthMiddle≤ (proj₁ (flat u)) (proj₁ (flat z)) (proj₁ (flat z')) le

hb-z'≤ : ∀ {r a b : RE} {n : ℕ} {u : U r} {z : U a} {z' : U b} →
  length (hbWord u z z') Nat.≤ n → length (proj₁ (flat z')) Nat.≤ n
hb-z'≤ {u = u} {z = z} {z' = z'} le =
  hbLengthRight≤ (proj₁ (flat u)) (proj₁ (flat z)) (proj₁ (flat z')) le

shift-completed-eq : ∀ {l s t : RE} (sw : ShiftCompletion.ShiftWitness l s t) →
  proj₁ (flat (ShiftCompletion.ShiftWitness.xTree sw)) ++ proj₁ (flat (ShiftCompletion.ShiftWitness.zTree sw)) ≡
  proj₁ (flat (ShiftCompletion.ShiftWitness.yTree sw)) ++ proj₁ (flat (ShiftCompletion.ShiftWitness.wTree sw))
shift-completed-eq {l = l} {s = s} {t = t}
  (ShiftCompletion.shift-witness x y z w p hp hxy hzw) =
  trans (cong (λ q → proj₁ (flat x) ++ q) hzw)
    (trans (sym (++-assoc (proj₁ (flat x)) p (proj₁ (flat w))))
      (sym (cong (λ q → q ++ proj₁ (flat w)) hxy)))

shift-common-other : ∀ {l s t : RE} (sw : ShiftCompletion.ShiftWitness l s t) →
  ShiftCompletion.commonWord l s t sw ≡
    proj₁ (flat (ShiftCompletion.ShiftWitness.yTree sw)) ++ proj₁ (flat (ShiftCompletion.ShiftWitness.wTree sw))
shift-common-other sw = shift-completed-eq sw

shift-x<y : ∀ {l s t : RE} {x : U l} {y : U s} {p : List Char}
  → proj₁ (flat y) ≡ proj₁ (flat x) ++ p → p ≢ [] →
  length (proj₁ (flat x)) Nat.< length (proj₁ (flat y))
shift-x<y {x = x} {y = y} {p = p} hxy hp =
  subst (λ n → length (proj₁ (flat x)) Nat.< n)
    (sym (trans (cong length hxy) (ListProperties.length-++ (proj₁ (flat x)) {ys = p})))
    (NatProperties.m<m+n (length (proj₁ (flat x))) (length-positive hp))

shift-other-≤ : ∀ {l s t : RE} {n : ℕ}
  (sw : ShiftCompletion.ShiftWitness l s t) →
  length (ShiftCompletion.commonWord l s t sw) Nat.≤ n →
  length (proj₁ (flat (ShiftCompletion.ShiftWitness.yTree sw)) ++
    proj₁ (flat (ShiftCompletion.ShiftWitness.wTree sw))) Nat.≤ n
shift-other-≤ {n = n} sw le =
  subst (λ k → length k Nat.≤ n) (shift-common-other sw) le

shift-bounded-lengths : ∀ {l s t : RE} {n : ℕ}
  (sw : ShiftCompletion.ShiftWitness l s t) →
  length (ShiftCompletion.commonWord l s t sw) Nat.≤ n →
  length (proj₁ (flat (ShiftCompletion.ShiftWitness.xTree sw))) Nat.≤ n ×
  length (proj₁ (flat (ShiftCompletion.ShiftWitness.yTree sw))) Nat.≤ n ×
  length (proj₁ (flat (ShiftCompletion.ShiftWitness.zTree sw))) Nat.≤ n ×
  length (proj₁ (flat (ShiftCompletion.ShiftWitness.wTree sw))) Nat.≤ n
shift-bounded-lengths {l = l} {s = s} {t = t} {n = n}
  (ShiftCompletion.shift-witness x y z w p hp hxy hzw) le =
  gbLengthLeft≤ (proj₁ (flat x)) (proj₁ (flat z)) le ,
  gbLengthLeft≤ (proj₁ (flat y)) (proj₁ (flat w))
    (shift-other-≤ (ShiftCompletion.shift-witness x y z w p hp hxy hzw) le) ,
  gbLengthRight≤ (proj₁ (flat x)) (proj₁ (flat z)) le ,
  gbLengthRight≤ (proj₁ (flat y)) (proj₁ (flat w))
    (shift-other-≤ (ShiftCompletion.shift-witness x y z w p hp hxy hzw) le)

hbWord-pair-outer : ∀ {l a b : RE} {loc : ℕ}
  {x : U l} {z : U a} {z' : U b} →
  hbWord x z z' ≡ proj₁ (flat (PairU {l} {a} {loc} x z)) ++ proj₁ (flat z')
hbWord-pair-outer {l = l} {a = a} {b = b} {loc = loc}
  {x = x} {z = z} {z' = z'} =
  cong (λ q → q ++ proj₁ (flat z'))
    (flat-PairU-word {l = l} {s = a} {loc = loc} {x = x} {z = z})

hb-cross→shift : ∀ {l s a b : RE} {loc : ℕ}
  {x : U l} {y : U s} {z w : U a} {z' w' : U b} →
  hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord (RightU {l} {s} {loc} y) w w' →
  (length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat y)) Nat.+ length (proj₁ (flat w))) →
  ShiftCompletion.ShiftWitness (l ● a ` loc) (s ● a ` loc) b
hb-cross→shift {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} eq h =
  let X = proj₁ (flat x) ++ proj₁ (flat z)
      Y = proj₁ (flat y) ++ proj₁ (flat w)
      eq' =
        trans (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc} {x = x} {z = z} {z' = z'})
          (trans eq (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
            {x = y} {z = w} {z' = w'})))
      hlen =
        subst₂ Nat._<_
          (sym (ListProperties.length-++ (proj₁ (flat x)) {ys = proj₁ (flat z)}))
          (sym (ListProperties.length-++ (proj₁ (flat y)) {ys = proj₁ (flat w)})) h
      p , hp , hxy , hzw = strictPrefixOfCompletion' X Y
        (proj₁ (flat z')) (proj₁ (flat w')) eq' hlen
      hxy' =
        trans (flat-PairU-word {l = s} {s = a} {loc = loc} {x = y} {z = w})
          (trans hxy (cong (λ q → q ++ p)
            (sym (flat-PairU-word {l = l} {s = a} {loc = loc} {x = x} {z = z}))))
  in ShiftCompletion.shift-witness (PairU {l} {a} {loc} x z)
       (PairU {s} {a} {loc} y w) z' w' p hp hxy' hzw

hb-cross-of-shift : ∀ {l s a b : RE} {loc : ℕ}
  (sw : ShiftCompletion.ShiftWitness (l ● a ` loc) (s ● a ` loc) b) →
  HB (l + s ` loc) a b
hb-cross-of-shift {l = l} {s = s} {a = a} {b = b} {loc = loc}
  (ShiftCompletion.shift-witness (PairU x z) (PairU y w) z' w' p hp hxy hzw) =
  LeftU {l} {s} {loc} x , RightU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub GreedyOrder.choice-lr , eq , h
  where
    eq : hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord (RightU {l} {s} {loc} y) w w'
    eq = trans (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc} {x = x} {z = z} {z' = z'})
      (trans (hbWord-pair-outer {l = l} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {z' = z'})
        (trans (shift-completed-eq
          (ShiftCompletion.shift-witness (PairU {l} {a} {loc} x z)
            (PairU {s} {a} {loc} y w) z' w' p hp hxy hzw))
          (trans (sym (hbWord-pair-outer {l = s} {a = a} {b = b} {loc = loc}
            {x = y} {z = w} {z' = w'}))
            (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
              {x = y} {z = w} {z' = w'})))))
    h : length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat y)) Nat.+ length (proj₁ (flat w))
    h = subst₂ Nat._<_
      (StarBound.flat-PairU-len {l = l} {s = a} {loc = loc} {u = x} {v = z})
      (StarBound.flat-PairU-len {l = s} {s = a} {loc = loc} {u = y} {v = w})
      (shift-x<y {l = l ● a ` loc} {s = s ● a ` loc} {t = b}
        {x = PairU {l} {a} {loc} x z} {y = PairU {s} {a} {loc} y w}
        {p = p} hxy hp)

hb-length-left : ∀ {l s a : RE} {loc : ℕ} {x : U l} {z : U a} →
  length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) ≡
  length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z))
hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} =
  cong₂ Nat._+_ (StarBound.flat-LeftU-len {l = l} {s = s} {loc = loc} {u = x}) refl

hb-length-right : ∀ {l s a : RE} {loc : ℕ} {x : U s} {z : U a} →
  length (proj₁ (flat (RightU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) ≡
  length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z))
hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} =
  cong₂ Nat._+_ (StarBound.flat-RightU-len {l = l} {s = s} {loc = loc} {u = x}) refl

hb-choice-left→hb : ∀ {l s a b : RE} {loc : ℕ} →
  HB l a b → HB (l + s ` loc) a b
hb-choice-left→hb {l = l} {s = s} {a = a} {b = b} {loc = loc}
  (x , y , z , w , z' , w' , dg , eq , h) =
  LeftU {l} {s} {loc} x , LeftU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub (GreedyOrder.choice-ll dg) , eq' , h'
  where
    eq' : hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord (LeftU {l} {s} {loc} y) w w'
    eq' = trans (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {z' = z'})
      (trans eq (sym (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})))
    h' : length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (LeftU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z}))
      (sym (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w})) h

hb-choice-right→hb : ∀ {l s a b : RE} {loc : ℕ} →
  HB s a b → HB (l + s ` loc) a b
hb-choice-right→hb {l = l} {s = s} {a = a} {b = b} {loc = loc}
  (x , y , z , w , z' , w' , dg , eq , h) =
  RightU {l} {s} {loc} x , RightU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub (GreedyOrder.choice-rr dg) , eq' , h'
  where
    eq' : hbWord (RightU {l} {s} {loc} x) z z' ≡ hbWord (RightU {l} {s} {loc} y) w w'
    eq' = trans (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {z' = z'})
      (trans eq (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})))
    h' : length (proj₁ (flat (RightU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z}))
      (sym (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w})) h

hb-choice-left : ∀ {l s a b : RE} {loc : ℕ}
  {x y : U l} {z w : U a} {z' w' : U b} →
  (l ⊢ x >ᵍ y) →
  hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord (LeftU {l} {s} {loc} y) w w' →
  (length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (LeftU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))) →
  HB l a b
hb-choice-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} dg eq h =
  x , y , z , w , z' , w' , dg , eq' , h'
  where
    eq' : hbWord x z z' ≡ hbWord y w w'
    eq' = trans
      (sym (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {z' = z'}))
      (trans eq (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'}))
    h' : length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat y)) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z})
      (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w}) h

hb-choice-right : ∀ {l s a b : RE} {loc : ℕ}
  {x y : U s} {z w : U a} {z' w' : U b} →
  (s ⊢ x >ᵍ y) →
  hbWord (RightU {l} {s} {loc} x) z z' ≡ hbWord (RightU {l} {s} {loc} y) w w' →
  (length (proj₁ (flat (RightU {l} {s} {loc} x))) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))) →
  HB s a b
hb-choice-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} dg eq h =
  x , y , z , w , z' , w' , dg , eq' , h'
  where
    eq' : hbWord x z z' ≡ hbWord y w w'
    eq' = trans
      (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {z' = z'}))
      (trans eq (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'}))
    h' : length (proj₁ (flat x)) Nat.+ length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat y)) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z})
      (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w}) h

hb-head-length : ∀ {l s a : RE} {loc : ℕ}
  {x : U l} {z : U s} {zA : U a} →
  length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+ length (proj₁ (flat zA)) ≡
  length (proj₁ (flat x)) Nat.+ length (proj₁ (flat (PairU {s} {a} {loc} z zA)))
hb-head-length {l = l} {s = s} {a = a} {loc = loc}
  {x = x} {z = z} {zA = zA} =
  trans (cong₂ Nat._+_ (StarBound.flat-PairU-len {l = l} {s = s} {loc = loc}
    {u = x} {v = z}) refl)
    (trans (NatProperties.+-assoc (length (proj₁ (flat x)))
      (length (proj₁ (flat z))) (length (proj₁ (flat zA))))
      (sym (cong₂ Nat._+_ refl
        (StarBound.flat-PairU-len {l = s} {s = a} {loc = loc} {u = z} {v = zA}))))

hb-concat-head→hb : ∀ {l s a b : RE} {loc : ℕ} →
  HB l (s ● a ` loc) b → HB (l ● s ` loc) a b
hb-concat-head→hb {l = l} {s = s} {a = a} {b = b} {loc = loc}
  (x , y , PairU z zA , PairU w wA , z' , w' , dg , eq , h) =
  PairU {l} {s} {loc} x z , PairU {l} {s} {loc} y w , zA , wA , z' , w' ,
    GreedyOrder.sub (GreedyOrder.seq₁ dg) , eq' , h'
  where
    eq' : hbWord (PairU {l} {s} {loc} x z) zA z' ≡
      hbWord (PairU {l} {s} {loc} y w) wA w'
    eq' = trans (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {zA = zA} {z' = z'})
      (trans eq (sym (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {zA = wA} {z' = w'})))
    h' : length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+
        length (proj₁ (flat zA)) Nat.<
      length (proj₁ (flat (PairU {l} {s} {loc} y w))) Nat.+ length (proj₁ (flat wA))
    h' = subst₂ Nat._<_
      (sym (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} {zA = zA}))
      (sym (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w} {zA = wA})) h

hb-concat-head : ∀ {l s a b : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {zA wA : U a} {z' w' : U b} →
  (l ⊢ x >ᵍ y) →
  hbWord (PairU {l} {s} {loc} x z) zA z' ≡
    hbWord (PairU {l} {s} {loc} y w) wA w' →
  (length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+
     length (proj₁ (flat zA)) Nat.<
   length (proj₁ (flat (PairU {l} {s} {loc} y w))) Nat.+
     length (proj₁ (flat wA))) →
  HB l (s ● a ` loc) b
hb-concat-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {zA = zA} {wA = wA}
  {z' = z'} {w' = w'} dg eq h =
  x , y , PairU {s} {a} {loc} z zA , PairU {s} {a} {loc} w wA , z' , w' ,
    dg , eq' , h'
  where
    eq' : hbWord x (PairU {s} {a} {loc} z zA) z' ≡
      hbWord y (PairU {s} {a} {loc} w wA) w'
    eq' = trans
      (sym (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {zA = zA} {z' = z'}))
      (trans eq (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {zA = wA} {z' = w'}))
    h' : length (proj₁ (flat x)) Nat.+
        length (proj₁ (flat (PairU {s} {a} {loc} z zA))) Nat.<
      length (proj₁ (flat y)) Nat.+
        length (proj₁ (flat (PairU {s} {a} {loc} w wA)))
    h' = subst₂ Nat._<_
      (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} {zA = zA})
      (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w} {zA = wA}) h

hb-tail-length : ∀ {l s a : RE} {loc : ℕ}
  {x : U l} {z : U s} {zA : U a} →
  length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+ length (proj₁ (flat zA)) ≡
  length (proj₁ (flat x)) Nat.+
    (length (proj₁ (flat z)) Nat.+ length (proj₁ (flat zA)))
hb-tail-length {l = l} {s = s} {a = a} {loc = loc}
  {x = x} {z = z} {zA = zA} =
  trans (cong₂ Nat._+_ (StarBound.flat-PairU-len {l = l} {s = s} {loc = loc}
    {u = x} {v = z}) refl) (NatProperties.+-assoc
      (length (proj₁ (flat x))) (length (proj₁ (flat z))) (length (proj₁ (flat zA))))

hb-concat-tail→hb : ∀ {l s a b : RE} {loc : ℕ} →
  HB s a b → HB (l ● s ` loc) a b
hb-concat-tail→hb {l = l} {s = s} {a = a} {b = b} {loc = loc}
  (z , w , zA , wA , z' , w' , dg , eq , h) =
  let x0 = StarBound.anyTree l
  in PairU {l} {s} {loc} x0 z , PairU {l} {s} {loc} x0 w , zA , wA , z' , w' ,
    GreedyOrder.sub (GreedyOrder.seq₂ refl dg) , eq' , h'
  where
    eq' : hbWord (PairU {l} {s} {loc} (StarBound.anyTree l) z) zA z' ≡
      hbWord (PairU {l} {s} {loc} (StarBound.anyTree l) w) wA w'
    eq' = trans (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = StarBound.anyTree l} {z = z} {zA = zA} {z' = z'})
      (trans (cong (λ q → proj₁ (flat (StarBound.anyTree l)) ++ q) eq)
        (sym (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
          {x = StarBound.anyTree l} {z = w} {zA = wA} {z' = w'})))
    h' : length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) z))) Nat.+
        length (proj₁ (flat zA)) Nat.<
      length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) w))) Nat.+
        length (proj₁ (flat wA))
    h0 = NatProperties.+-monoʳ-< (length (proj₁ (flat (StarBound.anyTree l)))) h
    h1 = subst (λ n →
        length (proj₁ (flat (StarBound.anyTree l))) Nat.+
          (length (proj₁ (flat z)) Nat.+ length (proj₁ (flat zA))) Nat.< n)
      (sym (hb-tail-length {l = l} {s = s} {a = a} {loc = loc}
        {x = StarBound.anyTree l} {z = w} {zA = wA})) h0
    h' = subst (λ n → n Nat.<
        length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) w))) Nat.+
          length (proj₁ (flat wA)))
      (sym (hb-tail-length {l = l} {s = s} {a = a} {loc = loc}
        {x = StarBound.anyTree l} {z = z} {zA = zA})) h1

hb-concat-tail : ∀ {l s a b : RE} {loc : ℕ}
  {x y : U l} {z w : U s} {zA wA : U a} {z' w' : U b} →
  x ≡ y → (s ⊢ z >ᵍ w) →
  hbWord (PairU {l} {s} {loc} x z) zA z' ≡
    hbWord (PairU {l} {s} {loc} y w) wA w' →
  (length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+
     length (proj₁ (flat zA)) Nat.<
   length (proj₁ (flat (PairU {l} {s} {loc} y w))) Nat.+
     length (proj₁ (flat wA))) →
  HB s a b
hb-concat-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {zA = zA} {wA = wA}
  {z' = z'} {w' = w'} refl dg eq h =
  z , w , zA , wA , z' , w' , dg , eq' , h'
  where
    eq' : hbWord z zA z' ≡ hbWord w wA w'
    eq' = ++-cancelˡ (proj₁ (flat x))
      (hbWord z zA z') (hbWord w wA w')
      (trans
        (sym (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
          {x = x} {z = z} {zA = zA} {z' = z'}))
        (trans eq (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
          {x = x} {z = w} {zA = wA} {z' = w'})))
    h' : length (proj₁ (flat z)) Nat.+ length (proj₁ (flat zA)) Nat.<
      length (proj₁ (flat w)) Nat.+ length (proj₁ (flat wA))
    h' = NatProperties.+-cancelˡ-< (length (proj₁ (flat x)))
      (length (proj₁ (flat z)) Nat.+ length (proj₁ (flat zA)))
      (length (proj₁ (flat w)) Nat.+ length (proj₁ (flat wA)))
      (subst₂ Nat._<_
        (hb-tail-length {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} {zA = zA})
        (hb-tail-length {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = w} {zA = wA}) h)

boundedHB→HB : ∀ {r a b : RE} {n : ℕ} →
  BoundedHB r a b n → HB r a b
boundedHB→HB (u , v , z , w , z' , w' , dg , eq , h , _ , _) =
  u , v , z , w , z' , w' , dg , eq , h

hb-choice-left-bounded : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ} →
  BoundedHB l a b n → BoundedHB (l + s ` loc) a b n
hb-choice-left-bounded {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  (x , y , z , w , z' , w' , dg , eq , h , le1 , le2) =
  LeftU {l} {s} {loc} x , LeftU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub (GreedyOrder.choice-ll dg) , eq' , h' , le1' , le2'
  where
    eq' : hbWord (LeftU {l} {s} {loc} x) z z' ≡
      hbWord (LeftU {l} {s} {loc} y) w w'
    eq' = trans (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {z' = z'})
      (trans eq (sym (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})))
    h' : length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (LeftU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z}))
      (sym (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w})) h
    le1' : length (hbWord (LeftU {l} {s} {loc} x) z z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {z' = z'})) le1
    le2' : length (hbWord (LeftU {l} {s} {loc} y) w w') ≤ n
    le2' = subst (λ k → length k ≤ n)
      (sym (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})) le2

hb-choice-right-bounded : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ} →
  BoundedHB s a b n → BoundedHB (l + s ` loc) a b n
hb-choice-right-bounded {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  (x , y , z , w , z' , w' , dg , eq , h , le1 , le2) =
  RightU {l} {s} {loc} x , RightU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub (GreedyOrder.choice-rr dg) , eq' , h' , le1' , le2'
  where
    eq' : hbWord (RightU {l} {s} {loc} x) z z' ≡
      hbWord (RightU {l} {s} {loc} y) w w'
    eq' = trans (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {z' = z'})
      (trans eq (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})))
    h' : length (proj₁ (flat (RightU {l} {s} {loc} x))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z}))
      (sym (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w})) h
    le1' : length (hbWord (RightU {l} {s} {loc} x) z z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {z' = z'})) le1
    le2' : length (hbWord (RightU {l} {s} {loc} y) w w') ≤ n
    le2' = subst (λ k → length k ≤ n)
      (sym (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {z' = w'})) le2

hb-concat-head-bounded : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ} →
  BoundedHB l (s ● a ` loc) b n → BoundedHB (l ● s ` loc) a b n
hb-concat-head-bounded {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  (x , y , PairU z zA , PairU w wA , z' , w' , dg , eq , h , le1 , le2) =
  PairU {l} {s} {loc} x z , PairU {l} {s} {loc} y w , zA , wA , z' , w' ,
    GreedyOrder.sub (GreedyOrder.seq₁ dg) , eq' , h' , le1' , le2'
  where
    eq' : hbWord (PairU {l} {s} {loc} x z) zA z' ≡
      hbWord (PairU {l} {s} {loc} y w) wA w'
    eq' = trans (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {zA = zA} {z' = z'})
      (trans eq (sym (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {zA = wA} {z' = w'})))
    h' : length (proj₁ (flat (PairU {l} {s} {loc} x z))) Nat.+
        length (proj₁ (flat zA)) Nat.<
      length (proj₁ (flat (PairU {l} {s} {loc} y w))) Nat.+ length (proj₁ (flat wA))
    h' = subst₂ Nat._<_
      (sym (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z} {zA = zA}))
      (sym (hb-head-length {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w} {zA = wA})) h
    le1' : length (hbWord (PairU {l} {s} {loc} x z) zA z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = x} {z = z} {zA = zA} {z' = z'})) le1
    le2' : length (hbWord (PairU {l} {s} {loc} y w) wA w') ≤ n
    le2' = subst (λ k → length k ≤ n)
      (sym (hbWord-pair-head {l = l} {s = s} {a = a} {b = b} {loc = loc}
        {x = y} {z = w} {zA = wA} {z' = w'})) le2

hb-length-pair-tail≤ : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ}
  (x : U l) (z : U s) (zA : U a) (z' : U b) →
  length (hbWord z zA z') ≤ n →
  length (hbWord (PairU {l} {s} {loc} x z) zA z') ≤
    length (proj₁ (flat x)) + n
hb-length-pair-tail≤ {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  x z zA z' le =
  subst (λ k → length k ≤ length (proj₁ (flat x)) + n)
    (sym (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {zA = zA} {z' = z'}))
    (length-append≤ (proj₁ (flat x)) (hbWord z zA z') {n = n} le)

hb-concat-tail-bounded : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ} →
  BoundedHB s a b n →
  BoundedHB (l ● s ` loc) a b (canonicalLen l + n)
hb-concat-tail-bounded {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  (z , w , zA , wA , z' , w' , dg , eq , h , le1 , le2) =
  let x0 = StarBound.anyTree l
  in PairU {l} {s} {loc} x0 z , PairU {l} {s} {loc} x0 w , zA , wA , z' , w' ,
    GreedyOrder.sub (GreedyOrder.seq₂ refl dg) , eq' , h' , le1' , le2'
  where
    eq' : hbWord (PairU {l} {s} {loc} (StarBound.anyTree l) z) zA z' ≡
      hbWord (PairU {l} {s} {loc} (StarBound.anyTree l) w) wA w'
    eq' = trans (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
      {x = StarBound.anyTree l} {z = z} {zA = zA} {z' = z'})
      (trans (cong (λ q → proj₁ (flat (StarBound.anyTree l)) ++ q) eq)
        (sym (hbWord-pair-tail {l = l} {s = s} {a = a} {b = b} {loc = loc}
          {x = StarBound.anyTree l} {z = w} {zA = wA} {z' = w'})))
    h0 = NatProperties.+-monoʳ-< (length (proj₁ (flat (StarBound.anyTree l)))) h
    h1 = subst (λ k →
        length (proj₁ (flat (StarBound.anyTree l))) Nat.+
          (length (proj₁ (flat z)) Nat.+ length (proj₁ (flat zA))) Nat.< k)
      (sym (hb-tail-length {l = l} {s = s} {a = a} {loc = loc}
        {x = StarBound.anyTree l} {z = w} {zA = wA})) h0
    h' : length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) z))) Nat.+
        length (proj₁ (flat zA)) Nat.<
      length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) w))) Nat.+
        length (proj₁ (flat wA))
    h' = subst (λ k → k Nat.<
        length (proj₁ (flat (PairU {l} {s} {loc} (StarBound.anyTree l) w))) Nat.+
          length (proj₁ (flat wA)))
      (sym (hb-tail-length {l = l} {s = s} {a = a} {loc = loc}
        {x = StarBound.anyTree l} {z = z} {zA = zA})) h1
    le1' = hb-length-pair-tail≤ {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
      (StarBound.anyTree l) z zA z' le1
    le2' = hb-length-pair-tail≤ {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
      (StarBound.anyTree l) w wA w' le2

hb-list-head-length : ∀ {m a : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} →
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
    length (proj₁ (flat z)) ≡
  length (proj₁ (flat x)) Nat.+
    length (proj₁ (flat (PairU {m * nε ` loc} {a} {loc}
      (ListU {m} {nε} {loc} xs) z)))
hb-list-head-length {m = m} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} with
  flat x | flat (ListU {m} {nε} {loc} xs) | flat z
... | (wx , _) | (wxs , _) | (wz , _) =
  trans (cong₂ Nat._+_ (length-++ wx {ys = wxs}) refl)
    (trans (NatProperties.+-assoc (length wx) (length wxs) (length wz))
      (sym (cong₂ Nat._+_ refl (length-++ wxs {ys = wz}))))

hb-list-tail-length : ∀ {m a : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} →
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
    length (proj₁ (flat z)) ≡
  length (proj₁ (flat x)) Nat.+
    (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
      length (proj₁ (flat z)))
hb-list-tail-length {m = m} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} with
  flat x | flat (ListU {m} {nε} {loc} xs) | flat z
... | (wx , _) | (wxs , _) | (wz , _) =
  trans (cong₂ Nat._+_ (length-++ wx {ys = wxs}) refl)
    (NatProperties.+-assoc (length wx) (length wxs) (length wz))

hb-list-tail-word : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z w : U a} {z' w' : U b} →
  x ≡ y →
  hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
    hbWord (ListU {m} {nε} {loc} (y ∷ ys)) w w' →
  hbWord (ListU {m} {nε} {loc} xs) z z' ≡
    hbWord (ListU {m} {nε} {loc} ys) w w'
hb-list-tail-word {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w}
  {z' = z'} {w' = w'} refl eq =
  ++-cancelˡ (proj₁ (flat x))
    (hbWord (ListU {m} {nε} {loc} xs) z z')
    (hbWord (ListU {m} {nε} {loc} ys) w w')
    (trans
      (sym (hbWord-list-tail {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z} {z' = z'}))
      (trans eq (hbWord-list-tail {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = x} {xs = ys} {z = w} {z' = w'})))

hb-list-tail-len< : ∀ {m a : RE} {nε : ε∉ m} {loc : ℕ}
  {x y : U m} {xs ys : List (U m)} {z w : U a} →
  x ≡ y →
  (length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))) Nat.+
     length (proj₁ (flat w))) →
  (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (ListU {m} {nε} {loc} ys))) Nat.+
     length (proj₁ (flat w)))
hb-list-tail-len< {m = m} {a = a} {nε = nε} {loc = loc}
  {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w} refl h =
  NatProperties.+-cancelˡ-< (length (proj₁ (flat x)))
    (length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
      length (proj₁ (flat z)))
    (length (proj₁ (flat (ListU {m} {nε} {loc} ys))) Nat.+
      length (proj₁ (flat w)))
    (subst₂ Nat._<_
      (hb-list-tail-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z})
      (hb-list-tail-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = ys} {z = w}) h)

hbWord-nil-left : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {z : U a} {z' : U b} →
  hbWord (ListU {m} {nε} {loc} []) z z' ≡ hbWord EmptyU z z'
hbWord-nil-left {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {z = z} {z' = z'} with flat z | flat z'
... | (wz , _) | (wz' , _) = refl

hb-star-pure-left-word : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} {z' : U b} →
  hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
    proj₁ (flat (PairU {m} {(m * nε ` loc) ● a ` loc} {loc} x
      (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z))) ++
    proj₁ (flat z')
hb-star-pure-left-word {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} {z' = z'} =
  trans (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
    {x = x} {xs = xs} {z = z} {z' = z'})
    (hbWord-pair-outer {l = m} {a = (m * nε ` loc) ● a ` loc} {b = b}
      {loc = loc} {x = x}
      {z = PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z}
      {z' = z'})

hb-star-pure-right-word : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {w : U a} {w' : U b} →
  hbWord (ListU {m} {nε} {loc} []) w w' ≡
    proj₁ (flat (PairU {ε} {a} {loc} EmptyU w)) ++ proj₁ (flat w')
hb-star-pure-right-word {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {w = w} {w' = w'} =
  trans (hbWord-nil-left {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
    {z = w} {z' = w'})
    (hbWord-pair-outer {l = ε} {a = a} {b = b} {loc = loc}
      {x = EmptyU} {z = w} {z' = w'})

hb-pure-left-length : ∀ {m a : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z : U a} →
  length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
    length (proj₁ (flat z)) ≡
  length (proj₁ (flat (PairU {m} {(m * nε ` loc) ● a ` loc} {loc} x
    (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z))))
hb-pure-left-length {m = m} {a = a} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} =
  trans (hb-list-head-length {m = m} {a = a} {nε = nε} {loc = loc}
    {x = x} {xs = xs} {z = z})
    (sym (StarBound.flat-PairU-len {l = m} {s = (m * nε ` loc) ● a ` loc}
      {loc = loc} {u = x}
      {v = PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z}))

hb-pure-right-length : ∀ {m a : RE} {nε : ε∉ m} {loc : ℕ} {w : U a} →
  length (proj₁ (flat (ListU {m} {nε} {loc} []))) Nat.+
    length (proj₁ (flat w)) ≡
  length (proj₁ (flat (PairU {ε} {a} {loc} EmptyU w)))
hb-pure-right-length {m = m} {a = a} {nε = nε} {loc = loc} {w = w}
  with flat w
... | (ww , _) = refl

hb-star-pure→shift : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {x : U m} {xs : List (U m)} {z w : U a} {z' w' : U b} →
  hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
    hbWord (ListU {m} {nε} {loc} []) w w' →
  (length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (ListU {m} {nε} {loc} []))) Nat.+
     length (proj₁ (flat w))) →
  ShiftCompletion.ShiftWitness
    (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b
hb-star-pure→shift {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {x = x} {xs = xs} {z = z} {w = w} {z' = z'} {w' = w'} eq h =
  shortCompletion→shiftWitness
    {l = m ● ((m * nε ` loc) ● a ` loc) ` loc}
    {s = ε ● a ` loc} {t = b}
    {u = PairU {m} {(m * nε ` loc) ● a ` loc} {loc} x
      (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z)}
    {v = PairU {ε} {a} {loc} EmptyU w}
    {z = z'} {w = w'}
    (trans (sym (hb-star-pure-left-word {m = m} {a = a} {b = b}
      {nε = nε} {loc = loc} {x = x} {xs = xs} {z = z} {z' = z'}))
      (trans eq (hb-star-pure-right-word {m = m} {a = a} {b = b}
        {nε = nε} {loc = loc} {w = w} {w' = w'})))
    (subst₂ Nat._<_
      (hb-pure-left-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z})
      (hb-pure-right-length {m = m} {a = a} {nε = nε} {loc = loc} {w = w}) h)

data StarHB (m a b : RE) (nε : ε∉ m) (loc : ℕ) : Set where
  head : HB m ((m * nε ` loc) ● a ` loc) b → StarHB m a b nε loc
  pure : ShiftCompletion.ShiftWitness
    (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b →
    StarHB m a b nε loc

normalizeStarHB : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ}
  {xs ys : List (U m)} {z w : U a} {z' w' : U b} →
  HBLists m a b nε loc xs ys → StarHB m a b nε loc
normalizeStarHB {xs = []} {ys = []}
  (z , w , z' , w' , GreedyOrder.sub (), eq , h) -- = -- rhs is not need for absurd pattern 
  -- ⊥-elim (λ { () })
normalizeStarHB {xs = []} {ys = y ∷ ys}
  (z , w , z' , w' , dg , eq , h) =
  ⊥-elim (no-ᵍ-nil-cons dg)
normalizeStarHB {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {xs = x ∷ xs} {ys = []}
  (z , w , z' , w' , GreedyOrder.sub GreedyOrder.star-cons-nil , eq , h) =
  pure (hb-star-pure→shift {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
    {x = x} {xs = xs} {z = z} {w = w} {z' = z'} {w' = w'} eq h)
normalizeStarHB {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {xs = x ∷ xs} {ys = y ∷ ys}
  (z , w , z' , w' , GreedyOrder.sub (GreedyOrder.star-head d) , eq , h) =
  head (x , y , PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z ,
    PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} ys) w , z' , w' ,
    d , eq' , h')
  where
    eq' : hbWord x (PairU {m * nε ` loc} {a} {loc}
        (ListU {m} {nε} {loc} xs) z) z' ≡
      hbWord y (PairU {m * nε ` loc} {a} {loc}
        (ListU {m} {nε} {loc} ys) w) w'
    eq' = trans
      (sym (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z} {z' = z'}))
      (trans eq (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z = w} {z' = w'}))
    h' : length (proj₁ (flat x)) Nat.+
        length (proj₁ (flat (PairU {m * nε ` loc} {a} {loc}
          (ListU {m} {nε} {loc} xs) z))) Nat.<
      length (proj₁ (flat y)) Nat.+
        length (proj₁ (flat (PairU {m * nε ` loc} {a} {loc}
          (ListU {m} {nε} {loc} ys) w)))
    h' = subst₂ Nat._<_
      (hb-list-head-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z})
      (hb-list-head-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z = w}) h
normalizeStarHB {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {xs = x ∷ xs} {ys = y ∷ ys}
  (z , w , z' , w' , GreedyOrder.sub (GreedyOrder.star-tail e d) , eq , h) =
  normalizeStarHB {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
    {xs = xs} {ys = ys} {z = z} {w = w} {z' = z'} {w' = w'}
    (z , w , z' , w' , d , eqTail , hTail)
  where
    eqTail : hbWord (ListU {m} {nε} {loc} xs) z z' ≡
      hbWord (ListU {m} {nε} {loc} ys) w w'
    eqTail = hb-list-tail-word {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w}
      {z' = z'} {w' = w'} e eq
    hTail : length (proj₁ (flat (ListU {m} {nε} {loc} xs))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (ListU {m} {nε} {loc} ys))) Nat.+
        length (proj₁ (flat w))
    hTail = hb-list-tail-len< {m = m} {a = a} {nε = nε} {loc = loc}
      {x = x} {y = y} {xs = xs} {ys = ys} {z = z} {w = w} e h

hb-star-head-bounded : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ} {n : ℕ} →
  BoundedHB m ((m * nε ` loc) ● a ` loc) b n →
  BoundedHB (m * nε ` loc) a b n
hb-star-head-bounded {m = m} {a = a} {b = b} {nε = nε} {loc = loc} {n = n}
  (x , y , PairU (ListU xs) z , PairU (ListU ys) w , z' , w' ,
    dg , eq , h , le1 , le2) =
  ListU {m} {nε} {loc} (x ∷ xs) , ListU {m} {nε} {loc} (y ∷ ys) ,
    z , w , z' , w' , GreedyOrder.sub (GreedyOrder.star-head dg) ,
    eq' , h' , le1' , le2'
  where
    eq' : hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
      hbWord (ListU {m} {nε} {loc} (y ∷ ys)) w w'
    eq' = trans (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
      {x = x} {xs = xs} {z = z} {z' = z'})
      (trans eq (sym (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z = w} {z' = w'})))
    h' : length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (ListU {m} {nε} {loc} (y ∷ ys)))) Nat.+
        length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-list-head-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z}))
      (sym (hb-list-head-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z = w})) h
    le1' : length (hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z} {z' = z'})) le1
    le2' : length (hbWord (ListU {m} {nε} {loc} (y ∷ ys)) w w') ≤ n
    le2' = subst (λ k → length k ≤ n)
      (sym (hbWord-list-head {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
        {x = y} {xs = ys} {z = w} {z' = w'})) le2

hb-star-pure-bounded : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ} {n : ℕ} →
  ShiftCompletion.BoundedShiftWitness
    (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b n →
  BoundedHB (m * nε ` loc) a b n
hb-star-pure-bounded {m = m} {a = a} {b = b} {nε = nε} {loc = loc} {n = n}
  (ShiftCompletion.shift-witness
    (PairU x (PairU (ListU xs) z)) (PairU EmptyU w) z' w' p hp hxy hzw , le) =
  ListU {m} {nε} {loc} (x ∷ xs) , ListU {m} {nε} {loc} [] ,
    z , w , z' , w' , GreedyOrder.sub GreedyOrder.star-cons-nil ,
    eq' , h' , le1' , le2'
  where
    sw : ShiftCompletion.ShiftWitness
      (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b
    sw = ShiftCompletion.shift-witness
      (PairU {m} {(m * nε ` loc) ● a ` loc} {loc} x
        (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z))
      (PairU {ε} {a} {loc} EmptyU w) z' w' p hp hxy hzw
    eq' : hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z' ≡
      hbWord (ListU {m} {nε} {loc} []) w w'
    eq' = trans (hb-star-pure-left-word {m = m} {a = a} {b = b}
      {nε = nε} {loc = loc} {x = x} {xs = xs} {z = z} {z' = z'})
      (trans (shift-completed-eq sw)
        (sym (hb-star-pure-right-word {m = m} {a = a} {b = b}
          {nε = nε} {loc = loc} {w = w} {w' = w'})))
    h' : length (proj₁ (flat (ListU {m} {nε} {loc} (x ∷ xs)))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (ListU {m} {nε} {loc} []))) Nat.+
        length (proj₁ (flat w))
    h' = subst₂ Nat._<_
      (sym (hb-pure-left-length {m = m} {a = a} {nε = nε} {loc = loc}
        {x = x} {xs = xs} {z = z}))
      (sym (hb-pure-right-length {m = m} {a = a} {nε = nε} {loc = loc} {w = w}))
      (shift-x<y {l = m ● ((m * nε ` loc) ● a ` loc) ` loc}
        {s = ε ● a ` loc} {t = b}
        {x = PairU {m} {(m * nε ` loc) ● a ` loc} {loc} x
          (PairU {m * nε ` loc} {a} {loc} (ListU {m} {nε} {loc} xs) z)}
        {y = PairU {ε} {a} {loc} EmptyU w} {p = p} hxy hp)
    le1' : length (hbWord (ListU {m} {nε} {loc} (x ∷ xs)) z z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hb-star-pure-left-word {m = m} {a = a} {b = b}
        {nε = nε} {loc = loc} {x = x} {xs = xs} {z = z} {z' = z'})) le
    right-common : hbWord (ListU {m} {nε} {loc} []) w w' ≡
      ShiftCompletion.commonWord
        (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b sw
    right-common = trans
      (hb-star-pure-right-word {m = m} {a = a} {b = b}
        {nε = nε} {loc = loc} {w = w} {w' = w'})
      (sym (shift-common-other sw))
    le2' : length (hbWord (ListU {m} {nε} {loc} []) w w') ≤ n
    le2' = subst (λ k → length k ≤ n) (sym right-common) le

hb-cross-left-word : ∀ {l s a b : RE} {loc : ℕ}
  {x : U l} {z : U a} {z' : U b} →
  hbWord (LeftU {l} {s} {loc} x) z z' ≡
    proj₁ (flat (PairU {l} {a} {loc} x z)) ++ proj₁ (flat z')
hb-cross-left-word {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {z = z} {z' = z'} =
  trans (hbWord-left {l = l} {s = s} {a = a} {b = b} {loc = loc}
    {x = x} {z = z} {z' = z'})
    (hbWord-pair-outer {l = l} {a = a} {b = b} {loc = loc}
      {x = x} {z = z} {z' = z'})

hb-cross-right-word : ∀ {l s a b : RE} {loc : ℕ}
  {y : U s} {w : U a} {w' : U b} →
  hbWord (RightU {l} {s} {loc} y) w w' ≡
    proj₁ (flat (PairU {s} {a} {loc} y w)) ++ proj₁ (flat w')
hb-cross-right-word {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {y = y} {w = w} {w' = w'} =
  trans (hbWord-right {l = l} {s = s} {a = a} {b = b} {loc = loc}
    {x = y} {z = w} {z' = w'})
    (hbWord-pair-outer {l = s} {a = a} {b = b} {loc = loc}
      {x = y} {z = w} {z' = w'})

hb-choice-cross-bounded : ∀ {l s a b : RE} {loc : ℕ} {n : ℕ} →
  ShiftCompletion.BoundedShiftWitness (l ● a ` loc) (s ● a ` loc) b n →
  BoundedHB (l + s ` loc) a b n
hb-choice-cross-bounded {l = l} {s = s} {a = a} {b = b} {loc = loc} {n = n}
  (ShiftCompletion.shift-witness (PairU x z) (PairU y w) z' w' p hp hxy hzw , le) =
  LeftU {l} {s} {loc} x , RightU {l} {s} {loc} y , z , w , z' , w' ,
    GreedyOrder.sub GreedyOrder.choice-lr , eq' , h' , le1' , le2'
  where
    sw : ShiftCompletion.ShiftWitness (l ● a ` loc) (s ● a ` loc) b
    sw = ShiftCompletion.shift-witness
      (PairU {l} {a} {loc} x z) (PairU {s} {a} {loc} y w) z' w' p hp hxy hzw
    eq' : hbWord (LeftU {l} {s} {loc} x) z z' ≡
      hbWord (RightU {l} {s} {loc} y) w w'
    eq' = trans (hb-cross-left-word {l = l} {s = s} {a = a} {b = b}
      {loc = loc} {x = x} {z = z} {z' = z'})
      (trans (shift-completed-eq sw)
        (sym (hb-cross-right-word {l = l} {s = s} {a = a} {b = b}
          {loc = loc} {y = y} {w = w} {w' = w'})))
    left-length : length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+
        length (proj₁ (flat z)) ≡
      length (proj₁ (flat (PairU {l} {a} {loc} x z)))
    left-length = trans
      (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z})
      (sym (StarBound.flat-PairU-len {l = l} {s = a} {loc = loc} {u = x} {v = z}))
    right-length : length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+
        length (proj₁ (flat w)) ≡
      length (proj₁ (flat (PairU {s} {a} {loc} y w)))
    right-length = trans
      (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w})
      (sym (StarBound.flat-PairU-len {l = s} {s = a} {loc = loc} {u = y} {v = w}))
    h' : length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+
        length (proj₁ (flat z)) Nat.<
      length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))
    h' = subst₂ Nat._<_ (sym left-length) (sym right-length)
      (shift-x<y {l = l ● a ` loc} {s = s ● a ` loc} {t = b}
        {x = PairU {l} {a} {loc} x z} {y = PairU {s} {a} {loc} y w}
        {p = p} hxy hp)
    le1' : length (hbWord (LeftU {l} {s} {loc} x) z z') ≤ n
    le1' = subst (λ k → length k ≤ n)
      (sym (hb-cross-left-word {l = l} {s = s} {a = a} {b = b}
        {loc = loc} {x = x} {z = z} {z' = z'})) le
    right-common : hbWord (RightU {l} {s} {loc} y) w w' ≡
      ShiftCompletion.commonWord (l ● a ` loc) (s ● a ` loc) b sw
    right-common = trans
      (hb-cross-right-word {l = l} {s = s} {a = a} {b = b}
        {loc = loc} {y = y} {w = w} {w' = w'})
      (sym (shift-common-other sw))
    le2' : length (hbWord (RightU {l} {s} {loc} y) w w') ≤ n
    le2' = subst (λ k → length k ≤ n) (sym right-common) le

hb-choice-cross→shift : ∀ {l s a b : RE} {loc : ℕ}
  {x : U l} {y : U s} {z w : U a} {z' w' : U b} →
  hbWord (LeftU {l} {s} {loc} x) z z' ≡ hbWord (RightU {l} {s} {loc} y) w w' →
  (length (proj₁ (flat (LeftU {l} {s} {loc} x))) Nat.+
     length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat (RightU {l} {s} {loc} y))) Nat.+ length (proj₁ (flat w))) →
  ShiftCompletion.ShiftWitness (l ● a ` loc) (s ● a ` loc) b
hb-choice-cross→shift {l = l} {s = s} {a = a} {b = b} {loc = loc}
  {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} eq h =
  hb-cross→shift {l = l} {s = s} {a = a} {b = b} {loc = loc}
    {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} eq
    (subst₂ Nat._<_
      (hb-length-left {l = l} {s = s} {a = a} {loc = loc} {x = x} {z = z})
      (hb-length-right {l = l} {s = s} {a = a} {loc = loc} {x = y} {z = w}) h)

hbBound-star : ∀ {m a b : RE} {nε : ε∉ m} {loc : ℕ} {nHead nPure : ℕ} →
  (HB m ((m * nε ` loc) ● a ` loc) b →
    BoundedHB m ((m * nε ` loc) ● a ` loc) b nHead) →
  (ShiftCompletion.ShiftWitness
    (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b →
    ShiftCompletion.BoundedShiftWitness
      (m ● ((m * nε ` loc) ● a ` loc) ` loc) (ε ● a ` loc) b nPure) →
  HB (m * nε ` loc) a b →
  BoundedHB (m * nε ` loc) a b (nHead Nat.⊔ nPure)
hbBound-star {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
  {nHead = nHead} {nPure = nPure} bHead f
  (ListU {nε = nε} {loc = loc} xs , ListU ys , z , w , z' , w' , dg , eq , h) with
  normalizeStarHB {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
    {xs = xs} {ys = ys} {z = z} {w = w} {z' = z'} {w' = w'}
    (z , w , z' , w' , dg , eq , h)
... | head child =
  hb-bound-lift (m * nε ` loc) a b (m≤m⊔n nHead nPure)
    (hb-star-head-bounded {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
      (bHead child))
... | pure sw =
  hb-bound-lift (m * nε ` loc) a b (m≤n⊔m nHead nPure)
    (hb-star-pure-bounded {m = m} {a = a} {b = b} {nε = nε} {loc = loc}
      (f sw))

HBBoundResult : (r a b : RE) → Set
HBBoundResult r a b = Σ ℕ λ n → HB r a b → BoundedHB r a b n

reSize-lt-★ : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  reSize m Nat.< reSize (m * nε ` loc)
reSize-lt-★ {m = m} {nε = nε} {loc = loc} =
  s≤s NatProperties.≤-refl

hbBound : (r a b : RE) → HBBoundResult r a b
hbBound r a b =
  NatInd.<-rec
    (λ n → ∀ (r' : RE) → reSize r' ≡ n → (a' b' : RE) → HBBoundResult r' a' b')
    step (reSize r) r refl a b
  where
    step : ∀ (n : ℕ) →
      (∀ {m : ℕ} → m Nat.< n → ∀ (r' : RE) → reSize r' ≡ m →
        (a' b' : RE) → HBBoundResult r' a' b') →
      ∀ (r' : RE) → reSize r' ≡ n → (a' b' : RE) → HBBoundResult r' a' b'
    step n ih ε hr a' b' = zero , λ { (EmptyU , EmptyU , z , w , z' , w' , dg , eq , h) →
      ⊥-elim (GreedyOrder.>→¬≡ dg refl) }
    step n ih ($ c ` loc) hr a' b' = zero , λ { (LetterU _ , LetterU _ , z , w , z' , w' , dg , eq , h) →
      ⊥-elim (GreedyOrder.>→¬≡ dg refl) }
    step n ih (l + s ` loc) hr a' b' =
      let h₁ = subst (λ k → reSize l Nat.< k) hr
            (reSize-lt-+-l {l = l} {s = s} {loc = loc})
          h₂ = subst (λ k → reSize s Nat.< k) hr
            (reSize-lt-+-r {l = l} {s = s} {loc = loc})
          (n₁ , b₁) = ih {m = reSize l} h₁ l refl a' b'
          (n₂ , b₂) = ih {m = reSize s} h₂ s refl a' b'
          (nEq , f) = ShiftCompletion.counterexampleBound
            (l ● a' ` loc) (s ● a' ` loc) b'
      in (n₁ Nat.⊔ n₂) Nat.⊔ nEq , λ {
        (LeftU x , LeftU y , z , w , z' , w' ,
          GreedyOrder.sub (GreedyOrder.choice-ll d) , eq , h) →
          hb-bound-lift (l + s ` loc) a' b'
            (≤-trans (m≤m⊔n n₁ n₂) (m≤m⊔n (n₁ Nat.⊔ n₂) nEq))
            (hb-choice-left-bounded {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
              (b₁ (x , y , z , w , z' , w' , d , eq , h)))
      ; (RightU x , RightU y , z , w , z' , w' ,
          GreedyOrder.sub (GreedyOrder.choice-rr d) , eq , h) →
          hb-bound-lift (l + s ` loc) a' b'
            (≤-trans (m≤n⊔m n₁ n₂) (m≤m⊔n (n₁ Nat.⊔ n₂) nEq))
            (hb-choice-right-bounded {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
              (b₂ (x , y , z , w , z' , w' , d , eq , h)))
      ; (LeftU x , RightU y , z , w , z' , w' , dg , eq , h) →
          hb-bound-lift (l + s ` loc) a' b' (m≤n⊔m (n₁ Nat.⊔ n₂) nEq)
            (hb-choice-cross-bounded {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
              (f (hb-choice-cross→shift {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
                {x = x} {y = y} {z = z} {w = w} {z' = z'} {w' = w'} eq h)))
      ; (RightU x , LeftU y , z , w , z' , w' , dg , eq , h) →
          ⊥-elim (no-ᵍ-rl dg) }
    step n ih (l ● s ` loc) hr a' b' =
      let h₁ = subst (λ k → reSize l Nat.< k) hr
            (reSize-lt-●-l {l = l} {s = s} {loc = loc})
          h₂ = subst (λ k → reSize s Nat.< k) hr
            (reSize-lt-●-r {l = l} {s = s} {loc = loc})
          (n₁ , b₁) = ih {m = reSize l} h₁ l refl (s ● a' ` loc) b'
          (n₂ , b₂) = ih {m = reSize s} h₂ s refl a' b'
      in n₁ Nat.⊔ (canonicalLen l + n₂) , λ {
        (PairU x z , PairU y w , zA , wA , z' , w' ,
          GreedyOrder.sub (GreedyOrder.seq₁ d) , eq , h) →
          hb-bound-lift (l ● s ` loc) a' b' (m≤m⊔n n₁ (canonicalLen l + n₂))
            (hb-concat-head-bounded {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
              (b₁ (hb-concat-head {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
                {x = x} {y = y} {z = z} {w = w} {zA = zA} {wA = wA}
                {z' = z'} {w' = w'} d eq h)))
      ; (PairU x z , PairU y w , zA , wA , z' , w' ,
          GreedyOrder.sub (GreedyOrder.seq₂ e d) , eq , h) →
          hb-bound-lift (l ● s ` loc) a' b' (m≤n⊔m n₁ (canonicalLen l + n₂))
            (hb-concat-tail-bounded {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
              (b₂ (hb-concat-tail {l = l} {s = s} {a = a'} {b = b'} {loc = loc}
                {x = x} {y = y} {z = z} {w = w} {zA = zA} {wA = wA}
                {z' = z'} {w' = w'} e d eq h))) }
    step n ih (m * nε ` loc) hr a' b' =
      let hHead = subst (λ k → reSize m Nat.< k) hr
            (reSize-lt-★ {m = m} {nε = nε} {loc = loc})
          (nHead , bHead) = ih {m = reSize m} hHead m refl
            ((m * nε ` loc) ● a' ` loc) b'
          (nPure , f) = ShiftCompletion.counterexampleBound
            (m ● ((m * nε ` loc) ● a' ` loc) ` loc) (ε ● a' ` loc) b'
      in nHead Nat.⊔ nPure , λ witness →
        hbBound-star {m = m} {a = a'} {b = b'} {nε = nε} {loc = loc}
          {nHead = nHead} {nPure = nPure} bHead f witness
```

```agda
-- Finite enumeration of the six parse trees in an HB witness.  The bound
-- supplies the word length; `gbTreesUpTo` supplies every parse tree of each
-- bounded word, including all star parse trees.
hbList6 : ∀ {A B C D E F : Set} → List A → List B → List C → List D →
  List E → List F → List (A × B × C × D × E × F)
hbList6 as bs cs ds es fs = concatMap (λ a →
  concatMap (λ b →
    concatMap (λ c →
      concatMap (λ d →
        concatMap (λ e →
          List.map (λ f → (a , b , c , d , e , f)) fs) es) ds) cs) bs) as

hbList6-member : ∀ {A B C D E F : Set}
  {a : A} {b : B} {c : C} {d : D} {e : E} {f : F}
  {as : List A} {bs : List B} {cs : List C} {ds : List D}
  {es : List E} {fs : List F}
  → Any (_≡_ a) as → Any (_≡_ b) bs → Any (_≡_ c) cs →
    Any (_≡_ d) ds → Any (_≡_ e) es → Any (_≡_ f) fs
  → Any (_≡_ (a , b , c , d , e , f)) (hbList6 as bs cs ds es fs)
hbList6-member ha hb hc hd he hf =
  Finite.∈-concatMap ha
    (Finite.∈-concatMap hb
      (Finite.∈-concatMap hc
        (Finite.∈-concatMap hd
          (Finite.∈-concatMap he (Finite.∈-map hf)))))

hbTrees6 : (r a b : RE) → ℕ → List (U r × U r × U a × U a × U b × U b)
hbTrees6 r a b n = hbList6 (gbTreesUpTo r n) (gbTreesUpTo r n)
  (gbTreesUpTo a n) (gbTreesUpTo a n) (gbTreesUpTo b n) (gbTreesUpTo b n)

hbSixHB : (r a b : RE) → (U r × U r × U a × U a × U b × U b) → Set
hbSixHB r a b (u , v , z , w , z' , w') =
  (r ⊢ u >ᵍ v) × (hbWord u z z' ≡ hbWord v w w') ×
  (length (proj₁ (flat u)) Nat.+ length (proj₁ (flat z)) Nat.<
   length (proj₁ (flat v)) Nat.+ length (proj₁ (flat w)))

hbSixHB? : (r a b : RE) →
  (q : U r × U r × U a × U a × U b × U b) → Dec (hbSixHB r a b q)
hbSixHB? r a b (u , v , z , w , z' , w') with
  dec-ᵍ-all r u v | word-≟ (hbWord u z z') (hbWord v w w') |
  NatProperties._<?_ (length (proj₁ (flat u)) Nat.+ length (proj₁ (flat z)))
    (length (proj₁ (flat v)) Nat.+ length (proj₁ (flat w)))
... | yes dg | yes eq | yes h = yes (dg , eq , h)
... | no ¬dg | _ | _ = no λ { (dg , _ , _) → ¬dg dg }
... | yes dg | no ¬eq | _ = no λ { (dg , eq , _) → ¬eq eq }
... | yes dg | yes eq | no ¬h = no λ { (dg , eq , h) → ¬h h }

HBExists : (r a b : RE) → ℕ → Set
HBExists r a b n = Σ (U r × U r × U a × U a × U b × U b) λ q →
  Any (_≡_ q) (hbTrees6 r a b n) × hbSixHB r a b q

hbExists? : (r a b : RE) → (n : ℕ) → Dec (HBExists r a b n)
hbExists? r a b n =
  gbExistsQuad? (hbSixHB r a b) (hbSixHB? r a b) (hbTrees6 r a b n)

hbExists→HB : ∀ {r a b : RE} {n : ℕ} → HBExists r a b n → HB r a b
hbExists→HB {r} {a} {b} {n}
  ((u , v , z , w , z' , w') , _ , (dg , eq , h)) =
  u , v , z , w , z' , w' , dg , eq , h

boundedHB→Exists : ∀ {r a b : RE} {n : ℕ} → BoundedHB r a b n → HBExists r a b n
boundedHB→Exists {r} {a} {b} {n}
  (u , v , z , w , z' , w' , dg , eq , h , le1 , le2) =
  (u , v , z , w , z' , w') ,
    hbList6-member
      (gbTreeUpTo-member {r = r} {n = n} {u = u}
        (hb-u≤ {r = r} {a = a} {b = b} {n = n}
          {u = u} {z = z} {z' = z'} le1))
      (gbTreeUpTo-member {r = r} {n = n} {u = v}
        (hb-u≤ {r = r} {a = a} {b = b} {n = n}
          {u = v} {z = w} {z' = w'} le2))
      (gbTreeUpTo-member {r = a} {n = n} {u = z}
        (hb-z≤ {r = r} {a = a} {b = b} {n = n}
          {u = u} {z = z} {z' = z'} le1))
      (gbTreeUpTo-member {r = a} {n = n} {u = w}
        (hb-z≤ {r = r} {a = a} {b = b} {n = n}
          {u = v} {z = w} {z' = w'} le2))
      (gbTreeUpTo-member {r = b} {n = n} {u = z'}
        (hb-z'≤ {r = r} {a = a} {b = b} {n = n}
          {u = u} {z = z} {z' = z'} le1))
      (gbTreeUpTo-member {r = b} {n = n} {u = w'}
        (hb-z'≤ {r = r} {a = a} {b = b} {n = n}
          {u = v} {z = w} {z' = w'} le2)) ,
    dg , eq , h

hb? : (r a b : RE) → Dec (HB r a b)
hb? r a b with hbBound r a b
... | n , bound with hbExists? r a b n
...   | yes e = yes (hbExists→HB {n = n} e)
...   | no ¬e = no λ h → ¬e (boundedHB→Exists (bound h))

-- With an empty first continuation, HB is exactly ShortBadForward.
hbWord-empty-left : ∀ {r t : RE} {u : U r} {z : U t} →
  hbWord u EmptyU z ≡ proj₁ (flat u) ++ proj₁ (flat z)
hbWord-empty-left {u = u} {z = z} with flat u | flat z
... | (wu , _) | (wz , _) = cong (λ q → q ++ wz) (++-identityʳ wu)

hb-length-empty-left : ∀ {r : RE} {u : U r} →
  length (proj₁ (flat u)) Nat.+ length (proj₁ (flat EmptyU)) ≡
  length (proj₁ (flat u))
hb-length-empty-left {u = u} =
  NatProperties.+-identityʳ (length (proj₁ (flat u)))

shortBadForward→hb : ∀ {r t : RE} → ShortBadForward r t → HB r ε t
shortBadForward→hb {r} {t} (u , v , z , w , eq , (h , dg)) =
  u , v , EmptyU , EmptyU , z , w , dg ,
    (trans (hbWord-empty-left {r = r} {t = t} {u = u} {z = z})
      (trans eq (sym (hbWord-empty-left {r = r} {t = t} {u = v} {z = w})))) ,
    (subst₂ Nat._<_
      (sym (hb-length-empty-left {r = r} {u = u}))
      (sym (hb-length-empty-left {r = r} {u = v})) h)

hb→shortBadForward : ∀ {r t : RE} → HB r ε t → ShortBadForward r t
hb→shortBadForward {r} {t}
  (u , v , EmptyU , EmptyU , z , w , dg , eq , h) =
  u , v , z , w ,
    (trans (sym (hbWord-empty-left {r = r} {t = t} {u = u} {z = z}))
      (trans eq (hbWord-empty-left {r = r} {t = t} {u = v} {z = w}))) ,
    (subst₂ Nat._<_
      (hb-length-empty-left {r = r} {u = u})
      (hb-length-empty-left {r = r} {u = v}) h) , dg

ShortBadForward? : (r t : RE) → Dec (ShortBadForward r t)
ShortBadForward? r t with hb? r ε t
... | yes h = yes (hb→shortBadForward h)
... | no ¬h = no λ s → ¬h (shortBadForward→hb s)

ShortBad? : (r t : RE) → Dec (ShortBad r t)
ShortBad? r t with ShortBadForward? r t
... | yes h = yes (forward→shortBad h)
... | no ¬h = no λ s → ¬h (shortBad→forward s)
```

```agda
-- `Bad` is exactly the union of its strict-length leaf and `NonStable`.
bad-split-short-nonStable-no : ∀ {r t : RE} →
  Bad r t → ¬ ShortBad r t → ¬ NonStable r → ⊥
bad-split-short-nonStable-no b ¬sb ¬ns with bad-split-short-nonStable b
... | inj₁ sb = ¬sb sb
... | inj₂ ns = ¬ns ns

badFromShortNonStable? : (r t : RE) → Dec (NonStable r) → Dec (Bad r t)
badFromShortNonStable? r t dns with ShortBad? r t | dns
... | yes sb | _ = yes (short-nonStable→bad (inj₁ sb))
... | no ¬sb | yes ns = yes (short-nonStable→bad (inj₂ ns))
... | no ¬sb | no ¬ns = no λ b → bad-split-short-nonStable-no b ¬sb ¬ns

nonStable-choice-no : ∀ {l s : RE} {loc : ℕ} →
  NonStable (l + s ` loc) → ¬ NonStable l → ¬ NonStable s → ⊥
nonStable-choice-no ns ¬l ¬s with nonStable-choice ns
... | inj₁ child = ¬l child
... | inj₂ child = ¬s child

nonStable-concat-no : ∀ {l s : RE} {loc : ℕ} →
  NonStable (l ● s ` loc) → ¬ NonStable s → ¬ Bad l s → ⊥
nonStable-concat-no ns ¬s ¬b with nonStable-concat ns
... | inj₁ child = ¬s child
... | inj₂ bad = ¬b bad

nonStable-star-no : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  ¬ Bad m (m * nε ` loc) → ¬ NonStable (m * nε ` loc)
nonStable-star-no {m = m} {nε = nε} {loc = loc} noBad ns =
  let w , at = NonStable→∃NonStableAt ns
  in noNonStableStar {m = m} {nε = nε} {loc = loc}
    noBad (length w) refl at

nonStable-choice-step : ∀ {l s : RE} {loc : ℕ} →
  Dec (NonStable l) → Dec (NonStable s) → Dec (NonStable (l + s ` loc))
nonStable-choice-step {l = l} {s = s} {loc = loc} dl ds with dl | ds
... | yes child | _ = yes (nonStable-choice-left {l = l} {s = s} {loc = loc} child)
... | no ¬l | yes child = yes (nonStable-choice-right {l = l} {s = s} {loc = loc} child)
... | no ¬l | no ¬s = no λ parent → nonStable-choice-no parent ¬l ¬s

nonStable-concat-step : ∀ {l s : RE} {loc : ℕ} →
  Dec (NonStable l) → Dec (NonStable s) → Dec (NonStable (l ● s ` loc))
nonStable-concat-step {l = l} {s = s} {loc = loc} dl ds with
  badFromShortNonStable? l s dl | ds
... | yes b | _ = yes (bad-concat-head-ε {l = l} {s = s} {loc = loc} b)
... | no ¬b | yes ns = yes (nonStable-concat-tail {l = l} {s = s} {loc = loc} ns)
... | no ¬b | no ¬ns = no λ parent → nonStable-concat-no parent ¬ns ¬b

nonStable-star-step : ∀ {m : RE} {nε : ε∉ m} {loc : ℕ} →
  Dec (NonStable m) → Dec (NonStable (m * nε ` loc))
nonStable-star-step {m = m} {nε = nε} {loc = loc} dm with
  badFromShortNonStable? m (m * nε ` loc) dm
... | yes b = yes (bad-star-head-ε {m = m} {nε = nε} {loc = loc} b)
... | no ¬b = no (nonStable-star-no ¬b)

-- The size induction makes every recursive call explicit through `ih`.
-- In particular, the star case only recurses to `m`, never to the star itself.
nonStable? : (r : RE) → Dec (NonStable r)
nonStable? r =
  NatInd.<-rec
    (λ n → ∀ (r' : RE) → reSize r' ≡ n → Dec (NonStable r'))
    step (reSize r) r refl
  where
    step : ∀ (n : ℕ) →
      (∀ {m : ℕ} → m Nat.< n → ∀ (r' : RE) → reSize r' ≡ m →
        Dec (NonStable r')) →
      ∀ (r' : RE) → reSize r' ≡ n → Dec (NonStable r')
    step n ih ε hr = no λ { (EmptyU , EmptyU , eq , mm) → orderMismatch-irrefl mm }
    step n ih ($ c ` loc) hr = no λ { (LetterU _ , LetterU _ , eq , mm) → orderMismatch-irrefl mm }
    step n ih (l + s ` loc) hr =
      nonStable-choice-step
        (ih {m = reSize l}
          (subst (λ k → reSize l Nat.< k) hr
            (reSize-lt-+-l {l = l} {s = s} {loc = loc})) l refl)
        (ih {m = reSize s}
          (subst (λ k → reSize s Nat.< k) hr
            (reSize-lt-+-r {l = l} {s = s} {loc = loc})) s refl)
    step n ih (l ● s ` loc) hr =
      nonStable-concat-step
        (ih {m = reSize l}
          (subst (λ k → reSize l Nat.< k) hr
            (reSize-lt-●-l {l = l} {s = s} {loc = loc})) l refl)
        (ih {m = reSize s}
          (subst (λ k → reSize s Nat.< k) hr
            (reSize-lt-●-r {l = l} {s = s} {loc = loc})) s refl)
    step n ih (m * nε ` loc) hr =
      nonStable-star-step
        (ih {m = reSize m}
          (subst (λ k → reSize m Nat.< k) hr
            (reSize-lt-★ {m = m} {nε = nε} {loc = loc})) m refl)

stable? : ∀ (r : RE) → Dec (Stable r)
stable? r = dec-Stable-from-NonStable (nonStable? r)
```
