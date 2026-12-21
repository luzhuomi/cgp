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
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_; >→¬≡ to >ᵖ→¬≡)

import cgp.posix.PartialDerivative as PosixPD

import cgp.Utils as Utils
open Utils using (lookup-All; ≤suc-strengthen; NoDup; nd[]; nd∷)

import Data.Char as Char
open Char using (Char)

import Data.List as List
open List using (List; _∷_; []; _++_; length)

import Data.List.Properties as ListProperties
open ListProperties using (length-++; ++-assoc)

import Data.List.Relation.Unary.Any as Any
open Any using (Any; here; there)

import Data.List.Relation.Unary.All as All
open All using (All)

import Data.List.Relation.Unary.All.Properties as AllProperties
open AllProperties using (++⁺)

import Data.Nat as Nat
open Nat using (ℕ; suc; zero; _<_; _>_; _≤_; s≤s; z≤n)

import Data.Nat.Properties as NatProperties
open NatProperties using
  (<-asym; <-irrefl; <⇒≢; +-suc; +-identityʳ; _≤?_
  ; ≤-trans; ≤-refl; n≤1+n; +-mono-≤)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using (Σ; _,_; _×_; proj₁; proj₂)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; sym; trans; subst; subst₂)

import Relation.Nullary as Nullary
open Nullary using (¬_)

import Data.Empty as Empty
open Empty using (⊥-elim)

import Data.Bool as Bool
open Bool using (true)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing)


import cgp.ambig.AmbigCheck as AmbigCheck
open AmbigCheck using (UnAmbig)

import cgp.robust.greedyposix.Stable as Stable
open Stable using (Stable; stable)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (tri; no-ᵍ-rl; no-ᵖ-if-shorter)

import cgp.robust.greedyposix.RobustCheck as RobustExamples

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
-- The two inner order relations have exactly the same rules.  Translate
-- a derivation from one presentation to the other; the top-level POSIX
-- length layer is the only place where the two orders can differ.
innerᵍ→ᵖ : ∀ { r : RE } { u v : U r }
  → GreedyOrder._⊢_>ⁱ_ r u v → PosixOrder._⊢_>ⁱ_ r u v
innerᵍ→ᵖ (GreedyOrder.seq₁ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} d) =
  PosixOrder.seq₁ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w}
    (innerᵍ→ᵖ {r = l} {u = x} {v = y} d)
innerᵍ→ᵖ (GreedyOrder.seq₂ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} e d) =
  PosixOrder.seq₂ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} e
    (innerᵍ→ᵖ {r = s} {u = z} {v = w} d)
innerᵍ→ᵖ GreedyOrder.choice-lr = PosixOrder.choice-lr
innerᵍ→ᵖ (GreedyOrder.choice-ll {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} d) =
  PosixOrder.choice-ll {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} (innerᵍ→ᵖ {r = l} {u = x} {v = y} d)
innerᵍ→ᵖ (GreedyOrder.choice-rr {l = l} {r = s} {loc = loc}
    {v₂ = x} {v₂' = y} d) =
  PosixOrder.choice-rr {l = l} {r = s} {loc = loc}
    {v₂ = x} {v₂' = y} (innerᵍ→ᵖ {r = s} {u = x} {v = y} d)
innerᵍ→ᵖ GreedyOrder.star-cons-nil = PosixOrder.star-cons-nil
innerᵍ→ᵖ (GreedyOrder.star-head {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} d) =
  PosixOrder.star-head {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws}
    (innerᵍ→ᵖ {r = m} {u = x} {v = y} d)
innerᵍ→ᵖ (GreedyOrder.star-tail {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} e d) =
  PosixOrder.star-tail {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} e
    (innerᵍ→ᵖ {r = m * nε ` loc} {u = ListU zs} {v = ListU ws} d)

innerᵖ→ᵍ : ∀ { r : RE } { u v : U r }
  → PosixOrder._⊢_>ⁱ_ r u v → GreedyOrder._⊢_>ⁱ_ r u v
innerᵖ→ᵍ (PosixOrder.seq₁ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} d) =
  GreedyOrder.seq₁ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w}
    (innerᵖ→ᵍ {r = l} {u = x} {v = y} d)
innerᵖ→ᵍ (PosixOrder.seq₂ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} e d) =
  GreedyOrder.seq₂ {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} {v₂ = z} {v₂' = w} e
    (innerᵖ→ᵍ {r = s} {u = z} {v = w} d)
innerᵖ→ᵍ PosixOrder.choice-lr = GreedyOrder.choice-lr
innerᵖ→ᵍ (PosixOrder.choice-ll {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} d) =
  GreedyOrder.choice-ll {l = l} {r = s} {loc = loc}
    {v₁ = x} {v₁' = y} (innerᵖ→ᵍ {r = l} {u = x} {v = y} d)
innerᵖ→ᵍ (PosixOrder.choice-rr {l = l} {r = s} {loc = loc}
    {v₂ = x} {v₂' = y} d) =
  GreedyOrder.choice-rr {l = l} {r = s} {loc = loc}
    {v₂ = x} {v₂' = y} (innerᵖ→ᵍ {r = s} {u = x} {v = y} d)
innerᵖ→ᵍ PosixOrder.star-cons-nil = GreedyOrder.star-cons-nil
innerᵖ→ᵍ (PosixOrder.star-head {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} d) =
  GreedyOrder.star-head {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws}
    (innerᵖ→ᵍ {r = m} {u = x} {v = y} d)
innerᵖ→ᵍ (PosixOrder.star-tail {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} e d) =
  GreedyOrder.star-tail {r = m} {loc = loc} {nε = nε}
    {v₁ = x} {v₂ = y} {vs₁ = zs} {vs₂ = ws} e
    (innerᵖ→ᵍ {r = m * nε ` loc} {u = ListU zs} {v = ListU ws} d)

orders-agree-at-equal-length : ∀ { r : RE } { u v : U r }
  → length (proj₁ (flat u)) ≡ length (proj₁ (flat v))
  → ((r ⊢ u >ᵍ v → r ⊢ u >ᵖ v) × (r ⊢ u >ᵖ v → r ⊢ u >ᵍ v))
orders-agree-at-equal-length {r} {u} {v} eq = to , from
  where
    to : r ⊢ u >ᵍ v → r ⊢ u >ᵖ v
    to (GreedyOrder.sub dⁱ) = PosixOrder.len-≡ eq (innerᵍ→ᵖ dⁱ)
    from : r ⊢ u >ᵖ v → r ⊢ u >ᵍ v
    from (PosixOrder.len-≡ _ dⁱ) = GreedyOrder.sub (innerᵖ→ᵍ dⁱ)
    from (PosixOrder.len-> h) = ⊥-elim (<⇒≢ h (sym eq))

stable? : ∀ ( r : RE )
  → Dec (Stable r )
stable? r = yes (Stable.stable λ u v eq →
  orders-agree-at-equal-length (cong length eq))
```
