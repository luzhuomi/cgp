# IsoCheck (greedy ↔ LNE): the decision layer

The decision half of the `cgp.robust.greedylne.Iso` assessment. Everything
here reduces the gap found there — the LNE emptiness filter vs. the greedy
unguarded `sub` — to *finite, decidable* questions about regexes.

Contents:

1. `dec-ˡ` and `dec-ᵍ-all` — both orders are decidable on any fixed tree
   pair, for EVERY regex. LNE uses `>-trichotomy`; greedy recurses on tree
   shape, with star-tail recursion on strict subforests.
2. `EW?` / `CN?` — empty-tree and non-empty-tree witnesses, decided by
   structural recursion on the regex.
3. The exact `●` layer — shared-filler inversions/lifts, plus the residual
   records `EG`, `DE`, `GNE` and their total structural decisions. Together
   with `nonisoᵢ-●→`/`nonisoᵢ-●←node` in `Iso`, these close the former
   `balC` node gap.
4. `search-NonIso₁?` / `search-NonIso₂?` — sound by their result types and
   proved COMPLETE by `search-NonIsoᵢ?-complete`. Hence `dec-NonIsoᵢ` are
   total, and `iso-if-no-fail` yields the final `dec-Iso : ∀ r → Dec (Iso r)`
   for every regex, stars included. Calibration covers `ea`, `skewC`,
   `balC`, `εε`, and a letter star.
5. `dec-Isoˡ` — the independent star-free decision by finite tree
   enumeration (`StarFreeDecide.dec-ᵍ` and `dec∀`), retained as a
   cross-check of the structural criterion.
6. `¬LNN-εε` next to `iso-εε` — the `LNN` condition is formally
   SUFFICIENT-NOT-NECESSARY.

## 1. The LNE order is decidable for every regex

```agda
{-# OPTIONS --rewriting  #-}
module cgp.robust.greedylne.IsoCheck where

import cgp.robust.greedylne.GreedyLNEUtils as Utils
open Utils public

import cgp.robust.greedylne.Iso as IsoR
open IsoR

import cgp.robust.greedylne.LNN as LNNMod
open LNNMod using (LNN; lnn-+)

import cgp.robust.greedyposix.StarFreeDecide as SF
open SF using (StarFree; sf-ε; sf-$; sf-+; sf-●; dec-ᵍ; dec∀
              ; case-ᵍ-LL; case-ᵍ-RR; case-ᵍ-Pair; no-ᵍ-Empty; no-ᵍ-Letter)

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∈; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using (U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; r-∃u)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡)

import cgp.lne.Order as LNEOrder
open LNEOrder renaming (_⊢_>_ to _⊢_>ˡ_; >→¬≡ to >ˡ→¬≡)

import cgp.Utils as CGPUtils
open CGPUtils using ( ¬≡[]→length>0 ; []→length≡0 ; >0→¬≡0 ; length≡0→[] )

import Data.Char as Char
open Char using (Char)

import Data.List as List
open List using (List; _∷_; []; length)

import Data.Nat as Nat
open Nat using (ℕ; _>_)

import Data.Product as Product
open Product using (Σ; _,_; _×_; proj₁; proj₂)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

-- Purpose: pick any parse tree of any regex (the filler for the `●` lifts
--   and the `★` co-nullability witness).
anyU : ( r : RE ) → U r
anyU r = proj₁ (r-∃u r)

-- Purpose: the LNE order with NO hypothesis on r: trichotomy gives the
--   positive answer, `>-asym` and `>→¬≡` kill the negatives. The greedy
--   analogue below is structural on trees rather than a trichotomy proof.
-- Used by: noniso₁-●→, dec-Isoˡ, dec-Iso.
-- Proof idea: LNEOrder.>-trichotomy is total on trees.
dec-ˡ : ( r : RE ) → ( u v : U r ) → Dec ( r ⊢ u >ˡ v )
dec-ˡ r u v with LNEOrder.>-trichotomy u v
... | inj₁ d          = yes d
... | inj₂ (inj₁ d)   = no ( λ d′ → LNEOrder.>-asym d′ d )
... | inj₂ (inj₂ u≡v) = no ( λ d   → LNEOrder.>→¬≡ d u≡v )

-- Purpose: the GREEDY order on a fixed tree pair, for EVERY regex. This is
--   the tree-shape recursion of greedyposix/SumDriver.der-≟, kept local so
--   IsoCheck does not import the arithmetic pipeline. StarFreeDecide.dec-ᵍ
--   recurses on regex syntax and therefore needs StarFree; here the star
--   tail call is on a strict subforest and needs no such premise.
-- Used by: the exact half-2 ● descent (noniso₂-●→).
case-ᵍ-all-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { x y : U m } { xs ys : List (U m) }
  → Dec ( m ⊢ x >ᵍ y ) → Dec ( x ≡ y )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs >ᵍ ListU {m} {nε} {loc} ys )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs) >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
case-ᵍ-all-★ {m} {nε} {loc} {x} {y} {xs} {ys} (yes d) _ _
  = yes (GreedyOrder.sub (GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} d))
case-ᵍ-all-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (yes d₂)
  = yes (GreedyOrder.sub (GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e d₂))
case-ᵍ-all-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (no ¬e) _ = no no-cons
  where
  no-cons : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs) >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  no-cons (GreedyOrder.sub (GreedyOrder.star-head d)) = ¬d d
  no-cons (GreedyOrder.sub (GreedyOrder.star-tail e _)) = ¬e e
case-ᵍ-all-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (no ¬d₂) = no no-tail
  where
  no-tail : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs) >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  no-tail (GreedyOrder.sub (GreedyOrder.star-head d)) = ¬d d
  no-tail (GreedyOrder.sub (GreedyOrder.star-tail _ d₂)) = ¬d₂ d₂

dec-ᵍ-all : ( r : RE ) → ( u v : U r ) → Dec ( r ⊢ u >ᵍ v )
dec-ᵍ-all ε EmptyU EmptyU = no no-ᵍ-Empty
dec-ᵍ-all ( $ c ` loc ) (LetterU c) (LetterU .c) = no no-ᵍ-Letter
dec-ᵍ-all ( l + s ` loc ) (LeftU x) (LeftU y)
  = case-ᵍ-LL {l} {s} {loc} {x} {y} (dec-ᵍ-all l x y)
dec-ᵍ-all ( l + s ` loc ) (LeftU x) (RightU y)
  = yes (GreedyOrder.sub GreedyOrder.choice-lr)
dec-ᵍ-all ( l + s ` loc ) (RightU x) (LeftU y) = no no-ᵍ-rl
dec-ᵍ-all ( l + s ` loc ) (RightU x) (RightU y)
  = case-ᵍ-RR {l} {s} {loc} {x} {y} (dec-ᵍ-all s x y)
dec-ᵍ-all ( l ● s ` loc ) (PairU u₁ u₂) (PairU v₁ v₂)
  = case-ᵍ-Pair {l} {s} {loc} {u₁} {v₁} {u₂} {v₂}
      (dec-ᵍ-all l u₁ v₁) (ParseTree._⊢_≟_ l u₁ v₁) (dec-ᵍ-all s u₂ v₂)
dec-ᵍ-all ( m * nε ` loc ) (ListU []) (ListU []) = no (λ { (GreedyOrder.sub ()) })
dec-ᵍ-all ( m * nε ` loc ) (ListU []) (ListU (y ∷ ys))
  = no (no-ᵍ-nil-cons {m} {nε} {loc} {y} {ys})
dec-ᵍ-all ( m * nε ` loc ) (ListU (x ∷ xs)) (ListU [])
  = yes (GreedyOrder.sub GreedyOrder.star-cons-nil)
dec-ᵍ-all ( m * nε ` loc ) (ListU (x ∷ xs)) (ListU (y ∷ ys))
  = case-ᵍ-all-★ {m} {nε} {loc} {x} {y} {xs} {ys}
      (dec-ᵍ-all m x y) (ParseTree._⊢_≟_ m x y)
      (dec-ᵍ-all ( m * nε ` loc ) (ListU {m} {nε} {loc} xs) (ListU {m} {nε} {loc} ys))
```

## 2. The two nullability records

The criterion of `Iso` §5 needs exactly two questions per subterm, and
both are decided by structural recursion: does the regex have an EMPTY
tree, does it have a NON-EMPTY tree. The answers carry the trees.

```agda
-- Purpose: a tree of r with the EMPTY word (the semantic form of `ε∈ r`,
--   computed without the ε∈ evidence).
EWitness : RE → Set
EWitness = EmptyTree

-- Purpose: a tree of r with a NON-EMPTY word (co-nullability; `ε∈ r`
--   alone cannot express it: `ε + a` has both kinds, `ε` has neither).
CoWitness : RE → Set
CoWitness = NonEmptyTree

-- Purpose: decide EWitness. The star node always witnesses with `ListU []`
--   (one more asymmetry: empty trees exist at every star, non-empty ones
--   decide separately).
-- Used by: search-NonIso₁?/₂? (the cross precondition), CN?.
-- Proof idea: structural recursion; the no-cases disassemble the tree with
--   the inversion lemmas of Utils/Iso.
EW? : ( r : RE ) → Dec ( EWitness r )
EW? ε = yes ( EmptyU , refl )
EW? ( $ c ` loc ) = no ( λ { ( LetterU c , ()) } )
EW? ( l + s ` loc ) with EW? l | EW? s
... | yes ( u , h ) | _ = yes ( LeftU {l} {s} {loc} u , not-LeftU-[] {l} {s} {loc} {u} h )
... | no ¬pl | yes ( v , h ) = yes ( RightU {l} {s} {loc} v , not-RightU-[] {l} {s} {loc} {v} h )
... | no ¬pl | no ¬ps =
    no ( λ { ( LeftU x , h ) → ¬pl ( x , trans (sym (flat-LeftU {l} {s} {loc} {x})) h )
           ; ( RightU y , h ) → ¬ps ( y , trans (sym (flat-RightU {l} {s} {loc} {y})) h ) } )
EW? ( l ● s ` loc ) with EW? l | EW? s
... | yes ( u₁ , h₁ ) | yes ( u₂ , h₂ ) =
    yes ( PairU {l} {s} {loc} u₁ u₂ , pair-[] {l} {s} {loc} {u₁} {u₂} h₁ h₂ )
... | no ¬pl | _ =
    no ( λ { ( PairU u₁ u₂ , h ) → ¬pl ( u₁ , pair-first-empty {l} {s} {loc} {u₁} {u₂} h ) } )
... | yes _ | no ¬ps =
    no ( λ { ( PairU u₁ u₂ , h ) → ¬ps ( u₂ , pair-second-empty {l} {s} {loc} {u₁} {u₂} h ) } )
EW? ( m * nε ` loc ) = yes ( ListU [] , refl )

-- Purpose: decide CoWitness. `●` and `★` need only ONE non-empty component;
--   the filler of the other factor comes from `anyU`.
-- Used by: search-NonIso₁?/₂? (the cross precondition).
-- Proof idea: structural recursion; the ● no-case refutes any pair by
--   emptying both components (flat-empty? decides each component).
no-CN-● : ∀ { l s : RE } { loc : ℕ }
  → ¬ ( CoWitness l ) → ¬ ( CoWitness s ) → ¬ ( CoWitness ( l ● s ` loc ) )
no-CN-● {l} {s} {loc} ¬cl ¬cs ( u , ¬h ) with u
... | PairU u₁ u₂ = ⊥-elim (¬h (pair-[] {l} {s} {loc} {u₁} {u₂} e₁ e₂))
  where
  e₁ : proj₁ (flat {l} u₁) ≡ []
  e₁ with flat-empty? u₁
  ... | inj₁ x = x
  ... | inj₂ y = ⊥-elim (¬cl ( u₁ , y ))
  e₂ : proj₁ (flat {s} u₂) ≡ []
  e₂ with flat-empty? u₂
  ... | inj₁ x = x
  ... | inj₂ y = ⊥-elim (¬cs ( u₂ , y ))

CN? : ( r : RE ) → Dec ( CoWitness r )
CN? ε = no ( λ { ( EmptyU , ¬h ) → ¬h refl } )
CN? ( $ c ` loc ) = yes ( LetterU c , λ () )
CN? ( l + s ` loc ) with CN? l | CN? s
... | yes ( u , ¬h ) | _ = yes ( LeftU {l} {s} {loc} u , not-empty-LeftU {l} {s} {loc} {u} ¬h )
... | no ¬pl | yes ( v , ¬h ) = yes ( RightU {l} {s} {loc} v , not-empty-RightU {l} {s} {loc} {v} ¬h )
... | no ¬pl | no ¬ps =
    no ( λ { ( LeftU x , ¬h ) → ¬pl ( x , λ h → ¬h (not-LeftU-[] {l} {s} {loc} {x} h) )
           ; ( RightU y , ¬h ) → ¬ps ( y , λ h → ¬h (not-RightU-[] {l} {s} {loc} {y} h) ) } )
CN? ( l ● s ` loc ) with CN? l
... | yes ( u₁ , ¬h ) = yes ( PairU {l} {s} {loc} u₁ (anyU s) , pair-≠ {l} {s} {loc} {u₁} {anyU s} ¬h )
... | no ¬cl with CN? s
...   | yes ( u₂ , ¬h ) = yes ( PairU {l} {s} {loc} (anyU l) u₂ , pair-≠ʳ {l} {s} {loc} {anyU l} {u₂} ¬h )
...   | no ¬cs = no ( no-CN-● {l} {s} {loc} ¬cl ¬cs )
CN? ( m * nε ` loc ) = yes ( ListU (anyU m ∷ []) , ¬proj₁flat-cons≡[] {m} {nε} {loc} {anyU m} {[]} )

-- Maybe combinator for the search clauses (first witness wins).
orElse : ∀ { A B C : Set } → Maybe A → Maybe B → ( A → C ) → ( B → C ) → Maybe C
orElse (just a) _        f _ = just (f a)
orElse nothing  (just b) _ g = just (g b)
orElse nothing  nothing  _ _ = nothing

-- Small decision combinators used by the exact EG/DE/GNE characterizations.
dec-map : ∀ { A B : Set } → ( A → B ) → ( B → A ) → Dec A → Dec B
dec-map f g (yes a) = yes (f a)
dec-map f g (no ¬a) = no (λ b → ¬a (g b))

dec-× : ∀ { A B : Set } → Dec A → Dec B → Dec ( A × B )
dec-× (yes a) (yes b) = yes (a , b)
dec-× (yes a) (no ¬b) = no (λ { (_ , b) → ¬b b })
dec-× (no ¬a) _       = no (λ { (a , _) → ¬a a })

dec-⊎ : ∀ { A B : Set } → Dec A → Dec B → Dec ( A ⊎ B )
dec-⊎ (yes a) _       = yes (inj₁ a)
dec-⊎ (no ¬a) (yes b) = yes (inj₂ b)
dec-⊎ (no ¬a) (no ¬b) = no (λ { (inj₁ a) → ¬a a ; (inj₂ b) → ¬b b })
```

## 3. Transport through `●`

A failure at a factor lifts to the concatenation with ANY shared filler:
the greedy side rebuilds by `seq₁`/`seq₂`, and the LNE negation inverts
(pair derivations carry factor derivations; `seq₂`'s extra premise is a
self-comparison, impossible). These are the child-lift lemmas. The exact
arbitrary-pair decomposition is `nonisoᵢ-●→` in `Iso`; its two residual
families are decided below by `EG?`/`EW?`/`CN?` and `DE?`/`GNE?`.

```agda
-- Inversion at the (PairU , PairU) shape with a SHARED right filler (the
--   filler is implicit: the relation endpoints rigidly force it, so the
--   patterns below are dot-patterns on it).
invert-ˡ-PairU : ∀ { l s : RE } { loc : ℕ } { w : U s } { u v : U l }
  → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} u w >ˡ PairU {l} {s} {loc} v w )
  → ( l ⊢ u >ˡ v )
invert-ˡ-PairU {l} {s} {loc} {w} {u} {v} (LNEOrder.be _ _ (LNEOrder.seq₁ d)) = d
invert-ˡ-PairU {l} {s} {loc} {w} {u} {v} (LNEOrder.be _ _ (LNEOrder.seq₂ e d₂)) = ⊥-elim (>ˡ→¬≡ d₂ refl)
invert-ˡ-PairU {l} {s} {loc} {w} {u} {v} (LNEOrder.bne _ _ (LNEOrder.seq₁ d)) = d
invert-ˡ-PairU {l} {s} {loc} {w} {u} {v} (LNEOrder.bne _ _ (LNEOrder.seq₂ e d₂)) = ⊥-elim (>ˡ→¬≡ d₂ refl)
invert-ˡ-PairU {l} {s} {loc} {w} {u} {v} (LNEOrder.lne h₀ h₁) =
  LNEOrder.lne (¬≡[]→length>0 u≠) ([]→length≡0 v≡[])
  where
  w≡[] : proj₁ (flat {s} w) ≡ []
  w≡[] = length≡0→[] (pair-len≡0ʳ {l} {s} {loc} {v} {w} h₁)
  v≡[] : proj₁ (flat {l} v) ≡ []
  v≡[] = length≡0→[] (pair-len≡0 {l} {s} {loc} {v} {w} h₁)
  u≠ : not-empty (proj₁ (flat {l} u))
  u≠ = λ xu → >0→¬≡0 h₀ ([]→length≡0 (pair-[] {l} {s} {loc} {u} {w} xu w≡[]))

-- Same, shared LEFT filler (the failure lives in the right factor).
invert-ˡ-PairUR : ∀ { l s : RE } { loc : ℕ } { w : U l } { u v : U s }
  → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} w u >ˡ PairU {l} {s} {loc} w v )
  → ( s ⊢ u >ˡ v )
invert-ˡ-PairUR {l} {s} {loc} {w} {u} {v} (LNEOrder.be _ _ (LNEOrder.seq₁ d)) = ⊥-elim (>ˡ→¬≡ d refl)
invert-ˡ-PairUR {l} {s} {loc} {w} {u} {v} (LNEOrder.be _ _ (LNEOrder.seq₂ e d₂)) = d₂
invert-ˡ-PairUR {l} {s} {loc} {w} {u} {v} (LNEOrder.bne _ _ (LNEOrder.seq₁ d)) = ⊥-elim (>ˡ→¬≡ d refl)
invert-ˡ-PairUR {l} {s} {loc} {w} {u} {v} (LNEOrder.bne _ _ (LNEOrder.seq₂ e d₂)) = d₂
invert-ˡ-PairUR {l} {s} {loc} {w} {u} {v} (LNEOrder.lne h₀ h₁) =
  LNEOrder.lne (¬≡[]→length>0 u≠) ([]→length≡0 v≡[])
  where
  w≡[] : proj₁ (flat {l} w) ≡ []
  w≡[] = length≡0→[] (pair-len≡0 {l} {s} {loc} {w} {v} h₁)
  v≡[] : proj₁ (flat {s} v) ≡ []
  v≡[] = length≡0→[] (pair-len≡0ʳ {l} {s} {loc} {w} {v} h₁)
  u≠ : not-empty (proj₁ (flat {s} u))
  u≠ = λ xu → >0→¬≡0 h₀ ([]→length≡0 (pair-[] {l} {s} {loc} {w} {u} w≡[] xu))

-- Greedy-side inversion (the `¬` halves of the lifts).
invert-ᵍ-PairU : ∀ { l s : RE } { loc : ℕ } { w : U s } { u v : U l }
  → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} u w >ᵍ PairU {l} {s} {loc} v w )
  → ( l ⊢ u >ᵍ v )
invert-ᵍ-PairU (GreedyOrder.sub (GreedyOrder.seq₁ d)) = d
invert-ᵍ-PairU (GreedyOrder.sub (GreedyOrder.seq₂ e d₂)) = ⊥-elim (>ᵍ→¬≡ d₂ refl)

invert-ᵍ-PairUR : ∀ { l s : RE } { loc : ℕ } { w : U l } { u v : U s }
  → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} w u >ᵍ PairU {l} {s} {loc} w v )
  → ( s ⊢ u >ᵍ v )
invert-ᵍ-PairUR (GreedyOrder.sub (GreedyOrder.seq₁ d)) = ⊥-elim (>ᵍ→¬≡ d refl)
invert-ᵍ-PairUR (GreedyOrder.sub (GreedyOrder.seq₂ e d₂)) = d₂

-- Lift of an LNE factor derivation to the pair: re-select the top rule
--   from the factor/filler word emptiness. The impossible factor
--   configuration (empty winner, non-empty loser) is refuted inline.
lift-ˡ-PairU : ∀ { l s : RE } { loc : ℕ } { u v : U l } ( w : U s )
  → ( l ⊢ u >ˡ v ) → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} u w >ˡ PairU {l} {s} {loc} v w )
lift-ˡ-PairU {l} {s} {loc} {u} {v} w d with flat-empty? u | flat-empty? v | flat-empty? w
... | inj₁ hu | inj₁ hv | inj₁ hw =
    lne-be (pair-[] {l} {s} {loc} {u} {w} hu hw) (pair-[] {l} {s} {loc} {v} {w} hv hw)
      (LNEOrder.seq₁ d)
... | inj₁ hu | inj₁ hv | inj₂ ¬hw =
    lne-bne (pair-≠ʳ {l} {s} {loc} {u} {w} ¬hw) (pair-≠ʳ {l} {s} {loc} {v} {w} ¬hw)
      (LNEOrder.seq₁ d)
... | inj₂ ¬hu | inj₁ hv | inj₁ hw =
    lne-lne (pair-≠ {l} {s} {loc} {u} {w} ¬hu) (pair-[] {l} {s} {loc} {v} {w} hv hw)
... | inj₂ ¬hu | inj₁ hv | inj₂ ¬hw =
    lne-bne (pair-≠ {l} {s} {loc} {u} {w} ¬hu) (pair-≠ʳ {l} {s} {loc} {v} {w} ¬hw)
      (LNEOrder.seq₁ d)
... | inj₂ ¬hu | inj₂ ¬hv | _ =
    lne-bne (pair-≠ {l} {s} {loc} {u} {w} ¬hu) (pair-≠ {l} {s} {loc} {v} {w} ¬hv)
      (LNEOrder.seq₁ d)
... | inj₁ hu | inj₂ ¬hv | _ =
    ⊥-elim (no-ˡ-empty-win ([]→length≡0 hu) (¬≡[]→length>0 ¬hv) d)

lift-ˡ-PairUR : ∀ { l s : RE } { loc : ℕ } { u v : U s } ( w : U l )
  → ( s ⊢ u >ˡ v ) → ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} w u >ˡ PairU {l} {s} {loc} w v )
lift-ˡ-PairUR {l} {s} {loc} {u} {v} w d with flat-empty? u | flat-empty? v | flat-empty? w
... | inj₁ hu | inj₁ hv | inj₁ hw =
    lne-be (pair-[] {l} {s} {loc} {w} {u} hw hu) (pair-[] {l} {s} {loc} {w} {v} hw hv)
      (LNEOrder.seq₂ refl d)
... | inj₁ hu | inj₁ hv | inj₂ ¬hw =
    lne-bne (pair-≠ {l} {s} {loc} {w} {u} ¬hw) (pair-≠ {l} {s} {loc} {w} {v} ¬hw)
      (LNEOrder.seq₂ refl d)
... | inj₂ ¬hu | inj₁ hv | inj₁ hw =
    lne-lne (pair-≠ʳ {l} {s} {loc} {w} {u} ¬hu) (pair-[] {l} {s} {loc} {w} {v} hw hv)
... | inj₂ ¬hu | inj₁ hv | inj₂ ¬hw =
    lne-bne (pair-≠ʳ {l} {s} {loc} {w} {u} ¬hu) (pair-≠ {l} {s} {loc} {w} {v} ¬hw)
      (LNEOrder.seq₂ refl d)
... | inj₂ ¬hu | inj₂ ¬hv | _ =
    lne-bne (pair-≠ʳ {l} {s} {loc} {w} {u} ¬hu) (pair-≠ʳ {l} {s} {loc} {w} {v} ¬hv)
      (LNEOrder.seq₂ refl d)
... | inj₁ hu | inj₂ ¬hv | _ =
    ⊥-elim (no-ˡ-empty-win ([]→length≡0 hu) (¬≡[]→length>0 ¬hv) d)

-- Purpose: the four unconditional lifts through `●` (any filler tree).
-- Used by: search-NonIso₁?/₂?.
-- Proof idea: greedy side rebuilds by seq₁/seq₂; LNE side is the
--   inversion/lift pair above.
noniso₁-●←ˡ : ∀ { l s : RE } { loc : ℕ } ( w : U s ) → NonIso₁ l → NonIso₁ ( l ● s ` loc )
noniso₁-●←ˡ {l} {s} {loc} w (u , v , dᵍ , ¬dˡ)
  = PairU {l} {s} {loc} u w , PairU {l} {s} {loc} v w
    , ( GreedyOrder.sub (GreedyOrder.seq₁ dᵍ) , λ d → ¬dˡ (invert-ˡ-PairU d) )

noniso₁-●←ʳ : ∀ { l s : RE } { loc : ℕ } ( w : U l ) → NonIso₁ s → NonIso₁ ( l ● s ` loc )
noniso₁-●←ʳ {l} {s} {loc} w (u , v , dᵍ , ¬dˡ)
  = PairU {l} {s} {loc} w u , PairU {l} {s} {loc} w v
    , ( GreedyOrder.sub (GreedyOrder.seq₂ refl dᵍ) , λ d → ¬dˡ (invert-ˡ-PairUR d) )

noniso₂-●←ˡ : ∀ { l s : RE } { loc : ℕ } ( w : U s ) → NonIso₂ l → NonIso₂ ( l ● s ` loc )
noniso₂-●←ˡ {l} {s} {loc} w (u , v , dˡ , ¬dᵍ)
  = PairU {l} {s} {loc} u w , PairU {l} {s} {loc} v w
    , ( lift-ˡ-PairU w dˡ , λ dg → ¬dᵍ (invert-ᵍ-PairU dg) )

noniso₂-●←ʳ : ∀ { l s : RE } { loc : ℕ } ( w : U l ) → NonIso₂ s → NonIso₂ ( l ● s ` loc )
noniso₂-●←ʳ {l} {s} {loc} w (u , v , dˡ , ¬dᵍ)
  = PairU {l} {s} {loc} w u , PairU {l} {s} {loc} w v
    , ( lift-ˡ-PairUR w dˡ , λ dg → ¬dᵍ (invert-ᵍ-PairUR dg) )
```

### The exact `●` records are decidable

The three records have closed structural characterizations. At a sum, `EG`
is a left/right empty cross or a child `EG`; at a concatenation it is
`EG l × EmptyTree s` or `EmptyTree l × EG s`. `DE` has the same recursion,
with the empty cross oriented right/left so that greedy cannot derive it.
`GNE` adds the left/non-empty/right/empty cross at sums, the third
`EG l × NonEmptyTree s × EmptyTree s` case at concatenations, and is always
true at a star (`star-cons-nil`).

```agda
-- EG at sums.
eg-+ : ∀ { l s : RE } { loc : ℕ }
  → ( EmptyTree l × EmptyTree s ) ⊎ ( EG l ⊎ EG s ) → EG ( l + s ` loc )
eg-+ {l} {s} {loc} (inj₁ ((x , hx) , (y , hy)))
  = LeftU {l} {s} {loc} x , RightU {l} {s} {loc} y
    , not-LeftU-[] {l} {s} {loc} {x} hx , not-RightU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub GreedyOrder.choice-lr
eg-+ {l} {s} {loc} (inj₂ (inj₁ (x , y , hx , hy , d)))
  = LeftU {l} {s} {loc} x , LeftU {l} {s} {loc} y
    , not-LeftU-[] {l} {s} {loc} {x} hx , not-LeftU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub (GreedyOrder.choice-ll d)
eg-+ {l} {s} {loc} (inj₂ (inj₂ (x , y , hx , hy , d)))
  = RightU {l} {s} {loc} x , RightU {l} {s} {loc} y
    , not-RightU-[] {l} {s} {loc} {x} hx , not-RightU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub (GreedyOrder.choice-rr d)

eg-+→ : ∀ { l s : RE } { loc : ℕ }
  → EG ( l + s ` loc ) → ( EmptyTree l × EmptyTree s ) ⊎ ( EG l ⊎ EG s )
eg-+→ {l} {s} {loc} (LeftU x , LeftU y , hx , hy , GreedyOrder.sub (GreedyOrder.choice-ll d))
  = inj₂ (inj₁ (x , y , trans (sym (flat-LeftU {l} {s} {loc} {x})) hx
                       , trans (sym (flat-LeftU {l} {s} {loc} {y})) hy , d))
eg-+→ {l} {s} {loc} (LeftU x , RightU y , hx , hy , GreedyOrder.sub GreedyOrder.choice-lr)
  = inj₁ ((x , trans (sym (flat-LeftU {l} {s} {loc} {x})) hx)
         , (y , trans (sym (flat-RightU {l} {s} {loc} {y})) hy))
eg-+→ {l} {s} {loc} (RightU x , LeftU y , hx , hy , GreedyOrder.sub ())
eg-+→ {l} {s} {loc} (RightU x , RightU y , hx , hy , GreedyOrder.sub (GreedyOrder.choice-rr d))
  = inj₂ (inj₂ (x , y , trans (sym (flat-RightU {l} {s} {loc} {x})) hx
                       , trans (sym (flat-RightU {l} {s} {loc} {y})) hy , d))

-- EG at concatenations.
eg-● : ∀ { l s : RE } { loc : ℕ }
  → ( EG l × EmptyTree s ) ⊎ ( EmptyTree l × EG s ) → EG ( l ● s ` loc )
eg-● {l} {s} {loc} (inj₁ ((x , y , hx , hy , d) , (w , hw)))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} y w
    , pair-[] {l} {s} {loc} {x} {w} hx hw , pair-[] {l} {s} {loc} {y} {w} hy hw
    , GreedyOrder.sub (GreedyOrder.seq₁ d)
eg-● {l} {s} {loc} (inj₂ ((x , hx) , (w , z , hw , hz , d)))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} x z
    , pair-[] {l} {s} {loc} {x} {w} hx hw , pair-[] {l} {s} {loc} {x} {z} hx hz
    , GreedyOrder.sub (GreedyOrder.seq₂ refl d)

eg-●→ : ∀ { l s : RE } { loc : ℕ }
  → EG ( l ● s ` loc ) → ( EG l × EmptyTree s ) ⊎ ( EmptyTree l × EG s )
eg-●→ {l} {s} {loc} (PairU x w , PairU y z , hu , hv , GreedyOrder.sub (GreedyOrder.seq₁ d))
  = inj₁ ((x , y , pair-first-empty {l} {s} {loc} {x} {w} hu
                 , pair-first-empty {l} {s} {loc} {y} {z} hv , d)
          , (w , pair-second-empty {l} {s} {loc} {x} {w} hu))
eg-●→ {l} {s} {loc} (PairU x w , PairU y z , hu , hv , GreedyOrder.sub (GreedyOrder.seq₂ e d))
  = inj₂ ((x , pair-first-empty {l} {s} {loc} {x} {w} hu)
          , (w , z , pair-second-empty {l} {s} {loc} {x} {w} hu
                   , pair-second-empty {l} {s} {loc} {y} {z} hv , d))

no-EG-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } → ¬ EG ( m * nε ` loc )
no-EG-★ (ListU [] , ListU [] , _ , _ , GreedyOrder.sub ())
no-EG-★ {m} {nε} {loc} (ListU [] , ListU (y ∷ ys) , _ , hy , _)
  = ¬proj₁flat-cons≡[] {m} {nε} {loc} {y} {ys} hy
no-EG-★ {m} {nε} {loc} (ListU (x ∷ xs) , _ , hx , _ , _)
  = ¬proj₁flat-cons≡[] {m} {nε} {loc} {x} {xs} hx

EG? : ( r : RE ) → Dec ( EG r )
EG? ε = no (λ { (EmptyU , EmptyU , _ , _ , GreedyOrder.sub ()) })
EG? ( $ c ` loc ) = no (λ { (LetterU c , _ , () , _ , _) })
EG? ( l + s ` loc ) = dec-map (eg-+ {l} {s} {loc}) (eg-+→ {l} {s} {loc})
  (dec-⊎ (dec-× (EW? l) (EW? s)) (dec-⊎ (EG? l) (EG? s)))
EG? ( l ● s ` loc ) = dec-map (eg-● {l} {s} {loc}) (eg-●→ {l} {s} {loc})
  (dec-⊎ (dec-× (EG? l) (EW? s)) (dec-× (EW? l) (EG? s)))
EG? ( m * nε ` loc ) = no (no-EG-★ {m} {nε} {loc})

-- DE at sums. The cross is oriented Right/Left, hence has no greedy rule.
de-+ : ∀ { l s : RE } { loc : ℕ }
  → ( EmptyTree l × EmptyTree s ) ⊎ ( DE l ⊎ DE s ) → DE ( l + s ` loc )
de-+ {l} {s} {loc} (inj₁ ((x , hx) , (y , hy)))
  = RightU {l} {s} {loc} y , LeftU {l} {s} {loc} x
    , not-RightU-[] {l} {s} {loc} {y} hy , not-LeftU-[] {l} {s} {loc} {x} hx
    , (λ ()) , no-ᵍ-rl
de-+ {l} {s} {loc} (inj₂ (inj₁ (x , y , hx , hy , x≢y , ¬d)))
  = LeftU {l} {s} {loc} x , LeftU {l} {s} {loc} y
    , not-LeftU-[] {l} {s} {loc} {x} hx , not-LeftU-[] {l} {s} {loc} {y} hy
    , (λ e → x≢y (ParseTree.inv-leftU {l} {s} {loc} x y e))
    , (λ d → ¬d (invert-ᵍ-LeftU d))
de-+ {l} {s} {loc} (inj₂ (inj₂ (x , y , hx , hy , x≢y , ¬d)))
  = RightU {l} {s} {loc} x , RightU {l} {s} {loc} y
    , not-RightU-[] {l} {s} {loc} {x} hx , not-RightU-[] {l} {s} {loc} {y} hy
    , (λ e → x≢y (ParseTree.inv-rightU {l} {s} {loc} x y e))
    , (λ d → ¬d (invert-ᵍ-RightU d))

de-+→ : ∀ { l s : RE } { loc : ℕ }
  → DE ( l + s ` loc ) → ( EmptyTree l × EmptyTree s ) ⊎ ( DE l ⊎ DE s )
de-+→ {l} {s} {loc} (LeftU x , LeftU y , hx , hy , x≢y , ¬d)
  = inj₂ (inj₁ (x , y , trans (sym (flat-LeftU {l} {s} {loc} {x})) hx
                       , trans (sym (flat-LeftU {l} {s} {loc} {y})) hy
                       , (λ e → x≢y (cong (LeftU {l} {s} {loc}) e))
                       , (λ d → ¬d (GreedyOrder.sub (GreedyOrder.choice-ll d)))))
de-+→ {l} {s} {loc} (LeftU x , RightU y , hx , hy , x≢y , ¬d)
  = ⊥-elim (¬d (GreedyOrder.sub GreedyOrder.choice-lr))
de-+→ {l} {s} {loc} (RightU y , LeftU x , hy , hx , y≢x , ¬d)
  = inj₁ ((x , trans (sym (flat-LeftU {l} {s} {loc} {x})) hx)
         , (y , trans (sym (flat-RightU {l} {s} {loc} {y})) hy))
de-+→ {l} {s} {loc} (RightU x , RightU y , hx , hy , x≢y , ¬d)
  = inj₂ (inj₂ (x , y , trans (sym (flat-RightU {l} {s} {loc} {x})) hx
                       , trans (sym (flat-RightU {l} {s} {loc} {y})) hy
                       , (λ e → x≢y (cong (RightU {l} {s} {loc}) e))
                       , (λ d → ¬d (GreedyOrder.sub (GreedyOrder.choice-rr d)))))

-- DE at concatenations. Different left heads already give DE l; equal left
-- heads force the distinctness and non-derivation into the right factor.
de-● : ∀ { l s : RE } { loc : ℕ }
  → ( DE l × EmptyTree s ) ⊎ ( EmptyTree l × DE s ) → DE ( l ● s ` loc )
de-● {l} {s} {loc} (inj₁ ((x , y , hx , hy , x≢y , ¬d) , (w , hw)))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} y w
    , pair-[] {l} {s} {loc} {x} {w} hx hw , pair-[] {l} {s} {loc} {y} {w} hy hw
    , (λ e → x≢y (proj₁ (ParseTree.inv-pairU {l} {s} {loc} x w y w e))) , no-root
  where
  no-root : ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ᵍ PairU {l} {s} {loc} y w )
  no-root (GreedyOrder.sub (GreedyOrder.seq₁ d)) = ¬d d
  no-root (GreedyOrder.sub (GreedyOrder.seq₂ e _)) = x≢y e
de-● {l} {s} {loc} (inj₂ ((x , hx) , (w , z , hw , hz , w≢z , ¬d)))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} x z
    , pair-[] {l} {s} {loc} {x} {w} hx hw , pair-[] {l} {s} {loc} {x} {z} hx hz
    , (λ e → w≢z (proj₂ (ParseTree.inv-pairU {l} {s} {loc} x w x z e))) , no-root
  where
  no-root : ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ᵍ PairU {l} {s} {loc} x z )
  no-root (GreedyOrder.sub (GreedyOrder.seq₁ d)) = >ᵍ→¬≡ d refl
  no-root (GreedyOrder.sub (GreedyOrder.seq₂ _ d)) = ¬d d

de-●→ : ∀ { l s : RE } { loc : ℕ }
  → DE ( l ● s ` loc ) → ( DE l × EmptyTree s ) ⊎ ( EmptyTree l × DE s )
de-●→ {l} {s} {loc} (PairU x w , PairU y z , hu , hv , p≢q , ¬d)
  with ParseTree._⊢_≟_ l x y
... | no x≢y = inj₁
    ((x , y , pair-first-empty {l} {s} {loc} {x} {w} hu
             , pair-first-empty {l} {s} {loc} {y} {z} hv , x≢y
             , (λ d → ¬d (GreedyOrder.sub (GreedyOrder.seq₁ d))))
     , (w , pair-second-empty {l} {s} {loc} {x} {w} hu))
... | yes e = inj₂
    ((x , pair-first-empty {l} {s} {loc} {x} {w} hu)
     , (w , z , pair-second-empty {l} {s} {loc} {x} {w} hu
              , pair-second-empty {l} {s} {loc} {y} {z} hv
              , (λ eq → p≢q (cong₂ (PairU {l} {s} {loc}) e eq))
              , (λ d → ¬d (GreedyOrder.sub (GreedyOrder.seq₂ e d)))))

no-DE-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } → ¬ DE ( m * nε ` loc )
no-DE-★ (ListU [] , ListU [] , _ , _ , []≢[] , _) = []≢[] refl
no-DE-★ {m} {nε} {loc} (ListU [] , ListU (y ∷ ys) , _ , hy , _ , _)
  = ¬proj₁flat-cons≡[] {m} {nε} {loc} {y} {ys} hy
no-DE-★ {m} {nε} {loc} (ListU (x ∷ xs) , _ , hx , _ , _ , _)
  = ¬proj₁flat-cons≡[] {m} {nε} {loc} {x} {xs} hx

DE? : ( r : RE ) → Dec ( DE r )
DE? ε = no (λ { (EmptyU , EmptyU , _ , _ , ε≢ε , _) → ε≢ε refl })
DE? ( $ c ` loc ) = no (λ { (LetterU c , _ , () , _ , _ , _) })
DE? ( l + s ` loc ) = dec-map (de-+ {l} {s} {loc}) (de-+→ {l} {s} {loc})
  (dec-⊎ (dec-× (EW? l) (EW? s)) (dec-⊎ (DE? l) (DE? s)))
DE? ( l ● s ` loc ) = dec-map (de-● {l} {s} {loc}) (de-●→ {l} {s} {loc})
  (dec-⊎ (dec-× (DE? l) (EW? s)) (dec-× (EW? l) (DE? s)))
DE? ( m * nε ` loc ) = no (no-DE-★ {m} {nε} {loc})

-- GNE at sums and concatenations.
gne-+ : ∀ { l s : RE } { loc : ℕ }
  → ( GNE l ⊎ GNE s ) ⊎ ( NonEmptyTree l × EmptyTree s ) → GNE ( l + s ` loc )
gne-+ {l} {s} {loc} (inj₁ (inj₁ (x , y , ¬hx , hy , d)))
  = LeftU {l} {s} {loc} x , LeftU {l} {s} {loc} y
    , not-empty-LeftU {l} {s} {loc} {x} ¬hx , not-LeftU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub (GreedyOrder.choice-ll d)
gne-+ {l} {s} {loc} (inj₁ (inj₂ (x , y , ¬hx , hy , d)))
  = RightU {l} {s} {loc} x , RightU {l} {s} {loc} y
    , not-empty-RightU {l} {s} {loc} {x} ¬hx , not-RightU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub (GreedyOrder.choice-rr d)
gne-+ {l} {s} {loc} (inj₂ ((x , ¬hx) , (y , hy)))
  = LeftU {l} {s} {loc} x , RightU {l} {s} {loc} y
    , not-empty-LeftU {l} {s} {loc} {x} ¬hx , not-RightU-[] {l} {s} {loc} {y} hy
    , GreedyOrder.sub GreedyOrder.choice-lr

gne-+→ : ∀ { l s : RE } { loc : ℕ }
  → GNE ( l + s ` loc ) → ( GNE l ⊎ GNE s ) ⊎ ( NonEmptyTree l × EmptyTree s )
gne-+→ {l} {s} {loc} (LeftU x , LeftU y , ¬hx , hy , GreedyOrder.sub (GreedyOrder.choice-ll d))
  = inj₁ (inj₁ (x , y , (λ h → ¬hx (not-LeftU-[] {l} {s} {loc} {x} h))
                       , trans (sym (flat-LeftU {l} {s} {loc} {y})) hy , d))
gne-+→ {l} {s} {loc} (LeftU x , RightU y , ¬hx , hy , GreedyOrder.sub GreedyOrder.choice-lr)
  = inj₂ ((x , (λ h → ¬hx (not-LeftU-[] {l} {s} {loc} {x} h)))
          , (y , trans (sym (flat-RightU {l} {s} {loc} {y})) hy))
gne-+→ {l} {s} {loc} (RightU x , LeftU y , ¬hx , hy , GreedyOrder.sub ())
gne-+→ {l} {s} {loc} (RightU x , RightU y , ¬hx , hy , GreedyOrder.sub (GreedyOrder.choice-rr d))
  = inj₁ (inj₂ (x , y , (λ h → ¬hx (not-RightU-[] {l} {s} {loc} {x} h))
                       , trans (sym (flat-RightU {l} {s} {loc} {y})) hy , d))

gne-● : ∀ { l s : RE } { loc : ℕ }
  → ( GNE l × EmptyTree s )
  ⊎ ( ( EmptyTree l × GNE s ) ⊎ ( EG l × NonEmptyTree s × EmptyTree s ) )
  → GNE ( l ● s ` loc )
gne-● {l} {s} {loc} (inj₁ ((x , y , ¬hx , hy , d) , (z , hz)))
  = PairU {l} {s} {loc} x z , PairU {l} {s} {loc} y z
    , pair-≠ {l} {s} {loc} {x} {z} ¬hx , pair-[] {l} {s} {loc} {y} {z} hy hz
    , GreedyOrder.sub (GreedyOrder.seq₁ d)
gne-● {l} {s} {loc} (inj₂ (inj₁ ((x , hx) , (w , z , ¬hw , hz , d))))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} x z
    , pair-≠ʳ {l} {s} {loc} {x} {w} ¬hw , pair-[] {l} {s} {loc} {x} {z} hx hz
    , GreedyOrder.sub (GreedyOrder.seq₂ refl d)
gne-● {l} {s} {loc} (inj₂ (inj₂ ((x , y , hx , hy , d) , (w , ¬hw) , (z , hz))))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} y z
    , pair-≠ʳ {l} {s} {loc} {x} {w} ¬hw , pair-[] {l} {s} {loc} {y} {z} hy hz
    , GreedyOrder.sub (GreedyOrder.seq₁ d)

gne-●→ : ∀ { l s : RE } { loc : ℕ }
  → GNE ( l ● s ` loc )
  → ( GNE l × EmptyTree s )
  ⊎ ( ( EmptyTree l × GNE s ) ⊎ ( EG l × NonEmptyTree s × EmptyTree s ) )
gne-●→ {l} {s} {loc} (PairU x w , PairU y z , ¬hu , hv , GreedyOrder.sub (GreedyOrder.seq₁ d))
  with flat-empty? x
... | inj₂ ¬hx = inj₁
    ((x , y , ¬hx , pair-first-empty {l} {s} {loc} {y} {z} hv , d)
     , (z , pair-second-empty {l} {s} {loc} {y} {z} hv))
... | inj₁ hx = inj₂ (inj₂
    ((x , y , hx , pair-first-empty {l} {s} {loc} {y} {z} hv , d)
     , (w , (λ hw → ¬hu (pair-[] {l} {s} {loc} {x} {w} hx hw)))
     , (z , pair-second-empty {l} {s} {loc} {y} {z} hv)))
gne-●→ {l} {s} {loc} (PairU x w , PairU y z , ¬hu , hv , GreedyOrder.sub (GreedyOrder.seq₂ e d))
  = inj₂ (inj₁ ((x , hx) , (w , z , ¬hw , hz , d)))
  where
  hy : proj₁ (flat {l} y) ≡ []
  hy = pair-first-empty {l} {s} {loc} {y} {z} hv
  hx : proj₁ (flat {l} x) ≡ []
  hx = subst (λ t → proj₁ (flat {l} t) ≡ []) (sym e) hy
  hz : proj₁ (flat {s} z) ≡ []
  hz = pair-second-empty {l} {s} {loc} {y} {z} hv
  ¬hw : not-empty (proj₁ (flat {s} w))
  ¬hw = λ hw → ¬hu (pair-[] {l} {s} {loc} {x} {w} hx hw)

GNE? : ( r : RE ) → Dec ( GNE r )
GNE? ε = no (λ { (EmptyU , _ , ¬h , _ , _) → ¬h refl })
GNE? ( $ c ` loc ) = no (λ { (_ , LetterU c , _ , () , _) })
GNE? ( l + s ` loc ) = dec-map (gne-+ {l} {s} {loc}) (gne-+→ {l} {s} {loc})
  (dec-⊎ (dec-⊎ (GNE? l) (GNE? s)) (dec-× (CN? l) (EW? s)))
GNE? ( l ● s ` loc ) = dec-map (gne-● {l} {s} {loc}) (gne-●→ {l} {s} {loc})
  (dec-⊎ (dec-× (GNE? l) (EW? s))
    (dec-⊎ (dec-× (EW? l) (GNE? s))
      (dec-× (EG? l) (dec-× (CN? s) (EW? s)))))
GNE? ( m * nε ` loc ) = yes
  ( ListU {m} {nε} {loc} (anyU m ∷ []) , ListU {m} {nε} {loc} []
    , ¬proj₁flat-cons≡[] {m} {nε} {loc} {anyU m} {[]} , refl
    , GreedyOrder.sub GreedyOrder.star-cons-nil )
```

## 4. The pair-witness search

```agda
-- Purpose: find a NonIso₁ pair witness, by structural recursion. Every
--   `just` is sound by its type. The `nothing` answer is exact at every
--   constructor: ε/$ have no witness, +/★ descend exactly, and ● checks
--   both children and its complete EG × EmptyTree × NonEmptyTree residual.
-- Used by: dec-NonIso₁, dec-Iso, and the calibration below.
-- Completeness: search-NonIso₁?-complete.
search-NonIso₁? : ( r : RE ) → Maybe ( NonIso₁ r )
search-NonIso₁? ε = nothing
search-NonIso₁? ( $ c ` loc ) = nothing
search-NonIso₁? ( l + s ` loc ) with EW? l | CN? s
... | yes ( u , h ) | yes ( v , ¬h ) = just ( noniso₁-+←× {l} {s} {loc} u v h ¬h )
... | _             | _ =
    orElse (search-NonIso₁? l) (search-NonIso₁? s)
      (noniso₁-+←ˡ {l} {s} {loc}) (noniso₁-+←ʳ {l} {s} {loc})
search-NonIso₁? ( l ● s ` loc ) with
    orElse (search-NonIso₁? l) (search-NonIso₁? s)
      (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l))
... | just w = just w
... | nothing with EG? l | EW? s | CN? s
...   | yes eg | yes ew | yes cn = just (noniso₁-●←node {l} {s} {loc} (eg , ew , cn))
...   | _ | _ | _ = nothing
search-NonIso₁? ( m * nε ` loc ) with search-NonIso₁? m
... | just w    = just ( noniso₁-★← {m} {nε} {loc} w )
... | nothing   = nothing

-- Purpose: find a NonIso₂ pair witness; mirrors half 1, with the ★ clause
--   justified by `noniso₂-★←` / `noniso₂-★→`, and the ● residual exactly
--   DE × GNE. Completeness: search-NonIso₂?-complete.
-- Used by: dec-NonIso₂, dec-Iso, and the calibration below.
search-NonIso₂? : ( r : RE ) → Maybe ( NonIso₂ r )
search-NonIso₂? ε = nothing
search-NonIso₂? ( $ c ` loc ) = nothing
search-NonIso₂? ( l + s ` loc ) with EW? l | CN? s
... | yes ( u , h ) | yes ( v , ¬h ) = just ( noniso₂-+←× {l} {s} {loc} u v h ¬h )
... | _             | _ =
    orElse (search-NonIso₂? l) (search-NonIso₂? s)
      (noniso₂-+←ˡ {l} {s} {loc}) (noniso₂-+←ʳ {l} {s} {loc})
search-NonIso₂? ( l ● s ` loc ) with
    orElse (search-NonIso₂? l) (search-NonIso₂? s)
      (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l))
... | just w = just w
... | nothing with DE? l | GNE? s
...   | yes de | yes gne = just (noniso₂-●←node {l} {s} {loc} (de , gne))
...   | _ | _ = nothing
search-NonIso₂? ( m * nε ` loc ) with search-NonIso₂? m
... | just w    = just ( noniso₂-★← {m} {nε} {loc} w )
... | nothing   = nothing

-- observable verdicts
is-just? : { A : Set } → Maybe A → Bool
is-just? (just _) = true
is-just? nothing  = false

is-no? : { A : Set } → Dec A → Bool
is-no? (yes _) = false
is-no? (no  _) = true

is-yes? : { A : Set } → Dec A → Bool
is-yes? (yes _) = true
is-yes? (no  _) = false

-- Completeness helpers. Soundness is already in the Maybe result type;
--   these lemmas only track how a known child/node witness reaches the
--   corresponding branch of the search.
false≢true : false ≡ true → ⊥
false≢true ()

orElse-trueˡ : ∀ { A B C : Set } ( ma : Maybe A ) ( mb : Maybe B )
  → ( f : A → C ) ( g : B → C )
  → is-just? ma ≡ true → is-just? (orElse ma mb f g) ≡ true
orElse-trueˡ (just a) _ _ _ _ = refl
orElse-trueˡ nothing _ _ _ ()

orElse-trueʳ : ∀ { A B C : Set } ( ma : Maybe A ) ( mb : Maybe B )
  → ( f : A → C ) ( g : B → C )
  → is-just? mb ≡ true → is-just? (orElse ma mb f g) ≡ true
orElse-trueʳ (just a) _ _ _ _ = refl
orElse-trueʳ nothing (just b) _ _ _ = refl
orElse-trueʳ nothing nothing _ _ ()

search-+ˡ₁ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₁? l) ≡ true → is-just? (search-NonIso₁? ( l + s ` loc )) ≡ true
search-+ˡ₁ {l} {s} {loc} h with EW? l | CN? s
... | yes _ | yes _ = refl
... | no _ | _ = orElse-trueˡ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-+←ˡ {l} {s} {loc}) (noniso₁-+←ʳ {l} {s} {loc}) h
... | yes _ | no _ = orElse-trueˡ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-+←ˡ {l} {s} {loc}) (noniso₁-+←ʳ {l} {s} {loc}) h

search-+ʳ₁ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₁? s) ≡ true → is-just? (search-NonIso₁? ( l + s ` loc )) ≡ true
search-+ʳ₁ {l} {s} {loc} h with EW? l | CN? s
... | yes _ | yes _ = refl
... | no _ | _ = orElse-trueʳ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-+←ˡ {l} {s} {loc}) (noniso₁-+←ʳ {l} {s} {loc}) h
... | yes _ | no _ = orElse-trueʳ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-+←ˡ {l} {s} {loc}) (noniso₁-+←ʳ {l} {s} {loc}) h

search-+×₁ : ∀ { l s : RE } { loc : ℕ }
  → EWitness l → CoWitness s → is-just? (search-NonIso₁? ( l + s ` loc )) ≡ true
search-+×₁ {l} {s} {loc} ew cn with EW? l | CN? s
... | yes _ | yes _ = refl
... | no ¬ew | _ = ⊥-elim (¬ew ew)
... | _ | no ¬cn = ⊥-elim (¬cn cn)

search-★₁ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → is-just? (search-NonIso₁? m) ≡ true
  → is-just? (search-NonIso₁? ( m * nε ` loc )) ≡ true
search-★₁ {m} {nε} {loc} h with search-NonIso₁? m
... | just _ = refl
... | nothing = ⊥-elim (false≢true h)

search-●ˡ₁ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₁? l) ≡ true → is-just? (search-NonIso₁? ( l ● s ` loc )) ≡ true
search-●ˡ₁ {l} {s} {loc} h with
  orElse-trueˡ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l)) h
... | q with
  orElse (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l))
...   | just _ = refl
...   | nothing = ⊥-elim (false≢true q)

search-●ʳ₁ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₁? s) ≡ true → is-just? (search-NonIso₁? ( l ● s ` loc )) ≡ true
search-●ʳ₁ {l} {s} {loc} h with
  orElse-trueʳ (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l)) h
... | q with
  orElse (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l))
...   | just _ = refl
...   | nothing = ⊥-elim (false≢true q)

search-●-node₁ : ∀ { l s : RE } { loc : ℕ }
  → EG l → EmptyTree s → NonEmptyTree s
  → is-just? (search-NonIso₁? ( l ● s ` loc )) ≡ true
search-●-node₁ {l} {s} {loc} eg ew cn with
  orElse (search-NonIso₁? l) (search-NonIso₁? s)
    (noniso₁-●←ˡ {l} {s} {loc} (anyU s)) (noniso₁-●←ʳ {l} {s} {loc} (anyU l))
... | just _ = refl
... | nothing with EG? l | EW? s | CN? s
...   | yes _ | yes _ | yes _ = refl
...   | no ¬eg | _ | _ = ⊥-elim (¬eg eg)
...   | _ | no ¬ew | _ = ⊥-elim (¬ew ew)
...   | _ | _ | no ¬cn = ⊥-elim (¬cn cn)

-- The node disjunct of noniso₁-+→ is packaged as an arbitrary EmptyWinPair;
--   expose its four possible tree shapes. Same-branch shapes are child
--   failures, Right/Left is impossible, and Left/Right is EW × CN.
sum-EW→ : ∀ { l s : RE } { loc : ℕ }
  → EmptyWinPair ( l + s ` loc ) → NonIso₁ l ⊎ NonIso₁ s ⊎ ( EWitness l × CoWitness s )
sum-EW→ {l} {s} {loc} (LeftU x , LeftU y , dᵍ , h₀ , h₁) = inj₁
  (noniso₁-at (invert-ᵍ-LeftU dᵍ)
    (no-ˡ-empty-win ([]→length≡0 hx) (¬≡[]→length>0 ¬hy)))
  where
  hx : proj₁ (flat {l} x) ≡ []
  hx = trans (sym (flat-LeftU {l} {s} {loc} {x})) (length≡0→[] h₀)
  ¬hy : not-empty (proj₁ (flat {l} y))
  ¬hy = λ hy → >0→¬≡0 h₁ ([]→length≡0 (not-LeftU-[] {l} {s} {loc} {y} hy))
sum-EW→ {l} {s} {loc} (LeftU x , RightU y , dᵍ , h₀ , h₁) = inj₂ (inj₂ ((x , hx) , (y , ¬hy)))
  where
  hx : proj₁ (flat {l} x) ≡ []
  hx = trans (sym (flat-LeftU {l} {s} {loc} {x})) (length≡0→[] h₀)
  ¬hy : not-empty (proj₁ (flat {s} y))
  ¬hy = λ hy → >0→¬≡0 h₁ ([]→length≡0 (not-RightU-[] {l} {s} {loc} {y} hy))
sum-EW→ {l} {s} {loc} (RightU x , LeftU y , dᵍ , h₀ , h₁) = ⊥-elim (no-ᵍ-rl dᵍ)
sum-EW→ {l} {s} {loc} (RightU x , RightU y , dᵍ , h₀ , h₁) = inj₂ (inj₁
  (noniso₁-at (invert-ᵍ-RightU dᵍ)
    (no-ˡ-empty-win ([]→length≡0 hx) (¬≡[]→length>0 ¬hy))))
  where
  hx : proj₁ (flat {s} x) ≡ []
  hx = trans (sym (flat-RightU {l} {s} {loc} {x})) (length≡0→[] h₀)
  ¬hy : not-empty (proj₁ (flat {s} y))
  ¬hy = λ hy → >0→¬≡0 h₁ ([]→length≡0 (not-RightU-[] {l} {s} {loc} {y} hy))

-- Purpose: COMPLETENESS of the half-1 witness search at every regex.
--   Together with the result type (soundness), this makes the search exact.
search-NonIso₁?-complete : ( r : RE ) → NonIso₁ r → is-just? (search-NonIso₁? r) ≡ true
search-NonIso₁?-complete ε (EmptyU , EmptyU , GreedyOrder.sub () , _)
search-NonIso₁?-complete ( $ c ` loc ) (LetterU .c , LetterU .c , GreedyOrder.sub () , _)
search-NonIso₁?-complete ( l + s ` loc ) w with noniso₁-+→ {l} {s} {loc} w
... | inj₁ wl = search-+ˡ₁ {l} {s} {loc} (search-NonIso₁?-complete l wl)
... | inj₂ (inj₁ ws) = search-+ʳ₁ {l} {s} {loc} (search-NonIso₁?-complete s ws)
... | inj₂ (inj₂ ew) with sum-EW→ {l} {s} {loc} ew
...   | inj₁ wl = search-+ˡ₁ {l} {s} {loc} (search-NonIso₁?-complete l wl)
...   | inj₂ (inj₁ ws) = search-+ʳ₁ {l} {s} {loc} (search-NonIso₁?-complete s ws)
...   | inj₂ (inj₂ (ew′ , cn)) = search-+×₁ {l} {s} {loc} ew′ cn
search-NonIso₁?-complete ( l ● s ` loc ) w with noniso₁-●→ {l} {s} {loc} (dec-ˡ l) (dec-ˡ s) w
... | inj₁ wl = search-●ˡ₁ {l} {s} {loc} (search-NonIso₁?-complete l wl)
... | inj₂ (inj₁ ws) = search-●ʳ₁ {l} {s} {loc} (search-NonIso₁?-complete s ws)
... | inj₂ (inj₂ (eg , ew , cn)) = search-●-node₁ {l} {s} {loc} eg ew cn
search-NonIso₁?-complete ( m * nε ` loc ) w
  = search-★₁ {m} {nε} {loc} (search-NonIso₁?-complete m (noniso₁-★→ {m} {nε} {loc} w))

-- Half-2 search helpers (same branch navigation, different witnesses).
search-+ˡ₂ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₂? l) ≡ true → is-just? (search-NonIso₂? ( l + s ` loc )) ≡ true
search-+ˡ₂ {l} {s} {loc} h with EW? l | CN? s
... | yes _ | yes _ = refl
... | no _ | _ = orElse-trueˡ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-+←ˡ {l} {s} {loc}) (noniso₂-+←ʳ {l} {s} {loc}) h
... | yes _ | no _ = orElse-trueˡ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-+←ˡ {l} {s} {loc}) (noniso₂-+←ʳ {l} {s} {loc}) h

search-+ʳ₂ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₂? s) ≡ true → is-just? (search-NonIso₂? ( l + s ` loc )) ≡ true
search-+ʳ₂ {l} {s} {loc} h with EW? l | CN? s
... | yes _ | yes _ = refl
... | no _ | _ = orElse-trueʳ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-+←ˡ {l} {s} {loc}) (noniso₂-+←ʳ {l} {s} {loc}) h
... | yes _ | no _ = orElse-trueʳ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-+←ˡ {l} {s} {loc}) (noniso₂-+←ʳ {l} {s} {loc}) h

search-+×₂ : ∀ { l s : RE } { loc : ℕ }
  → EWitness l → CoWitness s → is-just? (search-NonIso₂? ( l + s ` loc )) ≡ true
search-+×₂ {l} {s} {loc} ew cn with EW? l | CN? s
... | yes _ | yes _ = refl
... | no ¬ew | _ = ⊥-elim (¬ew ew)
... | _ | no ¬cn = ⊥-elim (¬cn cn)

search-★₂ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → is-just? (search-NonIso₂? m) ≡ true
  → is-just? (search-NonIso₂? ( m * nε ` loc )) ≡ true
search-★₂ {m} {nε} {loc} h with search-NonIso₂? m
... | just _ = refl
... | nothing = ⊥-elim (false≢true h)

search-●ˡ₂ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₂? l) ≡ true → is-just? (search-NonIso₂? ( l ● s ` loc )) ≡ true
search-●ˡ₂ {l} {s} {loc} h with
  orElse-trueˡ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l)) h
... | q with
  orElse (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l))
...   | just _ = refl
...   | nothing = ⊥-elim (false≢true q)

search-●ʳ₂ : ∀ { l s : RE } { loc : ℕ }
  → is-just? (search-NonIso₂? s) ≡ true → is-just? (search-NonIso₂? ( l ● s ` loc )) ≡ true
search-●ʳ₂ {l} {s} {loc} h with
  orElse-trueʳ (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l)) h
... | q with
  orElse (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l))
...   | just _ = refl
...   | nothing = ⊥-elim (false≢true q)

search-●-node₂ : ∀ { l s : RE } { loc : ℕ }
  → DE l → GNE s → is-just? (search-NonIso₂? ( l ● s ` loc )) ≡ true
search-●-node₂ {l} {s} {loc} de gne with
  orElse (search-NonIso₂? l) (search-NonIso₂? s)
    (noniso₂-●←ˡ {l} {s} {loc} (anyU s)) (noniso₂-●←ʳ {l} {s} {loc} (anyU l))
... | just _ = refl
... | nothing with DE? l | GNE? s
...   | yes _ | yes _ = refl
...   | no ¬de | _ = ⊥-elim (¬de de)
...   | _ | no ¬gne = ⊥-elim (¬gne gne)

-- The node disjunct of noniso₂-+→, by tree shape. Same-branch pairs become
--   child failures; Left/Right is greedy; Right/Left is EW × CN.
sum-EL→ : ∀ { l s : RE } { loc : ℕ }
  → EmptyLosePair ( l + s ` loc ) → NonIso₂ l ⊎ NonIso₂ s ⊎ ( EWitness l × CoWitness s )
sum-EL→ {l} {s} {loc} (LeftU x , LeftU y , ¬dᵍ , h₀ , h₁) = inj₁
  (noniso₂-at (lne-lne ¬hx hy)
    (λ d → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-ll d))))
  where
  ¬hx : not-empty (proj₁ (flat {l} x))
  ¬hx = λ hx → >0→¬≡0 h₀ ([]→length≡0 (not-LeftU-[] {l} {s} {loc} {x} hx))
  hy : proj₁ (flat {l} y) ≡ []
  hy = trans (sym (flat-LeftU {l} {s} {loc} {y})) (length≡0→[] h₁)
sum-EL→ {l} {s} {loc} (LeftU x , RightU y , ¬dᵍ , h₀ , h₁)
  = ⊥-elim (¬dᵍ (GreedyOrder.sub GreedyOrder.choice-lr))
sum-EL→ {l} {s} {loc} (RightU x , LeftU y , ¬dᵍ , h₀ , h₁)
  = inj₂ (inj₂ ((y , hy) , (x , ¬hx)))
  where
  ¬hx : not-empty (proj₁ (flat {s} x))
  ¬hx = λ hx → >0→¬≡0 h₀ ([]→length≡0 (not-RightU-[] {l} {s} {loc} {x} hx))
  hy : proj₁ (flat {l} y) ≡ []
  hy = trans (sym (flat-LeftU {l} {s} {loc} {y})) (length≡0→[] h₁)
sum-EL→ {l} {s} {loc} (RightU x , RightU y , ¬dᵍ , h₀ , h₁) = inj₂ (inj₁
  (noniso₂-at (lne-lne ¬hx hy)
    (λ d → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-rr d)))))
  where
  ¬hx : not-empty (proj₁ (flat {s} x))
  ¬hx = λ hx → >0→¬≡0 h₀ ([]→length≡0 (not-RightU-[] {l} {s} {loc} {x} hx))
  hy : proj₁ (flat {s} y) ≡ []
  hy = trans (sym (flat-RightU {l} {s} {loc} {y})) (length≡0→[] h₁)

-- Purpose: COMPLETENESS of the half-2 witness search at every regex.
search-NonIso₂?-complete : ( r : RE ) → NonIso₂ r → is-just? (search-NonIso₂? r) ≡ true
search-NonIso₂?-complete ε (EmptyU , EmptyU , dˡ , _) = ⊥-elim (>ˡ→¬≡ dˡ refl)
search-NonIso₂?-complete ( $ c ` loc ) (LetterU .c , LetterU .c , dˡ , _)
  = ⊥-elim (>ˡ→¬≡ dˡ refl)
search-NonIso₂?-complete ( l + s ` loc ) w with noniso₂-+→ {l} {s} {loc} w
... | inj₁ wl = search-+ˡ₂ {l} {s} {loc} (search-NonIso₂?-complete l wl)
... | inj₂ (inj₁ ws) = search-+ʳ₂ {l} {s} {loc} (search-NonIso₂?-complete s ws)
... | inj₂ (inj₂ el) with sum-EL→ {l} {s} {loc} el
...   | inj₁ wl = search-+ˡ₂ {l} {s} {loc} (search-NonIso₂?-complete l wl)
...   | inj₂ (inj₁ ws) = search-+ʳ₂ {l} {s} {loc} (search-NonIso₂?-complete s ws)
...   | inj₂ (inj₂ (ew , cn)) = search-+×₂ {l} {s} {loc} ew cn
search-NonIso₂?-complete ( l ● s ` loc ) w with noniso₂-●→ {l} {s} {loc} (dec-ᵍ-all s) w
... | inj₁ wl = search-●ˡ₂ {l} {s} {loc} (search-NonIso₂?-complete l wl)
... | inj₂ (inj₁ ws) = search-●ʳ₂ {l} {s} {loc} (search-NonIso₂?-complete s ws)
... | inj₂ (inj₂ (de , gne)) = search-●-node₂ {l} {s} {loc} de gne
search-NonIso₂?-complete ( m * nε ` loc ) w
  = search-★₂ {m} {nε} {loc} (search-NonIso₂?-complete m (noniso₂-★→ {m} {nε} {loc} w))

-- The exact searches are decisions, not merely observational searches.
nothing→¬NonIso₁ : ∀ { r : RE } → search-NonIso₁? r ≡ nothing → ¬ NonIso₁ r
nothing→¬NonIso₁ {r} eq w = false≢true
  (subst (λ m → is-just? m ≡ true) eq (search-NonIso₁?-complete r w))

nothing→¬NonIso₂ : ∀ { r : RE } → search-NonIso₂? r ≡ nothing → ¬ NonIso₂ r
nothing→¬NonIso₂ {r} eq w = false≢true
  (subst (λ m → is-just? m ≡ true) eq (search-NonIso₂?-complete r w))

dec-NonIso₁ : ( r : RE ) → Dec ( NonIso₁ r )
dec-NonIso₁ r with search-NonIso₁? r in eq
... | just w = yes w
... | nothing = no (nothing→¬NonIso₁ {r} eq)

dec-NonIso₂ : ( r : RE ) → Dec ( NonIso₂ r )
dec-NonIso₂ r with search-NonIso₂? r in eq
... | just w = yes w
... | nothing = no (nothing→¬NonIso₂ {r} eq)

-- Purpose: refuting both failure predicates builds Iso. On each fixed pair,
--   dec-ˡ / dec-ᵍ-all turn a missing target derivation into exactly the
--   corresponding NonIso witness, contradicting the relevant refutation.
iso-if-no-fail : ∀ { r : RE } → ¬ NonIso₁ r → ¬ NonIso₂ r → Iso r
iso-if-no-fail {r} ¬n₁ ¬n₂ = iso λ u v → to-ˡ u v , to-ᵍ u v
  where
  to-ˡ : ( u v : U r ) → ( r ⊢ u >ᵍ v ) → ( r ⊢ u >ˡ v )
  to-ˡ u v dᵍ with dec-ˡ r u v
  ... | yes d = d
  ... | no ¬d = ⊥-elim (¬n₁ (u , v , dᵍ , ¬d))

  to-ᵍ : ( u v : U r ) → ( r ⊢ u >ˡ v ) → ( r ⊢ u >ᵍ v )
  to-ᵍ u v dˡ with dec-ᵍ-all r u v
  ... | yes d = d
  ... | no ¬d = ⊥-elim (¬n₂ (u , v , dˡ , ¬d))

-- Purpose: THE HEADLINE total decision — same name and type as
--   `cgp.robust.greedyposix.IsoCheck.dec-Iso`, the two modules' counterpart
--   results. No finite tree enumeration and no StarFree premise.
-- Used by: the calibration block below; the assessment of `Iso` §5.
-- Note: the star-free variant stays qualified as `dec-Isoˡ` (§6).
dec-Iso : ( r : RE ) → Dec ( Iso r )
dec-Iso r with dec-NonIso₁ r | dec-NonIso₂ r
... | yes w | _ = no (noniso₁→¬iso w)
... | _ | yes w = no (noniso₂→¬iso w)
... | no ¬n₁ | no ¬n₂ = yes (iso-if-no-fail {r} ¬n₁ ¬n₂)

-- Calibration (all compute by `refl`), against the `Iso` §2/§3 anchors:
--   ea fires BOTH searches (the skewed sum: the cross fires at `+`);
--   skewC fires BOTH searches through the child lifts;
--   εε finds nothing (it is `Iso`, `iso-εε`);
--   balC now fires BOTH searches at the `●` NODE: DE/EG at ε + ε and the
--   required right-hand records at a + ε. The former balC gap is closed.
✓-search-ea₁ : is-just? (search-NonIso₁? ea) ≡ true
✓-search-ea₁ = refl

✓-search-ea₂ : is-just? (search-NonIso₂? ea) ≡ true
✓-search-ea₂ = refl

✓-search-skewC₁ : is-just? (search-NonIso₁? skewC) ≡ true
✓-search-skewC₁ = refl

✓-search-skewC₂ : is-just? (search-NonIso₂? skewC) ≡ true
✓-search-skewC₂ = refl

✓-search-εε-none : is-just? (search-NonIso₁? εε) ≡ false
✓-search-εε-none = refl

✓-search-balC₁ : is-just? (search-NonIso₁? balC) ≡ true
✓-search-balC₁ = refl

✓-search-balC₂ : is-just? (search-NonIso₂? balC) ≡ true
✓-search-balC₂ = refl

✓-EG-εε  : is-yes? (EG? εε) ≡ true
✓-EG-εε  = refl
✓-DE-εε  : is-yes? (DE? εε) ≡ true
✓-DE-εε  = refl
✓-GNE-aε : is-yes? (GNE? aε) ≡ true
✓-GNE-aε = refl
✓-GNE-ea : is-yes? (GNE? ea) ≡ false
✓-GNE-ea = refl

-- The general decision goes beyond StarFreeDecide: a letter star is Iso,
--   and the decision computes this without any star-free certificate.
✓-dec-iso-star : is-yes? (dec-Iso (( $ 'a' ` 1 ) * ε∉$ ` 2 )) ≡ true
✓-dec-iso-star = refl

-- the two nullability records on the anchors (`ε` is empty and not
--   co-empty, a letter the reverse, a star BOTH).
✓-EW-ε   : is-yes? (EW? ε) ≡ true
✓-EW-ε   = refl
✓-CN-ε   : is-yes? (CN? ε) ≡ false
✓-CN-ε   = refl
✓-EW-a   : is-yes? (EW? ( $ 'a' ` 1 )) ≡ false
✓-EW-a   = refl
✓-CN-a   : is-yes? (CN? ( $ 'a' ` 1 )) ≡ true
✓-CN-a   = refl
✓-EW-a⋆  : is-yes? (EW? (( $ 'a' ` 1 ) * ε∉$ ` 2 )) ≡ true
✓-EW-a⋆  = refl
✓-CN-a⋆  : is-yes? (CN? (( $ 'a' ` 1 ) * ε∉$ ` 2 )) ≡ true
✓-CN-a⋆  = refl
```

## 5. Deciding `Iso` for star-free regexes

```agda
-- Purpose: decide an implication from decidable sides.
dec-imp : ∀ { A B : Set } → Dec A → Dec B → Dec ( A → B )
dec-imp (yes a) (yes b) = yes ( λ _ → b )
dec-imp (yes a) (no ¬b) = no ( λ f → ¬b (f a) )
dec-imp (no ¬a) _       = yes ( λ a′ → ⊥-elim (¬a a′) )

-- Purpose: the agreement pair of the two orders at one tree pair.
IffPairˡ : ( r : RE ) → U r → U r → Set
IffPairˡ r u v = ( r ⊢ u >ᵍ v → r ⊢ u >ˡ v ) × ( r ⊢ u >ˡ v → r ⊢ u >ᵍ v )

dec-IffPairˡ : ∀ { r : RE } { u v : U r }
  → Dec ( r ⊢ u >ᵍ v ) → Dec ( r ⊢ u >ˡ v ) → Dec ( IffPairˡ r u v )
dec-IffPairˡ {r} {u} {v} dᵍ dˡ with dec-imp dᵍ dˡ | dec-imp dˡ dᵍ
... | yes p | yes q = yes ( p , q )
... | no ¬p | _     = no ( λ { ( p , _ ) → ¬p p } )
... | yes _ | no ¬q = no ( λ { ( _ , q ) → ¬q q } )

-- (elimination for the `no` branch of dec-Isoˡ, in the `case-Iso` style
--   of StarFreeDecide: an ordinary clause set)
¬Iso-from : ∀ { r : RE } → ¬ ( (u : U r) (v : U r) → IffPairˡ r u v ) → ¬ Iso r
¬Iso-from {r} ¬f (iso f) = ¬f f

-- Purpose: the static criterion for star-free regexes: `Dec (Iso r)`.
--   GREEDY side from StarFreeDecide.dec-ᵍ, LNE side from dec-ˡ (needs no
--   hypothesis), the finite quantifier from dec∀.
-- Used by: the calibration block; the assessment of `Iso` §5.
-- Proof idea: pointwise agreement aggregated over the (finite) tree set.
dec-Isoˡ : ( r : RE ) → ( sf : StarFree r ) → Dec ( Iso r )
dec-Isoˡ r sf with dec∀ r sf (λ u → (∀ v → IffPairˡ r u v))
                   (λ u → dec∀ r sf (λ v → IffPairˡ r u v)
                              (λ v → dec-IffPairˡ (dec-ᵍ r sf u v) (dec-ˡ r u v)))
... | yes f     = yes ( IsoR.iso f )
... | no ¬f     = no ( ¬Iso-from ¬f )

sf-ea : StarFree ea
sf-ea = sf-+ sf-ε sf-$

sf-εε : StarFree εε
sf-εε = sf-+ sf-ε sf-ε

-- Calibration: the checker agrees with the certificates of `Iso`
-- (`¬iso-ea` on one side, `iso-εε` on the other).
✓-dec-no-iso-ea : is-no? (dec-Isoˡ ea sf-ea) ≡ true
✓-dec-no-iso-ea = refl

✓-dec-iso-εε : is-yes? (dec-Isoˡ εε sf-εε) ≡ true
✓-dec-iso-εε = refl
```

## 6. `LNN` is sufficient, not necessary

```agda
-- Purpose: `ε + ε` is `Iso` (`Iso` §3, `iso-εε`) but NOT in `LNN`: the
--   only constructor at a sum demands `ε∉ l`, and `ε∉ ε` has no
--   derivation. This closes the open question of `cgp.robust.greedylne.LNN`
--   §"Is LNN necessary for Greedy LNE Isomophism?" (proof attempt there
--   commented out; `iso→lnn` does NOT hold).
-- Used by: the assessment of `Iso` §5.
-- Proof idea: `lnn-+`'s first premise is `ε∉ ε`; no `ε∉` constructor
--   derives `ε∉ ε`.
no-ε∉-ε : ε∉ ε → ⊥
no-ε∉-ε ()

¬LNN-εε : ¬ LNN εε
¬LNN-εε (lnn-+ ε∉ε _ _) = ⊥-elim (no-ε∉-ε ε∉ε)
```

## 7. Status and comparison with greedy–posix

There is no remaining `●` or star gap in the criterion. Both witness
searches are complete, and `dec-Iso` decides `Iso r` for every regex — the
same name and type as the greedyposix headline decision.
The separate star-free `dec-Isoˡ` is only an independent implementation
cross-check, not a restriction of the main result.

The `balC` computations now fire in both halves: `✓-search-balC₁` uses the
`EG (ε + ε) × EW (a + ε) × CN (a + ε)` residual, and `✓-search-balC₂` uses
`DE (ε + ε) × GNE (a + ε)`. `✓-dec-iso-star` computes a positive `Iso`
answer at a letter star, beyond the star-free checker.

Compared with `cgp.robust.greedyposix.IsoCheck`, no arithmetic layer is
needed: no `ShortPair`/`LongPair` bounds, `Row★`, minimum-gap records, or
Presburger-style row witnesses. The entire criterion is structural and
boolean: `EW?`, `CN?`, `EG?`, `DE?`, `GNE?`, child recursion at every node,
and the two residual formulas at `●`. Even the finite empty-tree enumeration
`mkAllEmptyU` is unnecessary; the conversion proofs `eg-*`, `de-*`, and
`gne-*` characterize the records directly.
