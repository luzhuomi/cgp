```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.Stable where

import cgp.RE as RE
open RE using (RE; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using (U; LetterU; LeftU; RightU; PairU; ListU; flat; unListU)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_; >→¬≡ to >ᵖ→¬≡)

import Data.Char as Char
open Char using (Char)

import Data.List as List
open List using (List; _∷_; []; _++_; length)

import Data.List.Properties as ListProperties
open ListProperties using (length-++)

import Data.Nat as Nat
open Nat using (ℕ; suc; zero; _<_; _>_; s≤s; z≤n)

import Data.Nat.Properties as NatProperties
open NatProperties using (<-asym; <-irrefl; <⇒≢; +-suc; +-identityʳ)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using (Σ; _,_; _×_; proj₁; proj₂)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; sym; subst₂)

import Relation.Nullary as Nullary
open Nullary using (¬_)

import Data.Empty as Empty
open Empty using (⊥-elim)


import cgp.ambig.AmbigCheck as AmbigCheck
open AmbigCheck using (UnAmbig)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (Iso)

```


```agda
data Stable : RE → Set where
  stable : ∀ { r : RE }
              → ( ∀ ( v₁ : U r ) → ( v₂ : U r )
                → proj₁ (flat v₁) ≡ proj₁ (flat v₂) 
                → ( r ⊢ v₁ >ᵍ v₂ → r ⊢ v₁ >ᵖ v₂ ) × ( r ⊢ v₁ >ᵖ v₂ → r ⊢ v₁ >ᵍ v₂ )
                )
            -----------------------------------------
            → Stable r
```



```agda

iso→stable : ∀ { r : RE } → Iso r → Stable r
iso→stable (Iso.iso f) = stable (λ v₁ v₂ _ → f v₁ v₂)



unambig→stable : ∀ { r : RE }
  → UnAmbig r
  → Stable r
unambig→stable unambig = stable λ v₁ v₂ eq →
  ( (λ d → ⊥-elim (>ᵍ→¬≡ d (unambig v₁ v₂ eq)))
  , (λ d → ⊥-elim (>ᵖ→¬≡ d (unambig v₁ v₂ eq))) )
```

