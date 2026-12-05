```agda

{-# OPTIONS --rewriting  #-}
module cgp.robust.greedylne.Iso where

import cgp.robust.greedylne.GreedyLNEUtils as Utils
open Utils public

import cgp.RE as RE
open RE using (RE)

import cgp.ParseTree as ParseTree
open ParseTree using (U)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡; u>v→¬v>u to u>ᵍv→¬v>ᵍu)

import cgp.lne.Order as LNEOrder
open LNEOrder renaming (_⊢_>_ to _⊢_>ˡ_; >→¬≡ to >ˡ→¬≡)

import Data.Product as Product
open Product using ( _×_)

import Relation.Binary.PropositionalEquality as Eq

```

-- actually this is order isomoprhism, not maximality robustness 
### Isomoprhic definition 

```agda

data Iso : RE → Set where
  iso : ∀ { r : RE } 
              → ( ∀ ( v₁ : U r ) → ( v₂ : U r ) 
                → ( r ⊢ v₁ >ᵍ v₂ → r ⊢ v₁ >ˡ v₂ ) × ( r ⊢ v₁ >ˡ v₂ → r ⊢ v₁ >ᵍ v₂ )
                )
            -----------------------------------------
            → Iso r  
```
