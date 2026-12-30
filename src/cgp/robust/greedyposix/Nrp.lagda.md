```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.Nrp where

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using (U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (ShortPair; tri)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( anyTree; bounds; minTree; bigTree
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; inv-●-der; NormShort; mk-norm
        ; rep-tailS; rep-tail-wt; rep-tail-len )

import Data.List as List
open List using ( _∷_; []; length; List)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; +-mono-≤; <⇒≤; n≤1+n; m≤n+m )

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using (Σ; _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

-- Purpose: a related pair with the length slack on the wrong side
--   (the winner is at least as long as the loser).
NRP : RE → Set
NRP r = Σ[ u ∈ U r ] Σ[ v ∈ U r ]
          ( ( r ⊢ u >ᵍ v )
          × length (proj₁ (flat {r} v)) Nat.≤ length (proj₁ (flat {r} u)) )

-- Purpose: the ShortPair normal form from NRP data.
norm-short-nrp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NRP m → NormShort m nε loc
norm-short-nrp {m} {nε} {loc} ( w₁ , ( w₂ , ( d₀ , lte ) ) )
  = mk-norm {m} {nε} {loc} {w₁} {w₂} d₀ lte (rep-tailS w₁ w₂)
      (rep-tail-wt {m} {nε} (length (proj₁ (flat {m} w₁))
                        Nat.∸ length (proj₁ (flat {m} w₂))))
      (rep-tail-len (length (proj₁ (flat {m} w₁))
                        Nat.∸ length (proj₁ (flat {m} w₂))))

-- Purpose: a real ShortPair at the star from NRP data.
sp-★-←nrp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NRP m → ShortPair ( m * nε ` loc )
sp-★-←nrp {m} {nε} {loc} nrp
  with norm-short-nrp {m} {nε} {loc} nrp
... | ( w₁ , ( w₂ , ( t , ( _ , ( dᵍ , ( h , _ ) ) ) ) ) )
    = ListU {m} {nε} {loc} (w₁ ∷ []) , ( ListU {m} {nε} {loc} (w₂ ∷ t)
      , ( dᵍ , h ) )

-- Purpose: a related PAIR at r (any lengths). Its non-existence kills
--   the seq₁/seq₂ branches of the ● analysis outright.
RP : RE → Set
RP r = Σ[ u ∈ U r ] Σ[ v ∈ U r ] ( r ⊢ u >ᵍ v )

no-RP-ε : (u v : U ε) → ¬ ( ε ⊢ u >ᵍ v )
no-RP-ε EmptyU EmptyU (GreedyOrder.sub ())

no-RP-$ : ∀ { c loc } (u v : U ( $ c ` loc ))
  → ¬ ( ( $ c ` loc ) ⊢ u >ᵍ v )
no-RP-$ (LetterU c) (LetterU .c) (GreedyOrder.sub ())

-- helper: the ● no-branch.
RP-●¬ : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP ( l ● s ` loc ) ) → ¬ RP l → ¬ RP s → ⊥
RP-●¬ {l} {s} {loc} ( u , ( v , d ) ) ¬rl ¬rs with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d
...   | inj₁ d₁ = ¬rl ( u₁ , ( v₁ , d₁ ) )
...   | inj₂ ( e , d₂) = ¬rs ( u₂ , ( v₂ , d₂ ) )

-- helpers: the ● yes-branches (pad the free component with anyTree).
rp-●ˡ : ∀ { l s : RE } { loc : ℕ } → RP l → RP ( l ● s ` loc )
rp-●ˡ {l} {s} {loc} ( u , ( v , d ) )
  = PairU {l} {s} {loc} u (anyTree s) , ( PairU {l} {s} {loc} v (anyTree s)
    , GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v}
                         {anyTree s} {anyTree s} d) )

rp-●ʳ : ∀ { l s : RE } { loc : ℕ } → RP s → RP ( l ● s ` loc )
rp-●ʳ {l} {s} {loc} ( u , ( v , d ) )
  = PairU {l} {s} {loc} (anyTree l) u , ( PairU {l} {s} {loc} (anyTree l) v
    , GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                         {anyTree l} {anyTree l} {u} {v} refl d) )

-- helper: the ● case, by the two sub-decisions (COMPLETE).
rp-●? : ∀ { l s : RE } { loc : ℕ }
  → Dec (RP l) → Dec (RP s) → Dec (RP ( l ● s ` loc ))
rp-●? (yes p) _ = yes (rp-●ˡ p)
rp-●? (no ¬rl) (yes p) = yes (rp-●ʳ p)
rp-●? (no ¬rl) (no ¬rs) = no (λ p → RP-●¬ p ¬rl ¬rs)

-- Purpose: related-pair existence is decidable (COMPLETE at every node).
rp? : (r : RE) → Dec (RP r)
rp? ε = no (λ ( u , ( v , d ) ) → no-RP-ε u v d)
rp? ( $ c ` loc ) = no (λ ( u , ( v , d ) ) → no-RP-$ u v d)
rp? ( l + s ` loc )
  = yes ( LeftU (anyTree l) , ( RightU (anyTree s) , GreedyOrder.sub
          (GreedyOrder.choice-lr {l} {s} {loc} {anyTree l} {anyTree s}) ) )
rp? ( l ● s ` loc ) = rp-●? {l} {s} {loc} (rp? l) (rp? s)
rp? ( m * nε ` loc )
  = yes ( ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , GreedyOrder.sub
          (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]}) ) )

-- helpers: NRP transport through the sum constructors.
nrp-+ˡ : ∀ { l s : RE } { loc : ℕ } → NRP l → NRP ( l + s ` loc )
nrp-+ˡ {l} {s} {loc} ( u , ( v , ( d , le ) ) )
  = LeftU u , ( LeftU v , ( GreedyOrder.sub
          (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} d)
      , subst₂ _≤_ (sym (flat-LeftU-len {l} {s} {loc} {v}))
                   (sym (flat-LeftU-len {l} {s} {loc} {u})) le ) )

nrp-+ʳ : ∀ { l s : RE } { loc : ℕ } → NRP s → NRP ( l + s ` loc )
nrp-+ʳ {l} {s} {loc} ( u , ( v , ( d , le ) ) )
  = RightU u , ( RightU v , ( GreedyOrder.sub
          (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} d)
      , subst₂ _≤_ (sym (flat-RightU-len {l} {s} {loc} {v}))
                   (sym (flat-RightU-len {l} {s} {loc} {u})) le ) )

-- helper: the raw length fact for the unbounded cross search.
nrp-×-ub : ∀ { l s : RE } { loc : ℕ } { v : U l } { u : U s } { i : ℕ }
  → suc i Nat.≤ length (proj₁ (flat {l} v))
  → length (proj₁ (flat {s} u)) ≡ i
  → length (proj₁ (flat (RightU {l} {s} {loc} u)))
      Nat.≤ length (proj₁ (flat (LeftU {l} {s} {loc} v)))
nrp-×-ub {l} {s} {loc} {v} {u} {i} v≥ eu
  = subst₂ _≤_ (trans (sym eu) (sym (flat-RightU-len {l} {s} {loc} {u})))
      (sym (flat-LeftU-len {l} {s} {loc} {v}))
      (≤-trans (n≤1+n i) v≥)

-- helper: the CROSS search at a sum node.
nrp-+× : ∀ { l s : RE } { loc : ℕ } → Maybe (NRP ( l + s ` loc ))
nrp-+× {l} {s} {loc} with bounds l | minTree s
... | inj₁ ul | i , ( u , ( mi , eu ) )
    = let v , v≥ = bigTree l ul i
      in just ( LeftU v , ( RightU u , ( GreedyOrder.sub
                (GreedyOrder.choice-lr {l} {s} {loc} {v} {u})
              , nrp-×-ub {l} {s} {loc} v≥ eu ) ) )
... | inj₂ ( i , ( u , ( mi , eu ) ) ) | j , ( v , ( mj , ev ) )
    with tri i j
...   | inj₁ lt = nothing
...   | inj₂ (inj₁ eq)
      = just ( LeftU u , ( RightU v , ( GreedyOrder.sub
                (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
              , subst₂ _≤_
                  (trans (sym ev) (sym (flat-RightU-len {l} {s} {loc} {v})))
                  (trans (sym eu) (sym (flat-LeftU-len {l} {s} {loc} {u})))
                  (subst (j Nat.≤_) (sym eq) ≤-refl) ) ) )
...   | inj₂ (inj₂ lt)
      = just ( LeftU u , ( RightU v , ( GreedyOrder.sub
                (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
              , subst₂ _≤_
                  (trans (sym ev) (sym (flat-RightU-len {l} {s} {loc} {v})))
                  (trans (sym eu) (sym (flat-LeftU-len {l} {s} {loc} {u})))
                  (<⇒≤ lt) ) ) )

-- helper: the ● case of the NRP search.
nrp-●-go : ∀ { l s : RE } { loc : ℕ }
  → Maybe (NRP l) → Maybe (NRP s) → Dec (RP l)
  → Maybe (NRP ( l ● s ` loc ))
nrp-●-go {l} {s} {loc} (just ( u , ( v , ( d , le ) ) ) ) _ _
  = just ( PairU {l} {s} {loc} u (anyTree s) , ( PairU {l} {s} {loc} v (anyTree s)
      , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v}
                             {anyTree s} {anyTree s} d)
        , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {anyTree s}))
                     (sym (flat-PairU-len {l} {s} {loc} {u} {anyTree s}))
                     (+-mono-≤ le ≤-refl) ) ) )
nrp-●-go {l} {s} {loc} nothing (just ( u , ( v , ( d , le ) ) ) ) _
  = just ( PairU {l} {s} {loc} (anyTree l) u , ( PairU {l} {s} {loc} (anyTree l) v
      , ( GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
              {anyTree l} {anyTree l} {u} {v} refl d)
        , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {anyTree l} {v}))
                     (sym (flat-PairU-len {l} {s} {loc} {anyTree l} {u}))
                     (+-mono-≤ ≤-refl le) ) ) )
nrp-●-go {l} {s} {loc} nothing nothing (no ¬rl) = nothing
nrp-●-go {l} {s} {loc} nothing nothing (yes ( u , ( v , d ) )) with bounds s
... | inj₁ us
    = let w = anyTree s
          sum = length (proj₁ (flat {l} v)) Nat.+ length (proj₁ (flat {s} w))
          big , b≥ = bigTree s us sum
      in just ( PairU {l} {s} {loc} u big , ( PairU {l} {s} {loc} v w
          , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v}
                                 {big} {w} d)
            , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                (sym (flat-PairU-len {l} {s} {loc} {u} {big}))
                (≤-trans (n≤1+n sum) (≤-trans b≥
                  (m≤n+m (length (proj₁ (flat {s} big)))
                         (length (proj₁ (flat {l} u)))))) ) ) )
... | inj₂ _ = nothing

-- Purpose: the search for a related pair carrying a length slack.
-- COMPLETE at ε, $, + and ★; partial at ● exactly as in nrp-●-go.
nrp-go : (r : RE) → Maybe (NRP r)
nrp-go ε = nothing
nrp-go ( $ c ` loc ) = nothing
nrp-go ( l + s ` loc ) with nrp-go l
... | just w = just (nrp-+ˡ {l} {s} {loc} w)
... | nothing with nrp-go s
...   | just w = just (nrp-+ʳ {l} {s} {loc} w)
...   | nothing = nrp-+× {l} {s} {loc}
nrp-go ( l ● s ` loc ) = nrp-●-go {l} {s} {loc} (nrp-go l) (nrp-go s) (rp? l)
nrp-go ( m * nε ` loc )
  = just ( ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , ( GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]})
      , z≤n ) ) )
```
