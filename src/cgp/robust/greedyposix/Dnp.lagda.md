```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.Dnp where

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using (U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (LongPair; tri; no-ᵍ-rl)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( anyTree; inv-●-der; no-ᵍ-self; ¬der-★; ¬der-★-rep
        ; NormLong; mk-normL; mk-normL0
        ; rep-tailL; rep-tail-wt; rep-tail-len )

import Data.List as List
open List using ( _∷_; []; length; List)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties using ( ≤-refl; ≤-trans; <⇒≤ )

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

-- Purpose: two DIFFERENT trees with NO derivation between them.
DNP : RE → Set
DNP r = Σ[ u ∈ U r ] Σ[ v ∈ U r ] ( ¬ ( u ≡ v ) × ¬ ( r ⊢ u >ᵍ v ) )

-- Purpose: EVERY star has a DNP pair: a one-tree forest and the same
--   forest with the head repeated.
dnp-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } → DNP ( m * nε ` loc )
dnp-★ {m} {nε} {loc} = let w = anyTree m
  in ListU {m} {nε} {loc} (w ∷ []) , ( ListU {m} {nε} {loc} (w ∷ w ∷ [])
    , ( ( λ eq → len1≢2 (cong length
             (ParseTree.inv-listU1 {m} {nε} {loc} (w ∷ []) (w ∷ w ∷ []) eq)))
      , ¬der-★-rep {m} {nε} {loc} {w} {w ∷ []} ) )
  where
  len1≢2 : ¬ ( suc zero ≡ suc ( suc zero ) )
  len1≢2 ()

-- helper: the two negative projections of a DNP record.
dnp→¬≡ : ∀ { r : RE } (dnp : DNP r) → ¬ ( proj₁ dnp ≡ proj₁ (proj₂ dnp) )
dnp→¬≡ dnp = proj₁ (proj₂ (proj₂ dnp))

dnp→¬ᵍ : ∀ { r : RE } (dnp : DNP r) → ¬ ( r ⊢ proj₁ dnp >ᵍ proj₁ (proj₂ dnp) )
dnp→¬ᵍ dnp = proj₂ (proj₂ (proj₂ dnp))

-- helper: the NormLong from DNP data.
norm-long-dnp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( dnp : DNP m )
  → ( ¬e : ¬ ( proj₁ dnp ≡ proj₁ (proj₂ dnp) ) )
  → ( ¬d₀ : ¬ ( m ⊢ proj₁ dnp >ᵍ proj₁ (proj₂ dnp) ) )
  → NormLong m nε loc
norm-long-dnp {m} {nε} {loc} dnp ¬e ¬d₀
  with tri (length (proj₁ (flat {m} (proj₁ (proj₂ dnp)))))
           (length (proj₁ (flat {m} (proj₁ dnp))))
... | inj₁ lt = mk-normL0 {m} {nε} {loc} {proj₁ dnp} {proj₁ (proj₂ dnp)} ¬e ¬d₀ lt
... | inj₂ (inj₁ eq)
    = mk-normL {m} {nε} {loc} {proj₁ dnp} {proj₁ (proj₂ dnp)} ¬e ¬d₀
        (subst (length (proj₁ (flat {m} (proj₁ dnp))) Nat.≤_) (sym eq) ≤-refl)
        (rep-tailL (proj₁ dnp) (proj₁ (proj₂ dnp)))
        (rep-tail-wt {m} {nε} (length (proj₁ (flat {m} (proj₁ (proj₂ dnp))))
                          Nat.∸ length (proj₁ (flat {m} (proj₁ dnp)))))
        (rep-tail-len (length (proj₁ (flat {m} (proj₁ (proj₂ dnp))))
                          Nat.∸ length (proj₁ (flat {m} (proj₁ dnp)))))
... | inj₂ (inj₂ lt)
    = mk-normL {m} {nε} {loc} {proj₁ dnp} {proj₁ (proj₂ dnp)} ¬e ¬d₀ (<⇒≤ lt)
        (rep-tailL (proj₁ dnp) (proj₁ (proj₂ dnp)))
        (rep-tail-wt {m} {nε} (length (proj₁ (flat {m} (proj₁ (proj₂ dnp))))
                          Nat.∸ length (proj₁ (flat {m} (proj₁ dnp)))))
        (rep-tail-len (length (proj₁ (flat {m} (proj₁ (proj₂ dnp))))
                          Nat.∸ length (proj₁ (flat {m} (proj₁ dnp)))))

-- Purpose: a real LongPair at the star from DNP data.
lp-★-←dnp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → DNP m → LongPair ( m * nε ` loc )
lp-★-←dnp {m} {nε} {loc} dnp
  with norm-long-dnp {m} {nε} {loc} dnp (dnp→¬≡ dnp) (dnp→¬ᵍ dnp)
... | ( w₁ , ( w₂ , ( t , ( ¬der , ( h , _ ) ) ) ) )
    = ListU {m} {nε} {loc} (w₁ ∷ t) , ( ListU {m} {nε} {loc} (w₂ ∷ [])
      , ( ¬der , h ) )

-- helper: non-derivability of same-tree-padded pairs.
lp-●-padL¬ : ∀ { l s : RE } { loc : ℕ } { u v : U l } { w : U s }
  → ¬ ( l ⊢ u >ᵍ v ) → ¬ ( s ⊢ w >ᵍ w )
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u w >ᵍ PairU {l} {s} {loc} v w )
lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d ¬w d
  with inv-●-der {l} {s} {loc} {u} {v} {w} {w} d
... | inj₁ d₁ = ¬d d₁
... | inj₂ (e , d₂) = ¬w d₂

lp-●-padR¬ : ∀ { l s : RE } { loc : ℕ } { w : U l } { u v : U s }
  → ¬ ( s ⊢ u >ᵍ v ) → ¬ ( l ⊢ w >ᵍ w )
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} w u >ᵍ PairU {l} {s} {loc} w v )
lp-●-padR¬ {l} {s} {loc} {w} {u} {v} ¬d ¬w d
  with inv-●-der {l} {s} {loc} {w} {w} {u} {v} d
... | inj₁ d₁ = ¬w d₁
... | inj₂ (e , d₂) = ¬d d₂

-- helper: sum-injected trees are distinct.
RightU≢LeftU : ∀ { l s : RE } { loc : ℕ } { u : U s } { v : U l }
  → ¬ ( RightU {l} {s} {loc} u ≡ LeftU {l} {s} {loc} v )
RightU≢LeftU ()

-- helpers: DNP through the constructors.
dnp-+ : ∀ { l s : RE } { loc : ℕ } → DNP ( l + s ` loc )
dnp-+ {l} {s} {loc}
  = RightU (anyTree s) , ( LeftU (anyTree l) , ( ( λ e →
        RightU≢LeftU {l} {s} {loc} {anyTree s} {anyTree l} e )
      , no-ᵍ-rl {l} {s} {loc} {anyTree l} {anyTree s} ) )

dnp-●-go : ∀ { l s : RE } { loc : ℕ }
  → Maybe (DNP l) → Maybe (DNP s) → Maybe (DNP ( l ● s ` loc ))
dnp-●-go {l} {s} {loc} (just ( u , ( v , ( ¬e , ¬d ) ) ) ) _
  = let w = anyTree s
    in just ( PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v w
      , ( ( λ eq → ¬e (proj₁ (ParseTree.inv-pairU {l} {s} {loc} u w v w eq)) )
      , lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d (no-ᵍ-self w) ) ) )
dnp-●-go {l} {s} {loc} nothing (just ( u , ( v , ( ¬e , ¬d ) ) ) )
  = let w = anyTree l
    in just ( PairU {l} {s} {loc} w u , ( PairU {l} {s} {loc} w v
      , ( ( λ eq → ¬e (proj₂ (ParseTree.inv-pairU {l} {s} {loc} w u w v eq)) )
      , lp-●-padR¬ {l} {s} {loc} {w} {u} {v} ¬d (no-ᵍ-self w) ) ) )
dnp-●-go nothing nothing = nothing

dnp-★-go : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → Maybe (DNP m) → Maybe (DNP ( m * nε ` loc ))
dnp-★-go {m} {nε} {loc} (just ( u , ( v , ( ¬e , ¬d ) ) ) )
  = just ( ListU {m} {nε} {loc} (u ∷ []) , ( ListU {m} {nε} {loc} (v ∷ [])
      , ( ( λ eq → ¬e (proj₁ (ParseTree.inv-listU {m} {nε} {loc} u [] v [] eq)) )
      , ¬der-★ {m} {nε} {loc} {u} {v} {[]} ¬d ¬e ) ) )
dnp-★-go {m} {nε} {loc} nothing = just (dnp-★ {m} {nε} {loc})

-- Purpose: the search for two DISTINCT UNRELATED trees (DNP).
dnp-go : (r : RE) → Maybe (DNP r)
dnp-go ε = nothing
dnp-go ( $ c ` loc ) = nothing
dnp-go ( l + s ` loc ) = just (dnp-+ {l} {s} {loc})
dnp-go ( l ● s ` loc ) = dnp-●-go {l} {s} {loc} (dnp-go l) (dnp-go s)
dnp-go ( m * nε ` loc ) = dnp-★-go {m} {nε} {loc} (dnp-go m)
```
