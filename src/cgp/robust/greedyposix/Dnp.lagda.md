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

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using (StarFree; sf-ε; sf-$; sf-●)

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

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

-- Purpose: two DIFFERENT trees with NO derivation between them.
DNP : RE → Set
DNP r = Σ[ u ∈ U r ] Σ[ v ∈ U r ] ( ¬ ( u ≡ v ) × ¬ ( r ⊢ u >ᵍ v ) )

-- Purpose: r has AT MOST ONE parse tree.
Uniq : RE → Set
Uniq r = ( u v : U r ) → u ≡ v

uniq-ε : Uniq ε
uniq-ε EmptyU EmptyU = refl

uniq-$ : ∀ { c loc } → Uniq ( $ c ` loc )
uniq-$ (LetterU c) (LetterU c) = refl

uniq-● : ∀ { l s : RE } { loc : ℕ } → Uniq l → Uniq s → Uniq ( l ● s ` loc )
uniq-● {l} {s} {loc} ul us (PairU u₁ u₂) (PairU v₁ v₂)
  = cong₂ (PairU {l} {s} {loc}) (ul u₁ v₁) (us u₂ v₂)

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

-- helpers: total DNP padding through ●.
dnp-●-pad-left : ∀ { l s : RE } { loc : ℕ } → DNP l → DNP ( l ● s ` loc )
dnp-●-pad-left {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v w
      , ( ( λ eq → ¬e (proj₁ (ParseTree.inv-pairU {l} {s} {loc} u w v w eq)) )
        , lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d (no-ᵍ-self w) ) )
  where
  w : U s
  w = anyTree s

dnp-●-pad-right : ∀ { l s : RE } { loc : ℕ } → DNP s → DNP ( l ● s ` loc )
dnp-●-pad-right {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = PairU {l} {s} {loc} w u , ( PairU {l} {s} {loc} w v
      , ( ( λ eq → ¬e (proj₂ (ParseTree.inv-pairU {l} {s} {loc} w u w v eq)) )
        , lp-●-padR¬ {l} {s} {loc} {w} {u} {v} ¬d (no-ᵍ-self w) ) )
  where
  w : U l
  w = anyTree l

-- Purpose: a TOTAL DNP/uniqueness status. A witness is padded through ●;
-- two unique children give a unique, star-free parent.
dnp-or-uniq : (r : RE) → DNP r ⊎ (Uniq r × StarFree r)
dnp-or-uniq ε = inj₂ (uniq-ε , sf-ε)
dnp-or-uniq ( $ c ` loc ) = inj₂ (uniq-$ , sf-$)
dnp-or-uniq ( l + s ` loc ) = inj₁ (dnp-+ {l} {s} {loc})
dnp-or-uniq ( l ● s ` loc ) with dnp-or-uniq l | dnp-or-uniq s
... | inj₁ p | _ = inj₁ (dnp-●-pad-left {l} {s} {loc} p)
... | inj₂ _ | inj₁ q = inj₁ (dnp-●-pad-right {l} {s} {loc} q)
... | inj₂ (ul , sfl) | inj₂ (us , sfs)
    = inj₂ (uniq-● {l} {s} {loc} ul us , sf-● sfl sfs)
dnp-or-uniq ( m * nε ` loc ) = inj₁ (dnp-★ {m} {nε} {loc})

-- Purpose: the exact decision form of DNP, with no Maybe search.
dnp? : (r : RE) → Dec (DNP r)
dnp? r with dnp-or-uniq r
... | inj₁ p = yes p
... | inj₂ (uq , _) =
  no (λ { (u , (v , (¬e , _))) → ¬e (uq u v) })

-- Purpose: the companion decision for Uniq, from the same status computation.
uniq? : (r : RE) → Dec (Uniq r)
uniq? r with dnp-or-uniq r
... | inj₁ (u , (v , (¬e , _))) = no (λ uq → ¬e (uq u v))
... | inj₂ (uq , _) = yes uq

-- Purpose: a negative DNP answer carries both uniqueness and star-freeness.
no-DNP→chain : (r : RE) → ¬ DNP r → Uniq r × StarFree r
no-DNP→chain r ¬q with dnp-or-uniq r
... | inj₁ p = ⊥-elim (¬q p)
... | inj₂ u = u
```
