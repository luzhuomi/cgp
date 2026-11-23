# Descend: decomposing pair witnesses through `+` (and what fails at `●`)

Completes the structural picture begun by `cgp.robust.greedyposix.StarBound`
(stars): here the SUM node. The greedy rules at `l + s ` loc` are
degenerate in a very specific way — `choice-lr` has NO premise (every
`LeftU u / RightU v` pair IS related), `choice-ll`/`choice-rr` are
componentwise, and no rule relates `RightU` to `LeftU`. The result is
an EXACT decomposition (§2, both directions):

    ShortPair (l + s ` loc)  ⟷  ShortPair l ⊎ ShortPair s ⊎ CrossShort l s
    LongPair  (l + s ` loc)  ⟷  LongPair  l ⊎ LongPair  s ⊎ CrossShort l s

where `CrossShort l s` asks for a tree of `l` SHORTER than a tree of
`s` — pure length inhabitation, decodable from regex arithmetic via
StarBound's `minTree` / `bounds` / `bigTree` (§3): the short side is
witnessed by the ACHIEVED minimum, the long side by the achieved
maximum (star-free `s`) or an unbounded forest (`s` starred). So the
`+` case of the static `Iso` decision is CLOSED: recurse into the two
subterms, or check `minLen l < maxLen s` (or star-`s`).

At `●` (`seq₁` needs only a left-component derivation, `seq₂` only a
right one plus equal left trees) simple descent is NOT sound: §4
formalizes the counterexample `((a + a) ● mb2)` — a `ShortPair` exists
at the node while neither subterm has one — plus the two valid LIFTING
lemmas and a partial descent whose residual (`TopShort●`) is exactly
the per-subterm difference-set arithmetic left open by IsoCheck §5.

```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.Descend where

import cgp.RE as RE
open RE using (RE; $_`_; _●_`_; _+_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck using (ShortPair; LongPair; tri; no-ᵍ-rl)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( minTree; bounds; bigTree; anyTree
        ; len-MaxLen; len-MinLen; which-⊎
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; mb2; b2b; L-★; R-★; ¬1<1 ; no-sp-mb2; star-★-mb2 )

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; _∷_; []; length)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; +-monoˡ-< ; +-monoʳ-< ; +-cancelˡ-< ; <-irrefl
        ; m≤m+n ; m≤n+m )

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
```

## 1. Sum-cross pairs and the inversion facts at `+`

```agda
-- Purpose: a pair of trees of the two SUMMANDS of (l + s) whose raw
--   lengths are ordered (u shorter than v). No derivability involved.
-- Used by: ShortPair-+↔, LongPair-+↔, crossShort?.
-- Proof idea: N/A (record type).
CrossShort : (l s : RE) → Set
CrossShort l s = Σ ( U l ) λ u → Σ ( U s ) λ v
  → length (proj₁ (flat u)) Nat.< length (proj₁ (flat v))

-- Purpose: the three derivation facts at a sum node (the rule set of
--   cgp.greedy.Order, inverted by head shape).
-- Used by: ShortPair-+→, LongPair-+→.
-- Proof idea: the outer order is exactly `sub` of the inner one; the
--   inner rules at a sum index are choice-lr (no premise), choice-ll
--   and choice-rr; every other rule has a non-sum regex index.
der-+LL : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → ( ( l + s ` loc ) ⊢ LeftU u >ᵍ LeftU v )
  → ( l ⊢ u >ᵍ v )
der-+LL (GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} d)) = d

der-+RR : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → ( ( l + s ` loc ) ⊢ RightU u >ᵍ RightU v )
  → ( s ⊢ u >ᵍ v )
der-+RR (GreedyOrder.sub (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} d)) = d

no-ᵍ-+RL : ∀ { l s : RE } { loc : ℕ } { u : U s } { v : U l }
  → ¬ ( ( l + s ` loc ) ⊢ RightU u >ᵍ LeftU v )
no-ᵍ-+RL = no-ᵍ-rl   -- proven in IsoCheck (Meta-fact): no inner rule
                       -- concludes RightU/LeftU at a sum index

-- length transports for the embeddings (the §1 lemmas of StarBound).
<-L : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → length (proj₁ (flat (LeftU {l} {s} {loc} u)))
    Nat.< length (proj₁ (flat (LeftU {l} {s} {loc} v)))
  → length (proj₁ (flat {l} u)) Nat.< length (proj₁ (flat {l} v))
<-L {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (flat-LeftU-len {l} {s} {loc} {u})
               (flat-LeftU-len {l} {s} {loc} {v}) h

<-L⇒ : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → length (proj₁ (flat {l} u)) Nat.< length (proj₁ (flat {l} v))
  → length (proj₁ (flat (LeftU {l} {s} {loc} u)))
    Nat.< length (proj₁ (flat (LeftU {l} {s} {loc} v)))
<-L⇒ {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (sym (flat-LeftU-len {l} {s} {loc} {u}))
               (sym (flat-LeftU-len {l} {s} {loc} {v})) h

<-R : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → length (proj₁ (flat (RightU {l} {s} {loc} u)))
    Nat.< length (proj₁ (flat (RightU {l} {s} {loc} v)))
  → length (proj₁ (flat {s} u)) Nat.< length (proj₁ (flat {s} v))
<-R {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (flat-RightU-len {l} {s} {loc} {u})
               (flat-RightU-len {l} {s} {loc} {v}) h

<-R⇒ : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → length (proj₁ (flat {s} u)) Nat.< length (proj₁ (flat {s} v))
  → length (proj₁ (flat (RightU {l} {s} {loc} u)))
    Nat.< length (proj₁ (flat (RightU {l} {s} {loc} v)))
<-R⇒ {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (sym (flat-RightU-len {l} {s} {loc} {u}))
               (sym (flat-RightU-len {l} {s} {loc} {v})) h

-- cross embeddings: |u| < |v| between summands becomes the raw
-- inequality between the embedded trees in either head order.
<-LR : ∀ { l s : RE } { loc : ℕ } { u : U l } { v : U s }
  → length (proj₁ (flat {l} u)) Nat.< length (proj₁ (flat {s} v))
  → length (proj₁ (flat (LeftU {l} {s} {loc} u)))
    Nat.< length (proj₁ (flat (RightU {l} {s} {loc} v)))
<-LR {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (sym (flat-LeftU-len {l} {s} {loc} {u}))
               (sym (flat-RightU-len {l} {s} {loc} {v})) h

<-LR⁻ : ∀ { l s : RE } { loc : ℕ } { u : U l } { v : U s }
  → length (proj₁ (flat (LeftU {l} {s} {loc} u)))
      Nat.< length (proj₁ (flat (RightU {l} {s} {loc} v)))
  → length (proj₁ (flat {l} u)) Nat.< length (proj₁ (flat {s} v))
<-LR⁻ {l} {s} {loc} {u} {v} h
  = subst₂ _<_ (flat-LeftU-len {l} {s} {loc} {u})
               (flat-RightU-len {l} {s} {loc} {v}) h
```

## 2. Exact decomposition at `+`

```agda
-- Purpose: the sum case of the bounded-witness recursion: a ShortPair
--   at (l + s ` loc) either descends (same-side heads) or IS the
--   cross witness (choice-lr relates it unconditionally).
-- Used by: the starful decision procedure (open), §5 checks.
-- Proof idea: case split on the head pair; invert dᵍ with §1.
ShortPair-+→ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair ( l + s ` loc )
  → ShortPair l ⊎ ShortPair s ⊎ CrossShort l s
ShortPair-+→ {l} {s} {loc} (u , v , dᵍ , h) with u | v
... | LeftU x | LeftU y  = inj₁ (x , y , der-+LL dᵍ , <-L {l} {s} {loc} {x} {y} h)
... | RightU x | RightU y = inj₂ (inj₁ (x , y , der-+RR dᵍ , <-R {l} {s} {loc} {x} {y} h))
... | LeftU x | RightU y = inj₂ (inj₂ (x , y , h))
... | RightU x | LeftU y = ⊥-elim (no-ᵍ-+RL dᵍ)   -- never related

-- Purpose: the three converse embeddings (each builds a real witness
--   at the sum node).
ShortPair-+←ˡ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair l → ShortPair ( l + s ` loc )
ShortPair-+←ˡ {l} {s} {loc} (u , v , dᵍ , h)
  = LeftU u , LeftU v
    , ( GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} dᵍ)
      , <-L⇒ {l} {s} {loc} {u} {v} h )

ShortPair-+←ʳ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair s → ShortPair ( l + s ` loc )
ShortPair-+←ʳ {l} {s} {loc} (u , v , dᵍ , h)
  = RightU u , RightU v
    , ( GreedyOrder.sub (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} dᵍ)
      , <-R⇒ {l} {s} {loc} {u} {v} h )

ShortPair-+←× : ∀ { l s : RE } { loc : ℕ }
  → CrossShort l s → ShortPair ( l + s ` loc )
ShortPair-+←× {l} {s} {loc} (u , v , h)
  = LeftU u , RightU v
    , ( GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
      , <-LR {l} {s} {loc} {u} {v} h )

-- Purpose: the dual decomposition for LongPair. Same disjuncts! The
--   cross pair (LeftU, RightU) is impossible (always related), while
--   the reversed shape (RightU, LeftU) is never related, so it IS the
--   cross witness.
-- Used by: the starful decision procedure (open), §5 checks.
LongPair-+→ : ∀ { l s : RE } { loc : ℕ }
  → LongPair ( l + s ` loc )
  → LongPair l ⊎ LongPair s ⊎ CrossShort l s
LongPair-+→ {l} {s} {loc} (u , v , ¬d , h) with u | v
... | LeftU x | LeftU y
    = inj₁ (x , y , (λ d → ¬d (GreedyOrder.sub
        (GreedyOrder.choice-ll {l} {s} {loc} {x} {y} d))) , <-L {l} {s} {loc} {y} {x} h)
... | RightU x | RightU y
    = inj₂ (inj₁ (x , y , (λ d → ¬d (GreedyOrder.sub
        (GreedyOrder.choice-rr {l} {s} {loc} {x} {y} d))) , <-R {l} {s} {loc} {y} {x} h))
... | LeftU x | RightU y
    = ⊥-elim (¬d (GreedyOrder.sub
        (GreedyOrder.choice-lr {l} {s} {loc} {x} {y})))
... | RightU x | LeftU y
    -- x : U s, y : U l, h : |LeftU y| < |RightU x| — the cross witness.
    = inj₂ (inj₂ (y , x , <-LR⁻ {l} {s} {loc} {y} {x} h))

LongPair-+←ˡ : ∀ { l s : RE } { loc : ℕ }
  → LongPair l → LongPair ( l + s ` loc )
LongPair-+←ˡ {l} {s} {loc} (u , v , ¬d , h)
  = LeftU u , LeftU v
    , ( (λ d → ¬d (der-+LL {l} {s} {loc} d)) , <-L⇒ {l} {s} {loc} {v} {u} h )

LongPair-+←ʳ : ∀ { l s : RE } { loc : ℕ }
  → LongPair s → LongPair ( l + s ` loc )
LongPair-+←ʳ {l} {s} {loc} (u , v , ¬d , h)
  = RightU u , RightU v
    , ( (λ d → ¬d (der-+RR {l} {s} {loc} d)) , <-R⇒ {l} {s} {loc} {v} {u} h )

LongPair-+←× : ∀ { l s : RE } { loc : ℕ }
  → CrossShort l s → LongPair ( l + s ` loc )
LongPair-+←× {l} {s} {loc} (u , v , h)
  = RightU v , LeftU u , ( no-ᵍ-+RL , <-LR {l} {s} {loc} {u} {v} h )
```

## 3. `CrossShort` is decidable from regex arithmetic

```agda
-- Purpose: decide whether SOME tree of l is shorter than SOME tree of
--   s: the achieved minimum of l versus the achieved maximum of s, or
--   unboundedness of s (a star: arbitrarily long forests).
-- Used by: the starful decision procedure (open), §5 checks.
-- Proof idea: yes-side instantiates minTree/bigTree/maxTree; the
--   no-side chains any alleged pair through len-MinLen/len-MaxLen
--   into ¬(i < i) or a < b < a contradiction.
crossShort? : ∀ { l s : RE } → Dec (CrossShort l s)
crossShort? {l} {s} with bounds s | minTree l
... | inj₁ ub | i , ( u , ( mi , eu ) )
    = let v , w = bigTree s ub i
      in yes (u , ( v , subst (λ z → z Nat.< length (proj₁ (flat {s} v)))
                         (sym eu) (≤-trans (s≤s ≤-refl) w) ))
... | inj₂ (j , ( v , ( mj , ev ) )) | i , ( u , ( mi , eu ) )
    with tri i j
...   | inj₁ lt = yes (u , ( v , subst₂ _<_ (sym eu) (sym ev) lt ))
...   | inj₂ (inj₁ eq)
        = no (λ ( x , ( y , h ) ) →
              <-irrefl refl (subst (suc i Nat.≤_) (sym eq)
                          (≤-trans (s≤s (len-MinLen mi x))
                             (≤-trans h (len-MaxLen mj y)))))   -- i < i
...   | inj₂ (inj₂ lt)
        = no (λ ( x , ( y , h ) ) →
              <-irrefl refl (≤-trans (≤-trans (s≤s (len-MinLen mi x))
                                  (≤-trans h (len-MaxLen mj y)))
                            (≤-trans (m≤n+m j (suc zero)) lt)))   -- i < j < i
```

```agda
-- helper for the check outputs.
which-Dec : {P : Set} → Dec P → Bool
which-Dec (yes _) = true
which-Dec (no _)  = false
```

## 4. The concatenation node: what DOES and what does NOT descend

```agda
-- Purpose: invert a derivation at (l ● s ` loc) (PairU/PairU heads):
--   seq₁ (left derivation, right components free) or seq₂ (equal left
--   trees + right derivation).
-- Used by: descend-●.
-- Proof idea: the outer order is sub of the inner one; the only inner
--   rules at a ● index are seq₁ and seq₂.
inv-●-der : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( ( l ● s ` loc ) ⊢ PairU u₁ u₂ >ᵍ PairU v₁ v₂ )
  → ( l ⊢ u₁ >ᵍ v₁ ) ⊎ ( ( u₁ ≡ v₁ ) × ( s ⊢ u₂ >ᵍ v₂ ) )
inv-●-der (GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d))
  = inj₁ d
inv-●-der (GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e d))
  = inj₂ (e , d)

-- Purpose: ShortPair DOES lift from either summand through ● (seq₁
--   pads the right component arbitrarily; seq₂ pads the left with the
--   SAME tree).
-- Used by: the starful decision procedure (open).
sp-●-liftL : ∀ { l s : RE } { loc : ℕ }
  → ShortPair l → ShortPair ( l ● s ` loc )
sp-●-liftL {l} {s} {loc} (u , v , dᵍ , h)
  = let w = anyTree s
    in PairU u w , PairU v w
     , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w} dᵍ)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                     (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                     (+-monoˡ-< (length (proj₁ (flat {s} w))) h))   -- pad right

sp-●-liftR : ∀ { l s : RE } { loc : ℕ }
  → ShortPair s → ShortPair ( l ● s ` loc )
sp-●-liftR {l} {s} {loc} (u , v , dᵍ , h)
  = let w = anyTree l
    in PairU w u , PairU w v
     , ( GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc} {w} {w} {u} {v} refl dᵍ)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {w} {u}))
                     (sym (flat-PairU-len {l} {s} {loc} {w} {v}))
                     (+-monoʳ-< (length (proj₁ (flat {l} w))) h))   -- pad left
```

Both rules keep one component free: `seq₁` pads the right component
arbitrarily, `seq₂` pads the left with the SAME tree. That freedom is
also why a witness can exist at `●` while both subterms are clean (the
§4 counterexample and the residual below).

```agda
-- Purpose: the residual shape at ●: a LEFT derivation whose head pair
--   is not itself short, plus right components supplying the length
--   slack. (The seq₁ right components are unconstrained by the rules.)
-- Used by: descend-● (its third disjunct).
TopShort● : (l s : RE) → Set
TopShort● l s = Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ]
  ( ( l ⊢ u₁ >ᵍ v₁ )
  × ( Σ[ u₂ ∈ U s ] Σ[ v₂ ∈ U s ]
      ( length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} u₂))
        Nat.< length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) ) ) )

-- helper: the seq₁ branch split by whether the LEFT heads are already
--   a short pair (descend into l) or not (the residual; the transported
--   pair inequality is carried verbatim into TopShort●).
desc-●-heads : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( l ⊢ u₁ >ᵍ v₁ )
  → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
  → ShortPair l ⊎ ( ShortPair s ⊎ TopShort● l s )
desc-●-heads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′ with tri (length (proj₁ (flat {l} u₁))) (length (proj₁ (flat {l} v₁)))
... | inj₁ lt = inj₁ (u₁ , v₁ , d₁ , lt)
... | _
    = inj₂ (inj₂ (u₁ , ( v₁ , ( d₁ , ( u₂ , ( v₂ ,
        subst₂ _<_ (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
                     (flat-PairU-len {l} {s} {loc} {v₁} {v₂}) h′ ) ) ) ) ) )

-- helper: the seq₂ branch: equal left trees cancel out of the length
--   deficit, leaving a ShortPair in the right subterm.
desc-●-seq₂ : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → u₁ ≡ v₁
  → ( s ⊢ u₂ >ᵍ v₂ )
  → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
  → ShortPair s
desc-●-seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e d₂ h′
  = u₂ , v₂ , d₂
    , +-cancelˡ-< (length (proj₁ (flat {l} v₁)))
        (length (proj₁ (flat {s} u₂))) (length (proj₁ (flat {s} v₂)))
        (subst₂ _<_
           (cong₂ _+_ (cong (λ t → length (proj₁ (flat {l} t))) e) refl) refl
           (subst₂ _<_ (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
                       (flat-PairU-len {l} {s} {loc} {v₁} {v₂}) h′))

-- Purpose: the partial descent at ●: a ShortPair at (l ● s ` loc)
--   either lands in l (short seq₁ heads), lands in s (seq₂), or is
--   the residual seq₁ shape — a left derivation whose heads are NOT
--   short plus the length slack hidden in the right components. That
--   residual is exactly the per-subterm difference-set arithmetic
--   still open in IsoCheck §5; it is NOT eliminable (§5 counterex.).
-- Used by: the starful decision procedure (open), §5 checks.
-- Proof idea: invert the derivation with inv-●-der, split the seq₁
--   branch by trichotomy of the left head lengths.
descend-● : ∀ { l s : RE } { loc : ℕ }
  → ShortPair ( l ● s ` loc )
  → ShortPair l ⊎ ( ShortPair s ⊎ TopShort● l s )
descend-● {l} {s} {loc} (u , v , dᵍ , h) with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = desc-pair dᵍ h
  where
  desc-pair : ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
    → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
        Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
    → ShortPair l ⊎ ( ShortPair s ⊎ TopShort● l s )
  desc-pair dᵍ h with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} dᵍ
  ... | inj₁ d₁ = desc-●-heads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h
  ... | inj₂ (e , d₂)
      = inj₂ (inj₁ (desc-●-seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e d₂ h))
```

## 5. Checks: the counterexample and the decider's answers

```agda
-- the (a + a) body: clean (no ShortPair; 4 rigid cases).
a2 : RE
a2 = ( $ 'a' ` 1 ) + ( $ 'a' ` 2 ) ` 3

no-ᵍ-$a : ¬ ( ( $ 'a' ` 1 ) ⊢ LetterU 'a' >ᵍ LetterU 'a' )
no-ᵍ-$a (GreedyOrder.sub ())      -- no inner rule at a letter index

no-ᵍ-$a₂ : ¬ ( ( $ 'a' ` 2 ) ⊢ LetterU 'a' >ᵍ LetterU 'a' )
no-ᵍ-$a₂ (GreedyOrder.sub ())

no-sp-a2 : ¬ ShortPair a2
no-sp-a2 (u , v , dᵍ , h) = go u v dᵍ h
  where
  go : (u v : U a2) → ( a2 ⊢ u >ᵍ v )
    → length (proj₁ (flat u)) Nat.< length (proj₁ (flat v)) → ⊥
  go (LeftU (LetterU 'a')) (LeftU (LetterU 'a')) dᵍ h
    = ⊥-elim (no-ᵍ-$a (der-+LL dᵍ))
  go (LeftU (LetterU 'a')) (RightU (LetterU 'a')) dᵍ h
    = ⊥-elim (¬1<1 h)                       -- 1 < 1 is absurd
  go (RightU (LetterU 'a')) (LeftU (LetterU 'a')) dᵍ h
    = ⊥-elim (no-ᵍ-+RL dᵍ)
  go (RightU (LetterU 'a')) (RightU (LetterU 'a')) dᵍ h
    = ⊥-elim (no-ᵍ-$a₂ (der-+RR dᵍ))   -- the right summand is $ 'a' ` 2

-- the counterexample: ShortPair ((a2 ● mb2) ` 98), no ShortPair on
-- either side. The seq₁ head pair (LeftU a, RightU a) is related by
-- choice-lr at EQUAL length; the strictness comes from (R-★, L-★) in
-- mb2 — a shorter-but-UNRELATED pair.
d₀-a2 : a2 ⊢ LeftU (LetterU 'a') >ᵍ RightU (LetterU 'a')
d₀-a2 = GreedyOrder.sub
          (GreedyOrder.choice-lr { $ 'a' ` 1 } { $ 'a' ` 2 } { 3 }
             {LetterU 'a'} {LetterU 'a'})

sp-●-a2mb2 : ShortPair ( a2 ● mb2 ` 98 )
sp-●-a2mb2 = PairU (LeftU (LetterU 'a')) R-★
           , PairU (RightU (LetterU 'a')) L-★
           , ( GreedyOrder.sub
                 (GreedyOrder.seq₁ {a2} {mb2} {98}
                    {LeftU (LetterU 'a')} {RightU (LetterU 'a')}
                    {R-★} {L-★} d₀-a2)
             , s≤s (s≤s (s≤s z≤n)) )     -- 1+1 < 1+2, by computation

-- the partial descent computes to the RESIDUAL case (not a body
-- ShortPair), while both subterm ShortPairs are refutable:
descend-●-a2mb2-residual : which-⊎ (descend-● sp-●-a2mb2) ≡ true
descend-●-a2mb2-residual = refl

-- and inside the residual it is also the residual (not the s branch):
inner-⊎ : (r : ShortPair a2 ⊎ (ShortPair mb2 ⊎ TopShort● a2 mb2)) → Bool
inner-⊎ (inj₁ _) = false
inner-⊎ (inj₂ x) = which-⊎ x

descend-●-a2mb2-inner : inner-⊎ (descend-● sp-●-a2mb2) ≡ true
descend-●-a2mb2-inner = refl

-- the cross decider's answers (min/max from the regex alone):
cross-b2b-mb2 : which-Dec (crossShort? {b2b} {mb2}) ≡ false
cross-b2b-mb2 = refl           -- min b2b = 2 ≥ max mb2 = 2

cross-mb2-b2b : which-Dec (crossShort? {mb2} {b2b}) ≡ true
cross-mb2-b2b = refl           -- min mb2 = 1 < max b2b = 2

cross-★-b2b : which-Dec (crossShort? {StarBound.star-★-mb2} {b2b}) ≡ true
cross-★-b2b = refl             -- the empty forest has length 0

cross-b2b-★ : which-Dec (crossShort? {b2b} {StarBound.star-★-mb2}) ≡ true
cross-b2b-★ = refl             -- unbounded right side

-- and the short-pair witness this builds at a sum node reduces to the
-- cross disjunct:
sp-+×-mb2b2b : ShortPair ( mb2 + b2b ` 97 )
sp-+×-mb2b2b = ShortPair-+←× (R-★ , ( PairU { $ 'b' ` 91 } { $ 'b' ` 92 } { 93 }
                                      (LetterU 'b') (LetterU 'b')
                               , s≤s (s≤s z≤n) ))   -- 1 < 2

sp-+→-cross : which-⊎ (ShortPair-+→ sp-+×-mb2b2b) ≡ true
sp-+→-cross = refl
```

## 6. Status

Closed here: the `+` node — `ShortPair`/`LongPair` at a sum are
EXACTLY (descend ⊎ cross), and the cross is decidable from regex
arithmetic (achieved min/max/unbounded), so the starful decision
procedure reduces at every `+` without any new search.

Open (unchanged by this module): at `●` the residual `TopShort●` —
a left-derivation whose heads are non-short, with the slack hidden in
the right components — cannot be eliminated (the `a2 ● mb2`
counterexample shows no body `ShortPair` need exist). Its inhabitation
is the per-subterm difference-set arithmetic of IsoCheck §5. Assembling
the full `dec-Iso` additionally needs the `LongPair`-side analogue at
`●` and the two-sided enumeration of bounded star normal forms.
