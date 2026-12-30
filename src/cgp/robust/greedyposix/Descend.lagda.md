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
at the node while neither subterm has one — and develops BOTH sides:
lifting lemmas, partial descents (`descend-●`, `descendLP-●`), sound
re-constructions of the residuals (`sp-●-←resid`, `lp-●-←resid`), and
NARROW lemmas: whenever `crossShort? {s} {s}` says no two trees of `s`
have ordered lengths, every `●`-witness of either kind descends into a
subterm. The equal-left-heads split on the `LongPair` side uses
StarBound's `tree-≟` — with no derivation to invert, `seq₂` must be
recognized from the TREES. What stays open at `●` is exactly the
residual inhabitation (per-subterm difference-set arithmetic, IsoCheck
§5): its RIGHT factor is decidable (`crossShort?`), its LEFT factor
(a related-or-unrelated non-short / non-long head pair at `l`, with
tree-equality data) is the open half.

§7 assembles everything into a top-down SEARCH (`dec-Iso★`): it
CONSTRUCTS a `ShortPair`/`LongPair` witness whenever the decompositions
here plus StarBound's regex-computed data (`bounds`, `minTree`,
`bigTree`, the `NRP`/`DNP` builders of `Nrp` and `Dnp`) supply one —
stars included — and answers `nothing` only at the open residual
question at `●`.

```agda
{-# OPTIONS --rewriting #-}
module cgp.robust.greedyposix.Descend where

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$)

import cgp.ParseTree as ParseTree
open ParseTree using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso using (ShortPair; LongPair; tri; no-ᵍ-rl)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( minTree; bounds; bigTree; anyTree; Unbounded
        ; len-MaxLen; len-MinLen; which-⊎; tree-≟; len-ListU
        ; inv-★-der; inv-●-der; no-ᵍ-self; ¬der-★; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; mb2; b2b; L-★; R-★; ¬1<1 ; no-sp-mb2; star-★-mb2 )

import cgp.robust.greedyposix.Nrp as Nrp
open Nrp public

import cgp.robust.greedyposix.Dnp as Dnp
open Dnp public

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using ( _∷_; []; length ; List)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; +-mono-≤ ; +-monoˡ-< ; +-monoʳ-< ; +-cancelˡ-< ; <-irrefl
        ; <⇒≤ ; m≤m+n ; m≤n+m ; +-identityʳ ; n≤1+n )

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using (Σ; _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)
```

## 1. Sum-cross pairs and the inversion facts at `+`

```agda
-- Purpose: a pair of trees of the two SUMMANDS of (l + s) whose raw
--   lengths are ordered (u shorter than v). No derivability involved.
-- Used by: `crossShort?` (its DECISION), `sp-+→`/`lp-+→` (produce it),
--   `sp-+←×`/`lp-+←×` (consume it).
-- Proof idea: N/A (record type).
CrossShort : (l s : RE) → Set
CrossShort l s = Σ ( U l ) λ u → Σ ( U s ) λ v
  → length (proj₁ (flat u)) Nat.< length (proj₁ (flat v))

-- Purpose: the three derivation facts at a sum node (the rule set of
--   cgp.greedy.Order, inverted by head shape).
-- Used by: sp-+→, lp-+→.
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
sp-+→ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair ( l + s ` loc )
  → ShortPair l ⊎ ShortPair s ⊎ CrossShort l s
sp-+→ {l} {s} {loc} (u , v , dᵍ , h) with u | v
... | LeftU x | LeftU y  = inj₁ (x , y , der-+LL dᵍ , <-L {l} {s} {loc} {x} {y} h)
... | RightU x | RightU y = inj₂ (inj₁ (x , y , der-+RR dᵍ , <-R {l} {s} {loc} {x} {y} h))
... | LeftU x | RightU y = inj₂ (inj₂ (x , y , h))
... | RightU x | LeftU y = ⊥-elim (no-ᵍ-+RL dᵍ)   -- never related

-- Purpose: the three converse embeddings (each builds a real witness
--   at the sum node).
sp-+←ˡ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair l → ShortPair ( l + s ` loc )
sp-+←ˡ {l} {s} {loc} (u , v , dᵍ , h)
  = LeftU u , LeftU v
    , ( GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} dᵍ)
      , <-L⇒ {l} {s} {loc} {u} {v} h )

sp-+←ʳ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair s → ShortPair ( l + s ` loc )
sp-+←ʳ {l} {s} {loc} (u , v , dᵍ , h)
  = RightU u , RightU v
    , ( GreedyOrder.sub (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} dᵍ)
      , <-R⇒ {l} {s} {loc} {u} {v} h )

sp-+←× : ∀ { l s : RE } { loc : ℕ }
  → CrossShort l s → ShortPair ( l + s ` loc )
sp-+←× {l} {s} {loc} (u , v , h)
  = LeftU u , RightU v
    , ( GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
      , <-LR {l} {s} {loc} {u} {v} h )

-- Purpose: the dual decomposition for LongPair. Same disjuncts! The
--   cross pair (LeftU, RightU) is impossible (always related), while
--   the reversed shape (RightU, LeftU) is never related, so it IS the
--   cross witness.
-- Used by: the starful decision procedure (open), §5 checks.
lp-+→ : ∀ { l s : RE } { loc : ℕ }
  → LongPair ( l + s ` loc )
  → LongPair l ⊎ LongPair s ⊎ CrossShort l s
lp-+→ {l} {s} {loc} (u , v , ¬d , h) with u | v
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

lp-+←ˡ : ∀ { l s : RE } { loc : ℕ }
  → LongPair l → LongPair ( l + s ` loc )
lp-+←ˡ {l} {s} {loc} (u , v , ¬d , h)
  = LeftU u , LeftU v
    , ( (λ d → ¬d (der-+LL {l} {s} {loc} d)) , <-L⇒ {l} {s} {loc} {v} {u} h )

lp-+←ʳ : ∀ { l s : RE } { loc : ℕ }
  → LongPair s → LongPair ( l + s ` loc )
lp-+←ʳ {l} {s} {loc} (u , v , ¬d , h)
  = RightU u , RightU v
    , ( (λ d → ¬d (der-+RR {l} {s} {loc} d)) , <-R⇒ {l} {s} {loc} {v} {u} h )

lp-+←× : ∀ { l s : RE } { loc : ℕ }
  → CrossShort l s → LongPair ( l + s ` loc )
lp-+←× {l} {s} {loc} (u , v , h)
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
```

## 4. The concatenation node: what DOES and what does NOT descend

```agda
-- Purpose: ShortPair DOES lift from either summand through ● (seq₁
--   pads the right component arbitrarily; seq₂ pads the left with the
--   SAME tree).
-- Used by: the starful decision procedure (open).
sp-●-←ˡ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair l → ShortPair ( l ● s ` loc )
sp-●-←ˡ {l} {s} {loc} (u , v , dᵍ , h)
  = let w = anyTree s
    in PairU u w , PairU v w
     , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w} dᵍ)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                     (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                     (+-monoˡ-< (length (proj₁ (flat {s} w))) h))   -- pad right

sp-●-←ʳ : ∀ { l s : RE } { loc : ℕ }
  → ShortPair s → ShortPair ( l ● s ` loc )
sp-●-←ʳ {l} {s} {loc} (u , v , dᵍ , h)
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
-- Purpose: the residual shape at ● for ShortPair: a related left head
--   pair that is NOT short itself (the winner v₁ is at least as long),
--   PAIRED with a strict length deficit between the right components
--   carried as the exact mixed inequality (the seq₁ right components
--   are unconstrained by the rules, so this is the precise remainder).
-- Used by: descend-● (third disjunct), sp-●-←resid, shortResid→crossSS.
ShortResid● : (l s : RE) → Set
ShortResid● l s = Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ]
  ( ( l ⊢ u₁ >ᵍ v₁ )
  × length (proj₁ (flat {l} v₁)) Nat.≤ length (proj₁ (flat {l} u₁))
  × ( Σ[ u₂ ∈ U s ] Σ[ v₂ ∈ U s ]
      ( length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} u₂))
        Nat.< length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂)) ) ) )

-- helper: package the residual from an ≤ witness (the two
--   non-descending trichotomy branches differ only here).
desc-●-resid : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( l ⊢ u₁ >ᵍ v₁ )
  → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
  → length (proj₁ (flat {l} v₁)) Nat.≤ length (proj₁ (flat {l} u₁))
  → ShortPair l ⊎ ( ShortPair s ⊎ ShortResid● l s )
desc-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′ le
  = inj₂ (inj₂ ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ ,
        subst₂ _<_ (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
                     (flat-PairU-len {l} {s} {loc} {v₁} {v₂}) h′ ) ) ) ) ) ) )

desc-●-heads : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( l ⊢ u₁ >ᵍ v₁ )
  → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
  → ShortPair l ⊎ ( ShortPair s ⊎ ShortResid● l s )
desc-●-heads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′ with tri (length (proj₁ (flat {l} u₁))) (length (proj₁ (flat {l} v₁)))
... | inj₁ lt = inj₁ (u₁ , v₁ , d₁ , lt)
... | inj₂ (inj₁ eq)
    = desc-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′
        (subst (λ z → length (proj₁ (flat {l} v₁)) Nat.≤ z) (sym eq) ≤-refl)
... | inj₂ (inj₂ lt)
    = desc-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′ (<⇒≤ lt)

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
  → ShortPair l ⊎ ( ShortPair s ⊎ ShortResid● l s )
descend-● {l} {s} {loc} (u , v , dᵍ , h) with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = desc-pair dᵍ h
  where
  desc-pair : ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
    → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
        Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
    → ShortPair l ⊎ ( ShortPair s ⊎ ShortResid● l s )
  desc-pair dᵍ h with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} dᵍ
  ... | inj₁ d₁ = desc-●-heads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h
  ... | inj₂ (e , d₂)
      = inj₂ (inj₁ (desc-●-seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e d₂ h))

-- Purpose: the residual is SOUND: any ShortResid● record rebuilds a real
--   ShortPair at (l ● s ` loc) — the mixed inequality is exactly what
--   the witness needs (the two factors do NOT separate arithmetically,
--   which is why the record carries it verbatim).
-- Used by: the starful decision procedure (soundness of the ⊎).
sp-●-←resid : ∀ { l s : RE } { loc : ℕ }
  → ShortResid● l s → ShortPair ( l ● s ` loc )
sp-●-←resid {l} {s} {loc} ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ , hraw ) ) ) ) ) )
  = PairU u₁ u₂ , PairU v₁ v₂
    , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁)
      , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
                    (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂})) hraw)

-- Purpose: the residual's RIGHT factor, however coupled in the record,
--   always yields a plain CrossShort s s witness (the ≤ evidence
--   cancels the left components): the right factor is therefore
--   refutable by crossShort? {s} {s}.
-- Used by: descend-●-narrow.
shortResid→crossSS : ∀ { l s : RE } → ShortResid● l s → CrossShort s s
shortResid→crossSS {l} {s} ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ , hraw ) ) ) ) ) )
  = u₂ , v₂ , +-cancelˡ-< (length (proj₁ (flat {l} v₁)))
      (length (proj₁ (flat {s} u₂))) (length (proj₁ (flat {s} v₂)))
      (≤-trans (s≤s (+-mono-≤ le ≤-refl)) hraw)

-- Purpose: the NARROW case of the ShortPair analysis at ●: when the
--   right subterm has NO two trees with ordered lengths (crossShort?
--   {s} {s} = no), the residual is impossible and every witness
--   descends into one of the subterms.
-- Used by: the starful decision procedure.
descend-●-narrow : ∀ { l s : RE } { loc : ℕ }
  → ¬ CrossShort s s
  → ShortPair ( l ● s ` loc )
  → ShortPair l ⊎ ShortPair s
descend-●-narrow {l} {s} {loc} ¬cs w with descend-● {l} {s} {loc} w
... | inj₁ spˡ = inj₁ spˡ
... | inj₂ (inj₁ spʳ) = inj₂ spʳ
... | inj₂ (inj₂ ts) = ⊥-elim (¬cs (shortResid→crossSS ts))
```

### The LongPair side at `●`

The dual picture is NOT just mirrored: the witness is a NON-derivation,
so there is no derivation to invert — to recognize the `seq₂` shape the
split must test the LEFT TREES for equality, which is exactly what
StarBound's parse-tree decision `tree-≟` (§6) provides. `seq₁`
non-applicability still inverts through `inv-●-der` (it is the
`GreedyOrder.sub` wrapper that is inverted, and that is one level). The
lifts need one new fact: the greedy order never relates a tree to
ITSELF — the `>→¬≡` lemma of `cgp.greedy.Order` gives it in one line —
which kills the `seq₂` premise on a same-tree padding.

```agda
-- Purpose: LongPair lifts from either summand through ● (same padding
--   on the free side; non-derivability by the pad lemma; the deficit
--   is padded by the shared tree).
-- Used by: the starful decision procedure (soundness of the ⊎), §5.
lp-●-←ˡ : ∀ { l s : RE } { loc : ℕ }
  → LongPair l → LongPair ( l ● s ` loc )
lp-●-←ˡ {l} {s} {loc} (u , v , ¬d , h)
  = let w = anyTree s
    in PairU u w , PairU v w
     , ( lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d (no-ᵍ-self w)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                     (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                     (+-monoˡ-< (length (proj₁ (flat {s} w))) h))

lp-●-←ʳ : ∀ { l s : RE } { loc : ℕ }
  → LongPair s → LongPair ( l ● s ` loc )
lp-●-←ʳ {l} {s} {loc} (u , v , ¬d , h)
  = let w = anyTree l
    in PairU w u , PairU w v
     , ( lp-●-padR¬ {l} {s} {loc} {w} {u} {v} ¬d (no-ᵍ-self w)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {w} {v}))
                     (sym (flat-PairU-len {l} {s} {loc} {w} {u}))
                     (+-monoʳ-< (length (proj₁ (flat {l} w))) h))

-- Purpose: the residual shape at ● for LongPair: left heads that are
--   DIFFERENT trees, not related, and not longer (the longer side v₁
--   has length ≥ u₁), paired with the exact mixed length deficit
--   between the right components (u = the LONGER first component).
--   The tree non-equality is extra content the ShortPair residual does
--   NOT carry: for a non-derivation, the ABSENCE of seq₂ matters, and
--   that absence is a fact about TREES, not lengths.
-- Used by: descendLP-●, lp-●-←resid, longResid→crossSS.
LongResid● : (l s : RE) → Set
LongResid● l s = Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ]
  ( ¬ ( l ⊢ u₁ >ᵍ v₁ )
  × ¬ ( u₁ ≡ v₁ )
  × length (proj₁ (flat {l} u₁)) Nat.≤ length (proj₁ (flat {l} v₁))
  × ( Σ[ v₂ ∈ U s ] Σ[ u₂ ∈ U s ]
      ( length (proj₁ (flat {l} v₁)) Nat.+ length (proj₁ (flat {s} v₂))
        Nat.< length (proj₁ (flat {l} u₁)) Nat.+ length (proj₁ (flat {s} u₂)) ) ) )

-- helper: non-derivability from the record's two negative facts.
lp-●-nonder : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ¬ ( l ⊢ u₁ >ᵍ v₁ ) → ¬ ( u₁ ≡ v₁ )
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
lp-●-nonder {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬d₁ ¬e d
  with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d
... | inj₁ d₁ = ¬d₁ d₁
... | inj₂ (e , d₂) = ¬e e

-- Purpose: the residual is SOUND: rebuilds a LongPair at ● (the exact
--   mixed inequality, not just its cancelled shadow — the coupling of
--   the two factors is real).
-- Used by: the starful decision procedure (soundness of the ⊎).
lp-●-←resid : ∀ { l s : RE } { loc : ℕ }
  → LongResid● l s → LongPair ( l ● s ` loc )
lp-●-←resid {l} {s} {loc} ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
  = PairU u₁ u₂ , PairU v₁ v₂
    , ( lp-●-nonder {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬d₁ ¬e
      , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
                    (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂})) hraw)

-- helper: EQUAL left heads: the seq₂ shape fires exactly when the
--   right pair is related, so the non-derivation transfers to the
--   right pair, and the equal left lengths cancel — LongPair s.
descLP-●-eqheads : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → u₁ ≡ v₁
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
  → length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
  → LongPair s
descLP-●-eqheads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e ¬d h
  = u₂ , v₂
    , ( ( λ d₂ → ¬d (GreedyOrder.sub
            (GreedyOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e d₂)) )
      , +-cancelˡ-< (length (proj₁ (flat {l} v₁)))
          (length (proj₁ (flat {s} v₂))) (length (proj₁ (flat {s} u₂)))
          (subst₂ _<_ refl
             (cong₂ _+_ (cong (λ t → length (proj₁ (flat {l} t))) e) refl)
             (subst₂ _<_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                         (flat-PairU-len {l} {s} {loc} {u₁} {u₂}) h)) )

-- helper: packages the residual from the ≤ evidence (the two
--   non-descending trichotomy branches differ only here).
descLP-●-resid : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
  → length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
  → ¬ ( u₁ ≡ v₁ )
  → length (proj₁ (flat {l} u₁)) Nat.≤ length (proj₁ (flat {l} v₁))
  → LongPair l ⊎ ( LongPair s ⊎ LongResid● l s )
descLP-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬d h ¬e le
  = inj₂ (inj₂ ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) ) )
  where
  ¬d₁ = λ d₁ → ¬d (GreedyOrder.sub
            (GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁))
  hraw = subst₂ _<_ (flat-PairU-len {l} {s} {loc} {v₁} {v₂})
                     (flat-PairU-len {l} {s} {loc} {u₁} {u₂}) h

-- helper: different left heads (seq₂ impossible): long/short left
--   heads descend to l; otherwise the deficit lives in the residual.
descLP-●-neq : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ¬ ( u₁ ≡ v₁ )
  → ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
  → length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
  → LongPair l ⊎ ( LongPair s ⊎ LongResid● l s )
descLP-●-neq {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬e ¬d h with tri (length (proj₁ (flat {l} v₁))) (length (proj₁ (flat {l} u₁)))
... | inj₁ lt
    = inj₁ ( u₁ , v₁
      , ( λ d₁ → ¬d (GreedyOrder.sub
               (GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁)))
        , lt )
... | inj₂ (inj₁ eq)
    = descLP-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬d h ¬e
        (subst (λ z → length (proj₁ (flat {l} u₁)) Nat.≤ z) (sym eq) ≤-refl)
... | inj₂ (inj₂ lt)
    = descLP-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬d h ¬e (<⇒≤ lt)

-- Purpose: the partial descent at ● for LongPair: equal left TREES
--   (the seq₂ shape, recognized by tree-≟ — there is no derivation to
--   invert) descend to s; different heads that are already ordered by
--   length descend to l; everything else is the residual LongResid●.
-- Used by: §5 checks, the starful decision procedure.
descendLP-● : ∀ { l s : RE } { loc : ℕ }
  → LongPair ( l ● s ` loc )
  → LongPair l ⊎ ( LongPair s ⊎ LongResid● l s )
descendLP-● {l} {s} {loc} (u , v , ¬d , h) with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = descLP-pair ¬d h
  where
  descLP-pair : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
    → length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
        Nat.< length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
    → LongPair l ⊎ ( LongPair s ⊎ LongResid● l s )
  descLP-pair ¬d h with tree-≟ {l} u₁ v₁
  ... | yes e = inj₂ (inj₁
              (descLP-●-eqheads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e ¬d h))
  ... | no ¬e = descLP-●-neq {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬e ¬d h

-- Purpose: the LongPair residual also always contains a plain
--   CrossShort s s witness in its right factor.
-- Used by: descendLP-●-narrow.
longResid→crossSS : ∀ { l s : RE } → LongResid● l s → CrossShort s s
longResid→crossSS {l} {s} ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
  = v₂ , u₂ , +-cancelˡ-< (length (proj₁ (flat {l} v₁)))
      (length (proj₁ (flat {s} v₂))) (length (proj₁ (flat {s} u₂)))
      (≤-trans hraw (+-mono-≤ le ≤-refl))

-- Purpose: the NARROW case for LongPair at ● (mirror of
--   descend-●-narrow): a right subterm with no length variation
--   forces every LongPair witness to descend into a subterm.
-- Used by: the starful decision procedure.
descendLP-●-narrow : ∀ { l s : RE } { loc : ℕ }
  → ¬ CrossShort s s
  → LongPair ( l ● s ` loc )
  → LongPair l ⊎ LongPair s
descendLP-●-narrow {l} {s} {loc} ¬cs w with descendLP-● {l} {s} {loc} w
... | inj₁ lpˡ = inj₁ lpˡ
... | inj₂ (inj₁ lpʳ) = inj₂ lpʳ
... | inj₂ (inj₂ tl) = ⊥-elim (¬cs (longResid→crossSS tl))
```

## 5. Checks: the counterexample and the decider's answers

```agda
-- the (a + a) body: clean (no ShortPair; 4 rigid cases).
a2 : RE
a2 = ( $ 'a' ` 1 ) + ( $ 'a' ` 2 ) ` 3
















-- ===== LongPair-side checks at ● =====

-- a real LongPair at a2 ● mb2: the heads (RightU a, LeftU a) are
-- UNRELATED (no choice-rl) and equal-length; the deficit 2 < 3 is
-- carried by (L-★, R-★) in mb2 — and no self-derivation of the letter
-- would be needed since the heads are different trees:

-- (all constructors below are fully pinned: the `a2` defined name does
--  not unfold for pattern unification, so index inference must not be
--  left to the checker)
A1 : RE
A1 = $ 'a' ` 1
A2 : RE
A2 = $ 'a' ` 2






-- the EQUAL-heads branch, seen working: pad a real sum-node LongPair
-- on the left by a bare letter — tree-≟ answers YES and the descent
-- finds the LongPair IN the right subterm (inner = first disjunct):
lb : RE
lb = $ 'b' ` 99




```

## 7. The starful witness search (`dec-Iso★`)

The layers assembled so far decide the two bounded-witness predicates
top-down EXCEPT at the two open residuals (the left factors of
`ShortResid●`/`LongResid●`). The RP/NRP and DNP search APIs are defined
in `Nrp` and `Dnp`; the surrounding decomposition is the honest shape of
the current decision procedure: it CONSTRUCTS a `ShortPair` or `LongPair`
witness whenever the decompositions plus the regex-computed data of
StarBound (`bounds`, `minTree`, `bigTree`) supply one — stars included —
and answers `nothing` only at the open residual questions. `dec-Iso★ r`
is `false` exactly when the search constructed a witness (r is NOT
robust); at the nodes where every step is COMPLETE (ε, $, `+`, a star
once the body questions are answered, and the ● dead branches) `true` is
a sound verdict.



```agda
-- helper: the length of a singleton forest (used by the star lifts).
len-single : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } (w : U m)
  → length (proj₁ (flat (ListU {m} {nε} {loc} (w ∷ []))))
      ≡ length (proj₁ (flat {m} w))
len-single {m} {nε} {loc} w
  = trans (len-ListU {m} {nε} {loc} (w ∷ []))
          (+-identityʳ (length (proj₁ (flat {m} w))))

-- helper: lift a body ShortPair through the star (star-head, single
--   copies).
sp-★-←ˡ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ShortPair m → ShortPair ( m * nε ` loc )
sp-★-←ˡ {m} {nε} {loc} ( u , ( v , ( d , h ) ) )
  = ListU {m} {nε} {loc} (u ∷ []) , ( ListU {m} {nε} {loc} (v ∷ [])
    , ( GreedyOrder.sub
          (GreedyOrder.star-head {m} {loc} {nε} {u} {v} {[]} {[]} d)
      , subst₂ _<_ (sym (len-single {m} {nε} {loc} u))
                   (sym (len-single {m} {nε} {loc} v)) h ) ) 

-- helper: no star derivation has empty forests on BOTH sides (the
--   star-tail premise at single-copy liftings).
no-ᵍ-nil-nil : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} []
        >ᵍ ListU {m} {nε} {loc} [] )
no-ᵍ-nil-nil (GreedyOrder.sub ())

-- helper: lift a body LongPair through the star (single copies are
--   never related: star-head dies on the body non-derivation,
--   star-tail on its empty-tails premise).
lp-★-←ˡ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → LongPair m → LongPair ( m * nε ` loc )
lp-★-←ˡ {m} {nε} {loc} ( u , ( v , ( ¬d , h ) ) )
  = ListU {m} {nε} {loc} (u ∷ []) , ( ListU {m} {nε} {loc} (v ∷ [])
    , ( ¬der-pair , subst₂ _<_ (sym (len-single {m} {nε} {loc} v))
            (sym (len-single {m} {nε} {loc} u)) h ) ) 
  where
  ¬der-pair : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (u ∷ [])
                  >ᵍ ListU {m} {nε} {loc} (v ∷ []) )
  ¬der-pair d₊ with inv-★-der {m} {nε} {loc} {u} {v} {[]} {[]} d₊
  ... | inj₁ d₀ = ¬d d₀
  ... | inj₂ ( e , d₂ ) = no-ᵍ-nil-nil d₂

-- Purpose: THE RIGHT LEG of the ● ShortPair analysis: a seq₁ head
--   pair taken from an NRP witness of the LEFT subterm. The derived
--   (left-derived) pair must be the SHORTER component pair at ● —
--   but NRP says the left winner u is NOT shorter (|v| ≤ |u|), so
--   the strict inequality can only come from the RIGHT components:
--   |u| + |u₂| < |v| + |v₂|. The unbounded case puts a bigTree in
--   the second component (any fixed u₂ works); the bounded case
--   tests the achieved extremes (min on the winner side, max on the
--   loser side) and answers nothing when even those fail to witness
--   it (the open difference-set question).
-- Used by: sp-go at ●.
sp-●-right : ∀ { l s : RE } { loc : ℕ }
  → Maybe (NRP l) → Maybe (ShortPair ( l ● s ` loc ))
sp-●-right nothing = nothing
sp-●-right {l} {s} {loc} (just ( u , ( v , ( d , le ) ) ) ) with bounds s
... | inj₁ us
    = let w = anyTree s
          sum = length (proj₁ (flat {l} u)) Nat.+ length (proj₁ (flat {s} w))
          big , b≥ = bigTree s us sum
      in just ( PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v big
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {big} d)
          , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
              (sym (flat-PairU-len {l} {s} {loc} {v} {big}))
              (≤-trans b≥ (m≤n+m (length (proj₁ (flat {s} big)))
                                  (length (proj₁ (flat {l} v))))) ) ) )
... | inj₂ ( j , ( vbig , ( mj , ev ) ) )
    with minTree s
...   | i , ( vmin , ( mi , ei ) )
      with tri (length (proj₁ (flat {l} u)) Nat.+ i)
               (length (proj₁ (flat {l} v)) Nat.+ j)
...     | inj₁ lt
        = just ( PairU {l} {s} {loc} u vmin , ( PairU {l} {s} {loc} v vbig
            , ( GreedyOrder.sub
                  (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {vmin} {vbig} d)
              , subst₂ _<_
                  (trans (sym (cong₂ _+_ refl ei))
                         (sym (flat-PairU-len {l} {s} {loc} {u} {vmin})))
                  (trans (sym (cong₂ _+_ refl ev))
                         (sym (flat-PairU-len {l} {s} {loc} {v} {vbig})))
                  lt ) ) )
...     | inj₂ _ = nothing


-- Purpose: the ShortPair search. COMPLETE at ε, $ (no related pairs),
--   + (exact decomposition §2 + crossShort? §3); at ● complete given
--   the sub-searches UNLESS the residual fallback says nothing; at ★
--   complete given (sp-go m, nrp-go m) both refuted (short-★-normalize:
--   body branch or NormShort — and NormShort needs exactly NRP
--   fuel, realized by sp-★-←nrp in Nrp).
-- Used by: find-witness-go.
sp-go : (r : RE) → Maybe (ShortPair r)
sp-go ε = nothing
sp-go ( $ c ` loc ) = nothing
sp-go ( l + s ` loc ) with sp-go l
... | just w = just (sp-+←ˡ {l} {s} {loc} w)
... | nothing with sp-go s
...   | just w = just (sp-+←ʳ {l} {s} {loc} w)
...   | nothing with crossShort? {l} {s}
...     | yes cx = just (sp-+←× {l} {s} {loc} cx)
...     | no ¬cx = nothing
sp-go ( l ● s ` loc ) with sp-go l
... | just w = just (sp-●-←ˡ {l} {s} {loc} w)
... | nothing with sp-go s
...   | just w = just (sp-●-←ʳ {l} {s} {loc} w)
...   | nothing = sp-●-right {l} {s} {loc} (nrp-go l)
sp-go ( m * nε ` loc ) with sp-go m
... | just w = just (sp-★-←ˡ {m} {nε} {loc} w)
... | nothing with nrp-go m
...   | just n = just (sp-★-←nrp {m} {nε} {loc} n)
...   | nothing = nothing
```

```agda
-- helper: the ● LongPair residual leg: a seq₁ head pair from a DNP
--   witness of the left subterm, the strict length shortfall carried
--   by the RIGHT components (unbounded: bigTree vs anyTree; bounded:
--   the strict extremes test, else nothing). Non-derivability at once
--   kills seq₁ (left non-derivation) AND seq₂ (tree non-equality):
--   lp-●-nonder.
-- Used by: lp-go at ●.
lp-●-right : ∀ { l s : RE } { loc : ℕ }
  → Maybe (DNP l) → Maybe (LongPair ( l ● s ` loc ))
lp-●-right nothing = nothing
lp-●-right {l} {s} {loc} (just ( u , ( v , ( ¬e , ¬d ) ) ) )
  with bounds s
... | inj₁ us
    = let w = anyTree s
          sum = length (proj₁ (flat {l} v)) Nat.+ length (proj₁ (flat {s} w))
          big , b≥ = bigTree s us sum
      in just ( PairU {l} {s} {loc} u big , ( PairU {l} {s} {loc} v w
        , ( lp-●-nonder {l} {s} {loc} {u} {v} {big} {w} ¬d ¬e
          , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
              (sym (flat-PairU-len {l} {s} {loc} {u} {big}))
              (≤-trans b≥ (m≤n+m (length (proj₁ (flat {s} big)))
                                  (length (proj₁ (flat {l} u))))) ) ) ) 
... | inj₂ ( j , ( vbig , ( mj , ev ) ) )
    with minTree s
...   | i , ( vmin , ( mi , ei ) )
      with tri (length (proj₁ (flat {l} v)) Nat.+ i)
               (length (proj₁ (flat {l} u)) Nat.+ j)
...     | inj₁ lt
        = just ( PairU {l} {s} {loc} u vbig , ( PairU {l} {s} {loc} v vmin
            , ( lp-●-nonder {l} {s} {loc} {u} {v} {vbig} {vmin} ¬d ¬e
              , subst₂ _<_
                  (trans (sym (cong₂ _+_ refl ei))
                         (sym (flat-PairU-len {l} {s} {loc} {v} {vmin})))
                  (trans (sym (cong₂ _+_ refl ev))
                         (sym (flat-PairU-len {l} {s} {loc} {u} {vbig})))
                  lt ) ) ) 
...     | inj₂ _ = nothing

-- Purpose: the LongPair search. COMPLETE at ε, $, + (exact §2 +
--   crossShort?); at ● complete given the sub-searches unless the
--   residual fallback says nothing; at ★ complete given (lp-go m, dnp-go m)
--   both refuted (long-★-normalize StarBound §7: body branch —
--   lp-★-←ˡ goes back; NormLong branch — needs exactly DNP fuel,
--   realized by lp-★-←dnp there).
-- Used by: find-witness-go.
lp-go : (r : RE) → Maybe (LongPair r)
lp-go ε = nothing
lp-go ( $ c ` loc ) = nothing
lp-go ( l + s ` loc ) with lp-go l
... | just w = just (lp-+←ˡ {l} {s} {loc} w)
... | nothing with lp-go s
...   | just w = just (lp-+←ʳ {l} {s} {loc} w)
...   | nothing with crossShort? {l} {s}
...     | yes cx = just (lp-+←× {l} {s} {loc} cx)
...     | no ¬cx = nothing
lp-go ( l ● s ` loc ) with lp-go l
... | just w = just (lp-●-←ˡ {l} {s} {loc} w)
... | nothing with lp-go s
...   | just w = just (lp-●-←ʳ {l} {s} {loc} w)
...   | nothing = lp-●-right {l} {s} {loc} (dnp-go l)
lp-go ( m * nε ` loc ) with lp-go m
... | just w = just (lp-★-←ˡ {m} {nε} {loc} w)
... | nothing with dnp-go m
...   | just dn = just (lp-★-←dnp {m} {nε} {loc} dn)
...   | nothing = nothing
```

```agda
-- Purpose: the assembled search: a witness of either kind, or nothing
--   (only at the open residual questions).
-- Used by: dec-Iso★, the §7 checks.
find-witness-go : (r : RE) → Maybe (ShortPair r ⊎ LongPair r)
find-witness-go r with sp-go r
... | just w = just (inj₁ w)
... | nothing with lp-go r
...   | just w = just (inj₂ w)
...   | nothing = nothing

-- Purpose: the observable verdict: false = a witness was CONSTRUCTED
--   (r is not robust). true = no witness found — sound as a
--   robustness verdict only where every step above is COMPLETE (§7
--   prose); a bare star over a clean body is such a regex.
-- Used by: the §7 checks.
dec-Iso★ : (r : RE) → Bool
dec-Iso★ r with find-witness-go r
... | just _ = false
... | nothing = true
```

```agda
-- ===== §7 checks: the starful searches on the example data =====

-- a bare letter and its star:
a1 : RE
a1 = $ 'a' ` 101







```

## 8. Status

Closed here: the `+` node — `ShortPair`/`LongPair` at a sum are
EXACTLY (descend ⊎ cross), and the cross is decidable from regex
arithmetic (achieved min/max/unbounded), so the `+` case of the search
adds no new search. Also closed here at `●`: the full
lending/descending/reconstructing diagram for BOTH halves
(`sp-●-lift*`, `lp-●-lift*`, `descend-●`, `descendLP-●`,
`sp-●-←resid`, `lp-●-←resid`), the narrow lemmas — when
`crossShort? {s} {s}` says no two trees of `s` have ordered lengths,
every `●`-witness of either kind descends into a subterm — and now the
FORWARD construction of the residuals (`sp-●-right`, `lp-●-right`)
from `NRP`/`DNP` pair data, whenever the bounds data witnesses the
mixed inequality (unbounded right side via `bigTree`, or `min < max`
at the achieved extremes).

Closed in §7 (with StarBound): the `★` node of the search is
COMPLETE given the body questions — `short-★-normalize` /
`long-★-normalize` (StarBound §4, §7) put every star witness into the
descend-or-normal-form alternative, and the normal forms are exactly
realized by `Nrp` and `Dnp` (`sp-★-←nrp` from `NRP`, `lp-★-←dnp` from
`DNP`; `nrp-go` never fails at a star because `star-cons-nil` is
unguarded). The §7 checks confirm the constructions on data:
`dec-Iso★ (mb2 ● a★) ≡ false` and `dec-Iso★ (a2 ● a★) ≡ false`
compute by `refl`, and the clean `dec-Iso★ a★ ≡ true` sits entirely
inside complete nodes.

Open (one question, same shape on both sides): inhabiting the
residuals at `●` WITHOUT the bounds witnesses. Given no subterm
witness, an `NRP`/`DNP` head pair at `l`, and a BOUNDED `s` whose
extreme test fails, does some pair `(u₂ , v₂)` at `s` still satisfy
the mixed inequality? That is the per-subterm difference-set problem
of IsoCheck §5 (item 3); `sp-go`, `lp-go`, `nrp-go` answer `nothing` there,
so a `true` from `dec-Iso★` is a sound robustness verdict only when
no such `●` node was reached. The `a2 ● mb2` witnesses on both sides
(`sp-●-a2mb2`, `lp-●-a2mb2`) show the residual is genuinely
reachable, not an artifact. One slice of the FUEL half of that
question is answered in `cgp.robust.greedyposix.SumCompose` §6.4: the
leg `sp-●-right` re-run with the min-gap status of the left as fuel
(`minNrp-go`/`sp-●-right-min`) — its bounds test is monotone in the
fuel's gap, so at a KNOWN left status the published minimum pair is
the best possible fuel and the leg misses no witness through a
first-found pair of a larger gap. `nrp-go`, `sp-go` and `lp-go` themselves
still answer with their structural searches.
