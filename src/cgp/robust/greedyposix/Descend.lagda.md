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
re-constructions of the residuals (`TopShort-●→`, `TopLong-●→`), and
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
`bigTree`, the `NRP`/`DNP` builders of StarBound §9) supply one —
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

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck using (ShortPair; LongPair; tri; no-ᵍ-rl)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( minTree; bounds; bigTree; anyTree; Unbounded
        ; len-MaxLen; len-MinLen; which-⊎; tree-≟; len-ListU
        ; inv-★-der; NRP; sp-★-nrp; DNP; lp-★-dnp; dnp-★; ¬der-★; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; mb2; b2b; L-★; R-★; ¬1<1 ; no-sp-mb2; star-★-mb2 )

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
-- Purpose: the residual shape at ● for ShortPair: a related left head
--   pair that is NOT short itself (the winner v₁ is at least as long),
--   PAIRED with a strict length deficit between the right components
--   carried as the exact mixed inequality (the seq₁ right components
--   are unconstrained by the rules, so this is the precise remainder).
-- Used by: descend-● (third disjunct), TopShort-●→, topShort→crossSS.
TopShort● : (l s : RE) → Set
TopShort● l s = Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ]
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
  → ShortPair l ⊎ ( ShortPair s ⊎ TopShort● l s )
desc-●-resid {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁ h′ le
  = inj₂ (inj₂ ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ ,
        subst₂ _<_ (flat-PairU-len {l} {s} {loc} {u₁} {u₂})
                     (flat-PairU-len {l} {s} {loc} {v₁} {v₂}) h′ ) ) ) ) ) ) )

desc-●-heads : ∀ { l s : RE } { loc : ℕ } { u₁ v₁ : U l } { u₂ v₂ : U s }
  → ( l ⊢ u₁ >ᵍ v₁ )
  → length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
      Nat.< length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
  → ShortPair l ⊎ ( ShortPair s ⊎ TopShort● l s )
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

-- Purpose: the residual is SOUND: any TopShort● record rebuilds a real
--   ShortPair at (l ● s ` loc) — the mixed inequality is exactly what
--   the witness needs (the two factors do NOT separate arithmetically,
--   which is why the record carries it verbatim).
-- Used by: the starful decision procedure (soundness of the ⊎).
TopShort-●→ : ∀ { l s : RE } { loc : ℕ }
  → TopShort● l s → ShortPair ( l ● s ` loc )
TopShort-●→ {l} {s} {loc} ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ , hraw ) ) ) ) ) )
  = PairU u₁ u₂ , PairU v₁ v₂
    , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d₁)
      , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
                    (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂})) hraw)

-- Purpose: the residual's RIGHT factor, however coupled in the record,
--   always yields a plain CrossShort s s witness (the ≤ evidence
--   cancels the left components): the right factor is therefore
--   refutable by crossShort? {s} {s}.
-- Used by: descend-●-narrow.
topShort→crossSS : ∀ { l s : RE } → TopShort● l s → CrossShort s s
topShort→crossSS {l} {s} ( u₁ , ( v₁ , ( d₁ , ( le , ( u₂ , ( v₂ , hraw ) ) ) ) ) )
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
... | inj₂ (inj₂ ts) = ⊥-elim (¬cs (topShort→crossSS ts))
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
-- helper: no tree is greedy-related to itself (via >→¬≡, the greedy
--   order relates only DISTINCT trees).
-- Used by: lp-●-liftL, lp-●-liftR.
no-ᵍ-self : ∀ { r : RE } (u : U r) → ¬ ( r ⊢ u >ᵍ u )
no-ᵍ-self u d = GreedyOrder.>→¬≡ d refl

-- helper: non-derivability of same-tree-padded pairs: seq₁ dies on the
--   left non-derivation, seq₂ on self-irreflexivity of the padding.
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

-- Purpose: LongPair lifts from either summand through ● (same padding
--   on the free side; non-derivability by the pad lemma; the deficit
--   is padded by the shared tree).
-- Used by: the starful decision procedure (soundness of the ⊎), §5.
lp-●-liftL : ∀ { l s : RE } { loc : ℕ }
  → LongPair l → LongPair ( l ● s ` loc )
lp-●-liftL {l} {s} {loc} (u , v , ¬d , h)
  = let w = anyTree s
    in PairU u w , PairU v w
     , ( lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d (no-ᵍ-self w)
       , subst₂ _<_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
                     (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                     (+-monoˡ-< (length (proj₁ (flat {s} w))) h))

lp-●-liftR : ∀ { l s : RE } { loc : ℕ }
  → LongPair s → LongPair ( l ● s ` loc )
lp-●-liftR {l} {s} {loc} (u , v , ¬d , h)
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
-- Used by: descendLP-●, TopLong-●→, topLong→crossSS.
TopLong● : (l s : RE) → Set
TopLong● l s = Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ]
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
TopLong-●→ : ∀ { l s : RE } { loc : ℕ }
  → TopLong● l s → LongPair ( l ● s ` loc )
TopLong-●→ {l} {s} {loc} ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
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
  → LongPair l ⊎ ( LongPair s ⊎ TopLong● l s )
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
  → LongPair l ⊎ ( LongPair s ⊎ TopLong● l s )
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
--   length descend to l; everything else is the residual TopLong●.
-- Used by: §5 checks, the starful decision procedure.
descendLP-● : ∀ { l s : RE } { loc : ℕ }
  → LongPair ( l ● s ` loc )
  → LongPair l ⊎ ( LongPair s ⊎ TopLong● l s )
descendLP-● {l} {s} {loc} (u , v , ¬d , h) with u | v
... | PairU u₁ u₂ | PairU v₁ v₂ = descLP-pair ¬d h
  where
  descLP-pair : ¬ ( ( l ● s ` loc ) ⊢ PairU {l} {s} {loc} u₁ u₂ >ᵍ PairU {l} {s} {loc} v₁ v₂ )
    → length (proj₁ (flat (PairU {l} {s} {loc} v₁ v₂)))
        Nat.< length (proj₁ (flat (PairU {l} {s} {loc} u₁ u₂)))
    → LongPair l ⊎ ( LongPair s ⊎ TopLong● l s )
  descLP-pair ¬d h with tree-≟ {l} u₁ v₁
  ... | yes e = inj₂ (inj₁
              (descLP-●-eqheads {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e ¬d h))
  ... | no ¬e = descLP-●-neq {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} ¬e ¬d h

-- Purpose: the LongPair residual also always contains a plain
--   CrossShort s s witness in its right factor.
-- Used by: descendLP-●-narrow.
topLong→crossSS : ∀ { l s : RE } → TopLong● l s → CrossShort s s
topLong→crossSS {l} {s} ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , ( le , ( v₂ , ( u₂ , hraw ) ) ) ) ) ) )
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
... | inj₂ (inj₂ tl) = ⊥-elim (¬cs (topLong→crossSS tl))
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
cx-mb2b2b : CrossShort mb2 b2b
cx-mb2b2b = R-★ , ( PairU { $ 'b' ` 91 } { $ 'b' ` 92 } { 93 }
                      (LetterU 'b') (LetterU 'b')
               , s≤s (s≤s z≤n) )   -- 1 < 2

sp-+×-mb2b2b : ShortPair ( mb2 + b2b ` 97 )
sp-+×-mb2b2b = ShortPair-+←× cx-mb2b2b

sp-+→-cross : which-⊎ (ShortPair-+→ sp-+×-mb2b2b) ≡ true
sp-+→-cross = refl

-- ===== LongPair-side checks at ● =====

-- a real LongPair at a2 ● mb2: the heads (RightU a, LeftU a) are
-- UNRELATED (no choice-rl) and equal-length; the deficit 2 < 3 is
-- carried by (L-★, R-★) in mb2 — and no self-derivation of the letter
-- would be needed since the heads are different trees:
RightU≢LeftU : ∀ { l s : RE } { loc : ℕ } { u : U s } { v : U l }
  → ¬ ( RightU {l} {s} {loc} u ≡ LeftU {l} {s} {loc} v )
RightU≢LeftU ()

-- (all constructors below are fully pinned: the `a2` defined name does
--  not unfold for pattern unification, so index inference must not be
--  left to the checker)
A1 : RE
A1 = $ 'a' ` 1
A2 : RE
A2 = $ 'a' ` 2
R-a2 : U a2
R-a2 = RightU {A1} {A2} {3} (LetterU 'a')
L-a2 : U a2
L-a2 = LeftU {A1} {A2} {3} (LetterU 'a')

derLP→⊥ : ( ( a2 ⊢ R-a2 >ᵍ L-a2 )
          ⊎ ( ( R-a2 ≡ L-a2 ) × ( mb2 ⊢ L-★ >ᵍ R-★ ) ) )
          → ⊥
derLP→⊥ (inj₁ d₁) = no-ᵍ-+RL {A1} {A2} {3} {LetterU 'a'} {LetterU 'a'} d₁
derLP→⊥ (inj₂ (e , d₂)) = RightU≢LeftU {A1} {A2} {3} {LetterU 'a'} {LetterU 'a'} e

lp-●-a2mb2 : LongPair ( a2 ● mb2 ` 98 )
lp-●-a2mb2 = PairU {a2} {mb2} {98} R-a2 L-★
           , PairU {a2} {mb2} {98} L-a2 R-★
           , ( ( λ d → derLP→⊥ (inv-●-der {a2} {mb2} {98}
                        {R-a2} {L-a2} {L-★} {R-★} d) )
             , s≤s (s≤s (s≤s z≤n)) )     -- 2 < 3, by computation

-- the LongPair descent computes to the RESIDUAL: tree-≟ answers NO on
-- the heads, tri answers EQUAL, and the witness is neither a LongPair
-- a2 (no-ᵍ-+RL pairs there are all equal-length) nor a LongPair mb2
-- (no-lp-mb2 in StarBound):
descendLP-●-a2mb2 : which-⊎ (descendLP-● lp-●-a2mb2) ≡ true
descendLP-●-a2mb2 = refl

innerLP : (r : LongPair a2 ⊎ (LongPair mb2 ⊎ TopLong● a2 mb2)) → Bool
innerLP (inj₁ _) = false
innerLP (inj₂ x) = which-⊎ x

descendLP-●-a2mb2-inner : innerLP (descendLP-● lp-●-a2mb2) ≡ true
descendLP-●-a2mb2-inner = refl

-- the EQUAL-heads branch, seen working: pad a real sum-node LongPair
-- on the left by a bare letter — tree-≟ answers YES and the descent
-- finds the LongPair IN the right subterm (inner = first disjunct):
lb : RE
lb = $ 'b' ` 99

lp-+×-mb2b2b : LongPair ( mb2 + b2b ` 97 )
lp-+×-mb2b2b = LongPair-+←× cx-mb2b2b

innerLP-2 : (r : LongPair lb ⊎ (LongPair ( mb2 + b2b ` 97 )
            ⊎ TopLong● lb ( mb2 + b2b ` 97 ))) → Bool
innerLP-2 (inj₁ _) = false
innerLP-2 (inj₂ x) = which-⊎ x

descendLP-●-lps : innerLP-2 (descendLP-● {lb} { mb2 + b2b ` 97 } {100}
    (lp-●-liftR {lb} { mb2 + b2b ` 97 } {100} lp-+×-mb2b2b)) ≡ false
descendLP-●-lps = refl

-- narrowness is decidable and real: a2 has NO two trees with ordered
-- lengths (all lengths are 1), so descend-●-narrow / descendLP-●-narrow
-- both apply at any right factor of shape a2 (e.g. (a2 ● a2)):
cross-a2a2 : which-Dec (crossShort? {a2} {a2}) ≡ false
cross-a2a2 = refl
```

## 7. The starful witness search (`dec-Iso★`)

The layers assembled so far decide the two bounded-witness predicates
top-down EXCEPT at the two open residuals (the left factors of
`TopShort●`/`TopLong●`). The search below is the honest shape of the
current decision procedure: it CONSTRUCTS a `ShortPair` or `LongPair`
witness whenever the decompositions plus the regex-computed data of
StarBound (`bounds`, `minTree`, `bigTree`, the `NRP`/`DNP` builders of
StarBound §9) supply one — stars included — and answers `nothing` only
at the open residual questions. `dec-Iso★ r` is `false` exactly when
the search constructed a witness (r is NOT robust); at the nodes where
every step is COMPLETE (ε, $, `+`, a star once the body questions are
answered, and the ● dead branches) `true` is a sound verdict.

```agda
-- Purpose: a related PAIR at r (any lengths). Its non-existence kills
--   the seq₁/seq₂ branches of the ● analysis outright, and unlike the
--   length-constrained variants it is FULLY decidable.
-- Used by: nrp-●? (the dead branch).
RP : RE → Set
RP r = Σ[ u ∈ U r ] Σ[ v ∈ U r ] ( r ⊢ u >ᵍ v )

no-RP-ε : (u v : U ε) → ¬ ( ε ⊢ u >ᵍ v )
no-RP-ε EmptyU EmptyU (GreedyOrder.sub ())

no-RP-$ : ∀ { c loc } (u v : U ( $ c ` loc ))
  → ¬ ( ( $ c ` loc ) ⊢ u >ᵍ v )
no-RP-$ (LetterU c) (LetterU .c) (GreedyOrder.sub ())

-- helper: the ● no-branch (the inversion of §4 feeds both hypotheses).
RP-●¬ : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP ( l ● s ` loc ) ) → ¬ RP l → ¬ RP s → ⊥
RP-●¬ {l} {s} {loc} ( u , ( v , d ) ) ¬rl ¬rs with u | v
... | PairU u₁ u₂ | PairU v₁ v₂
    with inv-●-der {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} d
...   | inj₁ d₁ = ¬rl ( u₁ , ( v₁ , d₁ ) )
...   | inj₂ ( e , d₂ ) = ¬rs ( u₂ , ( v₂ , d₂ ) )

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

-- Purpose: related-pair existence is decidable (COMPLETE at every
--   node): a sum always has one (choice-lr is unguarded); a
--   concatenation exactly when a side has one; a star always
--   (star-cons-nil relates a singleton forest to the empty forest);
--   ε and letters never (no inner rule at those indices).
-- Used by: nrp-●?.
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
```

```agda
-- helpers: NRP transport through the sum constructors (padding keeps
--   the slack; choice-ll/rr carry the derivation).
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

-- helper: the raw length fact for the unbounded cross search (the
--   achieved minimum of s loses to any bigTree of l; the subst₂
--   transport chain kept separate — it is the error-prone part).
-- Used by: nrp-+×.
nrp-×-ub : ∀ { l s : RE } { loc : ℕ } { v : U l } { u : U s } { i : ℕ }
  → suc i Nat.≤ length (proj₁ (flat {l} v))
  → length (proj₁ (flat {s} u)) ≡ i
  → length (proj₁ (flat (RightU {l} {s} {loc} u)))
      Nat.≤ length (proj₁ (flat (LeftU {l} {s} {loc} v)))
nrp-×-ub {l} {s} {loc} {v} {u} {i} v≥ eu
  = subst₂ _≤_ (trans (sym eu) (sym (flat-RightU-len {l} {s} {loc} {u})))
      (sym (flat-LeftU-len {l} {s} {loc} {v}))
      (≤-trans (n≤1+n i) v≥)

-- helper: the CROSS search at a sum node: the achieved max of l (or
--   an unbounded l — bigTree outranks any fixed minimum) against the
--   achieved minimum of s. nothing only when max l < min s, where no
--   cross pair can carry the slack (len-MinLen/len-MaxLen chain).
-- Used by: nrp? at +.
nrp-+× : ∀ { l s : RE } { loc : ℕ } → Maybe (NRP ( l + s ` loc ))
nrp-+× {l} {s} {loc} with bounds l | minTree s
... | inj₁ ul | i , ( u , ( mi , eu ) )
    = let v , v≥ = bigTree l ul i
      in just ( LeftU v , ( RightU u , ( GreedyOrder.sub
                (GreedyOrder.choice-lr {l} {s} {loc} {v} {u})
              , nrp-×-ub {l} {s} {loc} v≥ eu ) ) ) 
... | inj₂ ( i , ( u , ( mi , eu ) ) ) | j , ( v , ( mj , ev ) )
    with tri i j
...   | inj₁ lt = nothing                        -- max l < min s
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

-- helper: the ● case of the NRP search: a slack-carrying pair on the
--   left extends by seq₁ with equal padding; on the right by seq₂. If
--   neither: a merely RELATED left pair still extends through seq₁ as
--   soon as the right side is UNBOUNDED (bigTree outranks any fixed
--   pair of lengths). With no related left pair at all the seq₁ branch
--   is dead and the seq₂ branch needs an NRP at s (unknown ⇒ nothing).
-- Used by: nrp? at ●.
nrp-●? : ∀ { l s : RE } { loc : ℕ }
  → Maybe (NRP l) → Maybe (NRP s) → Dec (RP l)
  → Maybe (NRP ( l ● s ` loc ))
nrp-●? {l} {s} {loc} (just ( u , ( v , ( d , le ) ) ) ) _ _
  = just ( PairU {l} {s} {loc} u (anyTree s) , ( PairU {l} {s} {loc} v (anyTree s)
      , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v}
                             {anyTree s} {anyTree s} d)
        , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {anyTree s}))
                     (sym (flat-PairU-len {l} {s} {loc} {u} {anyTree s}))
                     (+-mono-≤ le ≤-refl) ) ) )
nrp-●? {l} {s} {loc} nothing (just ( u , ( v , ( d , le ) ) ) ) _
  = just ( PairU {l} {s} {loc} (anyTree l) u , ( PairU {l} {s} {loc} (anyTree l) v
      , ( GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
              {anyTree l} {anyTree l} {u} {v} refl d)
        , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {anyTree l} {v}))
                     (sym (flat-PairU-len {l} {s} {loc} {anyTree l} {u}))
                     (+-mono-≤ ≤-refl le) ) ) )
nrp-●? {l} {s} {loc} nothing nothing (no ¬rl) = nothing
nrp-●? {l} {s} {loc} nothing nothing (yes ( u , ( v , d ) )) with bounds s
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
```

```agda
-- Purpose: the search for a related pair carrying a length slack
--   (NRP: the fuel of sp-★-nrp and of the ● ShortPair residual).
--   COMPLETE at ε, $, + and ★ (stars always succeed: star-cons-nil
--   relates a singleton forest to the empty forest, which carries any
--   slack); partial at ● exactly as in nrp-●?.
-- Used by: sp?, the ● residual legs.
nrp? : (r : RE) → Maybe (NRP r)
nrp? ε = nothing
nrp? ( $ c ` loc ) = nothing
nrp? ( l + s ` loc ) with nrp? l
... | just w = just (nrp-+ˡ {l} {s} {loc} w)
... | nothing with nrp? s
...   | just w = just (nrp-+ʳ {l} {s} {loc} w)
...   | nothing = nrp-+× {l} {s} {loc}
nrp? ( l ● s ` loc ) = nrp-●? {l} {s} {loc} (nrp? l) (nrp? s) (rp? l)
nrp? ( m * nε ` loc )
  = just ( ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , ( GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]})
      , z≤n ) ) )

-- helpers: DNP through the constructors (the ● legs reuse the pad
--   lemmas of §4; the star leg inverts via ¬der-★ and ParseTree
--   injectivity).
dnp-+ : ∀ { l s : RE } { loc : ℕ } → DNP ( l + s ` loc )
dnp-+ {l} {s} {loc}
  = RightU (anyTree s) , ( LeftU (anyTree l) , ( ( λ e →
        RightU≢LeftU {l} {s} {loc} {anyTree s} {anyTree l} e )
      , no-ᵍ-rl {l} {s} {loc} {anyTree l} {anyTree s} ) )

dnp-●? : ∀ { l s : RE } { loc : ℕ }
  → Maybe (DNP l) → Maybe (DNP s) → Maybe (DNP ( l ● s ` loc ))
dnp-●? {l} {s} {loc} (just ( u , ( v , ( ¬e , ¬d ) ) ) ) _
  = let w = anyTree s
    in just ( PairU {l} {s} {loc} u w , ( PairU {l} {s} {loc} v w
      , ( ( λ eq → ¬e (proj₁ (ParseTree.inv-pairU {l} {s} {loc} u w v w eq)) )
      , lp-●-padL¬ {l} {s} {loc} {u} {v} {w} ¬d (no-ᵍ-self w) ) ) )
dnp-●? {l} {s} {loc} nothing (just ( u , ( v , ( ¬e , ¬d ) ) ) )
  = let w = anyTree l
    in just ( PairU {l} {s} {loc} w u , ( PairU {l} {s} {loc} w v
      , ( ( λ eq → ¬e (proj₂ (ParseTree.inv-pairU {l} {s} {loc} w u w v eq)) )
      , lp-●-padR¬ {l} {s} {loc} {w} {u} {v} ¬d (no-ᵍ-self w) ) ) )
dnp-●? nothing nothing = nothing

dnp-★? : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → Maybe (DNP m) → Maybe (DNP ( m * nε ` loc ))
dnp-★? {m} {nε} {loc} (just ( u , ( v , ( ¬e , ¬d ) ) ) )
  = just ( ListU {m} {nε} {loc} (u ∷ []) , ( ListU {m} {nε} {loc} (v ∷ [])
      , ( ( λ eq → ¬e (proj₁ (ParseTree.inv-listU {m} {nε} {loc} u [] v [] eq)) )
      , ¬der-★ {m} {nε} {loc} {u} {v} {[]} ¬d ¬e ) ) )
dnp-★? {m} {nε} {loc} nothing = just (dnp-★ {m} {nε} {loc})

-- Purpose: the search for two DISTINCT UNRELATED trees (DNP: the fuel
--   of lp-★-dnp and of the ● LongPair residual). COMPLETE at ε, $, +
--   (a sum always has one: summand-side trees are distinct
--   constructors, unrelated by no-ᵍ-rl) and ● (exactly when a side
--   has one: same-tree padding on the free side is sound by the §4
--   pad lemmas, and ParseTree injectivity inverts any counterexample);
--   at ★ ALWAYS: the body pair when one exists, else the repetition
--   pair dnp-★ of StarBound §9 (a forest and its own head repeated).
-- Used by: lp?.
dnp? : (r : RE) → Maybe (DNP r)
dnp? ε = nothing
dnp? ( $ c ` loc ) = nothing
dnp? ( l + s ` loc ) = just (dnp-+ {l} {s} {loc})
dnp? ( l ● s ` loc ) = dnp-●? {l} {s} {loc} (dnp? l) (dnp? s)
dnp? ( m * nε ` loc ) = dnp-★? {m} {nε} {loc} (dnp? m)
```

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
sp-★-lift : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ShortPair m → ShortPair ( m * nε ` loc )
sp-★-lift {m} {nε} {loc} ( u , ( v , ( d , h ) ) )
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
lp-★-lift : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → LongPair m → LongPair ( m * nε ` loc )
lp-★-lift {m} {nε} {loc} ( u , ( v , ( ¬d , h ) ) )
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
-- Used by: sp? at ●.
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
--   complete given (sp? m, nrp? m) both refuted (short-★-normalize:
--   body branch or NormShort — and NormShort needs exactly NRP
--   fuel, realized by sp-★-nrp in StarBound §9).
-- Used by: find-witness?.
sp? : (r : RE) → Maybe (ShortPair r)
sp? ε = nothing
sp? ( $ c ` loc ) = nothing
sp? ( l + s ` loc ) with sp? l
... | just w = just (ShortPair-+←ˡ {l} {s} {loc} w)
... | nothing with sp? s
...   | just w = just (ShortPair-+←ʳ {l} {s} {loc} w)
...   | nothing with crossShort? {l} {s}
...     | yes cx = just (ShortPair-+←× {l} {s} {loc} cx)
...     | no ¬cx = nothing
sp? ( l ● s ` loc ) with sp? l
... | just w = just (sp-●-liftL {l} {s} {loc} w)
... | nothing with sp? s
...   | just w = just (sp-●-liftR {l} {s} {loc} w)
...   | nothing = sp-●-right {l} {s} {loc} (nrp? l)
sp? ( m * nε ` loc ) with sp? m
... | just w = just (sp-★-lift {m} {nε} {loc} w)
... | nothing with nrp? m
...   | just n = just (sp-★-nrp {m} {nε} {loc} n)
...   | nothing = nothing
```

```agda
-- helper: the ● LongPair residual leg: a seq₁ head pair from a DNP
--   witness of the left subterm, the strict length shortfall carried
--   by the RIGHT components (unbounded: bigTree vs anyTree; bounded:
--   the strict extremes test, else nothing). Non-derivability at once
--   kills seq₁ (left non-derivation) AND seq₂ (tree non-equality):
--   lp-●-nonder.
-- Used by: lp? at ●.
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
--   residual fallback says nothing; at ★ complete given (lp? m, dnp? m)
--   both refuted (long-★-normalize StarBound §7: body branch —
--   lp-★-lift goes back; NormLong branch — needs exactly DNP fuel,
--   realized by lp-★-dnp there).
-- Used by: find-witness?.
lp? : (r : RE) → Maybe (LongPair r)
lp? ε = nothing
lp? ( $ c ` loc ) = nothing
lp? ( l + s ` loc ) with lp? l
... | just w = just (LongPair-+←ˡ {l} {s} {loc} w)
... | nothing with lp? s
...   | just w = just (LongPair-+←ʳ {l} {s} {loc} w)
...   | nothing with crossShort? {l} {s}
...     | yes cx = just (LongPair-+←× {l} {s} {loc} cx)
...     | no ¬cx = nothing
lp? ( l ● s ` loc ) with lp? l
... | just w = just (lp-●-liftL {l} {s} {loc} w)
... | nothing with lp? s
...   | just w = just (lp-●-liftR {l} {s} {loc} w)
...   | nothing = lp-●-right {l} {s} {loc} (dnp? l)
lp? ( m * nε ` loc ) with lp? m
... | just w = just (lp-★-lift {m} {nε} {loc} w)
... | nothing with dnp? m
...   | just dn = just (lp-★-dnp {m} {nε} {loc} dn)
...   | nothing = nothing
```

```agda
-- Purpose: the assembled search: a witness of either kind, or nothing
--   (only at the open residual questions).
-- Used by: dec-Iso★, the §7 checks.
find-witness? : (r : RE) → Maybe (ShortPair r ⊎ LongPair r)
find-witness? r with sp? r
... | just w = just (inj₁ w)
... | nothing with lp? r
...   | just w = just (inj₂ w)
...   | nothing = nothing

-- Purpose: the observable verdict: false = a witness was CONSTRUCTED
--   (r is not robust). true = no witness found — sound as a
--   robustness verdict only where every step above is COMPLETE (§7
--   prose); a bare star over a clean body is such a regex.
-- Used by: the §7 checks.
dec-Iso★ : (r : RE) → Bool
dec-Iso★ r with find-witness? r
... | just _ = false
... | nothing = true
```

```agda
-- ===== §7 checks: the starful searches on the example data =====

-- a bare letter and its star:
a1 : RE
a1 = $ 'a' ` 101

a★ : RE
a★ = a1 * ε∉$ ` 102

-- the target (mb2 ● a★): mb2 carries the NRP (L-★, R-★) (choice-lr,
-- lengths 2 > 1 — a STRICT left gap: equal padding already suffices),
-- so the RIGHT LEG constructs a real ShortPair and the verdict is
-- false:
T-mb2a★ : RE
T-mb2a★ = mb2 ● a★ ` 103

dec-Iso★-mb2a★ : dec-Iso★ T-mb2a★ ≡ false
dec-Iso★-mb2a★ = refl

-- same at (a2 ● a★): the heads are related at EQUAL length by
-- choice-lr; the strictness comes from the unbounded star side
-- (bigTree vs anyTree):
dec-Iso★-a2a★ : dec-Iso★ ( a2 ● a★ ` 104 ) ≡ false
dec-Iso★-a2a★ = refl

-- the clean side, complete verdicts: the star of a single letter has
-- no witnesses at all (no related pairs except star-cons-nil, which
-- carries every slack — but the BODY has no NRP to feed a ShortPair,
-- no distinct unrelated trees for a LongPair, and no body witness) —
-- the search decides it:
dec-Iso★-a★ : dec-Iso★ a★ ≡ true
dec-Iso★-a★ = refl

-- the sub-searches agree with the hand proofs of §5/StarBound:
nrp?-mb2 : is-just (nrp? mb2) ≡ true
nrp?-mb2 = refl

sp?-mb2 : is-just (sp? mb2) ≡ false
sp?-mb2 = refl
```

## 8. Status

Closed here: the `+` node — `ShortPair`/`LongPair` at a sum are
EXACTLY (descend ⊎ cross), and the cross is decidable from regex
arithmetic (achieved min/max/unbounded), so the `+` case of the search
adds no new search. Also closed here at `●`: the full
lending/descending/reconstructing diagram for BOTH halves
(`sp-●-lift*`, `lp-●-lift*`, `descend-●`, `descendLP-●`,
`TopShort-●→`, `TopLong-●→`), the narrow lemmas — when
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
realized by StarBound §9 (`sp-★-nrp` from `NRP`, `lp-★-dnp` from
`DNP`; `nrp?` never fails at a star because `star-cons-nil` is
unguarded). The §7 checks confirm the constructions on data:
`dec-Iso★ (mb2 ● a★) ≡ false` and `dec-Iso★ (a2 ● a★) ≡ false`
compute by `refl`, and the clean `dec-Iso★ a★ ≡ true` sits entirely
inside complete nodes.

Open (one question, same shape on both sides): inhabiting the
residuals at `●` WITHOUT the bounds witnesses. Given no subterm
witness, an `NRP`/`DNP` head pair at `l`, and a BOUNDED `s` whose
extreme test fails, does some pair `(u₂ , v₂)` at `s` still satisfy
the mixed inequality? That is the per-subterm difference-set problem
of IsoCheck §5 (item 3); `sp?`, `lp?`, `nrp?` answer `nothing` there,
so a `true` from `dec-Iso★` is a sound robustness verdict only when
no such `●` node was reached. The `a2 ● mb2` witnesses on both sides
(`sp-●-a2mb2`, `lp-●-a2mb2`) show the residual is genuinely
reachable, not an artifact. One slice of the FUEL half of that
question is answered in `cgp.robust.greedyposix.SumCompose` §6.4: the
leg `sp-●-right` re-run with the min-gap status of the left as fuel
(`minNrp?`/`sp-●-right-min`) — its bounds test is monotone in the
fuel's gap, so at a KNOWN left status the published minimum pair is
the best possible fuel and the leg misses no witness through a
first-found pair of a larger gap. `nrp?`, `sp?` and `lp?` themselves
still answer with their structural searches.
