# Iso (greedy ↔ LNE): the isonomy predicate, its pair witnesses, and the emptiness layer

## 0. What is assessed here

`Iso r` (defined below, used by `cgp.robust.greedylne.Robust`) demands the
greedy and LNE orders relate **every pair of trees of r** identically — no
word quantifier, no maximality. This module asks the same question
`cgp.robust.greedyposix.Iso` asks for the greedy/posix pair: is the failure
of `Iso` reducible to a *static*, decidable property of the regex?

The comparison with greedyposix is exact, and the answer differs in one
structural way. The two INNER rule sets here are literally identical
(`cgp.greedy.Order._⊢_>ⁱ_` and `cgp.lne.Order._⊢_>ⁱ_` carry the same eight
rules, same names, same arities). Only the top layer differs:

| | greedy | LNE |
|---|---|---|
| promotion | `sub` — ANY inner pair, no test | `be` both trees empty + inner; `bne` both non-empty + inner; `lne` non-empty winner over empty loser, NO inner premise |

So the gap is not a *length* layer (that is the posix case) but an
**emptiness layer**: a boolean test on `proj₁ (flat v) ≡ []`. Three
consequences, all formalized below:

* the two failure normal forms are emptiness-shaped (`EmptyWinPair`,
  `EmptyLosePair`) and their proofs are one inversion, not an arithmetic
  descent (no `tri`, no `ShortPair`-style length transport, no `+-mono`);
* **stars are inert** — `EmptyWinPair`/`EmptyLosePair` are refuted at a `★`
  node unconditionally (`no-ew-★`, `no-el-★`) because a star list is empty
  only as `ListU []`, which no order rule relates downward. So there is no
  analogue of the greedyposix family A (the reversed star pair), and no
  `StarBound`-style bounded-witness layer is needed at all;
* the LNE top layer is TOTAL (`lne` has no premise) and the LNE order is a
  total order on `U r` (`cgp.lne.Order.>-trichotomy`). The LNE relation is
  decidable for EVERY regex (`dec-ˡ` in `cgp.robust.greedylne.IsoCheck`),
  and `dec-ᵍ-all` decides greedy by recursion on the tree shapes, including
  star forests. Thus BOTH fixed-pair relations are decidable for every regex.

Contents:

1. `NonIso₁` / `NonIso₂` — the pair forms of failure and `NonIsoᵢ → ¬Iso`;
   the four *meta-facts* that pin the gap down: the LNE emptiness filter,
   the total `lne` rule, the shared absence of `choice-rl`, the shared
   one-directional `star-cons-nil`, plus `ᵖ-promote` — an LNE inner
   derivation IS a top derivation except in one emptiness configuration.
2. Three counterexample anchors: **`ea`** (`ε + a`, the minimal skewed sum —
   its pair and its reverse witness BOTH halves, the `aa` analogue),
   **`balC`** (`(ε + ε) ● (a + ε)`, the family-C analogue: two sums that are
   each harmless, composing into a failure the one-occurrence test misses),
   **`skewC`** (`(ε + a) ● b`, which shows the ROOT-level pair normal form
   is wrong: `¬ NonIso₂` fails there while `¬ EmptyLosePair` holds).
3. Positive certificates: `Iso ($ 'b')`, `Iso (ε + ε)`, `Iso (a + ε)` —
   calibration for the criterion (a sum whose branches are emptiness-balanced
   survives; `ε + ε` is `Iso` but NOT in `LNN`, the necessity failure of
   `cgp.robust.greedylne.LNN` §"Is LNN necessary").
4. Normal forms and exact decompositions: `EmptyWinPair` / `EmptyLosePair`
   with their sound implications; exact descent through `★` for BOTH halves
   (`nonisoᵢ-★→`/`nonisoᵢ-★←`); exact decomposition at `+`
   (`nonisoᵢ-+→`, `nonisoᵢ-+←ˡ/ʳ`, `nonisoᵢ-+←×`); and exact
   decomposition at `●` into child failures or `CatWinNode` / `CatLoseNode`.
5. Assessment: the exact recursive criterion, its structural records
   `EmptyTree`/`NonEmptyTree`/`EG`/`DE`/`GNE`, and the total decision
   `dec-Iso` in `IsoCheck`, together with the relation to the
   sufficient-only conditions `LNN`/`RLN`/`RLNN`.

## 1. The predicate and pair-form failure

```agda
{-# OPTIONS --rewriting  #-}
module cgp.robust.greedylne.Iso where

import cgp.robust.greedylne.GreedyLNEUtils as Utils
open Utils public

import cgp.RE as RE
open RE using (RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∈; ε∈ε; ε∈_●_; ε∉$; ε∉r→¬ε∈r)

import cgp.ParseTree as ParseTree
open ParseTree using (U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_; >→¬≡ to >ᵍ→¬≡; u>v→¬v>u to u>ᵍv→¬v>ᵍu)

import cgp.lne.Order as LNEOrder
open LNEOrder renaming (_⊢_>_ to _⊢_>ˡ_; >→¬≡ to >ˡ→¬≡)

import cgp.Utils as CGPUtils
open CGPUtils using ( ¬≡[]→length>0 ; []→length≡0 ; length≡0→[] ; >0→¬≡0 )

import Data.Char as Char
open Char using (Char)

import Data.List as List
open List using (List; _∷_; []; _++_; length)

import Data.Nat as Nat
open Nat using (ℕ; _>_; _+_; z≤n; s≤s)

import Data.Nat.Properties as NatProperties
open NatProperties using ( m+n≡0⇒m≡0 ; +-comm )

import Data.Product as Product
open Product using (Σ; _,_; _×_; proj₁; proj₂)

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)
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

```agda
-- Purpose: witness that the greedy→LNE half of Iso fails (a greedy pair the
--   LNE order does not relate).
-- Used by: noniso₁→¬iso, §2 anchors, the §4 normal form.
-- Proof idea: N/A (record type).
NonIso₁ : RE → Set
NonIso₁ r = Σ ( U r ) λ u → Σ ( U r ) λ v → ( r ⊢ u >ᵍ v ) × ¬ ( r ⊢ u >ˡ v )

-- Purpose: witness that the LNE→greedy half fails.
-- Used by: noniso₂→¬iso, §2 anchors, the §4 normal form.
-- Proof idea: N/A (record type).
NonIso₂ : RE → Set
NonIso₂ r = Σ ( U r ) λ u → Σ ( U r ) λ v → ( r ⊢ u >ˡ v ) × ¬ ( r ⊢ u >ᵍ v )

-- Purpose: pack a pair plus its two order statuses into a failure witness.
-- Used by: §2, §4 (every witness construction starts here).
noniso₁-at : ∀ { r : RE } { u v : U r }
  → ( r ⊢ u >ᵍ v ) → ¬ ( r ⊢ u >ˡ v ) → NonIso₁ r
noniso₁-at {r} {u} {v} dᵍ ¬dˡ = u , v , dᵍ , ¬dˡ

noniso₂-at : ∀ { r : RE } { u v : U r }
  → ( r ⊢ u >ˡ v ) → ¬ ( r ⊢ u >ᵍ v ) → NonIso₂ r
noniso₂-at {r} {u} {v} dˡ ¬dᵍ = u , v , dˡ , ¬dᵍ

-- Purpose: a pair witness refutes Iso.
-- Used by: §2 anchors.
-- Proof idea: apply the Iso half to the pair.
noniso₁→¬iso : ∀ { r : RE } → NonIso₁ r → ¬ Iso r
noniso₁→¬iso (u , v , dᵍ , ¬dˡ) (iso f) = ¬dˡ (proj₁ (f u v) dᵍ)

noniso₂→¬iso : ∀ { r : RE } → NonIso₂ r → ¬ Iso r
noniso₂→¬iso (u , v , dˡ , ¬dᵍ) (iso f) = ¬dᵍ (proj₂ (f u v) dˡ)
```

### The meta-facts (the whole rule-set gap)

```agda
-- Meta-fact 1: the LNE top layer is an EMPTINESS FILTER. An EMPTY winner over
--   a NON-EMPTY loser is never LNE-related: `be` contradicts its own
--   |v| ≡ 0 premise, `bne`/`lne` contradict |u| > 0.
-- Used by: noniso₁-ea, no-ˡ-rl-εε, iso-aε, ew→noniso₁, no-ˡ-singleton.
-- Proof idea: inversion on the three top rules.
no-ˡ-empty-win : ∀ { r : RE } { u v : U r }
  → length (proj₁ (flat {r} u)) ≡ 0
  → length (proj₁ (flat {r} v)) Nat.> 0
  → ¬ ( r ⊢ u >ˡ v )
no-ˡ-empty-win h₀ h₁ (LNEOrder.be _ len-v≡0 _) = ⊥-elim (>0→¬≡0 h₁ len-v≡0)
no-ˡ-empty-win h₀ h₁ (LNEOrder.bne len-u>0 _ _) = ⊥-elim (>0→¬≡0 len-u>0 h₀)
no-ˡ-empty-win h₀ h₁ (LNEOrder.lne len-u>0 _)   = ⊥-elim (>0→¬≡0 len-u>0 h₀)

-- Meta-fact 2: the `lne` rule is TOTAL on (non-empty winner, empty loser) —
--   it carries no inner premise, so NO shape information is needed.
-- Used by: noniso₂-ea, noniso₂-balC, el→noniso₂.
lne-over-empty : ∀ { r : RE } { u v : U r }
  → length (proj₁ (flat {r} u)) Nat.> 0
  → length (proj₁ (flat {r} v)) ≡ 0
  → r ⊢ u >ˡ v
lne-over-empty = LNEOrder.lne

-- Meta-fact 3: NO right-over-left choice rule in EITHER order (the inner rule
--   sets are the same). This is the shared SHAPE gap: at a sum the pair
--   (RightU , LeftU) is unreachable for greedy, and for LNE it is reachable
--   ONLY through meta-fact 2 — i.e. exactly in the emptiness case where the
--   two orders disagree.
-- Used by: noniso₂-ea, noniso₂-balC, no-balC-ᵍ, no-skewC-ᵍ.
no-ᵍ-rl : ∀ { l s : RE } { loc : ℕ } { a : U l } { c : U s }
  → ¬ ( (l + s ` loc) ⊢ RightU c >ᵍ LeftU a )
no-ᵍ-rl (GreedyOrder.sub ())

no-ˡⁱ-rl : ∀ { l s : RE } { loc : ℕ } { a : U l } { c : U s }
  → ¬ ( LNEOrder._⊢_>ⁱ_ (l + s ` loc) (RightU {l} {s} {loc} c) (LeftU {l} {s} {loc} a) )
no-ˡⁱ-rl ()

-- Meta-fact 4: `star-cons-nil` is one-directional in both orders, and the
--   reversed list pair is a gap for BOTH: greedy has no rule concluding
--   `ListU [] > ListU (w ∷ ws)`, and LNE rejects it by meta-fact 1.
--   (This is where greedyposix/Family A diverged — here it does not.)
-- Used by: no-ew-★, noniso₂-from-ˡ★.
no-ᵍ-nil-cons : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { w : U m } { ws : List (U m) }
  → ¬ ( (m * nε ` loc) ⊢ ListU [] >ᵍ ListU (w ∷ ws) )
no-ᵍ-nil-cons (GreedyOrder.sub ())

-- Length of a non-empty star list (used by every star clause below).
listU-cons>0 : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( w : U m ) → ( ws : List (U m) )
  → length (proj₁ (flat (ListU {m} {nε} {loc} (w ∷ ws)))) Nat.> 0
listU-cons>0 {m} {nε} {loc} w ws = ¬≡[]→length>0 (¬proj₁flat-cons≡[] {m} {nε} {loc} {w} {ws})

-- The promotion fact: an LNE INNER derivation is a top-level LNE derivation
--   in all three emptiness configurations EXCEPT the filtered one (empty
--   winner over non-empty loser), which is reported as the second alternative.
--   This is the exact dual of the greedy `sub` rule, and it replaces the whole
--   length-transport machinery of greedyposix §5.2.
-- Used by: §4 (every "reconstruct the enclosing pair" step).
-- Proof idea: case split on the two word emptinesses (`flat-empty?`) and
--   apply be/bne/lne; the filtered configuration cannot be promoted.
ᵖ-promote : ∀ { r : RE } { u v : U r }
  → LNEOrder._⊢_>ⁱ_ r u v
  → ( r ⊢ u >ˡ v ) ⊎ ( (proj₁ (flat {r} u) ≡ []) × not-empty (proj₁ (flat {r} v)) )
ᵖ-promote {r} {u} {v} dⁱ with flat-empty? {r} u | flat-empty? {r} v
... | inj₁ hᵤ | inj₂ ¬hᵥ = inj₂ (hᵤ , ¬hᵥ)
... | inj₁ hᵤ | inj₁ hᵥ  = inj₁ (lne-be hᵤ hᵥ dⁱ)
... | inj₂ ¬hᵤ | inj₁ hᵥ = inj₁ (lne-lne ¬hᵤ hᵥ)
... | inj₂ ¬hᵤ | inj₂ ¬hᵥ = inj₁ (lne-bne ¬hᵤ ¬hᵥ dⁱ)
```

## 2. The counterexample anchors

### `ea` — the minimal skewed sum (the `aa` analogue; fires BOTH halves)

The LNE analogue of "the chosen branch is the shorter one" is "the chosen
branch is the EMPTY one". Greedy's unguarded `choice-lr` always prefers the
left branch; LNE's `lne` rule always prefers the non-empty one.

```agda
-- Purpose: minimal skewed-sum regex: the empty branch ε against the branch a.
-- Used by: noniso₁-ea, noniso₂-ea, ¬iso-ea, IsoCheck calibration.
-- Proof idea: N/A (definition).
ea : RE
ea = ( ε + ( $ 'a' ` 2 ) ` 3 )

ea-l : U ea
ea-l = LeftU EmptyU

ea-r : U ea
ea-r = RightU (LetterU 'a')

-- Purpose: half 1: choice-lr always fires for greedy, and the LNE emptiness
--   filter rejects the pair (meta-fact 1).
-- Used by: ¬iso-ea.
-- Proof idea: sub choice-lr; ¬LNE by no-ˡ-empty-win (both lengths compute).
noniso₁-ea : NonIso₁ ea
noniso₁-ea = ea-l , ea-r
  , ( GreedyOrder.sub GreedyOrder.choice-lr , no-ˡ-empty-win refl (s≤s z≤n) )

-- Purpose: half 2: the REVERSED pair is decided by the total `lne` rule
--   (meta-fact 2), while greedy has no right-over-left rule (meta-fact 3).
-- Used by: ¬iso-ea (as the second half), §4.
-- Proof idea: lne-over-empty; no-ᵍ-rl.
noniso₂-ea : NonIso₂ ea
noniso₂-ea = ea-r , ea-l , ( lne-over-empty (s≤s z≤n) refl , no-ᵍ-rl )

¬iso-ea : ¬ Iso ea
¬iso-ea = noniso₁→¬iso noniso₁-ea
```

### `balC` — balanced sums, skewed by context (the family-C analogue)

The one-occurrence nullability test that catches `ea` is NOT sufficient. In
`balC` neither sum occurrence is skewed: `ε + ε` has two EMPTY branches, and
`a + ε` has a non-nullable left branch (so its empty branch is on the right,
where both orders prefer it). Yet the pair of pairs — the RIGHT reading of the
first sum over its LEFT reading, combined with the left reading of the second
sum over its right one — has a non-empty winner over an empty loser and no
greedy derivation.

```agda
-- Purpose: family-C regex: (ε + ε) ● (a + ε). No sum occurrence is skewed.
-- Used by: noniso₂-balC, ¬iso-balC, IsoCheck calibration (both node searches fire).
-- Proof idea: N/A (definition).
balC : RE
balC = ( ( ε + ε ` 41 ) ● ( ( $ 'a' ` 42 ) + ε ` 43 ) ` 44 )

balC-u : U balC
balC-u = PairU (RightU EmptyU) (LeftU (LetterU 'a'))

balC-v : U balC
balC-v = PairU (LeftU EmptyU) (RightU EmptyU)

-- Purpose: the pair is not greedy: seq₁ would need the right reading of ε + ε
--   above its left reading (no such rule), seq₂ would need them equal.
-- Used by: noniso₂-balC.
-- Proof idea: inversion on the two concatenation rules.
no-balC-ᵍ : ¬ ( balC ⊢ balC-u >ᵍ balC-v )
no-balC-ᵍ (GreedyOrder.sub (GreedyOrder.seq₁ d))   = no-ᵍ-rl d
no-balC-ᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e _)) = ⊥-elim (no-RightU≡LeftU e)
  where
  no-RightU≡LeftU : RightU {ε} {ε} {41} EmptyU ≡ LeftU {ε} {ε} {41} EmptyU → ⊥
  no-RightU≡LeftU ()

-- Purpose: family C: the winner has length 1, the loser is empty, so `lne`
--   decides the pair for LNE and nothing decides it for greedy.
-- Used by: ¬iso-balC.
-- Proof idea: lne-over-empty (lengths compute); no-balC-ᵍ.
noniso₂-balC : NonIso₂ balC
noniso₂-balC = balC-u , balC-v , ( lne-over-empty (s≤s z≤n) refl , no-balC-ᵍ )

¬iso-balC : ¬ Iso balC
¬iso-balC = noniso₂→¬iso noniso₂-balC
```

### `skewC` — why the ROOT-level pair normal form is wrong

Concatenation destroys emptiness: `|u ● w| ≡ 0` needs BOTH parts empty. So a
divergence living inside a subterm need not appear as a pair at the enclosing
regex — the reverse of the greedyposix situation, where the length layer is
monotone under concatenation and `ShortPair`/`LongPair` really are pair
normal forms at the root.

```agda
-- Purpose: a regex with a divergence but NO empty tree at all.
-- Used by: noniso₂-skewC, no-el-skewC (§4 states the contrast).
-- Proof idea: N/A (definition).
skewC : RE
skewC = ( ( ε + ( $ 'a' ` 51 ) ` 52 ) ● ( $ 'b' ` 53 ) ` 54 )

skewC-u : U skewC
skewC-u = PairU (RightU (LetterU 'a')) (LetterU 'b')

skewC-v : U skewC
skewC-v = PairU (LeftU EmptyU) (LetterU 'b')

no-skewC-ᵍ : ¬ ( skewC ⊢ skewC-u >ᵍ skewC-v )
no-skewC-ᵍ (GreedyOrder.sub (GreedyOrder.seq₁ d))   = no-ᵍ-rl d
no-skewC-ᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e _)) = ⊥-elim (no-RightU≡LeftU e)
  where
  no-RightU≡LeftU : RightU {ε} { $ 'a' ` 51} {52} (LetterU 'a')
                ≡ LeftU {ε} { $ 'a' ` 51} {52} EmptyU → ⊥
  no-RightU≡LeftU ()

-- Purpose: LNE reaches the pair through bne (both trees non-empty) whose
--   premise is the `lne` step at the sub-regex ε + a. The divergence is at
--   the POSITION ε + a, not at the pair of skewC.
-- Used by: noniso₂-skewC.
-- Proof idea: bne (seq₁ (lne …)); no-skewC-ᵍ.
noniso₂-skewC : NonIso₂ skewC
noniso₂-skewC = skewC-u , skewC-v
  , ( LNEOrder.bne (s≤s z≤n) (s≤s z≤n)
        (LNEOrder.seq₁ (LNEOrder.lne (s≤s z≤n) refl))
    , no-skewC-ᵍ )

¬iso-skewC : ¬ Iso skewC
¬iso-skewC = noniso₂→¬iso noniso₂-skewC
```

## 3. Positive certificates

These are the shapes a criterion must ACCEPT. `iso-εε` is the one that
matters: `ε + ε` is `Iso` while `cgp.robust.greedylne.LNN` refuses it (its
`lnn-+` demands `ε∉ l`), the concrete witness that `LNN` is
*sufficient but not necessary*.

```agda
-- Purpose: a bare letter has one tree; both strict orders are irreflexive.
-- Used by: criterion calibration, IsoCheck.
-- Proof idea: >ᵍ→¬≡ / >ˡ→¬≡ applied to the pair identity.
b₁ : RE
b₁ = $ 'b' ` 71

iso-b₁ : Iso b₁
iso-b₁ = iso λ { (LetterU 'b') (LetterU 'b')
  → ( (λ d → ⊥-elim (>ᵍ→¬≡ d refl)) , (λ d → ⊥-elim (>ˡ→¬≡ d refl)) ) }

-- Purpose: ε + ε IS Iso. The two empty trees are related by both orders
--   (choice-lr / be + choice-lr) and the reverse pair is a gap in both
--   (no choice-rl; and at empty trees `lne`/`bne` do not apply).
-- Used by: criterion calibration; IsoCheck §"LNN is not necessary".
-- Proof idea: two irreflexivity clauses + reconstruction on the (L,R) pair
--   + two gap clauses. Unlisted clause heads close by constructor clash.
εε : RE
εε = ( ε + ε ` 72 )

no-ˡ-rl-εε : ¬ ( εε ⊢ RightU EmptyU >ˡ LeftU EmptyU )
no-ˡ-rl-εε (LNEOrder.be _ _ ())
no-ˡ-rl-εε (LNEOrder.bne len-u>0 _ _) = ⊥-elim (>0→¬≡0 len-u>0 refl)
no-ˡ-rl-εε (LNEOrder.lne len-u>0 _)   = ⊥-elim (>0→¬≡0 len-u>0 refl)

iso-εε : Iso εε
iso-εε = iso λ
  { (LeftU EmptyU) (LeftU EmptyU)
      → ( (λ d → ⊥-elim (>ᵍ→¬≡ d refl)) , (λ d → ⊥-elim (>ˡ→¬≡ d refl)) )
  ; (RightU EmptyU) (RightU EmptyU)
      → ( (λ d → ⊥-elim (>ᵍ→¬≡ d refl)) , (λ d → ⊥-elim (>ˡ→¬≡ d refl)) )
  ; (LeftU EmptyU) (RightU EmptyU) →
      ( (λ _ → lne-be refl refl LNEOrder.choice-lr)
      , (λ _ → GreedyOrder.sub GreedyOrder.choice-lr) )
  ; (RightU EmptyU) (LeftU EmptyU)
      → ( (λ d → ⊥-elim (no-ᵍ-rl d)) , (λ d → ⊥-elim (no-ˡ-rl-εε d)) ) }

-- Purpose: a + ε IS Iso: the cross pair is empty-loser, which BOTH orders
--   accept (choice-lr / lne), and the reverse pair is a gap in both.
-- Used by: criterion calibration (a sum with a NON-nullable left branch is
--   safe: the LNE preference and the greedy preference coincide here).
-- Proof idea: two irreflexivity clauses + reconstruction + meta-fact 1.
aε : RE
aε = ( ( $ 'a' ` 73 ) + ε ` 74 )

iso-aε : Iso aε
iso-aε = iso λ
  { (LeftU (LetterU 'a')) (LeftU (LetterU 'a'))
      → ( (λ d → ⊥-elim (>ᵍ→¬≡ d refl)) , (λ d → ⊥-elim (>ˡ→¬≡ d refl)) )
  ; (RightU EmptyU) (RightU EmptyU)
      → ( (λ d → ⊥-elim (>ᵍ→¬≡ d refl)) , (λ d → ⊥-elim (>ˡ→¬≡ d refl)) )
  ; (LeftU (LetterU 'a')) (RightU EmptyU) →
      ( (λ _ → lne-lne (λ ()) refl) , (λ _ → GreedyOrder.sub GreedyOrder.choice-lr) )
  ; (RightU EmptyU) (LeftU (LetterU 'a'))
      → ( (λ d → ⊥-elim (no-ᵍ-rl d))
        , (λ d → ⊥-elim (no-ˡ-empty-win refl (s≤s z≤n) d)) ) }
```

## 4. Normal forms and the star layer

```agda
-- Purpose: NORMAL FORM, half 1: a greedy-related pair the LNE order rejects is
--   a pair whose WINNER IS EMPTY and whose loser is non-empty.
-- Used by: ew→noniso₁, no-ew-★, the §5 criterion.
-- Proof idea: N/A (record type).
EmptyWinPair : RE → Set
EmptyWinPair r = Σ ( U r ) λ u → Σ ( U r ) λ v
  → ( r ⊢ u >ᵍ v ) × length (proj₁ (flat {r} u)) ≡ 0 × length (proj₁ (flat {r} v)) Nat.> 0

-- Purpose: NORMAL FORM, half 2: a pair the total `lne` rule relates and greedy
--   does not: a NON-EMPTY winner over an EMPTY loser.
-- Used by: el→noniso₂, no-el-★, the §5 criterion.
-- Proof idea: N/A (record type).
EmptyLosePair : RE → Set
EmptyLosePair r = Σ ( U r ) λ u → Σ ( U r ) λ v
  → ¬ ( r ⊢ u >ᵍ v ) × length (proj₁ (flat {r} u)) Nat.> 0 × length (proj₁ (flat {r} v)) ≡ 0

-- Purpose: both normal forms refute Iso. (The converse is NOT a theorem at the
--   root: `skewC` has `NonIso₂` and no `EmptyLosePair`; §5 states the correct
--   positional form.)
-- Used by: §5 (the soundness half of the criterion).
-- Proof idea: meta-facts 1 and 2.
ew→noniso₁ : ∀ { r : RE } → EmptyWinPair r → NonIso₁ r
ew→noniso₁ (u , v , dᵍ , h₀ , h₁) = u , v , dᵍ , no-ˡ-empty-win h₀ h₁

el→noniso₂ : ∀ { r : RE } → EmptyLosePair r → NonIso₂ r
el→noniso₂ (u , v , ¬dᵍ , h₀ , h₁) = u , v , lne-over-empty h₀ h₁ , ¬dᵍ

-- ★ is inert for BOTH normal forms: a star tree is empty only as `ListU []`,
--   which no rule relates downward, and whose non-empty rival is always
--   related downward by star-cons-nil. (No StarBound-style layer exists here.)
-- Used by: §5 (the recursion of the criterion terminates at ★ with no fuel).
-- Proof idea: the two list shapes are exhausted; each contradicts meta-fact 4,
--   the emptiness of a `ListU []` flattening, or the non-emptiness of a cons.
no-ew-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } → ¬ EmptyWinPair ( m * nε ` loc )
no-ew-★ {m} {nε} {loc} (u , v , dᵍ , h₀ , h₁) with u | v
... | ListU []       | ListU []       = ⊥-elim (>0→¬≡0 h₁ h₀)
... | ListU []       | ListU (w ∷ ws) = ⊥-elim (no-ᵍ-nil-cons {m} {nε} {loc} {w} {ws} dᵍ)
... | ListU (x ∷ xs) | v₂             =
    ⊥-elim (>0→¬≡0 (¬≡[]→length>0 (¬proj₁flat-cons≡[] {m} {nε} {loc} {x} {xs})) h₀)

no-el-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } → ¬ EmptyLosePair ( m * nε ` loc )
no-el-★ {m} {nε} {loc} (u , v , ¬dᵍ , h₀ , h₁) with u | v
... | ListU []       | ListU vs       = ⊥-elim (>0→¬≡0 h₀ refl)
... | ListU (x ∷ xs) | ListU []       =
    ⊥-elim (¬dᵍ (GreedyOrder.sub GreedyOrder.star-cons-nil))
... | ListU (x ∷ xs) | ListU (w ∷ ws) =
    ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} w ws) h₁)

-- Exact descent through ★ (half 1): `NonIso₁ (m *)` holds iff `NonIso₁ m`
--   does. No node-level case exists (no-ew-★), and the lift needs no fuel —
--   a single-element list already carries the witness.
-- Used by: §5 (the ★ clause of the criterion is a plain recursive call).
-- Proof idea: follow the star rules; a related premise is re-promoted by
--   bne (both lists are non-empty), so a non-LNE premise is the descent.
noniso₁-★→ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NonIso₁ ( m * nε ` loc ) → NonIso₁ m
noniso₁-★→ {m} {nε} {loc} (u , v , dᵍ , ¬dˡ) with u | v
... | ListU us | ListU vs = from-lists dᵍ ¬dˡ
  where
  no-ˡ-nil-nil : ¬ ( (m * nε ` loc) ⊢ ListU [] >ˡ ListU [] )
  no-ˡ-nil-nil (LNEOrder.be _ _ ())
  no-ˡ-nil-nil (LNEOrder.bne len-u>0 _ _) = ⊥-elim (>0→¬≡0 len-u>0 refl)
  no-ˡ-nil-nil (LNEOrder.lne len-u>0 _)   = ⊥-elim (>0→¬≡0 len-u>0 refl)

  from-lists : ∀ { xs ys : List (U m) }
    → ( (m * nε ` loc) ⊢ ListU xs >ᵍ ListU ys )
    → ¬ ( (m * nε ` loc) ⊢ ListU xs >ˡ ListU ys )
    → NonIso₁ m
  from-lists (GreedyOrder.sub (GreedyOrder.star-head {v₁ = x} {v₂ = y} {vs₁ = ps} {vs₂ = qs} d₁)) ¬dˡ
    = noniso₁-at d₁ (λ d₁ˡ → ⊥-elim (¬dˡ (LNEOrder.bne (listU-cons>0 {m} {nε} {loc} x ps)
        (listU-cons>0 {m} {nε} {loc} y qs)
        (LNEOrder.star-head d₁ˡ))))
  from-lists (GreedyOrder.sub (GreedyOrder.star-tail {v₁ = x} {v₂ = y} {vs₁ = ps} {vs₂ = qs} e d₂)) ¬dˡ
    = from-lists d₂ (λ d₂ˡ → ⊥-elim (¬dˡ (LNEOrder.bne (listU-cons>0 {m} {nε} {loc} x ps)
        (listU-cons>0 {m} {nε} {loc} y qs)
        (LNEOrder.star-tail e d₂ˡ))))
  from-lists (GreedyOrder.sub (GreedyOrder.star-cons-nil {v = x} {vs = ps})) ¬dˡ
    = ⊥-elim (¬dˡ (LNEOrder.lne (listU-cons>0 {m} {nε} {loc} x ps) refl))

noniso₁-★← : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NonIso₁ m → NonIso₁ ( m * nε ` loc )
noniso₁-★← {m} {nε} {loc} (u , v , dᵍ , ¬dˡ)
  = ListU (u ∷ []) , ListU (v ∷ [])
    , ( GreedyOrder.sub (GreedyOrder.star-head dᵍ) , no-ˡ-singleton ¬dˡ )
  where
  no-ˡ-nil-nil : ¬ ( (m * nε ` loc) ⊢ ListU [] >ˡ ListU [] )
  no-ˡ-nil-nil (LNEOrder.be _ _ ())
  no-ˡ-nil-nil (LNEOrder.bne len-u>0 _ _) = ⊥-elim (>0→¬≡0 len-u>0 refl)
  no-ˡ-nil-nil (LNEOrder.lne len-u>0 _)   = ⊥-elim (>0→¬≡0 len-u>0 refl)

  no-ˡ-singleton : ¬ ( m ⊢ u >ˡ v ) → ¬ ( (m * nε ` loc) ⊢ ListU (u ∷ []) >ˡ ListU (v ∷ []) )
  no-ˡ-singleton ¬dˡ (LNEOrder.be _ len-v≡0 _) =
    ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} v []) len-v≡0)
  no-ˡ-singleton ¬dˡ (LNEOrder.bne _ _ (LNEOrder.star-head d)) = ¬dˡ d
  no-ˡ-singleton ¬dˡ (LNEOrder.bne _ _ (LNEOrder.star-tail e d₂)) =
    ⊥-elim (no-ˡ-nil-nil d₂)
  no-ˡ-singleton ¬dˡ (LNEOrder.lne _ len-v≡0) =
    ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} v []) len-v≡0)

-- Exact descent through ★ (half 2): the same equivalence, proved through
--   the top-rule case split instead of the `sub` inversion (LNE has no
--   `sub`; its three top rules each have to be discharged). The
--   `be`/`bne` premises are refuted by the internal derivation's own
--   shape (every internal list rule makes both lists non-empty except
--   `star-cons-nil`, which greedy reproduces); only `bne + star-head`
--   carries the child witness and `bne + star-tail` the recursion.
-- Used by: IsoCheck (the ★ clause of the half-2 search).
noniso₂-★→ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NonIso₂ ( m * nε ` loc ) → NonIso₂ m
noniso₂-★→ {m} {nε} {loc} (u , v , dˡ , ¬dᵍ) with u | v
... | ListU xs | ListU ys = from-lists xs ys dˡ ¬dᵍ
  where
  -- The nine-cell table (list shapes × LNE top rule) at a ★ node:
  -- every `be` cell is empty (star-head/star-tail force both lists
  -- non-empty, clashing with the empty-loser premise; star-cons-nil
  -- forces the loser empty, and the length premises clash with the
  -- non-empty winner); `bne` carries the descent (star-head = child
  -- witness, star-tail = recursion) or refutes itself (star-cons-nil);
  -- `lne`'s empty loser makes star-cons-nil exactly the greedy rule.
  from-lists : ( xs ys : List (U m) )
    → ( (m * nε ` loc) ⊢ ListU xs >ˡ ListU ys )
    → ¬ ( (m * nε ` loc) ⊢ ListU xs >ᵍ ListU ys )
    → NonIso₂ m
  from-lists (x ∷ ps) (y ∷ qs) (LNEOrder.be len-u≡len-v len-v≡0 (LNEOrder.star-head {v₂ = y} {vs₂ = qs} _)) ¬dᵍ
    = ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} y qs) len-v≡0)
  from-lists (x ∷ ps) (y ∷ qs) (LNEOrder.be len-u≡len-v len-v≡0 (LNEOrder.star-tail {v₂ = y} {vs₂ = qs} _ _)) ¬dᵍ
    = ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} y qs) len-v≡0)
  from-lists (x ∷ ps) [] (LNEOrder.be len-u≡len-v len-v≡0 LNEOrder.star-cons-nil) ¬dᵍ
    = ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} x ps) (trans len-u≡len-v len-v≡0))
  from-lists (x ∷ ps) (y ∷ qs) (LNEOrder.bne h₀ h₁ (LNEOrder.star-head {v₁ = x} {v₂ = y} d₁)) ¬dᵍ
    = noniso₂-at d₁ (λ d₁ᵍ → ⊥-elim (¬dᵍ (GreedyOrder.sub (GreedyOrder.star-head d₁ᵍ))))
  from-lists (x ∷ ps) (y ∷ qs) (LNEOrder.bne h₀ h₁ (LNEOrder.star-tail {v₂ = y} {vs₁ = ps} {vs₂ = qs} e d₂)) ¬dᵍ
    = from-lists ps qs d₂ (λ d₂ᵍ → ⊥-elim (¬dᵍ (GreedyOrder.sub (GreedyOrder.star-tail e d₂ᵍ))))
  from-lists (x ∷ ps) [] (LNEOrder.bne h₀ h₁ LNEOrder.star-cons-nil) ¬dᵍ
    = ⊥-elim (>0→¬≡0 h₁ refl)
  from-lists (x ∷ ps) [] (LNEOrder.lne h₀ h₁) ¬dᵍ
    = ⊥-elim (¬dᵍ (GreedyOrder.sub (GreedyOrder.star-cons-nil {v = x} {vs = ps})))
  from-lists (x ∷ ps) (y ∷ qs) (LNEOrder.lne h₀ h₁) ¬dᵍ
    = ⊥-elim (>0→¬≡0 (listU-cons>0 {m} {nε} {loc} y qs) h₁)
  from-lists [] [] (LNEOrder.lne h₀ h₁) ¬dᵍ
    = ⊥-elim (>0→¬≡0 h₀ h₁)

-- Purpose: half-2 lift through ★: a single-element list carries it; a
--   greedy pair of singleton lists inverts to a child pair or to a
--   greedy self-pair of empty lists (no rule).
-- Used by: IsoCheck (the ★ clause of the half-2 search).
noniso₂-★← : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NonIso₂ m → NonIso₂ ( m * nε ` loc )
noniso₂-★← {m} {nε} {loc} (u , v , dˡ , ¬dᵍ)
  = ListU (u ∷ []) , ListU (v ∷ [])
    , ( LNEOrder.bne (listU-cons>0 {m} {nε} {loc} u []) (listU-cons>0 {m} {nε} {loc} v [])
          (LNEOrder.star-head dˡ)
      , no-ᵍ-singleton ¬dᵍ )
  where
  no-ᵍ-[]-[] : ¬ ( (m * nε ` loc) ⊢ ListU [] >ᵍ ListU [] )
  no-ᵍ-[]-[] (GreedyOrder.sub ())

  no-ᵍ-singleton : ¬ ( m ⊢ u >ᵍ v ) → ¬ ( (m * nε ` loc) ⊢ ListU (u ∷ []) >ᵍ ListU (v ∷ []) )
  no-ᵍ-singleton ¬dᵍ (GreedyOrder.sub (GreedyOrder.star-head d)) = ¬dᵍ d
  no-ᵍ-singleton ¬dᵍ (GreedyOrder.sub (GreedyOrder.star-tail e d₂)) =
    ⊥-elim (no-ᵍ-[]-[] d₂)
```

### Exact decomposition at `+`

At a sum the two orders agree on the SAME-branch shapes: a derivation of
a `(LeftU , LeftU)` (or `(RightU , RightU)`) pair inverts to a
derivation at the branch and reconstructs back — only the top-rule
selection can differ, and reconstructing it needs the branch's word
emptiness (`lift-ˡ-LeftU`). So `NonIsoᵢ` at a sum decomposes EXACTLY
into the two children plus the node-level normal form, and the node
case is exactly the cross configuration `empty tree of l × non-empty
tree of s` (`nonisoᵢ-+←×`).

```agda
-- Word transports through the sum injections (flat reduces to the
-- branch's flat; these move the emptiness records across).
not-LeftU-[] : ∀ { l s : RE } { loc : ℕ } { u : U l }
  → proj₁ (flat {l} u) ≡ [] → proj₁ (flat (LeftU {l} {s} {loc} u)) ≡ []
not-LeftU-[] {l} {s} {loc} {u} h = trans (flat-LeftU {l} {s} {loc} {u}) h

not-RightU-[] : ∀ { l s : RE } { loc : ℕ } { v : U s }
  → proj₁ (flat {s} v) ≡ [] → proj₁ (flat (RightU {l} {s} {loc} v)) ≡ []
not-RightU-[] {l} {s} {loc} {v} h = trans (flat-RightU {l} {s} {loc} {v}) h

not-empty-LeftU : ∀ { l s : RE } { loc : ℕ } { u : U l }
  → not-empty (proj₁ (flat {l} u)) → not-empty (proj₁ (flat (LeftU {l} {s} {loc} u)))
not-empty-LeftU {l} {s} {loc} {u} ¬h = λ ¬hl → ¬h (trans (flat-LeftU {l} {s} {loc} {u}) ¬hl)

not-empty-RightU : ∀ { l s : RE } { loc : ℕ } { v : U s }
  → not-empty (proj₁ (flat {s} v)) → not-empty (proj₁ (flat (RightU {l} {s} {loc} v)))
not-empty-RightU {l} {s} {loc} {v} ¬h = λ ¬hr → ¬h (trans (flat-RightU {l} {s} {loc} {v}) ¬hr)

-- Lift a branch LNE derivation to the sum at the same branch. The top
-- rule is re-selected from the two words' emptiness (flat-empty?);
-- the (empty, non-empty) configuration cannot carry a derivation.
lift-ˡ-LeftU : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → ( l ⊢ u >ˡ v ) → ( (l + s ` loc) ⊢ LeftU {l} {s} {loc} u >ˡ LeftU {l} {s} {loc} v )
lift-ˡ-LeftU {l} {s} {loc} {u} {v} d with flat-empty? u | flat-empty? v
... | inj₁ h | inj₁ h′ =
    lne-be (not-LeftU-[] {l} {s} {loc} {u} h) (not-LeftU-[] {l} {s} {loc} {v} h′)
      (LNEOrder.choice-ll d)
... | inj₂ ¬h | inj₁ h′ =
    lne-lne (not-empty-LeftU {l} {s} {loc} {u} ¬h) (not-LeftU-[] {l} {s} {loc} {v} h′)
... | inj₂ ¬h | inj₂ ¬h′ =
    lne-bne (not-empty-LeftU {l} {s} {loc} {u} ¬h) (not-empty-LeftU {l} {s} {loc} {v} ¬h′)
      (LNEOrder.choice-ll d)
... | inj₁ h | inj₂ ¬h′ =
    ⊥-elim (no-ˡ-empty-win ([]→length≡0 h) (¬≡[]→length>0 ¬h′) d)

lift-ˡ-RightU : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → ( s ⊢ u >ˡ v ) → ( (l + s ` loc) ⊢ RightU {l} {s} {loc} u >ˡ RightU {l} {s} {loc} v )
lift-ˡ-RightU {l} {s} {loc} {u} {v} d with flat-empty? u | flat-empty? v
... | inj₁ h | inj₁ h′ =
    lne-be (not-RightU-[] {l} {s} {loc} {u} h) (not-RightU-[] {l} {s} {loc} {v} h′)
      (LNEOrder.choice-rr d)
... | inj₂ ¬h | inj₁ h′ =
    lne-lne (not-empty-RightU {l} {s} {loc} {u} ¬h) (not-RightU-[] {l} {s} {loc} {v} h′)
... | inj₂ ¬h | inj₂ ¬h′ =
    lne-bne (not-empty-RightU {l} {s} {loc} {u} ¬h) (not-empty-RightU {l} {s} {loc} {v} ¬h′)
      (LNEOrder.choice-rr d)
... | inj₁ h | inj₂ ¬h′ =
    ⊥-elim (no-ˡ-empty-win ([]→length≡0 h) (¬≡[]→length>0 ¬h′) d)

-- Inversion: any sum derivation at a same-branch pair carries a branch
-- derivation (the other same-shape rules clash rigidly).
invert-ˡ-LeftU : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → ( (l + s ` loc) ⊢ LeftU {l} {s} {loc} u >ˡ LeftU {l} {s} {loc} v ) → ( l ⊢ u >ˡ v )
invert-ˡ-LeftU {l} {s} {loc} {u} {v} (LNEOrder.be _ _ (LNEOrder.choice-ll d)) = d
invert-ˡ-LeftU {l} {s} {loc} {u} {v} (LNEOrder.bne _ _ (LNEOrder.choice-ll d)) = d
invert-ˡ-LeftU {l} {s} {loc} {u} {v} (LNEOrder.lne h₀ h₁) =
  LNEOrder.lne (subst (λ n → n Nat.> 0) (flat-LeftU-len {l} {s} {loc} {u}) h₀)
               (subst (λ n → n ≡ 0) (flat-LeftU-len {l} {s} {loc} {v}) h₁)

invert-ˡ-RightU : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → ( (l + s ` loc) ⊢ RightU {l} {s} {loc} u >ˡ RightU {l} {s} {loc} v ) → ( s ⊢ u >ˡ v )
invert-ˡ-RightU {l} {s} {loc} {u} {v} (LNEOrder.be _ _ (LNEOrder.choice-rr d)) = d
invert-ˡ-RightU {l} {s} {loc} {u} {v} (LNEOrder.bne _ _ (LNEOrder.choice-rr d)) = d
invert-ˡ-RightU {l} {s} {loc} {u} {v} (LNEOrder.lne h₀ h₁) =
  LNEOrder.lne (subst (λ n → n Nat.> 0) (flat-RightU-len {l} {s} {loc} {u}) h₀)
               (subst (λ n → n ≡ 0) (flat-RightU-len {l} {s} {loc} {v}) h₁)

invert-ᵍ-LeftU : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → ( (l + s ` loc) ⊢ LeftU {l} {s} {loc} u >ᵍ LeftU {l} {s} {loc} v ) → ( l ⊢ u >ᵍ v )
invert-ᵍ-LeftU (GreedyOrder.sub (GreedyOrder.choice-ll d)) = d

invert-ᵍ-RightU : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → ( (l + s ` loc) ⊢ RightU {l} {s} {loc} u >ᵍ RightU {l} {s} {loc} v ) → ( s ⊢ u >ᵍ v )
invert-ᵍ-RightU (GreedyOrder.sub (GreedyOrder.choice-rr d)) = d

-- Purpose: half-1 descent: a sum failure is a child failure or the
--   node-level EmptyWinPair (an EMPTY tree of l beside a NON-EMPTY
--   tree of s). The (RightU , LeftU) shape has no greedy rule.
noniso₁-+→ : ∀ { l s : RE } { loc : ℕ }
  → NonIso₁ ( l + s ` loc ) → NonIso₁ l ⊎ NonIso₁ s ⊎ EmptyWinPair ( l + s ` loc )
noniso₁-+→ {l} {s} {loc} (u , v , dᵍ , ¬dˡ) with u | v
... | LeftU x | LeftU x′ =
    inj₁ (noniso₁-at (invert-ᵍ-LeftU dᵍ) (λ d → ¬dˡ (lift-ˡ-LeftU d)))
... | RightU y | RightU y′ =
    inj₂ (inj₁ (noniso₁-at (invert-ᵍ-RightU dᵍ) (λ d → ¬dˡ (lift-ˡ-RightU d))))
... | RightU y | LeftU x = ⊥-elim (no-ᵍ-rl dᵍ)
... | LeftU x | RightU y with flat-empty? x | flat-empty? y
...   | inj₁ h | inj₂ ¬h′ =
      inj₂ (inj₂ (LeftU x , RightU y , dᵍ ,
        subst (λ n → n ≡ 0) (sym (flat-LeftU-len {l} {s} {loc} {x})) ([]→length≡0 h) ,
        subst (λ n → n Nat.> 0) (sym (flat-RightU-len {l} {s} {loc} {y})) (¬≡[]→length>0 ¬h′)))
...   | inj₁ h | inj₁ h′ =
      ⊥-elim (¬dˡ (lne-be (not-LeftU-[] {l} {s} {loc} {x} h) (not-RightU-[] {l} {s} {loc} {y} h′)
        LNEOrder.choice-lr))
...   | inj₂ ¬h | inj₁ h′ =
      ⊥-elim (¬dˡ (lne-lne (not-empty-LeftU {l} {s} {loc} {x} ¬h) (not-RightU-[] {l} {s} {loc} {y} h′)))
...   | inj₂ ¬h | inj₂ ¬h′ =
      ⊥-elim (¬dˡ (lne-bne (not-empty-LeftU {l} {s} {loc} {x} ¬h) (not-empty-RightU {l} {s} {loc} {y} ¬h′)
        LNEOrder.choice-lr))

-- Purpose: half-1 lifts and the node cross: the skewed pair (empty
--   left branch, non-empty right branch) is greedy (choice-lr, no
--   test) and never LNE (meta-fact 1).
noniso₁-+←ˡ : ∀ { l s : RE } { loc : ℕ } → NonIso₁ l → NonIso₁ ( l + s ` loc )
noniso₁-+←ˡ {l} {s} {loc} (u , v , dᵍ , ¬dˡ)
  = LeftU {l} {s} {loc} u , LeftU {l} {s} {loc} v
    , ( GreedyOrder.sub (GreedyOrder.choice-ll dᵍ) , λ d → ¬dˡ (invert-ˡ-LeftU d) )

noniso₁-+←ʳ : ∀ { l s : RE } { loc : ℕ } → NonIso₁ s → NonIso₁ ( l + s ` loc )
noniso₁-+←ʳ {l} {s} {loc} (u , v , dᵍ , ¬dˡ)
  = RightU {l} {s} {loc} u , RightU {l} {s} {loc} v
    , ( GreedyOrder.sub (GreedyOrder.choice-rr dᵍ) , λ d → ¬dˡ (invert-ˡ-RightU d) )

noniso₁-+←× : ∀ { l s : RE } { loc : ℕ } ( u : U l ) ( v : U s )
  → proj₁ (flat {l} u) ≡ [] → not-empty (proj₁ (flat {s} v))
  → NonIso₁ ( l + s ` loc )
noniso₁-+←× {l} {s} {loc} u v h ¬h
  = LeftU {l} {s} {loc} u , RightU {l} {s} {loc} v
    , ( GreedyOrder.sub GreedyOrder.choice-lr
      , no-ˡ-empty-win ([]→length≡0 (not-LeftU-[] {l} {s} {loc} {u} h))
          (subst (λ n → n Nat.> 0) (sym (flat-RightU-len {l} {s} {loc} {v})) (¬≡[]→length>0 ¬h)) )

-- Half-2 descent and lifts: identical shape, the node case being the
-- EmptyLosePair (a NON-EMPTY right branch above an EMPTY left one —
-- the reversed pair, decided by `lne` and by no greedy rule).
noniso₂-+→ : ∀ { l s : RE } { loc : ℕ }
  → NonIso₂ ( l + s ` loc ) → NonIso₂ l ⊎ NonIso₂ s ⊎ EmptyLosePair ( l + s ` loc )
noniso₂-+→ {l} {s} {loc} (u , v , dˡ , ¬dᵍ) with u | v
... | LeftU x | LeftU x′ =
    inj₁ (noniso₂-at (invert-ˡ-LeftU dˡ) (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-ll dg))))
... | RightU y | RightU y′ =
    inj₂ (inj₁ (noniso₂-at (invert-ˡ-RightU dˡ) (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.choice-rr dg)))))
... | LeftU x | RightU y = ⊥-elim (¬dᵍ (GreedyOrder.sub GreedyOrder.choice-lr))
... | RightU y | LeftU x with dˡ
...   | LNEOrder.be _ _ ()
...   | LNEOrder.bne _ _ ()
...   | LNEOrder.lne h₀ h₁ = inj₂ (inj₂ (RightU y , LeftU x , ¬dᵍ , h₀ , h₁))

noniso₂-+←ˡ : ∀ { l s : RE } { loc : ℕ } → NonIso₂ l → NonIso₂ ( l + s ` loc )
noniso₂-+←ˡ {l} {s} {loc} (u , v , dˡ , ¬dᵍ)
  = LeftU {l} {s} {loc} u , LeftU {l} {s} {loc} v
    , ( lift-ˡ-LeftU dˡ , λ dg → ¬dᵍ (invert-ᵍ-LeftU dg) )

noniso₂-+←ʳ : ∀ { l s : RE } { loc : ℕ } → NonIso₂ s → NonIso₂ ( l + s ` loc )
noniso₂-+←ʳ {l} {s} {loc} (u , v , dˡ , ¬dᵍ)
  = RightU {l} {s} {loc} u , RightU {l} {s} {loc} v
    , ( lift-ˡ-RightU dˡ , λ dg → ¬dᵍ (invert-ᵍ-RightU dg) )

noniso₂-+←× : ∀ { l s : RE } { loc : ℕ } ( u : U l ) ( v : U s )
  → proj₁ (flat {l} u) ≡ [] → not-empty (proj₁ (flat {s} v))
  → NonIso₂ ( l + s ` loc )
noniso₂-+←× {l} {s} {loc} u v h ¬h
  = RightU {l} {s} {loc} v , LeftU {l} {s} {loc} u
    , ( lne-lne (not-empty-RightU {l} {s} {loc} {v} ¬h) (not-LeftU-[] {l} {s} {loc} {u} h) , no-ᵍ-rl )
```

### Exact decomposition at `●`

The concatenation node has exactly one new family in each half. For half 1,
the left factor must contain a GREEDY-RELATED pair of EMPTY trees (`EG`);
the right factor supplies an empty winner component and a non-empty loser
component. For half 2, the left factor must contain two DISTINCT empty
trees with no greedy derivation in the chosen orientation (`DE`), and the
right factor a greedy derivation from a NON-EMPTY tree to an EMPTY one
(`GNE`). `balC` is the second family: `DE (ε + ε)` and `GNE (a + ε)`.

```agda
-- Word transports through PairU, shared by the node constructors and the
--   decision layer.
pair-[] : ∀ { l s : RE } { loc : ℕ } { u : U l } { w : U s }
  → proj₁ (flat {l} u) ≡ [] → proj₁ (flat {s} w) ≡ []
  → proj₁ (flat (PairU {l} {s} {loc} u w)) ≡ []
pair-[] {l} {s} {loc} {u} {w} h₁ h₂ =
  trans (flat-pair {l} {s} {loc} {u} {w}) (cong₂ _++_ h₁ h₂)

pair-≠ : ∀ { l s : RE } { loc : ℕ } { u : U l } { w : U s }
  → not-empty (proj₁ (flat {l} u))
  → not-empty (proj₁ (flat (PairU {l} {s} {loc} u w)))
pair-≠ {l} {s} {loc} {u} {w} ¬h =
  λ ¬p → ¬h (pair-first-empty {l} {s} {loc} {u} {w} ¬p)

pair-≠ʳ : ∀ { l s : RE } { loc : ℕ } { u : U l } { w : U s }
  → not-empty (proj₁ (flat {s} w))
  → not-empty (proj₁ (flat (PairU {l} {s} {loc} u w)))
pair-≠ʳ {l} {s} {loc} {u} {w} ¬h =
  λ ¬p → ¬h (pair-second-empty {l} {s} {loc} {u} {w} ¬p)

pair-len≡0 : ∀ { l s : RE } { loc : ℕ } { u : U l } { w : U s }
  → length (proj₁ (flat (PairU {l} {s} {loc} u w))) ≡ 0
  → length (proj₁ (flat {l} u)) ≡ 0
pair-len≡0 {l} {s} {loc} {u} {w} h =
  m+n≡0⇒m≡0 (length (proj₁ (flat {l} u)))
    (subst (λ n → n ≡ 0) (flat-pair-len {l} {s} {loc} {u} {w}) h)

pair-len≡0ʳ : ∀ { l s : RE } { loc : ℕ } { u : U l } { w : U s }
  → length (proj₁ (flat (PairU {l} {s} {loc} u w))) ≡ 0
  → length (proj₁ (flat {s} w)) ≡ 0
pair-len≡0ʳ {l} {s} {loc} {u} {w} h =
  m+n≡0⇒m≡0 (length (proj₁ (flat {s} w)))
    (trans (sym (+-comm (length (proj₁ (flat {l} u))) (length (proj₁ (flat {s} w)))))
      (subst (λ n → n ≡ 0) (flat-pair-len {l} {s} {loc} {u} {w}) h))

EmptyTree : RE → Set
EmptyTree r = Σ ( U r ) λ u → proj₁ (flat {r} u) ≡ []

NonEmptyTree : RE → Set
NonEmptyTree r = Σ ( U r ) λ u → not-empty (proj₁ (flat {r} u))

-- EG: two empty trees related by greedy in the displayed orientation.
EG : RE → Set
EG r = Σ ( U r ) λ x → Σ ( U r ) λ y
  → ( proj₁ (flat {r} x) ≡ [] ) × ( proj₁ (flat {r} y) ≡ [] ) × ( r ⊢ x >ᵍ y )

-- DE: two distinct empty trees, with NO greedy derivation in the displayed
--   orientation. Both facts are needed to refute seq₁ and seq₂ at once.
DE : RE → Set
DE r = Σ ( U r ) λ x → Σ ( U r ) λ y
  → ( proj₁ (flat {r} x) ≡ [] ) × ( proj₁ (flat {r} y) ≡ [] )
  × ¬ ( x ≡ y ) × ¬ ( r ⊢ x >ᵍ y )

-- GNE: a NON-EMPTY tree greedily above an EMPTY one. This is NOT a failure
--   of either order (`lne` relates the same pair); it is the positive right
--   factor needed by the half-2 concatenation node.
GNE : RE → Set
GNE r = Σ ( U r ) λ u → Σ ( U r ) λ v
  → not-empty (proj₁ (flat {r} u)) × ( proj₁ (flat {r} v) ≡ [] ) × ( r ⊢ u >ᵍ v )

CatWinNode : RE → RE → Set
CatWinNode l s = EG l × EmptyTree s × NonEmptyTree s

CatLoseNode : RE → RE → Set
CatLoseNode l s = DE l × GNE s

-- Purpose: the half-1 node constructor. The left empty greedy pair drives
--   seq₁; the right components make the winner empty and the loser non-empty.
noniso₁-●←node : ∀ { l s : RE } { loc : ℕ } → CatWinNode l s → NonIso₁ ( l ● s ` loc )
noniso₁-●←node {l} {s} {loc} ((x , y , hx , hy , dᵍ) , (w , hw) , (z , ¬hz))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} y z
    , ( GreedyOrder.sub (GreedyOrder.seq₁ dᵍ)
      , no-ˡ-empty-win ([]→length≡0 (pair-[] {l} {s} {loc} {x} {w} hx hw))
          (¬≡[]→length>0 (pair-≠ʳ {l} {s} {loc} {y} {z} ¬hz)) )

-- Purpose: the seq₁ cell of half-1 descent. If the left pair has no LNE
--   derivation it is the child witness. Otherwise ᵖ-promote either rebuilds
--   the root derivation (contradiction) or reports the root's filtered
--   configuration; the latter is exactly CatWinNode.
noniso₁-●→-seq₁ : ∀ { l s : RE } { loc : ℕ }
  → ( ( u v : U l ) → Dec ( l ⊢ u >ˡ v ) )
  → ∀ { x y : U l } { w z : U s }
  → ( l ⊢ x >ᵍ y )
  → ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ˡ PairU {l} {s} {loc} y z )
  → NonIso₁ l ⊎ NonIso₁ s ⊎ CatWinNode l s
noniso₁-●→-seq₁ {l} {s} {loc} dec {x} {y} {w} {z} dᵍ ¬dˡ with dec x y
... | no ¬dˡˡ = inj₁ (noniso₁-at dᵍ ¬dˡˡ)
... | yes dˡˡ with ᵖ-promote (LNEOrder.seq₁ {l} {s} {loc} {x} {y} {w} {z} dˡˡ)
...   | inj₁ d = ⊥-elim (¬dˡ d)
...   | inj₂ (hu , ¬hv) with flat-empty? y
...     | inj₂ ¬hy = ⊥-elim
        (no-ˡ-empty-win ([]→length≡0 hx) (¬≡[]→length>0 ¬hy) dˡˡ)
  where
  hx : proj₁ (flat {l} x) ≡ []
  hx = pair-first-empty {l} {s} {loc} {x} {w} hu
...     | inj₁ hy = inj₂ (inj₂ ((x , y , hx , hy , dᵍ) , (w , hw) , (z , ¬hz)))
  where
  hx : proj₁ (flat {l} x) ≡ []
  hx = pair-first-empty {l} {s} {loc} {x} {w} hu
  hw : proj₁ (flat {s} w) ≡ []
  hw = pair-second-empty {l} {s} {loc} {x} {w} hu
  ¬hz : not-empty (proj₁ (flat {s} z))
  ¬hz = λ hz → ¬hv (pair-[] {l} {s} {loc} {y} {z} hy hz)

-- Purpose: the seq₂ cell. A missing right LNE derivation is the child
--   witness. A present one either rebuilds the root or, in the filtered
--   root configuration, would itself be an impossible empty-winner /
--   non-empty-loser derivation at the right factor.
noniso₁-●→-seq₂ : ∀ { l s : RE } { loc : ℕ }
  → ( ( u v : U s ) → Dec ( s ⊢ u >ˡ v ) )
  → ∀ { x y : U l } { w z : U s }
  → x ≡ y → ( s ⊢ w >ᵍ z )
  → ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ˡ PairU {l} {s} {loc} y z )
  → NonIso₁ l ⊎ NonIso₁ s ⊎ CatWinNode l s
noniso₁-●→-seq₂ {l} {s} {loc} dec {x} {y} {w} {z} e dᵍ ¬dˡ with dec w z
... | no ¬dˡʳ = inj₂ (inj₁ (noniso₁-at dᵍ ¬dˡʳ))
... | yes dˡʳ with ᵖ-promote (LNEOrder.seq₂ {l} {s} {loc} {x} {y} {w} {z} e dˡʳ)
...   | inj₁ d = ⊥-elim (¬dˡ d)
...   | inj₂ (hu , ¬hv) = ⊥-elim
      (no-ˡ-empty-win ([]→length≡0 hw) (¬≡[]→length>0 ¬hz) dˡʳ)
  where
  hx : proj₁ (flat {l} x) ≡ []
  hx = pair-first-empty {l} {s} {loc} {x} {w} hu
  hw : proj₁ (flat {s} w) ≡ []
  hw = pair-second-empty {l} {s} {loc} {x} {w} hu
  hy : proj₁ (flat {l} y) ≡ []
  hy = subst (λ t → proj₁ (flat {l} t) ≡ []) e hx
  ¬hz : not-empty (proj₁ (flat {s} z))
  ¬hz = λ hz → ¬hv (pair-[] {l} {s} {loc} {y} {z} hy hz)

-- Purpose: EXACT half-1 descent at ●, given the (unconditionally
--   decidable) LNE relation at the two factor pairs.
noniso₁-●→ : ∀ { l s : RE } { loc : ℕ }
  → ( ( u v : U l ) → Dec ( l ⊢ u >ˡ v ) )
  → ( ( u v : U s ) → Dec ( s ⊢ u >ˡ v ) )
  → NonIso₁ ( l ● s ` loc ) → NonIso₁ l ⊎ NonIso₁ s ⊎ CatWinNode l s
noniso₁-●→ {l} {s} {loc} decˡ decʳ
  (PairU x w , PairU y z , GreedyOrder.sub (GreedyOrder.seq₁ dᵍ) , ¬dˡ)
  = noniso₁-●→-seq₁ {l} {s} {loc} decˡ {x} {y} {w} {z} dᵍ ¬dˡ
noniso₁-●→ {l} {s} {loc} decˡ decʳ
  (PairU x w , PairU y z , GreedyOrder.sub (GreedyOrder.seq₂ e dᵍ) , ¬dˡ)
  = noniso₁-●→-seq₂ {l} {s} {loc} decʳ {x} {y} {w} {z} e dᵍ ¬dˡ

-- Purpose: the half-2 node constructor. DE refutes seq₁ (no left greedy
--   derivation) and seq₂ (different left heads); GNE makes the winner
--   non-empty while both loser components are empty, so `lne` fires.
noniso₂-●←node : ∀ { l s : RE } { loc : ℕ } → CatLoseNode l s → NonIso₂ ( l ● s ` loc )
noniso₂-●←node {l} {s} {loc} ((x , y , hx , hy , x≢y , ¬dᵍ) , (w , z , ¬hw , hz , dᵍʳ))
  = PairU {l} {s} {loc} x w , PairU {l} {s} {loc} y z
    , ( lne-over-empty (¬≡[]→length>0 (pair-≠ʳ {l} {s} {loc} {x} {w} ¬hw))
          ([]→length≡0 (pair-[] {l} {s} {loc} {y} {z} hy hz))
      , no-root )
  where
  no-root : ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ᵍ PairU {l} {s} {loc} y z )
  no-root (GreedyOrder.sub (GreedyOrder.seq₁ d)) = ¬dᵍ d
  no-root (GreedyOrder.sub (GreedyOrder.seq₂ e _)) = x≢y e

-- Purpose: the `lne` cell of half-2 descent. A non-empty left winner gives
--   a left child failure. Otherwise the right winner is non-empty: if it is
--   not greedily above the empty right loser, that is a right child failure;
--   if it is, the two left trees form DE and the right pair forms GNE.
--   The only decision needed is the greedy status of the right pair.
noniso₂-●→-lne : ∀ { l s : RE } { loc : ℕ }
  → ( ( u v : U s ) → Dec ( s ⊢ u >ᵍ v ) )
  → ∀ { x y : U l } { w z : U s }
  → length (proj₁ (flat (PairU {l} {s} {loc} x w))) Nat.> 0
  → length (proj₁ (flat (PairU {l} {s} {loc} y z))) ≡ 0
  → ¬ ( (l ● s ` loc) ⊢ PairU {l} {s} {loc} x w >ᵍ PairU {l} {s} {loc} y z )
  → NonIso₂ l ⊎ NonIso₂ s ⊎ CatLoseNode l s
noniso₂-●→-lne {l} {s} {loc} dec {x} {y} {w} {z} h₀ h₁ ¬dᵍ with flat-empty? x
... | inj₂ ¬hx = inj₁ (noniso₂-at (lne-lne ¬hx hy)
    (λ d → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₁ d))))
  where
  hy : proj₁ (flat {l} y) ≡ []
  hy = length≡0→[] (pair-len≡0 {l} {s} {loc} {y} {z} h₁)
... | inj₁ hx with dec w z
...   | no ¬dᵍʳ = inj₂ (inj₁ (noniso₂-at (lne-lne ¬hw hz) ¬dᵍʳ))
  where
  hy : proj₁ (flat {l} y) ≡ []
  hy = length≡0→[] (pair-len≡0 {l} {s} {loc} {y} {z} h₁)
  hz : proj₁ (flat {s} z) ≡ []
  hz = length≡0→[] (pair-len≡0ʳ {l} {s} {loc} {y} {z} h₁)
  ¬hw : not-empty (proj₁ (flat {s} w))
  ¬hw = λ hw → >0→¬≡0 h₀ ([]→length≡0 (pair-[] {l} {s} {loc} {x} {w} hx hw))
...   | yes dᵍʳ = inj₂ (inj₂
    ((x , y , hx , hy , (λ e → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e dᵍʳ))) , ¬dᵍˡ) ,
     (w , z , ¬hw , hz , dᵍʳ)))
  where
  hy : proj₁ (flat {l} y) ≡ []
  hy = length≡0→[] (pair-len≡0 {l} {s} {loc} {y} {z} h₁)
  hz : proj₁ (flat {s} z) ≡ []
  hz = length≡0→[] (pair-len≡0ʳ {l} {s} {loc} {y} {z} h₁)
  ¬hw : not-empty (proj₁ (flat {s} w))
  ¬hw = λ hw → >0→¬≡0 h₀ ([]→length≡0 (pair-[] {l} {s} {loc} {x} {w} hx hw))
  ¬dᵍˡ : ¬ ( l ⊢ x >ᵍ y )
  ¬dᵍˡ = λ d → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₁ d))

-- Purpose: EXACT half-2 descent at ●. be/bne can only descend along their
--   inner seq premise; the root lne case is the helper above.
noniso₂-●→ : ∀ { l s : RE } { loc : ℕ }
  → ( ( u v : U s ) → Dec ( s ⊢ u >ᵍ v ) )
  → NonIso₂ ( l ● s ` loc ) → NonIso₂ l ⊎ NonIso₂ s ⊎ CatLoseNode l s
noniso₂-●→ {l} {s} {loc} dec (PairU x w , PairU y z , LNEOrder.be _ _ (LNEOrder.seq₁ d) , ¬dᵍ)
  = inj₁ (noniso₂-at d (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₁ dg))))
noniso₂-●→ {l} {s} {loc} dec (PairU x w , PairU y z , LNEOrder.be _ _ (LNEOrder.seq₂ e d) , ¬dᵍ)
  = inj₂ (inj₁ (noniso₂-at d (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e dg)))))
noniso₂-●→ {l} {s} {loc} dec (PairU x w , PairU y z , LNEOrder.bne _ _ (LNEOrder.seq₁ d) , ¬dᵍ)
  = inj₁ (noniso₂-at d (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₁ dg))))
noniso₂-●→ {l} {s} {loc} dec (PairU x w , PairU y z , LNEOrder.bne _ _ (LNEOrder.seq₂ e d) , ¬dᵍ)
  = inj₂ (inj₁ (noniso₂-at d (λ dg → ¬dᵍ (GreedyOrder.sub (GreedyOrder.seq₂ e dg)))))
noniso₂-●→ {l} {s} {loc} dec (PairU x w , PairU y z , LNEOrder.lne h₀ h₁ , ¬dᵍ)
  = noniso₂-●→-lne {l} {s} {loc} dec {x} {y} {w} {z} h₀ h₁ ¬dᵍ
```

## 5. Assessment: the exact static criterion

**Short answer: yes, for EVERY regex, including stars.** The criterion is a
structural recursion over boolean emptiness records. It has no arithmetic,
no bounded-witness theory, and no star-free hypothesis.

**The whole gap is the emptiness layer.** The inner rule sets have the same
shape, and `ᵖ-promote` says an LNE inner derivation is a top derivation in
every configuration except `empty winner / non-empty loser`. The two sound
root normal forms expose the immediate discrepancies:

* greedy reaches a pair the LNE top layer filters — an **empty winner over a
  non-empty loser** (`EmptyWinPair`);
* LNE reaches a pair greedy cannot derive — a **non-empty winner over an
  empty loser**, which `lne` relates with no premise (`EmptyLosePair`).

They are not root-level necessary conditions: concatenation can hide the
discrepancy in a child (`skewC`). The exact decompositions therefore recurse
through positions rather than relying on a root normal form.

**The five semantic records.** `EmptyTree r` and `NonEmptyTree r` are the
nullability and co-nullability witnesses. At concatenations three additional
records are needed:

* `EG r`: two empty trees with a greedy derivation in the displayed
  orientation;
* `DE r`: two distinct empty trees with NO greedy derivation in the displayed
  orientation (the two fields refute `seq₁` and `seq₂` respectively);
* `GNE r`: a non-empty tree greedily above an empty tree. This is not itself
  a divergence — LNE relates the same pair by `lne` — but is exactly the
  positive right-factor data required by the half-2 node family.

All five are decidable by structural recursion in `IsoCheck` (`EW?`, `CN?`,
`EG?`, `DE?`, `GNE?`). No finite list of parse trees is ever enumerated.

**The exact recursion.** Writing `EW`/`CN` for the first two records, the
proved decompositions are:

* At `l + s`, for both `i = 1,2`:
  `NonIsoᵢ (l + s)` iff `NonIsoᵢ l ⊎ NonIsoᵢ s ⊎ (EW l × CN s)`.
  The two directions are `nonisoᵢ-+→` and `nonisoᵢ-+←ˡ/ʳ/×`; the same cross
  record fires both halves with opposite tree orientation.
* At `m *`: `NonIsoᵢ (m *)` iff `NonIsoᵢ m`, by `nonisoᵢ-★→/←`. There is no
  node residual and no list-length or fuel record.
* At `l ● s`:
  `NonIso₁ (l ● s)` iff `NonIso₁ l ⊎ NonIso₁ s ⊎ (EG l × EW s × CN s)`;
  `NonIso₂ (l ● s)` iff `NonIso₂ l ⊎ NonIso₂ s ⊎ (DE l × GNE s)`.
  The residual constructors are `nonisoᵢ-●←node`; the exact descents are
  `noniso₁-●→` (using the LNE decisions at the factor pairs) and
  `noniso₂-●→` (using the greedy decision at the right pair).

`balC` is the second `●` family: `DE (ε + ε)` and `GNE (a + ε)`. The first
family also fires there, giving a `NonIso₁` node witness. `skewC` instead
descends to a child, as the recursion predicts.

**Total decision.** `search-NonIsoᵢ?` returns a genuine witness on every
`just`. The theorems `search-NonIsoᵢ?-complete` prove the converse at every
regex, so `nothing` is a refutation. Consequently `dec-NonIsoᵢ` are total
`Dec` procedures. Since `dec-ˡ` and `dec-ᵍ-all` decide the two orders on any
fixed tree pair, `iso-if-no-fail` turns two such refutations into an `Iso`
certificate. The final result is therefore

```text
dec-Iso : (r : RE) → Dec (Iso r)
```

with no `StarFree` premise. This is the counterpart of
`cgp.robust.greedyposix.IsoCheck.iso?`: same type; the robust headline is named `iso?`.
The older `dec-Isoˡ`, based on finite enumeration
of star-free parse trees, is retained as an independent cross-check. The
computed anchors cover `ea`, `skewC`, `balC`, `εε`, and a letter star.

**Contrast with the existing sufficient conditions.** `LNN` demands
`ε∉ l` at every sum (`cgp.robust.greedylne.LNN`), which rules the skewed
pattern out by brute force; `RLN`/`RLNN` and `RobustRepair` work by
same-word repair. All three are *sufficient*: `iso-εε` shows the class they
describe is proper (`ε + ε` is `Iso`, `¬ LNN εε` is proved in `IsoCheck`).
The recursion above is the exact complement of `Iso` failure, not another
sufficient approximation.
