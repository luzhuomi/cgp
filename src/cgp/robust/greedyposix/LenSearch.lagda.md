# Bounded tree search: `at-dec r n` decides "r has a parse tree of length n"

First building block of the `+`/`●` composition (MinGap §7, item 1).
Every cross-family existence question at `+` and `●` (the `choice-lr`
and `seq₂` pairs) reduces to: does a regex have a tree whose length
lies in a given bounded window? This module decides the exact-length
problem for EVERY regex, starful ones included; window questions are
then finite combinations of it.

Design (the `SR` evidence pattern of MinGap §3, with the search space
made explicit). `AtF f r n` (§3) is the BOUNDED UNFOLDING of the
length question: a witness decomposition whose subcalls fit in `f`
steps; `FerF f m nε N` likewise for star forests. `f` is FUEL: `●`
splits the length between its factors, `★` peels one positive-length
forest element at a time, so every mutual search call runs at strictly
smaller fuel and terminates. The searches (§4) return EVIDENCE:
either the bounded unfolding (from which a real tree is extracted,
`atF-✓`), or its negation. Both verdicts are SOUND AT EVERY FUEL —
the negation is about `AtF`, which is empty at fuel `zero`, so no
claim is ever made about machine values (the stuck-elimination wall
that kills `Maybe`-valued searches at variable fuel). The single
completeness theorem is `atF-of` (§5): every actual parse tree fits
its computed budget `bnd r n`. With it, `at-dec` (§5) is correct
unconditionally: `none ¬p` plus a tree would give `¬p (atF-of tree)`.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.LenSearch where
```

```agda
import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉; ε∉$; ε∉fst)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len; b2b)

import Data.List as List
open List using (List; _∷_; []; length)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _+_; _*_; suc; zero; z≤n; s≤s; _∸_; _⊔_)

import Data.Nat.Properties as NP
open NP
  using ( ≤-refl; ≤-trans; ≤-pred; n≤1+n; m≤m+n; m≤n+m
        ; m+[n∸m]≡n; m∸n+n≡m; m+n∸m≡n; m∸n≤m; _≟_; suc-injective
        ; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; +-suc; +-identityʳ
        ; *-mono-≤; *-monoˡ-≤; *-monoʳ-≤; *-distribˡ-+; *-identityʳ; *-suc
        ; ∸-mono; m≤m⊔n; m≤n⊔m; *-comm; +-comm )

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax )

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.Unit as Unit
open Unit using (⊤; tt)
```

## 1. Lengths, targets, candidate ranges

```agda
-- Purpose: the length of a parse tree (the flat word, projected).
-- Used by: At, atF-of, the search's found-branches.
lenU : ∀ { r : RE } → ( t : U r ) → ℕ
lenU {r} t = length (proj₁ (ParseTree.flat {r} t))

-- Purpose: the search target — a tree of EXACTLY length n.
-- Used by: at-dec (the headline decision of this module).
At : ( r : RE ) → ( n : ℕ ) → Set
At r n = Σ[ t ∈ U r ] lenU {r} t ≡ n

-- Purpose: a star forest of total weight n (len-ListU makes ListU of
--   such a forest an At-witness at the star).
-- Used by: ferF-✓, atF-of (★ clause).
ForestF : ( m : RE ) → ( nε : ε∉ m ) → ( n : ℕ ) → Set
ForestF m nε n = Σ[ fs ∈ List (U m) ] wlen {m} fs ≡ n

-- local: list membership (as in MinGap §2, kept local so this module
--   stays independent of the demo machinery).
data _∈l_ {A : Set} : A → List A → Set where
  ∈l-ˡ : ∀ {x xs} → x ∈l (x ∷ xs)
  ∈l-ʳ : ∀ {y x xs} → x ∈l xs → x ∈l (y ∷ xs)

-- candidate range: upto n = 0..n. Used at ● for the split lengths,
--   and at ★ for the REST-TOTALS: peeling a tree of length N ∸ j off
--   a total N leaves a forest of total j < N, so the recursive forest
--   search runs at a smaller total. (A peel always has a positive-
--   length head — zero-length trees add nothing and are dropped from
--   witness forests — so rest-totals stay below N.)
upto : ( n : ℕ ) → List ℕ
upto zero    = zero ∷ []
upto (suc n) = suc n ∷ upto n

-- helper: i ≤ n with i ≠ n forces suc i ≤ n.
≤-sep : ∀ { i n } → i ≤ n → ¬ ( i ≡ n ) → suc i ≤ n
≤-sep {zero} {zero}      z≤n      ¬e = ⊥-elim (¬e refl)
≤-sep {zero} {suc n}     z≤n      ¬e = s≤s z≤n
≤-sep {suc i} {suc n}    (s≤s i≤n) ¬e = s≤s (≤-sep i≤n (λ e → ¬e (cong suc e)))

-- ranges are exactly the bounded numbers (only these two directions
--   are used: ∈-upto feeds the none-certificates, ∈l-upto≤ feeds the
--   found-branches).
∈-upto : ∀ { i n } → i ≤ n → i ∈l upto n
∈-upto {n = zero}  z≤n       = ∈l-ˡ
∈-upto {i = zero} {suc n} z≤n       = ∈l-ʳ (∈-upto {i = zero} {n} z≤n)
∈-upto {i = suc i} {suc n} (s≤s {m = i} i≤n) with i ≟ n
... | yes refl = ∈l-ˡ
... | no ¬i≡n  = ∈l-ʳ (∈-upto (≤-sep i≤n ¬i≡n))

∈l-upto≤ : ∀ { i n } → i ∈l upto n → i ≤ n
∈l-upto≤ {n = zero}  ∈l-ˡ       = z≤n
∈l-upto≤ {n = suc n} ∈l-ˡ       = ≤-refl
∈l-upto≤ {n = suc n} (∈l-ʳ i∈l) = ≤-trans (∈l-upto≤ i∈l) (n≤1+n n)

∈l[] : ∀ { A : Set } { i : A } → i ∈l ([] {A = A}) → ⊥
∈l[] ()
```

## 2. The fuel bound

The bound must dominate the whole search recursion tree: nesting is
bounded by the regex depth `rd`, every level scans at most `n + 1`
candidates (one fuel each), and `★` peels at most `n` times. A cubic
margin over `n`, linear in `rd`, covers all of this with room to keep
the strict gaps §5 needs between `bnd` of a regex and `bnd` of its
subregexes.

```agda
-- Purpose: structural depth of a regex (a safe bound on nested search
--   steps). Used by: bnd, the gap lemmas.
rd : RE → ℕ
rd ε              = suc zero
rd ( $ c ` loc )  = suc zero
rd ( l + s ` loc ) = suc (rd l ⊔ rd s)
rd ( l ● s ` loc ) = suc (rd l ⊔ rd s)
rd ( m * nε ` loc ) = suc (rd m)

-- local: cubic margin (n+1)³.
cube : ℕ → ℕ
cube n = suc n * suc n * suc n

-- Purpose: the fuel that makes the search complete at length n, and
--   that every length-n parse tree of r fits into (atF-of, §5).
-- Used by: at-dec, atF-of, ferF-of.
bnd : ( r : RE ) → ( n : ℕ ) → ℕ
bnd r n = suc (suc (rd r)) * cube n

-- elementary facts used by the gap chains:

-- 1 ≤ cube n, hence 1 ≤ bnd r n (kills the fuel-zero clause of atF-of).
-- explicit implicits throughout: the left sides below reduce to the
-- numeral 1, and bare products with metavariables cannot unify with them.
cube≥1 : ( n : ℕ ) → suc zero ≤ cube n
cube≥1 n = *-mono-≤ {suc zero} {suc n * suc n} {suc zero} {suc n}
             (*-mono-≤ {suc zero} {suc n} {suc zero} {suc n}
                (s≤s z≤n) (s≤s z≤n))
             (s≤s z≤n)

bnd≥1 : ( r : RE ) ( n : ℕ ) → suc zero ≤ bnd r n
bnd≥1 r n = *-mono-≤ {suc zero} {suc (suc (rd r))} {suc zero} {cube n}
              (s≤s z≤n) (cube≥1 n)

¬1≤0 : suc zero ≤ zero → ⊥
¬1≤0 ()

-- `n + 1` and `suc n` are propositionally (not definitionally) equal.
+1≡suc : ( n : ℕ ) → n + suc zero ≡ suc n
+1≡suc n = trans (+-suc n zero) (cong suc (+-identityʳ n))

+2≡suc² : ( n : ℕ ) → n + suc (suc zero) ≡ suc (suc n)
+2≡suc² n = trans (+-suc n (suc zero))
                  (trans (cong suc (+-suc n zero))
                         (cong (λ z → suc (suc z)) (+-identityʳ n)))

-- cubes are monotone and jump by at least 1 strictly.
cube-mon : ∀ { j N } → j ≤ N → cube j ≤ cube N
cube-mon j≤N = *-mono-≤ (*-mono-≤ (s≤s j≤N) (s≤s j≤N)) (s≤s j≤N)

-- (M+2)³ ≥ (M+1)³ + 1: one strict step of the cube.
cube-step : ( M : ℕ ) → suc (cube M) ≤ cube (suc M)
cube-step M =
  ≤-trans
    (≤-trans
       (subst (λ z → suc (sq * suc M) ≤ z) eq1 (≤-refl {suc (sq * suc M)}))
       (+-monoʳ-≤ (sq * suc M) sq≥1))
    (≤-trans
       (subst (λ z → sq * suc M + sq ≤ z) (sym eqB) ≤-refl)
       (*-monoˡ-≤ (suc (suc M)) sq≤sq2))
  where
  sq = suc M * suc M
  eq1 : suc (sq * suc M) ≡ sq * suc M + suc zero
  eq1 = sym (+1≡suc (sq * suc M))
  sq≥1 : suc zero ≤ sq
  sq≥1 = *-mono-≤ {suc zero} {suc M} {suc zero} {suc M} (s≤s z≤n) (s≤s z≤n)
  eqB : sq * suc (suc M) ≡ sq * suc M + sq
  eqB = trans (*-suc sq (suc M)) (+-comm sq (sq * suc M))
  sq≤sq2 : sq ≤ suc (suc M) * suc (suc M)
  sq≤sq2 = *-mono-≤ {suc M} {suc (suc M)} {suc M} {suc (suc M)}
             (s≤s (n≤1+n M)) (s≤s (n≤1+n M))

-- strict cube gap: j < N forces suc (cube j) ≤ cube N.
cube-gap : ∀ { j N } → suc j ≤ N → suc (cube j) ≤ cube N
cube-gap {j} {zero}      ()
cube-gap {j} {suc N}     (s≤s j≤N) = ≤-trans (s≤s (cube-mon j≤N)) (cube-step N)

-- bnd is monotone in the length argument at fixed regex.
bnd≤ : ∀ { r j N } → j ≤ N → bnd r j ≤ bnd r N
bnd≤ {r} j≤N = *-monoʳ-≤ (suc (suc (rd r))) (cube-mon j≤N)

-- gap lemmas: a subregex's bnd, plus one unit, stays below the
--   parent's bnd. (i) bnd-gap: a strictly shallower regex at any
--   length up to n; (ii) bnd-gap<: the same regex at a strictly
--   smaller length; (iii) bnd-gap★: the star adds two units of slack.
bnd-gap : ∀ { r₁ r₂ n₁ n₂ } → suc (rd r₁) ≤ rd r₂ → n₁ ≤ n₂
        → suc (bnd r₁ n₁) ≤ bnd r₂ n₂
bnd-gap {r₁} {r₂} {n₁} {n₂} rd< n≤ =
  subst (λ z → z ≤ bnd r₂ n₂) (+1≡suc (bnd r₁ n₁))
    (≤-trans
       (+-monoˡ-≤ (suc zero) (*-monoʳ-≤ M₁ (cube-mon n≤)))
       (≤-trans
          (+-monoʳ-≤ (M₁ * cube n₂) (cube≥1 n₂))
          (subst (λ z → z ≤ bnd r₂ n₂) (sym eqc)
             (*-monoˡ-≤ (cube n₂) (s≤s (s≤s rd<))))))
  where
  M₁ = suc (suc (rd r₁))
  eqc : M₁ * cube n₂ + cube n₂ ≡ suc M₁ * cube n₂
  eqc = trans (+-comm (M₁ * cube n₂) (cube n₂)) refl

bnd-gap< : ∀ { r j N } → suc j ≤ N → suc (bnd r j) ≤ bnd r N
bnd-gap< {r} {j} {N} j≤N =
  subst (λ z → z ≤ bnd r N) (+1≡suc (bnd r j))
    (≤-trans
       (≤-trans
          (+-monoʳ-≤ (M * cube j) (s≤s z≤n))
          (subst (λ z → M * cube j + M ≤ z) (sym eqD) ≤-refl))
       (*-monoʳ-≤ M (cube-gap j≤N)))
  where
  M = suc (suc (rd r))
  eqD : M * suc (cube j) ≡ M * cube j + M
  eqD = trans (*-suc M (cube j)) (+-comm M (M * cube j))

bnd-gap★ : ∀ { m nε loc N } → suc zero ≤ N
         → suc (suc (bnd m N)) ≤ bnd ( m * nε ` loc ) N
bnd-gap★ {m} {nε} {loc} {suc N} _ =
  subst (λ z → z ≤ bnd ( m * nε ` loc ) (suc N))
        (+2≡suc² (M * cube (suc N)))
    (≤-trans
       (+-monoʳ-≤ (M * cube (suc N)) 2≤cube)
       (subst (λ z → M * cube (suc N) + cube (suc N) ≤ z) eqG ≤-refl))
  where
  M = suc (suc (rd m))
  leg1 : suc (suc N) ≤ suc (suc N) * suc (suc N)
  leg1 = subst (λ z → z ≤ suc (suc N) * suc (suc N))
           (*-identityʳ (suc (suc N)))
           (*-monoʳ-≤ (suc (suc N)) {suc zero} {suc (suc N)} (s≤s z≤n))
  leg2 : suc (suc N) * suc (suc N) ≤ cube (suc N)
  leg2 = subst (λ z → z ≤ cube (suc N))
           (*-identityʳ (suc (suc N) * suc (suc N)))
           (*-monoʳ-≤ (suc (suc N) * suc (suc N)) {suc zero} {suc (suc N)}
              (s≤s z≤n))
  2≤cube : suc (suc zero) ≤ cube (suc N)
  2≤cube = ≤-trans (s≤s (s≤s z≤n)) (≤-trans leg1 leg2)
  eqG : M * cube (suc N) + cube (suc N) ≡ suc M * cube (suc N)
  eqG = trans (+-comm (M * cube (suc N)) (cube (suc N))) refl
```

## 3. The bounded search space

`AtF f r n` is the unfolding of "tree of r of length n" in which
every subcall stays below `f` steps: its constructors mirror the
regex structure and split/peel lengths exactly as the search below
does. Being a data type, its negation is a plain function — this is
what makes the search's `none` branches provable at variable fuel.
`FerF f m nε N` is the forest analogue: a nonempty forest peels a
head of length `suc N ∸ j` and a tail of total `j ≤ N`; peels are
always positive-length (every star body is ε-free), which is what
keeps the recursion well founded.

```agda
mutual
  data AtF : ( f : ℕ ) ( r : RE ) ( n : ℕ ) → Set where
    atF-ε : ∀ { f n } → n ≡ zero → AtF (suc f) ε n
    atF-$ : ∀ { f c loc n } → n ≡ suc zero → AtF (suc f) ( $ c ` loc ) n
    atF-ˡ : ∀ { f l s loc n } → AtF f l n → AtF (suc f) ( l + s ` loc ) n
    atF-ʳ : ∀ { f l s loc n } → AtF f s n → AtF (suc f) ( l + s ` loc ) n
    atF-● : ∀ { f l s loc n i } → i ≤ n → AtF f l i → AtF f s (n ∸ i)
          → AtF (suc f) ( l ● s ` loc ) n
    atF-★ : ∀ { f m nε loc N } → FerF f m nε N → AtF (suc f) ( m * nε ` loc ) N
  data FerF : ( f : ℕ ) ( m : RE ) → ( nε : ε∉ m ) → ( N : ℕ ) → Set where
    ferF-[] : ∀ { f m nε } → FerF f m nε zero
    ferF-∷ : ∀ { f m nε N j } → j ≤ N → AtF f m (suc N ∸ j) → FerF f m nε j
           → FerF (suc f) m nε (suc N)

-- the space is empty at fuel zero (all constructors add a step).
atF⊥ : ∀ { r n } → AtF zero r n → ⊥
atF⊥ ()
ferF⊥ : ∀ { m nε N } → FerF zero m nε (suc N) → ⊥
ferF⊥ ()
-- Every bounded unfolding realizes an actual tree / forest.
-- Used by: at-dec (the yes-branch).
mutual
  atF-✓ : ∀ { f r n } → AtF f r n → At r n
  atF-✓ (atF-ε eq) = ( EmptyU , trans refl (sym eq) )
  atF-✓ {r = $ c ` loc} (atF-$ eq) = ( LetterU {loc = loc} c , trans refl (sym eq) )
  atF-✓ {r = l + s ` loc} (atF-ˡ α) with atF-✓ α
  ... | ( t , eqt ) = ( LeftU {l} {s} {loc} t
                      , trans (flat-LeftU-len {l} {s} {loc} {t}) eqt )
  atF-✓ {r = l + s ` loc} (atF-ʳ β) with atF-✓ β
  ... | ( u , equ ) = ( RightU {l} {s} {loc} u
                      , trans (flat-RightU-len {l} {s} {loc} {u}) equ )
  atF-✓ {r = l ● s ` loc} (atF-● {i = i} i≤n α β)
    with atF-✓ α | atF-✓ β
  ...   | ( t , eqt ) | ( u , equ )
    = ( PairU {l} {s} {loc} t u
      , trans (flat-PairU-len {l} {s} {loc} {t} {u})
          (trans (cong₂ _+_ eqt equ) (m+[n∸m]≡n i≤n)) )
  atF-✓ {r = m * nε ` loc} (atF-★ φ) with ferF-✓ φ
  ...   | ( fs , eqw ) = ( ListU {m} {nε} {loc} fs
                         , trans (len-ListU {m} {nε} {loc} fs) eqw )
  ferF-✓ : ∀ { f m nε N } → FerF f m nε N → ForestF m nε N
  ferF-✓ ferF-[] = ( [] , refl )
  ferF-✓ {m = m} {nε = nε} {N = suc tot} (ferF-∷ {N = tot} {j = j} j≤tot α φ)
    with atF-✓ {r = m} α | ferF-✓ φ
  ...   | ( t , eqt ) | ( fs , eqw )
    = ( t ∷ fs
      , trans (cong₂ _+_ eqt eqw)
          (m∸n+n≡m (≤-trans j≤tot (n≤1+n tot))) )
```

## 4. The search

All four functions take the fuel first and every call into the block
carries the pattern predecessor, so the block terminates. Each returns
its own evidence: the unfolding it built, or the negation assembled
from the candidate scan — a `combine` helper consumes the sub-search
results as ARGUMENTS, so every case analysis in the program is on
data (MinGap's `srch`/`combine` pattern; no `with`-application of the
recursive calls appears inside a clause body). Both verdicts are
sound at every fuel: `found` carries `AtF` data, `none` refutes `AtF`
(fuel zero included — the space is empty there, `atF⊥`).

```agda
data Ev-at : ( f : ℕ ) ( r : RE ) ( n : ℕ ) → Set where
  found : ∀ { f : ℕ } { r : RE } { n : ℕ } → ( α : AtF f r n ) → Ev-at f r n
  none  : ∀ { f : ℕ } { r : RE } { n : ℕ } → ( ¬p : ¬ (AtF f r n) )
        → Ev-at f r n

data Ev-fer : ( f : ℕ ) ( m : RE ) → ( nε : ε∉ m ) → ( N : ℕ ) → Set where
  found : ∀ { f : ℕ } { m : RE } { nε : ε∉ m } { N : ℕ }
    → ( φ : FerF f m nε N ) → Ev-fer f m nε N
  none  : ∀ { f : ℕ } { m : RE } { nε : ε∉ m } { N : ℕ }
    → ( ¬p : ¬ (FerF f m nε N) ) → Ev-fer f m nε N

-- candidate-scan evidence for ● over the list `is` of split lengths
data Ev-● : ( f : ℕ ) ( l s : RE ) ( n : ℕ ) → ( is : List ℕ ) → Set where
  found : ∀ { f : ℕ } { l s : RE } { n : ℕ } { is : List ℕ } { i : ℕ }
    → i ∈l is → AtF f l i → AtF f s (n ∸ i) → Ev-● f l s n is
  none  : ∀ { f : ℕ } { l s : RE } { n : ℕ } { is : List ℕ }
    → (( i : ℕ ) → i ∈l is → AtF f l i → AtF f s (n ∸ i) → ⊥)
    → Ev-● f l s n is

-- candidate-scan evidence for ★ over the list `js` of rest-totals
data Ev-★ : ( f : ℕ ) ( m : RE ) ( nε : ε∉ m ) ( N : ℕ )
  → ( js : List ℕ ) → Set where
  found : ∀ { f : ℕ } { m : RE } { nε : ε∉ m } { N : ℕ } { js : List ℕ }
    { j : ℕ }
    → j ∈l js → AtF f m (N ∸ j) → FerF f m nε j → Ev-★ f m nε N js
  none  : ∀ { f : ℕ } { m : RE } { nε : ε∉ m } { N : ℕ } { js : List ℕ }
    → (( j : ℕ ) → j ∈l js → AtF f m (N ∸ j) → FerF f m nε j → ⊥)
    → Ev-★ f m nε N js

-- combine helpers: consume head-candidate evidence and tail-scan
-- evidence, produce the whole-list evidence.
combine● : { f : ℕ } ( l s : RE ) ( n x : ℕ ) ( xs : List ℕ )
  → Ev-at f l x → Ev-at f s (n ∸ x)
  → Ev-● f l s n xs → Ev-● f l s n (x ∷ xs)
combine● l s n x xs (found α) (found β) tail = found ∈l-ˡ α β
combine● l s n x xs (found α) (none ¬q) (found i∈l α₂ β₂)
  = found (∈l-ʳ i∈l) α₂ β₂
combine● l s n x xs (found α) (none ¬q) (none ¬c)
  = none (λ { i (∈l-ˡ {x = .i}) α₁ β₁ → ¬q β₁
            ; i (∈l-ʳ i∈l)      α₁ β₁ → ¬c i i∈l α₁ β₁ })
combine● l s n x xs (none ¬p) e₂ (found i∈l α₂ β₂)
  = found (∈l-ʳ i∈l) α₂ β₂
combine● l s n x xs (none ¬p) e₂ (none ¬c)
  = none (λ { i (∈l-ˡ {x = .i}) α₁ β₁ → ¬p α₁
            ; i (∈l-ʳ i∈l)      α₁ β₁ → ¬c i i∈l α₁ β₁ })

combine★ : { f : ℕ } ( m : RE ) ( nε : ε∉ m ) ( N x : ℕ ) ( xs : List ℕ )
  → Ev-at f m (N ∸ x) → Ev-fer f m nε x
  → Ev-★ f m nε N xs → Ev-★ f m nε N (x ∷ xs)
combine★ m nε N x xs (found α) (found φ) tail = found ∈l-ˡ α φ
combine★ m nε N x xs (found α) (none ¬q) (found j∈l α₂ φ₂)
  = found (∈l-ʳ j∈l) α₂ φ₂
combine★ m nε N x xs (found α) (none ¬q) (none ¬c)
  = none (λ { j (∈l-ˡ {x = .j}) α₁ φ₁ → ¬q φ₁
            ; j (∈l-ʳ j∈l)      α₁ φ₁ → ¬c j j∈l α₁ φ₁ })
combine★ m nε N x xs (none ¬p) e₂ (found j∈l α₂ φ₂)
  = found (∈l-ʳ j∈l) α₂ φ₂
combine★ m nε N x xs (none ¬p) e₂ (none ¬c)
  = none (λ { j (∈l-ˡ {x = .j}) α₁ φ₁ → ¬p α₁
            ; j (∈l-ʳ j∈l)      α₁ φ₁ → ¬c j j∈l α₁ φ₁ })

mutual
-- Purpose: search AtF f r n: a length-n tree unfolding of r.
-- Used by: at-dec, the ●/★ scans, atF-of's mutual block is independent.
  at?e : ( f : ℕ ) → ( r : RE ) → ( n : ℕ ) → Ev-at f r n
  at?e zero r n = none atF⊥
  at?e (suc f) ε n with n ≟ zero
  ... | yes refl = found (atF-ε refl)
  ... | no ¬n    = none (λ { (atF-ε eq) → ¬n eq })
  at?e (suc f) ( $ c ` loc ) n with n ≟ suc zero
  ... | yes refl = found (atF-$ refl)
  ... | no ¬n    = none (λ { (atF-$ eq) → ¬n eq })
  at?e (suc f) ( l + s ` loc ) n with at?e f l n
  ... | found α = found (atF-ˡ α)
  ... | none ¬p with at?e f s n
  ...   | found β = found (atF-ʳ β)
  ...   | none ¬q = none (λ { (atF-ˡ α) → ¬p α ; (atF-ʳ β) → ¬q β })
  at?e (suc f) ( l ● s ` loc ) n with pick●-e f l s n (upto n)
  ... | found i∈l α β = found (atF-● (∈l-upto≤ i∈l) α β)
  ... | none ¬c = none (λ { (atF-● {i = i} i≤n α β)
                          → ¬c i (∈-upto i≤n) α β })
  at?e (suc f) ( m * nε ` loc ) n with fore?e f m nε n
  ... | found φ = found (atF-★ φ)
  ... | none ¬c = none (λ { (atF-★ φ) → ¬c φ })

-- Purpose: search FerF f m nε N: star-forest unfoldings of total N.
-- Used by: at?e (★ clause), the ★ scan.
  fore?e : ( f : ℕ ) → ( m : RE ) → ( nε : ε∉ m ) → ( N : ℕ )
    → Ev-fer f m nε N
  fore?e f m nε zero = found ferF-[]
  fore?e zero m nε (suc N) = none ferF⊥
  fore?e (suc f) m nε (suc N) with pick★-e f m nε (suc N) (upto N)
  ... | found j∈l α φ = found (ferF-∷ (∈l-upto≤ j∈l) α φ)
  ... | none ¬c = none (λ { (ferF-∷ {j = i} i≤N α φ)
                          → ¬c i (∈-upto i≤N) α φ })

-- the ● scan: candidate split lengths.
  pick●-e : ( f : ℕ ) → ( l s : RE ) → ( n : ℕ ) → ( is : List ℕ )
    → Ev-● f l s n is
  pick●-e zero l s n is = none (λ i i∈l α β → atF⊥ α)
  pick●-e (suc f) l s n [] = none (λ i i∈l α β → ∈l[] i∈l)
  pick●-e (suc f) l s n (x ∷ xs)
    = combine● l s n x xs (at?e (suc f) l x) (at?e (suc f) s (n ∸ x))
        (pick●-e (suc f) l s n xs)

-- the ★ scan: candidate rest-totals.
  pick★-e : ( f : ℕ ) → ( m : RE ) → ( nε : ε∉ m ) → ( N : ℕ )
    → ( js : List ℕ ) → Ev-★ f m nε N js
  pick★-e zero m nε N js = none (λ j j∈l α φ → atF⊥ α)
  pick★-e (suc f) m nε N [] = none (λ j j∈l α φ → ∈l[] j∈l)
  pick★-e (suc f) m nε N (x ∷ xs)
    = combine★ m nε N x xs (at?e (suc f) m (N ∸ x)) (fore?e (suc f) m nε x)
        (pick★-e (suc f) m nε N xs)
```

## 5. Completeness: every real tree fits in the budget

`atF-of` / `ferF-of`: a tree of r of length n unfolds at fuel
`bnd r n`; a forest of total N unfolds at fuel `suc (suc (bnd m N))`
(the star node spends one unit for its `At` step and one unit of
margin so the head of a one-element forest fits). The gap lemmas of
§2 give the fuel descent; `atF-↑≤` (fuel weakening) absorbs all the
slack. With it, `at-dec` is correct unconditionally: a real tree
would give an `AtF` at fuel `bnd r n`, refuting the `none` evidence.

```agda
-- arithmetic helpers for the ★ case (∸ 1 and ∸ k cancellations).
eqp-num : ( x : ℕ ) → suc zero ≤ x → suc (x ∸ suc zero) ≡ x
eqp-num x 1≤x = trans (sym (+1≡suc (x ∸ suc zero))) (m∸n+n≡m 1≤x)

≤-∸ : ∀ { k w } → suc w ≤ k → suc zero ≤ k ∸ w
≤-∸ {suc k} {zero}     _         = s≤s z≤n
≤-∸ {suc k} {suc w}    (s≤s w≤k) = ≤-∸ w≤k

-- suc k ∸ w ≡ suc (k ∸ w) when w ≤ k (∸ only cancels through suc on
--   both sides).
∸-suc-suc : ( k w : ℕ ) → w ≤ k → suc k ∸ w ≡ suc (k ∸ w)
∸-suc-suc zero .zero z≤n       = refl
∸-suc-suc (suc k) zero _       = refl
∸-suc-suc (suc k) (suc w) (s≤s w≤k) = ∸-suc-suc k w w≤k

-- every star-body tree has positive length (len≥1), so its length is
--   suc of its predecessor.
eqp : ∀ { r : RE } → ( nε : ε∉ r ) → ( u : U r )
    → suc (lenU u ∸ suc zero) ≡ lenU u
eqp nε u = eqp-num (lenU u) (len≥1 nε u)

-- one-step fuel weakening (mutual).
mutual
  atF-↑ : ∀ { f r n } → AtF f r n → AtF (suc f) r n
  atF-↑ (atF-ε eq) = atF-ε eq
  atF-↑ (atF-$ eq) = atF-$ eq
  atF-↑ (atF-ˡ α) = atF-ˡ (atF-↑ α)
  atF-↑ (atF-ʳ β) = atF-ʳ (atF-↑ β)
  atF-↑ (atF-● i≤n α β) = atF-● i≤n (atF-↑ α) (atF-↑ β)
  atF-↑ (atF-★ φ) = atF-★ (ferF-↑ φ)
  ferF-↑ : ∀ { f m nε N } → FerF f m nε N → FerF (suc f) m nε N
  ferF-↑ ferF-[] = ferF-[]
  ferF-↑ (ferF-∷ j≤N α φ) = ferF-∷ j≤N (atF-↑ α) (ferF-↑ φ)

-- k-step weakening, then cast to any larger fuel.
mutual
  atF-+ : ( k : ℕ ) { f : ℕ } { r : RE } { n : ℕ } → AtF f r n → AtF (f + k) r n
  atF-+ zero {f} {r} {n} α = subst (λ z → AtF z r n) (sym (+-identityʳ f)) α
  atF-+ (suc k) {f} {r} {n} α = subst (λ z → AtF z r n) (sym (+-suc f k))
                                  (atF-↑ (atF-+ k α))
  ferF-+ : ( k : ℕ ) { f : ℕ } { m : RE } { nε : ε∉ m } { N : ℕ }
    → FerF f m nε N → FerF (f + k) m nε N
  ferF-+ zero {f} {m} {nε} {N} φ =
    subst (λ z → FerF z m nε N) (sym (+-identityʳ f)) φ
  ferF-+ (suc k) {f} {m} {nε} {N} φ =
    subst (λ z → FerF z m nε N) (sym (+-suc f k)) (ferF-↑ (ferF-+ k φ))

atF-↑≤ : ∀ { f g r n } → f ≤ g → AtF f r n → AtF g r n
atF-↑≤ {f} {g} {r} {n} f≤g α =
  subst (λ z → AtF z r n) (m+[n∸m]≡n f≤g) (atF-+ (g ∸ f) α)

ferF-↑≤ : ∀ { f g m nε N } → f ≤ g → FerF f m nε N → FerF g m nε N
ferF-↑≤ {f} {g} {m} {nε} {N} f≤g φ =
  subst (λ z → FerF z m nε N) (m+[n∸m]≡n f≤g) (ferF-+ (g ∸ f) φ)

-- the head length of a forest, minus one, and the rest-total:
--   suc ((ℓ ∸ 1) + w) ≡ ℓ + w for positive ℓ.
head-suc : ( ℓ w : ℕ ) → suc zero ≤ ℓ
         → suc ((ℓ ∸ suc zero) + w) ≡ ℓ + w
head-suc ℓ w 1≤ℓ = cong (λ z → z + w) (eqp-num ℓ 1≤ℓ)

-- suc x ≤ X → x ≤ X ∸ 1 (≤-pred needs syntactic suc on the right).
≤-∸1 : ∀ { x X } → suc x ≤ X → x ≤ X ∸ suc zero
≤-∸1 {x} {zero}    ()
≤-∸1 {x} {suc X}   p = ≤-pred p

-- the fuel fit used at the ★ node: the body budget, minus the two
--   units the star constructor adds, still fits under the parent's
--   budget minus one (the star's own step).
bnd-fit★ : ∀ { m nε loc N } → suc zero ≤ N
         → bnd m N ≤ bnd ( m * nε ` loc ) N ∸ suc (suc zero)
bnd-fit★ {m} {nε} {loc} {N} 1≤N =
  ≤-∸1 (≤-∸1 (bnd-gap★ {m} {nε} {loc} {N} 1≤N))

-- and one unit less is enough for the forest statement:
bnd-fit★¹ : ∀ { m nε loc N } → suc zero ≤ N
          → suc (bnd m N) ≤ bnd ( m * nε ` loc ) N ∸ suc zero
bnd-fit★¹ {m} {nε} {loc} {N} 1≤N =
  ≤-pred (bnd-gap★ {m} {nε} {loc} {N} 1≤N)

-- the two remaining fuel fits (the + and ● children).
bnd-fit+ : ∀ { l s loc n } → suc (bnd l n) ≤ bnd ( l + s ` loc ) n
bnd-fit+ {l} {s} {loc} {n} =
  bnd-gap {l} {l + s ` loc} {n} {n} (s≤s (m≤m⊔n (rd l) (rd s))) ≤-refl

bnd-fit+ʳ : ∀ { l s loc n } → suc (bnd s n) ≤ bnd ( l + s ` loc ) n
bnd-fit+ʳ {l} {s} {loc} {n} =
  bnd-gap {s} {l + s ` loc} {n} {n} (s≤s (m≤n⊔m (rd l) (rd s))) ≤-refl

bnd-fit● : ∀ { l s loc n i } → i ≤ n → suc (bnd l i) ≤ bnd ( l ● s ` loc ) n
bnd-fit● {l} {s} {loc} {n} {i} i≤n =
  bnd-gap {l} {l ● s ` loc} {i} {n} (s≤s (m≤m⊔n (rd l) (rd s))) i≤n

bnd-fit●ʳ : ∀ { l s loc n j } → j ≤ n → suc (bnd s j) ≤ bnd ( l ● s ` loc ) n
bnd-fit●ʳ {l} {s} {loc} {n} {j} j≤n =
  bnd-gap {s} {l ● s ` loc} {j} {n} (s≤s (m≤n⊔m (rd l) (rd s))) j≤n

mutual
-- Purpose: every parse tree of r and length n has an unfolding at the
--   budget fuel. Used by: at-dec (the no-branch).
  atF-of : ∀ { r n } → ( t : U r ) → lenU {r} t ≡ n → AtF (bnd r n) r n
  atF-of {r = ε} EmptyU eqt = atF-ε (sym eqt)
  atF-of {r = $ c ` loc} (LetterU c) eqt = atF-$ (sym eqt)
  atF-of {r = l + s ` loc} {n} (LeftU t) eqt =
    atF-ˡ (atF-↑≤ (≤-pred (bnd-fit+ {l} {s} {loc} {n}))
            (atF-of t (trans (flat-LeftU-len {l} {s} {loc} {t}) eqt)))
  atF-of {r = l + s ` loc} {n} (RightU u) eqt =
    atF-ʳ (atF-↑≤ (≤-pred (bnd-fit+ʳ {l} {s} {loc} {n}))
            (atF-of u (trans (flat-RightU-len {l} {s} {loc} {u}) eqt)))
  atF-of {r = l ● s ` loc} {n} (PairU t u) eqt = atF-● i≤n α' β'
    where
    i = lenU t
    eqt' : i + lenU u ≡ n
    eqt' = trans (sym (flat-PairU-len {l} {s} {loc} {t} {u})) eqt
    i≤n : i ≤ n
    i≤n = subst (λ z → i ≤ z) eqt' (m≤m+n i (lenU u))
    α' = atF-↑≤ (≤-pred (bnd-fit● {l} {s} {loc} {n} {i} i≤n))
          (atF-of t refl)
    e2 : lenU u ≡ n ∸ i
    e2 = trans (sym (m+n∸m≡n i (lenU u))) (cong (λ z → z ∸ i) eqt')
    β' = atF-↑≤ (≤-pred (bnd-fit●ʳ {l} {s} {loc} {n} {lenU u}
                     (subst (λ z → lenU u ≤ z) eqt'
                        (m≤n+m (lenU u) i))))
          (subst (λ z → AtF (bnd s (lenU u)) s z) e2 (atF-of u refl))
  atF-of {r = m * nε ` loc} {n} (ListU (t ∷ ts)) eqt =
    subst (λ z → AtF (bnd (m * nε ` loc) z) (m * nε ` loc) z) eqN2
      (atF-★ (ferF-↑≤ (bnd-fit★¹ {m} {nε} {loc} {suc N₀} (s≤s z≤n))
                 (ferF-of {m} {nε} {suc N₀} (t ∷ ts) eqw')))
    where
    ℓ = lenU t
    w = wlen ts
    N₀ = (ℓ ∸ suc zero) + w
    1≤ℓ = len≥1 nε t
    eqN2 : suc N₀ ≡ n
    eqN2 = trans (head-suc ℓ w 1≤ℓ) (trans (sym (len-ListU {m} (t ∷ ts))) eqt)
    eqw' : wlen (t ∷ ts) ≡ suc N₀
    eqw' = trans (trans (sym (len-ListU {m} (t ∷ ts))) eqt) (sym eqN2)
  atF-of {r = m * nε ` loc} (ListU []) eqt =
    subst (λ z → AtF (bnd (m * nε ` loc) z) (m * nε ` loc) z) eqt
      (atF-★ ferF-[])

-- Purpose: every star forest of total N unfolds one fuel above the
--   body budget at total N. Used by: atF-of (★ clause).
  ferF-of : ∀ { m nε N } → ( fs : List (U m) ) → wlen {m} fs ≡ N
          → FerF (suc (bnd m N)) m nε N
  ferF-of {m} {nε} {N} [] eqw =
    subst (λ z → FerF (suc (bnd m z)) m nε z) eqw ferF-[]
  ferF-of {m} {nε} {N} (t ∷ ts) eqw =
    subst (λ z → FerF (suc (bnd m z)) m nε z) eqN2
      (ferF-∷ w≤N₀ α' φ')
    where
    ℓ = lenU t
    w = wlen ts
    N₀ = (ℓ ∸ suc zero) + w
    1≤ℓ = len≥1 nε t
    w≤N₀ : w ≤ N₀
    w≤N₀ = m≤n+m w (ℓ ∸ suc zero)
    eqN2 : suc N₀ ≡ N
    eqN2 = trans (head-suc ℓ w 1≤ℓ) eqw
    ℓ≤sucN₀ : ℓ ≤ suc N₀
    ℓ≤sucN₀ = subst (λ z → z ≤ suc N₀) (eqp-num ℓ 1≤ℓ)
                (s≤s (m≤m+n (ℓ ∸ suc zero) w))
    eqNW : N₀ ∸ w ≡ ℓ ∸ suc zero
    eqNW = trans (cong (λ z → z ∸ w) (+-comm (ℓ ∸ suc zero) w))
                 (m+n∸m≡n w (ℓ ∸ suc zero))
    eqslot : ℓ ≡ suc N₀ ∸ w
    eqslot = trans (sym (eqp-num ℓ 1≤ℓ))
               (trans (sym (cong suc eqNW)) (sym (∸-suc-suc N₀ w w≤N₀)))
    α' = atF-↑≤ (bnd≤ {m} {ℓ} {suc N₀} ℓ≤sucN₀)
          (subst (λ z → AtF (bnd m ℓ) m z) eqslot (atF-of t refl))
    eqws : suc (bnd m w) ≤ bnd m (suc N₀)
    eqws = bnd-gap< {m} {w} {suc N₀} (s≤s w≤N₀)
    φ' = ferF-↑≤ eqws (ferF-of ts refl)

-- Purpose: decides "r has a parse tree of length n", for every r, n.
-- Used by: the window decisions (next module), the ★/●/⁠+ composition.
at-dec : ( r : RE ) → ( n : ℕ ) → Dec (At r n)
at-dec r n with at?e (bnd r n) r n
... | found α = yes (atF-✓ α)
... | none ¬p = no λ { (t , eqt) → ¬p (atF-of t eqt) }
```

## 6. Machine checks

End-to-end tests of `at-dec` on the example regexes: `b2b` from
StarBound, a star over it, and a concatenation with that star. The
verdict of a `Dec` value is observed through `is-yes`/`is-no`, so each
check is an inhabitation the type checker proves by evaluating the
search (the yes-cases also exercise the §5 budget: the tree only
answers `found` because `bnd` really covers it).

```agda
is-yes : ∀ { p : Set } → Dec p → Set
is-yes (yes _) = ⊤
is-yes (no  _) = ⊥

is-no : ∀ { p : Set } → Dec p → Set
is-no (yes _) = ⊥
is-no (no  _) = ⊤

nε-b2b : ε∉ b2b
nε-b2b = ε∉fst ε∉$

b2b★ : RE
b2b★ = b2b * nε-b2b ` 200

m-★ : RE
m-★ = b2b ● b2b★ ` 201

-- b2b has exactly one tree, of length 2.
chk-b2b-2 : is-yes (at-dec b2b 2)
chk-b2b-2 = tt
chk-b2b-3 : is-no (at-dec b2b 3)
chk-b2b-3 = tt

-- b2b★ realises exactly the even lengths 0, 2, 4, ...
chk-b2b★-0 : is-yes (at-dec b2b★ 0)
chk-b2b★-0 = tt
chk-b2b★-6 : is-yes (at-dec b2b★ 6)
chk-b2b★-6 = tt
chk-b2b★-5 : is-no (at-dec b2b★ 5)
chk-b2b★-5 = tt

-- b2b ● b2b★ realises exactly the even lengths ≥ 2.
chk-m-★-8 : is-yes (at-dec m-★ 8)
chk-m-★-8 = tt
chk-m-★-9 : is-no (at-dec m-★ 9)
chk-m-★-9 = tt
```
