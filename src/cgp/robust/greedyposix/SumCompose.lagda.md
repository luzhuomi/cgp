# SumCompose: MGP/DGP composition at `+` nodes

MinGap computes `MGP`/`DGP` at star-free regexes (§3), at star roots
and at `●` over a derivation-free left factor (§6). This module adds
the remaining composition it can close: the `+` node, plus the missing
`●` case where the right factor has NO ordered pair at all. MinGap
cannot host either — `WindowDecide` (the window/min-diff decisions)
already depends on MinGap — so they live here, on top of both.

At `(l + s)` the NRP families are complete by head shape
(`der-+LL`/`der-+RR`/`choice-lr`/`no-ᵍ-+RL`, Descend §2):

    NRP (l + s)  =  liftₗ(NRP l)  ⊎  liftᵣ(NRP s)  ⊎  Pair₂ l s

so with each child's status KNOWN (`KGap r = MGP r ⊎ ¬ NRP r`) the
node value needs one more number: the cross minimum `min { |u| ∸ |v| :
u ∈ l , v ∈ s , |v| ≤ |u| }` — exactly `WindowDecide`'s `MinD`,
decidable whenever either side is bounded (`minDiff⊎-lb?` /
`minDiff⊎-rb?`). The DNP families differ in one point: the `choice-lr`
cross is ALWAYS ordered (so it never feeds DNP), but the reversed
`RightU/LeftU` pair is NEVER ordered (`no-ᵍ-+RL`) — an unconditional
DNP family, whose minimum is realized by the `maxLen`-witness of `s`
against the `minTree` of `l` (0 when `s` is unbounded). Hence
`DGP (l + s)` exists UNCONDITIONALLY once both child statuses are
known.

`nothing` from `KnownM?`/`KnownD?` below is a DON'T-KNOW; it is never
claimed to be the exact no-verdict — and NO constructed shape reaches
one any more: the last pinned instance (§7 (25), a `+` of two
UNBOUNDED sides described as concatenation sides, window at the PAIR
of concatenation sides) now PUBLISHES — every side carries a DESCENT
DATUM (`desc-cls`, Semilinear §8) and the window at the pair is
decided at the product of the two sides' periods (`win-cc`); §7 (25)
answers `0`. The `⊕`-over-union descriptor
stall of the previous increment is also CLOSED (§7 (24) publishes). The
§7 (21)–(23)
batteries all publish: at those instances the zero rules outrank the
side consumer, §7 (23)). The rule COVERAGE that
still has holes is recorded in §8: at `●` with a RELATED left, the
case where the exact-distance search finds no pair of right trees at
the needed SIGNED difference and the node is not star-free — the
search DECIDES the pair-distance question for a bounded right factor
(and period-multiples at a star, Semilinear §8), but the general
verdict over the two length sets is open (§6.1), and after a
refutation the POSITIVE minimum is computed only at a bare-star left
with a bounded right (§6.2) — possibly PADDED by a bounded star-free
factor (§6.2-bis) or TRAILED by a star-free spine (§6.2-ter;
§6.2-quater covers spines WITH related pairs through PAIR-SET records
with two independent star forests; multi-star spines never reach the
refutation — they read 0 by zero-propagation, §7 (22)) — or at a
star-free left — every one of its
ordered pairs, length-ordered or deficit — against a pump-side right,
or a MIXED UNION: one pumped leaf, possibly NESTED inside the `+`
spine, beside bounded branches (§6.3). Everything the
structural rules can reach — the
zero-minimum propagations of the `seq₁`/`seq₂`/injection lifts (a
gap-0 pair is automatically minimal, so those need no window at all),
the exact-distance balance of §6.1 (a related left pair — ordered or
DEFICIT — balanced against a realisable tree pair of the right), the
positive-minimum record scans of §6.2 and §6.3, the
derivation-free `●` lefts on BOTH sides, the exact star-free
enumerations — is decided.

§6.5 assembles these pieces into the HEADLINE: partial decision
procedures `dec-Short?`/`dec-Long?`/`dec-Iso?` (`Maybe`-valued on
purpose — `nothing` is a don't-know, and its exact shapes are listed
in §6.5). The `+`/`●`/`★` recursions use only IFFs and decisions
proved here or in Descend/MinGap/StarBound; the `yes` side of
`dec-Iso?` additionally needs a pair-wise greedy order decision
`der-≟` (recursion on the TREE shapes, so no star-free proof is
required) to run posix derivations back into greedy ones.

FILE SPLIT. This file is the BASE: §1-§6.4, the compositions and the
search machinery. The headline assembly (§6.5, with the TOTALITY and
TOTALITY-M notes) and the status of the criterion (§8) live in
`cgp.robust.greedyposix.SumDriver`, which imports and re-exports this
module; the §7 machine-check battery lives in
`cgp.robust.greedyposix.SumTests`. The section numbers are UNCHANGED
and name sections of this ONE document wherever they live - a
"`§7 (23)`" comment here means the (23) block of `SumTests`. This is a
BUILD change, not a theory change: with the base compiled once into an
interface, editing the driver or the battery no longer re-checks these
7 600 lines.


```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumCompose where
```

```agda
import cgp.RE as RE
open RE using ( RE; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck
  using ( tri; ShortPair; LongPair
        ; short→noniso₁; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.Iso as IsoMod

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; anyTree; wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; sp-★-nrp; lp-★-dnp; inv-★-der; tree-≟; dnp-★ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; dec-ᵍ
        ; sf-ε; sf-$; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; dnp?; nrp?
        ; dnp-+; dnp-●?; dnp-★?
        ; sp-●-right
        ; ShortPair-+→; ShortPair-+←ˡ; ShortPair-+←ʳ; ShortPair-+←×
        ; LongPair-+→; LongPair-+←ˡ; LongPair-+←ʳ; LongPair-+←×
        ; CrossShort; crossShort?; descend-●; descend-●-narrow
        ; TopShort●; TopShort-●→; topShort→crossSS
        ; descendLP-●; descendLP-●-narrow
        ; TopLong●; TopLong-●→; topLong→crossSS
        ; sp-●-liftL; sp-●-liftR; lp-●-liftL; lp-●-liftR
        ; sp-★-lift; lp-★-lift; no-ᵍ-nil-nil; no-RP-ε; no-RP-$
        ; len-single)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; DGP; mgpSR; dgpSR; ¬nrp; ¬dnp; mgpZ?; dgpZ?
        ; allTrees; allTrees∈; allPairs; allPairs∈; b2b★; mgp-●ʳ
        ; nrp-●ʳ-pad; gap-●-pad
        ; inv-NRP-●; inv-NRP-●ˢ; ★-min-bound; ★-der-diff
        ; srch; SR; found; none; ∈l-ˡ; ∈l-ʳ; ∈l-map
        ; dgp-●ʳ; inv-DNP-●; uniq?; gapP; dgapP; lb-DNP-●
        ; Uniq; uniq-ε; uniq-$; uniq-●; dnp-●ˡ-pad
        ; lb-DNP-●-pairR; ∸-ext
        ; dnp-●ʳ-pad-self; dgap-●-pad-self; dnp-●ˡ-pad²; dgap-●-pad²
        ; flatVal; flatVal?; mgp-●ˡ-flat; inv-NRP-●ˡ-flat
        ; dgp-●ˡ-uniq; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0
        ; resid-●?; residLP-●?; residLP-fit?)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; Pair₂; gapped; MinD; pair-of-win
        ; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using (lenU; at-dec; ≤-sep)

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear
  using ( lenSL; Sem; Sem-side; WindowSide?; pair₂-ub; minDiff-ub?
        ; minDiff-ub?-just; posVal; posVal-lenSL-known
        ; exact-∀; ok; fail
        ; Dist?; realize; realize-Tot; Sem-dec; minVal
        ; repl; AllP-repl; Tot-repl
        ; len∈; Tot-unique; Tot-wlen
        ; SL; Side; sdd-bdd; sdd-pmp; sdd-sum; sdd-cat; _∪_; _⊕_
        ; Closed; head-bdd; dist-ub; dist-ge; d≤p*d
        ; cat-zero-pmp?; zero-MGP)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; length)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s; _∸_; _≟_)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; <⇒≤; <-trans; <-≤-trans; <-irrefl
        ; ∸-monoˡ-≤; ∸-monoʳ-≤; m∸n≤m; ≤-antisym
        ; ≤-<-trans; ≰⇒>; _≤?_
        ; n∸n≡0
        ; m≤n⇒m≤1+n; m≤n⇒m∸n≡0; m≤n⇒m≤n+o; m≤m+n; m≤n+m; m≤n+m∸n
        ; +-comm; +-monoˡ-≤; +-monoʳ-≤; +-mono-≤; [m+n]∸[m+o]≡n∸o
        ; +-assoc; +-suc; +-identityʳ; +-cancelˡ-≤; +-cancelˡ-<
        ; m∸n+n≡m; m+n∸n≡m
        ; m+n∸m≡n; m+[n∸m]≡n; ∸-+-assoc
        ; *-monoʳ-≤; ∸-monoˡ-<
        ; m≤m⊔n; m≤n⊔m; ⊔-lub; +-∸-assoc )

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Data.Unit as Unit
open Unit using (⊤; tt)
```

## 1. Known statuses and candidate pools

```agda
-- Purpose: the KNOWN status of one child factor for the MGP-side
--   composition: a minimal-gap ordered pair, or the exact statement
--   that no ordered pair exists.
-- Used by: mgp-3f, mgp-noL, mgp-noR, KnownM?.
KGap : RE → Set
KGap r = MGP r ⊎ ( ¬ NRP r )

-- the DGP-side dual (both verdicts are computable for star-free
--   regexes, MinGap §7; every star HAS a DGP pair, so the no-case
--   only arises star-free).
-- Used by: dgp-+, KnownD?.
KLong : RE → Set
KLong r = DGP r ⊎ ( ¬ DNP r )

-- the key functionals of MinGap §2/§7, on PAIR records (the MGP/DGP
--   minimality fields unfold to exactly these forms).
-- Used by: every construction below.
keyN : ∀ { r : RE } → ( q : NRP r ) → ℕ
keyN {r} q = length (proj₁ (flat {r} (proj₁ q))) Nat.∸
             length (proj₁ (flat {r} (proj₁ (proj₂ q))))

keyD : ∀ { r : RE } → ( q : DNP r ) → ℕ
keyD {r} q = length (proj₁ (flat {r} (proj₁ (proj₂ q)))) Nat.∸
             length (proj₁ (flat {r} (proj₁ q)))

-- Purpose: a candidate for the minimal pair of a node: a witness, its
--   key value, and the identifying equation. The composition folds
--   the candidates that EXIST; families without a candidate only
--   contribute lower bounds (through the status / MinD records).
-- Used by: mgp-3f, mgp-noL, mgp-noR, dgp-+.
CandG : ( A : Set ) → ( A → ℕ ) → Set
CandG A key = Σ[ w ∈ A ] Σ[ g ∈ ℕ ] ( key w ≡ g )

numG : ∀ { A : Set } { key : A → ℕ } → CandG A key → ℕ
numG ( _ , ( g , _ ) ) = g

-- the fact "not above the candidate pool" (nothing = no constraint).
belowG : ∀ { A : Set } { key : A → ℕ } → Maybe ( CandG A key ) → ℕ → Set
belowG {key = key} nothing g = ⊤
belowG {key = key} (just a) g = g Nat.≤ numG {key = key} a

below-mp : ∀ { A : Set } { key : A → ℕ } { a? : Maybe ( CandG A key ) }
  { g : ℕ }
  → belowG a? g → ( a : CandG A key ) → a? ≡ just a → g Nat.≤ numG a
below-mp {a? = nothing} tt a ()
below-mp {a? = just a} le .a refl = le

-- fold-in of a candidate (if any) over a base candidate: the result
--   realizes a witness with value below BOTH pools.
-- Used by: mgp-3f, mgp-noL, mgp-noR, dgp-+.
pick₁m : ∀ { A : Set } { key : A → ℕ }
  → ( a? : Maybe ( CandG A key ) ) → ( b : CandG A key )
  → Σ[ c ∈ CandG A key ]
      ( belowG a? (numG c) × numG c Nat.≤ numG b )
pick₁m {key = key} nothing b = b , ( tt , ≤-refl )
pick₁m {key = key} (just a) b with tri ( numG a ) ( numG b )
... | inj₁ lt = a , ( ≤-refl , <⇒≤ lt )
... | inj₂ (inj₁ eq) = a , ( ≤-refl , subst (numG a Nat.≤_) eq ≤-refl )
... | inj₂ (inj₂ lt) = b , ( <⇒≤ lt , ≤-refl )

-- the two instances.
NRP-Cand : ( r : RE ) → Set
NRP-Cand r = CandG ( NRP r ) ( keyN {r} )

Long-Cand : ( r : RE ) → Set
Long-Cand r = CandG ( DNP r ) ( keyD {r} )
```

## 2. The NRP decomposition and lifts at `+`

```agda
-- helper: the cross pair is an ordered pair at (l + s) (choice-lr is
--   unguarded; the length side embeds through the flat-lemmas).
-- Used by: md-cand.
nrp-+× : ∀ { l s : RE } { loc : ℕ } → ( p : Pair₂ l s )
  → NRP ( l + s ` loc )
nrp-+× {l} {s} {loc} ( u , ( v , le ) )
  = LeftU u , ( RightU v , ( GreedyOrder.sub
          (GreedyOrder.choice-lr {l} {s} {loc} {u} {v})
      , subst₂ _≤_ (sym (flat-RightU-len {l} {s} {loc} {v}))
                   (sym (flat-LeftU-len {l} {s} {loc} {u})) le ) )

-- the key equations of the three lifts (the congruence form reused by
--   the candidate constructors).
gap-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( q : NRP l )
  → keyN {l + s ` loc} (nrp-+ˡ {l} {s} {loc} q) ≡ keyN {l} q
gap-+ˡ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {u})
              (flat-LeftU-len {l} {s} {loc} {v})

gap-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( q : NRP s )
  → keyN {l + s ` loc} (nrp-+ʳ {l} {s} {loc} q) ≡ keyN {s} q
gap-+ʳ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {u})
              (flat-RightU-len {l} {s} {loc} {v})

gap-+× : ∀ { l s : RE } { loc : ℕ } → ( p : Pair₂ l s )
  → keyN {l + s ` loc} (nrp-+× {l} {s} {loc} p) ≡ gapped {l} {s} p
gap-+× {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {u})
              (flat-RightU-len {l} {s} {loc} {v})

-- the candidate forms of the lifts (the known-minimum record of a
--   child contributes its realizer + key + equation).
liftCand : ∀ { l s : RE } { loc : ℕ } → ( p : MGP l )
  → NRP-Cand ( l + s ` loc )
liftCand {l} {s} {loc} p = nrp-+ˡ (proj₁ p) , ( keyN {l} (proj₁ p)
                                           , gap-+ˡ {l} {s} {loc} (proj₁ p) )

liftCandˢ : ∀ { l s : RE } { loc : ℕ } → ( p : MGP s )
  → NRP-Cand ( l + s ` loc )
liftCandˢ {l} {s} {loc} p = nrp-+ʳ (proj₁ p) , ( keyN {s} (proj₁ p)
                                            , gap-+ʳ {l} {s} {loc} (proj₁ p) )

liftC : ∀ { l s : RE } { loc : ℕ } → ( kl : KGap l )
  → Maybe ( NRP-Cand ( l + s ` loc ) )
liftC {l} {s} {loc} (inj₁ p) = just ( liftCand {l} {s} {loc} p )
liftC (inj₂ ¬n) = nothing

liftCˢ : ∀ { l s : RE } { loc : ℕ } → ( ks : KGap s )
  → Maybe ( NRP-Cand ( l + s ` loc ) )
liftCˢ {l} {s} {loc} (inj₁ p) = just ( liftCandˢ {l} {s} {loc} p )
liftCˢ (inj₂ ¬n) = nothing
```

## 3. The cross minimum as data

```agda
-- helper: the key of an ordered pair of a BOUNDED regex is bounded
--   (used to move the scan bound up to a child minimum).
keyN≤MaxLen : ∀ { r : RE } { jl : ℕ } → ( m : MaxLen r jl )
  → ( q : NRP r ) → keyN {r} q Nat.≤ jl
keyN≤MaxLen {r} m q = ≤-trans
  (m∸n≤m (length (proj₁ (flat {r} (proj₁ q))))
          (length (proj₁ (flat {r} (proj₁ (proj₂ q))))))
  (len-MaxLen m (proj₁ q))

-- helper: the exact arithmetic step, no case split at all: the gap
--   exceeds k (not≤gt), and b ≤ k (≤-<-trans). (A `tri`/`<?`/`≤?`
--   whose scrutinee REDUCES (a stuck ∸) cut-rewrites its indices
--   with a spurious suc; pure lemma composition does not. not≤gt is
--   the pointwise form of ≰⇒> : the relation-implicit form will not
--   unify against a plain negation hypothesis.)
-- Used by: x≤-below.
not≤gt : ( q k : ℕ ) → ¬ ( q Nat.≤ k ) → k Nat.< q
not≤gt q k ¬q≤k = ≰⇒> {q} {k} ¬q≤k

nat-step : ∀ { k b q : ℕ } → ¬ ( q Nat.≤ k )
  → b Nat.≤ k → b Nat.≤ q
nat-step {k} {b} {q} ¬q≤k b≤k
  = <⇒≤ (≤-<-trans b≤k (not≤gt q k ¬q≤k))

-- Purpose: from the no-side of the min-diff scan (no pair reaches the
--   bound K) the LOWER bound b for every pair gap follows: the gap
--   exceeds K, and b ≤ K. No case split on the gap value itself: a
--   `tri`/`<?`/`≤?` whose scrutinee reduces gets cut-rewritten with
--   a spurious suc (nat-step decides on the rigid b instead).
-- Used by: the + case of KnownM?.
x≤-below : ∀ { r₁ r₂ : RE } { K : ℕ }
  → ( P : ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ K → ⊥ )
  → ( b : ℕ ) → b Nat.≤ K
  → ( p : Pair₂ r₁ r₂ ) → b Nat.≤ gapped p
x≤-below P b b≤K p = nat-step (P p) b≤K

-- the same when the LEFT side is bounded: EVERY pair gap is at most
--   the bound (the first projection is bounded), so the scan no-side
--   is a CONTRADICTION and anything follows. (m∸n≤m is indexed: n is
--   supplied explicitly, m inferred from the goal spine.)
-- Used by: the + case of KnownM? (left-bounded no-verdict).
x≤-empty : ∀ { r₁ r₂ : RE } { jl : ℕ }
  → ( m : MaxLen r₁ jl )
  → ( P : ( p : Pair₂ r₁ r₂ ) → gapped p Nat.≤ jl → ⊥ )
  → ( p : Pair₂ r₁ r₂ ) → ⊥
x≤-empty {r₁} {r₂} {jl} m P p
  = P p (≤-trans
      (m∸n≤m (length (proj₁ (flat {r₁} (proj₁ p))))
              (length (proj₁ (flat {r₂} (proj₁ (proj₂ p))))))
      (len-MaxLen m (proj₁ p)))

-- helper: transport the LEFT side of an inequality along an equation
-- (the motive is internal, so the call never mentions the with-
--   abstracted scrutinee variables).
-- Used by: the min-q functions.
ineqA : ∀ { c a b : ℕ } → a ≡ b → b Nat.≤ c → a Nat.≤ c
ineqA {c} eq le = subst ( λ z → z Nat.≤ c ) (sym eq) le

-- the list helpers of the pool constructions (§6.2, §6.3): the scan
--   range 0..n with MinGap membership, the product list with its two
--   append lemmas, and the total tree-choice function `atT` (the
--   complete existence test `at-dec` at a realised length, `anyTree`
--   elsewhere) with its exactness on realised lengths.
-- Used by: ●-min-★ (§6.2), ●-min-pair (§6.3).
nums : ( n : ℕ ) → List ℕ
nums zero    = zero List.∷ List.[]
nums (suc n) = suc n List.∷ nums n
∈-nums : ( k n : ℕ ) → k Nat.≤ n → k MinGap.∈l nums n
∈-nums zero    zero    z≤n       = ∈l-ˡ
∈-nums zero    (suc n) z≤n       = ∈l-ʳ (∈-nums zero n z≤n)
∈-nums (suc k) (suc n) (s≤s {m = k} k≤n) with k ≟ n
...   | yes refl = ∈l-ˡ
...   | no ¬e    = ∈l-ʳ (∈-nums (suc k) n (≤-sep k≤n ¬e))
z∈-nums : ( n : ℕ ) → zero MinGap.∈l nums n
z∈-nums zero    = ∈l-ˡ
z∈-nums (suc n) = ∈l-ʳ (z∈-nums n)
∈l-++ˡ : ∀ { A : Set } { xs ys : List A } { x }
  → x MinGap.∈l xs → x MinGap.∈l (xs List.++ ys)
∈l-++ˡ ∈l-ˡ          = ∈l-ˡ
∈l-++ˡ (∈l-ʳ x∈)     = ∈l-ʳ (∈l-++ˡ x∈)
∈l-++ʳ : ∀ { A : Set } { xs ys : List A } { x }
  → x MinGap.∈l ys → x MinGap.∈l (xs List.++ ys)
∈l-++ʳ {xs = List.[]}            x∈ = x∈
∈l-++ʳ {xs = y List.∷ ys}       x∈ = ∈l-ʳ (∈l-++ʳ {xs = ys} x∈)
pr : ∀ { A B : Set } → ( as : List A ) → ( bs : List B )
  → List ( A × B )
pr List.[] bs     = List.[]
pr (x List.∷ as) bs = List.map (λ y → ( x , y )) bs List.++ pr as bs
∈-pr : ∀ { A B : Set } ( as : List A ) → ( bs : List B )
  → ( a : A ) → ( b : B )
  → a MinGap.∈l as → b MinGap.∈l bs
  → ( a , b ) MinGap.∈l pr as bs
∈-pr List.[] bs a b () b∈
∈-pr (x List.∷ as) bs .x b ∈l-ˡ b∈
  = ∈l-++ˡ (∈l-map (λ y → ( x , y )) bs b∈)
∈-pr (x List.∷ as) bs c b (∈l-ʳ c∈) b∈
  = ∈l-++ʳ {xs = List.map (λ y → ( x , y )) bs} (∈-pr as bs c b c∈ b∈)
atT : ( r : RE ) → ( a : ℕ ) → U r
atT r a with at-dec r a
...   | no ¬at      = anyTree r
...   | yes ( w , _ ) = w
atT-eq : ( r : RE ) → ( a : ℕ ) → ( u : U r ) → lenU {r} u ≡ a
  → lenU {r} (atT r a) ≡ a
atT-eq r a u eu with at-dec r a
...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
...   | yes ( w , ew ) = ew

-- helper: a MinD record is a GLOBAL lower bound for the cross family
--   (pairs at/over the scan bound lose through g ≤ K). The decision
--   runs on the stuck gap as the FIRST argument of _≤?_ (a stuck
--   scrutinee is abstracted rigidly: hypotheses match the goal
--   verbatim; a decision that reduces, or a split with the literal
--   bound on the left, cut-rewrites indices with a spurious suc).
-- Used by: md-cand, mgp-3f.
md-lower : ∀ { r₁ r₂ : RE } { K : ℕ } → ( md : MinD r₁ r₂ K )
  → ( p : Pair₂ r₁ r₂ ) → proj₁ md Nat.≤ gapped p
md-lower {K = K} ( g , ( g≤K , ( W , minfn ) ) ) p
    with gapped p Nat.≤? K
... | yes q≤K = minfn p q≤K
... | no ¬q≤K = <⇒≤ (≤-<-trans g≤K (not≤gt (gapped p) K ¬q≤K))

-- the cross CANDIDATE: the realizing pair is the MinD window read
--   through pair-of-win; its gap is squeezed to the recorded value g
--   (at most K, and g bounds it below).
-- Used by: mgp-3f.
md-cand : ∀ { l s : RE } { loc : ℕ } { K : ℕ } → ( md : MinD l s K )
  → NRP-Cand ( l + s ` loc )
md-cand {l} {s} {loc} md = nrp-+× {l} {s} {loc} p× , ( g , eq )
  where
  g : ℕ
  g = proj₁ md
  W : Window l s (suc g)
  W = proj₁ (proj₂ (proj₂ md))
  p× : Pair₂ l s
  p× = proj₁ (pair-of-win {l} {s} {j = g} W)
  eq : keyN {l + s ` loc} (nrp-+× {l} {s} {loc} p×) ≡ g
  eq = trans (gap-+× {l} {s} {loc} p×)
       (≤-antisym (proj₂ (pair-of-win {l} {s} {j = g} W))
                  (md-lower md p×))
```

## 4. The MGP compositions at `+`

```agda
-- Purpose: MGP at (l + s) when the cross family is REALIZED (a MinD
--   record at any bound K): the fold of the three family candidates;
--   minimality by the head-shape case analysis of the winner q (cross
--   pairs beyond the scan bound lose through the winner ≤ g ≤ K chain).
-- Used by: KnownM?.
mgp-3f : ∀ { l s : RE } { loc : ℕ } { K : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( md : MinD l s K )
  → MGP ( l + s ` loc )
mgp-3f {l} {s} {loc} kl ks md =
  proj₁ w , (λ q → min-q kl ks w₁ fS w fL eq-w q)
  where
  cX : NRP-Cand ( l + s ` loc )
  cX = md-cand {l} {s} {loc} md
  pkS : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftCˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cX )
  pkS = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftCˢ {l} {s} {loc} ks) cX
  w₁ : NRP-Cand ( l + s ` loc )
  w₁ = proj₁ pkS
  fS : belowG (liftCˢ {l} {s} {loc} ks) (numG w₁)
         × numG w₁ Nat.≤ numG cX
  fS = proj₂ pkS
  pkL : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftC {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG w₁ )
  pkL = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftC {l} {s} {loc} kl) w₁
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftC {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG w₁
  fL = proj₂ pkL
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  -- (the child statuses and the fold facts are parameters here: a
  --   where-function cannot with-abstract a variable of the parent
  --   clause, and a local parameter shadowing a captured variable
  --   breaks the type identity of the captured facts. The split is on
  --   q ITSELF: a split through a separate inversion function would
  --   not refine q, so no equation about keyN q could reach the goal.
  --   (Agda leaves the with-scrutinee unreduced in the branch: the
  --   below-mp pool argument must be written with the REFINED status,
  --   `liftC (inj₁ pL)`, and the fold facts are parameters whose
  --   types mention those parameter names.) Each branch builds
  --   the child / cross member from the refined q, chains the fold
  --   result to ITS key at the child level, then transports the pair
  --   of lengths up through the embedding equations.)
  min-q : ( klc : KGap l ) → ( ksc : KGap s )
    → ( w₁c : NRP-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCˢ {l} {s} {loc} ksc) (numG w₁c)
             × numG w₁c Nat.≤ numG (md-cand {l} {s} {loc} md) )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftC {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG w₁c )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q klc ksc w₁c fSc wc fLc eq-c
   ( u , ( v , ( d , le ) ) )
   with u | v | klc | ksc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (below-mp {a? = liftC {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc) (liftCand {l} {s} {loc} pL) refl)
              (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                  , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                               (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl | _
      = ⊥-elim (¬nl ( u₁ , ( v₁ , ( der-+LL d
          , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                       (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))
  ... | LeftU u₁ | RightU v₂ | _ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (≤-trans (proj₂ fLc) (proj₂ fSc))
                (md-lower md ( u₁ , ( v₂
                  , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                               (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | _ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (≤-trans (below-mp {a? = liftCˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG w₁c}
                           (proj₁ fSc) (liftCandˢ {l} {s} {loc} pS) refl)
                 (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                     , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                  (flat-RightU-len {l} {s} {loc} {u₂}) le )
                   ) )))))
  ... | RightU u₂ | RightU v₂ | _ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂ , ( der-+RR d
          , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                       (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))

-- Purpose: MGP at (l + s) when the scan NO verdict lands at the bound
--   of the LEFT factor's minimum: the x≤ hypothesis puts every cross
--   gap at or above that minimum, so the fold of the two SUMMAND
--   families bounds every family.
-- Used by: KnownM?.
mgp-noL : ∀ { l s : RE } { loc : ℕ }
  → ( pL : MGP l ) → ( ks : KGap s )
  → ( x≤ : ( p : Pair₂ l s ) → keyN {l} (proj₁ pL) Nat.≤ gapped p )
  → MGP ( l + s ` loc )
mgp-noL {l} {s} {loc} pL ks x≤ =
  proj₁ w , (λ q → min-q ks w fS eq-w q)
  where
  cL : NRP-Cand ( l + s ` loc )
  cL = liftCand {l} {s} {loc} pL
  pkS : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftCˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cL )
  pkS = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftCˢ {l} {s} {loc} ks) cL
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkS
  fS : belowG (liftCˢ {l} {s} {loc} ks) (numG w)
         × numG w Nat.≤ numG cL
  fS = proj₂ pkS
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  min-q : ( ksc : KGap s )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCˢ {l} {s} {loc} ksc) (numG wc)
             × numG wc Nat.≤ numG (liftCand {l} {s} {loc} pL) )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q ksc wc fSc eq-c ( u , ( v , ( d , le ) ) )
   with u | v | ksc
  ... | LeftU u₁ | LeftU v₁ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (proj₂ fSc)
               (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                   , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                                (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fSc)
               (x≤ ( u₁ , ( v₂
                 , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                              (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (below-mp {a? = liftCˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG wc}
                           (proj₁ fSc) (liftCandˢ {l} {s} {loc} pS) refl)
               (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                   , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                (flat-RightU-len {l} {s} {loc} {u₂}) le )
                 ) ))))
  ... | RightU u₂ | RightU v₂ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂ , ( der-+RR d
          , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                       (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))

-- the mirror, anchored at the RIGHT factor's minimum.
-- Used by: KnownM?.
mgp-noR : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( pS : MGP s )
  → ( x≤ : ( p : Pair₂ l s ) → keyN {s} (proj₁ pS) Nat.≤ gapped p )
  → MGP ( l + s ` loc )
mgp-noR {l} {s} {loc} kl pS x≤ =
  proj₁ w , (λ q → min-q kl w fL eq-w q)
  where
  cS : NRP-Cand ( l + s ` loc )
  cS = liftCandˢ {l} {s} {loc} pS
  pkL : Σ[ c ∈ NRP-Cand ( l + s ` loc ) ]
          ( belowG (liftC {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG cS )
  pkL = pick₁m {A = NRP (l + s ` loc)}
          {key = keyN {l + s ` loc}} (liftC {l} {s} {loc} kl) cS
  w : NRP-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftC {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG cS
  fL = proj₂ pkL
  eq-w : keyN {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  min-q : ( klc : KGap l )
    → ( wc : NRP-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftC {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG (liftCandˢ {l} {s} {loc} pS) )
    → ( eq-c : keyN {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : NRP ( l + s ` loc ) )
    → keyN {l + s ` loc} (proj₁ wc) Nat.≤ keyN {l + s ` loc} q
  min-q klc wc fLc eq-c ( u , ( v , ( d , le ) ) )
   with u | v | klc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (≤-trans (below-mp {a? = liftC {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc) (liftCand {l} {s} {loc} pL) refl)
               (proj₂ pL ( u₁ , ( v₁ , ( der-+LL d
                   , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                                (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl
      = ⊥-elim (¬nl ( u₁ , ( v₁ , ( der-+LL d
          , subst₂ _≤_ (flat-LeftU-len {l} {s} {loc} {v₁})
                       (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ) ))
  ... | LeftU u₁ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (x≤ ( u₁ , ( v₂
                 , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                              (flat-LeftU-len {l} {s} {loc} {u₁}) le ) ))))
  ... | RightU u₂ | LeftU v₁ | _ = ⊥-elim (no-ᵍ-+RL d)
  ... | RightU u₂ | RightU v₂ | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (≤-trans (proj₂ fLc)
               (proj₂ pS ( u₂ , ( v₂ , ( der-+RR d
                   , subst₂ _≤_ (flat-RightU-len {l} {s} {loc} {v₂})
                                (flat-RightU-len {l} {s} {loc} {u₂}) le ) ) ))))
```

## 5. The DGP composition at `+` (the RL family is unconditional)

```agda
-- injectivities of the sum embeddings (constructor-headed).
LeftU-inj : ∀ { l s : RE } { loc : ℕ } { u v : U l }
  → LeftU {l} {s} {loc} u ≡ LeftU v → u ≡ v
LeftU-inj refl = refl

RightU-inj : ∀ { l s : RE } { loc : ℕ } { u v : U s }
  → RightU {l} {s} {loc} u ≡ RightU v → u ≡ v
RightU-inj refl = refl

-- helpers: DNP lifts through the sum embeddings (choice-ll/rr carry
--   the derivation; distinctness transports by injectivity).
dnp-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( p : DNP l )
  → DNP ( l + s ` loc )
dnp-+ˡ {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = LeftU u , ( LeftU v
    , ( ( λ eq → ¬e (LeftU-inj eq) ) , ( λ d → ¬d (der-+LL d) ) ) )

dnp-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( p : DNP s )
  → DNP ( l + s ` loc )
dnp-+ʳ {l} {s} {loc} ( u , ( v , ( ¬e , ¬d ) ) )
  = RightU u , ( RightU v
    , ( ( λ eq → ¬e (RightU-inj eq) ) , ( λ d → ¬d (der-+RR d) ) ) )

-- Purpose: the REVERSED cross pair (RightU u , LeftU v): choice-lr
--   never derives RightU >ᵍ LeftU (no-ᵍ-+RL) and the heads differ by
--   constructor — an UNCONDITIONAL DNP family at every sum node.
-- Used by: rl-cand, dgp-+.
dnp-RL : ∀ { l s : RE } { loc : ℕ } → ( u : U s ) → ( v : U l )
  → DNP ( l + s ` loc )
dnp-RL {l} {s} {loc} u v
  = RightU u , ( LeftU v , ( ( λ () ) , ( λ d → ⊥-elim (no-ᵍ-+RL d) ) ) )

dgap-+ˡ : ∀ { l s : RE } { loc : ℕ } → ( q : DNP l )
  → keyD {l + s ` loc} (dnp-+ˡ {l} {s} {loc} q) ≡ keyD {l} q
dgap-+ˡ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
              (flat-LeftU-len {l} {s} {loc} {u})

dgap-+ʳ : ∀ { l s : RE } { loc : ℕ } → ( q : DNP s )
  → keyD {l + s ` loc} (dnp-+ʳ {l} {s} {loc} q) ≡ keyD {s} q
dgap-+ʳ {l} {s} {loc} ( u , ( v , _ ) )
  = cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {v})
              (flat-RightU-len {l} {s} {loc} {u})

liftCd : ∀ { l s : RE } { loc : ℕ } → ( kl : KLong l )
  → Maybe ( Long-Cand ( l + s ` loc ) )
liftCd {l} {s} {loc} (inj₁ p) = just ( dnp-+ˡ {l} {s} {loc} (proj₁ p)
                                   , ( keyD {l} (proj₁ p)
                                     , dgap-+ˡ {l} {s} {loc} (proj₁ p) ) )
liftCd (inj₂ ¬n) = nothing

liftCdˢ : ∀ { l s : RE } { loc : ℕ } → ( ks : KLong s )
  → Maybe ( Long-Cand ( l + s ` loc ) )
liftCdˢ {l} {s} {loc} (inj₁ p) = just ( dnp-+ʳ {l} {s} {loc} (proj₁ p)
                                     , ( keyD {s} (proj₁ p)
                                       , dgap-+ʳ {l} {s} {loc} (proj₁ p) ) )
liftCdˢ (inj₂ ¬n) = nothing
```

The RL minimum, from the StarBound witnesses:

```agda
-- arithmetic helpers for the RL minimum.
≤0⇒≡0 : ( n : ℕ ) → n Nat.≤ zero → n ≡ zero
≤0⇒≡0 zero _ = refl
≤0⇒≡0 ( suc n ) ()

∸-pred-zero : ( i : ℕ ) → i Nat.∸ suc i ≡ zero
∸-pred-zero zero = refl
∸-pred-zero ( suc i ) = ∸-pred-zero i

-- Purpose: the minimum of the reversed cross family: the long-gap of
--   (RightU u , LeftU v) is minimized by the max-witness of s against
--   the min-witness of l (unbounded s ⇒ value 0: bigTree outranks
--   every fixed minimum).
-- Used by: dgp-+.
rl-cand : ∀ { l s : RE } { loc : ℕ }
  → Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
      ( ( u : U s ) → ( v : U l )
      → numG c Nat.≤ keyD {l + s ` loc} (dnp-RL {l} {s} {loc} u v) )
rl-cand {l} {s} {loc} with bounds s | minTree l
... | inj₁ h | ( i , ( v , ( mi , ev ) ) )
    = ( ( dnp-RL {l} {s} {loc} w v , ( zero , eq0 ) )
      , ( λ u v → z≤n ) )
  where
  w : U s
  w = proj₁ (bigTree s h i)
  sw : suc i Nat.≤ length (proj₁ (flat {s} w))
  sw = proj₂ (bigTree s h i)
  --   the min-witness of l is smaller than the big witness of s
  --   (|v| = i and suc i ≤ |w|), so the reversed long-gap IS zero.
  le≤ : length (proj₁ (flat {l} v)) Nat.≤ length (proj₁ (flat {s} w))
  le≤ = ≤-trans (subst ( λ z → z Nat.≤ suc i ) (sym ev)
                         (m≤n⇒m≤1+n ≤-refl))
                sw
  bound : ( length (proj₁ (flat {l} v)) Nat.∸
            length (proj₁ (flat {s} w)) ) Nat.≤ zero
  bound = subst ( λ z → z Nat.≤ zero ) (sym (m≤n⇒m∸n≡0 le≤)) z≤n
  eq0 : keyD {l + s ` loc} (dnp-RL {l} {s} {loc} w v) ≡ zero
  eq0 = trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
                         (flat-RightU-len {l} {s} {loc} {w}))
              (≤0⇒≡0 _ bound)
... | inj₂ ( j , ( w , ( mj , ew ) ) ) | ( i , ( v , ( mi , ev ) ) )
    = ( ( dnp-RL {l} {s} {loc} w v , ( i Nat.∸ j , eqB ) )
      , ( λ u v → ≤-trans (∸-monoˡ-≤ j (len-MinLen mi v))
                           (∸-monoʳ-≤ (length (proj₁ (flat {l} v)))
                              (len-MaxLen mj u)) ) )
  where
  eqB : keyD {l + s ` loc} (dnp-RL {l} {s} {loc} w v)
      ≡ i Nat.∸ j
  eqB = trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {v})
                         (flat-RightU-len {l} {s} {loc} {w}))
              (cong₂ _∸_ ev ew)

-- Purpose: DGP at (l + s), ONCE BOTH child statuses are known: the
--   fold of the two lift-families over the (always realized) RL
--   candidate. The DGP of a sum EXISTS unconditionally.
-- Used by: KnownD?.
dgp-+ : ∀ { l s : RE } { loc : ℕ } → ( kl : KLong l ) → ( ks : KLong s )
  → DGP ( l + s ` loc )
dgp-+ {l} {s} {loc} kl ks =
  proj₁ w , (λ q → min-q kl ks w₁ fS w fL eq-w q)
  where
  cRL : Long-Cand ( l + s ` loc )
  cRL = proj₁ (rl-cand {l} {s} {loc})
  rl≤ : ( u : U s ) → ( v : U l )
    → numG cRL Nat.≤ keyD {l + s ` loc} (dnp-RL {l} {s} {loc} u v)
  rl≤ = proj₂ (rl-cand {l} {s} {loc})
  pkS : Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
          ( belowG (liftCdˢ {l} {s} {loc} ks) (numG c)
          × numG c Nat.≤ numG cRL )
  pkS = pick₁m {A = DNP (l + s ` loc)}
          {key = keyD {l + s ` loc}} (liftCdˢ {l} {s} {loc} ks) cRL
  w₁ : Long-Cand ( l + s ` loc )
  w₁ = proj₁ pkS
  fS : belowG (liftCdˢ {l} {s} {loc} ks) (numG w₁)
         × numG w₁ Nat.≤ numG cRL
  fS = proj₂ pkS
  pkL : Σ[ c ∈ Long-Cand ( l + s ` loc ) ]
          ( belowG (liftCd {l} {s} {loc} kl) (numG c)
          × numG c Nat.≤ numG w₁ )
  pkL = pick₁m {A = DNP (l + s ` loc)}
          {key = keyD {l + s ` loc}} (liftCd {l} {s} {loc} kl) w₁
  w : Long-Cand ( l + s ` loc )
  w = proj₁ pkL
  fL : belowG (liftCd {l} {s} {loc} kl) (numG w) × numG w Nat.≤ numG w₁
  fL = proj₂ pkL
  eq-w : keyD {l + s ` loc} (proj₁ w) ≡ numG w
  eq-w = proj₂ (proj₂ w)
  -- (split on q itself, as in mgp-3f: the LR shape is never a DNP
  --   pair (choice-lr always derives), the RL shape IS one (no-ᵍ-+RL
  --   makes the non-derivation trivial) and is bounded by the
  --   unconditional candidate rl-cand.)
  min-q : ( klc : KLong l ) → ( ksc : KLong s )
    → ( w₁c : Long-Cand ( l + s ` loc ) )
    → ( fSc : belowG (liftCdˢ {l} {s} {loc} ksc) (numG w₁c)
             × numG w₁c Nat.≤ numG (proj₁ (rl-cand {l} {s} {loc})) )
    → ( wc : Long-Cand ( l + s ` loc ) )
    → ( fLc : belowG (liftCd {l} {s} {loc} klc) (numG wc)
             × numG wc Nat.≤ numG w₁c )
    → ( eq-c : keyD {l + s ` loc} (proj₁ wc) ≡ numG wc )
    → ( q : DNP ( l + s ` loc ) )
    → keyD {l + s ` loc} (proj₁ wc) Nat.≤ keyD {l + s ` loc} q
  min-q klc ksc w₁c fSc wc fLc eq-c
   ( u , ( v , ( ¬e , ¬d ) ) )
   with u | v | klc | ksc
  ... | LeftU u₁ | LeftU v₁ | inj₁ pL | _
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-LeftU-len {l} {s} {loc} {v₁}))
             (sym (flat-LeftU-len {l} {s} {loc} {u₁}))
             (≤-trans (below-mp {a? = liftCd {l} {s} {loc} (inj₁ pL)}
                         {g = numG wc}
                         (proj₁ fLc)
                         ( dnp-+ˡ {l} {s} {loc} (proj₁ pL) ,
                           ( keyD {l} (proj₁ pL) , dgap-+ˡ {l} {s} {loc} (proj₁ pL) ) )
                         refl)
               (proj₂ pL ( u₁ , ( v₁
                 , ( ( λ e → ¬e (cong (LeftU {l} {s} {loc}) e) ) ,
                     ( λ d₁ → ¬d (GreedyOrder.sub
                         (GreedyOrder.choice-ll {l} {s} {loc} {u₁} {v₁} d₁))) )
                   ) ))))
  ... | LeftU u₁ | LeftU v₁ | inj₂ ¬nl | _
      = ⊥-elim (¬nl ( u₁ , ( v₁
          , ( ( λ e → ¬e (cong (LeftU {l} {s} {loc}) e) ) ,
              ( λ d₁ → ¬d (GreedyOrder.sub
                  (GreedyOrder.choice-ll {l} {s} {loc} {u₁} {v₁} d₁))) ) ) ))
  ... | LeftU u₁ | RightU v₂ | _ | _
      = ⊥-elim (¬d (GreedyOrder.sub
          (GreedyOrder.choice-lr {l} {s} {loc} {u₁} {v₂})))
  ... | RightU u₂ | LeftU v₁ | _ | _
      = ineqA eq-c
          (≤-trans (≤-trans (proj₂ fLc) (proj₂ fSc)) (rl≤ u₂ v₁))
  ... | RightU u₂ | RightU v₂ | _ | inj₁ pS
      = ineqA eq-c
          (subst₂ ( λ a b → numG wc Nat.≤ a Nat.∸ b )
             (sym (flat-RightU-len {l} {s} {loc} {v₂}))
             (sym (flat-RightU-len {l} {s} {loc} {u₂}))
             (≤-trans (proj₂ fLc)
               (≤-trans (below-mp {a? = liftCdˢ {l} {s} {loc} (inj₁ pS)}
                           {g = numG w₁c}
                           (proj₁ fSc)
                           ( dnp-+ʳ {l} {s} {loc} (proj₁ pS) ,
                             ( keyD {s} (proj₁ pS) , dgap-+ʳ {l} {s} {loc} (proj₁ pS) ) )
                           refl)
                 (proj₂ pS ( u₂ , ( v₂
                   , ( ( λ e → ¬e (cong (RightU {l} {s} {loc}) e) ) ,
                       ( λ d₁ → ¬d (GreedyOrder.sub
                           (GreedyOrder.choice-rr {l} {s} {loc} {u₂} {v₂} d₁)))
                     ) ) )))))
  ... | RightU u₂ | RightU v₂ | _ | inj₂ ¬ns
      = ⊥-elim (¬ns ( u₂ , ( v₂
          , ( ( λ e → ¬e (cong (RightU {l} {s} {loc}) e) ) ,
              ( λ d₁ → ¬d (GreedyOrder.sub
                  (GreedyOrder.choice-rr {l} {s} {loc} {u₂} {v₂} d₁))) ) ) ))
```

## 6. The computed statuses

```agda
-- the left-bounded scan: the window is closed by the bound of l, so a
--   no-verdict there already contradicts the existence of a pair.
-- Used by: +-go.
+-lb : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₁ : MaxLen l jl )
  → Maybe ( KGap ( l + s ` loc ) )
+-lb {l} {s} {loc} {jl} kl ks m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s}
  {jl = jl} m₁
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P with kl
...   | inj₁ pL
      = just ( inj₁ ( mgp-noL {l} {s} {loc} pL ks
                 (x≤-below {r₁ = l} {r₂ = s} P (keyN {l} (proj₁ pL))
                    (keyN≤MaxLen {r = l} {jl = jl} m₁ (proj₁ pL))) ) )
...   | inj₂ ¬nl with ks
...     | inj₁ pS
        = just ( inj₁ ( mgp-noR {l} {s} {loc} kl pS
                   (λ p → ⊥-elim
                     (x≤-empty {r₁ = l} {r₂ = s} m₁ P p)) ) )
...     | inj₂ ¬ns = nothing      -- exact: all three families empty

+-rbL : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → ( pL : MGP l ) → Maybe ( KGap ( l + s ` loc ) )
+-rbL {l} {s} {loc} {js} kl ks m₂ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P
    = just ( inj₁ ( mgp-noL {l} {s} {loc} pL ks
               (x≤-below {r₁ = l} {r₂ = s} P (keyN {l} (proj₁ pL)) ≤-refl)))

+-rbR : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → ( pS : MGP s ) → Maybe ( KGap ( l + s ` loc ) )
+-rbR {l} {s} {loc} {js} kl ks m₂ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
... | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
... | inj₂ P
    = just ( inj₁ ( mgp-noR {l} {s} {loc} kl pS
               (x≤-below {r₁ = l} {r₂ = s} P (keyN {s} (proj₁ pS)) ≤-refl)))

-- the right-bounded scan: the anchor is a KNOWN child minimum (the
--   search window of WindowDecide starts there).
-- Used by: +-go.
+-rb : ∀ { l s : RE } { loc : ℕ } { js : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → Maybe ( KGap ( l + s ` loc ) )
+-rb {l} {s} {loc} {js} kl ks m₂ with kl
... | inj₁ pL = +-rbL {l} {s} {loc} kl ks m₂ pL
... | inj₂ ¬nl with ks
...   | inj₁ pS = +-rbR {l} {s} {loc} kl ks m₂ pS
...   | inj₂ ¬ns = nothing   -- exact: the RL pair exists, so this shape
                             -- is unreachable for KNOWN statuses at +;
                             -- kept as a don't-know.

-- the two-UNBOUNDED-sides scan: there is no `MaxLen` to anchor a
--   WindowDecide scan, so the window decision comes from the LENGTH
--   DESCRIPTIONS (Semilinear §8: `Sem-side` and `WindowSide?`) and
--   the scan bound from the pair `pair₂-ub` constructs — its gap
--   bounds the minimum, so the scan of `minDiff-ub?` covers it. The
--   no-side is unreachable (the constructed pair IS a pair at that
--   bound). A `nothing` is the honest gap: a side that is not
--   computable ONLY — the WINDOW question is never declined on sides
--   in hand (`minDiff-ub?-just`: `WindowS?` answers on EVERY pair of
--   sides, `WindowS?-just`, and the scan is complete by
--   `below?-just`, Semilinear §8/§9). After the
--   Semilinear §8 closures (bounded bodies by the Apéry head bound,
--   pumped bodies by the two-moduli bound, union spines of any depth —
--   mixed included — by the spine view at the largest leaf cap, and
--   the `●` nodes of `lenSL` by the `⊕` arm, which now composes ANY
--   two sides into a concatenation side) two causes remain on the
--   SIDE side: a body with NO positive value (never an ε-free star
--   body — `posVal-lenSL-known`) and a `mon` over a CONCATENATION
--   body (`mon-side`, pinned by §7 `sd-cat-mon`). The third cause —
--   a window at a PAIR of concatenation sides — is CLOSED: every
--   side carries a descent datum (`desc-cls`) and `win-cc` decides
--   the window round at the PRODUCT of the two periods (Semilinear
--   §8); and the whole window leaf is now a THEOREM, not an audit:
--   `WindowS?` answers on every pair of sides (`WindowS?-just`) and
--   `minDiff-ub?` never declines at published sides
--   (`WindowSide?-just`, `below?-just`, `minDiff-ub?-just`,
--   Semilinear §9). No constructed shape reaches a `nothing` at this node: §7
--   (24) publishes (window answered componentwise) and so does the
--   pair of those shapes, §7 (25) — both sides published as
--   concatenation sides, both minima `1`, no zero arm, and the
--   (cat,cat) window answers; the node reads `0`.
-- Used by: +-go.
+-ub : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → Maybe ( KGap ( l + s ` loc ) )
+-ub {l} {s} {loc} kl ks hl hs with Sem-side (lenSL l) | Sem-side (lenSL s)
...   | nothing | _ = nothing
...   | just sl | nothing = nothing
...   | just sl | just ss
    with minDiff-ub? {r₁ = l} {r₂ = s} hl hs (WindowSide? l s sl ss)
...     | nothing           = nothing
...     | just (inj₁ md)    = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
...     | just (inj₂ P)     = ⊥-elim (P (pair₂-ub l s hl hs) ≤-refl)

-- the + dispatch: left-bounded anchors the scan at the max; else the
--   right-bounded scan anchors at a KNOWN child minimum; two
--   unbounded sides go through the description engine (`+-ub`).
-- Used by: KnownM?.
+-go : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → Maybe ( KGap ( l + s ` loc ) )
+-go {l} {s} {loc} kl ks with bounds l
... | inj₂ ( jl , ( _ , ( m₁ , _ ) ) ) = +-lb {l} {s} {loc} kl ks m₁
... | inj₁ hl with bounds s
...   | inj₂ ( js , ( _ , ( m₂ , _ ) ) ) = +-rb {l} {s} {loc} kl ks m₂
...   | inj₁ hs = +-ub {l} {s} {loc} kl ks hl hs

-- ===== ZERO MINIMA: exact answers with NO window question. =====

-- Purpose: an ordered pair whose gap is ZERO is automatically a
--   MINIMUM (no gap is negative), so one witness settles the whole
--   family. This section makes ZERO computable data: the ε-cross pair
--   of a `+` node, and the propagation of a child's zero minimum
--   through `+` and `●` (every lift preserves the gap exactly).
-- Used by: mgp-+-0, mgp-+ˡ0, mgp-+ʳ0, mgp-●-0.
mgp-from0 : ∀ { r : RE } → ( q : NRP r )
  → keyN {r} q ≡ zero → MGP r
mgp-from0 {r} q eq
  = q , ( λ q' → subst ( λ z → z Nat.≤ gapP r
                             ( proj₁ q' , proj₁ (proj₂ q') ) )
                  (sym eq′) z≤n )
  where
  eq′ : gapP r ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero
  eq′ = eq

-- helper: padding CANCELS in the gap: (m + n) ∸ (k + n) = m ∸ k
--   (the stdlib left-cancellation read through +-comm).
-- Used by: gap-●-padˡ.
+-distrib-∸ʳ : ∀ m k n → m + n ∸ ( k + n ) ≡ m ∸ k
+-distrib-∸ʳ m k n
  = trans (cong₂ _∸_ (+-comm m n) (+-comm k n))
          ([m+n]∸[m+o]≡n∸o n m k)

-- helper: the length side of the padding (appending the SAME forest to
--   both sides preserves the inequality).
-- Used by: nrp-●-padˡ.
pad-≤ : ∀ { l s : RE } { loc : ℕ } { w : U s } → ( q : NRP l )
  → length (proj₁ (flat {l ● s ` loc} (PairU (proj₁ (proj₂ q)) w)))
      Nat.≤ length (proj₁ (flat {l ● s ` loc} (PairU (proj₁ q) w)))
pad-≤ {l} {s} {loc} {w} ( u , ( v , ( _ , le ) ) )
  = subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w}))
               (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
               (+-monoˡ-≤ (length (proj₁ (flat {s} w))) le)

-- helper: seq₁-lift of a related pair through `●` at ANY right tree:
--   seq₁ needs NO equality premise (unlike seq₂), so padding both
--   components with one tree is legal.
-- Used by: gap-●-padˡ, mgp-●-0.
nrp-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( q : NRP l ) → NRP ( l ● s ` loc )
nrp-●-padˡ {l} {s} {loc} {w} ( u , ( v , ( d , le ) ) )
  = PairU u w , ( PairU v w
      , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w} d)
      , pad-≤ {l} {s} {loc} {w} ( u , ( v , ( d , le ) ) ) ) )

-- helper: the padding preserves the gap EXACTLY.
-- Used by: mgp-●-0.
gap-●-padˡ : ∀ { l s : RE } { loc : ℕ } { w : U s }
  → ( q : NRP l )
  → gapP ( l ● s ` loc )
      ( proj₁ (nrp-●-padˡ {l} {s} {loc} {w} q)
      , proj₁ (proj₂ (nrp-●-padˡ {l} {s} {loc} {w} q)) )
    ≡ gapP l ( proj₁ q , proj₁ (proj₂ q) )
gap-●-padˡ {l} {s} {loc} {w} ( u , ( v , _ ) )
  = trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {w})
                      (flat-PairU-len {l} {s} {loc} {v} {w}))
          (+-distrib-∸ʳ (length (proj₁ (flat {l} u)))
             (length (proj₁ (flat {l} v))) (length (proj₁ (flat {s} w))))

-- helper: does a KNOWN status carry a minimum of gap ZERO? The key of
--   a pair is a COMPUTED number, so this is a test, not a hypothesis
--   (a number ≤ 0 is 0).
-- Used by: +-goM, ●-goM.
zeroMin? : ∀ { r : RE } → KGap r
  → Maybe ( Σ[ q ∈ NRP r ] ( keyN {r} q ≡ zero ) )
zeroMin? {r} (inj₁ ( p , _ )) with keyN {r} p ≤? zero
... | yes p0 = just ( p , ≤-antisym p0 z≤n )
... | no ¬p0 = nothing
zeroMin? (inj₂ _) = nothing

-- Purpose: a `+` node whose sides BOTH have an ε-tree: the cross pair
--   of the two length-0 trees is related (choice-lr is unguarded) and
--   its gap is `0 ∸ 0 = 0`. Every star has such a tree (the empty
--   forest, `minTree`) and `at-dec r zero` decides the test.
-- Used by: +-goM.
mgp-+-0 : ∀ { l s : RE } { loc : ℕ }
  → ( u₀ : LenSearch.At l zero ) → ( v₀ : LenSearch.At s zero )
  → MGP ( l + s ` loc )
mgp-+-0 {l} {s} {loc} ( u₀ , eu ) ( v₀ , ev )
  = mgp-from0 ( nrp-+× {l} {s} {loc} ( u₀ , ( v₀ , len≤ ) ) )
      (trans (gap-+× {l} {s} {loc} ( u₀ , ( v₀ , len≤ ) ))
              (cong₂ _∸_ eu ev))
  where
  len≤ : lenU {s} v₀ Nat.≤ lenU {l} u₀
  len≤ = subst₂ _≤_ (sym ev) (sym eu) ≤-refl

-- Purpose: a child whose KNOWN minimum is 0 propagates through `+`
--   along the injection lifts (gaps preserved by gap-+ˡ/gap-+ʳ) and
--   through `●` by the seq₁-padding at any tree of the right factor.
--   The `●` rule is the new one for item 1(b): a left with a related
--   pair is never derivation-free, so `●-go` cannot see it — e.g.
--   (b + b) has the zero-gap cross pair (b, b).
-- Used by: +-goM, ●-goM.
mgp-+ˡ0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP l ) → keyN {l} q ≡ zero → MGP ( l + s ` loc )
mgp-+ˡ0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-+ˡ {l} {s} {loc} q )
      (trans (gap-+ˡ {l} {s} {loc} q) eq)

mgp-+ʳ0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP s ) → keyN {s} q ≡ zero → MGP ( l + s ` loc )
mgp-+ʳ0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-+ʳ {l} {s} {loc} q )
      (trans (gap-+ʳ {l} {s} {loc} q) eq)

mgp-●-0 : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP l ) → keyN {l} q ≡ zero → MGP ( l ● s ` loc )
mgp-●-0 {l} {s} {loc} q eq
  = mgp-from0 ( nrp-●-padˡ {l} {s} {loc} {anyTree s} q )
      (trans (gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq)

-- Purpose: ● over ANY left factor whose RIGHT factor has an ordered
--   pair of gap ZERO: the seq₂-lift of that pair (MinGap `nrp-●ʳ-pad`,
--   its gap preserved by `gap-●-pad`) is a node pair of gap 0, and NO
--   node pair has a smaller gap — the length field of an NRP bounds
--   its own gap below by 0 (`z≤n`). The mirror of MinGap `mgp-●-0`.
-- Used by: ●-goM.
mgp-●-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP s ) → keyN {s} q ≡ zero → MGP ( l ● s ` loc )
mgp-●-0ʳ {l} {s} {loc} q eq
  = nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
    , (λ q′ → subst (λ z → z Nat.≤ gapP ( l ● s ` loc )
                        ( proj₁ q′ , proj₁ (proj₂ q′) ) )
             (trans (sym eq) (sym (gap-●-pad {l} {s} {loc} {anyTree l} q)))
             z≤n)

-- helper: does a KNOWN status carry a minimum at LONG-GAP ZERO? The
--   long side of `zeroMin?`: the long-gap of a pair is a COMPUTED
--   number (`dgapP`), so this too is a test, not a hypothesis.
-- Used by: ●-goD-0ʳ.
zeroDMin? : ∀ { r : RE } → Maybe ( KLong r )
  → Maybe ( Σ[ q ∈ DNP r ]
            ( dgapP r ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero ) )
zeroDMin? {r} (just (inj₁ ( p , _ )))
    with dgapP r ( proj₁ p , proj₁ (proj₂ p) ) Nat.≟ zero
... | yes eq = just ( p , eq )
... | no ¬nz = nothing
zeroDMin? (just (inj₂ _)) = nothing
zeroDMin? nothing = nothing

-- Purpose: the DGP twin of `mgp-●-0ʳ` — a zero minimum of the RIGHT
--   factor settles the node's DGP at 0 and asks NOTHING of the left:
--   the pair survives being padded at ANY left tree
--   (`dnp-●ʳ-pad-self`: the seq₁ case would relate that tree to
--   ITSELF, `no-ᵍ-self`), the equal padding CANCELS in the long-gap
--   (`dgap-●-pad-self`) whatever the pair's own lengths are, and 0 is
--   the least long-gap there is. So this reaches the `●` shapes the
--   other D rules cannot: `dgp-●ʳ` asks `¬ RP l` AND `Uniq l` (no star
--   is unique), `●-goD-flat` asks a SINGLE-VALUED right, and the exact
--   enumeration needs a tree list, which a star-containing node has
--   not.
--   There is deliberately NO left-side twin `dgp-●-0`: a DNP pair of
--   the LEFT lifts through `●` at ANY pair of right trees (MinGap
--   `dnp-●ˡ-pad²`), so for such a pair the question is never whether
--   its long-gap is 0 but whether the right factor's TREE-LENGTH RANGE
--   absorbs it — the FIT rule below, of which the zero difference is
--   the trivial case. Only the right side needs this rule, because the
--   node's long-gap subtracts in the other direction there: padding a
--   right pair at left trees needs the PADDING pair to be DNP too.
-- Used by: ●-goD-0ʳ.
dgp-●-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( q : DNP s ) → dgapP s ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero
  → DGP ( l ● s ` loc )
dgp-●-0ʳ {l} {s} {loc} q eq
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} q
    , (λ q′ → subst (λ z → z Nat.≤ dgapP ( l ● s ` loc )
                        ( proj₁ q′ , proj₁ (proj₂ q′) ) )
             (trans (sym eq)
                (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l} q)))
             z≤n)

-- ===== EXACT DISTANCE across the two factors (§6.1) =====
--
-- The `seq₁` premise is ONLY the left derivation — it places no
-- condition on the padding at all — and the record's length field of a
-- `●` pair is an inequality between the TOTALS. So a related pair of
-- the left and ANY pair of right trees whose totals are NUMERICALLY
-- EQUAL is an ordered pair of the node with gap `m ∸ m ≡ 0`, hence a
-- MINIMUM. This is the balance equation of §6.1 read as a SEARCH:
-- `●-pad-sem` asks the pair-distance decision over the right
-- factor's LENGTH DESCRIPTION (Semilinear §8 `Dist?`) and realizes
-- the witnesses as trees; `●-pad-up`/`●-pad-dn` are the fallback
-- anchors (fix one right tree at `minTree s`, ask the complete tree
-- test `at-dec` for the other at the compensating length).

-- Purpose: the balance test: a related pair of the left and two right
--   trees with EQUAL TOTALS build, through seq₁, an ordered node pair
--   (the length field is the balance equation read through ≤-refl)
--   whose key is `m ∸ m ≡ 0` — a minimum by mgp-from0. The equality
--   is TESTED on computed numbers (`_≟_`); the tree lengths run
--   through the bridge `flat-PairU-len`.
-- Used by: ●-pad-sem, ●-pad-up, ●-pad-dn.
●-bal : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( w w′ : U s ) → Maybe ( MGP ( l ● s ` loc ) )
●-bal {l} {s} {loc} ( u , ( v , d ) ) w w′
    with (lenU {l} u + lenU {s} w) ≟ (lenU {l} v + lenU {s} w′)
... | yes eq
    = just ( mgp-from0
        ( PairU u w , ( PairU v w′
            , ( GreedyOrder.sub
                  (GreedyOrder.seq₁ {l} {s} {loc} {u} {v} {w} {w′} d)
            , subst₂ _≤_
                (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
                (sym (flat-PairU-len {l} {s} {loc} {u} {w}))
                (subst (λ z → (lenU {l} v + lenU {s} w′) ≤ z) (sym eq) ≤-refl) ) ) )
        (trans (cong₂ _∸_ (flat-PairU-len {l} {s} {loc} {u} {w})
                          (flat-PairU-len {l} {s} {loc} {v} {w′}))
               (trans (cong (λ z → z ∸ (lenU {l} v + lenU {s} w′)) eq)
                      (m≤n⇒m∸n≡0 (≤-refl {lenU {l} v + lenU {s} w′}))) ))
... | no ¬eq = nothing

-- helpers: the two directions of the balance search at a related pair
--   whose left difference is the NON-NEGATIVE number g (the ordered
--   direction) or d (the DEFICIT direction, len v > len u — excluded
--   from every published minimum yet legal through seq₁): fix the
--   FIRST right tree at `anyTree s` and search the second UP by the
--   difference (●-pad-up), or fix the SECOND and search the first UP
--   (●-pad-dn — covering both signs from one template). A `no` from
--   at-dec means NO tree of that length exists, so that candidate is
--   genuinely out of reach.
-- Used by: ●-dist.
●-pad-up : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-up {l} {s} {loc} p g with at-dec s (lenU {s} (anyTree s) + g)
... | yes ( w′ , _ ) = ●-bal {l} {s} {loc} p (anyTree s) w′
... | no ¬at = nothing

●-pad-dn : ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-dn {l} {s} {loc} p g with at-dec s (lenU {s} (anyTree s) + g)
... | yes ( w , _ ) = ●-bal {l} {s} {loc} p w (anyTree s)
... | no ¬at = nothing

-- helper: the published minimum of a KNOWN status as a BARE related
--   pair (minimality and length field dropped); nothing for an unknown
--   or EMPTY status. Used by: ●-dist.
min-rp : ∀ { r } → ( kl : Maybe ( KGap r ) ) → Maybe ( RP r )
min-rp (just (inj₁ ( ( u , ( v , ( d , _ ) ) ) , _ ))) = just ( u , ( v , d ) )
min-rp _ = nothing

-- helper: keep the first answer. Used by: ●-dist.
●-or : ∀ { a } { A : Set a } → Maybe A → Maybe A → Maybe A
●-or (just q) _ = just q
●-or nothing  q = q

-- helper: the PAIR-DISTANCE search over the right factor's length
--   DESCRIPTION (Semilinear §8 `Dist?`): when the side data realises
--   the pair (n, n + g), `realize` returns trees of exactly those
--   lengths and ●-bal runs on them. This subsumes the fixed anchors
--   whenever the right factor's side data is computable (bounded or
--   a single pump: the pair search is COMPLETE there).
-- Used by: ●-try.
●-pad-sem : ∀ { l s : RE } { loc : ℕ }
  → ( q : RP l ) → ( g : ℕ ) → Maybe ( MGP ( l ● s ` loc ) )
●-pad-sem {l} {s} {loc} q g with Sem-side (lenSL s)
... | nothing = nothing
... | just sA with Dist? (lenSL s) g sA
...   | nothing = nothing
...   | just ( n , ( m₁ , m₂ ) )
      = let ( w , _ ) = realize s n m₁
            ( w′ , _ ) = realize s (n + g) m₂
        in ●-bal {l} {s} {loc} q w w′

-- helper: the direction test for one left witness — the signed
--   difference of the pair is TESTED (both `lenU`s are computed
--   numbers); the description search runs FIRST, the fixed-anchor
--   searches are the fallback. Used by: ●-dist.
●-try : ∀ { l s : RE } { loc : ℕ }
  → ( q : RP l ) → Maybe ( MGP ( l ● s ` loc ) )
●-try {l} {s} {loc} q with lenU {l} (proj₁ (proj₂ q)) ≤? lenU {l} (proj₁ q)
... | yes _ = ●-or (●-pad-sem {l} {s} {loc} q
                      (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q))))
                   (●-or (●-pad-up {l} {s} {loc} q
                        (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q))))
                         (●-pad-dn {l} {s} {loc} q
                        (lenU {l} (proj₁ q) ∸ lenU {l} (proj₁ (proj₂ q)))))
... | no  _ = ●-or (●-pad-sem {l} {s} {loc} q
                      (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q)))
                   (●-or (●-pad-dn {l} {s} {loc} q
                        (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q)))
                         (●-pad-up {l} {s} {loc} q
                        (lenU {l} (proj₁ (proj₂ q)) ∸ lenU {l} (proj₁ q))))

-- Purpose: the exact-distance search at a RELATED left: run the
--   balance for BOTH left witnesses — the published minimum (always
--   an ordered pair) and the structural `rp?` witness (which may be a
--   DEFICIT pair no minimum carries). The signed difference is TESTED
--   (`lenU` of a pair is a computed number), not hypothesised. Per
--   difference the description search `●-pad-sem` runs FIRST (complete
--   at a bounded right factor, exact-period multiples at a star); the
--   fixed-anchor `at-dec` searches are the fallback. A `nothing` here
--   means neither search found a witness — it does NOT refute the
--   rule (other paddings may exist: §8).
-- Used by: ●-goM-d.
●-dist : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → Maybe ( MGP ( l ● s ` loc ) )
●-dist {l} {s} {loc} kl p with p | min-rp kl
... | ( u , ( v , d ) ) | just ( u₁ , ( v₁ , d₁ ) )
    = ●-or (●-try {l} {s} {loc} ( u₁ , ( v₁ , d₁ ) ))
           (●-try {l} {s} {loc} ( u , ( v , d ) ))
... | ( u , ( v , d ) ) | nothing = ●-try {l} {s} {loc} ( u , ( v , d ) )

-- Purpose: the star-free exact search, in status form: TOTAL by
--   construction — the search either FINDS the minimum or proves that
--   no pair of the (complete) tree list passes the predicate, and that
--   proof IS the `inj₂` verdict (`¬nrp`). There is no don't-know here.
-- Used by: KnownM?, KnownD? (also through the fallback sfM-go/sfD-go).
sfM : ( r : RE ) → ( sf : StarFree r ) → KGap r
sfM r sf with mgpSR r sf
... | MinGap.none noq = inj₂ ( ¬nrp r sf noq )
... | MinGap.found ( u , v ) m∈ q best
    = inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) )

-- the DGP-side dual of sfM, total by the same argument (`¬dnp`).
sfD : ( r : RE ) → ( sf : StarFree r ) → KLong r
sfD r sf with dgpSR r sf
... | MinGap.none noq = inj₂ ( ¬dnp r sf noq )
... | MinGap.found ( u , v ) m∈ q best
    = inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) )

-- Purpose: the exact star-free searches as a FALLBACK: whenever a
--   structural dispatch declines, the node is still decided EXACTLY
--   when `sf?` says it is star-free. `●-go`, `●-goD`, `●-goD-flat`,
--   `●-goM-d` and the `+` clauses of KnownM?/KnownD? run it as their
--   last case, so a star-free regex never ends in a don't-know.
-- Used by: ●-go, ●-goD, ●-goD-flat, ●-goM-d, KnownM?, KnownD?.
sfM-go : ( r : RE ) → Maybe ( KGap r )
sfM-go r with sf? r
... | yes sf = just ( sfM r sf )
... | no ¬sf = nothing

sfD-go : ( r : RE ) → Maybe ( KLong r )
sfD-go r with sf? r
... | yes sf = just ( sfD r sf )
... | no ¬sf = nothing

-- the Maybe-lifting of the `+` dispatch: the node is KNOWN only when
--   both children are. The ZERO tests run FIRST — the ε-cross pair of
--   two ε-trees, then the propagation of a child minimum of 0 — both
--   settle the node WITHOUT any window question; the general case is
--   the window fold `+-go`.
-- Used by: KnownM?.
+-goM : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KGap l ) → Maybe ( KGap s )
  → Maybe ( KGap ( l + s ` loc ) )
+-goM {l} {s} {loc} (just kl) (just ks)
    with at-dec l zero | at-dec s zero | zeroMin? kl | zeroMin? ks
... | yes u₀ | yes v₀ | _ | _
    = just ( inj₁ ( mgp-+-0 {l} {s} {loc} u₀ v₀ ) )
... | _ | _ | just ( q , eq ) | _
    = just ( inj₁ ( mgp-+ˡ0 {l} {s} {loc} q eq ) )
... | _ | _ | nothing | just ( q , eq )
    = just ( inj₁ ( mgp-+ʳ0 {l} {s} {loc} q eq ) )
... | _ | _ | nothing | nothing = +-go {l} {s} {loc} kl ks
+-goM _ _ = nothing

-- Purpose: ● with a derivation-free LEFT factor: the right status composes when
--   it carries a minimum (mgp-●ʳ, MinGap); when it only says the right
--   family is EMPTY the node family is empty too — inv-NRP-● re-reads
--   any ordered pair at (l ● s) as one at s (the seq₁ case would be a
--   related pair of l, excluded by ¬rl). An UNKNOWN right status is
--   answered by the exact star-free search — the last case, so a
--   star-free node never ends in a don't-know.
●-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KGap s ) )
  → Maybe ( KGap ( l ● s ` loc ) )
●-go {l} {s} {loc} ¬rl (just (inj₁ qs))
    = just ( inj₁ ( mgp-●ʳ {l} {s} {loc} ¬rl qs ) )
●-go {l} {s} {loc} ¬rl (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-NRP-● ¬rl q₂) ) ) )
●-go {l} {s} {loc} ¬rl nothing = sfM-go ( l ● s ` loc )

-- Purpose: ● with a derivation-free LEFT factor, DGP side: the right
--   status composes through the seq₂-lift (`dgp-●ʳ`, MinGap) and a
--   right EMPTY verdict composes to a node EMPTY verdict (`inv-DNP-●`).
--   Both hypotheses the composition asks for — `¬ RP l` (the complete
--   `rp?`) and `Uniq l` (MinGap `uniq?`) — are computed data, so the
--   only remaining don't-know here is an unknown right status; at a
--   NON-unique left the exact star-free search answers instead (the
--   `no ¬ul` case), which settles every star-free node.
-- Used by: KnownD?.
●-goD-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ul : MinGap.Uniq l )
  → ( ks : Maybe ( KLong s ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₁ pS))
    = just ( inj₁ ( dgp-●ʳ {l} {s} {loc} ¬rl ul pS ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-DNP-● {l} {s} {loc} ¬rl ul q₂) ) ) )
●-goD-go _ _ _ = nothing

-- Purpose: the `●` dispatch with NO hypothesis on the OTHER factor, DGP
--   side: when the RIGHT factor's KNOWN minimum sits at LONG-GAP 0 the
--   node has that minimum seq₂-lifted past ANY left tree
--   (`dgp-●-0ʳ`) — the padding cancels in the long-gap and 0 is the
--   least long-gap a pair can have. The test reads a COMPUTED number
--   (`zeroDMin?`), so it is a decision, not a hypothesis; §7 (11)
--   ablates it at a factor whose minimum is POSITIVE. The rules below
--   cannot reach these shapes: `dgp-●ʳ` asks `Uniq l` as well as
--   `¬ RP l` — every STAR-containing left is non-unique (a forest
--   against its own extension) — and `●-goD-flat` asks for a
--   SINGLE-VALUED right; the exact enumeration needs a tree list, which
--   a star-containing node does not have. The left factor's zero
--   minimum needs no separate rule: it is the trivial case of the FIT
--   rule (`●-goD-fit`), which the same dispatch runs.
-- Used by: KnownD? (the `yes rp` branch of the `●` clause — the branch
--   a star-containing left ALWAYS arrives at: every star root carries
--   an ordered pair (`mgpZ?`/`dgpZ?`, MinGap) and the `●`/`+` lifts
--   carry it outward, so `rp?` says yes wherever a star occurs).
●-goD-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( ks : Maybe ( KLong s ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-0ʳ {l} {s} {loc} ks with zeroDMin? ks
... | just ( q , eq ) = just ( inj₁ ( dgp-●-0ʳ {l} {s} {loc} q eq ) )
... | nothing = nothing

●-goD : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KLong s ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD {l} {s} {loc} ¬rl ks with uniq? l
... | yes ul = ●-goD-go {l} {s} {loc} ¬rl ul ks
... | no ¬ul = sfD-go ( l ● s ` loc )

-- Purpose: the DGP-side companion of `●-goM-flat`: `●` over a
--   SINGLE-VALUED right factor (`flatVal? s` — every tree of `s` has
--   one flat length). Two disjoint cases, both exact:
--   * the right factor HAS a DNP pair (`dnp? s`): the node's DGP is
--     `zero` — that pair, padded by the same left tree, is a DNP pair
--     of the node and its long-gap is n ∸ n = 0, the least possible
--     (`dgp-●ˡ-flat0`); no min-gap scan, no window;
--   * the right factor has AT MOST ONE tree (`uniq? s`): the node's
--     DNP pairs are exactly the seq₁-lifts of the left's, so the left
--     DGP transports and a left EMPTY verdict composes
--     (`dgp-●ˡ-uniq`, `dgp-●ˡ-uniq-no`).
--   A right factor that is NOT single-valued ends at the exact
--   star-free search (the last clause). A single-valued one whose two
--   tests decline goes through `●-goD-uniq`, and that is enough for a
--   STAR-FREE node: a star-free `s` with more than one tree HAS a DNP
--   pair (`dnp?` is complete there), with at most one tree `uniq? s`
--   answers, and a star-free left always carries a status.
-- the second case of ●-goD-flat (the right factor is single-tree); the
--   first case is in ●-goD-flat. Used by: ●-goD-flat.
●-goD-uniq : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-uniq {l} {s} {loc} kl with uniq? s
... | yes uq with kl
...   | just (inj₁ q)  = just ( inj₁ ( dgp-●ˡ-uniq {l} {s} {loc} q uq ) )
...   | just (inj₂ ¬q) = just ( inj₂ ( dgp-●ˡ-uniq-no {l} {s} {loc} ¬q uq ) )
...   | nothing        = nothing
●-goD-uniq {l} {s} {loc} kl | no ¬uq = nothing

-- Used by: KnownD?.
●-goD-flat : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-flat {l} {s} {loc} kl (just ( n , fv )) with dnp? s
... | just p = just ( inj₁ ( dgp-●ˡ-flat0 {l} {s} {loc} {n} fv p ) )
... | nothing = ●-goD-uniq {l} {s} {loc} kl
●-goD-flat {l} {s} {loc} kl nothing = sfD-go ( l ● s ` loc )


-- ===== the FIT rule: a left DNP pair absorbed by the right's lengths =====

-- Purpose: a `●` whose LEFT factor carries a DNP pair publishes a node
--   DGP at LONG-GAP 0 as SOON as the right factor has two trees whose
--   length difference absorbs that pair's long-gap: padding the pair's
--   SHORTER tree with the LONGER right tree and its longer tree with
--   the shorter one makes the two differences cancel. The node pair is
--   still DNP (`dnp-●ˡ-pad²`, MinGap: seq₁ reads the left pair, seq₂
--   equates its own trees — NOTHING is asked of the padding), its
--   long-gap is the pair's difference PLUS the padding difference
--   (`dgap-●-pad²`), and that sum is 0 by `fit` — the least long-gap
--   a pair can have, so the minimality is free and the node's pair
--   family is never inverted. Only the PAIR is used, not its
--   minimality: the caller passes the record's MINIMAL pair, which
--   makes the test as permissive as this shape allows. Unlike
--   `dgp-●-0ʳ` nothing cancels here, so the hypothesis is arithmetic —
--   decidable only because the caller supplies both trees by
--   COMPUTATION (`●-goD-fit`).
-- Used by: ●-goD-fit.
dgp-●-fit : ∀ { l s : RE } { loc : ℕ } { wh wl : U s }
  → ( q : DNP l )
  → ( fit : keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
          Nat.≤ length (proj₁ (flat {s} wh)) )
  → DGP ( l ● s ` loc )
dgp-●-fit {l} {s} {loc} {wh} {wl} q fit
  = dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q
    , ( λ q′ → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q′ , proj₁ (proj₂ q′) ) )
               (sym z0) z≤n )
  where
  lv = length (proj₁ (flat {l} (proj₁ (proj₂ q))))
  lu = length (proj₁ (flat {l} (proj₁ q)))
  lw = length (proj₁ (flat {s} wl))
  hw = length (proj₁ (flat {s} wh))
  -- the pair is at most as long as its own difference plus its first
  --   tree (`m≤n+m∸n`), and `fit` bounds that difference by the
  --   padding difference.
  le-fit : lv Nat.+ lw Nat.≤ lu Nat.+ hw
  le-fit = ≤-trans (subst ( λ z → lv Nat.+ lw Nat.≤ z )
                          (+-assoc lu (lv Nat.∸ lu) lw)
                          (+-monoˡ-≤ lw (m≤n+m∸n lv lu)))
                   (+-monoʳ-≤ lu fit)
  z0 : dgapP ( l ● s ` loc )
         ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q)
         , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wh} {wl} q) ) )
     ≡ zero
  z0 = trans (dgap-●-pad² {l} {s} {loc} {wh} {wl} q)
             (m≤n⇒m∸n≡0 le-fit)

-- helpers: the two COMPUTED inputs of the dispatch — the range question
--   at a BOUNDED right, and a tree of an UNBOUNDED right that absorbs
--   the difference against the factor's MIN tree.
-- Used by: ●-goD-fit.
fit-test? : ∀ { l s : RE } → ( q : DNP l ) → ( wh wl : U s )
  → Dec ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
        Nat.≤ length (proj₁ (flat {s} wh)) )
fit-test? {l} {s} q wh wl
  = ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl)) )
      Nat.≤? length (proj₁ (flat {s} wh))

absorb-tree : ∀ { l s : RE } → ( q : DNP l ) → ( h : Unbounded s )
  → ( wl : U s )
  → Σ[ wh ∈ U s ] ( keyD {l} q Nat.+ length (proj₁ (flat {s} wl))
                  Nat.≤ length (proj₁ (flat {s} wh)) )
absorb-tree {l} {s} q h wl
  = let ( wh , sw ) = bigTree s h
                          (keyD {l} q Nat.+ length (proj₁ (flat {s} wl)))
    in wh , (≤-trans (m≤n⇒m≤1+n ≤-refl) sw)

-- Purpose: run the FIT rule on COMPUTED data — the right factor's tree
--   length range (`bounds s`, StarBound). Bounded (`inj₂`): take the
--   factor's MAX tree and its MIN tree, the widest range the factor
--   has, and ask the numeric question `pair difference + min length ≤
--   max length` (`fit-test?`). Unbounded (`inj₁`): the range is
--   unlimited, so `absorb-tree` (`bigTree`, StarBound) supplies a tree
--   that absorbs the difference and NO question is asked. Nothing else
--   is asked of the right factor — no single value, no status, no tree
--   list — so this is the D rule that reaches a `●` over a
--   STAR-CONTAINING left and a MULTI-VALUED right, which `dgp-●ʳ`
--   cannot (`Uniq l`: no star is unique) and `●-goD-flat` cannot
--   (SINGLE-VALUED right). The left record contributes ONLY its PAIR,
--   so a factor whose status is known at all is enough.
-- Used by: KnownD? (both `●` clauses, after the zero test and the
--   single-valued-right dispatch, which is also where the exact
--   star-free search runs — so the search is never skipped for a
--   star-free node).
●-goD-fit : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-fit {l} {s} {loc} (just (inj₁ ( q , _ ))) (inj₁ h) ( _ , ( wl , _ ) )
    with absorb-tree q h wl
... | ( wh , fit ) = just ( inj₁ ( dgp-●-fit {l} {s} {loc} {wh} {wl} q fit ) )
●-goD-fit {l} {s} {loc} (just (inj₁ ( q , _ ))) (inj₂ ( _ , ( wh , _ ) ) )
              ( _ , ( wl , _ ) ) with fit-test? q wh wl
... | yes fit = just ( inj₁ ( dgp-●-fit {l} {s} {loc} {wh} {wl} q fit ) )
... | no ¬fit = nothing
●-goD-fit _ _ _ = nothing


-- ===== the MIN rule: the smaller of the two D families wins at a
--   BOUNDED right (the first NON-ZERO publication at `●`) =====

-- Purpose: a `●` over a BOUNDED right factor whose OWN DGP is the
--   SMALLER of the two families publishes that value: the right pair
--   seq₂-lifted past ANY left tree (`dnp-●ʳ-pad-self`, its long-gap
--   unchanged by `dgap-●-pad-self`) is the node's minimum. Why nothing
--   else can beat it: every node DNP pair is either an unrelated LEFT
--   pair padded by two right trees — then its long-gap is at least the
--   left family's minimum MINUS the right factor's MAX length, which by
--   the hypothesis is at least `R` — or an equal-left-tree lift of a
--   DNP pair of the right, which is at least `R` by the right record
--   (MinGap `lb-DNP-●`: no hypothesis on either regex, because `DNP`
--   already rules out both premises of a node derivation). `dgp-●ʳ`
--   cannot do this at all: naming the surviving family needs `¬ RP l`
--   and `Uniq l`, while a bound only has to cover the two cases.
-- Used by: ●-goD-min.
dgp-●-min : ∀ { l s : RE } { loc : ℕ } { M : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( smaller : keyD {s} (proj₁ pS) Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ M ) )
  → DGP ( l ● s ` loc )
dgp-●-min {l} {s} {loc} {M} pL pS mlen smaller
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)
    , ( λ q → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q , proj₁ (proj₂ q) ) )
               (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)))
               (lb-DNP-● {l} {s} {loc} q (proj₂ pL) (proj₂ pS) mlen smaller) )

-- Purpose: run the MIN rule on the two KNOWN records and the right
--   factor's MAX length (`bounds s`, StarBound). The test
--   `R ≤ L ∸ M` is a decision on the two published numbers and the
--   computed bound; a BOUNDED right is required, and correctly so — an
--   UNBOUNDED right makes the left family's infimum `0`, which is the
--   case the FIT rule already answers exactly.
-- Used by: ●-goD-tail.
●-goD-min : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KLong l ) ) → ( ks : Maybe ( KLong s ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-min {l} {s} {loc} (just (inj₁ pL)) (just (inj₁ pS))
              (inj₂ ( M , ( _ , ( mj , _ ) ) ) )
    with ( keyD {s} (proj₁ pS) ) Nat.≤? ( keyD {l} (proj₁ pL) Nat.∸ M )
... | yes smaller
    = just ( inj₁ ( dgp-●-min {l} {s} {loc} {M} pL pS (len-MaxLen mj)
               smaller ) )
... | no ¬smaller = nothing
●-goD-min _ _ _ = nothing

-- Purpose: the `●` rule that closes the MIN rule's window
--   `M < L ∧ L ∸ M < R`: the published value is the smaller of the
--   right minimum `R` and the left minimum MINUS the right factor's
--   WHOLE RANGE `M ∸ m` (MinGap `lb-DNP-●-pairR` — the left pair's
--   gap can be cancelled by at most the RANGE, not by `M` itself,
--   because both right trees carry lengths, the SHORTER one's being
--   the MIN length). The witness is the achieving side's: when
--   `R ≤ L ∸ (M ∸ m)` the right pair self-padded past ANY left tree
--   (as in `dgp-●-min`); otherwise the left record pair padded at the
--   right factor's EXTREME trees, whose gap is EXACTLY the published
--   value (`∸-ext`, the extreme lengths coming from `bounds s` and
--   `minTree s`). The MIN rule's test `R ≤ L ∸ M` is the case
--   `m ≡ 0` of the comparison run here, so the two rules agree where
--   both fire.
-- Used by: ●-goD-pairR.
dgp-●-pairR : ∀ { l s : RE } { loc : ℕ } { M m : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( nlen : ( w : U s ) → m Nat.≤ length (proj₁ (flat {s} w)) )
  → ( smaller : keyD {s} (proj₁ pS)
              Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) ) )
  → DGP ( l ● s ` loc )
dgp-●-pairR {l} {s} {loc} {M} {m} pL pS mlen nlen smaller
  = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (proj₁ pS)
    , ( λ q → subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                          ( proj₁ q , proj₁ (proj₂ q) ) )
               (sym (dgap-●-pad-self {l} {s} {loc} {anyTree l}
                                 (proj₁ pS)))
               (lb-DNP-●-pairR {l} {s} {loc} q (proj₂ pL) (proj₂ pS)
                    mlen nlen ≤-refl smaller) )

-- the left case: the EXTREME-TREE padding achieves the published
--   value EXACTLY, and the declined comparison says no right pair
--   beats it.
dgp-●-pairRˡ : ∀ { l s : RE } { loc : ℕ } { M m : ℕ }
  → ( pL : DGP l ) → ( pS : DGP s )
  → ( mlen : ( w : U s ) → length (proj₁ (flat {s} w)) Nat.≤ M )
  → ( nlen : ( w : U s ) → m Nat.≤ length (proj₁ (flat {s} w)) )
  → ( wM : U s )
  → ( eM : length (proj₁ (flat {s} wM)) ≡ M )
  → ( wm : U s )
  → ( em : length (proj₁ (flat {s} wm)) ≡ m )
  → ( bigger : ¬ ( keyD {s} (proj₁ pS)
                 Nat.≤ ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) ) ) )
  → DGP ( l ● s ` loc )
dgp-●-pairRˡ {l} {s} {loc} {M} {m} pL pS mlen nlen wM eM wm em bigger
  = dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p , min-q
  where
  p = proj₁ pL
  lv = length (proj₁ (flat {l} (proj₁ (proj₂ p))))
  lu = length (proj₁ (flat {l} (proj₁ p)))
  m≤M = ≤-trans (nlen (anyTree s)) (mlen (anyTree s))
  eq : dgapP ( l ● s ` loc )
         ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p)
         , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p) ) )
     ≡ dgapP l ( proj₁ p , proj₁ (proj₂ p) ) Nat.∸ ( M Nat.∸ m )
  eq = trans (dgap-●-pad² {l} {s} {loc} {wM} {wm} p)
       (trans (cong ( λ h → ( lv Nat.+ h ) Nat.∸
                        ( lu Nat.+ length (proj₁ (flat {s} wM)) ) ) em)
          (trans (cong ( λ h → ( lv Nat.+ m ) Nat.∸ ( lu Nat.+ h ) ) eM)
             (sym (∸-ext lu lv m M m≤M))))
  min-q : ( q : DNP ( l ● s ` loc ) )
    → dgapP ( l ● s ` loc )
        ( proj₁ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p)
        , proj₁ (proj₂ (dnp-●ˡ-pad² {l} {s} {loc} {wM} {wm} p) ) )
      Nat.≤ dgapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) )
  min-q q = subst ( λ z → z Nat.≤ dgapP ( l ● s ` loc )
                        ( proj₁ q , proj₁ (proj₂ q) ) )
              (sym eq)
              (lb-DNP-●-pairR {l} {s} {loc} q (proj₂ pL) (proj₂ pS)
                 mlen nlen (<⇒≤ (≰⇒> bigger)) ≤-refl)

-- Purpose: run the PAIR rule on the two KNOWN records and the right
--   factor's EXTREME TREES (`bounds s` gives the MAX tree and its
--   upper bound, `minTree s` the MIN tree and its lower bound). The
--   comparison `R ≤? L ∸ (M ∸ m)` decides which side's witness is
--   published; BOTH answers are given, so this rule is exactly what
--   `●-goD-min`'s decline at `L ∸ M < R` leaves.
-- Used by: ●-goD-tail.
●-goD-pairR : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KLong l ) → Maybe ( KLong s )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-pairR {l} {s} {loc} (just (inj₁ pL)) (just (inj₁ pS))
              (inj₂ ( M , ( wM , ( mj , eM ) ) ))
              ( m , ( wm , ( mi , em ) ) )
    with keyD {s} (proj₁ pS) Nat.≤?
           ( keyD {l} (proj₁ pL) Nat.∸ ( M Nat.∸ m ) )
... | yes smaller
    = just ( inj₁ ( dgp-●-pairR {l} {s} {loc} {M} {m} pL pS
                      (len-MaxLen mj) (len-MinLen mi) smaller ) )
... | no bigger
    = just ( inj₁ ( dgp-●-pairRˡ {l} {s} {loc} {M} {m} pL pS
                      (len-MaxLen mj) (len-MinLen mi)
                      wM eM wm em bigger ) )
●-goD-pairR _ _ _ _ = nothing

-- Purpose: the tail BOTH `●` clauses of `KnownD?` share once their own
--   dispatch has declined: the single-valued-right rule (which is also
--   where the exact star-free search runs), then the FIT rule, then the
--   MIN rule. The two records are read from the SAME `KnownD?` calls
--   the clauses already evaluate for their own dispatch. The order is:
--   single-valued, FIT, MIN, then PAIR (which only fires where MIN
--   declined). The three COMPUTED inputs of the right factor
--   (`flatVal? s`, `bounds s`, `minTree s`, MinGap/StarBound) are
--   PARAMETERS, each passed to every rule that reads it — the rules
--   never recompute them, so the whole tail reads each number of the
--   right factor at most once.
-- Used by: KnownD?.
●-goD-tail : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( KLong l ) → Maybe ( KLong s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD-tail {l} {s} {loc} kl ks fvs bs ms
  with ●-goD-flat {l} {s} {loc} kl fvs
... | just k = just k
... | nothing with ●-goD-fit {l} {s} {loc} kl bs ms
...   | just k  = just k
...   | nothing with ●-goD-min {l} {s} {loc} kl ks bs
...     | just k  = just k
...     | nothing = ●-goD-pairR {l} {s} {loc} kl ks bs ms


-- ===== the PAIR-SET SPECTRUM at `●`: walking the left's differences =====

-- helper: run the balance search on a computed witness, when there is
--   one (the description can decide a length is realised and still
--   leave the EMPTY forest, which carries no related pair).
-- Used by: ●-mult.
●-try-w : ∀ { l s loc } → ( mq : Maybe ( RP l ) )
  → Maybe ( MGP ( l ● s ` loc ) )
●-try-w {l} {s} {loc} (just q) = ●-try {l} {s} {loc} q
●-try-w {l} {s} {loc} nothing  = nothing

-- helper: a NON-EMPTY FOREST witness at the star: any list of body
--   trees is related to the EMPTY forest by `star-cons-nil` (which has
--   no premise). The difference of that related pair is the forest
--   WEIGHT — a length of the star. (The EMPTY forest has no derivation
--   to itself — the order has no reflexivity constructor — so the
--   difference 0 at the star is left to the rules that run published
--   witnesses.)
-- Used by: ●-mult.
rp-★-list : ∀ { m nε loc } → ( ws : List (U m) ) → Maybe ( RP ( m * nε ` loc ) )
rp-★-list {m} {nε} {loc} List.[] = nothing
rp-★-list {m} {nε} {loc} (x List.∷ xs)
  = just ( ListU {m} {nε} {loc} (x List.∷ xs)
         , ( ListU {m} {nε} {loc} List.[]
           , GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}) ) )

-- helper: an RP of a factor is an RP of a `●` NODE when BOTH sides are
--   padded with the SAME tree — `seq₁` places no condition on the
--   padding, and the padding CANCELS in the pair's difference
--   (|u|+|t| ∸ |v|+|t| ≡ |u| ∸ |v|). This carries a star's witnesses
--   through a right-hand factor of the LEFT, which is where the
--   differences of the star are still available.
-- Used by: CT?.
rp-●-pad : ∀ { l r loc } → ( t : U r ) → ( mq : Maybe ( RP l ) )
  → Maybe ( RP ( l ● r ` loc ) )
rp-●-pad {l} {r} {loc} t (just ( u , ( v , d ) ))
  = just ( PairU {l} {r} {loc} u t
         , ( PairU {l} {r} {loc} v t
           , GreedyOrder.sub (GreedyOrder.seq₁ {l} {r} {loc} {u} {v} {t} {t} d) ) )
rp-●-pad {l} {r} {loc} t nothing = nothing

-- the SAME transport through a factor on the LEFT of the star: `seq₂`
--   at EQUAL padding trees, so NOTHING is asked of that factor — any
--   single tree of it pads both sides and cancels in the difference.
--   This carries a star's witnesses out of a TRAILING position
--   `X ● (m ★)` (the `●-min-★tail` shape on the spectrum side).
-- Used by: CT?.
rp-●-padˡ : ∀ { r l loc } → ( t : U r ) → ( mq : Maybe ( RP l ) )
  → Maybe ( RP ( r ● l ` loc ) )
rp-●-padˡ {r} {l} {loc} t (just ( u , ( v , d ) ))
  = just ( PairU {r} {l} {loc} t u
         , ( PairU {r} {l} {loc} t v
           , GreedyOrder.sub (GreedyOrder.seq₂ {r} {l} {loc} {t} {t} {u} {v}
                                refl d) ) )
rp-●-padˡ {r} {l} {loc} t nothing = nothing

-- the lifts through a SUM branch (`choice-ll`/`choice-rr`): a pair of
--   one branch is a pair of the sum, the injection adds nothing to the
--   lengths, so the difference is EXACTLY preserved.
-- Used by: CT?.
rp-+ˡ : ∀ { l s loc } → ( mq : Maybe ( RP l ) ) → Maybe ( RP ( l + s ` loc ) )
rp-+ˡ {l} {s} {loc} (just ( u , ( v , d ) ))
  = just ( LeftU {l} {s} {loc} u
         , ( LeftU {l} {s} {loc} v
           , GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc} {u} {v} d) ) )
rp-+ˡ {l} {s} {loc} nothing = nothing

-- Used by: CT?.
rp-+ʳ : ∀ { l s loc } → ( mq : Maybe ( RP s ) ) → Maybe ( RP ( l + s ` loc ) )
rp-+ʳ {l} {s} {loc} (just ( u , ( v , d ) ))
  = just ( RightU {l} {s} {loc} u
         , ( RightU {l} {s} {loc} v
           , GreedyOrder.sub (GreedyOrder.choice-rr {l} {s} {loc} {u} {v} d) ) )
rp-+ʳ {l} {s} {loc} nothing = nothing

-- the STAR-CORE search: does the regex reach a star `m ★` through a
--   spine of `●`s and `+`s, and if so it returns the core AND the
--   transport of the core's related pairs into the WHOLE regex: at a
--   `●` the pair of the reached side is padded on the other side with
--   ONE TREE of the sibling (`anyTree`, no hypothesis); at a `+` it is
--   injected. Every transport preserves the pair's DIFFERENCE exactly
--   (equal padding / injection), so any witness built at the core is
--   a witness at the whole regex with the same difference. LEFT-MOST
--   search: the first core found (in the left spine, else the right
--   factor) is used — any core is sound. The search answers `nothing`
--   exactly for the STAR-FREE regexes (structural induction: the
--   `●`/`+` clauses recurse into both factors before declining).
-- Used by: ●-goM-★.
CT? : ( l : RE ) → Maybe ( Σ[ m ∈ RE ] Σ[ nε ∈ ε∉ m ] Σ[ loc₂ ∈ ℕ ]
        ( Maybe ( RP ( m * nε ` loc₂ ) ) → Maybe ( RP l ) ) )
CT? ( m * nε ` loc₂ ) = just ( m , ( nε , ( loc₂ , λ mq → mq ) ) )
CT? ( l₁ ● r₁ ` loc₃ ) with CT? l₁
... | just ( m , ( nε , ( loc₂ , up ) ) )
    = just ( m , ( nε , ( loc₂
      , λ mq → rp-●-pad {l = l₁} {r₁} {loc₃} (anyTree r₁) (up mq) ) ) )
... | nothing with CT? r₁
...   | just ( m , ( nε , ( loc₂ , up ) ) )
          = just ( m , ( nε , ( loc₂
            , λ mq → rp-●-padˡ {r = l₁} {l = r₁} {loc = loc₃}
                       (anyTree l₁) (up mq) ) ) )
...   | nothing = nothing
CT? ( l₁ + r₁ ` loc₃ ) with CT? l₁
... | just ( m , ( nε , ( loc₂ , up ) ) )
    = just ( m , ( nε , ( loc₂
      , λ mq → rp-+ˡ {l = l₁} {s = r₁} {loc = loc₃} (up mq) ) ) )
... | nothing with CT? r₁
...   | just ( m , ( nε , ( loc₂ , up ) ) )
          = just ( m , ( nε , ( loc₂
            , λ mq → rp-+ʳ {l = l₁} {s = r₁} {loc = loc₃} (up mq) ) ) )
...   | nothing = nothing
CT? RE.ε              = nothing
CT? ( $ c ` loc₂ )    = nothing

-- Purpose: the star-core search DECLINES EXACTLY at a star-free regex.
--   The prose at `CT?` claimed this; here it is a THEOREM, and it is the
--   FIRST STEP of the dispatch chain's CONVERSE: `●-goM-★` runs `CT?`
--   before anything else, so at a node whose left contains a star the
--   spectrum rule is never skipped for SHAPE reasons — whatever stays
--   open there is the right factor's description (`Sem-side`) and the
--   scan (`●-mult`), not the search for the core.
--
--   WHY IT IS NOT ONE STRUCTURAL INDUCTION: the node's core search and a
--   factor's live in DIFFERENT TYPES — `CT?`'s last component is a
--   transport into `RP l`, so `CT? ( l₁ ● r₁ ` loc )` and `CT? r₁` cannot
--   be related by an equation at all (measured: `r₁ != ( l₁ ● r₁ ` loc )`
--   when the equation is even stated). And casing on a subterm refines
--   the GOAL but leaves a hypothesis holding the UNREDUCED node (a
--   20-line scratch model reproduces both facts). So the two directions
--   are proved separately and glued through the DECIDABILITY of `sf?`:
--   `CT?-sf` (star-free ⇒ decline) by induction on the derivation, and
--   `CT?-some` (not star-free ⇒ answer) by induction on the regex, where
--   every branch ends in a contradiction rather than a transport.
-- Used by: §6.5 (the converse's first step).
just≢nothing-CT? : { A : Set } { x : A } → just x ≡ nothing → ⊥
just≢nothing-CT? ()

-- star-free ⇒ the search declines
CT?-sf : ( l : RE ) → StarFree l → CT? l ≡ nothing
CT?-sf RE.ε sf = refl
CT?-sf ( $ c ` loc ) sf = refl
-- `StarFree` has no star constructor, so this clause is vacuous
CT?-sf ( m * nε ` loc ) ()
CT?-sf ( l₁ ● r₁ ` loc ) ( sf-● sf₁ sf₂ )
      with CT? l₁ | CT?-sf l₁ sf₁
CT?-sf ( l₁ ● r₁ ` loc ) ( sf-● sf₁ sf₂ ) | just _ | ()
CT?-sf ( l₁ ● r₁ ` loc ) ( sf-● sf₁ sf₂ ) | nothing | refl
      with CT? r₁ | CT?-sf r₁ sf₂
CT?-sf ( l₁ ● r₁ ` loc ) ( sf-● sf₁ sf₂ ) | nothing | refl | just _ | ()
CT?-sf ( l₁ ● r₁ ` loc ) ( sf-● sf₁ sf₂ ) | nothing | refl | nothing | refl
      = refl
CT?-sf ( l₁ + r₁ ` loc ) ( sf-+ sf₁ sf₂ )
      with CT? l₁ | CT?-sf l₁ sf₁
CT?-sf ( l₁ + r₁ ` loc ) ( sf-+ sf₁ sf₂ ) | just _ | ()
CT?-sf ( l₁ + r₁ ` loc ) ( sf-+ sf₁ sf₂ ) | nothing | refl
      with CT? r₁ | CT?-sf r₁ sf₂
CT?-sf ( l₁ + r₁ ` loc ) ( sf-+ sf₁ sf₂ ) | nothing | refl | just _ | ()
CT?-sf ( l₁ + r₁ ` loc ) ( sf-+ sf₁ sf₂ ) | nothing | refl | nothing | refl
      = refl

-- the four shape facts the `●`/`+` cases above need. Each says: the
-- node's search answers whenever the relevant factor's does, so a
-- DECLINE of the node contradicts it. (No equation between the node's
-- `CT?` and a factor's is stated anywhere — they have different types.)
CT?-●-ˡ : ( l₁ r₁ : RE ) ( loc : ℕ )
  → ( jl : CT? l₁ ≢ nothing ) → CT? ( l₁ ● r₁ ` loc ) ≢ nothing
CT?-●-ˡ l₁ r₁ loc jl e
      with CT? l₁
CT?-●-ˡ l₁ r₁ loc jl e | just _ = ⊥-elim ( just≢nothing-CT? e )
CT?-●-ˡ l₁ r₁ loc jl e | nothing = ⊥-elim ( jl refl )

CT?-+-ˡ : ( l₁ r₁ : RE ) ( loc : ℕ )
  → ( jl : CT? l₁ ≢ nothing ) → CT? ( l₁ + r₁ ` loc ) ≢ nothing
CT?-+-ˡ l₁ r₁ loc jl e
      with CT? l₁
CT?-+-ˡ l₁ r₁ loc jl e | just _ = ⊥-elim ( just≢nothing-CT? e )
CT?-+-ˡ l₁ r₁ loc jl e | nothing = ⊥-elim ( jl refl )

CT?-●-≢ : ( l₁ r₁ : RE ) ( loc : ℕ )
  → ( el : CT? l₁ ≡ nothing ) → ( jr : CT? r₁ ≢ nothing )
  → CT? ( l₁ ● r₁ ` loc ) ≢ nothing
CT?-●-≢ l₁ r₁ loc el jr e
      with CT? l₁ | el
CT?-●-≢ l₁ r₁ loc el jr e | just _ | ()
CT?-●-≢ l₁ r₁ loc el jr e | nothing | refl
      with CT? r₁
CT?-●-≢ l₁ r₁ loc el jr e | nothing | refl | just _
      = ⊥-elim ( just≢nothing-CT? e )
CT?-●-≢ l₁ r₁ loc el jr e | nothing | refl | nothing
      = ⊥-elim ( jr refl )

CT?-+-≢ : ( l₁ r₁ : RE ) ( loc : ℕ )
  → ( el : CT? l₁ ≡ nothing ) → ( jr : CT? r₁ ≢ nothing )
  → CT? ( l₁ + r₁ ` loc ) ≢ nothing
CT?-+-≢ l₁ r₁ loc el jr e
      with CT? l₁ | el
CT?-+-≢ l₁ r₁ loc el jr e | just _ | ()
CT?-+-≢ l₁ r₁ loc el jr e | nothing | refl
      with CT? r₁
CT?-+-≢ l₁ r₁ loc el jr e | nothing | refl | just _
      = ⊥-elim ( just≢nothing-CT? e )
CT?-+-≢ l₁ r₁ loc el jr e | nothing | refl | nothing
      = ⊥-elim ( jr refl )

-- not star-free ⇒ the search answers. The `●`/`+` cases split on `sf?`:
-- if BOTH factors were star-free the node would be too, so at least one
-- is not, and the search answers at that factor — which is the node's
-- answer, whatever the other factor does.
CT?-some : ( l : RE ) → ¬ StarFree l → CT? l ≢ nothing
CT?-some ( m * nε ` loc ) ¬sf = just≢nothing-CT?
CT?-some RE.ε ¬sf = λ e → ¬sf sf-ε
CT?-some ( $ c ` loc ) ¬sf = λ e → ¬sf sf-$
CT?-some ( l₁ ● r₁ ` loc ) ¬sf
      with sf? l₁ | sf? r₁
CT?-some ( l₁ ● r₁ ` loc ) ¬sf | yes sf₁ | yes sf₂
      = λ e → ¬sf ( sf-● sf₁ sf₂ )
CT?-some ( l₁ ● r₁ ` loc ) ¬sf | yes sf₁ | no ¬sf₂
      = λ e → ⊥-elim ( CT?-●-≢ l₁ r₁ loc ( CT?-sf l₁ sf₁ )
                                     ( CT?-some r₁ ¬sf₂ ) e )
CT?-some ( l₁ ● r₁ ` loc ) ¬sf | no ¬sf₁ | _
      = λ e → ⊥-elim ( CT?-●-ˡ l₁ r₁ loc ( CT?-some l₁ ¬sf₁ ) e )
CT?-some ( l₁ + r₁ ` loc ) ¬sf
      with sf? l₁ | sf? r₁
CT?-some ( l₁ + r₁ ` loc ) ¬sf | yes sf₁ | yes sf₂
      = λ e → ¬sf ( sf-+ sf₁ sf₂ )
CT?-some ( l₁ + r₁ ` loc ) ¬sf | yes sf₁ | no ¬sf₂
      = λ e → ⊥-elim ( CT?-+-≢ l₁ r₁ loc ( CT?-sf l₁ sf₁ )
                                     ( CT?-some r₁ ¬sf₂ ) e )
CT?-some ( l₁ + r₁ ` loc ) ¬sf | no ¬sf₁ | _
      = λ e → ⊥-elim ( CT?-+-ˡ l₁ r₁ loc ( CT?-some l₁ ¬sf₁ ) e )

-- and the theorem: a decline IS star-freeness.
CT?-decline : ( l : RE ) → ( e : CT? l ≡ nothing ) → StarFree l
CT?-decline l e with sf? l
CT?-decline l e | yes sf = sf
CT?-decline l e | no ¬sf = ⊥-elim ( CT?-some l ¬sf e )

-- Purpose: the SPECTRUM scan at a `●` node whose LEFT reaches a star
--   `m ★` through any spine of `●`s and `+`s (the core and transport
--   come from `CT?` — see `up` and `●-goM-★`): the differences the
--   balance equation
--   (§6.1) could use are length DIFFERENCES of related pairs of the
--   left, and a related pair of the star that reaches the EMPTY forest
--   differs exactly by a FOREST of body trees, i.e. by a LENGTH of the
--   star. The length set of the star is exactly what the length
--   description computes (`lenSL (m ★) = mon (lenSL m)`), so the scan
--   walks the DESCRIPTION rather than the multiples of one body length:
--   a single-valued body is the special case where that set happens to
--   be the multiples of `suc p`.
--   * a BOUNDED right side (`sdd-bdd u`): a realised distance is at
--     most `u`, and the scan tries every ℓ ≤ `u` the star REALISES —
--     `Sem-dec` gives the forest lengths, `realize-Tot` turns them
--     into a forest of body trees, `rp-★-list` makes that a related
--     pair — over the star-length differences the balance question is
--     DECIDED;
--   * a PUMPED right side (period `q`): `q` copies of the SHORTEST
--     body tree — a star length `addP q b₀` which IS a multiple of
--     `q` — as a related pair against the empty forest; `Dist?`'s
--     iteration branch realises the distance, no scan;
--   * a UNION side: scanned component-wise.
-- `up` transports the star witness into the actual LEFT — it comes
--   from the core search `CT?`, which walks the left's `●`/`+` spine
--   to the star: the identity at the bare star, `rp-●-pad`/`rp-●-padˡ`
--   through a `●` factor (equal padding, the difference cancels),
--   `rp-+ˡ`/`rp-+ʳ` through a sum branch (injection, the difference
--   is untouched).
-- Soundness needs nothing but the witness (`●-bal` proves the equal-
--   ity). SCOPE, and it is WIDER than it looks: `star-head` puts NO
--   condition on the tails, so if the BODY has a related pair `( u >ᵍ
--   v )` then `( u ∷ v ∷ [] ) >ᵍ ( v ∷ u ∷ [] )` is a gap-0 pair of
--   the star (`lift-swap`, MinGap §3, published by `mgpZ?`) and the
--   node is settled at 0 by the zero rules before this scan runs (§7
--   `mgap-●-bodypair`). The scan therefore matters precisely when the
--   BODY has NO related pair — and there MinGap's `★-min-bound` (the
--   star inversion) says every star derivation is a `star-tail` spine
--   of EQUAL heads ending in `star-cons-nil`, so its difference IS a
--   non-empty forest weight: the walked set is then the whole
--   difference set of the star, and at a bounded right side the scan
--   is EXHAUSTIVE. A refutation still does not settle the node: with
--   no gap-0 balance the minimum is POSITIVE; §6.2 computes that
--   value when the left is EXACTLY the bare star and the right is
--   BOUNDED, nothing else.
-- Used by: ●-goM-★.
●-mult : ∀ { m nε loc₂ s loc₁ L }
  → ( up : Maybe ( RP ( m * nε ` loc₂ ) ) → Maybe ( RP L ) )
  → ( A : SL ) → ( sA : Side A )
  → Maybe ( MGP ( L ● s ` loc₁ ) )
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-bdd u _)
  = ●-scan u
  where
  B = lenSL ( m * nε ` loc₂ )
  ●-scan : ( n : ℕ ) → Maybe ( MGP ( L ● s ` loc₁ ) )
  -- one candidate: the description DECIDES whether the star realises
  --   n; the witness list of body lengths becomes a forest of body
  --   trees (`realize-Tot`), and `rp-★-list` a related pair of the
  --   star whose difference is n.
  ●-scan zero with Sem-dec B zero
  ...   | no ¬p = nothing
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...   | ws , _ = ●-try-w (up (rp-★-list {m} {nε} {loc₂} ws))
  ●-scan (suc n) with Sem-dec B (suc n)
  ...   | no ¬p = ●-scan n
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...   | ws , _ = ●-or (●-try-w (up (rp-★-list {m} {nε} {loc₂} ws)))
                     (●-scan n)
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-pmp q _ _ _)
  -- `q` copies of a SHORTEST BODY TREE: the forest is a multiset of
  -- `q` copies of the body's minimum value, so its weight is
  -- `addP b₀ q ≡ q · b₀` — a MULTIPLE of the right's period `q`,
  -- which the pair-distance decision realises through its iteration
  -- branch (a star body is ε-free, so the body minimum is positive
  -- and the forest is non-empty).
  = let b₀ , ( hb , _ ) = minVal (lenSL m)
        ws , _ = realize-Tot m (realize m) (repl b₀ q) (AllP-repl b₀ q hb)
                                            (Tot-repl b₀ q)
    in ●-try-w (up (rp-★-list {m} {nε} {loc₂} ws))
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-sum A₁ A₂ s₁ s₂)
  = ●-or (●-mult {m} {nε} {loc₂} {s} {loc₁} up A₁ s₁)
         (●-mult {m} {nε} {loc₂} {s} {loc₁} up A₂ s₂)
-- A CONCATENATION side is not a union: its values are SUMS of one
--   value of each component, so neither branch's lengths are lengths
--   of the node and the split above is unsound here; no single spine
--   or pump view drives the scan either. Honest DON'T-KNOW (§8 audit).
●-mult {m} {nε} {loc₂} {s} {loc₁} {L = L} up A (sdd-cat _ _ _ _)
  = nothing

-- the `●` dispatch arm that runs the spectrum scan: it applies when the
--   LEFT reaches a star through ANY spine of `●`s and `+`s — the core
--   search `CT?` returns the core and its transport (padding through a
--   `●` with one sibling tree, injection through a `+`; every step
--   preserves the pair difference), and the scan runs at that core.
--   This subsumes the former three hardcoded shapes (bare star, star
--   followed by ONE factor, star preceded by ONE factor).
-- Used by: ●-goM-d.
●-goM-★ : ∀ { s : RE } { loc : ℕ } → ( l : RE )
  → Maybe ( MGP ( l ● s ` loc ) )
●-goM-★ {s} {loc} l with CT? l | Sem-side (lenSL s)
... | just ( m , ( nε , ( loc₂ , up ) ) ) | just sA
    = ●-mult {m} {nε} {loc₂} {s} {loc₁ = loc} {L = l} up (lenSL s) sA
... | _ | _ = nothing

-- ===== THE POSITIVE MINIMUM at ● over a star (§6.2) =====

-- §6.1 and the spectrum scan answer a `●` node when a gap-0 balance
-- exists. When they REFUTE it the node's minimum is POSITIVE, and at a
-- left factor that is exactly the star `m ★` over a pair-free body that
-- value is computable — with no length set to search over, because the
-- candidates are PAIRS OF TREES of the right factor.
--
-- An ordered pair of `m ★ ● s` splits two ways (Descend `inv-●-der`):
--   * seq₂: an ordered pair of `s` — the right KNOWN status bounds it;
--   * seq₁: a star pair ( ListU xs , ListU ys ) with ARBITRARY right
--     trees ( u₂ , v₂ ). Under `¬ RP m` the star inversion (MinGap
--     `★-der-diff`) collapses that pair's difference to the weight of
--     ONE non-empty forest of body trees, and `★-min-bound` puts the
--     left forest at least as heavy as the right one — so the equal
--     weights cancel and the pair's gap is EXACTLY
--         (wlen ws + lenU u₂) ∸ lenU v₂
--     for that forest ws.
-- So the seq₁ gaps are exactly the VALUES OF RECORDS: a forest of body
-- trees plus two trees of `s`. A record whose value does not truncate
-- already IS an ordered pair of the node (seq₁ over `star-cons-nil`,
-- the tree pair as the padding), so a minimum over a pool of records is
-- ATTAINED. The pool is finite: a pair whose forest weighs more than
-- `minLen m + maxLen s` has its gap above the record at
-- `minLen m`, so forests up to that bound suffice — `Sem-dec` decides
-- those weights and `realize-Tot` turns them into trees — and both
-- right trees are at most `maxLen s` long, listed with the complete
-- `at-dec`. Minimality over the pool is MinGap's generic `srch`
-- (its `best`), and the two families are folded by `pick₁m`.
-- SCOPE, honestly: the left must be the BARE star. A left `(m ★) ● r`
-- adds a third family (the pairs of `r`) and moves to the flagged
-- scan of §6.2-bis; an UNBOUNDED right factor has no finite pool and
-- stays with the other rules. A pair-free body
-- is required only because `★-der-diff` and `★-min-bound` ask for it —
-- with a body that HAS a related pair the node is settled at 0 long
-- before this runs (§6.1, `mgap-●-bodypair`).

-- Purpose: the POSITIVE minimum at `m ★ ● s` (§6.2): the minimum over
--   the pool of records, folded against the right factor's KNOWN status.
--   `nothing` exactly when `s` is UNBOUNDED (`bounds`), where no finite
--   pool exists.
-- Used by: ●-min-★-go.
●-min-★ : ( m : RE ) → ( nε : ε∉ m ) → ( loc₂ loc : ℕ )
  → ( ¬rp : ¬ RP m ) → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( m * nε ` loc₂ ) ● s ` loc ) )
●-min-★ m nε loc₂ loc ¬rp s ks with bounds s
... | inj₁ u¬ = nothing
... | inj₂ ( j , ( _ , ( mj , _ ) ) )
    with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
      = just ( build (srch Rec rec-val rec-adm rec-adm? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  node : RE
  node = ★ ● s ` loc

  -- the body's minimum forest (the scan seed) and the scan bound: a
  --   forest heavier than `minLen m + maxLen s` has its gap above the
  --   seed value even after the worst truncation. (`b₀` is stated as
  --   the WEIGHT OF THAT FOREST, not as `proj₁ (minTree m)`: `flat`
  --   of the minimum tree never evaluates — the regex is a variable —
  --   so the seed equations below must run FROM this stuck form.)
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb : length (proj₁ (flat {m} vb)) Nat.+ wlen {m} List.[] ≡ b₀
  evb = refl
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ j

  -- the scan witnesses: a forest of body trees per scanned weight, a
  --   tree of `s` per scanned length. The defaults (the seed forest,
  --   `anyTree`) keep the pool TOTAL; they stand only at lengths the
  --   factor does not realise, and `fc-lt`/`tl-eq` below keep every
  --   REALISED length exact.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew

  -- the pool: every scanned forest against every PAIR of scanned
  --   trees; the value is the seq₁ gap of the record, admissibility
  --   is its length field.
  Rec : Set
  Rec = Σ[ fg ∈ Fc ] ( Σ[ w ∈ U s ] ( U s ) )
  rec-val : Rec → ℕ
  rec-val ( fg , ( w , w′ ) ) = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  rec-adm : Rec → Set
  rec-adm ( fg , ( w , w′ ) ) = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  rec-adm? : ( r : Rec ) → Dec (rec-adm r)
  rec-adm? ( fg , ( w , w′ ) ) = lenU {s} w′ ≤? (fc-l fg Nat.+ lenU {s} w)
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr flist (pr tlist tlist)
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the pool is NOT empty: the record at the body's minimum forest
  --   and the right factor's own minimum-length tree, both directions.
  --   Its value is b₀ — the number the out-of-range bound is measured
  --   against. (i ≤ j: the min-tree of `s` is a tree of `s`, so its
  --   length is within the max bound.)
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = ( fc zero , ( tl i , tl i ) )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr flist (pr tlist tlist) (fc zero) ( tl i , tl i )
            (∈-flist zero (z∈-nums nmax))
            (∈-pr tlist tlist (tl i) (tl i)
               (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  -- (the statements are written at the point where evaluation STOPs:
  --   `flat` of the minimum tree never evaluates — the regex is a
  --   variable — so `b₀` IS this stuck weight form and `evb` is
  --   reflexive by definition.)
  seed-w : length (proj₁ (flat {m} vb)) Nat.+ wlen {m} List.[] ≡ b₀
  seed-w = evb
  seed-adm : rec-adm seedR
  seed-adm = subst ( λ z → lenU {s} (tl i) Nat.≤ z Nat.+ lenU {s} (tl i) )
             (sym evb) (m≤n+m (lenU {s} (tl i)) b₀)
  seed-val : rec-val seedR ≡ b₀
  seed-val = trans (cong₂ ( Nat._∸_ )
                      (cong₂ ( Nat._+_ ) evb
                         (refl {x = lenU {s} (tl i)}))
                      (refl {x = lenU {s} (tl i)}))
                   (m+n∸n≡m b₀ (lenU {s} (tl i)))

  -- the ordered pair a record builds at the node: seq₁ over the
  --   star-cons-nil pair of its forest, padded by the record's tree
  --   pair (seq₁ places NO condition on the padding); the record's
  --   admissibility is exactly that pair's length field.
  -- the length of a record's LEFT pair projection IS the record value
  --   without the truncation (the left forest embedded, plus the
  --   record's first tree).
  rec-pair-len : ( v : U m ) → ( ts : List ( U m ) ) → ( w : U s )
    → length (proj₁ (flat {node}
               (PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} (v List.∷ ts)) w)))
        ≡ fc-l ( v , ts ) Nat.+ lenU {s} w
  rec-pair-len v ts w
    = trans (flat-PairU-len {★} {s} {loc} {ListU {m} {nε} {loc₂} (v List.∷ ts)} {w})
        (cong ( _+ lenU {s} w )
              (len-ListU {m} {nε} {loc₂} (v List.∷ ts)))

  rec-nrp : ( r : Rec ) → ( rec-adm r ) → NRP node
  rec-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} (v List.∷ ts)) w
      , ( PairU {★} {s} {loc} (ListU {m} {nε} {loc₂} List.[]) w′
        , ( GreedyOrder.sub
              (GreedyOrder.seq₁ {★} {s} {loc}
                 {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} {w} {w′}
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {v} {ts})))
          , ineqA
              (trans (flat-PairU-len {★} {s} {loc}
                        {ListU {m} {nε} {loc₂} List.[]} {w′})
                     (cong₂ _+_ (len-ListU {m} {nε} {loc₂} List.[])
                        (refl {x = lenU {s} w′})))
              (subst ( λ z → lenU {s} w′ Nat.≤ z )
                 (sym (rec-pair-len v ts w)) ad) ) )
  rec-gap : ( r : Rec ) → ( ad : rec-adm r )
    → keyN {node} (rec-nrp r ad) ≡ rec-val r
  rec-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_
                (flat-PairU-len {★} {s} {loc}
                   {ListU {m} {nε} {loc₂} (v List.∷ ts)} {w})
                (flat-PairU-len {★} {s} {loc}
                   {ListU {m} {nε} {loc₂} List.[]} {w′}))
              (trans (cong₂ _∸_
                        (cong ( _+ lenU {s} w )
                              (len-ListU {m} {nε} {loc₂} (v List.∷ ts)))
                        (cong₂ _+_ (len-ListU {m} {nε} {loc₂} List.[])
                           (refl {x = lenU {s} w′})))
                   (refl {x = wlen {m} (v List.∷ ts) Nat.+ lenU {s} w
                            Nat.∸ lenU {s} w′ }))

  -- arithmetic: the equal left weights CANCEL (the left forest is the
  --   heavier one, which `★-min-bound` supplies), so a seq₁ pair's
  --   gap is the record value of the cancelled forest.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b ) ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤A
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤A)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the record a pair points at: the pool forest at the pair's
  --   (cancelled) weight, with the pair's OWN right trees.
  rw-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → Rec
  rw-rec w ts u₂ v₂ = ( fc (wlen {m} (w List.∷ ts))
                     , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) )
  rw-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rw-rec w ts u₂ v₂ MinGap.∈l pool
  rw-∈ w ts u₂ v₂ w≤
    = ∈-pr flist (pr tlist tlist) (fc G) ( tl a , tl b)
        (∈-flist G (∈-nums G nmax w≤))
        (∈-pr tlist tlist (tl a) (tl b)
           (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
           (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  -- the record IS admissible: the pair's own length field, cancelled,
  --   is exactly the admissibility inequality.
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  rw-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
            Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
    → rec-adm (rw-rec w ts u₂ v₂)
  rw-adm xs ys w ts u₂ v₂ eqd B≤ leN
    = subst (λ z → z Nat.≤ fc-l (fc G) Nat.+ lenU {s} (tl a))
        (sym (tl-eq b v₂ refl))
        (subst (λ z → b Nat.≤ z Nat.+ lenU {s} (tl a))
           (sym (fc-lt G (sem-of w ts) (≥1-of w ts)))
           (subst (λ z → b Nat.≤ G Nat.+ z) (sym (tl-eq a u₂ refl))
              (+-cancelˡ-≤ wsY b (G Nat.+ a)
                 (subst ( λ z → (wsY Nat.+ b) Nat.≤ z )
                    (trans (cong ( _+ lenU {s} u₂ )
                               (sym (trans (sym (+-comm G wsY))
                                     (trans (cong ( _+ wsY ) (sym eqd))
                                            (m∸n+n≡m {wsX} {wsY} B≤)))))
                           (+-assoc wsY G (lenU {s} u₂)))
                    leN))))
    where
    wsX = wlen {m} xs
    wsY = wlen {m} ys
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  -- the value of that record, in the pair's own numbers.
  rw-val : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → rec-val (rw-rec w ts u₂ v₂)
        ≡ ( ( wlen {m} xs Nat.∸ wlen {m} ys ) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
  rw-val xs ys w ts u₂ v₂ eqd
    = trans (cong₂ ( λ p q → (p Nat.+ q) Nat.∸ lenU {s} (tl b) )
               (fc-lt G (sem-of w ts) (≥1-of w ts)) (tl-eq a u₂ refl))
            (trans (cong ( λ z → (G Nat.+ a) Nat.∸ z ) (tl-eq b v₂ refl))
                   (sym (cong ( λ z → (z Nat.+ a) Nat.∸ b ) eqd)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂

  build : SR rec-val rec-adm pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = ★} {s} {loc} {anyTree ★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = ★} {s} {loc} {anyTree ★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁ family at a star pair: the pair's CANCELLED forest
    --   (MinGap `★-der-diff`) points at a pool record; within the
    --   scan that record's value IS the pair's gap, beyond the scan
    --   the pair beats even the seed value, which the winner is
    --   below. The cancellation direction (`★-min-bound`) feeds
    --   `cancel-gap`.
    fam1 : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
              Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ lenU {s} u₂ )
                      Nat.∸ ( wlen {m} ys Nat.+ lenU {s} v₂ ) )
    fam1 xs ys u₂ v₂ w ts eqd B≤ leN
      with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {s} u₂) (lenU {s} v₂) B≤)
                   (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                 Nat.∸ lenU {s} v₂ ) eqd)))
            (≤-trans
              (subst (numG wg Nat.≤_) seed-val
                 (≤-trans f₁ (best seedR seed∈ seed-adm)))
              (≤-trans
                (subst ( λ z → z Nat.≤ (wlen {m} (w List.∷ ts))
                                       Nat.∸ j )
                   (m+n∸n≡m b₀ j)
                   (∸-monoˡ-≤ j
                     (≤-trans (m≤n⇒m≤1+n (≤-refl {b₀ Nat.+ j}))
                        (≰⇒> ¬w≤))))
                (≤-trans
                  (∸-monoˡ-≤ j (m≤m+n (wlen {m} (w List.∷ ts))
                                    (lenU {s} u₂)))
                  (∸-monoʳ-≤ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
                     (len-MaxLen mj v₂)))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (trans (rw-val xs ys w ts u₂ v₂ eqd)
                   (sym (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {s} u₂) (lenU {s} v₂) B≤)))
            (≤-trans f₁ (best (rw-rec w ts u₂ v₂)
                          (rw-∈ w ts u₂ v₂ w≤)
                          (rw-adm xs ys w ts u₂ v₂ eqd B≤ leN)))
    fam1-sp : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( sp : ★ ⊢ ListU {m} {nε} {loc₂} xs
                 >ᵍ ListU {m} {nε} {loc₂} ys )
      → ( leN : ( wlen {m} ys Nat.+ lenU {s} v₂ )
              Nat.≤ ( wlen {m} xs Nat.+ lenU {s} u₂ ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ lenU {s} u₂ )
                      Nat.∸ ( wlen {m} ys Nat.+ lenU {s} v₂ ) )
    fam1-sp xs ys u₂ v₂ sp leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = fam1 xs ys u₂ v₂ w ts eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the
    --   node pair's own length field read through the embedding
    --   equations.
    inv2 : ( e e′ : U ★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node} (PairU {★} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node} (PairU {★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {★} {s} {loc} e u₂
                          , PairU {★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = ★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair: seq₁ over the star (the family above;
    --   lengths transported through the embedding equations) or seq₂
    --   (the right factor's own pair, bounded by ITS winner through
    --   the fold fact — or contradicted when `s` has no pairs). The
    --   split is on the DERIVATION: at a `●` the tree shapes do not
    --   determine the rule (a seq₂ pair may sit on two equal star
    --   forests, and inv-NRP-●ˢ covers exactly that case).
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {★} {s} {loc}
                {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys}
                {u₂} {v₂} sp)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (trans (flat-PairU-len {★} {s} {loc}
                            {ListU {m} {nε} {loc₂} xs} {u₂})
                          (cong₂ _+_ (len-ListU {m} {nε} {loc₂} xs) refl)))
              (sym (trans (flat-PairU-len {★} {s} {loc}
                            {ListU {m} {nε} {loc₂} ys} {v₂})
                          (cong₂ _+_ (len-ListU {m} {nε} {loc₂} ys) refl)))
              (ineqA eq-c
                 (fam1-sp xs ys u₂ v₂ sp
                    (subst₂ _≤_
                       (trans (flat-PairU-len {★} {s} {loc}
                                 {ListU {m} {nε} {loc₂} ys} {v₂})
                              (cong₂ _+_ (len-ListU {m} {nε} {loc₂} ys)
                                 refl))
                       (trans (flat-PairU-len {★} {s} {loc}
                                 {ListU {m} {nε} {loc₂} xs} {u₂})
                              (cong₂ _+_ (len-ListU {m} {nε} {loc₂} xs)
                                 refl))
                       le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                          f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2 rule READY FOR THE DISPATCH: the left is matched against
--   the BARE star shape and the body's pair-freeness decided by the
--   complete `rp?`; every other left is left to the other rules.
-- Used by: ●-goM-r0.
●-min-★-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks with rp? m
...   | no ¬rp = ●-min-★ m nε loc₂ loc ¬rp s ks
...   | yes rp = nothing
●-min-★-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a PADDED STAR `(m ★) ● r` (§6.2-bis) =====

-- Purpose: §6.2's record scan at the PADDED star left. The node is
--   `((m ★) ● r) ● s`: the body is pair-free (`¬ RP m` — the star
--   inversion is then `★-der-diff`/`★-min-bound` as in §6.2), the
--   padding `r` is BOUNDED (`bounds r`) and STAR-FREE (its tree
--   pairs are listed completely by `allPairs`/`dec-ᵍ`), and the right
--   factor is BOUNDED with KNOWN status (`bounds s`, `ks`).
--   The top seq₁ inversion of a node pair lands at `● r`, and THAT
--   node has TWO rules, so the family splits in two:
--   * seq₁ at `● r`: an ordered PAIR OF THE STAR with ARBITRARY
--     r-trees (seq₁ places no condition on the padding). This is
--     §6.2's family: `★-der-diff` still collapses it to ONE
--     non-empty forest ws, and the pair's gap is
--     (wlen ws + |ρ₁| + |u₂|) ∸ (|ρ₂| + |v₂|) — the r-trees only
--     SHIFT the value, and `MaxLen r` bounds that shift, so the
--     out-of-range forests beat the seed at
--     `nmax = minLen-body + maxLen r + maxLen s`;
--   * seq₂ at `● r`: EQUAL star trees (their weight cancels) and an
--     ORDERED PAIR OF `r` — a THIRD family the bare-star scan never
--     sees, with gap (|ρ₁| + |u₂|) ∸ (|ρ₂| + |v₂|). Its records are
--     r-pairs from the complete list, at every scanned right length.
-- One search over flagged records; the flag selects the constructed
--   node pair (empty right forest + arbitrary r-trees, or the
--   SHORTEST star tree on BOTH sides + an r derivation from the
--   record). Every admissible record builds a real node pair whose
--   gap IS the record value; every node pair points at the record of
--   its own data; the right factor's own status covers the seq₂
--   family at the top.
-- Used by: ●-min-★seq-go, ●-goM-r0.
-- Proof idea: as §6.2 — an exhaustive pool of records with a seed,
--   plus the two-branch inversion of the left `● r` node.
●-min-★seq : ( m : RE ) → ( nε : ε∉ m ) → ( loc₂ loc₃ loc : ℕ )
  → ( ¬rp : ¬ RP m ) → ( r : RE ) → ( sf : StarFree r )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( ( m * nε ` loc₂ ) ● r ` loc₃ ) ● s ` loc ) )
●-min-★seq m nε loc₂ loc₃ loc ¬rp r sf s ks
    with bounds r | bounds s
...   | inj₁ _ | _ = nothing
...   | _ | inj₁ _ = nothing
...   | inj₂ ( jr , ( _ , ( mr , _ ) ) )
      | inj₂ ( j , ( _ , ( mj , _ ) ) )
      with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
      = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  ★r : RE
  ★r = ★ ● r ` loc₃
  node : RE
  node = ★r ● s ` loc

  -- the body's minimum forest (the scan seed) and its weight, exactly
  --   as §6.2; the scan bound ADDS `maxLen r`: the arbitrary r-trees
  --   shift a seq₁ gap by at most that much.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ (jr Nat.+ j)

  -- the scan witnesses, as §6.2: a forest per scanned weight, a tree
  --   of `s` per scanned length; the r-trees come from the COMPLETE
  --   star-free list.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew
  rlist : List ( U r )
  rlist = allTrees r sf
  ∈-rlist : ( u : U r ) → u MinGap.∈l rlist
  ∈-rlist u = allTrees∈ r sf u
  rppool : List ( U r × U r )
  rppool = allPairs rlist
  ∈-rppool : ( u v : U r ) → ( u , v ) MinGap.∈l rppool
  ∈-rppool u v = allPairs∈ rlist (∈-rlist u) (∈-rlist v)

  -- the records. The flag picks the constructed pair: false = the
  --   seq₁-at-`● r` record (star-cons-nil forest on the left, EMPTY
  --   right forest, the r-trees and right trees carried); true = the
  --   seq₂-at-`● r` record (the SAME SHORTEST star tree both sides,
  --   weight cancelled, an ordered r-pair — its derivation lives IN
  --   the admissibility).
  Rec : Set
  Rec = Bool × ( Fc × ( ( U r × U r ) × ( U s × U s ) ) )
  rec-val : Rec → ℕ
  rec-val ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = (fc-l fg Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w))
        Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)
  rec-val ( true  , ( _  , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = (lenU {r} ρ₁ Nat.+ lenU {s} w)
        Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)
  rec-P : Rec → Set
  rec-P ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = lenU {r} ρ₂ Nat.+ lenU {s} w′
        Nat.≤ fc-l fg Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w)
  rec-P ( true  , ( _  , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
    = Σ[ d ∈ ( r ⊢ ρ₁ >ᵍ ρ₂ ) ]
        ( lenU {r} ρ₂ Nat.+ lenU {s} w′
            Nat.≤ lenU {r} ρ₁ Nat.+ lenU {s} w )
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? ( false , ( fg , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
      with ( lenU {r} ρ₂ Nat.+ lenU {s} w′ ) Nat.≤?
           ( fc-l fg Nat.+ ( lenU {r} ρ₁ Nat.+ lenU {s} w ) )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le
  rec-P? ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) )
      with dec-ᵍ r sf ρ₁ ρ₂
  ...   | no ¬d = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with ( lenU {r} ρ₂ Nat.+ lenU {s} w′ ) Nat.≤?
                       ( lenU {r} ρ₁ Nat.+ lenU {s} w )
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ ( _ , le₁ ) → ¬le le₁ )
  blist : List Bool
  blist = false List.∷ true List.∷ List.[]
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr blist (pr flist (pr rppool (pr tlist tlist)))
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the length of a record pair projection: the node tree of a star
  --   forest carried through BOTH paddings (r and s).
  -- Used by: rec-nrp, rec-gap, famR/famA transports, min-q.
  len-sp : ( xs : List ( U m ) ) → ( ρ : U r ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {★r} {s} {loc}
             (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ) w)))
        ≡ wlen {m} xs Nat.+ (lenU {r} ρ Nat.+ lenU {s} w)
  len-sp xs ρ w
    = trans (flat-PairU-len {★r} {s} {loc}
               {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ} {w})
        (trans (cong ( _+ lenU {s} w )
          (trans (flat-PairU-len {★} {r} {loc₃}
                    {ListU {m} {nε} {loc₂} xs} {ρ})
                 (cong ( _+ lenU {r} ρ ) (len-ListU {m} {nε} {loc₂} xs))))
          (+-assoc (wlen {m} xs) (lenU {r} ρ) (lenU {s} w)))

  rec-nrp : ( rq : Rec ) → ( rec-P rq ) → NRP node
  rec-nrp ( false , ( ( v , ts ) , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = PairU {★r} {s} {loc}
        (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (v List.∷ ts)) ρ₁) w
      , ( PairU {★r} {s} {loc}
            (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} List.[]) ρ₂) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
              {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (v List.∷ ts)) ρ₁}
              {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} List.[]) ρ₂}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₁ {★} {r} {loc₃}
                 {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} {ρ₁} {ρ₂}
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ _≤_ (sym (len-sp List.[] ρ₂ w′))
              (sym (len-sp (v List.∷ ts) ρ₁ w)) ad ) )
  rec-nrp ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ( d₂ , ad )
    = PairU {★r} {s} {loc}
        (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₁)
        w
      , ( PairU {★r} {s} {loc}
            (PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} (vb List.∷ List.[]))
               ρ₂) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
              {PairU {★} {r} {loc₃}
                 (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₁}
              {PairU {★} {r} {loc₃}
                 (ListU {m} {nε} {loc₂} (vb List.∷ List.[])) ρ₂}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {★} {r} {loc₃}
                 {ListU {m} {nε} {loc₂} (vb List.∷ List.[])}
                 {ListU {m} {nε} {loc₂} (vb List.∷ List.[])}
                 {ρ₁} {ρ₂} refl d₂)))
          , subst₂ _≤_ (sym (len-sp (vb List.∷ List.[]) ρ₂ w′))
              (sym (len-sp (vb List.∷ List.[]) ρ₁ w))
              (+-monoʳ-≤ (wlen {m} (vb List.∷ List.[])) ad) ) )
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap ( false , ( ( v , ts ) , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) ρ₁ w)
               (len-sp List.[] ρ₂ w′))
        (refl {x = (wlen {m} (v List.∷ ts)
                     Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} w))
                  Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} w′)})
  rec-gap ( true , ( _ , ( ( ρ₁ , ρ₂ ) , ( w , w′ ) ) ) ) ad
    = trans (cong₂ _∸_ (len-sp (vb List.∷ List.[]) ρ₁ w)
               (len-sp (vb List.∷ List.[]) ρ₂ w′))
        ([m+n]∸[m+o]≡n∸o (wlen {m} (vb List.∷ List.[]))
           (lenU {r} ρ₁ Nat.+ lenU {s} w) (lenU {r} ρ₂ Nat.+ lenU {s} w′))

  -- arithmetic: the equal left weights CANCEL (`★-min-bound` puts the
  --   left forest heavier), exactly as §6.2.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b ) ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤A
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤A)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the seed: a false-flagged record at the body's minimum forest,
  --   the SAME r-tree both sides (the padding difference cancels) and
  --   the right factor's minimum-length tree twice. Its value is b₀.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = false , ( fc zero , ( ( anyTree r , anyTree r )
                              , ( tl i , tl i ) ) )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
            false ( ( fc zero , ( ( anyTree r , anyTree r )
                                , ( tl i , tl i ) ) ) )
            ∈l-ˡ
            (∈-pr flist (pr rppool (pr tlist tlist))
               (fc zero) ( ( anyTree r , anyTree r ) , ( tl i , tl i ) )
               (∈-flist zero (z∈-nums nmax))
               (∈-pr rppool (pr tlist tlist)
                  ( anyTree r , anyTree r ) ( tl i , tl i )
                  (∈-rppool (anyTree r) (anyTree r))
                  (∈-pr tlist tlist (tl i) (tl i)
                     (∈-tlist i (∈-nums i j i≤j))
                     (∈-tlist i (∈-nums i j i≤j)))))
  seed-adm : rec-P seedR
  seed-adm = m≤n+m ( lenU {r} (anyTree r) Nat.+ lenU {s} (tl i) )
               (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]))
               ( lenU {r} (anyTree r) Nat.+ lenU {s} (tl i) )

  -- the record of the seq₁-at-`● r` branch: the pool forest at the
  --   pair's CANCELLED weight, the pair's OWN r-trees (they are in
  --   the complete list), the trees `tl` picks at the pair's own
  --   right lengths. As §6.2's rw-* family, with the r-trees carried.
  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
    → ( u₂ v₂ : U s ) → Rec
  rwA-rec w ts ρ₁ ρ₂ u₂ v₂
    = false , ( fc (wlen {m} (w List.∷ ts))
              , ( ( ρ₁ , ρ₂ ) , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
    → ( u₂ v₂ : U s ) → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rwA-rec w ts ρ₁ ρ₂ u₂ v₂ MinGap.∈l pool
  rwA-∈ w ts ρ₁ ρ₂ u₂ v₂ w≤
    = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
        false ( ( fc G , ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) ) ) )
        ∈l-ˡ
        (∈-pr flist (pr rppool (pr tlist tlist))
           (fc G) ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) )
           (∈-flist G (∈-nums G nmax w≤))
           (∈-pr rppool (pr tlist tlist)
              ( ρ₁ , ρ₂ ) ( tl a , tl b )
              (∈-rppool ρ₁ ρ₂)
              (∈-pr tlist tlist (tl a) (tl b)
                 (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
                 (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
            Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
    → rec-P (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
  rwA-adm xs ys w ts ρ₁ ρ₂ u₂ v₂ eqd B≤ leN
    = subst (λ z → (lenU {r} ρ₂ Nat.+ z)
               Nat.≤ fc-l (fc G) Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} (tl a)))
        (sym (tl-eq b v₂ refl))
        (subst (λ z → (lenU {r} ρ₂ Nat.+ b)
                   Nat.≤ z Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} (tl a)))
           (sym (fc-lt G (sem-of w ts) (≥1-of w ts)))
           (subst (λ z → (lenU {r} ρ₂ Nat.+ b)
                      Nat.≤ G Nat.+ (lenU {r} ρ₁ Nat.+ z))
              (sym (tl-eq a u₂ refl))
              (+-cancelˡ-≤ wsY (lenU {r} ρ₂ Nat.+ b)
                 (G Nat.+ (lenU {r} ρ₁ Nat.+ a))
                 (subst ( λ z → (wsY Nat.+ (lenU {r} ρ₂ Nat.+ b)) Nat.≤ z )
                    (trans (cong ( _+ (lenU {r} ρ₁ Nat.+ a) )
                               (sym (trans (sym (+-comm G wsY))
                                     (trans (cong ( _+ wsY ) (sym eqd))
                                            (m∸n+n≡m {wsX} {wsY} B≤)))))
                           (+-assoc wsY G (lenU {r} ρ₁ Nat.+ a)))
                    leN))))
    where
    wsX = wlen {m} xs
    wsY = wlen {m} ys
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-val : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → rec-val (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
        ≡ ( ( wlen {m} xs Nat.∸ wlen {m} ys )
              Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
            Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} v₂)
  rwA-val xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd
    = trans (cong₂ ( λ p q → (p Nat.+ (lenU {r} ρ₁ Nat.+ q))
                            Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} (tl b)) )
               (fc-lt G (sem-of w ts) (≥1-of w ts)) (tl-eq a u₂ refl))
            (trans (cong ( λ z → (G Nat.+ (lenU {r} ρ₁ Nat.+ a))
                              Nat.∸ (lenU {r} ρ₂ Nat.+ z) )
                       (tl-eq b v₂ refl))
                   (sym (cong ( λ z → (z Nat.+ (lenU {r} ρ₁ Nat.+ a))
                                     Nat.∸ (lenU {r} ρ₂ Nat.+ b) ) eqd)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂

  -- the record of the seq₂-at-`● r` branch: the pair's OWN r-pair and
  --   the trees at its own right lengths; the forest component is the
  --   seed's (never read — the flag drops it from the value).
  rwB-rec : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s ) → Rec
  rwB-rec ρ₁ ρ₂ u₂ v₂
    = true , ( fc zero , ( ( ρ₁ , ρ₂ )
                         , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
  rwB-∈ : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → rwB-rec ρ₁ ρ₂ u₂ v₂ MinGap.∈l pool
  rwB-∈ ρ₁ ρ₂ u₂ v₂
    = ∈-pr blist (pr flist (pr rppool (pr tlist tlist)))
        true ( ( fc zero , ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) ) ) )
        (∈l-ʳ {y = false} ∈l-ˡ)
        (∈-pr flist (pr rppool (pr tlist tlist))
           (fc zero) ( ( ρ₁ , ρ₂ ) , ( tl a , tl b ) )
           (∈-flist zero (z∈-nums nmax))
           (∈-pr rppool (pr tlist tlist)
              ( ρ₁ , ρ₂ ) ( tl a , tl b )
              (∈-rppool ρ₁ ρ₂)
              (∈-pr tlist tlist (tl a) (tl b)
                 (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
                 (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwB-adm : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → ( d₂ : r ⊢ ρ₁ >ᵍ ρ₂ )
    → ( ws : ℕ )
    → ( leN : ( ws Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
            Nat.≤ ( ws Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
    → rec-P (rwB-rec ρ₁ ρ₂ u₂ v₂)
  rwB-adm ρ₁ ρ₂ u₂ v₂ d₂ ws leN
    = d₂ , (subst₂ (λ X Y → lenU {r} ρ₂ Nat.+ Y Nat.≤ lenU {r} ρ₁ Nat.+ X)
             (sym (tl-eq (lenU {s} u₂) u₂ refl))
             (sym (tl-eq (lenU {s} v₂) v₂ refl))
             (+-cancelˡ-≤ ws (lenU {r} ρ₂ Nat.+ lenU {s} v₂)
                (lenU {r} ρ₁ Nat.+ lenU {s} u₂) leN))
  rwB-val : ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
    → rec-val (rwB-rec ρ₁ ρ₂ u₂ v₂)
        ≡ ( lenU {r} ρ₁ Nat.+ lenU {s} u₂ )
            Nat.∸ ( lenU {r} ρ₂ Nat.+ lenU {s} v₂ )
  rwB-val ρ₁ ρ₂ u₂ v₂
    = trans (cong₂ ( λ p q → (lenU {r} ρ₁ Nat.+ p)
                          Nat.∸ (lenU {r} ρ₂ Nat.+ q) )
               (tl-eq (lenU {s} u₂) u₂ refl) (tl-eq (lenU {s} v₂) v₂ refl))
        refl

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = ★r} {s} {loc} {anyTree ★r} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = ★r} {s} {loc} {anyTree ★r} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁-at-`● r` family: as §6.2's fam1 — the cancelled forest
    --   points at a pool record whose value IS the pair's gap
    --   (in-range), or the pair beats the seed (out of range, the
    --   r-trees and right trees together shift by at most jr + j).
    famA-core : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r )
      → ( u₂ v₂ : U s ) → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famA-core xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                            (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                            (lenU {r} ρ₂ Nat.+ lenU {s} v₂) B≤)
                   (cong ( λ z → (z Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂))
                                  Nat.∸ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
                         eqd)))
            (≤-trans
              (subst (numG wg Nat.≤_) seed-val
                 (≤-trans f₁ (best seedR seed∈ seed-adm)))
              (≤-trans
                (subst ( λ z → z Nat.≤ wlen {m} (w List.∷ ts)
                                       Nat.∸ (jr Nat.+ j) )
                   (m+n∸n≡m b₀ (jr Nat.+ j))
                   (∸-monoˡ-≤ (jr Nat.+ j)
                     (≤-trans (m≤n⇒m≤1+n (≤-refl {x = b₀ Nat.+ (jr Nat.+ j)}))
                        (≰⇒> ¬w≤))))
                (≤-trans
                  (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                    (+-mono-≤ (len-MaxLen mr ρ₂) (len-MaxLen mj v₂)))
                  (∸-monoˡ-≤ ( lenU {r} ρ₂ Nat.+ lenU {s} v₂ )
                     (m≤m+n (wlen {m} (w List.∷ ts))
                        ( lenU {r} ρ₁ Nat.+ lenU {s} u₂ ))))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (trans (rwA-val xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd)
                   (sym (cancel-gap (wlen {m} xs) (wlen {m} ys)
                              (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                              (lenU {r} ρ₂ Nat.+ lenU {s} v₂) B≤)))
            (≤-trans f₁
               (best (rwA-rec w ts ρ₁ ρ₂ u₂ v₂)
                 (rwA-∈ w ts ρ₁ ρ₂ u₂ v₂ w≤)
                 (rwA-adm xs ys w ts ρ₁ ρ₂ u₂ v₂ eqd B≤ leN)))

    famA : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( sp : ★ ⊢ ListU {m} {nε} {loc₂} xs
                 >ᵍ ListU {m} {nε} {loc₂} ys )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famA xs ys ρ₁ ρ₂ u₂ v₂ sp leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core xs ys ρ₁ ρ₂ u₂ v₂ w ts eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂-at-`● r` family: equal star trees cancel, the record
    --   carries the pair's OWN r-pair and right lengths, and its
    --   value is the gap exactly (no range condition — the forest
    --   component is never read).
    len-eq : ( xs xs′ : List ( U m ) )
      → ( eq : ListU {m} {nε} {loc₂} xs ≡ ListU {m} {nε} {loc₂} xs′ )
      → wlen {m} xs ≡ wlen {m} xs′
    len-eq xs xs′ eq
      = trans (sym (len-ListU {m} {nε} {loc₂} xs))
          (trans (cong (lenU {★}) eq) (len-ListU {m} {nε} {loc₂} xs′))
    famB : ( xs xs′ : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( eq : ListU {m} {nε} {loc₂} xs ≡ ListU {m} {nε} {loc₂} xs′ )
      → ( d₂ : r ⊢ ρ₁ >ᵍ ρ₂ )
      → ( leN : ( wlen {m} xs′ Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} xs′
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famB xs xs′ ρ₁ ρ₂ u₂ v₂ eq d₂ leN
      = subst (λ z → numG wg Nat.≤
                  ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                  Nat.∸ ( z Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) ) )
          (len-eq xs xs′ eq)
          (subst (numG wg Nat.≤_)
             (trans (rwB-val ρ₁ ρ₂ u₂ v₂)
                    (sym ([m+n]∸[m+o]≡n∸o (wlen {m} xs)
                       (lenU {r} ρ₁ Nat.+ lenU {s} u₂)
                       (lenU {r} ρ₂ Nat.+ lenU {s} v₂))))
             (≤-trans f₁
                (best (rwB-rec ρ₁ ρ₂ u₂ v₂)
                  (rwB-∈ ρ₁ ρ₂ u₂ v₂)
                  (rwB-adm ρ₁ ρ₂ u₂ v₂ d₂ (wlen {m} xs)
                    (subst (λ z → (z Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂))
                                Nat.≤
                                (wlen {m} xs
                                Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂)))
                       (sym (len-eq xs xs′ eq)) leN)))))

    -- the split at the left `● r` node: seq₁ carries the STAR pair
    --   (arbitrary r-trees), seq₂ the r-pair (equal star trees).
    famR : ( xs ys : List ( U m ) ) → ( ρ₁ ρ₂ : U r ) → ( u₂ v₂ : U s )
      → ( dR : ★r ⊢ PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ₁
                 >ᵍ PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} ys) ρ₂ )
      → ( leN : ( wlen {m} ys Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) )
              Nat.≤ ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( wlen {m} xs Nat.+ (lenU {r} ρ₁ Nat.+ lenU {s} u₂) )
                      Nat.∸ ( wlen {m} ys
                           Nat.+ (lenU {r} ρ₂ Nat.+ lenU {s} v₂) ) )
    famR xs ys ρ₁ ρ₂ u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {★} {r} {loc₃}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys}
            {ρ₁} {ρ₂} sp))
        leN
      = famA xs ys ρ₁ ρ₂ u₂ v₂ sp leN
    famR xs ys ρ₁ ρ₂ u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {★} {r} {loc₃}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} xs′}
            {ρ₁} {ρ₂} eq d₂))
        leN
      = famB xs xs′ ρ₁ ρ₂ u₂ v₂ eq d₂ leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`).
    inv2 : ( e e′ : U ★r ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {★r} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node}
                    (PairU {★r} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {★r} {s} {loc} e u₂
                          , PairU {★r} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = ★r} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {★r} {s} {loc} {e′} {v₂})
             (flat-PairU-len {★r} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famR` (which splits the left `● r` node),
    --   seq₂ is the right factor's own pair (its winner, or a
    --   contradiction at `inj₂ ¬rs`) — as §6.2.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {★r} {s} {loc}
                {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} xs) ρ₁}
                {PairU {★} {r} {loc₃} (ListU {m} {nε} {loc₂} ys) ρ₂}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (sym (len-sp xs ρ₁ u₂))
                  (sym (len-sp ys ρ₂ v₂))
                  (ineqA eq-c
                    (famR xs ys ρ₁ ρ₂ u₂ v₂ dR
                      (subst₂ _≤_ (len-sp ys ρ₂ v₂)
                         (len-sp xs ρ₁ u₂) le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★r} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {★r} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-bis rule READY FOR THE DISPATCH: the left is matched
--   against the PADDED-STAR shape; the body's pair-freeness, the
--   padding's star-freeness and both bounds are decided on the spot.
-- Used by: ●-goM-r0.
●-min-★seq-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★seq-go {s} {loc} ( ( m * nε ` loc₂ ) ● r ` loc₃ ) ks
    with rp? m | sf? r
...   | no ¬rp | yes sf = ●-min-★seq m nε loc₂ loc₃ loc ¬rp r sf s ks
...   | _      | _      = nothing
●-min-★seq-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a TRAILING STAR `X ● (m ★)` whose
--   spine `X` has NO related pair (§6.2-ter) =====

-- Purpose: the node is `(X ● (m ★)) ● s`: the star is the RIGHT
--   factor of the left spine — neither the whole left (§6.2) nor a
--   padded one (§6.2-bis). The left spine's pair status splits its
--   own derivations: `rp? X = no` makes the seq₁-at-`X ● ★` shape
--   impossible (its premise IS a pair of `X`), so EVERY related pair
--   of `X ● (m ★)` is a seq₂ over EQUAL spine trees and a star pair.
--   `★-der-diff` collapses that star pair to ONE non-empty forest
--   (as §6.2), and the equal spine cancels through `[m+n]∸[m+o]`:
--     records = (star forests) × (right trees at 0..maxLen s)
--     value   = (wlen ws + |u₂|) ∸ |v₂|
--   An out-of-range forest BEATS the seed: the record value is at
--   least `wlen ws ∸ maxLen s`, and §6.2's seed (the body's minimum
--   forest, value `b₀`) sits inside the range `b₀ + maxLen s`. The
--   seq₂ family at the top is the right's KNOWN status, as everywhere
--   at `●`.
-- SCOPE: BOUNDED right with KNOWN status, pair-free star body — and
--   a pair-free spine `X`. With a RELATED pair of `X` the seq₁
--   records at the spine carry TWO INDEPENDENT star forests (seq₁
--   places no condition on the right components), and the minimum
--   over PAIRS of forest lengths is exactly the pair-set question of
--   open item 1(b); the record scan does not reach it, so the rule
--   refuses that input. (This rule does NOT decide the padded-star
--   left at an unbounded right either: §6.2-bis requires a BOUNDED
--   right factor and only the zero-minimum rule `mgp-●-0ʳ` settles
--   such nodes when the right's own minimum is 0.)
-- Used by: ●-min-★tail-go, ●-goM-r0.
-- Proof idea: as §6.2: one exhaustive record pool with a seed, plus
--   the pair-status inversion of the left spine.
●-min-★tail : ( X : RE ) → ( ¬rpX : ¬ RP X ) → ( m : RE ) → ( nε : ε∉ m )
  → ( loc₂ loc₃ loc : ℕ ) → ( ¬rp : ¬ RP m )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ● s ` loc ) )
●-min-★tail X ¬rpX m nε loc₂ loc₃ loc ¬rp s ks with bounds s
...   | inj₁ _ = nothing
...   | inj₂ ( j , ( _ , ( mj , _ ) ) )
    with minTree s
...   | ( i , ( sb , ( mi , esb ) ) )
    = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  X★ : RE
  X★ = X ● ★ ` loc₃
  node : RE
  node = X★ ● s ` loc

  -- the body's minimum forest (the scan seed), exactly as §6.2; the
  --   scan bound only ADDS `maxLen s` — the spine trees cancel, there
  --   is no padding shift term.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))
  nmax = b₀ Nat.+ j

  -- the scan witnesses: a forest per scanned weight, a tree of `s`
  --   per scanned length (both as §6.2).
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew

  -- a spine tree for the constructed pairs — ANY tree of `X` works,
  --   the value does not read it (equal both sides).
  x₀ : U X
  x₀ = anyTree X

  -- the records: one non-empty star forest against the right trees.
  Rec : Set
  Rec = Fc × ( U s × U s )
  rec-val : Rec → ℕ
  rec-val ( fg , ( w , w′ ) )
    = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  rec-P : Rec → Set
  rec-P ( fg , ( w , w′ ) )
    = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? ( fg , ( w , w′ ) )
    with lenU {s} w′ Nat.≤? ( fc-l fg Nat.+ lenU {s} w )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le
  flist : List Fc
  flist = List.map fc (nums nmax)
  tlist : List (U s)
  tlist = List.map tl (nums j)
  pool : List Rec
  pool = pr flist (pr tlist tlist)
  ∈-flist : ( n : ℕ ) → n MinGap.∈l nums nmax → fc n MinGap.∈l flist
  ∈-flist n n∈ = ∈l-map fc (nums nmax) n∈
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈

  -- the length of a record pair projection: the node tree of a star
  --   forest over the fixed spine tree, through the right factor.
  -- Used by: rec-nrp, rec-gap, famA transports, min-q.
  len-sp : ( xs : List ( U m ) ) → ( x : U X ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {X★} {s} {loc}
             (PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)) w)))
        ≡ (lenU {X} x Nat.+ wlen {m} xs) Nat.+ lenU {s} w
  len-sp xs x w
    = trans (flat-PairU-len {X★} {s} {loc}
               {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)} {w})
        (cong ( λ p → p Nat.+ lenU {s} w )
           (trans (flat-PairU-len {X} {★} {loc₃}
                     {x} {ListU {m} {nε} {loc₂} xs})
                  (cong ( lenU {X} x Nat.+_ )
                     (len-ListU {m} {nε} {loc₂} xs))))

  -- the record admissibility, PADDED through the spine tree and the
  --   empty forest (the spine terms and the zero weight cancel).
  -- Used by: rec-nrp.
  sp-ad : ( A : ℕ ) → ( w w′ : U s )
    → ( lenU {s} w′ Nat.≤ A Nat.+ lenU {s} w )
    → ( ( lenU {X} x₀ Nat.+ wlen {m} List.[] ) Nat.+ lenU {s} w′ )
      Nat.≤ ( ( lenU {X} x₀ Nat.+ A ) Nat.+ lenU {s} w )
  sp-ad A w w′ ad
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (trans (cong ( lenU {X} x₀ Nat.+_ )
                 (sym (NatProperties.+-identityˡ (lenU {s} w′))))
           (sym (+-assoc (lenU {X} x₀) (wlen {m} List.[]) (lenU {s} w′))))
        (sym (+-assoc (lenU {X} x₀) A (lenU {s} w)))
        (+-mono-≤ ≤-refl ad)
  rec-nrp : ( rq : Rec ) → ( rec-P rq ) → NRP node
  rec-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃}
                 {x₀} {x₀} {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} refl
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (sym (len-sp List.[] x₀ w′))
              (sym (len-sp (v List.∷ ts) x₀ w))
              (sp-ad (wlen {m} (v List.∷ ts)) w w′ ad) ) )
  cancel-sp : ( A a b : ℕ )
    → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ ((lenU {X} x₀ Nat.+ 0) Nat.+ b)
      ≡ (A Nat.+ a) Nat.∸ b
  cancel-sp A a b
    = trans (cong ( λ z → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ z )
             (cong ( λ z → z Nat.+ b ) (+-identityʳ (lenU {X} x₀))))
        (trans (cong ( λ z → z Nat.∸ (lenU {X} x₀ Nat.+ b) )
                 (+-assoc (lenU {X} x₀) A a))
               ([m+n]∸[m+o]≡n∸o (lenU {X} x₀) (A Nat.+ a) b))
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) x₀ w) (len-sp List.[] x₀ w′))
        (cancel-sp (wlen {m} (v List.∷ ts)) (lenU {s} w) (lenU {s} w′))

  -- the seed: the body's minimum forest against the right factor's
  --   minimum-length tree TWICE (the right shift cancels). Its value
  --   is b₀ — same as §6.2.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedR : Rec
  seedR = fc zero , ( tl i , tl i )
  seed∈ : seedR MinGap.∈l pool
  seed∈ = ∈-pr flist (pr tlist tlist) (fc zero) ( tl i , tl i )
            (∈-flist zero (z∈-nums nmax))
            (∈-pr tlist tlist (tl i) (tl i)
               (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  seed-adm : rec-P seedR
  seed-adm = m≤n+m (lenU {s} (tl i)) (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]) ) (lenU {s} (tl i))

  -- the record of a node pair: the collapsed forest at its own
  --   weight, the trees `tl` picks at the pair's OWN right lengths.
  -- arithmetic: the equal left weights CANCEL (as §6.2-bis), and the
  --   collapsed star difference substitutes in.
  -- Used by: gap-sp.
  cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
    → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b )
      ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
  cancel-gap A B a b B≤
    = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
        ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
    where
    E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
    E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤)))
        (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
               (+-assoc B ( A Nat.∸ B ) a))

  -- the gap of a spine pair: the equal spine trees cancel through
  --   `[m+n]∸[m+o]`, the star pair collapses through `eqd`.
  gap-sp : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
            ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
        Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
      ≡ ( ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
          Nat.∸ lenU {s} v₂ )
  gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤
    = trans (cong ( λ z → (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂))
                      Nat.∸ (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)) )
               (sym eqx))
        (trans ([m+n]∸[m+o]≡n∸o (lenU {X} x)
                  (wlen {m} xs Nat.+ lenU {s} u₂)
                  (wlen {m} ys Nat.+ lenU {s} v₂))
               (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                          (lenU {s} u₂) (lenU {s} v₂) B≤)
                      (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                    Nat.∸ lenU {s} v₂ ) eqd)))

  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → Rec
  rwA-rec w ts u₂ v₂ = fc (wlen {m} (w List.∷ ts))
                       , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ nmax )
    → rwA-rec w ts u₂ v₂ MinGap.∈l pool
  rwA-∈ w ts u₂ v₂ w≤
    = ∈-pr flist (pr tlist tlist) (fc G) ( tl a , tl b )
        (∈-flist G (∈-nums G nmax w≤))
        (∈-pr tlist tlist (tl a) (tl b)
           (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
           (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-P (rwA-rec w ts u₂ v₂)
  rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (sym (tl-eq (lenU {s} v₂) v₂ refl))
        (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                 (sym (fc-lt G (sem-of w ts) (≥1-of w ts))))
           (cong ( fc-l (fc G) Nat.+_ )
              (sym (tl-eq (lenU {s} u₂) u₂ refl))))
        (subst ( λ z → lenU {s} v₂ Nat.≤ z Nat.+ lenU {s} u₂ ) eqd
           (ad-core xs ys u₂ v₂ B≤
              (subst ( λ z → (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂))
                           Nat.≤
                           (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂)) )
                 (sym eqx) leN)))
    where
    G : ℕ
    G = wlen {m} (w List.∷ ts)
    -- admissibility, read as the DEFICIT bound `v₂ ≤ (xs ∸ ys) + u₂`.
    ad-core : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( lenU {X} x Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
      → lenU {s} v₂ Nat.≤ (wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂
    ad-core xs ys u₂ v₂ B≤ leN
      = +-cancelˡ-≤ (wlen {m} ys) (lenU {s} v₂)
          ((wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂)
          (subst (λ z → (wlen {m} ys Nat.+ lenU {s} v₂) Nat.≤ z)
             (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                      (trans (sym (m∸n+n≡m B≤))
                         (+-comm (wlen {m} xs Nat.∸ wlen {m} ys)
                            (wlen {m} ys))))
                    (+-assoc (wlen {m} ys)
                       (wlen {m} xs Nat.∸ wlen {m} ys) (lenU {s} u₂)))
             (+-cancelˡ-≤ (lenU {X} x)
                (wlen {m} ys Nat.+ lenU {s} v₂)
                (wlen {m} xs Nat.+ lenU {s} u₂) leN))
  rwA-val : ( xs ys : List ( U m ) ) → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-val (rwA-rec w ts u₂ v₂)
        ≡ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
  rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx
    = trans rwL (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
    where
    rwL : rec-val (rwA-rec w ts u₂ v₂)
        ≡ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
    rwL
      = trans (cong₂ ( λ p q → (p Nat.+ q)
                          Nat.∸ lenU {s} (tl (lenU {s} v₂)) )
                 (fc-lt (wlen {m} (w List.∷ ts)) (sem-of w ts) (≥1-of w ts))
                 (tl-eq (lenU {s} u₂) u₂ refl))
          (cong ( (wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂) Nat.∸_ )
             (tl-eq (lenU {s} v₂) v₂ refl))

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                        eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the seq₁-at-the-top family, split at the left spine: seq₁ at
    --   `X ● ★` is refuted by ¬rpX; seq₂ carries the star pair,
    --   collapsed by `★-der-diff` into ONE forest — in range the
    --   record reproduces the gap, out of range the pair beats the
    --   seed (the forest weight dominates the right shift `j`).
    famA-core : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqx : lenU {X} x ≡ lenU {X} x′ )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA-core x x′ xs ys u₂ v₂ w ts eqx eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? nmax
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
            (≤-trans
              (≤-trans
                (subst (numG wg Nat.≤_) seed-val
                   (≤-trans f₁ (best seedR seed∈ seed-adm)))
                (≤-trans
                  (subst ( λ z → z Nat.≤ wlen {m} (w List.∷ ts) Nat.∸ j )
                     (m+n∸n≡m b₀ j)
                     (∸-monoˡ-≤ j
                       (≤-trans (m≤n⇒m≤1+n (≤-refl {x = b₀ Nat.+ j}))
                          (≰⇒> ¬w≤))))
                  (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                     (len-MaxLen mj v₂))))
              (∸-monoˡ-≤ (lenU {s} v₂)
                 (m≤m+n (wlen {m} (w List.∷ ts)) (lenU {s} u₂))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx)
            (≤-trans f₁
               (best (rwA-rec w ts u₂ v₂)
                 (rwA-∈ w ts u₂ v₂ w≤)
                 (rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx)))

    famA : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dR : X★ ⊢ PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)
                 >ᵍ PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys) )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA x y xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃} {x} {y}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} dX))
        leN
      = ⊥-elim (¬rpX ( x , ( y , dX ) ))
    famA x x′ xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃} {x} {x′}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} eq sp))
        leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core x x′ xs ys u₂ v₂ w ts (cong (lenU {X}) eq) eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`).
    inv2 : ( e e′ : U X★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e′ v₂)))
             Nat.≤
             length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {X★} {s} {loc} e u₂
                          , PairU {X★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = X★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {X★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {X★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famA` (which splits the left spine), seq₂
    --   is the right factor's own pair (its winner, or a
    --   contradiction at `inj₂ ¬rs`) — as §6.2.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
                {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)}
                {PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys)}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (trans (sym (+-assoc (lenU {X} x) (wlen {m} xs)
                              (lenU {s} u₂)))
                     (sym (len-sp xs x u₂)))
                  (trans (sym (+-assoc (lenU {X} y) (wlen {m} ys)
                              (lenU {s} v₂)))
                     (sym (len-sp ys y v₂)))
                  (ineqA eq-c
                    (famA x y xs ys u₂ v₂ dR
                      (subst₂ _≤_
                         (trans (len-sp ys y v₂)
                            (+-assoc (lenU {X} y) (wlen {m} ys)
                               (lenU {s} v₂)))
                         (trans (len-sp xs x u₂)
                            (+-assoc (lenU {X} x) (wlen {m} xs)
                               (lenU {s} u₂)))
                         le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-ter rule READY FOR THE DISPATCH: the left is matched
--   against the TRAILING-STAR shape; both pair-freenesses are decided
--   on the spot.
-- Used by: ●-goM-r0.
●-min-★tail-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★tail-go {s} {loc} ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ks
    with rp? X | rp? m
...   | no ¬rpX | no ¬rp = ●-min-★tail X ¬rpX m nε loc₂ loc₃ loc ¬rp s ks
...   | _       | _      = nothing
●-min-★tail-go {s} {loc} l ks = nothing

-- ===== POSITIVE MINIMUM at ● over a TRAILING STAR `X ● (m ★)` whose
--   spine `X` is STAR-FREE and HAS related pairs (§6.2-quater) =====

-- Purpose: the second open shape of §8 at a BOUNDED KNOWN right. The
--   node is `((X ● (m ★)) ● s)` and the spine `X` is star-free WITH
--   related pairs — exactly the input §6.2-ter refuses. seq₁ at
--   `X ● ★` now APPLIES, and its records carry an ordered pair (u, v)
--   of `X` and TWO INDEPENDENT star forests (seq₁ places no condition
--   on the right components):
--     records = (pairs of `X`) × (forests at 0..F)² × (right trees at 0..j)
--     value   = (|u| + A₁ + |x|) ∸ (|v| + A₂ + |y|)
--   The pair list is COMPLETE (`allTrees`/`allPairs` list every tree
--   and pair of a star-free regex, `dec-ᵍ` decides every pair — §6.3's
--   shape). A forest pair matters only through its DIFFERENCE: a pair
--   of forests at difference g DESCENDS by `dist-ub` over the star's
--   length description (`Sem-side (lenSL (m ★))` is a pump — the mon
--   period is positive because `ε ∉ m`) to a forest pair at the SAME
--   difference with the SMALLER weight at most the head bound `hb`,
--   and the record at the descended witnesses reproduces the pair's
--   gap EXACTLY. The difference is bounded: admissibility caps
--   `A₂ ∸ A₁` by `jX + j` (the pair's own length field), and an
--   `A₁ ∸ A₂` above
--     G = suc b₀ + (jX + j)
--   only ever BEATS the §6.2-ter seed (the body's minimum forest at
--   the right's minimum tree twice, value b₀) — so
--     F = hb + G
--   loses no gap, and it also covers §6.2-ter's range `b₀ + j`. The
--   seq₂ family at the spine (EQUAL spine, ONE collapsed forest,
--   `★-der-diff`) is §6.2-ter's pool verbatim; the seq₂ family at
--   the top is the right's KNOWN status, folded through `pick₁m` as
--   everywhere.
-- SCOPE: a STAR-FREE spine `X` WITH related pairs (the pair-free
--   spine is §6.2-ter, which the dispatch runs FIRST); a pair-free
--   star body `m`; a BOUNDED right with a KNOWN status. A
--   star-shaped spine keeps the item open — `dec-ᵍ` has no pair
--   decision there, so the pair list cannot even be enumerated.
-- Used by: ●-min-★spine-go, ●-goM-r0.
-- Proof idea: one exhaustive record pool (the pair-set family plus
--   §6.2-ter's collapsed-forest family) with §6.2-ter's seed; the
--   derivation split at the spine routes seq₁ records to the descent
--   (`famP`) and seq₂ records to §6.2-ter's `famA` argument verbatim.
●-min-★spine : ( X : RE ) → ( sfX : StarFree X ) → ( m : RE )
  → ( nε : ε∉ m ) → ( loc₂ loc₃ loc : ℕ ) → ( ¬rp : ¬ RP m )
  → ( s : RE ) → ( ks : KGap s )
  → Maybe ( MGP ( ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ● s ` loc ) )
●-min-★spine X sfX m nε loc₂ loc₃ loc ¬rp s ks
    with bounds X | bounds s | Sem-side (lenSL (m * nε ` loc₂))
...   | inj₁ _ | _ | _ = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) ) | inj₁ _ | _ = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) )
          | inj₂ ( j , ( _ , ( mj , _ ) ) ) | nothing = nothing
...   | _ | _ | just (sdd-bdd _ _) = nothing
...   | inj₂ ( jX , ( _ , ( MX , _ ) ) )
          | inj₂ ( j , ( _ , ( mj , _ ) ) )
          | just (sdd-pmp per ( p+ , cl ) hb hA) with minTree s
...       | ( i , ( sb , ( mi , esb ) ) )
          = just ( build (srch Rec rec-val rec-P rec-P? pool) )
  where
  ★ : RE
  ★ = m * nε ` loc₂
  X★ : RE
  X★ = X ● ★ ` loc₃
  node : RE
  node = X★ ● s ` loc

  -- the body's minimum forest (the seed's forest), exactly as §6.2.
  vb : U m
  vb = proj₁ (proj₂ (minTree m))
  b₀ : ℕ
  b₀ = wlen {m} (vb List.∷ List.[])
  evb₀ : b₀ ≡ proj₁ (minTree m)
  evb₀ = trans (+-identityʳ (length (proj₁ (flat {m} vb))))
               (proj₂ (proj₂ (proj₂ (minTree m))))
  mb : MinLen m b₀
  mb = subst (MinLen m) (sym evb₀) (proj₁ (proj₂ (proj₂ (minTree m))))

  -- the scan bounds: `G` caps every forest difference a pair-set
  --   record can need, and `F = hb + G` covers the descended
  --   witnesses (smaller weight at most `hb`) plus the collapsed
  --   forests of §6.2-ter up to `b₀ + j` (anything larger beats the
  --   seed, see `bigF` and `bigG` below).
  G : ℕ
  G = suc b₀ Nat.+ (jX Nat.+ j)
  F : ℕ
  F = ((hb Nat.+ suc b₀) Nat.+ jX) Nat.+ j
  FG : hb Nat.+ G ≡ F
  FG = trans (sym (+-assoc hb (suc b₀) (jX Nat.+ j)))
             (sym (+-assoc (hb Nat.+ suc b₀) jX j))

  -- the scan witnesses. `fc` is §6.2-ter's NON-EMPTY forest witness
  --   (the seed and the collapsed seq₂ differences read it); `fw` is
  --   the pair-set witness — it also realizes the EMPTY forest
  --   (weight zero), which the pair-set records genuinely use.
  Fc : Set
  Fc = Σ[ v ∈ U m ] ( List (U m) )
  fc-w : Fc → List (U m)
  fc-w ( v , ts ) = v List.∷ ts
  fc-l : Fc → ℕ
  fc-l fg = wlen {m} (fc-w fg)
  fc : ( n : ℕ ) → Fc
  fc zero = vb , List.[]
  fc (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = vb , List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , _ = x , ts
  fc-lt : ( n : ℕ ) → Sem (lenSL ★) n → suc zero Nat.≤ n
    → fc-l (fc n) ≡ n
  fc-lt zero _ ()
  fc-lt (suc n) p _ with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | List.[] , ()
  ...     | ( x List.∷ ts ) , tot′
          = sym (Tot-unique tot′ (Tot-wlen (x List.∷ ts)))
  sem-of : ( w : U m ) → ( ts : List ( U m ) )
    → Sem (lenSL ★) (wlen {m} (w List.∷ ts))
  sem-of w ts = subst (Sem (lenSL ★))
                  (len-ListU {m} {nε} {loc₂} (w List.∷ ts))
                  (len∈ {★} (ListU {m} {nε} {loc₂} (w List.∷ ts)))
  ≥1-of : ( w : U m ) → ( ts : List ( U m ) )
    → suc zero Nat.≤ wlen {m} (w List.∷ ts)
  ≥1-of w ts = m≤n⇒m≤n+o (wlen {m} ts) (len≥1 nε w)

  -- every forest of body trees denotes its own weight (the EMPTY one
  --   included — the pair-set records use it).
  -- Used by: famP (the descent inputs).
  sem-ofL : ( ts : List ( U m ) ) → Sem (lenSL ★) (wlen {m} ts)
  sem-ofL ts = subst (Sem (lenSL ★))
                 (len-ListU {m} {nε} {loc₂} ts)
                 (len∈ {★} (ListU {m} {nε} {loc₂} ts))
  fw : ( n : ℕ ) → List ( U m )
  fw zero = List.[]
  fw (suc n) with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = List.[]
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | ws , _ = ws
  fw-lt : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
    → wlen {m} (fw n) ≡ n
  fw-lt zero _ = refl
  fw-lt (suc n) p with Sem-dec (lenSL ★) (suc n)
  ...   | no ¬p = ⊥-elim (¬p p)
  ...   | yes ( xs , ( ap , tot ) )
      with realize-Tot m (realize m) xs ap tot
  ...     | ws , tot′ = sym (Tot-unique tot′ (Tot-wlen ws))

  -- a tree of `s` per scanned length, and a spine tree for the
  --   §6.2-ter records (the value does not read it, equal both sides).
  tl : ( a : ℕ ) → U s
  tl a with at-dec s a
  ...   | no ¬at      = anyTree s
  ...   | yes ( w , _ ) = w
  tl-eq : ( a : ℕ ) → ( u : U s ) → lenU {s} u ≡ a → lenU {s} (tl a) ≡ a
  tl-eq a u eu with at-dec s a
  ...   | no ¬at         = ⊥-elim (¬at ( u , eu ))
  ...   | yes ( w , ew ) = ew
  x₀ : U X
  x₀ = anyTree X

  -- the length of a record pair projection through the spine
  --   (ARBITRARY spine tree and forest, as §6.2-ter's `len-sp`).
  -- Used by: recA-nrp, recB-nrp transports, famA in min-q.
  len-sp : ( xs : List ( U m ) ) → ( x : U X ) → ( w : U s )
    → length (proj₁ (flat {node}
          (PairU {X★} {s} {loc}
             (PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)) w)))
        ≡ (lenU {X} x Nat.+ wlen {m} xs) Nat.+ lenU {s} w
  len-sp xs x w
    = trans (flat-PairU-len {X★} {s} {loc}
               {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)} {w})
        (cong ( λ p → p Nat.+ lenU {s} w )
           (trans (flat-PairU-len {X} {★} {loc₃}
                     {x} {ListU {m} {nε} {loc₂} xs})
                  (cong ( lenU {X} x Nat.+_ )
                     (len-ListU {m} {nε} {loc₂} xs))))

  -- the §6.2-ter records verbatim: ONE non-empty collapsed forest
  --   against the empty forest over the fixed spine tree, against the
  --   right trees (the seq₂-at-the-spine family, `★-der-diff`).
  RecB : Set
  RecB = Fc × ( U s × U s )
  recB-val : RecB → ℕ
  recB-val ( fg , ( w , w′ ) )
    = (fc-l fg Nat.+ lenU {s} w) Nat.∸ lenU {s} w′
  recB-P : RecB → Set
  recB-P ( fg , ( w , w′ ) )
    = lenU {s} w′ Nat.≤ fc-l fg Nat.+ lenU {s} w
  recB-P? : ( rq : RecB ) → Dec (recB-P rq)
  recB-P? ( fg , ( w , w′ ) )
    with lenU {s} w′ Nat.≤? ( fc-l fg Nat.+ lenU {s} w )
  ...   | yes le = yes le
  ...   | no ¬le = no ¬le

  -- the pair-set records: a spine PAIR (the derivation is data,
  --   decided by `dec-ᵍ`), two INDEPENDENT forests, and the right
  --   trees; P carries the spine pair plus the admissibility (the
  --   pair's own length field).
  RecA : Set
  RecA = Σ[ p ∈ ( U X × U X ) ]
           ( ( List (U m) × List (U m) ) × ( U s × U s ) )
  recA-val : RecA → ℕ
  recA-val ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
    = ( lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
        Nat.∸ ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′) )
  recA-P : RecA → Set
  recA-P ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
    = Σ[ d ∈ ( X ⊢ u >ᵍ v ) ]
        ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′)
            Nat.≤ lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
  recA-P? : ( r : RecA ) → Dec (recA-P r)
  recA-P? ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) )
      with dec-ᵍ X sfX u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with ( lenU {X} v Nat.+ (wlen {m} ys Nat.+ lenU {s} w′) )
                         Nat.≤? ( lenU {X} u Nat.+ (wlen {m} xs Nat.+ lenU {s} w) )
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )

  -- the pair list is COMPLETE (`allTrees∈`/`allPairs∈` — §6.3).
  llist : List ( U X )
  llist = allTrees X sfX
  ppool : List ( U X × U X )
  ppool = allPairs llist
  ∈-ppool : ( u v : U X ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ X sfX u) (allTrees∈ X sfX v)
  flistB : List Fc
  flistB = List.map fc (nums F)
  ∈-flistB : ( n : ℕ ) → n MinGap.∈l nums F → fc n MinGap.∈l flistB
  ∈-flistB n n∈ = ∈l-map fc (nums F) n∈
  flistA : List ( List (U m) )
  flistA = List.[] List.∷ List.map fw (nums F)
  ∈-fw : ( n : ℕ ) → n MinGap.∈l nums F → fw n MinGap.∈l flistA
  ∈-fw n n∈ = ∈l-ʳ (∈l-map fw (nums F) n∈)
  z∈-flistA : List.[] {A = U m} MinGap.∈l flistA
  z∈-flistA = ∈l-ˡ
  tlist : List (U s)
  tlist = List.map tl (nums j)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums j → tl a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map tl (nums j) a∈
  poolB : List RecB
  poolB = pr flistB (pr tlist tlist)
  poolA : List RecA
  poolA = pr ppool (pr (pr flistA flistA) (pr tlist tlist))

  -- the combined pool: §6.2-ter's records FIRST (the seed is one of
  --   them), then the pair-set records.
  Rec : Set
  Rec = RecB ⊎ RecA
  rec-val : Rec → ℕ
  rec-val (inj₁ rq) = recB-val rq
  rec-val (inj₂ rq) = recA-val rq
  rec-P : Rec → Set
  rec-P (inj₁ rq) = recB-P rq
  rec-P (inj₂ rq) = recA-P rq
  rec-P? : ( rq : Rec ) → Dec (rec-P rq)
  rec-P? (inj₁ rq) with recB-P? rq
  ...   | yes ad = yes ad
  ...   | no ¬ad = no ¬ad
  rec-P? (inj₂ rq) with recA-P? rq
  ...   | yes ad = yes ad
  ...   | no ¬ad = no ¬ad
  pool : List Rec
  pool = List.map inj₁ poolB List.++ List.map inj₂ poolA

  -- the seed: §6.2-ter's record — the body's minimum forest against
  --   the right's minimum tree TWICE (the right shift cancels, value
  --   b₀). The pool winner is bounded by it, and both out-of-range
  --   cases (`bigF`, `bigG`) are measured against it.
  i≤j : i Nat.≤ j
  i≤j = ≤-trans (len-MinLen mi sb) (len-MaxLen mj sb)
  seedB : RecB
  seedB = fc zero , ( tl i , tl i )
  seedR : Rec
  seedR = inj₁ seedB
  seedB∈ : seedB MinGap.∈l poolB
  seedB∈ = ∈-pr flistB (pr tlist tlist) (fc zero) ( tl i , tl i )
             (∈-flistB zero (z∈-nums F))
             (∈-pr tlist tlist (tl i) (tl i)
                (∈-tlist i (∈-nums i j i≤j)) (∈-tlist i (∈-nums i j i≤j)))
  seed∈ : seedR MinGap.∈l pool
  seed∈ = MinGap.∈l-++ˡ (List.map inj₁ poolB) (List.map inj₂ poolA)
            (∈l-map inj₁ poolB seedB∈)
  seed-adm : rec-P seedR
  seed-adm = m≤n+m (lenU {s} (tl i)) (wlen {m} (vb List.∷ List.[]))
  seed-val : rec-val seedR ≡ b₀
  seed-val = m+n∸n≡m (wlen {m} (vb List.∷ List.[]) ) (lenU {s} (tl i))

  -- the ordered pair a §6.2-ter record builds (spine tree, collapsed
  --   forest against the empty one, `star-cons-nil`), verbatim.
  sp-ad : ( A : ℕ ) → ( w w′ : U s )
    → ( lenU {s} w′ Nat.≤ A Nat.+ lenU {s} w )
    → ( ( lenU {X} x₀ Nat.+ wlen {m} List.[] ) Nat.+ lenU {s} w′ )
      Nat.≤ ( ( lenU {X} x₀ Nat.+ A ) Nat.+ lenU {s} w )
  sp-ad A w w′ ad
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (trans (cong ( lenU {X} x₀ Nat.+_ )
                 (sym (NatProperties.+-identityˡ (lenU {s} w′))))
           (sym (+-assoc (lenU {X} x₀) (wlen {m} List.[]) (lenU {s} w′))))
        (sym (+-assoc (lenU {X} x₀) A (lenU {s} w)))
        (+-mono-≤ ≤-refl ad)
  recB-nrp : ( rq : RecB ) → ( recB-P rq ) → NRP node
  recB-nrp ( ( v , ts ) , ( w , w′ ) ) ad
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} (v List.∷ ts))}
              {PairU {X} {★} {loc₃} x₀ (ListU {m} {nε} {loc₂} List.[])}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃}
                 {x₀} {x₀} {ListU {m} {nε} {loc₂} (v List.∷ ts)}
                 {ListU {m} {nε} {loc₂} List.[]} refl
                 (GreedyOrder.sub
                    (GreedyOrder.star-cons-nil
                       {m} {loc₂} {nε} {v} {ts})))))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (sym (len-sp List.[] x₀ w′))
              (sym (len-sp (v List.∷ ts) x₀ w))
              (sp-ad (wlen {m} (v List.∷ ts)) w w′ ad) ) )
  cancel-sp : ( A a b : ℕ )
    → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ ((lenU {X} x₀ Nat.+ 0) Nat.+ b)
      ≡ (A Nat.+ a) Nat.∸ b
  cancel-sp A a b
    = trans (cong ( λ z → ((lenU {X} x₀ Nat.+ A) Nat.+ a) Nat.∸ z )
             (cong ( λ z → z Nat.+ b ) (+-identityʳ (lenU {X} x₀))))
        (trans (cong ( λ z → z Nat.∸ (lenU {X} x₀ Nat.+ b) )
                 (+-assoc (lenU {X} x₀) A a))
               ([m+n]∸[m+o]≡n∸o (lenU {X} x₀) (A Nat.+ a) b))
  recB-gap : ( rq : RecB ) → ( ad : recB-P rq )
    → keyN {node} (recB-nrp rq ad) ≡ recB-val rq
  recB-gap ( ( v , ts ) , ( w , w′ ) ) ad
    = trans (cong₂ _∸_ (len-sp (v List.∷ ts) x₀ w) (len-sp List.[] x₀ w′))
        (cancel-sp (wlen {m} (v List.∷ ts)) (lenU {s} w) (lenU {s} w′))

  -- the ordered pair a pair-set record builds (seq₁ at the top, seq₁
  --   at the spine — no condition on the forests or the right trees).
  recA-nrp : ( r : RecA ) → recA-P r → NRP node
  recA-nrp ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) ) ( d , le )
    = PairU {X★} {s} {loc}
        (PairU {X} {★} {loc₃} u (ListU {m} {nε} {loc₂} xs)) w
      , ( PairU {X★} {s} {loc}
            (PairU {X} {★} {loc₃} v (ListU {m} {nε} {loc₂} ys)) w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
              {PairU {X} {★} {loc₃} u (ListU {m} {nε} {loc₂} xs)}
              {PairU {X} {★} {loc₃} v (ListU {m} {nε} {loc₂} ys)}
              {w} {w′}
              (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃}
                  {u} {v} {ListU {m} {nε} {loc₂} xs}
                  {ListU {m} {nε} {loc₂} ys} d)))
          , subst₂ ( λ P Q → P Nat.≤ Q )
              (trans (sym (+-assoc (lenU {X} v) (wlen {m} ys)
                             (lenU {s} w′)))
                 (sym (len-sp ys v w′)))
              (trans (sym (+-assoc (lenU {X} u) (wlen {m} xs)
                             (lenU {s} w)))
                 (sym (len-sp xs u w)))
              le ) )
  recA-gap : ( r : RecA ) → ( ad : recA-P r )
    → keyN {node} (recA-nrp r ad) ≡ recA-val r
  recA-gap ( ( u , v ) , ( ( xs , ys ) , ( w , w′ ) ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (trans (len-sp xs u w) (+-assoc (lenU {X} u) (wlen {m} xs)
                                              (lenU {s} w)))
              (trans (len-sp ys v w′) (+-assoc (lenU {X} v) (wlen {m} ys)
                                              (lenU {s} w′))))
             refl

  rec-nrp : ( rq : Rec ) → rec-P rq → NRP node
  rec-nrp (inj₁ rq) ad = recB-nrp rq ad
  rec-nrp (inj₂ rq) ad = recA-nrp rq ad
  rec-gap : ( rq : Rec ) → ( ad : rec-P rq )
    → keyN {node} (rec-nrp rq ad) ≡ rec-val rq
  rec-gap (inj₁ rq) ad = recB-gap rq ad
  rec-gap (inj₂ rq) ad = recA-gap rq ad

  -- the collapsed-forest record of a spine pair at its own weight and
  --   lengths — §6.2-ter's `rwA-*` verbatim, with the pool bound `F`
  --   in place of `nmax`.
  gap-sp : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
            ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
        Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
      ≡ ( ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
          Nat.∸ lenU {s} v₂ )
  gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤
    = trans (cong ( λ z → (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂))
                      Nat.∸ (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)) )
               (sym eqx))
        (trans ([m+n]∸[m+o]≡n∸o (lenU {X} x)
                  (wlen {m} xs Nat.+ lenU {s} u₂)
                  (wlen {m} ys Nat.+ lenU {s} v₂))
               (trans (cancel-gap (wlen {m} xs) (wlen {m} ys)
                          (lenU {s} u₂) (lenU {s} v₂) B≤)
                      (cong ( λ z → (z Nat.+ lenU {s} u₂)
                                    Nat.∸ lenU {s} v₂ ) eqd)))
    where
    cancel-gap : ( A B a b : ℕ ) → B Nat.≤ A
      → ( A Nat.+ a ) Nat.∸ ( B Nat.+ b )
        ≡ ( ( A Nat.∸ B ) Nat.+ a ) Nat.∸ b
    cancel-gap A B a b B≤
      = trans (cong ( λ z → z Nat.∸ ( B Nat.+ b ) ) E)
          ([m+n]∸[m+o]≡n∸o B (( A Nat.∸ B ) Nat.+ a ) b)
      where
      E : A Nat.+ a ≡ B Nat.+ ( ( A Nat.∸ B ) Nat.+ a )
      E = trans (cong ( _+ a ) (sym (m∸n+n≡m B≤)))
          (trans (cong ( _+ a ) (+-comm ( A Nat.∸ B ) B))
                 (+-assoc B ( A Nat.∸ B ) a))
  rwA-rec : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s ) → RecB
  rwA-rec w ts u₂ v₂ = fc (wlen {m} (w List.∷ ts))
                       , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
  rwA-∈ : ( w : U m ) → ( ts : List ( U m ) ) → ( u₂ v₂ : U s )
    → ( w≤ : wlen {m} (w List.∷ ts) Nat.≤ F )
    → inj₁ (rwA-rec w ts u₂ v₂) MinGap.∈l pool
  rwA-∈ w ts u₂ v₂ w≤
    = MinGap.∈l-++ˡ (List.map inj₁ poolB) (List.map inj₂ poolA)
        (∈l-map inj₁ poolB
          (∈-pr flistB (pr tlist tlist) (fc Gw) ( tl a , tl b )
           (∈-flistB Gw (∈-nums Gw F w≤))
           (∈-pr tlist tlist (tl a) (tl b)
              (∈-tlist a (∈-nums a j (len-MaxLen mj u₂)))
              (∈-tlist b (∈-nums b j (len-MaxLen mj v₂))))))
    where
    Gw : ℕ
    Gw = wlen {m} (w List.∷ ts)
    a : ℕ
    a = lenU {s} u₂
    b : ℕ
    b = lenU {s} v₂
  rwA-adm : ( xs ys : List ( U m ) ) → ( w : U m ) → ( ts : List ( U m ) )
    → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → recB-P (rwA-rec w ts u₂ v₂)
  rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx
    = subst₂ ( λ P Q → P Nat.≤ Q )
        (sym (tl-eq (lenU {s} v₂) v₂ refl))
        (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                 (sym (fc-lt Wg (sem-of w ts) (≥1-of w ts))))
           (cong ( fc-l (fc Wg) Nat.+_ )
              (sym (tl-eq (lenU {s} u₂) u₂ refl))))
        (subst ( λ z → lenU {s} v₂ Nat.≤ z Nat.+ lenU {s} u₂ ) eqd
           (ad-core xs ys u₂ v₂ B≤
              (subst ( λ z → (z Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂))
                           Nat.≤
                           (lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂)) )
                  (sym eqx) leN)))
    where
    Wg : ℕ
    Wg = wlen {m} (w List.∷ ts)
    -- admissibility, read as the DEFICIT bound `v₂ ≤ (xs ∸ ys) + u₂`.
    ad-core : ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( lenU {X} x Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
      → lenU {s} v₂ Nat.≤ (wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂
    ad-core xs ys u₂ v₂ B≤ leN
      = +-cancelˡ-≤ (wlen {m} ys) (lenU {s} v₂)
          ((wlen {m} xs Nat.∸ wlen {m} ys) Nat.+ lenU {s} u₂)
          (subst (λ z → (wlen {m} ys Nat.+ lenU {s} v₂) Nat.≤ z)
             (trans (cong ( λ z → z Nat.+ lenU {s} u₂ )
                      (trans (sym (m∸n+n≡m B≤))
                         (+-comm (wlen {m} xs Nat.∸ wlen {m} ys)
                            (wlen {m} ys))))
                    (+-assoc (wlen {m} ys)
                       (wlen {m} xs Nat.∸ wlen {m} ys) (lenU {s} u₂)))
             (+-cancelˡ-≤ (lenU {X} x)
                (wlen {m} ys Nat.+ lenU {s} v₂)
                (wlen {m} xs Nat.+ lenU {s} u₂) leN))
  rwA-val : ( xs ys : List ( U m ) ) → ( x x′ : U X ) → ( u₂ v₂ : U s )
    → ( w : U m ) → ( ts : List ( U m ) )
    → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys ≡ wlen {m} (w List.∷ ts) )
    → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
    → ( eqx : lenU {X} x ≡ lenU {X} x′ )
    → rec-val (inj₁ (rwA-rec w ts u₂ v₂))
        ≡ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) ) )
  rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx
    = trans rwL (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
    where
    rwL : rec-val (inj₁ (rwA-rec w ts u₂ v₂))
        ≡ ( wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂ )
            Nat.∸ lenU {s} v₂
    rwL
      = trans (cong₂ ( λ p q → (p Nat.+ q)
                          Nat.∸ lenU {s} (tl (lenU {s} v₂)) )
                 (fc-lt (wlen {m} (w List.∷ ts)) (sem-of w ts) (≥1-of w ts))
                 (tl-eq (lenU {s} u₂) u₂ refl))
           (cong ( (wlen {m} (w List.∷ ts) Nat.+ lenU {s} u₂) Nat.∸_ )
              (tl-eq (lenU {s} v₂) v₂ refl))

  build : SR rec-val rec-P pool → MGP node
  build (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-q ks f₂ f₁
                                                          eq-wg q)
    where
    c₁ : NRP-Cand node
    c₁ = rec-nrp rwin adwin , ( rec-val rwin , rec-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = X★} {s} {loc} {anyTree X★} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- the two out-of-range comparisons, against the seed: a collapsed
    --   forest above `F` costs at least `b₀` MORE than the seed (its
    --   weight survives the right shift `j`), and a pair-set forest
    --   difference above `G` does the same through `jX + j`.
    bigF : ( W : ℕ ) → suc F Nat.≤ W → b₀ Nat.≤ W Nat.∸ j
    bigF W W≥ = ≤-trans b₀F (∸-monoˡ-≤ j ≤F)
      where
      ≤F : F Nat.≤ W
      ≤F = ≤-trans (m≤n⇒m≤1+n (≤-refl {F})) W≥
      b₀F : b₀ Nat.≤ F Nat.∸ j
      b₀F = subst ( λ z → b₀ Nat.≤ z )
              (sym (m+n∸n≡m ((hb Nat.+ suc b₀) Nat.+ jX) j))
              (≤-trans (m≤n⇒m≤1+n (≤-refl {b₀}))
                 (≤-trans (m≤n+m (suc b₀) hb) (m≤m+n (hb Nat.+ suc b₀) jX)))
    bigG : ( W : ℕ ) → suc G Nat.≤ W → b₀ Nat.≤ W Nat.∸ (jX Nat.+ j)
    bigG W W≥ = ≤-trans b₀G (∸-monoˡ-≤ (jX Nat.+ j) ≤G)
      where
      ≤G : G Nat.≤ W
      ≤G = ≤-trans (m≤n⇒m≤1+n (≤-refl {G})) W≥
      b₀G : b₀ Nat.≤ G Nat.∸ (jX Nat.+ j)
      b₀G = subst ( λ z → b₀ Nat.≤ z )
              (sym (m+n∸n≡m (suc b₀) (jX Nat.+ j)))
              (m≤n⇒m≤1+n (≤-refl {b₀}))

    -- the seq₂-at-the-spine family, §6.2-ter's argument verbatim
    --   with the wider scan bound: in range the collapsed-forest
    --   record reproduces the gap, out of range the pair beats the
    --   seed (`bigF` — the forest weight dominates the right
    --   shift `j`).
    famA-core : ( x x′ : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( w : U m ) → ( ts : List ( U m ) )
      → ( eqx : lenU {X} x ≡ lenU {X} x′ )
      → ( eqd : wlen {m} xs Nat.∸ wlen {m} ys
              ≡ wlen {m} (w List.∷ ts) )
      → ( B≤ : wlen {m} ys Nat.≤ wlen {m} xs )
      → ( leN : ( lenU {X} x′ Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} x′ Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA-core x x′ xs ys u₂ v₂ w ts eqx eqd B≤ leN
        with (wlen {m} (w List.∷ ts)) Nat.≤? F
    ...   | no ¬w≤
        = subst (numG wg Nat.≤_)
            (sym (gap-sp x x′ xs ys u₂ v₂ w ts eqx eqd B≤))
            (≤-trans
              (≤-trans
                (subst (numG wg Nat.≤_) seed-val
                   (≤-trans f₁ (best seedR seed∈ seed-adm)))
                (bigF (wlen {m} (w List.∷ ts)) (≰⇒> ¬w≤)))
              (≤-trans (∸-monoʳ-≤ (wlen {m} (w List.∷ ts))
                         (len-MaxLen mj v₂))
                       (∸-monoˡ-≤ (lenU {s} v₂)
                          (m≤m+n (wlen {m} (w List.∷ ts))
                             (lenU {s} u₂)))))
    ...   | yes w≤
        = subst (numG wg Nat.≤_)
            (rwA-val xs ys x x′ u₂ v₂ w ts eqd B≤ eqx)
            (≤-trans f₁
               (best (inj₁ (rwA-rec w ts u₂ v₂))
                 (rwA-∈ w ts u₂ v₂ w≤)
                 (rwA-adm xs ys w ts x x′ u₂ v₂ eqd B≤ leN eqx)))

    -- arithmetic: the two summands of a monus argument may be swapped.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    -- the shared rearrangement: the common addend `n` moves INSIDE,
    --   to the left of the difference summand.
    -- Used by: nf₁, nf₂.
    eqA : ( a b c n : ℕ )
      → ( ( a Nat.+ b ) Nat.+ c ) Nat.+ n
        ≡ a Nat.+ ( ( n Nat.+ c ) Nat.+ b )
    eqA a b c n
      = trans (cong ( λ z → z Nat.+ n ) (+-assoc a b c))
          (trans (+-assoc a (b Nat.+ c) n)
             (cong ( a Nat.+_ )
                (trans (trans (+-assoc b c n) (swp b c n))
                   (trans (cong ( c Nat.+_ ) (+-comm b n))
                      (trans (sym (+-assoc c n b))
                         (cong ( λ z → z Nat.+ b ) (+-comm c n)))))))
    -- shifting BOTH forest weights of a record by the same amount
    --   preserves its value (the difference is what survives); the
    --   difference sits on the RIGHT (`valS`) or the LEFT (`valS2`).
    valS : ( lx ly u v g s : ℕ )
      → ( lx Nat.+ (s Nat.+ u) ) Nat.∸ ( ly Nat.+ ((s Nat.+ g) Nat.+ v) )
        ≡ ( lx Nat.+ u ) Nat.∸ ( ly Nat.+ (g Nat.+ v) )
    valS lx ly u v g s
      = trans (cong₂ ( Nat._∸_ ) (swp lx s u)
                (trans (cong ( ly Nat.+_ ) (+-assoc s g v))
                       (swp ly s (g Nat.+ v))))
                ([m+n]∸[m+o]≡n∸o s (lx Nat.+ u) (ly Nat.+ (g Nat.+ v)))
    valS2 : ( lx ly u v g s : ℕ )
      → ( lx Nat.+ ((s Nat.+ g) Nat.+ u) ) Nat.∸ ( ly Nat.+ (s Nat.+ v) )
        ≡ ( lx Nat.+ (g Nat.+ u) ) Nat.∸ ( ly Nat.+ v )
    valS2 lx ly u v g s
      = trans (cong₂ ( Nat._∸_ )
                (trans (cong ( lx Nat.+_ ) (+-assoc s g u))
                       (swp lx s (g Nat.+ u)))
                (swp ly s v))
                ([m+n]∸[m+o]≡n∸o s (lx Nat.+ (g Nat.+ u)) (ly Nat.+ v))

    -- the pair of forests the pair-set record is built FROM at index
    --   pair (aL, aR), against the pair's own right lengths.
    recP2 : ( x y : U X ) → ( aL aR : ℕ ) → ( u₂ v₂ : U s ) → RecA
    recP2 x y aL aR u₂ v₂
      = ( ( x , y ) , ( ( fw aL , fw aR )
                      , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) ) )
    recP2∈ : ( x y : U X ) → ( aL aR : ℕ ) → ( u₂ v₂ : U s )
      → aL MinGap.∈l nums F → aR MinGap.∈l nums F
      → inj₂ (recP2 x y aL aR u₂ v₂) MinGap.∈l pool
    recP2∈ x y aL aR u₂ v₂ aL∈ aR∈
      = MinGap.∈l-++ʳ (List.map inj₁ poolB) (List.map inj₂ poolA)
          (∈l-map inj₂ poolA
            (∈-pr ppool (pr (pr flistA flistA) (pr tlist tlist))
               ( x , y )
               ( ( fw aL , fw aR )
               , ( tl (lenU {s} u₂) , tl (lenU {s} v₂) ) )
               (∈-ppool x y)
               (∈-pr (pr flistA flistA) (pr tlist tlist)
                  ( fw aL , fw aR ) ( tl (lenU {s} u₂) , tl (lenU {s} v₂) )
                  (∈-pr flistA flistA (fw aL) (fw aR)
                     (∈-fw aL aL∈) (∈-fw aR aR∈))
                  (∈-pr tlist tlist (tl (lenU {s} u₂)) (tl (lenU {s} v₂))
                     (∈-tlist (lenU {s} u₂)
                        (∈-nums (lenU {s} u₂) j (len-MaxLen mj u₂)))
                     (∈-tlist (lenU {s} v₂)
                        (∈-nums (lenU {s} v₂) j (len-MaxLen mj v₂)))))))

    -- an admissible difference never exceeds the opposite span.
    -- Used by: famP (the descent bound).
    ∸-cross : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a
            → b Nat.∸ a Nat.≤ m Nat.∸ n
    ∸-cross n m a b le with b Nat.≤? a
    ...   | yes b≤a = subst ( λ z → z Nat.≤ m Nat.∸ n )
                      (sym (m≤n⇒m∸n≡0 b≤a)) z≤n
    ...   | no ¬b≤a
        = subst ( λ z → z Nat.≤ m Nat.∸ n ) (m+n∸n≡m δ n)
            (∸-monoˡ-≤ n
               (subst ( λ z → z Nat.≤ m ) (sym (+-comm δ n)) step3))
      where
      δ : ℕ
      δ = b Nat.∸ a
      a≤b : a Nat.≤ b
      a≤b = <⇒≤ (≰⇒> ¬b≤a)
      eqδ : a Nat.+ δ ≡ b
      eqδ = trans (+-comm a δ) (m∸n+n≡m a≤b)
      step1 : n Nat.+ (a Nat.+ δ) Nat.≤ m Nat.+ a
      step1 = subst ( λ z → n Nat.+ z Nat.≤ m Nat.+ a ) (sym eqδ) le
      step2 : (a Nat.+ n) Nat.+ δ Nat.≤ a Nat.+ m
      step2 = subst₂ ( λ P Q → P Nat.≤ Q )
                (sym (trans (cong ( λ w → w Nat.+ δ ) (+-comm a n))
                            (+-assoc n a δ)))
                (+-comm m a) step1
      step3 : n Nat.+ δ Nat.≤ m
      step3 = +-cancelˡ-≤ a (n Nat.+ δ) m
                (subst ( λ z → z Nat.≤ a Nat.+ m ) (+-assoc a n δ) step2)

    -- CASE 1: the RIGHT forest is the larger one. Its difference is
    --   capped by `jX + j` (`∸-cross` on the pair's length field), so
    --   the descended witnesses are inside the scan range.
    famP₁ : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → ( x≤y : wlen {m} xs Nat.≤ wlen {m} ys )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP₁ x y xs ys u₂ v₂ dX leN x≤y
      with dist-ub (lenSL ★) per p+ cl hb hA
          (wlen {m} ys Nat.∸ wlen {m} xs) (wlen {m} xs) (sem-ofL xs)
          (subst (Sem (lenSL ★))
             (sym (trans (+-comm (wlen {m} xs)
                        (wlen {m} ys Nat.∸ wlen {m} xs))
                    (m∸n+n≡m x≤y)))
             (sem-ofL ys))
    ...   | ( n′ , ( nm , ( ng , n≤hb ) ) )
          = subst ( numG wg Nat.≤_ ) (valP₁ n′ nm ng)
              (≤-trans f₁
                 (best (inj₂ (recP2 x y n′ (n′ Nat.+ g₁) u₂ v₂))
                    (recP2∈ x y n′ (n′ Nat.+ g₁) u₂ v₂ n′∈ n′g∈)
                    (dX , adP₁ n′ nm ng)))
      where
      g₁ : ℕ
      g₁ = wlen {m} ys Nat.∸ wlen {m} xs
      eqW₁ : wlen {m} xs Nat.+ g₁ ≡ wlen {m} ys
      eqW₁ = trans (+-comm (wlen {m} xs) g₁) (m∸n+n≡m x≤y)
      semR₁ : Sem (lenSL ★) (wlen {m} xs Nat.+ g₁)
      semR₁ = subst (Sem (lenSL ★)) (sym eqW₁) (sem-ofL ys)
      assoc₁ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
             Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      assoc₁ = subst₂ ( λ P Q → P Nat.≤ Q )
                 (sym (trans (+-assoc (lenU {X} y) (lenU {s} v₂)
                                 (wlen {m} ys))
                        (cong ( lenU {X} y Nat.+_ )
                          (+-comm (lenU {s} v₂) (wlen {m} ys)))))
                 (sym (trans (+-assoc (lenU {X} x) (lenU {s} u₂)
                                 (wlen {m} xs))
                        (cong ( lenU {X} x Nat.+_ )
                          (+-comm (lenU {s} u₂) (wlen {m} xs)))))
                 leN
      g₁≤ : g₁ Nat.≤ jX Nat.+ j
      g₁≤ = ≤-trans
              (∸-cross (lenU {X} y Nat.+ lenU {s} v₂)
                 (lenU {X} x Nat.+ lenU {s} u₂)
                 (wlen {m} xs) (wlen {m} ys) assoc₁)
              (≤-trans (m∸n≤m (lenU {X} x Nat.+ lenU {s} u₂)
                          (lenU {X} y Nat.+ lenU {s} v₂))
                       (+-mono-≤ (len-MaxLen MX x) (len-MaxLen mj u₂)))
      n′∈ : n′ MinGap.∈l nums F
      n′∈ = ∈-nums n′ F
              (≤-trans n≤hb (≤-trans (m≤m+n hb G)
                 (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl)))
      n′g∈ : (n′ Nat.+ g₁) MinGap.∈l nums F
      n′g∈ = ∈-nums (n′ Nat.+ g₁) F
               (≤-trans (+-mono-≤ n≤hb g₁≤)
                  (subst ( λ z → hb Nat.+ (jX Nat.+ j) Nat.≤ z ) FG
                     (+-monoʳ-≤ hb
                        (m≤n+m (jX Nat.+ j) (suc b₀)))))
      -- strip the common `wlen xs` from the rearranged length field
      --   (after substituting `wlen ys ≡ wlen xs + g₁`).
      eqL₁ : wlen {m} xs
              Nat.+ ( ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁ )
             ≡ ( lenU {X} y Nat.+ lenU {s} v₂ )
                 Nat.+ ( wlen {m} xs Nat.+ g₁ )
      eqL₁ = trans (sym (+-assoc (wlen {m} xs)
                     (lenU {X} y Nat.+ lenU {s} v₂) g₁))
               (trans (cong ( λ z → z Nat.+ g₁ )
                        (+-comm (wlen {m} xs)
                           (lenU {X} y Nat.+ lenU {s} v₂)))
                      (+-assoc ( lenU {X} y Nat.+ lenU {s} v₂ )
                         (wlen {m} xs) g₁))
      eqR₁ : wlen {m} xs Nat.+ ( lenU {X} x Nat.+ lenU {s} u₂ )
           ≡ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      eqR₁ = +-comm (wlen {m} xs) ( lenU {X} x Nat.+ lenU {s} u₂ )
      core₁ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁
            Nat.≤ lenU {X} x Nat.+ lenU {s} u₂
      core₁ = +-cancelˡ-≤ (wlen {m} xs)
                ( ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ g₁ )
                ( lenU {X} x Nat.+ lenU {s} u₂ )
                (subst₂ ( λ P Q → P Nat.≤ Q )
                   (trans (cong ( λ z → ( lenU {X} y Nat.+ lenU {s} v₂ )
                                          Nat.+ z )
                              (sym eqW₁))
                          (sym eqL₁))
                   (sym eqR₁)
                   assoc₁)
      nf₁ : ( n : ℕ )
        → lenU {X} y Nat.+ ((n Nat.+ g₁) Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ (n Nat.+ lenU {s} u₂)
      nf₁ n
        = subst₂ ( λ P Q → P Nat.≤ Q )
            (eqA (lenU {X} y) (lenU {s} v₂) g₁ n)
            (trans (+-assoc (lenU {X} x) (lenU {s} u₂) n)
               (cong ( lenU {X} x Nat.+_ )
                  (+-comm (lenU {s} u₂) n)))
            (+-monoˡ-≤ n core₁)
      adP₁ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₁) )
        → lenU {X} y Nat.+ (wlen {m} (fw (n Nat.+ g₁))
                            Nat.+ lenU {s} (tl (lenU {s} v₂)))
          Nat.≤ lenU {X} x Nat.+ (wlen {m} (fw n)
                                  Nat.+ lenU {s} (tl (lenU {s} u₂)))
      adP₁ n p q
        = subst₂ ( λ P Q → lenU {X} y Nat.+ P Nat.≤ lenU {X} x Nat.+ Q )
            (sym (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₁) q)
                            (tl-eq (lenU {s} v₂) v₂ refl)))
            (sym (cong₂ ( Nat._+_ ) (fw-lt n p)
                            (tl-eq (lenU {s} u₂) u₂ refl)))
            (nf₁ n)
      valP₁ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₁) )
        → recA-val (recP2 x y n (n Nat.+ g₁) u₂ v₂)
            ≡ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
      valP₁ n p q
        = trans (trans
              (cong₂ ( Nat._∸_ )
                (cong ( lenU {X} x Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt n p)
                     (tl-eq (lenU {s} u₂) u₂ refl)))
                (cong ( lenU {X} y Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₁) q)
                     (tl-eq (lenU {s} v₂) v₂ refl))))
              (valS (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                 (lenU {s} v₂) g₁ n))
            (trans (sym (valS (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                          (lenU {s} v₂) g₁ (wlen {m} xs)))
                   (cong₂ ( Nat._∸_ ) refl
                     (cong ( lenU {X} y Nat.+_ )
                       (cong ( λ z → z Nat.+ lenU {s} v₂ ) eqW₁))))

    -- CASE 2: the LEFT forest is the larger one. Its difference is
    --   capped only by the seed comparison: above `G` the pair's own
    --   value dominates `b₀` (`bigG`); inside `G` the descended
    --   witnesses reproduce the gap EXACTLY, the big weight first.
    famP₂ : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → ( x<y : wlen {m} ys Nat.< wlen {m} xs )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP₂ x y xs ys u₂ v₂ dX leN x<y
        with (wlen {m} xs Nat.∸ wlen {m} ys) Nat.≤? G
    ...   | no ¬g≤G
        = subst ( numG wg Nat.≤_ ) (sym eqT₂)
            (≤-trans
              (≤-trans (subst ( numG wg Nat.≤_ ) seed-val
                         (≤-trans f₁ (best seedR seed∈ seed-adm)))
                       (bigG g₂ (≰⇒> ¬g≤G)))
              (≤-trans (∸-monoʳ-≤ g₂ yb≤)
                 (∸-monoˡ-≤ ( lenU {X} y Nat.+ lenU {s} v₂ ) g₂≤)))
      where
      g₂ : ℕ
      g₂ = wlen {m} xs Nat.∸ wlen {m} ys
      y≤x : wlen {m} ys Nat.≤ wlen {m} xs
      y≤x = <⇒≤ x<y
      eqW₂ : wlen {m} ys Nat.+ g₂ ≡ wlen {m} xs
      eqW₂ = trans (+-comm (wlen {m} ys) g₂) (m∸n+n≡m y≤x)
      eqT₂ : ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            ≡ ( lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqT₂ = trans (cong₂ ( Nat._∸_ )
                    (cong ( lenU {X} x Nat.+_ )
                      (cong ( λ z → z Nat.+ lenU {s} u₂ ) (sym eqW₂)))
                    (refl {x = lenU {X} y
                              Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)}))
                 (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                    (lenU {s} v₂) g₂ (wlen {m} ys))
      yb≤ : lenU {X} y Nat.+ lenU {s} v₂ Nat.≤ jX Nat.+ j
      yb≤ = +-mono-≤ (len-MaxLen MX y) (len-MaxLen mj v₂)
      g₂≤ : g₂ Nat.≤ lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂)
      g₂≤ = subst ( g₂ Nat.≤_ )
                (trans (+-assoc (lenU {X} x) (lenU {s} u₂) g₂)
                   (cong ( lenU {X} x Nat.+_ )
                      (+-comm (lenU {s} u₂) g₂)))
                (m≤n+m g₂ ( lenU {X} x Nat.+ lenU {s} u₂ ))
    ...   | yes g≤G
        with dist-ub (lenSL ★) per p+ cl hb hA
            (wlen {m} xs Nat.∸ wlen {m} ys) (wlen {m} ys) (sem-ofL ys)
            (subst (Sem (lenSL ★))
               (sym (trans (+-comm (wlen {m} ys)
                          (wlen {m} xs Nat.∸ wlen {m} ys))
                      (m∸n+n≡m (<⇒≤ x<y))))
               (sem-ofL xs))
    ...     | ( n′ , ( nm , ( ng , n≤hb ) ) )
          = subst ( numG wg Nat.≤_ ) (valP₂ n′ nm ng)
              (≤-trans f₁
                 (best (inj₂ (recP2 x y (n′ Nat.+ g₂) n′ u₂ v₂))
                    (recP2∈ x y (n′ Nat.+ g₂) n′ u₂ v₂ n′g∈ n′∈)
                    (dX , adP₂ n′ nm ng)))
      where
      g₂ : ℕ
      g₂ = wlen {m} xs Nat.∸ wlen {m} ys
      y≤x : wlen {m} ys Nat.≤ wlen {m} xs
      y≤x = <⇒≤ x<y
      eqW₂ : wlen {m} ys Nat.+ g₂ ≡ wlen {m} xs
      eqW₂ = trans (+-comm (wlen {m} ys) g₂) (m∸n+n≡m y≤x)
      assoc₂ : ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
             Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ wlen {m} xs
      assoc₂ = subst₂ ( λ P Q → P Nat.≤ Q )
                 (sym (trans (+-assoc (lenU {X} y) (lenU {s} v₂)
                                 (wlen {m} ys))
                        (cong ( lenU {X} y Nat.+_ )
                          (+-comm (lenU {s} v₂) (wlen {m} ys)))))
                 (sym (trans (+-assoc (lenU {X} x) (lenU {s} u₂)
                                 (wlen {m} xs))
                        (cong ( lenU {X} x Nat.+_ )
                          (+-comm (lenU {s} u₂) (wlen {m} xs)))))
                 leN
      eqT₂ : ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
              Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
            ≡ ( lenU {X} x Nat.+ (g₂ Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqT₂ = trans (cong₂ ( Nat._∸_ )
                    (cong ( lenU {X} x Nat.+_ )
                      (cong ( λ z → z Nat.+ lenU {s} u₂ ) (sym eqW₂)))
                    (refl {x = lenU {X} y
                              Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂)}))
                 (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                    (lenU {s} v₂) g₂ (wlen {m} ys))
      n′∈ : n′ MinGap.∈l nums F
      n′∈ = ∈-nums n′ F
              (≤-trans n≤hb (≤-trans (m≤m+n hb G)
                 (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl)))
      n′g∈ : (n′ Nat.+ g₂) MinGap.∈l nums F
      n′g∈ = ∈-nums (n′ Nat.+ g₂) F
               (≤-trans (+-mono-≤ n≤hb g≤G)
                  (subst ( λ z → hb Nat.+ G Nat.≤ z ) FG ≤-refl))
      eqL₂ : wlen {m} ys Nat.+ ( lenU {X} y Nat.+ lenU {s} v₂ )
           ≡ ( lenU {X} y Nat.+ lenU {s} v₂ ) Nat.+ wlen {m} ys
      eqL₂ = +-comm (wlen {m} ys) ( lenU {X} y Nat.+ lenU {s} v₂ )
      eqR₂ : wlen {m} ys
              Nat.+ ( ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂ )
             ≡ ( lenU {X} x Nat.+ lenU {s} u₂ )
                 Nat.+ ( wlen {m} ys Nat.+ g₂ )
      eqR₂ = sym
                 (trans (sym (+-assoc ( lenU {X} x Nat.+ lenU {s} u₂ )
                            (wlen {m} ys) g₂))
                    (trans (cong ( λ z → z Nat.+ g₂ )
                             (+-comm ( lenU {X} x Nat.+ lenU {s} u₂ )
                                (wlen {m} ys)))
                           (+-assoc (wlen {m} ys)
                              ( lenU {X} x Nat.+ lenU {s} u₂ ) g₂)))
      core₂ : lenU {X} y Nat.+ lenU {s} v₂
            Nat.≤ ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂
      core₂ = +-cancelˡ-≤ (wlen {m} ys)
                ( lenU {X} y Nat.+ lenU {s} v₂ )
                ( ( lenU {X} x Nat.+ lenU {s} u₂ ) Nat.+ g₂ )
                (subst₂ ( λ P Q → P Nat.≤ Q )
                   (sym eqL₂)
                   (trans (cong ( λ z → ( lenU {X} x Nat.+ lenU {s} u₂ )
                                          Nat.+ z )
                              (sym eqW₂))
                          (sym eqR₂))
                   assoc₂)
      nf₂ : ( n : ℕ )
        → lenU {X} y Nat.+ (n Nat.+ lenU {s} v₂)
          Nat.≤ lenU {X} x Nat.+ ((n Nat.+ g₂) Nat.+ lenU {s} u₂)
      nf₂ n
        = subst₂ ( λ P Q → P Nat.≤ Q )
            (trans (+-assoc (lenU {X} y) (lenU {s} v₂) n)
               (cong ( lenU {X} y Nat.+_ )
                  (+-comm (lenU {s} v₂) n)))
            (eqA (lenU {X} x) (lenU {s} u₂) g₂ n)
            (+-monoˡ-≤ n core₂)
      adP₂ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₂) )
        → lenU {X} y Nat.+ (wlen {m} (fw n)
                            Nat.+ lenU {s} (tl (lenU {s} v₂)))
          Nat.≤ lenU {X} x Nat.+ (wlen {m} (fw (n Nat.+ g₂))
                                  Nat.+ lenU {s} (tl (lenU {s} u₂)))
      adP₂ n p q
        = subst₂ ( λ P Q → lenU {X} y Nat.+ P Nat.≤ lenU {X} x Nat.+ Q )
            (sym (cong₂ ( Nat._+_ ) (fw-lt n p)
                            (tl-eq (lenU {s} v₂) v₂ refl)))
            (sym (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₂) q)
                            (tl-eq (lenU {s} u₂) u₂ refl)))
            (nf₂ n)
      valP₂ : ( n : ℕ ) → ( p : Sem (lenSL ★) n )
        → ( q : Sem (lenSL ★) (n Nat.+ g₂) )
        → recA-val (recP2 x y (n Nat.+ g₂) n u₂ v₂)
            ≡ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
      valP₂ n p q
        = trans (trans
              (cong₂ ( Nat._∸_ )
                (cong ( lenU {X} x Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt (n Nat.+ g₂) q)
                     (tl-eq (lenU {s} u₂) u₂ refl)))
                (cong ( lenU {X} y Nat.+_ )
                  (cong₂ ( Nat._+_ ) (fw-lt n p)
                     (tl-eq (lenU {s} v₂) v₂ refl))))
              (valS2 (lenU {X} x) (lenU {X} y) (lenU {s} u₂)
                 (lenU {s} v₂) g₂ n))
            (sym eqT₂)

    -- the pair-set family: a spine pair (x, y) with an INDEPENDENT
    --   forest pair, against the pair's own right lengths; the split
    --   on which forest is the larger one lives in `famP₁`/`famP₂`.
    famP : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dX : X ⊢ x >ᵍ y )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famP x y xs ys u₂ v₂ dX leN with wlen {m} xs Nat.≤? wlen {m} ys
    ...   | yes x≤y = famP₁ x y xs ys u₂ v₂ dX leN x≤y
    ...   | no ¬x≤y = famP₂ x y xs ys u₂ v₂ dX leN (≰⇒> ¬x≤y)

    -- the seq₁-at-the-spine split: seq₁ is the PAIR-SET family
    --   (`famP`), seq₂ carries the star pair and collapses
    --   (`★-der-diff`) to ONE forest — §6.2-ter's `famA` shape.
    famA : ( x y : U X ) → ( xs ys : List ( U m ) ) → ( u₂ v₂ : U s )
      → ( dR : X★ ⊢ PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)
                 >ᵍ PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys) )
      → ( leN : ( lenU {X} y Nat.+ (wlen {m} ys Nat.+ lenU {s} v₂) )
              Nat.≤ ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) ) )
      → numG wg Nat.≤ ( ( lenU {X} x Nat.+ (wlen {m} xs Nat.+ lenU {s} u₂) )
                      Nat.∸ ( lenU {X} y Nat.+ (wlen {m} ys
                           Nat.+ lenU {s} v₂) ) )
    famA x y xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₁ {X} {★} {loc₃} {x} {y}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} dX))
        leN
      = famP x y xs ys u₂ v₂ dX leN
    famA x x′ xs ys u₂ v₂
        (GreedyOrder.sub (GreedyOrder.seq₂ {X} {★} {loc₃} {x} {x′}
            {ListU {m} {nε} {loc₂} xs} {ListU {m} {nε} {loc₂} ys} eq sp))
        leN
      with ★-der-diff {m} {nε} {loc₂} ¬rp xs ys sp
    ...   | ( w , ( ts , eqd ) )
        = famA-core x x′ xs ys u₂ v₂ w ts (cong (lenU {X}) eq) eqd
            (≤-trans (m≤m+n (wlen {m} ys) b₀)
               (★-min-bound {m} {nε} {loc₂} mb ¬rp xs ys sp))
            leN

    -- the seq₂ inversion at the top node (MinGap `inv-NRP-●ˢ`), the
    --   pair's own length field read through the embedding equations —
    --   §6.2-ter verbatim.
    inv2 : ( e e′ : U X★ ) → ( u₂ v₂ : U s )
      → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
      → ( le : length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e′ v₂)))
               Nat.≤
               length (proj₁ (flat {node}
                    (PairU {X★} {s} {loc} e u₂))) )
      → Σ[ q₂ ∈ NRP s ]
          ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
          Nat.≤ gapP node ( PairU {X★} {s} {loc} e u₂
                          , PairU {X★} {s} {loc} e′ v₂ ) )
    inv2 e e′ u₂ v₂ d₂ eq le
      = inv-NRP-●ˢ {l = X★} {s} {loc} {e} {e′} {u₂} {v₂}
          (subst₂ _≤_
             (flat-PairU-len {X★} {s} {loc} {e′} {v₂})
             (flat-PairU-len {X★} {s} {loc} {e} {u₂}) le)
          eq d₂

    -- the split of a node pair is on the DERIVATION: seq₁ at the top
    --   hands the pair to `famA` (which splits at the spine), seq₂ is
    --   the right factor's own pair (its winner, or a contradiction at
    --   `inj₂ ¬rs`) — as §6.2-ter.
    min-q : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-q ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {X★} {s} {loc}
                {PairU {X} {★} {loc₃} x (ListU {m} {nε} {loc₂} xs)}
                {PairU {X} {★} {loc₃} y (ListU {m} {nε} {loc₂} ys)}
                {u₂} {v₂} dR)
              | _
              = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
                  (trans (sym (+-assoc (lenU {X} x) (wlen {m} xs)
                              (lenU {s} u₂)))
                     (sym (len-sp xs x u₂)))
                  (trans (sym (+-assoc (lenU {X} y) (wlen {m} ys)
                              (lenU {s} v₂)))
                     (sym (len-sp ys y v₂)))
                  (ineqA eq-c
                    (famA x y xs ys u₂ v₂ dR
                      (subst₂ _≤_
                         (trans (len-sp ys y v₂)
                            (+-assoc (lenU {X} y) (wlen {m} ys)
                               (lenU {s} v₂)))
                         (trans (len-sp xs x u₂)
                            (+-assoc (lenU {X} x) (wlen {m} xs)
                               (lenU {s} u₂)))
                         le)))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₁ pS
              = ineqA eq-c
                  (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                              f₂c (liftC-●ʳ pS) refl)
                     (≤-trans (proj₂ pS (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
                        (proj₂ (inv2 e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {X★} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
              | inj₂ ¬rs
              = ⊥-elim (¬rs (proj₁ (inv2 e e′ u₂ v₂ d₂ eq le)))
  build (none noq) = ⊥-elim (noq seedR seed∈ seed-adm)

-- the §6.2-quater rule READY FOR THE DISPATCH: the left is matched
--   against the TRAILING-STAR shape; the star body's pair-freeness
--   and the spine's star-freeness are decided on the spot, and the
--   spine is required to HAVE an ordered pair — the PAIR-FREE spine
--   is §6.2-ter, which the dispatch runs FIRST.
-- Used by: ●-goM-r0.
●-min-★spine-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★spine-go {s} {loc} ( X ● ( m * nε ` loc₂ ) ` loc₃ ) ks
    with rp? m | sf? X | rp? X
...   | no ¬rp | yes sfX | yes rpX
        = ●-min-★spine X sfX m nε loc₂ loc₃ loc ¬rp s ks
...   | _      | _       | _       = nothing
●-min-★spine-go {s} {loc} l ks = nothing

-- ===== RE-ASSOCIATION of a left-nested `●` spine (§6.2-quinquies) =====

-- The record-scan engines read the left factor by SHAPE, and the
-- shapes they cover stop at ONE padding factor. A spine `((x ● y) ● z)`
-- is however the same regex as `(x ● (y ● z))` up to PARENTHESES: the
-- tree maps `rn3`/`ln3` are a length-preserving bijection (the flat
-- word is unchanged: `flat-PairU-len` + `+-assoc`) and an order
-- isomorphism (three constructor cases each way — the case split of
-- ExtendedOrder's `inv-assoc->`, copied locally through the qualified
-- constructors). An MGP record computed at the RIGHT-nested form —
-- where the left is a BARE star over a bigger right factor, exactly
-- §6.2 — therefore transfers back to the left-nested form, and
-- iterating the step covers ANY number of padding factors.
rn3 : ∀ { x y z loc₁ loc₂ }
  → U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) → U ( x ● ( y ● z ` loc₂ ) ` loc₁ )
rn3 (PairU (PairU u₁ u₂) u₃) = PairU u₁ (PairU u₂ u₃)

-- the inverse direction (PDInstance's `inv-assoc`, local copy)
ln3 : ∀ { x y z loc₁ loc₂ }
  → U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) → U ( ( x ● y ` loc₁ ) ● z ` loc₂ )
ln3 (PairU u₁ (PairU u₂ u₃)) = PairU (PairU u₁ u₂) u₃

-- the two maps are inverse, and they preserve the flat word's LENGTH —
--   hence every gap (`gapP` is built from it).
rn3-ln3 : ∀ { x y z loc₁ loc₂ } ( u : U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) )
  → rn3 (ln3 u) ≡ u
rn3-ln3 (PairU u₁ (PairU u₂ u₃)) = refl

rn3-len : ∀ { x y z loc₁ loc₂ }
  → ( u : U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) )
  → length (proj₁ (flat (rn3 u))) ≡ length (proj₁ (flat u))
rn3-len {x} {y} {z} {loc₁} {loc₂} (PairU {l = .( x ● y ` loc₁ )} {z} {loc₂}
    (PairU {x} {y} {loc₁} u₁ u₂) u₃)
  = trans (trans
             (flat-PairU-len {x} {( y ● z ` loc₂ )} {loc₁} {u₁} {(PairU u₂ u₃)})
             (cong (length (proj₁ (flat u₁)) +_)
                   (flat-PairU-len {y} {z} {loc₂} {u₂} {u₃})))
          (trans (sym (+-assoc (length (proj₁ (flat u₁)))
                               (length (proj₁ (flat u₂)))
                               (length (proj₁ (flat u₃)))))
                 (sym (trans
                        (flat-PairU-len {( x ● y ` loc₁ )} {z} {loc₂}
                                        {(PairU u₁ u₂)} {u₃})
                        (cong (_+ length (proj₁ (flat u₃)))
                              (flat-PairU-len {x} {y} {loc₁} {u₁} {u₂})))))

ln3-len : ∀ { x y z loc₁ loc₂ }
  → ( u : U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) )
  → length (proj₁ (flat (ln3 u))) ≡ length (proj₁ (flat u))
ln3-len {x} {y} {z} {loc₁} {loc₂} (PairU {x} {.( y ● z ` loc₂ )} {loc₁}
    u₁ (PairU {y} {z} {loc₂} u₂ u₃))
  = trans (trans
             (flat-PairU-len {( x ● y ` loc₁ )} {z} {loc₂} {(PairU u₁ u₂)}
                             {u₃})
             (cong (_+ length (proj₁ (flat u₃)))
                   (flat-PairU-len {x} {y} {loc₁} {u₁} {u₂})))
          (trans (+-assoc (length (proj₁ (flat u₁))) (length (proj₁ (flat u₂)))
                          (length (proj₁ (flat u₃))))
                 (trans (cong (length (proj₁ (flat u₁)) +_)
                              (sym (flat-PairU-len {y} {z} {loc₂} {u₂} {u₃})))
                        (sym (flat-PairU-len {x} {( y ● z ` loc₂ )} {loc₁}
                                             {u₁} {(PairU u₂ u₃)}))))

-- the order maps: the `seq₁`/`seq₂` case split, both directions.
rn3-> : ∀ { x y z loc₁ loc₂ }
  → { p q : U ( ( x ● y ` loc₁ ) ● z ` loc₂ ) }
  → ( ( x ● y ` loc₁ ) ● z ` loc₂ ) ⊢ p >ᵍ q
  → ( x ● ( y ● z ` loc₂ ) ` loc₁ ) ⊢ rn3 p >ᵍ rn3 q
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
        (GreedyOrder.sub (GreedyOrder.seq₁ {x} {y} {loc₁} {u₁} {w₁}
            {u₂} {w₂} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {x} {( y ● z ` loc₂ )} {loc₁} {u₁}
      {w₁} {PairU u₂ u₃} {PairU w₂ w₃} d)
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
        (GreedyOrder.sub (GreedyOrder.seq₂ {x} {y} {loc₁} {u₁} {w₁}
            {u₂} {w₂} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {x} {y ● z ` loc₂} {loc₁} {u₁} {w₁}
      {PairU u₂ u₃} {PairU w₂ w₃} e
      (GreedyOrder.sub (GreedyOrder.seq₁ {y} {z} {loc₂} {u₂} {w₂}
          {u₃} {w₃} d)))
rn3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU (PairU u₁ u₂) u₃)}
    {q = (PairU (PairU w₁ w₂) w₃)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( x ● y ` loc₁ )} {z} {loc₂}
        {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃} eq d))
  = GreedyOrder.sub (GreedyOrder.seq₂ {x} {y ● z ` loc₂} {loc₁} {u₁} {w₁}
      {PairU u₂ u₃} {PairU w₂ w₃}
      (proj₁ (ParseTree.inv-pairU {l = x} {r = y} {loc = loc₁} u₁ u₂ w₁ w₂ eq))
      (GreedyOrder.sub (GreedyOrder.seq₂ {y} {z} {loc₂} {u₂} {w₂} {u₃} {w₃}
          (proj₂ (ParseTree.inv-pairU {l = x} {r = y} {loc = loc₁}
             u₁ u₂ w₁ w₂ eq))
          d)))

ln3-> : ∀ { x y z loc₁ loc₂ }
  → { p q : U ( x ● ( y ● z ` loc₂ ) ` loc₁ ) }
  → ( x ● ( y ● z ` loc₂ ) ` loc₁ ) ⊢ p >ᵍ q
  → ( ( x ● y ` loc₁ ) ● z ` loc₂ ) ⊢ ln3 p >ᵍ ln3 q
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₁ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} d))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
      (GreedyOrder.sub (GreedyOrder.seq₁ {x} {y} {loc₁} {u₁} {w₁}
          {u₂} {w₂} d)))
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₂ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} e₁
        (GreedyOrder.sub (GreedyOrder.seq₁ {y} {z} {loc₂} {u₂} {w₂}
            {u₃} {w₃} d₂))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃}
      (GreedyOrder.sub (GreedyOrder.seq₂ {x} {y} {loc₁} {u₁} {w₁}
          {u₂} {w₂} e₁ d₂)))
ln3-> {x} {y} {z} {loc₁} {loc₂} {p = (PairU u₁ (PairU u₂ u₃))}
    {q = (PairU w₁ (PairU w₂ w₃))}
    (GreedyOrder.sub (GreedyOrder.seq₂ {x} {.( y ● z ` loc₂ )} {loc₁}
        {u₁} {w₁} {PairU u₂ u₃} {PairU w₂ w₃} e₁
        (GreedyOrder.sub (GreedyOrder.seq₂ {y} {z} {loc₂} {u₂} {w₂}
            {u₃} {w₃} e₂ d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( x ● y ` loc₁ )} {z} {loc₂}
      {PairU u₁ u₂} {PairU w₁ w₂} {u₃} {w₃} (cong₂ PairU e₁ e₂) d)

-- the MGP transport through the bridge: an MGP of the RIGHT-nested
--   node is an MGP of the left-nested one. The witness goes through
--   `ln3->`; minimality reads any left-nested pair back through
--   `rn3->` — and the gap of a pair is INVARIANT across the bridge
--   (`gapP` is built from lengths, `ln3-len`/`rn3-len`).
-- Used by: ●-min-★rn-go.
mgp-inv-assoc : ∀ { x y z loc₁ loc₂ }
  → MGP ( x ● ( y ● z ` loc₂ ) ` loc₁ ) → MGP ( ( x ● y ` loc₁ ) ● z ` loc₂ )
mgp-inv-assoc {x} {y} {z} {loc₁} {loc₂} ( ( u , ( v , ( d , le ) ) ) , min )
  = ( ln3 u , ( ln3 v , ( ln3-> d , le′ ) ) ) , min′
  where
  ln : RE
  ln = ( x ● y ` loc₁ ) ● z ` loc₂
  rn : RE
  rn = x ● ( y ● z ` loc₂ ) ` loc₁
  le′ : length (proj₁ (flat {ln} (ln3 v))) Nat.≤
        length (proj₁ (flat {ln} (ln3 u)))
  le′ = subst₂ _≤_ (sym (ln3-len {x} {y} {z} {loc₁} {loc₂} v))
                   (sym (ln3-len {x} {y} {z} {loc₁} {loc₂} u)) le
  gap≡ : ( a b : U rn ) → gapP ln ( ln3 a , ln3 b ) ≡ gapP rn ( a , b )
  gap≡ a b = cong₂ _∸_ (ln3-len {x} {y} {z} {loc₁} {loc₂} a)
                        (ln3-len {x} {y} {z} {loc₁} {loc₂} b)
  min′ : ( q : NRP ln ) → gapP ln ( ln3 u , ln3 v )
                      Nat.≤ gapP ln ( proj₁ q , proj₁ (proj₂ q) )
  min′ ( a , ( b , ( d₁ , le₁ ) ) )
    = subst₂ _≤_ (sym (gap≡ u v))
        (trans (sym (gap≡ (rn3 a) (rn3 b)))
               (cong₂ ( λ A B → gapP ln ( A , B ) )
                      (ln3-rn3 a) (ln3-rn3 b)))
        (min ( rn3 a , ( rn3 b , ( rn3-> d₁
                , subst₂ _≤_ (sym (rn3-len b)) (sym (rn3-len a)) le₁ ) ) ))
    where
    ln3-rn3 : ( w : U ln ) → ln3 (rn3 w) ≡ w
    ln3-rn3 (PairU (PairU w₁ w₂) w₃) = refl

-- the related-PAIR transport through the bridge (both verdicts of a
--   KGap ride it: the record `mgp-inv-assoc` and the emptiness below).
-- Used by: ●-min-★rn-go.
rn3-NRP : ∀ { x y z loc₁ loc₂ }
  → NRP ( ( x ● y ` loc₁ ) ● z ` loc₂ ) → NRP ( x ● ( y ● z ` loc₂ ) ` loc₁ )
rn3-NRP ( u , ( v , ( d , le ) ) )
  = rn3 u , ( rn3 v , ( rn3-> d , subst₂ _≤_ (sym (rn3-len v))
                                                 (sym (rn3-len u)) le ) )

-- ===== RIGHT-DISTRIBUTION of a `+` far left over the right factor (§6.2-sexies) =====

-- The §6.2-quinquies BRIDGE peels `●` factors; the shape it leaves is
-- a far left that is itself a `+`, ` ( a + b ` loc₁ ) ` — none of the
-- scans reads that shape. But the two regexes
--     ( ( a + b ` loc₁ ) ● s ` loc₂ )   and
--     ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅
-- have the same trees up to a PATH RELABELING: `PairU (LeftU u) w`
-- maps to `LeftU (PairU u w)` and `PairU (RightU v) w` to
-- `RightU (PairU v w)` — `rdist`, inverted by `ldist`, a constructor
-- bijection, and the flat word's LENGTH is unchanged (the three
-- StarBound length lemmas, no `+-assoc` needed: the concatenation
-- bracketing does not move). The ORDER is preserved in both
-- directions by the mirrored case split (`seq₁` over `choice-ll`/
-- `choice-lr`/`choice-rr`, and the two `seq₂` cases through
-- `inv-leftU`/`inv-rightU`; the `RightU`/`LeftU` cross is RELATED at
-- NEITHER node to begin with — `no-ᵍ-+RL`), so the PAIR SETS are
-- isomorphic and a status of the DISTRIBUTED node — computed by the
-- `+` dispatch itself (`+-goM`, the proven window fold over the two
-- branch statuses) — is a status of the original node
-- (`mgp-ldist` carries a record back, `rdist-NRP` carries a pair
-- across for the emptiness verdict).
rdist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → U ( ( a + b ` loc₁ ) ● s ` loc₂ )
  → U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
rdist (PairU (LeftU u) w) = LeftU (PairU u w)
rdist (PairU (RightU v) w) = RightU (PairU v w)

ldist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
  → U ( ( a + b ` loc₁ ) ● s ` loc₂ )
ldist (LeftU (PairU u w)) = PairU (LeftU u) w
ldist (RightU (PairU v w)) = PairU (RightU v) w

ldist-rdist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) )
  → ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
      (rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} u) ≡ u
ldist-rdist (PairU (LeftU u) w) = refl
ldist-rdist (PairU (RightU v) w) = refl

-- the length congruences (every gap, and every `NRP` bound, rides them)
rdist-len : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) )
  → length (proj₁ (flat (rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                     {loc₅} u)))
      ≡ length (proj₁ (flat u))
rdist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (PairU {l = .( a + b ` loc₁ )} {s} {loc₂} (LeftU {a} {b} {loc₁} u) w)
  = trans (flat-LeftU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )} {loc₅}
            {(PairU u w)})
          (trans (flat-PairU-len {a} {s} {loc₃} {u} {w})
                 (sym (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂}
                                         {(LeftU u)} {w})
                             (cong (_+ length (proj₁ (flat w)))
                                   (flat-LeftU-len {a} {b} {loc₁} {u})))))
rdist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (PairU {l = .( a + b ` loc₁ )} {s} {loc₂} (RightU {a} {b} {loc₁} v) w)
  = trans (flat-RightU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )} {loc₅}
            {(PairU v w)})
          (trans (flat-PairU-len {b} {s} {loc₄} {v} {w})
                 (sym (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂}
                                         {(RightU v)} {w})
                             (cong (_+ length (proj₁ (flat w)))
                                   (flat-RightU-len {a} {b} {loc₁} {v})))))

ldist-len : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → ( u : U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) )
  → length (proj₁ (flat (ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                     {loc₅} u)))
      ≡ length (proj₁ (flat u))
ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (LeftU {l = .( a ● s ` loc₃ )} {r = .( b ● s ` loc₄ )} {loc₅}
      (PairU {a} {s} {loc₃} u w))
  = trans (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂} {(LeftU u)} {w})
                 (cong (_+ length (proj₁ (flat w)))
                       (flat-LeftU-len {a} {b} {loc₁} {u})))
          (sym (trans (flat-LeftU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
                                {loc₅} {(PairU u w)})
                      (flat-PairU-len {a} {s} {loc₃} {u} {w})))
ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    (RightU {l = .( a ● s ` loc₃ )} {r = .( b ● s ` loc₄ )} {loc₅}
      (PairU {b} {s} {loc₄} v w))
  = trans (trans (flat-PairU-len {( a + b ` loc₁ )} {s} {loc₂} {(RightU v)} {w})
                 (cong (_+ length (proj₁ (flat w)))
                       (flat-RightU-len {a} {b} {loc₁} {v})))
          (sym (trans (flat-RightU-len {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
                                {loc₅} {(PairU v w)})
                      (flat-PairU-len {b} {s} {loc₄} {v} {w})))

-- the order maps: `seq₁` over the three reachable choice rules, and
--   the two `seq₂` cases (the equal left trees read by
--   `inv-leftU`/`inv-rightU`); five clauses each way, the
--   `RightU`/`LeftU` cross deriving at NEITHER node (`no-ᵍ-+RL`).
rdist-> : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → { p q : U ( ( a + b ` loc₁ ) ● s ` loc₂ ) }
  → ( ( a + b ` loc₁ ) ● s ` loc₂ ) ⊢ p >ᵍ q
  → ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) ⊢ rdist p >ᵍ rdist q
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (LeftU u₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {LeftU u₁} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-ll {a} {b} {loc₁} {u} {u₁} d))))
  = GreedyOrder.sub (GreedyOrder.choice-ll {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU u₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₁ {a} {s} {loc₃} {u} {u₁} {w} {w₁} d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (RightU v) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {RightU v} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₁} {u} {v}))))
  = GreedyOrder.sub (GreedyOrder.choice-lr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU v w₁})
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (RightU v) w)} {q = (PairU (RightU v₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₁ {.( a + b ` loc₁ )} {s} {loc₂}
        {RightU v} {RightU v₁} {w} {w₁}
        (GreedyOrder.sub (GreedyOrder.choice-rr {a} {b} {loc₁} {v} {v₁} d))))
  = GreedyOrder.sub (GreedyOrder.choice-rr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU v w} {PairU v₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₁ {b} {s} {loc₄} {v} {v₁} {w} {w₁} d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (LeftU u) w)} {q = (PairU (LeftU u₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( a + b ` loc₁ )} {s} {loc₂}
        {LeftU u} {LeftU u₁} {w} {w₁} eq d))
  = GreedyOrder.sub (GreedyOrder.choice-ll {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU u w} {PairU u₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₂ {a} {s} {loc₃} {u} {u₁} {w} {w₁}
          (ParseTree.inv-leftU {a} {b} {loc₁} u u₁ eq) d)))
rdist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (PairU (RightU v) w)} {q = (PairU (RightU v₁) w₁)}
    (GreedyOrder.sub (GreedyOrder.seq₂ {.( a + b ` loc₁ )} {s} {loc₂}
        {RightU v} {RightU v₁} {w} {w₁} eq d))
  = GreedyOrder.sub (GreedyOrder.choice-rr {( a ● s ` loc₃ )} {( b ● s ` loc₄ )}
      {loc₅} {PairU v w} {PairU v₁ w₁}
      (GreedyOrder.sub (GreedyOrder.seq₂ {b} {s} {loc₄} {v} {v₁} {w} {w₁}
          (ParseTree.inv-rightU {a} {b} {loc₁} v v₁ eq) d)))

ldist-> : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → { p q : U ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) }
  → ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ ) ⊢ p >ᵍ q
  → ( ( a + b ` loc₁ ) ● s ` loc₂ ) ⊢ ldist p >ᵍ ldist q
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (LeftU (PairU u₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-ll {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU u₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₁ {a} {s} {loc₃} {u} {u₁} {w} {w₁} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {LeftU u₁} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-ll {a} {b} {loc₁} {u} {u₁} d)))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (LeftU (PairU u₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-ll {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU u₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₂ {a} {s} {loc₃} {u} {u₁} {w} {w₁} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {LeftU u₁} {w} {w₁} (cong LeftU e) d)
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (LeftU (PairU u w))} {q = (RightU (PairU v w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-lr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU u w} {PairU v w₁}))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {LeftU u} {RightU v} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₁} {u} {v})))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (RightU (PairU v w))} {q = (RightU (PairU v₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-rr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU v w} {PairU v₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₁ {b} {s} {loc₄} {v} {v₁} {w} {w₁} d))))
  = GreedyOrder.sub (GreedyOrder.seq₁ {( a + b ` loc₁ )} {s} {loc₂}
      {RightU v} {RightU v₁} {w} {w₁}
      (GreedyOrder.sub (GreedyOrder.choice-rr {a} {b} {loc₁} {v} {v₁} d)))
ldist-> {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅} {p = (RightU (PairU v w))} {q = (RightU (PairU v₁ w₁))}
    (GreedyOrder.sub (GreedyOrder.choice-rr {.( a ● s ` loc₃ )}
        {.( b ● s ` loc₄ )} {loc₅} {PairU v w} {PairU v₁ w₁}
        (GreedyOrder.sub (GreedyOrder.seq₂ {b} {s} {loc₄} {v} {v₁} {w} {w₁} e d))))
  = GreedyOrder.sub (GreedyOrder.seq₂ {( a + b ` loc₁ )} {s} {loc₂}
      {RightU v} {RightU v₁} {w} {w₁} (cong RightU e) d)

-- the related-PAIR transport across the bridge (the emptiness verdict
--   reads it: a pair at the ORIGINAL node is a pair at the distributed
--   one). Used by: ●-min-★rn-go.
rdist-NRP : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → NRP ( ( a + b ` loc₁ ) ● s ` loc₂ )
  → NRP ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
rdist-NRP ( u , ( v , ( d , le ) ) )
  = rdist u , ( rdist v , ( rdist-> d
      , subst₂ _≤_ (sym (rdist-len v)) (sym (rdist-len u)) le ) )

-- the MGP transport back: a record of the DISTRIBUTED node is a
--   record of the original one — witness through `ldist->`, minimality
--   reads any original pair forward through `rdist-NRP`, gaps
--   invariant by `ldist-len`.
-- Used by: ●-min-★rn-go.
mgp-ldist : ∀ { a b s loc₁ loc₂ loc₃ loc₄ loc₅ }
  → MGP ( ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅ )
  → MGP ( ( a + b ` loc₁ ) ● s ` loc₂ )
mgp-ldist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    ( ( u , ( v , ( d , le ) ) ) , min )
  = ( ldist u , ( ldist v , ( ldist-> d , le′ ) ) ) , min′
  where
  or : RE
  or = ( a + b ` loc₁ ) ● s ` loc₂
  ds : RE
  ds = ( a ● s ` loc₃ ) + ( b ● s ` loc₄ ) ` loc₅
  le′ : length (proj₁ (flat {or} (ldist v))) Nat.≤
        length (proj₁ (flat {or} (ldist u)))
  le′ = subst₂ _≤_ (sym (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} v))
                   (sym (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} u)) le
  gap≡ : ( x y : U ds ) → gapP or ( ldist x , ldist y ) ≡ gapP ds ( x , y )
  gap≡ x y = cong₂ _∸_ (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} x)
                        (ldist-len {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} y)
  min′ : ( q : NRP or ) → gapP or ( ldist u , ldist v )
                      Nat.≤ gapP or ( proj₁ q , proj₁ (proj₂ q) )
  min′ ( x , ( y , ( d₁ , le₁ ) ) )
    = subst₂ _≤_ (sym (gap≡ u v))
        (trans (sym (gap≡ (rdist x) (rdist y)))
               (cong₂ ( λ A B → gapP or ( A , B ) )
                      (ldist-rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} x)
                      (ldist-rdist {a} {b} {s} {loc₁} {loc₂} {loc₃} {loc₄}
                        {loc₅} y)))
        (min ( rdist-NRP ( x , ( y , ( d₁ , le₁ ) ) ) ))

-- ===== POSITIVE MINIMUM at ● over a STAR-FREE left: the PAIR SET (§6.3) =====

-- §6.2 gets away with a scan over LENGTHS because the bare star's
-- pair set collapses into forest weights. The honest item-1(b) object
-- is the PAIR SET of the left factor — the pairs (u, v) with a
-- derivation. For a STAR-FREE left that set is completely enumerable
-- (`allTrees` lists every tree of `l`, `dec-ᵍ` decides every pair) and
-- the pool needs no inversion at all:
--     records = (pairs of left trees) × (right trees at 0..B)
--     value   = (|u| + |x|) ∸ (|v| + |y|)
-- every ADMISSIBLE record being an ordered pair of the node (`seq₁`
-- places no condition on the right trees, and admissibility is exactly
-- the pair's own length field). The seq₂ family is bounded by the
-- right's KNOWN status exactly as in §6.2, every node derivation is
-- one of the two, so the record minimum folded with that bound IS the
-- node minimum.
-- The right factor is UNBOUNDED here: with a star-free left and a
-- bounded right the whole node is star-free, and the §5 enumeration
-- already answers it. An unbounded factor has no finite tree list, so
-- the scan bound comes from its LENGTH DESCRIPTION instead. Over a
-- PUMP side (period p, head bound hb — `Sem-side`), a pair of right
-- trees at DIFFERENCE c descends by `dist-ub` to a pair at the SAME
-- difference whose SMALLER value is at most hb, and that difference is
-- bounded by the left's `maxLen` through the pair's own
-- admissibility. Hence
--     B = hb + p · (suc (maxLen l))
-- loses no gap. A LENGTH-ORDERED left pair (|v| ≤ |u|): its right
-- trees sit at (a, b) with a ≤ b and are matched EXACTLY (same gap) by
-- the descended record (x ≤ hb, x + c); with a > b its gap is at least
-- the left pair's own, which the same left pair at EQUAL right padding
-- realises. A DEFICIT pair (|v| = |u| + suc δ) can only be padded
-- TOWARD the deficit: its right trees sit at (a + e, a) with
-- e ≥ suc δ, and its gap is `e ∸ suc δ` — independent of WHERE the
-- pair sits. Either the descended pair is inside the scan range and the
-- record again reproduces the gap exactly, or e is above the range, and
-- then it is above the distance `p · suc δ` that `Semilinear` `dist-ge`
-- realizes at the head bound for this very pair — an admissible record
-- whose value is smaller. The scan bound covers that distance, and no
-- KNOWN status for the LEFT is needed: the seed is built from the
-- `rp?` witness itself.
-- SCOPE: a star-free left and ANY of its ordered pairs — the
-- length-ordered ones (|v| ≤ |u|) and the DEFICIT ones (|v| > |u|, a
-- shape no other ● rule reaches: a deficit pair is no pair of the LEFT
-- at all, so the left's own status says nothing about it); a right
-- whose side is a PUMP, or a MIXED UNION — ONE pumped branch beside
-- one bounded one, or NESTED along the `+` spine with one pumped LEAF
-- and every other branch bounded (the union clause: `Sem-side` merges
-- two pumps into one pump and two bounds into one bound, so a nested
-- union of computable branches is one of PUMP, BOUND, MIXED, a
-- single-pumped-leaf `sdd-sum` of that shape — which runs the same
-- search at the LARGER bound through `●-min-pair-∪` below — or a
-- `sdd-sum` with TWO pumped leaves, which never needs a scan: both
-- halves of its top union are stars with an ε-tree, the right's own
-- status is 0 (`mgp-+-0`) and the zero rule `mgp-●-0ʳ` settles the
-- node first — §7 `mgap-●-mix₅`); and a KNOWN status for the
-- right factor. A
-- star-shaped left has no pair decision at all (`dec-ᵍ` needs the
-- star-free proof).

-- helper: the TWO shapes an ordered pair of the left factor can have,
--   read off the pair's own lengths (both are computed numbers): the
--   LENGTH-ORDERED case is the comparison itself, the DEFICIT case
--   states how much MORE its second tree measures.
-- Used by: ●-min-pair (the seed and the seq₁ family).
prk : ( l : RE ) → ( u v : U l )
    → ( lenU {l} v Nat.≤ lenU {l} u )
      ⊎ ( Σ[ δ ∈ ℕ ] ( lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) )
prk l u v with lenU {l} v Nat.≤? lenU {l} u
...   | yes le = inj₁ le
...   | no ¬le
    = inj₂ ( ( lenU {l} v Nat.∸ suc (lenU {l} u) )
           , trans (sym (m+[n∸m]≡n (≰⇒> ¬le)))
               (sym (+-suc (lenU {l} u)
                   ( lenU {l} v Nat.∸ suc (lenU {l} u) ))) )

-- Purpose: the PUMP data of a side description (period, its closure,
--   head bound), if it has one: a bounded or MIXED-UNION side has no
--   such descent bound.
-- Used by: ●-min-pair.
pmp-side : ( A : SL ) → ( sd : Side A )
  → Maybe ( Σ[ p ∈ ℕ ] Σ[ hb ∈ ℕ ] ( zero < p × Closed A p
                                  × head-bdd A p hb ) )
pmp-side A (sdd-bdd _ _)                 = nothing
pmp-side A (sdd-sum _ _ _ _)             = nothing
pmp-side A (sdd-cat _ _ _ _)             = nothing
pmp-side A (sdd-pmp p ( p+ , cl ) hb hA) = just ( p , ( hb , ( p+ , ( cl , hA ) ) ) )

-- helper: the BOUNDED side data of a side description: a computed upper
--   bound on every realised length, if it has one. The `sdd-cat` arm
--   declines: the component bounds would add, but no instance needs
--   that sum yet, so it stays unimplemented (§8 audit).
-- Used by: mix-side, mix-∪.
bnd-side : ( A : SL ) → ( sd : Side A )
  → Maybe ( Σ[ u ∈ ℕ ] ( ( n : ℕ ) → Sem A n → n Nat.≤ u ) )
bnd-side A (sdd-bdd u b)     = just ( u , b )
bnd-side A (sdd-pmp _ _ _ _) = nothing
bnd-side A (sdd-sum _ _ _ _) = nothing
bnd-side A (sdd-cat _ _ _ _) = nothing

-- the same on a MAYBE side (the `Sem-side` result).
-- Used by: mix-∪.
bnd? : ( A : SL ) → ( sd : Maybe ( Side A ) )
  → Maybe ( Σ[ u ∈ ℕ ] ( ( n : ℕ ) → Sem A n → n Nat.≤ u ) )
bnd? A (just sd) = bnd-side A sd
bnd? A nothing   = nothing

-- the PUMP data of a description, the shape `pmp-side` computes.
-- Used by: mix-side, mix-union?, ●-min-pair-∪.
PMPD : SL → Set
PMPD A = Σ[ p ∈ ℕ ] Σ[ hb ∈ ℕ ] ( zero < p × Closed A p × head-bdd A p hb )

-- Purpose: the DATA of a MIXED UNION side: one branch PUMPED (its
--   description with period, closure and head bound), the other branch
--   bounded (every realised length at most `ub`). `Sem-side` merges two
--   pumped branches into ONE pump and two bounds into ONE bound, so a
--   mixed union side (`sdd-sum` from two computable sides) is exactly
--   this shape. The `mi-pb`/`mi-bp` injection marks which branch is
--   pumped.
-- Used by: mix-side, mix-union? (the flat case).
data MixD : ( A₁ A₂ : SL ) → Set where
  mi-pb : ∀ { A₁ A₂ } → ( pd : PMPD A₁ ) → ( ub : ℕ )
    → ( ( n : ℕ ) → Sem A₂ n → n Nat.≤ ub ) → MixD A₁ A₂
  mi-bp : ∀ { A₁ A₂ } → ( ub : ℕ )
    → ( ( n : ℕ ) → Sem A₁ n → n Nat.≤ ub ) → ( pd : PMPD A₂ )
    → MixD A₁ A₂

-- the MIXED-side decision on two computed sides (pumped + bounded,
--   either way round); nothing for two bounds, two pumps (merged
--   already by `Sem-side`) or a side that is itself a union.
-- Used by: mix-union? (the flat case).
mix2 : ( A₁ A₂ : SL ) → ( sd₁ : Side A₁ ) → ( sd₂ : Side A₂ )
     → Maybe ( MixD A₁ A₂ )
mix2 A₁ A₂ sd₁ sd₂ with pmp-side A₁ sd₁ | pmp-side A₂ sd₂
                     | bnd-side A₁ sd₁ | bnd-side A₂ sd₂
...   | just pd₁ | nothing | _       | just ( ub , b ) = just ( mi-pb pd₁ ub b )
...   | nothing  | just pd₂ | just ( ub , b ) | _      = just ( mi-bp ub b pd₂ )
...   | _ | _ | _ | _ = nothing

mix-side : ( A₁ A₂ : SL ) → ( sd₁ : Maybe ( Side A₁ ) )
         → ( sd₂ : Maybe ( Side A₂ ) ) → Maybe ( MixD A₁ A₂ )
mix-side A₁ A₂ (just sd₁) (just sd₂) = mix2 A₁ A₂ sd₁ sd₂
mix-side A₁ A₂ nothing    _         = nothing
mix-side A₁ A₂ _          nothing   = nothing

-- Purpose: a BRANCH VIEW of the membership of a union right factor:
--   which branch a realised length comes from (`brk`), and the reading
--   of a branch member back as a member of the whole (`useA`, `useB`)
--   — the trees `atT` are built from those. `brk∪`/`brk∪swap` are the
--   two flat orientations, `nest∪ˡ`/`nest∪ʳ` below glue a branch's
--   view into the larger union.
-- Used by: ●-min-pair-∪ (its branch parameter), mix-union?.
record SplitOf ( s : RE ) : Set₁ where
  field
    A    : SL
    B    : SL
    brk  : ( n : ℕ ) → Sem (lenSL s) n → Sem A n ⊎ Sem B n
    useA : ( n : ℕ ) → Sem A n → Sem (lenSL s) n
    useB : ( n : ℕ ) → Sem B n → Sem (lenSL s) n

brk∪ : ( s₁ s₂ : RE ) → ( loc : ℕ ) → SplitOf ( s₁ + s₂ ` loc )
brk∪ s₁ s₂ loc = record
  { A    = lenSL s₁
  ; B    = lenSL s₂
  ; brk  = λ { n (inj₁ m) → inj₁ m ; n (inj₂ m) → inj₂ m }
  ; useA = λ n m → inj₁ m
  ; useB = λ n m → inj₂ m }

brk∪swap : ( s₁ s₂ : RE ) → ( loc : ℕ ) → SplitOf ( s₁ + s₂ ` loc )
brk∪swap s₁ s₂ loc = record
  { A    = lenSL s₂
  ; B    = lenSL s₁
  ; brk  = λ { n (inj₁ m) → inj₂ m ; n (inj₂ m) → inj₁ m }
  ; useA = λ n m → inj₂ m
  ; useB = λ n m → inj₁ m }

-- the NESTED branch view: given a view of the LEFT (resp. RIGHT)
--   branch of a union, the view of the WHOLE with the SAME pumped
--   branch and the whole complement — the other branch plus the inner
--   bounded one. `brk` composes the inner case split with the
--   injection.
-- Used by: mix-union?.
brk-∪ˡ : ( t s₂ : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → ( n : ℕ ) → Sem (lenSL ( t + s₂ ` loc )) n
  → Sem (SplitOf.A tv) n ⊎ Sem (SplitOf.B tv ∪ lenSL s₂) n
brk-∪ˡ t s₂ loc tv n (inj₁ m) with SplitOf.brk tv n m
... | inj₁ a = inj₁ a
... | inj₂ b = inj₂ (inj₁ b)
brk-∪ˡ t s₂ loc tv n (inj₂ m) = inj₂ (inj₂ m)

brk-∪ʳ : ( s₁ t : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → ( n : ℕ ) → Sem (lenSL ( s₁ + t ` loc )) n
  → Sem (SplitOf.A tv) n ⊎ Sem (lenSL s₁ ∪ SplitOf.B tv) n
brk-∪ʳ s₁ t loc tv n (inj₁ m) = inj₂ (inj₁ m)
brk-∪ʳ s₁ t loc tv n (inj₂ m) with SplitOf.brk tv n m
... | inj₁ a = inj₁ a
... | inj₂ b = inj₂ (inj₂ b)

nest∪ˡ : ( t s₂ : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → SplitOf ( t + s₂ ` loc )
nest∪ˡ t s₂ loc tv = record
  { A    = SplitOf.A tv
  ; B    = SplitOf.B tv ∪ lenSL s₂
  ; brk  = brk-∪ˡ t s₂ loc tv
  ; useA = λ n a → inj₁ (SplitOf.useA tv n a)
  ; useB = λ { n (inj₁ b) → inj₁ (SplitOf.useB tv n b)
            ; n (inj₂ m) → inj₂ m } }

nest∪ʳ : ( s₁ t : RE ) → ( loc : ℕ ) → ( tv : SplitOf t )
  → SplitOf ( s₁ + t ` loc )
nest∪ʳ s₁ t loc tv = record
  { A    = SplitOf.A tv
  ; B    = lenSL s₁ ∪ SplitOf.B tv
  ; brk  = brk-∪ʳ s₁ t loc tv
  ; useA = λ n a → inj₂ (SplitOf.useA tv n a)
  ; useB = λ { n (inj₁ m) → inj₁ m
            ; n (inj₂ b) → inj₂ (SplitOf.useB tv n b) } }

-- Purpose: the PUMP-BOUNDED view of a (possibly NESTED) union: ONE
--   leaf branch PUMPED (its pump data) with every OTHER branch
--   BOUNDED (a common bound on the complement `SplitOf.B`). `Sem-side`
--   merges two bounds and two pumps at a node whose two sides merge,
--   so a side that is a `sdd-sum` of computable branches and is
--   neither ONE pump nor ONE bound has exactly this shape: exactly one
--   pumped leaf. `MixD` is the flat case; `mix-union?` walks the `+`
--   spine and glues the nested views with `nest∪ˡ`/`nest∪ʳ`.
-- Used by: mix-union?, ●-min-pair-∪?.
data MixN : ( s : RE ) → Set₁ where
  mn : ∀ { s : RE } → ( sp : SplitOf s ) → ( pd : PMPD (SplitOf.A sp) )
    → ( ub : ℕ ) → ( ( n : ℕ ) → Sem (SplitOf.B sp) n → n Nat.≤ ub )
    → MixN s

-- the pump-bounded decision along the `+` spine: the FLAT mixed shape
--   (`mix-side` of the two branch sides) or ONE side NESTED
--   (`mix-union?` of that branch) beside the other side BOUNDED
--   (`bnd?`) — the views glue along the spine, the bounds merge by
--   `⊔`. A nested branch that is not mixed is bounded already
--   (`Sem-side` merged its bounded branches into one bound); any
--   other regex shape has none.
-- Used by: ●-min-pair-∪?.
mix-union? : ( s : RE ) → Maybe ( MixN s )
mix-union? ( s₁ + s₂ ` loc )
    with mix-side (lenSL s₁) (lenSL s₂)
           (Sem-side (lenSL s₁)) (Sem-side (lenSL s₂))
     | mix-union? s₁ | bnd? (lenSL s₂) (Sem-side (lenSL s₂))
     | mix-union? s₂ | bnd? (lenSL s₁) (Sem-side (lenSL s₁))
...   | just (mi-pb pd ub bB) | _ | _ | _ | _
      = just ( mn (brk∪ s₁ s₂ loc) pd ub bB )
...   | just (mi-bp ub bB pd) | _ | _ | _ | _
      = just ( mn (brk∪swap s₁ s₂ loc) pd ub bB )
...   | nothing | just (mn sp pd ub bB) | just ( ub₂ , bnd₂ ) | _ | _
      = just ( mn (nest∪ˡ s₁ s₂ loc sp) pd (ub Nat.⊔ ub₂)
          λ { n (inj₁ m) → ≤-trans (bB n m) (m≤m⊔n ub ub₂)
            ; n (inj₂ k) → ≤-trans (bnd₂ n k) (m≤n⊔m ub ub₂) } )
...   | nothing | _ | _ | just (mn sp pd ub bB) | just ( ub₁ , bnd₁ )
      = just ( mn (nest∪ʳ s₁ s₂ loc sp) pd (ub₁ Nat.⊔ ub)
          λ { n (inj₁ k) → ≤-trans (bnd₁ n k) (m≤m⊔n ub₁ ub)
            ; n (inj₂ m) → ≤-trans (bB n m) (m≤n⊔m ub₁ ub) } )
...   | _ | _ | _ | _ | _ = nothing
mix-union? _ = nothing

-- Purpose: the exact positive minimum at `l ● s` over a STAR-FREE left
--   and a right factor carrying a PUMP-BOUNDED view (`MixN`: one
--   pumped branch, every other branch BOUNDED — a flat MIXED UNION or
--   a NESTED one through a view glued by `nest∪ˡ`/`nest∪ʳ`): the same
--   record search as `●-min-pair`, at the bound
--   made from the LARGER of the branch bounds. Every node pair is
--   covered: inside the scan range by its own lengths (`fam-T`), at a
--   shared pumped branch by the §6.3 descent/pump argument AT THAT
--   BRANCH, and split across the branches by the bounded side's own
--   bound (which sits inside the scan) or, for a deficit pair, by the
--   record at the top pump distance (`fam-X`).
-- Used by: ●-min-pair (the union clause, through ●-min-pair-∪?).
●-min-pair-∪ : (l s : RE) → (sf : StarFree l) → (loc : ℕ)
  → (rpW : RP l) → (ks : KGap s) → (j : ℕ) → (mj : MaxLen l j)
  → ( sp : SplitOf s )
  → ( pd : PMPD (SplitOf.A sp) )
  → ( ub : ℕ ) → ( bB : ( n : ℕ ) → Sem (SplitOf.B sp) n → n Nat.≤ ub )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-∪ l s sf loc rpW ks j mj sp
  ( per , ( hb , ( p+ , ( cl , hA ) ) ) ) ub bB
  = just ( buildP (srch RecP recP-val recP-P recP-P? poolP) )
  where
  node : RE
  node = l ● s ` loc

  -- the BRANCH view: the clause supplies the split of the union's
  --   membership (`brkV`) and the reading of a pumped-branch member
  --   back as a member of the whole (`uA`) — the trees `atT` are built
  --   from those. `Ap` is the PUMPED branch, `Ab` the bounded one.
  Ap : SL
  Ap = SplitOf.A sp
  Ab : SL
  Ab = SplitOf.B sp
  brkV : ( n : ℕ ) → Sem (lenSL s) n → Sem Ap n ⊎ Sem Ab n
  brkV = SplitOf.brk sp
  uA : ( n : ℕ ) → Sem Ap n → Sem (lenSL s) n
  uA = SplitOf.useA sp

  -- the scan bound: the LARGEST of the two branch bounds (the pumped
  --   branch's head bound, the bounded branch's length bound), plus the
  --   largest distance a record ever needs. `maxLen l` bounds every
  --   left tree, so a length-ordered pair's padding carries a
  --   difference of at most `j` (`gap-bd` below), the deficit pair at
  --   deficit δ is recorded at the pump distance `per · suc δ` with
  --   `suc δ ≤ suc j`, and a pair split across the branches keeps its
  --   bounded side inside the first term.
  B : ℕ
  B = (hb Nat.⊔ ub) Nat.+ (per Nat.* suc j)

  -- both branch bounds sit inside the scan range.
  -- Used by: fam-A, fam-C, fam-X, the branch contradictions in fam1P.
  hb≤B : hb Nat.≤ B
  hb≤B = ≤-trans (m≤m⊔n hb ub) (m≤m+n (hb Nat.⊔ ub) (per Nat.* suc j))
  ub≤B : ub Nat.≤ B
  ub≤B = ≤-trans (m≤n⊔m hb ub) (m≤m+n (hb Nat.⊔ ub) (per Nat.* suc j))
  hb+P≤B : hb Nat.+ (per Nat.* suc j) Nat.≤ B
  hb+P≤B = +-mono-≤ (m≤m⊔n hb ub) ≤-refl
  ub+P≤B : ub Nat.+ (per Nat.* suc j) Nat.≤ B
  ub+P≤B = +-mono-≤ (m≤n⊔m hb ub) ≤-refl

  -- the pump range covers `maxLen l` itself: the period is positive.
  -- Used by: fam-A (the padding difference is inside the scan range).
  j≤pj : j Nat.≤ per Nat.* suc j
  j≤pj = ≤-trans (m≤n⇒m≤1+n ≤-refl) (d≤p*d per p+ (suc j))

  -- the pair list and the tree list: the first is COMPLETE (`allTrees∈`
  --   and `allPairs∈` — a star-free regex has finitely many trees, all
  --   listed), the second carries a tree at every scanned length.
  llist : List ( U l )
  llist = allTrees l sf
  ppool : List ( U l × U l )
  ppool = allPairs llist
  ∈-ppool : ( u v : U l ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ l sf u) (allTrees∈ l sf v)
  tlist : List ( U s )
  tlist = List.map (atT s) (nums B)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums B → atT s a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map (atT s) (nums B) a∈

  -- the records: a left pair plus the two right trees; P carries the
  --   left PAIR (the derivation is data now, decided by `dec-ᵍ`) and
  --   the admissibility (the pair's length field).
  RecP : Set
  RecP = Σ[ p ∈ ( U l × U l ) ] ( ( U s × U s ) )
  recP-val : RecP → ℕ
  recP-val ( ( u , v ) , ( w , w′ ) )
    = ( lenU {l} u Nat.+ lenU {s} w ) Nat.∸ ( lenU {l} v Nat.+ lenU {s} w′ )
  recP-P : RecP → Set
  recP-P ( ( u , v ) , ( w , w′ ) )
    = Σ[ d ∈ ( l ⊢ u >ᵍ v ) ]
        ( lenU {l} v Nat.+ lenU {s} w′ Nat.≤ lenU {l} u Nat.+ lenU {s} w )
  recP-P? : ( r : RecP ) → Dec (recP-P r)
  recP-P? ( ( u , v ) , ( w , w′ ) ) with dec-ᵍ l sf u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with (lenU {l} v Nat.+ lenU {s} w′) Nat.≤?
                       (lenU {l} u Nat.+ lenU {s} w)
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )
  poolP : List RecP
  poolP = pr ppool (pr tlist tlist)

  -- the ordered pair a record builds at the node (seq₁, no condition
  --   on the right trees); its gap IS the record value.
  recP-nrp : ( r : RecP ) → recP-P r → NRP node
  recP-nrp ( ( u , v ) , ( w , w′ ) ) ( d , le )
    = PairU {l} {s} {loc} u w
      , ( PairU {l} {s} {loc} v w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                               {u} {v} {w} {w′} d)
          , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
              (sym (flat-PairU-len {l} {s} {loc} {u} {w})) le ) )
  recP-gap : ( r : RecP ) → ( ad : recP-P r )
    → keyN {node} (recP-nrp r ad) ≡ recP-val r
  recP-gap ( ( u , v ) , ( w , w′ ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (flat-PairU-len {l} {s} {loc} {u} {w})
              (flat-PairU-len {l} {s} {loc} {v} {w′}))
            refl

  -- the record of a left pair at two SCAN LENGTHS (`atT` picks the
  --   tree at each, and `atT-eq` reproduces a realised length exactly).
  recL : ( u v : U l ) → ( x y : ℕ ) → RecP
  recL u v x y = ( ( u , v ) , ( atT s x , atT s y ) )
  recL-∈ : ( u v : U l ) → ( x y : ℕ )
    → x MinGap.∈l nums B → y MinGap.∈l nums B
    → recL u v x y MinGap.∈l poolP
  recL-∈ u v x y x∈ y∈
    = ∈-pr ppool (pr tlist tlist) ( u , v ) ( atT s x , atT s y )
        (∈-ppool u v)
        (∈-pr tlist tlist (atT s x) (atT s y) (∈-tlist x x∈) (∈-tlist y y∈))
  recL-P : ( u v : U l ) → ( x y : ℕ ) → ( d : l ⊢ u >ᵍ v )
    → ( lenU {l} v Nat.+ lenU {s} (atT s y)
       Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x) )
    → recP-P (recL u v x y)
  recL-P u v x y d le = d , le

  -- the tree `atT` picks at a REALISED length measures exactly that
  --   length (`at-dec` is the complete existence test).
  atT-len : ( a : ℕ ) → ( m : Sem (lenSL s) a ) → lenU {s} (atT s a) ≡ a
  atT-len a m = atT-eq s a (proj₁ (realize s a m)) (proj₂ (realize s a m))

  -- the arithmetic of a DEFICIT padding: at a left pair with
  --   |v| = |u| + suc δ and right lengths (n + e, n) whose difference e
  --   covers the deficit, the record IS admissible.
  -- Used by: seed-▷, fam-C.
  rw-pad : ( a e n : ℕ ) → ( a Nat.+ e ) Nat.+ n
         ≡ a Nat.+ ( n Nat.+ e )
  rw-pad a e n = trans (+-assoc a e n) (cong ( a Nat.+_ ) (+-comm e n))
  ad-def : ( u v : U l ) → ( n e δ : ℕ )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
         → ( e≥ : suc δ Nat.≤ e )
         → lenU {l} v Nat.+ n Nat.≤ lenU {l} u Nat.+ ( n Nat.+ e )
  ad-def u v n e δ eq e≥
       = subst ( lenU {l} v Nat.+ n Nat.≤_ ) (rw-pad (lenU {l} u) e n)
           (+-mono-≤ (subst ( λ z → z Nat.≤ lenU {l} u Nat.+ e ) (sym eq)
                          (+-monoʳ-≤ (lenU {l} u) e≥))
                   ≤-refl)

  -- the seed: an admissible record for the left's own ordered pair (the
  --   `rp?` witness). A length-ordered pair takes EQUAL right padding —
  --   it cancels in the length field, so the record is always
  --   admissible. A DEFICIT pair must be padded TOWARD the deficit, and
  --   `dist-ge` realizes a distance of at least `suc δ` inside the head
  --   bound, hence inside the scan range. Either way the search never
  --   comes back `none`.
  SeedP : Set
  SeedP = Σ[ r ∈ RecP ] ( r MinGap.∈l poolP × recP-P r )

  seed-◁ : ( u v : U l ) → ( d : l ⊢ u >ᵍ v )
         → ( le : lenU {l} v Nat.≤ lenU {l} u ) → SeedP
  seed-◁ u v d le = recL u v zero zero
                  , ( recL-∈ u v zero zero (z∈-nums B) (z∈-nums B)
                    , ( d , +-mono-≤ le ≤-refl ) )

  seed-▷ : ( u v : U l ) → ( δ : ℕ ) → ( d : l ⊢ u >ᵍ v )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) → SeedP
  seed-▷ u v δ d eq = recL u v (k Nat.+ e) k
                    , ( recL-∈ u v (k Nat.+ e) k
                          (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
                      , ( d , subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                            Nat.≤ lenU {l} u Nat.+ Y )
                                (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                                (ad-def u v k e δ eq e≥) ) )
    where
    -- the pump distance at the pair's deficit and the facts that put it
    --   inside the scan range: the deficit is a difference of left
    --   trees, hence at most `maxLen l`.
    dge  = dist-ge Ap per p+ cl hb hA (suc δ)
    e    = proj₁ dge
    ed   = proj₂ dge
    e-def = proj₁ ed
    inn  = proj₂ ed
    k    = proj₁ inn
    e≥   = proj₁ (proj₂ inn)
    k∈   = uA k (proj₁ (proj₂ (proj₂ inn)))
    kg   = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
    k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
    -- the pair's deficit is no more than the second tree's length, and
    --   every left tree is at most `maxLen l`, so the pump distance
    --   `per · suc δ` is inside the scan range.
    δ≤v : suc δ Nat.≤ lenU {l} v
    δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
    δ≤j : suc δ Nat.≤ suc j
    δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))

    e≤ : e Nat.≤ per Nat.* suc j
    e≤ rewrite e-def = *-monoʳ-≤ per δ≤j
    k≤B : k Nat.≤ B
    k≤B = ≤-trans k≤hb hb≤B
    k+e≤B : k Nat.+ e Nat.≤ B
    k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤) hb+P≤B

  seed : SeedP
  seed with prk l ( proj₁ rpW ) ( proj₁ (proj₂ rpW) )
  ...   | inj₁ le
      = seed-◁ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) ( proj₂ (proj₂ rpW) ) le
  ...   | inj₂ ( δ , eq )
      = seed-▷ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) δ
               ( proj₂ (proj₂ rpW) ) eq
  seedR : RecP
  seedR = proj₁ seed
  seed∈ : seedR MinGap.∈l poolP
  seed∈ = proj₁ (proj₂ seed)
  seed-P : recP-P seedR
  seed-P = proj₂ (proj₂ seed)

  -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the pair's
  --   own length field read through the embedding equations.
  inv2P : ( e e′ : U l ) → ( u₂ v₂ : U s )
    → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
    → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} e′ v₂)))
           Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} e u₂))) )
    → Σ[ q₂ ∈ NRP s ]
        ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
        Nat.≤ gapP node ( PairU {l} {s} {loc} e u₂
                        , PairU {l} {s} {loc} e′ v₂ ) )
  inv2P e e′ u₂ v₂ d₂ eq le
    = inv-NRP-●ˢ {l = l} {s} {loc} {e} {e′} {u₂} {v₂}
        (subst₂ _≤_
           (flat-PairU-len {l} {s} {loc} {e′} {v₂})
           (flat-PairU-len {l} {s} {loc} {e} {u₂}) le)
        eq d₂

  buildP : SR recP-val recP-P poolP → MGP node
  buildP (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-qP ks f₂ f₁
                                                          eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = recP-nrp rwin adwin , ( recP-val rwin , recP-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- arithmetic: the two summands of a monus argument may be swapped,
    --   and a COMMON padding cancels on either side.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    cancelˡ : ( m n o : ℕ )
      → ( m Nat.+ n ) Nat.∸ ( m Nat.+ o ) ≡ n Nat.∸ o
    cancelˡ = [m+n]∸[m+o]≡n∸o
    cancelʳ : ( m n o : ℕ )
      → ( n Nat.+ m ) Nat.∸ ( o Nat.+ m ) ≡ n Nat.∸ o
    cancelʳ m n o = trans (cong₂ ( Nat._∸_ ) (+-comm n m) (+-comm o m))
                      (cancelˡ m n o)

    -- the difference of an admissible right padding is bounded by the
    --   left pair's OWN gap (which `maxLen l` then bounds).
    gap-bd : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a → n Nat.≤ m
      → b Nat.∸ a Nat.≤ m Nat.∸ n
    gap-bd n m a b le n≤m
      = subst₂ _≤_ eq₁ eq₂ (∸-monoˡ-≤ a (∸-monoˡ-≤ n le))
      where
      eq₁ : ( ( n Nat.+ b ) Nat.∸ n ) Nat.∸ a ≡ b Nat.∸ a
      eq₁ = cong ( λ w → w Nat.∸ a ) (m+n∸m≡n n b)
      rhs : ( m Nat.+ a ) Nat.∸ n ≡ ( m Nat.∸ n ) Nat.+ a
      rhs = trans (cong ( λ w → w Nat.∸ n )
                  (cong ( λ w → w Nat.+ a ) (sym (m+[n∸m]≡n n≤m))))
                (trans (cong ( λ w → w Nat.∸ n ) (+-assoc n (m Nat.∸ n) a))
                       (m+n∸m≡n n ((m Nat.∸ n) Nat.+ a)))
      eq₂ : ( ( m Nat.+ a ) Nat.∸ n ) Nat.∸ a ≡ m Nat.∸ n
      eq₂ = trans (cong ( λ w → w Nat.∸ a ) rhs) (m+n∸n≡m (m Nat.∸ n) a)

    -- equal right padding is CHEAPER for a pair whose own trees run
    --   the other way (|v₂| < |u₂|).
    pad-min : ( lu lv a b L : ℕ ) → lv Nat.≤ lu → b Nat.≤ a
      → ( lu Nat.+ L ) Nat.∸ ( lv Nat.+ L )
      Nat.≤ ( lu Nat.+ a ) Nat.∸ ( lv Nat.+ b )
    pad-min lu lv a b L lv≤lu b≤a
      = ≤-trans (subst₂ _≤_ (sym (cancelʳ L lu lv)) (sym (cancelʳ a lu lv))
                       ≤-refl)
                  (∸-monoʳ-≤ {m = lv Nat.+ b} {n = lv Nat.+ a}
                     ( lu Nat.+ a ) (+-mono-≤ ≤-refl b≤a))

    -- the pair's own length field, read through the embeddings.
    ad₀ : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → lenU {l} v Nat.+ lenU {s} v₂ Nat.≤ lenU {l} u Nat.+ lenU {s} u₂
    ad₀ u v u₂ v₂ le
      = subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v} {v₂})
          (flat-PairU-len {l} {s} {loc} {u} {u₂}) le

    -- the seq₁ family, CASE A: the pair's right padding sits at
    --   (a, b) with a ≤ b. That pair of right LENGTHS descends
    --   (`dist-ub`) to one inside the scan range at the SAME
    --   difference c, and the record built from it has EXACTLY the
    --   pair's gap — both paddings cancel to `|u| ∸ (|v| + c)`.
    fam-A : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( a≤b : lenU {s} u₂ Nat.≤ lenU {s} v₂ )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-A u v u₂ v₂ d le ord a≤b ma mb
        with dist-ub Ap per p+ cl hb hA
            ( lenU {s} v₂ Nat.∸ lenU {s} u₂ ) (lenU {s} u₂) ma
            ( subst ( Sem Ap ) (sym (m+[n∸m]≡n a≤b)) mb )
    ...   | x , ( xm , ( xmg , x≤hb ) )
        = subst ( numG wg Nat.≤_ ) val-A
            (≤-trans f₁
               (best (recL u v x y)
                  (recL-∈ u v x y (∈-nums x B x∈B) (∈-nums y B y∈B))
                  (recL-P u v x y d adm)))
      where
      c : ( u₂ v₂ : U s ) → ℕ
      c u₂ v₂ = lenU {s} v₂ Nat.∸ lenU {s} u₂
      y : ℕ
      y = x Nat.+ c u₂ v₂

      -- the descent stays inside the scan range: the difference of an
      --   admissible padding is at most the left pair's own gap, and
      --   that is at most `maxLen l`.
      c≤ : c u₂ v₂ Nat.≤ lenU {l} u Nat.∸ lenU {l} v
      c≤ = gap-bd (lenU {l} v) (lenU {l} u) (lenU {s} u₂) (lenU {s} v₂)
             (ad₀ u v u₂ v₂ le) ord
      c≤u : c u₂ v₂ Nat.≤ lenU {l} u
      c≤u = ≤-trans c≤ (m∸n≤m (lenU {l} u) (lenU {l} v))
      c≤j : c u₂ v₂ Nat.≤ j
      c≤j = ≤-trans c≤u (len-MaxLen mj u)
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb hb≤B
      y∈B : y Nat.≤ B
      y∈B = ≤-trans (+-mono-≤ x≤hb (≤-trans c≤j j≤pj)) hb+P≤B

      -- the record is admissible (the padding is no longer than the
      --   left pair's gap) and its value IS the pair's gap.
      atT-x : lenU {s} (atT s x) ≡ x
      atT-x = atT-eq s x (proj₁ (realize s x (uA x xm)))
                  (proj₂ (realize s x (uA x xm)))
      atT-y : lenU {s} (atT s y) ≡ y
      atT-y = atT-eq s y (proj₁ (realize s y (uA y xmg)))
                  (proj₂ (realize s y (uA y xmg)))
      aux : lenU {l} v Nat.+ c u₂ v₂ Nat.≤ lenU {l} u
      aux = subst ( lenU {l} v Nat.+ c u₂ v₂ Nat.≤_ )
              (m+[n∸m]≡n ord) (+-mono-≤ ≤-refl c≤)
      swl : lenU {l} v Nat.+ ( x Nat.+ c u₂ v₂ )
            ≡ ( lenU {l} v Nat.+ c u₂ v₂ ) Nat.+ x
      swl = trans (swp (lenU {l} v) x (c u₂ v₂))
              (+-comm x (lenU {l} v Nat.+ c u₂ v₂))
      adm : lenU {l} v Nat.+ lenU {s} (atT s y)
            Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x)
      adm = subst₂ ( λ A B → lenU {l} v Nat.+ A Nat.≤ lenU {l} u Nat.+ B )
              (sym atT-y) (sym atT-x)
              (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ x ) (sym swl)
                 (+-mono-≤ aux ≤-refl))
      val₁ : recP-val (recL u v x y)
             ≡ ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
      val₁ = cong₂ ( Nat._∸_ ) (cong ( λ w → lenU {l} u Nat.+ w ) atT-x)
               (cong ( λ w → lenU {l} v Nat.+ w ) atT-y)
      val₂ : ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₂ = trans (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) x)
                     (swp (lenU {l} v) x (c u₂ v₂)))
                     (cancelˡ x (lenU {l} u) (lenU {l} v Nat.+ c u₂ v₂))
      val₃ : ( lenU {l} u Nat.+ lenU {s} u₂ )
               Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₃ = trans
               (trans (cong₂ ( Nat._∸_ ) refl
                       (cong ( λ w → lenU {l} v Nat.+ w )
                          (sym (m+[n∸m]≡n a≤b))))
                      (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) (lenU {s} u₂))
                        (swp (lenU {l} v) (lenU {s} u₂) (c u₂ v₂))))
               (cancelˡ (lenU {s} u₂) (lenU {l} u)
                  (lenU {l} v Nat.+ c u₂ v₂))
      val-A : recP-val (recL u v x y)
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-A = trans (trans val₁ val₂) (sym val₃)

    -- the seq₁ family, CASE B: the padding runs the OTHER way
    --   (|v₂| < |u₂|), so the pair's gap is at least the left pair's
    --   own — and the equal-padding record of the SAME left pair
    --   realises that gap: the padding cancels, no special right tree
    --   is needed.
    fam-B : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬ab : ¬ ( lenU {s} u₂ Nat.≤ lenU {s} v₂ ) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-B u v u₂ v₂ d le ord ¬ab
      = ≤-trans (≤-trans f₁
                   (best (recL u v zero zero)
                      (recL-∈ u v zero zero (z∈-nums B) (z∈-nums B))
                      (recL-P u v zero zero d (+-mono-≤ ord ≤-refl))))
                  (pad-min ( lenU {l} u ) ( lenU {l} v ) ( lenU {s} u₂ )
                     ( lenU {s} v₂ ) ( lenU {s} (atT s zero) )
                     ord (<⇒≤ (≰⇒> ¬ab)))

    -- the DEFICIT padding difference: an admissible deficit pair is
    --   padded TOWARD the deficit, so its right padding has this
    --   positive difference.
    -- Used by: fam-C.
    fam-C-c : ( u₂ v₂ : U s ) → ℕ
    fam-C-c u₂ v₂ = lenU {s} u₂ Nat.∸ lenU {s} v₂

    -- an admissible DEFICIT pair's right padding difference covers its
    --   deficit: `suc δ + |v₂| ≤ |u₂|`.
    -- Used by: fam-C-ord, fam-C.
    ad-cov : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → suc δ Nat.+ lenU {s} v₂ Nat.≤ lenU {s} u₂
    ad-cov u v u₂ v₂ le δ eq
        = +-cancelˡ-≤ (lenU {l} u) ( suc δ Nat.+ lenU {s} v₂ ) (lenU {s} u₂)
            (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
               (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))
               (subst ( λ w → w Nat.+ lenU {s} v₂
                           Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
                  eq (ad₀ u v u₂ v₂ le)))

    -- the other padding direction is impossible: it would need
    --   `|v| ≤ |u|`, and a deficit pair has `|v| = |u| + suc δ`.
    -- Used by: fam-C.
    fam-C-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → lenU {s} v₂ Nat.≤ lenU {s} u₂
    fam-C-ord u v u₂ v₂ le δ eq with (lenU {s} v₂) Nat.≤? (lenU {s} u₂)
    ...   | yes v₂≤u₂ = v₂≤u₂
    ...   | no ¬v₂≤u₂
        = ⊥-elim (¬v₂≤u₂ (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                           (ad-cov u v u₂ v₂ le δ eq)))

    -- CASE C — the DEFICIT pair (`|v| = |u| + suc δ`). Its right
    --   padding must run TOWARD the deficit, and its gap is then
    --   EXACTLY `c ∸ suc δ` where `c` is the difference of the right
    --   lengths: no position of the pair changes it, so the record
    --   family has to contain a record at a SMALL difference. The
    --   descent (`dist-ub`) keeps the difference `c`; while the
    --   descended pair stays inside the scan range its OWN record
    --   reproduces the gap. When it does not, the pair sits far above
    --   the head bound — its difference `c` exceeds the whole pump
    --   range `per · suc (maxLen l)` — and the pump distance
    --   `per · suc δ`, which `Semilinear.dist-ge` realizes below the
    --   head bound, gives an admissible record of strictly smaller
    --   value.
    fam-C : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ )
      → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-C u v u₂ v₂ d le δ eq ma mb
        with dist-ub Ap per p+ cl hb hA (fam-C-c u₂ v₂)
            ( lenU {s} v₂ ) mb
            ( subst ( Sem Ap )
                (sym (m+[n∸m]≡n (fam-C-ord u v u₂ v₂ le δ eq))) ma )
    ...   | x , ( xm , ( xg , x≤hb ) )
        = case-≤ ( ( x Nat.+ c ) Nat.≤? B )
      where
      c : ℕ
      c = fam-C-c u₂ v₂

      -- the pump distance at the deficit: `dist-ge` states it (`e-def`)
      --   and realizes it with its first value at or below the head
      --   bound.
      dge = dist-ge Ap per p+ cl hb hA (suc δ)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      e≥ = proj₁ (proj₂ inn)
      k∈ = uA k (proj₁ (proj₂ (proj₂ inn)))
      kg = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))

      -- the pair's deficit is a difference of left trees, hence at most
      --   `maxLen l`, and the pump distance is inside the scan bound.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      e≤pd : e Nat.≤ per Nat.* suc j
      e≤pd rewrite e-def = *-monoʳ-≤ per δ≤j
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb hb≤B
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb hb≤B
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤pd) hb+P≤B

      -- admissibility bounds the padding difference BELOW by the deficit.
      δ≤c : suc δ Nat.≤ c
      δ≤c = subst ( λ w → w Nat.≤ c )
                (m+n∸n≡m (suc δ) (lenU {s} v₂))
                (∸-monoˡ-≤ (lenU {s} v₂) (ad-cov u v u₂ v₂ le δ eq))

      -- the DEFICIT length rewrite: the padding moves to the right side.
      rw-l : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
                 ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-l n = trans (cong ( λ w → w Nat.+ n ) eq)
               (trans (+-assoc (lenU {l} u) (suc δ) n)
                 (trans (cong ( lenU {l} u Nat.+_ ) (+-comm (suc δ) n))
                   (sym (+-assoc (lenU {l} u) n (suc δ)))))
      -- the node pair's gap is the difference MINUS the deficit.
      gap-C : ( lenU {l} u Nat.+ lenU {s} u₂ )
              Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
            ≡ c Nat.∸ suc δ
      gap-C = trans (cong₂ ( Nat._∸_ ) refl
                      (trans (rw-l (lenU {s} v₂))
                        (+-assoc (lenU {l} u) (lenU {s} v₂) (suc δ))))
                (trans (cancelˡ (lenU {l} u) (lenU {s} u₂)
                          (lenU {s} v₂ Nat.+ suc δ))
                  (sym (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))))

      -- INSIDE the scan range: the descended record, whose value IS the
      --   pair's gap.
      val-C : recP-val (recL u v (x Nat.+ c) x) ≡ c Nat.∸ suc δ
      val-C rewrite atT-len x (uA x xm) | atT-len (x Nat.+ c) (uA (x Nat.+ c) xg)
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) x c)) (rw-l x))
                (cancelˡ (lenU {l} u Nat.+ x) c (suc δ))
      ad-C : recP-P (recL u v (x Nat.+ c) x)
      ad-C = recL-P u v (x Nat.+ c) x d
               (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                  (sym (atT-len x (uA x xm)))
                  (sym (atT-len (x Nat.+ c) (uA (x Nat.+ c) xg)))
                  (ad-def u v x c δ eq δ≤c))
      yes-◁ : x Nat.+ c Nat.≤ B → numG wg Nat.≤ c Nat.∸ suc δ
      yes-◁ x≤B = subst ( numG wg Nat.≤_ ) val-C
                    (≤-trans f₁
                       (best (recL u v (x Nat.+ c) x)
                          (recL-∈ u v (x Nat.+ c) x
                             (∈-nums (x Nat.+ c) B x≤B)
                             (∈-nums x B (≤-trans (m≤m+n x c) x≤B))) ad-C))

      -- OUTSIDE it: the pair's own difference `c` is above the whole
      --   pump range, so the record at the pump distance wins.
      val-ge : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-ge rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-l k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq e≥))
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
      e-bd : ¬ ( x Nat.+ c Nat.≤ B ) → e Nat.∸ suc δ < c Nat.∸ suc δ
      e-bd ¬x≤B = ∸-monoˡ-< (≤-<-trans e≤pd
                        (+-cancelˡ-< x (per Nat.* suc j) c
                           (≤-<-trans (≤-trans (+-mono-≤ x≤hb ≤-refl) hb+P≤B) (≰⇒> ¬x≤B)))) e≥
      no-◁ : ¬ ( x Nat.+ c Nat.≤ B ) → numG wg Nat.≤ c Nat.∸ suc δ
      no-◁ ¬x≤B =
        <⇒≤ (≤-<-trans (subst ( numG wg Nat.≤_ ) val-ge
                        (≤-trans f₁
                           (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
                   (e-bd ¬x≤B))

      -- the two cases of the scan bound.
      case-≤ : Dec ( x Nat.+ c Nat.≤ B )
        → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                         Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      case-≤ (yes x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (yes-◁ x≤B)
      case-≤ (no ¬x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (no-◁ ¬x≤B)
    -- the LENGTH-ORDERED branch: which way the right padding runs.
    -- Used by: fam1P.
    fam1P-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ord u v u₂ v₂ d le ord ma mb
        with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes a≤b = fam-A u v u₂ v₂ d le ord a≤b ma mb
    ...   | no ¬ab  = fam-B u v u₂ v₂ d le ord ¬ab

    -- the seq₁ family AT THE PUMPED BRANCH (both right trees realized
    --   there): first the shape of the LEFT pair — length-ordered (then
    --   its padding runs one way, CASE A the descended record of the
    --   branch's own descent, or the other, CASE B the equal record) or
    --   DEFICIT (CASE C at the branch's pump data).
    -- Used by: fam1P.
    fam1P-b : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ma : Sem Ap (lenU {s} u₂) ) → ( mb : Sem Ap (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-b u v u₂ v₂ d le ma mb with prk l u v
    ...   | inj₁ ord        = fam1P-ord u v u₂ v₂ d le ord ma mb
    ...   | inj₂ ( δ , eq ) = fam-C u v u₂ v₂ d le δ eq ma mb

    -- the TRIVIAL arm: both right trees are at scanned lengths, so the
    --   pair's OWN lengths are in the pool and `atT` reproduces them
    --   exactly — a record with exactly the pair's gap, no matter which
    --   branches carry the lengths.
    -- Used by: fam1P.
    fam-T : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( u₂≤B : lenU {s} u₂ Nat.≤ B ) → ( v₂≤B : lenU {s} v₂ Nat.≤ B )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-T u v u₂ v₂ d le u₂≤B v₂≤B
        = subst ( numG wg Nat.≤_ ) val-T
            (≤-trans f₁
               (best (recL u v (lenU {s} u₂) (lenU {s} v₂))
                  (recL-∈ u v (lenU {s} u₂) (lenU {s} v₂)
                     (∈-nums (lenU {s} u₂) B u₂≤B)
                     (∈-nums (lenU {s} v₂) B v₂≤B))
                  (recL-P u v (lenU {s} u₂) (lenU {s} v₂) d
                     (subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                  Nat.≤ lenU {l} u Nat.+ Y )
                        (sym (atT-len (lenU {s} v₂) (len∈ v₂)))
                        (sym (atT-len (lenU {s} u₂) (len∈ u₂)))
                        (ad₀ u v u₂ v₂ le)))))
      where
      val-T : recP-val (recL u v (lenU {s} u₂) (lenU {s} v₂))
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-T = cong₂ ( Nat._∸_ )
                (cong ( λ w → lenU {l} u Nat.+ w )
                   (atT-len (lenU {s} u₂) (len∈ u₂)))
                (cong ( λ w → lenU {l} v Nat.+ w )
                   (atT-len (lenU {s} v₂) (len∈ v₂)))

    -- the arm for a DEFICIT pair whose right trees land in DIFFERENT
    --   branches: the first in the pumped branch OUTSIDE the scan, the
    --   second at a bounded length. Admissibility then makes its
    --   padding difference EXCEED the whole pump range (the first
    --   length is past the scan, the second inside the bound), and the
    --   record AT the pump distance `per · suc j` — realized by
    --   `dist-ge` below the head bound, admissible since `suc δ ≤
    --   suc j` — has value `per · suc j ∸ suc δ`, no more than the
    --   pair's gap `(|u₂| ∸ |v₂|) ∸ suc δ`.
    -- Used by: fam1P.
    fam-X : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → ( u₂>B : ¬ ( lenU {s} u₂ Nat.≤ B ) )
      → ( v₂≤u : lenU {s} v₂ Nat.≤ ub )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-X u v u₂ v₂ d le δ eq u₂>B v₂≤u
        = subst ( numG wg Nat.≤_ ) gap-eq
            (≤-trans (subst ( numG wg Nat.≤_ ) val-X
                       (≤-trans f₁
                          (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
               (∸-monoˡ-≤ (suc δ) e≤D))
      where
      -- the pump distance at the top of the range, with its witness
      --   below the head bound.
      dge = dist-ge Ap per p+ cl hb hA (suc j)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      sj≤e = proj₁ (proj₂ inn)
      k∈ = uA k (proj₁ (proj₂ (proj₂ inn)))
      kg = uA (k Nat.+ e) (proj₁ (proj₂ (proj₂ (proj₂ inn))))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
      e≤ : e Nat.≤ per Nat.* suc j
      e≤ rewrite e-def = ≤-refl
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb hb≤B
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = ≤-trans (+-mono-≤ k≤hb e≤) hb+P≤B
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)

      -- the pair's deficit is at most `maxLen l`, so the pump distance
      --   covers it: the record is admissible.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      rw-lX : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
              ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-lX n = trans (cong ( λ w → w Nat.+ n ) eq)
                (trans (+-assoc (lenU {l} u) (suc δ) n)
                  (trans (cong ( λ z → lenU {l} u Nat.+ z )
                          (+-comm (suc δ) n))
                    (sym (+-assoc (lenU {l} u) n (suc δ)))))
      val-X : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-X rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-lX k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq (≤-trans δ≤j sj≤e)))

      -- the pair's own padding difference exceeds the pump range: the
      --   first length is beyond the scan and the second is bounded.
      ub≤⊔ : ub Nat.≤ hb Nat.⊔ ub
      ub≤⊔ = m≤n⊔m hb ub
      eq-sucB : suc (per Nat.* suc j) Nat.+ (hb Nat.⊔ ub) ≡ suc B
      eq-sucB = trans (+-comm (suc (per Nat.* suc j)) (hb Nat.⊔ ub))
                  (+-suc (hb Nat.⊔ ub) (per Nat.* suc j))
      e≤D : e Nat.≤ lenU {s} u₂ Nat.∸ lenU {s} v₂
      e≤D = ≤-trans
              (≤-trans (≤-trans e≤
                          (m≤n⇒m≤1+n (≤-refl {x = per Nat.* suc j})))
                 (m≤m+n (suc (per Nat.* suc j)) ((hb Nat.⊔ ub) Nat.∸ ub)))
              (≤-trans (subst ( suc (per Nat.* suc j)
                              Nat.+ ((hb Nat.⊔ ub) Nat.∸ ub) Nat.≤_ )
                         eq-sub ≤-refl)
                 (≤-trans (∸-monoʳ-≤ (suc B) v₂≤u)
                    (∸-monoˡ-≤ (lenU {s} v₂) (≰⇒> u₂>B))))
        where
        eq-sub : suc (per Nat.* suc j) Nat.+ ((hb Nat.⊔ ub) Nat.∸ ub)
               ≡ suc B Nat.∸ ub
        eq-sub = trans (sym (+-∸-assoc (suc (per Nat.* suc j)) ub≤⊔))
                   (cong ( λ w → w Nat.∸ ub ) eq-sucB)

      -- the pump record's value is the pair's gap with a smaller
      --   padding difference.
      gap-eq : ( lenU {s} u₂ Nat.∸ lenU {s} v₂ ) Nat.∸ suc δ
             ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                 Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      gap-eq = trans (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))
               (trans (cong ( lenU {s} u₂ Nat.∸_ )
                      (+-comm (lenU {s} v₂) (suc δ)))
                 (sym (trans
                   (cong ( λ w → ( lenU {l} u Nat.+ lenU {s} u₂ ) Nat.∸ w )
                     (trans (cong ( λ w → w Nat.+ lenU {s} v₂ ) eq)
                        (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))))
                   ([m+n]∸[m+o]≡n∸o (lenU {l} u) (lenU {s} u₂)
                      (suc δ Nat.+ lenU {s} v₂)))))

    -- the ordered PAIR in the bounded-first split: the padding
    --   difference `|v₂| ∸ |u₂|` is at most `|u| ∸ |v|`, hence at most
    --   `maxLen l`, inside the pump range; then the pumped length
    --   `|v₂| ≤ |u₂| + (|v₂| ∸ |u₂|)` is bounded after all.
    -- Used by: fam1P-ΔB.
    fam1P-ΔB-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( na : Sem Ab (lenU {s} u₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔB-ord u v u₂ v₂ d le ord ¬≤B na = ⊥-elim (¬≤B (⊔-lub u₂≤B v₂≤B))
      where
      u₂≤B : lenU {s} u₂ Nat.≤ B
      u₂≤B = ≤-trans (bB (lenU {s} u₂) na) ub≤B
      c≤ : lenU {s} v₂ Nat.∸ lenU {s} u₂ Nat.≤ per Nat.* suc j
      c≤ = ≤-trans (gap-bd (lenU {l} v) (lenU {l} u)
                        (lenU {s} u₂) (lenU {s} v₂)
                        (ad₀ u v u₂ v₂ le) ord)
                 (≤-trans (m∸n≤m (lenU {l} u) (lenU {l} v))
                    (≤-trans (len-MaxLen mj u) j≤pj))
      sum≤B : lenU {s} u₂ Nat.+ ( lenU {s} v₂ Nat.∸ lenU {s} u₂ )
              Nat.≤ B
      sum≤B = ≤-trans (+-mono-≤ (bB (lenU {s} u₂) na) c≤) ub+P≤B
      v₂≤B : lenU {s} v₂ Nat.≤ B
      v₂≤B with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
      ...   | yes u₂≤v₂ = subst ( λ w → w Nat.≤ B )
                        (m+[n∸m]≡n u₂≤v₂) sum≤B
      ...   | no ¬u₂≤v₂ = ≤-trans (<⇒≤ (≰⇒> ¬u₂≤v₂))
                      (≤-trans (bB (lenU {s} u₂) na) ub≤B)

    -- the SPLIT arm, BOUNDED branch first: IMPOSSIBLE. An ordered pair
    --   has its padding difference bounded by `maxLen l` (admissibility),
    --   so the pumped length is inside the scan after all; a DEFICIT
    --   pair has its SECOND tree the longer one (admissibility again),
    --   and that length is bounded.
    -- Used by: fam1P.
    fam1P-ΔB : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( na : Sem Ab (lenU {s} u₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔB u v u₂ v₂ d le ¬≤B na with prk l u v
    ...   | inj₁ ord        = fam1P-ΔB-ord u v u₂ v₂ d le ord ¬≤B na
    ...   | inj₂ ( δ , eq ) = ⊥-elim (¬≤B
            (⊔-lub (≤-trans (bB (lenU {s} u₂) na) ub≤B)
               (≤-trans (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                  (ad-cov u v u₂ v₂ le δ eq))
                  (≤-trans (bB (lenU {s} u₂) na) ub≤B))))

    -- the ordered PAIR in the pumped-first split: at most the bounded
    --   second length both lengths are bounded, against the split test;
    --   beyond it, the equal-padding arm `fam-B`.
    -- Used by: fam1P-ΔA.
    fam1P-ΔA-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( nb : Sem Ab (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔA-ord u v u₂ v₂ d le ord ¬≤B nb
        with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes u₂≤v₂ = ⊥-elim (¬≤B
                (⊔-lub (≤-trans u₂≤v₂ (≤-trans (bB (lenU {s} v₂) nb) ub≤B))
                       (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
    ...   | no ¬u₂≤v₂ = fam-B u v u₂ v₂ d le ord ¬u₂≤v₂

    -- the SPLIT arm, PUMPED branch first. A DEFICIT pair takes the
    --   pump-distance arm `fam-X` (its first length is beyond the scan:
    --   the split test failed and the second length is bounded). An
    --   ordered pair with the first length at most the second is
    --   contradicted (then both lengths are bounded); otherwise the
    --   equal-padding arm `fam-B`.
    -- Used by: fam1P.
    fam1P-ΔA : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ¬≤B : ¬ ( lenU {s} u₂ Nat.⊔ lenU {s} v₂ Nat.≤ B ) )
      → ( nb : Sem Ab (lenU {s} v₂) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ΔA u v u₂ v₂ d le ¬≤B nb with prk l u v
    ...   | inj₁ ord        = fam1P-ΔA-ord u v u₂ v₂ d le ord ¬≤B nb
    ...   | inj₂ ( δ , eq )
        = fam-X u v u₂ v₂ d le δ eq
            (λ u₂≤B → ¬≤B (⊔-lub u₂≤B
              (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
            (bB (lenU {s} v₂) nb)

    -- the seq₁ family at a PUMP-BOUNDED right (flat or nested view):
    --   first the trivial arm
    --   (both right lengths inside the scan range, any branches);
    --   otherwise the branch view of the two derivations. SAME pumped
    --   branch: the §6.3 argument at that branch's pump data. SAME
    --   bounded branch: contradicted, its bound sits inside the scan.
    --   SPLIT across the branches: a length-ordered pair either has
    --   both lengths bounded (contradicted again, admissibility bounds
    --   the padding difference by `maxLen l`) or takes the
    --   equal-padding arm; a DEFICIT pair takes the pump-distance arm
    --   `fam-X` (the other split direction is contradicted: an
    --   admissible deficit pair has its FIRST tree the longer one).
    -- Used by: min-qP.
    fam1P : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P u v u₂ v₂ d le
        with (lenU {s} u₂ Nat.⊔ lenU {s} v₂) Nat.≤? B
    ...   | yes ≤B
        = fam-T u v u₂ v₂ d le
            (≤-trans (m≤m⊔n (lenU {s} u₂) (lenU {s} v₂)) ≤B)
            (≤-trans (m≤n⊔m (lenU {s} u₂) (lenU {s} v₂)) ≤B)
    ...   | no ¬≤B with brkV (lenU {s} u₂) (len∈ u₂)
                      | brkV (lenU {s} v₂) (len∈ v₂)
    ...     | inj₁ ma | inj₁ mb = fam1P-b u v u₂ v₂ d le ma mb
    ...     | inj₂ na | inj₂ nb = ⊥-elim (¬≤B
            (⊔-lub (≤-trans (bB (lenU {s} u₂) na) ub≤B)
                   (≤-trans (bB (lenU {s} v₂) nb) ub≤B)))
    ...     | inj₁ ma | inj₂ nb = fam1P-ΔA u v u₂ v₂ d le ¬≤B nb
    ...     | inj₂ na | inj₁ mb = fam1P-ΔB u v u₂ v₂ d le ¬≤B na


    -- the split of a node pair on the DERIVATION: seq₁ (the pair,
    --   matched by a pool record) or seq₂ (the right factor's own
    --   pair, bounded by its KNOWN status, or contradicted when `s`
    --   has no pairs).
    min-qP : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-qP ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                {u₁} {v₁} {u₂} {v₂} d₁)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
              (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
              (ineqA eq-c (fam1P u₁ v₁ u₂ v₂ d₁ le))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                            f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2P e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
  buildP (none noq) = ⊥-elim (noq seedR seed∈ seed-P)
-- Purpose: dispatch the MIXED-UNION arms of §6.3: find the PUMP-BOUNDED
--   view of the right factor's side — FLAT (one pumped branch beside one
--   bounded one) or NESTED (one pumped leaf anywhere in the `+` spine,
--   every other branch bounded, the branch views glued by
--   `nest∪ˡ`/`nest∪ʳ`) — and run the mixed search with that view. A
--   side already merged to ONE pump (or one bound) is decided by
--   `●-min-pair` itself.
-- Used by: ●-min-pair (the union clause).
●-min-pair-∪? : ( l s : RE ) → ( loc : ℕ )
  → ( sf : StarFree l ) → ( rpW : RP l )
  → ( ks : KGap s ) → ( j : ℕ ) → ( mj : MaxLen l j )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-∪? l s loc sf rpW ks j mj with mix-union? s
...   | just ( mn sp pd ub bB ) = ●-min-pair-∪ l s sf loc rpW ks j mj
                                    sp pd ub bB
...   | nothing = nothing

-- Purpose: the exact positive minimum at `l ● s` over a STAR-FREE left
--   (ordered pairs of EITHER length shape) and an unbounded right: a
--   PUMP side runs the record minimum over the pair-set pool here,
--   folded against the right factor's KNOWN status; a MIXED-UNION side
--   — one pumped branch beside a bounded one, or one pumped LEAF
--   anywhere in a NESTED `+` spine with the other branches bounded —
--   hands the same search to
--   `●-min-pair-∪` through the `●-min-pair-∪?` dispatch, at the
--   LARGER of the branch bounds. `nothing` when the right's side has
--   neither shape (no computable description at all, or TWO pumped
--   leaves — immaterial there: the right's own status is 0 and the
--   zero rule `mgp-●-0ʳ` settles the node before this dispatch) or
--   the left has
--   no known maximum tree length. No status
--   for the LEFT is asked for: the pool covers every pair of it.
-- Used by: ●-min-pair-go.
●-min-pair : ( l s : RE ) → ( sf : StarFree l ) → ( loc : ℕ )
  → ( rpW : RP l ) → ( ks : KGap s )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair l s sf loc rpW ks with Sem-side (lenSL s) | bounds l
...   | nothing | _ = nothing
...   | _ | inj₁ u¬ = nothing
...   | just sd | inj₂ ( j , ( _ , ( mj , _ ) ) )
      with s | pmp-side (lenSL s) sd
...     | s@ ( _ + _ ` _ ) | nothing
          = ●-min-pair-∪? l s loc sf rpW ks j mj
...     | _ | nothing = nothing
...     | s | just ( per , ( hb , ( p+ , ( cl , hA ) ) ) )
          = just ( buildP (srch RecP recP-val recP-P recP-P? poolP) )
  where
  node : RE
  node = l ● s ` loc

  -- the scan bound: the side's head bound, plus the largest distance a
  --   record ever needs. `maxLen l` bounds every left tree, so a
  --   length-ordered pair's padding carries a difference of at most `j`
  --   (`gap-bd` below), and the deficit pair at deficit δ is recorded at
  --   the pump distance `per · suc δ` with `suc δ ≤ suc j`.
  B : ℕ
  B = hb Nat.+ (per Nat.* suc j)

  -- the pump range covers `maxLen l` itself: the period is positive.
  -- Used by: fam-A (the padding difference is inside the scan range).
  j≤pj : j Nat.≤ per Nat.* suc j
  j≤pj = ≤-trans (m≤n⇒m≤1+n ≤-refl) (d≤p*d per p+ (suc j))

  -- the pair list and the tree list: the first is COMPLETE (`allTrees∈`
  --   and `allPairs∈` — a star-free regex has finitely many trees, all
  --   listed), the second carries a tree at every scanned length.
  llist : List ( U l )
  llist = allTrees l sf
  ppool : List ( U l × U l )
  ppool = allPairs llist
  ∈-ppool : ( u v : U l ) → ( u , v ) MinGap.∈l ppool
  ∈-ppool u v = allPairs∈ llist (allTrees∈ l sf u) (allTrees∈ l sf v)
  tlist : List ( U s )
  tlist = List.map (atT s) (nums B)
  ∈-tlist : ( a : ℕ ) → a MinGap.∈l nums B → atT s a MinGap.∈l tlist
  ∈-tlist a a∈ = ∈l-map (atT s) (nums B) a∈

  -- the records: a left pair plus the two right trees; P carries the
  --   left PAIR (the derivation is data now, decided by `dec-ᵍ`) and
  --   the admissibility (the pair's length field).
  RecP : Set
  RecP = Σ[ p ∈ ( U l × U l ) ] ( ( U s × U s ) )
  recP-val : RecP → ℕ
  recP-val ( ( u , v ) , ( w , w′ ) )
    = ( lenU {l} u Nat.+ lenU {s} w ) Nat.∸ ( lenU {l} v Nat.+ lenU {s} w′ )
  recP-P : RecP → Set
  recP-P ( ( u , v ) , ( w , w′ ) )
    = Σ[ d ∈ ( l ⊢ u >ᵍ v ) ]
        ( lenU {l} v Nat.+ lenU {s} w′ Nat.≤ lenU {l} u Nat.+ lenU {s} w )
  recP-P? : ( r : RecP ) → Dec (recP-P r)
  recP-P? ( ( u , v ) , ( w , w′ ) ) with dec-ᵍ l sf u v
  ...   | no ¬d  = no ( λ p → ¬d (proj₁ p) )
  ...   | yes d with (lenU {l} v Nat.+ lenU {s} w′) Nat.≤?
                       (lenU {l} u Nat.+ lenU {s} w)
  ...     | yes le = yes ( d , le )
  ...     | no ¬le = no ( λ p → ¬le (proj₂ p) )
  poolP : List RecP
  poolP = pr ppool (pr tlist tlist)

  -- the ordered pair a record builds at the node (seq₁, no condition
  --   on the right trees); its gap IS the record value.
  recP-nrp : ( r : RecP ) → recP-P r → NRP node
  recP-nrp ( ( u , v ) , ( w , w′ ) ) ( d , le )
    = PairU {l} {s} {loc} u w
      , ( PairU {l} {s} {loc} v w′
        , ( GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                               {u} {v} {w} {w′} d)
          , subst₂ _≤_ (sym (flat-PairU-len {l} {s} {loc} {v} {w′}))
              (sym (flat-PairU-len {l} {s} {loc} {u} {w})) le ) )
  recP-gap : ( r : RecP ) → ( ad : recP-P r )
    → keyN {node} (recP-nrp r ad) ≡ recP-val r
  recP-gap ( ( u , v ) , ( w , w′ ) ) ad
    = trans (cong₂ ( Nat._∸_ )
              (flat-PairU-len {l} {s} {loc} {u} {w})
              (flat-PairU-len {l} {s} {loc} {v} {w′}))
            refl

  -- the record of a left pair at two SCAN LENGTHS (`atT` picks the
  --   tree at each, and `atT-eq` reproduces a realised length exactly).
  recL : ( u v : U l ) → ( x y : ℕ ) → RecP
  recL u v x y = ( ( u , v ) , ( atT s x , atT s y ) )
  recL-∈ : ( u v : U l ) → ( x y : ℕ )
    → x MinGap.∈l nums B → y MinGap.∈l nums B
    → recL u v x y MinGap.∈l poolP
  recL-∈ u v x y x∈ y∈
    = ∈-pr ppool (pr tlist tlist) ( u , v ) ( atT s x , atT s y )
        (∈-ppool u v)
        (∈-pr tlist tlist (atT s x) (atT s y) (∈-tlist x x∈) (∈-tlist y y∈))
  recL-P : ( u v : U l ) → ( x y : ℕ ) → ( d : l ⊢ u >ᵍ v )
    → ( lenU {l} v Nat.+ lenU {s} (atT s y)
       Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x) )
    → recP-P (recL u v x y)
  recL-P u v x y d le = d , le

  -- the tree `atT` picks at a REALISED length measures exactly that
  --   length (`at-dec` is the complete existence test).
  atT-len : ( a : ℕ ) → ( m : Sem (lenSL s) a ) → lenU {s} (atT s a) ≡ a
  atT-len a m = atT-eq s a (proj₁ (realize s a m)) (proj₂ (realize s a m))

  -- the arithmetic of a DEFICIT padding: at a left pair with
  --   |v| = |u| + suc δ and right lengths (n + e, n) whose difference e
  --   covers the deficit, the record IS admissible.
  -- Used by: seed-▷, fam-C.
  rw-pad : ( a e n : ℕ ) → ( a Nat.+ e ) Nat.+ n
         ≡ a Nat.+ ( n Nat.+ e )
  rw-pad a e n = trans (+-assoc a e n) (cong ( a Nat.+_ ) (+-comm e n))
  ad-def : ( u v : U l ) → ( n e δ : ℕ )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
         → ( e≥ : suc δ Nat.≤ e )
         → lenU {l} v Nat.+ n Nat.≤ lenU {l} u Nat.+ ( n Nat.+ e )
  ad-def u v n e δ eq e≥
       = subst ( lenU {l} v Nat.+ n Nat.≤_ ) (rw-pad (lenU {l} u) e n)
           (+-mono-≤ (subst ( λ z → z Nat.≤ lenU {l} u Nat.+ e ) (sym eq)
                          (+-monoʳ-≤ (lenU {l} u) e≥))
                   ≤-refl)

  -- the seed: an admissible record for the left's own ordered pair (the
  --   `rp?` witness). A length-ordered pair takes EQUAL right padding —
  --   it cancels in the length field, so the record is always
  --   admissible. A DEFICIT pair must be padded TOWARD the deficit, and
  --   `dist-ge` realizes a distance of at least `suc δ` inside the head
  --   bound, hence inside the scan range. Either way the search never
  --   comes back `none`.
  SeedP : Set
  SeedP = Σ[ r ∈ RecP ] ( r MinGap.∈l poolP × recP-P r )

  seed-◁ : ( u v : U l ) → ( d : l ⊢ u >ᵍ v )
         → ( le : lenU {l} v Nat.≤ lenU {l} u ) → SeedP
  seed-◁ u v d le = recL u v zero zero
                  , ( recL-∈ u v zero zero (z∈-nums B) (z∈-nums B)
                    , ( d , +-mono-≤ le ≤-refl ) )

  seed-▷ : ( u v : U l ) → ( δ : ℕ ) → ( d : l ⊢ u >ᵍ v )
         → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ ) → SeedP
  seed-▷ u v δ d eq = recL u v (k Nat.+ e) k
                    , ( recL-∈ u v (k Nat.+ e) k
                          (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
                      , ( d , subst₂ ( λ X Y → lenU {l} v Nat.+ X
                                            Nat.≤ lenU {l} u Nat.+ Y )
                                (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                                (ad-def u v k e δ eq e≥) ) )
    where
    -- the pump distance at the pair's deficit and the facts that put it
    --   inside the scan range: the deficit is a difference of left
    --   trees, hence at most `maxLen l`.
    dge  = dist-ge (lenSL s) per p+ cl hb hA (suc δ)
    e    = proj₁ dge
    ed   = proj₂ dge
    e-def = proj₁ ed
    inn  = proj₂ ed
    k    = proj₁ inn
    e≥   = proj₁ (proj₂ inn)
    k∈   = proj₁ (proj₂ (proj₂ inn))
    kg   = proj₁ (proj₂ (proj₂ (proj₂ inn)))
    k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))
    -- the pair's deficit is no more than the second tree's length, and
    --   every left tree is at most `maxLen l`, so the pump distance
    --   `per · suc δ` is inside the scan range.
    δ≤v : suc δ Nat.≤ lenU {l} v
    δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
    δ≤j : suc δ Nat.≤ suc j
    δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))

    e≤ : e Nat.≤ per Nat.* suc j
    e≤ rewrite e-def = *-monoʳ-≤ per δ≤j
    k≤B : k Nat.≤ B
    k≤B = ≤-trans k≤hb (m≤m+n hb (per Nat.* suc j))
    k+e≤B : k Nat.+ e Nat.≤ B
    k+e≤B = +-mono-≤ k≤hb e≤

  seed : SeedP
  seed with prk l ( proj₁ rpW ) ( proj₁ (proj₂ rpW) )
  ...   | inj₁ le
      = seed-◁ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) ( proj₂ (proj₂ rpW) ) le
  ...   | inj₂ ( δ , eq )
      = seed-▷ ( proj₁ rpW ) ( proj₁ (proj₂ rpW) ) δ
               ( proj₂ (proj₂ rpW) ) eq
  seedR : RecP
  seedR = proj₁ seed
  seed∈ : seedR MinGap.∈l poolP
  seed∈ = proj₁ (proj₂ seed)
  seed-P : recP-P seedR
  seed-P = proj₂ (proj₂ seed)

  -- the seq₂ inversion at the node (MinGap `inv-NRP-●ˢ`), the pair's
  --   own length field read through the embedding equations.
  inv2P : ( e e′ : U l ) → ( u₂ v₂ : U s )
    → ( d₂ : s ⊢ u₂ >ᵍ v₂ ) → ( eq : e ≡ e′ )
    → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} e′ v₂)))
           Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} e u₂))) )
    → Σ[ q₂ ∈ NRP s ]
        ( gapP s ( proj₁ q₂ , proj₁ (proj₂ q₂) )
        Nat.≤ gapP node ( PairU {l} {s} {loc} e u₂
                        , PairU {l} {s} {loc} e′ v₂ ) )
  inv2P e e′ u₂ v₂ d₂ eq le
    = inv-NRP-●ˢ {l = l} {s} {loc} {e} {e′} {u₂} {v₂}
        (subst₂ _≤_
           (flat-PairU-len {l} {s} {loc} {e′} {v₂})
           (flat-PairU-len {l} {s} {loc} {e} {u₂}) le)
        eq d₂

  buildP : SR recP-val recP-P poolP → MGP node
  buildP (found rwin r∈ adwin best) = proj₁ wg , (λ q → min-qP ks f₂ f₁
                                                          eq-wg q)
    where
    -- the pool winner as a node candidate, and the right factor's
    --   status candidate (seq₂-lift of ITS winner; nothing when `s`
    --   has no ordered pairs at all).
    c₁ : NRP-Cand node
    c₁ = recP-nrp rwin adwin , ( recP-val rwin , recP-gap rwin adwin )
    liftC-●ʳ : ( pS : MGP s ) → NRP-Cand node
    liftC-●ʳ pS = nrp-●ʳ-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS)
                , ( keyN {s} (proj₁ pS)
                  , gap-●-pad {l = l} {s} {loc} {anyTree l} (proj₁ pS) )
    c₂? : ( ksc : KGap s ) → Maybe ( NRP-Cand node )
    c₂? ksc with ksc
    ...   | inj₁ pS  = just ( liftC-●ʳ pS )
    ...   | inj₂ ¬rs = nothing
    pk : Σ[ c ∈ NRP-Cand node ]
           ( belowG (c₂? ks) (numG c) × numG c Nat.≤ numG c₁ )
    pk = pick₁m {A = NRP node} {key = keyN {node}} (c₂? ks) c₁
    wg : NRP-Cand node
    wg = proj₁ pk
    f₂ : belowG (c₂? ks) (numG wg)
    f₂ = proj₁ (proj₂ pk)
    f₁ : numG wg Nat.≤ numG c₁
    f₁ = proj₂ (proj₂ pk)
    eq-wg : keyN {node} (proj₁ wg) ≡ numG wg
    eq-wg = proj₂ (proj₂ wg)

    -- arithmetic: the two summands of a monus argument may be swapped,
    --   and a COMMON padding cancels on either side.
    swp : ( x y z : ℕ ) → x Nat.+ ( y Nat.+ z ) ≡ y Nat.+ ( x Nat.+ z )
    swp x y z = trans (+-comm x (y Nat.+ z))
            (trans (+-assoc y z x) (cong ( λ w → y Nat.+ w ) (+-comm z x)))
    cancelˡ : ( m n o : ℕ )
      → ( m Nat.+ n ) Nat.∸ ( m Nat.+ o ) ≡ n Nat.∸ o
    cancelˡ = [m+n]∸[m+o]≡n∸o
    cancelʳ : ( m n o : ℕ )
      → ( n Nat.+ m ) Nat.∸ ( o Nat.+ m ) ≡ n Nat.∸ o
    cancelʳ m n o = trans (cong₂ ( Nat._∸_ ) (+-comm n m) (+-comm o m))
                      (cancelˡ m n o)

    -- the difference of an admissible right padding is bounded by the
    --   left pair's OWN gap (which `maxLen l` then bounds).
    gap-bd : ( n m a b : ℕ ) → n Nat.+ b Nat.≤ m Nat.+ a → n Nat.≤ m
      → b Nat.∸ a Nat.≤ m Nat.∸ n
    gap-bd n m a b le n≤m
      = subst₂ _≤_ eq₁ eq₂ (∸-monoˡ-≤ a (∸-monoˡ-≤ n le))
      where
      eq₁ : ( ( n Nat.+ b ) Nat.∸ n ) Nat.∸ a ≡ b Nat.∸ a
      eq₁ = cong ( λ w → w Nat.∸ a ) (m+n∸m≡n n b)
      rhs : ( m Nat.+ a ) Nat.∸ n ≡ ( m Nat.∸ n ) Nat.+ a
      rhs = trans (cong ( λ w → w Nat.∸ n )
                  (cong ( λ w → w Nat.+ a ) (sym (m+[n∸m]≡n n≤m))))
                (trans (cong ( λ w → w Nat.∸ n ) (+-assoc n (m Nat.∸ n) a))
                       (m+n∸m≡n n ((m Nat.∸ n) Nat.+ a)))
      eq₂ : ( ( m Nat.+ a ) Nat.∸ n ) Nat.∸ a ≡ m Nat.∸ n
      eq₂ = trans (cong ( λ w → w Nat.∸ a ) rhs) (m+n∸n≡m (m Nat.∸ n) a)

    -- equal right padding is CHEAPER for a pair whose own trees run
    --   the other way (|v₂| < |u₂|).
    pad-min : ( lu lv a b L : ℕ ) → lv Nat.≤ lu → b Nat.≤ a
      → ( lu Nat.+ L ) Nat.∸ ( lv Nat.+ L )
      Nat.≤ ( lu Nat.+ a ) Nat.∸ ( lv Nat.+ b )
    pad-min lu lv a b L lv≤lu b≤a
      = ≤-trans (subst₂ _≤_ (sym (cancelʳ L lu lv)) (sym (cancelʳ a lu lv))
                       ≤-refl)
                  (∸-monoʳ-≤ {m = lv Nat.+ b} {n = lv Nat.+ a}
                     ( lu Nat.+ a ) (+-mono-≤ ≤-refl b≤a))

    -- the pair's own length field, read through the embeddings.
    ad₀ : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → lenU {l} v Nat.+ lenU {s} v₂ Nat.≤ lenU {l} u Nat.+ lenU {s} u₂
    ad₀ u v u₂ v₂ le
      = subst₂ _≤_ (flat-PairU-len {l} {s} {loc} {v} {v₂})
          (flat-PairU-len {l} {s} {loc} {u} {u₂}) le

    -- the seq₁ family, CASE A: the pair's right padding sits at
    --   (a, b) with a ≤ b. That pair of right LENGTHS descends
    --   (`dist-ub`) to one inside the scan range at the SAME
    --   difference c, and the record built from it has EXACTLY the
    --   pair's gap — both paddings cancel to `|u| ∸ (|v| + c)`.
    fam-A : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( a≤b : lenU {s} u₂ Nat.≤ lenU {s} v₂ )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-A u v u₂ v₂ d le ord a≤b
        with dist-ub (lenSL s) per p+ cl hb hA
            ( lenU {s} v₂ Nat.∸ lenU {s} u₂ ) (lenU {s} u₂) (len∈ u₂)
            ( subst ( Sem (lenSL s) ) (sym (m+[n∸m]≡n a≤b)) (len∈ v₂) )
    ...   | x , ( xm , ( xmg , x≤hb ) )
        = subst ( numG wg Nat.≤_ ) val-A
            (≤-trans f₁
               (best (recL u v x y)
                  (recL-∈ u v x y (∈-nums x B x∈B) (∈-nums y B y∈B))
                  (recL-P u v x y d adm)))
      where
      c : ( u₂ v₂ : U s ) → ℕ
      c u₂ v₂ = lenU {s} v₂ Nat.∸ lenU {s} u₂
      y : ℕ
      y = x Nat.+ c u₂ v₂

      -- the descent stays inside the scan range: the difference of an
      --   admissible padding is at most the left pair's own gap, and
      --   that is at most `maxLen l`.
      c≤ : c u₂ v₂ Nat.≤ lenU {l} u Nat.∸ lenU {l} v
      c≤ = gap-bd (lenU {l} v) (lenU {l} u) (lenU {s} u₂) (lenU {s} v₂)
             (ad₀ u v u₂ v₂ le) ord
      c≤u : c u₂ v₂ Nat.≤ lenU {l} u
      c≤u = ≤-trans c≤ (m∸n≤m (lenU {l} u) (lenU {l} v))
      c≤j : c u₂ v₂ Nat.≤ j
      c≤j = ≤-trans c≤u (len-MaxLen mj u)
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb (m≤m+n hb (per Nat.* suc j))
      y∈B : y Nat.≤ B
      y∈B = +-mono-≤ x≤hb (≤-trans c≤j j≤pj)

      -- the record is admissible (the padding is no longer than the
      --   left pair's gap) and its value IS the pair's gap.
      atT-x : lenU {s} (atT s x) ≡ x
      atT-x = atT-eq s x (proj₁ (realize s x xm)) (proj₂ (realize s x xm))
      atT-y : lenU {s} (atT s y) ≡ y
      atT-y = atT-eq s y (proj₁ (realize s y xmg)) (proj₂ (realize s y xmg))
      aux : lenU {l} v Nat.+ c u₂ v₂ Nat.≤ lenU {l} u
      aux = subst ( lenU {l} v Nat.+ c u₂ v₂ Nat.≤_ )
              (m+[n∸m]≡n ord) (+-mono-≤ ≤-refl c≤)
      swl : lenU {l} v Nat.+ ( x Nat.+ c u₂ v₂ )
            ≡ ( lenU {l} v Nat.+ c u₂ v₂ ) Nat.+ x
      swl = trans (swp (lenU {l} v) x (c u₂ v₂))
              (+-comm x (lenU {l} v Nat.+ c u₂ v₂))
      adm : lenU {l} v Nat.+ lenU {s} (atT s y)
            Nat.≤ lenU {l} u Nat.+ lenU {s} (atT s x)
      adm = subst₂ ( λ A B → lenU {l} v Nat.+ A Nat.≤ lenU {l} u Nat.+ B )
              (sym atT-y) (sym atT-x)
              (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ x ) (sym swl)
                 (+-mono-≤ aux ≤-refl))
      val₁ : recP-val (recL u v x y)
             ≡ ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
      val₁ = cong₂ ( Nat._∸_ ) (cong ( λ w → lenU {l} u Nat.+ w ) atT-x)
               (cong ( λ w → lenU {l} v Nat.+ w ) atT-y)
      val₂ : ( lenU {l} u Nat.+ x ) Nat.∸ ( lenU {l} v Nat.+ y )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₂ = trans (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) x)
                     (swp (lenU {l} v) x (c u₂ v₂)))
                     (cancelˡ x (lenU {l} u) (lenU {l} v Nat.+ c u₂ v₂))
      val₃ : ( lenU {l} u Nat.+ lenU {s} u₂ )
               Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
             ≡ lenU {l} u Nat.∸ ( lenU {l} v Nat.+ c u₂ v₂ )
      val₃ = trans
               (trans (cong₂ ( Nat._∸_ ) refl
                       (cong ( λ w → lenU {l} v Nat.+ w )
                          (sym (m+[n∸m]≡n a≤b))))
                      (cong₂ ( Nat._∸_ ) (+-comm (lenU {l} u) (lenU {s} u₂))
                        (swp (lenU {l} v) (lenU {s} u₂) (c u₂ v₂))))
               (cancelˡ (lenU {s} u₂) (lenU {l} u)
                  (lenU {l} v Nat.+ c u₂ v₂))
      val-A : recP-val (recL u v x y)
              ≡ ( lenU {l} u Nat.+ lenU {s} u₂ )
                  Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      val-A = trans (trans val₁ val₂) (sym val₃)

    -- the seq₁ family, CASE B: the padding runs the OTHER way
    --   (|v₂| < |u₂|), so the pair's gap is at least the left pair's
    --   own — and the equal-padding record of the SAME left pair
    --   realises that gap: the padding cancels, no special right tree
    --   is needed.
    fam-B : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → ( ¬ab : ¬ ( lenU {s} u₂ Nat.≤ lenU {s} v₂ ) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-B u v u₂ v₂ d le ord ¬ab
      = ≤-trans (≤-trans f₁
                   (best (recL u v zero zero)
                      (recL-∈ u v zero zero (z∈-nums B) (z∈-nums B))
                      (recL-P u v zero zero d (+-mono-≤ ord ≤-refl))))
                  (pad-min ( lenU {l} u ) ( lenU {l} v ) ( lenU {s} u₂ )
                     ( lenU {s} v₂ ) ( lenU {s} (atT s zero) )
                     ord (<⇒≤ (≰⇒> ¬ab)))

    -- the DEFICIT padding difference: an admissible deficit pair is
    --   padded TOWARD the deficit, so its right padding has this
    --   positive difference.
    -- Used by: fam-C.
    fam-C-c : ( u₂ v₂ : U s ) → ℕ
    fam-C-c u₂ v₂ = lenU {s} u₂ Nat.∸ lenU {s} v₂

    -- an admissible DEFICIT pair's right padding difference covers its
    --   deficit: `suc δ + |v₂| ≤ |u₂|`.
    -- Used by: fam-C-ord, fam-C.
    ad-cov : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → suc δ Nat.+ lenU {s} v₂ Nat.≤ lenU {s} u₂
    ad-cov u v u₂ v₂ le δ eq
        = +-cancelˡ-≤ (lenU {l} u) ( suc δ Nat.+ lenU {s} v₂ ) (lenU {s} u₂)
            (subst ( λ w → w Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
               (+-assoc (lenU {l} u) (suc δ) (lenU {s} v₂))
               (subst ( λ w → w Nat.+ lenU {s} v₂
                           Nat.≤ lenU {l} u Nat.+ lenU {s} u₂ )
                  eq (ad₀ u v u₂ v₂ le)))

    -- the other padding direction is impossible: it would need
    --   `|v| ≤ |u|`, and a deficit pair has `|v| = |u| + suc δ`.
    -- Used by: fam-C.
    fam-C-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ ) → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → lenU {s} v₂ Nat.≤ lenU {s} u₂
    fam-C-ord u v u₂ v₂ le δ eq with (lenU {s} v₂) Nat.≤? (lenU {s} u₂)
    ...   | yes v₂≤u₂ = v₂≤u₂
    ...   | no ¬v₂≤u₂
        = ⊥-elim (¬v₂≤u₂ (≤-trans (m≤n+m (lenU {s} v₂) (suc δ))
                           (ad-cov u v u₂ v₂ le δ eq)))

    -- CASE C — the DEFICIT pair (`|v| = |u| + suc δ`). Its right
    --   padding must run TOWARD the deficit, and its gap is then
    --   EXACTLY `c ∸ suc δ` where `c` is the difference of the right
    --   lengths: no position of the pair changes it, so the record
    --   family has to contain a record at a SMALL difference. The
    --   descent (`dist-ub`) keeps the difference `c`; while the
    --   descended pair stays inside the scan range its OWN record
    --   reproduces the gap. When it does not, the pair sits far above
    --   the head bound — its difference `c` exceeds the whole pump
    --   range `per · suc (maxLen l)` — and the pump distance
    --   `per · suc δ`, which `Semilinear.dist-ge` realizes below the
    --   head bound, gives an admissible record of strictly smaller
    --   value.
    fam-C : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( δ : ℕ )
      → ( eq : lenU {l} v ≡ lenU {l} u Nat.+ suc δ )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam-C u v u₂ v₂ d le δ eq
        with dist-ub (lenSL s) per p+ cl hb hA (fam-C-c u₂ v₂)
            ( lenU {s} v₂ ) (len∈ v₂)
            ( subst ( Sem (lenSL s) )
                (sym (m+[n∸m]≡n (fam-C-ord u v u₂ v₂ le δ eq))) (len∈ u₂) )
    ...   | x , ( xm , ( xg , x≤hb ) )
        = case-≤ ( ( x Nat.+ c ) Nat.≤? B )
      where
      c : ℕ
      c = fam-C-c u₂ v₂

      -- the pump distance at the deficit: `dist-ge` states it (`e-def`)
      --   and realizes it with its first value at or below the head
      --   bound.
      dge = dist-ge (lenSL s) per p+ cl hb hA (suc δ)
      e = proj₁ dge
      e-def = proj₁ (proj₂ dge)
      inn = proj₂ (proj₂ dge)
      k = proj₁ inn
      e≥ = proj₁ (proj₂ inn)
      k∈ = proj₁ (proj₂ (proj₂ inn))
      kg = proj₁ (proj₂ (proj₂ (proj₂ inn)))
      k≤hb = proj₂ (proj₂ (proj₂ (proj₂ inn)))

      -- the pair's deficit is a difference of left trees, hence at most
      --   `maxLen l`, and the pump distance is inside the scan bound.
      δ≤v : suc δ Nat.≤ lenU {l} v
      δ≤v rewrite eq = m≤n+m (suc δ) (lenU {l} u)
      δ≤j : suc δ Nat.≤ suc j
      δ≤j = ≤-trans δ≤v (m≤n⇒m≤1+n (len-MaxLen mj v))
      e≤pd : e Nat.≤ per Nat.* suc j
      e≤pd rewrite e-def = *-monoʳ-≤ per δ≤j
      x∈B : x Nat.≤ B
      x∈B = ≤-trans x≤hb (m≤m+n hb (per Nat.* suc j))
      k≤B : k Nat.≤ B
      k≤B = ≤-trans k≤hb (m≤m+n hb (per Nat.* suc j))
      k+e≤B : k Nat.+ e Nat.≤ B
      k+e≤B = +-mono-≤ k≤hb e≤pd

      -- admissibility bounds the padding difference BELOW by the deficit.
      δ≤c : suc δ Nat.≤ c
      δ≤c = subst ( λ w → w Nat.≤ c )
                (m+n∸n≡m (suc δ) (lenU {s} v₂))
                (∸-monoˡ-≤ (lenU {s} v₂) (ad-cov u v u₂ v₂ le δ eq))

      -- the DEFICIT length rewrite: the padding moves to the right side.
      rw-l : ( n : ℕ ) → ( lenU {l} v Nat.+ n )
                 ≡ ( lenU {l} u Nat.+ n ) Nat.+ suc δ
      rw-l n = trans (cong ( λ w → w Nat.+ n ) eq)
               (trans (+-assoc (lenU {l} u) (suc δ) n)
                 (trans (cong ( lenU {l} u Nat.+_ ) (+-comm (suc δ) n))
                   (sym (+-assoc (lenU {l} u) n (suc δ)))))
      -- the node pair's gap is the difference MINUS the deficit.
      gap-C : ( lenU {l} u Nat.+ lenU {s} u₂ )
              Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
            ≡ c Nat.∸ suc δ
      gap-C = trans (cong₂ ( Nat._∸_ ) refl
                      (trans (rw-l (lenU {s} v₂))
                        (+-assoc (lenU {l} u) (lenU {s} v₂) (suc δ))))
                (trans (cancelˡ (lenU {l} u) (lenU {s} u₂)
                          (lenU {s} v₂ Nat.+ suc δ))
                  (sym (∸-+-assoc (lenU {s} u₂) (lenU {s} v₂) (suc δ))))

      -- INSIDE the scan range: the descended record, whose value IS the
      --   pair's gap.
      val-C : recP-val (recL u v (x Nat.+ c) x) ≡ c Nat.∸ suc δ
      val-C rewrite atT-len x xm | atT-len (x Nat.+ c) xg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) x c)) (rw-l x))
                (cancelˡ (lenU {l} u Nat.+ x) c (suc δ))
      ad-C : recP-P (recL u v (x Nat.+ c) x)
      ad-C = recL-P u v (x Nat.+ c) x d
               (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                  (sym (atT-len x xm)) (sym (atT-len (x Nat.+ c) xg))
                  (ad-def u v x c δ eq δ≤c))
      yes-◁ : x Nat.+ c Nat.≤ B → numG wg Nat.≤ c Nat.∸ suc δ
      yes-◁ x≤B = subst ( numG wg Nat.≤_ ) val-C
                    (≤-trans f₁
                       (best (recL u v (x Nat.+ c) x)
                          (recL-∈ u v (x Nat.+ c) x
                             (∈-nums (x Nat.+ c) B x≤B)
                             (∈-nums x B (≤-trans (m≤m+n x c) x≤B))) ad-C))

      -- OUTSIDE it: the pair's own difference `c` is above the whole
      --   pump range, so the record at the pump distance wins.
      val-ge : recP-val (recL u v (k Nat.+ e) k) ≡ e Nat.∸ suc δ
      val-ge rewrite atT-len k k∈ | atT-len (k Nat.+ e) kg
        = trans (cong₂ ( Nat._∸_ ) (sym (+-assoc (lenU {l} u) k e)) (rw-l k))
                (cancelˡ (lenU {l} u Nat.+ k) e (suc δ))
      ad-ge : recP-P (recL u v (k Nat.+ e) k)
      ad-ge = recL-P u v (k Nat.+ e) k d
                (subst₂ ( λ X Y → lenU {l} v Nat.+ X Nat.≤ lenU {l} u Nat.+ Y )
                   (sym (atT-len k k∈)) (sym (atT-len (k Nat.+ e) kg))
                   (ad-def u v k e δ eq e≥))
      pool-ge : recL u v (k Nat.+ e) k MinGap.∈l poolP
      pool-ge = recL-∈ u v (k Nat.+ e) k
                  (∈-nums (k Nat.+ e) B k+e≤B) (∈-nums k B k≤B)
      e-bd : ¬ ( x Nat.+ c Nat.≤ B ) → e Nat.∸ suc δ < c Nat.∸ suc δ
      e-bd ¬x≤B = ∸-monoˡ-< (≤-<-trans e≤pd
                        (+-cancelˡ-< x (per Nat.* suc j) c
                           (≤-<-trans (+-mono-≤ x≤hb ≤-refl) (≰⇒> ¬x≤B)))) e≥
      no-◁ : ¬ ( x Nat.+ c Nat.≤ B ) → numG wg Nat.≤ c Nat.∸ suc δ
      no-◁ ¬x≤B =
        <⇒≤ (≤-<-trans (subst ( numG wg Nat.≤_ ) val-ge
                        (≤-trans f₁
                           (best (recL u v (k Nat.+ e) k) pool-ge ad-ge)))
                   (e-bd ¬x≤B))

      -- the two cases of the scan bound.
      case-≤ : Dec ( x Nat.+ c Nat.≤ B )
        → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                         Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
      case-≤ (yes x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (yes-◁ x≤B)
      case-≤ (no ¬x≤B) = subst ( numG wg Nat.≤_ ) (sym gap-C) (no-◁ ¬x≤B)
    -- the LENGTH-ORDERED branch: which way the right padding runs.
    -- Used by: fam1P.
    fam1P-ord : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → ( ord : lenU {l} v Nat.≤ lenU {l} u )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P-ord u v u₂ v₂ d le ord with (lenU {s} u₂) Nat.≤? (lenU {s} v₂)
    ...   | yes a≤b = fam-A u v u₂ v₂ d le ord a≤b
    ...   | no ¬ab  = fam-B u v u₂ v₂ d le ord ¬ab

    -- the seq₁ family: first the shape of the LEFT pair — length-ordered
    --   (then its padding runs one way, CASE A the descended record, or
    --   the other, CASE B the equal record) or DEFICIT (CASE C).
    -- Used by: min-qP.
    fam1P : ( u v : U l ) → ( u₂ v₂ : U s )
      → ( d : l ⊢ u >ᵍ v )
      → ( le : length (proj₁ (flat {node} (PairU {l} {s} {loc} v v₂)))
             Nat.≤ length (proj₁ (flat {node} (PairU {l} {s} {loc} u u₂))) )
      → numG wg Nat.≤ ( lenU {l} u Nat.+ lenU {s} u₂ )
                       Nat.∸ ( lenU {l} v Nat.+ lenU {s} v₂ )
    fam1P u v u₂ v₂ d le with prk l u v
    ...   | inj₁ ord        = fam1P-ord u v u₂ v₂ d le ord
    ...   | inj₂ ( δ , eq ) = fam-C u v u₂ v₂ d le δ eq

    -- the split of a node pair on the DERIVATION: seq₁ (the pair,
    --   matched by a pool record) or seq₂ (the right factor's own
    --   pair, bounded by its KNOWN status, or contradicted when `s`
    --   has no pairs).
    min-qP : ( ksc : KGap s )
      → ( f₂c : belowG ( c₂? ksc ) (numG wg) )
      → ( f₁c : numG wg Nat.≤ numG c₁ )
      → ( eq-c : keyN {node} (proj₁ wg) ≡ numG wg )
      → ( q : NRP node )
      → keyN {node} (proj₁ wg) Nat.≤ keyN {node} q
    min-qP ksc f₂c f₁c eq-c ( u , ( v , ( d , le ) ) )
      with d | ksc
    ...   | GreedyOrder.sub (GreedyOrder.seq₁ {l} {s} {loc}
                {u₁} {v₁} {u₂} {v₂} d₁)
          | _
          = subst₂ ( λ A B → keyN {node} (proj₁ wg) Nat.≤ A Nat.∸ B )
              (sym (flat-PairU-len {l} {s} {loc} {u₁} {u₂}))
              (sym (flat-PairU-len {l} {s} {loc} {v₁} {v₂}))
              (ineqA eq-c (fam1P u₁ v₁ u₂ v₂ d₁ le))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₁ pS
          = ineqA eq-c
              (≤-trans (below-mp {a? = c₂? (inj₁ pS)} {g = numG wg}
                            f₂c (liftC-●ʳ pS) refl)
                 (≤-trans (proj₂ pS (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
                    (proj₂ (inv2P e e′ u₂ v₂ d₂ eq le))))
    ...   | GreedyOrder.sub (GreedyOrder.seq₂ {l} {s} {loc}
                {e} {e′} {u₂} {v₂} eq d₂)
          | inj₂ ¬rs
          = ⊥-elim (¬rs (proj₁ (inv2P e e′ u₂ v₂ d₂ eq le)))
  buildP (none noq) = ⊥-elim (noq seedR seed∈ seed-P)

-- the §6.3 rule READY FOR THE DISPATCH: the left factor is decided
--   star-free by `sf?` and DOES have an ordered pair (the `rp?` witness
--   is BOTH the seed and the completeness input — its trees range over
--   every pair of the left, `allPairs`); no status of the left is
--   asked for, and every other left is left to the other rules.
-- Used by: ●-goM-r0.
●-min-pair-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( kl : Maybe ( KGap l ) ) → ( ks : KGap s )
  → Maybe ( MGP ( l ● s ` loc ) )
●-min-pair-go {s} {loc} l kl ks with sf? l | rp? l
...   | yes sf | yes rpW = ●-min-pair l s sf loc rpW ks
...   | _      | _       = nothing

-- the last structural clause at a related left: exact distance first,
--   the pair-set spectrum scan at a left built over a star, the
--   star-free enumeration last.
-- Used by: ●-goM-r0.
●-goM-d : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-d {l} {s} {loc} kl p with ●-dist {l} {s} {loc} kl p
... | just m = just ( inj₁ m )
... | nothing with ●-goM-★ {s} {loc} l
...   | just m = just ( inj₁ m )
...   | nothing with sfM-go ( l ● s ` loc )
...     | just k = just k
...     | nothing = nothing

-- the exact lift at a SINGLE-VALUED right factor (flatVal?, MinGap):
-- when every tree of `s` has one flat length and `s` has NO related
-- pair (the complete `rp?`), the node's ordered pairs are exactly the
-- seq₁-lifts of the left's (inv-●-der + the cancelling padding):
-- the left status transports WHOLESALE (mgp-●ˡ-flat / inv-NRP-●ˡ-flat).
-- No window, no distance search, no enumeration. `nothing` only when
-- the left status is unknown — the old dispatch then continues.
-- Used by: ●-goM-r.
●-goM-flat : ∀ { l s : RE } { loc : ℕ } { n : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ¬rs : ¬ ( RP s ) ) → ( flatVal s n )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-flat {l} {s} {loc} {n} (just (inj₁ q)) ¬rs fv
  = just ( inj₁ ( mgp-●ˡ-flat {l} {s} {loc} {n} q ¬rs fv ) )
●-goM-flat {l} {s} {loc} {n} (just (inj₂ ¬ns)) ¬rs fv
  = just ( inj₂ ( λ q → ¬ns ( proj₁ (inv-NRP-●ˡ-flat {l} {s} {loc} {n} ¬rs fv q) ) ) )
●-goM-flat {l} {s} {loc} nothing ¬rs fv = nothing

-- the dispatch before the exact lift: the zero minimum of the RIGHT,
-- then the exact-distance search, the spectrum scan and the star-free
-- enumeration (in ●-goM-d), then the POSITIVE minimum over the
-- star-pair records (§6.2, a bare-star left with a pair-free body and
-- a KNOWN right status), at a PADDED-star left `(m ★) ● r` (§6.2-bis:
-- pair-free body, star-free BOUNDED padding, BOUNDED KNOWN right),
-- THE ZERO AT A PAIR-FREE STAR LEFT OVER ANY DESCRIPTOR-DESCRIBED,
--   PERIODIC RIGHT — THE (63) CRITERION AS A SEARCH RULE. The rule
--   list above reads a zero only through a PUBLISHED CHILD RECORD
--   (`zeroMin? kl/ks`) or through a shape-specific scan; this one
--   CONSTRUCTS the node's zero pair from data: the RIGHT's `Sem-side`
--   descriptor (a period anywhere in its tree — `side-form?`), the
--   star body's pair-freeness (the negative answer of `rp?`), and the
--   engine's `len≥1` for the members-≥-1 bound. `Semilinear
--   cat-zero-pmp?` builds the pair (the (63) meet at `p · d`), and
--   `zero-MGP` settles the record: a gap-0 pair is AUTOMATICALLY
--   minimal, so a criterion zero IS a published minimum — the first
--   search rule whose datum is the criterion's own construction.
--   At a BOUNDED descriptor it declines (the (62) decision is trusted
--   there — its NO needs the right's own zero question, not this
--   data), and at a body WITH pairs the theorem's hypothesis fails.
-- Used by: ●-goM-r0.
●-min-★meet-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : KGap s ) → Maybe ( MGP ( l ● s ` loc ) )
●-min-★meet-go {s} {loc} ( m * nε ` loc₂ ) ks with cat-zero-pmp? m nε loc₂ loc s
...   | just ( q , eq ) = just ( zero-MGP q eq )
...   | nothing         = nothing
●-min-★meet-go {s} {loc} l ks = nothing

-- at a TRAILING-STAR left `X ● (m ★)` (§6.2-ter: PAIR-FREE spine X,
-- pair-free body m, BOUNDED KNOWN right), at the same shape with a
-- STAR-FREE spine that HAS related pairs (§6.2-quater: pair-set pool
-- with INDEPENDENT star forests, descended by `dist-ub`, plus the
-- §6.2-ter family, BOUNDED KNOWN right) and over the PAIR-SET pool
-- (§6.3, any
-- star-free left with an ordered pair, against an unbounded right
-- with a PUMP side or a MIXED UNION — one pumped leaf beside
-- bounded branches, possibly nested in the `+` spine — the left's
-- own status is NOT an input there).
-- Used by: ●-goM-r.
●-goM-r0 : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-r0 {l} {s} {loc} kl (just ks) p with zeroMin? ks
... | just ( q , eq ) = just ( inj₁ ( mgp-●-0ʳ {l} {s} {loc} q eq ) )
... | nothing with ●-goM-d {l} {s} {loc} kl p
...   | just k = just k
...   | nothing with ●-min-★-go {s} {loc} l ks
...     | just m  = just ( inj₁ m )
...     | nothing with ●-min-★seq-go {s} {loc} l ks
...       | just m  = just ( inj₁ m )
...       | nothing with ●-min-★tail-go {s} {loc} l ks
...         | just m  = just ( inj₁ m )
...         | nothing with ●-min-★spine-go {s} {loc} l ks
...           | just m  = just ( inj₁ m )
...           | nothing with ●-min-★meet-go {s = s} {loc = loc} l ks
...             | just m  = just ( inj₁ m )
...             | nothing with ●-min-pair-go {s} {loc} l kl ks
...             | just m  = just ( inj₁ m )
...             | nothing = nothing
●-goM-r0 {l} {s} {loc} kl nothing p = ●-goM-d {l} {s} {loc} kl p

-- the rest of the `●` dispatch at a related left: FIRST the exact
-- single-valued-right-factor lift; else the dispatch above.
-- Used by: ●-goM.
●-goM-r : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-r {l} {s} {loc} kl ks p with rp? s | flatVal? s
...   | no ¬rs | just ( n , fv )
    with ●-goM-flat {l} {s} {loc} {n} kl ¬rs fv
...     | just k = just k
...     | nothing = ●-goM-r0 {l} {s} {loc} kl ks p
●-goM-r {l} {s} {loc} kl ks p | _ | _ = ●-goM-r0 {l} {s} {loc} kl ks p

-- the `●` dispatch at a RELATED left factor (the item-1(b) shape): a
-- zero minimum of the LEFT propagates through seq₁ (mgp-●-0), a zero
-- minimum of the RIGHT propagates through seq₂ (mgp-●-0ʳ), the
-- exact-distance rule (●-dist) balances a related left pair across the
-- right factor — all without a window and without the enumeration,
-- because a gap-0 pair is automatically minimal; otherwise the exact
-- star-free search answers the node when it is star-free. The child
-- statuses and the `rp?` witness are passed in (KnownM? is not yet in
-- scope here).
-- Used by: KnownM?.
●-goM : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM {l} {s} {loc} (just kl) ks p with zeroMin? kl
... | just ( q , eq ) = just ( inj₁ ( mgp-●-0 {l} {s} {loc} q eq ) )
... | nothing = ●-goM-r {l} {s} {loc} (just kl) ks p
●-goM {l} {s} {loc} nothing ks p = ●-goM-r {l} {s} {loc} nothing ks p

-- the §6.2-quinquies DISPATCH RULE, ready for the oracle: at a
--   left-nested spine ` ( x ● y ` loc₂ ) ● s ` loc` the BRIDGE turns
--   the node into ` x ● ( y ● s ` loc ) ` loc₂` — one peel at a
--   time: the recursion first computes a status of the ACCUMULATOR
--   ` y ● s ` loc` (the new right factor at the inner step — the
--   right status is PRODUCED by the recursion, not an input), then
--   runs itself at ` x ● ( y ● s ) `, and both verdicts come back
--   through the bridge (`mgp-inv-assoc` for a record, `rn3-NRP` for
--   the empty verdict). When the far left is a `+`, ` ( a + b ` loc₂ ) `,
--   the §6.2-sexies BRIDGE instead distributes the right factor into
--   the branches: the rule recurses at ` a ● s ` and ` b ● s ` (the
--   far left strictly decreasing — the recursion's own descent), the
--   two statuses compose through the `+` dispatch `+-goM` (the proven
--   window fold — it contributes the CROSS pairs between the
--   branches), and the verdict comes back through `mgp-ldist`/
--   `rdist-NRP`; if the composition declines the plain chain runs at
--   this node anyway. When the left is NO LONGER a `●` or a `+` the
--   plain chain runs at the accumulated node with the accumulated
--   status — with the far left's OWN status DON'T-KNOW, so an inner
--   chain is weaker than the outer one. At a top-level non-`●` left
--   the rule repeats work the oracle's chain already did (with a
--   weaker left status): it adds nothing there, the base clause
--   exists for the recursion.
-- Used by: KnownM?.
●-min-★rn-go : ∀ { s : RE } { loc : ℕ }
  → ( l : RE ) → ( ks : Maybe ( KGap s ) ) → Maybe ( KGap ( l ● s ` loc ) )
●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) ks with ●-min-★rn-go {s} {loc} y ks
...   | nothing = nothing
...   | just ksr with ●-min-★rn-go {s = ( y ● s ` loc )} {loc = loc₂} x (just ksr)
...     | nothing          = nothing
...     | just (inj₁ m)    = just (inj₁ (mgp-inv-assoc {x} {y} {s} {loc₂} {loc} m))
...     | just (inj₂ ¬nrp) =
          just (inj₂ (λ q → ¬nrp (rn3-NRP {x} {y} {s} {loc₂} {loc} q)))
●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) ks
    with rp? ( a + b ` loc₂ ) | ●-min-★rn-go {s} {loc} a ks
    | ●-min-★rn-go {s} {suc loc} b ks
...   | no ¬rl | _  | _
    = ●-go {( a + b ` loc₂ )} {s} {loc} ¬rl ks
...   | yes rl | qa | qb with +-goM {l = ( a ● s ` loc )}
                                   {s = ( b ● s ` suc loc )}
                                   {suc (suc loc)} qa qb
...   | just (inj₁ m)    =
        just (inj₁ (mgp-ldist {a} {b} {s} {loc₂} {loc} {loc} {suc loc}
                           {suc (suc loc)} m))
...   | just (inj₂ ¬nrp) =
        just (inj₂ (λ q → ¬nrp (rdist-NRP {a} {b} {s} {loc₂} {loc} {loc}
                                          {suc loc} {suc (suc loc)} q)))
...   | nothing = ●-goM-r0 {( a + b ` loc₂ )} {s} {loc} nothing ks rl
●-min-★rn-go {s} {loc} l ks with rp? l
...   | no ¬rl = ●-go {l} {s} {loc} ¬rl ks
...   | yes rl = ●-goM-r0 {l} {s} {loc} nothing ks rl

-- Purpose: the KNOWN MGP status of a regex, computed: star-free gets
--   the exact finite search (both verdicts); a star root always HAS
--   the star minimum (MinGap §6); ● over a derivation-free left
--   composes in BOTH right directions (●-go); at ● with a RELATED
--   left a ZERO minimum of EITHER factor settles the node (●-goM /
--   mgp-●-0 through seq₁, ●-goM-r / mgp-●-0ʳ through seq₂), else the
--   EXACT-DISTANCE rule (●-dist, §6.1) balances a related left pair —
--   including a DEFICIT pair no minimum carries — against a tree pair
--   of the right factor (witnesses: the pair-distance decision over
--   the right's length description (Semilinear §8), else the complete
--   tree test `at-dec` at the fixed anchors), and otherwise the exact
--   star-free search answers a star-free node; else at a bare-star
--   left with a pair-free body and a BOUNDED known right status the
--   POSITIVE-minimum record scan of §6.2 (`●-min-★`) computes the
--   node — the §6.2-quinquies BRIDGE (`●-min-★rn-go`) FIRST peels a
--   left-nested `●` spine one factor at a time (the tree maps
--   `rn3`/`ln3` are a length-preserving order ISOMORPHISM, a local
--   copy of PDInstance's `inv-assoc`), so the scan runs at the bare
--   star over the accumulated right factor and the verdict — record
--   or emptiness — comes back through `mgp-inv-assoc`/`rn3-NRP`
--   (§7 `mgap-rn-2p`, `mgap-rn-3p`: ANY number of padding factors)
--   and, at a `+` far left, the §6.2-sexies DIST bridge
--   (`rdist`/`ldist`) right-distributes the accumulated factor into
--   the branches, merges the branch statuses through `+-goM` and
--   carries the verdict back (`mgp-ldist`/`rdist-NRP`,
--   §7 `mgap-dist-1`, `mgap-dist-2`);
--   else at a STAR-FREE left — EVERY one of its ordered pairs,
--   LENGTH-ORDERED or DEFICIT — and an UNBOUNDED right with a PUMP
--   side, or a MIXED UNION — one pumped leaf beside bounded branches,
--   possibly nested in the `+` spine — the
--   PAIR-SET scan of §6.3 (`●-min-pair`) computes it (the left's
--   pairs against right trees up to `hb + per · suc (maxLen l)` at a
--   single pump, `(hb ⊔ ub) + per · suc (maxLen l)` at a mixed
--   union, `ub` the merged bound of all bounded branches — complete
--   by `dist-ub` and `dist-ge`);
--   + composes through the window decision when either
--   side is bounded, and takes gap 0 from a ZERO minimum whenever one
--   is in reach (mgp-+-0: the ε-cross pair of two ε-trees;
--   mgp-+ˡ0/mgp-+ʳ0: lifting a child's zero minimum). The
--   both-UNBOUNDED cross window at + is DECIDED too: `+-ub` runs the
--   window through the description engine (`WindowSide?`, scan bound
--   `pair₂-ub` — Semilinear's wiring for two unbounded sides).
--   nothing =
--   DON'T-KNOW: NO constructed shape reaches it now — the last one
--   pinned (§7 (25): a `+` of two UNBOUNDED children whose sides are
--   BOTH published — as concatenation sides — with both minima `1` so
--   no zero arm fires, the window at that pair of concatenation
--   sides) PUBLISHES now: `win-cc` decides that window from the two
--   sides' descent data (Semilinear §8) and the node answers `0`,
--   while the §7 (21) battery
--   runs every other constructor combination — `+` at pump×pump sides
--   with no zero
--   minimum either side, `+` with an EMPTY-verdict child, `●` over
--   bare-pump, mixed-union and two-pump-union rights, deep bridge
--   peels into UNBOUNDED accumulated rights, stars inside `+`
--   branches and over pair-carrying `+` bodies, RP-free `●` lefts
--   over star-containing rights — and every one of those publishes a
--   verdict, several at EXACT values. The totality picture (§6
--   TOTALITY-M): the star row, the derivation-free-left `●` row, the
--   star-free fallback and the `+` row (the blanket `+-row`, no
--   hypothesis; `+-rowM` is its weakening) are CLOSED outright. The ENGINE gap of the previous
--   increments is CLOSED: the "sides the descriptor does not compute"
--   gap of §7 (24) was closed by the `⊕` arm (composition +
--   componentwise windows), and the window decision at a PAIR of
--   concatenation sides, §7 (25), by the sides' descent data
--   (`desc-cls`/`win-cc`, Semilinear §8). NO constructed `+` node
--   declines at the oracle any more. The blanket `+` row is a THEOREM
--   now (`+-row`, §6 TOTALITY-M): the `+-ub` window leaf is total at
--   EVERY pair of published sides (`WindowS?-just` →
--   `minDiff-ub?-just`, Semilinear §8/§9), and a DECLINED-side child
--   never reaches that leaf — the no-side theorem (a declined side
--   forces a star below, the star's swap pair reads key 0, the zero
--   arms pre-empt the scan). What remains open is one PROOF gap, the
--   RELATED-left `●` row (the star-position
--   analysis, the §7 (21)-(22) audit promoted to a proof); a ● whose balance search (the fixed
--   minTree anchors, §6.1) found no pair of right trees at the needed
--   distance, whose pair-set spectrum scan (§6.1, `●-mult`) found
--   none either — the scan RUNS at every left that syntactically
--   reaches a star (the core search `CT?`) and answers unconditionally
--   at a PUMPED side, so a refutation there needs a BOUNDED right —,
--   whose node is not star-free, and to which neither
--   record scan applies (§6.2 needs a bare star over a pair-free body
--   with a BOUNDED right — the bridge reaches that shape through ANY
--   `●` spine, and the §6.2-sexies BRIDGE descends a `+` at the far
--   end: the right factor distributes into the branches
--   (`rdist`/`ldist`, a path-relabeling order ISOMORPHISM), `+-goM`
--   composes the branch statuses — the CROSS pairs between branches
--   enter there — and `mgp-ldist`/`rdist-NRP` carry either verdict
--   back (§7 `mgap-dist-1`, `mgap-dist-2`); what still stalls there
--   is a branch whose OWN status declines — and NO such branch is
--   constructible at a BOUNDED right: star-free branches are exact-
--   decided, a star over a pair-CARRYING body reads 0 (its swap pair)
--   and the zero lifts through every rule above, a star over a
--   pair-FREE body is §6.2 through the recursion (§7 (22));
--   §6.2-ter needs a PAIR-FREE spine beside a
--   bare star over a pair-free body, with a BOUNDED known right;
--   §6.2-quater is §6.2-ter with the spine's pair-freeness RELAXED
--   to having an ordered pair (PAIR-SET records with two independent
--   star forests, the same BOUNDED known right); §6.3 needs a star-free left and a right
--   whose side is a PUMP or a MIXED UNION whose branches hold exactly
--   ONE pumped leaf — a nested `+` spine is walked by `mix-union?`;
--   the MON side — a star at the head of the right's `●`-spine,
--   `m★ ● r` — is FLATTENED to a PUMP by `Sem-side` (`mon-side`),
--   so it is covered (§7 `KnownM-●-monright` reads the POSITIVE
--   minimum `1` at exactly that shape);
--   a side with TWO pumped leaves needs no scan (its MGP is 0 and
--   the zero rule settles the node, §7 `mgap-●-mix₅`); a side with
--   no computable description is not reached, and a CONCATENATION
--   side (`sdd-cat`, Semilinear `⊕`) is declined by `●-mult` — its
--   values are sums of one value per component, so the union split
--   the scan walks does not apply (and `●-min-pair`'s union dispatch
--   reads the right as a `+` REGEX, `mix-union? ( s₁ + s₂ ` loc )`, so
--   a mixed union UNDER a concatenation is not seen by it either — but
--   that shape is NOT an open instance: the §7 (28) node
--   ` ( (b●b) + b ) ● ( ((d●d)★ + eee) ● f ) `, whose children both
--   publish with POSITIVE minima, answers through the
--   re-association/distribution bridge instead, at four different
--   taggings — §7 (28), `cgp.robust.greedyposix.SumRow`; MEASURED at
--   six nodes of that right shape, §7 (44): `mix-union?` recognises the
--   union at TOP level and declines on the identical one `●` deep
--   (`g44-mu-is ≡ 4`), the scan follows suit (`g44-pair-is ≡ 4`, the
--   top-level control PUBLISHING where the `●`-deep right declines it),
--   and the gap leaves nothing open — `●-dist` is the first rule to
--   publish at all six (`g44-rule-is ≡ 0`), the bridge publishes at the
--   star-left ones as well (`g44-rn-is ≡ 7`), and the residual
--   conjunction is false everywhere (`g44-resid-is ≡ 0`)); an
--   unknown right
--   status at ● with no balance rule.  A ● over a right factor that is
--   SINGLE-VALUED (every tree has one flat length) and has NO related
--   pair never fails this way: the node's ordered pairs are exactly
--   the seq₁-lifts of the left's, so the left status transports
--   wholesale (`●-goM-flat`) — that is where the left status was
--   before, unknown or not. NONE of these is a star-free node: every
--   dispatch (`●-go`, `●-goM` through `●-goM-d`, and the `+`
--   clause) falls through to the exact star-free search `sfM-go`, so a star-free
--   regex ALWAYS gets a verdict — the empty-family one when no pair of
--   its (complete) tree list passes `nrp?` (§7 `KnownM-sum₄?`,
--   `KnownM-chain`).
-- Used by: mgapSC, the §7 checks, the headline Dec (open).
KnownM? : ( r : RE ) → Maybe ( KGap r )
KnownM? ( m * nε ` loc ) with mgpZ? ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownM? ( l ● s ` loc ) with rp? l | KnownM? l | KnownM? s
... | no ¬rl | _ | ks = ●-go {l} {s} {loc} ¬rl ks
... | yes rp | kl | ks with ●-goM {l} {s} {loc} kl ks rp
...   | just k  = just k
...   | nothing = ●-min-★rn-go {s} {loc} l ks
KnownM? ( l + s ` loc ) with +-goM (KnownM? l) (KnownM? s)
... | just k  = just k
... | nothing = sfM-go ( l + s ` loc )
KnownM? r with sf? r
... | yes sf = just ( sfM r sf )
... | no ¬sf = nothing

-- Purpose: the KNOWN DGP status: star-free exact (both verdicts,
--   MinGap §7), star roots always a DGP (MinGap §6), + unconditionally
--   a DGP once both statuses are known (dgp-+), ● over a
--   derivation-free LEFT factor through the seq₂-lift (dgp-●ʳ — both
--   of its hypotheses, ¬ RP l and Uniq l, are decided by rp?/uniq?),
--   and ● over a SINGLE-VALUED RIGHT factor (flatVal?, `●-goD-flat`):
--   a right DNP pair settles the node at 0 (dgp-●ˡ-flat0), a single-
--   tree right factor transports the left verdict (dgp-●ˡ-uniq /
--   dgp-●ˡ-uniq-no); ● whose RIGHT factor's minimum sits at LONG-GAP 0
--   — that pair is lifted past ANY left tree, the padding CANCELS and 0
--   bounds every long-gap, with NO related-pair test, no uniqueness and
--   no left status asked (`●-goD-0ʳ`/`dgp-●-0ʳ`, the test reads the
--   computed number `dgapP`); and the FIT rule (`●-goD-fit`/
--   `dgp-●-fit`): a ● whose LEFT factor carries a DNP pair publishes a
--   node DGP at 0 as soon as the right factor has two trees whose
--   length difference absorbs that pair's long-gap — the pair lifts at
--   ANY two right trees (MinGap `dnp-●ˡ-pad²`), so the left contributes
--   its PAIR only (not its minimality) and the right contributes only
--   its tree LENGTHS, taken by computation from `bounds`/`minTree`/
--   `bigTree`: the test is `pair difference + minLen ≤ maxLen` at a
--   bounded right and automatic at an UNBOUNDED one; and the MIN rule
--   (`●-goD-min`/`dgp-●-min`): a ● over a BOUNDED right whose OWN
--   minimum `R` satisfies `R ≤ L ∸ M` (`L` the left's published
--   minimum, `M` the right's max length from `bounds`) publishes `R` —
--   the right pair lifts past any left tree with its gap UNCHANGED, and
--   a left pair padded by two right trees loses at most `M` (MinGap
--   `lb-DNP-●`, a two-case inversion needing NO hypothesis on either
--   regex); and the PAIR rule (`●-goD-pairR`/`dgp-●-pairR`/
--   `dgp-●-pairRˡ`), which closes the window the MIN rule leaves: its
--   comparison reads the right factor's WHOLE LENGTH RANGE `M ∸ m` (`m`
--   its MIN length, from `minTree`) instead of `M` — a left pair is
--   padded by TWO right trees, so at most their DIFFERENCE cancels —
--   and publishes the SMALLER family: when `R ≤ L ∸ (M ∸ m)` the right
--   pair lifted past any left tree, else the left record's pair padded
--   at the right factor's two EXTREME trees, a gap EXACTLY `L ∸ (M ∸ m)`
--   (MinGap `lb-DNP-●-pairR`, `∸-ext`, `∸-spread`). These rules are the
--   first D rules at a ● with a STAR-CONTAINING left and a
--   MULTI-VALUED right, and together they make the ● D family TOTAL at a
--   BOUNDED right once BOTH child records CARRY A PAIR (an `inj₁`
--   verdict, not the EMPTY one): either FIT fires or PAIR fires.
--   The exact star-free search (`sfD-go`) is the fallback at the
--   declining dispatches — the RELATED left, a NON-unique
--   derivation-free left (`●-goD`), a right that is not single-valued
--   (`●-goD-flat`) — and `+` when the children do not compose, so a
--   STAR-FREE regex always gets a verdict, DGP record or the statement
--   that no DNP pair exists (§7 `dgap-chain-+`, `dgap-chain`);
--   `●-goD-fit` and `●-goD-min` run only where that search has already
--   been ruled out (a single-valued right whose `dnp?`/`uniq?` tests
--   declined carries an UNKNOWN left status, hence a star).
--   nothing = DON'T-KNOW: it NEVER happens. `KnownD-known` (the
--   TOTALITY block of §6) proves `KnownD? r ≡ nothing → ⊥` for EVERY
--   regex: every clause of the dispatch publishes at every constructor
--   given that its CHILDREN publish, and every answer of every test
--   the clauses run is covered — an EMPTY (`inj₂`) record is a record
--   like any other: the rules that read a left without a pair read a
--   PROVED ¬ DNP (`dgp-●ʳ`/`inv-DNP-●` at a derivation-free left,
--   `dgp-●ˡ-uniq-no` at a single-valued right), and an `inj₂` left
--   with a related pair cannot exist (`RP→DNP`); a right without a
--   pair at a NON-single-valued factor cannot exist (`not-flat→dnp`).
--   So `dgapSC r ≡ nothing` now means exactly: the record is the
--   EMPTY one — the node has NO DNP pair — never a missing record.
--   The window the PAIR rule left at ● is not a numeric one:
--   the former case `M < L ∧ L ∸ M < R` is CLOSED (§7 `dgap-pair-a1`,
--   `dgap-pair-a2` read the two nodes that used to stall at the
--   REACHED left value `L ∸ (M ∸ m) = 1`, and `dgap-pair-r`,
--   `dgap-pair-l` bracket the new comparison at 2 and 1).
-- Used by: dgapSC, the §7 checks, lp-●-dgp inputs.
KnownD? : ( r : RE ) → Maybe ( KLong r )
KnownD? ( m * nε ` loc ) with dgpZ? ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownD? ( l + s ` loc ) with KnownD? l | KnownD? s
... | just kl | just ks = just ( inj₁ ( dgp-+ {l} {s} {loc} kl ks ) )
... | _ | _ = sfD-go ( l + s ` loc )
KnownD? ( l ● s ` loc ) with rp? l | KnownD? l | KnownD? s
... | no ¬rl | kl | ks with ●-goD {l} {s} {loc} ¬rl ks
...   | just k = just k
...   | nothing = ●-goD-tail {l} {s} {loc} kl ks (flatVal? s) (bounds s)
                                        (minTree s)
KnownD? ( l ● s ` loc ) | yes rp | kl | ks with ●-goD-0ʳ {l} {s} {loc} ks
...   | just k  = just k
...   | nothing = ●-goD-tail {l} {s} {loc} kl ks (flatVal? s) (bounds s)
                                        (minTree s)
KnownD? r with sf? r
... | yes sf = just ( sfD r sf )
... | no ¬sf = nothing

-- the computed numbers (mgapAny/dgap-of style).
mgapSC : ( r : RE ) → Maybe ℕ
mgapSC r with KnownM? r
... | nothing = nothing
... | just (inj₁ p) = just ( keyN {r} (proj₁ p) )
... | just (inj₂ ¬q) = nothing

dgapSC : ( r : RE ) → Maybe ℕ
dgapSC r with KnownD? r
... | nothing = nothing
... | just (inj₁ p) = just ( keyD {r} (proj₁ p) )
... | just (inj₂ ¬q) = nothing
```

## 6.1 `●` with a RELATED left factor: the balance equation (§8 item 1(b))

At `(l ● s)` the `seq₁` premise is ONLY a derivation `l ⊢ u > v` — it
places NO condition on the padding — and the record's length field of
the NODE pair is an inequality between the TOTALS. So the whole
`seq₁` family is described by one equation: for a related pair of `l`
(signed length difference `len u ∸ len v`, which may be a DEFICIT pair
`len v > len u` that no published minimum of `l` carries, or an
ordered pair) and ANY pair of trees of `s`,

    (PairU u w , PairU v w′) is an ordered node pair of gap 0
    exactly when   len u + len w ≡ len v + len w′  as numbers.

A gap-0 pair is automatically a MINIMUM (the length field of an `NRP`
bounds its own gap below by `0`), so the equation is the whole rule —
and it is NOT a fold of the children's published minima:

* `ε + (b●b)` has NO ordered pair at all (its only related pair, the
  ε-tree against the `b●b` tree, is a DEFICIT pair `0 < 2`), and
  `(b●b)★` has minimum `2` — yet the balance `0 + 2 = 2 + 0` over the
  star's own minimum pair gives a node pair of gap `0`
  (`mgap-●-def`); likewise `b2b★ ● b2b★` balances at `2 + 0 = 0 + 2`
  (`mgap-●-dist`). The node minimum is CREATED at the node.

The rule `●-bal` implements the equation with the equality TESTED on
computed numbers (`_≟_`, bridged by `flat-PairU-len`), and `●-dist`
SEARCHES for the witnesses — for both left witnesses (the published
minimum when known, and the structural `rp?` witness, which may be a
deficit pair), for each signed difference `g`: FIRST the pair-distance
decision over the right factor's LENGTH DESCRIPTION (`●-pad-sem` →
Semilinear §8 `Dist?` + `realize`), then the fixed-anchor fallback
(one right tree at `minTree s`, the other sought by the complete
tree-existence test `at-dec`). The zero-minimum rules of §6
(`mgp-●-0` through `seq₁`, `mgp-●-0ʳ` through `seq₂`) are the `g = 0`
instances with constructive witnesses and run FIRST; they need no
search at all.

What the witness search does NOT close is the completeness of the
balance question: the balance exists exactly when the LENGTH SET of
`s` realises the PAIR `(n, n + g)` for some signed difference `g` of
a related pair of `l`. `Semilinear` §8 decides that PAIR-DISTANCE
question COMPLETELY at every computable side — bounded scan,
single-pump scan at the head bound (complete by `dist-ub`), and
union crosses by the full union scan (the bounded component's
bound, or the product-period head bound) — so at a right factor
with computable side data a `●-pad-sem` `nothing` is a REFUTATION
for that difference `g`. What keeps the balance question open is
ENUMERATING the differences: the signed differences range over the
PAIR sets of `l`, not its length set (item 1(b), MinGap §7; the
two-dimensional construction is named in Semilinear §9). Note that
the equation itself is ONE-DIMENSIONAL: it constrains only the number
`g = len u ∸ len v`, so a pair set enters only through the differences
it contains, and an enumeration of THOSE reduces the question to the
decidable one above. One such enumeration is implemented below.

One shape skips the enumeration entirely. If `s` is SINGLE-VALUED
(`flatVal?`: one flat length `n` for EVERY tree of `s` — decided for
ε, letters, same-value sums and products; declined for a sum whose
branches disagree; NEVER for a star, whose empty forest and one-tree
forest differ) and has NO related pair (`rp? s = no`), then the
`seq₂` case of `inv-●-der` is impossible and every ordered pair of
the node is a `seq₁`-lift of an ordered pair of `l` — and the
padding CANCELS in the node's length field (`[m+n]∸[m+o]≡n∸o`), so
the node's gaps are exactly the left's. The left status therefore
transports wholesale: `inv-NRP-●ˡ-flat` (inversion, gap-preserving)
and `mgp-●ˡ-flat` (the MGP lifts), used by `●-goM-flat` before the
search. This is not a fold of a published number either — it moves
the whole status, and it decides a node whose left factor is itself
starful: `(b●b)★ ● b` has minimum exactly the star's `2`
(`mgap-●-lift`), which in turn settles the sum
`(b●b)★ ● b + (b + b●b)★` at `0` (`mgap-+-noε`). Its scope is
narrow by construction — a star right factor is never single-valued,
and `flatVal?` declines a sum whose branches disagree on length —
but it decides concatenations over a one-length right factor, the
shape §7's `mgap-+-noε` needs.

The other half of the enumeration question — the PAIR SET of the
LEFT — is tractable for one shape: a star `m ★`, and the same star
followed by one more factor. A related pair of the star whose
derivation reaches the EMPTY forest differs exactly by a FOREST of
body trees, i.e. by a LENGTH of the star, and the length set of the
star is exactly what the length description computes
(`lenSL (m ★) = mon (lenSL m)`). So instead of enumerating the body's
derivations, `●-mult` walks the DESCRIPTION: for every `ℓ` the star
REALISES (`Sem-dec` on `lenSL (m ★)`) it turns a realising forest
into trees (`realize-Tot`), makes it a related pair against the empty
forest (`rp-★-list`, `star-cons-nil` has no premise) and asks the
complete pair-distance decision of the right. That covers every
difference of that form for ANY body, single-valued or not — an earlier
version of this scan could only walk the multiples of one body length
of a `flatVal` body, and it is gone. At a BOUNDED
side (`sdd-bdd u`) a realised distance is at most `u`, so trying all
`ℓ ≤ u` DECIDES the balance question; at a PUMPED side (period `q`)
`q` copies of the SHORTEST body tree is a star length and a multiple
of `q`, so `Dist?`'s iteration branch realises it with no scan; a
UNION side is scanned component-wise. For the padded left
(`(m ★) ● r`) `rp-●-pad` transports the star's witnesses into the
node: both sides are padded with the SAME tree (`anyTree r`),
`seq₁` puts no condition on it, and the padding cancels in the
difference, so the star's differences stay available at the node.
For any deeper left the CORE SEARCH `CT?` generalizes the transports:
it walks the left's `●`/`+` spine to a star (left-most), returns the
core, and builds the witness transport step by step — `rp-●-pad` or
`rp-●-padˡ` through a `●` factor (one `anyTree` of the sibling pads
BOTH sides, `seq₁`/`seq₂` put NO condition on it, the padding cancels
in the difference), `rp-+ˡ`/`rp-+ʳ` through a sum branch (injection,
the difference is untouched). Nothing of any factor on the path is
asked — no pair, no star-freeness — so `CT? l ≡ nothing` exactly when
`l` is STAR-FREE (structural induction: the `●`/`+` clauses recurse
into BOTH factors before declining). The PUMP branch of the scan needs
no finite tree list, so a star-reaching left over an UNBOUNDED right
is now settled at `0` at ANY depth of padding and through any sum
spine (§7 (18) `mgap-●-core2`, `mgap-●-core+` — both answered
`nothing` before this increment; the one-factor shapes stay read back
as §7 (17) and (18)`mgap-●-core1`).

`mgap-●-spectrum` reads the bare-star case the earlier rules must
miss: `b2b★ ● (ε + (b●b)●(b●b))` — the right has lengths `{0,4}`, the
star's own minimum difference `2` is not realised there and the fixed
anchors find nothing, but difference `4` is realised at `(0,4)`, so
`4 + 0 ≡ 0 + 4` gives a node pair of gap `0` and the node minimum is
`0`. `mgap-●-spec-multi` reads the case the old single-length walk
could not even state: left `((b●b) + (b●b●b)) ★`, body lengths
`{2,3}`, against the right `ε + (b●b)●(b●b●b)` of lengths `{0,5}` — the
difference `5` is a forest of two DIFFERENT body trees, and the walk
over the description is what finds it. `mgap-●-spec-seq` and
`mgap-●-spec-seq2` read the padded left:
`(b●b)★ ● b` (and `((b●b) + b)` as the padding factor) against the
same right. The left's published pairs are `seq₁`-lifts of the star's
with difference `2`, which the right does not realise — only the
two-copy forest balances: with a padding tree of length `1` the pair
is `(5, 1)`, the distance `4` is realised at `(0,4)`, and
`5 + 0 ≡ 1 + 4`. Both nodes answered `nothing` before the transport.
What a REFUTATION buys is not a status: with no gap-`0` balance the
minimum is positive, and its value needs a minimum over the PAIR
records of the node. §6.2 implements that for one shape exactly: a
BARE star `m ★` with a pair-free body against a BOUNDED right with
KNOWN status — there the star inversion (`★-der-diff`, `★-min-bound`)
collapses every `seq₁` pair's difference to ONE non-empty forest
weight, so a finite scan over forest weights and right tree pairs is
EXHAUSTIVE and the `seq₂` family is bounded by the right status. The
general min-gap scan over pair sets for any other left is not
implemented. The other two star rules do NOT add a family of
differences to enumerate, and this is worth stating exactly.
`star-head` requires only a body derivation `v₁ >ᵍ v₂` and puts NO
condition on the tails, so `v₁ ∷ v₂ ∷ [] >ᵍ v₂ ∷ v₁ ∷ []` — a gap-`0`
pair (`lift-swap`, MinGap §3, published by `mgpZ?`): a star whose BODY
has a related pair is settled at `0`, and so is any `●` over it
(`mgap-●-bodypair`). When the body has NO related pair, the star
inversion `★-min-bound` says every star derivation is a `star-tail`
spine of equal heads ending in `star-cons-nil` — so its difference IS
a forest weight, and the walked set is the whole difference set of the
star: at a bounded right side the scan is EXHAUSTIVE. What is left at
a star left is therefore only the POSITIVE value after a refutation,
and §6.2 computes exactly that value at the BARE star over a
pair-free body with a bounded right; a left factor that is not built
over a star has no length set to walk at all.

## 6.4 Min-gap fuel for the search's `ShortPair` residual

The `●` residual of the witness search (Descend §7, `sp-●-right`)
consumes an `NRP` pair of the LEFT factor as fuel and asks whether the
right factor's length range absorbs the head pair's gap: the bounded
test is `len u + minLen s < len v + maxLen s`. That test is MONOTONE
in the fuel's gap, but `Descend.nrp?` returns the FIRST pair its
structural rules reach — a sum's inner pair before any outer cross
pair — so a large-gap pair can FAIL the test while another pair of
the same left factor would witness the node. The min-gap status
publishes exactly the better fuel: `KnownM? l = just (inj₁ mgp)`
carries a pair MINIMIZING the gap at `l`, and the test on IT is the
test on every pair (if the minimum pair fails, all fail; and an
`inj₂` status is a COMPLETE refutation — no fuel exists). `minNrp?`
serves the search that fuel, falling back to the structural search
only where the status is unknown; `sp-●-right-min` is the residual
leg using it. Scope: the leg, not the whole search — Descend cannot
import this module (the min-gap machinery imports Descend), so
re-wiring `sp?`/`find-witness?` behind this fuel stays open. The §7
checks exhibit the gap: at `lM = (d³ + d²) ● (e + e²)` the published
minimum is `0` (a `●-dist` balance, `mgap-lM`), the structural pair
has gap `1` and FAILS the bounds test at `rM = c + ε` (range `1`),
and the minimum pair passes it (`resid-lM-new` vs. `resid-lM-old`).

```agda
-- Purpose: the NRP fuel of the ● ShortPair residual, served OPTIMAL
--   first: when the min-gap status of the left is KNOWN its record
--   carries a MINIMAL-gap pair, and the residual's bounds test is
--   monotone in the fuel gap — a failed test at the minimum pair is
--   a failed test at EVERY pair, and an inj₂ status refutes the
--   fuel's existence outright. Only at an unknown status does the
--   structural search stand in.
-- Used by: sp-●-right-min, the §7 checks.
minNrp? : ( r : RE ) → Maybe ( NRP r )
minNrp? r with KnownM? r
... | just (inj₁ mgp) = just ( proj₁ mgp )
... | just (inj₂ ¬nrp) = nothing
... | nothing = nrp? r

-- Purpose: the ● residual leg of the witness search (Descend
--   `sp-●-right`) fed by `minNrp?`. At a left with a KNOWN min-gap
--   status the leg is EXACT for its shape: `nothing` means no
--   seq₁-residual witness exists at the node (no fuel, or no pair
--   of right trees absorbs even the minimum head gap).
-- Used by: the §7 checks (witness and ablation).
sp-●-right-min : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( ShortPair ( l ● s ` loc ) )
sp-●-right-min {l} {s} {loc} = sp-●-right {l} {s} {loc} (minNrp? l)
```

