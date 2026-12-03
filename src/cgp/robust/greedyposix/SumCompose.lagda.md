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

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumCompose where
```

```agda
import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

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
open IsoMod using (Iso; iso)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; anyTree; wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; sp-★-nrp; lp-★-dnp; inv-★-der; tree-≟; dnp-★ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; dec-ᵍ
        ; case-ᵍ-LL; case-ᵍ-RR; case-ᵍ-Pair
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
        ; Closed; head-bdd; dist-ub; dist-ge; d≤p*d)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; length; []; _∷_)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s; _∸_; _≟_; _⊔_)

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
open Product using (Σ; _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; inspect)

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
  = ∈l-++ʳ (∈-pr as bs c b c∈ b∈)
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
...           | nothing with ●-min-pair-go {s} {loc} l kl ks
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
--   the scan walks does not apply; the probe instances of that right
--   shape settle at `0` by the zero rules before the scan, so no
--   battery instance reaches this arm); an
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

## 6.5 The headline: a partial decision procedure (assembly)

`Descend.find-witness?` BUILDS a counterexample when its search finds
one and never decides. This section assembles the same recursion into a
decision procedure with an explicit don't-know:

    dec-Short? : (r) → Maybe (Dec (ShortPair r))
    dec-Long?  : (r) → Maybe (Dec (LongPair r))
    dec-Iso?   : (r) → Maybe (Dec (Iso r))

At `+` the decompositions of Descend §2 are IFFs (`ShortPair-+→`/
`LongPair-+→` and the converse embeddings) and the cross question is
decided by `crossShort?` — so a `+` node is DECIDED whenever both
children are. At `●` the descents `descend-●`/`descendLP-●` are IFFs
as well, and the residual is settled by the status of the LEFT factor:
`KnownM? l = just (inj₁ mgp)` feeds MinGap `resid-●?`, exact at the
MINIMAL pair (its no-side is `resid-no`), and `just (inj₂ ¬nrp)`
refutes the residual because `TopShort● l s` projects to an `NRP l`
(`ts→nrp`); on the long side the SAME two legs run — `KnownD? l =
just (inj₁ dgp)` feeds the exact DUAL test `residLP-●?` (MinGap §6)
and `just (inj₂ ¬dnp)` refutes the residual through `tl→dnp`. At `★`
the normal forms reduce a witness to the body or to
`NormShort`/`NormLong`, and BOTH normal forms carry their leg's fuel
(`ns→fuel`, `nl→dnp`) — so a refutation of the fuel (`KnownM? m =
just (inj₂ ¬nrp)`, `KnownD? m = just (inj₂ ¬dnp)`) refutes the
residual, and the fuel itself builds the witness (`sp-★-nrp`,
`lp-★-dnp`).

An ORACLE never stalls at a STAR-FREE regex: `sfM`/`sfD` are TOTAL in
the record type — the search's `none` case IS the empty-family verdict
(`¬nrp`, `¬dnp`) — and every structural dispatch falls through to them
through `sfM-go`/`sfD-go`. So a `nothing` below always sits above a
STAR-CONTAINING node.

`nothing` is a DON'T-KNOW and it occurs exactly where an input oracle
stalls: at `●` on the SHORT side when `KnownM? l = nothing` (the §8
item 2 shapes); at `●` on the LONG side NEVER from a missing RECORD —
the D records are TOTAL (`KnownD-known`, §6) — and NOT on any numeric
window: with both records CARRYING A PAIR the FIT test or the PAIR rule
answers at a bounded right, and an unbounded right is FIT's case; an
`inj₂` right record is a single-VALUED right (`not-flat→dnp`), covered
by the single-valued dispatch, and an `inj₂` left is transported by
`dgp-●ʳ`/`dgp-●ˡ-uniq-no` — a LONG-side don't-know at `●` can now come
only from the residual witness question itself. The left
status is not an
input when the right factor's minimum sits at long-gap 0
(`●-goD-0ʳ` with `dgp-●-0ʳ`), the record's PAIR alone is enough when
the right's range absorbs its long-gap (`●-goD-fit`/`dgp-●-fit`), the
RIGHT record's minimum is the whole answer when it is the smaller
family (`●-goD-min`/`dgp-●-min`, MinGap `lb-DNP-●`), and the smaller
of the two families is published when the left pair cannot be cancelled
below it (`●-goD-pairR`/`dgp-●-pairR`+`dgp-●-pairRˡ`, MinGap
`lb-DNP-●-pairR`): these four are the D-side routes that work at a
star-containing left with a multi-valued right —
and at the stall inside the exact dual test: when the minimal pair's
long-gap is BELOW the right span and that pair is itself LONGER
(`|v₁| < |u₁|`) — it is a `LongPair` of the left factor, the FIRST
disjunct of `descendLP-●`, not a residual head pair, so the min-gap
record builds no witness and says nothing about the other pairs of the
left factor. THAT case is decided a second time from the FIT record —
the minimal pair among the pairs that DO carry the residual's shape —
whenever `sf? l` says the left's pair list is enumerable (MinGap
`residLP-fit?`, SumCompose `lp-●-go`), so what remains is the same
shape at a STAR-CONTAINING left, where the pair list cannot be
enumerated; `dec-Long?` reaches that case through its own `yes`-leg
(the `minDnp?` fuel) rather than through the residual, and the
refutation side of the test carries no proviso either way (MinGap
`residLP-no`); at `★` when the body's status or fuel is unknown; and
at any node whose sub-search stalls.

The `yes` side of `dec-Iso?` is the constructive half of the
normal-form equivalence: `ᵍ→ᵖ` runs a greedy derivation through the
IDENTICAL posix inner rules (a strictly shorter winner is the
`ShortPair` witness, a strictly longer one is posix `len->`), and
`ᵖ→ᵍ` needs the greedy order DECIDED on the pair: at the posix
`len->` branch the derivation carries no rule structure and "no greedy
derivation" there IS the `LongPair` witness, so that branch goes
through `der-≟`, the pair-wise greedy decision — which recurses on the
TREE shapes (every premise sits on a strict subtree), so unlike
StarFreeDecide `dec-ᵍ` it needs no star-free proof.

```agda
-- helper: a refutation of the node's ShortPair/LongPair restricts to
--   a factor (the converse embeddings read a factor's witness as a
--   node witness).
-- Used by: ᵍⁱ→ᵖⁱ, ᵖⁱ→ᵍⁱ.
sp-no-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l + s ` loc ) → ¬ ShortPair l
sp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (ShortPair-+←ˡ {l} {s} {loc} w)
sp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l + s ` loc ) → ¬ ShortPair s
sp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (ShortPair-+←ʳ {l} {s} {loc} w)
sp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair l
sp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (sp-●-liftL {l} {s} {loc} w)
sp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair s
sp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (sp-●-liftR {l} {s} {loc} w)
sp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ShortPair ( m * nε ` loc ) → ¬ ShortPair m
sp-no-★ {m} {nε} {loc} ¬w w = ¬w (sp-★-lift {m} {nε} {loc} w)
lp-no-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair l
lp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (LongPair-+←ˡ {l} {s} {loc} w)
lp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair s
lp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (LongPair-+←ʳ {l} {s} {loc} w)
lp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair l
lp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (lp-●-liftL {l} {s} {loc} w)
lp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair s
lp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (lp-●-liftR {l} {s} {loc} w)
lp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ LongPair ( m * nε ` loc ) → ¬ LongPair m
lp-no-★ {m} {nε} {loc} ¬w w = ¬w (lp-★-lift {m} {nε} {loc} w)

-- Purpose: the residual records project to the fuel of their leg: a
--   `TopShort●` head pair IS an `NRP` of the left factor (its first
--   three fields), a `TopLong●` head pair IS a `DNP` of it — so a
--   refutation of the fuel refutes the residual.
-- Used by: sp-●-resid?, lp-●-resid?.
ts→nrp : ∀ { l s : RE } → TopShort● l s → NRP l
ts→nrp ( u₁ , ( v₁ , ( d₁ , ( le , _ ) ) ) ) = u₁ , ( v₁ , ( d₁ , le ) )
tl→dnp : ∀ { l s : RE } → TopLong● l s → DNP l
tl→dnp ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , _ ) ) ) ) = u₁ , ( v₁ , ( ¬e , ¬d₁ ) )

-- helper: irreflexivity of the strict order on ℕ (the record length
--   fields are instantiated by the SAME tree in the equal-head case).
-- Used by: nl→dnp, dec-Long? at ε and at a letter.
¬<-refl-ℕ : ∀ { n : ℕ } → ¬ ( n Nat.< n )
¬<-refl-ℕ {zero} ()
¬<-refl-ℕ {suc n} (s≤s h) = ¬<-refl-ℕ h

-- Purpose: the star normal forms carry their leg's fuel. A `NormShort`
--   head pair is either a STRICT pair of the body (a `ShortPair`) or
--   its winner is not shorter (the `NRP` fuel) — the trichotomy of the
--   two head lengths is the whole proof, the record's other fields are
--   not needed. A `NormLong` head pair is a `DNP` of the body: its
--   non-derivation is closed under `star-head`, and EQUAL heads either
--   contradict the record's length field (empty tail) or feed
--   `star-cons-nil` into the `star-tail` premise.
-- Used by: sp-★-no, lp-★-no.
ns→fuel : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NormShort m nε loc → ShortPair m ⊎ NRP m
ns→fuel {m} {nε} {loc} ( w₁ , ( w₂ , ( t , ( d₀ , _ ) ) ) )
  with tri (length (proj₁ (flat {m} w₁))) (length (proj₁ (flat {m} w₂)))
... | inj₁ h = inj₁ ( w₁ , ( w₂ , ( d₀ , h ) ) )
... | inj₂ (inj₁ eq)
    = inj₂ ( w₁ , ( w₂ , ( d₀ , subst (λ z → length (proj₁ (flat {m} w₂)) Nat.≤ z)
                                      (sym eq) ≤-refl ) ) )
... | inj₂ (inj₂ h) = inj₂ ( w₁ , ( w₂ , ( d₀ , <⇒≤ h ) ) )

nl→dnp-t : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  ( w₁ w₂ : U m ) ( t : List (U m) )
  → ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (w₁ ∷ t)
        >ᵍ ListU {m} {nε} {loc} (w₂ ∷ []) )
  → length (proj₁ (flat (ListU {m} {nε} {loc} (w₂ ∷ []))))
      Nat.< length (proj₁ (flat (ListU {m} {nε} {loc} (w₁ ∷ t))))
  → DNP m
nl→dnp-t {m} {nε} {loc} w₁ w₂ [] ¬der hlen = w₁ , ( w₂ , ( no-≡ , no-ᵍ ) )
  where
  no-ᵍ : ¬ ( m ⊢ w₁ >ᵍ w₂ )
  no-ᵍ d₀ = ¬der (GreedyOrder.sub
             (GreedyOrder.star-head {m} {loc} {nε} {w₁} {w₂} {[]} {[]} d₀))
  --   the record's field reads |w₂| < |w₁| at an empty tail (len-single),
  --   and equal heads instantiate it at the SAME tree.
  no-≡ : ¬ ( w₁ ≡ w₂ )
  no-≡ e = ¬<-refl-ℕ
    (subst (λ z → length (proj₁ (flat {m} w₂)) Nat.< length (proj₁ (flat {m} z)))
       e (subst₂ _<_ (len-single {m} {nε} {loc} w₂)
                     (len-single {m} {nε} {loc} w₁) hlen))
nl→dnp-t {m} {nε} {loc} w₁ w₂ ( x ∷ xs ) ¬der hlen = w₁ , ( w₂ , ( no-≡ , no-ᵍ ) )
  where
  no-ᵍ : ¬ ( m ⊢ w₁ >ᵍ w₂ )
  no-ᵍ d₀ = ¬der (GreedyOrder.sub
             (GreedyOrder.star-head {m} {loc} {nε} {w₁} {w₂} {x ∷ xs} {[]} d₀))
  --   equal heads feed `star-cons-nil` into the `star-tail` premise.
  no-≡ : ¬ ( w₁ ≡ w₂ )
  no-≡ e = ¬der (GreedyOrder.sub
             (GreedyOrder.star-tail {m} {loc} {nε} {w₁} {w₂} {x ∷ xs} {[]}
               e (GreedyOrder.sub
                   (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}))))

nl→dnp : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → NormLong m nε loc → DNP m
nl→dnp {m} {nε} {loc} ( w₁ , ( w₂ , ( t , ( ¬der , ( hlen , _ ) ) ) ) )
  = nl→dnp-t {m} {nε} {loc} w₁ w₂ t ¬der hlen

-- Purpose: the no-sides of the exact decompositions (the IFF
--   directions of Descend §2/§4 plus the star normal form).
-- Used by: dec-Short?, dec-Long?.
sp-+-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ CrossShort l s
  → ¬ ShortPair ( l + s ` loc )
sp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with ShortPair-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

sp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ TopShort● l s
  → ¬ ShortPair ( l ● s ` loc )
sp-●-no {l} {s} {loc} ¬l ¬s ¬ts w with descend-● {l} {s} {loc} w
... | inj₁ w′          = ¬l w′
... | inj₂ (inj₁ w′)   = ¬s w′
... | inj₂ (inj₂ ts)   = ¬ts ts

sp-★-no : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ShortPair m → ¬ NRP m → ¬ ShortPair ( m * nε ` loc )
sp-★-no {m} {nε} {loc} ¬sm ¬nrp w with short-★-normalize {m} {nε} {loc} w
... | inj₁ w′ = ¬sm w′
... | inj₂ ns with ns→fuel {m} {nε} {loc} ns
...   | inj₁ w′ = ¬sm w′
...   | inj₂ n  = ¬nrp n

lp-+-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair l → ¬ LongPair s → ¬ CrossShort l s
  → ¬ LongPair ( l + s ` loc )
lp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with LongPair-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

lp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair l → ¬ LongPair s → ¬ TopLong● l s
  → ¬ LongPair ( l ● s ` loc )
lp-●-no {l} {s} {loc} ¬l ¬s ¬tl w with descendLP-● {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ tl) = ¬tl tl

lp-★-no : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ LongPair m → ¬ DNP m → ¬ LongPair ( m * nε ` loc )
lp-★-no {m} {nε} {loc} ¬lm ¬dnp w with long-★-normalize {m} {nε} {loc} w
... | inj₁ w′ = ¬lm w′
... | inj₂ nl = ¬dnp (nl→dnp {m} {nε} {loc} nl)

-- Purpose: the ● residual, DECIDED from the status of the left
--   factor: the min-gap record feeds the exact residual test
--   (`resid-●?`), an `inj₂` status refutes the residual through the
--   projection of its record. On the long side the SAME two legs run
--   through the exact dual test `residLP-●?` (MinGap §6) — plus the
--   `inj₂` refutation. Where THAT test stalls — the minimal pair's
--   long-gap is BELOW the span of s, but the pair is itself LONGER
--   (|v₁| < |u₁|), a LongPair of the left factor and not a residual
--   head pair, so it builds no witness and says nothing about the
--   other pairs of l — the residual is decided a SECOND time from the
--   FIT record: at a STAR-FREE left the pair list is complete, so
--   `residLP-fit?` (MinGap §6) takes the minimal pair AMONG THE PAIRS
--   CARRYING THE RESIDUAL'S SHAPE (|u₁| ≤ |v₁|) and decides the
--   question with NO proviso. What stays open is a star-containing
--   left, whose pair list cannot be enumerated (`sf? l` says no):
--   `dec-Long?` reaches that case through its `yes`-leg (the
--   `minDnp?` fuel), not through the residual. The refutation side
--   carries no proviso in either leg (MinGap `residLP-no`).
-- Used by: dec-Short?, dec-Long?.
sp-●-resid? : ∀ { l s : RE } → Maybe ( Dec ( TopShort● l s ) )
sp-●-resid? {l} {s} with KnownM? l
... | just (inj₁ mgp) = just (resid-●? {l} {s} mgp (bounds s))
... | just (inj₂ ¬nrp) = just (no (λ ts → ¬nrp (ts→nrp ts)))
... | nothing = nothing

-- the min-gap record first (cheap), and where that exact test stalls
--   (a minimal pair WITHOUT the residual's shape) the FIT record at a
--   star-free left (see the header above).
lp-●-go : ∀ { l s : RE } → ( dgp : DGP l ) → Maybe ( Dec ( TopLong● l s ) )
lp-●-go {l} {s} dgp with residLP-●? {l} {s} dgp (bounds s)
...   | just d = just d
...   | nothing with sf? l
...     | yes sf = just (residLP-fit? {l} {s} sf (bounds s))
...     | no ¬sf = nothing

lp-●-resid? : ∀ { l s : RE } → Maybe ( Dec ( TopLong● l s ) )
lp-●-resid? {l} {s} with KnownD? l
... | just (inj₁ dgp) = lp-●-go dgp
... | just (inj₂ ¬dnp) = just (no (λ tl → ¬dnp (tl→dnp tl)))
... | nothing = nothing

-- Purpose: the DNP fuel of the ● LongPair residual leg, served
--   OPTIMAL first (the mirror of `minNrp?`: the leg's bounds test is
--   monotone in the long-gap). NOT exact at a `just (inj₁ …)` status
--   — a `nothing` from the leg at a KNOWN status is only the failure
--   of the minimal pair, not a refutation of the shape.
-- Used by: dec-Long?.
minDnp? : ( r : RE ) → Maybe ( DNP r )
minDnp? r with KnownD? r
... | just (inj₁ dgp) = just ( proj₁ dgp )
... | just (inj₂ ¬dnp) = nothing
... | nothing = dnp? r

-- helper: the star case of the pair-wise order decision (inv-★-der
--   lists the only two rules at a cons/cons pair) and the absurd
--   inversion at an empty LEFT forest.
-- Used by: der-≟ at ★.
case-ᵍ-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { x y : U m } { xs ys : List (U m) }
  → Dec ( m ⊢ x >ᵍ y )
  → Dec ( x ≡ y )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} xs >ᵍ ListU {m} {nε} {loc} ys )
  → Dec ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
          >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (yes d) _ _
  = yes (GreedyOrder.sub (GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} d))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (yes d₂)
  = yes (GreedyOrder.sub (GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e d₂))
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (no ¬e) _ = no ¬der-cons
  where
  ¬der-cons : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
                 >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  ¬der-cons dᵍ with inv-★-der {m} {nε} {loc} {x} {y} {xs} {ys} dᵍ
  ... | inj₁ d₀      = ¬d d₀
  ... | inj₂ (e , _) = ⊥-elim (¬e e)
case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys} (no ¬d) (yes e) (no ¬d₂) = no ¬der-tail
  where
  ¬der-tail : ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} (x ∷ xs)
                 >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
  ¬der-tail dᵍ with inv-★-der {m} {nε} {loc} {x} {y} {xs} {ys} dᵍ
  ... | inj₁ d₀      = ¬d d₀
  ... | inj₂ (_ , d₂) = ¬d₂ d₂

no-ᵍ-nil-cons : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } { y : U m } { ys : List (U m) }
  → ¬ ( ( m * nε ` loc ) ⊢ ListU {m} {nε} {loc} []
        >ᵍ ListU {m} {nε} {loc} (y ∷ ys) )
no-ᵍ-nil-cons (GreedyOrder.sub ())

-- Purpose: the GREEDY order on a FIXED pair of parse trees, decided at
--   every regex. StarFreeDecide `dec-ᵍ` needs a star-free proof
--   because it recurses on the regex; this decision recurses on the
--   TREE shapes — seq₁/choice-ll/choice-rr/star-head sit on the head
--   pair, seq₂/star-tail on tree equality (`_⊢_≟_`) and the tails —
--   and every premise sits on a strict subtree, so the star case is
--   covered. At a star a cons/nil pair is related by `star-cons-nil`
--   and a nil/cons or nil/nil pair by no rule (absurd inversion).
-- Used by: ᵖ→ᵍ (the posix→greedy half of the Iso certificate), §7.
der-≟ : ( r : RE ) → ( u v : U r ) → Dec ( r ⊢ u >ᵍ v )
der-≟ ε EmptyU EmptyU = no (no-RP-ε EmptyU EmptyU)
der-≟ ( $ c ` loc ) (LetterU c) (LetterU .c)
  = no (no-RP-$ (LetterU c) (LetterU c))
der-≟ ( l + s ` loc ) (LeftU x) (LeftU y)
  = case-ᵍ-LL {l} {s} {loc} {x} {y} (der-≟ l x y)
der-≟ ( l + s ` loc ) (LeftU x) (RightU y)
  = yes (GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc} {x} {y}))
der-≟ ( l + s ` loc ) (RightU x) (LeftU y) = no no-ᵍ-+RL
der-≟ ( l + s ` loc ) (RightU x) (RightU y)
  = case-ᵍ-RR {l} {s} {loc} {x} {y} (der-≟ s x y)
der-≟ ( l ● s ` loc ) (PairU u₁ u₂) (PairU v₁ v₂)
  = case-ᵍ-Pair {l} {s} {loc} {u₁} {v₁} {u₂} {v₂}
      (der-≟ l u₁ v₁) (l ⊢ u₁ ≟ v₁) (der-≟ s u₂ v₂)
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} [])
  = yes (GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}))
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} []) (ListU {m} {nε} {loc} (y ∷ ys))
  = no (no-ᵍ-nil-cons {m} {nε} {loc} {y} {ys})
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} []) (ListU {m} {nε} {loc} [])
  = no (no-ᵍ-nil-nil {m} {nε} {loc})
der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} (x ∷ xs)) (ListU {m} {nε} {loc} (y ∷ ys))
  = case-ᵍ-★ {m} {nε} {loc} {x} {y} {xs} {ys}
      (der-≟ m x y) (m ⊢ x ≟ y)
      (der-≟ ( m * nε ` loc ) (ListU {m} {nε} {loc} xs)
                         (ListU {m} {nε} {loc} ys))

-- Purpose: the constructive half of the normal-form equivalence: a
--   refutation of BOTH counterexample normal forms builds an `Iso`
--   certificate. The greedy→posix half maps the derivation through
--   the identical inner rule sets (a strictly shorter winner is the
--   `ShortPair` witness, a strictly longer one is posix `len->`); the
--   posix→greedy half decides the greedy order at the `len->` branch,
--   where the absence of a derivation IS the `LongPair` witness, and
--   maps the inner derivation at the `len-≡` branch.
-- Used by: dec-Iso?.
-- Proof idea: mutual structural recursion on the derivation; the
--   sub-regex refutations come from the factor transfers sp-no-*/
--   lp-no-*.
mutual
  ᵍ→ᵖ : ∀ { r : RE } → ( ¬sp : ¬ ShortPair r ) → ∀ { u v : U r }
    → ( r ⊢ u >ᵍ v ) → r ⊢ u >ᵖ v
  ᵍ→ᵖ {r} ¬sp {u} {v} (GreedyOrder.sub dⁱ)
    with tri (length (proj₁ (flat u))) (length (proj₁ (flat v)))
  ... | inj₁ h = ⊥-elim (¬sp (u , ( v , ( (GreedyOrder.sub dⁱ) , h ) ) ))
  ... | inj₂ (inj₁ eq) = PosixOrder.len-≡ eq (ᵍⁱ→ᵖⁱ ¬sp dⁱ)
  ... | inj₂ (inj₂ h)  = PosixOrder.len-> h

  ᵍⁱ→ᵖⁱ : ∀ { r : RE } → ( ¬sp : ¬ ShortPair r ) → ∀ { u v : U r }
    → GreedyOrder._⊢_>ⁱ_ r u v → PosixOrder._⊢_>ⁱ_ r u v
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {LeftU x} {LeftU y} (GreedyOrder.choice-ll d₁)
    = PosixOrder.choice-ll {l} {s} {loc} {x} {y} (ᵍ→ᵖ (sp-no-+ˡ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {LeftU x} {RightU y} GreedyOrder.choice-lr
    = PosixOrder.choice-lr {l} {s} {loc} {x} {y}
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {RightU x} {LeftU y} ()
  ᵍⁱ→ᵖⁱ {r = l + s ` loc} ¬sp {RightU x} {RightU y} (GreedyOrder.choice-rr d₁)
    = PosixOrder.choice-rr {l} {s} {loc} {x} {y} (ᵍ→ᵖ (sp-no-+ʳ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l ● s ` loc} ¬sp {PairU u₁ u₂} {PairU v₁ v₂} (GreedyOrder.seq₁ d₁)
    = PosixOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} (ᵍ→ᵖ (sp-no-●ˡ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = l ● s ` loc} ¬sp {PairU u₁ u₂} {PairU v₁ v₂} (GreedyOrder.seq₂ e d₂)
    = PosixOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e (ᵍ→ᵖ (sp-no-●ʳ ¬sp) d₂)
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} []}
      GreedyOrder.star-cons-nil
    = PosixOrder.star-cons-nil {m} {loc} {nε} {x} {xs}
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (GreedyOrder.star-head d₁)
    = PosixOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} (ᵍ→ᵖ (sp-no-★ ¬sp) d₁)
  ᵍⁱ→ᵖⁱ {r = m * nε ` loc} ¬sp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (GreedyOrder.star-tail e d₂)
    = PosixOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e (ᵍ→ᵖ ¬sp d₂)

mutual
  ᵖ→ᵍ : ∀ { r : RE } → ( ¬lp : ¬ LongPair r ) → ∀ { u v : U r }
    → ( r ⊢ u >ᵖ v ) → r ⊢ u >ᵍ v
  ᵖ→ᵍ {r} ¬lp {u} {v} (PosixOrder.len-> h) with der-≟ r u v
  ... | yes d = d
  ... | no ¬d = ⊥-elim (¬lp (u , ( v , ( ¬d , h ) ) ))
  ᵖ→ᵍ {r} ¬lp {u} {v} (PosixOrder.len-≡ eq dⁱ) = GreedyOrder.sub (ᵖⁱ→ᵍⁱ ¬lp dⁱ)

  ᵖⁱ→ᵍⁱ : ∀ { r : RE } → ( ¬lp : ¬ LongPair r ) → ∀ { u v : U r }
    → PosixOrder._⊢_>ⁱ_ r u v → GreedyOrder._⊢_>ⁱ_ r u v
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {LeftU x} {LeftU y} (PosixOrder.choice-ll d₁)
    = GreedyOrder.choice-ll {l} {s} {loc} {x} {y} (ᵖ→ᵍ (lp-no-+ˡ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {LeftU x} {RightU y} PosixOrder.choice-lr
    = GreedyOrder.choice-lr {l} {s} {loc} {x} {y}
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {RightU x} {LeftU y} ()
  ᵖⁱ→ᵍⁱ {r = l + s ` loc} ¬lp {RightU x} {RightU y} (PosixOrder.choice-rr d₁)
    = GreedyOrder.choice-rr {l} {s} {loc} {x} {y} (ᵖ→ᵍ (lp-no-+ʳ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l ● s ` loc} ¬lp {PairU u₁ u₂} {PairU v₁ v₂} (PosixOrder.seq₁ d₁)
    = GreedyOrder.seq₁ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} (ᵖ→ᵍ (lp-no-●ˡ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = l ● s ` loc} ¬lp {PairU u₁ u₂} {PairU v₁ v₂} (PosixOrder.seq₂ e d₂)
    = GreedyOrder.seq₂ {l} {s} {loc} {u₁} {v₁} {u₂} {v₂} e (ᵖ→ᵍ (lp-no-●ʳ ¬lp) d₂)
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} []}
      PosixOrder.star-cons-nil
    = GreedyOrder.star-cons-nil {m} {loc} {nε} {x} {xs}
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (PosixOrder.star-head d₁)
    = GreedyOrder.star-head {m} {loc} {nε} {x} {y} {xs} {ys} (ᵖ→ᵍ (lp-no-★ ¬lp) d₁)
  ᵖⁱ→ᵍⁱ {r = m * nε ` loc} ¬lp {ListU {m} {nε} {loc} (x ∷ xs)} {ListU {m} {nε} {loc} (y ∷ ys)}
      (PosixOrder.star-tail e d₂)
    = GreedyOrder.star-tail {m} {loc} {nε} {x} {y} {xs} {ys} e (ᵖ→ᵍ ¬lp d₂)

-- Purpose: the SHORT half of the headline: a partial decision of the
--   counterexample normal form. COMPLETE at ε and at a letter (no
--   related pair), at `+` whenever both children are (the exact
--   decomposition + `crossShort?`), at `★` whenever the body is
--   decided and its fuel STATUS is known (the normal form carries the
--   fuel), and at `●` whenever the children are decided and the
--   residual is (the min-gap status of the left, or a witness from the
--   fueled leg). The `yes` sides need no completeness: every branch
--   constructs its witness.
-- Used by: dec-Iso?, §7.
dec-Short? : ( r : RE ) → Maybe ( Dec ( ShortPair r ) )
dec-Short? ε = just (no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-ε u v dᵍ))
dec-Short? ( $ c ` loc )
  = just (no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-$ u v dᵍ))
dec-Short? ( l + s ` loc ) with dec-Short? l | dec-Short? s | crossShort? {l} {s}
... | just (yes w) | _ | _ = just (yes (ShortPair-+←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (ShortPair-+←ʳ {l} {s} {loc} w))
... | _ | _ | yes cx = just (yes (ShortPair-+←× {l} {s} {loc} cx))
... | just (no ¬l) | just (no ¬s) | no ¬cx = just (no (sp-+-no {l} {s} {loc} ¬l ¬s ¬cx))
... | _ | _ | _ = nothing
dec-Short? ( l ● s ` loc ) with dec-Short? l | dec-Short? s | sp-●-resid? {l} {s}
... | just (yes w) | _ | _ = just (yes (sp-●-liftL {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (sp-●-liftR {l} {s} {loc} w))
... | _ | _ | just (yes ts) = just (yes (TopShort-●→ {l} {s} {loc} ts))
... | just (no ¬l) | just (no ¬s) | just (no ¬ts) = just (no (sp-●-no ¬l ¬s ¬ts))
... | _ | _ | _ = nothing
dec-Short? ( m * nε ` loc ) with dec-Short? m | KnownM? m | nrp? m
... | just (yes w) | _ | _ = just (yes (sp-★-lift {m} {nε} {loc} w))
... | _ | just (inj₁ mgp) | _ = just (yes (sp-★-nrp {m} {nε} {loc} (proj₁ mgp)))
... | _ | _ | just n = just (yes (sp-★-nrp {m} {nε} {loc} n))
... | just (no ¬m) | just (inj₂ ¬nrp) | _ = just (no (sp-★-no {m} {nε} {loc} ¬m ¬nrp))
... | _ | _ | _ = nothing

-- Purpose: the LONG half of the headline: the same recursion on the
--   dual normal form. COMPLETE at ε and at a letter (the single tree
--   of those indices has no strict pair), at `+` whenever both
--   children are, at `★` whenever the body is decided and its DNP fuel
--   status is known; at `●` the residual runs on the left factor's
--   DGP status exactly as the short leg does — the min-diff record
--   feeds the exact dual test `residLP-●?` (its refutation carries no
--   proviso, its witness needs the record's length shape) and a
--   `¬ DNP` status refutes the residual through `tl→dnp`; where THAT
--   test stalls — the minimal record LACKS the shape — the FIT record
--   answers it at a STAR-FREE left (`residLP-fit?`, MinGap §6, no
--   proviso). So only an unknown status, or a STAR-CONTAINING left
--   whose minimal record lacks the shape, leaves the node undecided
--   there.
-- Used by: dec-Iso?, §7.
dec-Long? : ( r : RE ) → Maybe ( Dec ( LongPair r ) )
dec-Long? ε = just (no (λ ( u , ( v , ( ¬d , h ) ) ) → no-LP-ε u v h))
  where
  no-LP-ε : ( u v : U ε ) → length (proj₁ (flat {ε} v)) Nat.< length (proj₁ (flat {ε} u)) → ⊥
  no-LP-ε EmptyU EmptyU h = ⊥-elim (¬<-refl-ℕ h)
dec-Long? ( $ c ` loc ) = just (no (λ ( u , ( v , ( ¬d , h ) ) ) → no-LP-$ u v h))
  where
  no-LP-$ : ( u v : U ( $ c ` loc ) )
    → length (proj₁ (flat { $ c ` loc } v))
      Nat.< length (proj₁ (flat { $ c ` loc } u)) → ⊥
  no-LP-$ (LetterU c) (LetterU .c) h = ⊥-elim (¬<-refl-ℕ h)
dec-Long? ( l + s ` loc ) with dec-Long? l | dec-Long? s | crossShort? {l} {s}
... | just (yes w) | _ | _ = just (yes (LongPair-+←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (LongPair-+←ʳ {l} {s} {loc} w))
... | _ | _ | yes cx = just (yes (LongPair-+←× {l} {s} {loc} cx))
... | just (no ¬l) | just (no ¬s) | no ¬cx = just (no (lp-+-no {l} {s} {loc} ¬l ¬s ¬cx))
... | _ | _ | _ = nothing
dec-Long? ( l ● s ` loc ) with dec-Long? l | dec-Long? s | lp-●-resid? {l} {s}
... | just (yes w) | _ | _ = just (yes (lp-●-liftL {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (lp-●-liftR {l} {s} {loc} w))
... | _ | _ | just (yes tl) = just (yes (TopLong-●→ {l} {s} {loc} tl))
... | just (no ¬l) | just (no ¬s) | just (no ¬tl) = just (no (lp-●-no ¬l ¬s ¬tl))
... | _ | _ | _ = nothing
dec-Long? ( m * nε ` loc ) with dec-Long? m | KnownD? m | minDnp? m
... | just (yes w) | _ | _ = just (yes (lp-★-lift {m} {nε} {loc} w))
... | _ | _ | just dn = just (yes (lp-★-dnp {m} {nε} {loc} dn))
... | just (no ¬m) | just (inj₂ ¬dnp) | _ = just (no (lp-★-no {m} {nε} {loc} ¬m ¬dnp))
... | _ | _ | _ = nothing

-- Purpose: THE HEADLINE, as assembled: `just` exactly where both
--   normal-form questions are answered at the node. A witness of
--   either kind refutes `Iso` (the normal-form implications of
--   IsoCheck §5); two refutations BUILD the certificate (ᵍ→ᵖ, ᵖ→ᵍ).
-- Used by: §7.
dec-Iso? : ( r : RE ) → Maybe ( Dec ( Iso r ) )
dec-Iso? r with dec-Short? r | dec-Long? r
... | just (no ¬sp) | just (no ¬lp)
    = just (yes (iso (λ u → λ v → ( ᵍ→ᵖ ¬sp , ᵖ→ᵍ ¬lp ))))
... | just (yes w) | _ = just (no (noniso₁→¬iso (short→noniso₁ w)))
... | _ | just (yes w) = just (no (noniso₂→¬iso (long→noniso₂ w)))
... | _ | _ = nothing
```

### TOTALITY: every regex gets a D record (`KnownD? r ≢ nothing`)

The §7 (15) audit asked whether `KnownD?` ever answers `nothing`. It
never does — `KnownD-known` below proves it for EVERY regex, by
structural induction through the dispatch: the `+` clause composes, the
`★` clause publishes (`dgpZ-★`), and the `●` clauses publish through
their own dispatches plus the shared TAIL. The induction needs three
exactness facts about the DESCENT, and the tail needs the records taken
APART:

* a related pair of the left is always a DNP pair of a `●`-left
  (`RP→DNP`), so an EMPTY left verdict means a single-tree left
  (`¬DNP→Uniq`) — exactly the shape `●-goD`/`dgp-●ʳ` transports;
* `dnp?` answers NOTHING only at a single-tree STAR-FREE regex
  (`dnp?-chain`) — which is exactly what `●-goD-flat`'s `uniq?` test
  then decides;
* a factor with NO single flat length carries a DNP pair
  (`not-flat→dnp`) — so the tail's FIT/MIN/PAIR chain never faces a
  right record that says "no pair" at a NON-single-valued right: that
  combination cannot happen, and `●-tail-noR` closes it directly.

The tail lemmas take the right factor's THREE COMPUTED inputs
(`flatVal? s`, `bounds s`, `minTree s`) as PARAMETERS — the same values
`KnownD?` passes to `●-goD-tail`. This is not cosmetics: an Agda
with-clause refines only occurrences ALREADY EXPOSED in the goal —
unfolding a call exposes its FIRST group's scrutinees, and a term
inside a helper's selected clause BODY appears only after the group
that selects that body has been matched. So a proof driven through
`●-goD-tail` must abstract one definition layer at a time, and
`bounds s`/`minTree s`, read by THREE rules at three depths, would
reappear unrefined at the second reading. With the values as
parameters the proof splits them ONCE, in the defining clauses, and
every rule then matches on a value the proof has already seen — and
`●-known` below mirrors the `KnownD?` case tree literally: one
with-level per dispatch level, matching only terms the previous
patterns exposed (this is also why its clause heads are written in
full: sibling groups sharing a count mis-associate under dot-syntax),
and `KnownD? s` is matched only WHERE the rules ask for the record.
The records are taken apart the same way: the tail's tests read only
the two PAIRS (`keyD` of the published pairs) and the three computed
values — no test reads a record's minimality proof.

```agda
-- helper: the head of a `just` refutes an equation with `nothing`.
-- Used by: every clause of the totality proofs.
just≢nothing : {A : Set} {x : A} → ¬ ( just x ≡ nothing )
just≢nothing ()

-- Purpose: a RELATED pair is an UNRELATED pair the other way round:
--   `v >ᵍ u` would join `u >ᵍ v` into a cycle, and transitivity plus
--   `>→¬≡` refutes a cycle at REFLEXIVITY (`>-asym`). So the EMPTY D
--   verdict of a `●`-left (the `inj₂` record) is a ¬ DNP witness, and
--   an `RP` witness always makes the left record an `inj₁`.
-- Used by: ¬DNP→Uniq, ●-known.
RP→DNP : ∀ { r : RE } → RP r → DNP r
RP→DNP {r} ( u , ( v , u>v ) )
  = ( v , ( u , ( ( λ e → GreedyOrder.>→¬≡ u>v (sym e) )
                , ( λ d → GreedyOrder.>→¬≡ (GreedyOrder.>-trans u>v d)
                            refl ) ) ) )

-- Purpose: the EMPTY D verdict means ONE TREE: decide the tree pair
--   (`tree-≟`); distinct trees with NO derivation are a DNP pair
--   directly, and two derivations between the same pair contradict
--   `>-asym`. The child verdicts are hypotheses, so this is plain
--   recursion — no equation about a stuck `dnp?` call is ever asked.
-- Used by: ●-known (the `inj₂` left record at a derivation-free left).
¬DNP→Uniq : ( r : RE ) → ¬ DNP r → Uniq r
¬DNP→Uniq r ¬q u v with tree-≟ {r} u v
... | yes e = e
... | no ¬e with der-≟ r u v
...   | no ¬d = ⊥-elim (¬q ( u , ( v , ( ¬e , ¬d ) ) ))
...   | yes d with der-≟ r v u
...     | no ¬d′ = ⊥-elim (¬q (RP→DNP ( u , ( v , d ) )))
...     | yes d′ = ⊥-elim (GreedyOrder.>→¬≡ (GreedyOrder.>-trans d d′)
                                            refl)

-- Purpose: `dnp?` says NOTHING only at a single-tree STAR-FREE regex:
--   the `+` and `★` steps never answer nothing, at `●` a CHILD pair
--   lifts (`dnp-●?`), and two nothing verdicts compose (`uniq-●`,
--   `sf-●`). The pair is what the `●` D tail needs at the right, so
--   this closes the tail's `uniq?`-declined case (`huq`).
-- Used by: ●-known, ★-known.
dnp-●?-neverˡ : ∀ { l s : RE } { loc : ℕ } ( p : DNP l ) ( vs : Maybe (DNP s) )
  → ¬ ( dnp-●? {l} {s} {loc} (just p) vs ≡ nothing )
dnp-●?-neverˡ ( u , ( v , ( ¬e , ¬d ) ) ) vs ()

dnp-●?-neverʳ : ∀ { l s : RE } { loc : ℕ } ( q : DNP s )
  → ¬ ( dnp-●? {l} {s} {loc} nothing (just q) ≡ nothing )
dnp-●?-neverʳ ( u , ( v , ( ¬e , ¬d ) ) ) ()

dnp-★?-never : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } ( v : Maybe (DNP m) )
  → ¬ ( dnp-★? {m} {nε} {loc} v ≡ nothing )
dnp-★?-never (just p) ()
dnp-★?-never nothing ()

dnp?-chain-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dnp? l ≡ nothing ) → Uniq l × StarFree l )
  → ( hs : ( dnp? s ≡ nothing ) → Uniq s × StarFree s )
  → ( en : dnp? ( l ● s ` loc ) ≡ nothing )
  → Uniq ( l ● s ` loc ) × StarFree ( l ● s ` loc )
dnp?-chain-● {l} {s} {loc} hl hs en with dnp? l | dnp? s
... | just p | _ = ⊥-elim (dnp-●?-neverˡ p (dnp? s) en)
... | nothing | just q = ⊥-elim (dnp-●?-neverʳ q en)
... | nothing | nothing
    = ( uniq-● (proj₁ (hl refl)) (proj₁ (hs refl))
      , sf-● (proj₂ (hl refl)) (proj₂ (hs refl)) )

dnp?-chain : ( r : RE ) → ( en : dnp? r ≡ nothing ) → Uniq r × StarFree r
dnp?-chain ε _ = ( uniq-ε , sf-ε )
dnp?-chain ( $ c ` loc ) _ = ( uniq-$ , sf-$ )
dnp?-chain ( l + s ` loc ) en = ⊥-elim (just≢nothing en)
dnp?-chain ( l ● s ` loc ) en = dnp?-chain-● (dnp?-chain l) (dnp?-chain s) en
dnp?-chain ( m * nε ` loc ) en = ⊥-elim (dnp-★?-never (dnp? m) en)

-- Purpose: a factor WITHOUT one flat length carries a DNP pair: at `+`
--   unconditionally (`dnp-+`), at `●` by padding either factor's pair
--   (`dnp-●ˡ-pad`, `dnp-●ʳ-pad-self`), at `★` by the empty forest
--   against one tree (`dnp-★`). This is the EXACTNESS of `flatVal?`:
--   its `nothing` is evidence, not a shrug.
-- Used by: ●-tail-noR, ●-known.
not-flat→dnp-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( flatVal? l ≡ nothing ) → DNP l )
  → ( hs : ( flatVal? s ≡ nothing ) → DNP s )
  → ( en : flatVal? ( l ● s ` loc ) ≡ nothing )
  → DNP ( l ● s ` loc )
not-flat→dnp-● {l} {s} {loc} hl hs en with flatVal? l | flatVal? s
... | nothing | _ = dnp-●ˡ-pad {l} {s} {loc} {anyTree s} (hl refl)
... | just _ | nothing = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (hs refl)
... | just _ | just _ = ⊥-elim (just≢nothing en)

not-flat→dnp : ( r : RE ) → ( en : flatVal? r ≡ nothing ) → DNP r
not-flat→dnp ε ()
not-flat→dnp ( $ c ` loc ) ()
not-flat→dnp ( l + s ` loc ) en = dnp-+ {l} {s} {loc}
not-flat→dnp ( l ● s ` loc ) en = not-flat→dnp-● (not-flat→dnp l)
                                                 (not-flat→dnp s) en
not-flat→dnp ( m * nε ` loc ) en = dnp-★ {m} {nε} {loc}

-- the minimality field of a DGP record, named so a tail lemma can
--   take the PAIR apart (the tail's tests read `keyD` of the pair
--   only, never this field).
-- Used by: ●-tail-pair, ●-tail-noR.
MinRec : ( r : RE ) → DNP r → Set
MinRec r p = ( q : DNP r ) → dgapP r ( proj₁ p , proj₁ (proj₂ p) )
                       Nat.≤ dgapP r ( proj₁ q , proj₁ (proj₂ q) )
```

```agda
-- Purpose: the D tail PUBLISHES whenever the LEFT record carries a
--   PAIR and the right record is an `inj₁`: every test the tail reads
--   answers and every answer is covered — the single-valued rule takes
--   the pair of `dnp? s` or the YES of `uniq? s` (a single-valued
--   right whose search found nothing is SINGLE-TREE, and `huq` says
--   its NO contradicts `dnp?-chain`); the star-free search takes the
--   YES of `sf? (l ● s)`; the FIT rule takes the UNBOUNDED range (the
--   `absorb-tree` exists) and the YES of `fit-test?`; the MIN rule
--   takes the YES of `R ≤? L ∸ M`; and the PAIR rule publishes at
--   BOTH answers of `R ≤? L ∸ (M ∸ m)`. The three computed inputs are
--   parameters, split ONCE here (see the section prologue).
-- Used by: KnownD-known (via ●-known).
●-tail-pair : ∀ { l s : RE } { loc : ℕ }
  → { pL : DNP l } → ( bL : MinRec l pL )
  → { pS : DNP s } → ( bS : MinRec s pS )
  → ( huq : ( dnp? s ≡ nothing ) → Uniq s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₁ ( pS , bS ))) fvs bs ms ≡ nothing )
  → ⊥
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq (just ( n , fv )) bs ms e
  with dnp? s
... | just _ = just≢nothing e
... | nothing with uniq? s
...   | yes _ = just≢nothing e
...   | no ¬uq = ¬uq (huq refl)
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  with sf? ( l ● s ` loc )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e | yes _
  = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e | no ¬sf
  with bs | ms
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) with absorb-tree {l} {s} pL h wl
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) | ( _ , _ ) = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  with fit-test? {l} {s} pL wM wm
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit with keyD {s} pS Nat.≤? ( keyD {l} pL Nat.∸ M )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller
  with keyD {s} pS Nat.≤? ( keyD {l} pL Nat.∸ ( M Nat.∸ m ) )
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller | yes _ = just≢nothing e
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq nothing bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit | no ¬smaller | no _ = just≢nothing e

-- Purpose: the same tail at an EMPTY right record. MIN and PAIR
--   decline (both compare against the right minimum `R`), so the tail
--   publishes only through the single-valued rule (as above) or the
--   FIT rule; the one dead combination — FIT declining too — cannot
--   happen, because a NON-single-valued right carries a DNP pair
--   (`not-flat→dnp`) against the right record's `¬ DNP` (`¬ns`).
-- Used by: KnownD-known (via ●-known).
●-tail-noR : ∀ { l s : RE } { loc : ℕ }
  → { pL : DNP l } → ( bL : MinRec l pL )
  → ( ¬ns : ¬ DNP s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( hnf : ( fvs ≡ nothing ) → DNP s )
  → ( huq : ( dnp? s ≡ nothing ) → Uniq s )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₂ ¬ns)) fvs bs ms ≡ nothing )
  → ⊥
●-tail-noR {l} {s} {loc} {pL} bL ¬ns (just ( n , fv )) hnf huq bs ms e
  with dnp? s
... | just _ = just≢nothing e
... | nothing with uniq? s
...   | yes _ = just≢nothing e
...   | no ¬uq = ¬uq (huq refl)
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  with sf? ( l ● s ` loc ) | bs | ms
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | yes _ | _ | _ = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) with absorb-tree {l} {s} pL h wl
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₁ h | ( _ , ( wl , _ ) ) | ( _ , _ ) = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  with fit-test? {l} {s} pL wM wm
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | yes _ = just≢nothing e
●-tail-noR {l} {s} {loc} {pL} bL ¬ns nothing hnf huq bs ms e
  | no ¬sf | inj₂ ( M , ( wM , ( mj , eM ) ) ) | ( m , ( wm , ( mi , em ) ) )
  | no ¬fit = ⊥-elim (¬ns (hnf refl))

-- the dispatch clauses, one per constructor, each closing EVERY
--   answer of the tests that constructor runs. The child records are
--   hypotheses: the induction is the structural recursion of
--   `KnownD-known` itself.
+-known : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownD? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD? s ≡ nothing ) → ⊥ )
  → ( e : KnownD? ( l + s ` loc ) ≡ nothing ) → ⊥
+-known {l} {s} {loc} hl hs e with KnownD? l | KnownD? s
... | nothing | _ = hl refl
... | just _ | nothing = hs refl
... | just _ | just _ = just≢nothing e

★-known : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( eh : ( dnp? m ≡ nothing ) → StarFree m )
  → ( e : KnownD? ( m * nε ` loc ) ≡ nothing ) → ⊥
★-known m nε loc eh e with sf? m
★-known m nε loc eh e | no ¬sf with dnp? m
★-known m nε loc eh e | no ¬sf | nothing = ¬sf (eh refl)
★-known m nε loc eh e | no ¬sf | just _  = just≢nothing e
★-known m nε loc eh e | yes sf with dgpSR m sf
★-known m nε loc eh e | yes sf | found _ _ _ _ = just≢nothing e
★-known m nε loc eh e | yes sf | none _ = just≢nothing e

-- The case tree MIRRORS the dispatch level by level, matching only
--   terms the previous patterns have already EXPOSED: `KnownD? s` is
--   deliberately NOT matched with the children (its occurrences must
--   stay visible for the tail, and its `nothing` answer is closed by
--   `hs` exactly where the dispatch asks for the record).
●-known : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownD? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD? s ≡ nothing ) → ⊥ )
  → ( huq : ( dnp? s ≡ nothing ) → Uniq s )
  → ( e : KnownD? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-known {l} {s} {loc} hl hs huq e with KnownD? l
●-known {l} {s} {loc} hl hs huq e | nothing = hl refl
●-known {l} {s} {loc} hl hs huq e | just kl with rp? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl with kl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL )
    with uniq? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    with sfD-go ( l ● s ` loc )
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | just _ = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing with KnownD? s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal? s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal? s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    with KnownD? s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | just (inj₁ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    | just (inj₂ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql with uniq? l
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | no ¬ul
  = ¬ul (¬DNP→Uniq l ¬ql)
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    with KnownD? s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | just (inj₁ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₂ ¬ql | yes ul
    | just (inj₂ _) = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp with kl
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₂ ¬ql
  = ¬ql (RP→DNP rp)
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL )
    with ●-goD-0ʳ {l} {s} {loc} ( KnownD? s )
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | just _
  = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    with KnownD? s
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal? s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal? s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e

-- Purpose: EVERY regex gets a D record: `KnownD? r ≡ nothing` is
--   absurd for every `r`. This RETIRES the §7 (15) audit as a
--   question — the audit's five shapes are instances (§7 (16)) — and
--   it says what the DON'T-KNOW paragraph of the `KnownD?` header used
--   to leave open: `nothing` is never the answer. A MISSING record
--   never happens; the EMPTY (`inj₂`) record is carried by the rules
--   that read it: at a UNIQUE left `●-goD-go` transports either right
--   verdict (`dgp-●ʳ`/`inv-DNP-●`), at a NON-unique left the shared
--   TAIL reads the right record directly (`●-tail-pair`/`●-tail-noR`),
--   and an `inj₂` LEFT with related pairs cannot happen (`RP→DNP`
--   makes those the `inj₁`; an `rp?`-free left that lacks a pair is
--   single-tree, `¬DNP→Uniq`). So `dgapSC r ≡ nothing` now means
--   EXACTLY "the record is the EMPTY one" — the node has NO DNP
--   pair — never a gap in the criterion.
-- Used by: the §7 (16) checks, §8.
KnownD-known : ( r : RE ) → ( e : KnownD? r ≡ nothing ) → ⊥
KnownD-known ε ()
KnownD-known ( $ c ` loc ) ()
KnownD-known ( l + s ` loc ) e = +-known (KnownD-known l) (KnownD-known s) e
KnownD-known ( l ● s ` loc ) e = ●-known (KnownD-known l) (KnownD-known s)
    ( λ en → proj₁ (dnp?-chain s en) ) e
KnownD-known ( m * nε ` loc ) e
  = ★-known m nε loc ( λ en → proj₂ (dnp?-chain m en) ) e
```

### TOTALITY-M: the driver and the rows — the `+` row CLOSED outright (blanket `+-row`)

The twin of `KnownD-known` is NOT yet proved outright — and this
section says EXACTLY what stands between the two. The D tail was one
shared numeric chain (`●-tail-pair`/`●-tail-noR`); the M `●` chain is
longer (zero rules, the exact-distance search, the spectrum scan, five
record scans, the pair-set scan), and its completeness is the open
research step. What is closed here: the structural induction ITSELF,
as a driver `KnownM-known` that takes two row lemmas as hypotheses —
the `+` clause and the RELATED-left `●` clause never declining at
KNOWN children — and closes everything else. THIS INCREMENT closes
the first hypothesis outright (`+-row`, no hypothesis): instantiating
the driver reduces to the `●-row` ALONE.

* ε and $ answer the star-free fallback (absurd patterns: the
  dispatch reduces to `just` there);
* the STAR row is closed outright (`★-knownM`): `mgpZ?` computes the
  star minimum for EVERY body — `lift-swap` at a body with a
  derivation, `lift-min` at one without (MinGap §3);
* the `●` row at a derivation-FREE left is closed outright
  (`●-norowM`): `●-go` composes EITHER right verdict
  (`mgp-●ʳ`/`inv-NRP-●`), and the unknown-right leaf is the child's,
  refuted by its induction hypothesis — one of the two row shapes is
  already a theorem;
* `sfM-go-nothing`: the exact search declines ONLY at a
  star-containing regex — the fallback is not a gap for star-free
  nodes, ever.

The `+` row is CLOSED — the blanket `+-row`, NO hypothesis. Its
case tree mirrors the dispatch (`●-known` style, one with-level per
dispatch level: the zero arms of `+-goM`, then `+-go`/`+-lb`/`+-rb`);
it closes every arm directly, and its two `nothing` leaves — both
children answering the EMPTY verdict — are refuted by `nrp-of-¬sf`: a
star-CONTAINING regex carries an ORDERED related pair (the star's own
`star-cons-nil` pair — singleton forest over the EMPTY forest, the
witness the core search `CT?` transports — lifted by
`nrp-+ˡ`/`nrp-+ʳ`/`nrp-●-padˡ`/`nrp-●ʳ-pad`), so an EMPTY verdict is
only ever a STAR-FREE fact, and two star-free children make the
node's own with-tree reduce to a `just` (the fallback publishes). The
HYPOTHESIS version `+-rowM` (never declining at KNOWN children unless
BOTH sides are UNBOUNDED) stood at the previous increment: §7 (25)
had pinned a regex at which the ORACLE itself answered `nothing` (a
`+` of two unbounded sides whose sides ARE both published — as
concatenation sides — with both minima `1` so no zero arm fires; the
window question lands on the PAIR of concatenation sides), so `nub`
could NOT be dropped THEN. That witness now PUBLISHES (the descent
datum of both sides decides the window, `win-cc`, Semilinear §8; §7
(25) answers `0`), and this increment closes the SECOND leaf — the
DECLINED-side child — so `nub` is DROPPED and the blanket `+-row` is
a theorem. The book-keeping:

* the ENGINE gaps: CLOSED. The gap of two increments ago —
  `Sem-side`'s `⊕` arm declining a union side, which §7 (24) pinned —
  is closed (the arm composes any two sides (`sdd-cat`), §7 (24)
  publishes at value `0`, and a concatenation side is decided against
  a bounded or pumped other side in both orientations
  (`shrink-cat`, `shrink-catᵐ`); the gap of the previous increment —
  the window at a PAIR of concatenation sides, §7 (25) — is closed
  this increment: every side carries a descent datum (`desc-cls`) and
  `win-cc` descends a window round at the PRODUCT of the two sides'
  periods (Semilinear §8 PAIRED CONCATENATIONS). (The side machinery
  itself is total on sides in hand: `spine-of?-known`,
  `mon-side-known`.)
* the WINDOW-LEAF TOTALITY: PROVED (Semilinear §8/§9):
  `WindowS?-just` — every pair of sides in hand gets an answer —
  lifting through `WindowSide?-just` to
  `below?-just`/`minDiff-ub?-just`: `minDiff-ub?` never answers
  `nothing` when both sides are published. The leaf that leaves
  the both-unbounded case NOT covered by that theorem — a child
  whose SIDE is DECLINED (`Sem-side` `nothing` — the
  `mon`-over-concatenation body, `sd-cat-mon`) — is CLOSED THIS
  increment by the NO-SIDE THEOREM: `sfSide-bdd` (a STAR-FREE regex
  PUBLISHES a bound — the `∪-merge`/`⊕-merge` helpers make the
  `Sem-side` merges TOTAL on published sides, the value-preserving
  Semilinear refactor this increment) reads as the contrapositive: a
  DECLINED side needs a STAR below, and `star-zeroPair` (the
  `lift-swap` construction on bare pairs) makes the star body's
  ORDERED pair read key `0` — swapped tails, equal lengths.
  `noSide-zeroPair` carries that pair up through the
  key-preserving lifts, and `noSide-zeroMin` publishes the zero
  MINIMUM: at a KNOWN no-side regex the `+-goM` zero arms
  (`mgp-+ˡ0`/`mgp-+ʳ0`) pre-empt the scan — the §7 (26)
  pre-emption, promoted. With both leaves closed the blanket
  `+-row` (no hypothesis) is a THEOREM.
* THE ONLY PROOF GAP: the RELATED-left `●` row — the star-position
  analysis (a refuted chain forces a star in the left or the right, and every
  shape of it is covered by a record scan or reads 0 by
  zero-propagation — the §7 (21)–(22) audit, promoted to a proof).
  The `KnownM-known` driver instantiates at `+-row` NOW: totality
  reduces to this row ALONE.

```agda
-- helper: the exact star-free search declines ONLY at a
--   star-containing regex.
-- Used by: the TOTALITY-M rows.
sfM-go-nothing : ( r : RE ) → ( e : sfM-go r ≡ nothing ) → ¬ StarFree r
sfM-go-nothing r e with sf? r
... | yes sf = λ ¬sf → just≢nothing e
... | no ¬sf = ¬sf

-- Lemma: a star-CONTAINING regex carries a length-ordered related
--   PAIR (NRP). At a STAR the pair is the canonical one — the star
--   derivation `star-cons-nil` relates a singleton forest to the
--   EMPTY forest (the ε-tree of the star), and the length side is
--   `z≤n` (the same witness `rp?`/`nrp?` hardcode). It travels up
--   the spine through the transports the core search `CT?` runs: at
--   a `+` an injection (`nrp-+ˡ`/`nrp-+ʳ`), at a `●` a padding with
--   one tree of the sibling (`nrp-●-padˡ`/`nrp-●ʳ-pad`, no property
--   of that tree needed). The recursion follows the regex; at a
--   `+`/`●` the `sf?` split picks the star-containing factor (both
--   factors star-free is absurd). This is the `CT?` witness, stated
--   as a theorem: the EMPTY verdict `inj₂` is IMPOSSIBLE at a
--   star-containing regex.
-- Used by: +-rowM; the TOTALITY-M analysis.
nrp-of-¬sf : ( r : RE ) → ( ¬sf : ¬ StarFree r ) → NRP r
nrp-of-¬sf ε ¬sf = ⊥-elim (¬sf sf-ε)
nrp-of-¬sf ( $ c ` loc ) ¬sf = ⊥-elim (¬sf sf-$)
nrp-of-¬sf ( m * nε ` loc ) ¬sf
    = ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , ( GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]})
      , z≤n ) )
nrp-of-¬sf ( l + s ` loc ) ¬sf with sf? l | sf? s
... | yes sf₁ | yes sf₂ = ⊥-elim (¬sf (sf-+ sf₁ sf₂))
... | yes sf₁ | no ¬sf₂ = nrp-+ʳ (nrp-of-¬sf s ¬sf₂)
... | no ¬sf₁ | _ = nrp-+ˡ (nrp-of-¬sf l ¬sf₁)
nrp-of-¬sf ( l ● s ` loc ) ¬sf with sf? l | sf? s
... | yes sf₁ | yes sf₂ = ⊥-elim (¬sf (sf-● sf₁ sf₂))
... | yes sf₁ | no ¬sf₂ = nrp-●ʳ-pad {l} {s} {loc}
                              {anyTree l} (nrp-of-¬sf s ¬sf₂)
... | no ¬sf₁ | _ = nrp-●-padˡ {l} {s} {loc}
                           {anyTree s} (nrp-of-¬sf l ¬sf₁)

-- ===== THE NO-SIDE THEOREM: THE DECLINED SIDE STILL FORCES ZERO =====

-- The `+-ub` window leaf is TOTAL on published sides
--   (`minDiff-ub?-just`, Semilinear §8/§9); the ONE configuration it
--   does not cover is a child whose SIDE `Sem-side` declines.
--   Semilinear §8 pins that shape (a star over a body whose side is
--   a concatenation — `mon-side` declines `sdd-cat`; §7
--   `sd-cat-mon`), and the ∪/⊕ catch-arms propagate the `nothing`
--   upward. §7 (26) OBSERVED the engine pre-empting such a child at
--   every root it pinned — the `+-goM` zero arms read the child's
--   zero minimum before the scan runs. This section promotes that
--   observation to a theorem. The argument is the contrapositive
--   (`sfSide-bdd`): a DECLINED side needs a star below, and a
--   star's swapped pair reads ZERO; the both-published arms read
--   `just` because the merges are TOTAL on sides in hand
--   (`∪-merge`/`⊕-merge`, Semilinear). All side hypotheses are
--   carried as `in`-bound equations of the with-scrutinee — the
--   only form in which a split VALUE can name the term it computes.

-- helper: a VALUE-level witness that a `Sem-side` call published a
--   BOUND. The witness is indexed by the COMPUTED VALUE (a side
--   record alone would say nothing: every regex admits hand-made
--   `sdd-cat`/`sdd-sum` wrappers over its own side).
-- Used by: sfSide-bdd.
data BddVal : ( A : SL ) → Maybe ( Side A ) → Set where
  bv : ∀ { A u b } → BddVal A ( just ( sdd-bdd u b ) )

-- Lemma: a STAR-FREE regex publishes a BOUND — the merge arms of
--   `Sem-side` close the star-free shapes (∪: two bounds, ⊕: bounds
--   add), and a `nothing`/pump/sum value needs a star below
--   (induction). This is the exact contrapositive of the Semilinear
--   §8 shape audit.
-- Used by: noSide-zeroPair (the star clause).
sfSide-bdd : ( r : RE ) → ( sf : StarFree r )
  → { sv : Maybe ( Side (lenSL r) ) } → ( Sem-side (lenSL r) ≡ sv )
  → BddVal (lenSL r) sv
sfSide-bdd ε sf-ε refl = bv
sfSide-bdd ( $ c ` loc ) sf-$ refl = bv
sfSide-bdd ( l + s ` loc ) (sf-+ sf₁ sf₂) ev
  with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | sv₁ | sv₂ with sfSide-bdd l sf₁ e₁ | sfSide-bdd s sf₂ e₂
...   | bv | bv = subst (λ w → BddVal (lenSL l ∪ lenSL s) w) ev bv
sfSide-bdd ( l ● s ` loc ) (sf-● sf₁ sf₂) ev
  with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | sv₁ | sv₂ with sfSide-bdd l sf₁ e₁ | sfSide-bdd s sf₂ e₂
...   | bv | bv = subst (λ w → BddVal (lenSL l ⊕ lenSL s) w) ev bv
sfSide-bdd ( m * nε ` loc ) ()

-- helper: ANY ordered pair of a star BODY makes the STAR answer
--   ZERO: the swap-tail forests `([u , v] , [v , u])` are related
--   (star-head takes INDEPENDENT tails) and have EQUAL lengths.
--   This is `lift-swap`'s construction (MinGap §3) stated on bare
--   pairs (the pair, not the minimality record — the zero theorem
--   needs only the witness).
-- Used by: noSide-zeroPair (the star clause).
star-zeroPair : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : NRP m ) → Σ[ q ∈ NRP ( m * nε ` loc ) ]
      ( keyN {m * nε ` loc} q ≡ zero )
star-zeroPair {m} {nε} {loc} ( u , ( v , ( d , _ ) ) )
    = ( xs , ( ys , ( GreedyOrder.sub (GreedyOrder.star-head d)
                    , subst (λ z → length (proj₁ (flat {m * nε ` loc} ys)) Nat.≤ z)
                        (sym eq2) ≤-refl ) ) )
      , trans (cong₂ _∸_ eq2 (refl {x = length (proj₁ (flat {m * nε ` loc} ys))}))
              (n∸n≡0 (length (proj₁ (flat {m * nε ` loc} ys))))
  where
  xs : U ( m * nε ` loc )
  xs = ListU {m} {nε} {loc} ( u ∷ v ∷ [] )
  ys : U ( m * nε ` loc )
  ys = ListU {m} {nε} {loc} ( v ∷ u ∷ [] )
  wl2 : ( t s : U m )
    → wlen {m} (t ∷ s ∷ [])
      ≡ length (proj₁ (flat {m} t)) + length (proj₁ (flat {m} s))
  wl2 t s = cong (length (proj₁ (flat {m} t)) +_)
             (+-identityʳ (length (proj₁ (flat {m} s))))
  eq-wl : wlen {m} (u ∷ v ∷ []) ≡ wlen {m} (v ∷ u ∷ [])
  eq-wl = trans (wl2 u v) (trans (sym (+-comm (length (proj₁ (flat {m} v)))
                                              (length (proj₁ (flat {m} u)))))
                                 (sym (wl2 v u)))
  eq2 : length (proj₁ (flat {m * nε ` loc} xs))
      ≡ length (proj₁ (flat {m * nε ` loc} ys))
  eq2 = trans (len-ListU {m} {nε} {loc} (u ∷ v ∷ []))
          (trans eq-wl (sym (len-ListU {m} {nε} {loc} (v ∷ u ∷ []))))

-- Lemma (THE NO-SIDE THEOREM): a regex whose LENGTH DESCRIPTION is
--   declined (`Sem-side (lenSL r) ≡ nothing`) ALWAYS carries an
--   ordered related pair of gap ZERO. At a STAR the body is never
--   star-free — `sfSide-bdd` refutes that reading — so the body has
--   a pair (`nrp-of-¬sf`) and `star-zeroPair` swaps it to the key-0
--   pair; at `+`/`●` the pair travels up through the key-preserving
--   lifts (`gap-+ˡ`/`gap-+ʳ`, `gap-●-padˡ`/`gap-●-pad` with
--   `anyTree` padding), and a BOTH-PUBLISHED arm reads `just` (the
--   merge is total on sides in hand) — absurd against `nothing`.
-- Used by: noSide-zeroMin, the blanket `+-row`.
noSide-zeroPair : ( r : RE )
  → ( Sem-side (lenSL r) ≡ nothing )
  → Σ[ q ∈ NRP r ] ( keyN {r} q ≡ zero )
noSide-zeroPair ε ns = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( $ c ` loc ) ns = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l + s ` loc ) ns
  with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
noSide-zeroPair ( l + s ` loc ) ns | just sl | just ss = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l + s ` loc ) ns | nothing | _ with noSide-zeroPair l eₗ
noSide-zeroPair ( l + s ` loc ) ns | nothing | _ | q , eq
    = ( nrp-+ˡ {l} {s} {loc} q , trans (gap-+ˡ {l} {s} {loc} q) eq )
noSide-zeroPair ( l + s ` loc ) ns | just sl | nothing with noSide-zeroPair s eₛ
noSide-zeroPair ( l + s ` loc ) ns | just sl | nothing | q , eq
    = ( nrp-+ʳ {l} {s} {loc} q , trans (gap-+ʳ {l} {s} {loc} q) eq )
noSide-zeroPair ( l ● s ` loc ) ns
  with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
noSide-zeroPair ( l ● s ` loc ) ns | just sl | just ss = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( l ● s ` loc ) ns | nothing | _ with noSide-zeroPair l eₗ
noSide-zeroPair ( l ● s ` loc ) ns | nothing | _ | q , eq
    = ( nrp-●-padˡ {l} {s} {loc} {anyTree s} q
      , trans (gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq )
noSide-zeroPair ( l ● s ` loc ) ns | just sl | nothing with noSide-zeroPair s eₛ
noSide-zeroPair ( l ● s ` loc ) ns | just sl | nothing | q , eq
    = ( nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
      , trans (gap-●-pad {l} {s} {loc} {anyTree l} q) eq )
noSide-zeroPair ( m * nε ` loc ) ns
  with sf? m | posVal (lenSL m) in ep | Sem-side (lenSL m) in em
noSide-zeroPair ( m * nε ` loc ) ns | no ¬sf | _ | _
  = star-zeroPair (nrp-of-¬sf m ¬sf)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | nothing | _
  = ⊥-elim (posVal-lenSL-known m nε ep)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just pv | nothing
  with sfSide-bdd m sf em
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just pv | nothing | ()
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  with sfSide-bdd m sf em | exact-∀ (lenSL m) p
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  | bv | ok ex = ⊥-elim (just≢nothing ns)
noSide-zeroPair ( m * nε ` loc ) ns | yes sf | just ( p , ( hp , p+ ) ) | just sa
  | bv | fail = ⊥-elim (just≢nothing ns)

-- Theorem (the no-side pre-emption, promoted): a no-side regex with
--   a KNOWN status publishes its ZERO minimum — the key-0 pair
--   bounds the MINIMUM to `0` by the minimality field, and
--   `zeroMin?` reads that number as a test. At the `+` dispatch the
--   zero arm (`mgp-+ˡ0`/`mgp-+ʳ0`) therefore fires before `+-ub` is
--   consulted: a DECLINED child side never declines the node.
-- Used by: the blanket `+-row`.
noSide-zeroMin : ∀ { r : RE } → ( kr : KGap r )
  → ( Sem-side (lenSL r) ≡ nothing ) → is-just (zeroMin? kr) ≡ true
noSide-zeroMin {r} (inj₂ ¬nr) ns
  = ⊥-elim (¬nr (proj₁ (noSide-zeroPair r ns)))
noSide-zeroMin {r} (inj₁ ( p , minp )) ns with noSide-zeroPair r ns
... | q , eq with keyN {r} p ≤? zero
...   | yes p0 = refl
...   | no ¬p0 = ⊥-elim (¬p0 (subst (keyN {r} p Nat.≤_) eq (minp q)))

-- The `+` row of the M oracle: the dispatch never declines at KNOWN
--   children — with ONE hypothesis excluded, `nub`: NOT both sides
--   unbounded. The case tree mirrors the `KnownM?` clause level by
--   level (zero arms, then `+-go`/`+-lb`/`+-rb`); every arm publishes
--   (`just≢nothing e`), and the two `nothing` leaves of `+-lb`/`+-rb`
--   need both EMPTY verdicts: at those leaves the `sf?` split closes
--   them on the spot — a star-free child with a declining verdict
--   contradicts `nrp-of-¬sf`, and two star-free children make the
--   node's own with-tree reduce to a `just` (`just≢nothing e`) — the
--   reduction fires because every with-argument in the engine's chain
--   is constructor-headed at the leaf.
--   THE HYPOTHESIS IS NO LONGER FORCED: its pinned witness — §7 (25),
--   a `+` of two `((b + (d●d)★) ● f)`-shaped factors, both minima
--   `1`, whose sides are BOTH published as concatenation sides (the
--   composition the previous increment added to `Sem-side`), at which
--   the ORACLE ITSELF answered `nothing` — now PUBLISHES at value `0`
--   (`win-cc` decides the (cat,cat) window from the sides' descent
--   data, Semilinear §8). The window leaf of `+-ub` is now PROVED
--   total at every pair of published sides: `WindowS?-just` lifts
--   through `WindowSide?-just` to `minDiff-ub?-just` (Semilinear
--   §8/§9) — that arm's `nothing` is unreachable on sides in hand.
--   UPDATE (this increment): `nub` IS DROPPED — the blanket `+-row`
--   below carries NO hypothesis. Its last open leaf was the NO-SIDE
--   child, a child whose side `Sem-side` declines (the
--   `mon`-over-concatenation body, `sd-cat-mon`): the no-side
--   theorem (`noSide-zeroPair`/`noSide-zeroMin`) proves the
--   pre-emption §7 (26) observed — such a child always publishes its
--   ZERO minimum, so the zero arms answer first — and §7 (27) reads
--   the theorem back at the shape.
-- Used by: the TOTALITY-M discussion (`+-row` is the operative row);
--   §7 (25).
+-rowM : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( nub : Unbounded l → Unbounded s → ⊥ )
  → ( e : KnownM? ( l + s ` loc ) ≡ nothing ) → ⊥
+-rowM {l} {s} {loc} hl hs nub e with KnownM? l | KnownM? s
+-rowM {l} {s} {loc} hl hs nub e | nothing | _ = hl refl
+-rowM {l} {s} {loc} hl hs nub e | _ | nothing = hs refl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    with at-dec l zero | at-dec s zero | zeroMin? kl | zeroMin? ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | just _  | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | just _  | nothing = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing with bounds l
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu = nub hlu hsu
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | just _  | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | just _  | nothing = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing with bounds l
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu = nub hlu hsu
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | just _  | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | just _  | nothing = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing with bounds l
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu = nub hlu hsu
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | just _  | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | just _  | nothing = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | just _  = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing with bounds l
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-rowM {l} {s} {loc} hl hs nub e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu = nub hlu hsu

-- The BLANKET `+` row: the dispatch NEVER declines at KNOWN children
--   — no hypothesis at all. The case tree is `+-rowM`'s verbatim with
--   `nub` dropped; its chain binds the zero-minimum tests with `in`
--   (`zeroMin? kl in gₗ | zeroMin? ks in gₛ`), and the four `nub`
--   leaves become the scan leaf read TOTAL: at two PUBLISHED sides
--   `minDiff-ub?` answers (`minDiff-ub?-just` — the window oracle
--   `WindowSide?` is total on sides, Semilinear §8/§9), and a
--   DECLINED side contradicts the child's own KNOWN status through
--   the no-side theorem (`noSide-zeroMin`: the declined side FORCES
--   a zero minimum — its `is-just (zeroMin? kl) ≡ true` transports
--   along the chain equation `gₗ` to `false ≡ true`) — the §7 (26)
--   pre-emption, promoted. With this row the `KnownM-known` driver
--   needs ONLY the `●-row`.
-- Used by: the TOTALITY-M discussion; the (future) engine extension.
+-row : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( e : KnownM? ( l + s ` loc ) ≡ nothing ) → ⊥
+-row {l} {s} {loc} hl hs e with KnownM? l | KnownM? s
+-row {l} {s} {loc} hl hs e | nothing | _ = hl refl
+-row {l} {s} {loc} hl hs e | _ | nothing = hs refl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    with at-dec l zero | at-dec s zero | zeroMin? kl in gₗ | zeroMin? ks in gₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub? {r₁ = l} {r₂ = s} hlu hsu (WindowSide? l s sl ss)
           | minDiff-ub?-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub? {r₁ = l} {r₂ = s} hlu hsu (WindowSide? l s sl ss)
           | minDiff-ub?-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub? {r₁ = l} {r₂ = s} hlu hsu (WindowSide? l s sl ss)
           | minDiff-ub?-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | just _  | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | just _  | nothing = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | just _  = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing with bounds l
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₁ pL = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₁ pS = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₂ ( jl , ( _ , ( m₁ , _ ) ) )
    | inj₂ P | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu with bounds s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    with kl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₁ pL | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl with ks
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS
    with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₁ md = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₁ pS | inj₂ P = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns with sf? l | sf? s
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | no ¬sf₁ | _ = ¬nl (nrp-of-¬sf l ¬sf₁)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | no ¬sf₂ = ¬ns (nrp-of-¬sf s ¬sf₂)
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₂ ( js , ( _ , ( m₂ , _ ) ) )
    | inj₂ ¬nl | inj₂ ¬ns | yes _ | yes _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu with Sem-side (lenSL l) in eₗ | Sem-side (lenSL s) in eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ with noSide-zeroMin kl eₗ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h with subst (λ w → is-just w ≡ true) gₗ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | nothing | _ | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing with noSide-zeroMin ks eₛ
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h with subst (λ w → is-just w ≡ true) gₛ h
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | nothing | h | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub? {r₁ = l} {r₂ = s} hlu hsu (WindowSide? l s sl ss)
           | minDiff-ub?-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)

-- the STAR row of the M oracle: at a STAR the status is NEVER
--   missing — `mgpZ?` answers at every body (MinGap §3). The case
--   tree mirrors `mgpZ?`'s single test (its two branches both
--   publish).
-- Used by: KnownM-known.
★-knownM : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( e : KnownM? ( m * nε ` loc ) ≡ nothing ) → ⊥
★-knownM m nε loc e with rp? m
... | yes _ = just≢nothing e
... | no  _ = just≢nothing e

-- one full row CLOSED: the `●` clause at a derivation-FREE left
--   never declines at a KNOWN right (`●-go` composes either verdict;
--   the unknown-right leaf is the CHILD's). The case tree mirrors
--   the `KnownM?` clause level by level, and the `yes rp` answer is
--   absurd against the row hypothesis `¬rl` — the related-left case
--   is the OTHER row.
-- Used by: the (future) full ●-rowM; §8.
●-norowM : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-norowM {l} {s} {loc} ¬rl hs e with rp? l | KnownM? l | KnownM? s
... | yes rp | _ | _ = ¬rl rp
... | no ¬rl′ | kl | nothing = hs refl
... | no ¬rl′ | kl | just (inj₁ _) = just≢nothing e
... | no ¬rl′ | kl | just (inj₂ _) = just≢nothing e

-- Purpose: the M-side totality REDUCED to two rows: given that the
--   `+` clause and the RELATED-left `●` clause never decline at
--   known children, EVERY regex publishes. The recursion is the
--   structural induction on `r`; every other constructor closes by
--   the lemmas above (ε, $ by the fallback's absurdity; the star by
--   `★-knownM`). UPDATE (this increment): the `+` row is PROVED —
--   the blanket `+-row` above, NO hypothesis: the engine gap that
--   made it FALSE (§7 (25), a pair of concatenation sides) closed at
--   the previous increment (`win-cc`, Semilinear §8), the window
--   leaf at published sides is total (`minDiff-ub?-just`,
--   Semilinear §8/§9), and the DECLINED-side leaf closed HERE by
--   the no-side theorem (`sfSide-bdd`, `noSide-zeroPair`,
--   `noSide-zeroMin` — a declined side forces a star below, the
--   star's swap pair reads key 0, the zero arms pre-empt the scan).
--   Instantiate this driver at `+-row` and the ONLY remaining
--   hypothesis is the `●-row` — the RELATED-left row, the star-
--   position analysis, the sole open proof target (§6 TOTALITY-M).
-- Used by: §8 (the reduced open item); the future engine extension.
KnownM-known :
    ( +-row : ∀ { l s : RE } { loc : ℕ }
      → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
      → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
      → ( e : KnownM? ( l + s ` loc ) ≡ nothing ) → ⊥ )
  → ( ●-row : ∀ { l s : RE } { loc : ℕ }
      → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
      → ( ks : Maybe ( KGap s ) )
      → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
      → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
      → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥ )
  → ( r : RE ) → ( e : KnownM? r ≡ nothing ) → ⊥
KnownM-known +-row ●-row ε ()
KnownM-known +-row ●-row ( $ c ` loc ) ()
KnownM-known +-row ●-row ( l + s ` loc ) e
  = +-row (KnownM-known +-row ●-row l) (KnownM-known +-row ●-row s) e
KnownM-known +-row ●-row ( l ● s ` loc ) e
  = ●-row (rp? l) (KnownM? l) (KnownM? s)
      (KnownM-known +-row ●-row l) (KnownM-known +-row ●-row s) e
KnownM-known +-row ●-row ( m * nε ` loc ) e = ★-knownM m nε loc e
```

## 7. Machine checks



`b3` is a single-tree (derivation-free, DNP-free) three-letter
sequence; every cross minimum below is realized against a star body or
refuted by the disjoint ranges. Locations 170–206, 220–228, 232–250,
270–282, 290–298, 401–422 and 443–473 are fresh labels.

```agda
b3 : RE
b3 = ( $ 'b' ` 172 ) ● ( ( $ 'b' ` 173 ) ● ( $ 'b' ` 174 ) ` 176 ) ` 175

-- left bounded (maxLen b2b = 2): the pair (b2b-tree , star-min-tree)
--   has gap 0, and the star child's own minimum is 2 — the cross
--   wins: MGP (b2b + b2b★) = 0.
mgap-sum₁ : mgapSC ( b2b + b2b★ ` 170 ) ≡ just 0
mgap-sum₁ = refl

-- right bounded: the scan runs at K = 2 (the star child's minimum);
--   the pair (star-min-tree , b2b-tree) has gap 0: MGP = 0.
mgap-sum₂ : mgapSC ( b2b★ + b2b ` 171 ) ≡ just 0
mgap-sum₂ = refl

-- star (even lengths ≥ 2) against the single length 3: both children
--   known (MGP 2 / exact none); the minimum cross gap is 4 ∸ 3 = 1
--   and beats the star's own 2: MGP = 1.
mgap-sum₃ : mgapSC ( b2b★ + b3 ` 176 ) ≡ just 1
mgap-sum₃ = refl

-- single length 1 against single length 2: no cross pair (2 ≤ 1
--   fails), no ordered child — all three families are EMPTY. The `+`
--   clause used to stop there and answer the DON'T-KNOW; the node is
--   star-free, so it now falls through to the EXACT enumeration and
--   publishes the EMPTY verdict (`sfM-go` → `sfM`, whose none-case IS
--   that verdict). A verdict's POLARITY is pinned by the PAIR of
--   checks: `is-just` (a verdict, not a don't-know) with `mgapSC ≡
--   nothing` (it is the empty-family one, no number comes out).
KnownM-sum₄? : is-just (KnownM? ( ( $ 'b' ` 178 ) + b2b ` 179 )) ≡ true
KnownM-sum₄? = refl
KnownM-sum₄ : mgapSC ( ( $ 'b' ` 178 ) + b2b ` 179 ) ≡ nothing
KnownM-sum₄ = refl

-- and the published verdict is exactly what the HEADLINE needs: it
--   COMPOSES. Through `●-go`/`inv-NRP-●` the right's empty verdict is
--   the node's empty verdict at a derivation-free left; through
--   `●-goD`/`dgp-●ʳ` the right's DGP record is the node's, and the
--   seq₂-lift preserves its number. The DGP side is the sharper
--   demonstration: neither child of that `+` HAS a DGP (both are
--   single-tree), so `dgp-+` refuses and the record can only come from
--   the exact search — the node's own RL pair, long-gap 1 ∸ 2 = 0.
--   Both ● nodes read `nothing` before the fall-through.
--   Locations 630-635 are fresh labels.
KnownM-chain? : is-just (KnownM? ( ( $ 'a' ` 630 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 631 ) ` 632 )) ≡ true
KnownM-chain? = refl
KnownM-chain : mgapSC ( ( $ 'a' ` 630 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 631 ) ` 632 ) ≡ nothing
KnownM-chain = refl
dgap-chain-+ : dgapSC ( ( $ 'b' ` 178 ) + b2b ` 634 ) ≡ just 0
dgap-chain-+ = refl
dgap-chain : dgapSC ( ( $ 'a' ` 633 )
                 ● ( ( $ 'b' ` 178 ) + b2b ` 634 ) ` 635 ) ≡ just 0
dgap-chain = refl
-- the DGP dual: no DNP child (both single-tree), the RL pair
--   (b2b-tree, b3-tree) has long-gap 3 ∸ 2 = 1: DGP = 1 — the
--   unconditional existence of a DGP at a sum.
dgap-sum₁ : dgapSC ( b3 + b2b ` 180 ) ≡ just 1
dgap-sum₁ = refl

-- two letters: the RL pair has long-gap 1 ∸ 1 = 0: DGP = 0.
dgap-sum₂ : dgapSC ( ( $ 'b' ` 182 ) + ( $ 'c' ` 183 ) ` 184 )
  ≡ just 0
dgap-sum₂ = refl

-- ● OVER A DERIVATION-FREE, UNIQUE LEFT (the computed uniqueness of
--   MinGap uniq? — the m2 shape, previously only reachable with a
--   hand-written uniq-b2b): the DGP is the right factor's star DGP
--   (minLen b2b = 2), the seq₂-lift preserves the long-gap.
dgap-●-m2 : dgapSC ( b2b ● b2b★ ` 190 ) ≡ just 2
dgap-●-m2 = refl

-- the same shape over a right factor with NO DNP pair (a single
--   letter): the node has no DNP pair either — a VERDICT is published
--   (is-just distinguishes it from the don't-know), and it is the
--   empty-family one, so no number comes out.
dgap-●-none? : is-just (KnownD? ( b2b ● ( $ 'c' ` 191 ) ` 192 )) ≡ true
dgap-●-none? = refl
dgap-●-none : dgapSC ( b2b ● ( $ 'c' ` 191 ) ` 192 ) ≡ nothing
dgap-●-none = refl

-- ● with a RELATED left factor is now answered by the exact star-free
--   search as fallback: mb2 = (b●b) + b has the derivation
--   (b●b) >ᵍ b (choice-lr), so the node's only ordered pairs are
--   (5-letter tree, 4-letter tree) — MGP = 1.
mgap-●-sf : mgapSC ( StarBound.mb2 ● b3 ` 193 ) ≡ just 1
mgap-●-sf = refl

-- BOTH sides unbounded, and both have an ε-tree (two star roots): the
--   cross pair of the two empty forests has gap 0, which is minimal —
--   no window question (the first closed family of item 1(a)).
mgap-+-both★ : mgapSC ( b2b★ + StarBound.star-★-mb2 ` 196 ) ≡ just 0
mgap-+-both★ = refl

-- the same node with a left factor that has NO ε-tree ((b●b)★ ● b,
--   lengths 1, 3, 5, …): that left factor is now DECIDED — its right
--   factor `b` is single-valued with no related pair, so the node's
--   ordered pairs are exactly the seq₁-lifts of the star's (`●-goM-flat`
--   through `mgp-●ˡ-flat`, minimum 2, check below) — and this `+` node
--   then takes the RIGHT child's zero minimum (`mgp-+ʳ0`): `just 0`.
mgap-+-noε : mgapSC ( StarBound.star-●-b1 + StarBound.star-★-mb2 ` 197 )
  ≡ just zero
mgap-+-noε = refl

-- the exact lift itself, read at the child: (b●b)★ ● b has minimum
--   exactly the star's 2 (the seq₁-lift, nothing else exists).
mgap-●-lift : mgapSC StarBound.star-●-b1 ≡ just 2
mgap-●-lift = refl

-- the PAIR-SET SPECTRUM scan: the left is `b2b★`, whose body is
--   single-valued (length 2), so every related difference of the left
--   is an EVEN number; the right `ε + (b●b)●(b●b)` has lengths {0,4}
--   — a bounded side with bound 4. The star's own minimum pair has
--   difference 2, which the right does NOT realise, and the fixed
--   anchors miss it too (no tree of length 2), so the node is settled
--   only by walking the spectrum: the difference 4 (two body copies
--   against the empty forest) IS realised at (0, 4), the balance
--   4 + 0 ≡ 0 + 4 holds, and a node pair of gap 0 is a minimum:
--   MGP = 0.
mgap-●-spectrum : mgapSC ( b2b★ ● ( ε + ( b2b ● b2b ` 222 ) ` 221 ) ` 220 )
  ≡ just 0
mgap-●-spectrum = refl

-- the same scan over a body that is NOT single-valued: the left is
--   `((b●b) + (b●b●b)) ★` — body lengths {2, 3}, so the old walk over
--   the multiples of one body length did not apply, and the right
--   `ε + (b●b)●(b●b●b)` has lengths {0, 5} (a BOUNDED side, bound 5).
--   The star's minimum pair difference is 2, which the right does not
--   realise; the difference 5 is a forest of TWO DIFFERENT body trees
--   (2 + 3) — and the length description of the star says exactly
--   which lengths it realises, so walking the description finds it:
--   realised at (0, 5), the balance 5 + 0 ≡ 0 + 5 is a gap-0 node
--   pair, the minimum is 0. No earlier rule settles this node (it
--   answered `nothing` before the walk): the body's pair differences
--   are not the star's, and `mgpZ?` finds no zero pair.
mgap-●-spec-multi : mgapSC ( ( ( b2b + b3 ` 236 )
                                * ( RE.ε∉_+_ (RE.ε∉fst RE.ε∉$)
                                         (RE.ε∉fst RE.ε∉$) ) ` 232 )
                             ● ( ε + ( b2b ● b3 ` 234 ) ` 233 ) ` 235 )
  ≡ just 0
mgap-●-spec-multi = refl

-- and the guard for the OTHER half of the case split in `●-mult`'s
--   scope note: the left `( (b●b) + b ) ★` has a BODY that carries a
--   derivation (`(b●b) >ᵍ b`, `choice-lr`), and `star-head` puts NO
--   condition on the tails — so `( u ∷ v ∷ [] ) >ᵍ ( v ∷ u ∷ [] )` is a
--   gap-0 pair of the star (`lift-swap`, published by `mgpZ?`), and
--   the node is settled at `0` by the zero rules without any scan.
--   That is why the spectrum scan only ever has to work for a star
--   whose BODY has no related pair.
mgap-●-bodypair : mgapSC ( StarBound.star-★-mb2
                             ● ( ε + ( b2b ● b2b ` 250 ) ` 249 ) ` 248 )
  ≡ just 0
mgap-●-bodypair = refl

-- the SAME scan at a SEQ-shaped left: `((b●b)★ ● b) ● (ε + (b●b)●(b●b))`.
--   The left's own minimum is 2 (the star's, transported through the
--   single-valued factor `b`: `●-goM-flat`), it has NO zero pair, and
--   the pair it publishes has difference 2 — which the right (lengths
--   {0, 4}) does NOT realise, as the fixed anchors confirm (no right
--   tree of length 2). But the star also relates a TWO-COPY forest to
--   the empty one, difference 4; carried through the `b` factor by
--   `rp-●-pad` (both sides padded with the SAME tree, length 1, which
--   cancels in the difference: the pair is (5, 1)), the pair-distance
--   decision realises the distance 4 at (0, 4) and 5 + 0 ≡ 1 + 4 is
--   an ordered node pair of gap 0, so the minimum is 0. This node
--   answered `nothing` before: the scan stopped at the bare star, it
--   could not build a witness for a padded left.
mgap-●-spec-seq : mgapSC ( StarBound.star-●-b1
                             ● ( ε + ( b2b ● b2b ` 242 ) ` 241 ) ` 240 )
  ≡ just 0
mgap-●-spec-seq = refl

-- and the same with a DIFFERENT padding factor: the left is
--   `((b●b)★ ● ((b●b) + b))`. Its published pairs are the `seq₁`-
--   lifts of the star's (difference 2), which the right does not
--   realise; the padding tree the lift uses is now the SHORTEST tree
--   of a multi-tree factor (`anyTree` picks the letter, length 1), and
--   the two-copy forest (difference 4) balances the same way:
--   5 + 0 ≡ 1 + 4.
mgap-●-spec-seq2 : mgapSC ( ( b2b★ ● ( b2b + ( $ 'b' ` 244 ) ` 243 ) ` 242 )
                             ● ( ε + ( b2b ● b2b ` 246 ) ` 245 ) ` 247 )
  ≡ just 0
mgap-●-spec-seq2 = refl

-- the POSITIVE MINIMA of §6.2, at a BARE-STAR left with a PAIR-FREE
--   body and a BOUNDED right with KNOWN status. `((b●b●b)★ ●
--   ((b●b●b) + b))`: neither zero rule fires, the star has no zero
--   pair (its body has no related pair, so its own pairs are the
--   equal-head spines, minimum `minLen = 3`), and the node is
--   starful, so the enumeration does not apply; the exact-distance
--   anchors look for a right tree PAIR at the left's difference and
--   find none. The seq₂ family is the right cross pair (lengths 3, 1,
--   gap 2); the seq₁ family is one copied forest of the star against
--   the right's trees: `3 + 1 ∸ 3 = 1`, and the fold proves no other
--   pair is below. All three checks below answered `nothing` before
--   this rule.
b3★ : RE
b3★ = b3 * ( RE.ε∉fst RE.ε∉$ ) ` 275
mgap-●-pmin₁ : mgapSC ( b3★ ● ( b3 + ( $ 'b' ` 276 ) ` 278 ) ` 277 )
  ≡ just 1
mgap-●-pmin₁ = refl

-- the same left, right side `(b●b) + b`: now the right's OWN minimum
--   is the smaller family — the cross pair (2, 1) with gap `2 ∸ 1 =
--   1` — and the seq₁ records only reach `3 + 1 ∸ 2 = 2`.
mgap-●-pmin₂ : mgapSC ( b3★ ● ( b2b + ( $ 'b' ` 276 ) ` 280 ) ` 279 )
  ≡ just 1
mgap-●-pmin₂ = refl

-- the same right, a star with minLen 2 on the left: `((b●b)★ ●
--   ((b●b) + b))` — the seq₁ value `2 + 1 ∸ 2 = 1` and the right's
--   minimum 1 agree, and the scan proves neither family goes lower.
mgap-●-pmin₃ : mgapSC ( StarBound.star-b2b
                          ● ( b2b + ( $ 'b' ` 276 ) ` 282 ) ` 281 )
  ≡ just 1
mgap-●-pmin₃ = refl

-- PADDED left (§6.2-bis): `((b3★ ● mb2) ● (b³ + b))`. The scan runs
--   at the star `b3★`, padding `r = mb2`, multi-length BOUNDED right
--   `b³ + b` (own pair: trees 3 and 1). The minimum is ZERO, carried
--   by the seq₁-at-`● r` record with INDEPENDENT paddings: take the
--   star pair `(s ● x , x)` at `b3★` (the sole b3-tree `s`, length 3,
--   `x` empty), pad the two sides with DIFFERENT `mb2` trees — `b` on
--   the long side, `b●b` on the short — and with DIFFERENT right
--   trees — `b` left, `b³` right: `3 + 1 + 1 = 2 + 3`, an equal-length
--   pair, hence gap 0, automatically minimal. No earlier rule reaches
--   it: no factor has a zero minimum (1 and 2), the distance rule
--   balances its two left witnesses (gaps 1 and 3) against right
--   distances ±2 only, the flat lift needs a single-valued right, the
--   old star scan needs the left to BE the star, and the body-pair
--   rule needs a body with related pairs (`b3` has none).
mgap-●-pmin₄ : mgapSC ( ( b3★ ● StarBound.mb2 ` 360 )
                          ● ( ( ( $ 'b' ` 353 )
                              ● ( ( $ 'b' ` 354 ) ● ( $ 'b' ` 355 ) ` 356 )
                              ` 357 ) + ( $ 'b' ` 358 ) ` 359 ) ` 361 )
  ≡ just 0
mgap-●-pmin₄ = refl

-- TRAILING-STAR left (§6.2-ter): `((c●c) ● (d●d)★) ● (b⁶+b³)`.
--   The spine `c●c` and the body `d●d` are pair-free, the right
--   factor is multi-valued (lengths 6 and 3, own minimum 3 — the
--   cross pair), and the spine pairs a single non-empty star forest
--   against the right's trees: the minimum `1` is carried by the
--   record with forest weight 4 — `(4 + 3) ∸ 6 = 1`, admissible since
--   `6 ≤ 4 + 3` — while the star's own minimum forest (weight 2)
--   cannot balance a length-6 right tree: `2 + 3 < 6` (that pairing
--   is a DEFICIT node pair, no minimum carries it). The seq₂ family
--   is the right's own minimum 3. No earlier rule reaches this node:
--   the left is neither a bare star, a padded star nor a star-free
--   regex, no factor has a zero minimum (2 and 3), and the
--   distance/flat rules need shapes this node does not have.
mgap-●-pmin₅ : mgapSC ( ( ( ( $ 'c' ` 369 ) ● ( $ 'c' ` 370 ) ` 368 )
                          ● ( ( ( $ 'd' ` 366 ) ● ( $ 'd' ` 367 ) ` 365 )
                              * ( RE.ε∉fst RE.ε∉$ ) ` 362 ) ` 363 )
                          ● ( ( ( $ 'b' ` 373 )
                              ● ( ( $ 'b' ` 374 )
                                ● ( ( $ 'b' ` 379 )
                                  ● ( ( $ 'b' ` 380 )
                                    ● ( ( $ 'b' ` 381 ) ● ( $ 'b' ` 382 )
                                        ` 383 )
                                    ` 384 )
                                  ` 385 )
                                ` 386 )
                              ` 377 )
                            + ( ( $ 'b' ` 387 )
                              ● ( ( $ 'b' ` 388 ) ● ( $ 'b' ` 389 ) ` 390 )
                              ` 391 ) ` 371 ) ` 364 )
  ≡ just 1
mgap-●-pmin₅ = refl

-- A TRAILING-STAR left with a RELATED spine (§6.2-quater):
--   `((c²+c) ● (d●d)★) ● (b⁶+b³)`. The spine `c²+c` is STAR-FREE
--   with exactly one ordered pair (the sum's free cross pair
--   `c² > c`, lengths 2 and 1), the body `d●d` is pair-free, and the
--   right is multi-valued (lengths 6 and 3). The minimum `0` is a
--   PAIR-SET record: the spine pair (c², c) with TWO INDEPENDENT
--   star forests (weights 2 and 0) and INDEPENDENT right trees (3
--   and 6): `(2 + (2 + 3)) ∸ (1 + (0 + 6)) = 0`, admissible since
--   `7 ≤ 7`. Nothing earlier reaches this node: §6.2-ter refuses the
--   spine's pair, §6.3 refuses the star in the left, one COLLAPSED
--   forest at equal right trees costs at least 2 (the body's own
--   minimum), the right's own minimum is 3, and every PAIR-SET
--   record at zero forest difference costs at least the pair gap 1.
mgap-●-pmin₆ : mgapSC ( ( ( ( ( ( $ 'c' ` 443 ) ● ( $ 'c' ` 444 ) ` 445 )
                            + ( $ 'c' ` 446 ) ` 447 )
                           ● ( ( ( $ 'd' ` 448 ) ● ( $ 'd' ` 449 ) ` 450 )
                               * ( RE.ε∉fst RE.ε∉$ ) ` 451 ) ` 452 )
                          ● ( ( ( $ 'b' ` 460 )
                              ● ( ( $ 'b' ` 461 )
                                ● ( ( $ 'b' ` 462 )
                                  ● ( ( $ 'b' ` 463 )
                                    ● ( ( $ 'b' ` 464 ) ● ( $ 'b' ` 465 )
                                        ` 466 )
                                    ` 467 )
                                  ` 468 )
                                ` 469 )
                              ` 470 )
                            + b3 ` 471 ) ` 472 ) )
  ≡ just 0
mgap-●-pmin₆ = refl

--   the SAME left, single-valued right `b³`: the right shift cancels
--   and the minimum is the spine PAIR's own gap — the record (c², c)
--   at EQUAL star forests gives `(2 + (0 + 3)) ∸ (1 + (0 + 3)) = 1`
--   (admissible since `4 ≤ 5`); nothing goes below it because the
--   deficit bound caps the forest difference and every forest length
--   of this star is even. This node answered `nothing` before
--   §6.2-quater.
mgap-●-pmin₇ : mgapSC ( ( ( ( ( ( $ 'c' ` 443 ) ● ( $ 'c' ` 444 ) ` 445 )
                            + ( $ 'c' ` 446 ) ` 447 )
                           ● ( ( ( $ 'd' ` 448 ) ● ( $ 'd' ` 449 ) ` 450 )
                               * ( RE.ε∉fst RE.ε∉$ ) ` 451 ) ` 452 )
                          ● b3 ` 473 ) )
  ≡ just 1
mgap-●-pmin₇ = refl

-- the PAIR-SET rule (§6.3): a STAR-FREE left with related pairs and an
--   UNBOUNDED right. `mb2 = (b●b) + b` has exactly ONE ordered pair —
--   the cross pair of its injections, trees of length 2 and 1 (its
--   reverse is not ordered) — and `b2b★` is a PUMP side (period 2, even
--   lengths): NO pair of its trees sits at the left's difference 1, so
--   the exact-distance anchors find nothing and the node is starful, so
--   the enumeration does not apply. The scan runs at
--   `B = hb + per · suc (maxLen mb2)`: the equal-padding record of the
--   pair gives exactly its gap `2 ∸ 1 = 1`; a record at a DIFFERENCE
--   needs a realised distance at most 1 and the pump has none, and the
--   right's own minimum is 2. All three checks below answered `nothing`
--   before this rule.
mgap-●-pair₁ : mgapSC ( StarBound.mb2 ● b2b★ ` 290 ) ≡ just 1
mgap-●-pair₁ = refl

-- the same right, the left `((b●b)●(b●b)) + b`: its own minimum is 3,
--   but the pump DOES realise the difference 2, which stays admissible
--   (`1 + (x + 2) ≤ 4 + x`), and the DESCENDED record — the pair
--   against right trees at (2, 4) — reaches `4 + 2 ∸ (1 + 4) = 1`. The
--   record family, not the left's own gap, decides the node.
mgap-●-pair₂ : mgapSC ( ( ( b2b ● b2b ` 292 ) + ( $ 'b' ` 293 ) ` 291 )
                      ● b2b★ ` 294 ) ≡ just 1
mgap-●-pair₂ = refl

-- the DEFICIT shape, the reason the length-order gate was dropped:
--   `(b●b) + ((b●b)●b)` has exactly ONE ordered pair, the cross pair of
--   trees of length 2 and 3 — the LONGER tree SECOND, so the left has NO
--   admissible pair at all (its `KnownM?` is the `¬ NRP` verdict, and
--   the §6.1 exact-distance rule is decided NO here: the pump realizes
--   no odd distance). The pair IS admissible once padded TOWARD the
--   deficit: its gap is exactly the padding difference MINUS 1, and the
--   smallest difference the pump realizes at or above 1 is 2, so the
--   least gap is `2 ∸ 1 = 1` — the record at right lengths (2, 0), the
--   pump distance `per · suc δ` that `Semilinear.dist-ge` realizes
--   below the head bound (0 here). Before the deficit case this answered
--   `nothing`.
mgap-●-pair-def : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 296 ) ` 297 ) ` 295 )
                          ● b2b★ ` 298 ) ≡ just 1
mgap-●-pair-def = refl

-- the MIXED-UNION right (§6.3, union clause): a BOUNDED branch beside
--   a PUMPED one. `b4★` realises the multiples of 4 (period 4, head
--   value 0); the other branch is the single length 2. The merged side
--   is `sdd-sum` — neither ONE pump nor ONE bound — so the pump-side
--   extraction fails and the dispatch runs the mixed search at
--   `B = (hb ⊔ ub) + per · suc (maxLen l)`. The left `b5 + b4` has
--   one ordered pair (trees 5 ▹ 4, difference 1): the right realises
--   NO distance 1 (its distances are the multiples of 4 and the even
--   cross differences), so no gap-0 balance exists, and the record of
--   the pair at right lengths (0, 0) — the star's ε-tree on both
--   sides — gives gap 1. Before the union clause this answered
--   `nothing`.
b4★ : RE
b4★ = ( b2b ● b2b ` 320 ) * ( RE.ε∉fst (RE.ε∉fst RE.ε∉$) ) ` 321

mgap-●-mix₁ : mgapSC ( ( ( ( b2b ● b2b ` 305 ) ● ( $ 'b' ` 306 ) ` 304 )
                      + ( b2b ● b2b ` 307 ) ` 303 )
                      ● ( b2b + b4★ ` 308 )
                      ` 302 ) ≡ just 1
mgap-●-mix₁ = refl

-- the same MIXED right, a DEFICIT left: `(b●b) + ((b●b)●b)` carries
--   its one ordered pair with the LONGER tree second (deficit 1). The
--   pair only becomes admissible once padded TOWARD the deficit; the
--   record at right lengths (2, 0) — the bounded branch first, the
--   pumped one (its ε-tree) last — closes it to gap `|2 + 2 ∸ 3| = 1`,
--   and a gap 0 needs distance 1 across the right's trees, which no
--   pair REALISES (all its distances are EVEN).
mgap-●-mix₂ : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 313 ) ` 314 ) ` 312 )
                      ● ( b2b + b4★ ` 315 )
                      ` 311 ) ≡ just 1
mgap-●-mix₂ = refl

-- the NESTED-UNION right (§6.3, union clause, recursive case): the
--   PUMPED leaf sits INSIDE a branch: `b2b + (b4★ + b6)` — the side is
--   a `sdd-sum` of a bound and a `sdd-sum` (a pump and a bound), which
--   no merge rule collapses (`Sem-side` merges bounds and pumps only
--   pairwise). The spine walk (`mix-union?`) still finds exactly ONE
--   pumped leaf (the star, period 4, head value 0) beside BOUNDED
--   branches, glues the branch views (`nest∪ʳ`) and runs the same
--   search at `B = (hb ⊔ ub) + per · suc (maxLen l)` with the MERGED
--   complement bound `ub = 2 ⊔ 6`. The two bounded leaves have EVEN
--   lengths (2 and 6) and the star the multiples of 4, so the right
--   realises no ODD distance and no pair of its lengths balances the
--   left's difference 1; its own minimum is 2. The record at the
--   star's two ε-trees gives gap 1. Before this increment the side
--   was a nested `sdd-sum` and this answered `nothing`.
b6 : RE
b6 = ( b2b ● b2b ` 341 ) ● b2b ` 342

mgap-●-mix₃ : mgapSC ( StarBound.mb2
                     ● ( b2b + ( b4★ + b6 ` 332 ) ` 331 )
                     ` 330 ) ≡ just 1
mgap-●-mix₃ = refl

-- the same NESTED right, a DEFICIT left: the pair (trees 2 ◃ 3) has
--   no gap-0 record (odd distance 1 again unrealised), and the record
--   at (0, 0) — the star's ε-trees, inside the scan through the
--   branch view — gives gap `|2 ∸ 3| = 1`.
mgap-●-mix₄ : mgapSC ( ( b2b + ( b2b ● ( $ 'b' ` 336 ) ` 337 ) ` 335 )
                      ● ( b2b + ( b4★ + b6 ` 334 ) ` 333 )
                      ` 332 ) ≡ just 1
mgap-●-mix₄ = refl

-- TWO pumped leaves in the spine — the shape ONE pump view cannot
--   bound — never reaches the search either: every pump leaf is a
--   star, so BOTH halves of the top union carry an ε-tree, the
--   right's own status is `0` (`mgp-+-0`: the `choice-lr` cross pair
--   of the two ε-trees has gap `0 ∸ 0 = 0`), and that ZERO minimum
--   lifts through `seq₂` (`mgp-●-0ʳ`, run by `●-goM-r0` before the
--   scan dispatch) to settle the NODE at 0 — which is the truth:
--   `((w ● ε₁) , (w ● ε₂))` is an ordered node pair of gap 0. No
--   two-pump arm is needed.
mgap-●-mix₅ : mgapSC ( StarBound.mb2
                     ● ( ( b4★ + b2b ` 352 ) + ( b6 + b4★ ` 351 ) ` 350 )
                     ` 349 ) ≡ just 0
mgap-●-mix₅ = refl

-- the DGP side of the same shape: (b●b)★ ● b. The right factor `b` is
--   single-TREE, so the node's DNP pairs are exactly the seq₁-lifts of
--   the star's and the left DGP transports (`dgp-●ˡ-uniq`): the star's
--   2, exactly as `dgapZ b2b★` publishes for the star itself.
dgap-●-lift : dgapSC StarBound.star-●-b1 ≡ just 2
dgap-●-lift = refl

-- a single-VALUED but multi-tree right factor settles the node at 0:
--   `b + b` has one length (1) and two distinct trees, and the
--   reversed pair (RightU b, LeftU b) is a DNP pair (`no-ᵍ-+RL`);
--   padded by the same star forest its long-gap is 1 ∸ 1 = 0, the
--   least a long-gap can be, so the node DGP is published WITHOUT any
--   min-gap scan (`dgp-●ˡ-flat0`).
dgap-●-flat0 : dgapSC ( b2b★ ● ( ( $ 'b' ` 227 ) + ( $ 'b' ` 228 ) ` 226 )
                        ` 225 ) ≡ just 0
dgap-●-flat0 = refl

-- the `●` rule of item 1(b): the left factor HAS related pairs (a star
--   over a derivable body), its minimum is 0, and the seq₁-padding
--   carries it to the node — with a starful, NOT star-free node, so
--   the finite enumeration could not have answered this.
mgap-●-zero : mgapSC ( StarBound.star-★-mb2 ● b3 ` 198 ) ≡ just 0
mgap-●-zero = refl

-- the same shape with a NON-zero left minimum: (b●b)★ + b3 has
--   minimum 1 (the §7 sum check at loc 176), so the LEFT rule does
--   not fire — but the RIGHT factor is a star over a DERIVABLE body,
--   whose own minimum IS 0 (the swapped forests of `lift-swap`), so
--   `mgp-●-0ʳ` settles the node at 0. This is a starful node, so the
--   finite enumeration could not have answered it either.
mgap-●-nz : mgapSC ( ( b2b★ + b3 ` 176 ) ● StarBound.star-★-mb2 ` 199 )
  ≡ just 0
mgap-●-nz = refl

-- a star-free related left with a zero minimum ((b●b) + (b●b): the
--   cross pair of two equal-length trees): the rule fires BEFORE the
--   enumeration and agrees with it.
mgap-●-zero-sf : mgapSC ( ( b2b + b2b ` 201 ) ● b3 ` 202 ) ≡ just 0
mgap-●-zero-sf = refl

-- BOTH factors are stars with NON-zero minima (each 2), and the node
--   is starful: neither zero rule fires and the finite enumeration
--   cannot apply. The EXACT-DISTANCE rule settles it: the left
--   factor's minimum pair (lengths 2, 0) is balanced by a right tree
--   of length 2 (found by `at-dec`) — the pair of totals `2 + 0 =
--   0 + 2` is ordered by seq₁ and has gap 0.
mgap-●-dist : mgapSC ( b2b★ ● b2b★ ` 208 ) ≡ just 0
mgap-●-dist = refl

-- the §6.1 shape: the left factor has NO ordered pair at all — its
--   only related pair (ε-tree , b2b-tree) is a DEFICIT pair (lengths
--   0 < 2), so its status is the EMPTY verdict and no minimum of it
--   is ever published — and the right factor is a star with NON-zero
--   minimum 2. The rule still fires on the `rp?` WITNESS: the deficit
--   pair is balanced by the star's own minimum pair (lengths 2, 0):
--   totals `0 + 2 = 2 + 0`, gap 0. The node is starful, so neither
--   zero rule nor the finite enumeration could have answered it.
mgap-●-def : mgapSC ( ( ε + b2b ` 216 ) ● b2b★ ` 217 ) ≡ just 0
mgap-●-def = refl

-- the shape of item 1(a) EXACTLY: both sides have KNOWN statuses,
--   both are unbounded, NEITHER has an ε-tree (lengths ≥ 2) and no
--   zero minimum on either side (both minima are 2). No zero rule
--   fires; the cross window is decided by the description engine
--   (`+-ub`), and the minimum is 0 — the two sides have the SAME
--   length set {2, 4, 6, …}.
mgap-+-nz : mgapSC ( ( b2b ● b2b★ ` 203 ) + ( b2b ● b2b★ ` 203 ) ` 204 )
  ≡ just 0
mgap-+-nz = refl

-- the same pair of factors with a right side whose minimum IS 0 (the
--   star over the derivable body mb2): the lift mgp-+ʳ0 settles the
--   node, and this is a shape the window fold could NOT reach (both
--   sides unbounded).
mgap-+-0r : mgapSC ( ( b2b ● b2b★ ` 205 ) + StarBound.star-★-mb2 ` 206 )
  ≡ just 0
mgap-+-0r = refl
```

```agda
-- ===== §6.4 checks: min-gap fuel at the residual =====

-- data: A1 = d³ + d² has exactly one ordered pair, its cross pair
--   (gap 1); B1 = e + e² has lengths {1, 2}, so the ●-dist balance
--   fires at lM = A1 ● B1 and the published minimum of the NODE is
--   the gap-0 pair (d³-tree ● e-tree , d²-tree ● e²-tree), both of
--   length 4.
d3 : RE
d3 = ( $ 'd' ` 401 ) ● ( ( $ 'd' ` 402 ) ● ( $ 'd' ` 403 ) ` 404 ) ` 405

d2 : RE
d2 = ( $ 'd' ` 406 ) ● ( $ 'd' ` 407 ) ` 408

A1 : RE
A1 = d3 + d2 ` 409

B1 : RE
B1 = ( $ 'e' ` 410 ) + ( ( $ 'e' ` 411 ) ● ( $ 'e' ` 412 ) ` 413 ) ` 414

lM : RE
lM = A1 ● B1 ` 415

-- right factor of range 1 (lengths 1 and 0):
rM : RE
rM = ( $ 'c' ` 416 ) + ε ` 417

-- right factor of a single length 2:
rM2 : RE
rM2 = ( $ 'c' ` 420 ) ● ( $ 'c' ` 421 ) ` 422

mgap-lM : mgapSC lM ≡ just 0
mgap-lM = refl

-- the fuel pair the structural search reaches FIRST (the A1 pair,
--   gap 1) FAILS the bounds test at rM (range 1): the unfueled leg
--   answers nothing.
resid-lM-old : is-just (sp-●-right {lM} {rM} {418} (nrp? lM)) ≡ false
resid-lM-old = refl

-- the MINIMUM pair (gap 0) passes the same test: the fueled leg
--   builds the ShortPair witness at node 418.
resid-lM-new : is-just (sp-●-right-min {lM} {rM} {418}) ≡ true
resid-lM-new = refl

-- and at a single-length right even the minimum pair finds no
--   partner: the nothing here is the decided verdict for the shape,
--   not a stop.
resid-lM-no : is-just (sp-●-right-min {lM} {rM2} {419}) ≡ false
resid-lM-no = refl
```

```agda
-- ===== §6.5 checks: the headline assembler =====
-- Locations 480–508 and 510–522 are fresh labels. The block exercises
-- every decision shape: both certificate (yes) sides, both witness (no)
-- sides, the exact residual tests in BOTH directions (including the
-- FIT record, which closes the case the min-gap record could not
-- answer), the fuel and fuel-free star legs.

-- helpers: the POLARITY of a decided verdict, so a check pins the
--   ANSWER and not only its existence — a don't-know reads `false`
--   for both.
-- Used by: the checks below.
dec-yes? : {A : Set} → Maybe ( Dec A ) → Bool
dec-yes? (just (yes _)) = true
dec-yes? _              = false

dec-no? : {A : Set} → Maybe ( Dec A ) → Bool
dec-no? (just (no _)) = true
dec-no? _             = false

-- (1) derivation-free indices are DECIDED and certified (only one
--   tree at ε and at a letter — no pair exists at all):
dec-Iso-ε : is-just (dec-Iso? ε) ≡ true
dec-Iso-ε = refl
dec-Iso-$ : is-just (dec-Iso? ( $ 'q' ` 480 )) ≡ true
dec-Iso-$ = refl

-- (2) `b + b` over two single letters: the LR cross pair is in BOTH
--   orders (the identical inner rule `choice-lr`), the RL pair in
--   neither (`no-ᵍ-+RL`) — a genuine YES certificate THROUGH the
--   glue: the `ᵖ→ᵍ` half runs `der-≟` at the cross pair:
dec-Iso-++ : is-just (dec-Iso? ( ( $ 'b' ` 481 ) + ( $ 'b' ` 482 ) ` 483 ))
           ≡ true
dec-Iso-++ = refl

-- (3) the star over a PAIR-FREE body: star-cons-nil pairs are not
--   short (the winner is longer), the star-head/star-tail pairs are
--   blocked by the body — no counterexample pair at the star either,
--   certified (a shape `Descend.find-witness?` only searched):
dec-Iso-b2b★ : is-just (dec-Iso? b2b★) ≡ true
dec-Iso-b2b★ = refl

-- (4) witnesses BUILT by the recursion: short at B1 (the `choice-lr`
--   cross pair with |e| < |e●e|) and long at B1 (the reversed pair,
--   no derivation, |e| < |e●e|):
dec-SP-B1 : is-just (dec-Short? B1) ≡ true
dec-SP-B1 = refl
dec-LP-B1 : is-just (dec-Long? B1) ≡ true
dec-LP-B1 = refl

-- (5) the EXACT residual test at ● (the min-gap record of the left):
--   A1 publishes its status, and its minimum pair (gap 1) does NOT
--   balance against the range-1 right — the no-side of the exact
--   decision settles the node:
KnownM-A1 : is-just (KnownM? A1) ≡ true
KnownM-A1 = refl
dec-SP-490 : is-just (dec-Short? ( A1 ● rM ` 490 )) ≡ true
dec-SP-490 = refl

-- (6) the EXACT dual test at ● (the min-diff record of the left):
--   A1 publishes its DGP status (`inj₁`) and its minimal long-gap is
--   never BELOW the span of either right side, so both residuals are
--   REFUTED — the no-side of `residLP-●?`, which assumes nothing
--   about the record's lengths (MinGap `residLP-no`):
KnownD-A1 : is-just (KnownD? A1) ≡ true
KnownD-A1 = refl
residLP-492 : dec-no? (lp-●-resid? {A1} {rM2}) ≡ true
residLP-492 = refl
residLP-490 : dec-no? (lp-●-resid? {A1} {rM}) ≡ true
residLP-490 = refl

-- and the NODES follow: the long side that used to stall is settled,
--   so `dec-Iso?` certifies both (the short side was already decided
--   by the exact test above, and `dec-Long?` answers `no` at 490):
dec-Iso-492 : dec-yes? (dec-Iso? ( A1 ● rM2 ` 492 )) ≡ true
dec-Iso-492 = refl
dec-SP-492 : is-just (dec-Short? ( A1 ● rM2 ` 492 )) ≡ true
dec-SP-492 = refl
dec-Iso-491 : is-just (dec-Iso? ( A1 ● rM ` 491 )) ≡ true
dec-Iso-491 = refl
dec-LP-490 : dec-no? (dec-Long? ( A1 ● rM ` 490 )) ≡ true
dec-LP-490 = refl

-- the min-gap record ALONE, i.e. `lp-●-go` with its second leg
--   removed — the ablation that shows WHERE the fit record is needed.
-- Used by: residLP-abl-stL, residLP-abl-lF.
lp-●-rec-only : ∀ { l s : RE } → Maybe ( Dec ( TopLong● l s ) )
lp-●-rec-only {l} {s} with KnownD? l
... | just (inj₁ dgp) = residLP-●? {l} {s} dgp (bounds s)
... | just (inj₂ ¬dnp) = just (no (λ tl → ¬dnp (tl→dnp tl)))
... | nothing = nothing

-- (6b) the former stall of the dual test, CLOSED by the FIT record.
--   stL's min-diff record pairs a TWO-letter tree against a ONE-letter
--   tree, so it is the LONGER pair (|v| < |u|, no residual shape) and
--   its long-gap is 0 — both read off the `no` verdict at the span
--   itself (rM2: span 0), which needs no shape at all (`residLP-no`
--   reads only minimality and the span bound). BELOW the span (rM:
--   span 1) that record built no witness and said nothing: the ablation
--   check below REPRODUCES that don't-know, and it is what used to
--   stall the node. The FIT search over the COMPLETE pair list of stL
--   says exactly what the record could not: stL has NO pair carrying
--   the residual's shape |u₁| ≤ |v₁|. Its trees are the ONE-letter
--   tree of the first branch and the TWO-letter tree of the second, and
--   at a `+` the FIRST branch wins the greedy order whatever the
--   lengths, so `¬ (u >ᵍ v)` holds for this pair ONLY in the direction
--   that puts the longer tree first; `residLP-fit?` therefore REFUTES
--   the residual and the node that used to stall is decided:
stL : RE
stL = ( $ 'a' ` 500 ) + ( ( $ 'a' ` 501 ) ● ( $ 'a' ` 502 ) ` 503 ) ` 504

KnownD-stL : is-just (KnownD? stL) ≡ true
KnownD-stL = refl
residLP-abl-stL : is-just (lp-●-rec-only {stL} {rM}) ≡ false
residLP-abl-stL = refl
residLP-st-span : dec-no? (lp-●-resid? {stL} {rM}) ≡ true
residLP-st-span = refl
residLP-st-zero : dec-no? (lp-●-resid? {stL} {rM2}) ≡ true
residLP-st-zero = refl
dec-Iso-st : is-just (dec-Iso? ( stL ● rM2 ` 505 )) ≡ true
dec-Iso-st = refl
dec-Iso-st2 : is-just (dec-Iso? ( stL ● rM ` 522 )) ≡ true
dec-Iso-st2 = refl


-- (6c) the YES side of the original test, and the witness it builds:
--   A1's record has long-gap 1 (the `no` verdicts above cap it, the
--   `yes` below exceeds it), so a right of span 2 REALISES the
--   residual — and the node carries a real LongPair through
--   `TopLong-●→`. At an unbounded right the pump does the same, and
--   that witness refutes `Iso` (the `no` verdict of the headline):
rM3 : RE
rM3 = ( ( $ 'c' ` 484 ) ● ( $ 'c' ` 485 ) ` 486 ) + ε ` 487

residLP-A1-span2 : dec-yes? (lp-●-resid? {A1} {rM3}) ≡ true
residLP-A1-span2 = refl

residLP-A1-ub : dec-yes? (lp-●-resid? {A1} {b2b★}) ≡ true
residLP-A1-ub = refl

dec-LP-506 : dec-yes? (dec-Long? ( A1 ● rM3 ` 506 )) ≡ true
dec-LP-506 = refl

dec-LP-507 : dec-yes? (dec-Long? ( A1 ● b2b★ ` 507 )) ≡ true
dec-LP-507 = refl

dec-Iso-508 : dec-no? (dec-Iso? ( A1 ● b2b★ ` 508 )) ≡ true
dec-Iso-508 = refl

-- (6d) the YES side the fit record reaches and the min-gap record
--   cannot. lF's trees are lengths 2 (first branch), 1 and 3 (the two
--   branches of the right side); at a `+` the EARLIER branch wins the
--   greedy order whatever the lengths, so the only pair of MINIMAL
--   long-gap is the THREE-letter tree against the ONE-letter tree of
--   the right-hand `+` — long-gap 0 and NO residual shape — and the
--   ablation check below confirms the min-gap record answers `nothing`
--   here. lF DOES however carry pairs of the residual's shape (the
--   ONE-letter tree against the TWO-letter one, and the TWO- against
--   the THREE-letter one), and their long-gap 1 is the FIT minimum:
--   below a right of span 2 (rM3) the residual is REALISED, at span 1
--   (rM) and at span 0 (rM2) it is REFUTED — the fit minimum is
--   exactly the number the span test needs, where the record's 0 could
--   only ever say "below" without a witness. The witness then decides
--   the node: a real LongPair, and `Iso` refuted.
lF : RE
lF = ( ( $ 'c' ` 510 ) ● ( $ 'c' ` 511 ) ` 512 )
   + ( ( $ 'b' ` 513 ) + ( ( $ 'd' ` 514 ) ● ( ( $ 'd' ` 515 ) ● ( $ 'd' ` 516 ) ` 517 ) ` 518 ) ` 519 ) ` 520

residLP-abl-lF : is-just (lp-●-rec-only {lF} {rM3}) ≡ false
residLP-abl-lF = refl
residLP-lF-span2 : dec-yes? (lp-●-resid? {lF} {rM3}) ≡ true
residLP-lF-span2 = refl
residLP-lF-span1 : dec-no? (lp-●-resid? {lF} {rM}) ≡ true
residLP-lF-span1 = refl
residLP-lF-span0 : dec-no? (lp-●-resid? {lF} {rM2}) ≡ true
residLP-lF-span0 = refl

dec-LP-521 : dec-yes? (dec-Long? ( lF ● rM3 ` 521 )) ≡ true
dec-LP-521 = refl
dec-Iso-521 : dec-no? (dec-Iso? ( lF ● rM3 ` 521 )) ≡ true
dec-Iso-521 = refl

-- (7) the star legs: the `+` shape of `KnownM-sum₄` — the one whose
--   STATUS used to be the don't-know before the star-free
--   fall-through — is DECIDED for ShortPair, and the star LIFTS the
--   body's decision without ever asking the body's status record:
nε-bl2 : ε∉ ( ( $ 'b' ` 178 ) + b2b ` 179 )
nε-bl2 = RE.ε∉_+_ RE.ε∉$ (RE.ε∉fst RE.ε∉$)
dec-SP-bl2★ : is-just (dec-Short? ( ( ( $ 'b' ` 178 ) + b2b ` 179 )
                                   * nε-bl2 ` 494 )) ≡ true
dec-SP-bl2★ = refl

-- (8) the FUEL witness path at a star: the body has NO short pair
--   but an `NRP` pair (gap 1) — `sp-★-nrp` converts the fuel into a
--   star witness:
dec-SP-mb2★ : is-just (dec-Short? StarBound.star-★-mb2) ≡ true
dec-SP-mb2★ = refl

-- (9) an Iso certificate through ●: two pair-free factors, both
--   residuals REFUTED through the projections `ts→nrp`/`tl→dnp` of
--   the computed `inj₂` statuses of the left:
dec-Iso-● : is-just (dec-Iso? ( b2b ● ( ( $ 'c' ` 496 ) ● ( $ 'c' ` 497 )
                                        ` 499 ) ` 498 )) ≡ true
dec-Iso-● = refl

-- (10) THE ORACLE FALL-THROUGH AT THE NODE. `b + c` is two letters:
--   neither child has a LongPair, the cross witness needs |v| < |u| and
--   equal lengths do not give it, so `dec-Long? (b + c)` is an EXACT no —
--   and its DGP record (the RL pair, long-gap 0, equal lengths so it
--   carries the residual's shape) used to be the don't-know that
--   `lp-●-resid?` cannot work without. Below the span 2 of rM3 the
--   residual is REALISED, and that is the only route to the node: the
--   witness decides it and `Iso` is refuted. Locations 636-640 are fresh labels.
dec-LP-+-resid : dec-yes? (dec-Long? ( ( ( $ 'b' ` 637 )
                              + ( $ 'c' ` 638 ) ` 639 )
                           ● rM3 ` 640 )) ≡ true
dec-LP-+-resid = refl
dec-Iso-+-resid : dec-no? (dec-Iso? ( ( ( $ 'b' ` 637 )
                             + ( $ 'c' ` 638 ) ` 639 )
                          ● rM3 ` 640 )) ≡ true
dec-Iso-+-resid = refl

-- (11) A GAP-0 MINIMUM OF THE RIGHT FACTOR OF A `●` (`zeroDMin?` +
--   `dgp-●-0ʳ`, run by `●-goD-0ʳ`): a right factor whose DGP sits at
--   LONG-GAP 0 gives the NODE a DGP at 0, and NOTHING is asked of the
--   left factor. The right `g0-0` = `b + (b ● b)` carries that record
--   for the same reason as `dgap-chain-+` above — its reversed cross
--   pair is never ordered (`no-ᵍ-+RL`) and its long-gap is `1 ∸ 2 = 0`
--   — and it has TWO lengths, so the single-valued-right rule declines
--   as well; both lefts below contain a star, so the exact enumeration
--   has no tree list to work with. Locations 700-724 are fresh labels.
g0-0 : RE
g0-0 = ( $ 'b' ` 700 ) + ( ( $ 'b' ` 701 ) ● ( $ 'b' ` 702 ) ` 703 ) ` 704

nε-g0 : ε∉ g0-0
nε-g0 = RE.ε∉_+_ RE.ε∉$ (RE.ε∉fst RE.ε∉$)

nε-c2 : ε∉ ( ( $ 'c' ` 710 ) ● ( $ 'c' ` 711 ) ` 712 )
nε-c2 = RE.ε∉fst RE.ε∉$

-- the right factor's own record, at 0 — the input the leg reads:
dgap-g0 : dgapSC g0-0 ≡ just 0
dgap-g0 = refl

-- the two shapes: a star over a PAIR-FREE body, and a star over a body
--   that HAS a related pair (the related-left branch of KnownD?).
star-c2 : RE
star-c2 = ( ( $ 'c' ` 710 ) ● ( $ 'c' ` 711 ) ` 712 ) * nε-c2 ` 713

star-g0 : RE
star-g0 = g0-0 * nε-g0 ` 719

KnownD-★-c2 : is-just (KnownD? ( star-c2 ● g0-0 ` 720 )) ≡ true
KnownD-★-c2 = refl
dgap-★-c2 : dgapSC ( star-c2 ● g0-0 ` 720 ) ≡ just 0
dgap-★-c2 = refl

KnownD-★-sum : is-just (KnownD? ( star-g0 ● g0-0 ` 722 )) ≡ true
KnownD-★-sum = refl
dgap-★-sum : dgapSC ( star-g0 ● g0-0 ` 722 ) ≡ just 0
dgap-★-sum = refl

-- the same two nodes AT THE HEADLINE, composed with the span-2 right:
--   the residual is REALISED below its span, the witness decides the
--   node and `Iso` is refuted. First star-containing LEFTS decided
--   this way.
dec-LP-★-c2 : dec-yes? (dec-Long? ( ( star-c2 ● g0-0 ` 720 )
                                  ● rM3 ` 721 )) ≡ true
dec-LP-★-c2 = refl
dec-Iso-★-c2 : dec-no? (dec-Iso? ( ( star-c2 ● g0-0 ` 720 )
                                 ● rM3 ` 721 )) ≡ true
dec-Iso-★-c2 = refl
dec-LP-★-sum : dec-yes? (dec-Long? ( ( star-g0 ● g0-0 ` 722 )
                                   ● rM3 ` 723 )) ≡ true
dec-LP-★-sum = refl
dec-Iso-★-sum : dec-no? (dec-Iso? ( ( star-g0 ● g0-0 ` 722 )
                                  ● rM3 ` 723 )) ≡ true
dec-Iso-★-sum = refl

-- (12) THE FIT RULE (`●-goD-fit` + MinGap `dnp-●ˡ-pad²`/`dgap-●-pad²`):
--   a ● whose LEFT factor carries a DNP pair is decided at 0 once the
--   right factor's TREE RANGE absorbs that pair's long-gap. The node
--   that the previous ablation recorded as a don't-know is now decided:
--   `star-c2` = `(c●c)★` publishes the pair of two forests whose
--   long-gap is ONE BODY = 2 (the ordered direction at a star is the
--   extension, so a non-ordered pair differs by at least one body), and
--   `rM3` = `(c●c) + ε` is BOUNDED with MIN tree ε and MAX tree `c●c`
--   — a range of exactly 2. Padding the pair's shorter tree by `c●c`
--   and its longer tree by ε is a node DNP pair of long-gap
--   `2 + 0 ∸ 2 = 0`. Neither of the other routes reaches this node: the
--   right's minimum is POSITIVE (`dgapSC rM3 ≡ just 2`) and
--   `flatVal? rM3` declines (two lengths).
KnownD-★-fit : is-just (KnownD? ( star-c2 ● rM3 ` 724 )) ≡ true
KnownD-★-fit = refl
dgap-★-fit : dgapSC ( star-c2 ● rM3 ` 724 ) ≡ just 0
dgap-★-fit = refl

-- THE UNBOUNDED BRANCH ASKS NO QUESTION: `pR` = `(d ● d)★` carries a
--   POSITIVE minimum (its DNP pairs are forest pairs of a single-tree
--   body, shortest difference one body = 2) and is UNBOUNDED, so
--   `bigTree` absorbs any difference — the same pair of factors that
--   answered the don't-know before this rule, in BOTH positions.
zL : RE
zL = ( $ 'b' ` 730 ) + ( $ 'c' ` 731 ) ` 732

nε-dd : ε∉ ( ( $ 'd' ` 733 ) ● ( $ 'd' ` 734 ) ` 735 )
nε-dd = RE.ε∉fst RE.ε∉$

pR : RE
pR = ( ( $ 'd' ` 733 ) ● ( $ 'd' ` 734 ) ` 735 ) * nε-dd ` 736

dgap-pR : dgapSC pR ≡ just 2
dgap-pR = refl
dgap-zL : dgapSC zL ≡ just 0
dgap-zL = refl

KnownD-0ˡ : is-just (KnownD? ( zL ● pR ` 737 )) ≡ true
KnownD-0ˡ = refl
dgap-0ˡ : dgapSC ( zL ● pR ` 737 ) ≡ just 0
dgap-0ˡ = refl

KnownD-fit-ub : is-just (KnownD? ( pR ● pR ` 738 )) ≡ true
KnownD-fit-ub = refl
dgap-fit-ub : dgapSC ( pR ● pR ` 738 ) ≡ just 0
dgap-fit-ub = refl

-- THE RANGE TEST FAILS HERE, BUT THE NODE IS NO LONGER A DON'T-KNOW:
--   the PAIR rule (§7 (14), `●-goD-pairR`) settles it. `star-c4` =
--   `((c●c)●(c●c))★` has ONE tree per body length (all letters equal),
--   so its published pair sits at long-gap 4 — above the range 2 of
--   `rM3`, and `4 + 0 > 2` is the failing FIT test. The MIN test still
--   fires (`2 ≤ 4 ∸ 2`), below. Locations 740-748 are fresh labels.
nε-c4 : ε∉ ( ( ( $ 'c' ` 740 ) ● ( $ 'c' ` 741 ) ` 742 )
           ● ( ( $ 'c' ` 743 ) ● ( $ 'c' ` 744 ) ` 745 ) ` 746 )
nε-c4 = RE.ε∉fst (RE.ε∉fst RE.ε∉$)

star-c4 : RE
star-c4 = ( ( ( $ 'c' ` 740 ) ● ( $ 'c' ` 741 ) ` 742 )
          ● ( ( $ 'c' ` 743 ) ● ( $ 'c' ` 744 ) ` 745 ) ` 746 )
          * nε-c4 ` 747

dgap-★-c4 : dgapSC star-c4 ≡ just 4
dgap-★-c4 = refl

-- (13) THE MIN OF THE TWO FAMILIES (`●-goD-min` + MinGap `lb-DNP-●`):
--   the same node is settled at a NON-ZERO value. The left family
--   cannot beat the right one: the right pair lifts past ANY left tree
--   with its long-gap UNCHANGED (`R = 2`), while a left pair padded by
--   two trees of `rM3` loses at most the MAX length 2, so its best is
--   `4 ∸ 2 = 2 ≥ R`. The test `R ≤ L ∸ M` is exactly what makes the
--   bound airtight, and the node's value is the right's own.
KnownD-min-c4 : is-just (KnownD? ( star-c4 ● rM3 ` 748 )) ≡ true
KnownD-min-c4 = refl
dgap-min-c4 : dgapSC ( star-c4 ● rM3 ` 748 ) ≡ just 2
dgap-min-c4 = refl

-- THE `smaller` TEST OF THE MIN RULE NO LONGER OPENS A DON'T-KNOW:
--   widening the right factor's RANGE makes the left family the smaller
--   one, and the PAIR rule (§7 (14)) publishes its value. `rM4` =
--   `((c●c)●c) + ε` has MAX length 3 and MIN length 0 (the ε), so its
--   own minimum is the always-present `RL` cross pair at long-gap
--   `3 ∸ 0 = 3`: the MIN test `3 ≤ 4 ∸ 3` fails, the FIT test
--   `4 + 0 > 3` fails, `flatVal? rM4` declines and the node is not
--   star-free. The PAIR rule reads the right factor's WHOLE RANGE
--   `M ∸ m` in place of `M` — here the two coincide, `3 ∸ 0 = 3`, so
--   its comparison fails too and what it publishes is the LEFT pair's
--   REACHED value: the record's pair padded at the right's MAX tree (3
--   letters) and its MIN tree (ε), long-gap `4 ∸ 3 = 1`. With `rM3`
--   (max 2, min 0) the MIN test held and the SAME left factor answered
--   2 above. Locations 750-756 are fresh.
rM4 : RE
rM4 = ( ( ( $ 'c' ` 750 ) ● ( $ 'c' ` 751 ) ` 752 )
      ● ( $ 'c' ` 753 ) ` 754 )
      + ε ` 755

KnownD-pair-a1 : is-just (KnownD? ( star-c4 ● rM4 ` 756 )) ≡ true
KnownD-pair-a1 = refl
dgap-pair-a1 : dgapSC ( star-c4 ● rM4 ` 756 ) ≡ just 1
dgap-pair-a1 = refl

-- THE OTHER SIDE OF THE MIN TEST (`L ∸ M < R`): the TIGHTEST member of
--   that window over the SAME right the positive case above uses.
--   `star-c3` = `(c●(c●c))★` is a chain body: ONE tree per length, so
--   it has NO DNP pair of its own and its star value is the
--   `lift-dmin` value, the body's min length 3 (MinGap `dgpZ-★`);
--   against `rM3` its pair cannot be absorbed (`3 > 2`) and its best
--   is `3 ∸ 2 = 1 < 2` — the MIN rule declines, and the PAIR rule
--   settles the node at that REACHED value 1. (The bare inequality
--   `M < L` is NOT the window: the 4-letter chain star over the same
--   right has `4 ∸ 2 = 2 ≥ 2` and the MIN rule decides it at 2 above.)
--   Locations 757-763 are fresh labels.
nε-c3 : ε∉ ( ( $ 'c' ` 757 ) ● ( ( $ 'c' ` 758 ) ● ( $ 'c' ` 759 ) ` 760 ) ` 761 )
nε-c3 = RE.ε∉fst RE.ε∉$

star-c3 : RE
star-c3 = ( ( $ 'c' ` 757 ) ● ( ( $ 'c' ` 758 ) ● ( $ 'c' ` 759 ) ` 760 ) ` 761 )
          * nε-c3 ` 762

dgap-★-c3 : dgapSC star-c3 ≡ just 3
dgap-★-c3 = refl

KnownD-pair-a2 : is-just (KnownD? ( star-c3 ● rM3 ` 763 )) ≡ true
KnownD-pair-a2 = refl
dgap-pair-a2 : dgapSC ( star-c3 ● rM3 ` 763 ) ≡ just 1
dgap-pair-a2 = refl

-- (14) THE PAIR TEST (`●-goD-pairR` + MinGap `lb-DNP-●-pairR`): which
--   side's witness is published is decided on the right factor's WHOLE
--   LENGTH RANGE `M ∸ m`, NOT on its MAX length — a left pair cannot be
--   cancelled by more than the RANGE, because BOTH right trees carry
--   length and the shorter one sits at the factor's MIN length.
--   `sPair` = `(c⁴) + (c²)` has TWO trees, a 4-letter one in the LEFT
--   summand and a 2-letter one in the RIGHT: the always-present `RL`
--   cross pair is its only DNP pair, so its own minimum is `4 ∸ 2 = 2`,
--   its max length is 4 and its MIN length is 2. Over `star-c4`
--   (published at 4) the FIT test `4 + 2 > 4` and the MIN test
--   `2 > 4 ∸ 4 = 0` both decline, while the PAIR test
--   `2 ≤ 4 ∸ (4 ∸ 2) = 2` HOLDS: the RIGHT minimum is the node's,
--   witnessed by the right pair lifted past ANY left tree. This is the
--   shape the MIN rule cannot reach — it asks `R ≤ L ∸ M` and the right
--   factor's own MIN length is what the left pair's padding cannot
--   cancel. Locations 766-777 are fresh labels.
sPair : RE
sPair = ( ( ( $ 'c' ` 766 ) ● ( $ 'c' ` 767 ) ` 768 )
        ● ( ( $ 'c' ` 769 ) ● ( $ 'c' ` 770 ) ` 771 ) ` 772 )
        + ( ( $ 'c' ` 773 ) ● ( $ 'c' ` 774 ) ` 775 ) ` 776

dgap-sPair : dgapSC sPair ≡ just 2
dgap-sPair = refl

KnownD-pair-r : is-just (KnownD? ( star-c4 ● sPair ` 777 )) ≡ true
KnownD-pair-r = refl
dgap-pair-r : dgapSC ( star-c4 ● sPair ` 777 ) ≡ just 2
dgap-pair-r = refl

-- THE SAME TEST ON THE OTHER SIDE: `sPairBig` = `(c⁵) + (c²)` differs
--   from `sPair` by ONE letter in the left summand — its minimum sits
--   at `5 ∸ 2 = 3` and its range is `5 ∸ 2 = 3` — so the PAIR test
--   `3 > 4 ∸ (5 ∸ 2) = 1` DECLINES and the LEFT side wins: the node
--   publishes the left pair padded at the two EXTREME trees of the
--   right, `4 ∸ 3 = 1`, not the right's `3`. The two nodes above differ
--   in that comparison alone and their published numbers differ with it
--   — the test is exactly the rule's scope. Locations 778-791 are fresh
--   labels.
sPairBig : RE
sPairBig = ( ( ( ( $ 'c' ` 778 ) ● ( $ 'c' ` 779 ) ` 780 )
             ● ( ( $ 'c' ` 781 ) ● ( $ 'c' ` 782 ) ` 783 ) ` 784 )
             ● ( $ 'c' ` 785 ) ` 786 )
           + ( ( $ 'c' ` 787 ) ● ( $ 'c' ` 788 ) ` 789 ) ` 790

dgap-sPairBig : dgapSC sPairBig ≡ just 3
dgap-sPairBig = refl

KnownD-pair-l : is-just (KnownD? ( star-c4 ● sPairBig ` 791 )) ≡ true
KnownD-pair-l = refl
dgap-pair-l : dgapSC ( star-c4 ● sPairBig ` 791 ) ≡ just 1
dgap-pair-l = refl

-- THE WINDOW OF THE `●` D FAMILY IS CLOSED once both child records
--   CARRY A PAIR: at a BOUNDED right either the FIT test holds or the
--   PAIR rule fires UNCONDITIONALLY, and an UNBOUNDED right is the FIT
--   rule's case (its `bigTree` absorbs any difference). What stayed
--   out of reach there — a MISSING record — is now REFUTED to occur:
--   `KnownD-known` (§6 TOTALITY) gives every factor a record; an
--   `inj₂` right is a single-VALUED right (`not-flat→dnp`) and the
--   single-valued dispatch covers it, and the tail closes the rest
--   (§7 (16)).

-- (15) THE NEW RECORDS CARRY THE HEADLINE. `dec-Long?` at a `●` reads
--   the LEFT factor's DGP record (its residual leg `lp-●-resid?` runs on
--   `KnownD? l`, §6.5), so a node the MIN/PAIR rules decide becomes a
--   usable LEFT factor one level up. The three nodes below have left
--   factors that were don't-knows two increments ago; each now reaches a
--   `Dec (LongPair …)`, a `Dec (ShortPair …)` and a `Dec (Iso …)`.
--   `pair-1` = `(((c●c)●(c●c))★ ● sPair) ● rM3`: BOTH witness questions
--   come back NO, so the node carries an `Iso` **YES CERTIFICATE** — the
--   first one built over a star-containing left through a DGP record
--   (the two tests run on the left factor's published numbers, D = 2 by
--   the PAIR rule and M = 2, read below). `pair-2`/`pair-3` carry left
--   factors the PAIR rule settled at 1 and witnesses on BOTH sides: there
--   `Iso` is REFUTED. Locations 900-917 are fresh labels.
pair-1 = ( star-c4 ● sPair ` 900 ) ● rM3 ` 901
pair-2 = ( star-c4 ● rM4 ` 902 ) ● rM3 ` 903
pair-3 = ( star-c3 ● rM3 ` 904 ) ● rM3 ` 905

mgap-pair-1 : mgapSC ( star-c4 ● sPair ` 900 ) ≡ just 2
mgap-pair-1 = refl
dgap-pair-1 : dgapSC ( star-c4 ● sPair ` 900 ) ≡ just 2
dgap-pair-1 = refl

dec-SP-pair-1 : dec-no? (dec-Short? pair-1) ≡ true
dec-SP-pair-1 = refl
dec-LP-pair-1 : dec-no? (dec-Long? pair-1) ≡ true
dec-LP-pair-1 = refl
dec-Iso-pair-1 : dec-yes? (dec-Iso? pair-1) ≡ true
dec-Iso-pair-1 = refl

dec-SP-pair-2 : dec-yes? (dec-Short? pair-2) ≡ true
dec-SP-pair-2 = refl
dec-LP-pair-2 : dec-yes? (dec-Long? pair-2) ≡ true
dec-LP-pair-2 = refl
dec-Iso-pair-2 : dec-no? (dec-Iso? pair-2) ≡ true
dec-Iso-pair-2 = refl

dec-SP-pair-3 : dec-yes? (dec-Short? pair-3) ≡ true
dec-SP-pair-3 = refl
dec-LP-pair-3 : dec-yes? (dec-Long? pair-3) ≡ true
dec-LP-pair-3 = refl
dec-Iso-pair-3 : dec-no? (dec-Iso? pair-3) ≡ true
dec-Iso-pair-3 = refl

-- THE SAME AUDIT ON DEEPER SHAPES — the new records mixed with stars,
--   sums and UNBOUNDED factors, to a nesting depth of three. Every one
--   of the five ANSWERS with a record, none is a don't-know; and the
--   D value of the `pair-1` node itself is `0` (its left pair at 2 is
--   absorbed by `rM3`'s range 2 — the FIT rule, not a new one). This is
--   the machine side of the §6.5 claim that no NUMERIC stall is left in
--   this family; the general statement is now the §6 theorem
--   `KnownD-known` (instances at §7 (16)).
deep-1 = star-c4 ● ( sPair ● sPairBig ` 906 ) ` 907
deep-2 = ( sPair ● star-c4 ` 908 ) ● sPairBig ` 909
deep-3 = ( ( star-c4 ● sPair ` 910 ) ● ( star-c3 ● rM3 ` 911 ) ` 917 )
         ● rM3 ` 912
deep-4 = ( rM4 ● rM4 ` 913 ) ● star-c4 ` 914
deep-5 = star-c4 ● ( rM3 + sPair ` 915 ) ` 916

KnownD-deep-1 : is-just (KnownD? deep-1) ≡ true
KnownD-deep-1 = refl
KnownD-deep-2 : is-just (KnownD? deep-2) ≡ true
KnownD-deep-2 = refl
KnownD-deep-3 : is-just (KnownD? deep-3) ≡ true
KnownD-deep-3 = refl
KnownD-deep-4 : is-just (KnownD? deep-4) ≡ true
KnownD-deep-4 = refl
KnownD-deep-5 : is-just (KnownD? deep-5) ≡ true
KnownD-deep-5 = refl
dgap-pair-1n : dgapSC pair-1 ≡ just 0
dgap-pair-1n = refl

-- (16) THE AUDIT IS NOW A THEOREM. `KnownD-known` (§6 TOTALITY) proves
--   `KnownD? r ≡ nothing → ⊥` for EVERY regex — no instance below is a
--   new DECISION (all compute), they PIN the theorem at the shapes the
--   audit worried about: a BARE star, the star-containing lefts, the
--   deepest (15) nestings, a node with a STAR-CONTAINING RIGHT, and a
--   node whose record is the EMPTY verdict (`dgp-●-none` publishes
--   `inj₂` at `b2b ● c` — the theorem covers EMPTY records too: what
--   it refutes is a MISSING one). Locations 792-799 are fresh labels.
nd-c4 : KnownD? star-c4 ≡ nothing → ⊥
nd-c4 = KnownD-known star-c4

nd-c3 : KnownD? star-c3 ≡ nothing → ⊥
nd-c3 = KnownD-known star-c3

nd-pair-1 : KnownD? pair-1 ≡ nothing → ⊥
nd-pair-1 = KnownD-known pair-1

nd-deep-3 : KnownD? deep-3 ≡ nothing → ⊥
nd-deep-3 = KnownD-known deep-3

nd-star-● : KnownD? ( sPair ● star-c4 ` 792 ) ≡ nothing → ⊥
nd-star-● = KnownD-known ( sPair ● star-c4 ` 792 )

nd-empty : KnownD? ( b2b ● ( $ 'c' ` 793 ) ` 794 ) ≡ nothing → ⊥
nd-empty = KnownD-known ( b2b ● ( $ 'c' ` 793 ) ` 794 )

nd-nest : KnownD? ( ( star-c3 ● ( rM4 ● rM3 ` 795 ) ` 796 )
                  ● ( star-c4 + sPairBig ` 797 ) ` 798 )
             ≡ nothing → ⊥
nd-nest = KnownD-known ( ( star-c3 ● ( rM4 ● rM3 ` 795 ) ` 796 )
                       ● ( star-c4 + sPairBig ` 797 ) ` 798 )

-- AND THE READBACK MEANING: at the EMPTY node the theorem's record is
--   the EMPTY one — `KnownD-known` does not force a pair, it forces a
--   RECORD, and `dgapSC` of that node is still `nothing` (the honest
--   reading: NO DNP pair exists at `b2b ● c`, §7 `dgap-●-none`).
dgap-●-none2 : dgapSC ( b2b ● ( $ 'c' ` 793 ) ` 794 ) ≡ nothing
dgap-●-none2 = refl

-- (17) TRAILING STAR AT AN UNBOUNDED RIGHT (the new transport
--   `rp-●-padˡ`, §6.2-quater). `trail`'s SPINE `Xt` carries the
--   `choice-lr` pair of a sum, so `trail` is a §6.3 node itself and its
--   own record reads 1. The node `trail ● (e●e)★` then escapes every
--   existing rule: `trail` is NOT star-free (the star-free enumeration
--   refuses it), the right is UNBOUNDED (the bounded scans need a
--   finite tree list), the pump `(e●e)★` REALISES NO ODD DISTANCE —
--   every tree has even length — so the exact-distance rule cannot
--   balance the left minimum 1, and no left minimum of 0 exists (the
--   zero rule refuses). Before this increment the node answered
--   `nothing`; THE TRANSPORT answers it: `rp-●-padˡ` pads the STAR's
--   pair with ONE TREE OF THE SPINE on both sides (`seq₂` at equal
--   trees — nothing of `Xt` is asked), and the scan takes the star
--   length `2 · 2 = 4`, which the pump realises as a right distance —
--   a gap-0 node pair, so the node answers 0. The answer is NOT the
--   left record 1 (no odd distance): it MUST come from the star pair,
--   i.e. from this rule. Locations 800-814 are fresh.
Xt : RE
Xt = ( ( $ 'b' ` 800 ) ● ( $ 'b' ` 801 ) ` 802 ) + ( $ 'b' ` 803 ) ` 804

nε-d2 : ε∉ ( ( $ 'd' ` 805 ) ● ( $ 'd' ` 806 ) ` 807 )
nε-d2 = RE.ε∉fst RE.ε∉$

trail : RE
trail = Xt ● ( ( ( $ 'd' ` 805 ) ● ( $ 'd' ` 806 ) ` 807 )
             * nε-d2 ` 808 ) ` 809

mgap-trail-l : mgapSC trail ≡ just 1
mgap-trail-l = refl

nε-e2 : ε∉ ( ( $ 'e' ` 810 ) ● ( $ 'e' ` 811 ) ` 812 )
nε-e2 = RE.ε∉fst RE.ε∉$

trailN : RE
trailN = trail ● ( ( ( $ 'e' ` 810 ) ● ( $ 'e' ` 811 ) ` 812 )
                 * nε-e2 ` 813 ) ` 814

mgap-trail-nd : is-just (KnownM? trailN) ≡ true
mgap-trail-nd = refl

mgap-trail-0 : mgapSC trailN ≡ just 0
mgap-trail-0 = refl

-- (18) THE CORE TRANSPORT `CT?`: the spectrum scan now reaches a star
--   through ANY spine of `●`s and `+`s, not just one padding factor.
--   The bodies are fresh (labels 860-888): left core `(d…d)★` with
--   body length 3, right core `(e…e)★` with body length 5. Every
--   related-pair difference of the left core that the old dispatch
--   could reach is a multiple of 3; the pump right REALISES only
--   multiples of 5, so the exact-distance rule (`●-dist`, reading the
--   records and the found pair) fails at BOTH nodes — the 3 ∸ 1 cross
--   gap of (2) is not a multiple of 5 either — and the answer 0 can
--   only come from the scan's PUMP branch through the new transports:
--   five copies of the length-3 body (15) against a distance the
--   length-5 star realises at 15. Before this increment BOTH nodes
--   answered `nothing` (read back below as `…-val` — and the probe
--   recorded `nothing`); ONE padding factor was already covered (3),
--   kept here as the REGRESSION guard for the rewrite.
d3c : RE
d3c = ( $ 'd' ` 860 ) ● ( ( $ 'd' ` 861 ) ● ( $ 'd' ` 862 ) ` 863 ) ` 864

nε-d3c : ε∉ d3c
nε-d3c = RE.ε∉fst RE.ε∉$

e5 : RE
e5 = ( $ 'e' ` 865 ) ● ( ( $ 'e' ` 866 ) ● ( ( $ 'e' ` 867 )
   ● ( $ 'e' ` 868 ) ` 869 ) ` 870 ) ` 871

nε-e5 : ε∉ e5
nε-e5 = RE.ε∉fst RE.ε∉$

-- (1) star with TWO padding factors: `((d3★ ● c) ● c) ● e5★`
p1 : RE
p1 = ( ( ( d3c * nε-d3c ` 872 ) ● ( $ 'c' ` 873 ) ` 874 )
     ● ( $ 'c' ` 875 ) ` 876 )
   ● ( e5 * nε-e5 ` 877 ) ` 878

mgap-●-core2 : mgapSC p1 ≡ just 0
mgap-●-core2 = refl

-- (2) star behind a `+` branch: `(d3★ + f) ● e5★`
p2 : RE
p2 = ( ( d3c * nε-d3c ` 879 ) + ( $ 'f' ` 880 ) ` 881 )
   ● ( e5 * nε-e5 ` 882 ) ` 883

mgap-●-core+ : mgapSC p2 ≡ just 0
mgap-●-core+ = refl

-- (3) regression: ONE padding factor (the `rp-●-pad` transport,
--   covered by the OLD hardcoded clause too — the rewrite keeps it).
p3 : RE
p3 = ( ( d3c * nε-d3c ` 884 ) ● ( $ 'c' ` 885 ) ` 886 )
   ● ( e5 * nε-e5 ` 887 ) ` 888

mgap-●-core1 : mgapSC p3 ≡ just 0
mgap-●-core1 = refl

-- (19) the RE-ASSOCIATION bridge (§6.2-quinquies): a bare star over
--   a PAIR-FREE body under a multi-factor `●` spine, over a BOUNDED
--   star-free right factor whose OWN minimum is 1 (lengths {2,3}).
--   BEFORE the bridge the record scans stopped at ONE padding factor
--   and these nodes read `nothing` — machine-recorded in the
--   pre-change probe (`prober-before3.log`); the bridge right-nests
--   the spine one peel at a time, §6.2 runs at the bare star over
--   the accumulated right factor, and the record comes back through
--   the transport. The minimum is 1: the right factor's own pair
--   lifted past any star-padded left (a star pair has difference a
--   MULTIPLE of 2, the accumulated right's spread is 1).
rnG : RE
rnG = ( $ 'g' ` 815 ) ● ( $ 'g' ` 816 ) ` 817

nε-rnG : ε∉ rnG
nε-rnG = RE.ε∉fst RE.ε∉$

rnR : RE
rnR = ( ( $ 'h' ` 820 ) ● ( ( $ 'h' ` 821 ) ● ( $ 'h' ` 822 ) ` 823 ) ` 824 )
    + ( ( $ 'h' ` 825 ) ● ( $ 'h' ` 826 ) ` 827 ) ` 828

-- TWO padding factors
rnN2 : RE
rnN2 = ( ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
       ● ( $ 'c' ` 833 ) ` 834 )
     ● rnR ` 835

mgap-rn-2p : mgapSC rnN2 ≡ just 1
mgap-rn-2p = refl

-- THREE padding factors
rnN3 : RE
rnN3 = ( ( ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
         ● ( $ 'c' ` 833 ) ` 834 )
       ● ( $ 'c' ` 836 ) ` 837 )
     ● rnR ` 838

mgap-rn-3p : mgapSC rnN3 ≡ just 1
mgap-rn-3p = refl

-- control: ONE padding factor — covered by §6.2-bis before the bridge
--   too; the regression guard keeps it.
rnN1 : RE
rnN1 = ( ( rnG * nε-rnG ` 830 ) ● ( $ 'c' ` 831 ) ` 832 )
     ● rnR ` 839

mgap-rn-1p : mgapSC rnN1 ≡ just 1
mgap-rn-1p = refl

-- (20) the DIST bridge (§6.2-sexies): a `+` at the spine's far end,
--   over the SAME BOUNDED star-free right family as §7 (19) — here
--   `h⁴ + h²` (lengths {2,4}, own minimum 2). BEFORE the bridge both
--   nodes read `nothing` — machine-recorded in the pre-change probe
--   (`probep2-before-final.log`: `tH-before`, `tI-before` proved the
--   `nothing`); the bridge right-distributes the spine's right factor
--   into the branches, `+-goM` composes the two branch statuses
--   (there, and only there, enter the CROSS pairs between the
--   branches), and `mgp-ldist` carries the record back. The minimum
--   is 1 — a pair NO single branch contains: `ε★ · h⁴` against
--   `f · h²` (lengths 4 and 3, related through `seq₁` over
--   `choice-lr` at the distributed `+`); each branch's own minimum
--   is 2 and no pair has gap 0 (the star branch is even, the
--   padding branch odd).
dsD : RE
dsD = ( ( ( $ 'd' ` 1010 ) ● ( $ 'd' ` 1011 ) ` 1012 )
      ● ( $ 'd' ` 1013 ) ` 1014 ) ● ( $ 'd' ` 1015 ) ` 1016

nε-dsD : ε∉ dsD
nε-dsD = RE.ε∉fst (RE.ε∉fst (RE.ε∉fst RE.ε∉$))

dsF : RE
dsF = $ 'f' ` 1017

dsH : RE
dsH = ( ( $ 'h' ` 1020 ) ● ( ( $ 'h' ` 1021 ) ● ( ( $ 'h' ` 1022 )
    ● ( $ 'h' ` 1023 ) ` 1024 ) ` 1025 ) ` 1026 )
  + ( ( $ 'h' ` 1027 ) ● ( $ 'h' ` 1028 ) ` 1029 ) ` 1030

-- the bare `+` far end
dsN1 : RE
dsN1 = ( ( dsD * nε-dsD ` 1031 ) + dsF ` 1032 ) ● dsH ` 1033

mgap-dist-1 : mgapSC dsN1 ≡ just 1
mgap-dist-1 = refl

-- a `●` spine peeled FIRST (the §6.2-quinquies step), THEN the `+`
dsN2 : RE
dsN2 = ( ( ( dsD * nε-dsD ` 1031 ) + dsF ` 1032 )
       ● ( $ 'n' ` 1034 ) ` 1035 ) ● dsH ` 1036

mgap-dist-2 : mgapSC dsN2 ≡ just 1
mgap-dist-2 = refl

-- (21) the TOTALITY BATTERY: every constructor combination whose
--   engines were at some point DON'T-KNOW families publishes a
--   VERDICT (the reading later refined: (21)-(23) all publish; the
--   same family's §7 (25) instance — the `+-ub` window at a PAIR of
--   concatenation sides, §7 (24) being the instance at an
--   unpublished SIDE — publishes too now, the window decided from the
--   two sides' descent data (Semilinear §8));
--   only the STATEMENT for every regex (the twin of `KnownD-known`)
--   stays open. The combinations: `+` at TWO PUMP sides with no zero
--   minimum either side (the `+-ub` description-engine path — value
--   1, the parity-separated crosses); `+` with an EMPTY-verdict child
--   (cross pair at the star's ε-tree: 0); `●` at a bare pump right
--   (gap 0 through `seq₁` at two length-splits of one total); `●` at
--   a MIXED-UNION right; a `●`-bridge peel into an UNBOUNDED
--   accumulated right; a star inside a `+` branch inside a spine
--   (both bridges at once); an RP-FREE `●` left over an unbounded
--   right (right minimum lifts: 2 — the `●-go` path at a KNOWN right
--   status, which is where the totality induction would need its
--   hypothesis); a star over a `+`-body that HAS a pair at a bounded
--   right (the star carries a gap-0 pair: 0); `●` at a TWO-PUMP
--   union right (the right's own record is 0 — the zero-ʳ rule, no
--   right-side search); `●` at a MON right (star at the head of the
--   right `●`-spine — `Sem-side` flattens `mon` to a PUMP, §6.3
--   computes the POSITIVE minimum exactly: `KnownM-●-monright` = `1`,
--   labels 1300-1316). Labels 1100-1199.
tb-b1 : RE
tb-b1 = $ 'a' ` 1100

tb-c1 : RE
tb-c1 = $ 'c' ` 1102

tb-b2 : RE
tb-b2 = ( $ 'd' ` 1110 ) ● ( $ 'd' ` 1111 ) ` 1112

nε-tb-b2 : ε∉ tb-b2
nε-tb-b2 = RE.ε∉fst RE.ε∉$

tb-p2 : RE
tb-p2 = ( $ 'p' ` 1113 ) ● ( $ 'p' ` 1114 ) ` 1115

nε-tb-p2 : ε∉ tb-p2
nε-tb-p2 = RE.ε∉fst RE.ε∉$

tb-s1 : RE
tb-s1 = ( $ 's' ` 1130 ) ● ( $ 's' ` 1131 ) ` 1132

tb-q2 : RE
tb-q2 = ( $ 'q' ` 1140 ) ● ( $ 'q' ` 1141 ) ` 1142

nε-tb-q2 : ε∉ tb-q2
nε-tb-q2 = RE.ε∉fst RE.ε∉$

-- `+` at pump × pump, parity-separated: the window decides 1.
KnownM-+-pumps : mgapSC ( ( ( tb-b1 ● ( tb-b2 * nε-tb-b2 ` 1120 ) ` 1121 )
                        + ( tb-p2 * nε-tb-p2 ` 1122 ) ` 1123 ) )
                  ≡ just 1
KnownM-+-pumps = refl

-- `+` with an EMPTY-verdict child: cross pair at the ε-tree: 0.
KnownM-+-empty : mgapSC ( tb-s1 + ( tb-b2 * nε-tb-b2 ` 1133 ) ` 1134 )
                   ≡ just 0
KnownM-+-empty = refl

-- `●` at a bare pump right: two length-splits of one total: 0.
KnownM-●-pump : mgapSC ( ( tb-q2 * nε-tb-q2 ` 1143 )
                      ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1145 )
                  ≡ just 0
KnownM-●-pump = refl

-- `●` at a MIXED-UNION right.
KnownM-●-mixpump : is-just (KnownM? ( ( tb-q2 * nε-tb-q2 ` 1143 )
                           ● ( tb-s1 + ( tb-b2 * nε-tb-b2 ` 1150 )
                             ` 1151 ) ` 1152 ) ) ≡ true
KnownM-●-mixpump = refl

-- the bridge peeling into an UNBOUNDED accumulated right.
KnownM-bridge-ub : is-just (KnownM? ( ( ( tb-q2 * nε-tb-q2 ` 1143 )
                              ● tb-c1 ` 1155 )
                            ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1156 ) ) ≡ true
KnownM-bridge-ub = refl

-- stars inside `+` branches inside spines: both bridges at once.
tb-rR : RE
tb-rR = ( ( $ 'h' ` 1160 ) ● ( ( $ 'h' ` 1161 ) ● ( $ 'h' ` 1162 ) ` 1163 )
        ` 1164 )
    + ( ( $ 'h' ` 1165 ) ● ( $ 'h' ` 1166 ) ` 1167 ) ` 1168

KnownM-dist-ub : is-just (KnownM? ( ( ( ( tb-b2 * nε-tb-b2 ` 1120 )
                             + tb-s1 ` 1170 ) ● tb-c1 ` 1171 )
                           ● tb-rR ` 1172 ) ) ≡ true
KnownM-dist-ub = refl

-- RP-FREE `●` left over an unbounded right: right minimum lifts: 2.
KnownM-●-sfleft : mgapSC ( tb-s1 ● ( tb-b2 * nε-tb-b2 ` 1144 ) ` 1175 )
                    ≡ just 2
KnownM-●-sfleft = refl

-- a star over a pair-carrying `+` body at a bounded right: 0.
tb-w4 : RE
tb-w4 = ( $ 'w' ` 1180 ) ● ( ( $ 'w' ` 1181 ) ● ( ( $ 'w' ` 1182 )
        ● ( $ 'w' ` 1183 ) ` 1184 ) ` 1185 ) ` 1186

KnownM-●-starbody : mgapSC ( ( ( ( $ 'y' ` 1190 )
                            + ( ( $ 'y' ` 1191 ) ● ( $ 'y' ` 1192 )
                              ` 1193 ) ` 1196 )
                          * RE.ε∉_+_ (RE.ε∉$) (RE.ε∉fst RE.ε∉$) ` 1194 )
                        ● tb-w4 ` 1195 )
                    ≡ just 0
KnownM-●-starbody = refl

-- `●` at a TWO-PUMP union right: the right's own record is 0,
--   the zero-ʳ rule settles the node with NO right-side search.
KnownM-●-twopumps : mgapSC ( ( tb-q2 * nε-tb-q2 ` 1143 )
                         ● ( ( tb-b2 * nε-tb-b2 ` 1144 )
                           + ( tb-p2 * nε-tb-p2 ` 1122 ) ` 1197 ) ` 1198 )
                      ≡ just 0
KnownM-●-twopumps = refl

-- `●` at a MON right — a star at the HEAD of the right `●`-spine,
--   `m★ ● c`. A side shape the battery had not run: the left's
--   minimum is a POSITIVE `1`, the right's lengths are ODD so no
--   difference `1` is realized (the exact-distance rule refutes),
--   the right's own minimum is `2` not `0`, and the left is
--   STAR-FREE — the §6.3 pair-set scan applies because `Sem-side`
--   FLATTENS `mon A` to a PUMP side when the body has a positive
--   value (`mon-side`), and it computes the node's minimum EXACTLY
--   `1`: the left pair (h³ , h²) with EQUAL right padding
--   (3 + 1) ∸ (2 + 1). Labels 1300-1316.
tb-h3 : RE
tb-h3 = ( $ 'h' ` 1300 ) ● ( ( $ 'h' ` 1301 ) ● ( $ 'h' ` 1302 )
          ` 1303 ) ` 1304

tb-h2 : RE
tb-h2 = ( $ 'h' ` 1305 ) ● ( $ 'h' ` 1306 ) ` 1307

tb-lM : RE
tb-lM = ( tb-h3 + tb-h2 ` 1308 )

tb-cc : RE
tb-cc = $ 'c' ` 1313

tb-sM : RE
tb-sM = ( ( tb-b2 * nε-tb-b2 ` 1314 ) ● tb-cc ` 1315 )

KnownM-●-monright : mgapSC ( tb-lM ● tb-sM ` 1316 ) ≡ just 1
KnownM-●-monright = refl

-- (22) the LAST don't-know family is NOT REACHABLE. §8 used to claim
--   a `nothing` could survive at a BOUNDED right "whose scan refutes
--   at the deeper shapes" — multi-star spines, a star inside a star
--   body, two stars as `+` branches. Every such shape COLLAPSES:
--   (i) a star BODY cannot BE a star node — `ε∉?` at a star answers
--   `no` (RE: a star carries its ε-tree) — yet a body MAY hold a
--   star UNDER `●` (`ε∉ (c ● d₂★)` is inhabited by `ε∉fst`: one
--   ε-free factor kills ε; a `+` body could not, both sides need
--   ε-freeness): such a body HAS a related pair — the inner star's,
--   lifted by the core transport — so the OUTER star reads `0` at its
--   swap pair (`lift-swap`, `mgpZ?`) and the zero lifts upward;
--   (ii) in a multi-star spine the
--   node enclosing the FIRST star has a star-containing right factor:
--   UNBOUNDED with a computable pump side, so the core search `CT?`
--   settles that node at `0`, and a child's ZERO lifts through EVERY
--   constructor (`mgp-●-0`, `mgp-●-0ʳ`, `mgp-+ˡ0`, `mgp-+ʳ0`), so
--   every node above it reads 0 whatever the top right is — bounded,
--   EMPTY-verdict, or pair-carrying; (iii) two stars as `+` branches:
--   both sides have an ε-tree, `mgp-+-0` reads 0 before any bridge.
--   Values EXACTLY `0` at every shape. Labels 1200-1299.
rs-q2 : RE
rs-q2 = ( $ 'q' ` 1200 ) ● ( $ 'q' ` 1201 ) ` 1202

nε-rs-q2 : ε∉ rs-q2
nε-rs-q2 = RE.ε∉fst RE.ε∉$

rs-d2 : RE
rs-d2 = ( $ 'd' ` 1203 ) ● ( $ 'd' ` 1204 ) ` 1205

nε-rs-d2 : ε∉ rs-d2
nε-rs-d2 = RE.ε∉fst RE.ε∉$

rs-g2 : RE
rs-g2 = ( $ 'g' ` 1250 ) ● ( $ 'g' ` 1251 ) ` 1252

nε-rs-g2 : ε∉ rs-g2
nε-rs-g2 = RE.ε∉fst RE.ε∉$

rs-c1 : RE
rs-c1 = $ 'c' ` 1206

rs-e1 : RE
rs-e1 = $ 'e' ` 1249

rs-h1 : RE
rs-h1 = $ 'h' ` 1253

rs-f1 : RE
rs-f1 = $ 'f' ` 1264

-- bounded star-free right with NO related pair (EMPTY verdict)
rs-sJ : RE
rs-sJ = ( ( $ 'j' ` 1210 ) ● ( ( $ 'j' ` 1211 ) ● ( ( $ 'j' ` 1212 )
        ● ( $ 'j' ` 1213 ) ` 1214 ) ` 1215 ) ` 1216 )

-- two stars in a spine over the EMPTY-verdict bounded right: the
--   enclosing node X = (q₂★ ● c) ● d₂★ reads 0 (CT? at the star
--   right d₂★), the zero lifts through `mgp-●-0`.
KnownM-2star-bdd : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                            ● rs-c1 ` 1221 )
                          ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223 )
                        ● rs-sJ ` 1224 ) )
                       ≡ just 0
KnownM-2star-bdd = refl

-- two stars as `+` branches at a bounded right: ε-trees both sides.
KnownM-+-2stars : mgapSC ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                          + ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1227 )
                        ● rs-sJ ` 1228 ) )
                       ≡ just 0
KnownM-+-2stars = refl

-- the same two-star spine over a bounded right WITH pairs: the left
--   status is already 0, the right shape changes nothing.
rs-rP5 : RE
rs-rP5 = ( ( $ 'f' ` 1230 ) ● ( ( $ 'f' ` 1231 ) ● ( ( $ 'f' ` 1232 )
         ● ( ( $ 'f' ` 1233 ) ● ( $ 'f' ` 1234 ) ` 1235 ) ` 1236 )
         ` 1237 ) ` 1238 )

rs-rP4 : RE
rs-rP4 = ( ( $ 'f' ` 1240 ) ● ( ( $ 'f' ` 1241 ) ● ( ( $ 'f' ` 1242 )
         ● ( $ 'f' ` 1243 ) ` 1244 ) ` 1245 ) ` 1246 )

KnownM-2star-pairright : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                               ● rs-c1 ` 1221 )
                             ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223 )
                           ● ( rs-rP5 + rs-rP4 ` 1247 ) ` 1248 ) )
                          ≡ just 0
KnownM-2star-pairright = refl

-- THREE stars on a long spine, bounded top right.
rs-dN1 : RE
rs-dN1 = ( rs-q2 * nε-rs-q2 ` 1220 ) ● rs-c1 ` 1221

rs-dN2 : RE
rs-dN2 = rs-dN1 ● ( rs-d2 * nε-rs-d2 ` 1222 ) ` 1223

rs-dN3 : RE
rs-dN3 = rs-dN2 ● rs-e1 ` 1254

rs-dGH : RE
rs-dGH = ( rs-g2 * nε-rs-g2 ` 1255 ) ● rs-h1 ` 1257

KnownM-3star-spine : mgapSC ( ( ( ( rs-dN3 ● rs-dGH ` 1259 )
                           ● rs-sJ ` 1260 ) ) )
                         ≡ just 0
KnownM-3star-spine = refl

-- a multi-star branch under a `+` at the far left (the DIST bridge
--   meeting the collapse): ((q₂★ ● c) ● (d₂★ + f)) ● j⁴.
KnownM-2star-dist : mgapSC ( ( ( ( ( rs-q2 * nε-rs-q2 ` 1220 )
                            ● rs-c1 ` 1221 )
                          ● ( ( rs-d2 * nε-rs-d2 ` 1222 ) + rs-f1
                            ` 1261 ) ` 1262 )
                        ● rs-sJ ` 1263 ) )
                       ≡ just 0
KnownM-2star-dist = refl

-- the corrected (i): a star body holding a star UNDER `●` — ε-free by
--   `ε∉fst` (left factor) and by `ε∉snd` (right factor): the body has
--   a related pair (the inner star's, lifted by the core transport),
--   so the OUTER star reads 0 at its swap pair and the zero lifts
--   past the bounded right.
rs-bA : RE
rs-bA = rs-c1 ● ( rs-d2 * nε-rs-d2 ` 1275 ) ` 1276

nε-rs-bA : ε∉ rs-bA
nε-rs-bA = RE.ε∉fst RE.ε∉$

KnownM-★-starbody : mgapSC ( ( ( ( rs-bA * nε-rs-bA ` 1287 )
                           ● rs-sJ ` 1288 ) ) )
                         ≡ just 0
KnownM-★-starbody = refl

rs-bB : RE
rs-bB = ( rs-d2 * nε-rs-d2 ` 1275 ) ● ( $ 'g' ` 1292 ) ` 1289

nε-rs-bB : ε∉ rs-bB
nε-rs-bB = RE.ε∉snd RE.ε∉$

KnownM-★-starbody-head : mgapSC ( ( ( ( rs-bB * nε-rs-bB ` 1290 )
                               ● rs-sJ ` 1291 ) ) )
                            ≡ just 0
KnownM-★-starbody-head = refl

-- (23) the DESCRIPTION-side gap family — the ORACLE is unaffected.
--   Semilinear §8 (`sd-⊕∪`, `sd-⊕∪★`) machine-pinned a stall of
--   the DESCRIPTOR as it then stood: `Sem-side`'s `⊕` arm composed
--   leaf sides only, and `lenSL` builds a union side at a `●` whose
--   factor is a MIXED UNION — the body `u + c★ ● d₂` had no side,
--   and so did its star (its `posVal` succeeds — the values exist,
--   the shape was not described). THE SIDE IS NOW PUBLISHED (§7 (24),
--   Semilinear `sd-⊕∪`); the star still declines (`sd-⊕∪★`: `mon`
--   declines a concatenation body). The ORACLE publishes at every
--   instance of the
--   family, at `0`: the inner star's pair lifts (`CT?`), and the
--   zero rules settle the node BEFORE any consumer asks for the
--   side — at the `+` (`us-node + e★`, the `+-ub` consumer) and at
--   the `●` scan-over-star (`●-min-pair` consumer) included.
--   Labels 1400-1414.
us-u : RE
us-u = $ 'u' ` 1400

us-c : RE
us-c = $ 'c' ` 1401

us-c★ : RE
us-c★ = ( us-c * RE.ε∉$ ` 1402 )

us-mix : RE
us-mix = ( us-u + us-c★ ` 1403 )

us-d2 : RE
us-d2 = ( $ 'd' ` 1404 ) ● ( $ 'd' ` 1405 ) ` 1406

nε-us-d2 : ε∉ us-d2
nε-us-d2 = RE.ε∉snd RE.ε∉$

us-node : RE
us-node = ( us-mix ● us-d2 ` 1407 )

nε-us-node : ε∉ us-node
nε-us-node = RE.ε∉snd nε-us-d2

us-node★ : RE
us-node★ = ( us-node * nε-us-node ` 1408 )

us-e : RE
us-e = $ 'e' ` 1409

us-e★ : RE
us-e★ = ( us-e * RE.ε∉$ ` 1410 )

us-a3 : RE
us-a3 = ( $ 'a' ` 1411 ) ● ( ( $ 'a' ` 1412 ) ● ( $ 'a' ` 1413 )
        ` 1415 ) ` 1414

KnownM-⊕∪-node : mgapSC us-node ≡ just 0
KnownM-⊕∪-node = refl

KnownM-⊕∪-star : mgapSC us-node★ ≡ just 0
KnownM-⊕∪-star = refl

KnownM-⊕∪-sum : mgapSC ( us-node + us-e★ ` 1420 ) ≡ just 0
KnownM-⊕∪-sum = refl

KnownM-⊕∪-scan : mgapSC ( us-a3 ● us-node★ ` 1421 ) ≡ just 0
KnownM-⊕∪-scan = refl

-- (24) the ENGINE gap of the earlier increment, CLOSED here — the
--   counterexample that made the blanket `+` row FALSE no longer is
--   one. The left factor is the Semilinear §8 STALL shape at its
--   simplest member: a MIXED UNION `b + (d●d)★` under a `●`. The star
--   body `d●d` has length 2 while the bounded branch `b` has length 1:
--   every cross pair at the inner `+` has ODD gap, the two minima are
--   `1` (`nd-l-min`, `nd-s-min`) so NO zero arm of `+-goM` fires —
--   unlike the (23) family — and both sides are UNBOUNDED, so the node
--   runs the ORACLE. The `⊕` arm now COMPOSES the union side with the
--   pump side of the `●` (`nd-side-ok`: the side is published, not
--   declined) and the window questions at that concatenation side are
--   answered componentwise, so the node PUBLISHES (`KnownM-+-publ`,
--   value `0` in `nd-node-min`). The no-side leaf moved to (25) —
--   and is closed there now.
--   Labels 1422-1432.
nd-b : RE
nd-b = $ 'b' ` 1422

nd-d2 : RE
nd-d2 = ( ( $ 'd' ` 1423 ) ● ( $ 'd' ` 1424 ) ` 1425 )

nε-nd-d2 : ε∉ nd-d2
nε-nd-d2 = RE.ε∉snd RE.ε∉$

nd-f : RE
nd-f = $ 'f' ` 1426

nd-l : RE
nd-l = ( ( nd-b + ( nd-d2 * nε-nd-d2 ` 1427 ) ` 1428 ) ● nd-f ` 1429 )

nd-e★ : RE
nd-e★ = ( ( $ 'e' ` 1430 ) * RE.ε∉$ ` 1431 )

nd-node : RE
nd-node = ( nd-l + nd-e★ ` 1432 )

-- the left SIDE is now described: the `⊕` arm composes the union
--   side and the pump side of the `●` into a concatenation side:
nd-side-ok : ( Sem-side (lenSL nd-l) ≡ nothing ) → ⊥
nd-side-ok ()

-- both minima are `1`: the zero arms never see a zero to propagate:
nd-l-min : mgapSC nd-l ≡ just 1
nd-l-min = refl

nd-s-min : mgapSC nd-e★ ≡ just 1
nd-s-min = refl

-- the NODE publishes: the window questions at the concatenation side
--   are answered componentwise (Semilinear `shrink-cat`/`shrink-catᵐ`).
KnownM-+-publ : is-just (KnownM? nd-node) ≡ true
KnownM-+-publ = refl

nd-node-min : mgapSC nd-node ≡ just 0
nd-node-min = refl

-- (25) the no-side leaf CLOSED: at a `+` of TWO of those shapes both
--   sides are computed (each `●` publishes a concatenation side),
--   both minima are still `1` (`nd2-l₁-min`, `nd2-l₂-min`) so no zero
--   arm fires, and the window question at the PAIR of CONCATENATION
--   sides — the don't-know the previous increment pinned — is now
--   DECIDED: every side carries a DESCENT DATUM (`desc-cls`) and
--   `win-cc` descends the window at the PRODUCT of the two sides'
--   periods (Semilinear §8). The ORACLE answers, and so does the
--   node: gap `0` (`nd2-node-min`) — the two children are
--   structurally different but share length `1` (each `ε`-tail
--   closes one `●`), so a cross pair at gap `0` is immediate once
--   the window answers. This removes the pinned counterexample to
--   dropping the hypothesis `nub` of `+-rowM` (§6).
--   A stall REMAINS at the SIDE level: a `mon` over such a body —
--   `mon-side` declines a concatenation body (`sd-cat-mon`).
--   Labels 1433-1442.
nd2-b : RE
nd2-b = $ 'b' ` 1433

nd2-d2 : RE
nd2-d2 = ( ( $ 'd' ` 1434 ) ● ( $ 'd' ` 1435 ) ` 1436 )

nε-nd2-d2 : ε∉ nd2-d2
nε-nd2-d2 = RE.ε∉snd RE.ε∉$

nd2-l₁ : RE
nd2-l₁ = ( nd2-b + ( nd2-d2 * nε-nd2-d2 ` 1437 ) ` 1438 )
           ● ( $ 'f' ` 1439 ) ` 1440

nd2-g : RE
nd2-g = $ 'g' ` 1441

nd2-h2 : RE
nd2-h2 = ( ( $ 'h' ` 1442 ) ● ( $ 'h' ` 1443 ) ` 1444 )

nε-nd2-h2 : ε∉ nd2-h2
nε-nd2-h2 = RE.ε∉snd RE.ε∉$

nd2-l₂ : RE
nd2-l₂ = ( nd2-g + ( nd2-h2 * nε-nd2-h2 ` 1445 ) ` 1446 )
           ● ( $ 'k' ` 1447 ) ` 1448

nd2-node : RE
nd2-node = nd2-l₁ + nd2-l₂ ` 1449

-- both sides publish (as `sdd-cat`):
nd2-side₁ : is-just (Sem-side (lenSL nd2-l₁)) ≡ true
nd2-side₁ = refl

nd2-side₂ : is-just (Sem-side (lenSL nd2-l₂)) ≡ true
nd2-side₂ = refl

-- both minima are `1`: no zero arm applies:
nd2-l₁-min : mgapSC nd2-l₁ ≡ just 1
nd2-l₁-min = refl

nd2-l₂-min : mgapSC nd2-l₂ ≡ just 1
nd2-l₂-min = refl

-- the NODE now PUBLISHES — the (cat,cat) window is decided (the
--   descent datum of BOTH sides, Semilinear §8 `desc-cls`/`win-cc`):
KnownM-+-catcat : is-just (KnownM? nd2-node) ≡ true
KnownM-+-catcat = refl

nd2-node-min : mgapSC nd2-node ≡ just 0
nd2-node-min = refl

-- and a star over that body: `mon-side` declines a concatenation body
nε-nd2-l₁ : ε∉ nd2-l₁
nε-nd2-l₁ = RE.ε∉snd RE.ε∉$

sd-cat-mon : Sem-side (lenSL ( nd2-l₁ * nε-nd2-l₁ ` 1450 ))
  ≡ nothing
sd-cat-mon = refl

-- (26) THE (25) WINDOW LEAF IS NOT REACHED BY A STAR CHILD. The
--   star of (25)'s body has NO SIDE (`sd-cat-mon`), yet at a `+`
--   over it the row PUBLISHES: the zero arms read the star's STATUS,
--   which `mgpZ?` computes with no side at all — (25)'s body carries
--   a related pair (it contains a star), so the star's MGP is the
--   gap-0 swap-tail pair (`lift-swap`), `zeroMin?` sees the key 0,
--   and `mgp-+ˡ0` answers the node at `0` BEFORE `+-ub` is consulted
--   — even though the right child is the (24) shape, with NO ε-tree
--   and minimum gap `1` (`nd-l-min`). A no-side child and the
--   window leaf are DIFFERENT leaves: only a pair of PUBLISHED sides
--   reaches the (cat,cat) window (25 — decided now); a star child
--   short-circuits the row
--   through its own gap-0 pair. Labels 1451-1452.
nd3-node : RE
nd3-node = ( nd2-l₁ * nε-nd2-l₁ ` 1451 ) + nd-l ` 1452

KnownM-+-noSide : is-just (KnownM? nd3-node) ≡ true
KnownM-+-noSide = refl

nd3-node-min : mgapSC nd3-node ≡ just 0
nd3-node-min = refl

-- (27) THE NO-SIDE THEOREM READ BACK AT THE (26) SHAPE. The star
--   of (25)/(26) is a NO-SIDE regex (`sd-cat-mon`), and the
--   theorem (§6) says MORE than the pre-emption: the declined side
--   FORCES a key-0 pair. `noSide-zeroPair` at the star publishes
--   the swap pair itself; the pair lifts through `nrp-+ˡ` to a `+`
--   NODE over it with its key intact (`gap-+ˡ`) — the fact the
--   `mgp-+ˡ0` arm of (26) reads — and `noSide-zeroMin` publishes
--   the ZERO through `zeroMin?` at that node (its `eq` side
--   hypothesis is `refl`: the node's `Sem-side` call computes to
--   `nothing` at the ∪-catch, the star child declining). The
--   no-side pair is not an artifact of a star root either: at the
--   `+` UNION of two no-side regexes the ∪-catch propagates the
--   `nothing` and the theorem fires on the left injection.
--   Labels 1453-1456.
ns-star : RE
ns-star = nd2-l₁ * nε-nd2-l₁ ` 1453

noSide-star : Σ[ q ∈ NRP ns-star ] ( keyN {ns-star} q ≡ zero )
noSide-star = noSide-zeroPair ns-star refl

ns-node : RE
ns-node = ns-star + nd-l ` 1454

noSide-lift : Σ[ q ∈ NRP ns-node ] ( keyN {ns-node} q ≡ zero )
noSide-lift = ( nrp-+ˡ {ns-star} {nd-l} {1454} (proj₁ noSide-star)
              , trans (gap-+ˡ {ns-star} {nd-l} {1454} (proj₁ noSide-star))
                       (proj₂ noSide-star) )

-- the theorem term at the node: `noSide-zeroMin` read AT the
--   published status.
noSide-node-min : ( kr : KGap ns-node ) → ( KnownM? ns-node ≡ just kr )
  → is-just (zeroMin? kr) ≡ true
noSide-node-min kr eq = noSide-zeroMin kr refl

-- the same shape as (26) at THIS label: the no-side left child
--   short-circuits the row, the node publishes at `0` with the
--   right child the (24) shape (minimum `1`, no ε-tree):
ns-node-min : mgapSC ns-node ≡ just 0
ns-node-min = refl

ns-union : RE
ns-union = ns-star + ns-node ` 1456

-- the union of two no-side regexes is no-side, and the theorem
--   fires (the pair comes from the left injection):
noSide-union : Σ[ q ∈ NRP ns-union ] ( keyN {ns-union} q ≡ zero )
noSide-union = noSide-zeroPair ns-union refl
```

## 8. Status

Closed here:

* the head-shape case analysis of a family member at `(l + s)`
  (`LeftU/LeftU` via `der-+LL`, `LeftU/RightU` via `choice-lr`,
  `RightU/RightU` via `der-+RR`, `RightU/LeftU` refuted by
  `no-ᵍ-+RL`), driven from the winner `q` ITSELF — a separate
  inversion function would not refine `q`, so no equation about its
  key could reach the goal. (Agda leaves the with-scrutinee unreduced
  in the branch: the pool argument of `below-mp` therefore has to be
  written with the REFINED child status, and the fold facts are
  parameters whose types mention those parameter names.)
* the fold of the lift-families over the cross candidate — `pick₁m`
  with the candidate type `CandG` (`mgp-3f`: cross REALIZED at any
  bound K; `mgp-noL`/`mgp-noR`: the scan NO verdict at a KNOWN child
  minimum, where the cross bound comes from `x≤-below`/`x≤-empty`);
* `rl-cand`: the reversed cross family `(RightU u , LeftU v)` is an
  ALWAYS-realized DNP family (`no-ᵍ-+RL`) and its minimum is the
  `maxLen`-witness of `s` against the `minTree` of `l` — `0` when `s`
  is unbounded;
* `dgp-+`: `DGP (l + s)` exists UNCONDITIONALLY once both child
  statuses are known (the `choice-lr` cross is never a DNP member);
* `●-go`: `●` over a derivation-free left, in BOTH right directions —
  the right minimum composes (`mgp-●ʳ`) and a right `¬ NRP` verdict
  composes to a node `¬ NRP` (`inv-NRP-●` re-reads any node pair as a
  pair of the right factor);
* `mgp-+-0` / `+-goM`: a `+` node whose sides BOTH have an ε-tree
  (every star does — the empty forest): the `choice-lr` cross pair of
  the two length-0 trees has gap `0 ∸ 0 = 0`, the least a gap can be,
  so the node minimum needs NO window question (`at-dec r zero`
  decides the test);
* the ZERO-MINIMA section: `mgp-from0` (a pair of gap 0 IS a minimum),
  `zeroMin?` (a KNOWN status carries a zero minimum — the key of a
  pair is a computed number, so this is a test), the gap-preserving
  lifts `mgp-+ˡ0`/`mgp-+ʳ0` (injections) and `mgp-●-0`
  (`nrp-●-padˡ`/`gap-●-padˡ`: the `seq₁`-padding at ANY right tree —
  `seq₁` needs no equality premise, so `anyTree s` suffices), the
  mirror `mgp-●-0ʳ` (§6.1: a zero minimum of the RIGHT factor lifted
  through `seq₂` by MinGap's `nrp-●ʳ-pad`, its gap preserved by
  `gap-●-pad`), and the dispatches `+-goM`/`●-goM`/`●-goM-r` that run
  them FIRST. A gap-0 pair is automatically minimal — the length field
  of an `NRP` bounds its own gap below by `0` — so NONE of these needs
  a window, a bound or the enumeration. This settles the
  `●`-over-an-`RP`-left shape as soon as EITHER child is settled at 0
  (a star over a derivable body always is: `lift-swap`'s swapped
  forests); a left with a related pair is exactly what `●-go` cannot
  see;
* `●-goM-flat` with MinGap's `flatVal?`/`mgp-●ˡ-flat`/`inv-NRP-●ˡ-flat`:
  `●` over a right factor that is SINGLE-VALUED and has NO related
  pair — the node's ordered pairs are exactly the `seq₁`-lifts of the
  left's and the padding cancels in the node's length field, so the
  LEFT status transports whole (§6.1). No window, no pair-distance
  question, no enumeration of differences; §7 reads `mgapSC ((b●b)★ ● b)
  = 2` — the star's own minimum moved through the padding — and from it
  the sum `(b●b)★ ● b + (b + b●b)★ = 0`;
* `●-mult`/`●-goM-★` with the length description of the star and the
  transport `rp-●-pad` (§6.1): the PAIR-SET SPECTRUM of a left built
  over a star `m ★` — the differences of its related pairs that reach
  the empty forest are exactly the LENGTHS of the star, and the
  description decides those (`lenSL (m ★) = mon (lenSL m)`), so the
  scan walks the description for ANY body, single-valued or not; at a
  padded left `(m ★) ● r` the star's witnesses are carried through the
  padding tree, which cancels in the difference. Walked against the
  complete pair-distance decision of the right factor: complete at a
  BOUNDED right side (the side bound caps the range), immediate at a
  PUMPED one (`q` copies of the shortest body tree is a star length and
  a multiple of the period, so `Dist?` realises it), component-wise at
  a UNION. §7 reads `mgapSC (b2b★ ● (ε + (b●b)●(b●b))) = 0`, a node
  whose balance uses the difference `4` — no minimum pair of the left
  carries it and the fixed anchors miss it (`●-dist` says `nothing`
  there) — and `mgapSC (((b●b)★ ● b) ● (ε + (b●b)●(b●b))) = 0`
  (`mgap-●-spec-seq`), where the difference `4` reaches the node only
  through the padding factor;
* `●-min-★`/`●-min-★-go` (§6.2): the POSITIVE minimum at a `●` whose
  left is the BARE star `m ★` over a PAIR-FREE body and whose right
  has a KNOWN status and is BOUNDED — the case a refutation of the
  spectrum scan leaves open. MinGap's star inversion `★-der-diff`
  collapses every `seq₁` node pair's difference to the weight of ONE
  non-empty forest of body trees and `★-min-bound` puts the left
  forest heavier, so the pair's gap is EXACTLY `(wlen ws + lenU u₂)
  ∸ lenU v₂` — the value of a RECORD, and a record that does not
  truncate is already an ordered pair of the node (`star-cons-nil`
  padded by its own tree pair). Scanning forests of weight up to
  `minLen m + maxLen s` (`Sem-dec` + `realize-Tot`) against EVERY
  right tree pair (`at-dec`) is exhaustive — above the bound the gap
  exceeds the seed record at `minLen m` — and MinGap's generic
  `srch` returns the pool minimum, which `pick₁m` then folds against
  the `seq₂` family through the right's own minimum (`inv-NRP-●ˢ`
  reads any node pair back into the right factor, and its `¬ NRP`
  verdict refutes that family outright). §7 reads `mgapSC
  (((b●b●b)★ ● ((b●b●b) + b))) = 1` (won by a seq₁ record, `3 + 1 ∸
  3`), `mgapSC (((b●b●b)★ ● ((b●b) + b))) = 1` (won by the right's
  own minimum; the seq₁ records only reach 2) and `mgapSC (((b●b)★ ●
  ((b●b) + b))) = 1` — all three answered `nothing` before. A padded
  left `(m ★) ● r` is reached by §6.2-bis below; with an UNBOUNDED
  right (no finite pool) it stays open;
* `●-min-★seq`/`●-min-★seq-go` (§6.2-bis): the same scan at a PADDED
  star left `((m ★) ● r) ● s` with BOUNDED star-free padding `r` and
  BOUNDED known right `s`. The inversion of the `● r` node has TWO
  rules, so the pool splits into flagged families: `seq₁` at `● r`
  keeps the star pair of §6.2 but with ARBITRARY r-trees — a pure
  padding SHIFT bounded by `maxLen r`, folded into the scan bound
  `nmax = minLen m + maxLen r + maxLen s`; `seq₂` at `● r` is the
  THIRD family, an ORDERED PAIR OF `r` at equal star trees, at every
  scanned right length. One `srch` over both families, folded against
  `ks` exactly as §6.2. §7 reads `mgapSC ((b3★ ● mb2) ● (b³ + b)) =
  0`: the star pair `(s ● x , x)` padded independently — `3 + 1 + 1 =
  2 + 3` — an equal-length node pair that no earlier rule finds (no
  factor has a zero minimum, `●-dist` balances its two left witnesses
  against right distances ±2 only); it answered `nothing` before. A
  PADDED left with an UNBOUNDED right stays open to this scan — only
  the zero rule (`mgp-●-0ʳ`) settles such a node, and only when the
  right's OWN minimum is 0;
* `●-min-★tail`/`●-min-★tail-go` (§6.2-ter): the same scan at a
  TRAILING-STAR left `((X ● (m ★)) ● s)` — the bare star with a
  PAIR-FREE spine `X` on its LEFT — pair-free body `m`, BOUNDED
  known right `s`. The spine's pair status splits its inversion:
  `seq₁` at `X ● ★` would carry a spine pair (refuted by `¬ rpX`),
  and `seq₂` forces EQUAL spine trees — so only the star pair
  survives, `★-der-diff` collapses it to ONE non-empty forest and
  the spine cancels through `[m+n]∸[m+o]`: §6.2's single-family
  record pool UNCHANGED, no shift term, bound `minLen m + maxLen s`.
  A spine WITH related pairs would need TWO independent star forests
  per record — the pair-set/spectrum enumeration of §8 item 1(b) —
  so the rule refuses that left. §7 reads `mgapSC (((c●c) ● (d●d)★)
  ● (b⁶ + b³)) = 1`: won by a forest of weight 4 against the right's
  length-6 tree (`(4 + 3) ∸ 6 = 1`, admissible since `6 ≤ 7`), while
  the star's own minimum forest `2 + 3 < 6` pairs DEFICIT (no
  minimum carries it) and the `seq₂` family only reaches the right's
  own minimum 3; the node answered `nothing` before. A TRAILING-STAR
  left whose spine has a related pair is closed at a BOUNDED known
  right by §6.2-quater below;
* `●-min-★spine`/`●-min-★spine-go` (§6.2-quater): the same scan at a
  TRAILING-STAR left `((X ● (m ★)) ● s)` whose STAR-FREE spine `X`
  HAS an ordered pair — the input §6.2-ter refuses. `seq₁` at the
  spine is unconditional, so a spine pair lifts with TWO INDEPENDENT
  star forests and INDEPENDENT right trees: a record is a PAIR-SET
  quadruple `(u, v, ws₁, ws₂, u₂, v₂)` with value
  `(|u| + (fw ws₁ + |u₂|)) ∸ (|v| + (fw ws₂ + |v₂|))`; the forest
  difference descends with the right trees (`Semilinear.dist-ub` at
  the spine's pump data — matched directly as the pump side of
  `lenSL (m ★)`), and `fw n`/`fw (n + g₁)` realize paired weights
  for every descended length (`Sem-dec` + `realize-Tot`). The forest
  range `G = minLen m + (maxLen X + maxLen s)` is enough: a spine
  pair's padding difference is capped by the two trees' lengths, so
  `∸-cross` turns an out-of-range difference into a seed-beater, and
  the flipped family (left forest larger) is capped by the same `G`.
  The pool glues §6.2-ter's collapsed-forest family (via
  `★-der-diff`, one non-empty forest) with this pair-set family
  through one `Rec` sum, seeded by the §6.2-ter seed record and
  folded against `ks` exactly as before. §7 reads `mgapSC (((c²+c)
  ● (d●d)★) ● (b⁶ + b³)) = 0` — won by the spine pair `(c², c)` with
  forests of weight 2 and 0 at right trees 3 and 6:
  `(2 + (2 + 3)) ∸ (1 + (0 + 6)) = 0`, admissible since `7 ≤ 7`,
  while ONE collapsed forest at equal right trees costs ≥ 2 — and
  `mgapSC ((… same left …) ● b³) = 1` — the right shift cancels and
  the spine pair's own gap survives at equal forests; both answered
  `nothing` before. At an UNBOUNDED right the POSITIVE minimum of the
  spine shape stays open (no finite pool for the two independent right
  trees); a ZERO balance there is answered by the spectrum scan with
  the `rp-●-padˡ` transport (§6.2-quater, §7 (17) `mgap-trail-0`);
* `●-min-pair`/`●-min-pair-go` (§6.3): the POSITIVE minimum at a `●`
  whose left is STAR-FREE — so its whole PAIR SET is enumerable
  (`allTrees` lists every tree, `dec-ᵍ` decides every pair) — and whose
  right is UNBOUNDED with a PUMP side or a MIXED-UNION side — one
  pumped LEAF, possibly NESTED in the `+` spine, beside bounded
  branches (§6.3):
  the shape §6.2 cannot reach (an
  unbounded right has no finite tree list) and the enumeration cannot
  (the node is starful). The pool is two-dimensional: the left's pairs
  against right trees at the lengths `0..B`, `B = hb + per · suc (maxLen
  l)` — the range that covers both shapes below. `seq₁` conditions
  nothing on the right trees, so every ADMISSIBLE record is a
  node pair whose gap IS the record value, and the scan misses none —
  for BOTH shapes of left pair, read off the pair's own lengths (`prk`):
  a LENGTH-ORDERED pair (|v| ≤ |u|) has its right padding at (a, b), and
  `dist-ub` descends it at the SAME difference `c = b ∸ a` to a pair with
  the smaller value at most `hb`, so the descended record reproduces the
  gap exactly (admissibility bounds `c` by `maxLen l`); a padding running
  the other way is matched by the equal-padding record of the SAME left
  pair, whose padding cancels. A DEFICIT pair (|v| = |u| + suc δ) can
  only be padded TOWARD the deficit and its gap is then exactly
  `e ∸ suc δ`, independent of where the pair sits: if the descended pair
  is inside the scan range its own record again reproduces it, and
  otherwise `e` exceeds the whole pump range and `Semilinear.dist-ge`
  supplies the admissible record AT the pump distance `per · suc δ` —
  strictly smaller, since `suc δ ≤ e` and the pair's own difference is
  above that range. The seed comes from the
  `rp?` witness itself (either shape gives an admissible record), so the
  search never comes back `none` and NO status of the left is needed;
  `seq₂` is folded by the right's KNOWN status exactly as in §6.2. §7
  reads `mgapSC (mb2 ● b2b★) = 1` (the pump realises no distance at or
  below the left's own gap 1, so the equal-padding record wins) and
  `mgapSC (((b●b)●(b●b) + b) ● b2b★) = 1` — there the pump DOES realise
  the difference 2, which stays admissible, and the DESCENDED record at
  right lengths (2, 4) beats the left's own gap 3; both answered
  `nothing` before. The DEFICIT shape, `mgapSC (((b●b) + (b●b)●b) ●
  b2b★) = 1`: that left has NO admissible pair at all (its own verdict is
  `¬ NRP`), the pair is admissible only once padded toward the deficit,
  and the pump-distance record at right lengths (2, 0) attains `2 ∸ 1 =
  1`. It answered `nothing` too, at the length-order gate this increment
  removed. THE MIXED-UNION right: `Sem-side` merges two pumped branches
  into ONE pump and two bounded branches into ONE bound, so a union of
  computable branches that is neither ONE pump nor ONE bound has AT
  LEAST ONE and possibly SEVERAL pumped leaves — the union clause
  walks the `+` spine (`mix-union?`) and builds a PUMP-BOUNDED view
  (`MixN`): the branch data of ONE pumped leaf (pump data `PMPD`) plus
  a MERGED length bound on every other branch (flat `mix-side` in
  either orientation, or the nested views glued by `nest∪ˡ`/`nest∪ʳ`
  with the bounds combined by `⊔`), and `●-min-pair-∪` runs the same
  search at
  `B = (hb ⊔ ub) + per · suc (maxLen l)`, reading branch members back
  as members of the whole (`SplitOf`/`brk∪`, `nest∪ˡ`/`nest∪ʳ`). Every
  node pair is
  covered: at right lengths INSIDE the scan its own record reproduces
  the gap whatever branch carries them (`fam-T`); at a shared pumped
  branch the §6.3 argument runs AT THAT BRANCH (`dist-ub`/`dist-ge`
  there); SPLIT across the branches the bounded length is at most `ub`,
  inside the scan — an ordered split pair with the BOUNDED side first
  cannot exist (admissibility bounds the padding difference by
  `maxLen l`, so the pumped length would be bounded too), with the
  pumped branch first an equal-padding record or a contradiction, and a
  split DEFICIT pair is covered by the record AT the top pump distance
  `per · suc j`: its padding difference EXCEEDS the whole pump range
  (first length past the scan, second within the bound), so that
  record's value `per · suc j ∸ suc δ` is below the pair's own gap
  (`fam-X`). §7 reads `mgapSC (((b2b●b2b)●b + b2b●b2b) ● (b2b +
  (b2b●b2b)★)) = 1` (an ordered pair the right balances at no distance
  1) and the DEFICIT shape at the same MIXED right; the NESTED shape
  `mgapSC (mb2 ● (b2b + (b4★ + b6))) = 1` — the pumped leaf inside a
  branch of the union, the bounded leaves of EVEN lengths 2 and 6 so
  the right realises no odd distance — and its DEFICIT variant (the
  search at the merged complement bound `2 ⊔ 6`) — all answered
  `nothing` before. A union with TWO pumped leaves needs no arm of
  its own: both halves of its top union are stars with an ε-tree, so
  the right's status is `0` (`mgp-+-0`) and the zero rule `mgp-●-0ʳ`
  settles the node before the dispatch — §7 reads
  `mgapSC (mb2 ● (((b2b●b2b)★ + b2b) + (b6 + (b2b●b2b)★))) = 0`
  (`mgap-●-mix₅`).
* `●-goD-flat` with MinGap's `dgp-●ˡ-uniq`/`dgp-●ˡ-uniq-no`/
  `dgp-●ˡ-flat0` (and the pad/inversion lemmas `dnp-●ˡ-pad`,
  `dgap-●-padˡ`, `inv-DNP-●ˡ-uniq`, `dnp-●ʳ-pad0`): the DGP side of `●`
  over a SINGLE-VALUED right factor — the companion of `●-goM-flat`,
  and the first DGP rule at a `●` whose LEFT has related pairs, where
  nothing applied before. A right DNP pair (`dnp?`) padded by the same
  left tree is a node DNP pair whose long-gap is `n ∸ n = 0`, the least
  a long-gap can be, so the node DGP is published with no scan at all;
  a single-TREE right factor (`uniq?`) makes the node's DNP pairs
  exactly the seq₁-lifts of the left's, so the left DGP transports and a
  left EMPTY verdict composes. §7 reads `dgapSC ((b●b)★ ● b) = 2` (the
  star's own DGP moved through a single letter) and
  `dgapSC (b2b★ ● (b + b)) = 0`;
* the computed statuses `KnownM?`/`KnownD?` (star-free exact both
  verdicts, star roots always, the `●` shapes above, `+` through
  `+-go`/`+-lb`/`+-rb` whenever either side is bounded, `+` through
  `+-ub` when BOTH sides are unbounded and their length descriptions
  have computable sides, and the ε-cross rule above) and their
  readbacks §7. `KnownD?` is now TOTAL: `KnownD-known` (§6 TOTALITY,
  instances §7 (16)) refutes `KnownD? r ≡ nothing` for EVERY regex —
  the D criterion never declines to answer; `KnownM?` stays PARTIAL
  as a STATEMENT — its `+` row is now CLOSED OUTRIGHT (the blanket
  `+-row`, §6 TOTALITY-M); what remains open is the RELATED-left
  `●` row. The don't-know §7 (25)
  observed at the former `+-rowM` exception is CLOSED: the `+-ub` window at
  a PAIR of concatenation sides is decided from the sides' descent
  data (`desc-cls`/`win-cc`, Semilinear §8) and §7 (25) answers `0`
  — NO constructed shape declines at `KnownM?` any more; the
  declined-side exception is closed by the no-side theorem
  (`sfSide-bdd`/`noSide-zeroPair`/`noSide-zeroMin` — the §7 (26)
  pre-emption promoted to a proof);
* `●-goD` + `uniq?` (MinGap): the DGP side of `●` over a
  derivation-free LEFT is COMPUTED — both hypotheses of `dgp-●ʳ`
  (`¬ RP l` from the complete `rp?`, and `Uniq l` from `uniq?`, decided
  structurally: yes exactly at ε, letters and `●` of unique factors)
  are data, so no hand-written uniqueness proof is needed any more;
  §7 reads `dgapSC (b2b ● b2b★) = 2` and the published EMPTY verdict
  at `b2b ● c`;
* `dgp-●-0ʳ` (built from MinGap's hypothesis-free pad
  `dnp-●ʳ-pad-self`/`dgap-●-pad-self`) + `zeroDMin?`/`●-goD-0ʳ`: a `●`
  whose RIGHT factor's DGP sits at LONG-GAP 0 publishes a node DGP at 0,
  asking NOTHING of the left — the pair survives the same-tree padding
  (the seq₁ case would relate the padding tree to ITSELF, `no-ᵍ-self`),
  the padding cancels in the long-gap, and 0 bounds every long-gap, so
  the minimality is free and the node's pair family is never inverted.
  The DGP twin of `mgp-●-0ʳ`; `zeroDMin?` reads the computed number
  `dgapP`, so the rule is a test, not a hypothesis. The first D rule at
  a `●` with a MULTI-VALUED right and a STAR-CONTAINING left;
* `dgp-●-fit`/`●-goD-fit` (+ `fit-test?`/`absorb-tree`, built from
  MinGap `dnp-●ˡ-pad²`/`dgap-●-pad²`): a `●` whose LEFT factor carries a
  DNP pair publishes a node DGP at 0 whenever the RIGHT factor has two
  trees whose length difference absorbs that pair's long-gap — padding
  the pair's SHORTER tree with the LONGER right tree makes the two
  differences cancel (`dgap-●-pad²` ADDS them: no cancellation, and no
  hypothesis about the padding at all), and the minimality is again free
  at 0. Both inputs are COMPUTED: `bounds s` gives the MAX tree (the
  BOUNDED case, question `pair difference + minLen ≤ maxLen` by `_≤?_`
  on the numbers, with `minTree s` as the other padding) or
  `Unbounded s` gives an absorbing tree via `bigTree` (the UNBOUNDED
  case, NO question). The record contributes only its PAIR, so this is
  the other D rule at a `●` with a star-containing left and a
  multi-valued right — `dgp-●ʳ` asks `Uniq l` (no star is unique: a
  forest against its own extension), `●-goD-flat` asks a single-valued
  right, and the exact enumeration needs a tree list a star does not
  have. It is also why there is NO left-side twin of the rule above: a
  zero difference fits EVERY range. §7 reads (11) the right-side zero
  record (`dgap-★-c2`: `dgapSC ((c●c)★ ● (b + b●b)) = 0` at a star over
  a PAIR-FREE body) and (12) the fit rule — `dgap-★-fit`:
  `dgapSC ((c●c)★ ● ((c●c) + ε)) = 0` (a bounded range of 2, exactly
  one body of that star) and `dgap-fit-ub`: `dgapSC ((d●d)★ ● (d●d)★)
  = 0` (unbounded right) — both nodes were don't-knows one increment
  ago — and the (11) node decides `dec-Long?` YES over the span-2 right
  `rM3` with `Iso` refuted (`dec-LP-★-c2`, `dec-LP-★-sum`): the first
  star-containing LEFTS carried to a headline decision through a DGP
  record;
* `dgp-●-min`/`●-goD-min` (+ MinGap `lb-DNP-●`): a `●` over a
  BOUNDED right whose OWN published minimum `R` satisfies `R ≤ L ∸ M`
  (`L` the left's published minimum, `M = maxLen` of the right from
  `bounds s`) publishes `R` — the FIRST non-zero publication at a `●`.
  The witness is the right pair lifted past any left tree
  (`dnp-●ʳ-pad-self`, gap unchanged by `dgap-●-pad-self`); the bound
  for all other pairs is the two-case inversion `lb-DNP-●`: a node DNP
  pair has either DIFFERENT left trees — a DNP pair of `l` (else
  `seq₁` lifts), and its long-gap is at least `L ∸ M` because the two
  paddings can cancel at most `maxLen` — or EQUAL left trees — the lift
  of a DNP pair of `s` (else `seq₂` lifts), at least `R`. No
  hypothesis on either regex is needed, because `DNP` already excludes
  both premises of a node derivation; only a TREE-EQUALITY decision
  (`tree-≟`) is used. The test is decidable because both records are
  KNOWN and the max length is COMPUTED. An UNBOUNDED right needs no
  such rule: the left infimum there is 0, which is the FIT rule's case
  (§7 reads (13): `dgap-min-c4` `dgapSC (((c●c)●(c●c))★ ● rM3) = 2`,
  the test holding at its boundary `2 ≤ 4 ∸ 2`; the nodes that used to
  be its ablations are closed by the PAIR rule below — `KnownD-pair-a2`
  (a 3-letter CHAIN star, its star value `dgap-★-c3 = 3` being the
  PAIR-FREE body's `lift-dmin` value, over the SAME right `rM3`, where
  the test fails at `2 > 3 ∸ 2`) and `KnownD-pair-a1` (widening the
  right to `rM4 = ((c●c)●c) + ε`, max 3, min 0, own minimum the `RL`
  cross pair at 3, `3 > 4 ∸ 3`.) The rule is one-sided: it publishes
  the RIGHT minimum only — its other side is the PAIR rule below.;
* `dgp-●-pairR`/`dgp-●-pairRˡ`/`●-goD-pairR` (+ MinGap
  `lb-DNP-●-pairR`, `∸-ext`, `∸-spread`): the `●` rule that closes the
  window `●-goD-min` leaves. It compares the two families on the right
  factor's WHOLE LENGTH RANGE `M ∸ m` (`m` its MIN length, from
  `minTree s`) instead of on `M`, and publishes the SMALLER of `R` and
  `L ∸ (M ∸ m)` — the case `m ≡ 0` of the comparison is exactly the MIN
  rule's test, so the two agree where both fire. WHY `M ∸ m` and not
  `M`: a node pair with DIFFERENT left trees is a left pair padded by
  TWO right trees, and their contributions CANCEL down to their
  difference; the shorter one has length at least the factor's MIN
  length, so the cancellation is at most `M ∸ m` (`∸-spread`, reading
  `(lv ∸ lu) ∸ (M ∸ m) ≡ (lv + m) ∸ (lu + M)` via `∸-ext`). The witness
  is the achieving side's, and both sides are DECIDED by computation:
  the right pair self-padded past any left tree when the comparison
  holds, otherwise the record's left pair padded at the two EXTREME
  TREES of the factor (`bounds s` gives the max tree and its length
  equation, `minTree s` the min tree and its own), whose gap IS
  `L ∸ (M ∸ m)` by `∸-ext` + `dgap-●-pad²`. Together with FIT (which
  covers every UNBOUNDED right) and MIN, this makes the D record at `●`
  complete over a BOUNDED right whenever BOTH child records carry a
  DNP pair: the dispatch cannot stall on a numeric question any more. §7 reads
  (14) the right branch at a right whose MIN length is non-zero,
  `dgap-pair-r`: `dgapSC (((c●c)●(c●c))★ ● ((c⁴) + (c²))) = 2` (MIN
  declines at `2 > 4 ∸ 4`, the PAIR test holds at its boundary
  `2 ≤ 4 ∸ (4 ∸ 2)`; the right's own value read directly as
  `dgap-sPair = 2`), and the left branch one letter later,
  `dgap-pair-l = 1` (`3 > 4 ∸ (5 ∸ 2)`, right value `dgap-sPairBig = 3`)
  — the two nodes differ in that comparison alone; plus the two former
  don't-knows `dgap-pair-a1 = 1`, `dgap-pair-a2 = 1`.
  Records are never MISSING (§6 TOTALITY, `KnownD-known`): every
  factor has one, so the rule's hypotheses are always DATA. A right
  record that reads `inj₂` (proved ¬ DNP) is a single-VALUED right —
  the exactness of `flatVal?` (`not-flat→dnp`) — and the single-
  valued dispatch covers it; the numeric window the MIN rule left is
  closed by PAIR unconditionally.
* the new records AT THE HEADLINE (§7 (15)): `dec-Long?` at a `●` runs
  its residual leg `lp-●-resid?` on the LEFT factor's DGP record, so a
  node the MIN/PAIR rules decide is an INPUT to the headline one level
  up. `dgap-pair-1`/`mgap-pair-1` read both numbers of the node the PAIR
  rule settles at 2 (`((c●c)●(c●c))★ ● ((c⁴)+(c²))`), and over the
  span-2 right `rM3` BOTH witness questions come back NO — the node
  carries an `Iso` **YES certificate**, the first one reached over a
  star-containing left through a DGP record (`dec-Iso-pair-1`). At the
  two nodes whose left factors the PAIR rule settled at 1 the witnesses
  exist on BOTH sides and `Iso` is refuted (`dec-Iso-pair-2`,
  `dec-Iso-pair-3`). The record itself was read at five deeper nestings
  — the new nodes under further `●`s, over sums, and over UNBOUNDED
  factors (`KnownD-deep-1..5`) — every one answers.
  CLOSED as a THEOREM (§6 TOTALITY, §7 (16)): `KnownD-known` proves
  `KnownD? r ≢ nothing` for EVERY `r`. The audit's prediction was
  right about the LEFT split (`RP→DNP` + the exactness of `uniq?` via
  `¬DNP→Uniq`) but not about where the work was: the `●` TAIL is a
  four-deep with-definition whose rules re-read the SAME computed
  values (`bounds s`, `minTree s`), and an Agda with-clause refines
  only occurrences already exposed in its goal — a deeper group
  re-opens those calls UNrefined. The fix was to make the tail and its
  FIT rule take the computed values as PARAMETERS (split once, in the
  defining clauses), plus two exactness facts: `dnp?` answers nothing
  only at a single-tree star-free regex (`dnp?-chain` — the asymmetry
  step the audit predicted lives in `RP→DNP`/`¬DNP→Uniq`), and a
  factor without one flat length carries a DNP pair (`not-flat→dnp`).
* `sfM-go`/`sfD-go`: `●` whose left factor HAS a related pair falls
  back to the exact finite search whenever the node is star-free
  (`mgapSC (mb2 ● b3) = 1`, §7 — `mb2` has the `choice-lr` derivation,
  so the node's only ordered pairs are the 5/4-letter trees);
* `minNrp?`/`sp-●-right-min` (§6.4): the `●` residual leg of the
  witness search (Descend `sp-●-right`) fed by the min-gap status
  instead of the first pair the structural search reaches. The leg's
  bounds test is monotone in the fuel gap, so the published MINIMUM
  pair is the best possible fuel: the leg is exact at every left with
  a KNOWN status (a failed test at the minimum pair fails at every
  pair; an `inj₂` status refutes the fuel itself). §7 reads the
  witness at `lM = (d³ + d²) ● (e + e²)` over `c + ε`: the structural
  pair (gap `1`) fails the test at range `1` and the unfueled leg
  answers nothing, the published gap-`0` pair passes it.
 * `rp-●-padˡ` + the `●-goM-★` TRAILING clause (§6.2-quater, §7 (17)):
   the spectrum scan now also reads a left `r ● (m ★)` — a star
   PRECEDED by one factor. The transport pads the star's related pair
   with ONE TREE OF THE PRECEDING FACTOR on both sides (`seq₂` at
   EQUAL trees), so nothing of that factor is asked — no pair, no
   star-freeness — only `anyTree r`, which every regex has. At an
   UNBOUNDED right the scan's PUMP branch needs no finite tree list,
   so the zero balance through this transport is found there — the
   following-shape twin `rp-●-pad` reaches the same branch, and the
   generalisation of both to ARBITRARY spines is the `CT?` entry
   below.
   §7 (17) is the ABLATION:
   `trail ● (e●e)★` — spine `Xt` carries a `choice-lr` pair (its own
   record reads 1), the pump realises only EVEN distances so no left
   pair balances, the left is not star-free, the right is unbounded
   and its own minimum is 2 — `nothing` before this increment, `0`
   after, and 0 can only come from a star pair of difference 4 (two
   body trees) against a distance the pump realises at 4.
 * `CT?` + the rewritten `●-goM-★` (§6.2-quater, §7 (18)): the
   spectrum scan reaches its star core through ANY spine of `●`s and
   `+`s, not one hardcoded padding factor. The core search returns the
   core AND the transport, built step by step: `rp-●-pad`/`rp-●-padˡ`
   pad through a `●` factor with ONE sibling tree (equal padding —
   `seq₁`/`seq₂` ask nothing of it, the difference cancels), and the
   new `rp-+ˡ`/`rp-+ʳ` inject through a sum branch (`choice-ll`/
   `choice-rr` add nothing to the lengths, the difference is
   UNCHANGED). Nothing on the path is asked of any factor, so
   `CT? l ≡ nothing` exactly when `l` is star-free — the same
   totality fact as `sf?`, but constructive the other way: it BUILDS
   the witness transport. CONSEQUENCE (with the pump branch of
   `●-mult`, which needs no finite tree list): a `●` node whose left
   syntactically contains a star over an UNBOUNDED right is settled
   at `0` at any nesting — §7 (18) reads the two-padded node
   `((d₃★ ● c) ● c) ● e₅★` and the sum-spine node `(d₃★ + f) ● e₅★`,
   both `nothing` before this increment (probed), `just 0` after; the
   exact-distance rule CANNOT reach them (the body lengths 3, 5 make
   every record difference a multiple of 3, the pump realises only
   multiples of 5, and the cross gap `3 ∸ 1` of the second is
   neither), so the answers come from the scan. The one-padded shape
   (`mgap-●-core1`) is the regression guard for the rewrite.
 * The NO-OBSERVED-DON'T-KNOW audit (§7 (21)–(23)): every constructor
   combination whose engines were at some point don't-know families
   publishes a VERDICT — `+` at two pump sides with no zero minimum
   either side (window decides `1`), `+` with an EMPTY-verdict child
   (`0` at the ε-tree cross), `●` at bare-pump, mixed-union and
   two-pump-union rights, bridge peels into UNBOUNDED accumulated
   rights, stars inside `+` branches and over pair-carrying `+`
   bodies, RP-FREE lefts over star-containing rights, and `●` over a
   MON right (the star at the head of the right `●`-spine — a side
   shape the battery had missed: `Sem-side` flattens `mon` to a PUMP
   (`mon-side`) and §6.3 computes the positive minimum EXACTLY —
   `KnownM-●-monright` = `1`) — and (23) adds the instances of a NEW
   DESCRIPTOR stall (`Sem-side`'s `⊕` arm declines a side that is
   itself a union spine — `lenSL` builds one at a `●` inside a mixed
   union, Semilinear §8 `sd-⊕∪`): the ORACLE reads `0` at every such
   instance, the zero arms outracing the side consumer — and (24)
   pushes the SAME family to instances the zero arms MISS (both child
   minima `1`): there the SIDES are consumed and the window is
   answered COMPONENTWISE, so the node PUBLISHES (`nd-node-min` =
   `0`); PAIRING two such shapes moves the question to the window at
   a PAIR of concatenation sides — ANSWERED now, from the two sides'
   descent data (`desc-cls`/`win-cc`): the node publishes at `0`
   (25) (while a STAR child never reaches that leaf: the zero arms
   pre-empt the row on the star's
   gap-0 pair, (26)) —
   and the LAST
   suspected stall family is NOT REACHABLE: a star body cannot BE a
   star (`ε∉?` at a star is `no`) but MAY hold one under `●` — then
   the body carries a related pair and the outer star reads `0` at
   its swap pair (`mgpZ?`/`lift-swap`, `KnownM-★-starbody`); every multi-star spine has a node whose
   right factor contains the next star, and that node is a `CT?`
   pump-zero, with the zero lifting through `mgp-●-0`/`mgp-●-0ʳ`/
   `mgp-+ˡ0`/`mgp-+ʳ0` to the top, whatever the outer right is
   (EMPTY-verdict, pair-carrying, deep — all `just 0`); two stars as
   `+` branches is the ε-cross rule. What remains for a TOTAL
   `Dec (Iso r)` is the TOTALITY of `KnownM?` — and its EXACT shape
   is now fixed (§6 TOTALITY-M): the structural induction is
   written (`KnownM-known`); the star row (`★-knownM`, `mgpZ?`
   computes every body), the derivation-free-left `●` row
   (`●-norowM`, `●-go` composes either right verdict), the fallback
   (`sfM-go-nothing`: declines only at star-containing regexes) and
   the `+` row are THEOREMS — and the pair transport the `+` row
   needs is a theorem too:
   `nrp-of-¬sf`, a star-CONTAINING regex carries an ORDERED related
   pair (the star's `star-cons-nil` witness lifted through the `CT?`
   transports), so the EMPTY verdict is only ever a star-free fact.
   The `nub` hypothesis of `+-rowM` is DROPPED this increment: the
   blanket `+-row` (NO hypothesis) is a THEOREM. Its two open leaves
   were closed one per increment: the pair of CONCATENATION sides
   (§7 (25), the former counterexample, now PUBLISHES at `0` — the
   window decision `win-cc` from the descent datum of both sides,
   Semilinear §8), and the DECLINED-SIDE child — the NO-SIDE
   THEOREM this increment: `sfSide-bdd` (a STAR-FREE regex publishes
   a BOUND — the `Sem-side` merges are now TOTAL on published sides
   via the value-preserving `∪-merge`/`⊕-merge` refactor) forces a
   STAR below a declined side, and that star's swap pair reads key
   `0` (`star-zeroPair`), carried up by the key-preserving lifts —
   so the `+-goM` zero arms pre-empt the scan on a no-side child
   (`noSide-zeroMin`, the §7 (26) pre-emption promoted). The
   window-leaf totality at PUBLISHED sides is
   `minDiff-ub?-just` (Semilinear §8/§9). The ONE remaining
   proof gap is the RELATED-left `●` row
   — the star-position analysis
   — the §7 (21)–(22) audit promoted to a proof.

Open:

* `KnownM?` at `+` with BOTH sides unbounded is CLOSED whenever the two
  length descriptions have computable sides (`+-ub`: `Sem-side` +
  `WindowSide?` + `minDiff-ub?` of `Semilinear` §8, the scan anchored
  at the gap of the pair `pair₂-ub` constructs) — `mgap-+-nz` reads
  `just 0` at locs 203–204, the shape with no ε-tree and no zero
  minimum on either side. The former honest gap of that
  engine — `Sem-side` answering `nothing` for a `mon` whose body is
  not pinned to one value (`((b●b) + b)★`: body lengths {1, 2}) — is
  CLOSED: the body is bounded, and the head bound `p·u` is the Apéry
  computation over `mon` (`Semilinear` §7 `hb-mon-bdd`, read back as
  §9 `sd-mb2`); the same holds for a `mon` over a PUMPED body — the
  two-moduli bound `p · (hbA + addP p pA)` (`Semilinear` §7
  `hb-mon-pmp`, read back as `sd-★-pmp` and the window check
  `win-★-pmp`), and likewise over a MIXED UNION body (one branch
  bounded, one pumped) at the LARGER branch bound (`Semilinear` §7
  `hb-mon-∪`, `hb-mon-∪ᵖ`, read back as `sd-∪ᵇᵖ`, `sd-∪ᵖᵇ`). A
  `Sem-side` `nothing` now occurs only where the body has no positive
  value, or where the BODY's own side is a concatenation — `mon-side`
  declines an `sdd-cat` (§7 `sd-cat-mon`; such a child is now
  proved pre-empted by the zero arms — `noSide-zeroMin`, §7 (27))). Every union spine,
  at any depth, closes at the largest leaf
  cap (`Semilinear` §7 `spine-of?`, `hb-mon-∪ⁿ`, read back as
  `sd-∪ⁿ`, `sd-∪ⁿ²`). As
  SOON as one side has a zero minimum the node is settled without any
  window (`mgp-+ʳ0`, read back at locs 205–206). `KnownD?` needs
  no window — the RL family is unconditional — so the DGP side of `+`
  is complete.
* `KnownM?` at `●` over a RELATED left factor whose minimum is
  NON-zero and whose node is not star-free: CLOSED when either child
  is settled at `0` (`mgp-●-0` through `seq₁`, `mgp-●-0ʳ` through
  `seq₂`; `mgap-●-nz` at loc 199 reads `just 0`) AND whenever the
  EXACT-DISTANCE rule finds a balance (`●-dist`, §6.1: the minimum
  pairs of two stars balance at `2 + 0 = 0 + 2`, `mgap-●-dist` loc
  208; a left factor with NO ordered pair — only a DEFICIT pair —
  balances across a star, `mgap-●-def` loc 217). A star-free node is
  answered by the enumeration (loc 193), a derivation-free left by
  `●-go`/`●-goD`. What is NOT closed is the COMPLETENESS of the
  balance search: a node pair of gap `0` exists exactly when the
  length set of `s` realises a PAIR `(n, n + g)` for a signed
  difference `g` of a related pair of `l`. That pair-distance
  question is decided COMPLETELY by `Semilinear` §8 (`Dist?` +
  `realize` → `●-pad-sem`) at every computable side (bounded scan;
  a single pump, non-multiples decided at the head bound by
  `dist-ub`; crosses by the full union scan, at ANY nesting by the
  spine descent `dist-ub-∪ⁿ`), and the `minTree`-
  anchor `at-dec` searches catch the rest of the computed
  witnesses — so a `nothing` from `●-dist` REFUTES the tried
  differences when the right side data is computable; what remains
  is ENUMERATING which differences a related pair of `l` can have
  (pair sets, not length sets: item 1(b)). Two shapes escape that
  enumeration: a SINGLE-VALUED right factor with no related pair,
  where the node's pair set IS the left's (`mgap-●-lift`); and a left
  built over a star: when the star's body has NO related pair the
  star's WHOLE difference set is the set of its LENGTHS
  (`★-min-bound`), decided and walked through the length description of
  the star at any computable right side (`●-mult`, `mgap-●-spectrum`,
  `mgap-●-spec-multi`) and carried through a padding factor of the left
  by `rp-●-pad` (`mgap-●-spec-seq`); when the body HAS one the node is
  settled at 0 by the zero rules (`mgap-●-bodypair`). The POSITIVE
  minimum after a refutation is settled for the BARE star over a
  pair-free body by the record scan of §6.2 (`●-min-★`, `mgap-●-pmin₁`
  –`mgap-●-pmin₃`): at a bounded right with KNOWN status the seq₁
  family is exhausted by the forest-weight scan and the seq₂ family is
  bounded by the right status — the other two star rules add nothing to
  enumerate. What remained of item 1(b) at a star left — a PADDED left
  `(m ★) ● r` with a POSITIVE minimum at a multi-length right, which
  adds a third family (the pairs of `r`) — is CLOSED at a BOUNDED
  right by the flagged record scan of §6.2-bis (`●-min-★seq`,
  `mgap-●-pmin₄`): the third family runs over the padding's complete
  pair list, and the star family's r-trees are a shift bounded by
  `maxLen r`. At a SINGLE-VALUED pair-free right the padding
  transports the left status wholesale (`●-goM-flat`), and a zero
  balance through the padding is found by the spectrum scan
  (`rp-●-pad`, `mgap-●-spec-seq`); at an UNBOUNDED right the node is
  now CLOSED at `0` at ANY nesting and through any sum spine: the core
  search `CT?` runs the scan at every star-reaching left and the
  scan's PUMP branch answers unconditionally (`mgap-●-core2`,
  `mgap-●-core+`, §7 (18)) — a POSITIVE minimum never arises there.
   What stays open is a BOUNDED right whose scan REFUTES and whose
   shape goes beyond the record scans. The multi-factor `●` spine is
   CLOSED since the re-association bridge (§6.2-quinquies: the tree
   maps `rn3`/`ln3` are a length-preserving order ISOMORPHISM — a
   local copy of PDInstance's `inv-assoc` with the `seq₁`/`seq₂`
   case split — and `mgp-inv-assoc`/`rn3-NRP` carry BOTH verdicts
   back), so §6.2 runs at the bare star over the accumulated right
   factor at ANY spine depth (`mgap-rn-2p`, `mgap-rn-3p`, §7 (19),
   values EXACTLY `1`). A `+` at the spine's far end is
   CLOSED since the DIST bridge (§6.2-sexies: `rdist`/`ldist` relabel
   the branch path across ` ( a + b ) ● s ↔ ( a ● s ) + ( b ● s ) ` —
   a constructor bijection with word lengths UNCHANGED, the order
   mirrored clause by clause — and `mgp-ldist`/`rdist-NRP` carry the
   `+` window fold's verdict back across it; the CROSS pairs between
   the branches are contributed by `+-goM` itself (`mgap-dist-1`,
   `mgap-dist-2`, §7 (20), values EXACTLY `1`; the pre-change stalls
   machine-recorded in `probep2-before-final.log`). A branch whose OWN
   status declines is then impossible at that BOUNDED right: star-free
   branches are exact-decided (`sfM-go`), a star over a pair-CARRYING
   body reads `0` (the swap pair at that star, and the zero lifts
   through the `+` fold and every `●` rule), a star over a pair-FREE
   body is answered by the §6.2 scan through the recursion — the
   star-in-`+`-in-spine shape reads a verdict at EXACT values
   (`KnownM-dist-ub`, `KnownM-●-starbody`, `KnownM-+-2stars`,
   §7 (21)–(22)).
  A TRAILING-STAR left `X ● (m ★)`
  over a pair-free
  body adds the spine's inversion instead: with a PAIR-FREE spine the
  spine cancels and §6.2's single-family pool applies UNCHANGED
  (§6.2-ter, `mgap-●-pmin₅`); with a spine that HAS an ordered pair
  the pair lifts at the spine through `seq₁` with TWO INDEPENDENT
  star forests and INDEPENDENT right trees — the pair-set
  enumeration of §6.2-quater (`●-min-★spine`, `mgap-●-pmin₆`–
  `mgap-●-pmin₇`), CLOSED at a BOUNDED known right with forest range
  `minLen m + (maxLen X + maxLen s)` (`∸-cross` caps the spine's own
  padding difference); at an UNBOUNDED right the node is closed at
  `0` by the same scan — the core transport now covers the spine
  shape at any depth (`mgap-trail-0`, §7 (17), `mgap-●-core2`,
  §7 (18)).
  A body
  WITH a related pair gives the star a gap-0 pair through `star-head`,
  whose tails are unconstrained (`lift-swap`, `mgap-●-bodypair`), so the
  node is settled at 0 before any scan; with a body that has NO related
  pair the star inversion `★-min-bound` makes the walked set the star's
  WHOLE difference set. Outside the star case a STAR-FREE left is now
  enumerated through its PAIR SET directly (§6.3) — its trees and its
  pairs are finite lists and `dec-ᵍ` decides every one of them — at any
  right whose side is a PUMP or a MIXED UNION — one pumped LEAF,
  possibly NESTED in the `+` spine, beside bounded branches —
  for ordered pairs of EITHER length shape
  (the deficit ones included by the pump-distance record of
  `Semilinear.dist-ge`). (A star-free left with a BOUNDED right needs no
  such scan: the node is star-free, and the exact enumeration answers it
  — as does `mgp-●ˡ-flat` at a single-valued right.) What remains there:
  a right whose side has no computable description at all — a shape
  that no longer occurs for regexes: after the spine closure
  `Sem-side` answers for every regex (the only `nothing` left is a
  `mon` body with no positive value, and a star body is ε-free by
  the star rule — `Semilinear` §9);
  and a left that is neither star-free nor a bare star (a padded
  `(m ★) ● r` with `r` star-free, or a trailing `X ● (m ★)` with `X`
  star-free), for which no complete pair list exists — `allTrees` and
  `dec-ᵍ` both need the star-free proof. (Those shapes are scanned at
  a BOUNDED known right by §6.2-bis, §6.2-ter and §6.2-quater; at an
  UNBOUNDED right the core search `CT?` now applies the spectrum scan
  to ALL of them — at any depth and through sum spines — and its
  PUMP branch settles them at `0` (§7 (18)). A BOUNDED right with a
  deeper shape never arises either: a shape beyond the record scans
  needs TWO stars on the left and none inside a body (a star body
  cannot BE a star, and one holding a star under `●` has a related
  pair — the outer star reads `0` at its swap pair, `mgpZ?`,
  `KnownM-★-starbody`), and then
  the node enclosing the first star has a star-containing right
  factor: unbounded with a computable pump, so `CT?` reads `0` and
  the zero lifts through every constructor — every probe of that
  family returns `just 0` (`KnownM-2star-bdd`, `KnownM-+-2stars`,
  `KnownM-2star-pairright`, `KnownM-3star-spine`, `KnownM-2star-dist`,
  §7 (22)).)
* the headline `Dec (Iso r)` — CLOSED AS A PARTIAL DECISION (§6.5:
  `dec-Short?`/`dec-Long?`/`dec-Iso?`), assembled from the IFF
  decompositions (Descend §2/§4), the exact residual test `resid-●?`
  at a KNOWN left minimum, the projected refutations `ts→nrp`/
  `tl→dnp`, the star normal forms with their fuel projections
  `ns→fuel`/`nl→dnp`, and the pair-wise greedy order decision
  `der-≟` — a recursion on the TREE shapes, so the posix↔greedy
  glue needs NO star-free proof (StarFreeDecide's `dec-ᵍ` needed
  one because it recurses on the regex). §7 reads certificates
  THROUGH the glue (`dec-Iso-++`, `dec-Iso-b2b★`, `dec-Iso-●`),
  witnesses on both sides (`dec-SP-B1`, `dec-LP-B1`, `dec-SP-bl2★`,
  `dec-SP-mb2★`), the exact residual no-side (`dec-SP-490`) and the
  exact DUAL no-side, which settles the nodes that used to stall
  (`residLP-490`, `residLP-492`, `dec-Iso-492`, `dec-LP-490`), its
  YES side with the witness it builds at the node (`residLP-A1-span2`,
  `dec-LP-506`, `dec-LP-507` — the pump at an unbounded right), and
  its former don't-know, isolated on BOTH sides of the comparison and
  now CLOSED at a star-free left by the FIT record: the case where the
  min-diff pair's long-gap is BELOW the right span but that pair is
  itself the LONGER side (`|v₁| < |u₁|`, a `LongPair` of the left
  factor carrying no residual shape) is decided by the minimal pair
  AMONG THE PAIRS THAT DO CARRY THE SHAPE (MinGap §6, `DGP-fit`,
  `residLP-fit?`). Read back: the refutation at a left with no such
  pair — the shape that used to be the don't-know (`residLP-st-span`,
  now a `no` verdict, and the node `dec-Iso-st2`) — and the witness at
  a left that does carry one (`residLP-lF-span2`, `dec-LP-521`,
  `dec-Iso-521`), with the refutations at spans 1 and 0
  (`residLP-lF-span1`, `residLP-lF-span0`). Both new verdicts are
  ABLATED against the min-gap record alone (`lp-●-rec-only`,
  `residLP-abl-stL`, `residLP-abl-lF`): at those two shapes that
  record still answers `nothing`, so the verdicts come from the fit
  search and not from the record. A
  TOTAL `dec-Iso` stays blocked on: the TOTALITY of
  `KnownM?` — reduced (§6 TOTALITY-M) to ONE PROOF gap, the
  RELATED-left `●` row at known children: the blanket
  `+` row is now a THEOREM (`+-row` — the `+-ub` window leaf total at
  every pair of published sides, and a declined-side child pre-empted
  on the zero arms by the no-side theorem — no constructed shape
  declines at `KnownM?` any more: the
  last pinned instance, §7 (25), answers `0` from the descent data
  `desc-cls`/`win-cc`, and the §7 (24) shape — a side the descriptor
  did not compute — is CLOSED too); the induction, the star row, the
  derivation-free-left row and the `+` row (`+-rowM` and the blanket
  `+-row`) are done.
  (The D
  oracle is TOTAL; NO M stall is OBSERVED any more; the shape last
  suspected — a star body that HAS pairs at a BOUNDED right whose
  balance search refutes — reads `0` AT THE STAR itself (its swap
  pair, `star-head` with unconstrained tails: `KnownM-●-starbody`),
  so its scan is never even reached; the multi-star spines are
  settled at `0` by the `CT?` pump answer at the first enclosing
  node (§7 (22)); the §6.2-quinquies bridge carries ANY `●` spine to
  the §6.2 record scan and the §6.2-sexies bridge descends the `+`
  itself (§7 `mgap-dist-1`, `mgap-dist-2`);
  oracles
  ARE complete at a star-free regex now: every `+`/`●` dispatch falls
  through to the exact enumeration, §7 `KnownM-sum₄?`,
  `KnownM-chain`, `dgap-chain-+`, `dgap-chain`), and the same in-test
  stall at a STAR-CONTAINING left — there the pair list is not
  enumerable, so there is no fit record to search. The list is not
  closed under stars, though: two D rules carry a STAR-CONTAINING left
  to a verdict — one needs NOTHING of the left (its right factor's
  minimum sits at long-gap 0), the other needs only the left's published
  PAIR and nothing of the right but its two extreme trees — and both
  reach a complete headline
  verdict with a star on the left (§7 (11): the node
  `((c●c)★ ● (b + b●b)) ● rM3` decides `dec-Long?` YES and `Iso` NO,
  and the input the dual test reads is the star node's DGP record). A
  third rule reads BOTH records and publishes the smaller family's
  minimum (§7 (13)), and a fourth decides the comparison on the right
  factor's WHOLE RANGE and publishes the smaller of the two families
  (§7 (14), `●-goD-pairR`) — so at a BOUNDED right NO numeric question
  is left: either the FIT test holds or PAIR fires. What REMAINED — a
  MISSING record beside a right that is neither single-valued nor at a
  zero minimum — is REFUTED to occur: `KnownD-known` (§6 TOTALITY,
  §7 (16)) gives EVERY regex a D record, an `inj₂` right record means
  a single-VALUED right (`not-flat→dnp`) which the single-valued
  dispatch covers, and the tail lemmas `●-tail-pair`/`●-tail-noR`
  close the shared tail at every answer of every test. What stays
  open is the RIGHT-side analogue of the fit
  rule, which needs a DNP pair of the PADDING factor
  (`inv-●-der`'s seq₂ case), not just its extreme trees (§7
  `dgap-pair-a1`). The
  pair-wise ORDER
  question itself is now decidable at every regex — `der-≟` — so the
  headline gap is exactly the normal-form completeness, not the
  derivation question.
