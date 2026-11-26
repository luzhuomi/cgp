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
claimed to be the exact no-verdict. The shapes that still fail are
listed in §8: at `+`, a both-unbounded cross window whose descriptions
have an unclosed `mon` side; at `●` with a RELATED left, the case
where the exact-distance search finds no pair of right trees at the
needed SIGNED difference and the node is not star-free — the search
DECIDES the pair-distance question for a bounded right factor (and
period-multiples at a star, Semilinear §8), but the general verdict
over the two length sets is open (§6.1). Everything the structural
rules can reach — the
zero-minimum propagations of the `seq₁`/`seq₂`/injection lifts (a
gap-0 pair is automatically minimal, so those need no window at all),
the exact-distance balance of §6.1 (a related left pair — ordered or
DEFICIT — balanced against a realisable tree pair of the right), the
derivation-free `●` lefts on BOTH sides, the exact star-free
enumerations — is decided.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumCompose where
```

```agda
import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.IsoCheck as IsoCheck
open IsoCheck using ( tri)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( NRP; DNP; MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; anyTree
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf?)

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; dnp?)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; DGP; mgpSR; dgpSR; ¬nrp; ¬dnp; mgpZ?; dgpZ?
        ; allTrees; allTrees∈; allPairs; allPairs∈; b2b★; mgp-●ʳ
        ; nrp-●ʳ-pad; gap-●-pad
        ; inv-NRP-●; dgp-●ʳ; inv-DNP-●; uniq?; gapP
        ; flatVal; flatVal?; mgp-●ˡ-flat; inv-NRP-●ˡ-flat
        ; dgp-●ˡ-uniq; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; Pair₂; gapped; MinD; pair-of-win
        ; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using (lenU; at-dec)

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear
  using ( lenSL; Sem-side; WindowSide?; pair₂-ub; minDiff-ub?
        ; Dist?; realize; realize-Tot; Sem-dec; minVal
        ; repl; AllP-repl; Tot-repl
        ; SL; Side; sdd-bdd; sdd-pmp; sdd-sum)

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; length)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Nat as Nat
open Nat using (ℕ; _≤_; _<_; _+_; suc; zero; z≤n; s≤s; _∸_; _≟_)

import Data.Nat.Properties as NatProperties
open NatProperties
  using ( ≤-refl; ≤-trans; <⇒≤; <-trans; <-≤-trans; <-irrefl
        ; ∸-monoˡ-≤; ∸-monoʳ-≤; m∸n≤m; ≤-antisym
        ; ≤-<-trans; ≰⇒>; _≤?_
        ; m≤n⇒m≤1+n; m≤n⇒m∸n≡0
        ; +-comm; +-monoˡ-≤; [m+n]∸[m+o]≡n∸o )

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
--   bound). A `nothing` is the honest gap: a description whose side
--   is not computable (a `mon` whose BODY side is itself a union, or a
--   body with no positive value — bounded bodies are closed by the
--   Apéry head bound and pumped bodies by the two-moduli bound,
--   Semilinear §7).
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
...     | inj₁ md = just ( inj₁ ( mgp-3f {l} {s} {loc} kl ks md ) )
...     | inj₂ P  = ⊥-elim (P (pair₂-ub l s hl hs) ≤-refl)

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
--   related pair of l, excluded by ¬rl).
-- Used by: KnownM?.
●-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KGap s ) )
  → Maybe ( KGap ( l ● s ` loc ) )
●-go {l} {s} {loc} ¬rl (just (inj₁ qs))
    = just ( inj₁ ( mgp-●ʳ {l} {s} {loc} ¬rl qs ) )
●-go {l} {s} {loc} ¬rl (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-NRP-● ¬rl q₂) ) ) )
●-go ¬rl _ = nothing

-- Purpose: ● with a derivation-free LEFT factor, DGP side: the right
--   status composes through the seq₂-lift (`dgp-●ʳ`, MinGap) and a
--   right EMPTY verdict composes to a node EMPTY verdict (`inv-DNP-●`).
--   Both hypotheses the composition asks for — `¬ RP l` (the complete
--   `rp?`) and `Uniq l` (MinGap `uniq?`) — are computed data, so the
--   only remaining don't-know here is an unknown right status.
-- Used by: KnownD?.
●-goD-go : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ul : MinGap.Uniq l )
  → ( ks : Maybe ( KLong s ) ) → Maybe ( KLong ( l ● s ` loc ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₁ pS))
    = just ( inj₁ ( dgp-●ʳ {l} {s} {loc} ¬rl ul pS ) )
●-goD-go {l} {s} {loc} ¬rl ul (just (inj₂ ¬ns))
    = just ( inj₂ ( λ q₂ → ¬ns ( proj₁ (inv-DNP-● {l} {s} {loc} ¬rl ul q₂) ) ) )
●-goD-go _ _ _ = nothing

●-goD : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ ( RP l ) ) → ( ks : Maybe ( KLong s ) )
  → Maybe ( KLong ( l ● s ` loc ) )
●-goD {l} {s} {loc} ¬rl ks with uniq? l
... | yes ul = ●-goD-go {l} {s} {loc} ¬rl ul ks
... | no ¬ul = nothing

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
--   A single-valued right factor that is neither (more than one tree,
--   and `dnp?` declining to find a pair) is left to the other rules.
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
●-goD-flat {l} {s} {loc} kl nothing = nothing

-- Purpose: the star-free exact search, in status form (both verdicts).
-- Used by: KnownM?, KnownD?.
sfM : ( r : RE ) → ( sf : StarFree r ) → Maybe ( KGap r )
sfM r sf with mgpSR r sf
... | MinGap.none noq = just ( inj₂ ( ¬nrp r sf noq ) )
... | MinGap.found ( u , v ) m∈ q best
    = just ( inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) ) )

-- the DGP-side dual of sfM.
sfD : ( r : RE ) → ( sf : StarFree r ) → Maybe ( KLong r )
sfD r sf with dgpSR r sf
... | MinGap.none noq = just ( inj₂ ( ¬dnp r sf noq ) )
... | MinGap.found ( u , v ) m∈ q best
    = just ( inj₁ ( ( u , ( v , q ) )
               , ( λ q' → best ( proj₁ q' , proj₁ (proj₂ q') )
                     (allPairs∈ (allTrees r sf)
                        (allTrees∈ r sf (proj₁ q'))
                        (allTrees∈ r sf (proj₁ (proj₂ q'))))
                     (proj₂ (proj₂ q')) ) ) )

-- Purpose: the exact star-free searches as a FALLBACK for the
--   structural clauses: a ● whose left factor HAS a related pair is
--   still decidable exactly when the whole node is star-free.
-- Used by: KnownM?, KnownD?.
sfM-go : ( r : RE ) → Maybe ( KGap r )
sfM-go r with sf? r
... | yes sf = sfM r sf
... | no ¬sf = nothing

sfD-go : ( r : RE ) → Maybe ( KLong r )
sfD-go r with sf? r
... | yes sf = sfD r sf
... | no ¬sf = nothing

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
-- Used by: ●-goM-★.
rp-●-pad : ∀ { l r loc } → ( t : U r ) → ( mq : Maybe ( RP l ) )
  → Maybe ( RP ( l ● r ` loc ) )
rp-●-pad {l} {r} {loc} t (just ( u , ( v , d ) ))
  = just ( PairU {l} {r} {loc} u t
         , ( PairU {l} {r} {loc} v t
           , GreedyOrder.sub (GreedyOrder.seq₁ {l} {r} {loc} {u} {v} {t} {t} d) ) )
rp-●-pad {l} {r} {loc} t nothing = nothing

-- Purpose: the SPECTRUM scan at a `●` node whose LEFT contains a star
--   `m ★` (as the left factor, possibly padded by a further factor —
--   see `up` and `●-goM-★`): the differences the balance equation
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
-- `up` transports the star witness into the actual LEFT: the identity
--   at a bare star, `rp-●-pad` when the star is followed by another
--   factor (the padding cancels, so the difference survives).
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
--   no gap-0 balance the minimum is POSITIVE and its value needs the
--   general min-gap scan, which is not implemented here.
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

-- the `●` dispatch arm that runs the spectrum scan: it applies when the
--   LEFT is syntactically a star, or a star followed by one more
--   factor (the star witnesses are then carried through that factor by
--   `rp-●-pad`), and the right factor's description has computable
--   side data (`Sem-side`); every other left shape is left to the
--   other rules.
-- Used by: ●-goM-d.
●-goM-★ : ∀ { s : RE } { loc : ℕ } → ( l : RE )
  → Maybe ( MGP ( l ● s ` loc ) )
●-goM-★ {s} {loc} ( m * nε ` loc₂ ) with Sem-side (lenSL s)
... | just sA = ●-mult {m} {nε} {loc₂} {s} {loc₁ = loc}
                  {L = m * nε ` loc₂} (λ mq → mq) (lenSL s) sA
... | nothing = nothing
●-goM-★ {s} {loc} ( ( m * nε ` loc₂ ) ● r ` loc₃ ) with Sem-side (lenSL s)
... | just sA = ●-mult {m} {nε} {loc₂} {s} {loc₁ = loc}
                  {L = ( m * nε ` loc₂ ) ● r ` loc₃}
                  (rp-●-pad {l = m * nε ` loc₂} {r} {loc₃} (anyTree r))
                  (lenSL s) sA
... | nothing = nothing
●-goM-★ {s} {loc} RE.ε               = nothing
●-goM-★ {s} {loc} ( $ c ` loc₂ )     = nothing
●-goM-★ {s} {loc} ( l₁ + s₁ ` loc₂ ) = nothing
●-goM-★ {s} {loc} ( l₁ ● s₁ ` loc₂ ) = nothing

-- the last structural clause at a related left: exact distance first,
-- the pair-set spectrum scan at a left built over a star, the
-- star-free enumeration last. Used by: ●-goM-r.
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
-- then the exact-distance search, then the star-free enumeration.
-- Used by: ●-goM-r.
●-goM-r0 : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → Maybe ( KGap ( l ● s ` loc ) )
●-goM-r0 {l} {s} {loc} kl (just ks) p with zeroMin? ks
... | just ( q , eq ) = just ( inj₁ ( mgp-●-0ʳ {l} {s} {loc} q eq ) )
... | nothing = ●-goM-d {l} {s} {loc} kl p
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
--   star-free search answers a star-free node; + composes through the
--   window decision when either
--   side is bounded, and takes gap 0 from a ZERO minimum whenever one
--   is in reach (mgp-+-0: the ε-cross pair of two ε-trees;
--   mgp-+ˡ0/mgp-+ʳ0: lifting a child's zero minimum). nothing =
--   DON'T-KNOW: the both-unbounded cross window at + with no zero
--   minimum on either side; a ● whose balance search (the fixed
--   minTree anchors, §6.1) found no pair of right trees at the needed
--   distance, whose pair-set spectrum scan (§6.1, `●-mult`) found
--   none either, and whose node is not star-free; an unknown right
--   status at ● with no balance rule.  A ● over a right factor that is
--   SINGLE-VALUED (every tree has one flat length) and has NO related
--   pair never fails this way: the node's ordered pairs are exactly
--   the seq₁-lifts of the left's, so the left status transports
--   wholesale (`●-goM-flat`) — that is where the left status was
--   before, unknown or not.
-- Used by: mgapSC, the §7 checks, the headline Dec (open).
KnownM? : ( r : RE ) → Maybe ( KGap r )
KnownM? ( m * nε ` loc ) with mgpZ? ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownM? ( l ● s ` loc ) with rp? l | KnownM? l | KnownM? s
... | no ¬rl | _ | ks = ●-go {l} {s} {loc} ¬rl ks
... | yes rp | kl | ks = ●-goM {l} {s} {loc} kl ks rp
KnownM? ( l + s ` loc ) = +-goM (KnownM? l) (KnownM? s)
KnownM? r with sf? r
... | yes sf = sfM r sf
... | no ¬sf = nothing

-- Purpose: the KNOWN DGP status: star-free exact (both verdicts,
--   MinGap §7), star roots always a DGP (MinGap §6), + unconditionally
--   a DGP once both statuses are known (dgp-+), ● over a
--   derivation-free LEFT factor through the seq₂-lift (dgp-●ʳ — both
--   of its hypotheses, ¬ RP l and Uniq l, are decided by rp?/uniq?),
--   and ● over a SINGLE-VALUED RIGHT factor (flatVal?, `●-goD-flat`):
--   a right DNP pair settles the node at 0 (dgp-●ˡ-flat0), a single-
--   tree right factor transports the left verdict (dgp-●ˡ-uniq /
--   dgp-●ˡ-uniq-no). The exact star-free search is the remaining
--   fallback at a RELATED left.
--   nothing = DON'T-KNOW at a ● over a NON-unique left factor (only a
--   star-containing left can be derivation-free and non-unique) whose
--   right factor is not single-valued, or where the right factor is
--   single-valued but `dnp?` found no pair and it is not single-tree,
--   or when the left status is unknown at a single-tree right factor.
-- Used by: dgapSC, the §7 checks, lp-●-dgp inputs.
KnownD? : ( r : RE ) → Maybe ( KLong r )
KnownD? ( m * nε ` loc ) with dgpZ? ( m * nε ` loc )
... | just p = just ( inj₁ p )
... | nothing = nothing
KnownD? ( l + s ` loc ) with KnownD? l | KnownD? s
... | just kl | just ks = just ( inj₁ ( dgp-+ {l} {s} {loc} kl ks ) )
... | _ | _ = nothing
KnownD? ( l ● s ` loc ) with rp? l
... | no ¬rl with ●-goD {l} {s} {loc} ¬rl (KnownD? s)
...   | just k = just k
...   | nothing = ●-goD-flat {l} {s} {loc} (KnownD? l) (flatVal? s)
KnownD? ( l ● s ` loc ) | yes rp with ●-goD-flat {l} {s} {loc} (KnownD? l) (flatVal? s)
...   | just k = just k
...   | nothing = sfD-go ( l ● s ` loc )
KnownD? r with sf? r
... | yes sf = sfD r sf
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
minimum is positive, and its value needs the general min-gap scan over
pairs, which is not implemented. The other two star rules do NOT add a
family of differences to enumerate, and this is worth stating exactly.
`star-head` requires only a body derivation `v₁ >ᵍ v₂` and puts NO
condition on the tails, so `v₁ ∷ v₂ ∷ [] >ᵍ v₂ ∷ v₁ ∷ []` — a gap-`0`
pair (`lift-swap`, MinGap §3, published by `mgpZ?`): a star whose BODY
has a related pair is settled at `0`, and so is any `●` over it
(`mgap-●-bodypair`). When the body has NO related pair, the star
inversion `★-min-bound` says every star derivation is a `star-tail`
spine of equal heads ending in `star-cons-nil` — so its difference IS
a forest weight, and the walked set is the whole difference set of the
star: at a bounded right side the scan is EXHAUSTIVE. What is left at
a star left is therefore only the POSITIVE value after a refutation;
a left factor that is not built over a star has no length set to walk
at all.

## 7. Machine checks

`b3` is a single-tree (derivation-free, DNP-free) three-letter
sequence; every cross minimum below is realized against a star body or
refuted by the disjoint ranges. Locations 170–206, 220–228 and
232–250 are fresh labels.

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
--   fails), no ordered child — all three families are EMPTY, but the
--   RIGHT verdict is never published at a `+` node (the RL pair makes
--   the node families provably non-empty), so the answer is the
--   don't-know `nothing`. This is NOT the exact no-verdict of §6/§3.
KnownM-sum₄ : KnownM? ( ( $ 'b' ` 178 ) + b2b ` 179 ) ≡ nothing
KnownM-sum₄ = refl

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
  readbacks §7;
* `●-goD` + `uniq?` (MinGap): the DGP side of `●` over a
  derivation-free LEFT is COMPUTED — both hypotheses of `dgp-●ʳ`
  (`¬ RP l` from the complete `rp?`, and `Uniq l` from `uniq?`, decided
  structurally: yes exactly at ε, letters and `●` of unique factors)
  are data, so no hand-written uniqueness proof is needed any more;
  §7 reads `dgapSC (b2b ● b2b★) = 2` and the published EMPTY verdict
  at `b2b ● c`;
* `sfM-go`/`sfD-go`: `●` whose left factor HAS a related pair falls
  back to the exact finite search whenever the node is star-free
  (`mgapSC (mb2 ● b3) = 1`, §7 — `mb2` has the `choice-lr` derivation,
  so the node's only ordered pairs are the 5/4-letter trees).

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
  `win-★-pmp`). A `Sem-side` `nothing` now only occurs where the body's
  own side is itself a union, or the body has no positive value. As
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
  `dist-ub`; crosses by the full union scan), and the `minTree`-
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
  settled at 0 by the zero rules (`mgap-●-bodypair`). What
  remains of item 1(b) at a star left is only the POSITIVE minimum
  after a refutation: the other two star rules add nothing to
  enumerate. A body WITH a related pair gives the star a gap-0 pair
  through `star-head`, whose tails are unconstrained (`lift-swap`,
  `mgap-●-bodypair`), so the node is settled at 0 before the scan; with
  a body that has NO related pair the star inversion `★-min-bound`
  makes the walked set the star's WHOLE difference set. Outside the
  star case what remains is a left factor not built over a star, where
  no length set describes the pair set.
* the headline `Dec (Iso r)` — the plumbing is in place (`KnownM?`/
  `KnownD?` are the remaining child inputs of `sp-●-goM`/`lp-●-dgp`,
  and `dec-Iso`/`dec-Iso★` close the star-free and star-root nodes),
  blocked on the two items above.
