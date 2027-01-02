# IsoCheck: the DECISION procedure for the static criterion

(127) REORGANIZATION: this module now hosts the whole `Dec (Iso r)`
layer, moved verbatim from `cgp.robust.greedyposix.SumDriver` §6.5.
The layout:

* `cgp.robust.greedyposix.Iso` — the predicate `Iso` itself (it
  moved there, next to `ShortPair`/`LongPair`, the pair witnesses that
  decide it) and the four meta-facts (`nonisoᵢ→¬iso`, `short→noniso₁`,
  `long→noniso₂`); this module RE-EXPORTS those names, so every old
  `IsoMod` import still works;
* `cgp.robust.greedyposix.SumDriver` — the ENGINE: the oracles
  `KnownM-go`/`KnownD-go`, the residual test `lp-●-go`,
  the certificate construction `ᵍ→ᵖ`/`ᵖ→ᵍ`, and the row machinery
  `●-Row★`/`Row★-core`/`Row★-core-all`;
* THIS module — the decision layer that consumes them, and it is TOTAL
  throughout: the two LEGS
  `short?`/`long?` — each pair question assembled with NO
  `Maybe` at the decision oracles (`mgp?`, `dgp?`) — and
  THE HEADLINE AS A TOTAL DECISION: `dec-Iso : ( r : RE ) → Dec (Iso r)`;
* `cgp.robust.greedyposix.test.IsoDecProbe` — the machine checks: verdict
  probes, `¬ Iso` counterexamples, and the picture sweeps.

NAMING, and why no `Maybe` reaches a consumer here. A `?` suffix in this
repository means a DECIDABLE result — `Dec`, or a sum of verdicts like
`KGap`/`KLong` — never `Maybe`; `short?`, `long?`, `dec-Iso`, and
SumDriver's `mgp?`/`dgp?` follow it. The engines
these wrap are named `-go` (`KnownM-go`, `KnownD-go`, SumDriver §4):
their `Maybe` is the OBSERVABLE shape of a rule chain — §7 reads
`nothing` as "the chain stopped AT THIS NODE", a question a `Dec` cannot
ask. The totality lemmas (`KnownM-known`, `KnownD-known`) support the
conversion lemmas below, so no `Maybe` pattern survives in the legs.

(148) WHAT THIS MODULE NO LONGER HAS. The `Maybe`-valued partial tests
`dec-Short?`/`dec-Long?` and their composition `dec-Iso?` are GONE, and
with them the whole subgraph that existed only to reason about them: the
per-clause decline lemmas `dec-Short?{+,●,★}-ok`/`dec-Long?{+-ok,
●-total,★-ok}`, the fuel probe bound `minDnp?-rec`, and the BRIDGE
`dec-Short?-known`/`dec-Long?-total`/`dec-Iso?-known` that stated the
headline's gap as ONE hypothesis. Nothing here is partial any more, so
there is no decline left to refute: `short?`/`long?` answer at
every regex by construction, and `dec-Iso` is `Dec (Iso r)`. The conversion
lemmas `nrp→mgp` and `dnp→dgp` supply the negative evidence needed by the
legs, and `lp-●-go-¬LP` handles the long residual stall.

The import direction is one-way: `Iso → SumDriver → (everything the
engine needs)`. `SumDriver` no longer imports this module. The combined
composition/engine module is imported directly here.

```agda

{-# OPTIONS --rewriting  #-}
module cgp.robust.greedyposix.IsoCheck where

import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso public
  using ( Iso; iso; tri; ShortPair; LongPair
        ; short→noniso₁; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound using ( bounds )


import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( dnp?; sp-★-←nrp; lp-★-←dnp
        ; sp-+←ˡ; sp-+←ʳ; sp-+←×
        ; lp-+←ˡ; lp-+←ʳ; lp-+←×
        ; crossShort?
        ; sp-●-←resid; lp-●-←resid
        ; sp-●-←ˡ; sp-●-←ʳ; lp-●-←ˡ; lp-●-←ʳ
        ; sp-★-←ˡ; lp-★-←ˡ; no-RP-ε; no-RP-$ )

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using ( DNP; NRP; DGP; MGP; ¬nrp; ¬dnp; resid-●?; residLP-●-go; residLP-●-go-ok )




import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using (List; length; []; _∷_)

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Nat as Nat
open Nat using (ℕ; _<_; _+_; suc; zero; z≤n; s≤s; _∸_)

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
        ; *-monoʳ-≤; *-comm; ∸-monoˡ-<
        ; m≤m⊔n; m≤n⊔m; ⊔-lub; +-∸-assoc )

import Data.Sum as Sum
open Sum using (_⊎_; inj₁; inj₂)

import Data.Product as Product
open Product using ( _×_; _,_; proj₁; proj₂; Σ-syntax)

import Relation.Nullary as Nullary
open Nullary using (¬_; Dec; yes; no)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Data.Empty as Empty
open Empty using (⊥; ⊥-elim)

import Data.Unit as Unit

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver

-- Purpose: every DNP witness yields a minimal DGP record. The total
--   D-status decision's negative arm is exactly ¬ DNP, so that branch is
--   contradictory.
dnp→dgp : ∀ { r : RE } → DNP r → DGP r
dnp→dgp {r} d with KnownD r
... | inj₁ g = g
... | inj₂ ¬dnp = ⊥-elim (¬dnp d)


-- Purpose: every NRP witness yields a minimal MGP record. The total M-status
--   decision's negative arm is exactly ¬ NRP, so that branch is contradictory.
nrp→mgp : ∀ { r : RE } → NRP r → MGP r
nrp→mgp {r} n with KnownM r
... | inj₁ g = g
... | inj₂ ¬nrp = ⊥-elim (¬nrp n)


-- Purpose: decide the short residual using the total MGP decision.
shortResid●? : ( l s : RE ) → Dec (Descend.ShortResid● l s)
shortResid●? l s with mgp? l
... | yes mgp = resid-●? {l = l} {s = s} mgp (bounds s)
... | no ¬mgp =
  no (λ ts → ¬mgp (nrp→mgp (shortResid→nrp {l = l} {s = s} ts)))


-- THE SHORT LEG WITH NO `Maybe` LAYER. The `★` clause reads `mgp? m`:
--   a `yes` record publishes the star witness outright, while a `no` result
--   is converted to `¬ NRP m` via `nrp→mgp` for the normal-form negative
--   case. The `●` clause uses `shortResid●?`, which now decides the residual
--   directly from `mgp? l`; no `Maybe` layer remains.
-- Used by: `dec-Iso` (this module); `test.IsoDecProbe` measures the
--   headline it builds.
short? : ( r : RE ) → Dec ( ShortPair r )
short? ε = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-ε u v dᵍ)
short? ( $ c ` loc )
  = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-$ u v dᵍ)
short? ( l + s ` loc ) with short? l | short? s | crossShort? {l} {s}
... | yes w | _     | _ = yes (sp-+←ˡ {l} {s} {loc} w)
... | no ¬l | yes w | _ = yes (sp-+←ʳ {l} {s} {loc} w)
... | no ¬l | no ¬s | yes cx = yes (sp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (sp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
short? ( l ● s ` loc ) with short? l | short? s
      | shortResid●? l s 
... | yes w | _ | _ = yes (sp-●-←ˡ {l} {s} {loc} w)
... | no ¬l | yes w | _ = yes (sp-●-←ʳ {l} {s} {loc} w)
... | no ¬l | no ¬s | yes ts = yes (sp-●-←resid {l} {s} {loc} ts)
... | no ¬l | no ¬s | no ¬ts = no (sp-●-no ¬l ¬s ¬ts)
short? ( m * nε ` loc ) with short? m | mgp? m
... | _ | yes mgp = yes (sp-★-←nrp {m} {nε} {loc} (proj₁ mgp))
... | yes w | no ¬mgp = yes (sp-★-←ˡ {m} {nε} {loc} w)
... | no ¬m | no ¬mgp =
  no (sp-★-no {m} {nε} {loc} ¬m (λ n → ¬mgp (nrp→mgp n)))

-- ===== THE LONG LEG: IT HAS NO GATE ==================================

-- A CORRECTION THE MACHINE MADE. The first version of this subsection
--   NAMED A SECOND HYPOTHESIS here — `LP-Row`, "at a star-containing
--   left the LP clause never declines" — and stated the headline as
--   total under it. THAT HYPOTHESIS IS FALSE: §7 (31) forces
--   `lp-●-go` to answer the DON'T-KNOW at six star-containing
--   lefts. What had the direction backwards is the stall itself. The
--   exact dual test declines exactly when the record's minimal pair is
--   LONGER (|v₁| < |u₁|) — and a DNP pair of that shape IS a
--   `LongPair` of the left factor: MinGap `residLP-●-go-ok` shows the
--   decline can happen ONLY at a left that HAS such a pair (its proof
--   builds `u₁ , v₁ , ¬d , gt` in the branch the decline forces). The
--   driver consults the clause
--   only in the branch where the LEFT FACTOR HAS ALREADY ANSWERED `no`
--   for `LongPair`, and that answer excludes the shape. So the long leg
--   is TOTAL, with no hypothesis and no star-free proviso. (The FIT
--   record `residLP-fit?` is what the ENGINE runs at a star-free left;
--   the totality argument does not need it, and `residLP-●-go`'s own
--   stall is unchanged.)
-- Used by: lp-●-resid?.

lp-●-go-¬LP : ∀ { l s : RE } → ( ¬l : ¬ LongPair l ) → ( dgp : DGP l )
  → ( e : lp-●-go {l} {s} dgp ≡ nothing ) → ⊥
lp-●-go-¬LP {l} {s} ¬l dgp e with residLP-●-go {l} {s} dgp (bounds s) in rl
... | just d  = just≢nothing e
... | nothing = residLP-●-go-ok dgp ¬l (bounds s) rl


-- TOTAL residual decision under the left's own NO witness. `dgp?` supplies
-- the DGP decision; its negative branch is converted to ¬ DNP via
-- `dnp→dgp`, and `lp-●-go-¬LP` closes the stall.
lp-●-resid? : ∀ { l s : RE } → ( ¬l : ¬ LongPair l )
  → Dec (Descend.LongResid● l s)
lp-●-resid? {l} {s} ¬l with dgp? l
... | no ¬dgp = no (λ tl → ¬dgp (dnp→dgp (longResid→dnp tl)))
... | yes dgp with lp-●-go {l} {s} dgp in go
...   | just d = d
...   | nothing = ⊥-elim (lp-●-go-¬LP ¬l dgp go)


-- THE LONG LEG WITH NO `Maybe` LAYER. The `★` clause reads `dgp? m`;
--   its negative branch is converted to ¬ DNP m via `dnp→dgp`. The `●`
--   clause uses `lp-●-resid?`, which now consumes `dgp?` directly. The
--   residual refutation `lp-●-go-¬LP` still closes the star-containing
--   left stall using the left child's own `no ¬l` witness.
-- Used by: the `lp2-agree-*` readings of `test.IsoDecProbe`.
long? : ( r : RE ) → Dec ( LongPair r )
long? ε = no (λ ( u , ( v , ( ¬d , h ) ) ) → ¬LP-ε u v h)
  where
  ¬LP-ε : ( u v : U ε ) → length (proj₁ (flat {ε} v)) Nat.< length (proj₁ (flat {ε} u)) → ⊥
  ¬LP-ε EmptyU EmptyU h = ⊥-elim (¬<-refl-ℕ h)
long? ( $ c ` loc ) = no (λ ( u , ( v , ( ¬d , h ) ) ) → ¬LP-$ u v h)
  where
  ¬LP-$ : ( u v : U ( $ c ` loc ) )
    → length (proj₁ (flat { $ c ` loc } v))
      Nat.< length (proj₁ (flat { $ c ` loc } u)) → ⊥
  ¬LP-$ (LetterU c) (LetterU .c) h = ⊥-elim (¬<-refl-ℕ h)
long? ( l + s ` loc ) with long? l | long? s | crossShort? {l} {s}
... | yes w | _     | _      = yes (lp-+←ˡ {l} {s} {loc} w)
... | no ¬l | yes w | _      = yes (lp-+←ʳ {l} {s} {loc} w)
... | no ¬l | no ¬s | yes cx = yes (lp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (lp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
long? ( l ● s ` loc ) with long? l
... | yes w = yes (lp-●-←ˡ {l} {s} {loc} w)
... | no ¬l with long? s | lp-●-resid? {l} {s} ¬l
...              | yes w | _      = yes (lp-●-←ʳ {l} {s} {loc} w)
...              | no ¬s | yes tl = yes (lp-●-←resid {l} {s} {loc} tl)
...              | no ¬s | no ¬tl = no (lp-●-no ¬l ¬s ¬tl)
long? ( m * nε ` loc ) with dgp? m | long? m
... | yes dgp  | _     = yes (lp-★-←dnp {m} {nε} {loc} (proj₁ dgp))
... | no ¬dgp | yes w = yes (lp-★-←ˡ {m} {nε} {loc} w)
... | no ¬dgp | no ¬m =
  no (lp-★-no {m} {nε} {loc} ¬m (λ d → ¬dgp (dnp→dgp d)))

-- (124) THE HEADLINE AS A DECISION PROCEDURE: TOTAL by construction.
--   Its one open hypothesis used to be `●-Row★`, discharged by the
--   reduce of the class-level residual `Row★-core-all`, whose dispatch
--   terminates on every tree; since (148) the legs it combines are
--   themselves total, so no hypothesis is stated here at all.
--   (145): the headline is
--   assembled from the two NO-`Maybe` LEGS `short?`/`long?`
--   — NO `Maybe` and NO `nothing` branch anywhere in its assembly —
--   clause for clause the shape of `greedylne.IsoCheck.dec-Iso`.
--   COMPUTATION, NOT
--   PROOF-TREE: on any concrete input the answer is a `yes`/`no` value —
--   the two legs evaluate at the node, the
--   induction never unfolds.
iso? : ( r : RE ) → Dec ( Iso r )
iso? r with short? r | long? r
...   | no ¬sp | no ¬lp  = yes (iso (λ u → λ v → ( ᵍ→ᵖ ¬sp , ᵖ→ᵍ ¬lp )))
...   | yes w  | _       = no (noniso₁→¬iso (short→noniso₁ w))
...   | no ¬sp | yes w   = no (noniso₂→¬iso (long→noniso₂ w))


```
