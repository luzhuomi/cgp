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
  `KnownM-go`/`KnownD-go`, the residual tests `sp-●-resid-go`/`lp-●-resid-go`,
  the certificate construction `ᵍ→ᵖ`/`ᵖ→ᵍ`, and the row machinery
  `●-Row★`/`Row★-core`/`Row★-core-all`;
* THIS module — the decision layer that consumes them, and it is TOTAL
  throughout: the two LEGS
  `short?`/`long?` — each pair question assembled with NO
  `Maybe` at the instantiated status oracles (`knownM?`, `knownD?`) — and
  THE HEADLINE AS A TOTAL DECISION: `dec-Iso : ( r : RE ) → Dec (Iso r)`;
* `cgp.robust.greedyposix.test.IsoDecProbe` — the machine checks: verdict
  probes, `¬ Iso` counterexamples, and the picture sweeps.

NAMING, and why no `Maybe` reaches a consumer here. A `?` suffix in this
repository means a DECIDABLE result — `Dec`, or a sum of verdicts like
`KGap`/`KLong` — never `Maybe`; `short?`, `long?`, `dec-Iso`, `dec-MGP`
and the two status oracles `knownM?`/`knownD?` follow it. The engines
these wrap are named `-go` (`KnownM-go`, `KnownD-go`, SumCompose §4):
their `Maybe` is the OBSERVABLE shape of a rule chain — §7 reads
`nothing` as "the chain stopped AT THIS NODE", a question a `Dec` cannot
ask. The refutation lemmas (`KnownM-known`, `KnownD-known`) close that
`Maybe` BEFORE a value is read, so no `Maybe` pattern survives below.

(148) WHAT THIS MODULE NO LONGER HAS. The `Maybe`-valued partial tests
`dec-Short?`/`dec-Long?` and their composition `dec-Iso?` are GONE, and
with them the whole subgraph that existed only to reason about them: the
per-clause decline lemmas `dec-Short?{+,●,★}-ok`/`dec-Long?{+-ok,
●-total,★-ok}`, the fuel probe bound `minDnp?-rec`, and the BRIDGE
`dec-Short?-known`/`dec-Long?-total`/`dec-Iso?-known` that stated the
headline's gap as ONE hypothesis. Nothing here is partial any more, so
there is no decline left to refute: `short?`/`long?` answer at
every regex by construction, and `dec-Iso` is `Dec (Iso r)`. The two
refutations that the LEGS themselves consume stay — `sp-●-resid-go-known`
(an unknown left status is the only way its residual test declines) and
`lp-●-go-¬LP`/`lp-●-resid-go-¬LP` (the same for the long leg, using the
left child's own `no` witness) — they are what makes the legs total.

The import direction is one-way: `Iso → SumDriver → (everything the
engine needs)`. `SumDriver` no longer imports this module. The base
`SumCompose` is imported DIRECTLY here (the same base `SumDriver`
re-exports publicly), so the `SumDriver` import is a narrow `using`
list: only the names this layer actually consumes.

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

import cgp.robust.greedyposix.SumCompose as SumCompose
open SumCompose

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound using ( bounds; sp-★-←nrp; lp-★-←dnp )


import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( dnp-go
        ; sp-+←ˡ; sp-+←ʳ; sp-+←×
        ; lp-+←ˡ; lp-+←ʳ; lp-+←×
        ; crossShort?
        ; sp-●-←resid; lp-●-←resid
        ; sp-●-←ˡ; sp-●-←ʳ; lp-●-←ˡ; lp-●-←ʳ
        ; sp-★-←ˡ; lp-★-←ˡ; no-RP-ε; no-RP-$ )

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using ( DGP; MGP; ¬nrp; ¬dnp; residLP-●-go; residLP-●-go-ok )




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
  using ( KnownD-known; KnownM-known-sf
        ; Row★-core-all; ●-row★-reduce
        ; sp-●-resid-go; lp-●-resid-go; lp-●-go
        ; sp-+-no; sp-●-no; sp-★-no
        ; lp-+-no; lp-●-no; lp-★-no
        ; just≢nothing; ¬<-refl-ℕ; ᵍ→ᵖ; ᵖ→ᵍ)

-- The `Maybe` LAYER, ELIMINATED: a value whose DECLINE is refuted. The
--   `nothing` branch is that refutation, so no `Maybe` pattern survives
--   in the two definitions below.
-- Used by: KnownM-known, knownM? (this module).
from-just : {A : Set} → ( d : Maybe A ) → ( ( d ≡ nothing ) → ⊥ ) → A
from-just (just x) ¬n = x
from-just nothing ¬n = ⊥-elim (¬n refl)

-- THE M-STATUS DRIVER, INSTANCED. `KnownM-known-sf` is the structural
--   driver (ε/$ by the dispatch's absurd patterns, `+` by the closed
--   `+-row`, `●` by `KnownM-go-sf` at a star-free node and by its row
--   hypothesis at a star-containing one, `★` by `★-knownM`); the row
--   hypothesis is `●-Row★`, and the (124) shape dispatch PROVES it
--   (`●-row★-reduce Row★-core-all`). So this is the un-star-restricted
--   totality the TOTALITY-M note describes: `KnownM-go` NEVER declines.
-- Used by: knownM?, short? (this module).
KnownM-known : ( r : RE ) → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-known = KnownM-known-sf (●-row★-reduce Row★-core-all)

-- THE M-STATUS ORACLE, DECIDED AT EVERY REGEX (`?` = decidable result,
--   see NAMING above): the record the decision reads, with no `Maybe`
--   around it. This is the fact the retired `mgpZ-go2` stub (the (144)
--   name, retired by (149)) was asking for, stated at the level where the
--   composition theses live.
-- Used by: dec-MGP, short? (this module).
knownM? : ( r : RE ) → KGap r
knownM? r = from-just (KnownM-go r) (KnownM-known r)

-- THE D-STATUS AS A VALUE — and here NO row is needed: `KnownD-known`
--   closes every regex OUTRIGHT (the D chain is one shared numeric
--   chain, `●-tail-pair`/`●-tail-noR`, `SumDriver` §3).
-- Used by: long? (this module).
knownD? : ( r : RE ) → KLong r
knownD? r = from-just (KnownD-go r) (KnownD-known r)

-- `MGP r` DECIDED AT EVERY REGEX: the status publishes the record
--   (`inj₁`), and `¬ NRP r` refutes it outright — no pair, no minimum.
-- Used by: the `mgpD-*` probes of `test.IsoDecProbe`.
dec-MGP : ( r : RE ) → Dec ( MGP r )
dec-MGP r with knownM? r
... | inj₁ mgp = yes mgp
... | inj₂ ¬np = no ( λ { ( p , _ ) → ¬np p } )

-- The SHORT leg's ONLY gate on the M-oracle. The test it runs after
--   the record is TOTAL — `resid-●?` returns a `Dec`, not a `Maybe`
--   (MinGap §5: an unbounded right gives the witness, a bounded one the
--   complete scan) — so a `nothing` out of the leg says exactly one
--   thing: the left factor's status is unknown.
-- Used by: the `●` clause of the SHORT LEG below (its residual test
--   is read through `from-just`).
sp-●-resid-go-known : ∀ { l s : RE }
  → ( km : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( e : sp-●-resid-go {l} {s} ≡ nothing ) → ⊥
sp-●-resid-go-known {l} {s} km e with KnownM-go l
... | just (inj₁ mgp)  = just≢nothing e
... | just (inj₂ ¬nrp) = just≢nothing e
... | nothing          = km refl


shortResid●? : ( l s : RE ) →  Dec (Descend.ShortResid● l s)
shortResid●? l s =   from-just (sp-●-resid-go {l} {s}) (sp-●-resid-go-known {l} {s} (KnownM-known l)) 


-- THE SHORT LEG WITH NO `Maybe` LAYER. It sits HERE because it consumes
--   the refutation above. THE SHORT LEG, TOTAL: the same recursion as the
--   oracle: the `★` clause reads `knownM? m` — an `inj₁` record publishes
--   the star witness outright (its pair IS the fuel), an `inj₂` status
--   REDUCES the question to the body, which is the normal form's fuel
--   clause, so the body's own answer decides it — and the `●` clause's
--   residual test is `sp-●-resid-go` through `from-just`, its decline
--   being exactly an unknown left status, impossible at `KnownM-known`.
--   NO `nothing` arm and no `⊥-elim` anywhere: the verdict is CONSTRUCTED,
--   never read through a don't-know.
-- Used by: `dec-Iso` (this module); `test.IsoDecProbe` measures the
--   headline it builds.
short? : ( r : RE ) → Dec ( ShortPair r )
short? ε = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-ε u v dᵍ)
short? ( $ c ` loc )
  = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-$ u v dᵍ)
short? ( l + s ` loc ) with short? l | short? s | crossShort? {l} {s}
... | yes w | _ | _ = yes (sp-+←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (sp-+←ʳ {l} {s} {loc} w)
... | _ | _ | yes cx = yes (sp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (sp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
short? ( l ● s ` loc ) with short? l | short? s
      -- | from-just (sp-●-resid-go {l} {s}) (sp-●-resid-go-known {l} {s} (KnownM-known l))
      | shortResid●? l s 
... | yes w | _ | _ = yes (sp-●-←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (sp-●-←ʳ {l} {s} {loc} w)
... | _ | _ | yes ts = yes (sp-●-←resid {l} {s} {loc} ts)
... | no ¬l | no ¬s | no ¬ts = no (sp-●-no ¬l ¬s ¬ts)
short? ( m * nε ` loc ) with short? m | knownM? m
... | _ | inj₁ mgp = yes (sp-★-←nrp {m} {nε} {loc} (proj₁ mgp))
... | yes w | inj₂ ¬np = yes (sp-★-←ˡ {m} {nε} {loc} w)
... | no ¬m | inj₂ ¬np = no (sp-★-no {m} {nε} {loc} ¬m ¬np)

-- ===== THE LONG LEG: IT HAS NO GATE ==================================

-- A CORRECTION THE MACHINE MADE. The first version of this subsection
--   NAMED A SECOND HYPOTHESIS here — `LP-Row`, "at a star-containing
--   left the LP clause never declines" — and stated the headline as
--   total under it. THAT HYPOTHESIS IS FALSE: §7 (31) forces
--   `lp-●-resid-go` to answer the DON'T-KNOW at six star-containing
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
-- Used by: lp-●-resid-go-¬LP.
lp-●-go-¬LP : ∀ { l s : RE } → ( ¬l : ¬ LongPair l ) → ( dgp : DGP l )
  → ( e : lp-●-go {l} {s} dgp ≡ nothing ) → ⊥
lp-●-go-¬LP {l} {s} ¬l dgp e with residLP-●-go {l} {s} dgp (bounds s) in rl
... | just d  = just≢nothing e
... | nothing = residLP-●-go-ok dgp ¬l (bounds s) rl

-- Used by: the `●` clause of the LONG LEG below.
lp-●-resid-go-¬LP : ∀ { l s : RE } → ( ¬l : ¬ LongPair l )
  → ( e : lp-●-resid-go {l} {s} ≡ nothing ) → ⊥
lp-●-resid-go-¬LP {l} {s} ¬l e with KnownD-go l in kdeq
... | just (inj₂ ¬dnp) = just≢nothing e
... | nothing          = KnownD-known l kdeq
... | just (inj₁ dgp) with lp-●-go {l} {s} dgp in go
...   | just d  = just≢nothing e
...   | nothing = lp-●-go-¬LP ¬l dgp go


¬Long-l→longResid●? : ( l s : RE ) →  ( ¬l : ¬ LongPair l ) → Dec (Descend.LongResid● l s)
¬Long-l→longResid●? l s ¬l =  from-just (lp-●-resid-go {l} {s}) (lp-●-resid-go-¬LP {l} {s} ¬l)

-- THE LONG LEG WITH NO `Maybe` LAYER — and it needs a HYPOTHESIS the
--   short leg did not, which is why it sits HERE, at the refutation it
--   consumes. `knownD?` is TOTAL with no row at all (`KnownD-known`), so
--   the `★` clause reduces exactly as the short one does: an `inj₁`
--   D-record IS the fuel (the min-diff probe only ever serves `proj₁` of
--   it), an
--   `inj₂ ¬dnp` status settles the node through the body. The `●`
--   clause is the asymmetric one: `lp-●-resid-go` CAN decline at a
--   star-containing left whose minimal pair lacks the residual's shape
--   — the (31) stall — and the refutation `lp-●-resid-go-¬LP` asks for
--   the LEFT CHILD'S OWN `no` witness. That witness is in scope precisely
--   in the branch where the residual is consulted (the clause's own
--   `no ¬l` pattern), so the clause
--   branches on the left child FIRST and the test is read through
--   `from-just` under it. NO `nothing` arm, no `⊥-elim`; the partial
--   NO `Maybe`-valued partial test is involved: this IS the leg.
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
... | yes w | _ | _ = yes (lp-+←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (lp-+←ʳ {l} {s} {loc} w)
... | _ | _ | yes cx = yes (lp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (lp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
long? ( l ● s ` loc ) with long? l
... | yes w = yes (lp-●-←ˡ {l} {s} {loc} w)
... | no ¬l with long? s
        -- | from-just (lp-●-resid-go {l} {s}) (lp-●-resid-go-¬LP {l} {s} ¬l)
        | ¬Long-l→longResid●? l s ¬l 
...   | yes w | _ = yes (lp-●-←ʳ {l} {s} {loc} w)
...   | _ | yes tl = yes (lp-●-←resid {l} {s} {loc} tl)
...   | no ¬s | no ¬tl = no (lp-●-no ¬l ¬s ¬tl)
long? ( m * nε ` loc ) with knownD? m | long? m
... | inj₁ dgp | _ = yes (lp-★-←dnp {m} {nε} {loc} (proj₁ dgp))
... | inj₂ ¬dnp | yes w = yes (lp-★-←ˡ {m} {nε} {loc} w)
... | inj₂ ¬dnp | no ¬m = no (lp-★-no {m} {nε} {loc} ¬m ¬dnp)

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
dec-Iso : ( r : RE ) → Dec ( Iso r )
dec-Iso r with short? r | long? r
...   | no ¬sp | no ¬lp
      = yes (iso (λ u → λ v → ( ᵍ→ᵖ ¬sp , ᵖ→ᵍ ¬lp )))
...   | yes w | _ = no (noniso₁→¬iso (short→noniso₁ w))
...   | _ | yes w = no (noniso₂→¬iso (long→noniso₂ w))


```
