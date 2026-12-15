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
  `KnownM?`/`KnownD?`, the residual tests `sp-●-resid?`/`lp-●-resid?`,
  the certificate construction `ᵍ→ᵖ`/`ᵖ→ᵍ`, and the row machinery
  `●-Row★`/`Row★-core`/`Row★-core-all`;
* THIS module — the decision layer that consumes them: the pair tests
  `dec-Short?`/`dec-Long?`, the headline `dec-Iso?`, the BRIDGE that
  refutes its only decline (`dec-Short?-known`, `dec-Long?-total`,
   `dec-Iso?-known`), the star-free case (`dec-*-sf`), the TOTAL PAIR
   DECISIONS `dec-Short`/`dec-Long` that absorb the refutation, and
   THE HEADLINE AS A TOTAL DECISION: `dec-Iso : ( r : RE ) → Dec (Iso r)`;
* `cgp.robust.greedyposix.test.IsoDecProbe` — the machine checks: verdict
  probes, `¬ Iso` counterexamples, and the picture sweeps.

The import direction is one-way: `Iso → SumDriver → (everything the
engine needs)`. `SumDriver` no longer imports this module. The base
`SumCompose` is imported DIRECTLY here (the same base `SumDriver`
re-exports publicly), so the `SumDriver` import is a narrow `using`
list: only the names this layer actually consumes.

```agda

{-# OPTIONS --rewriting  #-}
module cgp.robust.greedyposix.IsoCheck where

import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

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

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( dnp?; nrp?
        ; sp-+←ˡ; sp-+←ʳ; sp-+←×
        ; lp-+←ˡ; lp-+←ʳ; lp-+←×
        ; crossShort?
        ; sp-●-←top; lp-●-←top
        ; sp-●-←ˡ; sp-●-←ʳ; lp-●-←ˡ; lp-●-←ʳ
        ; sp-★-←ˡ; lp-★-←ˡ; no-RP-ε; no-RP-$ )

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap using ( DGP; MGP; ¬nrp; ¬dnp; residLP-●?; residLP-●?-ok )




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
  using ( KnownD-known; KnownM?-sf; KnownM-known-sf
        ; ●-Row★; Row★-core-all; ●-row★-reduce
        ; sp-●-resid?; lp-●-resid?; lp-●-go; minDnp?
        ; sp-+-no; sp-●-no; sp-★-no
        ; lp-+-no; lp-●-no; lp-★-no
        ; just≢nothing; ¬<-refl-ℕ; ᵍ→ᵖ; ᵖ→ᵍ)

-- Purpose: the SHORT half of the headline: a partial decision of the
--   counterexample normal form. COMPLETE at ε and at a letter (no
--   related pair), at `+` whenever both children are (the exact
--   decomposition + `crossShort?`), at `★` whenever the body is
--   decided and its fuel STATUS is known (the normal form carries the
--   fuel), and at `●` whenever the children are decided and the
--   residual is (the min-gap status of the left, or a witness from the
--   fueled leg). The `yes` sides need no completeness: every branch
--   constructs its witness.
-- Used by: dec-Iso?, dec-Short, SumTests §7.
dec-Short? : ( r : RE ) → Maybe ( Dec ( ShortPair r ) )
dec-Short? ε = just (no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-ε u v dᵍ))
dec-Short? ( $ c ` loc )
  = just (no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-$ u v dᵍ))
dec-Short? ( l + s ` loc ) with dec-Short? l | dec-Short? s | crossShort? {l} {s}
... | just (yes w) | _ | _ = just (yes (sp-+←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (sp-+←ʳ {l} {s} {loc} w))
... | _ | _ | yes cx = just (yes (sp-+←× {l} {s} {loc} cx))
... | just (no ¬l) | just (no ¬s) | no ¬cx = just (no (sp-+-no {l} {s} {loc} ¬l ¬s ¬cx))
... | _ | _ | _ = nothing
dec-Short? ( l ● s ` loc ) with dec-Short? l | dec-Short? s | sp-●-resid? {l} {s}
... | just (yes w) | _ | _ = just (yes (sp-●-←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (sp-●-←ʳ {l} {s} {loc} w))
... | _ | _ | just (yes ts) = just (yes (sp-●-←top {l} {s} {loc} ts))
... | just (no ¬l) | just (no ¬s) | just (no ¬ts) = just (no (sp-●-no ¬l ¬s ¬ts))
... | _ | _ | _ = nothing
dec-Short? ( m * nε ` loc ) with dec-Short? m | KnownM? m | nrp? m
... | just (yes w) | _ | _ = just (yes (sp-★-←ˡ {m} {nε} {loc} w))
... | _ | just (inj₁ mgp) | _ = just (yes (sp-★-←nrp {m} {nε} {loc} (proj₁ mgp)))
... | _ | _ | just n = just (yes (sp-★-←nrp {m} {nε} {loc} n))
... | just (no ¬m) | just (inj₂ ¬nrp) | _ = just (no (sp-★-no {m} {nε} {loc} ¬m ¬nrp))
... | _ | _ | _ = nothing


-- The `Maybe` LAYER, ELIMINATED: a value whose DECLINE is refuted. The
--   `nothing` branch is that refutation, so no `Maybe` pattern survives
--   in the two definitions below.
-- Used by: KnownM-known, knownM (this module).
from-just : {A : Set} → ( d : Maybe A ) → ( ( d ≡ nothing ) → ⊥ ) → A
from-just (just x) ¬n = x
from-just nothing ¬n = ⊥-elim (¬n refl)

-- THE M-STATUS DRIVER, INSTANCED. `KnownM-known-sf` is the structural
--   driver (ε/$ by the dispatch's absurd patterns, `+` by the closed
--   `+-row`, `●` by `KnownM?-sf` at a star-free node and by its row
--   hypothesis at a star-containing one, `★` by `★-knownM`); the row
--   hypothesis is `●-Row★`, and the (124) shape dispatch PROVES it
--   (`●-row★-reduce Row★-core-all`). So this is the un-star-restricted
--   totality the TOTALITY-M note describes: `KnownM?` NEVER declines.
-- Used by: knownM, dec-Short?2 (this module).
KnownM-known : ( r : RE ) → ( e : KnownM? r ≡ nothing ) → ⊥
KnownM-known = KnownM-known-sf (●-row★-reduce Row★-core-all)

-- THE STATUS ORACLE AS A VALUE: the record the decision reads, with no
--   `Maybe` around it. This is the fact the retired `mgpZ?2` stub was
--   asking for, stated at the level where the composition theses live.
-- Used by: dec-MGP, dec-Short?2 (this module).
knownM : ( r : RE ) → KGap r
knownM r = from-just (KnownM? r) (KnownM-known r)

-- THE D-STATUS AS A VALUE — and here NO row is needed: `KnownD-known`
--   closes every regex OUTRIGHT (the D chain is one shared numeric
--   chain, `●-tail-pair`/`●-tail-noR`, `SumDriver` §3).
-- Used by: dec-Long?2 (this module).
knownD : ( r : RE ) → KLong r
knownD r = from-just (KnownD? r) (KnownD-known r)

-- `MGP r` DECIDED AT EVERY REGEX: the status publishes the record
--   (`inj₁`), and `¬ NRP r` refutes it outright — no pair, no minimum.
-- Used by: the `mgpD-*` probes of `test.IsoDecProbe`.
dec-MGP : ( r : RE ) → Dec ( MGP r )
dec-MGP r with knownM r
... | inj₁ mgp = yes mgp
... | inj₂ ¬np = no ( λ { ( p , _ ) → ¬np p } )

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
-- Used by: dec-Iso?, dec-Long, SumTests §7.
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
... | just (yes w) | _ | _ = just (yes (lp-+←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (lp-+←ʳ {l} {s} {loc} w))
... | _ | _ | yes cx = just (yes (lp-+←× {l} {s} {loc} cx))
... | just (no ¬l) | just (no ¬s) | no ¬cx = just (no (lp-+-no {l} {s} {loc} ¬l ¬s ¬cx))
... | _ | _ | _ = nothing
dec-Long? ( l ● s ` loc ) with dec-Long? l | dec-Long? s | lp-●-resid? {l} {s}
... | just (yes w) | _ | _ = just (yes (lp-●-←ˡ {l} {s} {loc} w))
... | _ | just (yes w) | _ = just (yes (lp-●-←ʳ {l} {s} {loc} w))
... | _ | _ | just (yes tl) = just (yes (lp-●-←top {l} {s} {loc} tl))
... | just (no ¬l) | just (no ¬s) | just (no ¬tl) = just (no (lp-●-no ¬l ¬s ¬tl))
... | _ | _ | _ = nothing
dec-Long? ( m * nε ` loc ) with dec-Long? m | KnownD? m | minDnp? m
... | just (yes w) | _ | _ = just (yes (lp-★-←ˡ {m} {nε} {loc} w))
... | _ | _ | just dn = just (yes (lp-★-←dnp {m} {nε} {loc} dn))
... | just (no ¬m) | just (inj₂ ¬dnp) | _ = just (no (lp-★-no {m} {nε} {loc} ¬m ¬dnp))
... | _ | _ | _ = nothing

-- Purpose: THE HEADLINE, as assembled: `just` exactly where both
--   normal-form questions are answered at the node. A witness of
--   either kind refutes `Iso` (the normal-form implications of
--   IsoCheck §5); two refutations BUILD the certificate (ᵍ→ᵖ, ᵖ→ᵍ).
-- Used by: SumTests §7.
dec-Iso? : ( r : RE ) → Maybe ( Dec ( Iso r ) )
dec-Iso? r with dec-Short? r | dec-Long? r
... | just (no ¬sp) | just (no ¬lp)
    = just (yes (iso (λ u → λ v → ( ᵍ→ᵖ ¬sp , ᵖ→ᵍ ¬lp ))))
... | just (yes w) | _ = just (no (noniso₁→¬iso (short→noniso₁ w)))
... | _ | just (yes w) = just (no (noniso₂→¬iso (long→noniso₂ w)))
... | _ | _ = nothing

-- The SHORT leg's ONLY gate on the M-oracle. The test it runs after
--   the record is TOTAL — `resid-●?` returns a `Dec`, not a `Maybe`
--   (MinGap §5: an unbounded right gives the witness, a bounded one the
--   complete scan) — so a `nothing` out of the leg says exactly one
--   thing: the left factor's status is unknown.
-- Used by: dec-Short?●-ok (so indirectly by the `●` clause of
--   `dec-Short?-known`).
sp-●-resid?-known : ∀ { l s : RE }
  → ( km : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( e : sp-●-resid? {l} {s} ≡ nothing ) → ⊥
sp-●-resid?-known {l} {s} km e with KnownM? l
... | just (inj₁ mgp)  = just≢nothing e
... | just (inj₂ ¬nrp) = just≢nothing e
... | nothing          = km refl

-- THE SHORT LEG WITH NO `Maybe` LAYER. It sits HERE because it consumes
--   the refutation above. The recursion is `dec-Short?`'s, at the TOTAL
--   oracle: the `★` clause reads `knownM m` — an `inj₁` record publishes
--   the star witness outright (its pair IS the fuel), an `inj₂` status
--   REDUCES the question to the body, which is the normal form's fuel
--   clause, so the body's own answer decides it — and the `●` clause's
--   residual test is `sp-●-resid?` through `from-just`, its decline
--   being exactly an unknown left status, impossible at `KnownM-known`.
--   NO `nothing` arm and no `⊥-elim` anywhere: the same decision as
--   `dec-Short`, CONSTRUCTED rather than absorbed (the `sp2-agree-*`
--   probes of `test.IsoDecProbe` read the two polarities side by side).
-- Used by: the `sp2-agree-*` probes of `test.IsoDecProbe`.
dec-Short?2 : ( r : RE ) → Dec ( ShortPair r )
dec-Short?2 ε = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-ε u v dᵍ)
dec-Short?2 ( $ c ` loc )
  = no (λ ( u , ( v , ( dᵍ , h ) ) ) → no-RP-$ u v dᵍ)
dec-Short?2 ( l + s ` loc ) with dec-Short?2 l | dec-Short?2 s | crossShort? {l} {s}
... | yes w | _ | _ = yes (sp-+←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (sp-+←ʳ {l} {s} {loc} w)
... | _ | _ | yes cx = yes (sp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (sp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
dec-Short?2 ( l ● s ` loc ) with dec-Short?2 l | dec-Short?2 s
      | from-just (sp-●-resid? {l} {s}) (sp-●-resid?-known {l} {s} (KnownM-known l))
... | yes w | _ | _ = yes (sp-●-←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (sp-●-←ʳ {l} {s} {loc} w)
... | _ | _ | yes ts = yes (sp-●-←top {l} {s} {loc} ts)
... | no ¬l | no ¬s | no ¬ts = no (sp-●-no ¬l ¬s ¬ts)
dec-Short?2 ( m * nε ` loc ) with dec-Short?2 m | knownM m
... | _ | inj₁ mgp = yes (sp-★-←nrp {m} {nε} {loc} (proj₁ mgp))
... | yes w | inj₂ ¬np = yes (sp-★-←ˡ {m} {nε} {loc} w)
... | no ¬m | inj₂ ¬np = no (sp-★-no {m} {nε} {loc} ¬m ¬np)

-- The three clauses of the SHORT LEG, as lemmas: each says what a
--   `nothing` out of that clause means. The `+` clause's third input is
--   `crossShort?` — a `Dec`, never a `nothing` (`Descend` §3) — and the
--   `●` clause's is `sp-●-resid?`, whose only decline is an unknown
--   left status (`sp-●-resid?-known`); the `★` clause additionally
--   reads `nrp? m`, and where that declines the record itself already
--   settled the node.
-- Used by: dec-Short?-known, dec-Short?-sf.
dec-Short?+-ok : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dec-Short? l ≡ nothing ) → ⊥ )
  → ( hs : ( dec-Short? s ≡ nothing ) → ⊥ )
  → ( e : dec-Short? ( l + s ` loc ) ≡ nothing ) → ⊥
dec-Short?+-ok {l} {s} {loc} hl hs e with dec-Short? l
... | just (yes w) = just≢nothing e
... | nothing      = hl refl
... | just (no ¬l) with dec-Short? s
...   | nothing      = hs refl
...   | just (yes w) = just≢nothing e
...   | just (no ¬s) with crossShort? {l} {s}
...     | yes cx = just≢nothing e
...     | no ¬cx = just≢nothing e

dec-Short?●-ok : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dec-Short? l ≡ nothing ) → ⊥ )
  → ( hs : ( dec-Short? s ≡ nothing ) → ⊥ )
  → ( km : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( e : dec-Short? ( l ● s ` loc ) ≡ nothing ) → ⊥
dec-Short?●-ok {l} {s} {loc} hl hs km e with dec-Short? l
... | just (yes w) = just≢nothing e
... | nothing      = hl refl
... | just (no ¬l) with dec-Short? s
...   | nothing      = hs refl
...   | just (yes w) = just≢nothing e
...   | just (no ¬s) with sp-●-resid? {l} {s} in sr
...     | just (yes ts) = just≢nothing e
...     | just (no ¬ts) = just≢nothing e
...     | nothing = sp-●-resid?-known {l} {s} km sr

dec-Short?★-ok : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( hm : ( dec-Short? m ≡ nothing ) → ⊥ )
  → ( km : ( KnownM? m ≡ nothing ) → ⊥ )
  → ( e : dec-Short? ( m * nε ` loc ) ≡ nothing ) → ⊥
dec-Short?★-ok {m} {nε} {loc} hm km e
    with dec-Short? m | KnownM? m | nrp? m
...   | just (yes w) | _ | _ = just≢nothing e
...   | nothing | _ | _ = hm refl
...   | just (no ¬m) | just (inj₁ mgp) | _ = just≢nothing e
...   | just (no ¬m) | just (inj₂ ¬nrp) | just n = just≢nothing e
...   | just (no ¬m) | just (inj₂ ¬nrp) | nothing = just≢nothing e
...   | just (no ¬m) | nothing | just n = just≢nothing e
...   | just (no ¬m) | nothing | nothing = km refl

-- THE BRIDGE FOR THE SHORT LEG: if the ORACLE never declines, neither
--   does `dec-Short?`. Nothing else is needed: the leg's other inputs —
--   `crossShort?` (a `Dec`), `bounds` (a value), `resid-●?` (a `Dec`,
--   MinGap §5) — never decline.
-- Used by: dec-Iso?-known, dec-Short.
-- Cited by: SumDriver §8 (the headline gap, now stated exactly).
dec-Short?-known : ( ●-row★ : ●-Row★ )
  → ( r : RE ) → ( e : dec-Short? r ≡ nothing ) → ⊥
dec-Short?-known ●-row★ ε ()
dec-Short?-known ●-row★ ( $ c ` loc ) ()
dec-Short?-known ●-row★ ( l + s ` loc ) e
  = dec-Short?+-ok (dec-Short?-known ●-row★ l) (dec-Short?-known ●-row★ s) e
dec-Short?-known ●-row★ ( l ● s ` loc ) e
  = dec-Short?●-ok (dec-Short?-known ●-row★ l) (dec-Short?-known ●-row★ s)
      (KnownM-known-sf ●-row★ l) e
dec-Short?-known ●-row★ ( m * nε ` loc ) e
  = dec-Short?★-ok (dec-Short?-known ●-row★ m) (KnownM-known-sf ●-row★ m) e

-- The SHORT LEG AT A STAR-FREE REGEX: NO hypothesis at all. Every
--   factor of a star-free regex is star-free, so `KnownM?-sf` supplies
--   the record the `●` clause needs, and the star clause is absurd.
-- Used by: dec-Iso?-sf; SumTests §7 (30).
dec-Short?-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : dec-Short? r ≡ nothing ) → ⊥
dec-Short?-sf ε sf ()
dec-Short?-sf ( $ c ` loc ) sf ()
dec-Short?-sf ( l + s ` loc ) (sf-+ sf-l sf-s) e
  = dec-Short?+-ok (dec-Short?-sf l sf-l) (dec-Short?-sf s sf-s) e
dec-Short?-sf ( l ● s ` loc ) (sf-● sf-l sf-s) e
  = dec-Short?●-ok (dec-Short?-sf l sf-l) (dec-Short?-sf s sf-s)
      (KnownM?-sf l sf-l) e
dec-Short?-sf ( m * nε ` loc ) ()

-- THE SHORT LEG AS A TOTAL DECISION. The bridge, with the row SUPPLIED
--   (`●-row★-reduce Row★-core-all`), is ABSORBED HERE — the `nothing`
--   of the engine layer is refuted at the sub-lemma, so the layers
--   above this one see only `Dec`. This is the exact shape of
--   `greedylne.IsoCheck.dec-NonIso₁`, which absorbs its completeness
--   lemma `nothing→¬NonIso₁` the same way; the difference is only in
--   what `nothing` MEANS there (a negation, the search being complete)
--   versus here (⊥, the search being partial and the row theorem the
--   only way its decline is impossible). Evaluation at a concrete
--   regex still runs through `dec-Short?`: the ⊥-elim branch is never
--   reached.
-- Used by: dec-Iso; the `sp2-agree-*` readings of `test.IsoDecProbe`.
dec-Short : ( r : RE ) → Dec ( ShortPair r )
dec-Short r with dec-Short? r in ds
...   | just d = d
...   | nothing = ⊥-elim (dec-Short?-known (●-row★-reduce Row★-core-all) r ds)

-- ===== THE LONG LEG: IT HAS NO GATE ==================================

-- A CORRECTION THE MACHINE MADE. The first version of this subsection
--   NAMED A SECOND HYPOTHESIS here — `LP-Row`, "at a star-containing
--   left the LP clause never declines" — and stated the headline as
--   total under it. THAT HYPOTHESIS IS FALSE: §7 (31) forces
--   `lp-●-resid?` to answer the DON'T-KNOW at six star-containing
--   lefts. What had the direction backwards is the stall itself. The
--   exact dual test declines exactly when the record's minimal pair is
--   LONGER (|v₁| < |u₁|) — and a DNP pair of that shape IS a
--   `LongPair` of the left factor: MinGap `residLP-●?-ok` shows the
--   decline can happen ONLY at a left that HAS such a pair (its proof
--   builds `u₁ , v₁ , ¬d , gt` in the branch the decline forces). The
--   driver consults the clause
--   only in the branch where the LEFT FACTOR HAS ALREADY ANSWERED `no`
--   for `LongPair`, and that answer excludes the shape. So the long leg
--   is TOTAL, with no hypothesis and no star-free proviso. (The FIT
--   record `residLP-fit?` is what the ENGINE runs at a star-free left;
--   the totality argument does not need it, and `residLP-●?`'s own
--   stall is unchanged.)
-- Used by: lp-●-go-¬LP, lp-●-resid?-¬LP, dec-Long?●-total.
lp-●-go-¬LP : ∀ { l s : RE } → ( ¬l : ¬ LongPair l ) → ( dgp : DGP l )
  → ( e : lp-●-go {l} {s} dgp ≡ nothing ) → ⊥
lp-●-go-¬LP {l} {s} ¬l dgp e with residLP-●? {l} {s} dgp (bounds s) in rl
... | just d  = just≢nothing e
... | nothing = residLP-●?-ok dgp ¬l (bounds s) rl

-- Used by: dec-Long?●-total.
lp-●-resid?-¬LP : ∀ { l s : RE } → ( ¬l : ¬ LongPair l )
  → ( e : lp-●-resid? {l} {s} ≡ nothing ) → ⊥
lp-●-resid?-¬LP {l} {s} ¬l e with KnownD? l in kdeq
... | just (inj₂ ¬dnp) = just≢nothing e
... | nothing          = KnownD-known l kdeq
... | just (inj₁ dgp) with lp-●-go {l} {s} dgp in go
...   | just d  = just≢nothing e
...   | nothing = lp-●-go-¬LP ¬l dgp go

-- THE LONG LEG WITH NO `Maybe` LAYER — and it needs a HYPOTHESIS the
--   short leg did not, which is why it sits HERE, at the refutation it
--   consumes. `knownD` is TOTAL with no row at all (`KnownD-known`), so
--   the `★` clause reduces exactly as the short one does: an `inj₁`
--   D-record IS the fuel (`minDnp?` only ever serves `proj₁` of it), an
--   `inj₂ ¬dnp` status settles the node through the body. The `●`
--   clause is the asymmetric one: `lp-●-resid?` CAN decline at a
--   star-containing left whose minimal pair lacks the residual's shape
--   — the (31) stall — and the refutation `lp-●-resid?-¬LP` asks for
--   the LEFT CHILD'S OWN `no` witness. That witness is in scope precisely
--   in the branch where the residual is consulted (the clause's own
--   `no ¬l` pattern, the reading of `dec-Long?●-total`), so the clause
--   branches on the left child FIRST and the test is read through
--   `from-just` under it. NO `nothing` arm, no `⊥-elim`; `dec-Long?`
--   and the total `dec-Long` are UNCHANGED.
-- Used by: the `lp2-agree-*` readings of `test.IsoDecProbe`.
dec-Long?2 : ( r : RE ) → Dec ( LongPair r )
dec-Long?2 ε = no (λ ( u , ( v , ( ¬d , h ) ) ) → ¬LP-ε u v h)
  where
  ¬LP-ε : ( u v : U ε ) → length (proj₁ (flat {ε} v)) Nat.< length (proj₁ (flat {ε} u)) → ⊥
  ¬LP-ε EmptyU EmptyU h = ⊥-elim (¬<-refl-ℕ h)
dec-Long?2 ( $ c ` loc ) = no (λ ( u , ( v , ( ¬d , h ) ) ) → ¬LP-$ u v h)
  where
  ¬LP-$ : ( u v : U ( $ c ` loc ) )
    → length (proj₁ (flat { $ c ` loc } v))
      Nat.< length (proj₁ (flat { $ c ` loc } u)) → ⊥
  ¬LP-$ (LetterU c) (LetterU .c) h = ⊥-elim (¬<-refl-ℕ h)
dec-Long?2 ( l + s ` loc ) with dec-Long?2 l | dec-Long?2 s | crossShort? {l} {s}
... | yes w | _ | _ = yes (lp-+←ˡ {l} {s} {loc} w)
... | _ | yes w | _ = yes (lp-+←ʳ {l} {s} {loc} w)
... | _ | _ | yes cx = yes (lp-+←× {l} {s} {loc} cx)
... | no ¬l | no ¬s | no ¬cx = no (lp-+-no {l} {s} {loc} ¬l ¬s ¬cx)
dec-Long?2 ( l ● s ` loc ) with dec-Long?2 l
... | yes w = yes (lp-●-←ˡ {l} {s} {loc} w)
... | no ¬l with dec-Long?2 s
        | from-just (lp-●-resid? {l} {s}) (lp-●-resid?-¬LP {l} {s} ¬l)
...   | yes w | _ = yes (lp-●-←ʳ {l} {s} {loc} w)
...   | _ | yes tl = yes (lp-●-←top {l} {s} {loc} tl)
...   | no ¬s | no ¬tl = no (lp-●-no ¬l ¬s ¬tl)
dec-Long?2 ( m * nε ` loc ) with knownD m | dec-Long?2 m
... | inj₁ dgp | _ = yes (lp-★-←dnp {m} {nε} {loc} (proj₁ dgp))
... | inj₂ ¬dnp | yes w = yes (lp-★-←ˡ {m} {nε} {loc} w)
... | inj₂ ¬dnp | no ¬m = no (lp-★-no {m} {nε} {loc} ¬m ¬dnp)

-- the clauses of the LONG LEG, as lemmas: the `+` clause's third input
--   is again `crossShort?`, and the `●` clause's is `lp-●-resid?`,
--   closed by the left child's OWN `no` witness (`¬ LongPair l`, read
--   off the clause's pattern) through `lp-●-resid?-¬LP`. The `★` clause
--   reads `minDnp?`, which cannot decline while the D-record is a
--   `just (inj₁ …)`.
-- Used by: dec-Long?-total.
dec-Long?+-ok : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dec-Long? l ≡ nothing ) → ⊥ )
  → ( hs : ( dec-Long? s ≡ nothing ) → ⊥ )
  → ( e : dec-Long? ( l + s ` loc ) ≡ nothing ) → ⊥
dec-Long?+-ok {l} {s} {loc} hl hs e with dec-Long? l
... | just (yes w) = just≢nothing e
... | nothing      = hl refl
... | just (no ¬l) with dec-Long? s
...   | nothing      = hs refl
...   | just (yes w) = just≢nothing e
...   | just (no ¬s) with crossShort? {l} {s}
...     | yes cx = just≢nothing e
...     | no ¬cx = just≢nothing e

-- The `●` clause. The left's refutation is not an additional input: it
--   is the `just (no ¬l)` PATTERN of the clause itself, which is what
--   the driver has in hand when it reaches the residual.
dec-Long?●-total : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dec-Long? l ≡ nothing ) → ⊥ )
  → ( hs : ( dec-Long? s ≡ nothing ) → ⊥ )
  → ( e : dec-Long? ( l ● s ` loc ) ≡ nothing ) → ⊥
dec-Long?●-total {l} {s} {loc} hl hs e with dec-Long? l
... | just (yes w) = just≢nothing e
... | nothing      = hl refl
... | just (no ¬l) with dec-Long? s
...   | nothing      = hs refl
...   | just (yes w) = just≢nothing e
...   | just (no ¬s) with lp-●-resid? {l} {s} in lr
...     | just (yes tl) = just≢nothing e
...     | just (no ¬tl) = just≢nothing e
...     | nothing = lp-●-resid?-¬LP {l} {s} ¬l lr

-- the fuel probe, at a left whose D-record IS known: `minDnp?` serves
--   `proj₁` of that record, so it cannot decline; the other two answers
--   of `KnownD?` are refuted by the record's own identity.
-- Used by: dec-Long?★-ok.
minDnp?-rec : ∀ { m : RE } → ( dgp : DGP m )
  → ( eq : KnownD? m ≡ just (inj₁ dgp) )
  → ( e : minDnp? m ≡ nothing ) → ⊥
minDnp?-rec {m} dgp eq e with KnownD? m
... | just (inj₁ mgp) = just≢nothing e
... | nothing         = ⊥-elim (just≢nothing (sym eq))
... | just (inj₂ ¬dnp) with eq
...   | ()

dec-Long?★-ok : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( hm : ( dec-Long? m ≡ nothing ) → ⊥ )
  → ( e : dec-Long? ( m * nε ` loc ) ≡ nothing ) → ⊥
dec-Long?★-ok {m} {nε} {loc} hm e with dec-Long? m
... | just (yes w) = just≢nothing e
... | nothing      = hm refl
... | just (no ¬m) with KnownD? m in kdeq
...   | just (inj₂ ¬dnp) = just≢nothing e
...   | nothing          = KnownD-known m kdeq
...   | just (inj₁ dgp) with minDnp? m in mneq
...     | just dn = just≢nothing e
...     | nothing = minDnp?-rec {m} dgp kdeq mneq

-- THE LONG LEG, TOTAL: for EVERY regex, with NO hypothesis — neither a
--   row nor a star-free proof. The induction is the recursion of
--   `dec-Long?` itself; the `+` and `★` clauses are the lemmas above,
--   and the `●` clause is closed by the left child's OWN refutation
--   (`dec-Long?●-total`), which is the fact the residual test needs.
-- The reading this replaces: `lp-●-resid?` is NOT total on its own — it
--   declines at star-containing lefts, six of them in §7 (31) — and the
--   reason the leg is total anyway is that every such left CARRIES the
--   `LongPair` the decline builds.
-- Used by: dec-Iso?-known, dec-Iso?-sf, dec-Long; SumTests §7 (30),
--   SumTests §7 (31).
-- Cited by: SumDriver §6.5/§8 (the long leg has no gate).
dec-Long?-total : ( r : RE ) → ( e : dec-Long? r ≡ nothing ) → ⊥
dec-Long?-total ε ()
dec-Long?-total ( $ c ` loc ) ()
dec-Long?-total ( l + s ` loc ) e
  = dec-Long?+-ok (dec-Long?-total l) (dec-Long?-total s) e
dec-Long?-total ( l ● s ` loc ) e
  = dec-Long?●-total (dec-Long?-total l) (dec-Long?-total s) e
dec-Long?-total ( m * nε ` loc ) e = dec-Long?★-ok (dec-Long?-total m) e

-- THE LONG LEG AS A TOTAL DECISION: the totality needs NO hypothesis,
--   so this is the literal counterpart of `greedylne.IsoCheck
--   .dec-NonIso₂` — a search plus its (hypothesis-free) completeness
--   lemma, absorbed into one `Dec`.
-- Used by: dec-Iso; the `lp2-agree-*` readings of `test.IsoDecProbe`.
dec-Long : ( r : RE ) → Dec ( LongPair r )
dec-Long r with dec-Long? r in dl
...   | just d = d
...   | nothing = ⊥-elim (dec-Long?-total r dl)

-- THE HEADLINE, BRIDGED: ONE hypothesis, the M-row. The long leg needs
--   NOTHING (it is total, `dec-Long?-total`), so the whole of the
--   headline's remaining gap is `●-Row★` — the related-left `●` clause
--   of the M-oracle at a star-containing node — and nothing else.
--   (124: the hypothesis is SUPPLIED — `●-row★-reduce Row★-core-all`
--   — and the extracted decision `dec-Iso` follows immediately below.)
-- Used by: NONE since (137) — the headline consumes the TOTAL pair
--   decisions `dec-Short`/`dec-Long`; this bridge is kept as the gap
--   STATED EXACTLY (one named hypothesis, `●-Row★`).
-- Cited by: SumDriver §6.5/§8 (the status text audits exactly this
--   statement); the test modules import it for the SumTests §7 (30) reading.
dec-Iso?-known : ( ●-row★ : ●-Row★ )
  → ( r : RE ) → ( e : dec-Iso? r ≡ nothing ) → ⊥
dec-Iso?-known ●-row★ r e with dec-Short? r in ds | dec-Long? r in dl
...   | just (no ¬sp) | just (no ¬lp) = just≢nothing e
...   | just (yes w) | _ = just≢nothing e
...   | just (no ¬sp) | just (yes w) = just≢nothing e
...   | nothing | _ = dec-Short?-known ●-row★ r ds
...   | just (no ¬sp) | nothing = dec-Long?-total r dl

-- (124) THE HEADLINE AS A DECISION PROCEDURE: `dec-Iso?` NEVER
--   declines — its one open hypothesis (`●-Row★`) is INSTANTIATED
--   by the reduce of the class-level residual `Row★-core-all`,
--   whose dispatch terminates on every tree. (137): the refutation
--   of the decline is ABSORBED INTO THE SUB-DECISIONS `dec-Short`/
--   `dec-Long`, so the headline is assembled from two `Dec` legs
--   with NO `Maybe` and NO `nothing` branch — clause for clause the
--   shape of `greedylne.IsoCheck.dec-Iso`. COMPUTATION, NOT
--   PROOF-TREE: on any concrete input the answer is `dec-Iso?`'s
--   own evaluation — the wrappers reduce to it, the induction never
--   unfolds.
dec-Iso : ( r : RE ) → Dec ( Iso r )
dec-Iso r with dec-Short?2 r | dec-Long?2 r
...   | no ¬sp | no ¬lp
      = yes (iso (λ u → λ v → ( ᵍ→ᵖ ¬sp , ᵖ→ᵍ ¬lp )))
...   | yes w | _ = no (noniso₁→¬iso (short→noniso₁ w))
...   | _ | yes w = no (noniso₂→¬iso (long→noniso₂ w))

-- THE HEADLINE AT A STAR-FREE REGEX: a DECISION, with NO hypothesis —
--   `dec-Iso?` never declines there. The short leg falls through to the
--   star-free enumeration (`KnownM?-sf`); the long leg needs no help at
--   all (`dec-Long?-total`). This is the first theorem making the
--   headline a decision procedure on a whole class, not a test that
--   happens to answer on the instances tried.
-- Used by: SumTests §7 (30).
-- Cited by: SumDriver §6.5/§8 (the star-free case).
dec-Iso?-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : dec-Iso? r ≡ nothing ) → ⊥
dec-Iso?-sf r sf e with dec-Short? r in ds | dec-Long? r in dl
...   | just (no ¬sp) | just (no ¬lp) = just≢nothing e
...   | just (yes w) | _ = just≢nothing e
...   | just (no ¬sp) | just (yes w) = just≢nothing e
...   | nothing | _ = dec-Short?-sf r sf ds
...   | just (no ¬sp) | nothing = dec-Long?-total r dl

```
