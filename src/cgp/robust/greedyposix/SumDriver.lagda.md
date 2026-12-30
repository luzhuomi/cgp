# SumDriver: the headline assembly and the status of the criterion

§6.5 (with the TOTALITY and TOTALITY-M notes) and §8 of the
`SumCompose` document, as their own module. The BASE - §1-§6.4, the
compositions and the search machinery - is
`cgp.robust.greedyposix.SumCompose`: it is imported here and
RE-EXPORTED under a `using` list, so nothing below, and nothing in
`cgp.robust.greedyposix.test.SumTests` (the §7 battery), changes name or
meaning. The list is EXACTLY the base names that this module and its
five consumers read (151, the scan is recorded in §8); the rest of the
base surface never passed through this file in the first place. The
section numbers keep the numbering of that one document.

Why the split: the base is 7 600 lines, and checking the one file took
minutes and gigabytes for ANY edit, an edit here included. Compiled
once into an interface, the base is reused and this file checks against
it.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumDriver where

import cgp.robust.greedyposix.SumCompose as SumCompose
-- THE BASE, RE-EXPORTED under the EXACT using list of (151): the base
--   names read by THIS module (39) or by a module that gets them only
--   through here — `SumRow`, `test.SumBattery`, `test.SumTests`,
--   `test.IsoDecProbe` (44 in all; `IsoCheck` opens `SumCompose`
--   itself). Do not trim this list without re-running that scan: it is
--   the ONLY route from the base to those four files.
open SumCompose public
  using ( +-go; +-goM; +-lb; +-rb; +-ub; CT-go; KGap; KLong
        ; KnownD-go; KnownM-go; absorb-tree; fit-test?; gap-+ʳ; gap-+ˡ
        ; gap-●-padˡ; keyD; keyN; mgp-inv-assoc; mgp-●-0ʳ; min-rp
        ; mix-union-go; nrp-+×; nrp-●-padˡ; rp-★-list; sfD-go; sfM
        ; sfM-go; zeroMin-go
        ; ●-dist; ●-go; ●-goD-0ʳ; ●-goD-tail; ●-goM; ●-goM-d
        ; ●-goM-flat; ●-goM-r; ●-goM-r0; ●-goM-★; ●-min-pair
        ; ●-min-pair-go; ●-min-★; ●-min-★-go; ●-min-★meet-go
        ; ●-min-★rn-go; ●-min-★seq-go; ●-min-★spine-go
        ; ●-min-★tail-go; ●-mult; ●-or; ●-pad-sem; ●-try )

import cgp.RE as RE
open RE using ( RE; ε; $_`_; _●_`_; _+_`_; _*_`_; ε∉)

import cgp.ParseTree as ParseTree
open ParseTree
  using ( U; EmptyU; LetterU; LeftU; RightU; PairU; ListU; flat; _⊢_≟_)

import cgp.greedy.Order as GreedyOrder
open GreedyOrder renaming (_⊢_>_ to _⊢_>ᵍ_)

import cgp.robust.greedyposix.Iso as Iso
open Iso
  using ( tri; ShortPair; LongPair
        ; short→noniso₁; noniso₁→¬iso; long→noniso₂; noniso₂→¬iso)

import cgp.posix.Order as PosixOrder
open PosixOrder renaming (_⊢_>_ to _⊢_>ᵖ_)

import cgp.robust.greedyposix.StarBound as StarBound
open StarBound
  using ( MaxLen; MinLen; Unbounded; len-MaxLen; len-MinLen
        ; bounds; minTree; bigTree; b2b; anyTree; wlen; len-ListU; len≥1
        ; flat-LeftU-len; flat-RightU-len; flat-PairU-len
        ; NormShort; NormLong; short-★-normalize; long-★-normalize
        ; inv-★-der; tree-≟ )

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; is-yes?
        ; case-ᵍ-LL; case-ᵍ-RR; case-ᵍ-Pair
        ; sf-ε; sf-$; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; NRP; DNP
        ; dnp-go; nrp-go; dnp-+; dnp-●-go; dnp-★-go
        ; sp-★-←nrp; lp-★-←dnp; dnp-★
        ; sp-●-right
        ; sp-+→; sp-+←ˡ; sp-+←ʳ; sp-+←×
        ; lp-+→; lp-+←ˡ; lp-+←ʳ; lp-+←×
        ; CrossShort; crossShort?; descend-●; descend-●-narrow
        ; ShortResid●; sp-●-←resid; shortResid→crossSS
        ; descendLP-●; descendLP-●-narrow
        ; LongResid●; lp-●-←resid; longResid→crossSS
        ; sp-●-←ˡ; sp-●-←ʳ; lp-●-←ˡ; lp-●-←ʳ
        ; sp-★-←ˡ; lp-★-←ˡ; no-ᵍ-nil-nil; no-RP-ε; no-RP-$
        ; len-single; rp-●ˡ; rp-●ʳ)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; DGP; mgpSR; dgpSR; ¬nrp; ¬dnp; mgpZ-go; dgpZ-go
        ; allTrees; allTrees∈; allPairs; allPairs∈; b2b★; mgp-●ʳ
        ; nrp-●ʳ-pad; gap-●-pad; nrp-●ˡ-pad
        ; nrp-●ˡ-fit; gap-●ˡ-fit
        ; inv-NRP-●; inv-NRP-●ˢ; ★-min-bound; ★-der-diff
        ; srch; SR; found; none; ∈l-ˡ; ∈l-ʳ; ∈l-map
        ; dgp-●ʳ; inv-DNP-●; uniq?; gapP; dgapP; lb-DNP-●
        ; Uniq; uniq-ε; uniq-$; uniq-●; dnp-●ˡ-pad
        ; lb-DNP-●-pairR; ∸-ext
        ; dnp-●ʳ-pad-self; dgap-●-pad-self; dnp-●ˡ-pad²; dgap-●-pad²
        ; flatVal; flatVal-go; mgp-●ˡ-flat; inv-NRP-●ˡ-flat
        ; dgp-●ˡ-uniq; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0
        ; resid-●?; residLP-●-go; residLP-●-go-ok; residLP-fit?)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; Pair₂; gapped; MinD; pair-of-win
        ; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using ( at-dec; lenU)

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear
  using ( lenSL; Sem; Sem-side; WindowSide-go; pair₂-ub; minDiff-ub-go
        ; minDiff-ub-go-just; posVal; posVal-lenSL-known
        ; exact-∀; ok; fail
        ; Dist-go; realize; realize-Tot; Sem-dec; minVal
        ; repl; AllP-repl; Tot-repl
        ; len∈; Tot-unique; Tot-wlen
        ; SL; Side; sdd-bdd; sdd-pmp; sdd-sum; sdd-cat; _∪_; _⊕_
        ; Closed; head-bdd; dist-ub; dist-ge; d≤p*d
        ; cat-zero-pmp-go
        ; Side-pmp; Side-bdd; side-form?; meet-cat-pair; meet-pmp
        ; lb-minVal; ⊕-liftˡ; ⊕-liftʳ; ∪-liftˡ; ∪-liftʳ
        ; mon; pt; AllP; Tot; addP≡*; suc-*-≡)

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
```

## 6.5 The headline: a decision procedure (assembly)

`Descend.find-witness-go` BUILDS a counterexample when its search finds
one and never decides. `cgp.robust.greedyposix.IsoCheck` assembles the
same recursion into a decision — TOTAL since (148), with no don't-know:

    short? : (r) → Dec (ShortPair r)
    long?  : (r) → Dec (LongPair r)
    dec-Iso     : (r) → Dec (Iso r)

STATUS: the two pair questions and the headline are DECISIONS, total at
every regex with no hypothesis stated at the assembly. What makes them
total is the ENGINE of this module: the M-driver `KnownM-known-sf` never
declines because its one row hypothesis `●-Row★` is a theorem
(`●-row★-reduce Row★-core-all`, (124)); the D-driver `KnownD-known`
closes every regex outright (§3); and the two residual tests the legs
read are read through the refutations `sp-●-resid-go-known` and
`lp-●-resid-go-¬LP`, which say exactly why those tests cannot decline at
the node where the leg consults them. Nothing about the decision is open.

(148) UPDATE — THE PARTIAL LAYER IS GONE. `dec-Short?`/`dec-Long?`/
`dec-Iso?` (the `Maybe`-valued versions), the per-clause decline lemmas
they fed (`dec-Short?{+,●,★}-ok`, `dec-Long?{+-ok,●-total,★-ok}`,
`minDnp?-rec`) and the BRIDGE that refuted their decline
(`dec-Short?-known`, `dec-Long?-total`, `dec-Iso?-known`) are REMOVED.
With a total pair of legs there is no `nothing` to refute: the bridge
was a statement ABOUT the partial tests, and it has no subject once they
are gone. The §7 readings that applied them — (1)-(4), parts of (5)-
(11), (15)'s verdicts, (30) in full, the leg readings of (31), (66),
and the `g91`/`g93`/`g94`/`g95` headline prints — go with them; the
decision's machine checks are `dec-Iso` verdicts and picture sweeps in
`test.IsoDecProbe`, which are unaffected.

(147) UPDATE — THE STAR-FREE FORM OF THAT SENTENCE IS GONE. It used to
read "TOTAL AT EVERY STAR-FREE REGEX with NO hypothesis", via
`dec-Short?-sf`/`dec-Iso?-sf`. That was the strongest HYPOTHESIS-FREE
statement available BEFORE the row was proved. The row IS proved now, so
the same two conclusions follow from `dec-Short?-known`/`dec-Iso?-known`
at `●-row★-reduce Row★-core-all` at EVERY regex, star-free or not: the
star-free form is a weaker half of an unconditional statement, and its
only reader (`SumTests` §7 (30)) is superseded there. What `★`-freeness
still decides is in the ENGINE and stays untouched: `sf?`, `sfM`/`sfM-go`
(the exact search `●-go`/`+-go` fall through to), `KnownM-go-sf` (the
`sf?`-yes arm of the driver) and `KnownM-known-sf` (the driver itself).

(124) UPDATE: that ONE hypothesis is now a THEOREM too. The shape
dispatch (`shape-class`, `RowCover?`) proves the residual
`Row★-core` at EVERY tree, `●-row★-reduce` turns it into `●-Row★`,
and `dec-Iso : ( r ) → Dec (Iso r)` combines the two pair decisions
at every input; §7 (125) — with the probe batteries now in
`cgp.robust.greedyposix.test.IsoDecProbe` — computes the verdict at every node of
the three probe batteries. The headline is a TOTAL decision
procedure.

(145) UPDATE — WHAT `dec-Iso` COMBINES TODAY. The two legs are
`dec-Short?2`/`dec-Long?2` (143/144): the partial legs REBUILT at the
instantiated status oracles (`knownM?` at this row, `knownD?` with no
hypothesis at all), so NO `Maybe` appears anywhere in the assembly. The
the earlier wrappers `dec-Short`/`dec-Long` — `dec-Short?`/`dec-Long?` with
the decline refuted at the sub-lemma — are RETIRED: the rebuilt legs
play their role, and `test.IsoDecProbe` MEASURES the substitution
(polarity bits against the partial tests, and the publication counts,
18/18 and 14/14). `dec-Short?`/`dec-Long?` THEMSELVES stay: they are
what the bridge (`dec-Short?-known`, `dec-Iso?-known`), the star-free
case and §7 read.

The row is a THEOREM on the three shapes that `●` inspects BEFORE any
scan rule, i.e. everything its dispatch reads off its two child records
and the two engine tests `flatVal-go`/`rp?`: a ZERO minimum published by
either side (`●-row★-0ˡ`, `●-row★-0ʳ`) and a single-valued, pair-free
right (`●-row★-flat`). What stays open is the shape those tests all
decline: both records publishing a POSITIVE minimum, the right
multi-valued or pair-carrying. §7 (32) probes that region — seven lefts
(concatenation, `+`, star, star under `●`) against eight
star-containing rights, `sf?` declining at every node and both records
published, the hard-half premises pinned in full at one instance (both
minima POSITIVE, the right not single-valued). The oracle publishes at
ALL EIGHTEEN nodes, and the reading is sharper than that: SIX of the
seven lefts carry a related pair — the seventh is star-free with one tree
per word, so its four nodes are the derivation-free clause `●-go`, not an
instance of the row — and at EVERY one of the fourteen real instances one
of the three record-level rules fires (`●-dist`, `●-goM-★`, the §6.3
pair-set scan: `r32-cover-is` says their union is EXACTLY those
fourteen). A FOURTH piece is a theorem too: `●-row★-rn` — wherever the
re-association/distribution bridge `●-min-★rn-go` publishes, the node
publishes, whatever the scans did. §7 (33) then hunts the residual shape
(a `+` spine with a star in it, which no scan rule's shape matches) and
finds it nowhere: at its fourteen nodes the bridge publishes at EVERY one
(`r33-rn-is`), so that whole family is covered by a proof, and the row's
hypothesis now means: an instance where NO record-level rule AND NOT the
bridge fires. That IS a single conjunction: `●-goM` IS the whole
record-level rule list, and `KnownM-go`'s `●` clause runs the bridge
exactly when `●-goM` declines. §7 (34) asks a THIRD family — stars over
`+` bodies, a star over a `+` of `●`-bodies, a star under `●` under a
star — and all twenty of its nodes ARE row instances (related left,
`sf?` declining, oracle publishing everywhere) while `r34-resid-is ≡ 0`
says at NONE of them do `●-goM` and the bridge both decline. The
conjecture is then measured UNIFORMLY: `r32-row✗?` (SumTests (32))
computes "row instance AND both branches decline" — a counterexample to
the row, as a bit — and over the three batteries `r32-inst-is ≡ 130623`
/ `r32-cex-is ≡ 0`, `r33-inst-is ≡ 16383` / `r33-cex-is ≡ 0`, and (34)'s own
`r34-resid-is ≡ 0` over its twenty instances: of FIFTY-TWO probed
nodes, FORTY-EIGHT are row instances and NONE is a counterexample.
MEASURED CAVEAT ON THAT BIT, FOUND LATER AND FIXED: `r32-row✗?`'s last
clause returned `is-just (bridge)` — true when the bridge PUBLISHES, the
opposite of the documented predicate and of (34)'s `r34-resid?`, which
negates correctly. It was LATENT: that clause is reached only where
`●-goM` declines, and `r32-goM✗-is ≡ 0` says that happens at NONE of the
nodes, so the mask read 0 either way. The evidence for "no
counterexample" in (32)/(33) therefore rests on `r32-goM✗-is ≡ 0` (the
engine never declines) together with the oracle mask, not on that bit;
the bit is now fixed to the documented predicate and both cex claims
still pass. §7 (36) then probes a FOURTH family — shapes no earlier
battery touched: a bare star over a `●` BODY (which `ε∉fst`/`ε∉snd` make
constructible all along), a star over a `●` of `●`, a `+` with a star
branch, against seven rights — FOURTEEN nodes, every one a row instance
(`r36-inst-is ≡ 16383`), NONE a counterexample (`r36-cex-is ≡ 0`), the
oracle publishing at all fourteen (`r36-stall-is ≡ 0`). §7 (37) then
replaces HAND-PICKING by a GRID: ten lefts and ten rights, one per
grammar rule — ● of two letters, + of two, a bare star over a letter / a
`●` body / a `+` body, a `●` whose left is a `●`, a `+` whose left is a
`+`, a trailing star, a star under `●`, a star inside a `+` branch under
`●` — crossed ten by ten, one hundred nodes. The grammar IS the
constructible space at this depth, so that is a SEARCH and not another
batch: `g37-rel-is ≡ 990` (EIGHT of the ten lefts related; the two that
are not — `( a ● b )` and `( ( a ● b ) ● c )` — have ONE tree per word,
so `RP` fails by construction and their nodes belong to the
derivation-free `●-go` clause), `g37-inst-is` says SEVENTY-FOUR of the
hundred ARE row instances, and `g37-cex-is ≡ 0` / `g37-stall-is ≡ 0`
say NONE is a counterexample and the oracle STALLS NOWHERE. Total: ONE
HUNDRED AND SIXTY-SIX probed nodes, no counterexample. A star over a
STAR stays
unconstructible (`ε∉` has no star constructor), so this is the boundary
of the CONSTRUCTIBLE space at this depth, not a guess about the other.
The dispatch chain is measured PIECE BY PIECE now, and that is where the
row's content actually sits: `r32-goM✗?` (the record-level list `●-goM`
DECLINING) is ZERO at all fifty-two nodes — `●-goM` publishes at every
one, so the bridge is never even REACHED in these batteries, and the row
would follow from a theorem about `●-goM` alone. Peeling `●-goM`:
`r32-bothZ?` isolates the nodes where NEITHER zero arm fires
(`mgp-●-0`/`mgp-●-0ʳ`) AND the first dispatch block `●-goM-d`
(`●-dist` + the star-spectrum lift + the star-free search) declines —
THREE nodes in (32) (`r32-bothZ-is ≡ 2051` — bits {1, 2, 12} of the
eighteen listed nodes, i.e. `r32-N01`, `r32-N02`, `r32-N12`), none in
(33) or (34); and `r32-tail?` says the five-rule tail of `●-goM-r0` (the
four star scans and the §6.3 pair-set scan) fires at `2111` — bits
{1,2,3,4,5,6,12}, a SUPERSET of those three (the four extra nodes are
ones a zero arm already answered).
So the row's content at every probed instance is: one of the eight rules
of `●-goM` fires. Measured caveat: the same battery at source locations 200-249
lower has the bridge DECLINING at two of its nodes — the star scans
compare AST source locations, so this coverage is a fact about the ASTs
built, not about the shape. (CORRECTED, §7 (100) of `SumTests`: that
probe was never kept and does not reconcile arithmetically; re-measured
faithfully at −2000, the bridge publishes at ALL twenty — see the (100)
audit entry.) The chain is now being converted into
theorems link by link, and the SOUNDNESS half is COMPLETE: `●-goM-0ˡ` —
a related left with a ZERO-minimum record makes `●-goM` publish outright,
no hypothesis about the right needed — `●-goM-0ʳ`, the right's zero
minimum past the left arm and past the single-valued-right lift,
`●-goM-dist`, the exact-distance rule, `●-goM-block`, the first dispatch
block `●-goM-d` taken WHOLE (`●-dist`, `●-goM-★` and the star-free search
in one case split — the unit the batteries measure, publishing at all
thirty-four nodes of (33) and (34)), and `●-goM-r0-publish`, ALL EIGHT
rules at once, because the list's output is one subterm of the goal.
§7 (35) instances them — the last at `r32-N01`, one of the three nodes
where the block DECLINES, so the tail is what publishes there. The note
after the second records the only hypothesis shape that works; what
remains is the CONVERSE — and its FIRST STEP is now a theorem too: the
star-core search `CT-go` declines EXACTLY at a star-free regex
(`CT-go-decline`/`CT-go-sf`, SumCompose; measured on the (37) grid in §7
(38), where the decline mask lands on exactly its four star-free lefts).
So at a node whose left contains a star the spectrum rule `●-goM-★` is
never skipped for SHAPE reasons: whatever stays open there is the right
factor's description (`Sem-side`) and the scan (`●-mult`) — not the
search for the core. THE CONVERSE WAS ASKED OF THE MACHINE AND IT FAILED
ONCE: §7 (39) pinned a row instance at which the whole rule list declined,
the bridge declined and `KnownM-go` published NOTHING (`g39-cex` and
`g39-stall` were BOTH `9` = bits {0,3}) — the right is a `●` whose side IS
computed, an `sdd-cat`, with a POSITIVE record (`g39-side-is ≡ 2100`,
`g39-rec-is ≡ 66052`). The mask `g39-dist` (`54`) named the missing arm
exactly: `●-dist` covered every control node and declined at the cat. THE
ARM IS WRITTEN — `Semilinear §8 Dist-go` now LIFTS a pair that lives INSIDE
one component of a concatenation through any member of the other — and the
same battery now measures `g39-cex-is ≡ 0`, `g39-stall-is ≡ 0`,
`g39-dist-is ≡ 63`: all six nodes publish, and with the TRUE minimum
(`g39-nd-is`: every node's record minimum is `0`). THE CONVERSE ITSELF
IS STILL OPEN: not
having a counterexample is not having a proof. The search at a cat now
reaches a pair INSIDE one component lifted through a member of the other,
and a pair that pumps BOTH components when each side offers a pumpable
member and the gap is `p₁ · k + p₂ · l` (Semilinear §9); a gap outside
that form, or at a component with nothing to pump (a single letter), is
still out of reach. REACHED AT REGEX LEVEL NOW, at a right of that shape
(§7 (40): `g40-dist-is ≡ 1` — the exact-distance rule publishes at the
two-pump cat and declines at its bounded-factor twin) — but at that node
the row answers through a zero arm (`g40-zrm-is ≡ 3`,
`g40-nd-is ≡ ( 1 ∷ 1 ∷ [] )`). §7 (41) locates that zero: it is NOT a
collision inside a component — at a cat whose components are both POSITIVE
(`g41-crec-is ≡ 1027`, `g41-czrm-is ≡ 0`) the cat still answers `0`
(`g41-rec-is ≡ 769`), and the record's own gap-0 pair splits the common
multiple of the two periods (`g41-zsp-is`: left halves `12` and `0`), the
pair the lemma `Semilinear ⊕-amb` constructs from the two pumps. So the
zero is the arm's own hypothesis, not an artefact of the example. Which leg
puts it there IS measured at that cat: `g41-rul-is ≡ 2` — the star-record
spectrum lift `●-goM-★` answers and the exact-distance leg declines (it would
need a right pair at the first factor's own minimum gap `2`); at the twin
node no leg publishes and the dispatch answers from the children
(`g41-rul2-is ≡ 0`). The PAIR half of that question is now a theorem for
the shape (Semilinear `cross-NRP`): two branch members at the balance length
plus a pump of the right star give an `NRP` of the cat with `keyN ≡ zero`,
via `seq₁` over the derivation-free `choice-lr`, the second tree ending in
the empty forest. What stays open is the RECORD half — that such a cat's
`KnownM-go` publishes the zero, for every pair of pumpable components and any
left shape — and whether arm (b) is therefore never the leg that decides a
row. The row half has now been measured as far as a sample measures
anything (`SumTests §7 (42)`, `(43)`): four two-pump cats, their components
chosen zero-free and the target gap chosen so no component can supply it
alone, all publish a KNOWN record with minimum `0` while every component
publishes a positive one; the shape that would let the arm decide — a
two-pump cat whose record the search leaves UNKNOWN — was built on purpose
at (43) and publishes `0` as well. Since the dispatch tries the right's
zero arm before `●-dist`, at every shape reached here the zero arm's
hypothesis holds wherever the arm's does, and no row is known where arm (b)
decides. The LEG is a different matter and is measured: `g42-rul1-is ≡ 3`
shows `●-dist` deciding one of these cats' own records, through the
single-component lift (arm (a)) rather than the two-pump arm — the arm in
question lives inside `Dist-go` at a concatenation, one level below where that
record is decided. PARTS OF THE GENERAL STATEMENT ARE THEOREMS NOW
(`Semilinear cat-zeroˡ`/`★-pair-at`/`two★-zero-pair`/`cat-min-zero`/
`two★-min-zero`, with `∪-pairˡ`/`two∪-zero-pair`/`two∪-min-zero` for unions):
at a cat of two factors that are stars over ε-free bodies, OR unions whose
left branch is such a star, a zero-gap ordered pair of the cat EXISTS, built
at the product of the two body lengths, and any minimal pair there has
gap `0`. That is the pair half, and
the record half read backwards — `MGP`'s minimality quantified over all
ordered pairs makes a built zero pin the number, and `zero-MGP` removes that
hypothesis: an `NRP`'s own side condition makes every gap `≥ 0`, so a pair at
`0` is minimal by `z≤n`, and `two★-MGP`/`two∪-MGP` supply `MGP` at those
shapes (`MGP-uniq` fixes its number). The minimum of those regexes IS `0`,
with no search in the statement. What no proof gives is still the same thing:
that `KnownM-go r` publishes — the `inj₂` no-pair verdict, by contrast, is now
refuted at those regexes, since `MGP r → NRP r`. The shared gap itself
is no longer a syntactic artifact either: `★-pair-len`/`two★-zero-at` take
ANY value the length description realises (`Sem-dec` decides it, `SumTests
§7 (48)` runs the decision and builds the pair at `12`, not at the product
`6`), so the least common value is in reach of the same machinery. The
SHAPES are no longer restricted to the factor named at the cat either:
`Semilinear Ctx`/`lift`/`pump-cat-zero`/`pump-cat-MGP` close pairs and
gaps under any finite wrapping by concatenations and unions — at a cat of
two factors that are stars over ε-free bodies UNDER SUCH A CONTEXT, the
minimum exists and is `0`; `SumTests §7 (50)` measures it at a cat whose
BOTH factors are concatenations with buried stars, where the search agrees
(`g50-status-is`: `mgapSC ≡ just 0`), and at a mixed union whose star is
the right branch — the two shape items (47) left open are closed. The
PAIR SPECTRUM is now pinned, not just the minimum: `cap-●ˡ`/`cap-●ʳ`
invert pairs back down through contexts whose other side is featureless
(no pair, one length — a letter), `keyN` preserved; at a wrapped star the
pair gaps are exactly the realised lengths in both directions, and the
engine's OWN published pair at a wrapped factor inverts to the star's pair
at the same gap while the descriptor decides those values and refuses the
next one (`SumTests §7 (51)`: `2`/`3` yes, `1` no). The case tree is now
complete and the MIX measured: `Inv-●`/`inv-cat-pair` and `Inv-+`/
`inv-+-der` show every pair at a `●` is a left pair times right members
or a `seq₂` descent, and every pair at a `+` descends or is the cross;
`mix-●` reads (39)'s counterexample cat record as `( 1 , 1 )` — a zero
that lives only in the balance between the sides (star period against a
length difference of 1), while the wrapped factors of (50) read as the
degenerate ends the `cap` lemmas already lower (`SumTests §7 (52)`). The
spectrum at a MIXED cat — a minimum over a sum of two semilinear sets —
stays undrawn. The case tree is now constructor-COMPLETE: `Inv-★`/
`inv-★-der` run the star's own split and `arm-★`/`mix-★` read a
published star record as collapsing (`0`) or needing a body pair (`1`);
`MinGap ★-der-diff`'s hypothesis `¬ RP m` is TIGHT — at the body
`( c c + d d )` the search publishes `just 0` at its star, the pair
reads `1`, and no forest witnesses that gap, while at a `¬ RP` body the
search's own pair reads `0`, exactly as `★-der-diff` proves
(`SumTests §7 (53)`). The zero case is now a CRITERION: `cat-zero-arms`
proves every zero pair of a cat is a zero pair of its right or a length
equation between a left ORDER pair and two right MEMBERS, and
`mix-zero` builds the converse; at (39)'s counterexample cat the
witnesses are built from the (52) descriptor bits (`1 + 5 ≡ 0 + 6`,
`refl`), the record exists and IS `0` unconditionally (`zero-MGP`, no
engine run), and the constructed pair classifies computably as the
mixed arm (`SumTests §7 (54)`). The criterion is now
DESCRIPTOR-DRIVEN: `★-mix-zero` consumes only `Sem` bits — `k` a
realized length of the left star's body, `B + k ≡ D` realized member
lengths of the right — and at (39)'s cat its inputs are exactly the
(52) bits via `from-yes`, re-deriving the same `0` by a third route
(`SumTests §7 (55)`). A PUMP feeds the criterion automatically:
`pump-★-zero` — a right that closed-shifts by `q` supplies its own
second witness, so the inputs shrink to two `Sem-dec` bits; at a fresh
node `a★ ● (b c d e)★`, where NEITHER side carries a zero inside, the
search publishes and the record is built descriptor-only
(`SumTests §7 (56)`). The NO SIDE has its first instance:
`★-neq-len`/`★-nozero` — no order pair of a pair-free-body star
relates equal-length trees — refutes BOTH arms of a hypothetical zero
at `g50-l` without the search (`SumTests §7 (57)`), meeting the
measured minimum `2` at the same node. And the NO side can never fire
at a star ● star: `★-★-zero` — the universal YES, `k = x·y` realized
by both stars — measured at a fresh node with search agreement
(`SumTests §7 (58)`). The EXACT zero-cases at a star-left cat with a
pair-free body are now proved in BOTH directions — `★-zero-cases`
(zero ⟹ right-zero ∨ meet) and `★-zero-if` (meet ⟹ zero) — and
measured at the (58) node, the gap computing to the predicted `6`
(`SumTests §7 (59)`). The star side of the meet is settled BOTH ways
as theorems (`★-gap-sem` + `★-forest`, `Sem-dec`-decidable), and the
RIGID-RIGHT no side is generalized (`★-zero-none`: a right whose
members all weigh the same and which has no pair forces NO zero at a
star-left cat) — measured at a fresh `c★ ● d` where the theorem and
the search's `just 1` agree (`SumTests §7 (60)`). And at BOUNDED
rights the meet is now DECIDED — `meet-bdd-dec` scans finite `Sem-dec`
bits under a bound certificate, `no` as a computation — with
`meet-MGP` turning YES into the record: both outcomes measured at
fresh nodes, agreeing with the search (`SumTests §7 (61)`). And the
ZERO of a star-left bounded-right cat is itself DECIDED
(`cat-zero-bdd?`: right-zero arm, meet arm, full NO — all three
measured, all agreeing with the search, `SumTests §7 (62)`). And the
CRITERION LINE NOW READS THE ENGINE'S OWN CLASSIFICATION:
`cat-zero-side?` consumes the `Sem-side` descriptor (`side-form?` —
period iterator transported through `∪`/`⊕`, or merged bound `⊔`/`+`),
runs the (62) scan at a bound and CONSTRUCTS the meet at a period
(`meet-pmp` at `k = p · d`): at periodic rights the meet NEVER FAILS,
the zero always EXISTS (`cat-zero-pmp`); measured YES at fresh
`( p q ) ★ ● ( g h ) ★` with the search at `just 0`, and (61)'s two
nodes re-driven by the computed descriptor give the same NO/YES
(`SumTests §7 (63)`). And THE CRITERION NOW RUNS WITH ALL DATA
COMPUTED: `cat-zero-pmp-go` needs NO hypotheses — the no-pair
certificate is the negative answer of the engine's `rp?` (`Descend RP`
IS the Σ over `⊢ _ >ᵍ _`), the members-≥-1 bound is `StarBound
len≥1` — and `SumCompose ●-min-★meet-go` runs it as a SEARCH RULE:
the constructed pair goes to `zero-MGP` (a gap-0 pair is
automatically minimal), so a criterion zero is a PUBLISHED record, and
the `●` dispatch gains a NINTH rule at the end of the tail. THE
MEASUREMENT IS HONEST ABOUT SHADOWING (attribution masks per node,
`SumTests §7 (64)`): the rule ANSWERS at the periodic right
`( ( a b ) ★ ● ( c d ) )` whose own record carries NO zero, and the
node publishes `just 0` — but the exact-distance rule `●-dist` also
answers there, earlier in the list; at a star over a pair-carrying
body the right-zero arm fires first; at a bounded right the rule
declines BY DESIGN and (62)'s decision, re-driven by the computed
descriptor bound and the engine's `rp?`, says NO — agreeing with the
`just 2` the star-scan publishes. The class where the new rule WOULD
be the only route is named: a right `Sem-side` describes WITH A
PERIOD while `Dist-go` declines on it. AND IT IS FOUND (next
increment, `SumTests §7 (65)`): by the SIDE theory — `∪-merge`
merges two pumps into one `sdd-pmp`, `⊕-merge` passes a pump
through a bounded factor, so the only described form `●-mult`'s own
pmp clause (the SAME meet, built by `repl b₀ q`) does not answer is
the `sdd-cat` catch-all — the right
` ( ( a ) + ( b ⋯ g )★ ) ● ( h i j ) ` has Side `sdd-cat(sdd-sum,
bdd 3)`, its tree lengths {3,4} ∪ {3,9,15,…} make the left's
balance 2 UNREALIZABLE (measured: `●-dist` declines), and the
attribution mask is 510: EVERY rule declines EXCEPT `●-min-★meet-go`
— which publishes `just 0` as the FIRST rule at the node; the
disablement probe shows the node is otherwise `KnownM-go ≡ nothing`.
A don't-know, decided by the criterion's construction — with its
SCOPE pinned by the next increment (`SumTests §7 (66)`): the
headline at that very node published NO (a ShortPair
deficit witness and a LongPair, both POSITIVE; `short→noniso₁`)
and the SAME verdict stands with the rule disabled — the pair-form
machinery reaches the node without the M record. What the rule
extends is THE MINIMUM RECORD (`KnownM-go`/`mgapSC`/`zeroMin-go`): the
record domain, exactly where the headline's partial procedure is
blind. THE HEADLINE'S OWN GAP IS NOW ONE TYPE (two increments):
`SumDriver Row★-core` + `●-row★-reduce : Row★-core → ●-Row★` unfold
`KnownM-go`'s `●` clause to a single residual case — related left,
published records both sides, `●-goM` AND the bridge declining — and
that case is exactly the shape of every don't-know the batteries
measured (the (65) node pre-rule, the (39) pair). THE CASE THEN
SHARPENS TO ONE DECLINE (`Row★-core-free` +
`●-row★-reduce-free`): the left's record reaches the record-level list
only at the two ZERO arms (whose shapes `●-row★-0ˡ`/`●-row★-flat`
already settle), at `●-goM-flat`, and at `●-dist`'s pair pool where a
record can only ADD a pair (`●-or-second`); the pair-set scan is
record-free (`●-min-pair-go-record-free`) and so, by signature, are the
star rules — while the bridge runs the whole list with NO left record.
So a don't-know at such a node is witnessed by a single decline: the
bridge's. Measured: the bridge ANSWERS at every node of the (64)
family (§7 (68), `g68-rn ≡ 7`) — matching the (64) masks, whose
answering arms are all record-free. Proving `Row★-core-free` — or
finding a node where it fails — is now the headline's remaining
question. (ANSWERED AT (89): a failing node was FOUND —
`g89-cex✗`; the surviving open form is the two-hypothesis
`Row★-core`, see (103).) That decline has now been DISCHARGED on the first node
class: the bare-star left over a BOUNDED right. At that shape the
bridge is not a recursion but the record-free chain at the star's
STRUCTURAL pair (`●-min-★rn-base★`); two of that chain's arms are
closed by general lemmas (`●-min-★rn★-zero`, `●-min-★rn★-block`), and
§6.2's star-spectrum search publishes for EVERY body over a bounded
right (§7 (69), `g69-★over`), refuting the decline at `g64-n1`
(`g69-free1`). The class boundary is computed (`g69-bnd?` reads
`bounds`), and it says the other two (64) rights — starred, hence
`inj₁` — lie outside it. What §7 (70) adds is exactly there: at those
two UNBOUNDED nodes the two general lemmas' HYPOTHESES hold (the
exact-distance block answers at `g64-n3`, the right's own gap-zero
minimum at `g64-n5`), so the bridge's publication there is DERIVED —
the residual is discharged at every node of the (64) family, and the
don't-know shape is now measured empty on a whole family rather than a
single node. §7 (71) turns that discharge into a RECURSION STEP: the
bridge's own `●` clause yields a composition law
(`●-min-★rn-spine` — publishing legs, publishing node), and the law
covers a NEW node class, padded-star lefts with one or two spine
factors, whose inner legs run over the ACCUMULATED right the
recursion builds — a right the class decider also calls bounded, over
which §6.2's scan is total for every body (§7 (71), `g71-★over`).
§7 (72) removes the SHAPE restriction from the statement itself: the
bridge is Maybe-valued, so ONE equation about the bridge call at ANY
left carries the whole discharge (`●-min-★rn-witness` — `Row★-core-
free`'s `h` read the other way), and it is run at a class (71) had
named as open terrain, SUM-node lefts `(a + b) ● s`: witnesses exist
at all three measured nodes and the don't-know is refuted at each;
the nine-rule picture reads what answers where (the exact-distance
block at the bounded node, mask 63; the seq/tail arms over the
starred right, 159; the star-spectrum, seq and tail arms at the
zero-free right, 191). The cost of the general form is honest: the
content moves entirely into PRODUCING the witness, and at these
nodes that is computation, not law — the `+` clause still has no
leg-level law. §7 (78) closes the RIGHT side of the row on a class, and
the class is a TEST: right factors whose OWN record carries a gap-ZERO
minimum (`zeroMin-go ks`/`zm?`). At such a right the bridge never
declines — the proof recurses along the bridge's own clauses
(`●-rn-go-0`), and the `+` arm goes through because the class is
INVARIANT under that descent: the right factor is the same `s` in both
branch calls. The corollary then asks nothing about the left factor,
not even that its record exists (`●-row★-rn-0`). (78) stopped at the
bridge's `●` clause, whose second call reads the PRODUCED accumulator
as right factor, and named the one step needed (`Closure-0`); (79)
PROVES it by changing the FORM of the class: as `ZeroGap` — the
LANGUAGE carries an ordered pair at gap zero — padding carries the class
across any factor (`ZeroGap-●ʳ` is `nrp-●ʳ-pad` plus `gap-●-pad`, and
that equation IS key-preservation, so no shape computation is asked),
and a record of such a language passes the test because its own
minimality field bounds its minimum by that pair (`zeroMin-go-yes`); the
two forms agree in both directions (`zeroMin-go-witness`). So the class
theorem holds at EVERY left and the corollary retires all twenty §7
(34) bits, and the residual of the row is now ONE kind: a right whose
minimum is POSITIVE. (80) TURNS THAT INTO A CLASSIFICATION. A right
factor's verdict is one of three kinds — `inj₂` (no related pair),
`inj₁` at gap-ZERO minimum, `inj₁` at POSITIVE minimum — and §7 (80)
computes it (`g80-kind`). The middle kind is (79); the first is settled
by its OWN test and nothing else: `flatVal-go s ≡ just` is a recursion
over the syntax with no star clause, so it builds star-freeness
(`flat?-sf`), the star-free totality publishes the record
(`flat?-known`), and `●-row★-flat-0` is the row at that class with the
right's record hypothesis REMOVED (`flat?-¬zm` shows the classes are
disjoint — an `inj₂` right can never feed the zero test, which is
exactly the engine (79) runs, and why it keeps the left's record). So
the row needs `Row★-core-free` at kind (iii) only. What stays open is the GENERAL form of that discharge: no
single predicate for the chain's arms is statable (a with-application
is not a term), and the third arm's class totality needs a BOUNDED
right, because over a pump the arm's question is the body's own pair
difference; the bridge's `+` clause has no two-leg law at all (its
case tree continues into the whole chain, `Missing with-clauses`).
What stays open on this line: rights the
descriptor cannot describe (`Sem-side ≡ nothing`), and `rz?` at
bounded rights, still a hypothesis argument. Deciding the arms at arbitrary described cats —
membership in a left pair spectrum, the member-difference meet as a
decision — stays open. What
stays open besides is the search's own totality at a given cat, a factor whose
pump is not a star at all, and the reason the general `Pump`-side
statement is not simply a corollary of the semantics: lengths give
MEMBERS while pairs need a DERIVATION at a pump position
(`Semilinear §9`). The row-level mask measurement at these cats also stays out of
reach — it exceeds the build budget (past 7 min at a 10 GB heap at (41)'s
node).

At `+` the decompositions of Descend §2 are IFFs (`sp-+→`/
`lp-+→` and the converse embeddings) and the cross question is
decided by `crossShort?` — so a `+` node is DECIDED whenever both
children are. At `●` the descents `descend-●`/`descendLP-●` are IFFs
as well, and the residual is settled by the status of the LEFT factor:
`KnownM-go l = just (inj₁ mgp)` feeds MinGap `resid-●?`, exact at the
MINIMAL pair (its no-side is `resid-no`), and `just (inj₂ ¬nrp)`
refutes the residual because `ShortResid● l s` projects to an `NRP l`
(`shortResid→nrp`); on the long side the SAME two legs run — `KnownD-go l =
just (inj₁ dgp)` feeds the exact DUAL test `residLP-●-go` (MinGap §6)
and `just (inj₂ ¬dnp)` refutes the residual through `longResid→dnp`. At `★`
the normal forms reduce a witness to the body or to
`NormShort`/`NormLong`, and BOTH normal forms carry their leg's fuel
(`ns→fuel`, `nl→dnp`) — so a refutation of the fuel (`KnownM-go m =
just (inj₂ ¬nrp)`, `KnownD-go m = just (inj₂ ¬dnp)`) refutes the
residual, and the fuel itself builds the witness (`sp-★-←nrp`,
`lp-★-←dnp`).

An ORACLE never stalls at a STAR-FREE regex: `sfM`/`sfD` are TOTAL in
the record type — the search's `none` case IS the empty-family verdict
(`¬nrp`, `¬dnp`) — and every structural dispatch falls through to them
through `sfM-go`/`sfD-go`. So a `nothing` below always sits above a
STAR-CONTAINING node.

`nothing` is a DON'T-KNOW and it occurs exactly where an input oracle
stalls: at `●` on the SHORT side when `KnownM-go l = nothing` (the §8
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
`residLP-fit?`, SumDriver `lp-●-go`). AT A STAR-CONTAINING LEFT the
pair list cannot be enumerated, and the clause DOES decline there —
§7 (31) forces six such lefts — but the decline is not a gap: a LONGER
minimal pair IS a `LongPair` of the left (MinGap `residLP-●-go-ok`), and
`long?` reads the residual only in the branch where the left has
answered `no`, which is exactly the hypothesis that rules the shape
out — `lp-●-resid-go-¬LP` is that refutation and the leg reads the test
through it. So the LONG LEG HAS NO DON'T-KNOW: `long?` answers at
EVERY regex, with no row and no star-free
proof; at `★` the body's status or fuel is likewise never needed
(`KnownD-known`), and the refutation side of the test
carries no proviso either way (MinGap `residLP-no`). The
last don't-know of the M-driver was on the SHORT side, where the
left's `MGP` status is what is missing (§8, TOTALITY-M); the row
machinery of this section closed it. (148) names this paragraph used to
give for the long leg — `dec-Long?`, `dec-Long?-total`, `minDnp?-rec` —
were the partial leg, its decline refutation and one of its clause
lemmas; they are removed, and what §7 (31) measures, `lp-●-resid-go`
declining at six star-containing lefts, is unchanged.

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
sp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (sp-+←ˡ {l} {s} {loc} w)
sp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l + s ` loc ) → ¬ ShortPair s
sp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (sp-+←ʳ {l} {s} {loc} w)
sp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair l
sp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (sp-●-←ˡ {l} {s} {loc} w)
sp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair ( l ● s ` loc ) → ¬ ShortPair s
sp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (sp-●-←ʳ {l} {s} {loc} w)
sp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ ShortPair ( m * nε ` loc ) → ¬ ShortPair m
sp-no-★ {m} {nε} {loc} ¬w w = ¬w (sp-★-←ˡ {m} {nε} {loc} w)
lp-no-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair l
lp-no-+ˡ {l} {s} {loc} ¬w w = ¬w (lp-+←ˡ {l} {s} {loc} w)
lp-no-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l + s ` loc ) → ¬ LongPair s
lp-no-+ʳ {l} {s} {loc} ¬w w = ¬w (lp-+←ʳ {l} {s} {loc} w)
lp-no-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair l
lp-no-●ˡ {l} {s} {loc} ¬w w = ¬w (lp-●-←ˡ {l} {s} {loc} w)
lp-no-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair ( l ● s ` loc ) → ¬ LongPair s
lp-no-●ʳ {l} {s} {loc} ¬w w = ¬w (lp-●-←ʳ {l} {s} {loc} w)
lp-no-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ¬ LongPair ( m * nε ` loc ) → ¬ LongPair m
lp-no-★ {m} {nε} {loc} ¬w w = ¬w (lp-★-←ˡ {m} {nε} {loc} w)

-- Purpose: the residual records project to the fuel of their leg: a
--   `ShortResid●` head pair IS an `NRP` of the left factor (its first
--   three fields), a `LongResid●` head pair IS a `DNP` of it — so a
--   refutation of the fuel refutes the residual.
-- Used by: sp-●-resid-go, lp-●-resid-go.
shortResid→nrp : ∀ { l s : RE } → ShortResid● l s → NRP l
shortResid→nrp ( u₁ , ( v₁ , ( d₁ , ( le , _ ) ) ) ) = u₁ , ( v₁ , ( d₁ , le ) )
longResid→dnp : ∀ { l s : RE } → LongResid● l s → DNP l
longResid→dnp ( u₁ , ( v₁ , ( ¬d₁ , ( ¬e , _ ) ) ) ) = u₁ , ( v₁ , ( ¬e , ¬d₁ ) )

-- helper: irreflexivity of the strict order on ℕ (the record length
--   fields are instantiated by the SAME tree in the equal-head case).
-- Used by: nl→dnp-t; the LONG LEG `long?` at ε and at a letter.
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
-- Used by: the SHORT LEG `short?` and the LONG LEG `long?` (the
--   partial pair tests that also read these were removed in (148)).
sp-+-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ CrossShort l s
  → ¬ ShortPair ( l + s ` loc )
sp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with sp-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

sp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ ShortPair l → ¬ ShortPair s → ¬ ShortResid● l s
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
lp-+-no {l} {s} {loc} ¬l ¬s ¬cx w with lp-+→ {l} {s} {loc} w
... | inj₁ w′        = ¬l w′
... | inj₂ (inj₁ w′) = ¬s w′
... | inj₂ (inj₂ cx) = ¬cx cx

lp-●-no : ∀ { l s : RE } { loc : ℕ }
  → ¬ LongPair l → ¬ LongPair s → ¬ LongResid● l s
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
--   through the exact dual test `residLP-●-go` (MinGap §6) — plus the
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
--   the LONG LEG reaches that case through the left child's OWN
--   `yes` witness, not through the residual (148 removed the partial leg
--   `dec-Long?` and, with it, the `minDnp?` fuel probe it read at `★`,
--   carries no proviso in either leg (MinGap `residLP-no`).
-- NAMING (`-go`, not `?`, per the rule of `IsoCheck` §0): the INNER
--   result IS a `Dec` — `resid-●?` decides the residual whenever the
--   left's status is in hand — but this function asks for that status
--   first, and `nothing` reports WHERE the question could not be formed:
--   the left's `KnownM-go` declined. `sp-●-resid-go-known` proves that never
--   happens, which is exactly why the caller reads it through `from-just`.
-- Used by: `sp-●-resid-go-known`, and read through `from-just` by the
--   SHORT LEG `short?` (`cgp.robust.greedyposix.IsoCheck`, 143). The
--   partial leg `dec-Short?` and its `●` clause lemma read it too until
--   (148) removed them.
sp-●-resid-go : ∀ { l s : RE } → Maybe ( Dec ( ShortResid● l s ) )
sp-●-resid-go {l} {s} with KnownM-go l
... | just (inj₁ mgp) = just (resid-●? {l} {s} mgp (bounds s))
... | just (inj₂ ¬nrp) = just (no (λ ts → ¬nrp (shortResid→nrp ts)))
... | nothing = nothing

-- the min-gap record first (cheap), and where that exact test stalls
--   (a minimal pair WITHOUT the residual's shape) the FIT record at a
--   star-free left (see the header above).
lp-●-go : ∀ { l s : RE } → ( dgp : DGP l ) → Maybe ( Dec ( LongResid● l s ) )
lp-●-go {l} {s} dgp with residLP-●-go {l} {s} dgp (bounds s)
...   | just d = just d
...   | nothing with sf? l
...     | yes sf = just (residLP-fit? {l} {s} sf (bounds s))
...     | no ¬sf = nothing

-- the D-side TWIN of `sp-●-resid-go`: ask for the left's status, then
--   decide the residual from the record (`lp-●-go`, which tries the exact
--   test `residLP-●-go` and, where that stalls, the FIT one) or refute it
--   from the `inj₂` proof. Same `-go` shape, same reason: `nothing` says
--   `KnownD-go` declined, a position `KnownD-known` rules out.
-- Used by: `lp-●-resid-go-¬LP` and the LONG LEG `long?` (IsoCheck).
lp-●-resid-go : ∀ { l s : RE } → Maybe ( Dec ( LongResid● l s ) )
lp-●-resid-go {l} {s} with KnownD-go l
... | just (inj₁ dgp) = lp-●-go dgp
... | just (inj₂ ¬dnp) = just (no (λ tl → ¬dnp (longResid→dnp tl)))
... | nothing = nothing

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
-- Used by: ᵖ→ᵍ (the posix→greedy half of the Iso certificate),
--   `¬DNP→Uniq` (THIS module), SumTests §7.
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
-- Used by: `dec-Iso` (`cgp.robust.greedyposix.IsoCheck`); the
--   partial headline `dec-Iso?` that also read these went in (148).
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

```

(127) MOVE: the DEC layer named at the head of this section — the
three tests, the bridge, the star-free case and the extraction
`dec-Iso` — now lives in the module `cgp.robust.greedyposix.IsoCheck`,
which imports THIS module; the predicate `Iso` itself lives in
`cgp.robust.greedyposix.Iso`, next to `ShortPair`/`LongPair`;
the verdict probes in `cgp.robust.greedyposix.test.IsoDecProbe`. What
THIS section keeps is everything the decision consumes: the status
records and their totality proofs, the residual tests, the
certificate construction `ᵍ→ᵖ`/`ᵖ→ᵍ`, and the row machinery
`●-Row★`/`Row★-core`/`Row★-core-all`.

### TOTALITY: every regex gets a D record (`KnownD-go r ≢ nothing`)

The §7 (15) audit asked whether `KnownD-go` ever answers `nothing`. It
never does — `KnownD-known` below proves it for EVERY regex, by
structural induction through the dispatch: the `+` clause composes, the
`★` clause publishes (`dgpZ-★`), and the `●` clauses publish through
their own dispatches plus the shared TAIL. The induction needs three
exactness facts about the DESCENT, and the tail needs the records taken
APART:

* a related pair of the left is always a DNP pair of a `●`-left
  (`RP→DNP`), so an EMPTY left verdict means a single-tree left
  (`¬DNP→Uniq`) — exactly the shape `●-goD`/`dgp-●ʳ` transports;
* `dnp-go` answers NOTHING only at a single-tree STAR-FREE regex
  (`dnp-go-chain`) — which is exactly what `●-goD-flat`'s `uniq?` test
  then decides;
* a factor with NO single flat length carries a DNP pair
  (`not-flat→dnp`) — so the tail's FIT/MIN/PAIR chain never faces a
  right record that says "no pair" at a NON-single-valued right: that
  combination cannot happen, and `●-tail-noR` closes it directly.

The tail lemmas take the right factor's THREE COMPUTED inputs
(`flatVal-go s`, `bounds s`, `minTree s`) as PARAMETERS — the same values
`KnownD-go` passes to `●-goD-tail`. This is not cosmetics: an Agda
with-clause refines only occurrences ALREADY EXPOSED in the goal —
unfolding a call exposes its FIRST group's scrutinees, and a term
inside a helper's selected clause BODY appears only after the group
that selects that body has been matched. So a proof driven through
`●-goD-tail` must abstract one definition layer at a time, and
`bounds s`/`minTree s`, read by THREE rules at three depths, would
reappear unrefined at the second reading. With the values as
parameters the proof splits them ONCE, in the defining clauses, and
every rule then matches on a value the proof has already seen — and
`●-known` below mirrors the `KnownD-go` case tree literally: one
with-level per dispatch level, matching only terms the previous
patterns exposed (this is also why its clause heads are written in
full: sibling groups sharing a count mis-associate under dot-syntax),
and `KnownD-go s` is matched only WHERE the rules ask for the record.
The records are taken apart the same way: the tail's tests read only
the two PAIRS (`keyD` of the published pairs) and the three computed
values — no test reads a record's minimality proof.

```agda
-- helper: the head of a `just` refutes an equation with `nothing`.
-- Used by: every `nothing`/`just` clash in this file, the battery, and
--   the decision layer (`dec-Iso?-known`).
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
--   recursion — no equation about a stuck `dnp-go` call is ever asked.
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

-- Purpose: `dnp-go` says NOTHING only at a single-tree STAR-FREE regex:
--   the `+` and `★` steps never answer nothing, at `●` a CHILD pair
--   lifts (`dnp-●-go`), and two nothing verdicts compose (`uniq-●`,
--   `sf-●`). The pair is what the `●` D tail needs at the right, so
--   this closes the tail's `uniq?`-declined case (`huq`).
-- Used by: dnp-go-chain-● (THIS module).
dnp-●-go-neverˡ : ∀ { l s : RE } { loc : ℕ } ( p : DNP l ) ( vs : Maybe (DNP s) )
  → ¬ ( dnp-●-go {l} {s} {loc} (just p) vs ≡ nothing )
dnp-●-go-neverˡ ( u , ( v , ( ¬e , ¬d ) ) ) vs ()

dnp-●-go-neverʳ : ∀ { l s : RE } { loc : ℕ } ( q : DNP s )
  → ¬ ( dnp-●-go {l} {s} {loc} nothing (just q) ≡ nothing )
dnp-●-go-neverʳ ( u , ( v , ( ¬e , ¬d ) ) ) ()

dnp-★-go-never : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ } ( v : Maybe (DNP m) )
  → ¬ ( dnp-★-go {m} {nε} {loc} v ≡ nothing )
dnp-★-go-never (just p) ()
dnp-★-go-never nothing ()

dnp-go-chain-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( dnp-go l ≡ nothing ) → Uniq l × StarFree l )
  → ( hs : ( dnp-go s ≡ nothing ) → Uniq s × StarFree s )
  → ( en : dnp-go ( l ● s ` loc ) ≡ nothing )
  → Uniq ( l ● s ` loc ) × StarFree ( l ● s ` loc )
dnp-go-chain-● {l} {s} {loc} hl hs en with dnp-go l | dnp-go s
... | just p | _ = ⊥-elim (dnp-●-go-neverˡ p (dnp-go s) en)
... | nothing | just q = ⊥-elim (dnp-●-go-neverʳ q en)
... | nothing | nothing
    = ( uniq-● (proj₁ (hl refl)) (proj₁ (hs refl))
      , sf-● (proj₂ (hl refl)) (proj₂ (hs refl)) )

dnp-go-chain : ( r : RE ) → ( en : dnp-go r ≡ nothing ) → Uniq r × StarFree r
dnp-go-chain ε _ = ( uniq-ε , sf-ε )
dnp-go-chain ( $ c ` loc ) _ = ( uniq-$ , sf-$ )
dnp-go-chain ( l + s ` loc ) en = ⊥-elim (just≢nothing en)
dnp-go-chain ( l ● s ` loc ) en = dnp-go-chain-● (dnp-go-chain l) (dnp-go-chain s) en
dnp-go-chain ( m * nε ` loc ) en = ⊥-elim (dnp-★-go-never (dnp-go m) en)

-- Purpose: the exact decision form of `dnp-go`: `just` supplies a witness,
-- and `nothing` yields `Uniq`, contradicting the distinct trees in a DNP.
dnp? : (r : RE) → Dec (DNP r)
dnp? r with dnp-go r in eq
... | just p = yes p
... | nothing =
  no (λ { (u , (v , (¬e , _))) →
    ¬e (proj₁ (dnp-go-chain r eq) u v) })

-- Purpose: a factor WITHOUT one flat length carries a DNP pair: at `+`
--   unconditionally (`dnp-+`), at `●` by padding either factor's pair
--   (`dnp-●ˡ-pad`, `dnp-●ʳ-pad-self`), at `★` by the empty forest
--   against one tree (`dnp-★`). This is the EXACTNESS of `flatVal-go`:
--   its `nothing` is evidence, not a shrug.
-- Used by: not-flat→dnp (THIS module).
not-flat→dnp-● : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( flatVal-go l ≡ nothing ) → DNP l )
  → ( hs : ( flatVal-go s ≡ nothing ) → DNP s )
  → ( en : flatVal-go ( l ● s ` loc ) ≡ nothing )
  → DNP ( l ● s ` loc )
not-flat→dnp-● {l} {s} {loc} hl hs en with flatVal-go l | flatVal-go s
... | nothing | _ = dnp-●ˡ-pad {l} {s} {loc} {anyTree s} (hl refl)
... | just _ | nothing = dnp-●ʳ-pad-self {l} {s} {loc} {anyTree l} (hs refl)
... | just _ | just _ = ⊥-elim (just≢nothing en)

not-flat→dnp : ( r : RE ) → ( en : flatVal-go r ≡ nothing ) → DNP r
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
--   the pair of `dnp-go s` or the YES of `uniq? s` (a single-valued
--   right whose search found nothing is SINGLE-TREE, and `huq` says
--   its NO contradicts `dnp-go-chain`); the star-free search takes the
--   YES of `sf? (l ● s)`; the FIT rule takes the UNBOUNDED range (the
--   `absorb-tree` exists) and the YES of `fit-test?`; the MIN rule
--   takes the YES of `R ≤? L ∸ M`; and the PAIR rule publishes at
--   BOTH answers of `R ≤? L ∸ (M ∸ m)`. The three computed inputs are
--   parameters, split ONCE here (see the section prologue).
-- Used by: KnownD-known (via ●-known).
●-tail-pair : ∀ { l s : RE } { loc : ℕ }
  → { pL : DNP l } → ( bL : MinRec l pL )
  → { pS : DNP s } → ( bS : MinRec s pS )
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( fvs : Maybe ( Σ[ n ∈ ℕ ] ( flatVal s n ) ) )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₁ ( pS , bS ))) fvs bs ms ≡ nothing )
  → ⊥
●-tail-pair {l} {s} {loc} {pL} bL {pS} bS huq (just ( n , fv )) bs ms e
  with dnp-go s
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
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( bs : Unbounded s ⊎ ( Σ[ j ∈ ℕ ] Σ[ v ∈ U s ]
             ( MaxLen s j × length (proj₁ (flat {s} v)) ≡ j ) ) )
  → ( ms : Σ[ i ∈ ℕ ] Σ[ u ∈ U s ]
             ( MinLen s i × length (proj₁ (flat {s} u)) ≡ i ) )
  → ( e : ●-goD-tail {l} {s} {loc} (just (inj₁ ( pL , bL )))
                       (just (inj₂ ¬ns)) fvs bs ms ≡ nothing )
  → ⊥
●-tail-noR {l} {s} {loc} {pL} bL ¬ns (just ( n , fv )) hnf huq bs ms e
  with dnp-go s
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
  → ( hl : ( KnownD-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD-go s ≡ nothing ) → ⊥ )
  → ( e : KnownD-go ( l + s ` loc ) ≡ nothing ) → ⊥
+-known {l} {s} {loc} hl hs e with KnownD-go l | KnownD-go s
... | nothing | _ = hl refl
... | just _ | nothing = hs refl
... | just _ | just _ = just≢nothing e

★-known : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( eh : ( dnp-go m ≡ nothing ) → StarFree m )
  → ( e : KnownD-go ( m * nε ` loc ) ≡ nothing ) → ⊥
★-known m nε loc eh e with sf? m
★-known m nε loc eh e | no ¬sf with dnp-go m
★-known m nε loc eh e | no ¬sf | nothing = ¬sf (eh refl)
★-known m nε loc eh e | no ¬sf | just _  = just≢nothing e
★-known m nε loc eh e | yes sf with dgpSR m sf
★-known m nε loc eh e | yes sf | found _ _ _ _ = just≢nothing e
★-known m nε loc eh e | yes sf | none _ = just≢nothing e

-- The case tree MIRRORS the dispatch level by level, matching only
--   terms the previous patterns have already EXPOSED: `KnownD-go s` is
--   deliberately NOT matched with the children (its occurrences must
--   stay visible for the tail, and its `nothing` answer is closed by
--   `hs` exactly where the dispatch asks for the record).
●-known : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownD-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownD-go s ≡ nothing ) → ⊥ )
  → ( huq : ( dnp-go s ≡ nothing ) → Uniq s )
  → ( e : KnownD-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-known {l} {s} {loc} hl hs huq e with KnownD-go l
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
    | nothing with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal-go s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | no ¬ul
    | nothing | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal-go s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | no ¬rl | inj₁ ( pL , bL ) | yes ul
    with KnownD-go s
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
    with KnownD-go s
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
    with ●-goD-0ʳ {l} {s} {loc} ( KnownD-go s )
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | just _
  = just≢nothing e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    with KnownD-go s
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | nothing = hs refl
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₁ ( pS , bS ))
  = ●-tail-pair {pL = pL} bL {pS = pS} bS huq (flatVal-go s) (bounds s)
                (minTree s) e
●-known {l} {s} {loc} hl hs huq e | just kl | yes rp | inj₁ ( pL , bL ) | nothing
    | just (inj₂ ¬ns)
  = ●-tail-noR {pL = pL} bL ¬ns (flatVal-go s) (not-flat→dnp s) huq
               (bounds s) (minTree s) e

-- Purpose: EVERY regex gets a D record: `KnownD-go r ≡ nothing` is
--   absurd for every `r`. This RETIRES the §7 (15) audit as a
--   question — the audit's five shapes are instances (SumTests §7 (16)) — and
--   it says what the DON'T-KNOW paragraph of the `KnownD-go` header used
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
-- Used by: `lp-●-resid-go-¬LP` (the decision module,
--   `cgp.robust.greedyposix.IsoCheck`) and THROUGH it the
--   LONG LEG `long?` there (144, via its `knownD?`),
--   the SumTests §7 (16) checks
--   and the §7 (31) `lp31-D*` anchors.
KnownD-known : ( r : RE ) → ( e : KnownD-go r ≡ nothing ) → ⊥
KnownD-known ε ()
KnownD-known ( $ c ` loc ) ()
KnownD-known ( l + s ` loc ) e = +-known (KnownD-known l) (KnownD-known s) e
KnownD-known ( l ● s ` loc ) e = ●-known (KnownD-known l) (KnownD-known s)
    ( λ en → proj₁ (dnp-go-chain s en) ) e
KnownD-known ( m * nε ` loc ) e
  = ★-known m nε loc ( λ en → proj₂ (dnp-go-chain m en) ) e
```

### TOTALITY-M: the driver, the rows, and the row THEOREM (the capstone `Row★-core-all` closes the last row)

The twin of `KnownD-known` IS proved outright: `KnownM-known` of
`cgp.robust.greedyposix.IsoCheck` (143) is the driver `KnownM-known-sf`
INSTANCED at `●-row★-reduce Row★-core-all`, and `Row★-core-all` — the
capstone of this section, the (124) shape dispatch through the
decidable `RowCover?` — is a THEOREM, not a hypothesis. So the M-status
never declines at ANY regex, with no hypothesis stated, exactly as the
module header's STATUS paragraph records. WHAT THIS SECTION PRESERVES
is the construction, which is what stood between the two proofs: the D
tail was one shared numeric chain (`●-tail-pair`/`●-tail-noR`), while
the M `●` chain is longer (zero rules, the exact-distance search, the
spectrum scan, five record scans, the pair-set scan) and its
completeness was reached by an audit that ended in the capstone. The
bullets below are the DATED steps of that build, in order: the
structural induction set up as a driver with two row hypotheses; the
rows closed outright (star, derivation-free left, star-free fallback);
the first hypothesis closed (blanket `+-row`, no hypothesis) — the
headline of THAT increment; the last row narrowed, measured, and closed
by the shape-class dispatch below the capstone. READ THOSE BULLETS AS
LOGS: their "NOT yet"/"sole open target" phrasings are dated to their
increments; the current state is this paragraph, the STATUS note at the
header, and the capstone.

* ε and $ answer the star-free fallback (absurd patterns: the
  dispatch reduces to `just` there);
* the STAR row is closed outright (`★-knownM`): `mgpZ-go` computes the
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
witness the core search `CT-go` transports — lifted by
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
  itself is total on sides in hand: `spine-of-go-known`,
  `mon-side-known`.)
* the WINDOW-LEAF TOTALITY: PROVED (Semilinear §8/§9):
  `WindowS-go-just` — every pair of sides in hand gets an answer —
  lifting through `WindowSide-go-just` to
  `below-go-just`/`minDiff-ub-go-just`: `minDiff-ub-go` never answers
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
* THE ONLY PROOF GAP: the RELATED-left `●` row AT A STAR-CONTAINING
  NODE — the star-position analysis (a refuted chain forces a star in the left or the right, and every
  shape of it is covered by a record scan or reads 0 by
  zero-propagation — the §7 (21)–(22) audit, promoted to a proof).
  `KnownM-known` instantiates at `+-row` and the `●` row; `KnownM-known-sf`
  (next bullet) instantiates at `+-row` ALONE, so totality now reduces
  to that row restricted to nodes the engine's own `sf?` marks as
  star-containing.
* THE STAR-FREE HALF OF THAT ROW IS CLOSED (this increment):
  `KnownM-go-sf` — `KnownM-go` publishes at EVERY star-free regex, the
  docstring claim "a star-free regex ALWAYS gets a verdict" promoted to
  a theorem. It rests on the SHAPE of the related-left chain: it ENDS
  in the exact search, `●-goM` → `●-goM-r` → `●-goM-r0` → `●-goM-d` →
  `sfM-go ( l ● s ` loc )`, and the five record scans of §6.2 run
  AFTER that search, never instead of it. The four fall-through lemmas
  `●-goM-d-sf`, `●-goM-r0-sf`, `●-goM-r-sf`, `●-goM-sf` turn a
  `nothing` out of any one of them into a `nothing` out of `sfM-go` —
  the chain never SKIPS the exact search — and `sfM-go-nothing` reads
  that as "this regex has a star". So at a star-free node the chain
  answers, and the re-association dispatcher of §6.2-quinquies, which
  the oracle consults only after it, needs no argument.
  CONSEQUENCE FOR THE DRIVER: `KnownM-known-sf` — the structural
  induction with ONE hypothesis, the related-left row asked ONLY at a
  node where `sf? ( l ● s ` loc ) ≡ no ¬sf` (`sf?` decides which).
  A don't-know can therefore only be a `●` node with a RELATED left
  and A STAR INSIDE IT: that is the first theorem of the star-position
  analysis, and it confines the search for a counterexample to the row
  to those nodes. §7 (29) reads the theorem back at the (28) shape
  with its star replaced by letters — same dispatch levels, star-free,
  and there the exact star-free search the chain ENDS IN builds the
  node's record.
* THE ROW IS NOT REFUTED, AND ONE MORE SHAPE IS COVERED (the previous
  increment, §7 (28), the module `cgp.robust.greedyposix.SumRow`):
  the shape first probed as a don't-know —
  ` ( (b●b) + b ) ● ( ((d●d)★ + eee) ● f ) `, a MIXED UNION UNDER a
  concatenation, both children publishing with POSITIVE minima (`1` on
  each side: disjoint branch lengths, no zero pair, no zero arm
  firing) — ANSWERS at every tagging tried: at 9900-9920, at
  1457-1470, and at both mixed taggings (one family's left, the
  other's right). `mix-union-go` does NOT see such a right (its dispatch
  reads the right as a `+` regex), but the re-association/distribution
  bridge reaches it anyway: `●-min-★rn-go` answers at that node and the
  verdict comes back through `mgp-ldist`. So the row stands as the sole
  open proof target, unrefuted.
 * THE ROW CUT INTO PIECES, AND PROBED (§7 (32)): the
   three shapes the `●` clause reads off its TWO RECORDS before any scan
   rule — a ZERO minimum on the LEFT, a ZERO minimum on the RIGHT, and a
   single-valued, pair-free right — are THEOREMS with no row at all:
   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat`, each a with-tree mirroring
   `KnownM-go`'s `●` clause level by level (as `●-norowM` and the `+-row`
   tree do), the shape's PINNED POLARITY (a Boolean equation on `zm?`,
   `flatVal-go`, `rp?`) closing the arm the shape excludes. §7 (32)
   instantiates all three: a `+` of two equal-length pair branches as the
   ZERO LEFT, a star over a pair-carrying body as the ZERO RIGHT, and
   ` ( f ● f ) ` as a single-valued pair-free right under a
   star-containing left — a real member of the open region, whose verdict
   needs NO scan rule.
   The rest of the row is MEASURED, not assumed: EIGHTEEN nodes, seven
   lefts by eight star-containing rights, `sf?` declining at every node
   (`r32-sfN01`…`r32-sfN18`) and both records published — the row does
   NOT fail at one of them (`r32-mask-is : r32-mask ≡ 0`). And the
   premises are CHECKED, not assumed: `r32-rp₁`…`r32-rp₇` show SIX lefts
   related and ONE (` ( ( d ● d ) ● f ) `, star-free, one tree per word)
   NOT — so only FOURTEEN of the nodes are instances of `●-Row★`; the
   four `r32-L2` ones are the derivation-free clause `●-go`, which
   `●-norowM` covers. Attributing the verdicts: `●-dist` publishes at TEN
   (`r32-dm-is : r32-dm ≡ 128540`), the star-spectrum lift `●-goM-★` at
   SIX, all among those ten (`r32-sm-is ≡ 124416`), the §6.3 pair-set
   scan `●-min-pair-go` at EIGHT (`r32-pm-is ≡ 2111`) — and
   `r32-cover-is : r32-cover ≡ 130623` says the union of the three is
   EXACTLY those fourteen instances, the four unrelated-left nodes being
   the only ones they miss. So at every node this battery turns into an
   instance of the row, a record-level rule of the engine fires: the open
   part of the row is the shape where NONE of them does.
 * THE BRIDGE IS A GATE, AND THE RESIDUAL SHAPE IS HUNTED (§7 (33)): `●-row★-rn` — the row's hypothesis is discharged
   at any node where `●-min-★rn-go` publishes, with no scan rule and no
   `●-Row★` (the proof mirrors `KnownM-go`'s `●` clause: at that branch the
   node's value IS the bridge's, so a bridge publication is absurd
   against the decline). §7 (33) builds the shape the row has left: six
   lefts that are star-CONTAINING but match NONE of the four star-scan
   shapes — `+` spines with a star in a branch, a star under `●` inside a
   `+`, a trailing star inside a `+` — against four star-containing,
   POSITIVE-minimum, multi-valued rights. All six lefts are related
   (`r33-rp₁`…`r33-rp₆`), `sf?` declines at the nodes, and the oracle
   publishes at all fourteen (`r33-mask-is ≡ 0`). The attribution
   `r33-digits-is` says which rule answers FIRST: `●-goM-★` at seven of
   them, `●-dist` at the other seven, and NO node reaches the star scans,
   the pair-set scan, or the end of the list. And `r33-rn-is ≡ 16383`:
   the BRIDGE publishes at every one of the fourteen — so `●-row★-rn`
   covers that entire family as a THEOREM (`r33-Trn` instances it),
   independently of which scan happens to win. Two batteries, no
   instance of the residual shape.
 * THE ROW'S LEFTOVER SHAPE MEASURED DIRECTLY, AND IT IS EMPTY (this
   increment, §7 (34)): the leftover is now a SINGLE conjunction, because
   `●-goM` IS the whole record-level rule list and `KnownM-go`'s `●` clause
   runs the bridge exactly when `●-goM` declines — so the row asks only
   about a node where BOTH decline. `r34-resid?` computes exactly that.
   §7 (34) builds a third family no earlier battery touched: stars over
   `+` bodies, a star over a `+` of `●`-bodies, a star under `●` under a
   star, a `+` with a star-over-`+` branch (a star over a star is
   unconstructible — `ε∉` has no star constructor). All twenty nodes ARE
   row instances: `r34-rp₁`…`r34-rp₆` (every left related),
   `r34-sf01`…`r34-sf20` (`sf?` declines everywhere), `r34-mask-is ≡ 0`
   (the oracle publishes everywhere). And `r34-resid-is ≡ 0`: at NO node
   do `●-goM` and the bridge both decline — the row's leftover shape is
   empty at all twenty nodes — and the same predicate, computed by
   `r32-row✗?` in (32) and (33), is empty there too: of the FIFTY-TWO
   nodes the three batteries form, FORTY-EIGHT are row instances
   (`r32-inst-is ≡ 130623`, `r33-inst-is ≡ 16383`, all twenty of (34))
   and NONE is a counterexample (`r32-cex-is`, `r33-cex-is`,
   `r34-resid-is`, all `≡ 0`).
   `r34-digits-is ≡ 0` says the exact-distance rule `●-dist` answers
   FIRST at every one of the twenty, so no star scan is even reached and
   this battery says nothing about `CT-go` at a star-over-`+` left.
   `r34-rn-is ≡ 1048775` (all twenty bits) plus `r34-Trn` covers the
   family by the bridge gate. MEASURED CAVEAT: the identical battery at
   source locations 200-249 lower gives `1048575` — the bridge DECLINES
   at two nodes there — so bridge coverage is a property of the AST built,
   not of the shape; the star scans compare AST source locations.
   (CORRECTION, (100) below: that probe was a mask-weight artifact —
   re-measured, the shift publishes at all twenty.)
 * THE CONJECTURE AS A MASK, AND IT IS ZERO EVERYWHERE (this increment):
   `r32-row✗?` (SumTests (32), shared by (33)) computes the row's
   COUNTEREXAMPLE predicate directly — related left, `sf?` declining at
   the node, both records published, and BOTH branches of `KnownM-go`'s
   `●` clause (`●-goM` and the bridge) declining. Its complement on the
   instance side is `r32-inst?`. Measured: `r32-inst-is ≡ 130623` (the
   same fourteen nodes `r32-cover-is` attributes to record-level rules —
   the two masks agree on the instance set, computed independently),
   `r33-inst-is ≡ 16383` (all fourteen, now checked at EVERY node rather
   than four — the earlier four-node sampling was sound), and the
   counterexample masks `r32-cex-is`, `r33-cex-is`, `r34-resid-is` are
   all `≡ 0`. Forty-eight row instances, no counterexample. This is the
   exact statement the structural proof must generalise.
 * THE DISPATCH CHAIN MEASURED PIECE BY PIECE (this increment): the row
   is about `●-goM` FIRST, and the bridge is a fallback that these
   batteries never reach. `r32-goM✗?` (records published, left related,
   `●-goM ≡ nothing`) is ZERO at all fifty-two nodes — the record-level
   rule list publishes at every one. Peeling it: `r32-bothZ?` isolates
   the nodes where neither zero arm (`mgp-●-0`/`mgp-●-0ʳ`) fires AND the
   first dispatch block `●-goM-d` (`●-dist`, the star-spectrum lift, the
   star-free search) declines: THREE nodes in (32) (`r32-bothZ-is ≡
   2051`, bits {1, 2, 12}), NONE in (33) or (34) — in those two families every node has a
   zero minimum on one side or is answered by `●-goM-d`. `r32-tail?`
   then says the five-rule tail of `●-goM-r0` (four star scans + the
   §6.3 pair-set scan) fires at `2111`, a superset of those four. Net:
   at every probed instance one of the eight rules of `●-goM` fires, and
   the target of a structural proof is the disjunction of those eight,
   NOT the bridge.
  * THE FIRST THREE LINKS OF THAT CHAIN ARE NOW THEOREMS (this
    increment): `●-goM-0ˡ` — at a RELATED left whose record publishes a
    ZERO minimum, `●-goM` publishes, with NO hypothesis about the right:
    the zero test on the LEFT record is the engine's very first action,
    publishing through `mgp-●-0` (seq₁) before any short-circuit, scan
    rule or bridge is read. And `●-goM-0ʳ` — the SECOND link: past the
    left's zero arm and past the single-valued-right lift, `●-goM-r0`'s
    first action is the zero test on the RIGHT record, publishing through
    `mgp-●-0ʳ` (seq₂). Both are engine-level strengthenings of
    `●-row★-0ˡ`/`●-row★-0ʳ` (which conclude about the ORACLE). WHAT MADE
    THE SECOND ONE HARD — and the note at §6.5 records it — is the shape
    of the hypothesis: it must pin `zeroMin-go ks` DIRECTLY (`goM-r0-0ʳ`),
    because the goal's normal form is stuck exactly at the
    `with (zeroMin-go ks)` of `●-goM-r0`, so only that subterm can be
    abstracted; a polarity pinned through `zm?` at the `Maybe` level
    hides the scrutinee inside another definition and no abstraction
    ever fires. §7 (35) instances both ZERO links: the LEFT at `r34-N01` and
    at the (32) zero witness `r32-ND`, the RIGHT at `r32-N04`, whose
    left has no zero minimum — so there the second link does the work. A
    probe of the hypothesis (module since removed) masked EVERY factor of
    the three batteries: LEFTS — (32) 0 of 7, (33) 3 of 6, (34) 6 of 6;
    RIGHTS — (32) 2 of 8 (S5, S7), (33) 1 of 4 (S2), (34) 4 of 4. The
    stars OVER a `+` do supply a zero minimum (their two branches give a
    gap-0 pair); a bare star does not — `zm?` reads the minimum PAIR's
    key, not the shortest word. WITHDRAWN: an earlier draft of this
    bullet reported "(32) 3 of 7 lefts, (33) 6 of 6, (34) 6 of 6" and
    called the second link unproved; the first two figures came from a
    mis-aligned mask loop. The THIRD link is `●-goM-dist` — the
    exact-distance rule `●-dist` (the balance of a related LEFT pair
    across the right factor, run at both the published minimum and the
    structural `rp?` witness): where it publishes, `●-goM` publishes.
    Same shape of hypothesis as the zero arms — a Boolean equation about
    the rule's OWN output, which is exactly the subterm the goal is stuck
    on inside `●-goM-d`. It is the DOMINANT rule of the batteries:
    `r34-digits-is ≡ 0` (it answers FIRST at all twenty nodes of (34))
    and `r33-digits-is` (seven of (33)'s fourteen). §7 (35) instances it
    at `r34-N01`. The third link is then taken WHOLE as `●-goM-block`:
    the block `●-goM-d` — `●-dist`, `●-goM-★` and the star-free search
    `sfM-go` — has a SINGLE output subterm in the goal (the dispatch is
    stuck exactly there once the left's zero arm, the right's zero arm
    and the single-valued-right lift are excluded), so one case split
    covers all three rules. That is the unit the batteries measure:
    `r33-rule`'s digits are never 7 ("none of them"), so at all fourteen
    nodes of (33) and all twenty of (34) — THIRTY-FOUR nodes — the block
    publishes, and §7 (35) instances it at `r33-N01`, where the first
    rule to fire is `●-goM-★`. The chain is then CLOSED on the soundness
    side by `●-goM-r0-publish`: ALL EIGHT rules under one hypothesis,
    because `●-goM-r0`'s output is one subterm of the goal — its clauses
    case on each rule's OUTPUT in turn (the folded head is NOT a
    subterm: Agda has already unfolded it, which is the one shape that
    fails). (As of (64) the list has NINE rules — the criterion arm
    `●-min-★meet-go` sits at the end of the tail — and the same one-
    subterm argument covers it: `●-goM-r0` cases on its output too.)
    §7 (35) instances it at `r32-N01`, one of the THREE nodes where the
    block declines, so the TAIL is what publishes there. CORRECTION, made
    while picking that instance: the (32) prose said "FOUR nodes (1, 2,
    6, 11)" for `r32-bothZ ≡ 2051` — 2051 has THREE bits {1, 2, 12}
    (`r32-N01`, `r32-N02`, `r32-N12`), and `r32-tail ≡ 2111` is bits
    {1,…,6, 12}: a superset of those three, not "the same four". WHAT
    REMAINS is the converse — "all eight decline ⇒ ⊥" — a statement about
    the searches' COMPLETENESS, and the only thing between here and a
    total `Dec (Iso r)`.
  * A DEFECT IN THE COUNTEREXAMPLE BIT, FOUND WHILE PROVING THE CONVERSE,
    AND A FOURTH FAMILY (this increment). Starting from the converse, the
    question "where COULD the row fail?" was answered by probing shapes no
    battery touched — and that turned up two things.
    (1) `r32-row✗?`, the predicate the (32)/(33) batteries call "row
    instance AND both branches decline", actually returned
    `is-just (●-min-★rn-go …)` in its last clause: TRUE when the bridge
    PUBLISHES. (34)'s own `r34-resid?` negates correctly
    (`Bool.not`), so the two disagreed. The error was LATENT — that
    clause is reached only where `●-goM` declines, and `r32-goM✗-is ≡ 0`
    says that happens at NONE of the probed nodes, so the mask read 0
    either way — which means the (32)/(33) "no counterexample" evidence
    rests on `r32-goM✗-is ≡ 0` (the engine never declines) together with
    the oracle mask, NOT on that bit. Fixed to the documented predicate;
    `r32-cex-is` and `r33-cex-is` still pass.
    (2) SumTests §7 (36): a bare star over a `●` BODY — constructible via
    `ε∉fst`/`ε∉snd` all along, and probed by NO earlier battery ((32)
    stars a `+` and a pair-free `●`; (33) is `+` spines; (34) stars a `+`
    of `●` bodies) — plus a star over a `●` of `●` and a `+` with a star
    branch, against seven rights: fourteen nodes. All fourteen ARE row
    instances (`r36-inst-is ≡ 16383`: related left, star-containing node,
    so `sfM-go` is not answering for free), NONE is a counterexample
    (`r36-cex-is ≡ 0`), and the oracle publishes at all fourteen
    (`r36-stall-is ≡ 0`). Sixty-six nodes probed in total, no
    counterexample. A star over a STAR is unconstructible (`ε∉` has no
    star constructor), so this is the boundary of the CONSTRUCTIBLE space
    at this depth.
  * THE SEARCH MADE SYSTEMATIC: A GRID INSTEAD OF HAND-PICKED FAMILIES
    (this increment). Batteries (32)-(36) each probe a family someone
    CHOSE. §7 (37) probes a GRID generated from the grammar: ten lefts
    and ten rights, one per grammar rule (● of two letters, + of two, a
    bare star over a letter / a `●` body / a `+` body, a `●` whose left
    is a `●`, a `+` whose left is a `+`, a trailing star, a star under
    `●`, a star inside a `+` branch under `●`), crossed ten by ten —
    ONE HUNDRED nodes at locations 2600-2699. Why that is a search and
    not another batch: the constructible space is exactly "letters,
    closed under ● and +, with ★ only over STAR-FREE bodies" (`ε∉` has
    no star constructor), so this grammar IS the space at this depth and
    every star's witness is built mechanically. Measured:
    `g37-rel-is ≡ 990` — eight of the ten lefts are RELATED, and the two
    that are not (`( a ● b )`, `( ( a ● b ) ● c )`) have ONE tree per
    word, so `RP` fails for them by construction and their twenty nodes
    belong to the derivation-free `●-go` clause, not to the row;
    `g37-inst-is` — SEVENTY-FOUR of the hundred ARE row instances, so
    `sfM-go` is not answering for free at any of them; `g37-cex-is ≡ 0`
    and `g37-stall-is ≡ 0` — no counterexample, and the oracle stalls
    NOWHERE (it publishes at all one hundred). ONE HUNDRED AND
    SIXTY-SIX nodes probed across the five batteries, no counterexample.
    The converse is still open: this is evidence about the constructible
    space, not a proof.
  * THE CONVERSE'S FIRST STEP, AS A THEOREM (this increment): `CT-go` —
    the star-core search — declines EXACTLY at a star-free regex
    (`CT-go-sf`, `CT-go-decline`, SumCompose), where the prose at `CT-go` had
    only CLAIMED it. Consequence for the row: at a node whose left
    contains a star, `●-goM-★` is never skipped for SHAPE reasons, so
    the only things that can still leave that rule declining are the
    right factor's length-set description (`Sem-side`) and the scan
    (`●-mult`) — and `●-mult` has one documented don't-know, the
    CONCATENATION side (`sdd-cat`), which §8's audit says the bridge
    covers. Measured, not assumed: §7 (38) runs the decline predicate
    over the (37) grid's ten lefts and gets `g38-ct-is ≡ 99`, bits
    {1, 2, 6, 7} — exactly the grid's four star-free lefts
    (`( a ● b )`, `( a + b )`, `( ( a ● b ) ● c )`, `( ( a + b ) + d )`),
    and an answer at all six that carry a star. TWO OBSTACLES worth
    recording, both reproduced in a scratch model before the proof was
    rewritten around them: (i) `CT-go ( l₁ ● r₁ ` loc )` and `CT-go r₁` live
    in DIFFERENT TYPES — the search's last component is a transport into
    `RP l` — so no equation between them can even be STATED; (ii) casing
    on a subterm refines the GOAL but leaves a hypothesis holding the
    UNREDUCED node. Hence two separate inductions glued through the
    decidability of `sf?`, with every `●`/`+` branch ending in a
    contradiction rather than a transport.
  * THE CONVERSE, ASKED OF THE MACHINE, IS FALSE (this increment): §7 (39)
    BUILDS the two shapes the chain's converse worries about — a right
    with NO description, and a right whose description is an `sdd-cat` —
    and the second is a COUNTEREXAMPLE to `●-Row★`. What makes them
    reachable is a `+` whose branches have DISJOINT length sets: a star
    over a FOUR-letter body (lengths {0,4,8,...}) beside a five-letter
    concatenation ({5}) is a right with no equal-length pair, hence a
    POSITIVE record, so no zero arm pre-empts the scans — the balance
    (32)-(37) never arranged, because their union branches always
    collide. Measured: `g39-inst-is ≡ 63` (all six nodes are row
    instances); `g39-side-is ≡ 2100` = codes [4, 3, 8] (the cat IS
    described, the `mon` over it is NOT); `g39-rec-is ≡ 66052` with
    `g39-zrm-is ≡ 4` (a positive record, and a zero only at the `mon`);
    `g39-cex-is ≡ 9` and `g39-stall-is ≡ 9` — the SAME two bits: at
    `g39-L1 ● g39-S1 ` and `g39-L2 ● g39-S1 ` the row's own predicate
    fails AND the oracle publishes NOTHING; `g39-dist-is ≡ 54`,
    `g39-spec-is ≡ 18`, `g39-pair-is ≡ 0` name the searches that DO
    cover the four control nodes, and `●-dist` is the one that declines at
    the cat. THREE DOCUMENTED CLAIMS CORRECTED: (i) the no-side shape DOES
    occur for regexes (`g39-S3`, `Sem-side ≡ nothing`), though
    `noSide-zeroMin` disarms it at the row; (ii) the cat-under-`●` shape
    is NOT closed by the §6.2-quinquies bridge at every tagging — (28)'s
    four taggings all had colliding branches; (iii) the constructible
    space is "★ over any ε-FREE body", NOT "over star-free bodies":
    `ε∉snd` makes ` ( b ★ + c ) ● d ` ε-free, so
    ` ( ( b ★ + c ) ● d )★ ` IS constructible (that is how `g39-S3` is
    built) — only a body that is itself a bare star has no `ε∉` witness.
  * THE CAT ARM OF THE DISTANCE SEARCH, AND THE GAP IT REMOVED (this
    increment): the missing piece (39) named is written at its source.
    `Semilinear §8 Dist-go` at an `sdd-cat` was a hard `nothing`; it now
    LIFTS a pair that lives INSIDE ONE component of the concatenation
    through ANY member of the other — the component pair's gap is
    unchanged by a fixed member, and `minVal` supplies that member. No
    soundness argument is added: the arm returns SEM witnesses and
    `●-pad-sem` already realises witnesses of exactly those lengths
    (SumCompose §6.1), so `●-dist` inherits the proof it had. What the arm
    does NOT reach is stated instead of assumed: a pair whose values sit in
    DIFFERENT components has no common descent step, so the header of
    `Dist-go` now says a `nothing` at a cat is a DON'T-KNOW and NOT a NO —
    the completeness claim is narrowed where it is no longer true.
    PINNED TWICE: `dist-cat` names the pair `( 5 , 6 )` at distance 1 on
    (39)'s own right — the union's `( 4 , 5 )`, found by the cross scan,
    lifted through the member `h ` — and `dist-cat-2` pins that at
    distance 2 the search declines, so the arm invents nothing.
    RE-MEASURING (39) WITH NOTHING ELSE CHANGED moves only the two failure
    masks and the search that was missing: `g39-cex` and `g39-stall`
    `9 → 0`, `g39-dist` `54 → 63`; the new mask `g39-nd` records what the
    criterion ANSWERS at the six nodes — minimum `0` at every one, and at
    the two cat nodes `0` is the TRUE answer, since `a · h · a b c d` and
    `h · e f g i j` both have length 6. Every other battery re-measured to
    its committed value, so the arm is local. THE CONVERSE IS STILL OPEN:
    no counterexample is known, and not having one is not having a proof.
  * THE SECOND CAT ARM: PUMPING BOTH COMPONENTS (this increment). The
    first arm leaves a gap that no component alone can produce. The
    obstacle to a two-sided pair is that `⊕-merge` ALREADY merges leaf
    data into leaf data, so an `sdd-cat` from `Sem-side` always has a
    UNION on one side — and the union of a pumped branch with a bounded
    one is closed under NO positive period. The right notion is therefore
    weaker than `Closed`: `Pump A` is one PUMPABLE MEMBER of the described
    set — a value, a member, a positive period, and the chain
    `v + p · k` — and `handle-go` reads it out of side data: a pump side at
    its own minimum, a UNION side from either branch, injected (the
    branch, not the union, carries the period); a bounded side offers
    nothing. The gap is then decided by `coins-go` — is `g ≡ p₁ · k + p₂ · l`?
    — COMPLETE for that form: a solution with minimal `k` has `k ≤ p₂`
    (lower `k` by `p₂`, raise `l` by `p₁`), so a bounded scan decides it.
    Checked on ` ( ( a b c d )★ + x y ) ● ( ( p q r )★ + z ) `: the two
    SIDES carry no distance-7 pair and both declines are REAL NOs
    (`dist-x-l`, `dist-x-r` — mixed unions, where the search is complete),
    while the cat publishes `( 0 , 7 )` = ( ε · ε , a b c d · p q r )
    through the new arm (`dist-x-pair`), with `coins-7`/`coins-1` pinning
    the arithmetic. MEASURED, AND NEGATIVE: re-running `SumTests` moves
    NOTHING — every battery, (32) through (39), re-measures to its
    committed value. That is expected and it is recorded: at every cat in
    that corpus one component is a single letter or a bounded branch, which
    has no pumpable member, so the hypothesis of this arm is not met. The
    arm is therefore REACHED CAPABILITY at the description level, not new
    coverage at the regex level, and finding a node where it is the ONLY
    arm that publishes (which was guessed to need a cat with two pumpable
    components AND a right whose own record is POSITIVE, i.e. sum-unique
    branch lengths) stays open. UPDATE (next increment, §7 (40) below):
    such a node EXISTS for the exact-distance leg, but NOT in the shape
    guessed here — every cat that reaches the arm has a right whose record
    carries a ZERO, and a zero arm answers the row before the scan.
    `mon-side` at a concatenation body — shape (1) of (39),
    `g39-S3` — is unchanged and is still the next open item.
  * THE `mon` OVER A CONCATENATION BODY, ONE CASE CLOSED (this
    increment): shape (1) of (39), the regex whose `Sem-side` DECLINES —
    a `mon` whose body side is an `sdd-cat`, since no spine view exists
    for a concatenation. One case of it is decidable EXACTLY: if the body
    REACHES 1 then its star is all of ℕ, and period 1 at head bound 0 is
    a complete description (`Semilinear §8 mon-cat-1`, with `all-mon-1`
    building every value as the forest of that many copies of the member
    at 1, and `hb-mon-1` for the Apéry bound). The test is MEMBERSHIP at
    1, not the minimum: a body containing ε has minimum 0 and may still
    reach 1.
    MEASURED, AND THIS TIME IT MOVES THE MASKS: `g39-side` `2100 → 564`
    — (39)'s `g39-S3` goes from code `8` (no description) to code `2`
    (pump, period 1, head bound 0), because its body reaches 1 through
    the letter `h `; and `g39-spec` `18 → 54` — the star-record spectrum
    lift now publishes at five of the six nodes instead of two, since it
    finally has a right-side record to read. `g39-cex`, `g39-stall`,
    `g39-dist`, `g39-nd`, `g39-rec`, `g39-zrm` and the (32)-(38) batteries
    are unchanged.
    THE HYPOTHESIS IS REAL, NOT INCIDENTALLY TRUE: the boundary is pinned
    on both sides. `mc-pair` publishes the pair ( 0 , 5 ) in
    ` ( ( ( a b )★ + c ) ● d )★ ` (its member at 1 is the letter `d `),
    while `mc2-none` still declines the same shape whose body has no
    member at 1 (`mc2-min`), and `SumTests §7 (27)` is REBUILT on such a
    witness (`ns-star`, `ns-noside`, `ns-min3`) — its old witness, (26)'s
    star, is described now (`sd-cat-mon-is` measures code 200 + 1·10 + 0).
    Three doc sites corrected: the (26)/(27) narrative no longer claims a
    NO-SIDE child at the (26) node (the answer there came from the star's
    own gap-0 pair, and still does), and the §8 audit names the surviving
    no-side witnesses instead of `g39-S3`.
  * THE TWO-PERIOD CAT ARM, MEASURED AT REGEX LEVEL (this increment):
    the open item of the entry above — a regex node where that arm is the
    one that publishes — is BUILT, as §7 (40) of `SumTests`. Two
    components with DIFFERENT periods,
    `A₁ = ( ( fgh )★ + bcd )` (lengths { 3i } ∪ { 3 }) and
    `A₂ = ( ( pq )★ + de )` (lengths { 2j } ∪ { 2 }), so the differences
    of A₁ are multiples of 3 and those of A₂ are even; a left with
    EXACTLY ONE related pair of gap 5 = 3 · 1 + 2 · 1
    ( ` k ` and ` n o p q r s `, lengths 1 and 6) forces the row's
    exact-distance search to find a right pair at distance 5 or decline;
    and the second right `R2 = A₁ ● de` is the differential — same first
    factor, second factor BOUNDED, so `handle-go` has nothing to pump.
    MEASURED (`SumTests §7 (40)`): `g40-dc-is ≡ 101` — the search at the
    four length sets (A₁ no pair, A₂ no pair, the CAT publishes the pair
    ( 0 , 5 ), the bounded variant no pair); `g40-hnd-is ≡ 7` — the arm's
    hypothesis read off the cat's own side data (both components pumpable
    for R1, only the first for R2); and `g40-dist-is ≡ 1` — the rule
    `●-dist` publishes at ` L ● R1 ` and not at ` L ● R2 `, while
    `g40-spec-is` and `g40-pair-is` stay `0` at both nodes, so among the
    three record-level rules of (32) the exact-distance leg is the only
    one that reaches this pair. Since `●-pad-sem` (which IS `Dist-go`) runs
    FIRST inside `●-dist`, and both cat arms other than the two-period one
    are ruled out by the component declines, that arm is the publisher.
    WHAT IT DOES NOT CHANGE, AND WHY — the point of the battery: the row
    never USES it. `g40-zrm-is ≡ 3` (both rights' records carry a ZERO),
    `g40-nd-is ≡ ( 1 ∷ 1 ∷ [] )` (both nodes publish `0`), `g40-goM-is ≡ 0`
    (the dispatch declines at neither node, so the tail leg is not reached
    either), `g40-inst-is ≡ 3`, `g40-cex-is ≡ 0`, `g40-stall-is ≡ 0`. The
    zero is part of the hypothesis, not of the example: two pumpable
    components of periods p₁ and p₂ split the common multiple of the two
    periods in two different ways ( ` fgh fgh · ε ` and ` ε · pq pq pq `,
    both length 6 ), and at the shape used here excluding the target gap
    from a component's own differences forces its word length to be a
    multiple of its own period, which collides with the star branch as
    well ( ` fgh ` and ` bcd `, both length 3 ). So "a cat with two
    pumpable components AND a POSITIVE record" — the shape the entry above
    asked for — is NOT how this arm gets reached: the reachable shape
    carries a zero and the zero arm answers first. `Semilinear §9` now
    states the open question that way (is the zero forced, and is arm (b)
    therefore never the leg that decides a row?). Battery (40) also
    corrected the design once, and that is recorded: an earlier version
    (periods 5 and 3, a left word of length 9) reached the same
    conclusion but did not finish the same probes — the dispatch's tail
    leg at its node ran past 10 minutes with the heap near 6 GB, and with
    the plain chain spelling of that 9-letter word even the
    exact-distance call ran past 5 minutes. The committed shape computes
    in seconds.
  * THE ZERO AT A TWO-PUMP CAT, ITS WITNESS READ OFF THE RECORD (this
    increment): the open item of the entry above asked whether a zero
    record comes with the arm's hypothesis or only with the collisions of
    that particular example. Two things settle the half of it that was
    speculation.
    (i) THE ARITHMETIC IS A LEMMA: `Semilinear ⊕-amb` — from a pumpable
    member on EACH side, the common multiple `p₁ · p₂` of the periods is
    reached by TWO splits (the left chain walked `p₂` steps, or the right
    chain `p₁`), so `Sem (A₁ ⊕ A₂)` has two members at one length with
    different left lengths. `amb-splits` reads the split points off side
    data; the §7 (41) nodes `g41-amb1`/`g41-amb2` pin the two splits at the
    (39)-era shape (`just ( 12 , zero )` at the semilinear one).
    A duplicate LENGTH is not yet a related pair, so this is not the
    theorem the item asked for.
    (ii) THE COLLISION READING IS WRONG: battery `SumTests §7 (41)` runs
    the arm at ` ( ( a b c d )★ + x y ) ● ( p q r )★ ` — one union
    component (needed to keep the cat an `sdd-cat`: `⊕-merge` turns two
    leaf sides into leaf data) beside a BARE star — with periods 4 and 3,
    so the gap `7 = 4 · 1 + 3 · 1` is outside both components'
    differences, and NO component has a duplicate length. Measured:
    `g41-dc-is ≡ 101` and `g41-hnd-is ≡ 7` (the arm reaches the pair at
    the cat and nowhere else, unchanged from (40)); the components are
    POSITIVE (`g41-crec-is ≡ 1027`, minima `2` and `3`; `g41-czrm-is ≡ 0`);
    the cat carries a zero anyway (`g41-rec-is ≡ 769`, `g41-zrm-is ≡ 1`);
    and `g41-zsp-is` takes the record's own gap-0 pair apart at the cat —
    its two left halves measure `12` and `0`, the split of the common
    multiple, matching `g41-amb-is ≡ 97` computed from side data alone. A
    pair lifted from inside one component would leave the two halves equal,
    so the zero IS the two-period split. The remaining open half is
    unchanged: no proof that two pumpable components ALWAYS force a zero
    record, and no measurement of a row decided by arm (b).
    COST, MEASURED, AND PART OF WHY (41) STOPS AT THE RIGHT: the
    row-level masks at (41)'s nodes do not finish in the corpus budget —
    the node-answer probe alone ran past 7 minutes and exhausted a 10 GB
    heap; an earlier design of this battery (periods 4 and 5, gap 9, a
    left word of length 10) exhausted 14 GB in 18 minutes. The committed
    half of (41) checks in seconds. The row probes are heavy exactly where
    no zero arm pre-empts them, which is the same shape the question is
    about; that is why the (40) nodes cost nothing and these do not run.
    TOOLCHAIN RE-MEASURED after the move to Agda 2.9.0 + stdlib 2.4.1: the
    chain verifier's wall time on an unchanged tree went from 9-10 minutes
    to 51 s; `Semilinear` checks in 24 s (was ~75 s); `SumTests` in ~18 s;
    and a FRESH copy of the row-probe module (the `SumRow` content under a
    new name, then deleted) checks in 99 s with 3.7 GB maximum residency —
    so the "exceeds 6G, needs >20 min" budget in the chain script is stale
    and is kept only as margin.
  * WHICH LEG ANSWERS A TWO-PUMP CAT, MEASURED AT THE CAT (this increment):
    the row nodes of (41) are out of budget, but the cat's OWN node is small
    — its left is the first factor — so the (32) leg masks run there.
    `g41-rul-is ≡ 2` at ` R1 = ( ( a b c d )★ + x y ) ● ( p q r )★ `: the
    zero is published by the star-record spectrum lift `●-goM-★`, while the
    exact-distance leg DECLINES at that node — it balances the left's own
    minimum gap `2` against a right pair, and the star's differences are
    multiples of 3. `g41-rul2-is ≡ 0` at the twin ` A₁ ● h `: none of the
    three legs publishes and the dispatch does not decline, the answer being
    the first factor's minimum (`g41-rec-is`).
    So the pairing of the two facts is the sharp one: the record of such a
    cat carries the common-multiple pair that `⊕-amb` constructs
    (`g41-zsp-is`), and the leg that reaches it is the star-record lift —
    not the two-period cat arm, which at this node has nothing to balance.
    The two open halves are unchanged: no general "two pumps force a zero
    record" theorem (`⊕-amb` stops at two members of a length set, not an
    `NRP`), and no row where arm (b) is the deciding leg.
  * THE ZERO AS A THEOREM, NOT A MEASUREMENT (this increment): the first
    half of that open item is closed for the shape the batteries run.
    `Semilinear cross-NRP`: from members of the TWO BRANCHES of a top-`+`
    left (the first at its pump value, the second at the BALANCE length)
    and a pump of the right star, the two members `⊕-amb` builds become an
    `NRP` of ` ( l₁ + l₂ ) ● ( m ★ ) ` whose `keyN` is `zero`.
    WHY IT WAS OPEN AND HOW IT CLOSED: `NRP` asks for a derivation, and
    the two members `⊕-amb` gives are words. The derivation calculus has
    exactly what is needed — Descend `inv-●-der` shows a `●` derivation is
    `seq₁` (left derivation, right components free) or `seq₂`, and
    greedy/Order's `choice-lr` relates a LEFT and a RIGHT INJECTION AT ANY
    TREES, with no side condition at all. So `realize` builds the trees,
    `seq₁ (sub choice-lr)` relates them, and the second tree ends in the
    EMPTY FOREST `ListU []` — the zero pair splits the common multiple
    against the empty tail, the reading `g41-zsp-is` reports (mirrored:
    the search puts the walked chain first, the lemma puts it second; which
    of the two is emitted is a property of the search).
    WHAT THE STATEMENT ASKS, exactly: members of both branches (of the
    second one AT the balance length — decidable by `Sem-dec`), the right
    factor a BARE STAR; `cross-NRP` carries the left branch's pump but
    does not use it. Not covered: a pump at the UNION without a literal
    branch member (`choice-lr` needs the branch shapes literally), and any
    padding on the right, which would put a `subst` in front of `flat` and
    stop every length from computing. The RECORD question — whether
    `KnownM-go` publishes such a zero — is NOT touched by the theorem and
    stays open in general.
    COST NOTE, MEASURED, from building it: on Agda 2.9.0 with this library
    the built-in `_+_` computes ONLY on a literal in the first position
    (`x + zero` and `x + suc y` are stuck), and `lenU`'s projections do not
    unfold; that is the inversion wall this corpus's transports exist for.
    Every length fact in the proof is therefore carried through
    `flat-PairU-len`/`flat-LeftU-len`/`len-ListU`, and the one arithmetic
    fact used is `x ∸ x ≡ zero` by structural induction. `Semilinear` still
    checks in ~24 s.
  * THE TWO WAYS THE GENERAL STATEMENT WAS TRIED AND SHUT DOWN (this
    increment, a note, no new pins): `cross-NRP` asks for a member of the
    other branch AT the balance length. Can the periods supply that length
    instead — pump one branch `p₂` steps and take the other at `n`, so the
    difference is the fixed `p₁ · p₂`? No: `seq₁` accepts any right halves,
    so the gap becomes `(n + p₁·p₂) ∸ (n + len w)`, zero only for
    `len w ≡ p₁·p₂`, and a member of the right star at exactly that length
    is the same kind of assumption. Nor can the zero come from the star
    side: the padded star pair IS constructible (`MinGap nrp-●ʳ-pad` is
    `seq₂` with `refl` at the left, and `SumDriver nrp-of-¬sf` uses it at a
    `●` whose right side contains a star), but `MinGap ★-der-diff` pins the
    difference of ANY star pair to `wlen (v ∷ ts)`, a non-empty forest of
    body trees, zero only if a body tree has length zero. The measurements
    agree: (41)'s two components have gaps `2` and `3` (`g41-crec-is ≡
    1027`, the packed successors), the cat has `0` (`g41-rec-is ≡ 769`).
    The zero is a property of the CROSS shape, not of either component.
  * THE ROW QUESTION, MEASURED OVER A SAMPLE (this increment): the item the
    last two entries keep open — "is arm (b), the two-pump arm, ever the leg
    that DECIDES a row?" — was answered with shapes rather than argument,
    because the pre-emption it hinges on is a property of the record, not of
    the node. The `●` dispatch tries the right's zero arm (`●-goM-0ʳ`,
    MinGap `mgp-●-0ʳ`) BEFORE `●-goM-d` (`●-dist`, whose right-factor search
    is `Dist-go`), so arm (b) can decide a node only if the right factor
    `S = A₁ ● A₂` (i) offers both pumps, (ii) keeps the target gap out of
    each component's OWN differences (else the single-component lift answers
    first), and (iii) carries no zero of its own — including the case where
    the search leaves its record UNKNOWN. `SumTests §7 (42)` builds (i) and
    (ii) deliberately: (41)'s ` A₁ = ( ( a b c d )★ + x y ) ` against
    (41)'s ` A₁ = ( ( a b c d )★ + x y ) ` against ` D1 = A₁ ● ( ( p q r )★
    + t ) `, a MIXED UNION at gap 7 = 4·1 + 3·1, and ` D2 = A₁ ● ( m n o p
    q )★ `, a bare period-5 star at gap 9 = 4·1 + 5·1, each gap provably
    outside both components' differences and with a UNIQUE split in the
    Minkowski sum. Measured: `g42-hnd-is ≡ 15` (both pumps at both cats),
    `g42-dc1-is ≡ g42-dc2-is ≡ 37` (no pair at the target in EITHER
    component, a pair at value `0` at the cat — only the two-pump arm
    reaches it), `g42-crec-is ≡ 1539` with `g42-czrm-is ≡ 0` (the
    components are positive and zero-free), and `g42-rec-is ≡ 257` with
    `g42-zrm-is ≡ 3`: BOTH cats publish a KNOWN record with minimum `0`.
    §7 (43) then hunts (iii): a cat of two MIXED UNIONS
    ` ( ( a b )★ + c d e ) ● ( ( p q r )★ + s t ) `, the one shape with no
    star-shaped factor for a record leg to read, so a `nothing` there would
    let the dispatch through to `●-dist`. It publishes `0` too
    (`g42-rec3-is ≡ 1`, `g42-zrm3-is ≡ 1`); at that shape condition (ii)
    fails (`g42-dc3-is ≡ 55`, the first factor has its own gap-5 pair), so
    it is reported as a record test only.
    WHAT THAT SETTLES AND WHAT IT DOES NOT: over four two-pump cats — (41)'s
    and these three — the zero is made AT the cat by the two pumps while
    every component stays zero-free, so at every shape where arm (b) applies
    the zero arm's hypothesis holds too and is tried first, and NO row is
    known where arm (b) decides. THE LEG AND THE ARM ARE DIFFERENT THINGS,
    and that is measured too: `g42-rul1-is ≡ 3` at the node ` A₁ ● ( ( p q r
    )★ + t ) ` — both `●-dist` and the star-record lift reach that cat's
    record, where at (41)'s cat `●-dist` DECLINED (`g41-rul-is ≡ 2`). No
    zero arm applies at that node and its right has related pairs, so the
    exact-distance LEG does decide a two-pump cat's own record — through the
    single-component lift, arm (a), balancing the two factors' own minimum
    pairs (`2` and `2`, read from `g42-crec-is`). Arm (b) is the part never
    observed in that role, and §9 now states why structurally: it lives
    inside `Dist-go` at a concatenation, so it is consulted one level above —
    at a node whose right is itself a two-pump cat — and there the right's
    record carries the zero the dispatch reads first.
    "Two pumpable components force a zero
    record" is still not a theorem (Semilinear §9 keeps it as the open
    statement); the row-level masks at these cats are still unrun, the (41)
    entry records their cost.
    COST: the two batteries are description-level (`Sem-side`, `handle-go`,
    `Dist-go`, `mgapSC`), and they are cheap — `SumTests` checks in ~19 s at
    a 14 GB heap tier and well inside the 6 GB tier. Nothing here approaches
    the row-level masks that made (41) stop.
  * THE UNION ARM'S UN-MEASURED SHAPE, MEASURED (this increment, §7 (44)).
    The audit has carried one entry about the §6.3 MIXED-UNION arm that was
    read off the CODE rather than measured: the dispatch is keyed to the
    right BEING a `+` regex (`mix-union-go ( s₁ + s₂ ` loc )`), so a right
    whose mixed union sits one `●` deeper — ` ((d●d)★ + eee) ● f ` — is not
    seen by it, "read from the SIDE the descriptor already computes it
    would be". Six nodes of that shape now say what happens instead. The
    blindness is confirmed and ISOLATED: `g44-mu-is ≡ 4` — the same regex
    as a top-level right IS recognised, one `●` deep it is not; and
    `g44-pair-is ≡ 4` — at the star-free left the arm serves,
    `●-min-pair-go` declines at the `●`-deep right (N2) and PUBLISHES at
    the identical top-level union (N6), so depth is the whole difference.
    A SECOND, unrelated reason the arm is out of reach at the nodes the row
    asks about is pinned at the same mask (bit 2): it sits under
    `●-min-pair`, which asks `sf? l`, so under a star-containing left the
    whole §6.3 scan declines whatever the right is.
    WHAT ANSWERS, and whether the gap matters: `g44-rule-is ≡ 0` — at all
    six nodes the first record-level rule to publish is `●-dist`;
    `g44-rn-is ≡ 7` — the re-association bridge publishes at each
    star-left node as well; `g44-resid-is ≡ 0` — the residual conjunction
    the row still asks about is FALSE at every one; `g44-stall-is ≡ 0` and
    `g44-nd-is ≡ 1118481` — all six publish, every one at minimum `0`. So
    the arm's blind spot is real, narrow, and paid for by another rule at
    every node probed.
    A CONTROL THAT FAILED BY CONSTRUCTION, reported as such: the bounded
    twin ` ((d●d) + bbc) ● f ` was built to carry a POSITIVE record so a
    scan would be forced. It carries NO ordered pair: ` d ● d ` has none
    (the order is irreflexive) and the union's `choice-lr` pair puts the
    SHORTER tree first, which `NRP` refuses. Since `mgapSC ≡ nothing` is
    ambiguous — a don't-know or the EMPTY record — `g44-s2-pub` and
    `g44-s2-empty` pin which: `KnownM-go` publishes (star-free, as
    `KnownM-go-sf` says) and `mgapSC` says nothing, i.e. a PUBLISHED, EMPTY
    status. Worth keeping in mind for any later reading of a `0` in a record
    field of these batteries.
    COST: six nodes of leg-attribution (`r34-rule`), bridge and residual
    probes at the star-left nodes, three scan probes: `SumTests` checks in
    ~23 s at the 6 GB tier. A caution for whoever measures this next: the
    SAME masks written as one packed tuple in a scratch probe ran past
    15 minutes — that was the probe's shape, not the corpus's.
  * THE LAST `Sem-side` GAP, MEASURED FROM A NODE (this increment,
    §7 (45)). Semilinear §9 keeps two shapes whose side the descriptor
    declines. One is a dead end for `lenSL` (`posVal-lenSL-known`); the
    other — a `mon` over a body whose side is an `sdd-cat` — is PINNED at
    the description level (`sd-⊕∪★`) and had never been used. The claim
    that it is harmless (`noSide-zeroPair` builds a gap-0 pair for ANY
    no-side regex; `noSide-zeroMin` makes a zero arm answer) had been
    measured only at (26)/(27)'s witness and (39)'s `mon` nodes. The §9
    witness, re-labelled, now sits as a `●` right under a star-free left,
    as a `●` left, as a `●` right under (33)'s star-containing left (a row
    instance by shape), and as a `+` branch. Measured: the decline holds at
    these labels (`g45-side-is ≡ 132` — the body's side IS in hand, code
    4; the star's is `nothing`, code 8); the no-side regex still publishes
    a record at minimum `0` with the zero bit set (`g45-ns-rec-is ≡ 1`,
    `g45-ns-zrm-is ≡ 1`); no node stalls (`g45-stall-is ≡ 0`) and every
    one answers `0` (`g45-nd-is ≡ 4369`), each node's own record carrying
    the zero bit (`g45-zrm-is ≡ 15`); the row instance is not a residual
    (`g45-resid-is ≡ 0`) and the bridge is available there too
    (`g45-rn-is ≡ 1`). Which arm speaks is read from the dispatch order
    plus the factor that carries the zero — `●-goM-0ʳ`, `●-goM-0ˡ`,
    `mgp-+ˡ0` in the four cases — not measured per arm. A description gap
    is not a record gap: a declined side leaves its zero exactly where the
    arms read it.
    A READING CORRECTED: the star's BODY was expected to carry a POSITIVE
    record; it carries a ZERO (`g39-rec? g45-body ≡ 1` = minimum `0`) —
    the outer union has an EQUAL-length pair, ` LeftU (b●b) ` above one
    star copy of ` b●b `. The battery's point survives (a declined side,
    which no record leg can describe, and nodes that answer anyway), but
    the zero path would have been armed by the body alone.
    COST: description-level throughout (`Sem-side`, `mgapSC`, `zeroMin-go`,
    one bridge and one residual probe): `SumTests` still checks in ~23 s.
  * THE TWO-PUMP ZERO IS PROVED FOR STARS (this increment, `Semilinear
    cat-zeroˡ`/`★-pair-at`/`two★-zero-pair`/`cat-min-zero`/`two★-min-zero`,
    measured at `SumTests §7 (46)`). Fourteen batteries established by
    example that a cat of two pumpable factors publishes a zero; none of
    them said WHY, and the shape recurs because of one rule: `seq₁`'s right
    halves are INDEPENDENT variables, so a pair in the LEFT factor lifts
    through ANY two trees of the right. `cat-zeroˡ` turns that into the
    cost-and-price statement (a pair at gap `g` on the left, two members `g`
    apart on the right, the pair exists); `seq₂` is read the other way in
    the same comment — equal left halves, so a right pair KEEPS its gap,
    which is what `★-der-diff` already says at a star. `★-pair-at` supplies
    the left ingredient at any star (a non-empty forest against the empty
    one, gap the forest's weight), and combining them needs no computation:
    `anyTree` picks a member of each body, `len≥1` makes both lengths
    positive, `len-replicate` makes a replicated forest weigh the PRODUCT —
    so `|v| · |w|`, the common multiple, is a pair on the left and two
    members on the right. `cat-min-zero` then does the record half, using
    nothing but `MGP`'s minimality being quantified over ALL ordered pairs:
    a built zero pair forces any minimal pair to `0`. It is CONDITIONAL on
    the record existing, and it says nothing about the search.
    MEASURED at a shape no battery in the corpus has used — ` ( ( a b )★ )
    ● ( ( p q r )★ ) `, TWO BARE STARS, no `+`, so no `choice-lr` pair and
    nothing bounded for a record leg to compare: factors zero-free at their
    own periods (`g46-ab-min ≡ just 2`, `g46-pqr-min ≡ just 3`, both zero
    bits `0`), cat publishing `just 0` with the zero bit set (`g46-min-is`,
    `g46-zrm-is ≡ 3`), the built pair at gap `6 = 3 · 2 = 2 · 3`
    (`g46-zero`), and `g46-mz` — the general statement at that regex. The
    search agrees; the proof does not use it.
    WHAT REMAINS OPEN is now narrower and stated in one place: the search's
    totality at such a cat (`MGP` existence), a union whose star is the RIGHT
    branch, and a factor whose pump sits deeper than one injection — the
    MIXED-UNION case that entry left open is closed by the next one. TWO
    TOOLCHAIN FACTS cost
    time and are recorded: `NRP` is a SIGMA over trees, so a helper's regex
    implicits cannot be recovered by unification — every use of
    `two★-zero-pair` pins them by hand; and comparing a `keyN` spelling with
    a `gapP` spelling at a CONCRETE pair leaves the unifier with
    `length (x ++ y)` against `length x + length y`, so `cat-min-zero` takes
    the pair as an argument and stays rigid.
    COST: five new lemmas plus one small battery (four `mgapSC`/zero-bit
    probes, one built pair, one theorem instance): `SumTests` still checks
    in ~23 s; `Semilinear` ~25 s.
  * THE THEOREM PAST THE STAR CONSTRUCTOR, AND AT (43)'S OWN CAT (this
    increment, `Semilinear ∪-pairˡ`/`∪-mem-len`/`two∪-zero-pair`/
    `two∪-min-zero`, measured at `SumTests §7 (47)`). The entry above stops
    at stars, and the corpus's hardest witness is NOT a pair of stars: (43)
    built ` ( ( a b )★ + c d e ) ● ( ( p q r )★ + s t ) ` — two MIXED
    UNIONS — on purpose, so that no record leg would find a star-shaped
    factor and the escape hatch (an UNKNOWN record, arm (b) forced to decide)
    could appear. It did not appear, and there is now a lemma for why:
    `choice-ll` relates two LEFT injections with NO condition on the other
    branch, so a pair of a star branch is a pair of the union at the SAME gap
    (`∪-pairˡ`, lengths untouched by the injection), members move the same way
    (`∪-mem-len`), and the construction of (46) goes through unchanged at a
    cat of two such factors (`two∪-zero-pair`, pair at the product of the two
    body lengths; `two∪-min-zero` for the record half).
    MEASURED at a fresh instance as well — ` ( ( a b c )★ + d e ) ● ( ( p q
    )★ + f ) `, bounded branches SHORTER than the periods, so each factor's
    own minimum is its cross-branch pair `1` and neither carries a zero
    (`g47-lstatus-is ≡ 4`, `g47-rstatus-is ≡ 4`: zero bit `0`, record present
    at `1`) while the cat publishes `0` with the zero bit set
    (`g47-status-is ≡ 3`). The theorem is instantiated at that regex
    (`g47-mz`) and at (43)'s `g42-D3` (`g47-D3-mz`). Every two-pump witness
    this file contains is now inside a theorem. What (43) measured stands: the
    search publishes the zero and the escape hatch is absent — none of which
    the proof needs.
    NOT COVERED, stated rather than papered over: a union whose star is the
    RIGHT branch (same proof through `choice-rr`, not written), a factor whose
    pump sits deeper than one injection, and `MGP`'s existence: no lemma here
    makes the search publish.
    COST: four lemmas and two theorem instances: `SumTests` ~43 s at the 6 GB
    tier (up from ~23 s — the (47) regexes are larger than (46)'s; still
    description-level, no node-level scanning added).
  * THE SHARED GAP IS A DECIDED NUMBER, NOT A PIECE OF SYNTAX (this
    increment, `Semilinear ★-pair-len`/`two★-zero-at`, measured at
    `SumTests §7 (48)`). The two entries above hand-pick the gap as the
    product of the two BODY lengths — the first value the syntactic
    ingredients are sure to share — which leaves the obvious question open:
    is the zero tied to THAT number? No. `★-pair-len` consumes any proof
    `Sem (lenSL (m ★)) k`, i.e. any value the length description realises,
    and returns an ordered pair of the star at `keyN ≡ k`: `realize-Tot`
    turns the description proof into a forest of that total, `Tot-unique`
    identifies the total with `k`, and a non-empty forest against the empty
    one is a pair (`star-cons-nil`); the positivity hypothesis only excludes
    the empty forest, which at an ε-free body is the only tree of length 0.
    It is the constructive direction of `SumCompose ●-mult`, which proves the
    same equation the other way round. `two★-zero-at` composes it through
    `cat-zeroˡ` at any COMMON realised value.
    MEASURED end to end at (46)'s cat: the decision is run first —
    `g48-l12?-is`/`g48-r12?-is` (`yes` at `12` for both factors),
    `g48-r7?-is` (`no` at `7` at the period-3 factor) — and the pair is
    built FROM the witness: `g48-pair`/`g48-key` give a pair of the left
    factor at gap `12`, which is not the product `2 · 3 = 6`; `g48-zero`
    closes the cat at it; `g48-mz` reaches the record conclusion through
    THAT pair, so the conclusion does not depend on which common value is
    found. Since `Sem-dec` is a decision, the LEAST common value is in reach
    of the same machinery — the syntactic product is only an upper bound.
    THE BOUNDARY OF THE SEMANTIC ROUTE, recorded because it is the reason the
    general claim is still open: lengths give MEMBERS exactly (`realize`,
    `len∈`), but a PAIR needs a derivation `r ⊢ u > v`, and no length datum
    supplies one. Every pair in this chain comes from a rule AT A PUMP
    POSITION (`star-cons-nil` in a star, `choice-ll` at a union branch);
    `two★-zero-at` takes the NUMBER from the description and still needs the
    star SHAPE. A `Pump`-side statement would have to recover a rule of the
    regex from side data — the syntax the descriptor forgets.
    COST: two lemmas, four `Sem-dec`/`from-yes` computations and two theorem
    instances. Incremental checks of `SumTests` measured 22–44 s at the 6 GB
    tier across this increment; the spread is compile order, not the descriptor
    runs — the whole-chain gate stayed at ~1m45, and no node-level search was
    added.
  * THE RECORD IS NOT CONDITIONAL — THE MINIMUM EXISTS AND IS `0` (this
    increment, `Semilinear zero-MGP`/`MGP-uniq`/`two★-MGP`/`two∪-MGP`,
    checked at `SumTests §7 (49)`). Everything in the three entries above was
    phrased with a hypothesis: `cat-min-zero` reads an EXISTING `MGP`
    backwards, so each conclusion read "IF the record is published, its number
    is `0`". The hypothesis was never checked — it is exactly what the
    measurements of §7 (41)–(45) kept observing and no proof supplied. It is
    not needed in the other direction. An `NRP` carries its own side condition
    `len v ≤ len u`, so its gap is a truncated difference and every gap is
    `≥ 0`: a pair at `0` is a MINIMAL pair by `z≤n` alone (`zero-MGP`), and
    `MGP-uniq` (each minimal pair bounds the other) fixes the number. So the
    pair constructions in (46)–(48) are constructions of `MGP`, not of a
    witness inside it.
    CHECKED at the two hardest regexes in the corpus: `g49-MGP` is an `MGP` of
    ` ( ( a b )★ ) ● ( ( p q r )★ ) `, built from the DECIDED common value
    `12` of (48), with `g49-zero-min` its number and `g49-uniq` the value's
    independence of the pair; `g49-D3-MGP`/`g49-D3-zero`/`g49-D3-uniq` do the
    same at (43)'s escape-hatch cat `g42-D3`, a cat of two MIXED UNIONS. Its
    minimum exists, is unique, and equals the `0` that (43) measured the
    search publishing — so (43)'s question is settled for the MATHEMATICAL
    record and remains open only for the search.
    WHAT THAT CHANGES IN THE AUDIT, and what it does not: the `inj₂` (no
    ordered pair) branch of `KGap` is refuted at those regexes outright,
    because `MGP r → NRP r`. `KnownM-go r ≡ nothing` is still possible and is
    now clearly a failure to FIND rather than a statement about the record —
    which is exactly the gap `●-Row★` and the headline `dec-Iso?` still sit
    on.
    COST: four small lemmas and six instances: `SumTests` ~23 s incremental at
    the 6 GB tier (the (49) terms are proof-relevant only, no search runs);
    `Semilinear` ~25 s; chain-rn.sh CHAIN-OK (1m43s).
  * THE PUMP MAY BE BURIED — PAIRS ARE CONTEXT-CLOSED (this increment,
    `Semilinear Ctx`/`fill`/`fill-len`/`lift`/`pump-cat-zero`/`pump-cat-MGP`,
    measured at `SumTests §7 (50)`). (46)–(49) all required the pump to sit
    at a pump position of the factor NAMED at the cat: a star factor, a
    mixed-union factor. The corpus's pumpable regexes are usually WRAPPED —
    a star under concatenations, a star on a union branch. This is now closed
    in general: `Ctx h o` is a finite wrapping of `h` into `o` by `●`/`+` on
    either side; `fill` fills it with `anyTree` on the free sides and
    `fill-len` says the two trees grow by ONE number `ctx-len`; `lift`
    carries any `NRP` through with `keyN` UNCHANGED, clause by clause
    `seq₁`/`seq₂`/`choice-ll`/`choice-rr` (the `keyN` step needs cancelling
    a common addend: `+-monoˡ-≤`/`+-monoʳ-≤` for the order side,
    `[m+n]∸[m+o]≡n∸o` for the value side). Composed with `★-pair-len` and
    `zero-MGP`, `pump-cat-zero`/`pump-cat-MGP` prove: two factors, EACH a
    star over an ε-free body under ANY context, at any common realised value
    ⇒ `MGP` of the cat exists and is `0`.
    MEASURED at shapes the previous theorems cannot state: `g50-cat` has BOTH
    factors as concatenations with the stars buried inside — `g50-MGP`/
    `g50-min` give its minimum `0`, and the SEARCH agrees there:
    `g50-status-is` (measured in a scratch probe first: `just 0`, 2 s) — the
    first two-pump-adjacent cat where theorem and engine are checked to
    coincide rather than diverge. `g50-D4-MGP` covers the shape (47) named
    as uncovered: a MIXED UNION whose star is the RIGHT branch — the
    `choice-rr` pair is now a clause of `lift`, not a missing lemma.
    WHAT REMAINS OPEN: a factor whose pump is not a star at all (the
    members-versus-derivations boundary, `Semilinear §9`), and the search's
    own publishing at any given node — `pump-cat-MGP` CONSTRUCTS `MGP`, it
    does not say `KnownM-go` finds it.
    COST: five new lemmas (`Ctx`, `fill`, `fill-len`, `lift`, two composed)
    and nine battery terms: `SumTests` 23–48 s across the increment (compile
    order; the extra instances are proof-relevant, the only evaluation added
    is the one 2 s `mgapSC` refl); `Semilinear` ~25 s.
  * THE SEARCH'S PAIRS COME BACK DOWN (this increment, `Semilinear
    cap-●ˡ`/`cap-●ʳ`/`noPair-$`/`flatLen-$`, measured at `SumTests §7
    (51)`). (50) put pairs INTO wrapped factors; the converse — every pair
    of a wrapped regex is a pair of the buried one — was the audit's open
    direction. It holds when the context's other sides are FEATURELESS: no
    ordered pair (`noPair-$` — a letter admits no rule) and one length for
    all their trees (`flatLen-$`): `seq₂` is then absurd and the `seq₁`
    addend cancels (`+-cancelʳ-≤`/`+-cancelˡ-≤` — explicit-argument lemmas
    in this stdlib, shared addend FIRST), `keyN` preserved exactly.
    MEASURED at the wrapped factors of (50): `g51-lmin-is`/`g51-rmin-is` —
    the wrapped factors publish records, the buried star's OWN period `2`
    and `3` (probed before writing); `g51-lcap-is`/`g51-rcap-is` —
    `KnownM-go`'s published pair, taken apart and run through the inversion,
    lands on a pair of the star at the SAME gap; `g51-sem2`/`g51-sem3`/
    `g51-sem1` — those gaps are decided YES by `Sem-dec`, and `1` is
    decided NO. So engine, order and description coincide on the WHOLE
    pair spectrum at a wrapped star, not merely at the minimum.
    NOT COVERED, named rather than papered over: a side that carries PAIRS
    of its own — a pair may then live in the side and its gap is a SUM of
    two spectra, the genuinely two-dimensional case the §6.3 pools
    approximate — and a UNION side, whose `choice-lr` pairs mix branches
    and descend nowhere.
    COST: four small lemmas and seven battery terms, three of which run the
    search at a small regex: `SumTests` ~45 s incremental at the 6 GB tier
    (compile order; the searches themselves are sub-second), `Semilinear`
    ~25 s.
    TOOLCHAIN NOTE: pattern-refinement of a record argument does NOT reach
    occurrences of the projections of that argument in a `where` block —
    three styles failed (`with q`, `with` on the projections, mixed) before
    the standard fix: match the record, the trees AND the derivation in the
    FUNCTION LEFT-HAND SIDE, so the goal is presented in pattern form and no
    occurrence of the original variable survives.
  * THE CASE TREE REVERSED, AND THE MIXED ZERO READ OUT (this increment,
    `Semilinear Inv-●`/`inv-cat-pair`/`Inv-+`/`inv-+-der`/`mix-●`/`mix-+`,
    measured at `SumTests §7 (52)`). (51) inverted only FEATURELESS sides;
    the honest statement for a pair-carrying side is a DISJUNCTION, and it
    is just the case tree of the order: at `●` every pair is `seq₁` (a
    genuine left pair plus two right MEMBERS, lengths free) or `seq₂`; at
    `+` every pair descends to a branch or is the cross `choice-lr`,
    descending NOWHERE (the absurd `RightU > LeftU` clause needs the absurd
    pattern INSIDE `sub` — the inner `>ⁱ` has no matching constructor, the
    outer `>` always has `sub`). `mix-●` turns a published cat record into
    its two component numbers, `mix-+` into side-or-cross, and the
    measurements make (51)'s dividing line arithmetic: `( 2 , 0 )` at
    (50)'s `g50-l` — the gap is all left-pair, what `cap-●ˡ` lowers;
    `nothing` at `g50-r` — pure `seq₂`, what `cap-●ʳ` lowers; and
    `( 1 , 1 )` at (39)'s counterexample cat `L1 ● S1`, where the search
    publishes (`g52-min-is`: `just 0`) and the published zero is MIXED —
    the star's period 1 against two `S1` members of lengths 5 and 6, with
    `Sem-dec` realising each component (`g52-sem1`/`g52-sem5`/`g52-sem6`).
    Neither side has a zero; the zero lives in the balance. At the bare
    union `g52-sum` the published pair is the cross (`g52-sum-min-is` `3`,
    `g52-sum-desc-is` `nothing`). NOT YET A THEOREM: the full spectrum at
    a mixed cat (a minimum over a SUM of two semilinear sets) and any
    bound on cross pairs beyond the §6.3 pools.
    COST: six small definitions and ten battery terms, four running the
    search at small regexes (all sub-second, probed first): `SumTests`
    ~31 s incremental, `Semilinear` ~27 s.
    TOOLCHAIN NOTE: a fresh `.lagda.md` probe whose code is NOT fenced in
    ```agda blocks checks VACUOUSLY — exit 0 in milliseconds, every refl
    bit "true". Fences are not optional outside the main modules.
  * THE STAR CASE, AND `¬ RP` SHOWN TIGHT (this increment, `Semilinear
    Inv-★`/`inv-★-der`/`arm-★`/`mix-★`, measured at `SumTests §7 (53)`).
    The inversion is now complete constructor by constructor: at `★` a
    pair is `nil` (non-empty forest vs empty — the arm `★-der-diff`
    collapses), `head` (a real pair of the BODY at the first position,
    forests free) or `tail` (equal heads, pair in the tail), and
    `arm-★` reads a derivation spine: `0` collapses, `1` needs a body
    pair. The standing "partial length characterization of star pairs"
    is settled in BOTH directions: at a `¬ RP` body ((49)-(50)'s
    `( a b ) ★`) the search's OWN published pair reads `0` — the
    collapsing shape `★-der-diff` proves when its hypothesis holds; at
    the body `( c c + d d )` — pairs exist (a `choice-lr` gap 0 between
    two weight-2 branches) but every member weighs ≥ 2 — the search
    publishes `just 0` at the star (`g53-min-is`), the published pair
    reads `1` (`g53-smix-is`), a named pair `g53-Q` has `keyN ≡ 0`, and
    NO non-empty forest has weight 0 (`g53-noforest`): the conclusion of
    `★-der-diff` FAILS there (`g53-tight`). The hypothesis `¬ RP m` is
    load-bearing, not convenience; `★-pair-len` (forward, hypothesis-
    free) is the other side of the boundary.
    NOT YET A THEOREM: the spectrum at a star whose body HAS pairs (the
    head arms contribute their own spectra; the general collapse being
    false) and the mixed-cat spectrum from (52) — both now ARITHMETIC
    questions over semilinear sets, the inversion being complete.
    COST: four definitions and fifteen battery terms, three running the
    search at small regexes (all sub-second, probed first): `SumTests`
    ~30 s incremental, `Semilinear` ~25 s.
    TOOLCHAIN NOTE: recursion that must terminate through an INDEXED
    record (`NRP`) hits `TerminationIssue` when routed via `with` on a
    case-tree value; recursing directly on the ORDER DERIVATION — which
    is structurally smaller at every `star-tail` step — is accepted, and
    the record reader becomes a one-line projection into it.
  * THE ZERO CRITERION AT A CAT, BUILT AND CLASSIFIED AT (39)'S CAT
    (this increment, `Semilinear mix-zero`/`mix-zero-key`/`Cat-Zero`/
    `cat-zero-arms`, measured at `SumTests §7 (54)`). (52) measured the
    mixed zero; this makes it a criterion: at gap zero the record
    inequality is an EQUALITY (`≤-antisym` with `m∸n≡0⇒m≤n`), and
    through the (52) case tree every zero pair of `l ● s` is either a
    ZERO pair of the right (`seq₂` arm: equal lefts cancel, the right
    record reconstructed with `+-cancelˡ-≤` and `[m+n]∸[m+o]≡n∸o`) or a
    length equation between a left ORDER pair — no length condition,
    reversed-length left pairs contribute — and two right MEMBERS.
    `mix-zero` is the converse construction with `keyN ≡ 0` by
    computation. MEASURED at (39)'s counterexample cat: the witnesses
    are the descriptor facts (52) only DECIDED — the star's own pair
    (1 vs 0) and the two `S1` members (5 and 6); the equation is
    `1 + 5 ≡ 0 + 6` by `refl`; `zero-MGP` on the constructed pair
    gives the cat's record EXISTS and IS `0` UNCONDITIONALLY — at a
    `●-Row★` counterexample node, with no engine run — and
    `g54-arms-is` runs the completeness theorem on the pair and
    classifies it computably as the mixed arm. NOT YET OPENED: the
    DECISION procedure for the arms at arbitrary described cats (left
    pair-spectrum membership, settled for stars both directions and
    open in general; the member-difference meet).
    COST: four definitions and five battery terms, no new search runs
    (the constructed witnesses compute by `refl`): `SumTests` ~52 s,
    `Semilinear` ~25 s.
    TOOLCHAIN NOTE: `with` on a case-tree value hides the ORIGINAL
    record's projections in the goal and `where` alike — the (51) fix
    (match the record in the function left-hand side) applies unchanged
    to the two-arm completeness proof; and `cong` on a motive returning
    a PROPOSITION needs `subst` instead when the goal is the transport
    itself.
  * THE CRITERION, DESCRIPTOR-DRIVEN (this increment, `Semilinear
    ★-mix-zero`, measured at `SumTests §7 (55)`). (54)'s hand-built
    witnesses are now a FUNCTION OF THE DESCRIPTORS: `★-mix-zero` takes
    `k` a realized length of the left star's body, `B` and `D` realized
    member lengths of the right with `B + k ≡ D`, and builds the cat's
    zero pair from `realize` + `star-cons-nil` + `mix-zero` alone — no
    named trees anywhere. MEASURED at (39)'s counterexample cat: the
    three inputs are exactly the (52) bits, extracted by
    `MinGap.from-yes` (`g55-MGP`), and `g55-min0` — the key computes to
    `0`, so the search (`g52-min-is`), the hand construction
    (`g54-min0`) and the criterion agree: three routes, one number.
    The non-firing side is honest too: at `g50-l` (star ● letter) the
    letter's only length `1` forces `k ≡ 0` — no witness exists — and
    there is indeed no zero (measured minimum `2`).
    NOT YET OPENED: the DECISION procedure (the criterion is
    SUFFICIENT, not complete: the right-zero arm and the general left
    pair spectrum stay open), and the member-difference meet as a
    decision over two `lenSL` sets.
    COST: one definition and two battery terms, no new search runs
    (the witnesses compute by `refl`): `SumTests` ~48 s, `Semilinear`
    ~27 s.
    TOOLCHAIN NOTE: a nested `where` entry cannot pattern-bind a Σ
    (`w , ew = ...` is a parse error); bind the pair, then
    `proj₁`/`proj₂` under signatures. And a long `trans`/`cong` chain
    is far safer flattened into named `where` steps — the monster form
    fought parentheses, not mathematics.
  * THE PUMP FEEDS THE CRITERION (this increment, `Semilinear
    pump-step`/`pump-★-zero`, measured at `SumTests §7 (56)`). A
    right that CLOSED-SHIFTS by `q` (`Closed (lenSL s) q`, supplied
    for a star body by `closed-mon` from one `Sem-dec` bit) supplies
    its own SECOND witness — `sB` pumps to `B + q` — so the criterion's
    length equation is `refl` and the inputs shrink to two `Sem`
    decisions: `q` realized by the left star's own description (a
    `mon`-witness, forest via `realize-Tot`, pair via `star-cons-nil`)
    and any single member `B` of the right. MEASURED at a fresh node
    `a★ ● (b c d e)★` where neither side carries a zero pair inside
    (the 4-letter body has no pairs; the star's own gaps are the pump
    multiples): `g56-min-is` — the search publishes `just 0` (probed
    first); `g56-MGP`/`g56-min0` — the record EXISTS and IS `0` from
    three `from-yes` bits and one `closed-mon` certificate, no named
    trees. NOT YET OPENED: the NO side — "no pump hits any left gap"
    has no bounded argument yet — and hence no `Dec` for the arm.
    COST: two definitions and eleven battery terms, one new small
    search (probed first): `SumTests` ~30 s incremental, `Semilinear`
    ~25 s.
    TOOLCHAIN NOTE: `ε∉` for a concatenation is ONE `ε∉fst` of the
    leftmost letter's `ε∉$` — the constructor only inspects the left
    component; a chain per `●` is a type error, not redundancy. And
    `suc zero ≤ suc n` chains are `s≤s z≤n` (ONE successor), not one
    `s≤s` per unit — the expected type drives the metas.
  * THE NO SIDE, FIRST INSTANCE (this increment, `Semilinear
    ★-neq-len`/`★-nozero`, measured at `SumTests §7 (57)`). (56) said
    WHEN a zero exists at a star-left cat; this says when one CANNOT.
    `★-neq-len`: at a star over a body with NO ordered pair and
    members of weight ≥ 1, no ORDER pair relates equal-length trees —
    `nil`'s gap is the forest weight (≥ 1 against the empty forest's
    0), `head` would BE a body pair, equal `tail` heads cancel
    (`+-cancelˡ-≡` after `len-ListU`) and the claim recurses on the
    DERIVATION (termination structural, the (53) pattern); `★-nozero`
    is the NRP form (zero gap = equal lengths, `cat-zero-arms`' own
    `≤-antisym`/`m∸n≡0⇒m≤n` trick). MEASURED: at `g50-l =
    ( a b ) ★ ● c` the (54) completeness theorem refutes BOTH arms of
    a hypothetical zero — the right-zero arm needs a pair at a letter
    (`noPair-$`), the mixed arm needs an order pair of `( a b ) ★`
    whose lengths two letter members cancel (`flatLen-$`: every letter
    member weighs 1), and `★-neq-len` says none exists — with its
    hypotheses discharged by `g57-ab-nopair` (both `seq` arms die at
    letters) and `g57-ab-lb`. `g57-nozero`/`g57-snz` are theorems,
    not search verdicts, and they AGREE with the measured minimum `2`
    (`g51-lmin-is`): the yes-side and the no-side of the criterion now
    meet at the same node. NOT YET OPENED: the periodic-right NO side
    — "no pump hits any left gap" has no bounded argument — and hence
    no `Dec` for the arm.
    COST: two definitions and five battery terms, no new search runs:
    `SumTests` ~25 s incremental, `Semilinear` ~25 s.
    TOOLCHAIN NOTE: a curried hypothesis list `(q : A) → B q → C` is
    NOT a Σ-tuple pattern — write the clause `f q q0`, not `f (q ,
    q0)`; and `+-comm _ _` under `trans` leaves unsolvable metas — pin
    both numerals.
  * THE UNIVERSAL YES AT A STAR ● STAR (this increment, `Semilinear
    suc-*-≡`/`rep-forests`/`rep-Tot-f`/`★-★-zero-suc`/`★-★-zero`,
    measured at `SumTests §7 (58)`). The geometry behind (57): at a
    star-left cat the mixed arm needs a right member-difference that is
    a left gap — and EVERY realized body length is a left gap (one tree
    against the empty forest), while for any two body lengths `x`, `y`
    the product `x·y` is realized by BOTH stars (`y` copies of `x`, `x`
    copies of `y`). So the NO side can never fire when the right is
    also a star: `★-★-zero` builds the zero at `k = x·y` from two
    `Sem` body witnesses and the arithmetic `x * y ≡ k` — `rep-forests`
    and `rep-Tot-f` carry the repeated-forest weights, `pump-step`
    assembles the pair, `zero-MGP` the record. MEASURED at a fresh
    star ● star `( a b ) ★ ● ( c d e ) ★`: `g58-min-is` — the search
    publishes `just 0` (probed first); `g58-MGP`/`g58-min0` — the
    descriptor-only record at `k = 6` (two `Sem-dec` bits, `refl`
    product). With (56) and (57) the criterion brackets the node class
    from BOTH sides. NOT YET OPENED: the exact zero-cases
    characterization at star-left cats (`zero ⟺ right-zero ∨ meet`),
    which is the last structural piece before a decision procedure.
    COST: five definitions and seven battery terms, one new small
    search (probed first): `SumTests` ~30 s incremental, `Semilinear`
    ~25 s.
    TOOLCHAIN NOTE: the `●` operator carries its OWN loc — a cat of two
    stars needs THREE locs; and a telescope mixing explicit and `∀`-
    implicit binders forces clause-left-hand-side hiding to match the
    binder ORDER (`f {r} zero v`, never `f zero {r} v` after
    reordering). `zero + k ≡ k` is not `+-identityʳ` — that is
    `k + zero ≡ k`; derive via `+-comm`.
  * THE EXACT ZERO-CASES, BOTH DIRECTIONS (this increment, `Semilinear
    ★-ge-len`/`m∸0≡m`/`nz⇒1≤`/`★-forest`/`★-zero-if`/`cat-eq`/
    `meet-from-arm`/`★-zero-cases`, measured at `SumTests §7 (59)`).
    At a star-left cat `r★ ● s` with a pair-free body and members of
    weight ≥ 1: (⟹) `★-zero-cases` — (54)'s case tree refined by the
    (57) length analysis: a zero pair is a right-zero pair, or gives
    `k ≥ 1` (`nz⇒1≤` refuting `k ≡ 0` via `★-neq-len`), a star pair of
    gap `k` whose loser is not longer (`★-ge-len` — `nil` is `0 ≤ _`,
    `head` absurd, equal `tail` heads cancel and recurse), and two
    right members differing by `k` (`cat-eq`: `D ≡ (C+D)∸C ≡
    (B+A)∸C ≡ (B+(A∸C)+C)∸C ≡ B+(A∸C)`, one transport chain; note
    `m∸n+n≡m` takes its `n ≤ m` proof EXPLICITLY in this stdlib);
    (⟸) `★-zero-if` — `★-forest` turns an NRP star pair into forest
    form (nopair bottoms every derivation in `nil`, equal heads cancel
    via `[m+n]∸[m+o]≡n∸o`) and `pump-step` rebuilds the record. The
    equivalence ZERO ⟺ right-zero ∨ meet is the shape the decision
    procedure will consume. MEASURED: `★-zero-cases` run on the (58)
    node's published pair classifies it as the meet (`g59-k`), the gap
    computing to the predicted product `6` by `refl` (`g59-k-is`).
    NOT YET OPENED: the DECISION of the meet as a bounded check, and
    engine totality.
    COST: eight definitions and three battery terms, no new search
    runs: `SumTests` ~45 s incremental, `Semilinear` ~25 s.
    TOOLCHAIN NOTE: with-on-a-Σ-pattern (`... | ws , (ne , tq0) with
    ws | ne`) mis-parses; split into one-scrutinee nested `with`s. A
    transport monster of twelve nested `trans`s fought parentheses
    again — extracting it into a named lemma (`cat-eq`) made it
    checkable. Unsolved metas at an application HEAD (not the
    arguments) after a refactor mean a pinned-implicit mismatch —
    re-pin at the call site.
  * THE STAR SIDE SETTLED BOTH WAYS, AND THE RIGID-RIGHT NO SIDE
    (this increment, `Semilinear ★-gap-sem`/`★-zero-none`, measured at
    `SumTests §7 (60)`). `★-gap-sem`: a realized length `k ≥ 1` of a
    star's own description IS a star pair's gap — `realize-Tot` turns
    the monoid witness into a forest, `k ≥ 1` keeps it non-empty,
    `star-cons-nil` pairs it against the empty one, and the gap is the
    forest weight (`Tot-unique` vs `Tot-wlen`, then `m∸0≡m`; note
    `keyN q ≡ lenU t₁ ∸ lenU t₂` holds by `refl` — `lenU` IS
    `length ∘ flat`). With (59)'s `★-forest` (⟹) the star-gap side of
    the meet is now theorem-shaped in BOTH directions and `Sem-dec`
    decides it. `★-zero-none`: the (57) shape as a theorem — a right
    whose members ALL weigh the same (`eqmem`) and which has no pair of
    its own forces NO zero at a star-left cat: the mixed arm cancels to
    an equal-length pair of the left star (`★-neq-len`), the
    right-zero arm dies at pair-freeness. MEASURED at a fresh node
    `c★ ● d`: `g60-min-is` — the search publishes `just 1` (probed
    first); `g60-nozero` — the theorem, from four descriptor-level
    hypotheses (two `noPair-$`, one `flatLen-$`, one `s≤s z≤n`);
    `g60-gap3` — the bridge run on one `Sem-dec` bit. NOT YET
    OPENED: the member-difference meet at a GENERAL (non-rigid,
    non-pump) right — rigid rights now settle the NO side outright —
    and engine totality.
    COST: two definitions and seven battery terms, one new small
    search (probed first): `SumTests` ~29 s incremental, `Semilinear`
    ~25 s.
    TOOLCHAIN NOTE: a `¬ (Σ ...)` conclusion takes ONE clause argument
    — pattern `( q , k0 )` in the LHS, then `with`; the (57) curried
    shape is a different signature. And `Sem (mon A)` destructures
    directly as `( xs , ( ap , tot ) )` — `lenSL`'s star clause is
    definitional, no transport needed.
  * THE MEET, DECIDED AT BOUNDED RIGHTS (this increment, `Semilinear
    Cat-Meet`/`find≤`/`meet-step?`/`meet-bdd-dec`/`meet-MGP`, measured
    at `SumTests §7 (61)`). Under a bound certificate
    `bdd : Sem A n → n ≤ p`, every meet witness is `≤ p`, so a finite
    scan over total `Sem-dec` bits decides `Cat-Meet` — the criterion
    line's first genuine NO-side DECISION (a `refl` bit at
    `( p q ) ★ ● ( r + ( s t ) )`: left gaps even, right differences
    1; the search publishes `just 1` — no zero, and NOTE the minimum
    1 sits BELOW the star's own gap 2, mixed pairs shift parity
    (`[ p q ] · r` vs `· s t` totals 3 vs 2)). YES is constructive
    twice over: the scan returns the witness, and `meet-MGP` runs
    `★-gap-sem` → `★-zero-if` to the record at `u★ ● ( r + ( s t ) )`
    (`g61b-MGP`, `g61b-min0`, search `just 0` agreeing). NOT YET
    OPENED: unbounded rights (stars, pumps) for the DECISION —
    the YES constructions cover them, a bounded NO does not — and
    engine totality.
    COST: five definitions and thirteen battery terms, two new small
    searches (probed first): `SumTests` ~34 s incremental,
    `Semilinear` ~33 s.
    TOOLCHAIN NOTE: a signature's bound names (`n : ℕ` in the type)
    are NOT in scope in a clause — a dot `.n` cannot reference them;
    bind plainly and let `refl` patterns force. A `where` under a
    NESTED `with` attaches at the wrong depth silently — lift to a
    top-level helper. `dec-×` already existed in `WindowDecide`.
    And: numeric witnesses consumed by a builder must be DATA, not
    projections of an unevaluated `Dec` — normalization blocks behind
    the decision, the literal computes by `refl`.
  * THE ZERO DECIDED AT BOUNDED RIGHTS (this increment, `Semilinear
    cat-zero-bdd?` with `★-pair-sem`/`rz-cat-yes`/`meet-of-arm`/
    `¬cat-zero`, and the pair-exposing refactor `pump-pair`/
    `★-zero-if-pair`/`meet-cat-pair`). (59)'s characterization has
    two arms; both are now decision inputs at a bounded right: the
    meet arm by (61)'s scan, the right's OWN zero-pair question as a
    hypothesis `rz?` (hand-answered at `r + ( s t )` by tree
    inversion — mixed pairs length-impossible, branches pair-free,
    the three `+` constructors exhaustive; hand-built YES at
    `( c d ) + ( e f )` — a length-2 cross pair at gap 0). The full
    decision, measured at three nodes: NO (`g62-zero-no` — the
    criterion's first DECIDED no at the ZERO line itself), meet-YES
    (`g62c-zero-yes`), right-zero-YES (`g62b-zero-yes`, a fresh
    node; the search says `just 0` for the right AND the cat —
    agreement four times over). NOT YET OPENED: unbounded rights for
    the DECISION, and the right-half `rz?` as COMPUTATION rather than
    hypothesis (that is the engine's `nrp-go`, not this line's).
    COST: five new definitions, three thin wrappers, fourteen battery
    terms, two new searches (probed first, both `just 0`):
    `SumTests` ~26 s incremental, `Semilinear` ~28 s.
    TOOLCHAIN NOTE: a `where` block's items are scope-checked IN
    ORDER — a definition may not use one written later in the same
    block (measured: `Not in scope` for the forward name; order the
    block). Implicit arguments must be BOUND in a clause head
    (`allp-len∈ { r } []`) — signature binders do not enter the
    clause for free. Positional implicit pinning silently MISBINDS
    when skipping (`f {r} {nε}` binds nε as the SECOND binder —
    name them: `{nε = nε}`). An absurd pattern goes at the level
    where the constructor STOPS matching: `2 ≤ 1` is `s≤s ()`, not
    `s≤s (s≤s ())`. And tree TERMS need character literals
    (`LetterU 'c'`), not pattern-variable names.
    TOOLCHAIN NOTE worth keeping: the first `Ctx` declaration shadowed its
    implicit `s`/`l` with the explicit argument of the same name, leaving an
    INVISIBLE unsolved metavariable at every use site — Agda compiles the
    shadowed declaration happily; an `UnsolvedMetaVariables` reported at a
    constructor's name position, with the index pinned, means "an implicit
    binder is unreachable in the telescope".
  * THE ZERO DECIDED AT EVERY SIDE-DESCRIBED RIGHT (this increment,
    `Semilinear side-form?`/`cat-zero-side?`/`cat-zero-pmp`/
    `meet-pmp`, with `Side-pmp`/`Side-bdd` and the `⊕`-transport
    `shift-⊕ʳ`). The engine's OWN classification — `Sem-side`'s
    `Side` — becomes a decision input: `side-form?` reads any
    descriptor in one pass and reports a period ITERATOR (transported
    through `∪` by injection, through `⊕` by pairing with a `minVal`
    member of the other factor) or a merged BOUND (`⊔` at sums, `+`
    at cats); the bound branch runs (62)'s scan, the period branch
    CONSTRUCTS the meet — `meet-pmp` at `k = p · d`, `d` the
    smallest left-body member (`realize` + `lb` give `d ≥ 1`;
    `repl`/`AllP-repl`/`Tot-repl`/`addP≡*` make `k` a star length,
    `dist-iter` a right difference). The finding worth recording:
    AT PERIODIC RIGHTS THE MEET NEVER FAILS — some multiple of the
    period always lies in the left star's spectrum — so the pmp
    branch is an always-YES theorem (`cat-zero-pmp`), not a
    two-sided decision. Measured at three nodes: fresh
    `( p q ) ★ ● ( g h ) ★` — the descriptor SUCCEEDS there
    (`g63-sd-just`), the decision says YES, the right's own zero is
    refuted by (57)'s `★-nozero` (so the zero comes from the MEET
    arm as the construction says), search `just 0` agreeing (probed
    first); then (61)'s two nodes re-driven by the COMPUTED
    descriptor instead of hand certificates — SAME answers NO/YES,
    and the bound the NO branch scans now comes from `⊔` (3, not the
    hand certificate's 2). NOT YET OPENED: rights the descriptor
    cannot describe (`Sem-side ≡ nothing` — the mixed-cat spectrum
    arithmetic), the bounded-right `rz?` as computation, and engine
    totality at cats (`●-Row★`, the headline).
    COST: eight new definitions (one helper lemma, `addP≡*`),
    sixteen battery terms, one new search (probed first, `just 0`):
    `SumTests` ~30 s incremental, `Semilinear` ~27 s.
    TOOLCHAIN NOTE: stdlib 2.4's `m≤m⊔n`/`m≤n⊔m` take their bounds
    EXPLICITLY (`m≤m⊔n u v : u ≤ u ⊔ v`, `m≤n⊔m u v : v ≤ u ⊔ v` —
    the second argument list is the LEFT summand's name, easy to
    transpose: `m≤n⊔m v u` fails with the two bound names swapped in
    the error). `addP p q ≡ q * p` does NOT follow from `*-suc`
    directly — `suc-*-≡` ((58)'s lemma) is the right bridge.
  * THE CRITERION AS AN ENGINE RULE — MEASURED AS SHADOWED (this
    increment, `Semilinear cat-zero-pmp-go`/`lb-minVal`, SumCompose
    `●-min-★meet-go`). The (63) decision runs with NO hypotheses:
    the no-pair certificate is the NEGATIVE ANSWER of the engine's
    `rp?` at the body (`Descend RP` is literally the Σ over
    `⊢ _ >ᵍ _`), the members-≥-1 bound is `StarBound len≥1`, the
    descriptor is `Sem-side`. The pair goes to `zero-MGP` — a gap-0
    pair is automatically minimal — so the criterion's construction
    becomes a PUBLISHED record, and the `●` dispatch gains a NINTH
    rule (end of the tail: after the four star scans, before the
    pair pool). THE BATTERY MEASURES ATTRIBUTION, not just outcomes:
    at each of three nodes a NINE-BIT mask, one bit per rule, set =
    decline. Bounded right `( ( a b ) ● ( c d ) )`: mask 509 — every
    rule declines EXCEPT the §6.2 star-scan, node `just 2`; the new
    rule declines BY DESIGN, and (62)'s decision re-driven by the
    COMPUTED descriptor bound and the engine's `rp?` says NO — the
    same answer as the published `just 2`. Periodic right
    `( ( a b ) ★ ● ( c d ) )` whose own record carries NO zero
    (`zm? ≡ false`): mask 446 — the new rule ANSWERS (bit 0 clear),
    both zero arms and all four star scans and the pool decline —
    BUT `●-dist` answers too and sits earlier, so IT publishes the
    `just 0`. Star over a pair-carrying body: mask 318 — the
    right-zero arm publishes first. THE FINDING: the bridge Semilinear
    §8 asked for ("no lemma here makes the SEARCH publish at a given
    node") is BUILT — a search rule now runs the criterion's own
    construction — while at EVERY node tried an earlier rule reaches
    the node first; the class where the new rule would be the ONLY
    route is named: a right `Sem-side` describes WITH A PERIOD while
    `Dist-go` declines on it. NOT YET OPENED: that class as a witness,
    the bounded-descriptor half as a search rule, and engine totality
    at cats (`●-Row★`, the headline).
    COST: two Semilinear definitions, one SumCompose rule + chain
    edit, one driver-list edit, ~35 battery terms (three attribution
    masks, all probed first): `SumTests` ~27 s incremental, the
    chain gate unchanged — no earlier verdict moved (the rule answers
    0, the least a gap can be, and sits at the END of the tail).
    TOOLCHAIN NOTE: an UNIMPORTED constructor in a `with` clause
    presents as `NoParseForLHS` ("Could not parse the left-hand
    side … | just k"), NOT as `NotInScope` — suspect imports first.
    And a boolean equation as a second with-scrutinee does NOT give
    an absurd pattern (`| yes rp | ()` over `is-yes? d ≡ false`
    reports `ShouldBeEmpty` on the REFL side): extract the witness
    through a small helper pattern-matching the `Dec`/`Maybe`
    directly.
  * THE CRITERION RULE AS FIRST PUBLISHER — A DON'T-KNOW DECIDED
    (this increment, battery only: the witness search for (64)'s
    named class). THE SEARCH WAS ANSWERED BY A SIDE THEORY, not by
    shape guessing: `∪-merge` MERGES two pumps into one `sdd-pmp`
    (product period), and `⊕-merge` passes a pump through a bounded
    factor — so every reachable `sdd-pmp` right is answered by
    `●-goM-★`'s `●-mult` pmp clause, which builds the SAME meet as
    the criterion (`repl b₀ q`, `AllP-repl`, `rp-★-list` — the twin
    of `meet-pmp`); at a BARE-STAR left the meet rule is thus
    STRUCTURALLY SHADOWED (measured at 6 nodes: the block, a zero
    arm, or `●-dist` reaches the node first, always with the same
    value — 0 is 0). The escape is the `sdd-cat` catch-all —
    reachable exactly when one ⊕ factor's side is an `sdd-sum`, a
    BOUNDED beside a PUMP under a concatenation — which `●-mult`
    declines at BY CONSTRUCTION while `side-form?` lifts the period
    through `⊕-lift`. THE WITNESS: right
    ` ( ( a ) + ( b ⋯ g )★ ) ● ( h i j ) ` at the (64) star left:
    lengths {3,4} ∪ {3,9,15,…} make the left's balance 2
    UNREALIZABLE as a right distance (`●-dist` declines — measured),
    `●-goM-★` declines (`sdd-cat`), the four star scans, the pair
    pool and both zero arms decline, the right's own minimum is
    POSITIVE (`just 1`) — mask 510, every rule declines EXCEPT
    `●-min-★meet-go`, and the node publishes `just 0` with a
    zero-minimum record. THE DISABLEMENT PROBE (measured during
    development, not pinned in the battery): with the rule's body
    replaced by `nothing` the node reads `KnownM-go ≡ nothing` — the
    rule IS the difference at this node. THE BOUNDARY pinned too:
    the same shape with an `sdd-pmp` top side and DENSE right
    distances (` ( ( a b c ) + ( d e )★ ) ● ( f g ) `) — `●-dist`
    answers first (mask with bit 6 clear). NOT YET OPENED: the
    CONVERSE of (35) — completeness of the nine-rule list — and the
    headline `●-Row★`.
    COST: no new definitions, ~18 battery terms, five development
    probes (masks measured first): `SumTests` ~50 s incremental.
    TOOLCHAIN NOTE: RE literals nest ONLY to the innermost loc —
    every `●`/`+` in a multi-factor spine needs its OWN paren and
    loc (`( L ● R ` loc )`); building long bodies through named
    components is the readable form.
  * CALIBRATION OF THE RULE'S EXTENSION (this increment, battery
    only): the FULL headline `dec-Iso?` is run at the (65) node.
    THE VERDICT: `dec-Short?` YES (a DEFICIT pair — the witness is
    not extracted; the right's two length families make it
    unsurprising),
    `dec-Long?` YES, `dec-Iso?` publishes NO via `short→noniso₁`.
    THE LOCALIZATION, measured with the rule's body replaced by
    `nothing` at a standalone copy of the shape: the Iso verdict is
    UNCHANGED — the pair-form machinery reaches the node WITHOUT the
    M record (`KnownD-known` makes the D side total). So (65)'s
    "don't-know decided" is precisely about THE MINIMUM RECORD —
    `KnownM-go`/`mgapSC`/`zeroMin-go` — which the criterion rule alone
    produces (mask 510) and nothing else does at that node; the
    headline's Iso decision is NOT extended there. THE RECORD AND
    THE PAIR-FORMS COEXIST: minimum 0 alongside a ShortPair and a
    LongPair witness — `noniso₁` reads the ORDER defect, not the
    gap. NOT YET OPENED unchanged: the CONVERSE of (35), `●-Row★`.
    COST: no new definitions, ~6 battery terms, two development
    probes: `SumTests` ~26 s.
  * THE ROW REDUCED TO ONE NAMED RESIDUAL (this increment,
    `SumDriver Row★-core` + `●-row★-reduce`). The CONVERSE of (35)
    has been the stated open item as prose; it is now a TYPE.
    Unfolding `KnownM-go`'s `●` clause ONE with-level at a time (the
    shape of `●-row★-0ˡ`/`●-row★-rn`), the branches that need no
    completeness argument close as theorems: at an UNRELATED left the
    derivation-free `●-go` clause is TOTAL at a published right
    record (both polarities — `mgp-●ʳ`/`inv-NRP-●`, the three `no`
    clauses), and an unknown child record refutes itself against the
    row's own `hl`/`hs`. What remains is exactly one case — related
    left with a record, right with a record, `●-goM` AND
    `●-min-★rn-go` both declining — and `●-row★-reduce :
    Row★-core → ●-Row★` turns that case into the row. TWO FACTS
    about the residual, pinned (§7 (67)): IT IS NOT VACUOUS — the
    (65) node pre-rule was a live instance (the disablement probe
    measured the list AND the bridge declining together, which is
    what the engine's `nothing` means); and ONE ARM CLOSES IT ON
    BOTH ROUTES — today `●-goM` answers at that node through the
    meet arm, and the bridge answers TOO, because its inner
    `●-goM-r0` (run at weaker left status, `kl ≡ nothing`) contains
    the same arm. The (39) pair was the same residual shape closed
    by the `dist-cat` arm — the pattern: every measured don't-know
    takes this shape, and each new arm discharges it at its class.
    THE SINGLE REMAINING QUESTION for the headline `dec-Iso?` is now
    `Row★-core`: prove it, or find a node where it fails.
    NOT YET OPENED unchanged.
    COST: one new type, one new proof (~30 lines, the with-mirroring
    was pattern-matched from `●-row★-rn` — it compiled first pass
    after the definition-order fix: the reduce must follow `●-Row★`),
    3 battery terms: `SumDriver` ~8 s, `SumTests` ~32 s.
    TOOLCHAIN NOTE: the reduce's outer branches bind the child
    records by REFUTING `nothing` (`| just kL` patterns after
    `| nothing = hl refl`) — no extraction helper needed when the
    absurd branch is already a clause.
  * THE RESIDUAL RUNS WITHOUT THE LEFT'S RECORD (this increment,
    `SumDriver Row★-core-free` + `●-row★-reduce-free`). The residual
    of (67) asks for TWO declines; the second one already contains the
    first in its record-free form. Reading the chain arm by arm, the
    left's record `kl` reaches `●-goM` through exactly three places —
    the left zero arm `zeroMin-go kl` (the shape `●-row★-0ˡ` proves),
    the single-valued-right lift `●-goM-flat` (the shape
    `●-row★-flat` proves), and `●-dist`'s PAIR POOL, where `min-rp kl`
    puts the record's minimal pair IN FRONT of the pair the `RP` proof
    carries: `●-or-second` shows the witness pair is always tried, so a
    record can only ADD answers, never remove them. Everything else is
    record-free — `●-goM-★`, `sfM-go`, the five §6.2 rules by
    signature, the pair-set scan by theorem
    (`●-min-pair-go-record-free`, pinned at the node where that arm IS
    the answerer: `g68-pool`, the same value with and without the
    record). And `●-min-★rn-go` never receives the left's record: its
    base clause and its `+` fallback both run `●-goM-r0 … nothing ks
    rl`. So the don't-know the engine can still reach at a related left
    with a published right record is witnessed by ONE decline, and
    `●-row★-reduce-free` turns that single decline into the row.
    MEASURED: the bridge ANSWERS at all three nodes of the (64) family
    (`g68-rn ≡ 7`) — which is what the (64) arm masks predict, their
    non-declining bits being the star-spectrum lift at `g64-n1`, the
    pair-set pool scan at `g64-R3` node, and the (63) meet criterion at
    `g64-n5`, every one of them record-free. No counterexample to the
    sharpened residual anywhere; the (65) node's bridge answer was
    already pinned in (67).
    NOT YET OPENED unchanged: `Row★-core-free` itself (a fortiori
    `Row★-core`) is still unproved — no counterexample either.
    COST: one new type, one new reduce (a copy of (67)'s with one
    hypothesis dropped), two small lemmas, 5 battery terms:
    `SumDriver` ~8 s, `SumTests` ~31 s.
    TOOLCHAIN NOTE (a real one, keep): a `with`-abstraction rewrites
    occurrences of its scrutinee in the goal and in context types ONLY
    for terms that match SYNTACTICALLY — a scrutinee with an implicit
    argument (`zeroMin-go {l} kl`) stops being rewritten once the proof
    nests deeper, so a Boolean test about it cannot be closed by `refl`
    at depth 2+ even though its value is known. Pin implicits, or move
    the test to its own shallow proof. Probing this on a 20-line
    example module took less than the one failed attempt in the real
    file would have.
  * THE RESIDUAL DISCHARGED ON A NODE CLASS (this increment, `SumDriver
    ●-min-★rn-base★` + `●-min-★rn★-zero` + `●-min-★rn★-block`,
    `SumTests §7 (69)`). At the left shape `m ★` the bridge is not a
    recursion at all: `●-min-★rn-base★` (`refl`) pins its value as the
    record-free chain at the STRUCTURAL pair a star always offers — the
    one-body forest against the empty forest (`choice-lr`), not the pair
    `rp?` searches for. Its decline is then a decline of that chain, arm
    by arm, and the first two arms are closed FROM OUTSIDE, in general:
    a gap-zero record on the right settles the node (`●-min-★rn★-zero`,
    `mgp-●-0ʳ`), and so does a publishing exact-distance block at that
    very pair (`●-min-★rn★-block`); the block's hypothesis is verified
    to HOLD at `g64-n5` (`g69-block5`), the node whose (64) mask 318
    named that arm. The third arm is §6.2's star-spectrum scan, and it
    is total ON ITS CLASS: over a bounded right `●-min-★` publishes for
    EVERY body, at every right status (`g69-★over` — `refl`, no case
    split), gate included (`g69-go`). The class boundary is COMPUTED,
    not assumed (`g69-bnd?` reads `bounds`): `g64-R1` is bounded
    (`g69-bnd1 ≡ true`) while the two starred rights of the same family
    are not (`g69-bnd3 ≡ false`, `g69-bnd5 ≡ false`) — their answerers
    are the (63) meet and the pair-set pool, and their residual is
    untouched. AT THE BOUNDED NODE the single hypothesis
    `Row★-core-free` asks for — the bridge declining — is FALSE
    (`g69-rn1`, `g69-free1`): the first node class where the residual
    is DISCHARGED.
    NOT YET OPENED unchanged: `Row★-core-free` itself; and one level up
    the family statement for the BRIDGE (`is-just (bridge) ≡ true` for
    every body over a bounded right) — blocked, see the note.
    COST: three lemmas (~40 lines), 12 battery terms: `SumDriver` ~8 s,
    `SumTests` ~26 s.
    TOOLCHAIN NOTE (the wall, worth recording): the chain RE-EVALUATES
    each arm's decision term from the arm's OWN definition, so a split
    made in the caller never feeds into it — after splitting `rp? m` the
    goal still carries `●-min-★-go … | rp? m`, after splitting
    `bounds s` still `●-min-★ … | bounds s`, and the chain's own
    application stays `with-17750 nothing … ks`. With-abstraction
    reaches SYNTACTIC occurrences only, and a generated
    with-application argument is not one (five attempts, all
    `UnequalTerms`). What DOES work: (i) an equation HYPOTHESIS about a
    decision term (`zeroMin-go ks ≡ just (q , eq)`) is refined by the
    split, so its opposite branch closes by absurdity — that is how both
    general lemmas above are written; (ii) a CONCRETE regex makes the
    arm's internal `with (bounds s)` compute, so `refl` proves the rule
    total for a schematic body. Probing both in a 12-term module
    (2.3 s) beat five 7 s attempts in the real file.
  * THE RESIDUAL DISCHARGED AT A WHOLE FAMILY (this increment, `SumTests
    §7 (70)`). The two general lemmas of (69) are put to work at the
    two nodes (69) could NOT reach — the ones whose rights are
    UNBOUNDED. Their hypotheses are verified there: the exact-distance
    block publishes at the star's structural pair over the pump right
    `g64-R3` (`g70-bl3`), and the right `g64-R5` carries its own
    gap-zero minimum in its published record (`g70-z5`, `g70-zm5`, the
    record-level form of the (64) fact `g64-rzR5-yes ≡ true`). The
    bridge's publication at `g64-n3` and `g64-n5` is then a
    DERIVATION (`g70-rn3`, `g70-rn5` — applications of the lemmas, not
    `refl` of the engine; `g69-rn3`/`g69-rn5` stand as the independent
    computation), and the residual's single hypothesis is refuted at
    both (`g70-free3`, `g70-free5`). The (64) family — one bounded
    right, one pump right, one starred union — is DISCHARGED at every
    node: the don't-know shape `Row★-core-free` asks about is empty on
    a whole family, and the derivation agrees with the (64) masks
    (bit 6 clear at `n3`, bit 7 clear at `n5`) instead of reading them.
    MEASURED LIMITS, all three as negatives: (i) ONE predicate for the
    chain's arms does NOT work — `●-goM-r0 … nothing ks p ≡ just k`
    never rewrites, because after the first split the next arm sits in
    the goal as `(●-goM-d … | ●-or (with-3124 …))`, and a
    with-application as a hypothesis TYPE makes Agda answer
    `NotImplemented: type checking of with application`; the
    ARM-LEVEL form is the finest statable hypothesis, and it suffices;
    (ii) the third arm's class totality does NOT extend to unbounded
    rights — §6.1's scan decides through `●-pad-sem`, whose question is
    the body's pair difference (`lenU` of a schematic tree, a neutral),
    so its own with-application stays frozen (`with-3124`, over the
    pump side `sdd-pmp`); (iii) a bare `refl` does not prove the chain
    for a schematic body even over a BOUNDED right (measured:
    `with-17718 …`): (69)'s per-arm statements, not a chain statement,
    are what moved. COST: no new engine code, 9 battery terms
    (`SumTests` ~26 s); the four probe questions (chain-level form,
    scan-arm totality over a pump, multi-arm with-descent, bridge
    spine composition) were settled in a 2.3 s module before one line
    was written in the real files.
  * THE DISCHARGE BECOMES A RECURSION STEP (this increment, `SumDriver
    ●-min-★rn-spine`, `SumTests §7 (71)`). (69)/(70) discharged single
    nodes; the bridge is itself a recursion, and its `●` clause — peel
    the last spine factor, recurse at the smaller left over an
    ACCUMULATED right — yields a composition law: two publishing legs
    make the spined left publish. The law is stated at arm-level
    equation hypotheses (the same granularity that worked before); its
    proof is a mirrored two-level split, and the ONE subtlety that
    makes it typecheck is naming the legs by the calls themselves:
    the outer with binds a fresh pattern variable, so a hypothesis
    written against the pattern variable never rewrites — the first
    equation is split through `just-inj` to identify it (measured:
    the direct `is-just`-hypothesis form stays `Missing with-clauses`
    / `UnequalTerms`). §7 (71) runs the law at a NEW node class:
    PADDED-STAR lefts `(m ★) ● pad`, one factor then two, over the
    (64) bounded right — the first discharge whose inner legs run at
    the right the RECURSION BUILT (`g71-A`), not at a written right.
    The class travels with the recursion: `g69-bnd? g71-A ≡ true`,
    and §6.2's scan is total over the built right for every body
    (`g71-★over`). WHAT ANSWERS THE LEGS IS MEASURED, not assumed:
    all three (69)/(70) arm hypotheses FAIL at the built right (the
    block declines — padding moves the exact distance, `g71-blkA-no`;
    no gap-zero minimum, `g71-zmA-no`; the scan's CLASS theorem holds
    but this body is a PAIR, and `rp?` answers at the body, not the
    star); the (64) picture function reads the answering arm — mask
    509, the same picture as `g64-n1`, the star-scan's pair branch.
    MEASURED LIMITS: the `+` clause has NO two-leg law — mirroring
    its tree (split `rp?`, the branch bridges, the fold `+-goM`)
    still ends `Missing with-clauses`, because the fold's `nothing`
    branch continues into the whole chain `●-goM-r0 {(a + b) …}`:
    sum nodes stay open. The DESCENT form (a decline at a `●` left
    witnessed at a smaller left) does not typecheck directly: the
    whole-node hypothesis is refined to the chain's with-APPLICATION
    `with-18162 … | ●-min-★rn-go x …`, not a function value —
    `just≢nothing h` gives `UnequalTerms`, `h | ()` gives
    `NotAnExpression`; the law's contrapositive carries the content.
    CONTROL kept in the battery: the node is ALSO provable by `refl`
    (`g71-rn1-direct`) — the law adds the derivation and the class,
    not a fact at this node. COST: one 15-line lemma + a 2-line
    helper in `SumDriver`, 27 battery terms (`SumTests` ~30 s); the
    six probe questions (law form, `+` mirror, descent form, `rp?`
    at star vs body, which arm answers, iteration) settled in a
    ~7 s module first.
  * THE ONE-HYPOTHESIS FORM, AT EVERY LEFT (this increment, `SumDriver
    ●-min-★rn-witness`, `SumTests §7 (72)`). (71) closed with "the
    `+` clause has no two-leg law" — true of the ARMS. But the wall
    was never about arms: the bridge is Maybe-valued, so a
    publication at ANY left is carried by ONE equation, the top-level
    `●-min-★rn-go l ks ≡ just r` — `Row★-core-free`'s `h` read the
    other way, no bare-star restriction, no arm structure named. The
    content of a discharge moves entirely into PRODUCING `r`. Run at
    the class (71) named as open terrain: SUM-node lefts `(a + b) ● s`
    — three nodes (bounded right; starred right; bounded right with
    branch lengths 2,3 and NO gap-zero minimum, `g72-zm3`): witness
    extracted, equation `refl`, don't-know refuted at all three
    (`g72-free1/2/3`). The (64) picture function reads what answers
    where — mask 63 at the bounded node (the EXACT-DISTANCE block;
    the star arms all decline at a sum left, they need the shape),
    159 over the starred right (seq, tail), 191 at the zero-free
    right (star-spectrum, seq, tail). The nine-rule picture needed
    the (64) `g64-rp✓` extraction at a SUM left (`g72-L+-yes`), and
    its block arm takes the extracted pair — first time the exact-
    distance rule is seen ANSWERING at a sum node. MEASURED, the
    general form's true cost: the discharge here has NO leg
    structure — it is the witness equation at the node, computed;
    the `+` clause still has no law. The with-AGGREGATION form was
    probed and half works: `with call | h` DOES destructure a
    refined equality hypothesis (absurd branch `| ()` typechecks; it
    also cleans the extraction idiom — `with rp? r | p` makes the
    `no` clause absurd, no filler needed) — but at the real chain
    the refined `h` has a with-APPLICATION in its type and
    with-matching it answers `just is not a constructor of the
    datatype _≡_`; the DESCENT form of (71)'s spine law is
    unreachable from both readings (unevaluated leg split: `refl`
    fails against the abstracted argument; evaluated: the whole-node
    hypothesis will not rewrite). `●-row★-reduce` gets no witness
    form either — it is not a Maybe-valued engine, it IS the
    reduction to absurdity; the witness form applies to the BRIDGE.
    COST: one 3-line lemma in `SumDriver`, 26 battery terms
    (`SumTests` ~31 s); six probe questions (bridge computes at a
    sum left? which mask? does the class decider move? do the
    branch legs answer n3? with-aggregation control, descent retry)
    settled in a ~4 s module first.

```agda
-- helper: the exact star-free search declines ONLY at a
--   star-containing regex.
-- Used by: `●-go-known`, `KnownM-go-sf`, `●-rn-never-sum-sf`,
--   `●-row★-core-sum-sf` (THIS module).
sfM-go-nothing : ( r : RE ) → ( e : sfM-go r ≡ nothing ) → ¬ StarFree r
sfM-go-nothing r e with sf? r
... | yes sf = λ ¬sf → just≢nothing e
... | no ¬sf = ¬sf

-- Lemma: a star-CONTAINING regex carries a length-ordered related
--   PAIR (NRP). At a STAR the pair is the canonical one — the star
--   derivation `star-cons-nil` relates a singleton forest to the
--   EMPTY forest (the ε-tree of the star), and the length side is
--   `z≤n` (the same witness `rp?`/`nrp-go` hardcode). It travels up
--   the spine through the transports the core search `CT-go` runs: at
--   a `+` an injection (`nrp-+ˡ`/`nrp-+ʳ`), at a `●` a padding with
--   one tree of the sibling (`nrp-●-padˡ`/`nrp-●ʳ-pad`, no property
--   of that tree needed). The recursion follows the regex; at a
--   `+`/`●` the `sf?` split picks the star-containing factor (both
--   factors star-free is absurd). This is the `CT-go` witness, stated
--   as a theorem: the EMPTY verdict `inj₂` is IMPOSSIBLE at a
--   star-containing regex.
-- Used by: `+-row`, `noSide-zeroPair`, `●-rn-never-NoRel` (THIS module).
-- Cited by: the TOTALITY-M analysis.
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
--   (`minDiff-ub-go-just`, Semilinear §8/§9); the ONE configuration it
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
-- Used by: `noSide-zeroMin` (THIS module); the `noSide-*` anchors of
--   §7 (27) of `SumTests`.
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
--   `zeroMin-go` reads that number as a test. At the `+` dispatch the
--   zero arm (`mgp-+ˡ0`/`mgp-+ʳ0`) therefore fires before `+-ub` is
--   consulted: a DECLINED child side never declines the node.
-- Used by: the `+-row` clauses and `noSide-⊥` (THIS module); the
--   `noSide-node-min` anchor of §7 (27) of `SumTests`.
noSide-zeroMin : ∀ { r : RE } → ( kr : KGap r )
  → ( Sem-side (lenSL r) ≡ nothing ) → is-just (zeroMin-go kr) ≡ true
noSide-zeroMin {r} (inj₂ ¬nr) ns
  = ⊥-elim (¬nr (proj₁ (noSide-zeroPair r ns)))
noSide-zeroMin {r} (inj₁ ( p , minp )) ns with noSide-zeroPair r ns
... | q , eq with keyN {r} p ≤? zero
...   | yes p0 = refl
...   | no ¬p0 = ⊥-elim (¬p0 (subst (keyN {r} p Nat.≤_) eq (minp q)))

-- The BLANKET `+` row: the dispatch NEVER declines at KNOWN children
--   — no hypothesis at all. The case tree is `+-rowM`'s verbatim with
--   `nub` dropped; its chain binds the zero-minimum tests with `in`
--   (`zeroMin-go kl in gₗ | zeroMin-go ks in gₛ`), and the four `nub`
--   leaves become the scan leaf read TOTAL: at two PUBLISHED sides
--   `minDiff-ub-go` answers (`minDiff-ub-go-just` — the window oracle
--   `WindowSide-go` is total on sides, Semilinear §8/§9), and a
--   DECLINED side contradicts the child's own KNOWN status through
--   the no-side theorem (`noSide-zeroMin`: the declined side FORCES
--   a zero minimum — its `is-just (zeroMin-go kl) ≡ true` transports
--   along the chain equation `gₗ` to `false ≡ true`) — the §7 (26)
--   pre-emption, promoted. With this row the `KnownM-known` driver
--   needs ONLY the `●-row`.
-- Used by: `KnownM-known-sf` (the star half of the row bridge, THIS module).
-- Cited by: the TOTALITY-M discussion.
+-row : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( e : KnownM-go ( l + s ` loc ) ≡ nothing ) → ⊥
+-row {l} {s} {loc} hl hs e with KnownM-go l | KnownM-go s
+-row {l} {s} {loc} hl hs e | nothing | _ = hl refl
+-row {l} {s} {loc} hl hs e | _ | nothing = hs refl
+-row {l} {s} {loc} hl hs e | just kl | just ks
    with at-dec l zero | at-dec s zero | zeroMin-go kl in gₗ | zeroMin-go ks in gₛ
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
    | yes _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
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
    | yes _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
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
    | no _ | yes _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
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
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hlu hsu (WindowSide-go l s sl ss)
           | minDiff-ub-go-just hlu hsu sl ss
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | nothing | ()
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₁ md) | _ = just≢nothing e
+-row {l} {s} {loc} hl hs e | just kl | just ks
    | no _ | no _ | nothing | nothing | inj₁ hlu | inj₁ hsu | just sl | just ss | just (inj₂ P) | _ = ⊥-elim (P (pair₂-ub l s hlu hsu) ≤-refl)

-- the STAR row of the M oracle: at a STAR the status is NEVER
--   missing — `mgpZ-go` answers at every body (MinGap §3). The case
--   tree mirrors `mgpZ-go`'s single test (its two branches both
--   publish).
-- Used by: `KnownM-known-sf` (THIS module); the `KnownM-go-★*` battery
--   lemmas (test.SumBattery, read by the §7 (29)/(31) chains).
★-knownM : ( m : RE ) → ( nε : ε∉ m ) → ( loc : ℕ )
  → ( e : KnownM-go ( m * nε ` loc ) ≡ nothing ) → ⊥
★-knownM m nε loc e with rp? m
... | yes _ = just≢nothing e
... | no  _ = just≢nothing e

-- ===== THE ROW ON THE SHAPES ITS OWN DISPATCH READS OFF THE RECORDS ==

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- helpers: two constructors of `Bool` are not equal — what discharges
--   the arm a pinned polarity excludes.
-- Used by: `Maybe-polarity` (THIS module); the `false`/`true` clash
--   refuters in the battery and the §7 probes.
¬f≡t : ( e : false ≡ true ) → ⊥
¬f≡t ()

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THREE SHAPES ON WHICH THE ROW IS A THEOREM. `●-Row★` is a hypothesis;
--   on these three it needs none, and they are exactly the shapes the
--   `●` clause of `KnownM-go` reads off its TWO records plus the engine
--   tests `flatVal-go`/`rp?`:
--   * the LEFT publishes a ZERO minimum — `mgp-●-0` propagates it
--     through seq₁, the first arm of `●-goM`;
--   * the RIGHT publishes a ZERO minimum — `mgp-●-0ʳ` propagates it
--     through seq₂, the first arm of `●-goM-r0` (a clause reached only
--     past the `rp? s`/`flatVal-go` short-circuit of `●-goM-r`, which the
--     proof mirrors);
--   * the RIGHT is SINGLE-VALUED (`flatVal-go` publishes) and carries NO
--     related pair — `mgp-●-flat` lifts the left's verdict, either
--     polarity.
--   Each proof runs the dispatch one with-level at a time, as `●-norowM`
--   and the `+-row` tree do: a publication at any level is absurd
--   against the row hypothesis, and the PINNED POLARITY of the shape is
--   what closes the arm the shape excludes — that is why the shape
--   hypotheses are written as Boolean equations.
--   A FOURTH PIECE IS `●-row★-rn` below: the row is discharged wherever
--   the re-association bridge `●-min-★rn-go` publishes, whatever the
--   record-level rules did.
--   WHAT STAYS OPEN is everything else: both records publish a POSITIVE
--   minimum and the right is multi-valued or pair-carrying. There the
--   answer can only come from the exact-distance rule `●-dist`, the five
--   §6.2 record scans, or the re-association bridge — and §7 (32)
--   measures exactly that region: at the eighteen star-containing nodes
--   it tries the row HOLDS, and at the fourteen that are genuine
--   instances of it (the other four have an UNRELATED left, so the
--   engine takes its derivation-free `●-go` branch there) one of
--   `●-dist`, `●-goM-★` or the §6.3 pair-set scan fires — the union of
--   the three is exactly those fourteen (`r32-cover-is`).
-- Used by: §7 (32) of `SumTests` (exercising the moved machinery).
-- Cited by: the §8 audit (this module; the shape the open row still has).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE FIRST STEP OF THE CHAIN, AS A THEOREM: A ZERO MINIMUM =====
--   ===== OF THE LEFT FACTOR IS ENOUGH — `●-goM` PUBLISHES =====
--
-- §7 (32)-(34) measure the dispatch chain piece by piece and the first
--   piece is the biggest: `r32-bothZ?` isolates the nodes where NEITHER
--   zero arm fires, and it is empty at every node of (33) and (34) and
--   at 44 of the 48 instances of (32). Here the LEFT half of that piece
--   is a THEOREM, so it stops being a measurement. Note this is NOT the
--   shape `●-row★-0ˡ` covers: that one concludes about the ORACLE; this
--   one concludes about the ENGINE, `●-goM` itself, and needs no
--   hypothesis about the right factor at all — the left's zero test is
--   the first action of the dispatch.

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE SECOND LINK — THE ZERO MINIMUM OF THE RIGHT FACTOR. `●-goM-r`
--   reaches `mgp-●-0ʳ` (seq₂) past the left's zero arm and past the
--   single-valued-right lift, and its complement is exactly what
--   `r32-bothZ?` measures (empty at every node of (33) and (34)). It is
--   a THEOREM below — but only in ONE shape of hypothesis, and the
--   difference is worth recording, because it is the same obstacle the
--   row itself will run into:
--
--   the arm lives INSIDE `●-goM-r0`, whose first action is
--   `with (zeroMin-go ks)`. For the `with` in the PROOF to refine the
--   goal, the scrutinee `zeroMin-go ks` must occur in the goal's normal
--   form — and it does, since `●-goM-r0` applied to a record is stuck
--   exactly there. So a hypothesis pinning `is-just (zeroMin-go ks)`
--   DIRECTLY works, while one pinned through `zm?` at the `Maybe` level
--   does NOT (the scrutinee is then hidden inside another definition and
--   no abstraction fires). The helper below is the arm, isolated;
--   `●-goM-0ʳ` mirrors the dispatch down to it.

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE RIGHT-FACTOR CLASS: A GAP-ZERO RIGHT MINIMUM DISCHARGES
-- ===== THE BRIDGE, NOT JUST THE DISPATCH — §7 (78) + (79) =====

-- THE CLASS IS A TEST, NOT A HYPOTHESIS. A right RECORD whose minimum
--   sits at LONG-GAP ZERO (`zeroMin-go ks ≡ just _`, `zm?` at the `Maybe`
--   level) is decidable data, in the same style as `rp?`/`uniq?`/
--   `flatVal-go`. (35) proved the class settles the RECORD-LEVEL
--   dispatch (`goM-r0-0ʳ`, `●-goM-0ʳ`: the zero arm of `●-goM-r0` is
--   its first action). What was NOT known is the one rule the open row
--   still asks about — `Row★-core-free`'s hypothesis is a DECLINE OF
--   THE BRIDGE `●-min-★rn-go`, and the bridge's publications were only
--   ever MEASURED (`●-row★-rn` takes one as a hypothesis; §7 (33)/(34)
--   read the bits `r33-rn-is`/`r34-rn-is`). Here that measurement
--   becomes a theorem on the class: AT A GAP-ZERO RIGHT MINIMUM THE
--   BRIDGE NEVER DECLINES, AT ANY LEFT.
--   The proof recurses along the BRIDGE'S OWN clauses and each arm
--   ends where the engine lands: ε and a LETTER go to `●-go`, which
--   publishes at ANY published record (`●-go-≢nothing`/`●-go-publish` —
--   the class is not read there at all); a STAR and a `+` end in
--   `●-goM-r0`, whose first action is the zero test (`goM-r0-0ʳ`); a
--   `+` first descends into its two branches, and the class is
--   INVARIANT under that step — both calls read the same `s`. (78)
--   stopped at the `●` clause, whose second call reads the PRODUCED
--   accumulator `y ● s` as right factor, and named the one property
--   needed (`Closure-0`) after the syntactic route was seen to be
--   stuck: the produced witness is a symbolic padded/relabelled tree
--   (`mgp-●-0ʳ`, `mgp-inv-assoc`, `mgp-ldist`) and `keyN` of it does
--   not reduce — a symbolic `∸` (the obstruction the `stuck ∸` note in
--   `SumCompose` records). (79) PROVES it, and the proof is SEMANTIC,
--   not syntactic: state the class as `ZeroGap r` — the LANGUAGE has an
--   ordered pair at gap zero — then padding carries it across any factor
--   (`ZeroGap-●ʳ`: `nrp-●ʳ-pad` builds the pair, `gap-●-pad` says the
--   padding CANCELS, so no shape computation is asked), and a RECORD of
--   such a language passes the engine's test because the minimality
--   field bounds the record's own minimum by that pair (`zeroMin-go-yes`);
--   an `inj₂` verdict at such a language is absurd on the spot. The two
--   forms agree in both directions (`zeroMin-go-witness`), so the test IS
--   the class — and the left-shape restriction (78) had to state the
--   theorem under (a left with no top-level `●`), its predicate, and
--   the closure-consuming lemma are all discharged and GONE.
--   The payoff is the corollary `●-row★-rn-0`: at a `●` node whose
--   right factor publishes a gap-zero minimum, the ORACLE never
--   declines — with no hypothesis about the left, not even that its
--   record exists, and no `rn` measurement. §7 (78)/(79) instance it at
--   the (34) battery, whose four right factors are all in the class
--   (measured `g78-z1`…`g78-z4`): all twenty nodes, the four
--   `●`-rooted ones included, stop being bits. MEASURED, AND IT LIMITS
--   THE CLASS: a BARE star is NOT in it (`g78-z-bare`: the test reads
--   the minimum PAIR's key, not the shortest word) and a node over such
--   a right publishes all the same by other routes (`g78-other`), so
--   the class is a sufficient condition, never a restriction on the
--   engine. What the row still asks about is now ONE kind: a right
--   whose minimum is POSITIVE — see the block below (the (80) block) for
--   the other kind, a right with NO related pair, and for the
--   classification of every right factor into the three kinds.
-- Used by: SumTests §7 (78)/(79).
-- Cited by: the §6.5 audit (the row's residual, a single kind now).

-- THE CLASS SEMANTICALLY: the LANGUAGE carries an ordered pair at
--   long-gap zero. This is what the test decides — `zeroMin-go-witness`
--   reads the witness out of a POSITIVE answer, `zeroMin-go-yes` turns the
--   class back into the test — and it is the form that COMPOSES.
-- Used by: `ZeroGap-●ʳ`, `ZeroGap-●ˡ`, `ZeroGap-+ˡ`, `ZeroGap-+ʳ`,
--   `ZeroGap-★rel`, `noSide-ZeroGap`, `RelPos-zeroGap`,
--   `●-row★-core-0ˡ-cls` (THIS module); `zeroMin-go-witness`,
--   `zeroMin-go-no*`, `zm?-class`, `zm?-no`, the `ZeroGap-★*` battery
--   lemmas (test.SumBattery); the §7 (79)-(85)/(107)/(110)/(112) probes.
ZeroGap : RE → Set
ZeroGap r = Σ[ q ∈ NRP r ] ( keyN { r } q ≡ zero )

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE STEP (78) NEEDED, AND IT IS CHEAP IN THIS FORM: padding by ANY
--   left factor, at ANY location, preserves the class. No computation
--   about the witness's shape: `nrp-●ʳ-pad` builds the pair past any
--   tree of the left and `gap-●-pad` says the padding cancels — which
--   IS key-preservation, since `keyN` and `gapP` are the same number.
ZeroGap-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap s → ZeroGap ( l ● s ` loc )
ZeroGap-●ʳ {l} {s} {loc} ( q , eq )
    = nrp-●ʳ-pad {l} {s} {loc} {anyTree l} q
      , trans (gap-●-pad {l} {s} {loc} {anyTree l} q) eq

-- the other direction, at a RECORD: its minimality field (`minp`)
--   bounds its own minimum by the zero pair, so the engine's own `≤?`
--   answers YES. (The `no` arm is that bound refuted, the same shape as
--   `noSide-zeroMin` — and since (166) it is not only a shape: the same
--   discharge is the `no` SIDE of `zeroMin?` (`SumCompose` §4), which
--   decides the test the wrapper `zeroMin-go` only reports.)
-- Used by: `●-row★-core-0ˡ-cls`, `Dich-pf` (THIS module);
--   `●-rn-go-0-closure`, `zm?-class`, `zeroMin-go-no`, `ZeroGap→Dich`,
--   `Dich-β-pf` (test.SumBattery).
zeroMin-go-yes : ∀ { r : RE } ( p : MGP r ) → ZeroGap r
  → is-just (zeroMin-go (inj₁ p)) ≡ true
zeroMin-go-yes {r} ( q₀ , minp ) ( q , eq ) with keyN { r } q₀ ≤? zero
... | yes p₀  = refl
... | no ¬p₀  = ⊥-elim (¬p₀ (subst (keyN { r } q₀ Nat.≤_) eq (minp q)))

-- helper: the derivation-free rule publishes at ANY published record —
--   at ε and at a LETTER `rp?` answers `no`, so the bridge reaches
--   `●-go` and the class is not read at all. (Positive form:
--   `●-go-publish`, further below.)
-- Used by: `●-rn-never-NoRel` (THIS module); `●-rn-go-0`,
--   `●-row★-rn-0`, `●-row★-¬rp` (test.SumBattery).
●-go-≢nothing : ∀ { l s : RE } { loc : ℕ } ( ¬rl : ¬ RP l ) ( ks : KGap s )
  → ( e : ●-go {l} {s} {loc} ¬rl (just ks) ≡ nothing ) → ⊥
●-go-≢nothing ¬rl (inj₁ qs)  e = just≢nothing e
●-go-≢nothing ¬rl (inj₂ ¬ns) e = just≢nothing e

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE STAR-FREE CASE OF THE ROW: THE CHAIN FALLS THROUGH =====

-- The chain at a RELATED left ENDS in the exact star-free search:
--   `●-goM` → `●-goM-r` → `●-goM-r0` → `●-goM-d` → `sfM-go
--   ( l ● s ` loc )`, and the five record scans of §6.2 run AFTER
--   that search, never INSTEAD of it. So a `nothing` out of ANY of
--   those four functions is a `nothing` out of `sfM-go`: the chain
--   never SKIPS the exact search. Each proof mirrors its function's
--   with-levels one at a time — the `just` arms are `just≢nothing`
--   against the row hypothesis `e` (whose type the with-abstraction
--   rewrites), and `in eq` names an intermediate result only where a
--   lemma below needs it as a hypothesis.
-- Used by: ●-goM-r0-sf (the next lemma), then ●-goM-sf; KnownM-go-sf.
●-goM-d-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( p : RP l )
  → ( e : ●-goM-d {l} {s} {loc} kl p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-d-sf {l} {s} {loc} kl p e with ●-dist {l} {s} {loc} kl p
... | just m     = ⊥-elim (just≢nothing e)
... | nothing with ●-goM-★ {s} {loc} l
...   | just m   = ⊥-elim (just≢nothing e)
...   | nothing with sfM-go ( l ● s ` loc )
...     | just k = ⊥-elim (just≢nothing e)
...     | nothing = refl

●-goM-r0-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-r0-sf {l} {s} {loc} kl ks p e with ks
... | nothing = ●-goM-d-sf {l} {s} {loc} kl p e
... | just k₁ with zeroMin-go k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing with ●-goM-d {l} {s} {loc} kl p in d
...     | just k = ⊥-elim (just≢nothing e)
...     | nothing = ●-goM-d-sf {l} {s} {loc} kl p d

●-goM-r-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM-r {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-r-sf {l} {s} {loc} nothing ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv ) = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | yes rp | _               = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | no ¬rs | nothing         = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₁ q)) ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv )
    = ⊥-elim (just≢nothing e)
...   | yes rp | _
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
...   | no ¬rs | nothing
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e with rp? s | flatVal-go s
...   | no ¬rs | just ( n , fv )
    = ⊥-elim (just≢nothing e)
...   | yes rp | _
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e
...   | no ¬rs | nothing
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e

●-goM-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-sf {l} {s} {loc} kl ks p e with kl
... | nothing   = ●-goM-r-sf {l} {s} {loc} nothing ks p e
... | just k₁ with zeroMin-go k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing = ●-goM-r-sf {l} {s} {loc} (just k₁) ks p e

-- THE STAR-FREE TOTALITY: `KnownM-go` publishes at EVERY star-free
--   regex. This promotes the docstring claim "a star-free regex
--   ALWAYS gets a verdict" to a theorem, and it is the STAR-FREE HALF
--   OF THE `●` ROW: at a node whose two factors are star-free the row
--   hypothesis is never needed — the chain's own fallback settles it.
--   The induction is on the regex. `ε` and `$` are the fallback's own
--   clauses (`e` absurd). At a `+`: the dispatch answers, or the node
--   is handed to `sfM-go ( l + s ` loc )` and its `nothing`
--   contradicts `sf-+`. At a `●` with a DERIVATION-FREE left the same
--   argument runs through `●-go`. At a RELATED left the oracle runs the
--   §6.2 chain FIRST, so a `just` out of it decides the node; when the
--   chain declines, the four lemmas above give a `nothing` out of
--   `sfM-go ( l ● s ` loc )`, contradicting `sf-●`. NOTE the shape of
--   the argument: the re-association dispatcher of §6.2-quinquies,
--   which the oracle consults only AFTER that chain, needs no argument
--   here — the chain's fall-through already rules the don't-know out.
--   (The dispatcher's own behaviour is not trivial to reason about from
--   outside: at a `+` left its value depends on `+-goM` of the two
--   RECURSIVE results, so any statement about it has to carry those
--   results as patterns. Dropped as unnecessary, not as false.) The
--   star constructor carries no star-free proof.
-- Used by: `KnownM-go-sf` (THIS module).

-- the same reading of the derivation-FREE-left clause of `●`: the
--   exact search is its last arm, so a don't-know there is exactly a
--   star-containing node. (Stated as a `⊥`, not as an equation: the
--   exact search's own verdict is a with-abstraction on `sf?`, and at
--   a VARIABLE node that is stuck — the equation cannot be produced.)
●-go-known : ∀ { l s : RE } { loc : ℕ } → ( ¬rl : ¬ ( RP l ) )
  → ( ks : Maybe ( KGap s ) )
  → ( e : ●-go {l} {s} {loc} ¬rl ks ≡ nothing )
  → ( sf : StarFree ( l ● s ` loc ) ) → ⊥
●-go-known {l} {s} {loc} ¬rl ks e sf with ks
... | just (inj₁ _) = ⊥-elim (just≢nothing e)
... | just (inj₂ _) = ⊥-elim (just≢nothing e)
... | nothing       = sfM-go-nothing ( l ● s ` loc ) e sf

KnownM-go-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-go-sf ε sf ()
KnownM-go-sf ( $ c ` loc ) sf ()
KnownM-go-sf ( l + s ` loc ) (sf-+ sf-l sf-s) e
    with +-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s)
...   | just k  = ⊥-elim (just≢nothing e)
...   | nothing = sfM-go-nothing ( l + s ` loc ) e (sf-+ sf-l sf-s)
KnownM-go-sf ( l ● s ` loc ) (sf-● sf-l sf-s) e
    with rp? l | KnownM-go l | KnownM-go s
...   | no ¬rl | _ | ks = ●-go-known ¬rl ks e (sf-● sf-l sf-s)
...   | yes rp | kl | ks with ●-goM {l} {s} {loc} kl ks rp in goM
...     | just k  = ⊥-elim (just≢nothing e)
...     | nothing = sfM-go-nothing ( l ● s ` loc )
                      (●-goM-sf {l} {s} {loc} kl ks rp goM) (sf-● sf-l sf-s)
KnownM-go-sf ( m * nε ` loc ) ()

-- ===== THE OTHER RIGHT-FACTOR CLASS: A PAIR-FREE, SINGLE-VALUED =====
-- ===== RIGHT, AND ITS RECORD HYPOTHESIS DISCHARGED — §7 (80) ========

-- (79) settled the row at a right whose record carries a gap-ZERO
--   minimum — a TEST on the record, so it says NOTHING about a right
--   whose verdict is the OTHER one, `inj₂ ¬ NRP s`: no related pair at
--   all. `●-row★-flat` already reaches such rights (SINGLE-VALUED:
--   `flatVal-go s ≡ just n`, and PAIR-FREE: `rp? s ≡ no`), but it asks
--   for that right's record as a hypothesis (`hs`). Here the hypothesis
--   is DISCHARGED: the class test itself builds a `StarFree` witness —
--   `flatVal-go` answers `just` only at `ε`, a letter, a `+` of two flat
--   parts or a `●` of two flat parts, and its star clause is a plain
--   `nothing`, i.e. exactly the star-free shapes (`flat?-sf`) — and the
--   star-free totality (`KnownM-go-sf`) then publishes the record
--   (`flat?-known`). So at this class the right-side content of the row
--   IS the test and nothing else.
--   WHAT REMAINS, AND WHY IT IS STRUCTURAL: the left's record (`hl`),
--   the row's standing hypothesis, which (79) does not need. The
--   asymmetry is not a gap in the proof: at a pair-free right the
--   record is an `inj₂`, the zero test cannot answer there
--   (`flat?-¬zm`), and the bridge (79) runs on exactly that test — so
--   the class that has no pairs cannot use it.
--   THE THREE KINDS a right factor can be, and what covers each:
--   (i) NO related pair — `flat?-known`, `●-row★-flat-0`, no right-side
--   hypothesis at all; (ii) `inj₁` with a gap-ZERO minimum — (79),
--   `●-rn-go-0`/`●-row★-rn-0`; (iii) `inj₁` with a POSITIVE minimum —
--   the row's residual, and now the ONLY kind left (the block BELOW,
--   (81), reaches into it from the node side: a PERIODIC right under a
--   star over a pair-free body gives the NODE a gap-zero pair, which
--   is (79)'s class (`Periodic`, `ZeroGap-★per`) — but a positive
--   minimum under a non-star left stays open. §7 (80) classifies
--   the battery's right factors with the computable `g80-kind`: a letter
--   and a letter concatenation are (i), a star over a `+` body is (ii),
--   a bare star is (iii); and it derives, instead of measuring, that
--   the (34) family's own right factors publish (`g80-S1`, `g80-S3`).
-- Used by: §7 (80) of `SumTests`.
-- Cited by: the §6.5 audit (the residual, ONE kind and no more).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE THIRD RIGHT-FACTOR CLASS: A RIGHT WITH A PERIOD WINDOW ====
-- ===== SIDE, AND THE ZERO PAIR IT GIVES UNDER A STAR — §7 (81) ======

-- (80) ended the case analysis of a right factor's verdict in one open
--   cell: kind (iii), an `inj₁` record at a POSITIVE minimum. That is
--   exactly where the (63) criterion lives — the battery's kind-(iii)
--   rights are all stars (`r32-d2★`, `r34-d2★`, `g64-R3`), and a star
--   is periodic. So the question is not whether the row can read a
--   zero minimum there: the RIGHT has none. It is whether the NODE
--   gets one, and (63) says when: the right's WINDOW LANGUAGE carries
--   a PERIOD with a member — the engine already computes that, as the
--   `inj₁` answer of `side-form?` on its own `Sem-side` verdict — and
--   the left is a star over a PAIR-FREE body. Then the construction
--   (`Semilinear meet-pmp`/`meet-cat-pair`) gives the node a pair at
--   gap ZERO: the node is IN (79)'s class. That is the composable form
--   of the criterion, and it is what a search rule cannot give: the
--   rule `●-min-★meet-go` publishes a record at the node, while this
--   says the node is a gap-zero language, which (79)'s `ZeroGap-●ʳ`
--   then pads through ANY spine above it and `zeroMin-go-yes` turns back
--   into the engine's test (`zm?-class`).
--   THE CLASS IS DECIDABLE AND IT IS THE ENGINE'S OWN: `per-go` packages
--   the two calls the rule reads. Its boundary is measured, and it is
--   DISJOINT from (69)'s class: a bounded right has no period, and a
--   class right is unbounded by meaning — so at a star left the two
--   classes cover the two halves of the right-status question in the
--   batteries, (69) bounded and (81) periodic, and no right is in
--   both. A right whose `Sem-side` produces NO side is in NEITHER test:
--   that is the §9 item the (63) block records. It is not a third class:
--   the block below reaches it, by CONSTRUCTING the period from the
--   right's own body instead of deciding it.
--   WHAT IT DOES NOT DO, and this is the honest limit: the rule needs
--   the LEFT to be ` m ★ ` with `m` pair-free, so it is a rule about a
--   NODE SHAPE plus a right class, not a right-factor class like (79)
--   and (80). It discharges the row at every node OVER such a node
--   (through (79)), and it does not reach a kind-(iii) right under a
--   non-star left. §7 (81) computes the class bit of every right the
--   batteries use: the three kind-(iii) rights are all in it, and the
--   pair-free single-valued rights of (80) are all outside it.
-- Used by: §7 (81) of `SumTests`.
-- Cited by: the §6.5 audit (the residual, and the class that reaches it).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE CLASS IS CLOSED, AND IT IS CREATED AT A STAR — THE ======
-- ===== RIGHTS THAT HAVE NO SIDE (Semilinear §9) — §7 (82) ==========

-- (81) introduced `Periodic` together with the test `per-go`, and every
--   §7 (81) instance went through that test. That emphasis was WRONG,
--   and (82) measures why: `per-go` is PARTIAL. `Sem-side` declines a
--   `mon` whose body's own side was declined (Semilinear §9, recorded
--   by its own `mc2-none`), and such a regex is not bounded either —
--   §7 (82)'s second table computes the pair of engine bits for every
--   right the batteries use and the digit for NO SIDE and NO BOUND is
--   NOT empty (two rights read it). Neither (69) nor (81) applies at
--   such a right, and the row above it is still asked.
--   WHAT REPLACES THE TEST IS A CLASS WITH INTRODUCTION RULES: it is
--   CLOSED under the constructors, and it is CREATED at a star from the
--   engine's positive-value decision `posVal`, without any side. In
--   composed form (`ZeroGap-★★`) this is a rule about NODE SHAPES: for
--   a pair-free body `m` and ANY star right ` s ★ ` whose body has a
--   positive value, the node ` m ★ ● s ★ ` is in (79)'s class — no
--   decision about the right is used anywhere in it.
-- Used by: §7 (82) of `SumTests`.
-- Cited by: the §6.5 audit.

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- ===== THE CLASS REFLECTS THROUGH A PAIR-FREE LEFT: THE LIMIT OF ====
-- ===== (81)/(82) IS A FACT, NOT A MISSING RULE — §7 (83) ===========

-- (81) and (82) both ended at the SAME place: the rule needs the left
--   to be a star over a pair-free body, measured as a decline of the
--   arm (`g81-arm-S3`, `g82-arm-R2`). (83) shows what that boundary
--   IS. (79)'s `ZeroGap-●ʳ` pads a zero pair past ANY left; the other
--   direction holds whenever the left is PAIR-FREE: MinGap's
--   `inv-NRP-●` reads any ordered pair at the node back as a pair of
--   the RIGHT factor with its gap NOT INCREASED — the `seq₁` branch
--   would itself be a related pair of the left, which is what `¬ RP l`
--   excludes. A pair at gap zero therefore reflects to a pair at gap
--   zero. AT A PAIR-FREE LEFT THE CLASS IS THE RIGHT'S, exactly:
--   `ZeroGap-●ʳ` one way with no hypothesis, `ZeroGap-●-inv` the other.
--   CONSEQUENCE, and it is the honest answer about the residual cell:
--   a kind-(iii) right has NO zero pair at all — its test is false, and
--   the test is false exactly when no zero pair exists (`zeroMin-go-no`
--   below, the negative of (79)'s `zeroMin-go-yes`) — so at a pair-free
--   left such a node is NOT in (79)'s class, and its engine test is
--   provably false (`zm?-no`). The arm's decline at those nodes is the
--   truth about the language, not a gap in the criterion: no extension
--   of the zero-pair construction reaches them, and a discharge of
--   `Row★-core-free` there must come from a rule that PUBLISHES a
--   record (the (80) route), not from a zero pair.
-- Used by: §7 (83) of `SumTests`.
-- Cited by: the §6.5 audit.

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- The reduction, SHARPENED: one hypothesis, and it is asked ONLY AT A
--   `●` NODE THAT CONTAINS A STAR. `KnownM-go-sf` closes every
--   star-free regex, `sf?` decides star-freeness, and the `+` row is
--   the theorem `+-row` — so the induction needs the related-left row
--   only where `sf? ( l ● s ` loc ) ≡ no ¬sf`. Read against the
--   star-position analysis of §8: a don't-know is a `●` node with a
--   RELATED left and A STAR SOMEWHERE IN IT, and nothing else.
-- Used by: the INSTANTIATED driver `KnownM-known` of
--   `cgp.robust.greedyposix.IsoCheck` (143, at `●-row★-reduce
--   Row★-core-all`) — after (148) its ONLY reader; §8 (the
--   reduced open item); §7 (29) of
--   `SumTests` names the shape its row hypothesis has to cover.
KnownM-known-sf :
    ( ●-row★ : ∀ { l s : RE } { loc : ℕ }
      → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
      → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
      → ( ks : Maybe ( KGap s ) )
      → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
      → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
      → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥ )
  → ( r : RE ) → ( e : KnownM-go r ≡ nothing ) → ⊥
KnownM-known-sf ●-row★ ε ()
KnownM-known-sf ●-row★ ( $ c ` loc ) ()
KnownM-known-sf ●-row★ ( l + s ` loc ) e
  = +-row (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( l ● s ` loc ) e with sf? ( l ● s ` loc )
... | yes sf = KnownM-go-sf ( l ● s ` loc ) sf e
... | no ¬sf = ●-row★ ¬sf (rp? l) (KnownM-go l) (KnownM-go s)
                 (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( m * nε ` loc ) e = ★-knownM m nε loc e

-- ===== THE BRIDGE: ORACLE TOTALITY ⟶ THE HEADLINE =====

-- The row, NAMED. Until now the hypothesis existed only as the inline
--   binder of `KnownM-known-sf`; writing it as a type makes it an
--   object one can quantify over, and this is verbatim that binder's
--   type. The UN-STAR-RESTRICTED instance of the driver — named
--   `KnownM-known` in the TOTALITY-M note above — IS DEFINED, at this
--   closed row, as `KnownM-known` of
--   `cgp.robust.greedyposix.IsoCheck` (143): `KnownM-known-sf`
--   applied to `●-row★-reduce Row★-core-all`.
--   FOUR INSTANCES OF THIS TYPE ARE THEOREMS and need no argument:
--   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat` above, one per shape the
--   `●` clause reads off `kl`/`ks` and the tests `flatVal-go`/`rp?`
--   before any scan rule, and `●-row★-rn` for the re-association
--   bridge. What is left is ONE conjunction: `●-goM` IS the whole
--   record-level rule list and `KnownM-go`'s `●` clause runs the bridge
--   exactly when `●-goM` declines, so the row asks only about a node
--   where BOTH decline. §7 (32), (33) and (34) probe fifty-two nodes
--   across three shape families; forty-eight of them are row instances
--   and the counterexample predicate (`r32-row✗?`, `r32-cex`,
--   `r33-cex`, `r34-resid`) is ZERO at all of them.
--   UPDATE (the reduce, below): that conjunction is now a TYPE,
--   `Row★-core`, and `●-row★-reduce : Row★-core → ●-Row★` is proved
--   by unfolding the `●` clause one with-level at a time — every
--   branch BEFORE the scan rules (`●-go` at an unrelated left, the
--   unknown-child cases) is a theorem, so the headline's open item
--   is EXACTLY `Row★-core` (CLOSED (124) by the shape dispatch
--   `Row★-core-all`, below the capstone). The row has ONE consumer
--   now: the driver instance `KnownM-known`
--   (IsoCheck, 143) consumes the reduce; the bridge pair that also
--   consumed the row directly (`dec-Short?-known`/`dec-Iso?-known`) was
--   removed in (148).
-- Used by: `●-row★-reduce` (THIS module) and, through it,
--   `KnownM-known`/`knownM?`/`short?`
--   (`cgp.robust.greedyposix.IsoCheck`, 143).
●-Row★ : Set
●-Row★ = ∀ { l s : RE } { loc : ℕ }
  → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
  → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
  → ( ks : Maybe ( KGap s ) )
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥

-- THE ROW REDUCED TO ONE NAMED RESIDUAL (this increment). Unfolding
--   `KnownM-go`'s `●` clause ONE with-level at a time (the shape of
--   `●-row★-0ˡ`/`-rn`), everything the dispatch does BEFORE any scan
--   rule is a theorem, not a residual: at an UNRELATED left the
--   derivation-free `●-go` clause is TOTAL at a published right
--   record (both polarities, `mgp-●ʳ`/`inv-NRP-●` — the three `no`
--   clauses below), and an unknown child record is refuted by the
--   row's own `hl`/`hs`. What remains is exactly ONE case:
--   a RELATED left carrying a record, a right carrying a record, and
--   BOTH the record-level list `●-goM` and the re-association bridge
--   `●-min-★rn-go` declining. THE RESIDUAL AS A TYPE:
-- Row★-core : Set
Row★-core : Set
Row★-core = ∀ { l s : RE } { loc : ℕ }
  → ( rp : RP l )
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing )
  → ⊥

-- THE REDUCTION: the row follows from the residual. NOTE the residual
--   is NOT vacuous — it is exactly the shape every don't-know the
--   batteries ever measured takes. The (65) node BEFORE its rule was
--   a LIVE instance: both hypotheses true (the engine's `nothing`
--   requires the list AND the bridge to decline together — the (65)
--   disablement probe measured exactly that). And ONE rule closes
--   the residual there on BOTH routes at once: §7 (67) pins `●-goM`
--   ANSWERING now, and the bridge ANSWERING too, because its inner
--   `●-goM-r0` (run at a weaker left status, `kl ≡ nothing`)
--   CONTAINS the same meet arm. The (39) pair was the same shape,
--   closed by the `dist-cat` arm. Proving `Row★-core` — or finding
--   a node where it fails — is now the single remaining question for
--   the headline.
-- Used by: `●-row★-reduce` (THIS module) and its instance
--   `Row★-core-all`, the shape dispatch below the capstone; through
--   that reduce the bridge `dec-Short?-known`/`dec-Iso?-known` and the
--   driver instance `KnownM-known` of
--   `cgp.robust.greedyposix.IsoCheck` (143).
-- Cited by: the §8 audit (this module; the open item, one type —
--   CLOSED (124)).
--   THE SHARPENED FORM of this
--   residual — the same ask with ONE hypothesis, the bridge declining
--   — would be `Row★-core-free` with `●-row★-reduce-free`: the open
--   item's own open strengthening, NOT YET OPENED.
●-row★-reduce : Row★-core → ●-Row★
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    with rp? l | KnownM-go l | KnownM-go s
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | nothing = hs refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | nothing | _ = hl refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | nothing = hs refl
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS
      with ●-goM {l} {s} {loc} (just kL) (just kS) rp in g
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | just m = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing
      with ●-min-★rn-go {s} {loc} l (just kS) in h
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | just m = just≢nothing e
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | nothing
      = core rp kL kS g h

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- The THIRD arm (§6.2's star-spectrum scan) is the one the machine
--   could NOT state this way, and the reason is worth recording: the
--   scan's value is reached only as an ARGUMENT of the chain's own
--   with-function, and it is printed there as the with-application
--   `●-min-★-go … | rp? m` — a form no source expression matches, so
--   an equation hypothesis about the scan never rewrites it (measured:
--   the absurd pattern leaves `(●-min-★-go … | rp? m) ≡ just g` stuck).
--   Splitting the chain's decision terms instead (`rp? m`, `bounds s`)
--   does not help either: with-abstraction does not reach inside those
--   generated arguments, so §6.2's internal `with (bounds s)` stays
--   frozen (measured four times, all `UnequalTerms` on `●-min-★ …
--   | bounds s`). The arm is therefore discharged CONCRETELY: at the
--   (64) nodes `bounds` computes and the arm publishes — §7 (69) pins
--   that, together with the refutation of `Row★-core-free`'s single
--   hypothesis at those nodes.
--
--   UPDATE (§7 (70)) — WHERE THE HYPOTHESIS FORM STOPS, exactly. The
--   two general lemmas above are the FINEST form the machine can
--   state, and they are ENOUGH at the (64) nodes: §7 (70) verifies
--   their hypotheses at the two UNBOUNDED nodes (the exact-distance
--   block answers at `g64-n3`, the right's own gap-zero minimum at
--   `g64-n5`) and DERIVES the bridge's publication there — the
--   residual is discharged at all three nodes of the family, two of
--   them by theorem rather than by computation. What does NOT extend:
--   ONE predicate for all the arms, `●-goM-r0 … nothing ks p ≡ just k`
--   — after the first split the goal carries the next arm as
--   `(●-goM-d … | ●-or (with-3124 …))`, a with-APPLICATION, and a
--   with-application is not a term one can write: as a hypothesis type
--   Agda answers `NotImplemented: type checking of with application`.
--   And the third arm's class totality does NOT reach the unbounded
--   rights: §6.1's scan answers through `●-pad-sem`, whose question is
--   the body's PAIR DIFFERENCE — `lenU` of a schematic tree, a neutral
--   — so its with-application stays frozen (measured, `with-3124` over
--   a pump side `sdd-pmp`). §7 (69)'s bounded-only class statement is
--   exactly the reachable one.
--
--   THE BRIDGE'S OWN CASE TREE, §7 (71). Everything above is about
--   ONE node. The residual is asked of EVERY left, and the bridge is
--   a recursion: its `●` clause PEELS the last spine factor and calls
--   itself at the smaller lefts, over an ACCUMULATED right. That
--   clause yields a composition law — `●-min-★rn-spine` below — and
--   with it the discharge stops being per-node: two publishing legs
--   make the spined left publish, so a don't-know at a `●` left is a
--   don't-know at a SMALLER left (the contrapositive is the descent
--   form; stated directly it does not typecheck, measured: the
--   hypothesis about the whole node gets refined into the chain's
--   with-APPLICATION `with-18162 … | ●-min-★rn-go x …`, which is not
--   a function value one can apply — `just≢nothing h` gives
--   `UnequalTerms`, `h | ()` gives `NotAnExpression`). §7 (71) runs
--   the law at a NEW node class — a PADDED-STAR left `(m ★) ● pad`,
--   one spine and two — over a bounded right: discharged. What the
--   law does NOT cover, measured: the `+` clause. Its case tree is
--   genuinely deeper — with `rp?` split at its own level and the fold
--   `+-goM` split at its own, the `nothing` branch CONTINUES into the
--   whole chain `●-goM-r0 {(a + b) …}` whose arms are further
--   with-levels, and Agda answers `Missing with-clauses` however many
--   branches one mirrors: the sum-node mirror needs the chain's whole
--   tree, not two legs. Sum nodes stay open terrain.
--
--   UPDATE (§7 (72)) — the ONE-HYPOTHESIS FORM, AT EVERY LEFT. The
--   wall above was about naming the CHAIN'S terms; it dissolves at
--   the top level. The bridge is Maybe-valued, so a publication at
--   ANY left is carried by a single equation about the bridge call
--   itself — `●-min-★rn-witness` below, and §7 (72) runs it at a new
--   node class (SUM-node lefts). This is `Row★-core-free`'s `h`
--   verbatim, but read the other way: one hypothesis, no bare-star
--   restriction, no arm structure to name. What stays exactly where
--   it was: producing the witness `r` is the whole content, and at
--   (72)'s nodes the engine does that by computation. The wall also
--   reappeared in a NEW form, measured: a refined hypothesis CAN be
--   consumed by with-AGGREGATION (`with call | h` — an absurd branch
--   `| ()` typechecks, control measured), but at the real chain the
--   refined `h` has a with-APPLICATION as its type's index and
--   with-matching it answers `just is not a constructor of the
--   datatype _≡_`: the machine cannot see through the application to
--   the equation. The DESCENT form of the spine law (a decline at a
--   `●` left witnessed at a smaller left) is unreachable this way
--   too — with the leg split written unevaluated its `refl` fails
--   against the abstracted argument, with it evaluated the whole-node
--   hypothesis will not rewrite (both measured). The descent lives
--   only as the law's contrapositive.
--
--   UPDATE (§7 (73)) — THE WALL MOVED BY A PARSING FACT. The `+`
--   clause's `Missing with-clauses` came from a WRAPPED scrutinee
--   line that began with `...`: Agda reads `...` as the clause
--   marker, so the rest of the scrutinee parsed as a clause and the
--   real clauses were orphaned. With the scrutinee on one line the
--   `+` clause mirrors in THREE branches — the fold call splits at
--   its own level without trouble. Measured mechanism: calls to
--   with-DEFINED functions split routinely; the (69)/(71)
--   restriction was about with-applications as TERMS only. The law
--   is `●-min-★rn-sum` below: publishing legs plus a publishing
--   fold — ONE hypothesis more than the spine law, and reading the
--   fold's verdict is still computation, but at the FOLD's own
--   decisions (`zeroMin-go` of the leg records — measured publishing
--   at (73)'s nodes). The DESCENT DIRECTION is now real: §7 (73)
--   runs a derivation tree — leaf theorems (`●-go-publish`), the
--   spine law for the legs, the `+` law at the node — no evaluation
--   of the node itself. The decline-direction descent of (72)
--   stays where it was. What also stays measured-negative: the
--   bridge is not IDENTIFIABLE with `●-go` at a schematic left (a
--   variable left is stuck on the bridge's shape dispatch) and at a
--   concrete spine the two sides build DIFFERENT records by
--   different derivation paths — only the DECISION agrees, which
--   is all these laws ever ask.
--
--   UPDATE (§7 (74)) — THE FOLD'S VERDICT IS A THEOREM AT ITS ZERO
--   ARMS. `+-goM-zˡ`/`+-goM-zʳ`/`+-goM-ε` above: a gap-zero minimum
--   in either leg record, or an ε on both sides, makes the fold
--   publish — the (73) hypothesis `hfold` becomes derived data. The
--   corrected mechanism (the (73) probes' failures were THIS, not
--   the fold's depth): a with-application never unsticks behind a
--   split it did not make, so the (69) one-scrutinee form works
--   only when the engine's case tree LEADS with that test — the
--   bridge's chain does, the fold does not (its zero arms sit
--   behind the `at-dec` pair). Mirroring the leading tests makes
--   the laws go through; refutable branches stay wildcards closed
--   by the refined equation hypotheses (no reduction needed there).
--   What stays open: the fold's remaining arms, the `+-go` bounds
--   scan — its hypothesis is about BOUNDS, `+-row`-territory.
--
--   UPDATE (§7 (75)) — THAT SCAN IS A THEOREM AT A RECORD THAT
--   CARRIES A MINIMUM, AND ITS REMAINING `nothing` IS REAL.
--   `+-go-pubˡ`/`+-go-pubʳ` (arm by arm: `+-lb`, `+-rb`, `+-ub`) and
--   the fold's `+-goM-pubˡ`/`+-goM-pubʳ`/`+-goM-pub⊎`: a leg record
--   that is `inj₁` anchors the scan at `keyN` of its own minimum and
--   the fold publishes; the `+-ub` leaves close by the `+-row`
--   closures (`noSide-zeroMin`, `minDiff-ub-go-just`) read back as a
--   theorem, using the two `zeroMin-go ≡ nothing` equations the fold's
--   own fourth arm states. So `hfold` is derived data whenever a leg
--   carries a minimum, and `●-min-★rn-sum-pub` is the `+` law with
--   that record hypothesis in place of `hfold`. What is NOT derivable,
--   measured at `$ a` + `($ c ● $ d)`: two PRESENT records, both the
--   EMPTY verdict, and no cross pair (`Pair₂` empty) — `+-lb`'s "all
--   three families empty" `nothing` answers and no law about records
--   removes it. It is an ANCHOR gap, not an unknown truth: the node's
--   own verdict there is the empty one (`KnownM-go` = `just (inj₂ …)`).
--   Mechanism, correcting (74): a with-PATTERN supplies no equation
--   for a term written INSIDE the clause body, only context
--   hypotheses are refined; `with … in e` names the equation.
--
--   UPDATE (§7 (76)) — THE MISSING ANCHOR IS THE PAIR ITSELF, AND AS
--   A HYPOTHESIS IT IS A LAW. `+-lb-pub×`: at a bounded left the
--   window is closed by the left's own maximum (`gapped≤MaxLen`), so
--   a cross pair of trees makes `minDiff⊎-lb?`'s no-pair side
--   impossible and `+-lb` publishes on ANY records - the two empty
--   verdicts above included. The complement `+-lb-¬pair` says that at
--   two empty verdicts a decline IS the absence of a pair: the
--   counterexample, stated as a law. Lifted to the dispatch
--   (`+-go-pub×`, a `MaxLen` evidence rules the unbounded arm out by
--   `¬ub-of-ml`) and to the fold (`+-goM-pub×`), and `●-min-★rn-sum-pair`
--   is the `+` law with pair data in place of `hfold` - §7 (76) runs
--   it at the (73) family's node 3, the shape (74) and (75) both miss.
--   Not covered by a pair: `+-rb` (its anchor is `keyN` of a KNOWN
--   child minimum - the (75) hypothesis) and `+-ub` (it builds its own
--   pair, `pair₂-ub`).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE FOLD'S VERDICT, AS THEOREM (§7 (74)): the one hypothesis of
--   the law above stops being a computation exactly when the fold's
--   ZERO ARMS answer - a gap-zero minimum in a leg record. The
--   mechanism, measured (and it corrects the (73) probes): the (69)
--   one-scrutinee form works only when the engine's case tree
--   LEADS with that test — the bridge's chain does (at a bare star
--   the first thing it asks is `zeroMin-go` of the right), the fold
--   does NOT: its zero arms sit BEHIND the `at-dec` pair, and a
--   with-application never unsticks behind a split it did not make.
--   So these laws mirror the fold's LEADING tests; the refutable
--   branches stay wildcards, where an equation hypothesis refined by
--   the split closes them with no reduction at all (the usable half
--   of (72)'s aggregation lesson).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE BOUNDS-SCAN ARM AT A RECORD THAT CARRIES A MINIMUM (§7 (75)).
--   The measurement FIRST: the fold's remaining `nothing` IS reachable
--   at two PRESENT records. `$ a` and `($ c ● $ d)` carry no pair
--   inside either side AND no CROSS pair (`Pair₂` empty: every right
--   tree is longer than the left's maximum), which is exactly the
--   "all three families empty" `nothing` of `+-lb`. So the `hfold`
--   hypothesis of the `+` law is NOT derivable from "both legs known".
--   It is a BOUNDS gap, not an unknown truth: at that shape the
--   node's OWN verdict is the empty one (§7 (75) measures
--   `KnownM-go (a + c●d)` = `just (inj₂ …)`) — the engine answers, only
--   the record composition does not.
--   What DOES publish the scan is a record carrying a minimum: the
--   `+-lb`/`+-rb` scans anchor at `keyN` of that minimum (`+-rbL`,
--   `+-rbR` answer on every window verdict), and `+-ub` needs the
--   ZERO arms to have declined — both `zeroMin-go`s `nothing`, which is
--   exactly what the fold's fourth arm says — after which its no-side
--   leaf contradicts `noSide-zeroMin` and its window leaf
--   `minDiff-ub-go-just` (the `+-row` closures, read back as a theorem).
--   MECHANISM, correcting the (74) note: a with-PATTERN supplies no
--   equation for a term written INSIDE the clause body — only the
--   context hypotheses are refined (the `km refl` idiom works because
--   `km`'s TYPE is context). `with … in e` names the equation, and
--   that is what closes these leaves. Nested levels repeat the parent
--   LHS (the `+-row` style): a `...` clause after a nested `with`
--   belongs to the INNER block, so a level-1 clause written with `...`
--   after a nested block is read as a missing case.
-- Used by: `+-ub-pub` (THIS module).

minDiff-ub-go-⊥ : ∀ { l s : RE } → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( sl : Side ( lenSL l ) ) → ( ss : Side ( lenSL s ) )
  → ( minDiff-ub-go { r₁ = l } { r₂ = s } hl hs (WindowSide-go l s sl ss)
        ≡ nothing )
  → ⊥
minDiff-ub-go-⊥ {l} {s} hl hs sl ss e
  = ¬f≡t (trans (sym (cong is-just e)) (minDiff-ub-go-just hl hs sl ss))

noSide-⊥ : ∀ { r : RE } → ( kr : KGap r )
  → ( zeroMin-go { r } kr ≡ nothing ) → ( Sem-side ( lenSL r ) ≡ nothing )
  → ⊥
noSide-⊥ {r} kr hn ns
  = ¬f≡t (trans (sym (cong is-just hn)) (noSide-zeroMin kr ns))

+-ub-pub : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( hn : zeroMin-go { l } kl ≡ nothing )
  → ( hz : zeroMin-go { s } ks ≡ nothing )
  → is-just (+-ub { l } { s } { loc } kl ks hl hs) ≡ true
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | nothing | _ = ⊥-elim (noSide-⊥ kl hn e₁)
... | just sl | nothing = ⊥-elim (noSide-⊥ ks hz e₂)
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz | just sl | just ss with minDiff-ub-go {r₁ = l} {r₂ = s} hl hs (WindowSide-go l s sl ss) in em
... | nothing = ⊥-elim (minDiff-ub-go-⊥ hl hs sl ss em)
... | just (inj₁ md) = refl
... | just (inj₂ P) = ⊥-elim (P (pair₂-ub l s hl hs) ≤-refl)

+-lb-pubˡ : ∀ { l s : RE } { loc : ℕ } { jl : ℕ } { pL : MGP l }
  → ( ks : KGap s ) → ( m₁ : MaxLen l jl )
  → is-just (+-lb {l} {s} {loc} {jl} (inj₁ pL) ks m₁) ≡ true
+-lb-pubˡ {l} {s} {loc} {jl} {pL} ks m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = refl
... | inj₂ P = refl

+-rb-pubˡ : ∀ { l s : RE } { loc : ℕ } { js : ℕ } { pL : MGP l }
  → ( ks : KGap s ) → ( m₂ : MaxLen s js )
  → is-just (+-rb {l} {s} {loc} {js} (inj₁ pL) ks m₂) ≡ true
+-rb-pubˡ {l} {s} {loc} {js} {pL} ks m₂ with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
... | inj₁ md = refl
... | inj₂ P = refl

+-lb-pubʳ : ∀ { l s : RE } { loc : ℕ } { jl : ℕ } { pS : MGP s }
  → ( kl : KGap l ) → ( m₁ : MaxLen l jl )
  → is-just (+-lb {l} {s} {loc} {jl} kl (inj₁ pS) m₁) ≡ true
+-lb-pubʳ {l} {s} {loc} {jl} {pS} kl m₁ with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = refl
+-lb-pubʳ {l} {s} {loc} {jl} {pS} kl m₁ | inj₂ P with kl
... | inj₁ pL = refl
... | inj₂ ¬nl = refl

+-rb-pubʳ : ∀ { l s : RE } { loc : ℕ } { js : ℕ } { pS : MGP s }
  → ( kl : KGap l ) → ( m₂ : MaxLen s js )
  → is-just (+-rb {l} {s} {loc} {js} kl (inj₁ pS) m₂) ≡ true
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ with kl
... | inj₁ pL with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {l} (proj₁ pL))
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₁ pL | inj₁ md = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₁ pL | inj₂ P = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl with minDiff⊎-rb? {r₁ = l} {r₂ = s} {js = js} m₂ (keyN {s} (proj₁ pS))
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl | inj₁ md = refl
+-rb-pubʳ {l} {s} {loc} {js} {pS} kl m₂ | inj₂ ¬nl | inj₂ P = refl

+-go-pubˡ : ∀ { l s : RE } { loc : ℕ } { pL : MGP l } ( ks : KGap s )
  → ( hn : zeroMin-go { l } (inj₁ pL) ≡ nothing )
  → ( hz : zeroMin-go { s } ks ≡ nothing )
  → is-just (+-go { l } { s } { loc } (inj₁ pL) ks) ≡ true
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubˡ {jl = jl} ks m₁
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubˡ {js = js} ks m₂
... | inj₁ hs = +-ub-pub (inj₁ pL) ks hl hs hn hz

+-go-pubʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) { pS : MGP s }
  → ( hn : zeroMin-go { l } kl ≡ nothing )
  → ( hz : zeroMin-go { s } (inj₁ pS) ≡ nothing )
  → is-just (+-go { l } { s } { loc } kl (inj₁ pS)) ≡ true
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubʳ {jl = jl} kl m₁
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubʳ {js = js} kl m₂
... | inj₁ hs = +-ub-pub kl (inj₁ pS) hl hs hn hz

-- THE FOLD'S `+` SCAN, AS A THEOREM: one leg record that carries a
--   minimum publishes the fold. The zero arms are the fold's own
--   first three clauses (`refl`), and the fourth arm hands the two
--   `zeroMin-go ≡ nothing` equations to the scan (`with … in hn/hz`).
+-goM-pubˡ : ∀ { l s : RE } { loc : ℕ } { pL : MGP l } ( ks : KGap s )
  → is-just (+-goM { l } { s } { loc } (just (inj₁ pL)) (just ks)) ≡ true
+-goM-pubˡ {l} {s} {loc} {pL} ks with at-dec l zero | at-dec s zero | zeroMin-go { l } (inj₁ pL) in hn | zeroMin-go { s } ks in hz
... | yes u₀ | yes v₀ | _ | _ = refl
... | yes u₀ | no ¬v | just ( q , eq ) | _ = refl
... | no ¬u | yes v₀ | just ( q , eq ) | _ = refl
... | no ¬u | no ¬v | just ( q , eq ) | _ = refl
... | yes u₀ | no ¬v | nothing | just ( q , eq ) = refl
... | no ¬u | yes v₀ | nothing | just ( q , eq ) = refl
... | no ¬u | no ¬v | nothing | just ( q , eq ) = refl
... | yes u₀ | no ¬v | nothing | nothing = +-go-pubˡ ks hn hz
... | no ¬u | yes v₀ | nothing | nothing = +-go-pubˡ ks hn hz
... | no ¬u | no ¬v | nothing | nothing = +-go-pubˡ ks hn hz

+-goM-pubʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) { pS : MGP s }
  → is-just (+-goM { l } { s } { loc } (just kl) (just (inj₁ pS))) ≡ true
+-goM-pubʳ {l} {s} {loc} kl {pS} with at-dec l zero | at-dec s zero | zeroMin-go { l } kl in hn | zeroMin-go { s } (inj₁ pS) in hz
... | yes u₀ | yes v₀ | _ | _ = refl
... | yes u₀ | no ¬v | just ( q , eq ) | _ = refl
... | no ¬u | yes v₀ | just ( q , eq ) | _ = refl
... | no ¬u | no ¬v | just ( q , eq ) | _ = refl
... | yes u₀ | no ¬v | nothing | just ( q , eq ) = refl
... | no ¬u | yes v₀ | nothing | just ( q , eq ) = refl
... | no ¬u | no ¬v | nothing | just ( q , eq ) = refl
... | yes u₀ | no ¬v | nothing | nothing = +-go-pubʳ kl hn hz
... | no ¬u | yes v₀ | nothing | nothing = +-go-pubʳ kl hn hz
... | no ¬u | no ¬v | nothing | nothing = +-go-pubʳ kl hn hz

+-goM-pub⊎ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  → ( MGP l ⊎ MGP s )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-pub⊎ {l} {s} {loc} kl ks (inj₁ pL) with kl
... | inj₁ pL₁ = +-goM-pubˡ {pL = pL₁} ks
... | inj₂ ¬nl = ⊥-elim (¬nl (proj₁ pL))
+-goM-pub⊎ {l} {s} {loc} kl ks (inj₂ pS) with kl
... | inj₁ pL = +-goM-pubˡ {pL = pL} ks
... | inj₂ ¬nl with ks
...   | inj₁ pS₁ = +-goM-pubʳ (inj₂ ¬nl) {pS = pS₁}
...   | inj₂ ¬ns = ⊥-elim (¬ns (proj₁ pS))

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- helper (§7 (90)): star body ORDER data swapped to a star pair of
--   key ZERO — `star-zeroPair` at an `RP` argument: the swap needs NO
--   length slack (its two sides have EQUAL lengths by construction),
--   exactly the data the `mgpZ-go` `lift-swap` arm consumes.
-- Used by: `●-goM-pub★`, `ZeroGap-★rel` (THIS module);
--   `zeroMin-go≢no-★rel` (test.SumBattery).
star-zeroPair-RP : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : RP m ) → Σ[ q ∈ NRP ( m * nε ` loc ) ]
      ( keyN {m * nε ` loc} q ≡ zero )
star-zeroPair-RP {m} {nε} {loc} ( u , ( v , d ) )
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

-- helper (§7 (90)): a record that bounds a ZERO pair PASSES its own
--   zero test: the minimality field transports the pair's equation to
--   `keyN ≤ zero`, and a YES test is a publication.
-- Used by: `●-goM-pub★` (THIS module); `zeroMin-go≢no-★rel`
--   (test.SumBattery).
zeroMin-go-min : ∀ { r : RE } ( p : MGP r ) → ( q : NRP r )
  → ( keyN {r} q ≡ zero )
  → is-just (zeroMin-go { r } (inj₁ p)) ≡ true
zeroMin-go-min {r} ( p , minp ) q q0 with keyN { r } p ≤? zero
... | yes p0 = refl
... | no ¬p0
    = ⊥-elim (¬p0 (subst (λ w → keyN { r } p Nat.≤ w) q0 (minp q)))

-- THE STAR LEFT WITH A RELATED BODY (§7 (90)): the record list
--   `●-goM` NEVER declines — over ANY right status, and whatever
--   record the left itself carries. The minimality field of ANY `kl`
--   bounds it by the swapped zero pair, so its zero test is YES, and
--   `●-goM`'s first arm publishes through `mgp-●-0`. The `inj₂` arm
--   is absurd: every star carries the structural pair (`star-cons-nil`).
-- Used by: ●-row★-core-★, SumTests §7 (90).
●-goM-pub★ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( kl : KGap ( m * nε ` loc₂ ) )
  → ( ks : Maybe ( KGap s ) )
  → ( p : RP ( m * nε ` loc₂ ) )
  → is-just (●-goM { l = ( m * nε ` loc₂ ) } {s} {loc} (just kl) ks p) ≡ true
●-goM-pub★ {s} {loc} m nε loc₂ rp kl ks p with kl
... | inj₂ ¬nl
    = ⊥-elim (¬nl ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , ( GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]})
                , z≤n ) ) ))
... | inj₁ q with zeroMin-go (inj₁ q) in z
...   | just ( q₀ , eq ) = refl
...   | nothing with star-zeroPair-RP {m} {nε} {loc₂} rp
...     | ( qz , z0 )
          = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) z
                     (zeroMin-go-min q qz z0)))

-- THE COROLLARY: the STAR case of `Row★-core` CLOSES — at such a
--   left the two hypotheses cannot both hold, whatever the bridge
--   does. This is exactly the (89) node, where the bridge DECLINED
--   and the list answered; the general form says the list ALWAYS does
--   (§7 (90)).
●-row★-core-★ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks) ≡ nothing )
  → ⊥
●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
    = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) g
              (●-goM-pub★ {s} {loc} m nε loc₂ rp kl (just ks) rp★)))

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- DESCENT PINNING at a `●` root (§7 (92)): the BRIDGE declining at
--   ` ( x ● y ) ● s ` is EXACTLY a leg declining — the second factor
--   at the original right, or the FIRST factor at the ACCUMULATED
--   right ` y ● s ` (the second leg's value pinned along). This is
--   the mirror of the bridge's own `●` clause and it says the row's
--   `h` bit, at a left-nested `●` spine, always SITS AT A LEG: the
--   (89) decline-shape recurring one level down. Mechanism note
--   (measured in the P92 probe): the with-split REFINES the goal's
--   occurrences of the SECOND-leg call (they are independent of the
--   Σ-binder), but it CANNOT generalise the FIRST-leg call — it
--   mentions the outer pattern variable under a Σ-binder — so that
--   equation comes from the `in q₂` binding instead of `refl`.
●-rn-●-desc : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( ks : Maybe ( KGap s ) )
  → ( e : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) ks ≡ nothing )
  → ( ●-min-★rn-go {s} {loc} y ks ≡ nothing )
    ⊎ ( Σ[ ksr ∈ KGap ( y ● s ` loc ) ]
        ( ( ●-min-★rn-go {s} {loc} y ks ≡ just ksr )
        × ( ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just ksr)
            ≡ nothing ) ) )
●-rn-●-desc {s} {loc} x y loc₂ ks e with (●-min-★rn-go {s} {loc} y ks)
... | nothing = inj₁ refl
... | just ksr with (●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just ksr)) in q₂
...   | nothing = inj₂ ( ksr , ( refl , q₂ ) )
...   | just (inj₁ m) = ⊥-elim (just≢nothing e)
...   | just (inj₂ ¬nrp) = ⊥-elim (just≢nothing e)

-- THE STAR OVER A PAIR-FREE BODY NEVER DECLINES AT THE BRIDGE
--   (§7 (96)). (95) MEASURED ` ( m★ ) ● s ` publishing at every
--   right kind; this is the PROOF. The chain `●-goM-r0` is mirrored
--   at the goal position, in evaluation order, one arm per split.
--   Mechanism (measured): case-tree refinement runs freely through
--   the ORDINARY definitions of the whole arm chain, but is INERT
--   at a clause's own WITH-application — so the BRIDGE clause is
--   not entered by case split: at a star the bridge step is pure
--   CONVERSION (`rp?` of a star IS the explicit pair `W`), and the
--   core runs at the plain `●-goM-r0` call. The star arm is decided
--   by splitting ITS internal scrutinees (`rp? m`, `bounds s`)
--   BEFORE the arm's result: under those the arm evaluates to a
--   CONSTRUCTOR (`●-min-★` builds the record for EVERY bounded
--   right — `inj₁ u¬` is its only fall-through, refuted by the
--   right's UNBOUNDED refutation), which closes the branch. No
--   hypothesis asks the right for a minimum: the (95) battery
--   included `inj₂` (no-minimum) rights.
-- Used by: `●-rn-★¬rp` (THIS module); SumTests §7 (96) (restating the
--   whole (95) battery as corollaries).

●-rn-★¬rp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★¬rp-core {s} {loc} m nε loc₂ r★ ¬rm ks ¬Us e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ ) in qd
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl = ⊥-elim (¬Us hl)
...         | inj₂ bb with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...           | just m′ = just≢nothing e

-- THE LAW at a BOUNDED right: the bridge at a star IS the chain
--   (the conversion step above), then the core.
●-rn-★¬rp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★¬rp {s} {loc} m nε loc₂ ¬rm ks ¬Us e
    = ●-rn-★¬rp-core m nε loc₂ W ¬rm ks ¬Us (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- The SECOND law of the family: at a ZERO-MIN right the chain's
--   FIRST arm answers — any left shape, any right shape, no
--   boundedness asked (contrast `●-rn-★¬rp`: disjoint hypotheses,
--   disjoint content; (95) covered both kinds of right).
●-rn-★0ʳ-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ks : KGap s )
  → ( zb : is-just (zeroMin-go ks) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★0ʳ-core {s} {loc} m nε loc₂ r★ ks zb e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing = ⊥-elim (¬f≡t zb)

●-rn-★0ʳ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ks : KGap s )
  → ( zb : is-just (zeroMin-go ks) ≡ true )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★0ʳ {s} {loc} m nε loc₂ ks zb e
    = ●-rn-★0ʳ-core m nε loc₂ W ks zb (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- THE THIRD LAW OF THE FAMILY (§7 (97)): the MEET ARM. (96) asked
--   the right BOUNDED; its gap was the UNBOUNDED right whose
--   record is POSITIVE — ` d2★ ● d2★ `, answered only by the
--   meet arm `●-min-★meet-go`, whose single decision
--   `cat-zero-pmp-go` (Semilinear: PUMP DESCRIPTOR of the right +
--   PAIR-FREE body of the left ⟹ the cat's zero pair, built).
--   The law takes that decision as the hypothesis; the right's
--   boundedness, its body, even its OWN zero status are NOT
--   asked. Proof mechanism adds one measured fact to (96): at the
--   UNBOUNDED branch the chain AUTO-REDUCES through the star arm
--   (engine declines under `inj₁`) and the three shape-failing
--   padding arms — no splits for them; only the neutral
--   `cat-zero-pmp-go` needs splitting (bit refutes its `nothing`;
--   its `just` makes the meet arm a CONSTRUCTOR). The bounded
--   branch keeps (96)'s forced star arm — and returning to it
--   after the nested chain needs (91)'s EXPLICIT full-LHS clause
--   style: the dot syntax mis-attaches a sibling branch to the
--   nearest with-group (measured twice).
-- Used by: `●-rn-★pmp` (THIS module); SumTests §7 (97) (node (iii) of
--   the (95) battery restated as a corollary; a never-measured
--   ★-over-★-related-body node).

●-rn-★pmp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( p0 : is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★pmp-core {s} {loc} m nε loc₂ r★ ¬rm ks p0 e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...           | nothing = ⊥-elim (¬f≡t p0)
...           | just ( p , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks )
...             | just m″ = just≢nothing e

●-rn-★pmp-core {s} {loc} m nε loc₂ r★ ¬rm ks p0 e
    | nothing | nothing | no ¬rp | inj₂ bb
    with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...   | just m′ = just≢nothing e

-- THE LAW: bridge = chain (the (96) conversion step), then core.
●-rn-★pmp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( p0 : is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true )
  → ( e : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★pmp {s} {loc} m nε loc₂ ¬rm ks p0 e
    = ●-rn-★pmp-core m nε loc₂ W ¬rm ks p0 (trans (sym step1) e)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- THE STAR-LEFT RESIDUAL CLOSED BY ONE CLASS ROUTER (this
--   increment). `Row★-core`'s hypothesis pair, AT A BARE-STAR LEFT,
--   is refuted WITHOUT knowing which family the node is in: the
--   split on `rp? m` chooses between the (90) related-body law
--   (`●-row★-core-★`, no right hypothesis at all) and the (96)/
--   (97) pair-free trichotomy — the right's own zero bit, the
--   boundedness refutation, or the (64) meet decision. The class
--   argument is the TRICHOTOMY ITSELF (a bit or a refutation, by
--   pattern — no with-split: at a goal of `⊥` no occurrence gets
--   abstracted, so pattern equations could not bridge the engine's
--   with-applications — measured, and unlike (102), where the
--   hypothesis being refined did the bridging). The remaining
--   cell — UNBOUNDED right, meet decision declining, zero-test
--   declining — is the (80) "rights the descriptor cannot describe"
--   terrain: no law reaches it, and no measured node is a don't-know
--   there (the (95) battery's rights all satisfy one class:
--   §7 (105) instantiates the router on branches 1-3).
●-row★-core-★-cls : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ( cls : ( is-just ( zeroMin-go {r = s} ks ) ≡ true )
          Sum.⊎ ( ( Unbounded s → ⊥ )
                  Sum.⊎ ( is-just ( cat-zero-pmp-go m nε loc₂ loc s )
                          ≡ true ) ) )
  → ⊥
●-row★-core-★-cls {s} {loc} m nε loc₂ rp★ kl ks g h cls with rp? m
... | yes rp = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
... | no ¬rm with cls
...   | inj₁ zb        = ●-rn-★0ʳ {s} {loc} m nε loc₂ ks zb h
...   | inj₂ (inj₁ ¬Us) = ●-rn-★¬rp {s} {loc} m nε loc₂ ¬rm ks ¬Us h
...   | inj₂ (inj₂ p0)  = ●-rn-★pmp {s} {loc} m nε loc₂ ¬rm ks p0 h

-- THE LEFT-CLASS RULES (this increment, §7 (107)). (79) built the
--   class `ZeroGap` and ran it through a RIGHT factor
--   (`ZeroGap-●ʳ`); the mirror rules for the LEFT side were used
--   only in batteries, one node at a time. They are three lines
--   each on machinery that already exists: a star with an ORDERED
--   pair body is a gap-zero language (`star-zeroPair-RP`, (90), as
--   a class rule); a zero pair pads PAST A NEAR factor as exactly
--   as it pads past a far one (MinGap `nrp-●ˡ-pad` +
--   `gap-●-padˡ`); a sum INHERITS the class of either leg
--   (Descend `nrp-+ˡ`/`nrp-+ʳ`, and `keyN` of an injected pair IS
--   the leg's key, `flat-LeftU-len`/`flat-RightU-len` cancelling).
-- With them the class calculus reaches every COMPOSITE left that
-- contains one gap-zero factor — the (92)/(93) family — upward
-- through `●` and `+` in any order.
ZeroGap-★rel : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( q : RP m ) → ZeroGap ( m * nε ` loc )
ZeroGap-★rel q = star-zeroPair-RP q

ZeroGap-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap l → ZeroGap ( l ● s ` loc )
ZeroGap-●ˡ {l} {s} {loc} ( q , eq )
    = nrp-●ˡ-pad {l} {s} {loc} {anyTree s} q
      , trans (MinGap.gap-●-padˡ {l} {s} {loc} {anyTree s} q) eq

ZeroGap-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap l → ZeroGap ( l + s ` loc )
ZeroGap-+ˡ {l} {s} {loc} ( q , eq )
    = nrp-+ˡ {l} {s} {loc} q
      , trans (cong₂ _∸_ (flat-LeftU-len {l} {s} {loc} {proj₁ q})
                          (flat-LeftU-len {l} {s} {loc} {proj₁ (proj₂ q)}))
              eq

ZeroGap-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → ZeroGap s → ZeroGap ( l + s ` loc )
ZeroGap-+ʳ {l} {s} {loc} ( q , eq )
    = nrp-+ʳ {l} {s} {loc} q
      , trans (cong₂ _∸_ (flat-RightU-len {l} {s} {loc} {proj₁ q})
                          (flat-RightU-len {l} {s} {loc} {proj₁ (proj₂ q)}))
              eq

-- THE ROW'S RESIDUAL PAIR, REFUTED BY THE LEFT'S CLASS — the left-
--   side twin of the (105) router, and it needs NO case map on the
--   right: at a left in (79)'s class that OWNS a published record,
--   the record's zero test cannot decline — the argument is (79)'s
--   `zeroMin-go-yes` at the `inj₁` verdict and the class's pair
--   refuting the `inj₂` verdict on the spot — and a PASSED left
--   zero test fires the list's FIRST arm, mirroring the (104)
--   case walk. ORDER MATTERS, measured: match `kl` by CONSTRUCTOR
--   pattern in the clause left-hand side (its occurrences in `g`
--   refine), THEN split the engine's own scrutinee `zeroMin-go
--   (inj₁ p)` at the refined argument, so the `●-goM` clause
--   under `g` fires; the combined-group form `with zeroMin-go kl
--   in z₀ | kl` left that clause FROZEN as a with-application
--   (`UnequalTerms`). The class is passed AS DATA (a Σ) and
--   consumed at the two refutation branches; `h` is never read.
-- Used by: `●-row★-core-RowCover` (THIS module); §7 (107) of
--   `SumTests` (the (89) node through a SECOND
--   route, the (92)-(A) padded node — its bridge decline is LIVE,
--   `g92-n5✗` — so this is the first law at that node — and two
--   kind-(iii) nodes of the (92)-(B) family through `ZeroGap-●ˡ`
--   and `ZeroGap-+ʳ`).
●-row★-core-0ˡ-cls : ∀ { s : RE } { loc : ℕ } ( l : RE )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing )
  → ( zc : ZeroGap l )
  → ⊥
●-row★-core-0ˡ-cls {s} {loc} l rp (inj₁ p) ks g h zc
    with zeroMin-go {r = l} (inj₁ p) in z₀
... | just w  = just≢nothing g
... | nothing = ⊥-elim
                  (¬f≡t (subst (λ x → is-just x ≡ true) z₀
                               (zeroMin-go-yes p zc)))
●-row★-core-0ˡ-cls {s} {loc} l rp (inj₂ ¬nrp) ks g h zc
    = ⊥-elim (¬nrp (proj₁ zc))

-- THE BRIDGE-SIDE DESCENT ROUTER AT A `●` SPINE (this increment).
--   The (92) note said the row's induction is blocked because the
--   PAIR claim does not decompose at a spine. TRUE — but the
--   BRIDGE claim does: `●-rn-●-desc` (92) pins every spine decline
--   at a LEG decline, and the leg refuters that exist — (86) at a
--   pair-free leg (the right's MINIMUM is its only hypothesis),
--   the (96)/(97) trichotomy at a classed star leg — ask ONLY
--   data present at the leg: the right's record `ks` (the original
--   one at the far factor, the PRODUCED one `kr` at the near
--   factor) and a computed class bit. So a HIGHER-ORDER claim —
--   a pair of refuter FUNCTIONS, far and near, the near one a
--   family over the produced record — closes the spine, and it
--   composes: at a nested spine the leg refuters are the same
--   construction one level down. No new engine facts; the whole
--   content is the right INDUCTIVE FORM of a claim the (92) note
--   said had none. The `+` root needs no descent law: its clause
--   falls through to the plain chain, and (75)'s `●-min-★rn-sum-
--   pub` already refutes the fall-through risk from leg DATA
--   (a leg record carrying a minimum) — §7 (108) runs it there.
-- Used by: `●-row★-core-●-never`, `●-rn-never-NoRel` (THIS module);
--   §7 (108) of `SumTests`.
●-rn-go-never-● : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( ks : KGap s )
  → ( hy : ●-min-★rn-go {s} {loc} y (just ks) ≡ nothing → ⊥ )
  → ( hx : ( kr : KGap ( y ● s ` loc ) )
         → ( e : ●-min-★rn-go {s} {loc} y (just ks) ≡ just kr )
         → ( h : ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just kr)
                 ≡ nothing )
         → ⊥ )
  → ( h : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-go-never-● {s} {loc} x y loc₂ ks hy hx h
    with ●-rn-●-desc {s} {loc} x y loc₂ (just ks) h
... | inj₁ e₁              = hy e₁
... | inj₂ (kr , (e₁ , e₂)) = hx kr e₁ e₂

-- the pair form: the residual at a spine left is refuted given
--   the two leg refuters (the chain hypothesis `g` never read).
●-row★-core-●-never : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  → ( rp : RP ( x ● y ` loc₂ ) )
  → ( kl : KGap ( x ● y ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( x ● y ` loc₂ )} {s} {loc} (just kl) (just ks) rp
          ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)
          ≡ nothing )
  → ( hy : ●-min-★rn-go {s} {loc} y (just ks) ≡ nothing → ⊥ )
  → ( hx : ( kr : KGap ( y ● s ` loc ) )
         → ( e : ●-min-★rn-go {s} {loc} y (just ks) ≡ just kr )
         → ( h : ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just kr)
                 ≡ nothing )
         → ⊥ )
  → ⊥
●-row★-core-●-never x y loc₂ rp kl ks g h hy hx
    = ●-rn-go-never-● x y loc₂ ks hy hx h

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE BOUNDS SCAN AT A CROSS PAIR (§7 (76)). (75) left one shape
--   uncovered: TWO EMPTY VERDICTS, no minimum anywhere, and there the
--   scan declined because NOTHING ANCHORED IT - no pair in either side
--   and no cross pair. So the third form of data is the pair itself:
--   weaker than a record (it asks no verdict at all) and it is exactly
--   what the scan searches for. At a bounded LEFT the window is closed
--   by the bound `jl` of `l`, so `minDiff⊎-lb?` cannot answer its
--   no-pair side (`gapped≤MaxLen`: a pair's gap is below the left's
--   own maximum, since the difference is dominated by the left
--   length), and `+-lb` publishes on ANY records - the two empty
--   verdicts of (75) included. The complement is exact at two empty
--   verdicts: declining there implies no pair (`+-lb-¬pair`), which is
--   the (75) counterexample read back.
--   NON-VACUOUS WHERE THE RECORD LAW IS NOT: `($ a ● $ b)` +
--   `($ c ● $ d)` carries the EMPTY verdict on both sides (so
--   `+-goM-pub⊎` does not apply, §7 (76) measures both shapes) and a
--   cross pair of gap `0`, and the fold publishes. A `MaxLen` evidence
--   is a hypothesis, not a decoration: it says which arm of `bounds`
--   the dispatch takes, and it is consistent - a maximum evidence and
--   unboundedness are exclusive (`¬ub-of-ml`: the growth pump of the
--   unbounded side outruns the bound). The right-bounded arm is NOT
--   covered by a pair: `+-rb` anchors at `keyN` of a KNOWN child
--   minimum, so there the (75) record hypothesis is the live one, and
--   at two unbounded sides `+-ub` builds its own pair (`pair₂-ub`).
-- Used by: `+-goM-pub×`, `●-min-★rn-sum-pair`, SumTests §7 (76).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- a MAXIMUM evidence and unboundedness are exclusive: `bounds` really
--   does choose between them. Used by: `¬ub-of-ml`, `sd-bdd-¬ub`
--   (THIS module).
¬suc≤ : ∀ { n : ℕ } → suc n Nat.≤ n → ⊥
¬suc≤ {zero} ()
¬suc≤ {suc n} (s≤s le) = ¬suc≤ {n} le

¬ub-of-ml : ∀ { r : RE } { k : ℕ } → MaxLen r k → Unbounded r → ⊥
¬ub-of-ml {r} {k} m₁ h with bigTree r h k
... | v , le = ¬suc≤ (≤-trans le (len-MaxLen m₁ v))

-- THE DESCRIPTOR DICHOTOMY — THE LAST CELL, NAMED (this increment,
--   §7 (109)). After (96)/(97)/(105)/(108) the star side of the row
--   has ONE open shape: an UNBOUNDED right, a ZERO-FREE record, and
--   the meet decision DECLINING — cell 2 itself, and its avatars at
--   the factors of a composite left (the (108) legs). The refusal
--   modes of the meet decision separate: the PAIR-BODY mode is
--   refuted by the leg's class argument (the (90) path); the
--   BOUNDED-DESCRIPTOR mode is refuted by a theorem (`sd-bdd-¬ub`:
--   `bigTree` grows a tree past the descriptor's bound and `len∈`
--   describes its length in the descriptor's own `Sem`); only the
--   mode where the descriptor itself declines is open. At a VARIABLE
--   right the engine cannot decompose the decision call — measured:
--   `lenSL` recurses over the syntax, so `Sem-side (lenSL s)` is
--   STUCK at a variable and its internal values never become
--   equation-visible — so the residual claim is stated ONCE, and
--   NAMED: `Dich`. It is the (106) evidence pattern as a
--   proposition: at an unbounded right, a declining decision (at a
--   pair-free body) FORCES a zero-minimum record. The two laws
--   below show exactly what it buys: `●-row★-core-★-Dich` refutes
--   the bare-star pair given it, and `★-cls-Dich` COMPUTES the
--   class argument of every (108) star leg given it — under the
--   named claim every left shape closes. MEASURED status (battery):
--   the claim discharges at all three right kinds — bounded (its
--   `Unbounded` is absurd), descriptor-published (the decision bit
--   computes ON), and undecidable `mc2` (its record carries the
--   zero minimum, `g106-zm`); no right on file refutes it.

-- The bounded form of the descriptor and unboundedness are
--   exclusive: a bound `u` on the length set is refuted by the
--   tree `bigTree` grows past `u`. (Half of the decomposition
--   above — at a CLOSED right the bounded mode is decided away by
--   this line; §7 (109) exercises it at ` d2★ `.)
-- Used by: `Dich-pf` (THIS module); `Dich-β→Dich` (test.SumBattery),
--   the §7 (109) probes of `SumTests`.
sd-bdd-¬ub : ∀ { s : RE } → ( b : Side-bdd (lenSL s) ) → ( hl : Unbounded s )
  → ⊥
sd-bdd-¬ub {s} ( u , bA ) hl with bigTree s hl u
...   | ( v , lv ) = ⊥-elim (¬suc≤ (≤-trans (s≤s (bA (lenU {s} v)
                                                    (len∈ {s} v))) lv))

-- THE NAMED CLAIM: at an UNBOUNDED right, over a body with no
--   related pair (the leg's class argument lives in the CALLER —
--   see the two consumers), a declining meet decision is
--   incompatible with a zero-free record. (111) MEASURED: the
--   UNQUALIFIED statement is FALSE — §7 (111) inhabits every
--   hypothesis at a PAIRED body (the third decline reason reads
--   the left); both consumers guard the `no ¬rp` polarity, which
--   is the only mode the claim is asked in. (112): AT THAT MODE
--   the claim IS a theorem — `Dich-pf`, the semilinear core.
--   (113): the honest FORMS — `Dich-β` (witness-absence in place
--   of `Unbounded`, a strict generalization) and `Dich-rp⊎` (the
--   unconditional content as a CASE SUM).
Dich : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → Set
Dich m nε loc₂ loc s ks = ( hl : Unbounded s )
  → ( eq : cat-zero-pmp-go m nε loc₂ loc s ≡ nothing )
  → zeroMin-go {r = s} ks ≡ nothing → ⊥

-- THE CLAIM, DISCHARGED BY A CLASS. (110): a right whose
--   related-pair class CONTAINS a zero pair refutes zero-freeness
--   of EVERY record — the engine's zero test answers on all of
--   them, so `Dich` holds at every record FORM of such a right.
--   The class argument of the (105)/(107)/(109)
--   calculus was hand-carried at measured records; this makes the
--   discharge a LAW from a constructed pair. The `inj₁` form
--   needs ONE bridge, measured: the claim's third argument is a
--   `Maybe` equation (`zeroMin-go ks ≡ nothing`) while the (83)
--   pair of lemmas answers in `Bool` bits (`is-just … ≡ true`);
--   the two polarities meet through the head of `just`
--   (`Maybe-polarity` below, one `rewrite`). The `inj₂` form is
--   ABSURD in this hypothesis — the constructed pair inhabits the class the
--   verdict denies.
-- Used by: `Dich-pf` (THIS module); `ZeroGap→Dich`, `Dich-β-pf`
--   (test.SumBattery).
Maybe-polarity : {A : Set} {a : Maybe A}
  → is-just a ≡ true → a ≡ nothing → ⊥
Maybe-polarity {a = a} i j rewrite j = ¬f≡t i

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE COMPLEMENT OF THE (111) COUNTEREXAMPLE, PROVED (112): the
--   counterexample is exactly the PAIRED body, and at a PAIR-FREE
--   body the claim HOLDS. The reason is the SEMILINEAR CORE: a
--   descriptor-less description carries a ZERO PAIR. Helper C
--   first: at a pair-free regex the descriptor search SUCCEEDS
--   with a BOUND — a sum or a star is ABSURD (the constructed
--   pairs of `rp?`: `choice-lr`, `star-cons-nil`), a letter or ε
--   answers by its own bound, and a concatenation MERGES two
--   bounds into a bound.
-- Used by: `noSide-ZeroGap` (THIS module); the `g112-c-d2` anchor of
--   §7 (112) of `SumTests`.
¬rp-Side-bdd : ( t : RE ) → ( ¬rt : ¬ RP t )
  → Σ[ u ∈ ℕ ] Σ[ b ∈ ( ( n : ℕ ) → Sem (lenSL t) n → Nat._≤_ n u ) ]
      ( Sem-side (lenSL t) ≡ just (sdd-bdd u b) )
¬rp-Side-bdd ε ¬rt = ( zero , ( ( λ m eq → subst (m Nat.≤_) (sym eq) ≤-refl )
                              , refl ) )
¬rp-Side-bdd ( $ c ` loc ) ¬rt =
  ( suc zero , ( ( λ m eq → subst (m Nat.≤_) (sym eq) ≤-refl ) , refl ) )
¬rp-Side-bdd ( l + s ` loc ) ¬rt = ⊥-elim
  ( ¬rt ( LeftU (anyTree l) , ( RightU (anyTree s)
      , GreedyOrder.sub (GreedyOrder.choice-lr {l} {s} {loc}
                           {anyTree l} {anyTree s}) ) ) )
¬rp-Side-bdd ( l ● s ` loc ) ¬rt
    with ¬rp-Side-bdd l ( λ rp → ¬rt (rp-●ˡ rp) )
       | ¬rp-Side-bdd s ( λ rp → ¬rt (rp-●ʳ rp) )
...   | ( uA , ( bA , eqA ) ) | ( uB , ( bB , eqB ) )
      rewrite eqA | eqB =
      ( uA + uB , ( ( λ { m ( p , ( q , ( pa , ( qb , eq ) ) ) ) →
          subst (λ n → Nat._≤_ n (uA + uB)) eq
            (+-mono-≤ (bA p pa) (bB q qb)) } )
        , refl ) )
¬rp-Side-bdd ( m * nε ` loc ) ¬rt = ⊥-elim
  ( ¬rt ( ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε}
                           {anyTree m} {[]}) ) ) )

-- THE SEMILINEAR CORE: a descriptor-less description carries a
--   ZERO PAIR. Structural: both sub-searches present is absurd (the
--   merges `∪-merge`/`⊕-merge` are TOTAL, the engine's `nothing`
--   arm needs an absent child), one absent recurses and the pair
--   inherits through the node (`ZeroGap-+ˡ/ʳ`, `ZeroGap-●ˡ/ʳ`),
--   and at a star a PAIRED body gives the pair directly
--   (`ZeroGap-★rel`) while a pair-free body has a BOUND descriptor
--   (C) so `mon-side` answers with a pump in EITHER `exact-∀` arm
--   — the decline is impossible; a failed position search is the
--   (33) known-length law, absurd at a star.
-- Used by: `Dich-pf` (THIS module); `Dich-β-pf` (test.SumBattery),
--   the §7 (112) probes of `SumTests`.
noSide-ZeroGap : ( s : RE ) → ( p : Sem-side (lenSL s) ≡ nothing )
  → ZeroGap s
noSide-ZeroGap ε p = ⊥-elim (just≢nothing p)
noSide-ZeroGap ( $ c ` loc ) p = ⊥-elim (just≢nothing p)
noSide-ZeroGap ( l + s ` loc ) p
    with Sem-side (lenSL l) in sl | Sem-side (lenSL s) in ss
...   | just sa | just sb = ⊥-elim (just≢nothing p)
...   | nothing | _ = ZeroGap-+ˡ (noSide-ZeroGap l sl)
...   | just sa | nothing = ZeroGap-+ʳ (noSide-ZeroGap s ss)
noSide-ZeroGap ( l ● s ` loc ) p
    with Sem-side (lenSL l) in sl | Sem-side (lenSL s) in ss
...   | just sa | just sb = ⊥-elim (just≢nothing p)
...   | nothing | _ = ZeroGap-●ˡ (noSide-ZeroGap l sl)
...   | just sa | nothing = ZeroGap-●ʳ (noSide-ZeroGap s ss)
noSide-ZeroGap ( m * nε ` loc ) p with rp? m in r0
...   | yes rp = ZeroGap-★rel rp
...   | no ¬rm with posVal (lenSL m) in pv
...     | nothing = ⊥-elim (posVal-lenSL-known m nε pv)
...     | just ( p₀ , ( hp , p+ ) ) with ¬rp-Side-bdd m ¬rm
...       | ( u , ( b , e ) )
          rewrite e
          with exact-∀ (lenSL m) p₀
...         | ok ex = ⊥-elim (just≢nothing p)
...         | fail = ⊥-elim (just≢nothing p)

-- THE CLAIM, AT ITS TRUE (QUALIFIED) FORM (112): a pair-free body
--   rules out the (111) mode, so the claim IS a theorem there —
--   the descriptor-less polarity contradicts the core (the zero
--   pair at either record KIND: the (110) bridge at an `inj₁`,
--   the class verdict directly at an `inj₂`). The `just sd`
--   polarity descends the bit IN PLACE, in the house full-LHS
--   with-chain: the (in sa) abstraction already exposes the bit as
--   a with-application whose last arm is `side-form? sd`
--   SYNTACTICALLY (measured), so each clause tail rewrites the
--   next arm — the PMP arm's third search is rewritten by the
--   following clause tail and computes `just (meet-cat-pair …)`,
--   contradicting the declined bit; the bounded arm contradicts
--   `Unbounded` (`sd-bdd-¬ub`); a paired body contradicts the
--   hypothesis. TOOLCHAIN NOTE (measured, keep): a NAMED (`in`)
--   with-abstraction rewrites the bit one arm and then STOPS —
--   the hypothesis, now typed by a deeper with-application, no
--   longer unifies with the same call written syntactically
--   elsewhere, so the descent must continue in the SAME definition
--   through clause-tail splits; and a dot-style continuation
--   cannot resume an outer with when the inner chain has the same
--   column count (the pattern is attributed to the INNERMOST
--   with): the full-LHS form is the one that nests freely.
-- Used by: `●-row★-core-★-closed` (THIS module — the star clause of
--   the (124) shape dispatch: `Row★-core-all` → `●-row★-reduce` →
--   the ONE hypothesis of the decision chain, consumed by its
--   instance `KnownM-known` in `cgp.robust.greedyposix.IsoCheck`),
--   `●-rn-★-pf` (the
--   the row's star readback); `Dich-rp⊎` (test.SumBattery, applied
--   AS DATA there, read by §7 (113)); SumTests §7 (112).
Dich-pf : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( ¬rm : ¬ RP m )
  → Dich m nε loc₂ loc s ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ with ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p
    with rp? m | Sem-side (lenSL s) in sa
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | nothing
    = Maybe-polarity (zeroMin-go-yes p (noSide-ZeroGap s sa)) z₀
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    with side-form? sd
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (sd-bdd-¬ub sb hl)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp
    with rp? m | Sem-side (lenSL s) in sa
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | nothing
    = ⊥-elim (¬nrp (proj₁ (noSide-ZeroGap s sa)))
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    with side-form? sd
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (sd-bdd-¬ub sb hl)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- The bare-star pair, refuted GIVEN the named claim: the class
--   calculus (the `bounds` dichotomy through `¬ub-of-ml`, the (90)
--   path at a related body, the (97) computed decision) constructs
--   the (105) class argument everywhere `Dich` is not needed; at
--   the unbounded branch with a declining decision `Dich`
--   completes the refutation. ORDER and FORM (measured, two
--   facts): (i) the split on the right's zero test must come
--   LAST — `●-min-★rn-go` NORMALIZES to a chain whose first arm
--   is that test, so splitting it earlier rewrites the normal
--   form of the hypothesis `h` (the P92 refinement phenomenon)
--   and `h` can no longer be passed to the other laws; at the
--   final split nothing is passed on, and the `just` polarity
--   contradicts `h` right there (the (96) engine mechanism);
--   (ii) the bits feeding the EXTERNALLY-declared (105) router
--   are TRANSPORTS along the `in`-equation — `refl` at such a
--   goal is wrong at a `just` polarity (the occurrence unfolds
--   to the unresolved internal with-application:
--   `UnequalTerms`), the (102) bridging works. (At the
--   computer's OWN declared result type the occurrences DO
--   rewrite through the clause guard — `★-cls-Dich` uses `refl`
--   at its own polarities; the two regimes differ, measured.)
●-row★-core-★-Dich : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ⊥
●-row★-core-★-Dich {s} {loc} m nε loc₂ rp★ kl ks g h dich
    with bounds s | rp? m
...   | inj₂ ( _ , ( _ , ( mk , _ ) ) ) | _
      = ●-row★-core-★-cls m nε loc₂ rp★ kl ks g h
        (inj₂ (inj₁ (¬ub-of-ml mk)))
...   | inj₁ hl | yes rp
      = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
...   | inj₁ hl | no ¬rm with cat-zero-pmp-go m nε loc₂ loc s in p0
...     | just w₂ = ●-row★-core-★-cls m nε loc₂ rp★ kl ks g h
                    (inj₂ (inj₂ (subst (λ x → is-just x ≡ true)
                                       (sym p0) refl)))
...     | nothing with zeroMin-go {r = s} ks
...       | just w  = ⊥-elim (just≢nothing h)
...       | nothing = ⊥-elim (dich hl refl refl)

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- THE STAR SIDE OF THE ROW, CLOSED WITH NO HYPOTHESIS LEFT (this
--   increment). (109) stated the last missing datum ONCE, by name —
--   `Dich` — and (111)–(113) settled its status exactly: FALSE
--   unqualified, THEOREM at exactly the polarity the star consumer
--   asks (`Dich-pf` at `¬ RP m`; a RELATED body is the (90) path,
--   `●-row★-core-★`). Every datum the star case of `Row★-core`
--   ever asked for is therefore now a theorem, and the assembly is
--   ONE `rp?` split at the body.
●-row★-core-★-closed : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp★ : RP ( m * nε ` loc₂ ) )
  → ( kl : KGap ( m * nε ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM { l = ( m * nε ` loc₂ ) } {s} {loc}
              (just kl) (just ks) rp★ ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-row★-core-★-closed {s} {loc} m nε loc₂ rp★ kl ks g h
    with rp? m
...   | yes rp = ●-row★-core-★ {s} {loc} m nε loc₂ rp rp★ kl ks g h
...   | no ¬rm = ●-row★-core-★-Dich {s} {loc} m nε loc₂ rp★ kl ks g h
                   (Dich-pf m nε loc₂ loc s ks ¬rm)

-- WHY NO SPLIT-FREE ORACLE-SIDE ASSEMBLY EXISTS (measured THIS
--   increment, twice): assembling ONE law over the right modes by
--   splitting `bounds`/`cat-zero-pmp-go`/`KnownM-go s` INSIDE the
--   proof fails for TWO independent toolchain reasons. (A) THE
--   CASE BITS: at variable level a `refl` for a split bit is
--   accepted only where the occurrence sits in a CONTEXT type (the
--   (113) ★-cls-Dich pattern works that way); against a CALLEE
--   signature occurrence the term is never rewritten — `refl`
--   checked at `is-just (cat-zero-pmp-go m nε loc₂ loc s) ≡ true` read
--   the δ-unfolded stuck term `cat-zero-pmp-go … | Sem-side (lenSL s)`
--   and failed. That is exactly why every star-leg theorem of
--   (96)–(98) takes its cell bits as EXPLICIT hypotheses. (B) THE
--   Δ-TREE of `KnownM-go ( m★ ● s )` CONTAINS `rp? m` (through
--   `mgpZ-go` at a star) and `KnownM-go s`: splitting either rewrites
--   the δ-unfoldings of the hypothesis `e : KnownM-go (…) ≡ nothing`
--   in the context, and the legs expect `e` UNREWRITTEN — a split
--   of `rp? m` up front to reach the (91) leg failed exactly
--   there (`UnequalTerms`, two half-evaluated ●-goM spines
--   shown). So the case sum over the BODY pair cannot live inside
--   any law whose hypotheses are oracle-shaped: the related-body
--   branch stays its own theorem (`KnownM-go-★rel`, (91)), the
--   pair-free branches theirs ((96)–(98) + `Dich-pf`, (112)), and
--   the TOTALITY of the row runs through the CORE claim — whose
--   hypotheses are ENGINE-shaped (no `KnownM-go` anywhere) — where
--   ●-row★-core-★-closed above IS the star case, unconditional.
--   ●-row★-reduce cannot be fed a shape-restricted core either
--   (it quantifies the left over ALL regexes; the attempt read
--   `l ≡ m * nε ` loc₂`, `UnequalTerms`): the remaining work for
--   `Row★-core` is EXACTLY the composite-left case.
-- THE (105) OPEN SENTENCE — "star lefts over non-descriptor rights
--   (measured-empty, (106))" — IS CLOSED BY LAW: every star-left
--   node answers by ●-row★-core-★-closed (engine side) and
--   `KnownM-go-★rel` / (96)–(98) + `Dich-pf` (oracle side); at a
--   non-descriptor right the (112) core `noSide-ZeroGap` supplies
--   the zero pair and the (109) router reads the rest, with NO
--   claim parameter in sight.

-- THE FAMILY CLOSED AT THE BRIDGE LEVEL, NO BIT HYPOTHESIS (this
--   increment, §7 (116)). (96)+(97)+(98) each ask ONE cell bit;
--   (105)'s router asks the class DISJUNCTION as data; (108) named
--   the surviving open left-shape as a pair-free-body star FACTOR
--   whose right is unbounded with the meet decision declining —
--   cell 2 AT A FACTOR — and (109)–(112) settled exactly that
--   claim's status (`Dich-pf`). The four legs are now one law:
--   the FREE CHAIN never declines at a star left over a PAIR-FREE
--   BODY, at ANY right whose record is in hand — the case map
--   runs the chain's own with-tree (the (98) mechanism: splitting
--   the engine's own scrutinees, in order, fires the matching
--   clause), and the bottom cell — unbounded right, declined
--   meet, zero-free record — is refuted by APPLYING the (112)
--   `Dich-pf` AS DATA: `dich` is a CONTEXT value, its codomain's
--   occurrences of `cat-zero-pmp-go`/`zeroMin-go` ARE rewritten by the
--   walk's own splits (the (113) `★-cls-Dich` idiom), so the two
--   bits arrive as `refl` — the wall of (115) was only against
--   CALLEE-signature occurrences. The related-body mode needs NO
--   argument either: the walk's `rp? m` arm fires YES and dies on
--   `¬rm`. NO measured bit, NO class, NO claim parameter appears
--   anywhere — the (108) open sentence is CLOSED.
-- Used by: `●-rn-★-pf` (THIS module); §7 (116) of `SumTests` (the
--   (106) cell at the bridge level; and the (108) spine refuters
--   restated with NO bits).
●-rn-★-pf-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★-pf-core {s} {loc} m nε loc₂ r★ ¬rm ks dich e with zeroMin-go ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...           | nothing = ⊥-elim (dich hl refl refl)
...           | just ( p , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks )
...             | just m″ = just≢nothing e

●-rn-★-pf-core {s} {loc} m nε loc₂ r★ ¬rm ks dich e
    | nothing | nothing | no ¬rp | inj₂ bb
    with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks )
...   | just m′ = just≢nothing e

●-rn-★-pf : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ nothing )
  → ⊥
●-rn-★-pf {s} {loc} m nε loc₂ ¬rm ks h
    = ●-rn-★-pf-core m nε loc₂ W ¬rm ks
        (Dich-pf m nε loc₂ loc s ks ¬rm) (trans (sym step1) h)
  where
  W : RP ( m * nε ` loc₂ )
  W = ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
      , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
            (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
              {anyTree m} {[]}) ) )
  step1 : ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks)
          ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) W
  step1 = refl

-- (117) THE ROW CLAIM AT ANY PAIR-FREE `●`-TREE — the (103) open
--   class ("composite lefts with all-pair-free factors") CLOSED BY
--   INDUCTION, with NO measured bit and no class data anywhere.
--   The shape predicate `NoRel★ b l` walks every `●`/`+` node and
--   every star BODY; `b = true` (the BRIDGE form) also demands
--   `¬ RP` at every star body — the exact hypothesis the (116) law
--   `●-rn-★-pf` consumes — and refuses `+` (the only measured
--   `+`-root refuter, (75) `●-min-★rn-sum-pub`, asks leg records
--   carrying MINIMA, which an `inj₂`-form record lacks — no
--   unconditional `+`-law on file); `b = false` (the ROW form)
--   asks NOTHING at a star body, because the row case at a star
--   left is (115) `●-row★-core-★-closed`, UNCONDITIONAL (it
--   splits `rp? m` inside). The bridge induction is the (100)
--   induction `●-rn-go-never-go` with the refuted `Row★-rn-base`
--   hypothesis REPLACED by the shape data: ε and `$ c ` legs die
--   on `no-RP-ε`/`no-RP-$` through `●-go-≢nothing` (ANY record
--   form — the (86) `●-min-★rn-go-¬rp` needs an `inj₁` record and
--   is not needed here); pair-free-body stars are the (116) law;
--   spines recurse through BOTH legs of `●-rn-go-never-●` (108),
--   the near leg at the accumulator right carrying the PRODUCED
--   record `kr` — the shape data never changes with the right.
--   NO with-abstraction in either proof: the shape data arrives by
--   PATTERN, so no hypothesis occurrence is ever rewritten (the
--   (115) walls are not touched).
-- Used by: `RowCover`, `shape-class`, `●-rn-never-NoRel`,
--   `●-rn-never-sum-sf`, `●-row★-core-sum-sf`, `●-row★-core-sum`,
--   `●-row★-core-NoRel` (THIS module);
--   `●-rn-never-sum-nsf` (test.SumBattery); §7 (117) of `SumTests`
--   (the (108) spine pair restated as ONE call each, the leg plumbing
--   deleted).
NoRel★ : ( b : Bool ) → RE → Set
NoRel★ b ε                  = Unit.⊤
NoRel★ b ( $ c ` l )        = Unit.⊤
NoRel★ true ( m * nε ` l )  = Σ[ _ ∈ ¬ RP m ] NoRel★ true m
NoRel★ false ( m * nε ` l ) = NoRel★ false m
NoRel★ b ( a₁ + a₂ ` l )    = Σ[ _ ∈ NoRel★ true a₁ ] NoRel★ true a₂
NoRel★ true ( x ● y ` l )   = Σ[ _ ∈ NoRel★ true x ] NoRel★ true y
NoRel★ false ( x ● y ` l )  = Σ[ _ ∈ NoRel★ true x ] NoRel★ true y

-- the bridge claim at a pair-free tree: the free chain NEVER
--   declines, at every right whose record is in hand.
-- (123) THE STAR-FREE HALF OF THE `+` CASE, as a helper with the
--   star-freeness as a HYPOTHESIS. TOOLCHAIN (this is where the
--   (115) wall (A) bites hardest): at a `sf?` split in MY proof the
--   engine's with-projection `sfM-go row | sf? row` does NOT reduce
--   in any NEW type I write — not in a `let`-equation, not against
--   `just≢nothing` — even with `sf : StarFree row` in the context.
--   The ONLY position where the equation refines is `sfM-go-nothing`'s
--   OWN parameter `e` (its first-line `with sf? r` is the same shape
--   as the engine's, so its split rewrites `e`'s type — (75)'s
--   mechanism, already machine-checked through `KnownM-go-sf`, which
--   passes `●-goM-sf`'s output exactly this way). So every star-free
--   refutation routes THROUGH `sfM-go-nothing`: the decline gives
--   `sfM-go row ≡ nothing` (`●-goM-r0-sf`), and `sfM-go-nothing`
--   applied to the `StarFree` witness returns ⊥. At a star-free row
--   the free chain never declines at a `+` left: a leg decline makes
--   the merge `nothing`, a merge decline falls through to
--   `●-goM-r0`. NO leg refuter is needed (the exact search answers
--   at star-free rows regardless of legs).
●-rn-never-sum-sf : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( sf : StarFree ( ( a + b ` loc₂ ) ● s ` loc ) )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b ) → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-rn-never-sum-sf {s} {loc} a b loc₂ sf nr-a nr-b ks h
    with rp? ( a + b ` loc₂ )
...   | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {loc₂} {anyTree a}
                  {anyTree b}) ) ))
...   | yes rl with ( ●-min-★rn-go {s} {loc} a (just ks) ) in qa
...     | nothing = ⊥-elim
          (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
             (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                nothing (just ks) _ h) sf)
...     | just ka with ( ●-min-★rn-go {s} {suc loc} b (just ks) ) in qb
...       | nothing = ⊥-elim
            (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
               (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                  nothing (just ks) _ h) sf)
...       | just kb with ( +-goM {l = ( a ● s ` loc )}
                              {s = ( b ● s ` suc loc )} {suc (suc loc)}
                              (just ka) (just kb) ) in em
...         | just (inj₁ m) = just≢nothing h
...         | just (inj₂ n) = just≢nothing h
...         | nothing = ⊥-elim
              (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
                 (●-goM-r0-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
                    nothing (just ks) _ h) sf)

●-rn-never-NoRel : ∀ { s : RE } { loc : ℕ } ( l : RE )
  → ( nr : NoRel★ true l ) → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-rn-never-NoRel ε nr ks h
    = ●-go-≢nothing {l = ε} (λ ( u , ( v , d ) ) → no-RP-ε u v d) ks h
●-rn-never-NoRel ( $ c ` l₁ ) nr ks h
    = ●-go-≢nothing {l = ( $ c ` l₁ )} (λ ( u , ( v , d ) )
        → no-RP-$ u v d) ks h
●-rn-never-NoRel ( m * nε ` l₂ ) ( ¬rm , _ ) ks h
    = ●-rn-★-pf m nε l₂ ¬rm ks h
●-rn-never-NoRel {s} {loc} ( a + b ` loc₂ ) ( nr-a , nr-b ) ks h
    with sf? ( ( a + b ` loc₂ ) ● s ` loc )
...   | yes sf = ●-rn-never-sum-sf a b loc₂ sf nr-a nr-b ks h
...   | no ¬sf with rp? ( a + b ` loc₂ )
...     | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {loc₂} {anyTree a}
                  {anyTree b}) ) ))
...     | yes rl with ( ●-min-★rn-go {s} {loc} a (just ks) ) in qa
...       | nothing = ●-rn-never-NoRel a nr-a ks qa
...       | just ka with ( ●-min-★rn-go {s} {suc loc} b (just ks) ) in qb
...         | nothing = ●-rn-never-NoRel b nr-b ks qb
...         | just kb with ( +-goM {l = ( a ● s ` loc )}
                              {s = ( b ● s ` suc loc )} {suc (suc loc)}
                              (just ka) (just kb) ) in em
...           | just (inj₁ m) = just≢nothing h
...           | just (inj₂ n) = just≢nothing h
...           | nothing with ka | kb
...             | inj₁ pL | kb' = ⊥-elim (¬f≡t
                  (subst (λ z → is-just z ≡ true) em
                    (+-goM-pub⊎ (inj₁ pL) kb' (inj₁ pL))))
...             | inj₂ nL | inj₁ pS = ⊥-elim (¬f≡t
                  (subst (λ z → is-just z ≡ true) em
                    (+-goM-pub⊎ (inj₂ nL) (inj₁ pS) (inj₂ pS))))
...             | inj₂ ¬nl | inj₂ ¬ns with sf? a | sf? b | sf? s
...               | no ¬sfa | _ | _ = ⊥-elim (¬nl
                    (nrp-●ˡ-pad {a} {s} {loc} {anyTree s}
                      (nrp-of-¬sf a ¬sfa)))
...               | yes _ | no ¬sfb | _ = ⊥-elim (¬ns
                    (nrp-●ˡ-pad {b} {s} {suc loc} {anyTree s}
                      (nrp-of-¬sf b ¬sfb)))
...               | yes _ | yes _ | no ¬sfs = ⊥-elim (¬nl
                    (nrp-●ʳ-pad {a} {s} {loc} {anyTree a}
                      (nrp-of-¬sf s ¬sfs)))
...               | yes fa | yes fb | yes fs = ⊥-elim
                    (¬sf (sf-● (sf-+ fa fb) fs))

●-rn-never-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) ks h
    = ●-rn-go-never-● x y l₂ ks
        (●-rn-never-NoRel y nr₂ ks)
        (λ kr e₂ h₂ → ●-rn-never-NoRel x nr₁ kr h₂) h

-- the row claim at a `+` left with pair-free legs, ALL rows: at
--   star-free rows the recorded scan cannot decline (`●-goM-sf` +
--   the exact search answering), at non-star-free rows the free
--   chain cannot decline (the bridge induction's `+` clause).
●-row★-core-sum-sf : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( sf : StarFree ( ( a + b ` loc₂ ) ● s ` loc ) )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b )
  → ( rp : RP ( a + b ` loc₂ ) ) → ( kl : KGap ( a + b ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( a + b ` loc₂ )} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-row★-core-sum-sf {s} {loc} a b loc₂ sf nr-a nr-b rp kl ks g h
  = ⊥-elim (sfM-go-nothing ( ( a + b ` loc₂ ) ● s ` loc )
      (●-goM-sf {l = ( a + b ` loc₂ )} {s = s} {loc = loc}
         (just kl) (just ks) rp g) sf)

●-row★-core-sum : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b )
  → ( rp : RP ( a + b ` loc₂ ) ) → ( kl : KGap ( a + b ` loc₂ ) ) → ( ks : KGap s )
  → ( g : ●-goM {l = ( a + b ` loc₂ )} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-row★-core-sum {s} {loc} a b loc₂ nr-a nr-b rp kl ks g h
    with sf? ( ( a + b ` loc₂ ) ● s ` loc )
...   | yes sf = ●-row★-core-sum-sf a b loc₂ sf nr-a nr-b rp kl ks g h
...   | no ¬sf = ●-rn-never-NoRel {s} {loc} ( a + b ` loc₂ ) ( nr-a , nr-b ) ks h

-- the row claim at a tree whose factors are pair-free: ONE call.
--   The top star needs NO shape data ((115) is unconditional);
--   the factors carry the bridge form.
●-row★-core-NoRel : ∀ ( l : RE ) { s : RE } { loc : ℕ }
  → ( nr : NoRel★ false l )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-row★-core-NoRel ε nr rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-ε u v d) rp)
●-row★-core-NoRel ( $ c ` l₁ ) nr rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-$ u v d) rp)
●-row★-core-NoRel ( m * nε ` l₂ ) nr rp kl ks g h
    = ●-row★-core-★-closed m nε l₂ rp kl ks g h
●-row★-core-NoRel ( a₁ + a₂ ` l₂ ) ( nr-a , nr-b ) rp kl ks g h
    = ●-row★-core-sum a₁ a₂ l₂ nr-a nr-b rp kl ks g h
●-row★-core-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) rp kl ks g h
    = ●-row★-core-●-never x y l₂ rp kl ks g h
        (●-rn-never-NoRel y nr₂ ks)
        (λ kr e₂ h₂ → ●-rn-never-NoRel x nr₁ kr h₂)

-- (118) THE SHAPE CAPSTONE: `Row★-core` AT EVERY +-FREE TREE
--   whose shape is covered — the composite-left case of the row
--   claim CLOSED AS A CLASS, not node by node. Two shape
--   predicates: `RelPos l` = a RELATED-BODY star sits at a factor
--   position of l (decidable data: the body pair `RP m` at that
--   star); `RowCover l` = the row at l falls into one of the two
--   proven routes: an `inj₁` pair-free spine (the (117)+(108)+
--   (116) bridge route) or a spine/`+`-root carrying `RelPos`
--   (the (107) LEFT-CLASS route, the class built by induction
--   from `ZeroGap-★rel` through `ZeroGap-●ˡ/●ʳ/+ˡ/+ʳ` — (79)'s
--   calculus, now run AUTOMATICALLY instead of spelled per node).
--   A `+` root HAD no unconditional route (the bare `+`-law (75)
--   asks leg records carrying minima) — before (123): `CoverR (+)
--   = RelPos` only, exactly the (107) n7 pattern. The top star needs
--   nothing (the (115) law is unconditional); ε/`$ c` need
--   nothing (`rp` is absurd). What is NOT covered, honestly:
--   a tree carrying a BARE `+` factor (no related-body star
--   inside it) — the (103) open list minus everything closed by
--   (107)/(115)/(116)/(117) leaves exactly that shape, plus the
--   (109) half-open sentence inside `Dich`.
--   UPDATE (123): the bare-`+`-factor gap is CLOSED for the
--   pair-free-legs shape: `RowCover (+)` gains the strict
--   pair-free-legs branch, proved at EVERY row — star-free rows
--   by `●-goM-sf` + `sfM-go-nothing` (the exact search), non-
--   star-free rows by the (122) bridge law, now the `+` clause of
--   the bridge induction itself. What remains uncovered at a `+`
--   root: a leg carrying a RELATED-BODY star with no RelPos
--   witness reaching it, i.e. legs the shape decider cannot
--   certify either way.
-- Used by: `RelPos-zeroGap`, `RelPos→RP`, `RowCover`, `shape-class`,
--   `RowCover?` (THIS module) — it is IN the decision chain:
--   `Row★-core-all` runs `RowCover?`, whose class feeds
--   `●-row★-reduce Row★-core-all`, the ONE hypothesis of the driver
--   chain — read by its instance `KnownM-known` and thence by
--   `short?`/`dec-MGP`/`dec-Iso` (`cgp.robust.greedyposix.IsoCheck`).
--   NOT measurement surface — the test layer is a leaf
--   (nothing above imports it), so this cannot live in test/.
-- Cited by: §7 (118) of `SumTests` (the three (107) nodes closed by
--   ONE call each — the probes apply `●-row★-core-RowCover` and reach
--   `RelPos` only through its TYPE).
RelPos : RE → Set
RelPos ε                 = ⊥
RelPos ( $ c ` l )       = ⊥
RelPos ( m * nε ` l )    = RP m
RelPos ( a₁ + a₂ ` l )   = RelPos a₁ ⊎ RelPos a₂
RelPos ( x ● y ` l )     = RelPos x ⊎ RelPos y

-- (79)'s calculus, run by induction on the position data: a
--   related-body star at ANY factor position makes the WHOLE
--   tree a gap-zero language (`ZeroGap`), no engine hypothesis
--   involved (no with-abstraction, no rewriting — the predicate
--   data arrives by pattern).
RelPos-zeroGap : ∀ ( l : RE ) → ( rc : RelPos l ) → ZeroGap l
RelPos-zeroGap ε ()
RelPos-zeroGap ( $ c ` l ) ()
RelPos-zeroGap ( m * nε ` l ) q = ZeroGap-★rel q
RelPos-zeroGap ( a₁ + a₂ ` l ) (inj₁ rc) = ZeroGap-+ˡ (RelPos-zeroGap a₁ rc)
RelPos-zeroGap ( a₁ + a₂ ` l ) (inj₂ rc) = ZeroGap-+ʳ (RelPos-zeroGap a₂ rc)
RelPos-zeroGap ( x ● y ` l ) (inj₁ rc) = ZeroGap-●ˡ (RelPos-zeroGap x rc)
RelPos-zeroGap ( x ● y ` l ) (inj₂ rc) = ZeroGap-●ʳ (RelPos-zeroGap y rc)

RowCover : RE → Set
RowCover ε                 = Unit.⊤
RowCover ( $ c ` l )       = Unit.⊤
RowCover ( m * nε ` l )    = Unit.⊤
RowCover ( a₁ + a₂ ` l )   = ( Σ[ _ ∈ NoRel★ true a₁ ] NoRel★ true a₂ )
                             ⊎ RelPos ( a₁ + a₂ ` l )
RowCover ( x ● y ` l )     = ( Σ[ _ ∈ NoRel★ true x ] NoRel★ true y )
                             ⊎ ( RelPos x ⊎ RelPos y )

-- THE COMPOSITE CASE: the row claim at every COVERED tree, at
--   every right whose record is in hand, in ONE call.
●-row★-core-RowCover : ∀ ( l : RE ) { s : RE } { loc : ℕ }
  → ( cv : RowCover l )
  → ( rp : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( g : ●-goM {l} {s} {loc} (just kl) (just ks) rp ≡ nothing )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-row★-core-RowCover ε cv rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-ε u v d) rp)
●-row★-core-RowCover ( $ c ` l₁ ) cv rp kl ks g h
    = ⊥-elim ((λ ( u , ( v , d ) ) → no-RP-$ u v d) rp)
●-row★-core-RowCover ( m * nε ` l₂ ) cv rp kl ks g h
    = ●-row★-core-★-closed m nε l₂ rp kl ks g h
●-row★-core-RowCover ( a₁ + a₂ ` l₂ ) (inj₁ ( nr-a , nr-b )) rp kl ks g h
    = ●-row★-core-sum a₁ a₂ l₂ nr-a nr-b rp kl ks g h
●-row★-core-RowCover ( a₁ + a₂ ` l₂ ) (inj₂ rc) rp kl ks g h
    = ●-row★-core-0ˡ-cls ( a₁ + a₂ ` l₂ ) rp kl ks g h
        (RelPos-zeroGap ( a₁ + a₂ ` l₂ ) rc)
●-row★-core-RowCover ( x ● y ` l₂ ) (inj₁ ( nr₁ , nr₂ )) rp kl ks g h
    = ●-row★-core-NoRel ( x ● y ` l₂ ) ( nr₁ , nr₂ ) rp kl ks g h
●-row★-core-RowCover ( x ● y ` l₂ ) (inj₂ rc) rp kl ks g h
    = ●-row★-core-0ˡ-cls ( x ● y ` l₂ ) rp kl ks g h
        (RelPos-zeroGap ( x ● y ` l₂ ) rc)

-- (124) SHAPE DISPATCH: THE RESIDUAL CLOSED AS A CLASS. The two
--   shape predicates are COMPLEMENTARY and DECIDABLE in one
--   structural pass: `rp?` is COMPLETE (a `+` and a `★` ALWAYS
--   carry the canonical pair, a `●` exactly when a side does), so
--   at a `★` the body's verdict IS the `RelPos` star case, and at
--   `+`/`●` the legs' classes re-inject into the sums. The only
--   unlisted combination — pair-free star body, but the body's
--   recursion lands in `RelPos` — is impossible: a related-body
--   star at ANY position is itself a related body pair at or
--   above it (`RelPos→RP`). With the class in hand the capstone
--   gives `Row★-core` at EVERY tree, and `●-row★-reduce` turns
--   it into the headline's ONE missing hypothesis.
RelPos→RP : ∀ ( l : RE ) → RelPos l → RP l
RelPos→RP ε ()
RelPos→RP ( $ c ` loc ) ()
RelPos→RP ( m * nε ` loc ) q
    = ListU {m} {nε} {loc} (anyTree m ∷ []) , ( ListU {m} {nε} {loc} []
      , GreedyOrder.sub
          (GreedyOrder.star-cons-nil {m} {loc} {nε} {anyTree m} {[]}) )
RelPos→RP ( a₁ + a₂ ` loc ) rc
    = LeftU (anyTree a₁) , ( RightU (anyTree a₂)
      , GreedyOrder.sub (GreedyOrder.choice-lr {a₁} {a₂} {loc}
          {anyTree a₁} {anyTree a₂}) )
RelPos→RP ( x ● y ` loc ) (inj₁ rc) = rp-●ˡ (RelPos→RP x rc)
RelPos→RP ( x ● y ` loc ) (inj₂ rc) = rp-●ʳ (RelPos→RP y rc)

shape-class : ( l : RE ) → NoRel★ true l ⊎ RelPos l
shape-class ε = inj₁ Unit.tt
shape-class ( $ c ` loc ) = inj₁ Unit.tt
shape-class ( m * nε ` loc ) with rp? m | shape-class m
...   | yes p | _ = inj₂ p
...   | no ¬rm | inj₁ d = inj₁ ( ¬rm , d )
...   | no ¬rm | inj₂ rc = ⊥-elim (¬rm (RelPos→RP m rc))
shape-class ( a₁ + a₂ ` loc ) with shape-class a₁ | shape-class a₂
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)
shape-class ( x ● y ` loc ) with shape-class x | shape-class y
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)

-- the cover, COMPUTED for every tree (the star root itself is the
--   unconditional `●-row★-core-★-closed` route: Unit data).
RowCover? : ( l : RE ) → RowCover l
RowCover? ε = Unit.tt
RowCover? ( $ c ` loc ) = Unit.tt
RowCover? ( m * nε ` loc ) = Unit.tt
RowCover? ( a₁ + a₂ ` loc ) with shape-class a₁ | shape-class a₂
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)
RowCover? ( x ● y ` loc ) with shape-class x | shape-class y
...   | inj₁ d₁ | inj₁ d₂ = inj₁ ( d₁ , d₂ )
...   | inj₁ d₁ | inj₂ rc = inj₂ (inj₂ rc)
...   | inj₂ rc | _        = inj₂ (inj₁ rc)

-- THE RESIDUAL FOR EVERY TREE: dispatch, capstone, ONE call.
Row★-core-all : Row★-core
Row★-core-all {l} rp kl ks g h
    = ●-row★-core-RowCover l (RowCover? l) rp kl ks g h

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
-- WHAT A PAIR AT A `+` NODE MEANS (§7 (77)). (75) and (76) read one
--   boundary from two sides: the scan publishes when a cross pair
--   exists and declines when none does. The boundary is SEMANTIC —
--   the ordered pairs of a sum node are EXACTLY the ordered pairs of
--   the two sides plus the cross pairs. The lifts are already there
--   (`nrp-+ˡ`, `nrp-+ʳ`, `nrp-+×`); the inversion is the missing
--   half, and it is the head-shape analysis of the pair (Descend's
--   `sp-+→` runs the same split for the STRICT relation):
--     LeftU/LeftU    `der-+LL`   ⟹ a pair of the left side,
--     RightU/RightU  `der-+RR`   ⟹ a pair of the right side,
--     LeftU/RightU   `choice-lr` ⟹ a cross pair (`Pair₂`),
--     RightU/LeftU   `no-ᵍ-+RL`  ⟹ impossible.
--   The consequence is the record-level DESCENT FOR AN EMPTY VERDICT:
--   at two empty verdicts with no cross pair the node's own verdict
--   is DERIVED (`¬NRP-+`), so the (75) counterexample's `inj₂` is a
--   theorem and not a computation — and an empty verdict rules out a
--   minimum too (`¬MGP-¬NRP`).
--   ENGINE NOTE (not changed here): `+-lb`'s last branch answers
--   `nothing`, yet the data in that branch is exactly this lemma's
--   hypothesis — the scan's NO side is `¬ Pair₂` at that bound
--   (`gapped≤MaxLen`) — so it could return `just (inj₂ …)` instead.
--   Nothing at the bridge waits for it: the node is reached today by
--   `KnownM-go's` star-free fallback and by the `●` chain's own routes
--   (both measured §7 (77)).
-- Used by: SumTests §7 (77).

-- (MOVED to cgp.robust.greedyposix.test.SumBattery — the battery readings of this machinery.)
```

## 8. Status

(127) MODULE MAP: the decision layer — the partial tests
`dec-Short?`/`dec-Long?`/`dec-Iso?`, the bridge lemmas, the no-`Maybe`
legs `dec-Short?2`/`dec-Long?2`/`dec-MGP` and the headline `dec-Iso` —
lives in
`cgp.robust.greedyposix.IsoCheck`; the predicate `Iso` — with `ShortPair`/
`LongPair` and the meta-facts — in `cgp.robust.greedyposix.Iso`;
the DECISION probes — the `dec-Iso` verdicts and picture sweeps, and the
(143)-(145) agreement readings against the partial tests — in
`cgp.robust.greedyposix.test.IsoDecProbe`. THIS file is the ENGINE: the
status records and their totality, the residual tests, the
certificate construction, and the row machinery the decision
consumes. SINCE (132) the split is ENFORCED: the reachability scan
below (the (132) audit entry) shows the decision's supply chain is
132 of this file's definitions; the other 82 — reachable ONLY from
the test files — live in
`cgp.robust.greedyposix.test.SumBattery`, which opens this module;
the `test/` directory is the measurement surface and NOTHING in the
decision chain imports from it. SINCE (133) the SAME split is
enforced ONE LEVEL DOWN: the same scan on `SumCompose` and
`Semilinear` keeps 163/177 and 240/418 of their definitions in the
decision closure; their test-only halves live in the same battery,
and the chains reachable from NEITHER were deleted. SINCE (134) the
engine files (`MinGap`, `StarBound`, `Descend`, `LenSearch`,
`StarFreeDecide`, `WindowDecide`) are scanned by the SAME tool:
their measurement half is EMPTY (the battery already holds it), and
170 dead-chain definitions were deleted from them. A reader of the
DECISION alone needs:
`SumCompose` → the engine files → THIS file → `IsoCheck`. The
research record of the pre-(100) era — every "Closed here" item, the
(1)–(99) chronicle — lives in `test/StatusArchive.md`; the log below
spans (124)–(156). THE PRE-(124) CAMPAIGN — entries (100)–(123), the
row theorem and its capstone — and the subject-gone entries (129),
(130), (137) were REMOVED by (146): their code and their open questions
are settled in the definitions themselves, and the records are in the
git history. A reference to one of those numbers inside a kept entry is
the DATED WORDING of the entry that wrote it; §7's own numbered items
keep their numbers and remain the citable index of the measurements. The
headline item is (124) — `dec-Iso` TOTAL, its named row SUPPLIED
(`Row★-core-all`) — and its named lemmas resolve through the
`IsoCheck` module.

   (166) The zero tests are SPLIT, not retyped: the total decisions
   `zeroMin? : ( k : KGap r ) → Dec ( Σ[ q ∈ NRP r ] , keyN q ≡ zero )`
   and `zeroDMin? : ( k : KLong r ) → Dec ( Σ[ q ∈ DNP r ] , dgapP q ≡
   zero )`, with `zeroMin-go`/`zeroDMin-go` reduced to one-line wrappers
   over them. This delivers what (160) deferred ("the honest form is a
   `Dec`. Recorded for the retyping unit") — but split rather than in
   place, for two reasons the code made concrete.
     FIRST, the in-place retyping of `zeroMin-go` is 193 code sites
   (SumDriver 49, `test.SumBattery` 73, `test.SumTests` 47, SumCompose 6),
   and most of them are not calls: hypotheses of the shape
   `zeroMin-go ks ≡ nothing` and `is-just (zeroMin-go ks) ≡ true` are what
   the `with … in` refinement proofs pin, and the (67)/(83) notes in this
   module explain why the DIRECT subterm is needed for the goal to refine.
     SECOND, and decisive: `zeroDMin-go` CANNOT be retyped at all. Its
   input is `Maybe ( KLong r )` — the observation shape the D-side dispatch
   threads — so one of its three clauses inherits uncertainty instead of
   refuting, and no `Dec` is sound for it. The (160) taxonomy was WRONG to
   class it as VERDICT; the class is renamed here and the two causes of its
   `nothing` are named in its header. In the engine the missing-status case
   never happens (`KnownD-known`), but the function does not know that.
     The shape chosen is the one this module already uses for exactly this
   situation (`sfM`/`sfM-go`, `sfD`/`sfD-go`): the DECISION is total and
   separate, the `-go` name keeps the shape the chain reads. The no-sides
   are proved, not assumed: at `inj₁ ( p , minp )` a hypothetical zero pair
   `q` is refuted because the record's OWN minimality field gives
   `keyN p ≤ keyN q ≡ 0` against the `no` of the computed test — the same
   discharge `zeroMin-go-yes` performs by hand in its `no` arm, and now it
   is a branch of a decision rather than only a lemma; at `inj₂` the
   status's own `¬ NRP`/`¬ DNP` refutes the candidate pair directly.
     CONSEQUENCES. The `Bool` polarity machinery in the test layer
   (`zeroMin-go-yes`, `zeroMin-go-no`, `zeroMin-go-no-2`,
   `zeroMin-go-witness`) is now the READ-OUT of a decision, which is what
   its own headers always claimed it was measuring; no reading is
   re-pointed, because the wrapper is definitionally the decision, so
   `g111-z` (`zeroMin-go g93-ksD ≡ nothing`) and the `g7x-*-no` family pin
   the `no` side of `zeroMin?` as they stood. The pre-(160) spellings
   `zeroMin?`/`zeroDMin?` return, now attached to the total decisions; the
   wrappers keep `-go` because `Maybe` is the shape the engine observes.
     THE LESSON for the last two candidates (`mult-go`, `coins-go`,
   `Semilinear` §8): check the ARGUMENTS before the result. A decision is
   total only if what it is handed is; a `Maybe`-threaded chain argument
   means SPLIT, not retype.
     VERIFIED: `SumCompose` (7814), `SumDriver`, the three test modules and
   the full chain type-check.

   (165) RETYPING, second unit: the pair-level length test.
   `LP-fit-go : ( l ) ( u v : U l ) → Maybe ( |u₁| ≤ |v₁| )` becomes
   `LP-fit? : ( l ) ( u v : U l ) → ( |u₁| ≤ |v₁| ) ⊎ ( |v₁| < |u₁| )`.
   It runs `tri` — the trichotomy `a < b ⊎ a ≡ b ⊎ b < a` — so it never
   fails to answer, and its last clause literally read `inj₂ (inj₂ _) =
   nothing`: the third case of the trichotomy, discarded.
     THIS ONE IS NOT A `Dec`, and that is the point of doing them one at a
   time. (164) wanted `Dec` because there the negative side WAS the whole
   statement (`¬ DGP r`, proved from `¬ DNP r`). Here the informative
   answer is the STRICT fact `|v₁| < |u₁|`: wrapped in `¬ (|u₁| ≤ |v₁|)`
   it stops saying anything, while as a summand it is exactly a
   `LongPair l` once you pair it with the record's own `¬d`. So the shape
   is the verdict sum the rule already allows (`KGap`/`KLong`,
   `minDiff⊎?`), and the question per function is not "turn the `Maybe`
   into a `Dec`" but "is the negative case a PROPOSITION or a STRICT
   FACT". The name returns to the pre-(160) `LP-fit?`; its header now
   also says what it is NOT — the pair-level test, not `residLP-fit?`,
   the fit-record decider of §6.3 that (160) had to shield from the
   substring sweep.
     CONSUMERS, types unchanged, clauses adapted: `residLP-●-go` (its
   unbounded clause now matches `inj₂ gt`) and `residLP-yes` (its last
   argument carries the sum: `(inj₁ le)` builds the witness, `(inj₂ gt)`
   answers `nothing`).
     WHAT THE PROOF IN SCOPE DOES AND DOES NOT BUY. §6 "THE STALL, READ"
   says every `nothing` out of the exact dual test is a pair of shape
   |v₁| < |u₁|; since (165) that shape is delivered as a value, and with
   the record's `¬d` it IS a `LongPair l` — the residual's own first
   disjunct. The stall itself stays: the record sees only its MINIMAL
   pair, and producing a DIFFERENT pair of `l` is a different question
   (the star-free answer is `residLP-fit?`, which the engine runs).
   `residLP-●-go-ok` still re-runs `tri` inside its with-block, as that
   proof shape requires; it was not rewritten.
     NO READING CHANGES: the two branches were already exercised
   end-to-end — `SumTests` §7 (31) forces six declines (each one an `inj₂`
   case) and publishes six records (each an `inj₁` case). Adding pair-level
   readings would re-measure the same mechanism, so none were added.
     THE MinGap §6 TAXONOMY NOW HAS AN EMPTY VERDICT CLASS: both of its
   members are retyped (`dgpSF?` 164, `LP-fit?` 165). Candidates left in
   the other modules: `zeroMin-go`, `zeroDMin-go` (`SumCompose` §4),
   `mult-go`, `coins-go` (`Semilinear` §8) — for each of them the first
   question is the shape, not the rename.
     VERIFIED: `MinGap` (2875), `SumCompose`, `SumDriver`, the three test
   modules and the full chain type-check.

   (164) RETYPING, first unit: `dgp-go` → `dgpSF? : ( r : RE ) →
   ( sf : StarFree r ) → Dec ( DGP r )`. This is the type change the (160)
   note deferred, not a rename: the function's `nothing` was never a stall.
   `dgpSR` is the COMPLETE enumeration of `allPairs (allTrees r sf)`, and
   its `none` branch arrives with the evidence `noq` that no listed pair
   passes `DNPP` — the header of `dgpSR` already said that evidence IS
   `¬ DNP r`. So `Maybe (DGP r)` threw away a PROOF the caller could have
   read, and the MGP-side twin `mgpSF?` (142) had the `Dec` shape all
   along: this unit closes that asymmetry, one function at a time.
     The no-side is one line because `¬dnp` already existed (MinGap §7):
   `no ( λ { ( q , _ ) → ¬dnp r sf noq q } )` — the pair inside ANY
   `DGP r` record is listed, so `noq` refutes it. `¬dnp` was MOVED up to
   sit under `dgpSR` (Agda needs it before its user); no other code
   moved, and `dgpSR` itself is unchanged — `dgpZ-★` and SumCompose's
   `sfD` still read the SR value directly.
     The verdict shape is the one SumCompose already composes with:
   `KLong r = DGP r ⊎ ¬ DNP r` (§1). MinGap sits BELOW that name, so the
   header now says the two are the same verdict and `KLong`'s header
   points down at `dgpSF?`. The `?` spelling returns: (160) renamed
   `dgp?` → `dgp-go` while the result was a `Maybe`, and `dgpSF?` mirrors
   `mgpSF?` — the `SF` marks the SUPPLIED star-free evidence, which is
   what makes the `Dec` possible at all.
     WHAT DID NOT CHANGE, and why that is honest: `lp-●-go` still answers
   `nothing` on the `no` side. A proved `¬ DNP l` is not a refutation of a
   `LongPair ( l ● s )` — that leg BUILDS a witness from a DNP pair — so
   the chain keeps its `-go` name and its header now states which side it
   can read. `dgpZ-go`/`dgpZ-★` also stay `Maybe` (domain declines at
   non-star nodes, §6 taxonomy).
     READINGS, the twin of the (142) set: `test.SumBattery` `dgpSF-no-b2b`
   (`b2b` has ONE tree, so no DNP pair exists: the NO is the enumeration's
   own verdict), `dgpSF-yes-Xl`, and the record it yields, `dgp-Xl` with
   `dgp-Xl-gap` pinning the winner's long-gap at 0 — the FLIP of the
   ordered cross pair that `mgp-Xl-gap` reads in the other orientation.
   Both branches of the decision are now pinned by evaluation.
     STILL in the VERDICT class of the (160) taxonomy, awaiting the same
   treatment: `LP-fit-go` (runs `tri`), `zeroMin-go`, `zeroDMin-go`,
   `mult-go`, `coins-go`.
     VERIFIED: `MinGap`, `SumCompose`, `SumDriver`, `test/SumBattery`
   (4045) and the full chain type-check.

   (163) The pointer audit (158) promised, as its own unit. Every
   `Used by:`/`Cited by:` header in the package is parsed, each name it
   lists is resolved against the live definitions (a name resolves if a
   signature, `record`, `data`, `field` or `open ... using` clause in a
   non-archive module defines it), and every name that resolves NOWHERE is
   repointed to code that actually reads the definition. Method: the same
   three-pass check as (139), widened to all modules and to the
   continuation lines of a header; run against the pre-edit tree it found
   15 unresolved names — the nine of (158) plus `md-rb?`, `Pair₂?`,
   `sp-●-full`, `lp-●-full`, `minDiff-rb?`, `short-★-bounded`,
   `long-★-bounded`, `hb-mon-∪ᵖ`, `shrink-at-∪ᵖ`, `sp-lp≡`,
   `dist-ub-∪ⁿ` and the `amb-cat3*` pair, most of them cited more than
   once (50 sites). READING THE HISTORY for each one, `git log -S"NAME"`,
   shows that all but two were removed by the (133) split (5ee84bb) or the
   (134) dead-chain deletions (6148ae3), and none of those is a live
   definition under another spelling. The two exceptions were NEVER
   DEFINED: `iso-bb` and `mix-∪` exist in the history only inside the
   `Used by:` comments that cite them (headers added by a454184 and
   17cc491) — those two have been wrong since the day they were written.
   Either way the fix is DOCUMENTATION, not a re-search: each
   header now names its real readers (`minDiff⊎-lb?`/`-rb?` and `MinD` for
   the `WindowDecide` bridges; `md-lower`/`md-cand`/`mgp-3f` and
   `minDiff-ub-go` for the min-diff scan; `●-goM`, `KnownM-go`,
   `KnownD-go`, `sp-●-resid-go`, `lp-●-go` for the MinGap probes;
   `sp-lp`/`cat-desc`/`below-go`/`minDiff-ub-go` for `≤-pred′`;
   `win-lb?`/`win-rb?` and the `KnownM-go` dispatch for `MaxLen`), and a
   header whose dead name carried a RESULT keeps that result as dated text
   with the deletion number beside it (`sp-●-full`/`lp-●-full`: the
   completeness claims stand, the probes are gone, the live route is
   `mgpSF?`/`mgpZ-go` and `residLP-●-go`). Two claims I could NOT confirm
   and did not invent a successor for: `iso-bb` in `Iso` resolves nowhere
   in the current file OR in git history, so `pos-long-wins`'s header now
   says so instead of pointing. `mix-∪` was never a definition either: the
   live chain is `mix-union-go` → `mix-side` → `mix2`, and `mix2` does
   read `bnd-side`, so that header now names it; what IS dead code is the
   `Maybe`-side wrapper `bnd-go`, which has no caller — its header says so
   rather than claiming a reader.
   After this pass, re-running the audit leaves no unresolved name: the
   only matches are two English words (`chain`, `lines`) split out of
   prose inside the §8 log, which is a limitation of the scanner, not a
   pointer. All 56 successor names written into these headers were checked
   back against the live definitions.
     VERIFIED: `WindowDecide`, `MinGap`, `Semilinear`, `StarBound`,
   `StarFreeDecide`, `Iso`, `SumCompose`, `SumDriver`, `test/SumBattery`
   and the full chain type-check.

   (162) The last two, in the measurement layer (stage 6 of (156)):
   `test/SumBattery` `per?` → `per-go` and `minNrp?` → `minNrp-go` —
   55 sites (`SumBattery` 20, `SumTests` 31), plus the references in this
   module (3, live text), `SumCompose` (2) and `Descend` (1). Same class
   as (159): both return `Maybe` of a RECORD, so `nothing` is "the search
   exhibited nothing", never a refutation. `minNrp-go` is the fuel probe
   the (150) note declined to delete: it is a TEST-ONLY probe, kept by
   the §7 batteries, and the engine never had one.
     AFTER THIS, THE RULE HOLDS ACROSS THE PACKAGE: a scan of every
   signature whose RESULT is `Maybe` finds no `?`-named function at all,
   and every `-go` name resolves to a chain, a search, or a certificate
   finder. The exceptions a reader should expect are the deliberate ones:
   Bool probes (`zm?`, `dec-yes?`, the `r3x-*`/`g6x-*` measurement bits)
   and the `Dec`-valued parameters of the total searches (`minDiff⊎?`'s
   binder) keep `?`; `test/StatusArchive.md` and the §8 entries above keep
   the old spellings as dated records.
     VERIFIED: `test/SumBattery` (4025), `test/SumTests`, `SumCompose`,
   `SumDriver` (6874), `SumRow`, `IsoCheck` all type-check.

   (161) The semilinear certificates take `-go` (stage 5b of (156)).
   `Semilinear`: `spine-of?` → `spine-of-go`, `handle?` → `handle-go`,
   `mult?` → `mult-go`, `coins?` → `coins-go`, `Dist?` → `Dist-go`,
   `cat-zero-pmp?` → `cat-zero-pmp-go` — 217 sites (`Semilinear` 86, the
   test batteries 84, this module 32 in the live text, `SumCompose` 10,
   `MinGap` 2, `IsoDecProbe` 3). No substring hazard this time: no
   identifier embeds any of the six tokens, and no new name collided —
   checked before the sweep, as in (160).
     SAME TAXONOMY AS (160), and two more `Dec`-shaped cases: `mult-go`
   and `coins-go` are COMPLETE by their own arguments (the scan of
   `k = p₂ … 0` decides, minimal-`k` reduction; the residual test is
   exact), so their `nothing` IS the no-solution verdict — add them to
   the retyping list of (160) (`Dec (Σ k , p · k ≡ g)`,
   `Dec (Σ k l , p₁·k + p₂·l ≡ g)`). `spine-of-go`/`handle-go` decline
   at a `sdd-cat`, which has no single spine view by construction, and
   `cat-zero-pmp-go` at a BOUNDED descriptor, where the (62) decision is
   trusted: those are shape/domain declines. `Dist-go` is the honest
   DON'T-KNOW — its header already says a pair that changes BOTH
   components is not reached, so `nothing` is not a NO.
     VERIFIED: `Semilinear` (5855), `MinGap`, `SumCompose`, `SumDriver`
   (6852), `SumRow`, `IsoCheck` and the three test modules type-check.

   (160) The certificate searchers take `-go` (stage 5a of (156)).
   `MinGap`: `mgpZ?` → `mgpZ-go`, `dgpZ?` → `dgpZ-go`, `dgp?` →
   `dgp-go`, `flatVal?` → `flatVal-go`, `LP-fit?` → `LP-fit-go`.
   `SumCompose`: `zeroMin?` → `zeroMin-go`, `zeroDMin?` →
   `zeroDMin-go`, `CT?` → `CT-go`, `bnd?` → `bnd-go`, `mix-union?` →
   `mix-union-go`, `●-min-pair-∪?` → `●-min-pair-∪-go`. 518 sites across
   `MinGap` (59), `SumCompose` (87), this module (128, live region),
   `SumRow`, `IsoCheck`, the three test modules (237).
     THE SUBSTRING HAZARDS, found by scanning for identifiers that CONTAIN
   these tokens before renaming: `residLP-fit?` ENDS in `LP-fit?` but
   returns a plain `Dec` (it is the total closer of (157)) — protected, so
   it keeps `?`; `g69-bnd?`/`g82-bnd?` in the test batteries END in
   `bnd?` but scrutinee on `bounds`, not on the bound certificate — also
   protected. A blind replace would have changed both.
     WHAT THE DOCUMENTATION FOUND, and it is not a naming matter. Reading
   the headers to write the family notes (now at `MinGap` §6 and
   `SumCompose` §4) forced the question "what does THIS `nothing` report",
   and the answer falls into three classes:
       DOMAIN        `mgpZ-go`/`dgpZ-go` are node tests: `nothing` at a
                     non-star means "not my node".
       CONSERVATIVE  `flatVal-go` (disagreeing OR unknown factors),
                     `bnd-go` (unpublished side, PUMP, `⊎`/`⊕` sides),
                     `mix-union-go`, `●-min-pair-∪-go` (only the flat
                     and one-nested mixed shapes) — `nothing` is NOT a
                     refutation.
       VERDICT       `dgp-go` at a SUPPLIED star-free evidence searches a
                     COMPLETE list ("none IS the no-verdict"), `LP-fit-go`
                     runs `tri`, and `zeroMin-go`/`zeroDMin-go` test a
                     COMPUTED key on a PUBLISHED status: their `nothing`
--                   IS the negative case. Four of the eleven renamed here
--                   are therefore `Dec`-shaped in disguise, and the rule
--                   of (156) is not satisfied by renaming them — they
--                   should be RETYPED (`Dec (DGP r)`, `Dec (|u| ≤ |v|)`,
--                   `Dec (Σ q , keyN q ≡ 0)`). That is its own unit: the
--                   pattern clauses and the §7 `*-is` measurements that
--                   read `nothing`/`just` move with it. `CT-go`'s
--                   negative is already DECIDED elsewhere — `sf?` says
--                   star-free — so a retyped `CT` need not carry it.
     VERIFIED: `MinGap` (2836), `SumCompose` (7763), `SumDriver` (6811),
   `SumRow`, `IsoCheck` and the three test modules all type-check.

   (159) The witness searchers take `-go` (stage 4 of (156)). In
   `Descend`: `nrp-●?` → `nrp-●-go`, `nrp?` → `nrp-go`, `dnp-●?` →
   `dnp-●-go`, `dnp-★?` → `dnp-★-go`, `dnp?` → `dnp-go`, `sp?` →
   `sp-go`, `lp?` → `lp-go`, `find-witness?` → `find-witness-go`;
   renamed through `StarBound` (7), `MinGap` (11), `SumCompose` (12),
   `IsoCheck`, `test/` (15) and this module (56 sites in the live text).
   The family note at the head of `Descend` §6 says why the suffix is
   `-go` and NOT `?`: these return `Maybe` of a RECORD, so `nothing`
   means "this search cannot EXHIBIT a witness here", which is a
   different statement from the one a `Dec` refutation makes: `nrp-go r ≡
   nothing` is NOT a proof that `NRP r` fails, and whether the record can
   hold at a shape the search leaves unexhibited is the OPEN question
   recorded at `Descend` §6 (the `a2 ● mb2` residuals, `IsoCheck` §5
   item 3). Naming it `?` would claim a decision the module does not have.
   KEPT AT `?` in the same file:
   `rp?`, `crossShort?`, and in `Descend` §7 the Dec-shaped bits — they
   answer the question, they do not search for a witness.
     WHY THIS IS NOT A RETYPING: a total `Dec (NRP r)` exists (`StarBound`
   §5 totality for `+`/`★`/ε, `Descend` `rp?` for the related-pair test),
   but the record these searches carry is the WITNESS the engines consume
   (`sp-★-←nrp`, the `●` residual legs), and at `●` the witness search is
   partial for a REASON the header records — no related left pair and a
   bounded right. Making it total would either throw the witness away or
   re-derive it by search at every call. The decision layer already has
   its total route: the refutations close the `nothing` branch before a
   value is read (`KnownD-known`, `sp-●-resid-go-known`).
     VERIFIED: `Descend` (1244), `StarBound`, `MinGap`, `SumCompose`,
   `SumDriver` (6781), `SumRow`, `IsoCheck` and the three test modules
   all type-check.

   (158) The window family takes `-go`; and one DEAD pointer is found
   (stage 3 of (156)). Renamed in `Semilinear` §8: `WindowS?` →
   `WindowS-go`, `WindowSide?` → `WindowSide-go`, `below?` → `below-go`,
   `minDiff-ub?` → `minDiff-ub-go`, with their totality companions
   (`WindowS-go-just`, `WindowSide-go-just`, `below-go-just`,
   `minDiff-ub-go-just`) and the `Maybe`-valued BINDER `w?` → `w-go`
   they pass around. Kept at `?`, because their result is a VERDICT SUM:
   `WindowDecide` `minDiff⊎?`, `minDiff⊎-lb?`, `minDiff⊎-rb?`
   (`MinD … ⊎ ¬…`) — and the `Dec`-valued binder `minDiff⊎?` takes keeps
   its `?` for the same reason. THE RULE IS APPLIED TO THE RESULT TYPE:
   a `Maybe` in an ARGUMENT says nothing about the caller, and a
   `Maybe`-typed binder is `-go`-named like a function. `below-go`'s
   header now says what its `nothing` is: an answer missing at some
   queried `k`, a property of the oracle it is handed, not of `Window`.
     AMENDMENT TO (157): the D-side twin of `sp-●-go` is `lp-●-resid?`,
   not `lp-●-go` (the latter is the helper that takes the record as an
   argument and was named that way in (143)). The pair is now
   `sp-●-resid-go`/`lp-●-resid-go`, and the twin's header distinguishes
   it from `lp-●-go`, which is what tries `residLP-●-go` and then
   `residLP-fit?`.
     DEAD POINTER, found by the user reading `Semilinear`: six places
   claimed `Used by: Window-dec`. That function existed (0a62487) as
   `Window-dec : ( r₁ r₂ : RE ) → ( k : ℕ ) → Maybe ( Dec (Window r₁ r₂ k) )`
   and was REMOVED by (133) (5ee84bb), which pushed the side computation
   out to the caller: `WindowSide-go` takes the two sides as ARGUMENTS.
   All six mentions repointed (the §0 map, the §8 summary, `Sem-side`,
   `WindowS-go`, `win→`), and `Sem-side`'s `Used by:` now names the code
   that actually reads it (`●-min-pair`, `●-min-★spine`, `●-goM-★`,
   `●-pad-sem`, `nest∪ʳ` in `SumCompose`; `sfSide-bdd`, the `noSide-*`
   family, `Dich-pf` in `SumDriver`; `lb-minVal` here). NOTE: (139)
   machine-checked the `Used by:` pointers of THIS module only, and the
   same audit over the other modules finds nine more names that resolve
   nowhere (`check-Iso?`, `md-lb?`, `minDiff-lb?`, `minDiff?`,
   `mgpAny?`, `mix-∪`, `dist-ub-∪ⁿ`, `iso-bb`, `amb-cat3`) — a
   documentation defect of the same kind, listed here so it can be
   checked and repointed as its own unit.
     VERIFIED: `Semilinear` (5839), `SumCompose`, `SumDriver` (6742),
   `SumRow`, `IsoCheck` and the three test modules all type-check.

   (157) The residual probes follow the same rule (stage 2 of (156)).
   `sp-●-resid?` → `sp-●-go`, named after its D-side twin `lp-●-go`,
   which already carried the suffix from (143); `residLP-●?` →
   `residLP-●-go` (and its lemma `residLP-●-go-ok`). Renamed through
   `MinGap` (30 sites), `SumCompose`, `IsoCheck` (17), the three test
   modules. NOT renamed: `resid-●?` and `residLP-fit?` — both return a
   plain `Dec`, so the `?` is honest; `lp-●-go` needed nothing. The two
   headers say WHY the shape is what it is: `sp-●-go`'s `Maybe` reports
   "the left's `KnownM-go` declined", a position `sp-●-go-known` proves
   unreachable; `residLP-●-go`'s `Maybe` is a REAL gap — it sees only
   the minimal pair — which is why the total closer next to it keeps `?`.
   Two stale name references in `MinGap` §6.4 (`sp-●-goM`, `lp-●-dgp`,
   the (141)-era names for these probes) were repointed at the current
   ones; `test/StatusArchive.md` and the entries above keep the old names
   as dated records.
     INVENTORY FOR THE REMAINING STAGES, classified by the RESULT type
   (a `Maybe` sitting in an ARGUMENT does not make a probe partial):
   stage 3, `Maybe (Dec …)` / `Maybe (verdict sum)` — `WindowS?` and
   `WindowSide?` (Semilinear §8), `minDiff-ub?` (Semilinear §8, its
   result is `Maybe (MinD … ⊎ ¬…)`) and the `w?` binder it takes;
   stage 4, the pair records in `Descend` — `nrp-●?` `nrp?` `dnp-●?`
   `dnp-★?` `dnp?` `sp?` `lp?` `find-witness?`; stage 5, the
   certificates — `MinGap`: `mgpZ?` `dgp?` `dgpZ?` `flatVal?` `LP-fit?`;
   `Semilinear`: `spine-of?` `mult?` `coins?` `handle?` `Dist?`
   `cat-zero-pmp?`; `SumCompose`: `zeroMin?` `zeroDMin?` `CT?` `bnd?`
   `mix-union?` `●-min-pair-∪?`; stage 6, test-only: `per?` `minNrp?`.
   Correctly `?` and left alone: `resid-●?`, `residLP-fit?`, `below?`,
   `dec-yes?`/`dec-no?`/`zm?` (Bool), and every `Dec`-valued probe.
     VERIFIED: `MinGap` (2818), `SumCompose`, `SumDriver`, `SumRow`,
   `IsoCheck` and the three test modules all type-check.

   (156) WHY THE DISPATCHES ARE `-go` AND THE ORACLES ARE `?` (names
   and documentation; ZERO rules or types changed). The repository
   convention is now explicit: a `?` suffix marks a DECIDABLE result —
   `Dec`, or a sum of verdicts — and NEVER `Maybe`; a rule chain that
   may stop carries the house `-go` suffix. Applied: `SumCompose`
   `KnownM?`/`KnownD?` → `KnownM-go`/`KnownD-go` (results
   `Maybe ( KGap r )`/`Maybe ( KLong r )`), and `IsoCheck`
   `knownM`/`knownD` → `knownM?`/`knownD?` (results `KGap r`/`KLong r`,
   verdict sums with no `Maybe`). Renamed mechanically through `MinGap`,
   `Semilinear`, `SumRow` and the test modules (139/363/4 tokens).
     WHY THE DISPATCH KEEPS `Maybe` INSTEAD OF RETURNING A `Dec`: three
   measured reasons, not taste. (a) Its `Maybe` is the OBSERVABLE shape
   of the rule chain — §7 EVALUATES it: `r32-goM✗?` is "this `with`-
   level returned `nothing`", `r33-digits-is`/`r34-resid?` attribute a
   verdict to the arm that fires FIRST; a `Dec` cannot answer "WHERE did
   it stall". (b) The LEVEL STRUCTURE is load-bearing: `KnownD-known` is
   a literal copy of its dispatch (one with-level per level),
   `KnownM-known-sf`/`+-row`/`●-known` and the `KnownM-go-★rel` family
   mirror the same levels, and (142) MEASURED the cost of adding one —
   routing `mgpZ?` through `mgp★` left `zeroMin?`'s scrutinee
   unmatchable (`UnequalTerms`), and that merge was REJECTED. (c) The
   M-side totality needs a row, and `Row★-core-all` lives in `SumRow`,
   DOWNSTREAM: a total `Dec (MGP r)` cannot live where `KnownM-go` lives
   (the (142) note in `MinGap` says so outright). The merge the naming
   rule asks for therefore already exists where the capstone CAN be
   instantiated — `IsoCheck` `knownM?` = `from-just` + the refutation —
   and `dec-Iso` reads only that.
     NOT renamed: `KnownD-known`, `KnownM-known`, `KnownM-known-sf`,
   `★-knownM`, `●-known`, `+-known` — they PROVE facts, they decide
   nothing, so a `?` on them would lie. The entries above keep the old
   names as dated records.
     VERIFIED: `SumCompose` (7742 lines), `SumDriver`, `SumRow`,
   `IsoCheck` and the three test modules all type-check.

   (124) THE HEADLINE AS A DECISION PROCEDURE (`RelPos→RP`/
   `shape-class`/`RowCover?`/`Row★-core-all`/`dec-Iso`,
   `SumTests` §7 (124)): the residual `Row★-core` closes AS A
   CLASS. The two shape predicates are COMPLEMENTARY and
   decidable in ONE structural pass — `rp?` is COMPLETE (a `+`
   and a `★` always carry the canonical pair, a `●` exactly when
   a side does), so at a `★` the body's verdict IS the `RelPos`
   star case, at `+`/`●` the leg classes re-inject into the
   sums, and the only unlisted combination (pair-free star body
   but `RelPos` recursion) is impossible because `RelPos r → RP
   r` — a related-body star at ANY position is a related body
   pair at or above it (`RelPos→RP`, the star/`+` clauses by the
   canonical pairs, the `●` clause by `rp-●ˡ`/`rp-●ʳ`).
   `RowCover?` is total by that dichotomy, `Row★-core-all` is
   the capstone run at the computed cover, `●-row★-reduce`
   supplies the oracle's ONE hypothesis (`KnownM-known-sf`,
   `dec-Short?-known`, `dec-Iso?-known`, and through the sub-decisions
   `dec-Short`/`dec-Long`, all consume it), and
   `dec-Iso : ( r ) → Dec (Iso r)` combines the two total Dec legs
   `dec-Short`/`dec-Long` — each one `dec-Short?`/`dec-Long?` with
   the decline refuted by the dispatch — so the headline itself never
   sees a `nothing`.
   The (103)/(118) open list is CLOSED: no shape remains that
   the dispatch cannot route. TOOLCHAIN: nothing new — plain
   structural recursion with sibling `with` groups; the
   extraction binds the equation via `with dec-Iso? r in d`.
   INSTANCES: derived-free nodes YES, the (31) class node YES,
   the (119) node NO — its `¬ Iso` verdict, hand-built there,
   is here COMPUTED (`g124-*`). COST: 3 dispatch functions +
   1 headline theorem, 4 battery terms.
   (125) THE DECISION SWEEP (`SumTests` §7 (125)): `dec-Iso`
   ANSWERS at every node of the three open-item batteries — 52
   nodes, ALL of them once don't-know territory — and at the
   bare-`+` nodes of (119)/(121)/(123). The verdicts are
   recorded as PICTURES (bit = `Iso` YES, the `r32-mask`
   idiom): r32 = 128 (N08, `( d2 ● f ) ● f★ `, the family's
   ONLY YES), r33 = 0, r34 = 0, the bare-`+` nodes = 0. Each
   `refl` forces all 57 `dec-Iso` calls to concrete `yes`/`no`
   values — the dispatch never reaches the absurd branch on
   measured input — and the (119) bit re-agrees with
   `g124-rC`/`g119-¬iso`. COST: 4 picture functions + 4 refls,
   no new lemmas.
   (127) REORGANIZATION — THE DEC LAYER BECOMES A MODULE. NO
   statement changes, only locations: the three tests
   (`dec-Short?`/`dec-Long?`/`dec-Iso?`), the bridge
   (`sp-●-resid?-known`, `dec-Short?+-ok`, `dec-Short?●-ok`,
   `dec-Short?★-ok`, `dec-Short?-known`, `dec-Short?-sf`,
   `lp-●-go-¬LP`, `lp-●-resid?-¬LP`, `dec-Long?+-ok`,
   `dec-Long?●-total`, `minDnp?-rec`, `dec-Long?★-ok`,
   `dec-Long?-total`, `dec-Iso?-known`, `dec-Iso?-sf`) and the
   extraction `dec-Iso` move from §6.5 to the module
   `cgp.robust.greedyposix.IsoCheck`, which imports this file. The `Iso`
   predicate moves from the old re-export module into `IsoCheck`,
   next to `ShortPair`/`LongPair` (that module re-exports it, so
   `Robust` is untouched). The (119)-(125) verdict probes move from
   `SumTests` §7 to `cgp.robust.greedyposix.test.IsoDecProbe`, which
   imports `SumTests` for the shared inputs; the §7 (1)-(16)/(30)/
   (31) checks that merely READ the decision stay with the oracle
   probes they are interleaved with. `StarFreeDecide` reads the
   predicate from `IsoCheck` directly — with the new `Iso →
   SumDriver → StarFreeDecide` edge the old import would close a
   cycle. CAUGHT IN THE GATE: the assembled `Iso.lagda.md` first
   carried a stray fence that left every moved definition OUTSIDE
   the checked region — the module then type-checked VACUOUSLY and
   exported nothing; the chain's `ModuleDoesntExport` warning caught
   it. Fence parity is checked by the gate, not by trust. COST:
   pure moves + pointers, no new lemmas.
   (128) IMPORT HYGIENE (`Iso.lagda.md`). The module no longer takes
   its scope wholesale: `SumCompose` — the base `SumDriver` re-exports
   PUBLICLY, and that re-export is what the (127) assembly had been
   leaning on for `KnownM?`/`KnownD?`/`KGap` — is imported DIRECTLY,
   and the `SumDriver` import now lists exactly the 20 names the
   decision layer consumes: the totality theorems `KnownD-known`/
   `KnownM?-sf`/`KnownM-known-sf`, the row triple `●-Row★`/
   `Row★-core-all`/`●-row★-reduce`, the residual tests and
   mutual-recursion witnesses `sp-*`/`lp-*`, `lp-●-go`, `minDnp?`,
   `just≢nothing`, `¬<-refl-ℕ` and the certificates `ᵍ→ᵖ`/`ᵖ→ᵍ`.
   The engine opens copied from the §6.5 header are narrowed to the
   names the body uses; `WindowDecide`/`LenSearch`/`Semilinear` were
   not used AT ALL and their imports deleted. NOTE for the next
   assembly: a name-based scope scan with an ASCII-only letter filter
   is BLIND to `ᵍ→ᵖ`/`ᵖ→ᵍ` — the gate caught it. COST: header only,
   no proof term touched.
   (131) TEST SUBFOLDER. `SumTests` and `IsoDecProbe` move to
   `cgp/robust/greedyposix/test/` (git mv; module names and the
   `IsoDecProbe → SumTests` edge updated; the §N references in the
   audit log still resolve — section numbers unchanged). The chain
   gate now points at the new paths. The purpose is the NEXT step:
   separating what the DECISION actually needs (this file, the
   engine, `Iso`) from the measurement surface that merely reads it.
   Verified: CHAIN-OK.
   (132) THE MEASUREMENT SURFACE MOVED OUT. How big is the proof of
   the DECISION, really? A reachability scan on this file's OWN
   definitions (block extraction by COLUMN-0 signatures — clause
   lines belong to their definition, `mutual` members attributed —
   edges = whole-token references, so the graph OVER-approximates
   and the split is SAFE in the direction that matters) with two
   root sets: the 20 names of the decision module (`Iso` at the time, `IsoCheck` since (135)) import, and the token sets
   of `test/SumTests`, `test/IsoDecProbe`, `SumRow`. Result: 214
   definitions = 132 in the DECISION's closure + 82 reachable ONLY
   from the tests. The 82 moved VERBATIM — with their doc-comments,
   in original order — to `cgp.robust.greedyposix.test.SumBattery`
   (one line left in place per cluster: 23 clusters), which gets
   `open SumDriver` for the engine and the base and a copy of this
   file's import block for the engines; the three test files gained
   `open SumBattery`. NO `mutual` member was in the moved set (the
   certificate construction is decision-side, as it must be); the
   move compiled FIRST TRY in both directions — this file lost
   nothing it still uses, and the moved code found every name it
   needs. THIS file: 10.4k → 8.2k lines. The decision chain
   (`SumCompose` → engines → this file → `IsoCheck`) now contains NO
   battery reading: no `KnownM?-★*`, no `Periodic`/`Dich*`/`ZeroGap`
   class, no `●-min-★rn-*` bridge narrative — those are `test/`.
   Verified: `SumDriver` exit 0, `SumBattery` exit 0, CHAIN-OK.
   COST: a pure move; no proof term touched.
   (133) THE SPLIT PUSHED UPSTREAM. The same scan on `SumCompose` +
   `Semilinear` TOGETHER (they reference each other; the DECISION
   roots are every non-test consumer — `Iso`, the engines, THIS
   file, and the two files' own `open ... using` fixtures — the
   measurement roots are `test/` + `SumRow`). Result: `SumCompose`
   177 definitions = 163 decision + 4 test-only + 10 reachable from
   NEITHER; `Semilinear` 418 = 240 decision + 65 test-only + 113
   neither. The 4 + 65 moved VERBATIM to `test/SumBattery` (a MOVE
   pointer per cluster); the neither-set was first FIXED-POINTED —
   dead-LOOKING chains still feed KEPT code (`cons≢[]` serves
   `★-forest`, `PumpCert`/`Sem-pump`/`min-of`/`pump-of` serve the
   bound machinery, and two of them serve `StarBound` and a
   RelatedWork file outright): 12 candidates promoted back, 10 +
   101 deleted. The battery's import header GREW to host the moved
   code: `open Semilinear` gained every name the moved code uses
   UNQUALIFIED — including data CONSTRUCTORS (`nil`, `cons`, the
   `AllP` `[]`/`_∷_`: a constructor is NOT imported with its type)
   — the shared `Data.Nat(.Properties)` lists were aligned with
   `Semilinear`'s (the moved code wants `_*_`, `_≤_` and the
   `*`-lemmas), and `[]`/`_∷_` are now in scope from BOTH `List`
   and `Semilinear`, disambiguated by expected type. Pitfalls
   recorded: (a) Agda interleaves signatures and clauses (`sig A;
   sig B; clause A`) and continues clauses with `...` — a block
   model that starts an item at EVERY column-0 line splits a unit
   from its clauses and breaks local binders (`bA₂` NotInScope, a
   MissingDefinitions for `★-zero-cases`); units move BLOCK BY
   BLOCK, whole. (b) A token scan can be SILENTLY EMPTY:
   preallocating the in-fence mask while appending fence lines
   misaligns it — 0 definitions found, every set empty, no error.
   (c) A token in the moved text may be a LOCAL (`where mc`) — do
   not import it; importing a SumDriver-defined name
   (`just≢nothing`, `keyN`, `mc`) instead CLASHES. Files:
   `SumCompose` 7838 → 7686, `Semilinear` 8008 → 5813 lines;
   `test/SumBattery` 2505 → 3969 is now the measurement surface of
   ALL THREE engines. Verified: `SumCompose` exit 0, `SumBattery`
   exit 0, CHAIN-OK. COST: a move + a deletion; no proof term
   touched.
   (134) THE ENGINE LAYER SCANNED. The same tool with SIX ENGINE
   files as targets — `MinGap`, `StarBound`, `Descend`, `LenSearch`,
   `StarFreeDecide`, `WindowDecide` (546 definitions) — decision
   roots EVERY other consumer (`SumCompose`, `Semilinear`, this
   file, `Iso`, the related-work reproductions), measurement roots
   `test/` + `SumRow`. THE MEASUREMENT HALF WAS ALREADY EMPTY —
   (132)/(133) had taken it: 9 test-only candidates, and every one
   a FALSE candidate — `is-yes`/`b2b★` are BARE-NAME CLASHES across
   `MinGap` and `LenSearch` (two different definitions, one name:
   verbatim moves into a single module are impossible), `A1` is a
   test-EXAMPLE regex whose bare name is a local binder in the
   battery, and `from-yes`/`len-replicate`/`nε-mb2`/`star-★-mb2`
   turn out to be imported by decision modules. The blind spot that
   hid those: the token scanner does NOT exclude `;`, so
   `using ( is-no; ... )`-lines never seed the closure — the
   boundary-REGEX scan of every file catches exactly those. THE
   HARVEST IS DEAD CODE: 193 definitions reachable from NEITHER
   side; the fixed-point promoted 23 back (feeders of kept code,
   including `using`-list lines and RelatedWork/`StarBound`
   users), 170 deleted: `MinGap` 63, `StarBound` 34, `Descend` 34,
   `LenSearch` 10, `StarFreeDecide` 11, `WindowDecide` 18. A pure
   deletion — nothing moved, `test/SumBattery` untouched. Files:
   `MinGap` 3019 → 2748, `StarBound` 1549 → 1372, `Descend` 1371 →
   1238, `LenSearch` 715 → 690, `StarFreeDecide` 546 → 518,
   `WindowDecide` 545 → 431 lines. Verified: all six engines exit
   0, CHAIN-OK. COST: deletion of unreferenced chains; no proof
   term touched.
   (135) PREDICATE/DECISION NAME SWAP. The naming now MIRRORS the
   `Robust`/`RobustCheck` pair: the module `Iso` holds the isonomy
   PREDICATE `Iso`, the pair witnesses `ShortPair`/`LongPair` and
   the meta-facts (former `IsoCheck` content, L1 of the module
   graph); the module `IsoCheck` hosts the DECISION — `dec-Short?`/
   `dec-Long?`/`dec-Iso?`, the bridge lemmas, `dec-Iso` (former
   `Iso` content) — and carries the `open Iso public` re-export.
   Files swapped with `git mv`; the full paths, import aliases
   (`as IsoCheck` ↔ `as Iso`), `open` lines, the chain-gate path
   and the prose pointers were swapped mechanically; the neutral
   `IsoMod` aliases in the two test files were left alone; NO
   definition name changed (`dec-Iso`, `NonIso*`, `iso→robust` all
   keep their names). No proof term touched; everything compiled
   green FIRST TRY. Verified: `Iso` exit 0, CHAIN-OK.

(136) CROSS-MODULE POINTER QUALIFICATION. A sweep of every `Used
   by:` comment in the folder found bare `§N` section pointers with
   no module named — after (135) the bare `§7` in the decision
   module's header comments could not be resolved at all (the file
   has no sections of its own). Every now-CROSS-module pointer names
   its module: `SumTests §7 (N)` for the battery items, `SumDriver
   §8` for the shape audit. Pointers to a section of the SAME file
   (MinGap §3 inside MinGap, §6.5/§8 inside `SumDriver`, §4 inside
   `WindowDecide`, §7 inside `SumTests`) were left BARE, which is
   unambiguous. One stale reading was corrected on the way: the
   `SumBattery` pointer to a "(122)" probe is the `IsoDecProbe`
   (122) probe, not a `SumTests` item. COMMENTS ONLY — no code
   moved, no proof term touched. Verified: `IsoCheck`/`SumDriver`/
   `SumBattery` exit 0, CHAIN-OK.

(139) USED-BY AUDIT, WHOLE FILE. Every `Used by:` block in this file
  (64) was checked against a machine scan: for each subject, the exact
  identifier is searched in the CODE text of every unit of the files
  that import this module (comments stripped, clause blocks attributed
  to their unit, mutual blocks included). Corrections: stale lists
  replaced by the real consumers — `¬<-refl-ℕ` (not `nl→dnp`),
  `sp-●-resid?`/`minDnp?` (`dec-Long?` does not read the ★-residual;
  the bridges `sp-●-resid?-known`/`dec-Short?●-ok`/`minDnp?-rec`/
  `dec-Long?★-ok` do), `dnp-●?-never*` (not `●-known`/`★-known`;
  only `dnp?-chain-●`), `not-flat→dnp-●` (only `not-flat→dnp`),
  `●-go-known` (not `KnownM-known-sf`; only `KnownM?-sf`),
  `minDiff-ub?-⊥` (only `+-ub-pub`), `Maybe-polarity`/`¬suc≤` (the
  (110)/(76) §-probes do not name them; `Dich-pf` and the row
  plumbing do), `sfM-go-nothing` (the TOTALITY-M class phrase
  replaced by the four named rows), `+-row` (the "(future) engine
  extension" is HERE now: `KnownM-known-sf`), `●-Row★` (the type is
  named by `●-row★-reduce`, not by `dec-Short`); real consumers ADDED
  to `der-≟` (`¬DNP→Uniq`), the `ᵍ→ᵖ`/`ᵖ→ᵍ` block (`dec-Iso`),
  `KnownD-known` (§7 (31) `lp31-D*` anchors), `ZeroGap` +
  `zeroMin?-yes` + `●-go-≢nothing` + `star-zeroPair-RP` +
  `zeroMin?-min` + `●-rn-★¬rp-core` + `●-rn-★pmp-core` +
  `●-row★-core-0ˡ-cls` (the (124) dispatch reads them:
  `RowCover`-class plumbing), `●-rn-go-never-●`, `sd-bdd-¬ub`,
  `¬rp-Side-bdd`, `noSide-ZeroGap`, `noSide-zeroPair`/`-zeroMin`
  (§7 (27) anchors), `NoRel★` (the shape-dispatch plumbing),
  `★-knownM`/`¬f≡t`/`just≢nothing` (the battery/probe class named);
  `Row★-core-free`/`●-row★-reduce-free` relabeled NOT YET OPENED —
  they name the open item's open strengthening, no definitions.
  Left alone (TRUE as written): the MOVED-machinery tombstones before
  the §7 (32)/(77)/(80)-(83) headers, the (78)/(79) block, and every
  §-reference the scan resolves through a test anchor. COMMENTS ONLY.
  Verified: CHAIN-OK.

(140) THE RESEARCH ARCHIVE MOVED TO `test/`. The pre-(100)
  status record — the unnumbered "Closed here" items, the numbered
  items (1)–(99), and the tail of that record (which sat after this
  entry's neighbours since the log was appended INSIDE it) — moved
  VERBATIM to `test/StatusArchive.md`: a plain document in the
  measurement folder, NOT a module (nothing imports it; the chain
  gate and the (132)–(134) reachability model are UNCHANGED —
  reachability is over imports). KEPT: the module map (127) and the
  numbered log (100)–(139) — the record the code comments cite.
  ERA TAGS before (100), quoted in old comments and status prose,
  now resolve through the archive file. PROSE ONLY: no line inside a
  code fence was touched; the fence parity of this file is unchanged
  (five blocks). COST: 1429 lines out of §8, into the archive.
  Verified: CHAIN-OK.

(141) PAIR-CONSTRUCTOR NAMING UNIFIED. The two constructor families
  now MIRROR each other under ONE scheme: prefix `sp-`/`lp-`;
  `→` DECOMPOSES from the pair at a node, `←<source>` CONSTRUCTS it;
  source = `ˡ`/`ʳ` (lift from a factor), `×` (cross witness at `+`),
  `top` (the `TopShort●`/`TopLong●` residual witness at `●`),
  `nrp`/`dnp` (the record witness at `★`). Table (applied to both
  families mechanically, 208 sites): `ShortPair-+→`→`sp-+→`,
  `ShortPair-+←ˡ/←ʳ/←×`→`sp-+←ˡ/←ʳ/←×`, `sp-●-liftL/liftR`→
  `sp-●-←ˡ/←ʳ`, `TopShort-●→`→`sp-●-←top`, `sp-★-lift`→`sp-★-←ˡ`,
  `sp-★-nrp`→`sp-★-←nrp`; `LongPair-+→`→`lp-+→`,
  `LongPair-+←ˡ/←ʳ/←×`→`lp-+←ˡ/←ʳ/←×`, `lp-●-liftL/liftR`→
  `lp-●-←ˡ/←ʳ`, `TopLong-●→`→`lp-●-←top`, `lp-★-lift`→`lp-★-←ˡ`,
  `lp-★-dnp`→`lp-★-←dnp`. UNTOUCHED: the decision helpers
  (`sp-●-right`/`lp-●-right`, `lp-●-go`, the `*-resid?` tests, the
  `sp-no-*`/`lp-no-*` refuters) and the TYPES `TopShort●`/`TopLong●`;
  no type or proof term changed — IDENTIFIERS ONLY. The archive
  (`test/StatusArchive.md`) was renamed at the same pass so old
  citations stay greppable. Verified: CHAIN-OK.

(142) MIN-GAP WITHOUT `Maybe`: WHAT `MinGap` CAN AND CANNOT DECIDE.
  The stub `mgpZ?2 : ( l : RE ) → Dec ( MGP l )` is REPLACED by the
  two facts THIS module can carry. `mgp★`: at a STAR ROOT `MGP`
  ALWAYS EXISTS — `rp? m` decides the body, a derivation gives the
  gap-0 swap pair (`lift-swap`), a pair-free body the minLen pair
  (`lift-min`) — so no verdict and no `Maybe` is needed. `mgpSF?`: at
  a STAR-FREE regex `MGP` is DECIDED EXACTLY, through the new
  `srch→MGP` (a winner of the COMPLETE pair list IS the record:
  `allTrees∈` lists every tree, so list-minimality transports to
  minimality over all `NRP` pairs) and `¬nrp` (the `none` evidence IS
  `¬ NRP r`). A TOTAL `Dec ( MGP l )` CANNOT live here: at a
  `+`/`●` node with a star-containing child the minimum comes from
  COMPOSITION (`mgp-3f`/`mgp-noL`/`mgp-noR` and the `KnownM?`
  dispatch — `SumCompose`, which cannot import `MinGap`).
  `mgpZ?`/`dgpZ?` are UNCHANGED, and routing `mgpZ?`'s star arm
  through `mgp★` was TRIED and REJECTED: `KnownM?`'s star clause
  scrutinises `mgpZ? ( m * nε )`, and the `KnownM?-★rel` family of
  `test.SumBattery` mirrors that case tree ONE with-level at a time —
  the extra level leaves `●-goM`'s `zeroMin?` scrutinee unmatchable
  (`UnequalTerms` at the `just≢nothing e` clause). MEASURED, not
  assumed. BATTERY READINGS added to `test.SumBattery`:
  `mgpSF-no-b2b` (the NO at a unique regex is the enumeration's own
  verdict), `mgpSF-yes-Xl` + `mgp-Xl-gap` (the §5 demo, machine-
  checked: the winner of the COMPLETE search is the gap-0 cross pair
  the sampled search misses), `mgp★-minlen` (gap = minLen b2b = 2 at
  a pair-free body), `mgp★-swap0` (gap 0 at a body carrying an order
  pair). Consumer pointers to the long-deleted `mgp?` (three
  `Used by:` lines and the §7 status bullet) now name
  `mgpSF?`/`srch→MGP`/`mgpSR`; the §7 prose still NAMES `mgpAny?` as
  removed machinery (left alone). `MinGap` §7 records both facts.
  Verified: CHAIN-OK.

(143) THE SHORT LEG WITHOUT A `Maybe` LAYER: THE DRIVER INSTANCED.
  `●-Row★` has a THEOREM as its witness (`●-row★-reduce
  Row★-core-all`, the (124) dispatch), so the M-status driver is
  DEFINED, not postulated: `KnownM-known : ( r ) → ¬ ( KnownM? r ≡
  nothing )` — `KnownM-known-sf` at that row — and `knownM : ( r ) →
  KGap r` is the STATUS AS A VALUE (helper `from-just`: a value whose
  decline is refuted; the `nothing` branch IS the refutation, so no
  `Maybe` pattern survives). All in `cgp.robust.greedyposix.IsoCheck`,
  where the oracles are read. Two consumers: `dec-MGP : ( r ) → Dec (
  MGP r)` — the honest form of the `mgpZ?2` stub retired by (142): the
  status publishes the record (`inj₁`), `¬ NRP r` refutes it (`inj₂`) —
  and `dec-Short?2 : ( r ) → Dec ( ShortPair r )`, the draft the
  pre-refactor commit left commented out, NOW TYPE-CHECKED: the `★`
  clause reads the status instead of `KnownM?` (an `inj₁` record IS the
  fuel; an `inj₂` status REDUCES the node to its body — the normal
  form's own fuel clause), and the `●` clause's residual test is
  `sp-●-resid?` through `from-just` with `sp-●-resid?-known` as the
  refutation. NO `nothing` arm, NO `⊥-elim`: the same decision as
  `dec-Short`, CONSTRUCTED rather than absorbed — `dec-Short` itself
  is UNCHANGED. AGREEMENT IS MEASURED, not argued: `sp-bit` sums the
  polarity-equality bits, and over the 18 nodes of the §7 (32) battery
  (all former don't-know territory) the sum is 18; the (124) headline
  nodes are checked one by one, and `dec-MGP` reads NO at `b2b` and
  YES at `star-b2b` (`test.IsoDecProbe`). NOTE the STALE FORWARD
  REFERENCE fixed at `●-Row★`: the un-star-restricted driver it named
  as "§6, below" never existed HERE — the instance is the one above.
  Verified: CHAIN-OK.

(144) THE LONG LEG WITHOUT A `Maybe` LAYER — AND THE ONE HYPOTHESIS IT
  DOES NEED. `knownD : ( r ) → KLong r` is the D-status as a VALUE and
  needs NO row: `KnownD-known` closes every regex outright (the D chain
  is the single shared numeric chain, §3) — the asymmetry with the M
  side of (143) is a property of the two oracles, not of the write-up.
  `dec-Long?2 : ( r ) → Dec ( LongPair r )` then follows the shape of
  `dec-Short?2`, with ONE difference that the machine forced: the `★`
  clause reduces exactly as the short one (an `inj₁` D-record IS the
  fuel — `minDnp?` only ever serves `proj₁` of it — and an `inj₂ ¬dnp`
  status settles the node through the body), but `lp-●-resid?` DOES
  decline at a star-containing left whose minimal pair lacks the
  residual's shape (the (31) stall), and its refuter `lp-●-resid?-¬LP`
  asks for the LEFT CHILD'S OWN `no` witness. So the clause branches on
  the left child FIRST and reads the test through `from-just` under that
  `no ¬l` pattern — the same fact `dec-Long?●-total` reads off the
  clause, here used CONSTRUCTIVELY instead of to refute a decline. NO
  `nothing` arm, no `⊥-elim`; `dec-Long?`, `dec-Long?-total` and the
  absorbed `dec-Long` are UNCHANGED (their Used-by lines now name the
  probe readings that consume them). AGREEMENT MEASURED: `test
  .IsoDecProbe` sums the polarity-equality bits of `dec-Long?2` against
  `dec-Long` — 18/18 on the §7 (32) battery and 14/14 on (33), the
  family that produced the (31) don't-knows — plus the four (124)
  headline nodes one by one. With this, BOTH normal-form legs are
  available with no `Maybe` anywhere in their assembly.
  Verified: CHAIN-OK.

(145) THE `Maybe`-FED WRAPPERS RETIRED: `dec-Short`/`dec-Long` ARE
  GONE. The headline was rewired onto `dec-Short?2`/`dec-Long?2`, and
  the earlier wrappers — `dec-Short?`/`dec-Long?` with the decline
  refuted by `dec-Short?-known`/`dec-Long?-total` — became
  UNREFERENCED; they and their section headers are REMOVED from
  `IsoCheck`. Nothing else disappears: the partial tests (read by the
  bridge, the star-free case and §7), the bridge itself (`dec-Short?-
  known`, `dec-Long?-total`, `dec-Iso?-known`, kept as the gap STATED
  EXACTLY) and the two no-`Maybe` legs all stay. NO COVERAGE IS LOST —
  the agreement readings are RE-AIMED at the partial tests, which is the
  STRONGER measurement: `sp-pol (dec-X? r) (dec-X?2 r)` is 1 ONLY where
  the engine PUBLISHES a verdict of the SAME polarity (a don't-know
  scores 0), so `sp2-agree32 ≡ 18`, `lp2-agree32 ≡ 18`, `lp2-agree33 ≡
  14` now say BOTH things at once — the engine declines at NONE of those
  nodes and the constructed legs match it at ALL of them — while
  `sp2-answers32 ≡ 18`, `lp2-answers32 ≡ 18`, `lp2-answers33 ≡ 14`
  state the publication count on its own. THE MACHINE CORRECTED ONE
  MEASUREMENT on the way: comparing the constructed polarity against
  `is-just` (DOES THE TEST PUBLISH?) fails AT `ε` — `false ≢ true` —
  because publishing `no` is not being YES; `dec-yes?` is the right
  comparator at the (124) headline nodes. Live consumer lists are
  UPDATED for the removed names (`●-Row★`, `Row★-core`,
  `KnownM-known-sf`, `sp-●-resid?`, `minDnp?`, `KnownD-known`, the
  `Dich-pf`/`RowCover?` decision-chain notes): the row's live readers
  are the bridge AND the instantiated driver `KnownM-known`;
  `KnownD-known` feeds `knownD` and, through it, `dec-Long?2`.
  Historical §8 entries are left as the record they are.
  Verified: CHAIN-OK.

(146) THE RECORD TRIMMED TO WHAT THE CODE STILL IS. Two removals, each
  measured BEFORE cutting.
  THIS SECTION: entries (100)-(123) — the row theorem, its descriptor
  dichotomy, its capstone — and (129), (130), (137) are DELETED:
  873 lines out, 56 in (the rewrites above and below), NET −817.
  The first group's question is CLOSED BY
  A THEOREM (`Row★-core-all`) and every definition it named sits in this
  file with its own `Used by:` chain; the last three describe code that
  NO LONGER EXISTS — the commented-out dead blocks (129)/(130) and the
  `Maybe`-fed wrappers retired by (145). The records are in git; the
  numbers remain meaningful exactly where they were always used, as §7's
  own item numbers. SAFETY CHECK FIRST: a scan of every module for
  numbered §8 citations found ZERO (`Cited by:` lines name §7 items or
  say `§8 audit` generically), so deleting entries strands no pointer.
  `test.IsoDecProbe`: the ENGINE-layer families are removed (363 out,
  53 in, NET −310: the file 823 → 513) — the `g119-scan/chain/oracle`
  readings, the whole (120) residual survey, the (121) scan/chain/oracle
  readings, the (122) bridge-law and (123) free-chain refutations, and
  every `is-just (dec-Iso? …)` don't-know check. WHAT STAYS is the decision:
  the `g119-*` HAND-BUILT `¬ Iso` witnesses — the terms the COMPUTED
  verdict is checked against — the (124)/(125) `dec-Iso` verdicts and
  picture sweeps, and the (143)-(145) agreement readings, which keep the
  partial tests `dec-Short?`/`dec-Long?` as comparators. The regexes
  those probes feed on (`g119-lC/rC`, `g121-la/lcd/l8/l10`) stay; the
  KGap/RP witnesses that ONLY fed the deleted scans go with them, and
  the `using` lists are cut back from 344 to 174 names (14 blocks —
  what goes is the semilinear/min-gap/descent machinery the deleted
  engine probes consumed; the name test is a CONSERVATIVE substring
  test, so a few now-idle names stay). NO MEASUREMENT IS STRANDED: the
  engines those probes read are READ elsewhere — the §7 batteries of
  `SumTests` and `test.SumBattery` apply them as readings
  (`●-goM` 63/27, `●-min-★rn-go` 162/23, `KnownM?` 202/54), and the
  publication those nodes demonstrated is now a THEOREM
  (`Row★-core-all`).
  Verified: CHAIN-OK.

(147) THE STAR-FREE CASE OF THE DECISION IS REMOVED — SUBSUMED, NOT
  WRONG. `IsoCheck.dec-Short?-sf` and `IsoCheck.dec-Iso?-sf` (the
  statements "the short leg / the headline cannot decline at a STAR-FREE
  regex, with no hypothesis") are DELETED, and the two witnesses that
  applied them, `SumTests` §7 (30) `sf30-noDN-SP`/`sf30-noDN`, are
  RE-AIMED at the bridge: same type, now
  `dec-Short?-known (●-row★-reduce Row★-core-all) sf29-N` and
  `dec-Iso?-known (●-row★-reduce Row★-core-all) sf29-N`. Net: 41 lines
  out, 10 in in `IsoCheck` (622 → 591 — its `StarFreeDecide` import
  block and the `KnownM?-sf` name in its `SumDriver` list go with the
  lemmas; the two `Used by:` notes grow to record the re-aim);
  `SumTests` gains 16 lines of prose and NO new check. WHY: the `-sf`
  pair was the strongest HYPOTHESIS-FREE statement available before the row was
  proved; now the bridge at the PROVED row gives the SAME conclusion
  type at EVERY regex and takes no `StarFree r` argument, so the
  star-free form is the weaker half of an unconditional statement and
  the readings survive by being pointed at the stronger one. NOTHING
  ELSE GOES — a use-scan over every module ran BEFORE cutting and every
  callee keeps a live consumer, by CODE SITES (agda lines, comments
  excluded): `KnownM?-sf` 9 sites, `dec-Short?+-ok`/`dec-Short?●-ok` 3
  each (the bridge's `+`/`●` clauses), `dec-Long?-total` 13 (4 of them
  `SumTests`: `sf30-noDN-LP`, `lp31-noDN₃/₅/₆`), `just≢nothing` 315.
  The star-free machinery in the ENGINE is UNTOUCHED and load-bearing:
  `sf?` 99 sites, `sfM-go` 13 — `sf?` is evaluated inside
  `KnownM-known-sf`'s `●` clause and inside `sfM-go`, an arm of
  `●-go`/`+-go` that `KnownM?`/`KnownD?` reach. §6.5's STATUS paragraph,
  which asserted the star-free form, is rewritten; the (127) inventory
  of moved names is LEFT AS WRITTEN — it is the record of that move.
  NOTE the deadness this scan FOUND and did NOT act on: the bridge pair
  has no code consumer outside `IsoCheck` — `dec-Short?-known` is
  applied only by `dec-Iso?-known` and by the two re-aimed §7 (30)
  readings, and `dec-Iso?-known` by one of those — so after this unit
  the bridge is READ again, but it is kept as the gap STATED EXACTLY,
  not because the decision computes with it.
  Verified: CHAIN-OK.

(148) THE PARTIAL DECISION IS REMOVED — IT HAD NO SUBJECT LEFT.
  `IsoCheck.dec-Short?`/`dec-Long?` (the `Maybe`-valued pair tests),
  their composition `dec-Iso?`, the per-clause decline lemmas that exist
  only to analyse them (`dec-Short?+-ok`/`dec-Short?●-ok`/
  `dec-Short?★-ok`, `dec-Long?+-ok`/`dec-Long?●-total`/
  `dec-Long?★-ok`, `minDnp?-rec`) and the BRIDGE that refuted their
  don't-knows (`dec-Short?-known`, `dec-Long?-total`, `dec-Iso?-known`)
  are DELETED — thirteen definitions, 258 lines of `IsoCheck`, which is
  now TOTAL throughout. WHY: the module's own headline `dec-Iso` runs on
  `dec-Short?2`/`dec-Long?2`, and those legs have NO `nothing` arm and
  no `⊥-elim` — every decline they could produce is refuted where the
  leg reads the test (`sp-●-resid?-known`, `lp-●-go-¬LP`,
  `lp-●-resid?-¬LP`, `KnownM-known`, `KnownD-known`). A partial copy of
  the same recursion, plus a proof that its `nothing` cannot happen,
  restates what the total legs already CONSTRUCT; the bridge was a
  theorem ABOUT the partial tests, and after (147) its only readers were
  two §7 (30) witnesses. `dec-Iso` subsumes `dec-Iso?` at every input.
  READERS REMOVED WITH THEM: `SumTests` §7 (1)-(4) in full, the node
  readings of (5)-(11), the nine `*-pair-*` verdicts of (15), `iso-side?`
  and the whole of (30), the leg readings of (31) (its six `lp-●-resid?`
  declines and six publishes STAY — they read the engine test), `g66-*`
  and its polarity helper, and the headline prints of (91)/(93)/(94)/
  (95); `test.IsoDecProbe` loses the (143)-(145) AGREEMENT LAYER
  (`sp-pol`/`sp-ans`, `sp2-agree*`, `lp2-agree*`, `lp2-answers*`,
  199 lines) — a comparison against a comparator that no longer exists.
  NET: `IsoCheck` 591 → 333 (−258), `test.IsoDecProbe` 513 → 319
  (−194), `SumTests` 14126 → 13865 (−261); `SumDriver` +69, all of it
  this record and the §6.5 status text. WHAT STAYS, and is load-bearing: `sp-●-resid?-known`
  (read by `dec-Short?2`'s `●` clause), `lp-●-go-¬LP`/
  `lp-●-resid?-¬LP` (read by `dec-Long?2`'s `●` clause), `KnownM-known`
  /`knownM`/`knownD`/`from-just`, `dec-MGP`, `dec-Iso`. COVERAGE THAT
  IS GONE, stated plainly: the verdict facts at the §7 nodes that only
  the partial tests printed — `pair-1..3`, `g65-nK`, `g93-ndD`,
  `g94-n4c`, `g95-n1/n3`, `b + b`, `b2b★` — are no longer checked
  anywhere; `test.IsoDecProbe` (124)/(125) checks ε, a letter,
  `A1 ● rM2`, `g119-rC` and the 52 nodes of the r32/r33/r34/r121
  families. Re-aiming those §7 readings at `dec-Iso`/`dec-Short?2`/
  `dec-Long?2` (with `Nullary.isYes`/`isNo` instead of `is-just`) is a
  one-line-each change and is the way to get them back if wanted.
  UNUSED NAMES pruned with the cut: `IsoCheck` drops `ε∉`, `nrp?`,
  `●-Row★`, `minDnp?` from its import lists; `SumTests` drops its whole
  `IsoMod` import (no decision name is read there any more);
  `test.IsoDecProbe` drops `dec-Short?`/`dec-Long?`/`dec-Short?2`/
  `dec-Long?2` and keeps `dec-Iso`/`dec-MGP`. The stdlib preludes are
  left as they were.
  Verified: CHAIN-OK.

(149) THE TWO LEGS ARE RENAMED: `dec-Short?2` → `short?`,
  `dec-Long?2` → `long?`. A RENAME, NOT A REFORMULATION: the types,
  the case trees and every clause are untouched (`IsoCheck` code only —
  33 sites, and no other module calls them). WHY: the `…2` suffix said
  "the second version of `dec-Short?`", and (148) deleted the first
  version; the name now pointed at a comparison with a definition that no
  longer exists, which is the same defect (145) fixed for the `Maybe`-fed
  wrappers. `dec-` would be redundant on the first read (`short? : ( r )
  → Dec ( ShortPair r )`), and the engine's own decision bits are named
  `sp?`/`lp?`/`rp?`/`sf?` in this same chain, so the `…?` form is the
  house style. `short?`/`long?` were checked to be free: no identifier of
  that name exists anywhere in `cgp`. `dec-Iso`/`dec-MGP` KEEP their
  names — they are the headline and a status question, not a pair test.
  RECORD POLICY, applied as before: `Used by:` notes on LIVE definitions
  are updated (`¬<-refl-ℕ`, `sp-+-no`/`sp-●-no`/…, `sp-●-resid?`,
  `minDnp?`, `ᵍ→ᵖ`/`ᵖ→ᵍ`, `residLP-fit?`, `KnownM-known-sf`, `●-Row★`,
  `Row★-core`), and §8's older entries (§6.5's (145) UPDATE, the (127)
  module map, the (143)/(144) entries, (148)) KEEP the names they were
  written with. DEADNESS FOUND WHILE UPDATEING THOSE NOTES, NOT ACTED
  ON: `minDnp?` (§6) has no consumer at all since (148) — its three
  readers were `dec-Long?`, `minDnp?-rec` and `dec-Long?★-ok`. It stays:
  it is the probe the (31) mechanism story and the `★`-fuel clause of the
  ENGINE describe, and removing an engine function is a separate
  decision. The legs do not read it (`long?`'s `★` clause takes `proj₁`
  of the D-record from `knownD`), which is exactly what its note now says.
  Verified: CHAIN-OK.

(150) `minDnp?` IS DELETED. The DNP-fuel probe of §6 —
  `minDnp? r with KnownD? r`, the mirror of `minNrp?` — had no consumer
  left after (148): its three readers were the partial leg `dec-Long?`,
  `minDnp?-rec` and `dec-Long?★-ok`, and (149) recorded the fact. It is
  15 lines and it is NOT the reason the long leg is total: `long?`'s `★`
  clause takes `proj₁` of the D-record straight from `knownD`, and the
  `●` clause closes the residual through `lp-●-resid?-¬LP`, which reads
  `lp-●-go`/`residLP-●?` — never this probe. WHAT THE PROBE WAS FOR, so
  the record keeps it: at a `★` the ENGINE's search asked for a DNP pair
  OPTIMAL-FIRST (the leg's bounds test is monotone in the long-gap), and
  it was never EXACT at a `just (inj₁ …)` status — a `nothing` from it at
  a known status says only that the MINIMAL pair fails, not that the
  shape is absent. That asymmetry is exactly why the total leg does not
  use it: the record's `proj₁` IS a DNP pair, and `KnownD-known` makes
  the record total, so there is nothing to search for. `minNrp?`, the
  M-side probe this one mirrored, is UNAFFECTED: it has lived in
  `test.SumBattery` since the batteries were split out, feeding
  `sp-●-right-min` there — the engine never defined it. The §6 note on
  the `●` residuals (`sp-●-resid?`/`lp-●-resid?`) is reworded: it used to
  say the star-containing-left case is reached "through `dec-Long?`'s
  `yes`-leg (the `minDnp?` fuel)"; the leg reaches it through the LEFT
  CHILD'S OWN `yes` witness. No import becomes
  unused (`dnp?` and `DNP` have other readers).
  Verified: CHAIN-OK.

(151) THE BASE RE-EXPORT GETS ITS EXACT `using` LIST. `open SumCompose
  public` exported the WHOLE §1–§6.4 surface (≈150 top-level names)
  through `SumDriver`. WHAT IS ACTUALLY READ, measured by an exact-token
  scan of the six files in that chain: THIS module reads 39 base names;
  `test.SumBattery` 28, `test.SumTests` 26, `SumRow` 3,
  `test.IsoDecProbe` 0 — and those four reach the base ONLY through
  this re-export, so their names stay. `IsoCheck` reads 4 base names
  (KGap, KLong, KnownD?, KnownM?) but opens `SumCompose` DIRECTLY, and
  its `open SumDriver using (...)` list contains ONLY `SumDriver`'s own
  definitions — so nothing in the chain needs the base through here for
  `IsoCheck`'s sake. UNION: 51 names, now written out. THE OTHER ~100
  WERE PASSING THROUGH FOR NOTHING: no consumer of `SumDriver` mentions
  them (the scan covers all six; nothing else imports this module).
  THREE NAMES are shared with another surface this file opens fully —
  `gap-●-padˡ` (also `MinGap`), `nrp-+×` (also `Descend`), `keyN`
  (also `Semilinear`) — they disambiguate BY TYPE at their use sites
  today and the list keeps that situation exactly as it was. RECORD
  FIELDS AND CONSTRUCTORS need no entry: a re-exported `record` name
  carries its qualified fields (`SplitOf.A`), and no consumer mentions
  `mi-pb`/`mi-bp`/`mn`. NO DEFINITION, TYPE OR TEST CHANGES; the §7
  numbering and every listed name are `SumCompose`'s own.
  Verified: CHAIN-OK.

(152) THE RESIDUAL TYPES ARE NAMED FOR WHAT THEY ARE:
  `TopShort●` → `ShortResid●`, `TopLong●` → `LongResid●`, and the
  companion set with them: `sp-●-←top` → `sp-●-←resid`,
  `lp-●-←top` → `lp-●-←resid`, `topShort→crossSS` →
  `shortResid→crossSS`, `topLong→crossSS` → `longResid→crossSS`,
  `ts→nrp` → `shortResid→nrp`, `tl→dnp` → `longResid→dnp`, and the
  decision probes `shortResid●?` / `¬Long-l→longResid●?` of the legs.
  WHY: `Top` named only the POSITION of the pair (the head pair of the
  concatenation). The types ARE the third disjunct of the exact case
  split at `●` — the remainder after both factors are refuted — and
  EVERY procedure that decides them is already named `resid`:
  `sp-●-resid?`/`lp-●-resid?` (this module), `resid-●?`/`residLP-●?`/
  `residLP-fit?` (MinGap), `desc-●-resid`. The rename makes those
  names describe the type they decide instead of contradicting it, and
  it confirms the reading MinGap already states: its length-residual
  (`resid-●?`) and this record are the same concept from the two sides.
  NOT MERGED: the two stay two types — the short record is POSITIVE
  (`l ⊢ u₁ >ᵍ v₁`, projects to an `NRP`), the long record carries the
  two NEGATIONS (¬derivation, ¬equality — a fact about TREES) and
  projects to a `DNP`. The `●` suffix and the caps-type convention are
  kept. `resid-●?`, `lp-●-go`, the `←ˡ/←ʳ/←×` injections and the `no`
  refuters keep their names — none is a residual record.
  RECORDS LEFT AS WRITTEN: the §8 entries above (the (124)-era module
  map and its `TopShort-●→` rename note) and `test.StatusArchive` keep
  the old names as dated wording. FOUND WITH THE USER'S FIX: a stale
  duplicate `Purpose:` header for the short record sat above the live
  one in `Descend` (the earlier short form of the same note) — deleted.
  Verified: CHAIN-OK.

(153) DOCUMENTATION: THE `KnownD?` HEADER IS REWRITTEN. No code, no
  claim changed — the comment above `KnownD?` (`SumCompose` §6.5) was a
  67-line prose block whose ORDER was the ORDER OF DISCOVERY. It now
  reads as the case tree: what the sum `KLong r` IS (`inj₁` = a minimal
  long-gap DGP record, `inj₂` = a PROVED ¬ DNP, read as data by the
  rules that need it); then the clauses IN DISPATCH ORDER (star, `+`,
  `●` over a derivation-free left, `●` over a related left, and the
  TAIL's four probes — FLAT, FIT, MIN, PAIR — each with its test stated
  as the arithmetic it computes); then the fallback rule for `sfD-go`;
  then the TOTALITY argument as a separate END-OF-NOTE, with the
  consequence for callers last. The ambiguity that motivated the ask:
  `flatVal?` decides ONE FLAT LENGTH (every tree of the factor
  flattens to the same n) — the header now says that at first use, the
  older phrase single-valued kept beside it for grep-ability. All rule
  names, cross-references, numeric witnesses and the §7 probes are
  carried over unchanged.
  Verified: CHAIN-OK.

(154) DOCUMENTATION: THE `KnownM?` HEADER IS REWRITTEN LIKE `KnownD?`'s
  (153). No code, no claim changed. The comment was 139 lines ordered by
  discovery — its clause descriptions and the audit history of closed
  don't-knows interleaved across fifty-line `; else` chains. It now
  reads as the case tree: the sum `KGap r` stated first (`inj₁` = a
  minimal-gap MGP record, `inj₂` = a PROVED ¬ NRP); the clauses in
  DISPATCH order (star, derivation-free-left `●`, the related-left
  `●-goM` pair ZERO-then-`●-dist`, the BRIDGE with exactly what it
  preserves and reaches, the PAIR-SET scan with its completeness
  bounds, the `+` row, the star-free fallback); and ONE end-note
  holding the TOTALITY-M picture: the rows CLOSED outright (star,
  derivation-free `●`, star-free fallback, the `+-row` theorem with the
  no-side theorem), THE one open row = the exact hypothesis of
  `KnownM-known-sf`/`●-Row★` with its membership conditions as a list,
  the two shapes that LOOK open but are measured closed (§7 (28)/(44),
  `SumRow`, `●-goM-flat`), and the closing fact that no STAR-FREE node
  can be in the open case at all (`sfM-go`). The distinction the D-side
  note states as impossible (`nothing`) is stated HERE as exactly-one-
  row — same shape of note, honest about the asymmetry. Every rule
  name, §7 reference, numeric witness and bound formula is carried
  over.
  Verified: CHAIN-OK.

(155) DOC CORRECTION (user-found): THE TOTALITY-M LEAD NO LONGER
  CLAIMS THE TWIN IS OPEN. §6.5's TOTALITY-M lead said "The twin of
  `KnownD-known` is NOT yet proved outright" and called the row's
  completeness "the open research step" — a sentence that was true at
  its increment and was NEVER rewritten when (143) defined
  `KnownM-known` (in `IsoCheck`) as `KnownM-known-sf` instanced at
  `●-row★-reduce Row★-core-all`, the row lemma PROVED outright by the
  capstone dispatch `Row★-core-all`/`RowCover?`. The lead now states
  the CURRENT fact (the twin is a theorem, no hypothesis — matching the
  module header's STATUS paragraph), names what the section preserves
  (the dated construction steps of the audit), and tells the reader to
  read the bullets below AS LOGS: their "NOT yet" phrasings belong to
  their increments. The section header was retitled to match. No
  definition or proof changed; the dated bullets were left exactly as
  written, per the record policy.
  Verified: CHAIN-OK.
