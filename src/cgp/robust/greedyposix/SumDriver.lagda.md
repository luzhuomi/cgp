# SumDriver: the headline assembly and the status of the criterion

§6.5 (with the TOTALITY and TOTALITY-M notes) and §8 of the
`SumCompose` document, as their own module. The BASE - §1-§6.4, the
compositions and the search machinery - is
`cgp.robust.greedyposix.SumCompose`: it is imported here and
RE-EXPORTED (`open SumCompose public`), so nothing below, and nothing
in `cgp.robust.greedyposix.SumTests` (the §7 battery), changes name or
meaning. The section numbers keep the numbering of that one document.

Why the split: the base is 7 600 lines, and checking the one file took
minutes and gigabytes for ANY edit, an edit here included. Compiled
once into an interface, the base is reused and this file checks against
it.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.SumDriver where

import cgp.robust.greedyposix.SumCompose as SumCompose
open SumCompose public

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
open StarFreeDecide using ( StarFree; sf? ; is-yes?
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
        ; len-single; rp-●ˡ; rp-●ʳ)

import cgp.robust.greedyposix.MinGap as MinGap
open MinGap
  using ( MGP; DGP; mgpSR; dgpSR; ¬nrp; ¬dnp; mgpZ?; dgpZ?
        ; allTrees; allTrees∈; allPairs; allPairs∈; b2b★; mgp-●ʳ
        ; nrp-●ʳ-pad; gap-●-pad; nrp-●ˡ-pad
        ; nrp-●ˡ-fit; gap-●ˡ-fit
        ; inv-NRP-●; inv-NRP-●ˢ; ★-min-bound; ★-der-diff
        ; srch; SR; found; none; ∈l-ˡ; ∈l-ʳ; ∈l-map
        ; dgp-●ʳ; inv-DNP-●; uniq?; gapP; dgapP; lb-DNP-●
        ; Uniq; uniq-ε; uniq-$; uniq-●; dnp-●ˡ-pad
        ; lb-DNP-●-pairR; ∸-ext
        ; dnp-●ʳ-pad-self; dgap-●-pad-self; dnp-●ˡ-pad²; dgap-●-pad²
        ; flatVal; flatVal?; mgp-●ˡ-flat; inv-NRP-●ˡ-flat
        ; dgp-●ˡ-uniq; dgp-●ˡ-uniq-no; dgp-●ˡ-flat0
        ; resid-●?; residLP-●?; residLP-●?-ok; residLP-fit?)

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide
  using ( Window; Pair₂; gapped; MinD; pair-of-win
        ; minDiff⊎-lb?; minDiff⊎-rb?)

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using ( at-dec; lenU)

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
        ; cat-zero-pmp?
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

## 6.5 The headline: a partial decision procedure (assembly)

`Descend.find-witness?` BUILDS a counterexample when its search finds
one and never decides. This section assembles the same recursion into a
decision procedure with an explicit don't-know:

    dec-Short? : (r) → Maybe (Dec (ShortPair r))
    dec-Long?  : (r) → Maybe (Dec (LongPair r))
    dec-Iso?   : (r) → Maybe (Dec (Iso r))

STATUS, stated in §6.5's BRIDGE subsection: these three are TOTAL AT
EVERY STAR-FREE REGEX with NO hypothesis (`dec-Short?-sf`,
`dec-Long?-total`, `dec-Iso?-sf`); `dec-Long?` is TOTAL AT EVERY
REGEX, with no hypothesis at all; and the short leg's don't-knows are
covered by exactly ONE named hypothesis, `●-Row★` (the M-oracle's
related-left `●` clause at a star-containing node) — `dec-Iso?-known`
is the bridge. Nothing else about them is open.

(124) UPDATE: that ONE hypothesis is now a THEOREM too. The shape
dispatch (`shape-class`, `RowCover?`) proves the residual
`Row★-core` at EVERY tree, `●-row★-reduce` turns it into `●-Row★`,
and `dec-Iso : ( r ) → Dec (Iso r)` extracts the decision at every
input; §7 (125) of `SumTests` computes the verdict at every node of
the three probe batteries. The headline is a TOTAL decision
procedure.

The row is a THEOREM on the three shapes that `●` inspects BEFORE any
scan rule, i.e. everything its dispatch reads off its two child records
and the two engine tests `flatVal?`/`rp?`: a ZERO minimum published by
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
record-level rule list, and `KnownM?`'s `●` clause runs the bridge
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
star-core search `CT?` declines EXACTLY at a star-free regex
(`CT?-decline`/`CT?-sf`, SumCompose; measured on the (37) grid in §7
(38), where the decline mask lands on exactly its four star-free lefts).
So at a node whose left contains a star the spectrum rule `●-goM-★` is
never skipped for SHAPE reasons: whatever stays open there is the right
factor's description (`Sem-side`) and the scan (`●-mult`) — not the
search for the core. THE CONVERSE WAS ASKED OF THE MACHINE AND IT FAILED
ONCE: §7 (39) pinned a row instance at which the whole rule list declined,
the bridge declined and `KnownM?` published NOTHING (`g39-cex` and
`g39-stall` were BOTH `9` = bits {0,3}) — the right is a `●` whose side IS
computed, an `sdd-cat`, with a POSITIVE record (`g39-side-is ≡ 2100`,
`g39-rec-is ≡ 66052`). The mask `g39-dist` (`54`) named the missing arm
exactly: `●-dist` covered every control node and declined at the cat. THE
ARM IS WRITTEN — `Semilinear §8 Dist?` now LIFTS a pair that lives INSIDE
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
`KnownM?` publishes the zero, for every pair of pumpable components and any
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
question lives inside `Dist?` at a concatenation, one level below where that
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
that `KnownM? r` publishes — the `inj₂` no-pair verdict, by contrast, is now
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
COMPUTED: `cat-zero-pmp?` needs NO hypotheses — the no-pair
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
PERIOD while `Dist?` declines on it. AND IT IS FOUND (next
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
disablement probe shows the node is otherwise `KnownM? ≡ nothing`.
A don't-know, decided by the criterion's construction — with its
SCOPE pinned by the next increment (`SumTests §7 (66)`): the
headline `dec-Iso?` at that very node publishes NO (a ShortPair
deficit witness and a LongPair, both POSITIVE; `short→noniso₁`)
and the SAME verdict stands with the rule disabled — the pair-form
machinery reaches the node without the M record. What the rule
extends is THE MINIMUM RECORD (`KnownM?`/`mgapSC`/`zeroMin?`): the
record domain, exactly where the headline's partial procedure is
blind. THE HEADLINE'S OWN GAP IS NOW ONE TYPE (two increments):
`SumDriver Row★-core` + `●-row★-reduce : Row★-core → ●-Row★` unfold
`KnownM?`'s `●` clause to a single residual case — related left,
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
minimum (`zeroMin? ks`/`zm?`). At such a right the bridge never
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
minimality field bounds its minimum by that pair (`zeroMin?-yes`); the
two forms agree in both directions (`zeroMin?-witness`). So the class
theorem holds at EVERY left and the corollary retires all twenty §7
(34) bits, and the residual of the row is now ONE kind: a right whose
minimum is POSITIVE. (80) TURNS THAT INTO A CLASSIFICATION. A right
factor's verdict is one of three kinds — `inj₂` (no related pair),
`inj₁` at gap-ZERO minimum, `inj₁` at POSITIVE minimum — and §7 (80)
computes it (`g80-kind`). The middle kind is (79); the first is settled
by its OWN test and nothing else: `flatVal? s ≡ just` is a recursion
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
`residLP-fit?`, SumCompose `lp-●-go`). AT A STAR-CONTAINING LEFT the
pair list cannot be enumerated, and the clause DOES decline there —
§7 (31) forces six such lefts — but the decline is not a gap: a LONGER
minimal pair IS a `LongPair` of the left (MinGap `residLP-●?-ok`), and
`dec-Long?` reads the residual only in the branch where the left has
answered `no`, which is exactly the hypothesis that rules the shape
out. So the LONG LEG HAS NO DON'T-KNOW: `dec-Long?-total` refutes
`dec-Long? r ≡ nothing` for EVERY regex, with no row and no star-free
proof; at `★` the body's status or fuel is likewise never needed
(`KnownD-known`, `minDnp?-rec`), and the refutation side of the test
carries no proviso either way (MinGap `residLP-no`). The remaining
don't-knows of the headline are all on the SHORT side, where the
left's `MGP` status is what is missing (§8, TOTALITY-M).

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
* THE ONLY PROOF GAP: the RELATED-left `●` row AT A STAR-CONTAINING
  NODE — the star-position analysis (a refuted chain forces a star in the left or the right, and every
  shape of it is covered by a record scan or reads 0 by
  zero-propagation — the §7 (21)–(22) audit, promoted to a proof).
  `KnownM-known` instantiates at `+-row` and the `●` row; `KnownM-known-sf`
  (next bullet) instantiates at `+-row` ALONE, so totality now reduces
  to that row restricted to nodes the engine's own `sf?` marks as
  star-containing.
* THE STAR-FREE HALF OF THAT ROW IS CLOSED (this increment):
  `KnownM?-sf` — `KnownM?` publishes at EVERY star-free regex, the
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
  other's right). `mix-union?` does NOT see such a right (its dispatch
  reads the right as a `+` regex), but the re-association/distribution
  bridge reaches it anyway: `●-min-★rn-go` answers at that node and the
  verdict comes back through `mgp-ldist`. So the row stands as the sole
  open proof target, unrefuted.
 * THE ROW CUT INTO PIECES, AND PROBED (§7 (32)): the
   three shapes the `●` clause reads off its TWO RECORDS before any scan
   rule — a ZERO minimum on the LEFT, a ZERO minimum on the RIGHT, and a
   single-valued, pair-free right — are THEOREMS with no row at all:
   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat`, each a with-tree mirroring
   `KnownM?`'s `●` clause level by level (as `●-norowM` and the `+-row`
   tree do), the shape's PINNED POLARITY (a Boolean equation on `zm?`,
   `flatVal?`, `rp?`) closing the arm the shape excludes. §7 (32)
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
   `●-Row★` (the proof mirrors `KnownM?`'s `●` clause: at that branch the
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
   `●-goM` IS the whole record-level rule list and `KnownM?`'s `●` clause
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
   this battery says nothing about `CT?` at a star-over-`+` left.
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
   the node, both records published, and BOTH branches of `KnownM?`'s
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
    of the hypothesis: it must pin `zeroMin? ks` DIRECTLY (`goM-r0-0ʳ`),
    because the goal's normal form is stuck exactly at the
    `with (zeroMin? ks)` of `●-goM-r0`, so only that subterm can be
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
  * THE CONVERSE'S FIRST STEP, AS A THEOREM (this increment): `CT?` —
    the star-core search — declines EXACTLY at a star-free regex
    (`CT?-sf`, `CT?-decline`, SumCompose), where the prose at `CT?` had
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
    rewritten around them: (i) `CT? ( l₁ ● r₁ ` loc )` and `CT? r₁` live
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
    `Semilinear §8 Dist?` at an `sdd-cat` was a hard `nothing`; it now
    LIFTS a pair that lives INSIDE ONE component of the concatenation
    through ANY member of the other — the component pair's gap is
    unchanged by a fixed member, and `minVal` supplies that member. No
    soundness argument is added: the arm returns SEM witnesses and
    `●-pad-sem` already realises witnesses of exactly those lengths
    (SumCompose §6.1), so `●-dist` inherits the proof it had. What the arm
    does NOT reach is stated instead of assumed: a pair whose values sit in
    DIFFERENT components has no common descent step, so the header of
    `Dist?` now says a `nothing` at a cat is a DON'T-KNOW and NOT a NO —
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
    `v + p · k` — and `handle?` reads it out of side data: a pump side at
    its own minimum, a UNION side from either branch, injected (the
    branch, not the union, carries the period); a bounded side offers
    nothing. The gap is then decided by `coins?` — is `g ≡ p₁ · k + p₂ · l`?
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
    factor, second factor BOUNDED, so `handle?` has nothing to pump.
    MEASURED (`SumTests §7 (40)`): `g40-dc-is ≡ 101` — the search at the
    four length sets (A₁ no pair, A₂ no pair, the CAT publishes the pair
    ( 0 , 5 ), the bounded variant no pair); `g40-hnd-is ≡ 7` — the arm's
    hypothesis read off the cat's own side data (both components pumpable
    for R1, only the first for R2); and `g40-dist-is ≡ 1` — the rule
    `●-dist` publishes at ` L ● R1 ` and not at ` L ● R2 `, while
    `g40-spec-is` and `g40-pair-is` stay `0` at both nodes, so among the
    three record-level rules of (32) the exact-distance leg is the only
    one that reaches this pair. Since `●-pad-sem` (which IS `Dist?`) runs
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
    data; `amb-cat3-is` pins `just ( 12 , zero )` at the (39)-era shape.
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
    `KnownM?` publishes such a zero — is NOT touched by the theorem and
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
    is `Dist?`), so arm (b) can decide a node only if the right factor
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
    inside `Dist?` at a concatenation, so it is consulted one level above —
    at a node whose right is itself a two-pump cat — and there the right's
    record carries the zero the dispatch reads first.
    "Two pumpable components force a zero
    record" is still not a theorem (Semilinear §9 keeps it as the open
    statement); the row-level masks at these cats are still unrun, the (41)
    entry records their cost.
    COST: the two batteries are description-level (`Sem-side`, `handle?`,
    `Dist?`, `mgapSC`), and they are cheap — `SumTests` checks in ~19 s at
    a 14 GB heap tier and well inside the 6 GB tier. Nothing here approaches
    the row-level masks that made (41) stop.
  * THE UNION ARM'S UN-MEASURED SHAPE, MEASURED (this increment, §7 (44)).
    The audit has carried one entry about the §6.3 MIXED-UNION arm that was
    read off the CODE rather than measured: the dispatch is keyed to the
    right BEING a `+` regex (`mix-union? ( s₁ + s₂ ` loc )`), so a right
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
    `g44-s2-empty` pin which: `KnownM?` publishes (star-free, as
    `KnownM?-sf` says) and `mgapSC` says nothing, i.e. a PUBLISHED, EMPTY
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
    COST: description-level throughout (`Sem-side`, `mgapSC`, `zeroMin?`,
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
    because `MGP r → NRP r`. `KnownM? r ≡ nothing` is still possible and is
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
    does not say `KnownM?` finds it.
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
    `KnownM?`'s published pair, taken apart and run through the inversion,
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
    hypothesis (that is the engine's `nrp?`, not this line's).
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
    increment, `Semilinear cat-zero-pmp?`/`lb-minVal`, SumCompose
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
    `Dist?` declines on it. NOT YET OPENED: that class as a witness,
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
    replaced by `nothing` the node reads `KnownM? ≡ nothing` — the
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
    `KnownM?`/`mgapSC`/`zeroMin?` — which the criterion rule alone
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
    Unfolding `KnownM?`'s `●` clause ONE with-level at a time (the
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
    the left zero arm `zeroMin? kl` (the shape `●-row★-0ˡ` proves),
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
    argument (`zeroMin? {l} kl`) stops being rewritten once the proof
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
    decision term (`zeroMin? ks ≡ just (q , eq)`) is refined by the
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

-- ===== THE ROW ON THE SHAPES ITS OWN DISPATCH READS OFF THE RECORDS ==

-- helper: the zero-minimum test AT THE `Maybe` LEVEL — the polarity of
--   the record the oracle ACTUALLY publishes for a regex, which is what
--   the `●` dispatch inspects.
-- Used by: ●-row★-0ˡ, ●-row★-0ʳ.
zm? : {r : RE} → Maybe ( KGap r ) → Bool
zm? (just k) = is-just (zeroMin? k)
zm? nothing  = false

-- helpers: two constructors of `Bool` are not equal — what discharges
--   the arm a pinned polarity excludes.
-- Used by: the three row lemmas below.
¬f≡t : ( e : false ≡ true ) → ⊥
¬f≡t ()

¬t≡f : ( e : true ≡ false ) → ⊥
¬t≡f ()

-- THREE SHAPES ON WHICH THE ROW IS A THEOREM. `●-Row★` is a hypothesis;
--   on these three it needs none, and they are exactly the shapes the
--   `●` clause of `KnownM?` reads off its TWO records plus the engine
--   tests `flatVal?`/`rp?`:
--   * the LEFT publishes a ZERO minimum — `mgp-●-0` propagates it
--     through seq₁, the first arm of `●-goM`;
--   * the RIGHT publishes a ZERO minimum — `mgp-●-0ʳ` propagates it
--     through seq₂, the first arm of `●-goM-r0` (a clause reached only
--     past the `rp? s`/`flatVal?` short-circuit of `●-goM-r`, which the
--     proof mirrors);
--   * the RIGHT is SINGLE-VALUED (`flatVal?` publishes) and carries NO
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
-- Used by: §8 (the shape the open row still has); §7 (32) of `SumTests`.

-- THE ROW AT A LEFT PUBLISHING A ZERO MINIMUM.
●-row★-0ˡ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM? l) ≡ true )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-0ˡ {l} {s} {loc} hl hs z e with rp? l | KnownM? l | KnownM? s
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | nothing = hs refl
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | nothing | _ = hl refl
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      with zeroMin? (inj₁ qL)
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      | just q  = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      | nothing = ¬f≡t z
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | _ = ¬f≡t z

-- THE ROW AT A RIGHT PUBLISHING A ZERO MINIMUM.
●-row★-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM? s) ≡ true )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-0ʳ {l} {s} {loc} hl hs z e with rp? l | KnownM? l | KnownM? s
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | nothing = hs refl
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | nothing | _ = hl refl
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | _ | just (inj₂ ¬nR) = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      with zeroMin? (inj₁ qL)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | just qL₀ = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing with rp? s | flatVal? s
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | just ( n , fv ) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing with zeroMin? (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ with zeroMin? (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      with rp? s | flatVal? s
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | just ( n , fv ) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing with zeroMin? (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ with zeroMin? (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ | nothing = ¬f≡t z

-- THE ROW AT A SINGLE-VALUED, PAIR-FREE RIGHT.
●-row★-flat : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( fv : is-just (flatVal? s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e
    with rp? l | KnownM? l | KnownM? s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | nothing | _ = hl refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      with zeroMin? (inj₁ qL)
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | just q  = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing with rp? s | flatVal? s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | yes rpW | _              = ¬t≡f ¬rs
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | nothing        = ¬f≡t fv
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      with rp? s | flatVal? s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | yes rpW | _                = ¬t≡f ¬rs
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | nothing          = ¬f≡t fv
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
-- THE ROW WHERE THE RE-ASSOCIATION BRIDGE PUBLISHES. `KnownM?`'s `●`
--   clause runs `●-min-★rn-go` after `●-goM` declines, so a publication
--   of the BRIDGE settles the node whatever the record-level rules did —
--   and the bridge is the rule that reaches the shapes the scans cannot
--   (§6.2-quinquies: it re-associates a left-nested `●` spine and
--   distributes the right factor into a `+` left). This is the fourth
--   piece of the row, and §7 (33) measures how wide it is: at the
--   fourteen star-in-a-`+`-left nodes the probe builds, the bridge
--   publishes at EVERY one (`r33-rn-is`), including the seven whose
--   record-level answer is the star-spectrum lift and the seven answered
--   by the exact-distance rule. §7 (34) instances it again in a family of
--   stars over `+` bodies (`r34-Trn`), where the bridge likewise
--   publishes at all twenty nodes (`r34-rn-is`). CAVEAT, MEASURED: the
--   same battery at source locations 200-249 lower has the bridge
--   DECLINING at two of its nodes — the star scans compare AST source
--   locations, so a bridge publication is a fact about a specific AST,
--   not about the shape, and this gate is only as wide as the ASTs the
--   engine is handed. (CORRECTED, §7 (100) of `SumTests`: the shifted
--   battery publishes at ALL twenty — the caveat was a mask-weight
--   artifact; the gate holds at both layouts.)
-- Used by: §7 (33) and §7 (34) of `SumTests` (`r33-Trn`, `r34-Trn`);
--   §8 (the shape the open row still has).
●-row★-rn : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( rn : is-just (●-min-★rn-go {s} {loc} l (KnownM? s)) ≡ true )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-rn {l} {s} {loc} hl hs rn e with rp? l | KnownM? l | KnownM? s
●-row★-rn {l} {s} {loc} hl hs rn e | no ¬rl | _ | nothing = hs refl
●-row★-rn {l} {s} {loc} hl hs rn e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-rn {l} {s} {loc} hl hs rn e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | nothing | _ = hl refl
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | kl | ks
      with ●-goM {l} {s} {loc} kl ks rp in g
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | kl | ks | just m = just≢nothing e
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | kl | ks | nothing
      with ●-min-★rn-go {s} {loc} l ks in h
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | kl | ks | nothing | just m = just≢nothing e
●-row★-rn {l} {s} {loc} hl hs rn e | yes rp | kl | ks | nothing | nothing = ¬f≡t rn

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

-- A ZERO MINIMUM ON THE LEFT IS ENOUGH: `●-goM`'s FIRST action at a
--   RELATED left is the zero test on the left record, and a POSITIVE
--   answer publishes through `mgp-●-0` (seq₁) before any short-circuit,
--   scan rule or bridge is consulted. So the first link of the chain
--   measured by `r32-bothZ?` is a THEOREM, not a measurement.
--
--   WHY THE HYPOTHESIS IS A BOOLEAN EQUATION: pinning the polarity of
--   `zeroMin? (KnownM? l)` is the only form that closes the excluded
--   arm. A `with (zeroMin? kl)` over a VARIABLE `kl` is STUCK — Agda
--   abstracts the scrutinee rather than reducing it — so the test cannot
--   be run inside the proof; it has to be pinned at the call site, as in
--   `●-row★-0ˡ`/`●-row★-0ʳ`. Note also that NO hypothesis about the
--   RIGHT is needed: the arm fires before the right factor is read.
-- Used by: §7 (35) of `SumTests` (`r35-T0ˡ`, `r35-T0ˡ-nd`); §8 (the
--   chain, a theorem at its first link).
●-goM-0ˡ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM? l) ≡ true )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM? l) (KnownM? s) rp ≡ nothing ) → ⊥
●-goM-0ˡ {l} {s} {loc} hl z rp e with rp? l | KnownM? l
●-goM-0ˡ {l} {s} {loc} hl z rp e | no ¬rp′ | _ = ¬rp′ rp
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | nothing = hl refl
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₂ ¬nL) = ¬f≡t z
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL)
      with zeroMin? (inj₁ qL)
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL) | just qL₀
      = just≢nothing e
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL) | nothing
      = ¬f≡t z


-- THE SECOND LINK — THE ZERO MINIMUM OF THE RIGHT FACTOR. `●-goM-r`
--   reaches `mgp-●-0ʳ` (seq₂) past the left's zero arm and past the
--   single-valued-right lift, and its complement is exactly what
--   `r32-bothZ?` measures (empty at every node of (33) and (34)). It is
--   a THEOREM below — but only in ONE shape of hypothesis, and the
--   difference is worth recording, because it is the same obstacle the
--   row itself will run into:
--
--   the arm lives INSIDE `●-goM-r0`, whose first action is
--   `with (zeroMin? ks)`. For the `with` in the PROOF to refine the
--   goal, the scrutinee `zeroMin? ks` must occur in the goal's normal
--   form — and it does, since `●-goM-r0` applied to a record is stuck
--   exactly there. So a hypothesis pinning `is-just (zeroMin? ks)`
--   DIRECTLY works, while one pinned through `zm?` at the `Maybe` level
--   does NOT (the scrutinee is then hidden inside another definition and
--   no abstraction fires). The helper below is the arm, isolated;
--   `●-goM-0ʳ` mirrors the dispatch down to it.

-- helper: the zero arm of `●-goM-r0`, isolated. The hypothesis is an
--   equation about `zeroMin? ks` itself — see the note above for why
--   that shape, and no other, is what makes the arm reduce.
-- Used by: ●-goM-0ʳ.
goM-r0-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : KGap s ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} kl (just ks) p ≡ nothing )
  → ( z : is-just (zeroMin? ks) ≡ true ) → ⊥
goM-r0-0ʳ {l} {s} {loc} kl ks p e z with zeroMin? ks
goM-r0-0ʳ {l} {s} {loc} kl ks p e z | just q₀ = just≢nothing e
goM-r0-0ʳ {l} {s} {loc} kl ks p e z | nothing = ¬f≡t z

-- THE SECOND LINK IS ALSO A THEOREM: a zero minimum of the RIGHT factor
--   makes `●-goM` publish — past the left's zero arm, past the
--   single-valued-right lift `●-goM-flat`, into `●-goM-r0`, whose FIRST
--   action is the zero test. This is the engine-level strengthening of
--   `●-row★-0ʳ` (which concludes about the oracle).
--
--   The shape that makes it go through — and the whole difficulty — is
--   WHERE the hypothesis is pinned: an equation about `zeroMin?` applied
--   DIRECTLY to the record (`goM-r0-0ʳ`) lets the `with` refine both the
--   hypothesis and the goal, because the goal's normal form is stuck
--   exactly at the `with (zeroMin? ks)` of `●-goM-r0`, so that subterm
--   is present to be abstracted. Pinning it through `zm?` at the `Maybe`
--   level does NOT: there the scrutinee is hidden inside another
--   definition and the abstraction never fires.
-- Used by: §7 (35) of `SumTests`; §8 (the chain, its second link).
●-goM-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM? l) (KnownM? s) rp ≡ nothing )
  → ( z : zm? (KnownM? s) ≡ true ) → ⊥
●-goM-0ʳ {l} {s} {loc} hl hs rp e z
    with KnownM? l | KnownM? s
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | nothing | _ = hl refl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | nothing = hs refl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′
      with zeroMin? kl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      with rp? s | flatVal? s
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      | no ¬rs | nothing = goM-r0-0ʳ (just kl) ks′ rp e z
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      | yes rpS | _ = goM-r0-0ʳ (just kl) ks′ rp e z

-- THE THIRD LINK: the exact-distance rule `●-dist`. `●-goM-r0`'s second
--   action is the block `●-goM-d`, whose FIRST action is `●-dist` — the
--   balance of a related LEFT pair across the right factor, run at both
--   the published minimum and the structural `rp?` witness. `r34-digits-is
--   ≡ 0` says this is the rule that answers FIRST at all twenty nodes of
--   (34), and `r33-digits-is` says it answers first at seven of (33)'s —
--   so it is the dominant rule of the three batteries, and here its
--   publication becomes a theorem in the same shape as the two zero arms:
--   a Boolean equation about the rule's OWN output, pinned at the call
--   site, is exactly the subterm the goal is stuck on.
-- Used by: §7 (35) of `SumTests`; §8 (the chain, its third link).
●-goM-dist : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM? l) (KnownM? s) rp ≡ nothing )
  → ( d : is-just (●-dist {l} {s} {loc} (KnownM? l) rp) ≡ true ) → ⊥
●-goM-dist {l} {s} {loc} hl hs rp e d
    with KnownM? l | KnownM? s
●-goM-dist {l} {s} {loc} hl hs rp e d | nothing | _ = hl refl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | nothing = hs refl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′
      with zeroMin? kl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      with rp? s | flatVal? s
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing with zeroMin? ks′
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing | just qR₀ = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing
      with ●-dist {l} {s} {loc} (just kl) rp
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing | just m = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing | nothing = ¬f≡t d
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | yes rpS | _ with zeroMin? ks′
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | yes rpS | _ | just qR₀ = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | yes rpS | _ | nothing
      with ●-dist {l} {s} {loc} (just kl) rp
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | yes rpS | _ | nothing | just m = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | yes rpS | _ | nothing | nothing = ¬f≡t d

-- THE FIRST BLOCK AS ONE LINK: `●-goM-d`. Rather than a lemma per rule,
--   one lemma for the whole block — `●-dist` (the exact-distance
--   balance), `●-goM-★` (the star-spectrum lift) and the star-free search
--   `sfM-go` — because the block's OUTPUT is a single subterm of the
--   goal: the dispatch is stuck exactly there once the left's zero arm,
--   the right's zero arm and the single-valued-right lift have all been
--   excluded. One case split on that output covers all three rules at
--   once, and it is the unit the batteries actually measure: `r33-rule`
--   records the FIRST rule to fire per node and its digits are never 7
--   ("none of them"), so at all fourteen nodes of (33) and all twenty of
--   (34) the block publishes — thirty-four nodes, one theorem.
-- Used by: §7 (35) of `SumTests`; §8 (the chain, its third link, whole).
●-goM-block : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM? l) (KnownM? s) rp ≡ nothing )
  → ( j : is-just (●-goM-d {l} {s} {loc} (KnownM? l) rp) ≡ true ) → ⊥
●-goM-block {l} {s} {loc} hl hs rp e j
    with KnownM? l | KnownM? s
●-goM-block {l} {s} {loc} hl hs rp e j | nothing | _ = hl refl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | nothing = hs refl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′
      with zeroMin? kl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      with rp? s | flatVal? s
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing with zeroMin? ks′
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing | just qR₀ = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing
      with ●-goM-d {l} {s} {loc} (just kl) rp
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing | just k = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing | nothing | nothing = ¬f≡t j
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ with zeroMin? ks′
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ | just qR₀ = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ | nothing
      with ●-goM-d {l} {s} {loc} (just kl) rp
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ | nothing | just k = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ | nothing | nothing = ¬f≡t j

-- helper: the RULE LIST itself, once the earlier arms are excluded. The
--   clauses case on each rule's OUTPUT in turn: the goal's normal form is
--   the dispatch's with-tree, so each rule's output IS a subterm of it
--   (the folded head `●-goM-r0 kl (just ks) p` is NOT — Agda has already
--   unfolded it, which is why the obvious one-case-split version fails).
--   The hypothesis `j`, about the whole list, refines through the chain
--   and ends as `false ≡ true` where every rule has declined.
-- Used by: ●-goM-r0-publish.
goM-r0-list : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : KGap s ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} kl (just ks) p ≡ nothing )
  → ( j : is-just (●-goM-r0 {l} {s} {loc} kl (just ks) p) ≡ true ) → ⊥
goM-r0-list {l} {s} {loc} kl ks p e j
    with zeroMin? ks
goM-r0-list {l} {s} {loc} kl ks p e j | just q₀ = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing
      with ●-goM-d {l} {s} {loc} kl p
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | just k
      = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing
      with ●-min-★-go {s = s} {loc = loc} l ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | just m
      = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing
      with ●-min-★seq-go {s = s} {loc = loc} l ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | just m
      = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      with ●-min-★tail-go {s = s} {loc = loc} l ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | just m = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing
      with ●-min-★spine-go {s = s} {loc = loc} l ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | just m = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | nothing
      with ●-min-★meet-go {s = s} {loc = loc} l ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | nothing | just m = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | nothing | nothing
      with ●-min-pair-go {s = s} {loc = loc} l kl ks
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | nothing | nothing | just m = just≢nothing e
goM-r0-list {l} {s} {loc} kl ks p e j | nothing | nothing | nothing | nothing
      | nothing | nothing | nothing | nothing = ¬f≡t j

-- THE WHOLE RULE LIST AS ONE LINK: `●-goM-r0`'s OUTPUT. The two zero
--   arms, the single-valued-right lift and the first block are all
--   reached BEFORE `●-goM-r0` runs, and the helper above shows the list
--   publishes whatever it answers — so all NINE rules are covered by
--   one hypothesis: the block (`●-dist`, `●-goM-★`, `sfM-go`) plus the
--   six-rule tail (`●-min-★-go`, `★seq-go`, `★tail-go`, `★spine-go`,
--   `★meet-go`, `●-min-pair-go`). This is the SOUNDNESS half of the
--   dispatch chain,
--   complete: wherever the rule list publishes, the engine publishes.
--
--   What it does NOT say is the half the row needs: that the list
--   publishes EVERYWHERE the row applies — the converse, "all eight
--   decline ⇒ ⊥". ASKED OF THE MACHINE, IT FAILED ONCE, AND THAT
--   COUNTEREXAMPLE IS GONE: §7 (39) pinned `g39-L1 ● g39-S1 ` (left
--   ` ( a )★ `, right ` ( h ● ( ( a b c d ) ★ + ( e f g i j ) ) ) `) — a
--   row INSTANCE at which the rule list declined, the bridge declined and
--   the oracle published nothing (`g39-inst-is ≡ 63`; `g39-cex` and
--   `g39-stall` were both `9`). The mask `g39-dist` (`54`) named the
--   missing piece: the right's side IS computed (`sdd-cat`) and `●-dist`,
--   the search that balances a left pump across the right, was exactly the
--   one that declined there. The arm has since been added — a pair inside
--   ONE component of a concatenation, lifted through a member of the other
--   (Semilinear §8 `Dist?`) — and the same battery now measures
--   `g39-cex-is ≡ 0`, `g39-stall-is ≡ 0`, `g39-dist-is ≡ 63`. THE
--   CONVERSE IS STILL OPEN: no counterexample is known. A pair that pumps
--   BOTH components of a cat is now built when each side offers a pumpable
--   member and the gap is `p₁ · k + p₂ · l` (Semilinear §9, `coins?`);
--   other gaps at a cat are still out of reach of the search — including
--   every shape whose component has nothing to pump, which is what (39)'s
--   right is: its first component is the single letter `h `.
-- Used by: §7 (35), (39) of `SumTests`; §8 (the chain, soundness
--   complete, converse open — its one counterexample closed by the arm).
●-goM-r0-publish : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM? l) (KnownM? s) rp ≡ nothing )
  → ( j : is-just (●-goM-r0 {l} {s} {loc} (KnownM? l) (KnownM? s) rp)
          ≡ true ) → ⊥
●-goM-r0-publish {l} {s} {loc} hl hs rp e j
    with KnownM? l | KnownM? s
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | nothing | _ = hl refl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | nothing = hs refl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′
      with zeroMin? kl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      with rp? s | flatVal? s
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
-- NOTE: the right's zero test is NOT cased here — it lives INSIDE
--   `●-goM-r0`, and casing it would refine `e`'s type past what the
--   helper expects. The helper takes over from here, whole.
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing = goM-r0-list (just kl) ks′ rp e j
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | yes rpS | _ = goM-r0-list (just kl) ks′ rp e j

-- ===== THE RIGHT-FACTOR CLASS: A GAP-ZERO RIGHT MINIMUM DISCHARGES
-- ===== THE BRIDGE, NOT JUST THE DISPATCH — §7 (78) + (79) =====

-- THE CLASS IS A TEST, NOT A HYPOTHESIS. A right RECORD whose minimum
--   sits at LONG-GAP ZERO (`zeroMin? ks ≡ just _`, `zm?` at the `Maybe`
--   level) is decidable data, in the same style as `rp?`/`uniq?`/
--   `flatVal?`. (35) proved the class settles the RECORD-LEVEL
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
--   field bounds the record's own minimum by that pair (`zeroMin?-yes`);
--   an `inj₂` verdict at such a language is absurd on the spot. The two
--   forms agree in both directions (`zeroMin?-witness`), so the test IS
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
-- Used by: §7 (78)/(79) of `SumTests`; the §6.5 audit (the row's
--   residual, a single kind now).

-- THE CLASS SEMANTICALLY: the LANGUAGE carries an ordered pair at
--   long-gap zero. This is what the test decides — `zeroMin?-witness`
--   reads the witness out of a POSITIVE answer, `zeroMin?-yes` turns the
--   class back into the test — and it is the form that COMPOSES.
-- Used by: ZeroGap-●ʳ, zeroMin?-yes, ●-rn-go-0-closure.
ZeroGap : RE → Set
ZeroGap r = Σ[ q ∈ NRP r ] ( keyN { r } q ≡ zero )

zeroMin?-witness : ∀ { s : RE } ( ks : KGap s )
  → ( z : is-just (zeroMin? { s } ks) ≡ true ) → ZeroGap s
zeroMin?-witness {s} ks z with zeroMin? { s } ks
... | just w  = w
... | nothing = ⊥-elim (¬f≡t z)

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
--   `noSide-zeroMin`.)
-- Used by: ●-rn-go-0-closure.
zeroMin?-yes : ∀ { r : RE } ( p : MGP r ) → ZeroGap r
  → is-just (zeroMin? (inj₁ p)) ≡ true
zeroMin?-yes {r} ( q₀ , minp ) ( q , eq ) with keyN { r } q₀ ≤? zero
... | yes p₀  = refl
... | no ¬p₀  = ⊥-elim (¬p₀ (subst (keyN { r } q₀ Nat.≤_) eq (minp q)))

-- helper: the derivation-free rule publishes at ANY published record —
--   at ε and at a LETTER `rp?` answers `no`, so the bridge reaches
--   `●-go` and the class is not read at all. (Positive form:
--   `●-go-publish`, further below.)
-- Used by: ●-rn-go-0, ●-row★-rn-0.
●-go-≢nothing : ∀ { l s : RE } { loc : ℕ } ( ¬rl : ¬ RP l ) ( ks : KGap s )
  → ( e : ●-go {l} {s} {loc} ¬rl (just ks) ≡ nothing ) → ⊥
●-go-≢nothing ¬rl (inj₁ qs)  e = just≢nothing e
●-go-≢nothing ¬rl (inj₂ ¬ns) e = just≢nothing e

-- THE ONE QUESTION THE `●` CLAUSE LEFT (named in (78), PROVED below):
--   the bridge's second call at ` ( x ● y ` loc₂ ) ● s ` loc` reads the
--   ACCUMULATOR ` y ● s ` loc` as right factor, and its record is
--   PRODUCED, not given — so the class has to survive one bridge step.
--   (78) checked that no PROOF BY COMPUTATION can ask for it: the
--   produced witness is a symbolic padded/relabelled tree and `keyN` of
--   it is a stuck `∸`. (79) gets it from the class instead: the
--   accumulator's language inherits the zero pair by padding, so its
--   `inj₁` record passes the test and its `inj₂` verdict is absurd.
Closure-0 : Set
Closure-0 = ∀ { s : RE } { loc : ℕ } ( ks : KGap s )
  ( z : is-just (zeroMin? { s } ks) ≡ true )
  → ( l : RE ) → ( r : KGap ( l ● s ` loc ) )
  → ( e : ●-min-★rn-go {s} {loc} l (just ks) ≡ just r )
  → is-just (zeroMin? { ( l ● s ` loc ) } r) ≡ true

●-rn-go-0-closure : Closure-0
●-rn-go-0-closure {s} {loc} ks z l (inj₁ p) e
    = zeroMin?-yes p (ZeroGap-●ʳ (zeroMin?-witness ks z))
●-rn-go-0-closure {s} {loc} ks z l (inj₂ ¬nrp) e
    = ⊥-elim (¬nrp (proj₁ (ZeroGap-●ʳ (zeroMin?-witness ks z))))

-- THE CLASS THEOREM: at a gap-zero right record the bridge does not
--   decline, at ANY left. Case by case on the left's shape, in the
--   order `●-min-★rn-go` itself dispatches (the unreachable `rp?` arms
--   of a STAR and a `+` are closed by the very pair `rp?` builds).
●-rn-go-0 : ∀ { s : RE } { loc : ℕ } ( ks : KGap s )
  ( z : is-just (zeroMin? { s } ks) ≡ true )
  → ( l : RE ) → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-rn-go-0 {s} {loc} ks z ε h
    = ●-go-≢nothing {l = ε} (λ ( u , ( v , d ) ) → no-RP-ε u v d) ks h
●-rn-go-0 {s} {loc} ks z ( $ c ` l₁ ) h
    = ●-go-≢nothing {l = ( $ c ` l₁ )} (λ ( u , ( v , d ) )
        → no-RP-$ u v d) ks h
●-rn-go-0 {s} {loc} ks z ( m * nε ` l₁ ) h with rp? ( m * nε ` l₁ )
... | no ¬rl = ⊥-elim (¬rl ( ListU {m} {nε} {l₁} (anyTree m ∷ [])
          , ( ListU {m} {nε} {l₁} [] , GreedyOrder.sub
              (GreedyOrder.star-cons-nil {m} {l₁} {nε} {anyTree m} {[]}) ) ))
... | yes _  = goM-r0-0ʳ {l = ( m * nε ` l₁ )} {s} {loc} nothing ks _ h z
●-rn-go-0 {s} {loc} ks z ( a + b ` l₂ ) h with rp? ( a + b ` l₂ )
...   | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {l₂} {anyTree a} {anyTree b}) ) ))
...   | yes _  with ●-min-★rn-go {s} {loc} a (just ks) in e₂
...     | nothing = ●-rn-go-0 ks z a e₂
...     | just ka with ●-min-★rn-go {s} {suc loc} b (just ks) in e₃
...       | nothing = ●-rn-go-0 {s} {suc loc} ks z b e₃
...       | just kb with +-goM {l = ( a ● s ` loc )} {s = ( b ● s ` suc loc )}
                               {suc (suc loc)} (just ka) (just kb) in e₄
...         | just (inj₁ m)    = just≢nothing h
...         | just (inj₂ ¬nrp) = just≢nothing h
...         | nothing = goM-r0-0ʳ {l = ( a + b ` l₂ )} {s} {loc}
                              nothing ks _ h z
●-rn-go-0 {s} {loc} ks z ( x ● y ` l₂ ) h
    with ●-min-★rn-go {s} {loc} y (just ks) in e₁
...   | nothing = ●-rn-go-0 ks z y e₁
...   | just ksr with ●-min-★rn-go {s = ( y ● s ` loc )} {loc = l₂} x (just ksr) in e₂
...     | just (inj₁ m)    = just≢nothing h
...     | just (inj₂ ¬nrp) = just≢nothing h
...     | nothing = ●-rn-go-0 {s = ( y ● s ` loc )} {l₂} ksr
                      (●-rn-go-0-closure ks z y ksr e₁) x e₂

-- THE ORACLE FORM, and it is a strengthening of two row pieces at
--   once: `●-row★-rn` (whose hypothesis is the bridge's PUBLICATION,
--   read off the engine) and `●-row★-0ʳ` (which asks both children's
--   records to exist). Here the only hypothesis is the TEST on the
--   right factor's own record; `KnownM? l` is never asked about, and
--   the left's shape is not either.
●-row★-rn-0 : ∀ { l s : RE } { loc : ℕ }
  → ( z : zm? (KnownM? s) ≡ true )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-rn-0 {l} {s} {loc} z e with rp? l | KnownM? l | KnownM? s
... | no ¬rl  | _  | nothing = ¬f≡t z
... | no ¬rl  | _  | just ks = ●-go-≢nothing ¬rl ks e
... | yes rp  | kl | nothing = ¬f≡t z
... | yes rp  | kl | just ks with ●-goM {l} {s} {loc} kl (just ks) rp in g
...   | just m  = just≢nothing e
...   | nothing with ●-min-★rn-go {s} {loc} l (just ks) in h
...     | just m  = just≢nothing e
...     | nothing = ●-rn-go-0 ks z l h

-- THE ROW AT A PAIR-FREE LEFT: THE PUBLICATION RULE (83) ASKS FOR. A
--   language with no gap-zero pair cannot be reached by a zero-pair
--   rule, so at those nodes only a rule that PRODUCES a record can
--   settle the row — and the engine already has one, the `●` branch's
--   FIRST arm: when `rp? l` answers `no`, `KnownM?` (SumCompose §6)
--   evaluates the node as `●-go ¬rl (KnownM? s)`, and
--   that publishes at EITHER polarity of the right's verdict — an
--   `inj₁` record is lifted past the left by MinGap's `mgp-●ʳ`, an
--   `inj₂` verdict is composed by `inv-NRP-●`. So the right's MINIMUM
--   never enters: the only hypothesis is that its verdict EXISTS. It is
--   COMPLEMENTARY to `●-row★-rn-0` above: that one asks the ZERO TEST
--   and is good at ANY left, this one asks no test and is good only at a
--   pair-free left. `●-go-≢nothing` is this content at a fixed right
--   record; here it is the row. The `yes rp` arm needs no argument:
--   `rp?` DECIDES `RP`, and its `yes` branch carries the witness
--   (Descend builds it through `rp-●ˡ`/`rp-●ʳ` from a side's pair),
--   which is what the hypothesis rejects.
-- Used by: §7 (84) of `SumTests` (the (83) limit nodes, discharged).
●-row★-¬rp : ∀ { l s : RE } { loc : ℕ }
  → ( ¬rl : ¬ RP l )
  → ( p : is-just (KnownM? s) ≡ true )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-¬rp {l} {s} {loc} ¬rl p e
    with rp? l | KnownM? l | KnownM? s
...   | no ¬rl₂ | _  | just k = ●-go-≢nothing ¬rl₂ k e
...   | no ¬rl₂ | _  | nothing = ⊥-elim (¬f≡t p)
...   | yes rp  | _  | _ = ⊥-elim (¬rl rp)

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
-- Used by: ●-goM-r0-sf (the next lemma), then ●-goM-sf; KnownM?-sf.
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
... | just k₁ with zeroMin? k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing with ●-goM-d {l} {s} {loc} kl p in d
...     | just k = ⊥-elim (just≢nothing e)
...     | nothing = ●-goM-d-sf {l} {s} {loc} kl p d

●-goM-r-sf : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : Maybe ( KGap s ) ) → ( p : RP l )
  → ( e : ●-goM-r {l} {s} {loc} kl ks p ≡ nothing )
  → sfM-go ( l ● s ` loc ) ≡ nothing
●-goM-r-sf {l} {s} {loc} nothing ks p e with rp? s | flatVal? s
...   | no ¬rs | just ( n , fv ) = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | yes rp | _               = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
...   | no ¬rs | nothing         = ●-goM-r0-sf {l} {s} {loc} nothing ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₁ q)) ks p e with rp? s | flatVal? s
...   | no ¬rs | just ( n , fv )
    = ⊥-elim (just≢nothing e)
...   | yes rp | _
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
...   | no ¬rs | nothing
    = ●-goM-r0-sf {l} {s} {loc} (just (inj₁ q)) ks p e
●-goM-r-sf {l} {s} {loc} (just (inj₂ ¬ns)) ks p e with rp? s | flatVal? s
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
... | just k₁ with zeroMin? k₁
...   | just q  = ⊥-elim (just≢nothing e)
...   | nothing = ●-goM-r-sf {l} {s} {loc} (just k₁) ks p e

-- THE STAR-FREE TOTALITY: `KnownM?` publishes at EVERY star-free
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
-- Used by: KnownM-known-sf; the §7 (29) checks.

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

KnownM?-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : KnownM? r ≡ nothing ) → ⊥
KnownM?-sf ε sf ()
KnownM?-sf ( $ c ` loc ) sf ()
KnownM?-sf ( l + s ` loc ) (sf-+ sf-l sf-s) e
    with +-goM {l} {s} {loc} (KnownM? l) (KnownM? s)
...   | just k  = ⊥-elim (just≢nothing e)
...   | nothing = sfM-go-nothing ( l + s ` loc ) e (sf-+ sf-l sf-s)
KnownM?-sf ( l ● s ` loc ) (sf-● sf-l sf-s) e
    with rp? l | KnownM? l | KnownM? s
...   | no ¬rl | _ | ks = ●-go-known ¬rl ks e (sf-● sf-l sf-s)
...   | yes rp | kl | ks with ●-goM {l} {s} {loc} kl ks rp in goM
...     | just k  = ⊥-elim (just≢nothing e)
...     | nothing = sfM-go-nothing ( l ● s ` loc )
                      (●-goM-sf {l} {s} {loc} kl ks rp goM) (sf-● sf-l sf-s)
KnownM?-sf ( m * nε ` loc ) ()

-- ===== THE OTHER RIGHT-FACTOR CLASS: A PAIR-FREE, SINGLE-VALUED =====
-- ===== RIGHT, AND ITS RECORD HYPOTHESIS DISCHARGED — §7 (80) ========

-- (79) settled the row at a right whose record carries a gap-ZERO
--   minimum — a TEST on the record, so it says NOTHING about a right
--   whose verdict is the OTHER one, `inj₂ ¬ NRP s`: no related pair at
--   all. `●-row★-flat` already reaches such rights (SINGLE-VALUED:
--   `flatVal? s ≡ just n`, and PAIR-FREE: `rp? s ≡ no`), but it asks
--   for that right's record as a hypothesis (`hs`). Here the hypothesis
--   is DISCHARGED: the class test itself builds a `StarFree` witness —
--   `flatVal?` answers `just` only at `ε`, a letter, a `+` of two flat
--   parts or a `●` of two flat parts, and its star clause is a plain
--   `nothing`, i.e. exactly the star-free shapes (`flat?-sf`) — and the
--   star-free totality (`KnownM?-sf`) then publishes the record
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
-- Used by: §7 (80) of `SumTests`; the §6.5 audit (the residual, ONE
--   kind and no more).

-- THE TEST'S WITNESS. `flatVal?` is a recursion over the SYNTAX: no
--   clause for `*`, and the `+`/`●` clauses require BOTH parts to pass.
--   So a positive answer is a star-free regex — this is the FLAT CASE OF
--   THE STAR-FREE TOTALITY, and it needs no rule of the oracle. The
--   recursion hands the inner polarities over as EQUATIONS (`with … in e`
--   then `cong is-just`), because a with-pattern rewrites the scrutinee
--   only in types that already mention it, NOT in a goal created later by
--   elaborating a recursive call.
-- Used by: flat?-known.
flat?-sf : ∀ { s : RE } ( z : is-just (flatVal? s) ≡ true ) → StarFree s
flat?-sf {ε} z = sf-ε
flat?-sf { $ c ` loc } z = sf-$
flat?-sf { m * nε ` loc } z with flatVal? ( m * nε ` loc )
...   | nothing = ⊥-elim (¬f≡t z)
...   | just _  = ⊥-elim (¬f≡t z)
flat?-sf { l + s ` loc } z with flatVal? l in e₁
...   | nothing = ⊥-elim (¬f≡t z)
...   | just ( n₁ , fl ) with flatVal? s in e₂
...     | nothing = ⊥-elim (¬f≡t z)
...     | just ( n₂ , fs )
        = sf-+ (flat?-sf (cong is-just e₁)) (flat?-sf (cong is-just e₂))
flat?-sf { l ● s ` loc } z with flatVal? l in e₁
...   | nothing = ⊥-elim (¬f≡t z)
...   | just ( n₁ , fl ) with flatVal? s in e₂
...     | nothing = ⊥-elim (¬f≡t z)
...     | just ( n₂ , fs )
        = sf-● (flat?-sf (cong is-just e₁)) (flat?-sf (cong is-just e₂))

-- The corollary: a single-valued right ALWAYS gets a verdict. This is
--   what makes `hs` in `●-row★-flat` redundant.
-- Used by: ●-row★-flat-0.
flat?-known : ∀ { s : RE } ( z : is-just (flatVal? s) ≡ true )
  → ( e : KnownM? s ≡ nothing ) → ⊥
flat?-known {s} z e = KnownM?-sf s (flat?-sf z) e

-- THE ROW AT THIS CLASS, RIGHT-SIDE HYPOTHESIS FREE. The case tree is
--   `●-row★-flat`'s, unchanged: the arms that used `hs` now use
--   `flat?-known`, i.e. the class test itself. `hl` stays — see the
--   note above for why the bridge cannot take it here.
-- Used by: §7 (80) of `SumTests`.
●-row★-flat-0 : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( fv : is-just (flatVal? s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e
    with rp? l | KnownM? l | KnownM? s in e₃
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | no ¬rl | _ | nothing
      = ⊥-elim (flat?-known fv e₃)
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | no ¬rl | _ | just (inj₁ _)
      = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | no ¬rl | _ | just (inj₂ _)
      = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | nothing | _ = hl refl
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | nothing
      = ⊥-elim (flat?-known fv e₃)
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | nothing
      = ⊥-elim (flat?-known fv e₃)
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      with zeroMin? (inj₁ qL)
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | just q  = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing with rp? s | flatVal? s
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | yes rpW | _              = ¬t≡f ¬rs
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | nothing        = ¬f≡t fv
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      with rp? s | flatVal? s
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | yes rpW | _                = ¬t≡f ¬rs
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | nothing          = ¬f≡t fv
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | just ( n , fv₁ ) = just≢nothing e

-- THE CLASSES ARE DISJOINT, AND THAT IS WHY `hl` STAYS: a pair-free
--   right's verdict is an `inj₂`, so the zero test — the whole engine of
--   (79) — cannot start. An `inj₁` verdict would itself carry a related
--   pair, which is what `¬rs` refutes.
-- Used by: §7 (80) of `SumTests`.
flat?-¬zm : ∀ { s : RE } ( fv : is-just (flatVal? s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false ) → zm? (KnownM? s) ≡ false
flat?-¬zm {s} fv ¬rs with rp? s | KnownM? s
... | yes rp | _              = ⊥-elim (¬t≡f ¬rs)
... | no ¬rp | nothing        = refl
... | no ¬rp | just (inj₂ _) = refl
... | no ¬rp | just (inj₁ ( p , _ ))
      = ⊥-elim (¬rp (proj₁ p , (proj₁ (proj₂ p)
        , proj₁ (proj₂ (proj₂ p)))))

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
--   then pads through ANY spine above it and `zeroMin?-yes` turns back
--   into the engine's test (`zm?-class`).
--   THE CLASS IS DECIDABLE AND IT IS THE ENGINE'S OWN: `per?` packages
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
-- Used by: §7 (81) of `SumTests`; the §6.5 audit (the residual, and
--   the class that reaches it).

-- THE CLASS: the right's window language has a period `p ≥ 1` with a
--   member `b` and all of `b + p · m` — `Semilinear Side-pmp`, the
--   datum the (63) construction consumes. Inhabiting it PROVES the
--   language unbounded, so it is disjoint from a bound by meaning
--   (`Periodic-¬bdd`). THE CLASS, NOT THE TEST, IS THE HYPOTHESIS of
--   the rule below: (82) adds the introduction rules that make it
--   available where `per?` cannot decide it.
-- Used by: per?-witness, ZeroGap-★per, Periodic-●ˡ/●ʳ/+ˡ/+ʳ,
--   Periodic-¬bdd, Periodic-★.
Periodic : RE → Set
Periodic s = Side-pmp (lenSL s)

-- THE TEST: the two calls the search rule `●-min-★meet-go` reads, in
--   one package. `nothing` means the engine cannot see a period — at a
--   BOUNDED side (`side-form?` answers `inj₂`) it deliberately declines
--   and (62)/(69) decide there.
-- Used by: per?-witness; §7 (81) of `SumTests`.
per? : ( s : RE ) → Maybe (Periodic s)
per? s with Sem-side (lenSL s)
... | nothing    = nothing
... | just sd with side-form? sd
...   | inj₁ D   = just D
...   | inj₂ _   = nothing

-- the test ⟶ the class. Splitting a value BOUND IN THE HYPOTHESIS is
--   what makes this statable: `z` mentions the call, so its type is
--   rewritten. A Bool copy of the test would not be (the (80) lesson).
--   MEASURED LIMIT: the with-abstraction makes the ARGUMENT's expected
--   type the with-APPLICATION `is-just (per? s | Sem-side …)`, and a
--   defined call does not unify with it, so an instance has to PIN the
--   right (`per?-witness {s = r32-d2★} …`) — see §7 (81).
-- Used by: ZeroGap-★per instances in §7 (81).
per?-witness : ∀ { s : RE } ( z : is-just (per? s) ≡ true ) → Periodic s
per?-witness {s} z with per? s
... | just D  = D
... | nothing = ⊥-elim (¬f≡t z)

-- the same reading of the engine's `Dec`, for the body's pair-freeness
--   the rule asks. NOTE (measured): splitting the CALL of a concrete
--   regex does not do this — `with rp? r34-d2` keeps the abstract
--   `yes` case (`CoverageIssue: Dec.constructor does (Nullary.ofʸ a)`),
--   because with-abstraction never evaluates the decision; only a
--   variable argument gets the hypothesis rewritten.
-- Used by: the ZeroGap-★per instances in §7 (81).
¬rp-witness : ∀ { r : RE } ( d : Dec (RP r) )
  → ( z : is-yes? d ≡ false ) → ¬ RP r
¬rp-witness {r} d z with d
... | no ¬rp = ¬rp
... | yes rp = ⊥-elim (¬t≡f z)

-- THE CLASS RULE: a periodic right under a star over a pair-free body
--   puts the NODE in (79)'s class. This is the (63) construction —
--   `meet-pmp` turns the period into a pump pair of the cat, and
--   `meet-cat-pair` needs the body's pairs absent, which is exactly
--   the hypothesis. Nothing about the node's record is asked: a
--   gap-zero PAIR is the claim, and (79) already showed a record of
--   such a language passes the engine's zero test.
-- Used by: §7 (81) of `SumTests`.
ZeroGap-★per : ∀ { m s : RE } { loc₂ loc : ℕ }
  → ( nε : ε∉ m ) → ( ¬rp : ¬ RP m ) → Periodic s
  → ZeroGap ( ( m * nε ` loc₂ ) ● s ` loc )
ZeroGap-★per {m} {s} {loc₂} {loc} nε ¬rp D
    = meet-cat-pair {r = m} {s} {nε} {loc = loc₂} {loc₂ = loc}
        ( λ u v der → ¬rp ( u , ( v , der ) ) )
        (meet-pmp {r = m} {nε} {loc = loc₂} (lb-minVal m nε) (lenSL s) D)

-- and the ENGINE half of the chain: at a published record of a
--   gap-zero language the zero test passes — so (79)'s corollary
--   `●-row★-rn-0` fires at every node above, with no measurement of
--   the verdict and no hypothesis about that node's left.
-- Used by: §7 (81) of `SumTests`.
zm?-class : ∀ { r : RE } { p : MGP r } → ZeroGap r
  → ( e : KnownM? r ≡ just (inj₁ p) ) → zm? (KnownM? r) ≡ true
zm?-class {r} {p} z e rewrite e = zeroMin?-yes p z



-- ===== THE CLASS IS CLOSED, AND IT IS CREATED AT A STAR — THE ======
-- ===== RIGHTS THAT HAVE NO SIDE (Semilinear §9) — §7 (82) ==========

-- (81) introduced `Periodic` together with the test `per?`, and every
--   §7 (81) instance went through that test. That emphasis was WRONG,
--   and (82) measures why: `per?` is PARTIAL. `Sem-side` declines a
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
-- Used by: §7 (82) of `SumTests`; the §6.5 audit.

-- CLOSED: a period on EITHER factor is a period on the node — the
--   window of a `+` or a `●` inherits the pump of a part (Semilinear
--   `∪-lift`/`⊕-lift`). This is what gives a COMPOUND right its class
--   from a FACTOR instead of from a test about itself: §7 (82) derives
--   the class of the (64) family's `g64-R3 = g64-R3★ ● ( c ● d )` from
--   the star factor, and the zero pair at the node follows.
-- Used by: §7 (82) of `SumTests`.
Periodic-●ˡ : ∀ { l s : RE } { loc : ℕ }
  → Periodic l → Periodic ( l ● s ` loc )
Periodic-●ˡ D = ⊕-liftˡ D

Periodic-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → Periodic s → Periodic ( l ● s ` loc )
Periodic-●ʳ D = ⊕-liftʳ D

Periodic-+ˡ : ∀ { l s : RE } { loc : ℕ }
  → Periodic l → Periodic ( l + s ` loc )
Periodic-+ˡ D = ∪-liftˡ D

Periodic-+ʳ : ∀ { l s : RE } { loc : ℕ }
  → Periodic s → Periodic ( l + s ` loc )
Periodic-+ʳ D = ∪-liftʳ D

-- DISJOINT FROM A BOUND, BY MEANING. (81) MEASURED that no bounded
--   right passes `per?` and that the two classes never meet; this is
--   the reason, and it says more than the test: a language with a
--   period carries members above every bound, so NO bound object
--   (`Semilinear Side-bdd`) can hold for it. §7 (82) uses it at a
--   letter, the smallest bounded language.
-- Used by: §7 (82) of `SumTests`.
Periodic-¬bdd : ∀ { s : RE } → Periodic s → ¬ Side-bdd (lenSL s)
Periodic-¬bdd {s} ( suc q , ( _ , ( b , ( _ , step ) ) ) ) ( p' , bnd )
  = ¬lb
  where
  u : suc p' Nat.≤ suc q Nat.* suc p'
  u = subst ( λ z → suc p' Nat.≤ z ) (sym (suc-*-≡ q (suc p')))
          (m≤m+n (suc p') (q Nat.* suc p'))
  v : suc q Nat.* suc p' Nat.≤ b Nat.+ suc q Nat.* suc p'
  v = m≤n+m (suc q Nat.* suc p') b
  w : b Nat.+ suc q Nat.* suc p' Nat.≤ p'
  w = bnd (b Nat.+ suc q Nat.* suc p') (step (suc p'))
  ¬lb : ⊥
  ¬lb = <-irrefl refl (≤-trans u (≤-trans v w))

-- CREATED AT A STAR: the hypothesis is the package `posVal` returns —
--   a member of the BODY at a positive length. `repl` repeats that
--   length, `AllP-repl`/`Tot-repl` make the repetition a multiset of
--   the body, and `addP≡*`/`suc-*-≡`/`*-comm` put its total in the
--   period form. NO SIDE IS ASKED anywhere: this is exactly the case
--   `Sem-side` declines, so it reaches the §9 rights `per?` cannot see.
--   The period it produces is the member's own length — the pump a star
--   of a positive-member body has.
-- Used by: ZeroGap-★★; §7 (82) of `SumTests`.
Periodic-★ : ∀ { m : RE } { loc : ℕ } ( nε : ε∉ m )
  → ( d : Σ[ p ∈ ℕ ] ( Sem (lenSL m) p × zero < p ) )
  → Periodic ( m * nε ` loc )
Periodic-★ {m} {loc} nε ( p , ( hp , p+ ) )
  = ( p , ( p+ , ( p , ( base , step ) ) ) )
  where
  A : SL
  A = lenSL m
  base : Sem (mon A) p
  base = subst ( Sem (mon A) ) (+-identityʳ p)
           ( ( p ∷ [] , ( (AllP._∷_ hp AllP.[]) , Tot.cons Tot.nil ) ) )
  step : ( mk : ℕ ) → Sem (mon A) (p Nat.+ p Nat.* mk)
  step mk = subst ( Sem (mon A) )
            ( trans (addP≡* p (suc mk))
              ( trans (suc-*-≡ mk p) (cong ( p Nat.+_ ) (*-comm mk p)) ) )
            ( ( repl p (suc mk)
              , ( AllP-repl p (suc mk) hp , Tot-repl p (suc mk) ) ) )

-- THE COMPOSED RULE, stated once so no instance has to rebuild it: at a
--   STAR LEFT over a pair-free body and a STAR RIGHT with a positive
--   body value, the NODE is a gap-zero language. Nothing is asked about
--   the right's side, its record, or its verdict — so the (79) chain
--   (`ZeroGap-●ʳ` up any spine, `zm?-class`, `●-row★-rn-0`) discharges
--   the row above. HONEST LIMIT, measured at `g82-arm-R2` in §7 (82)
--   and already at (81)'s `g81-arm-S3`: the left's SHAPE is a
--   hypothesis, and at a letter left the (63) arm's own verdict is
--   `nothing`. (83) says what that limit IS: at a pair-free left the
--   class is the RIGHT'S (`ZeroGap-●-inv`), and a kind-(iii) right has
--   no zero pair at all — so the rule is not missing a case, and at
--   such a node no zero-pair construction can help.
-- Used by: §7 (82) of `SumTests`.
ZeroGap-★★ : ∀ { m s : RE } { loc₂ loc₃ loc : ℕ }
  → ( nεm : ε∉ m ) → ( ¬rp : ¬ RP m ) → ( nεs : ε∉ s )
  → ( d : Σ[ p ∈ ℕ ] ( Sem (lenSL s) p × zero < p ) )
  → ZeroGap ( ( m * nεm ` loc₂ ) ● ( s * nεs ` loc₃ ) ` loc )
ZeroGap-★★ {m} {s} {loc₂} {loc₃} {loc} nεm ¬rp nεs d
  = ZeroGap-★per {m} {s * nεs ` loc₃} {loc₂} {loc} nεm ¬rp
      (Periodic-★ {s} {loc₃} nεs d)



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
--   the test is false exactly when no zero pair exists (`zeroMin?-no`
--   below, the negative of (79)'s `zeroMin?-yes`) — so at a pair-free
--   left such a node is NOT in (79)'s class, and its engine test is
--   provably false (`zm?-no`). The arm's decline at those nodes is the
--   truth about the language, not a gap in the criterion: no extension
--   of the zero-pair construction reaches them, and a discharge of
--   `Row★-core-free` there must come from a rule that PUBLISHES a
--   record (the (80) route), not from a zero pair.
-- Used by: §7 (83) of `SumTests`; the §6.5 audit.

-- THE REFLECTION.
ZeroGap-●-inv : ∀ { l s : RE } { loc : ℕ } → ( ¬rl : ¬ RP l )
  → ZeroGap ( l ● s ` loc ) → ZeroGap s
ZeroGap-●-inv {l} {s} {loc} ¬rl ( q , eq ) = q₂ , ≤-antisym g≤₀ z≤n
  where
  w : Σ[ q₂ ∈ NRP s ] (gapP s (proj₁ q₂ , proj₁ (proj₂ q₂))
        Nat.≤ gapP ( l ● s ` loc ) ( proj₁ q , proj₁ (proj₂ q) ))
  w = inv-NRP-● {l} {s} {loc} ¬rl q
  q₂ : NRP s
  q₂ = proj₁ w
  g≤₀ : gapP s (proj₁ q₂ , proj₁ (proj₂ q₂)) Nat.≤ zero
  g≤₀ = subst ( λ z → gapP s (proj₁ q₂ , proj₁ (proj₂ q₂)) Nat.≤ z )
          eq (proj₂ w)

-- THE OTHER LEFT IS NOT A REFLECTION, AND HERE IS THE RIGHT STATEMENT.
--   The hypothesis `¬ RP l` above is not a technicality: §7 (85) of
--   `SumTests` measures a node whose LEFT IS RELATED (` ( (b●b) + b ) `)
--   and whose right has no ordered pair at all: the NODE is in the class
--   (`g85-zm-n`, kind (ii)) while NEITHER factor is (`g85-¬zg-l` from a
--   pair at gap 1, `g85-¬zg-s` from an empty verdict, both by
--   `zeroMin?-no` at the engine's own verdict). So "the class at a `●`
--   node is a property of its factors" is FALSE, and the reading has to
--   be replaced by a CONSTRUCTION. It is the MGP twin of the DGP rule
--   `dgp-●-fit` (SumCompose §6): a pair of the LEFT at gap g together
--   with TWO trees of the RIGHT whose lengths differ by g is a zero pair
--   of the node. `seq₁` asks nothing of the right components — what
--   `nrp-●ˡ-pad` survives by repeating one tree, this rule USES their
--   difference (MinGap `nrp-●ˡ-fit`/`gap-●ˡ-fit`). Read against (83):
--   the `seq₁` branch that `¬ RP l` rules out is exactly the branch that
--   can CARRY a gap, so at a RELATED left the node's class is neither
--   the left's nor the right's.
-- Used by: §7 (85) of `SumTests`.
ZeroGap-●-fit : ∀ { l s : RE } { loc : ℕ }
  → ( p : NRP l )
  → ( u₂ v₂ : U s )
  → ( eq : length (proj₁ (flat {s} v₂))
           ≡ gapP l ( proj₁ p , proj₁ (proj₂ p) )
               Nat.+ length (proj₁ (flat {s} u₂)) )
  → ZeroGap ( l ● s ` loc )
ZeroGap-●-fit {l} {s} {loc} p u₂ v₂ eq
  = nrp-●ˡ-fit {l} {s} {loc} {u₂} {v₂} p eq
    , gap-●ˡ-fit {l} {s} {loc} {u₂} {v₂} p eq

-- THE TEST, NEGATIVE: at a verdict the zero test is false exactly when
--   no zero pair exists (`zeroMin?-witness` and `zeroMin?-yes` are the
--   two directions; the `inj₂` verdict has no pair at all). So the
--   engine's bit and the class agree in BOTH polarities — (80)'s
--   `flat?-¬zm` and (79)'s `zm?-class` were only half of it.
-- Used by: §7 (83) of `SumTests`.
zeroMin?-no : ∀ { r : RE } ( ks : KGap r )
  → ( z : is-just (zeroMin? { r } ks) ≡ false ) → ¬ ZeroGap r
zeroMin?-no {r} (inj₁ p) z ( q , eq )
  = ¬f≡t (trans (sym z) (zeroMin?-yes p ( q , eq )))
zeroMin?-no {r} (inj₂ ¬nrp) z ( q , eq ) = ¬nrp q

zeroMin?-no-2 : ∀ { r : RE } ( ks : KGap r ) → ¬ ZeroGap r
  → is-just (zeroMin? { r } ks) ≡ false
zeroMin?-no-2 {r} (inj₁ p) ¬zg with keyN { r } (proj₁ p) ≤? zero
... | yes p₀ = ⊥-elim (¬zg ( proj₁ p , ≤-antisym p₀ z≤n ))
... | no ¬p₀ = refl
zeroMin?-no-2 {r} (inj₂ ¬nrp) ¬zg = refl

-- and at the record as the engine hands it out (`Maybe` level), which
--   is the form the row's corollaries consume.
zm?-no : ∀ { r : RE } ( kr : Maybe ( KGap r ) ) → ¬ ZeroGap r
  → zm? kr ≡ false
zm?-no nothing  ¬zg = refl
zm?-no (just k) ¬zg = zeroMin?-no-2 k ¬zg



-- The reduction, SHARPENED: one hypothesis, and it is asked ONLY AT A
--   `●` NODE THAT CONTAINS A STAR. `KnownM?-sf` closes every
--   star-free regex, `sf?` decides star-freeness, and the `+` row is
--   the theorem `+-row` — so the induction needs the related-left row
--   only where `sf? ( l ● s ` loc ) ≡ no ¬sf`. Read against the
--   star-position analysis of §8: a don't-know is a `●` node with a
--   RELATED left and A STAR SOMEWHERE IN IT, and nothing else.
-- Used by: `dec-Short?-known` (§6.5, THE BRIDGE below — the row's one
--   live use in this file); §8 (the reduced open item); §7 (29) of
--   `SumTests` names the shape its row hypothesis has to cover.
KnownM-known-sf :
    ( ●-row★ : ∀ { l s : RE } { loc : ℕ }
      → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
      → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
      → ( ks : Maybe ( KGap s ) )
      → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
      → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
      → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥ )
  → ( r : RE ) → ( e : KnownM? r ≡ nothing ) → ⊥
KnownM-known-sf ●-row★ ε ()
KnownM-known-sf ●-row★ ( $ c ` loc ) ()
KnownM-known-sf ●-row★ ( l + s ` loc ) e
  = +-row (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( l ● s ` loc ) e with sf? ( l ● s ` loc )
... | yes sf = KnownM?-sf ( l ● s ` loc ) sf e
... | no ¬sf = ●-row★ ¬sf (rp? l) (KnownM? l) (KnownM? s)
                 (KnownM-known-sf ●-row★ l) (KnownM-known-sf ●-row★ s) e
KnownM-known-sf ●-row★ ( m * nε ` loc ) e = ★-knownM m nε loc e

-- ===== THE BRIDGE: ORACLE TOTALITY ⟶ THE HEADLINE =====

-- The row, NAMED. Until now the hypothesis existed only as the inline
--   binder of `KnownM-known-sf`; writing it as a type makes it an
--   object one can quantify over, and this is verbatim that binder's
--   type. `KnownM-known` (§6, below) still carries the older,
--   un-star-restricted form of the same shape as its `●-row` binder.
--   FOUR INSTANCES OF THIS TYPE ARE THEOREMS and need no argument:
--   `●-row★-0ˡ`, `●-row★-0ʳ`, `●-row★-flat` above, one per shape the
--   `●` clause reads off `kl`/`ks` and the tests `flatVal?`/`rp?`
--   before any scan rule, and `●-row★-rn` for the re-association
--   bridge. What is left is ONE conjunction: `●-goM` IS the whole
--   record-level rule list and `KnownM?`'s `●` clause runs the bridge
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
--   `Row★-core-all`, below the capstone). `dec-Short?-known`/`dec-Iso?-known`
--   consume the row and therefore consume the reduce.
-- Used by: dec-Short?-known, dec-Iso?-known.
●-Row★ : Set
●-Row★ = ∀ { l s : RE } { loc : ℕ }
  → ( ¬sf : ¬ StarFree ( l ● s ` loc ) )
  → ( rl : Dec ( RP l ) ) → ( kl : Maybe ( KGap l ) )
  → ( ks : Maybe ( KGap s ) )
  → ( hl : ( KnownM? l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( e : KnownM? ( l ● s ` loc ) ≡ nothing ) → ⊥

-- THE ROW REDUCED TO ONE NAMED RESIDUAL (this increment). Unfolding
--   `KnownM?`'s `●` clause ONE with-level at a time (the shape of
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
-- Used by: §8 (the open item, one type — CLOSED (124) by
--   `Row★-core-all`, the shape dispatch below the capstone).
--   THE SHARPENED FORM of this
--   residual — the same ask with ONE hypothesis, the bridge declining
--   — is `Row★-core-free` below, with `●-row★-reduce-free`.
●-row★-reduce : Row★-core → ●-Row★
●-row★-reduce core {l} {s} {loc} ¬sf rl kl ks hl hs e
    with rp? l | KnownM? l | KnownM? s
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

-- THE RESIDUAL LOCALIZED: WHERE THE LEFT'S RECORD CAN MATTER (this
--   increment). Reading the chain the residual talks about, the left's
--   record `kl` reaches the computation through EXACTLY THREE PLACES:
--   * `●-goM`'s FIRST arm, `zeroMin? kl` → `mgp-●-0` (a zero minimum of
--     the left settles the node through `seq₁`);
--   * `●-goM-r`'s exact lift `●-goM-flat`, reached when the right is
--     PAIR-FREE and SINGLE-VALUED (`rp? s ≡ no`, `flatVal? s ≡ just`):
--     at a PUBLISHED `kl` this arm publishes in BOTH polarities, so it
--     never declines at a record-carrying left;
--   * `●-dist`'s PAIR POOL: `min-rp kl` puts the record's MINIMAL pair
--     in front of the pair the `RP` witness itself carries.
--   NOTHING ELSE READS `kl`: the distance rule's companions `●-goM-★`
--   and `sfM-go`, the five record rules `●-min-★-go`/`-seq-go`/
--   `●-min-★tail-go`/`●-min-★spine-go`/`●-min-★meet-go` take `l` and
--   `ks` only, and `●-min-pair-go`'s `kl` argument is UNUSED in its
--   body. Note `●-dist` at `kl ≡ nothing` still RUNS, with the witness
--   pair — which is exactly what the bridge does (its base clause and
--   its `+` fallback both call `●-goM-r0 … nothing ks rl`, the list
--   with the left's record thrown away). So a don't-know whose left has
--   NO zero minimum and whose right is not single-valued-pair-free is a
--   don't-know of ONE KIND: the distance rule declines even though it
--   holds the record's minimal pair — while the bridge declines with
--   the witness pair alone. THE LOCALIZED TYPE (the two extra
--   hypotheses are those shape tests, named as the calls themselves):
-- THE RESIDUAL RUNS WITHOUT THE LEFT'S RECORD (this increment). Reading
--   the chain arm by arm, the left's record `kl` reaches the
--   computation through exactly THREE places, and nothing else:
--   * `●-goM`'s FIRST arm, `zeroMin? kl` → `mgp-●-0` (a zero minimum of
--     the left settles the node through `seq₁`) — the shape
--     `●-row★-0ˡ` already proves as a theorem;
--   * `●-goM-r`'s exact lift `●-goM-flat`, reached when the right is
--     PAIR-FREE and SINGLE-VALUED, and TOTAL at a published `kl` (both
--     polarities of `KGap l` publish) — the shape `●-row★-flat`
--     already proves;
--   * `●-dist`'s PAIR POOL: `min-rp kl` puts the record's MINIMAL pair
--     in front of the pair the `RP` witness carries; `●-or` keeps the
--     first answer and falls through on `nothing`, so a record can only
--     ADD answers — the witness pair is always tried (`●-or-second`).
--   Everything else is record-free by signature: `●-goM-★` and `sfM-go`
--   take `l` alone, the five §6.2 rules `●-min-★-go`/`●-min-★seq-go`/
--   `●-min-★tail-go`/`●-min-★spine-go`/`●-min-★meet-go` take `l` and
--   `ks`, and `●-min-pair-go`'s record argument is UNUSED (its own
--   theorem below). THE BRIDGE IS THE CHAIN AT NO RECORD: its base
--   clause (`| yes rl`) and its `+` fallback both call `●-goM-r0 …
--   nothing ks rl`, and it never receives the left's record at all. So
--   the don't-know the engine can still reach is witnessed by ONE
--   decline — the bridge's — and the residual sharpens to that:
--   (78)+(79) LOCALIZE THE RIGHT SIDE. The class of right RECORDS
--   whose minimum sits at LONG-GAP ZERO (`zeroMin? ks`, a test) is
--   settled there, bridge and all, AT EVERY LEFT (`●-rn-go-0`,
--   `●-row★-rn-0`): the class is invariant under the bridge's `+`
--   descent (both calls read the same `s`) and under its `●` step,
--   where the right factor is a record the engine PRODUCES — that step
--   goes through the semantic form (`ZeroGap`, `ZeroGap-●ʳ`,
--   `zeroMin?-yes`, `●-rn-go-0-closure`). So what `Row★-core-free`
--   still asks about is ONE KIND: a decline at a right whose minimum
--   is POSITIVE. The limit is real — a bare star is outside the class
--   (`g78-z-bare`) — and it is not a counterexample: no LEFT shape is
--   excluded any more, and every `●` node over a class right publishes,
--   the `●`-rooted ones of the (34) family included.
--   (80) CLOSES THE OTHER SIDE OF THE CASE ANALYSIS, so the sentence
--   above is now a CLASSIFICATION and not a hope: a right factor's
--   verdict is one of THREE kinds — (i) `inj₂`, no related pair; (ii)
--   `inj₁` with a gap-ZERO minimum; (iii) `inj₁` with a POSITIVE
--   minimum. (ii) is (79). (i) is settled by `●-row★-flat-0`, whose
--   right-side content is the TEST alone (`flatVal? s ≡ just`, `rp? s ≡
--   no`): the test builds star-freeness (`flat?-sf`), the star-free
--   totality publishes the record (`flat?-known`), and the two classes
--   are provably DISJOINT (`flat?-¬zm`) — which is also why (i) keeps
--   the left's record hypothesis and (ii) does not: at an `inj₂` the
--   zero test, and so the bridge, cannot start. So the row needs
--   `Row★-core-free` at kind (iii) ONLY — at (i) the record-level chain
--   publishes through `●-goM-flat` and at (ii) the bridge does — and
--   §7 (80) computes the kind of every right factor the batteries use
--   (`g80-kind`).
--   (81) REACHES INTO (iii), FROM THE OTHER SIDE OF THE NODE. A
--   positive minimum IN THE RIGHT stops the bridge, but it is no
--   obstacle if the NODE gets a zero pair of its own: the (63)
--   construction gives one whenever the right's WINDOW LANGUAGE has a
--   period with a member (`Periodic`, decided by `per?` — the very pair
--   of calls `●-min-★meet-go` reads) and the left is ` m ★ ` with `m`
--   pair-free (`ZeroGap-★per`). The node is then in (79)'s class: its
--   record passes the zero test (`zm?-class`), and every node above it
--   is discharged by `●-row★-rn-0` with no hypothesis about that left
--   (§7 (81): the (32)/(33) family's `r32-d2★ ● r32-d2★` and the (64)
--   family's two UNBOUNDED nodes). MEASURED COVERAGE, `g81-map`: all
--   three kind-(iii) rights the batteries use are IN this class, every
--   (80) right is OUT of it (a period on a bounded window language is
--   impossible — the class boundary is (69)'s boundary), and the two
--   classes overlap only at kind (ii). THE LIMIT, MEASURED TOO: the
--   rule reads the LEFT's shape as much as the right's class — at the
--   same periodic right under a LETTER left (`r32-S3`) the arm's own
--   verdict is `nothing` (`g81-arm-S3`). So kind (iii) is discharged
--   under a star-over-pair-free-body left, and the row is still asked
--   at a positive-minimum right under any other left.
--   (83) SHOWS THAT LAST SENTENCE IS PARTLY WRONG, AND WHERE IT IS RIGHT.
--   At a PAIR-FREE left the class does not need a rule: it REFLECTS
--   (`ZeroGap-●-inv`, from MinGap `inv-NRP-●` — the pair at the node
--   re-reads as a pair of the right, its gap not increased, because the
--   other branch would be a related pair of the left). With (79)'s
--   padding that is an EQUIVALENCE: at a pair-free left the node is in
--   the class exactly when the right is. And a kind-(iii) right has no
--   zero pair AT ALL — its test is false and the test is false exactly
--   when no zero pair exists (`zeroMin?-no`). So at a pair-free left
--   such a node is PROVABLY outside the class, the engine test there is
--   provably false, and §7 (83)'s table computes it: at one letter left
--   the node's test reproduces the right's own class bit (0 for the
--   kind-(iii) and thin rights, 1 for every class right INCLUDING the
--   (82) no-side star). The open cell is therefore NOT "a stronger
--   zero-pair construction is missing": no such construction reaches
--   those nodes. What is open is a PUBLICATION question — which rule
--   publishes a record at a node whose language has no gap-zero pair.
--   (82) REMOVES THE QUALIFICATION ON THE RIGHT. `per?` is a PARTIAL
--   test of the class: `Sem-side` declines a star whose body's own side
--   was declined (Semilinear §9, `mc2-none`) and such a right is not
--   bounded either — `g82-codeB` computes the pair (side, bounded) for
--   every right the batteries use and the digit for NO SIDE AND NO BOUND
--   is not empty (two rights read it; the split is not a case split). At
--   such a right neither (69) nor (81)'s test applies. The CLASS is
--   nevertheless there: it is CLOSED under `●`/`+` (`Periodic-●ˡ/●ʳ/+ˡ/+ʳ`)
--   and CREATED at a star from the engine's positive-value decision
--   (`Periodic-★`, from `posVal` — the period of a star is the length of
--   any positive member of its body), and composed (`ZeroGap-★★`) that
--   is a rule about NODE SHAPES: star over a pair-free body, ANY star
--   right with a positive body value, and the node is in (79)'s class —
--   no side, no record, no verdict of the right is read anywhere. §7 (82)
--   runs it at Semilinear's own `mc2` and at a second no-side star built
--   there, deriving the zero pair, the record's zero test and the row
--   discharge at both. `Periodic-¬bdd` also promotes (81)'s measured
--   disjointness to a theorem. THE LIMIT IS THE SAME ONE, measured again
--   at `g82-arm-R2`: the right's class is now free to construct, the
--   LEFT's shape is still a hypothesis.
--   (84) ANSWERS THE PUBLICATION QUESTION AT A PAIR-FREE LEFT, AND THE
--   ANSWER IS THE `●` CLAUSE'S FIRST ARM. At a left the `rp?` test
--   declines, `KnownM?` (§6) evaluates the node as `●-go ¬rl (KnownM? s)`,
--   and that publishes at EITHER polarity of the right's verdict:
--   MinGap's `mgp-●ʳ` lifts an `inj₁` record past the left,
--   `inv-NRP-●` composes an `inj₂` verdict. The right's MINIMUM is never
--   read, so the row there needs only that its verdict EXISTS
--   (`●-row★-¬rp`); its `yes rp` arm needs no argument either, that
--   branch of `rp?` carrying an `RP l` witness the hypothesis rejects.
--   It is the exact complement
--   of `●-row★-rn-0` — that one asks the ZERO TEST at ANY left, this
--   one asks no test at a pair-free left. So the (83) nodes ARE settled:
--   §7 (84) discharges their four rows and computes the (80) KIND at
--   them, and through a pair-free left the verdict is REPRODUCED digit
--   for digit (`g84-codeR ≡ g84-codeN ≡ 3331222`) — kind (iii)
--   included, those `3`s being records whose minimum is POSITIVE at
--   nodes (83) proved carry no gap-zero pair. THE OPEN CELL IS
--   UNCHANGED, and it is a law question, not a missing publication: the
--   lemma's hypothesis fails at a left WITH an ordered pair, and §7 (84)
--   measures that such a node publishes too, with a positive minimum
--   (`g84-rp-L1`, `g84-kind-L1`) — which arm answers there is not read
--   in this battery. So what `Row★-core-free` is asked for is the
--   bridge's decline at a RELATED left over a kind-(iii) right, where
--   every node probed so far does publish.
--   (85) PUTS AN EDGE ON BOTH SIDES OF THAT CELL, AND NEITHER EDGE IS
--   A ZERO PAIR. THE CLASS SIDE: the (83) reflection has NO extension
--   past pair-free lefts, and §7 (85) measures the node that proves it
--   — left RELATED (kind (iii), its own minimum at gap 1), right
--   PAIR-FREE (kind (i), no ordered pair at all), node IN the class
--   (kind (ii), its zero test true), both factors provably outside
--   (`zeroMin?-no` at each), all three regexes star-free, so no star
--   rule of (79)/(81)/(82) is involved and the search at the node is
--   the complete finite one. What produces that zero pair is a RULE,
--   `ZeroGap-●-fit`: a pair of the LEFT at gap g together with TWO
--   trees of the RIGHT whose lengths differ by g is a zero pair of the
--   node, because `seq₁` puts NO condition on the right components and
--   their length difference enters the gap (MinGap `nrp-●ˡ-fit`/
--   `gap-●ˡ-fit`, the MGP twin of the long-gap fit rule `dgp-●-fit`).
--   So the branch `¬ RP l` excludes is exactly the branch that can
--   CARRY a gap, and at a related left the node's class is neither the
--   left's nor the right's. THE PUBLICATION SIDE, at the one
--   related-left node of (84): the bridge PUBLISHES there — measured,
--   and DERIVED through the §6.2-sexies DIST law `●-min-★rn-sum-pub`
--   from its two legs, each a pair-free regex over a star where
--   `mgp-●ʳ` publishes — so the `h` below is FALSE at that node and its
--   row is discharged. The nine-rule mask there is `479`: both zero
--   tests, the exact-distance block, the (63) criterion arm and all four
--   star scans decline, and the ONE arm that answers is `●-min-pair-go`,
--   the §6.3 PAIR-SET pool. Nothing in this battery declines at the
--   bridge, and no law about it at a related left is known.
--   (86) NARROWS THE CELL BY A LAW THAT USES NO DATA AT ALL: over a
--   left with NO ordered pair the bridge ALWAYS publishes, and what it
--   publishes is the right's OWN minimum (`●-min-★rn-go-¬rp`, with the
--   `●`-node helper `●-min-★rn-go-●`). At ε and letters `rp?` answers
--   `no` and the bridge's clause IS `●-go`, which `mgp-●ʳ` forwards;
--   the induction has NO `+` or `*` case because the hypothesis FAILS
--   there - `rp?` answers `yes` at every `+` (the cross pair) and
--   every `*` (the star-cons-nil pair) - so the pair-free lefts are
--   exactly ε, the letters, and `●` of such. §7 (86) reads the (84)
--   family as CLASS data: `r32-L1` IS related - always, by the cross
--   pair - but its two legs are the (85) pair-free regexes, so
--   `●-min-★rn-go-+¬rp` derives the (84) bridge bit from the LEGS'
--   pair-freeness instead of their (75) records, and `●-row★-rn-+`
--   REFUTES the `h` below at that whole class. The law then runs at a
--   NEW location over a left whose own structure is pair-free - a
--   `●`-chain of the two (84) legs: the full machine publishes at it,
--   the bridge publishes by the law, and the law's WITNESS is the
--   record the bridge prints. The cell `Row★-core-free` now asks
--   about is a left related THROUGH ITS OWN STRUCTURE - a `●` with a
--   related factor, or a `+` with a related leg. Nothing in any
--   battery declines there either.
--   (87) READS THE BASE CLAUSE AND SHOWS THE FIT IS ALREADY RUNNING.
--   At a left that is NO LONGER a `●` or a `+` the bridge IS the
--   plain chain `●-goM-r0` with the left's status DON'T-KNOW - the
--   clause verbatim, spelled at an instance into a `refl` equation
--   (§7 (87) `g87-base-i`); the general form with an ARBITRARY chain
--   witness is FALSE, the chain reads its witness (probe-measured
--   `UnequalTerms`). And the chain does NOT decline at the two nodes
--   (87) runs: STAR OVER STAR, the exact-distance arm of `●-goM-d`
--   runs the (85) FIT - the left's pair at gap 2 against right trees
--   at length difference 2 - the bridge publishes a record with key 0
--   and the full machine agrees, kind (ii) (`g87-min`, `g87-kind`);
--   at THE (85) NODE ITSELF, through the bridge and not the full
--   search, the (76) fold publishes over the legs' EMPTY verdicts and
--   the pair it prints IS the one the fit rule builds (`g87-fit-run`,
--   `g87-fit-same`). So `ZeroGap-●-fit`'s OUTPUT is produced today
--   by two arms - `●-dist` at a bare related left, the §6.2-sexies
--   fold at a `+` root - and what remains for the rule is only its
--   own wiring as a search arm, its added value limited to shapes
--   those arms miss. No counterexample to `Row★-core-free` either
--   time; at base-clause lefts its `h` is now EXACTLY the plain
--   chain declining with a don't-know status - the bridge adds
--   nothing there, as its own comment says, it exists for the
--   recursion.
--   (88) RUNS THE INSTANCES INSIDE THAT CELL: THREE DERIVED, TWO
--   MEASURED, NO DECLINE. The (86) `●`-helper reads NOTHING but the
--   two leg equations - no pair-freeness anywhere - so "publishing
--   legs, publishing node" stands as its own bit law, and with it a
--   `●`-chain over a star beyond a letter left publishes by pure
--   DERIVATION: one computed record at the star base (87)'s, (86)'s
--   law at the letter, and the `●`-step (§7 (88) `g88-rn-a`). A `+`
--   root WITH A RELATED LEG - a star - publishes through (75)'s
--   `●-min-★rn-sum-pub`, which asks for leg RECORDS, not
--   pair-freeness: the star leg's record is (87)'s zero record, the
--   letter leg's is what (86) builds (`g88-rn-c`). And a star left
--   over a BOUNDED right whose minimum is POSITIVE: the §6.2 scan
--   answers - `zeroMin?` says `nothing` at the right and at what the
--   chain publishes at the node, and the full machine agrees at kind
--   (iii) (`g88-mb-pos`, `g88-mbN-pos`, `g88-kind-mb`) - the first
--   kind-(iii) node of this line with a STAR left. One shape stays
--   MEASURED: the same chain with the star at the FAR LEFT, whose
--   star leg reads the record the recursion just produced - projected
--   Σ-records do not force, so no composition law covers it and the
--   bit is taken from the machine (`g88-bit-b`). At every instance
--   the `h` below is refuted (`g88-ha✗`, `g88-hb✗`, `g88-hc✗`,
--   `g88-hd✗`); the base-clause question stands as (87) left it.
--   (89) ANSWERS IT — THE TYPE IS REFUTED. The instance: the star
--   over a RELATED body, ` r32-mb★ `, over a LETTER right (§7 (89)).
--   Every premise holds - `rp?` builds the star's pair, both machine
--   verdicts are published records - and the don't-know bridge
--   DECLINES (`g89-bridge-nothing`): §6.2's scan asks a pair-free
--   BODY and fails, and no other arm applies; the type applied to
--   the instance gives `⊥` (`g89-cex✗`). THE OTHER RESIDUAL
--   SURVIVES THE SAME NODE: the record list `●-goM`, GIVEN THE
--   LEFT'S OWN VERDICT, ANSWERS - the related-body star's zero-
--   minimum record forwards through `mgp-●-0` ((32)'s `r32-mb★`
--   key-0 observation) - and the full machine publishes
--   (`g89-list-answers`, `g89-machine`): the extra hypothesis of
--   `Row★-core` is exactly what this shape needs, and the (34)
--   reduce through `Row★-core` remains the path to the headline.
--   The same probe also measures the chain's `sfM` arm - the
--   COMPLETE star-free machine - answering at a related star-free
--   left with no length-slack pair over a no-slack right
--   (`g89-sf-chain`): no star-free shape this line probes declines
--   at the chain; the only left that declined is a STAR one — where
--   related bodies carry zero records the LIST forwards.
--   (89) also DERIVES (88)'s measured-only node by the ↓-pattern
--   plus `●-min-★rn-go-●-pub` (`g89-derived`): the projected-Σ
--   opacity was a probe artifact, not a property of the shape.
--   (90) CLOSES THE FIRST CASE OF THE SURVIVING TYPE, IN GENERAL. At
--   a STAR left whose BODY carries an ORDER pair the record list
--   NEVER declines (`●-goM-pub★`) — over ANY right status, and what-
--   ever record the left itself carries. The reason is the one diff-
--   erence between the two machines that (89) measured: the minimality
--   field of ANY record `kl` puts its gap AT MOST the gap of every
--   pair of the regex, the swapped body pair `star-zeroPair-RP` is a
--   pair and sits at gap 0 (the `lift-swap` pair `mgpZ?` publishes),
--   so the record's OWN zero test is YES (`zeroMin?-min`) and the
--   list's first arm publishes through `mgp-●-0`. `●-row★-core-★`
--   lifts this to the residual: at that whole family the two hypoth-
--   eses CANNOT hold, the bridge side never read — the (89) node is
--   an INSTANCE of the general form (§7 (90)). The hypothesis asks a
--   body `RP` with NO length condition (the swap's sides are EQUAL)
--   — exactly what `rp?` prints at a `+`. A NEW FACT falls out with
--   no right hypothesis read anywhere: star over star, both UNBOUNDED,
--   publishes, and the machine agrees at kind (ii) (`g90-pub★★`,
--   `g90-machine★★`, `g90-kind★★`). WHAT STAYS OPEN is the same
--   family with a PAIR-FREE body — no order pair of the body exists
--   (the (90) control `g90-¬rp-d2`), the record is `lift-min` with
--   its test provably NO ((83)'s `g83-¬d2★`), and NO zero pair of
--   the star exists at all (`★-min-bound`: the minimum is the body's
--   `minLen`) — plus lefts related through their own structure (`●`
--   or `+` with a related factor), which an induction must reach
--   through the (88) bit-law at the legs.
--   (91) LIFTS THE FAMILY CLOSEDNESS TO THE ORACLE ITSELF. At the
--   whole family ` (m ★) ● s ` with a body ORDER pair, `KnownM?`
--   NEVER declines (`KnownM?-★rel`) — no hypothesis on the right,
--   not its record, not its decidability. The proof mirrors the
--   oracle's `●` clause one with-level at a time (the reduce
--   pattern, and its documented mechanism: unfolding a clause EXPOSES
--   the next scrutinee — past the published left record the goal
--   shows `●-goM`'s own zero test, whose `nothing` polarity is
--   refuted standalone by `zeroMin?≢no-★rel` and whose `just`
--   polarity publishes the clause). The clause's BRIDGE arm — the
--   (89) decline — is never REACHED; the star-with-related-body
--   family is OFF the row's open list entirely. §7 (91) refutes the
--   don't-know predicate at the (89) node BY LAW (`g91-row-mb`),
--   prints the headline verdict there for the first time
--   (`g91-dec-mb`), and settles a node the batteries never saw —
--   that star left over the (89)-(B) no-slack regex ` c + (c●d) `,
--   the shape whose star-free version needed the `sfM` arm
--   (`g91-row-rx`, machine agreement `g91-machine-rx`). WHAT STILL
--   STAYS OPEN at a star left is the PAIR-FREE body (no order pair,
--   no zero pair — `★-min-bound` — zero test provably NO) and the
--   `●`/`+` lefts related through their own structure.
--   (92) PINS THE BRIDGE AT A `●` SPINE AND MEASURES THE OPEN
--   FAMILIES. The bridge's own `●` clause is mirrored (`●-rn-●-desc`
--   — and its measured mechanism note: the with-split refines the
--   goal's occurrences NOT depending on a Σ-binder pattern variable;
--   the dependent one stays concrete and comes from the `in`
--   binding): the bridge declining at ` ( x ● y ) ● s ` is EXACTLY a
--   leg declining — the far factor at the original right, or the
--   near factor at the ACCUMULATED right. So the row's `h` bit at a
--   left-nested spine always SITS AT A LEG, and a padded (89) node
--   inherits its decline (`g92-n5✗` at ` ( b ● (mb★) ) ● b `).
--   MEASUREMENTS at the two families the case map still lists —
--   `+`/`●` roots with a related factor, over the kind-(iii) rights
--   ` d2★ `/` L1 `: the oracle AND the bridge publish at every node
--   formed; the (89) star leg over the PAIR-CARRYING ` L1 `
--   PUBLISHES (`g92-leg-rn-bit`) — the (89) decline is a STAR-OVER-
--   LETTER-RIGHT effect and reaches NEITHER family. The first
--   row-shaped fact at a complete-legged spine follows from the
--   descent (`g92-n4-law`): both legs publish, the don't-know of the
--   bridge at that node is refuted. What stays open there is the
--   PROOF, not the machine: a row law at the spine would need the
--   induction hypothesis AT the leg, and the row's claim is about
--   ONE concrete residual pair, which does not decompose (recorded).
--   (93) RUNS THE ASCENT LAWS AT THE (92) FAMILY: THE FIRST
--   DERIVATIONS WHOSE LEGS INCLUDE A STAR OVER A RELATED BODY. No
--   new lemma — the (92) measurements become COMPOSITIONS. A star
--   leg must first be had BY VALUE: over ` L1 `, ` d2★ ` the bridge
--   at the (89) star publishes (records and equations, three
--   locations) — the (89) decline reaches NEITHER right. The
--   extraction's discarding branch needs a HAND pair at the star
--   node: `star-cons-nil` seq₁-lifted at EQUAL right components
--   (mechanism note: `seq₁` is a rule of the raw `>ⁱ` and asks the
--   OUTER `>` as its premise, so the raw constructor needs its own
--   `sub`). THEN THE COMPOSITIONS: `●-min-★rn-go-●-pub` publishes
--   the (92)-(iv) spine — the near factor ` b ` is pair-free, and
--   (86)'s law supplies its leg; the star sits at the FAR leg.
--   `●-min-★rn-sum-pub` publishes the (92)-(i) `+` root from the
--   two leg RECORDS — NEITHER leg is asked to be pair-free. A
--   never-built node of the family, ` b ● (mb★) ` over ` d2★ `, is
--   published the same way; the machine agrees at both `●` nodes
--   and the full verdict prints at the new one. AT EVERY one of
--   these nodes the ROW RESIDUAL is REFUTED: `h` — the bridge's
--   `nothing` — is impossible at the concrete residuals, each
--   pinned to the machine record. What stays open is the LAW, not
--   the machine (the (92) note stands): the row induction would
--   need its claim AT the legs, and the claim is about ONE concrete
--   pair, which does not decompose.
--   (94) CLOSES THE (93) FAMILY UNDER SPINE PADDING, BOTH
--   POLARITIES. POSITIVE: one more pair-free factor on the far
--   side — ` ( ( b ● b ) ● (mb★) ) ● L1 ` — publishes BY LAW: the
--   same outer `●-min-★rn-go-●-pub`, with the NEW leg kind, the
--   PAIR-FREE PREFIX ` b ● b ` — (86)'s law runs its `●`-clause
--   (the two letter peels) INSIDE the composition, and the
--   prefix's `¬ RP` is READ off the machine's `rp?`
--   (`¬rp-witness`). The star leg is re-valued at the outer loc;
--   the machine agrees at the deep node, the full verdict prints,
--   and the row residual is refuted there. NEGATIVE: the SAME pad
--   over the letter DECLINES, and `●-rn-●-desc` at that spine
--   gives the leg-disjunction whose NEAR branch is refuted
--   UNCONDITIONALLY — its own first component contradicts the star
--   leg's decline at the original right. The deep decline sits
--   EXACTLY at the (89) leg, two pads deeper than (92)'s pin. The
--   PUBLISH-claim DECOMPOSES along spines — pair-free peels and
--   star values compose through the laws; the row's RESIDUAL-PAIR
--   claim still does not, and the open list is UNCHANGED.
--   (95) MEASURES THE LAST FAMILY ON THE CASE MAP: STAR OVER A
--   PAIR-FREE BODY. At ` d2★ ● s ` the row's `rp` HYPOTHESIS
--   HOLDS (the star-cons pair, read off `rp?`), the left's record
--   is POSITIVE, and its zero test is provably NO — so, unlike
--   the (91) family, the BRIDGE ARM IS REACHED and its outcome was
--   open. MEASURED at six right kinds (letter, pair-carrying
--   positive, the other star, zero-class right, the (89)-(B)
--   regex, pair-free plain right): the bridge AND the oracle
--   PUBLISH at EVERY node; classes recorded — ZERO at ★ over ★
--   with BOTH bodies pair-free (contrast (90), which asked a
--   related body), POSITIVE elsewhere; the full verdict prints at
--   the sharpest nodes. THE ISOLATION: over the letter a star with
--   a PAIR-CARRYING body declines (`g89-bridge-nothing`) and a
--   star with a PAIR-FREE body publishes (`g95-n1-rn`); at the
--   pair-carrying star every OTHER right publishes ((92),(93)) —
--   the (89) decline is neither a star effect nor a right effect
--   but a BODY×RIGHT interaction, pinned between two measured
--   shapes. NO LAW COVERS these lefts — `KnownM?-★rel` and
--   `●-row★-core-★` ask exactly the body pair that is ABSENT
--   here. After (95) the MACHINE is silent NOWHERE on the case
--   map: every remaining open item is a PROOF.
Row★-core-free : Set
Row★-core-free = ∀ { l s : RE } { loc : ℕ }
  → ( rp : RP l )
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing )
  → ⊥

-- THE SHARPENED REDUCTION: one hypothesis instead of two. The `●`
--   clause is unfolded exactly as in `●-row★-reduce`; the branch where
--   the list `●-goM` PUBLISHES needs no hypothesis (the engine's
--   `nothing` is absurd against it), and the branch where it declines
--   hands the bridge's decline to `core` directly.
●-row★-reduce-free : Row★-core-free → ●-Row★
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    with rp? l | KnownM? l | KnownM? s
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | nothing = hs refl
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | nothing | _ = hl refl
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | nothing = hs refl
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS
      with ●-goM {l} {s} {loc} (just kL) (just kS) rp in g
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | just m = just≢nothing e
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing
      with ●-min-★rn-go {s} {loc} l (just kS) in h
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | just m = just≢nothing e
●-row★-reduce-free core {l} {s} {loc} ¬sf rl kl ks hl hs e
    | yes rp | just kL | just kS | nothing | nothing = core rp kL kS h

-- THE HEADLINE FROM THE SHARPENED RESIDUAL: one decline to discharge.
●-row★-reduce-free-row : Row★-core-free → ●-Row★
●-row★-reduce-free-row c = ●-row★-reduce (λ rp kl ks g h → c rp kl ks h)

-- THE ROW FACTORED THROUGH THE BRIDGE'S OWN RECURSION (this
--   increment). The bridge recurses on STRICT SUBTERMS of its left at
--   `●` and `+`, so a bridge decline at ANY left either descends to a
--   base call, or IS the record-free chain `●-goM-r0 … nothing ks rl`
--   run with the pair `rp?` computes (the base clause's `yes`, or the
--   `+` clause after its legs published and `+-goM` declined). The
--   `no ¬rl` arms of a STAR and a `+` are UNREACHABLE — both shapes
--   carry a structural pair (`star-cons-nil` over `anyTree`,
--   `choice-lr` over `anyTree`) — and the plain `no` arm is closed by
--   `●-go-≢nothing` (a theorem, §6.5-(79)). So `Row★-core-free`
--   follows from ONE claim about one engine call at a base:
-- The pair the engine's chain calls consume — read off the SAME
--   `rp?` evaluation the bridge performs. NOTE (MEASURED, (101)): the
--   yes-branch witness BOUND BY A SPLIT does NOT convert with the
--   chain call inside an assumption's normal form — the engine's pair
--   reduces further (its `anyTree` components normalize); this shared
--   projection is what makes the two sides read the same term.
rp?✓ : ( l : RE ) → ( p : is-yes? (rp? l) ≡ true ) → RP l
rp?✓ l p with rp? l | p
... | yes rp | refl = rp

-- Row★-rn-base : Set
Row★-rn-base = ∀ { l s : RE } { loc : ℕ }
  → ( ly : is-yes? (rp? l) ≡ true ) → ( ks : KGap s )
  → ( h : ●-goM-r0 {l} {s} {loc} nothing (just ks) (rp?✓ l ly)
          ≡ nothing ) → ⊥

-- The chain claim read WITHOUT the pair hypothesis: the bridge needs
--   no `RP` data, so neither does the row through it.
-- Row★-rn-never : Set
Row★-rn-never = ∀ { l : RE } { s : RE } { loc : ℕ }
  → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥

-- THE INDUCTION (mirrors `●-rn-go-0`'s case walk, with the zero-class
--   parameter REPLACED by the base hypothesis).
●-rn-go-never-go : ∀ { s : RE } { loc : ℕ }
  → ( ks : KGap s ) → ( base : Row★-rn-base ) → ( l : RE )
  → ( h : ●-min-★rn-go {s} {loc} l (just ks) ≡ nothing ) → ⊥
●-rn-go-never-go {s} {loc} ks base ε h
    = ●-go-≢nothing {l = ε} (λ ( u , ( v , d ) ) → no-RP-ε u v d) ks h
●-rn-go-never-go {s} {loc} ks base ( $ c ` l₁ ) h
    = ●-go-≢nothing {l = ( $ c ` l₁ )} (λ ( u , ( v , d ) )
        → no-RP-$ u v d) ks h
●-rn-go-never-go {s} {loc} ks base ( m * nε ` l₁ ) h
    with rp? ( m * nε ` l₁ )
... | no ¬rl = ⊥-elim (¬rl ( ListU {m} {nε} {l₁} (anyTree m ∷ [])
          , ( ListU {m} {nε} {l₁} [] , GreedyOrder.sub
              (GreedyOrder.star-cons-nil {m} {l₁} {nε} {anyTree m} {[]}) ) ))
... | yes rl = base refl ks h
●-rn-go-never-go {s} {loc} ks base ( a + b ` l₂ ) h
    with rp? ( a + b ` l₂ )
...   | no ¬rl = ⊥-elim (¬rl ( LeftU (anyTree a)
            , ( RightU (anyTree b) , GreedyOrder.sub
                (GreedyOrder.choice-lr {a} {b} {l₂} {anyTree a}
                  {anyTree b}) ) ))
...   | yes _ with ●-min-★rn-go {s} {loc} a (just ks) in e₂
...     | nothing = ●-rn-go-never-go {s} {loc} ks base a e₂
...     | just ka with ●-min-★rn-go {s} {suc loc} b (just ks) in e₃
...       | nothing = ●-rn-go-never-go {s} {suc loc} ks base b e₃
...       | just kb with +-goM {l = ( a ● s ` loc )}
                              {s = ( b ● s ` suc loc )}
                              {suc (suc loc)} (just ka) (just kb) in e₄
...         | just (inj₁ m)    = just≢nothing h
...         | just (inj₂ ¬nrp) = just≢nothing h
...         | nothing          = base refl ks h
●-rn-go-never-go {s} {loc} ks base ( x ● y ` l₂ ) h
    with ●-min-★rn-go {s} {loc} y (just ks) in e₁
...   | nothing = ●-rn-go-never-go {s} {loc} ks base y e₁
...   | just ksr with ●-min-★rn-go {s = ( y ● s ` loc )} {l₂} x (just ksr)
                       in e₂
...     | just (inj₁ m)    = just≢nothing h
...     | just (inj₂ ¬nrp) = just≢nothing h
...     | nothing = ●-rn-go-never-go {s = ( y ● s ` loc )} {l₂} ksr
                      base x e₂

-- THE FACTORIZATION: base ⇒ never ⇒ the sharpened row. (CORRECTION,
--   (103): the antecedent is REFUTED at the (89) node —
--   `g103-rn-base✗`/`g103-rn-never✗` — so this chain is VALID but
--   VACUOUS; the surviving open form is the two-hypothesis
--   `Row★-core`.)
●-rn-go-induction : Row★-rn-base → Row★-rn-never
●-rn-go-induction base {l} {s} {loc} ks h = ●-rn-go-never-go ks base l h

Row★-core-free-rn : Row★-rn-never → Row★-core-free
Row★-core-free-rn never rp kl ks h = never ks h

-- THE C-REDUCTION, END TO END: the record-free chain never declining
--   at the bases gives totality. (CORRECTION, (103): this form is
--   VALID BUT VACUOUS — the antecedent is refuted at (89),
--   `g103-rn-base✗`. The surviving open form is the two-hypothesis
--   `Row★-core`, whose residual (list AND bridge declining) is
--   measured EMPTY at every battery; (101)'s induction does not
--   transfer to it, because the list hypothesis lives at the TOP
--   left while the bridge recursion descends to sub-lefts (reason,
--   not a proved obstruction).)
Row★-rn-complete : Row★-rn-base
                 → ( r : RE ) → ( e : KnownM? r ≡ nothing ) → ⊥
Row★-rn-complete base = KnownM-known-sf
                          (●-row★-reduce-free
                            (Row★-core-free-rn (●-rn-go-induction base)))

-- THE BASE CLAIM SPLIT INTO THE CHAIN'S EIGHT NAMED ARMS (this
--   increment). `●-goM-r0` at a published record is a with-tree over
--   EIGHT calls: the right's zero test, the distribution lift, then
--   the six `●` scans (★, seq, tail, spine, meet, pair). Declining
--   the chain means declining ALL of them; the arms hypothesis says
--   exactly that, per name:
Row★-rn-arms : Set
Row★-rn-arms = ∀ { l s : RE } { loc : ℕ }
  → ( ly : is-yes? (rp? l) ≡ true ) → ( ks : KGap s )
  → ( g₀ : zeroMin? {s} ks ≡ nothing )
  → ( g₁ : ●-goM-d {l} {s} {loc} nothing (rp?✓ l ly) ≡ nothing )
  → ( g₂ : ●-min-★-go {s} {loc} l ks ≡ nothing )
  → ( g₃ : ●-min-★seq-go {s} {loc} l ks ≡ nothing )
  → ( g₄ : ●-min-★tail-go {s} {loc} l ks ≡ nothing )
  → ( g₅ : ●-min-★spine-go {s} {loc} l ks ≡ nothing )
  → ( g₆ : ●-min-★meet-go {s} {loc} l ks ≡ nothing )
  → ( g₇ : ●-min-pair-go {s} {loc} l nothing ks ≡ nothing )
  → ⊥

-- The split works at a SCHEMATIC left, right and location (P102,
--   measured): unlike the (69) arm DISCHARGE, which needed the scans'
--   VALUES and failed at schematic inputs, this split only needs each
--   arm's `nothing` verdict as an equation — the chain's own with-tree
--   supplies the reductions, and each equation is about the SOURCE
--   call (Agda checks the declared types against the pattern refls).
Row★-rn-arms→base : Row★-rn-arms → Row★-rn-base
Row★-rn-arms→base arms {l} {s} {loc} ly ks h
    with zeroMin? {s} ks in z₀
... | just ( q , eq ) = just≢nothing h
... | nothing with ●-goM-d {l} {s} {loc} nothing (rp?✓ l ly) in z₁
...   | just k = just≢nothing h
...   | nothing with ●-min-★-go {s} {loc} l ks in z₂
...     | just m = just≢nothing h
...     | nothing with ●-min-★seq-go {s} {loc} l ks in z₃
...       | just m = just≢nothing h
...       | nothing with ●-min-★tail-go {s} {loc} l ks in z₄
...         | just m = just≢nothing h
...         | nothing with ●-min-★spine-go {s} {loc} l ks in z₅
...           | just m = just≢nothing h
...           | nothing with ●-min-★meet-go {s} {loc} l ks in z₆
...             | just m = just≢nothing h
...             | nothing with ●-min-pair-go {s} {loc} l nothing ks
                        in z₇
...               | just m = just≢nothing h
...               | nothing = arms ly ks z₀ z₁ z₂ z₃ z₄ z₅ z₆ z₇

-- THE LOCALIZATION THAT SURVIVES (this increment): the row needs the
--   RECORD-BEARING chain, not the record-free one. Unfolding the list
--   engine through its own pre-arm clauses — `●-goM` (left zero test)
--   then `●-goM-r` (the flat-value lift `rp? s | flatVal? s |
--   ●-goM-flat`) — every list decline REVEALS the decline of
--   `●-goM-r0 (just kl) (just ks) rp` (the just arms contradict the
--   list hypothesis by their own clauses — the flat arm publishes for
--   ANY record verdict, `inj₁` or `inj₂`), and that call is the
--   (102) chain, ARMED with the left's own record at its two kl
--   arms. The bridge hypothesis is never used: list-totality alone
--   kills the residual. MEASURED at (89) — the one node ever
--   measured to decline the RECORD-FREE chain (§7 (104)): the armed
--   chain PUBLISHES there, at its first armed arm, the distance lift
--   `●-goM-d` fed the left's key-0 record (`g104-arm1`); the
--   pair-set arm still declines (`g104-arm7`, bit `false`), and the
--   five scans and the right zero test take no `kl` — they are off
--   by the (103) octad. So this claim, unlike the record-free one,
--   is UNREFUTED at every measured node.
Row★-chain-rec : Set
Row★-chain-rec = ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( kl : KGap l ) → ( ks : KGap s )
  → ( e : ●-goM-r0 {l} {s} {loc} (just kl) (just ks) p ≡ nothing )
  → ⊥

-- The unfolding, as a case walk mirroring (102): split the list
--   engine's two pre-arm scrutinees; the just branches are refuted
--   by the engine's own clauses (`mgp-●-0` publishes; `●-goM-flat`
--   publishes for ANY `just` record, by its `inj₁`/`inj₂` clauses —
--   so `kl` is split too); what remains IS the armed chain decline,
--   fed to the claim as-is.
Row★-chain-rec-core : Row★-chain-rec → Row★-core
Row★-chain-rec-core rec {l} {s} {loc} rp kl ks g h
    with zeroMin? {r = l} kl
... | just ( q , eq ) = just≢nothing g
... | nothing with rp? s | flatVal? s
...   | yes rp₁ | _ = rec rp kl ks g
...   | no ¬rs | nothing = rec rp kl ks g
...   | no ¬rs | just ( n , fv ) with kl
...     | inj₁ q₀ = just≢nothing g
...     | inj₂ q₀ = just≢nothing g

-- THE HEADLINE, END TO END, with a LIVE antecedent: the row follows
--   from the record-bearing chain's totality (contrast
--   `Row★-rn-complete`, whose antecedent (89) refuted). At
--   zero-minimum rights the claim's zero arm publishes for ANY `kl`
--   — `goM-r0-0ʳ` already has that arm for every left.
Row★-chain-rec-row : Row★-chain-rec → ●-Row★
Row★-chain-rec-row rec = ●-row★-reduce (Row★-chain-rec-core rec)

-- THE ARMED CHAIN DOMINATES THE RECORD-FREE CHAIN, IN GENERAL (this
--   increment). (104) MEASURED the comparison at ONE node: at (89) the
--   record-free chain declines (`g103-chain-nothing`) while the chain
--   armed with the left's record PUBLISHES (`g104-klc`). The
--   comparison is now a THEOREM, at every node, for every witness and
--   every left record: a decline of the ARMED chain forces a decline
--   of the record-free chain at the SAME node, with the SAME witness
--   `p` and the SAME right record. Read arm by arm the arming reaches
--   exactly TWO calls ((102)'s localization) and only ever WEAKENS
--   their ask: `●-dist`'s PAIR POOL — when `min-rp kl` publishes a
--   minimal pair the armed pool is `●-or (●-try q₁) (●-try q₂)` and
--   the free pool is its TAIL `●-try q₂`, so a decline of the BIGGER
--   pool forces a decline of the smaller one (an EMPTY record has
--   `min-rp ≡ nothing`: the two pools are then LITERALLY the same
--   call, the chains indistinguishable); and `●-min-pair-go`'s `kl`
--   argument appears in NEITHER scrutinee NOR body, so both chains
--   make that call with the same verdict. Every other arm IS the same
--   call in both chains. THE POOL FACT FIRST:
-- THE POOL CONTRADICTION: the bigger pool declining while the witness
--   pair alone publishes is impossible — the search is monotone in the
--   pool. NOTE the measured form of the two calls (the (101) lesson):
--   the walk reads the pairs BY PATTERN, exactly as the definition
--   does, so both sides reduce to the same `●-try` calls.
●-dist-pool✗ : ∀ { l s : RE } { loc : ℕ } { m : MGP ( l ● s ` loc ) }
  → ( kl : KGap l ) → ( p : RP l )
  → ( m₁ : ●-dist {l} {s} {loc} (just kl) p ≡ nothing )
  → ( m₀ : ●-dist {l} {s} {loc} nothing p ≡ just m )
  → ⊥
●-dist-pool✗ {l} {s} {loc} {m} kl p m₁ m₀ with p | min-rp (just kl)
... | ( u , ( v , d ) ) | nothing
    with ●-try {l} {s} {loc} ( u , ( v , d ) ) in e₂
...   | just q = just≢nothing m₁
...   | nothing = just≢nothing (sym m₀)
●-dist-pool✗ {l} {s} {loc} {m} kl p m₁ m₀ | ( u , ( v , d ) )
                                        | just ( u₁ , ( v₁ , d₁ ) )
    with ●-try {l} {s} {loc} ( u₁ , ( v₁ , d₁ ) ) in e₁
...   | just q = just≢nothing m₁
...   | nothing with ●-try {l} {s} {loc} ( u , ( v , d ) ) in e₂
...     | just q = just≢nothing m₁
...     | nothing = just≢nothing (sym m₀)

-- The domination, as a case walk driven by the chain's OWN with-tree
--   (mirroring `Row★-rn-arms→base`): every `just` arm of EITHER chain
--   contradicts the armed decline hypothesis `e` (the same calls,
--   rewritten), the free lift's `just` arm contradicts the armed
--   pool's decline through `●-dist-pool✗`, and what remains at the
--   bottom is the free chain running ONLY through declined arms —
--   `refl`. THE CONSEQUENCE FOR THE OPEN QUESTION: a counterexample
--   of the surviving form `Row★-chain-rec` must, with its own
--   witness, be a counterexample of the RECORD-FREE base — and at an
--   EMPTY left record it literally IS one (the chains are the same
--   calls there). The counterexample territory of the armed claim is
--   exactly the measured-decline territory of the free chain: the
--   battery has ONE node there, (89), and (89) ARMS-PUBLISHES.
goM-r0-armed→free : ∀ { l s : RE } { loc : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} (just kl) (just ks) p ≡ nothing )
  → ●-goM-r0 {l} {s} {loc} nothing (just ks) p ≡ nothing
goM-r0-armed→free {l} {s} {loc} kl ks p e
    with zeroMin? {s} ks in z₀
... | just ( q , eq ) = ⊥-elim (just≢nothing e)
... | nothing with ●-dist {l} {s} {loc} (just kl) p in d₁
...   | just x = ⊥-elim (just≢nothing e)
...   | nothing with ●-dist {l} {s} {loc} nothing p in d₀
...     | just x = ⊥-elim (●-dist-pool✗ {m = x} kl p d₁ d₀)
...     | nothing with ●-goM-★ {s} {loc} l in g★
...       | just g = ⊥-elim (just≢nothing e)
...       | nothing with sfM-go ( l ● s ` loc ) in gs
...         | just k = ⊥-elim (just≢nothing e)
...         | nothing with ●-min-★-go {s} {loc} l ks in e₂
...           | just m = ⊥-elim (just≢nothing e)
...           | nothing with ●-min-★seq-go {s} {loc} l ks in e₃
...             | just m = ⊥-elim (just≢nothing e)
...             | nothing with ●-min-★tail-go {s} {loc} l ks in e₄
...               | just m = ⊥-elim (just≢nothing e)
...               | nothing with ●-min-★spine-go {s} {loc} l ks in e₅
...                 | just m = ⊥-elim (just≢nothing e)
...                 | nothing with ●-min-★meet-go {s} {loc} l ks in e₆
...                   | just m = ⊥-elim (just≢nothing e)
...                   | nothing with sf? l in sfl | rp? l in rpl
...                     | no ¬sf | _ = refl
...                     | yes sf | no ¬rp = refl
...                     | yes sf | yes rpW
                          with ●-min-pair l s sf loc rpW ks in e₇
...                       | just m = ⊥-elim (just≢nothing e)
...                       | nothing = refl

-- THE WITNESS-FORM BASE CLAIM. `Row★-rn-base` (102) reads the chain
--   with the pair `rp?` COMPUTES (`rp?✓ l ly`); the transfer below
--   needs the version quantified over the witness ITSELF — the pair
--   arms read pairs BY PAIR, so this is the STRONGER statement: it
--   implies the (102) form at the computed witness, and it is exactly
--   the shape a `Row★-chain-rec` counterexample would produce (its
--   own `p`).
Row★-rn-base-w : Set
Row★-rn-base-w = ∀ { l s : RE } { loc : ℕ }
  → ( p : RP l ) → ( ks : KGap s )
  → ( h : ●-goM-r0 {l} {s} {loc} nothing (just ks) p ≡ nothing ) → ⊥

Row★-rn-wbase→base : Row★-rn-base-w → Row★-rn-base
Row★-rn-wbase→base base-w {l} {s} {loc} ly ks h = base-w (rp?✓ l ly) ks h

-- THE TRANSFER: the surviving open form follows from the witness-form
--   base. HONEST STATUS, exactly as (103) marked `Row★-rn-complete`:
--   the antecedent is REFUTED — (89) refutes `Row★-rn-base-w` with
--   BOTH witnesses (§7 (114) `g114-base-w✗`, `g114-base-w✗★`) — so
--   this implication is VALID BUT VACUOUS. Its content is the
--   LOCALIZATION read backwards: the open question is now EXACTLY the
--   unproved half of the domination — at every node where the free
--   chain declines (the (89) territory, measured-singleton so far) the
--   arming must PUBLISH; that is what every armed chain call in the
--   battery so far does (`g104-klc`), and `Row★-chain-rec` is the
--   claim that it does so ALWAYS.
Row★-rn-wbase→chain-rec : Row★-rn-base-w → Row★-chain-rec
Row★-rn-wbase→chain-rec base-w {l} {s} {loc} p kl ks e
  = base-w p ks (goM-r0-armed→free kl ks p e)

-- THE RESIDUAL AT A BARE-STAR LEFT, DISCHARGED ARM BY ARM (this
--   increment). `Row★-core-free` (68) asks for ONE decline: the
--   re-association bridge's. At the left shape `(m ★) ` loc₂` the
--   bridge is not a recursion at all — `●-min-★rn-base★` below, its
--   value IS the record-free chain `●-goM-r0 … nothing ks rl` at the
--   STRUCTURAL pair a star always offers (the one-body forest against
--   the empty forest, `choice-lr`), never the pair `rp?` searches for.
--   So its decline is a decline of that chain, arm by arm, and the
--   first two arms are now CLOSED FROM OUTSIDE: a gap-zero record on
--   the right (`●-min-★rn★-zero`, `mgp-●-0ʳ` through `seq₂`), or a
--   publishing exact-distance block at the pair the bridge itself
--   carries (`●-min-★rn★-block`, the (39)/(61) `●-pad-sem`/`●-pad-up`
--   lifts — no left record needed). The third arm is §6.2's
--   star-spectrum scan; its own search `●-min-★` has `nothing` in
--   exactly ONE clause, `bounds s ≡ inj₁` — over a BOUNDED right it
--   publishes the pool minimum, for every body. That is the class §7
--   (69) discharges, and there the don't-know is refuted at a node for
--   the first time (`g69-free1`).
--
--   WHERE THE MACHINE STOPS, and why it is worth recording: the chain
--   re-evaluates each arm's decision term from the arm's OWN
--   definition, so a split made in the caller does not feed into it —
--   after splitting `rp? m`, the goal still carries `●-min-★-go … | rp?
--   m`, and after splitting `bounds s` still `●-min-★ … | bounds s`.
--   With-abstraction reaches syntactic occurrences only, and a
--   generated with-application argument is not one (measured five
--   times, all `UnequalTerms`). So the scan arm cannot be discharged
--   for a SCHEMATIC right, nor the bridge for a schematic body — while
--   the arm itself, at a concrete bounded right, IS total for every
--   body (`g69-★over`: `refl`, no case split). The right's boundedness
--   is computed by `bounds` (g69-bnd?), so the class is decidable, not
--   assumed.
●-min-★rn-base★ : ∀ { s : RE } ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ )
  → ( ks : Maybe ( KGap s ) )
  → ●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) ks
      ≡ ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing ks
      ( ListU (anyTree m List.∷ List.[]) , ListU List.[]
      , GreedyOrder.sub GreedyOrder.star-cons-nil )
●-min-★rn-base★ {s} m nε loc₂ loc ks = refl

-- The chain's FIRST arm, through the bridge: a gap-zero minimum in the
--   right's own published record settles the node at once (seq₂,
--   `mgp-●-0ʳ`) — at any bare-star left, whatever the body is.
●-min-★rn★-zero : ∀ { s : RE } ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ )
  ( ks : KGap s ) ( q : NRP s ) ( eq : keyN {s} q ≡ zero )
  → zeroMin? {s} ks ≡ just ( q , eq )
  → is-just (●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks))
    ≡ true
●-min-★rn★-zero {s} m nε loc₂ loc ks q eq h with zeroMin? {s} ks
...   | just ( q′ , eq′ ) = refl
...   | nothing = ⊥-elim (just≢nothing (sym h))

-- The SECOND arm, through the bridge: where the exact-distance block
--   `●-goM-d` publishes at the STRUCTURAL pair the star always offers
--   (the one-body forest against the empty forest, §6.1 `choice-lr` —
--   NO left record needed), the bridge publishes.
●-min-★rn★-block : ∀ { s : RE } ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ )
  ( ks : KGap s ) ( k : KGap ( ( m * nε ` loc₂ ) ● s ` loc ) )
  → ( h : ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc} nothing
              ( ListU (anyTree m List.∷ List.[]) , ListU List.[]
              , GreedyOrder.sub GreedyOrder.star-cons-nil )
            ≡ just k )
  → is-just (●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks))
    ≡ true
●-min-★rn★-block {s} m nε loc₂ loc ks k h with zeroMin? {s} ks
...   | just ( q , eq ) = refl
...   | nothing
    with ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc} nothing
         ( ListU (anyTree m List.∷ List.[]) , ListU List.[]
         , GreedyOrder.sub GreedyOrder.star-cons-nil )
...     | just k′ = refl
...     | nothing = ⊥-elim (just≢nothing (sym h))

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
--   decisions (`zeroMin?` of the leg records — measured publishing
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
--   closures (`noSide-zeroMin`, `minDiff-ub?-just`) read back as a
--   theorem, using the two `zeroMin? ≡ nothing` equations the fold's
--   own fourth arm states. So `hfold` is derived data whenever a leg
--   carries a minimum, and `●-min-★rn-sum-pub` is the `+` law with
--   that record hypothesis in place of `hfold`. What is NOT derivable,
--   measured at `$ a` + `($ c ● $ d)`: two PRESENT records, both the
--   EMPTY verdict, and no cross pair (`Pair₂` empty) — `+-lb`'s "all
--   three families empty" `nothing` answers and no law about records
--   removes it. It is an ANCHOR gap, not an unknown truth: the node's
--   own verdict there is the empty one (`KnownM?` = `just (inj₂ …)`).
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

-- the bridge's SPINE clause, as a law: publishing legs, publishing
--   node. The legs are named by EQUATION hypotheses about the calls
--   themselves; the first is split to identify the pattern variable
--   the outer with binds, or the second hypothesis never rewrites
--   (measured: stating the legs as bare `is-just` facts leaves the
--   inner split's scrutinee unrelated to anything).
just-inj : { A : Set } { x y : A } → ( just x ≡ just y ) → x ≡ y
just-inj refl = refl

●-min-★rn-spine : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  ( ks : Maybe ( KGap s ) ) ( ksr : KGap ( y ● s ` loc ) )
  → ( h1 : ●-min-★rn-go {s} {loc} y ks ≡ just ksr )
  → ( k : KGap ( x ● ( y ● s ` loc ) ` loc₂ ) )
  → ( h2 : ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂} x (just ksr)
           ≡ just k )
  → is-just (●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) ks) ≡ true
●-min-★rn-spine {s} {loc} x y loc₂ ks ksr h1 k h2
    with ●-min-★rn-go {s} {loc} y ks
...   | nothing = ⊥-elim (just≢nothing (sym h1))
...   | just ksr′ with just-inj h1
...     | refl with ●-min-★rn-go {s = ( y ● s ` loc )} {loc₂}
                         x (just ksr)
...       | just (inj₁ m) = refl
...       | just (inj₂ n) = refl
...       | nothing = ⊥-elim (just≢nothing (sym h2))

-- THE ONE-HYPOTHESIS FORM, AT ANY LEFT (§7 (72)): the bridge is
--   Maybe-valued, so its publication at ANY left — sum, spine, star,
--   whatever — is carried by ONE equation, the top-level one. This
--   is `Row★-core-free`'s `h` read the other way; the whole content
--   of a discharge is producing the witness `r`, which the batteries
--   do by computation. The equation IS statable: it never mentions
--   an arm or a with-application.
●-min-★rn-witness : ∀ { s : RE } { loc : ℕ } ( l : RE )
  ( ks : Maybe ( KGap s ) ) ( r : KGap ( l ● s ` loc ) )
  → ( e : ●-min-★rn-go {s} {loc} l ks ≡ just r )
  → is-just (●-min-★rn-go {s} {loc} l ks) ≡ true
●-min-★rn-witness {s} {loc} l ks r e =
  subst (λ z → is-just z ≡ true) (sym e) refl

-- §7 (73): THE `+` CLAUSE AS A LAW. First the clause's shape facts.
--   The `no ¬rp` side is NEVER asked: `rp?` answers `yes` at a `+`
--   node for SCHEMATIC sides — the pair is built from the two
--   sides' min-trees by `choice-lr`, no search involved. (The
--   explicit hypothesis in the law is still needed: the split
--   REWRITES only when an equation pins the pattern variable to the
--   witness one supplies.)
rn?-+-yes : ( a b : RE ) ( loc₂ : ℕ )
  → is-yes? (rp? ( a + b ` loc₂ )) ≡ true
rn?-+-yes a b loc₂ = refl

-- The derivation-free rule publishes over ANY known right status —
--   both of its clauses compose: a minimum gives `mgp-●ʳ`, an EMPTY
--   verdict gives the node's EMPTY verdict. The positive dual of
--   `●-go-known` (§6.2-quinquies); it is the leaf fact for the
--   bridge at pair-free lefts. The bridge COMPUTES to this rule at
--   CONCRETE pair-free nodes but is never IDENTIFIABLE with it at a
--   variable left (the bridge is stuck on the left's shape), and at
--   a concrete SPINE the two sides build different records by
--   different derivation paths — only the decision agrees. Both
--   negatives measured §7 (73); no law here asks more than the
--   decision.
●-go-publish : ∀ { l s : RE } { loc : ℕ } ( ¬rl : ¬ RP l )
  ( ks : KGap s )
  → is-just (●-go {l} {s} {loc} ¬rl (just ks)) ≡ true
●-go-publish {l} {s} {loc} ¬rl ks with ks
... | inj₁ qs  = refl
... | inj₂ ¬ns = refl

-- THE `+` CLAUSE AS A COMPOSITION LAW (§7 (73)): publishing legs
--   plus a publishing fold give a publishing node. The legs are
--   named by equations exactly as in the spine law; the fold's
--   verdict is the ONE extra hypothesis, and it is a bare `is-just`
--   — the fold's datum `k` never appears. This is the DESCENT
--   DIRECTION (a node published FROM its children), which (71) and
--   (72) had only as computed refl; §7 (73) runs it as a
--   derivation-tree discharge of the (72) family's sum nodes.
--   UPDATE (§7 (75)): THE FOLD HYPOTHESIS IS NOT DERIVABLE FROM
--   "BOTH LEGS PUBLISH". Measured at `$ a` + `($ c ● $ d)`: both
--   child records exist, both are the EMPTY verdict, and the scan has
--   no anchor — no pair inside either side and no CROSS pair
--   (`Pair₂` empty) — so `+-lb` answers its "all three families
--   empty" `nothing`, while the NODE publishes the empty verdict.
--   The hypothesis IS derivable from record data: `●-min-★rn-sum-pub`
--   replaces `hfold` by "one leg record carries a minimum"
--   (`+-goM-pub⊎`), and the (74) zero laws cover the gap-zero case.
--   UPDATE (§7 (76)): the hypothesis is ALSO derivable from PAIR data
--   at two empty verdicts — `●-min-★rn-sum-pair` replaces `hfold` by a
--   `MaxLen` evidence for the left leg plus a `Pair₂` witness
--   (`+-goM-pub×`). The two forms cover the anchored shapes; the
--   minimum-free, pair-free one is the counterexample above.
●-min-★rn-sum : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  ( ks : Maybe ( KGap s ) ) ( rp : RP ( a + b ` loc₂ ) )
  → ( hrl : rp? ( a + b ` loc₂ ) ≡ yes rp )
  → ( qa : Maybe ( KGap ( a ● s ` loc ) ) )
  → ( h1 : ●-min-★rn-go {s} {loc} a ks ≡ qa )
  → ( qb : Maybe ( KGap ( b ● s ` suc loc ) ) )
  → ( h2 : ●-min-★rn-go {s} {suc loc} b ks ≡ qb )
  → ( hfold : is-just (+-goM {l = ( a ● s ` loc )}
                             {s = ( b ● s ` suc loc )} {suc (suc loc)}
                             qa qb) ≡ true )
  → is-just (●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) ks) ≡ true
●-min-★rn-sum {s} {loc} a b loc₂ ks rp hrl qa h1 qb h2 hfold
    with rp? ( a + b ` loc₂ ) | hrl
...   | no ¬rp | ()
...   | yes rp′ | refl with ●-min-★rn-go {s} {loc} a ks | h1
...     | qa′ | refl with ●-min-★rn-go {s} {suc loc} b ks | h2
...       | qb′ | refl with +-goM {l = ( a ● s ` loc )} {s = ( b ● s ` suc loc )} {suc (suc loc)} qa′ qb′
...         | just (inj₁ m) = refl
...         | just (inj₂ n) = refl
...         | nothing = ⊥-elim (¬f≡t hfold)

-- THE FOLD'S VERDICT, AS THEOREM (§7 (74)): the one hypothesis of
--   the law above stops being a computation exactly when the fold's
--   ZERO ARMS answer - a gap-zero minimum in a leg record. The
--   mechanism, measured (and it corrects the (73) probes): the (69)
--   one-scrutinee form works only when the engine's case tree
--   LEADS with that test — the bridge's chain does (at a bare star
--   the first thing it asks is `zeroMin?` of the right), the fold
--   does NOT: its zero arms sit BEHIND the `at-dec` pair, and a
--   with-application never unsticks behind a split it did not make.
--   So these laws mirror the fold's LEADING tests; the refutable
--   branches stay wildcards, where an equation hypothesis refined by
--   the split closes them with no reduction at all (the usable half
--   of (72)'s aggregation lesson).

+-goM-zˡ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  ( q : NRP l ) ( eq : keyN { l } q ≡ zero )
  → ( h : zeroMin? { l } kl ≡ just ( q , eq ) )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-zˡ {l} {s} {loc} kl ks q eq h
    with at-dec l zero | at-dec s zero | zeroMin? { l } kl
...   | yes u₀ | yes v₀ | just ( q′ , eq′ ) = refl
...   | yes u₀ | no ¬v  | just ( q′ , eq′ ) = refl
...   | no ¬u  | yes v₀ | just ( q′ , eq′ ) = refl
...   | no ¬u  | no ¬v  | just ( q′ , eq′ ) = refl
...   | _ | _ | nothing = ⊥-elim (just≢nothing (sym h))

+-goM-zʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  ( hn : zeroMin? { l } kl ≡ nothing )
  ( q : NRP s ) ( eq : keyN { s } q ≡ zero )
  → ( h : zeroMin? { s } ks ≡ just ( q , eq ) )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-zʳ {l} {s} {loc} kl ks hn q eq h
    with at-dec l zero | at-dec s zero | zeroMin? { l } kl
       | zeroMin? { s } ks
...   | yes u₀ | yes v₀ | nothing | just ( q″ , eq″ ) = refl
...   | yes u₀ | no ¬v  | nothing | just ( q″ , eq″ ) = refl
...   | no ¬u  | yes v₀ | nothing | just ( q″ , eq″ ) = refl
...   | no ¬u  | no ¬v  | nothing | just ( q″ , eq″ ) = refl
...   | _ | _ | just ( q′ , eq′ ) | _ = ⊥-elim (just≢nothing hn)
...   | _ | _ | nothing | nothing = ⊥-elim (just≢nothing (sym h))

-- The fold's FIRST arm, record-free: both sides reach ε and the
--   node minimum is 0 (`mgp-+-0`) whatever the records say. The
--   side tests are read as booleans, absurd branches by aggregation
--   (the (72) extraction idiom). Non-vacuous: §7 (74) runs it at
--   the ε-node.
+-goM-ε : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  ( u : is-yes? (at-dec l zero) ≡ true )
  ( v : is-yes? (at-dec s zero) ≡ true )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-ε {l} {s} {loc} kl ks u v
    with at-dec l zero | u
...   | no ¬u | ()
...   | yes w₁ | refl with at-dec s zero | v
...     | no ¬v | ()
...     | yes w₂ | refl = refl

-- THE BOUNDS-SCAN ARM AT A RECORD THAT CARRIES A MINIMUM (§7 (75)).
--   The measurement FIRST: the fold's remaining `nothing` IS reachable
--   at two PRESENT records. `$ a` and `($ c ● $ d)` carry no pair
--   inside either side AND no CROSS pair (`Pair₂` empty: every right
--   tree is longer than the left's maximum), which is exactly the
--   "all three families empty" `nothing` of `+-lb`. So the `hfold`
--   hypothesis of the `+` law is NOT derivable from "both legs known".
--   It is a BOUNDS gap, not an unknown truth: at that shape the
--   node's OWN verdict is the empty one (§7 (75) measures
--   `KnownM? (a + c●d)` = `just (inj₂ …)`) — the engine answers, only
--   the record composition does not.
--   What DOES publish the scan is a record carrying a minimum: the
--   `+-lb`/`+-rb` scans anchor at `keyN` of that minimum (`+-rbL`,
--   `+-rbR` answer on every window verdict), and `+-ub` needs the
--   ZERO arms to have declined — both `zeroMin?`s `nothing`, which is
--   exactly what the fold's fourth arm says — after which its no-side
--   leaf contradicts `noSide-zeroMin` and its window leaf
--   `minDiff-ub?-just` (the `+-row` closures, read back as a theorem).
--   MECHANISM, correcting the (74) note: a with-PATTERN supplies no
--   equation for a term written INSIDE the clause body — only the
--   context hypotheses are refined (the `km refl` idiom works because
--   `km`'s TYPE is context). `with … in e` names the equation, and
--   that is what closes these leaves. Nested levels repeat the parent
--   LHS (the `+-row` style): a `...` clause after a nested `with`
--   belongs to the INNER block, so a level-1 clause written with `...`
--   after a nested block is read as a missing case.
-- Used by: `+-goM-pub⊎`, `●-min-★rn-sum-pub`, §7 (75).

minDiff-ub?-⊥ : ∀ { l s : RE } → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( sl : Side ( lenSL l ) ) → ( ss : Side ( lenSL s ) )
  → ( minDiff-ub? { r₁ = l } { r₂ = s } hl hs (WindowSide? l s sl ss)
        ≡ nothing )
  → ⊥
minDiff-ub?-⊥ {l} {s} hl hs sl ss e
  = ¬f≡t (trans (sym (cong is-just e)) (minDiff-ub?-just hl hs sl ss))

noSide-⊥ : ∀ { r : RE } → ( kr : KGap r )
  → ( zeroMin? { r } kr ≡ nothing ) → ( Sem-side ( lenSL r ) ≡ nothing )
  → ⊥
noSide-⊥ {r} kr hn ns
  = ¬f≡t (trans (sym (cong is-just hn)) (noSide-zeroMin kr ns))

+-ub-pub : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) ( ks : KGap s )
  → ( hl : Unbounded l ) → ( hs : Unbounded s )
  → ( hn : zeroMin? { l } kl ≡ nothing )
  → ( hz : zeroMin? { s } ks ≡ nothing )
  → is-just (+-ub { l } { s } { loc } kl ks hl hs) ≡ true
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz with Sem-side (lenSL l) in e₁ | Sem-side (lenSL s) in e₂
... | nothing | _ = ⊥-elim (noSide-⊥ kl hn e₁)
... | just sl | nothing = ⊥-elim (noSide-⊥ ks hz e₂)
+-ub-pub {l} {s} {loc} kl ks hl hs hn hz | just sl | just ss with minDiff-ub? {r₁ = l} {r₂ = s} hl hs (WindowSide? l s sl ss) in em
... | nothing = ⊥-elim (minDiff-ub?-⊥ hl hs sl ss em)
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
  → ( hn : zeroMin? { l } (inj₁ pL) ≡ nothing )
  → ( hz : zeroMin? { s } ks ≡ nothing )
  → is-just (+-go { l } { s } { loc } (inj₁ pL) ks) ≡ true
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubˡ {jl = jl} ks m₁
+-go-pubˡ {l} {s} {loc} {pL} ks hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubˡ {js = js} ks m₂
... | inj₁ hs = +-ub-pub (inj₁ pL) ks hl hs hn hz

+-go-pubʳ : ∀ { l s : RE } { loc : ℕ } ( kl : KGap l ) { pS : MGP s }
  → ( hn : zeroMin? { l } kl ≡ nothing )
  → ( hz : zeroMin? { s } (inj₁ pS) ≡ nothing )
  → is-just (+-go { l } { s } { loc } kl (inj₁ pS)) ≡ true
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz with bounds l
... | inj₂ ( jl , ( u , ( m₁ , _ ) ) ) = +-lb-pubʳ {jl = jl} kl m₁
+-go-pubʳ {l} {s} {loc} kl {pS} hn hz | inj₁ hl with bounds s
... | inj₂ ( js , ( w , ( m₂ , _ ) ) ) = +-rb-pubʳ {js = js} kl m₂
... | inj₁ hs = +-ub-pub kl (inj₁ pS) hl hs hn hz

-- THE FOLD'S `+` SCAN, AS A THEOREM: one leg record that carries a
--   minimum publishes the fold. The zero arms are the fold's own
--   first three clauses (`refl`), and the fourth arm hands the two
--   `zeroMin? ≡ nothing` equations to the scan (`with … in hn/hz`).
+-goM-pubˡ : ∀ { l s : RE } { loc : ℕ } { pL : MGP l } ( ks : KGap s )
  → is-just (+-goM { l } { s } { loc } (just (inj₁ pL)) (just ks)) ≡ true
+-goM-pubˡ {l} {s} {loc} {pL} ks with at-dec l zero | at-dec s zero | zeroMin? { l } (inj₁ pL) in hn | zeroMin? { s } ks in hz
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
+-goM-pubʳ {l} {s} {loc} kl {pS} with at-dec l zero | at-dec s zero | zeroMin? { l } kl in hn | zeroMin? { s } (inj₁ pS) in hz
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

-- The `+` law with the fold hypothesis REPLACED by record data: at a
--   node whose legs publish as records, one leg carrying a minimum is
--   enough (§7 (75)). Dropping it entirely is impossible - the
--   measurement above is the counterexample - and the both-empty case
--   is where the scan genuinely has no anchor.
●-min-★rn-sum-pub : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  ( ks : Maybe ( KGap s ) ) ( rp : RP ( a + b ` loc₂ ) )
  → ( hrl : rp? ( a + b ` loc₂ ) ≡ yes rp )
  → ( kl : KGap ( a ● s ` loc ) )
  → ( h1 : ●-min-★rn-go {s} {loc} a ks ≡ just kl )
  → ( kz : KGap ( b ● s ` suc loc ) )
  → ( h2 : ●-min-★rn-go {s} {suc loc} b ks ≡ just kz )
  → ( hrec : MGP ( a ● s ` loc ) ⊎ MGP ( b ● s ` suc loc ) )
  → is-just (●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) ks) ≡ true
●-min-★rn-sum-pub {s} {loc} a b loc₂ ks rp hrl kl h1 kz h2 hrec
  = ●-min-★rn-sum {s} {loc} a b loc₂ ks rp hrl (just kl) h1 (just kz) h2
      (+-goM-pub⊎ {l = ( a ● s ` loc )} {s = ( b ● s ` suc loc )}
                  {loc = suc (suc loc)} kl kz hrec)

-- THE BRIDGE AT A PAIR-FREE LEFT, AS A LAW (§7 (86)). Every earlier
--   bridge law is HYPOTHESIS-INDEXED: (75) and (76) discharge the
--   fold's decline-risk from RECORD data or PAIR data AT THE LEGS.
--   This one reads the LEFT ALONE. A left carries NO related pair
--   only if it is ε, a letter, or a `●` of two such factors: `rp?`
--   answers `yes` AT EVERY `+` (the cross pair) and AT EVERY `*`
--   (the star-cons-nil pair) - the two refuted clauses below are
--   exactly those, closed by the witnesses `rp?` itself builds. Over
--   such a left the bridge PEELS the `●`-chain and forwards the
--   right's OWN minimum through `mgp-●ʳ`/`mgp-inv-assoc`: it CANNOT
--   decline, and what it publishes is a MINIMUM, not merely a
--   record. The `●` helper is the induction step at a `●` node:
--   publishing legs, publishing node (the same split the bridge's
--   own clause makes, with the `inj₂` leg case closed by the leg
--   record). Used by: ●-min-★rn-go-¬rp, ●-min-★rn-go-●-pub.
●-min-★rn-go-● : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  ( ks : KGap s )
  → ( m₂ : MGP ( y ● s ` loc ) )
  → ( h1 : ●-min-★rn-go {s} {loc} y (just ks) ≡ just (inj₁ m₂) )
  → ( m₃ : MGP ( x ● ( y ● s ` loc ) ` loc₂ ) )
  → ( h2 : ●-min-★rn-go {s = ( y ● s ` loc )} {loc = loc₂} x (just (inj₁ m₂))
           ≡ just (inj₁ m₃) )
  → Σ[ mq ∈ MGP ( ( x ● y ` loc₂ ) ● s ` loc ) ]
      ( ●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)
        ≡ just (inj₁ mq) )
●-min-★rn-go-● {s} {loc} x y loc₂ ks m₂ h1 m₃ h2
    with ●-min-★rn-go {s} {loc} y (just ks) | h1
...   | nothing | ()
...   | just (inj₁ m₂′) | refl
      with ●-min-★rn-go {s = ( y ● s ` loc )} {loc = loc₂} x (just (inj₁ m₂′))
        | h2
...     | nothing | ()
...     | just (inj₂ ¬nrp) | _ = ⊥-elim (¬nrp (proj₁ m₃))
...     | just (inj₁ m₃′) | refl
          = mgp-inv-assoc {x} {y} {s} {loc₂} {loc} m₃′ , refl

-- The BIT form of that helper: at a `●` root, PUBLISHING LEGS make a
--   PUBLISHING node. Note what is NOT assumed: no pair-freeness, no
--   RP data - the hypotheses are the two leg equations alone, so any
--   way of producing those equations (the (86) law, the (75) fold, a
--   machine measurement) feeds this. Used by: §7 (88).
●-min-★rn-go-●-pub : ∀ { s : RE } { loc : ℕ } ( x y : RE ) ( loc₂ : ℕ )
  ( ks : KGap s )
  → ( m₂ : MGP ( y ● s ` loc ) )
  → ( h1 : ●-min-★rn-go {s} {loc} y (just ks) ≡ just (inj₁ m₂) )
  → ( m₃ : MGP ( x ● ( y ● s ` loc ) ` loc₂ ) )
  → ( h2 : ●-min-★rn-go {s = ( y ● s ` loc )} {loc = loc₂} x
             (just (inj₁ m₂)) ≡ just (inj₁ m₃) )
  → is-just (●-min-★rn-go {s} {loc} ( x ● y ` loc₂ ) (just ks)) ≡ true
●-min-★rn-go-●-pub {s} {loc} x y loc₂ ks m₂ h1 m₃ h2
    with ●-min-★rn-go-● {s} {loc} x y loc₂ ks m₂ h1 m₃ h2
...   | ( mq , e ) = subst (λ z → is-just z ≡ true) (sym e) refl

-- THE LAW: at a left that carries NO related pair the bridge
--   publishes over ANY right status that carries a minimum, and what
--   it publishes is a MINIMUM. Base ε and letter: `rp?` genuinely
--   answers `no` and the bridge's own `●-go` clause forwards the
--   record through `mgp-●ʳ`. Star and `+`: the hypothesis is refuted
--   by the pair `rp?` builds there. `●`: the induction, with the
--   pair-freeness of BOTH factors read off `¬ RP (x ● y)` through
--   `rp-●ˡ`/`rp-●ʳ` and the new right status for the far-left leg
--   from `mgp-●ʳ`. Used by: ●-min-★rn-go-¬rp-pub, §7 (86).
●-min-★rn-go-¬rp : ∀ { s : RE } { loc : ℕ } ( l : RE ) ( ks : KGap s )
  → ( m : MGP s ) → ( ¬rl : ¬ RP l )
  → Σ[ mq ∈ MGP ( l ● s ` loc ) ]
      ( ●-min-★rn-go {s} {loc} l (just ks) ≡ just (inj₁ mq) )
●-min-★rn-go-¬rp {s} {loc} ε ks m ¬rl with rp? ε | ks
...   | no ¬rε | inj₁ mq = mgp-●ʳ {l = ε} {s} {loc} ¬rε mq , refl
...   | no ¬rε | inj₂ ¬ns = ⊥-elim (¬ns (proj₁ m))
...   | yes rε | _ = ⊥-elim (¬rl rε)
●-min-★rn-go-¬rp {s} {loc} ( $ c ` l₁ ) ks m ¬rl
    with rp? ( $ c ` l₁ ) | ks
...   | no ¬r$ | inj₁ mq = mgp-●ʳ {l = ( $ c ` l₁ )} {s} {loc} ¬r$ mq , refl
...   | no ¬r$ | inj₂ ¬ns = ⊥-elim (¬ns (proj₁ m))
...   | yes r$ | _ = ⊥-elim (¬rl r$)
●-min-★rn-go-¬rp {s} {loc} ( mp * nε ` l₁ ) ks m ¬rl
    with rp? ( mp * nε ` l₁ ) | ks
...   | no ¬r★ | _ = ⊥-elim (¬r★ ( ListU {r = mp} {nε} {loc = l₁}
                      (anyTree mp ∷ []) , ( ListU {r = mp} {nε} {loc = l₁} []
                        , GreedyOrder.sub (GreedyOrder.star-cons-nil
                            {mp} {l₁} {nε} {anyTree mp} {[]}) ) ))
...   | yes r★ | _ = ⊥-elim (¬rl r★)
●-min-★rn-go-¬rp {s} {loc} ( x ● y ` loc₂ ) ks m ¬rl
    with (●-min-★rn-go-¬rp {s} {loc} y ks m
           (λ q → ¬rl (Descend.rp-●ʳ {l = x} {s = y} {loc = loc₂} q)))
...   | ( m₂ , h1 )
      with (●-min-★rn-go-¬rp {s = ( y ● s ` loc )} {loc = loc₂} x (inj₁ m₂)
             (mgp-●ʳ {l = y} {s} {loc}
                (λ q → ¬rl (Descend.rp-●ʳ {l = x} {s = y} {loc = loc₂} q)) m)
             (λ q → ¬rl (Descend.rp-●ˡ {l = x} {s = y} {loc = loc₂} q)))
...     | ( m₃ , h2 ) = ●-min-★rn-go-● {s} {loc} x y loc₂ ks m₂ h1 m₃ h2
●-min-★rn-go-¬rp {s} {loc} ( a + b ` loc₂ ) ks m ¬rl
    = ⊥-elim (¬rl ( LeftU (anyTree a) , ( RightU (anyTree b)
                    , GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₂}
                                        {anyTree a} {anyTree b}) ) ))

-- the bit form; and the SAME conclusion at a RELATED `+` left - such
--   a left IS related (the cross pair is its pair), so only the two
--   LEGS must be pair-free, and publication then comes from the
--   record data the law produces for them (§7 (75)). Used by:
--   ●-row★-rn-+, §7 (86).
●-min-★rn-go-¬rp-pub : ∀ { s : RE } { loc : ℕ } ( l : RE )
  ( ks : KGap s ) → ( m : MGP s ) → ( ¬rl : ¬ RP l )
  → is-just (●-min-★rn-go {s} {loc} l (just ks)) ≡ true
●-min-★rn-go-¬rp-pub {s} {loc} l ks m ¬rl
    with ●-min-★rn-go-¬rp {s} {loc} l ks m ¬rl
...   | ( mq , e ) = subst (λ z → is-just z ≡ true) (sym e) refl

●-min-★rn-go-+¬rp : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  ( ks : KGap s ) → ( m : MGP s )
  → ( ¬ra : ¬ RP a ) → ( ¬rb : ¬ RP b )
  → is-just (●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks)) ≡ true
●-min-★rn-go-+¬rp {s} {loc} a b loc₂ ks m ¬ra ¬rb
    with (●-min-★rn-go-¬rp {s} {loc} a ks m ¬ra)
      | (●-min-★rn-go-¬rp {s} {suc loc} b ks m ¬rb)
...   | ( m₂ , h1 ) | ( m₃ , h2 ) with rp? ( a + b ` loc₂ ) in hrl
...   | yes rp = ●-min-★rn-sum-pub {s} {loc} a b loc₂ (just ks) rp hrl
                   (inj₁ m₂) h1 (inj₁ m₃) h2 (inj₁ m₂)
...   | no ¬rab = ⊥-elim (¬rab ( LeftU (anyTree a)
                    , ( RightU (anyTree b)
                      , GreedyOrder.sub (GreedyOrder.choice-lr {a} {b} {loc₂}
                                          {anyTree a} {anyTree b}) ) ))

-- `Row★-core-free`'s `nothing` hypothesis, REFUTED at that whole
--   class: at a `+`-rooted left with pair-free legs the bridge
--   NEVER declines. What stays open is a left that is related
--   through its own structure - `●` with a related factor, or a `+`
--   with a related leg. Used by: §7 (86).
●-row★-rn-+ : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  ( ks : KGap s ) → ( m : MGP s )
  → ( ¬ra : ¬ RP a ) → ( ¬rb : ¬ RP b )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks)
          ≡ nothing ) → ⊥
●-row★-rn-+ {s} {loc} a b loc₂ ks m ¬ra ¬rb h
    = ⊥-elim (¬f≡t (subst (λ z → is-just z ≡ true) h
                      (●-min-★rn-go-+¬rp {s} {loc} a b loc₂ ks m
                         ¬ra ¬rb)))

-- helper (§7 (90)): star body ORDER data swapped to a star pair of
--   key ZERO — `star-zeroPair` at an `RP` argument: the swap needs NO
--   length slack (its two sides have EQUAL lengths by construction),
--   exactly the data the `mgpZ?` `lift-swap` arm consumes.
-- Used by: ●-goM-pub★.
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
-- Used by: ●-goM-pub★.
zeroMin?-min : ∀ { r : RE } ( p : MGP r ) → ( q : NRP r )
  → ( keyN {r} q ≡ zero )
  → is-just (zeroMin? { r } (inj₁ p)) ≡ true
zeroMin?-min {r} ( p , minp ) q q0 with keyN { r } p ≤? zero
... | yes p0 = refl
... | no ¬p0
    = ⊥-elim (¬p0 (subst (λ w → keyN { r } p Nat.≤ w) q0 (minp q)))

-- THE STAR LEFT WITH A RELATED BODY (§7 (90)): the record list
--   `●-goM` NEVER declines — over ANY right status, and whatever
--   record the left itself carries. The minimality field of ANY `kl`
--   bounds it by the swapped zero pair, so its zero test is YES, and
--   `●-goM`'s first arm publishes through `mgp-●-0`. The `inj₂` arm
--   is absurd: every star carries the structural pair (`star-cons-nil`).
-- Used by: ●-row★-core-★, §7 (90).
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
... | inj₁ q with zeroMin? (inj₁ q) in z
...   | just ( q₀ , eq ) = refl
...   | nothing with star-zeroPair-RP {m} {nε} {loc₂} rp
...     | ( qz , z0 )
          = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) z
                     (zeroMin?-min q qz z0)))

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

-- helper (§7 (91)): the zero test NEVER FAILS at a star over a body
--   with an ORDER pair — the (90) refutation named standalone: any
--   record bounds the swapped zero pair, so its test is YES.
-- Used by: KnownM?-★rel.
zeroMin?≢no-★rel : ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m ) → ( kl : KGap ( m * nε ` loc₂ ) )
  → ( z : zeroMin? { r = ( m * nε ` loc₂ ) } kl ≡ nothing ) → ⊥
zeroMin?≢no-★rel m nε loc₂ rp (inj₂ ¬nl) z
    = ⊥-elim (¬nl ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , ( GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]})
                , z≤n ) ) ))
zeroMin?≢no-★rel m nε loc₂ rp (inj₁ q) z
    with star-zeroPair-RP {m} {nε} {loc₂} rp
... | ( qz , z0 )
      = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) z
                 (zeroMin?-min q qz z0)))

-- THE ORACLE IS TOTAL AT THE STAR FAMILY (§7 (91)): at a node whose
--   left is a star over a body carrying an ORDER pair, `KnownM?`
--   NEVER declines — NO hypothesis on the right, not its record, not
--   its decidability. The proof mirrors `KnownM?`'s `●` clause one
--   with-level at a time (the `●-row★-reduce` pattern): the `no` arm
--   of `rp?` at the star is absurd against the structural pair; a
--   declining LEFT record is absurd against `★-knownM`; and past the
--   published left record the goal EXPOSES `●-goM`'s own first
--   scrutinee (`zeroMin? kL`), whose `nothing` polarity is refuted
--   by `zeroMin?≢no-★rel` and whose `just` polarity publishes the
--   clause outright. The clause's BRIDGE arm — the (89) decline — is
--   never REACHED: the star-with-related-body family is OFF the
--   row's open list entirely.
KnownM?-★rel : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( e : KnownM? ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM?-★rel {s} {loc} m nε loc₂ rp e
    with rp? ( m * nε ` loc₂ ) | KnownM? ( m * nε ` loc₂ ) in q | KnownM? s
KnownM?-★rel {s} {loc} m nε loc₂ rp e
  | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]}) ) ))
KnownM?-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
KnownM?-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks
    with zeroMin? { r = ( m * nε ` loc₂ ) } kL in z
KnownM?-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks | just ( q₀ , eq ) = just≢nothing e
KnownM?-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks | nothing
    = ⊥-elim (zeroMin?≢no-★rel m nε loc₂ rp kL z)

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
-- Used by: §7 (96) (SumTests restates the whole (95) battery as
--   corollaries).

●-rn-★¬rp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★¬rp-core {s} {loc} m nε loc₂ r★ ¬rm ks ¬Us e with zeroMin? ks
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
  → ( zb : is-just (zeroMin? ks) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★0ʳ-core {s} {loc} m nε loc₂ r★ ks zb e with zeroMin? ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing = ⊥-elim (¬f≡t zb)

●-rn-★0ʳ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ks : KGap s )
  → ( zb : is-just (zeroMin? ks) ≡ true )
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
--   `cat-zero-pmp?` (Semilinear: PUMP DESCRIPTOR of the right +
--   PAIR-FREE body of the left ⟹ the cat's zero pair, built).
--   The law takes that decision as the hypothesis; the right's
--   boundedness, its body, even its OWN zero status are NOT
--   asked. Proof mechanism adds one measured fact to (96): at the
--   UNBOUNDED branch the chain AUTO-REDUCES through the star arm
--   (engine declines under `inj₁`) and the three shape-failing
--   padding arms — no splits for them; only the neutral
--   `cat-zero-pmp?` needs splitting (bit refutes its `nothing`;
--   its `just` makes the meet arm a CONSTRUCTOR). The bounded
--   branch keeps (96)'s forced star arm — and returning to it
--   after the nested chain needs (91)'s EXPLICIT full-LHS clause
--   style: the dot syntax mis-attaches a sibling branch to the
--   nearest with-group (measured twice).
-- Used by: §7 (97) (node (iii) of the (95) battery restated as a
--   corollary; a never-measured ★-over-★-related-body node).

●-rn-★pmp-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( p0 : is-just ( cat-zero-pmp? m nε loc₂ loc s ) ≡ true )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★pmp-core {s} {loc} m nε loc₂ r★ ¬rm ks p0 e with zeroMin? ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp? m nε loc₂ loc s )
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
  → ( p0 : is-just ( cat-zero-pmp? m nε loc₂ loc s ) ≡ true )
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
  → ( cls : ( is-just ( zeroMin? {r = s} ks ) ≡ true )
          Sum.⊎ ( ( Unbounded s → ⊥ )
                  Sum.⊎ ( is-just ( cat-zero-pmp? m nε loc₂ loc s )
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
--   `zeroMin?-yes` at the `inj₁` verdict and the class's pair
--   refuting the `inj₂` verdict on the spot — and a PASSED left
--   zero test fires the list's FIRST arm, mirroring the (104)
--   case walk. ORDER MATTERS, measured: match `kl` by CONSTRUCTOR
--   pattern in the clause left-hand side (its occurrences in `g`
--   refine), THEN split the engine's own scrutinee `zeroMin?
--   (inj₁ p)` at the refined argument, so the `●-goM` clause
--   under `g` fires; the combined-group form `with zeroMin? kl
--   in z₀ | kl` left that clause FROZEN as a with-application
--   (`UnequalTerms`). The class is passed AS DATA (a Σ) and
--   consumed at the two refutation branches; `h` is never read.
-- Used by: §7 (107) of `SumTests` (the (89) node through a SECOND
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
    with zeroMin? {r = l} (inj₁ p) in z₀
... | just w  = just≢nothing g
... | nothing = ⊥-elim
                  (¬f≡t (subst (λ x → is-just x ≡ true) z₀
                               (zeroMin?-yes p zc)))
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
-- Used by: §7 (108) of `SumTests`.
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

-- (98) THE ORACLE SIDE OF THE FAMILY: the SAME three laws stated
--   for the ORACLE `KnownM?` at a pair-free-body star left. The
--   hypotheses are the ORACLE record bit `hs` (the right's record
--   exists) plus the same s-level / value-level hypotheses as the
--   bridge laws; the measured machine bits `g95-n*-mach` become
--   corollaries. PROOF MECHANISM (measured, P98 rounds 1-9): past
--   the oracle prefix the refined `e` is the FROZEN with-applica-
--   tion of the generated clause functions — NO equation bridges
--   the chain to a plain call. What drives the chain is the case
--   split ITSELF: writing `with` on the engine's own scrutinees,
--   in order, reduces the chain arm by arm (measured: every
--   whole-call split fires the matching engine clause given the
--   arguments match — the star's RP pair is CONCRETE (built from
--   `minTree m`, the same witness the `no ¬r★` refutation uses),
--   so it is spelled, never an opaque pattern variable; a
--   wildcard-only re-split does NOT fire it). SYNTAX (measured):
--   once a section descends into a nested `with`, a sibling
--   section of an outer split ending in a NEW `with` raises
--   UnexpectedWithPatterns as an ellipsis line — it must be an
--   EXPLICIT full-pattern-vector clause, the (97) `inj₂ bb`
--   idiom; hence each `●-goM-r` arm after the first is its own
--   explicit clause. The deepest `just` arms need not be
--   completed — the (96)/(97) cores' shape. `●-goM-flat` has no
--   internal with, so its plain call matches the chain directly.
KnownM?-★¬rp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( ¬rm : ¬ RP m )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : KnownM? ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM?-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
    with rp? ( m * nε ` loc₂ ) | KnownM? ( m * nε ` loc₂ ) in q | KnownM? s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin? kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal? s
...       | yes rs | _ with ( zeroMin? ks₁ )
...         | just ( q₁ , eq₁ ) = just≢nothing e
...         | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                                (just kL)
                                ( ListU {m} {nε} {loc₂}
                                  ( proj₁ (proj₂ (minTree m)) ∷ [] )
                                , ( ListU {m} {nε} {loc₂} []
                                  , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                      {m} {loc₂} {nε}
                                      { proj₁ (proj₂ (minTree m)) }
                                      {[]} ) ) ) )
...           | just m₁ = just≢nothing e
...           | nothing with rp? m
...             | yes rm = ⊥-elim (¬rm rm)
...             | no ¬rp with bounds s
...               | inj₁ hl = ⊥-elim (¬Us hl)
...               | inj₂ bb with ( ●-min-★-go {s} {loc}
                                     ( m * nε ` loc₂ ) ks₁ )
...                 | just m₂ = just≢nothing e
KnownM?-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin? ks₁ )
...   | just ( q₁ , eq₁ ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          (just kL)
                          ( ListU {m} {nε} {loc₂}
                            ( proj₁ (proj₂ (minTree m)) ∷ [] )
                          , ( ListU {m} {nε} {loc₂} []
                            , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                {m} {loc₂} {nε}
                                { proj₁ (proj₂ (minTree m)) }
                                {[]} ) ) ) )
...     | just m₁ = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl = ⊥-elim (¬Us hl)
...         | inj₂ bb with ( ●-min-★-go {s} {loc}
                               ( m * nε ` loc₂ ) ks₁ )
...           | just m₂ = just≢nothing e
KnownM?-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin? ks₁ )
...     | just ( q₁ , eq₁ ) = just≢nothing e
...     | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                            (just kL)
                            ( ListU {m} {nε} {loc₂}
                              ( proj₁ (proj₂ (minTree m)) ∷ [] )
                            , ( ListU {m} {nε} {loc₂} []
                              , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                  {m} {loc₂} {nε}
                                  { proj₁ (proj₂ (minTree m)) }
                                  {[]} ) ) ) )
...       | just m₁ = just≢nothing e
...       | nothing with rp? m
...         | yes rm = ⊥-elim (¬rm rm)
...         | no ¬rp with bounds s
...           | inj₁ hl = ⊥-elim (¬Us hl)
...           | inj₂ bb with ( ●-min-★-go {s} {loc}
                                  ( m * nε ` loc₂ ) ks₁ )
...             | just m₂ = just≢nothing e

KnownM?-★pmp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( ¬rm : ¬ RP m )
  → ( p0 : is-just ( cat-zero-pmp? m nε loc₂ loc s ) ≡ true )
  → ( e : KnownM? ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
    with rp? ( m * nε ` loc₂ ) | KnownM? ( m * nε ` loc₂ ) in q | KnownM? s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin? kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal? s
...       | yes rs | _ with ( zeroMin? ks₁ )
...         | just ( q₁ , eq₁ ) = just≢nothing e
...         | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                                (just kL)
                                ( ListU {m} {nε} {loc₂}
                                  ( proj₁ (proj₂ (minTree m)) ∷ [] )
                                , ( ListU {m} {nε} {loc₂} []
                                  , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                      {m} {loc₂} {nε}
                                      { proj₁ (proj₂ (minTree m)) }
                                      {[]} ) ) ) )
...           | just m₁ = just≢nothing e
...           | nothing with rp? m
...             | yes rm = ⊥-elim (¬rm rm)
...             | no ¬rp with bounds s
...               | inj₁ hl with ( cat-zero-pmp? m nε loc₂ loc s )
...                 | nothing = ⊥-elim (¬f≡t p0)
...                 | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                               ( m * nε ` loc₂ ) ks₁ )
...                   | just m₂ = just≢nothing e
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | yes rs | _ | nothing
    | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin? ks₁ )
...   | just ( q₁ , eq₁ ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          (just kL)
                          ( ListU {m} {nε} {loc₂}
                            ( proj₁ (proj₂ (minTree m)) ∷ [] )
                          , ( ListU {m} {nε} {loc₂} []
                            , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                {m} {loc₂} {nε}
                                { proj₁ (proj₂ (minTree m)) }
                                {[]} ) ) ) )
...     | just m₁ = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp? m nε loc₂ loc s )
...           | nothing = ⊥-elim (¬f≡t p0)
...           | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks₁ )
...             | just m₂ = just≢nothing e
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing | nothing
    | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin? ks₁ )
...     | just ( q₁ , eq₁ ) = just≢nothing e
...     | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                            (just kL)
                            ( ListU {m} {nε} {loc₂}
                              ( proj₁ (proj₂ (minTree m)) ∷ [] )
                            , ( ListU {m} {nε} {loc₂} []
                              , GreedyOrder.sub (GreedyOrder.star-cons-nil
                                  {m} {loc₂} {nε}
                                  { proj₁ (proj₂ (minTree m)) }
                                  {[]} ) ) ) )
...       | just m₁ = just≢nothing e
...       | nothing with rp? m
...         | yes rm = ⊥-elim (¬rm rm)
...         | no ¬rp with bounds s
...           | inj₁ hl with ( cat-zero-pmp? m nε loc₂ loc s )
...             | nothing = ⊥-elim (¬f≡t p0)
...             | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                            ( m * nε ` loc₂ ) ks₁ )
...               | just m₂ = just≢nothing e
KnownM?-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
    | nothing | nothing | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e

-- (98c) ZERO-MIN right: the value-level bit (the `●-row★-0ʳ`
--   form — the split's record is not nameable in a signature);
--   the case refinement rewrites `KnownM? s` inside `z` and the
--   chain's own `zeroMin?` split refutes it at `nothing`.
KnownM?-★0ʳ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM? s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM? s) ≡ true )
  → ( e : KnownM? ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM?-★0ʳ {s} {loc} m nε loc₂ hs z e
    with rp? ( m * nε ` loc₂ ) | KnownM? ( m * nε ` loc₂ ) in q | KnownM? s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin? kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal? s
...       | yes rs | _ with ( zeroMin? ks₁ )
...         | just ( q₁ , eq₁ ) = just≢nothing e
...         | nothing = ¬f≡t z
KnownM?-★0ʳ {s} {loc} m nε loc₂ hs z e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin? ks₁ )
...   | just ( q₁ , eq₁ ) = just≢nothing e
...   | nothing = ¬f≡t z
KnownM?-★0ʳ {s} {loc} m nε loc₂ hs z e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin? ks₁ )
...     | just ( q₁ , eq₁ ) = just≢nothing e
...     | nothing = ¬f≡t z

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
-- Used by: `+-goM-pub×`, `●-min-★rn-sum-pair`, §7 (76).

gapped≤MaxLen : ∀ { l s : RE } { jl : ℕ } → ( p : Pair₂ l s )
  → ( m₁ : MaxLen l jl ) → gapped p Nat.≤ jl
gapped≤MaxLen {l} {s} ( u , ( v , _ ) ) m₁
  = ≤-trans (m∸n≤m (lenU {l} u) (lenU {s} v)) (len-MaxLen m₁ u)

-- a MAXIMUM evidence and unboundedness are exclusive: `bounds` really
--   does choose between them. Used by: `+-go-pub×`.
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
-- Used by: §7 (109).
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
  → ( eq : cat-zero-pmp? m nε loc₂ loc s ≡ nothing )
  → zeroMin? {r = s} ks ≡ nothing → ⊥

-- THE CLAIM, DISCHARGED BY A CLASS. (110): a right whose
--   related-pair class CONTAINS a zero pair refutes zero-freeness
--   of EVERY record — the engine's zero test answers on all of
--   them, so `Dich` holds at every record FORM of such a right.
--   The class argument of the (105)/(107)/(109)
--   calculus was hand-carried at measured records; this makes the
--   discharge a LAW from a constructed pair. The `inj₁` form
--   needs ONE bridge, measured: the claim's third argument is a
--   `Maybe` equation (`zeroMin? ks ≡ nothing`) while the (83)
--   pair of lemmas answers in `Bool` bits (`is-just … ≡ true`);
--   the two polarities meet through the head of `just`
--   (`Maybe-polarity` below, one `rewrite`). The `inj₂` form is
--   ABSURD in this hypothesis — the constructed pair inhabits the class the
--   verdict denies.
-- Used by: §7 (110).
Maybe-polarity : {A : Set} {a : Maybe A}
  → is-just a ≡ true → a ≡ nothing → ⊥
Maybe-polarity {a = a} i j rewrite j = ¬f≡t i

ZeroGap→Dich : ∀ { m : RE } ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( zq : Σ[ q ∈ NRP s ] ( keyN { s } q ≡ zero ) )
  → Dich m nε loc₂ loc s ks
ZeroGap→Dich {m} nε loc₂ loc s (inj₁ p) zq hl eq z₀
    = Maybe-polarity (zeroMin?-yes {r = s} p zq) z₀
ZeroGap→Dich {m} nε loc₂ loc s (inj₂ ¬nrp) ( q , eq ) hl eq₂ z₀
    = ⊥-elim (¬nrp q)

-- THE COMPLEMENT OF THE (111) COUNTEREXAMPLE, PROVED (112): the
--   counterexample is exactly the PAIRED body, and at a PAIR-FREE
--   body the claim HOLDS. The reason is the SEMILINEAR CORE: a
--   descriptor-less description carries a ZERO PAIR. Helper C
--   first: at a pair-free regex the descriptor search SUCCEEDS
--   with a BOUND — a sum or a star is ABSURD (the constructed
--   pairs of `rp?`: `choice-lr`, `star-cons-nil`), a letter or ε
--   answers by its own bound, and a concatenation MERGES two
--   bounds into a bound.
-- Used by: noSide-ZeroGap.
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
-- Used by: Dich-pf, §7 (112).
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
-- Used by: §7 (112).
Dich-pf : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( ¬rm : ¬ RP m )
  → Dich m nε loc₂ loc s ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ with ks
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p
    with rp? m | Sem-side (lenSL s) in sa
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀ | inj₁ p | no ¬rm′ | nothing
    = Maybe-polarity (zeroMin?-yes p (noSide-ZeroGap s sa)) z₀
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

-- THE HONEST WEAKENING (113): the claim's `Unbounded s` argument
--   is consumed by EXACTLY ONE proof arm — refuting the
--   BOUNDED-descriptor decline reason through `sd-bdd-¬ub`. The
--   claim stated at that refutation ITSELF — no `Side-bdd`
--   witness exists (the (109)(A) `β`-name for that nonexistence)
--   — is a STRICT generalization: witness-absence is derivable
--   without the `Unbounded` vocabulary (the (109) battery item
--   `g109-β-d2★` at ` d2★ ` IS such a proof).
Dich-β : ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → Set
Dich-β m nε loc₂ loc s ks = ( ¬b : ( b : Side-bdd (lenSL s) ) → ⊥ )
  → ( eq : cat-zero-pmp? m nε loc₂ loc s ≡ nothing )
  → zeroMin? {r = s} ks ≡ nothing → ⊥

-- the connection read one way: `Unbounded` proves witness-absence
--   (`sd-bdd-¬ub`), so the weakened claim IMPLIES the named one
--   at every point.
Dich-β→Dich : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → Dich-β m nε loc₂ loc s ks
  → Dich m nε loc₂ loc s ks
Dich-β→Dich m nε loc₂ loc s ks d hl eq z₀ = d (λ b → sd-bdd-¬ub b hl) eq z₀

-- THE GENERALIZED THEOREM: the (112) descent verbatim, the ONE
--   arm that used `hl` now refuted by the hypothesis ITSELF.
-- Used by: §7 (113).
Dich-β-pf : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( ¬rm : ¬ RP m )
  → Dich-β m nε loc₂ loc s ks
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ with ks
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p
    with rp? m | Sem-side (lenSL s) in sa
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | nothing
    = Maybe-polarity (zeroMin?-yes p (noSide-ZeroGap s sa)) z₀
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | just sd
    with side-form? sd
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (¬b sb)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp
    with rp? m | Sem-side (lenSL s) in sa
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | nothing
    = ⊥-elim (¬nrp (proj₁ (noSide-ZeroGap s sa)))
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    with side-form? sd
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₂ sb = ⊥-elim (¬b sb)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D with rp? m
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | yes rp₂ = ⊥-elim (¬rm rp₂)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₂ ¬nrp | no ¬rm′ | just sd
    | inj₁ D | no ¬rm″ = ⊥-elim (just≢nothing eq)

-- THE UNCONDITIONAL CONTENT, A CASE SUM (113): a declined meet
--   either READS THE LEFT (`RP m` — the (111) third reason, now a
--   NAMED disjunct) or REFUTES the record. This SUBSUMES both
--   increments: the (111) counterexample sits on the LEFT
--   disjunct, the (112) theorem is the RIGHT one. Decided by
--   `rp?` — no new semantics.
-- Used by: §7 (113).
Dich-rp⊎ : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s )
  → Unbounded s
  → ( eq : cat-zero-pmp? m nε loc₂ loc s ≡ nothing )
  → RP m ⊎ ( zeroMin? {r = s} ks ≡ nothing → ⊥ )
Dich-rp⊎ m nε loc₂ loc s ks hl eq with rp? m
...   | yes rp = inj₁ rp
...   | no ¬rm = inj₂ (λ z₀ → Dich-pf m nε loc₂ loc s ks ¬rm hl eq z₀)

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
...   | inj₁ hl | no ¬rm with cat-zero-pmp? m nε loc₂ loc s in p0
...     | just w₂ = ●-row★-core-★-cls m nε loc₂ rp★ kl ks g h
                    (inj₂ (inj₂ (subst (λ x → is-just x ≡ true)
                                       (sym p0) refl)))
...     | nothing with zeroMin? {r = s} ks
...       | just w  = ⊥-elim (just≢nothing h)
...       | nothing = ⊥-elim (dich hl refl refl)

-- The class argument of a star leg (the argument (96)/(97)/(105)
--   take by pattern and the (108) router's legs consume), COMPUTED
--   from the named claim: under `Dich` no bridge-side leg needs a
--   hand-supplied bit any more. (The refutation `¬rp` of the
--   body's pair is a parameter — at a PAIRED body the claim is
--   not the right statement, and the (90) path answers instead.)
★-cls-Dich : ∀ { s : RE } { loc : ℕ }
  ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( ¬rm : ¬ RP m ) → ( ks : KGap s )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ( is-just ( zeroMin? {r = s} ks ) ≡ true )
    Sum.⊎ ( ( Unbounded s → ⊥ )
          Sum.⊎ ( is-just ( cat-zero-pmp? m nε loc₂ loc s ) ≡ true ) )
★-cls-Dich {s} {loc} m nε loc₂ ¬rm ks dich
    with bounds s | zeroMin? {r = s} ks
...   | _ | just w  = inj₁ refl
...   | inj₂ ( _ , ( _ , ( mk , _ ) ) ) | nothing
      = inj₂ (inj₁ (¬ub-of-ml mk))
...   | inj₁ hl | nothing with cat-zero-pmp? m nε loc₂ loc s
...     | just w₂ = inj₂ (inj₂ refl)
...     | nothing = ⊥-elim (dich hl refl refl)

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
--   splitting `bounds`/`cat-zero-pmp?`/`KnownM? s` INSIDE the
--   proof fails for TWO independent toolchain reasons. (A) THE
--   CASE BITS: at variable level a `refl` for a split bit is
--   accepted only where the occurrence sits in a CONTEXT type (the
--   (113) ★-cls-Dich pattern works that way); against a CALLEE
--   signature occurrence the term is never rewritten — `refl`
--   checked at `is-just (cat-zero-pmp? m nε loc₂ loc s) ≡ true` read
--   the δ-unfolded stuck term `cat-zero-pmp? … | Sem-side (lenSL s)`
--   and failed. That is exactly why every star-leg theorem of
--   (96)–(98) takes its cell bits as EXPLICIT hypotheses. (B) THE
--   Δ-TREE of `KnownM? ( m★ ● s )` CONTAINS `rp? m` (through
--   `mgpZ?` at a star) and `KnownM? s`: splitting either rewrites
--   the δ-unfoldings of the hypothesis `e : KnownM? (…) ≡ nothing`
--   in the context, and the legs expect `e` UNREWRITTEN — a split
--   of `rp? m` up front to reach the (91) leg failed exactly
--   there (`UnequalTerms`, two half-evaluated ●-goM spines
--   shown). So the case sum over the BODY pair cannot live inside
--   any law whose hypotheses are oracle-shaped: the related-body
--   branch stays its own theorem (`KnownM?-★rel`, (91)), the
--   pair-free branches theirs ((96)–(98) + `Dich-pf`, (112)), and
--   the TOTALITY of the row runs through the CORE claim — whose
--   hypotheses are ENGINE-shaped (no `KnownM?` anywhere) — where
--   ●-row★-core-★-closed above IS the star case, unconditional.
--   ●-row★-reduce cannot be fed a shape-restricted core either
--   (it quantifies the left over ALL regexes; the attempt read
--   `l ≡ m * nε ` loc₂`, `UnequalTerms`): the remaining work for
--   `Row★-core` is EXACTLY the composite-left case.
-- THE (105) OPEN SENTENCE — "star lefts over non-descriptor rights
--   (measured-empty, (106))" — IS CLOSED BY LAW: every star-left
--   node answers by ●-row★-core-★-closed (engine side) and
--   `KnownM?-★rel` / (96)–(98) + `Dich-pf` (oracle side); at a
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
--   occurrences of `cat-zero-pmp?`/`zeroMin?` ARE rewritten by the
--   walk's own splits (the (113) `★-cls-Dich` idiom), so the two
--   bits arrive as `refl` — the wall of (115) was only against
--   CALLEE-signature occurrences. The related-body mode needs NO
--   argument either: the walk's `rp? m` arm fires YES and dies on
--   `¬rm`. NO measured bit, NO class, NO claim parameter appears
--   anywhere — the (108) open sentence is CLOSED.
-- Used by: §7 (116) of `SumTests` (the (106) cell at the bridge
--   level; and the (108) spine refuters restated with NO bits).
●-rn-★-pf-core : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( r★ : RP ( m * nε ` loc₂ ) )
  → ( ¬rm : ¬ RP m )
  → ( ks : KGap s )
  → ( dich : Dich m nε loc₂ loc s ks )
  → ( e : ●-goM-r0 {l = ( m * nε ` loc₂ )} {s} {loc} nothing (just ks) r★
          ≡ nothing )
  → ⊥
●-rn-★-pf-core {s} {loc} m nε loc₂ r★ ¬rm ks dich e with zeroMin? ks
...   | just ( q , eq ) = just≢nothing e
...   | nothing with ( ●-goM-d {l = ( m * nε ` loc₂ )} {s} {loc}
                          nothing r★ )
...     | just k = just≢nothing e
...     | nothing with rp? m
...       | yes rm = ⊥-elim (¬rm rm)
...       | no ¬rp with bounds s
...         | inj₁ hl with ( cat-zero-pmp? m nε loc₂ loc s )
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
-- Used by: §7 (117) of `SumTests` (the (108) spine pair restated
--   as ONE call each, the leg plumbing deleted).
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
--   mechanism, already machine-checked through `KnownM?-sf`, which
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
-- Used by: §7 (118) of `SumTests` (the three (107) nodes closed
--   by ONE call each, the hand-built `ZeroGap` terms and the
--   router call folded into shape data).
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

-- (122) THE BARE-`+` BRIDGE LAW: at a NON-STAR-FREE row, the free
--   chain NEVER declines at a `+` left whose legs are pair-free.
--   The (120)/(121) measurements said the residual never arises at
--   a bare-`+` left; here is the engine-level reason, proved. The
--   `+` clause computes both leg chains and merges them through
--   `+-goM`; a leg decline is impossible by the (117) induction
--   (`●-rn-never-NoRel`, pair-free legs), and the merge's
--   `nothing` case is impossible at a NON-STAR-FREE row: some
--   factor carries a star, `nrp-of-¬sf` turns it into a related
--   pair, `nrp-●ˡ-pad`/`nrp-●ʳ-pad` lifts it into that leg's
--   accumulated right, so that leg's record MUST be `inj₁` (its
--   `inj₂` polarity would refute the pair just built) — and
--   `+-goM-pub⊎` publishes the merge on an `inj₁` record of
--   EITHER side. So `h` never holds at these nodes. This is the
--   missing case of the row claim at bare-`+` lefts; star-free
--   rows are the `KnownM?-sf` territory (the exact search), so
--   no `sfM` walk is needed here.
-- Used by: §7 (122) of `SumTests` (the N9/N10 non-star-free bare-
--   `+` nodes, restated as one call each).
●-rn-never-sum-nsf : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  → ( ¬sf : ¬ StarFree ( ( a + b ` loc₂ ) ● s ` loc ) )
  → ( nr-a : NoRel★ true a ) → ( nr-b : NoRel★ true b )
  → ( ks : KGap s )
  → ( h : ●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) (just ks) ≡ nothing ) → ⊥
●-rn-never-sum-nsf {s} {loc} a b loc₂ ¬sf nr-a nr-b ks h
    = ●-rn-never-NoRel {s} {loc} ( a + b ` loc₂ ) ( nr-a , nr-b ) ks h

-- THE PAIR LAW: the left-bounded scan publishes whenever a pair of
--   gap below the bound exists - whatever the two records say.
+-lb-pub× : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s ) → ( m₁ : MaxLen l jl )
  → ( p : Pair₂ l s )
  → is-just (+-lb {l} {s} {loc} {jl} kl ks m₁) ≡ true
+-lb-pub× {l} {s} {loc} {jl} kl ks m₁ p
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = refl
... | inj₂ P = ⊥-elim (P p (gapped≤MaxLen p m₁))

-- and the other half at two EMPTY verdicts: there the pair is not just
--   sufficient, its absence is what makes the scan decline (the (75)
--   counterexample, stated as a law).
+-lb-¬pair : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( ¬nl : ¬ NRP l ) → ( ¬ns : ¬ NRP s ) → ( m₁ : MaxLen l jl )
  → ( e : +-lb {l} {s} {loc} {jl} (inj₂ ¬nl) (inj₂ ¬ns) m₁ ≡ nothing )
  → ¬ Pair₂ l s
+-lb-¬pair {l} {s} {loc} {jl} ¬nl ¬ns m₁ e p
    with minDiff⊎-lb? {r₁ = l} {r₂ = s} {jl = jl} m₁
... | inj₁ md = just≢nothing e
... | inj₂ P = P p (gapped≤MaxLen p m₁)

-- the dispatch, at a bounded left: the pair chooses the arm and the
--   `MaxLen` evidence rules the unbounded arm out.
+-go-pub× : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( m₁ : MaxLen l jl ) → ( p : Pair₂ l s )
  → is-just (+-go { l } { s } { loc } kl ks) ≡ true
+-go-pub× {l} {s} {loc} {jl} kl ks m₁ p with bounds l
... | inj₂ ( jl₁ , ( u , ( n₁ , _ ) ) ) = +-lb-pub× kl ks n₁ p
+-go-pub× {l} {s} {loc} {jl} kl ks m₁ p | inj₁ hl
  = ⊥-elim (¬ub-of-ml m₁ hl)

-- THE FOLD AT A PAIR: mirrors the fold's leading tests as the (74)
--   and (75) fold laws do; the zero arms are `refl`, the fourth arm
--   hands the pair to the dispatch.
+-goM-pub× : ∀ { l s : RE } { loc : ℕ } { jl : ℕ }
  → ( kl : KGap l ) → ( ks : KGap s )
  → ( m₁ : MaxLen l jl ) → ( p : Pair₂ l s )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-pub× {l} {s} {loc} {jl} kl ks m₁ p
    with at-dec l zero | at-dec s zero | zeroMin? { l } kl | zeroMin? { s } ks
... | yes u₀ | yes v₀ | _ | _ = refl
... | yes u₀ | no ¬v | just ( q , eq ) | _ = refl
... | no ¬u | yes v₀ | just ( q , eq ) | _ = refl
... | no ¬u | no ¬v | just ( q , eq ) | _ = refl
... | yes u₀ | no ¬v | nothing | just ( q , eq ) = refl
... | no ¬u | yes v₀ | nothing | just ( q , eq ) = refl
... | no ¬u | no ¬v | nothing | just ( q , eq ) = refl
... | yes u₀ | no ¬v | nothing | nothing = +-go-pub× kl ks m₁ p
... | no ¬u | yes v₀ | nothing | nothing = +-go-pub× kl ks m₁ p
... | no ¬u | no ¬v | nothing | nothing = +-go-pub× kl ks m₁ p

-- The `+` law with the fold hypothesis replaced by PAIR data: the two
--   legs publish as records, and a cross pair of trees at the bounded
--   left leg anchors the scan. This is what §7 (76) uses to turn
--   `g73-hfold3` - the one computation the (73)/(74) descent tree
--   could not reach - into a theorem.
●-min-★rn-sum-pair : ∀ { s : RE } { loc : ℕ } ( a b : RE ) ( loc₂ : ℕ )
  ( ks : Maybe ( KGap s ) ) ( rp : RP ( a + b ` loc₂ ) )
  → ( hrl : rp? ( a + b ` loc₂ ) ≡ yes rp )
  → ( kl : KGap ( a ● s ` loc ) )
  → ( h1 : ●-min-★rn-go {s} {loc} a ks ≡ just kl )
  → ( kz : KGap ( b ● s ` suc loc ) )
  → ( h2 : ●-min-★rn-go {s} {suc loc} b ks ≡ just kz )
  → { jl : ℕ } ( m₁ : MaxLen ( a ● s ` loc ) jl )
  → ( p : Pair₂ ( a ● s ` loc ) ( b ● s ` suc loc ) )
  → is-just (●-min-★rn-go {s} {loc} ( a + b ` loc₂ ) ks) ≡ true
●-min-★rn-sum-pair {s} {loc} a b loc₂ ks rp hrl kl h1 kz h2 {jl} m₁ p
  = ●-min-★rn-sum {s} {loc} a b loc₂ ks rp hrl (just kl) h1 (just kz) h2
      (+-goM-pub× {l = ( a ● s ` loc )} {s = ( b ● s ` suc loc )}
                  {loc = suc (suc loc)} {jl = jl} kl kz m₁ p)

-- WHAT A PAIR AT A `+` NODE MEANS (§7 (77)). (75) and (76) read one
--   boundary from two sides: the scan publishes when a cross pair
--   exists and declines when none does. The boundary is SEMANTIC —
--   the ordered pairs of a sum node are EXACTLY the ordered pairs of
--   the two sides plus the cross pairs. The lifts are already there
--   (`nrp-+ˡ`, `nrp-+ʳ`, `nrp-+×`); the inversion is the missing
--   half, and it is the head-shape analysis of the pair (Descend's
--   `ShortPair-+→` runs the same split for the STRICT relation):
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
--   `KnownM?'s` star-free fallback and by the `●` chain's own routes
--   (both measured §7 (77)).
-- Used by: §7 (77).

inv-NRP-+ : ∀ { l s : RE } { loc : ℕ } → NRP ( l + s ` loc )
  → NRP l ⊎ NRP s ⊎ Pair₂ l s
inv-NRP-+ {l} {s} {loc} ( u , ( v , ( d , le ) ) ) with u | v
... | LeftU x  | LeftU y
    = inj₁ ( x , ( y , ( der-+LL d
        , subst₂ Nat._≤_ (flat-LeftU-len {l} {s} {loc} {y})
                         (flat-LeftU-len {l} {s} {loc} {x}) le ) ) )
... | LeftU x  | RightU y
    = inj₂ (inj₂ ( x , ( y , subst₂ Nat._≤_
                           (flat-RightU-len {l} {s} {loc} {y})
                           (flat-LeftU-len {l} {s} {loc} {x}) le ) ))
... | RightU x | RightU y
    = inj₂ (inj₁ ( x , ( y , ( der-+RR d
        , subst₂ Nat._≤_ (flat-RightU-len {l} {s} {loc} {y})
                         (flat-RightU-len {l} {s} {loc} {x}) le ) ) ))
... | RightU x | LeftU y = ⊥-elim (no-ᵍ-+RL d)

-- the emptiness form: the (75) measurement, stated as a law.
¬NRP-+ : ∀ { l s : RE } { loc : ℕ } → ¬ NRP l → ¬ NRP s → ¬ Pair₂ l s
  → ¬ NRP ( l + s ` loc )
¬NRP-+ {l} {s} {loc} ¬nl ¬ns ¬p n with inv-NRP-+ n
... | inj₁ q        = ¬nl q
... | inj₂ (inj₁ q) = ¬ns q
... | inj₂ (inj₂ p) = ¬p p

-- an EMPTY verdict is a statement about the whole pair family: with no
--   ordered pair there is no minimum either.
¬MGP-¬NRP : ∀ { r : RE } → ¬ NRP r → ¬ MGP r
¬MGP-¬NRP ¬n ( p , _ ) = ¬n p

-- The record pool of the distance rule only ADDS: `●-or` keeps the
--   first answer and falls through to the second on `nothing`, so the
--   witness pair the `RP` proof carries is always tried, with or
--   without a left record.
●-or-second : ∀ { a } { A : Set a } ( x y : Maybe A )
  → is-just y ≡ true → is-just (●-or {A = A} x y) ≡ true
●-or-second nothing   y h = h
●-or-second (just x)  y h = refl

-- The pair-set pool scan is record-free: its value depends on `l` and
--   `ks` only.
●-min-pair-go-record-free : ∀ { s : RE } { loc : ℕ } ( l : RE )
  ( kl₁ kl₂ : Maybe ( KGap l ) ) ( ks : KGap s )
  → ●-min-pair-go {s} {loc} l kl₁ ks ≡ ●-min-pair-go {s} {loc} l kl₂ ks
●-min-pair-go-record-free {s} {loc} l kl₁ kl₂ ks with sf? l | rp? l
... | yes sf  | yes rpW = refl
... | yes sf  | no ¬rpW = refl
... | no ¬sf  | x       = refl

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
-- Used by: dec-Iso?-known; §8 (the headline gap, now stated exactly).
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
-- Used by: dec-Iso?-sf; §7 (30).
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
-- Used by: dec-Iso?-known, dec-Iso?-sf; §7 (30), §7 (31); §8.
dec-Long?-total : ( r : RE ) → ( e : dec-Long? r ≡ nothing ) → ⊥
dec-Long?-total ε ()
dec-Long?-total ( $ c ` loc ) ()
dec-Long?-total ( l + s ` loc ) e
  = dec-Long?+-ok (dec-Long?-total l) (dec-Long?-total s) e
dec-Long?-total ( l ● s ` loc ) e
  = dec-Long?●-total (dec-Long?-total l) (dec-Long?-total s) e
dec-Long?-total ( m * nε ` loc ) e = dec-Long?★-ok (dec-Long?-total m) e

-- THE HEADLINE, BRIDGED: ONE hypothesis, the M-row. The long leg needs
--   NOTHING (it is total, `dec-Long?-total`), so the whole of the
--   headline's remaining gap is `●-Row★` — the related-left `●` clause
--   of the M-oracle at a star-containing node — and nothing else.
--   (124: the hypothesis is SUPPLIED — `●-row★-reduce Row★-core-all`
--   — and the extracted decision `dec-Iso` follows immediately below.)
-- Used by: §8.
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
--   whose dispatch terminates on every tree. Extracting the
--   decision: the `nothing` branch is unreachable, so every regex
--   gets a `Dec (Iso r)`. COMPUTATION, NOT PROOF-TREE: on any
--   concrete input the answer is `dec-Iso?`'s own evaluation —
--   the induction never unfolds.
dec-Iso : ( r : RE ) → Dec ( Iso r )
dec-Iso r with dec-Iso? r in d
...   | just dr = dr
...   | nothing = ⊥-elim (dec-Iso?-known
                  (●-row★-reduce Row★-core-all) r d)

-- THE HEADLINE AT A STAR-FREE REGEX: a DECISION, with NO hypothesis —
--   `dec-Iso?` never declines there. The short leg falls through to the
--   star-free enumeration (`KnownM?-sf`); the long leg needs no help at
--   all (`dec-Long?-total`). This is the first theorem making the
--   headline a decision procedure on a whole class, not a test that
--   happens to answer on the instances tried.
-- Used by: §7 (30); §8.
dec-Iso?-sf : ( r : RE ) → ( sf : StarFree r )
  → ( e : dec-Iso? r ≡ nothing ) → ⊥
dec-Iso?-sf r sf e with dec-Short? r in ds | dec-Long? r in dl
...   | just (no ¬sp) | just (no ¬lp) = just≢nothing e
...   | just (yes w) | _ = just≢nothing e
...   | just (no ¬sp) | just (yes w) = just≢nothing e
...   | nothing | _ = dec-Short?-sf r sf ds
...   | just (no ¬sp) | nothing = dec-Long?-total r dl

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
--   It is still UNREFUTED: the strongest shape probed against it,
--   §7 (28) (`SumRow`) — a mixed union under a concatenation over
--   a related star-free left, both children publishing with positive
--   minima — publishes, at four different taggings.
--   UPDATE (same increment, see `KnownM-known-sf` above): THIS driver
--   is no longer the sharpest one. `KnownM-known-sf` asks the `●` row
--   ONLY at nodes `sf?` marks star-containing, which is the form the
--   open item is now stated in (§8).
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
  `●` row (§6.5, where it is named `●-Row★`; the headline has no
  OTHER row — its long leg is total for every regex, and the
  `residLP-●?` stall that was supposed to need one is refuted as a gap
  by MinGap `residLP-●?-ok` and §7 (31)). Its `●` row now has THREE
  PROVED PIECES — a zero minimum on either side, and a single-valued
  pair-free right (`●-row★-0ˡ`/`●-row★-0ʳ`/`●-row★-flat`, §6.5) — and
  §7 (32) probes what is left: EIGHTEEN star-containing nodes with both
  records published, NONE of them a don't-know; SIX of the seven lefts
  are related, so FOURTEEN nodes are instances of the row, and
  `r32-cover-is` traces each of those fourteen to `●-dist`, `●-goM-★` or
  the §6.3 pair-set scan. A fourth piece is proved outright:
  `●-row★-rn` — a node whose re-association bridge `●-min-★rn-go`
  publishes is settled, whatever the scans did — and §7 (33) measures its
  width: at fourteen nodes whose left is a `+` spine with a star in it
  (a shape no scan rule reads) the bridge publishes at EVERY one, and the
  oracle publishes at all of them. The shape the row still asks about is
  the instance where NO record-level rule AND NOT the bridge fires — one
  conjunction, since `●-goM` IS that rule list and the bridge runs
  exactly when it declines; measured, `●-goM` in fact declines at NONE of
  the fifty-two probed nodes (`r32-goM✗`/`r33-goM✗`/`r34-goM✗` all `≡
  0`), so the bridge is a fallback these batteries never reach. §7 (34) measures that conjunction directly
  (`r34-resid?`) at twenty nodes of a third family (stars over `+`
  bodies): all twenty ARE row instances, the oracle publishes at all
  twenty, and the conjunction is FALSE at every one — the shape the row
  still asks about is empty at every probed node: of the fifty-two nodes
  the three batteries form, forty-eight are row instances and none is a
  counterexample (`r32-cex-is`, `r33-cex-is`, `r34-resid-is`). §7 (36)
  adds a FOURTH family — a bare star over a `●` BODY (constructible via
  `ε∉fst`/`ε∉snd`, and touched by no earlier battery), a star over a `●`
  of `●`, a `+` with a star branch — fourteen nodes, all row instances
  (`r36-inst-is ≡ 16383`), none a counterexample (`r36-cex-is ≡ 0`), the
  oracle publishing at all fourteen (`r36-stall-is ≡ 0`): SIXTY-SIX
  nodes. §7 (37) then replaces hand-picking by a GRID — ten lefts × ten
  rights, one per grammar rule, one hundred nodes — with
  `g37-cex-is ≡ 0` and `g37-stall-is ≡ 0`: ONE HUNDRED AND SIXTY-SIX
  nodes in total, no counterexample. CAVEAT FOUND AND FIXED while probing that family:
  `r32-row✗?`'s last clause returned `is-just (bridge)` — true when the
  bridge PUBLISHES, the opposite of its documented predicate and of
  (34)'s `r34-resid?`, which negates correctly. LATENT: the clause is
  reached only where `●-goM` declines, which `r32-goM✗-is ≡ 0` excludes
  everywhere, so the bit read 0 either way — the (32)/(33) evidence
  rests on `r32-goM✗-is ≡ 0` plus the oracle mask, not on that bit.
   The chain is now converted into theorems link by link, at the ENGINE
   level rather than the oracle's, and its SOUNDNESS half is complete:
   `●-goM-0ˡ` (a related left with a ZERO-minimum record makes `●-goM`
   publish, no hypothesis about the right), `●-goM-0ʳ` (the right's zero
   minimum, past the left arm and past the single-valued-right lift),
   `●-goM-dist` (the exact-distance rule `●-dist`, the DOMINANT rule of
   the batteries: `r34-digits-is ≡ 0`), `●-goM-block` (the whole first
   dispatch block `●-goM-d` — `●-dist`, `●-goM-★`, the star-free search —
   in one case split, publishing at all thirty-four nodes of (33) and
   (34)) and `●-goM-r0-publish` (ALL EIGHT rules in one hypothesis: the
   list's output is one subterm of the goal). §7 (35) instances them,
   the last at `r32-N01` — a node where the block DECLINES, so the
   five-rule tail is what publishes. What remains is the CONVERSE. A probe of the hypothesis, over every
   factor of the three batteries, finds it at: LEFTS — (32) 0 of 7,
   (33) 3 of 6, (34) 6 of 6; RIGHTS — (32) 2 of 8, (33) 1 of 4,
   (34) 4 of 4. A bare star does NOT supply a zero minimum (`zm?` reads
   the minimum pair's key, not the shortest word); a star OVER a `+`
   does. WITHDRAWN: an earlier draft of this bullet reported different
   mask figures and called the second link unproved.
  UPDATE (the reduce): the one-converse shape is now a TYPE —
  `Row★-core` plus `●-row★-reduce : Row★-core → ●-Row★` (§6.5) — so
  the open item above is not prose but one statement; and it has since
  been SHARPENED to one hypothesis (`Row★-core-free` +
  `●-row★-reduce-free`): the record-level list is record-free except at
  the two zero arms, the single-valued-right lift, and `●-dist`'s pair
  pool, where a record only ADDS a pair — while the bridge runs the
  list with NO left record at all, so ONE decline witnesses the whole
  don't-know. §7 (67)/(68) pin both statements at the (65) node and at
  the (64) family: live instance pre-rule, closed on both routes after,
  and the bridge answering everywhere measured. §7 (69) DISCHARGES that
  one hypothesis on the first node class — a bare-star left over a
  BOUNDED right: the bridge is the record-free chain at the star's
  structural pair, two arms of that chain are closed by general lemmas
  (`●-min-★rn★-zero`, `●-min-★rn★-block`), and §6.2's star-spectrum
  search publishes for every body over a bounded right, refuting the
  decline at `g64-n1` (`g69-free1`). §7 (70) then DISCHARGES it at the
  two nodes of that family whose rights are UNBOUNDED (`bounds ≡ inj₁`,
  computed: `g69-bnd3`/`g69-bnd5`): the hypotheses of the same two
  general lemmas hold there — the exact-distance block answers at the
  pump right (`g70-bl3`), the right carries its own gap-zero minimum at
  the starred one (`g70-zm5`) — so the bridge's publication at
  `g64-n3`/`g64-n5` is DERIVED (`g70-rn3`, `g70-rn5`) and the
  hypothesis is refuted at both (`g70-free3`, `g70-free5`): the whole
  (64) family is discharged. §7 (71) then makes the discharge a
  RECURSION STEP: the bridge's `●` clause is stated as a composition
  law (`●-min-★rn-spine`) and run at a NEW node class — padded-star
  lefts, one spine factor then two — whose inner legs run at the
  ACCUMULATED right the recursion itself builds (`g71-A`, bounded by
  the same computed decider, scan-total for every body: `g71-★over`);
  which arm answers there is READ from the (64) picture function
  (mask 509, the star-scan's pair branch), not assumed. What the
  general form still lacks, measured: no single predicate over the
  chain's arms is statable (a with-application is not a term —
  `NotImplemented`), and the third arm's class totality needs a
  bounded right because over a pump the arm's question is the body's
  own pair difference; the `+` clause of the bridge has no two-leg
  law (its case tree continues into the whole chain — `Missing
  with-clauses`), so no LAW covers sum nodes. §7 (72) reaches them
  anyway by dropping the shape restriction from the STATEMENT: the
  bridge being Maybe-valued, one top-level equation `●-min-★rn-go l
  ks ≡ just r` carries the discharge at ANY left (`●-min-★rn-witness`
  — `Row★-core-free`'s hypothesis read the other way); run at three
  sum-node lefts (bounded, starred, zero-free rights), witnesses
  extracted and the don't-know refuted at each, the answering arms
  read from the picture (masks 63, 159, 191). The cost is explicit:
  producing the witness is computation, not law — the general form
  moved the content, it did not remove it. §7 (73) then supplies
  the `+` clause's law after all: its `Missing with-clauses` was a
  `...`-continuation PARSING artifact, not the chain's depth
  (`●-min-★rn-sum` — legs by equation as in the spine law, plus one
  bare-`is-just` hypothesis for the fold), and the (72) family's
  sum nodes are re-discharged as DERIVATION TREES — letter-leaf
  theorems via `●-go-publish`, the spine law for the legs, the `+`
  law at the node — the first descent-direction discharge (a node
  published FROM its children, no evaluation of the node). The
  fold's verdict was computation at its OWN decisions (the leg
  records' `zeroMin?`, measured); §7 (74) made THAT a theorem too:
  `+-goM-zˡ`/`+-goM-zʳ`/`+-goM-ε` publish the fold from a gap-zero
  minimum in a leg record or ε on both sides - the corrected
  mechanism being that a with-application never unsticks behind a
  split it did not make, so the laws mirror the fold's LEADING
   `at-dec` tests and keep the refutable branches as wildcards. §7
   (75) closes the fold's LAST arm as a theorem AT A RECORD THAT
   CARRIES A MINIMUM (`+-ub-pub`/`+-lb-pubˡ`/`+-rb-pubˡ`/`+-lb-pubʳ`/
   `+-rb-pubʳ` by arm, then `+-go-pubˡ`/`+-go-pubʳ` and the fold
   `+-goM-pubˡ`/`+-goM-pubʳ`/`+-goM-pub⊎`; `●-min-★rn-sum-pub`
   replaces the `+` law's `hfold` by that record hypothesis), and
   MEASURES the boundary the theorem cannot cross: at `$ a` plus
   `($ c ● $ d)` both records ARE present, both are EMPTY verdicts,
   no cross pair exists (`Pair₂` empty — every right tree is longer
   than the left's maximum), and the fold answers its "all three
   families empty" `nothing`: `hfold` is NOT derivable from "both
   legs known". That gap is a BOUNDS gap, not an unknown truth — at
   that shape the node's OWN verdict is the empty one
   (`KnownM? (a + c●d)` = `just (inj₂ …)`, measured). The mechanism
   note also corrects (74): a with-PATTERN supplies no equation for a
   term written INSIDE the clause body, only context hypotheses are
   refined — `with … in e` names the equation, and that closes the
   `+-ub` leaves. (76) closes the ANCHOR half of that gap: the pair
   itself becomes the hypothesis (`gapped≤MaxLen`, `+-lb-pub×` — at a
   bounded left a pair of trees IS the witness the scan searches for,
   whatever the records say), with the exact complement at two empty
   verdicts (`+-lb-¬pair`) and the lift
   `+-go-pub×`/`+-goM-pub×`/`●-min-★rn-sum-pair` — §7 (76) discharges
   the (73) family's node 3, the shape (74) and (75) both miss, from
   PAIR data.
   (77) states what that boundary IS: the ordered pairs of a `+` node
   are exactly the pairs of the sides plus the cross pairs
   (`inv-NRP-+`, together with the existing `nrp-+ˡ`/`nrp-+ʳ`/`nrp-+×`),
   so at two empty verdicts with no cross pair the node's EMPTY verdict
   is DERIVED (`¬NRP-+`, `¬MGP-¬NRP`) — §7 (77) runs it at the (75)
   counterexample, and runs the inversion on the engine's own minimum
   witness at the (76) node (its shape is the cross family). Measured
   there too: the bridge does NOT lose that shape — the `●` chain over
   the declining `+` node publishes with the empty verdict by its own
   route. So the open FORMS shrink to one ENGINE note plus one class
   question: `+-lb`'s last branch could return `just (inj₂ …)` from the
   `¬ Pair₂` its own scan produced (that moves `KnownM?` off the
   star-free fallback onto the fold path and publishes nothing new),
   and a class statement for the whole chain
   is where a hypothesis can still hold — the terrain of the
   right-side rules. (78)+(79) ANSWER THAT, ON A TEST: the class of
   right factors is `zeroMin?` on the right's OWN record — a gap-zero
   minimum — and at such a right the `●` node is settled THROUGH THE
   BRIDGE, with no hypothesis about the left at all (`●-rn-go-0`,
   `●-row★-rn-0`): all twenty §7 (34) nodes stop being bits. The one
   step where the right factor is a record the engine PRODUCES — the
   bridge's own `●` clause — is carried by the SEMANTIC form of the
   class (`ZeroGap`, `ZeroGap-●ʳ`, `zeroMin?-yes`): the padding lemma
   `gap-●-pad` says the gap is preserved, which is exactly what `keyN`
   computes, so no computation about the produced witness's shape is
   asked. What is left is ONE KIND: a right whose minimum is POSITIVE
   (measured outside the class at a bare star, `g78-z-bare`), and even
   there the node publishes by other rules (`g78-other`) — the class is
   sufficient, never a restriction on the engine. (80) makes that a
   CLASSIFICATION rather than a leftover: a right factor's verdict is
   (i) `inj₂`, no related pair, (ii) `inj₁` at gap-ZERO minimum, or
   (iii) `inj₁` at a POSITIVE minimum, and §7 (80) computes the kind of
   every right the batteries use (`g80-kind`: the (34) rights and
   `r34-bc★` are (ii), a bare star is (iii), a letter or a letter
   concatenation is (i)). Kind (i) is DISCHARGED, not asked: the class
   test `flatVal? s ≡ just` + `rp? s ≡ no` builds star-freeness
   (`flat?-sf`), the star-free totality publishes the record
   (`flat?-known`), and `●-row★-flat-0` is `●-row★-flat` with the
   right's record hypothesis REMOVED; `flat?-¬zm` proves the two classes
   are disjoint, which is also why (i) still needs the left's record.
   The row therefore reaches `Row★-core-free` at kind (iii) only — and
   (81) takes a first bite out of THAT cell: the (63) criterion, read
   as a class rule instead of a search rule, says a right whose WINDOW
   LANGUAGE has a period with a member (`Periodic`, decided by `per?`)
   gives the NODE a gap-zero pair whenever the left is ` m ★ ` with `m`
   pair-free (`ZeroGap-★per`), so the node is in (79)'s class and every
   node above it is discharged by `●-row★-rn-0` — §7 (81) at the (32)
   and (33) families' own `r32-d2★ ● r32-d2★` and at the (64) family's
   two UNBOUNDED nodes. `g81-map` computes kind × class-bit for every
   right the batteries use: the three kind-(iii) rights are ALL in this
   class, and (69)'s bounded right plus (80)'s single-valued ones are
   all outside it — the class boundary is a period, so the two are
   disjoint by meaning, not by measurement. The cell is NOT closed: the
   rule's hypothesis is a NODE shape (a star over a pair-free body),
   measured at `g81-arm-S3` — the same periodic right under a LETTER
   left, where the arm declines. So a positive-minimum right under any
   other left is still the row's open question.
   (82) WIDENS THAT BITE, AND SHOWS THE TEST WAS THE WRONG HANDLE.
   `per?` is partial: a star whose body's own side was declined has NO
   side (Semilinear §9, its `mc2-none`) and is unbounded, so neither
   (69)'s class nor (81)'s test sees it — `g82-codeB` measures the pair
   (side, bounded) over the batteries' rights and that combination is
   non-empty (two rights). The class is there all the same, because it
   has INTRODUCTION RULES rather than only a decision: it is closed
   under `●`/`+`, so a compound right gets its period from a FACTOR
   (the (64) family's `g64-R3`), and it is created at a star from the
   engine's positive-value decision `posVal` (`Periodic-★` — the period
   of a star is the length of a positive member of its body), which
   asks no side at all. Composed (`ZeroGap-★★`) the statement is about
   NODE SHAPES: ` m ★ ● s ★ ` with `m` pair-free and `s` having any
   positive member is in (79)'s class, and §7 (82) discharges the row
   above two such no-side nodes and at a second left over the (34)
   family's star. `Periodic-¬bdd` turns (81)'s measured disjointness
   from a bound into a theorem. What stays open is unchanged and is
   measured again (`g82-arm-R2`): the right's class is now constructible
   for free, but the LEFT's shape remains the hypothesis, so a
   positive-minimum right under a left that is not a star over a
   pair-free body is still what `Row★-core-free` is asked about.
   (83) ESTABLISHES WHAT THAT RESIDUAL IS. The class has a CONVERSE at
   pair-free lefts (`ZeroGap-●-inv`: MinGap's `inv-NRP-●` re-reads a
   pair at the node as a pair of the right, its gap not increased, the
   other branch being a related pair of the left), which with (79)'s
   padding makes the class at a pair-free left EQUIVALENT to the class
   of the right; and the zero test is false exactly when no zero pair
   exists (`zeroMin?-no`, the negative of `zeroMin?-yes`). A kind-(iii)
   right has no zero pair at all, so at a pair-free left its node is
   PROVABLY outside the class and its test is provably false — §7 (83)
   derives the test's value at four such nodes and computes it at one
   letter left over seven rights (`g82`-style table, value 10000111 with
   a marker digit: 0 for the kind-(iii) and thin rights, 1 for every
   class right). So the open cell is not a missing zero-pair rule: no
   such rule reaches those nodes. What remains for the row at them is a
   PUBLICATION question — a rule that produces a record at a language
   with no gap-zero pair.
   (84) ANSWERS THAT QUESTION AT A PAIR-FREE LEFT, AND IT IS THE `●`
   CLAUSE'S FIRST ARM: at a left `rp?` declines the node is evaluated as
   `●-go ¬rl (KnownM? s)`, which publishes at EITHER polarity of the
   right's verdict (`mgp-●ʳ` lifts a record past the left, `inv-NRP-●`
   composes the pair-free verdict), so the right's MINIMUM never enters
   and the row needs only that its verdict EXISTS — `●-row★-¬rp`, the
   exact complement of `●-row★-rn-0` (that one asks the zero test at any
   left, this one asks no test at a pair-free left). §7 (84) discharges
   the four (83) limit rows and computes the (80) kind at those nodes:
   the right and the node give the SAME digit string, `g84-codeR ≡
   g84-codeN ≡ 3331222` — through a pair-free left the verdict is
   reproduced, positive minimum included, which is the record no zero-pair
   rule can produce. The residual is the other half of the split, a left
   WITH an ordered pair over a kind-(iii) right, where `Row★-core-free`
   is still asked; measured there too (`g84-rp-L1`, `g84-kind-L1`), that
   node publishes as well, at a positive minimum — so the missing piece
   there is the LAW about the bridge, not a publication.
   (85) ANSWERS BOTH HALVES OF THAT, EACH IN THE OPPOSITE WAY. The
   CLASS side: the (83) reflection cannot extend to a related left —
   §7 (85) measures a node, all of it star-free, whose left is kind
   (iii) (its minimum at gap 1) and whose right is kind (i) (no ordered
   pair at all) and which is ITSELF kind (ii): a gap-zero pair exists at
   the node and in neither factor, and the engine reads it. The rule
   that builds such a pair is `ZeroGap-●-fit` (MinGap `nrp-●ˡ-fit`/
   `gap-●ˡ-fit`), the MGP twin of `dgp-●-fit`: a left PAIR at gap g
   plus a right tree pair whose lengths differ by g is a node zero pair,
   since `seq₁` puts no condition on the right components and their
   difference is free to cancel the gap — exactly the derivation branch
   `¬ RP l` excludes. So the class at a `●` node is NOT a property of
   its factors, and the fit is what replaces that reading. The
   PUBLICATION side: at the (84) related-left node the bridge PUBLISHES
   — measured, and derived from the two legs by `●-min-★rn-sum-pub` with
   `hrec` from `mgp-●ʳ` — its row is discharged, and the mask `479`
   names the publisher among the record-level arms: the §6.3 pair-set
   pool, every other arm declining. No node in this battery declines at
   the bridge; the law `Row★-core-free` asks for is still unnamed.
   (86) PROVES THAT LAW FOR EVERY LEFT WITH NO PAIR, AND THE PROOF
   USES NO DATA — only the ABSENCE of pairs. `●-min-★rn-go-¬rp` (with
   the bridge-clause helper `●-min-★rn-go-●`): over a pair-free left
   the bridge forwards the right's MINIMUM through `mgp-●ʳ`/
   `mgp-inv-assoc` and publishes it, at every location and every right
   status; the induction has no `+` or `*` case because the hypothesis
   is REFUTED there by the very pairs `rp?` builds — the pair-free
   lefts are exactly ε, the letters and `●` of such. Corollary
   `●-min-★rn-go-+¬rp`: at a `+`-rooted left — always related — with
   pair-free LEGS the bridge publishes; §7 (86) derives the (84) node's
   bridge bit `g85-rn` from the legs' CLASS data alone (`g86-rn-L1`)
   and refutes the decline at it (`g86-free-L1`, `●-row★-rn-+`). The
   battery also runs the law at a pair-free `●`-chain left, where the
   record the law BUILDS is the record the bridge prints (`g86-agree`)
   and the full machine publishes too, at a positive minimum
   (`g86-kind`). What `Row★-core-free` still asks about is a left
   related through its own structure: a `●` with a related factor, or
   a `+` with a related leg.
   (87) READS THE BRIDGE'S BASE CLAUSE — and the residual's SHAPE
   changes with it. At a left that is no longer `●`/`+` the bridge is
   the plain chain `●-goM-r0` with the left's status DON'T-KNOW; the
   equation is the clause verbatim and holds AT INSTANCES by refl
   (`g87-base-i`), but NOT in general with an arbitrary chain witness
   — the chain reads its witness (probe `UnequalTerms`). The chain
   declines at NO node (87) runs: at star-over-star the
   exact-distance arm (`●-dist` inside `●-goM-d`) balances the left's
   pair against right trees and publishes a ZERO record through the
   bridge, the full machine agreeing at kind (ii) (`g87-min`,
   `g87-kind`); at the (85) node the bridge — not the full search —
   publishes through the (76) fold over the legs' EMPTY verdicts, and
   the pair it prints is exactly the one `ZeroGap-●-fit` builds
   (`g87-fit-run`, `g87-fit-same`): the fit's output is ENGINE
   BEHAVIOUR today (`●-dist` at a bare related left, the fold at a
   `+` root), and only the rule's own wiring remains open. No
   `Row★-core-free` counterexample: at base-clause lefts `h` IS the
   statement that the don't-know chain declines.
   (88) RUNS THE INSTANCES INSIDE THAT CELL — THREE DERIVED, TWO
   MEASURED, NO DECLINE. `●-min-★rn-go-●` assumes NOTHING but two
   leg equations, so its bit form `●-min-★rn-go-●-pub` states
   "publishing legs, publishing node" at every `●` root; §7 (88)
   derives publication for a `●`-chain over a star beyond a letter
   left from ONE computed record at the star base plus (86)'s law at
   the letter (`g88-rn-a`), derives it at a `+` root with a STAR leg
   through `●-min-★rn-sum-pub` over leg RECORDS — (87)'s zero record
   and (86)'s — asking pair-freeness of NEITHER leg (`g88-rn-c`),
   and at a STAR left over a bounded POSITIVE-minimum right measures
   the §6.2 scan answering positively at right and node, the full
   machine agreeing at kind (iii) (`g88-mb-pos`, `g88-mbN-pos`,
   `g88-kind-mb`). The chain with the star at the FAR LEFT publishes
   by MEASUREMENT only — its star leg reads the accumulated right's
   record, and projected Σ-records do not force (`g88-bit-b`). `h`
   refuted at every instance; the cell's question is unchanged.
   (89) ANSWERS THAT QUESTION — `Row★-core-free` IS REFUTED. The
   counterexample: star over a RELATED body (`r32-mb★`, (32)'s
   key-0 record) over a LETTER right — every premise holds, the
   don't-know bridge declines (`g89-bridge-nothing`), and the type
   applied to the instance is `⊥` (`g89-cex✗`). The two-hypothesis
   `Row★-core` SURVIVES the same node: the record list with the
   left's verdict ANSWERS (the zero-minimum forwards through
   `mgp-●-0`, `g89-list-answers`) and the machine publishes
   (`g89-machine`) — the (34) reduce through `Row★-core` is the
   path. The same battery measures the chain's COMPLETE star-free
   arm (`sfM`) answering at a related star-free left with no
   length-slack pair (`g89-sf-chain`): no star-free shape probed
   here declines at the chain — the only left that declined is a
   STAR one, where a related body's zero record is exactly what the
   list forwards.
   (89) also DERIVES (88)'s measured-only `●`-chain node with the
   ↓-extracted verdicts, `refl` equations and `●-min-★rn-go-●-pub`
   (`g89-derived`): the Σ-opacity was a probe artifact.
   (90) CLOSES THE FIRST CASE OF `Row★-core`, IN GENERAL — the star
   left with a RELATED body: `star-zeroPair-RP` swaps a body ORDER
   pair to a key-0 star pair (the `lift-swap` data `mgpZ?` reads),
   `zeroMin?-min` runs any record bounding a zero pair through its
   own zero test, and `●-goM-pub★` concludes the record list NEVER
   declines there — any right status, any left record. `●-row★-core-★`
   refutes the residual's hypothesis pair at the whole family with
   the bridge side unread; §7 (90) runs it at the (89) node and at
   a NEW star-over-star node (both unbounded, machine agrees at kind
   (ii)); the pair-free-body control fails the hypothesis (`RP-●¬`
   at two letters) and stays open — `★-min-bound` says its star
   carries NO zero pair.
   (91) LIFTS THE STAR FAMILY CLOSEDNESS TO THE ORACLE:
   `KnownM?-★rel` — at ` (m ★) ● s ` with `RP m`, `KnownM?` never
   declines and NO right hypothesis is read. The `●` clause is
   mirrored one with-level at a time: the star's structural pair
   closes the `rp?`-no arm, `★-knownM` the declined-record arm, and
   past the published record the goal EXPOSES `●-goM`'s first
   scrutinee, whose decline `zeroMin?≢no-★rel` refutes — so the
   bridge arm (the (89) decline) is never reached. §7 (91): the
   don't-know predicate refuted at the (89) node by law, the
   headline verdict printed there, and a never-measured node (that
   left over the no-slack ` c + (c●d) `) settled with machine
   agreement.
   (92) PINS THE BRIDGE AT A `●` SPINE: `●-rn-●-desc` — a bridge
   decline at ` ( x ● y ) ● s ` is EXACTLY a leg decline (far factor
   at the original right, or near factor at the accumulated right);
   the (89) decline propagates through padding (`g92-n5✗`) and the
   lemma re-reads it as a leg fact (`g92-pin`). MEASUREMENTS at the
   open families — `+`/`●` roots with related factors over the
   kind-(iii) rights — show the oracle AND the bridge publishing at
   every node formed; the (89) star leg over the pair-carrying
   ` L1 ` publishes (`g92-leg-rn-bit`): the (89) decline is a
   star-over-letter-right effect. First row-shaped fact at a
   complete-legged spine (`g92-n4-law`, the descent read backwards).
   (93) RUNS THE ASCENT AT THE (92) FAMILY: first DERIVATIONS with a
   STAR leg over a related body — star legs BY VALUE over both
   kind-(iii) rights (discarding branches closed by hand pairs:
   `star-cons-nil` seq₁-lifted at EQUAL right components, with the
   `>ⁱ`/`>` polarity note — the raw constructor needs its own
   `sub`); the `●` spine then published by `●-min-★rn-go-●-pub`
   (pair-free near factor through (86)'s law), the `+` root by
   `●-min-★rn-sum-pub` from the two leg records, and a never-built
   node ` b ● (mb★) ` over ` d2★ ` published, machine-agreed, full
   verdict printed (`g93-decD`). The row residual `h` is REFUTED at
   every one of these nodes. No new lemma: the measurements become
   compositions.
   (94) CLOSES THE FAMILY UNDER SPINE PADDING, BOTH POLARITIES: the
   deep spine ` ( ( b ● b ) ● (mb★) ) ● L1 ` publishes BY LAW —
   (93)'s composition plus the new leg kind, the PAIR-FREE PREFIX
   ` b ● b ` through (86)'s law (`¬ RP` read off the machine's
   `rp?`); machine agreement and the full verdict at the deep node,
   row residual refuted. Over the letter the same pad DECLINES, and
   the (92) descent PINS it at the (89) leg at the original right —
   the near alternative refuted UNCONDITIONALLY (`g94-pin✗`). The
   publish-claim composes along spines; the residual-PAIR claim
   still does not.
   (95) MEASURES THE LAST CASE-MAP FAMILY — star over a PAIR-FREE
   body, ` d2★ ● s `, at six right kinds: the bridge AND the
   oracle publish EVERYWHERE (the bridge arm genuinely reached: the
   left's zero test provably NO, its RP YES). Classes recorded via
   kind bits: ZERO at ★ over ★ with both bodies pair-free
   (contrast (90)), POSITIVE elsewhere; full verdicts print at the
   sharpest nodes. The (89) decline ISOLATED as a body×right
   interaction — the same right carries a declining related-body
   star and a PUBLISHING pair-free-body star. No law covers these
   lefts (`KnownM?-★rel`/`●-row★-core-★` ask the absent body
   pair); after (95) the machine speaks at EVERY probed shape —
   every open item is a proof.
   (96) PROVES THE FIRST LAW FOR THAT FAMILY: at a star over a
   PAIR-FREE body the bridge NEVER declines — `●-rn-★¬rp` (bounded
   right: the `Unbounded` refutation is the only hypothesis, NO
   minimum asked) and `●-rn-★0ʳ` (zero-min right, any shapes). The
   chain is mirrored at the GOAL position in evaluation order;
   mechanism measured: refinement is inert only at a clause's own
   WITH-application, so the bridge step is pure CONVERSION (the
   star's `rp?` witness is explicit) and the star arm's internal
   scrutinees are decided BEFORE its result. §7 (96) restates the
   whole (95) battery as corollaries and PINPOINTS the one node
   neither hypothesis reaches (` d2★ ● d2★ `: unbounded right with
   a POSITIVE record, `g96-✗-U3`/`g96-✗-z3`) — the meet arm
   answers it; its law is the family's remaining edge.
   (97) CLOSES THAT EDGE: `●-rn-★pmp` — the MEET-ARM law: at the
   star over the PAIR-FREE body over any right whose meet
   DECISION `cat-zero-pmp?` publishes (pump descriptor of the
   right + pair-free body — the (64) computed decision; the
   right's boundedness, body and zero status NOT asked), the
   bridge never declines. Node (iii) ` d2★ ● d2★ ` restated as a
   corollary (`g97-row-n3`); the decision bit at the node is
   `refl` (no hand hypotheses — the (64) mechanism). A
   NEVER-MEASURED shape published by the law AND machine-agreed:
   ` d2★ ● mb★ ` — star over a pair-free body over a star with a
   RELATED body, the (89) left's own body (`g97-n7-*`). THE
   (95) BATTERY IS NOW FULLY DERIVED: bounded rights by (96),
   zero-min rights by (96), pump-descriptor rights by (97).
   Mechanism note added to the record: at the unbounded branch
   the chain auto-reduces through the declining star arm and the
   shape-failing padding arms (no splits needed); returning to a
   sibling branch after a nested chain needs the (91) explicit
   full-LHS clause style — dot syntax mis-attaches (measured).
   (98) THE ORACLE SIDE OF THE FAMILY: `KnownM?-★¬rp`/`KnownM?-★pmp`/
   `KnownM?-★0ʳ` — the three (95)-battery bits (`g95-n*-mach` and
   friends) become COROLLARIES of laws stated at the ORACLE
   `KnownM?` itself, over a pair-free-body star left. Hypotheses:
   the record bit `hs` plus the same s-level/value-level bits as
   the bridge laws (`¬rm`/`¬Us`, the `cat-zero-pmp?` bit `p0`, the
   value-level `zm?` bit `z` — the `●-row★-0ʳ` form). MECHANISM
   (measured, P98 rounds 1-9): past the oracle prefix the refined
   `e` is the FROZEN with-application of the generated clause
   functions — NO equation bridges it to a plain call (the v7
   delegation to generalized cores died on this: `trans (sym refl)`
   does not convert a with-app spine), and a re-split whose
   patterns are only wildcards does NOT fire the engine case tree
   either. What DOES drive the chain: writing `with` on the
   engine's OWN scrutinees, in order — each whole-call split fires
   the matching engine clause, given the ARGUMENTS match: the
   star's RP pair is CONCRETE (the `minTree`-built witness, same
   as the `no ¬r★` refutation's) and must be spelled, an opaque
   pattern variable fails. So each law mirrors the engine case
   tree IN PLACE; `●-goM-flat` (no internal with) matches as a
   plain call; its `just` arm refutes directly. SYNTAX learned: a
   sibling section of an outer split ENDING IN A NEW `with` cannot
   be an ellipsis line once a deeper nested with has been opened —
   UnexpectedWithPatterns; it must be an explicit clause restating
   the FULL pattern vector since the definition head, including
   EVERY intermediate with-scrutinee (one missing `●-goM-flat`
   result shifted a 10-pattern vector: WithClausePatternMismatch);
   the (97) `inj₂ bb` clause is that idiom. A probe note goes on
   the record: SumDriver's last ``` fence closes at the file's
   prose tail, so appending a probe block AT EOF puts it in PROSE
   — it "compiles" while checking NOTHING; probe blocks must sit
   inside a code region.
   (99) THE RESIDUAL HUNT AT THE FAMILY — A MEASURED NEGATIVE
   (`SumTests` §7 (99)): ten adversarial rights at the
   pair-free-body star left ` d2★ ` — bare star, star as each
   child of `●`, `+` into a star, stars over `●` bodies (with and
   without an order pair), `●` of stars, star over stars — plus a
   BOUNDED positive-record control. The residual's triple failure
   (unbounded right, declining zero test, declining pump) NEVER
   APPEARS: the BRIDGE `●-min-★rn-go` publishes at ALL TEN right
   records, so `●-row★-rn` discharges every node's decline BY LAW
   (`g99-row-n1…n10`, the child-known bits all `refl`); the pump
   declines only at the control, and the zero test passes at the
   three zero-class rights. MECHANISM: the bridge's KGap argument
   may be passed RAW (`KnownM? s`, unreduced) — the law's `rn`
   hypothesis is then the SAME refl as the measured bridge bit;
   the (98) `g98-hs` bit-helper discharges both child-known
   hypotheses from bare `refl`. The row's residual stays
   measured-empty over the enlarged family; the general row
   remains the research step.
   (100) THE ROW'S SHARPENING STANDS — A RECORDED REFUTATION WAS AN
   ARTIFACT (`SumTests` §7 (100)): the (34) battery's location caveat
   claimed the identical battery shifted to source locations 200-249
   has the bridge DECLINING at two nodes — which would REFUTE
   `Row★-core-free`, the row's one-decline sharpening and headline
   open question. The claim never reconciled arithmetically: the
   `r34-rn` mask weights node 12 by `2248` (left in place — its
   all-published value `1048775` is self-consistent), and `1048575`
   is all-published at CORRECT weights, not a two-bit clearing; the
   probe itself was never kept in the file. §7 (100) rebuilds the
   battery EXACTLY, shifted by −2000 (letters 200-203, internals
   204-226, nodes 230-249), and measures both masks at correct
   weights: `lo34-rn ≡ 1048575` — every bridge bit publishes at the
   shifted ASTs — and `lo34-resid ≡ 0`. So the bridge gate holds at
   BOTH layouts, no measured node anywhere declines the bridge at a
   related left over a published right record, and `Row★-core-free`
   stands UNREFUTED and open (needed only at positive-record rights,
   per the (80) kind-split). (CORRECTION, (103): the last clauses
   overreach — the (89) node IS a measured bridge decline at a related
   left over a published right record (`g89-bridge-nothing`) and
   refutes the bare `Row★-core-free` (`g89-cex✗`); the claim stands
   only scoped to the (33)/(34)-style battery nodes, and the
   SURVIVING open form is the two-hypothesis `Row★-core`.)
   Correction pointers go to the three
   texts that carried the claim; the (33) battery has no such claim
   of its own — all three mentions trace to this one probe. At these
   twenty nodes a uniform location shift changed no scan decision
   (measured); no general shift-invariance of the scans is claimed.
   (101) THE OPEN QUESTION FACTORED THROUGH THE BRIDGE'S OWN
   RECURSION (`Row★-rn-base` + `●-rn-go-induction` + `Row★-rn-complete`):
   the bridge recurses on STRICT SUBTERMS of its left at `●` and `+`,
   and every non-recursive arm is a theorem or a base chain call:
   the no-RP arms by `●-go-≢nothing` (star and `+` no-arms are
   UNREACHABLE — both shapes carry a structural pair: `star-cons-nil`
   and `choice-lr` over `anyTree`), the publication arms by
   `just≢nothing h`, the remaining arms exactly the record-free chain
   `●-goM-r0 … nothing ks (rp? …)` at a base or after a declined
   `+-goM`. So ONE claim — the chain never declines at ANY left with
   the pair `rp?` computes (`Row★-rn-base`) — gives the bridge
   never declining (`Row★-rn-never`, via the induction
   `●-rn-go-induction`, a case walk mirroring `●-rn-go-0`), gives
   `Row★-core-free`, and with the existing reduces gives the FULL
   TOTALITY of the record oracle (`Row★-rn-complete`) — the
   sharpest localization of the row's open question on record: one
   engine call, at a base, no hypotheses about the left. (69)/(79)
   are exactly `Row★-rn-base` at bare-star bases over bounded and
   gap-zero rights; (96)/(97) refute `Row★-rn-never` directly at
   their star classes; the base is UNREFUTED at every measured node
   ((100) removed the only candidate). (CORRECTION, (103): the
   unrefutedness clauses are FALSE as stated — (89) refutes
   `Row★-rn-base`/`Row★-rn-never` at its node (`g103-rn-base✗`,
   `g103-rn-never✗`: at a star left the bridge IS the base chain
   call), so `Row★-rn-complete` is VACUOUS; (96)/(97) do not refute
   the never-claim, they PROVE it at their class. What survives
   unrefuted at every measured node is the two-hypothesis
   `Row★-core` (at (89) the list answers, `g89-list-answers`; the
   list-AND-bridge residual measures 0 at every battery, (99)/(100)).) MECHANISM (P101, measured):
   the base chain call in a GOAL must name the pair as `rp?✓ l refl`
   — the projection of the SAME `rp?` evaluation the engine performs;
   a yes-branch witness BOUND BY A SPLIT does not convert against
   the chain call inside an assumption's normal form (the engine's
   pair normalizes further).
   (102) THE BASE CLAIM SPLIT INTO THE CHAIN'S EIGHT NAMED ARMS
   (`Row★-rn-arms` + `Row★-rn-arms→base`): `●-goM-r0` at a published
   record is a with-tree over eight calls — the right's zero test
   `zeroMin?`, the distribution lift `●-goM-d`, and the six `●` scans
   `●-min-★-go`, `●-min-★seq-go`, `●-min-★tail-go`,
   `●-min-★spine-go`, `●-min-★meet-go`, `●-min-pair-go` (their
   source-level order is SumCompose's chain case tree, 7271). The
   reduction proves the base claim from the eight named arm declines,
   progressively splitting each call — and (P102, MEASURED) the split
   fires ALL EIGHT arms at a SCHEMATIC left, right and location:
   unlike the (69) arm DISCHARGE, which needed scan VALUES and failed
   at schematic inputs, the split only consumes each arm's `nothing`
   verdict as an equation from its own pattern-refl; Agda checks the
   declared equation types against those refls, and they are about
   the SOURCE calls (each intermediate `just` arm is closed by
   `just≢nothing h`, which requires the chain to reduce through
   exactly that arm — so the eight-level walk is genuinely the
   chain's own case tree). Effect: the single open engine call is
   now a conjunction of EIGHT NAMED decision procedures; future
   per-arm batteries measure one name at a time and the arm
   discharges by name. (69)/(71) already discharge the scan arms at
   bounded rights for every body; `Row★-rn-arms` is unrefuted at
   every measured node — (100) found no node where all eight decline
   together, and the batteries' bridge bits are the compiled
   conjunction. (CORRECTION, (103): the last clause is FALSE —
   (89) is a measured node where ALL EIGHT arms decline together
   (`g103-rn-arms✗`, eight `refl` arm bits at `r32-mb★ ● r32-b`);
   `Row★-rn-arms→base` stands but with a refuted antecedent. The
   list-AND-bridge residual of `Row★-core` remains measured-empty
   everywhere — that is the surviving form.)
   (103) SCOPE CORRECTION, MEASURED AT THE COUNTEREXAMPLE
   (`SumTests` §7 (103)): the (100)-(102) claims that the bridge
   never declines at a related left over a published right record,
   and that `Row★-rn-base`/`Row★-rn-never`/`Row★-rn-arms` are
   unrefuted, were FALSE UNSCOPED: the (89) node — the star
   ` r32-mb★ ` over the letter ` r32-b ` — IS that measurement
   (`g89-bridge-nothing`), and at a star left the bridge IS the
   base chain call, so the (89) instance refutes all four free
   forms with direct `refl` measurements: `g103-chain-nothing` (the
   chain at the `rp?✓` pair, no conversion work — the (101)
   shared-projection mechanism makes `refl` go through),
   `g103-rn-base✗`, `g103-rn-never✗`, and `g103-rn-arms✗` — EIGHT
   `refl` arm bits: at (89) ALL EIGHT (102) arms decline together
   (the star scans ask a pair-free body and fail, per (89); the
   pair-scan declines too). `Row★-rn-complete` is therefore
   VACUOUS, and `Row★-rn-arms→base` valid-but-unused. THE
   SURVIVING OPEN FORM IS THE TWO-HYPOTHESIS `Row★-core`: at (89)
   the record list WITH the left's zero record ANSWERS
   (`g89-list-answers`), and the list-AND-bridge residual measures
   `0` at every battery ((33)/(34)/(99)/(100) masks). The scoped
   claims stand: no such decline at the (33)/(34)-style battery
   nodes (`lo34-rn`), none at the (99) family (`g99-*`). Also
   corrected in place: (96)/(97) do not refute the never-claim,
   they PROVE it at their classes. Lesson recorded: a sharpened
   residual form must be checked against the file's OWN
   counterexamples before being called open — the (89) node
   predated (100)-(102) and sat 3500 lines away.
   (104) THE ROW LOCALIZES TO THE RECORD-BEARING CHAIN
   (`Row★-chain-rec` + `Row★-chain-rec-core` + `Row★-chain-rec-row`):
   unfolding the list engine through its OWN pre-arm clauses
   (`●-goM`'s left zero test, then `●-goM-r`'s flat-value lift)
   shows every list decline REVEALS a decline of
   `●-goM-r0 (just kl) (just ks) rp` — the (102) chain ARMED with
   the left's record at its two kl arms (the just branches are
   refuted by the engine's own clauses: `mgp-●-0` publishes, and
   `●-goM-flat` publishes for ANY record verdict, `inj₁` AND `inj₂`,
   so the split on `kl`'s constructor is what closes the flat
   branch). Hence `Row★-core` needs no bridge reasoning at all —
   the bridge hypothesis is never used — and with the existing
   reduce, `Row★-chain-rec-row`: the row's totality follows from
   ONE armed engine call. UNLIKE the record-free claim this one is
   UNREFUTED at every measured node, and §7 (104) measures it AT
   (89), the node that killed the record-free chain: all eight
   record-free arms were off ((103) octad); arming the two kl arms
   makes the DISTANCE LIFT publish (`g104-arm1` — the left's key-0
   record feeds `●-dist`'s pool, the same data `g89-list-answers`
   runs through) while the pair-set arm stays off (`g104-arm7`,
   bit `false`); the armed chain PUBLISHES (`g104-klc`). At
   zero-minimum rights the armed chain's zero arm publishes for ANY
   `kl` — `goM-r0-0ʳ` already proves that arm for every left. So
   the program's open question is now exactly: at a related left
   with a ZERO-FREE left record (`zeroMin? kl ≡ nothing` — the
   armed claim's remaining territory, since (89)-type lefts are
   answered at the list's first arm), the record-armed chain never
   declines. MECHANISM: the (102) split-mechanism carries the
   unfolding; nested with-clauses must be written with the OUTER
   branches BEFORE the inner `with` (a nested `with` closes the
   clause chain — measured `UnexpectedWithPatterns`).
   (105) THE STAR LEFT SIDE OF THE ROW CLOSED BY ONE ROUTER
   (`●-row★-core-★-cls` + §7 (105) instances): the `Row★-core`
   hypothesis pair AT A BARE-STAR LEFT is refuted by ONE call — the
   split on `rp? m` chooses the (90) related-body law (no right
   hypothesis; such lefts' records are never zero-free,
   `star-zeroPair-RP` + `zeroMin?-min`) or the (96)/(97)
   trichotomy (right zero bit | boundedness refutation | (64) meet
   decision). The class argument is the trichotomy AS A PATTERN
   (bit or refutation), never an equation through a with-split: at
   a goal of `⊥` NO occurrence is abstracted, and a pattern
   equation cannot bridge the engine's frozen with-applications
   (measured `UnequalTerms`; contrast (102), where the hypothesis
   being refined did the bridging). Instances: (89) through the
   (90) path (restating `g90-core✗` via the router), (95)-node (i)
   through the bounded path, node (iii) through the meet-decision
   path. The family's remaining cell — unbounded right, meet
   decision declining, zero test declining — is the (80) "rights
   the descriptor cannot describe" terrain: no law reaches it, and
   no measured node is a don't-know there (every battery right
   satisfies one class). WITH (104), the row's open-claim territory
   is now: COMPOSITE (`●`/`+`) lefts over kind-(iii) rights, and
   star lefts over non-descriptor rights. (CORRECTION (107): the
   COMPOSITE-left sentence holds only for lefts ALL of whose
   factors are zero-pair-free; a composite containing ONE gap-zero
   factor is closed by the left-class rule, see the (107) entry.)
   File note: the driver's
   laws live in ONE huge ```agda region — an insertion there must
   add NO fence (fence parity breaks parsing far away; measured).
   (106) FRONTIER CELL 2 HUNTED AND FOUND MEASURED-EMPTY
   (`SumTests` §7 (106)): the (105) star-left cell — UNBOUNDED
   right, meet decision declining, zero test declining — reads
   structurally as `Sem-side (lenSL s) ≡ nothing` (the descriptor-
   undecidable rights; `cat-zero-pmp?` declines at exactly those
   and at bounded descriptors). MEASURED: (a) the §9 undecidable
   regex `mc2` COMPLETES a row instance at a pair-free-body star
   (its record exists, `g106-hs?`) but not the cell — the record
   carries a ZERO minimum (`g106-zm`), the right-zero arm answers,
   and bridge, ARMED chain and machine all publish at ` d2★ ● mc2 `
   (`g106-rn`/`g106-klc`/`g106-mach`). (b) Constructed zero-free
   unbounded rights (parity-shifted pumps, one word per length)
   are all DESCRIBABLE (`g106-nd2` flipped: the descriptor merges
   the union) and their nodes are answered by the MEET arm
   (`g106-pmp2`). (c) Grammar fact: a star cannot be a star BODY
   — `ε∉` has no star constructor — so single-word-pump languages
   have no exotic pump syntax left to break the descriptor on.
   Evidence pattern (measured, not theorem): undecidable ⇒ same-
   length collisions ⇒ zero-min record ⇒ arm 0 answers;
   zero-free ⇒ one word per length ⇒ pump-describable ⇒ meet arm
   answers. A law closing that dichotomy
   (`zero-free ∧ Unbounded → Sem-side publishes`-style) would
   settle the star side of the row by law — natural next step;
   the cell itself is now a legal open shape, not a measured one.
   (107) THE LEFT-CLASS ROUTER `●-row★-core-0ˡ-cls` — THE FIRST
   LAWS AT THE (92) COMPOSITE-LEFT FAMILY (`SumTests` §7 (107)):
   the (105) twin through the LEFT side. At a left that IS a
   gap-zero language (`ZeroGap`, (79)) AND carries a published
   record, the record's zero test cannot decline (`zeroMin?-yes`
   at the `inj₁` verdict; the class's pair refutes an `inj₂`
   verdict on the spot), and the passed test fires the list's
   FIRST arm — so no residual PAIR assembles, and the bridge
   hypothesis is never read. The CLASS CALCULUS gains its left-
   side rules, each a line on existing machinery: `ZeroGap-★rel`
   ((90)'s `star-zeroPair-RP` as a class rule), `ZeroGap-●ˡ`
   (MinGap `nrp-●ˡ-pad` + `gap-●-padˡ` — the near factor pads
   exactly like the far one), `ZeroGap-+ˡ`/`-+ʳ` (Descend
   `nrp-+ˡ`/`+ʳ`, `keyN` of an injected pair IS the leg's key).
   INSTANCES: (89) refuted through a SECOND independent route
   (class vs (90)'s chain law); the (92)-(A) padded node — its
   bridge decline is LIVE (`g92-n5✗`), the only measured decline
   outside (89), and its records/pair publish (measured refls) —
   the first law at that node; two (92)-(B) kind-(iii) nodes,
   star at the NEAR factor and the `+` root, through
   `ZeroGap-●ˡ`/`-+ʳ`. MECHANISM (measured): the case walk
   matches `kl` by CONSTRUCTOR pattern in the left-hand side,
   THEN splits the engine's own scrutinee at the refined
   argument — the combined form `with zeroMin? kl in z₀ | kl`
   leaves the `●-goM` clause under `g` FROZEN (`UnequalTerms`).
   TERRITORY AFTER (107): COMPOSITE lefts ALL of whose factors
   are zero-pair-free, over kind-(iii) rights; star lefts over
   non-descriptor rights (measured-empty, (106)). A zero-pair
   class CANNOT live at a pair-free left's node over a
   kind-(iii) right (`ZeroGap-●-inv` + `zeroMin?-no`, (83)) —
   the remaining family is exactly the one (83) proved no
   zero-pair construction can reach.
   (108) THE BRIDGE-SIDE DESCENT ROUTER `●-rn-go-never-●` +
   pair form `●-row★-core-●-never` (`SumTests` §7 (108)): the
   (92) note — "the row's claim does not decompose at a spine" —
   is true OF THE PAIR; the BRIDGE claim DOES decompose, and the
   leg refuters exist, asking only locally present data: (86) at
   a pair-free leg (its `inj₂`-right case needs no record at all
   — the bridge at a letter IS the `●-go` clause, publishing at
   both polarities, measured by the with-split firing on a closed
   call), the (97) meet-decision law at a classed star leg. So a
   HIGHER-ORDER pair of refuter functions — the near one a family
   over the PRODUCED record `kr`, split by pattern — refutes the
   residual at any spine whose legs admit refuters, and the form
   COMPOSES to any nesting depth (the instances below run it at
   depth 2). The `+` root needs NO new law: its clause falls
   through to the plain chain, and (75)'s record law refutes the
   fall-through from leg data — a leg record carrying a MINIMUM,
   which (86) supplies. MEASURED notes: the meet decision's last
   location argument is the node where the bridge RUNS — for the
   near leg that is the ACCUMULATOR's position `loc₂`, not the
   outer node's (a first guess at the wrong location gave
   `UnequalTerms` on the two node types); a nested `with` on a
   Σ-valued helper inside a `with` branch closes the clause chain
   — the descent and the leg helper go in ONE group (one pattern
   vector). INSTANCES — the three (92)-(B) shapes of the LAST
   open family, every factor zero-pair-free (letters and the
   pair-free-body star ` d2★ `, POSITIVE record) over the
   kind-(iii) right ` d2★ `: star at the NEAR factor
   (` g108-core-A `, accumulator bit `g108-pmp50`), star at the
   FAR factor (` g108-core-B `, bit `g108-pmp53`), and the `+`
   root (` g108-core-C `, bridge publishes by composition
   `g108-pubC`). All three meet-decision bits compute ON.
   TERRITORY AFTER (108): the residual pair is refuted at every
   left whose leaves are pair-free or classed star factors —
   every CONSTRUCTED star factor has met the (96)/(97)
   trichotomy — and related-body stars are on the left-class
   route ((107), their `ZeroGap` carries through `●` and `+`).
   The only left shape still legally open is one carrying a
   pair-free-body star factor over an UNBOUNDED right at which
   the meet decision declines: cell 2's shape AT A FACTOR.
   (109) THE DESCRIPTOR DICHOTOMY, NAMED (`Dich`) — THE STAR
   CELL REDUCED TO ONE PROPOSITION (`SumTests` §7 (109)): that
   last shape's refusal modes separate BY LAW — the pair-body mode
   is the (90) path; the bounded-DESCRIPTOR mode is refuted by the
   theorem `sd-bdd-¬ub` (`bigTree` grows a tree past the
   descriptor's bound, `len∈` describes its length in the
   descriptor's own `Sem`; §7 (109) PROVES no bounded side exists
   at ` d2★ ` — not a measurement); what remains is stated ONCE,
   NAMED: `Dich` — at an unbounded right over a pair-free body, a
   declining meet decision forces a zero-minimum record: (106)'s
   evidence pattern as a proposition. Two laws price the claim:
   `●-row★-core-★-Dich` refutes the bare-star pair given it, and
   `★-cls-Dich` COMPUTES the (105)-class argument every (108)
   star leg consumes — under `Dich` every left shape closes by
   law. The claim DISCHARGES at all three right kinds (§7 (109)):
   bounded (the (89) node — `Unbounded` of a letter is absurd),
   descriptor-published (node (iii) — the ON bit `g97-pmp` makes
   a decline absurd; its class argument now COMPUTED,
   `g109-cls-n3`), and undecidable `mc2` (zero-min record
   `g106-zm` — the pair refuted at ` d2★ ● mc2 `). No right on
   file refutes `Dich`; the open half is exactly (106)'s
   "undecidable ⇒ same-length collisions". MEASURED notes:
   `●-min-★rn-go` NORMALIZES to a chain whose first arm is
   `zeroMin? ks`, so a with-split of that test rewrites the
   NORMAL FORM of hypotheses mentioning the chain (P92 again) —
   split it LAST, only where no chain hypothesis is passed on
   (then the `just` polarity contradicts `h` directly, the (96)
   mechanism); at a split's OWN polarity the goal's occurrences
   rewrite through the clause guard (`refl`), while at a call to
   an externally-declared parameter they stay unresolved
   (transport via the `in`-equation, (102)); `cong suc` cannot
   lift `_≤_` — `s≤s` is the constructor.
   (110) THE CLAIM DISCHARGED BY THE ZERO-PAIR CLASS (`ZeroGap→Dich`,
   `SumTests` §7 (110)): `Dich`'s third hypothesis — a record with
   no zero minimum — is refuted BY LAW at any right carrying a
   CONSTRUCTED zero pair: the class `ZeroGap` IS `zeroMin?`'s
   `just` payload, so `zeroMin?-yes` answers the test on EVERY
   record (`inj₁` form) and the `inj₂` verdict is absurd in the
   witness itself. §7 (110) builds the witness at `mc2` from the
   (106) bit (`zeroMin?-witness g106-ks g106-zm`) and re-derives
   the (109) `mc2` discharge from the law. MEASURED: the claim's
   hypothesis is a `Maybe` equation while the (83) lemmas answer in
   `Bool` bits — the polarities meet only through the head of
   `just` (one `rewrite`, `Maybe-polarity`); an `is-just`-bridge
   through the SEARCH value type-checks only at the `just`
   polarity — the zero test reads the RECORD, not the search.
   TERRITORY AFTER (110): `Dich` now holds at every right on file
   whose pair class is nonempty AT A CONSTRUCTED WITNESS or whose
   descriptor publishes; the only shape that could still refute it
   is an UNBOUNDED right that is zero-pair-FREE with a DECLINING
   descriptor — no such grammar exists on file.
   (111) THE UNQUALIFIED CLAIM IS FALSE — THE DECLINE'S MODE MUST
   BE NAMED (`SumTests` §7 (111)): `cat-zero-pmp?` declines for
   THREE reasons — descriptor-less, bounded side (absurd under
   `Unbounded`, `sd-bdd-¬ub`), or `rp? m ≡ yes`, a reading of the
   BODY, not of the right. §7 (111) realizes the third at the (90)
   paired body ` b + b·b ` over the zero-free star ` d2★ `: every
   hypothesis of `Dich` is inhabited by `refl` bits (`g111-side`
   ON — the right's descriptor is FOUND; `g111-rp-bit` ON — the
   body carries the pair `g90-rp-mb`; `g111-z` OFF — the record
   is zero-free; `g111-ub` — `u-⋆`), so NO proof of unqualified
   `Dich` exists. No consumer is harmed: `●-row★-core-★-Dich`
   splits `rp? m` and routes the `yes` polarity to the (90) path
   before `dich` is called, and `★-cls-Dich` carries `¬rm` as a
   parameter — the claim was only ever asked at the `no ¬rp`
   polarity. The (110) territory statement STANDS for rights alone
   (the counterexample's right descriptor PUBLISHES; the decline
   was the left's): what (111) moves is the target of the last
   theorem — the residual for the unconditional headline is the
   RESTRICTED claim, at the `no ¬rp` polarity the decline can
   only be the descriptor-less mode, and there the question is
   the semilinear core: `Sem-side (lenSL s) ≡ nothing ∧
   Unbounded s ⇒ ZeroGap s`.
   (112) THE RESTRICTED CLAIM IS THE THEOREM — THE SEMILINEAR CORE
   (`noSide-ZeroGap` + helper `¬rp-Side-bdd` + `Dich-pf`,
   `SumTests` §7 (112)): the (111) counterexample is exactly the
   PAIRED body, and at a PAIR-FREE body the claim HOLDS — with NO
   `Unbounded` hypothesis, the core is hypothesis-free. SEMANTIC
   CORE: a DESCRIPTOR-LESS description carries a ZERO PAIR, by
   structure — both sub-searches present is absurd (the engine's
   merges `∪-merge`/`⊕-merge` are TOTAL: `nothing` needs an ABSENT
   child), one absent recurses and the pair inherits through the
   node (`ZeroGap-+ˡ/ʳ`, `ZeroGap-●ˡ/ʳ`), and at a star the pair-
   FREE body answers its descriptor search with a BOUND
   (`¬rp-Side-bdd`: a sum or star is ABSURD from the CONSTRUCTED
   pairs of `rp?` — `choice-lr`, `star-cons-nil` — ε and a letter
   carry their own bound, a concatenation MERGES bounds into a
   bound), so `mon-side` publishes a pump in EITHER `exact-∀` arm
   and the decline is IMPOSSIBLE; a PAIRED body gives the pair
   directly (`ZeroGap-★rel`); a failed position search is the (33)
   known-length law. THE CLAIM FOLLOWS AT ITS TRUE FORM:
   `Dich-pf … ( ¬rm : ¬ RP m )` — the descriptor-less polarity
   contradicts the zero pair at EITHER record KIND (the (110)
   bridge at an `inj₁`, the class verdict at an `inj₂`), and the
   `just sd` polarity descends the bit IN PLACE: the `in sa`
   abstraction exposes the bit as a with-application whose LAST
   arm is `side-form? sd` SYNTACTICALLY, and each clause tail
   rewrites the next arm to its computed value (PMP → `just
   (meet-cat-pair …)`, absurd at the declined bit; bounded →
   `sd-bdd-¬ub`; paired body → the hypothesis). TOOLCHAIN NOTES
   (measured, keep): (i) a NAMED (`in`) abstraction rewrites the
   bit ONE arm and STOPS — a hypothesis typed by a deeper
   with-application no longer unifies with the same call written
   syntactically, so a descent must CONTINUE in the SAME
   definition through clause-tail splits; (ii) a dot-style
   continuation cannot resume an outer `with` when the inner
   chain has the SAME column count — the pattern is attributed to
   the INNERMOST with; the full-LHS form nests freely. INSTANCES:
   `g112-noside` — an mc2-SHAPED descriptor-less right from
   letters only (NEW grammar at the `mon-cat-1` boundary, same
   shape class as `mc2-none`); `g112-zg` — the core applied, zero
   pair with NO bit read; `g112-rp-uni`/`g112-rp-bod` — the
   decisive pairs ON; `g112-c-d2` — the helper at the pair-free
   ` d2 `, bound inside the proof; `g112-dich-n3` — the (109)
   star leg discharged by the LAW instead of the measured ON bit.
   With (111) the headline's status is CLOSED: the unconditional
   claim is FALSE, the mode-restricted claim is THEOREM, and the
   mode `¬ RP m` is exactly the one both consumers ask. COST: 3
   lemmas, 9 battery terms, settled first in two probe modules
   (a shape probe + the with-descent probe) before one line went
   into the real files.
   (113) THE TWO FORMS COMPLETING THE CLAIM — THE HONEST
   WEAKENING AND THE DISJUNCTIVE HEADLINE (`Dich-β` +
   `Dich-β→Dich` + `Dich-β-pf` + `Dich-rp⊎`, `SumTests` §7
   (113)): (111)+(112) pin the claim's boundary EXACTLY — it
   fails only in the `rp? m ≡ yes` mode — so the remaining design
   work is FORM. THE WEAKENING: `Dich`'s `Unbounded s` argument
   is consumed by EXACTLY ONE arm of the (112) proof, the
   bounded-descriptor refutation through `sd-bdd-¬ub`; the claim
   stated AT THAT REFUTATION — no `Side-bdd` witness, reusing the
   (109)(A) `β`-name — is a STRICT generalization, and
   `Dich-β→Dich` reads the connection the other way (the weakened
   claim IMPLIES the named one at every point). Witness-absence
   needs no `Unbounded` vocabulary: `g109-β-d2★` already WAS that
   proof, so `g113-β-n3` proves the claim AT the (109) star leg
   from `g90-¬rp-d2` and `g109-β-d2★` alone — the word
   `Unbounded` never SPOKEN (`g113-β-pf-n3` the claim as a
   record) — and `g113-β-use` reaches the same endpoint as
   `g112-dich-n3` by a NEW hypothesis route. THE DISJUNCTION: the unconditional content is
   not the claim but a CASE SUM — a declined meet either READS
   THE LEFT (`RP m`, the (111) third reason promoted to a NAMED
   disjunct) or REFUTES the record — decided by `rp?`, no new
   semantics. It SUBSUMES both increments: `g113-or` AT the
   (111) counterexample keeps every hypothesis of the FALSE
   unqualified claim, and the TRUE disjunct there is the left,
   inhabited by the (90) witness (`g113-or-left`). COST: 4 small
   lemmas (the β-proof re-runs the (112) descent verbatim, one
   arm refuted by its own hypothesis), 5 battery terms.
   (114) THE ARMED CHAIN DOMINATES THE RECORD-FREE CHAIN — THE OPEN
   QUESTION LOCALIZED (`●-dist-pool✗` + `goM-r0-armed→free` +
   `Row★-rn-base-w` + `Row★-rn-wbase→base` +
   `Row★-rn-wbase→chain-rec`, `SumTests` §7 (114)): (104) MEASURED
   the comparison at ONE node — the free chain declines at (89), the
   record-armed chain PUBLISHES there. The comparison is now A
   THEOREM, for every node, witness and left record: `kl` reaches
   EXACTLY two calls ((102)'s localization) and only ever WEAKENS
   them — `●-dist`'s PAIR POOL grows by the record's minimal pair
   (`●-or (●-try q₁) (●-try q₂)` vs the tail `●-try q₂`, monotone:
   `●-dist-pool✗`), and an EMPTY (`inj₂`) record keeps the pools
   LITERALLY the same call; `●-min-pair-go`'s `kl` argument is in
   NEITHER scrutinee NOR body. So an ARMED decline forces a FREE
   decline at the SAME node with the SAME witness —
   `goM-r0-armed→free`, a case walk driven by the chain's own
   with-tree as in `Row★-rn-arms→base`: each `just` arm of EITHER
   chain contradicts the armed decline hypothesis, the free lift's
   `just` arm contradicts the armed pool's decline through
   `●-dist-pool✗`, and the bottom is the free chain run entirely
   through declined arms, `refl`. THE WITNESS FORM: the (102) base
   with the witness QUANTIFIED (`Row★-rn-base-w`) is the STRONGER
   statement (`Row★-rn-wbase→base` at the computed `rp?✓`) and it is
   EXACTLY the shape a `Row★-chain-rec` counterexample would produce
   from its own `p` — hence the transfer `Row★-rn-wbase→chain-rec`.
   HONEST STATUS, as (103) marked `Row★-rn-complete`: the
   antecedent is REFUTED — §7 (114) feeds (89)'s measured decline
   through BOTH witnesses (`g114-base-w✗`, reusing
   `g103-chain-nothing` verbatim; `g114-base-w✗★`, with the decline
   at the EXPLICIT witness as a new `refl`, `g114-chain★` — the
   decline is no `rp?`-witness artefact) — the implication is VALID
   BUT VACUOUS. WHAT MOVES IS THE OPEN QUESTION ITSELF:
   `Row★-chain-rec` is now EXACTLY the unproved HALF of the
   domination — at EVERY node of the free chain's decline territory
   the arming must PUBLISH — and the battery's territory there is
   ONE node, (89), where the arming DOES publish (`g104-klc`);
   `g114-dn-89` instantiates the domination AT that node, its
   hypothesis refuted by that measurement and its conclusion the
   measured `refl`. The surviving counterexample shape is pinned:
   an `inj₁` left record (at `inj₂` the chains are ONE call), and
   only zero-free records are ever asked (the row's `zeroMin? kl`
   split is the list's first arm, `mgp-●-0`). COST: 5 lemmas (pool
   contradiction, the walk, three claim-level lines), 4 battery
   terms. TOOLCHAIN NOTES (measured, keep): (i) splitting a stuck
   call WHOLE (`with ●-dist {…} (just kl) p in d₁`) evaluates its
   definition's own with-tree and rewrites every occurrence through
   it; an explicit LATER re-split of inner calls that split already
   forced (`●-goM-★`, `sfM-go`) is harmless — the walk then serves
   BOTH chains at once wherever their arms are syntactically the
   SAME calls; (ii) but arms that are DIFFERENT applications (the
   pair-arms, `●-min-pair-go l (just kl) ks` vs `… l nothing ks`)
   never rewrite each other — the fix is to split their SHARED
   scrutinees (`sf? l in sfl | rp? l in rpl`) as standalone
   abstracts, which reduces both heads, then ONE split of the
   shared `●-min-pair` search finishes both sides; (iii) the (112)
   nesting rule holds as measured: a nested `with` in a NON-FINAL
   branch forces the full-LHS form to resume the outer abstraction
   — write the nested split in the LAST branch, or pay the full
   LHS. (The `min-rp` scrutinee takes a `Maybe`, so the pool walk
   reads `min-rp (just kl)`.)
   (115) THE STAR CASE OF THE ROW CLAIM IS UNCONDITIONAL — THE
   CLAIM PARAMETER IS GONE FROM THE STAR SIDE (`●-row★-core-★-closed`,
   `SumTests` §7 (115)): every datum the star case of `Row★-core`
   ever asked for is now a theorem — a RELATED body is the (90) path
   (`●-row★-core-★`), a PAIR-FREE body the (112) `Dich-pf` — so the
   star case assembles as ONE machine `rp? m` split at the BODY,
   with NO claim, class or bit parameter anywhere (`●-row★-core-★-Dich`
   fed by `Dich-pf` at the computed `¬ RP`). §7 instantiates it at
   the (109) node pair and at the (106) cell-2 shape ` d2★ ● mc2 `
   — the (105) open sentence ("star lefts over non-descriptor
   rights, measured-empty") is CLOSED BY LAW: the battery items are
   the (109) instances (`g109-n89✗`, `g109-mc✗`) with the
   hand-carried `Dich` hypothesis ABSENT (`g115-n89`, `g115-mc✗`,
   `g115-core-n3`). NO SPLIT-FREE ORACLE-SIDE TWIN EXISTS (two
   hard toolchain walls, measured): (A) at variable level a `refl`
   for a split bit type-checks only against occurrences in a CONTEXT
   type (the (113) `★-cls-Dich` pattern); against a CALLEE signature
   occurrence nothing is rewritten — `refl` at
   `is-just (cat-zero-pmp? m nε loc₂ loc s) ≡ true` met the
   δ-unfolded stuck term `… | Sem-side (lenSL s)`; THAT is why the
   (96)–(98) legs take their bits as hypotheses; (B) the δ-tree of
   `KnownM? ( m★ ● s )` CONTAINS `rp? m` (inside `mgpZ?` at a star)
   and `KnownM? s` — a split of either rewrites the δ-unfolding of
   the CONTEXT hypothesis `e : KnownM? (…) ≡ nothing` into a
   half-evaluated `●-goM` spine, and every star leg expects `e`
   UNREWRITTEN (`UnequalTerms` on two partial spines). So the
   case-sum over the body pair cannot live inside an oracle-shaped
   law: the related-body branch stays `KnownM?-★rel` (91), the
   pair-free branches the (96)–(98) legs + `Dich-pf`, and the ROW
   runs through the CORE claim, whose hypotheses are engine-shaped —
   exactly where this entry's lemma IS the star case. And
   `●-row★-reduce` cannot consume a shape-restricted core (it
   quantifies the left over ALL regexes; `l ≡ m * nε ` loc₂`,
   `UnequalTerms`). THE OPEN CASE OF `Row★-core` IS NOW EXACTLY THE
   COMPOSITE LEFT. COST: 1 lemma (the two-line assembly), 3 battery
   terms.
   (116) THE BRIDGE-LEVEL STAR LEG, UNCONDITIONAL — THE (108)
   FAMILY WITHOUT A SINGLE COMPUTED BIT (`●-rn-★-pf`, `SumTests`
   §7 (116)): (96)+(97)+(98) each asked ONE cell bit and (105)
   asked the class DISJUNCTION as data; (108) had named the last
   open LEFT shape as a pair-free-body star FACTOR over an
   unbounded right whose meet decision declines — cell 2 AT A
   FACTOR. The four legs are now ONE law: the free chain
   (`●-min-★rn-go`, the (96) `step1` conversion) never declines at
   a star left over a pair-free body, at ANY right whose record is
   in hand. The walk is `●-rn-★pmp-core`'s verbatim case map —
   the chain's own with-tree, arms fired by splitting its own
   scrutinees in order — with the single hypothesis `p0` replaced
   by the (112) `Dich-pf` APPLIED AS DATA at the bottom cell:
   `dich` being a CONTEXT value, its codomain's occurrences of
   `cat-zero-pmp?`/`zeroMin?` ARE rewritten by the walk's own
   splits, so both bits arrive as `refl` (the (113) `★-cls-Dich`
   idiom — the (115) wall (A) holds only against CALLEE-signature
   occurrences, and this walk feeds NO callee a split bit); the
   related-body mode needs no argument either — the walk's `rp? m`
   arm fires YES and dies on `¬rm`. INSTANCES: the (106) cell at
   the bridge level (`g116-rn-mc` — `g106-pmp`, the meet OFF, is
   no longer an exception but the `Dich-pf` arm) and the (108)
   spine pair re-derived with the measured ON-bits REMOVED
   (`g116-core-A` vs `g108-core-A`: `g108-pmp50` gone;
   `g116-core-B` vs `g108-core-B`: `g108-pmp53` gone; the letter
   legs needed no bits in the first place). TOOLCHAIN: the lemma
   must be WRITTEN AFTER `Dich`/`Dich-pf` (definition order,
   NotIn scope at first attempt). COST: 2 lemmas (the walk + the
   conversion shell), 5 battery terms.
   (117) THE (103) OPEN CLASS — COMPOSITE LEFTS WITH ALL-PAIR-FREE
   FACTORS — CLOSED BY INDUCTION (`NoRel★` + `●-rn-never-NoRel` +
   `●-row★-core-NoRel`, `SumTests` §7 (117)): the surviving open
   form of `Row★-core` since (103) was the two-hypothesis claim
   at a COMPOSITE left; (108) built the spine descent and (116)
   its unconditional star-leg refuter, but only node by node.
   HERE THE WHOLE CLASS CLOSES AT ONCE: the shape predicate
   `NoRel★ b l` walks the `●`-tree and the star bodies; the
   BRIDGE form (b = true) demands `¬ RP` at each star body — the
   exact hypothesis of (116) — and is `⊥` at `+` (the only
   measured `+`-law, (75) `●-min-★rn-sum-pub`, asks leg records
   carrying MINIMA: an `inj₂`-record breaks it, so no
   unconditional `+`-law exists); the ROW form (b = false) asks
   NOTHING at the top star because its row case is (115), which
   is unconditional (it splits `rp? m` inside), and demands the
   BRIDGE form at both factors. The bridge theorem is the (100)
   induction `●-rn-go-never-go` with the refuted `Row★-rn-base`
   hypothesis REPLACED by the shape data: ε/`$ c ` legs die on
   `no-RP-ε`/`no-RP-$` through `●-go-≢nothing` — ANY record form,
   the (86) `●-min-★rn-go-¬rp` (which needs an `inj₁` record) is
   NOT needed; pair-free stars are `●-rn-★-pf`; spines run
   `●-rn-go-never-●` in both directions and the near leg recurses
   at the ACCUMULATOR right with the PRODUCED record `kr` — the
   shape data is invariant under the right, which is exactly the
   monotonicity the (92) note said the induction lacked. NO
   with-abstraction anywhere: data arrives by PATTERN, no
   hypothesis occurrence is rewritten (neither (115) wall is
   touched; the recursion passes hypotheses ONLY to `just`-arms).
   TOOLCHAIN (measured, 5 rounds): named implicit patterns `{s}
   {loc}` may NOT appear after explicit args in a clause LHS
   (`WrongHidingInLHS`); the cure is to omit them — inference
   pins them from `kr : KGap ( y ● s ` loc )` and the decline
   hypothesis (the (115) "pass implicits explicitly" rule applies
   only to bit-evidence args); hidden-λ implicit binders fail the
   same way when the expected type has no implicit prefix (the
   `hx` type is fully applied); and `⊥-elim f x` parses as
   `(⊥-elim f) x` — the refuting function must be applied INSIDE
   (`⊥-elim (f x)`) or the error reads `UnequalTypes ... has
   type ⊥`. INSTANCES: `g117-a`/`g117-b` = the (108) spine pair
   (depth-two `●`-reading at 4750/4751 and 4752/4753) restated
   as ONE call each with pure-structure data (`Unit.tt`,
   `g90-¬rp-d2`) — the hyA/hxA/hyB/hxB plumbing and the (116)
   leg restatements deleted; `g117-bridge` = the star factor
   alone, shape-dispatched. STILL OPEN after (117): `+`-trees,
   and trees with a RELATED-BODY star at a FACTOR position —
   there the bridge is FALSE (g103: the chain at ` mb★ ` really
   declines) and the only measured refuter is the (107) class
   router, which asks the left's class AND record as data. COST:
   1 predicate + 2 theorems (one induction each), 6 battery terms.
   (118) THE COMPOSITE CASE CLOSED AS A CLASS — `Row★-core` AT
   EVERY COVERED TREE, ONE CALL (`RelPos` + `RelPos-zeroGap` +
   `RowCover` + `●-row★-core-RowCover`, `SumTests` §7 (118)):
   (107) closed composite lefts with a gap-zero factor ONE NODE AT
   A TIME (hand-built `ZeroGap` terms + the router call); (117)
   closed all-pair-free trees. Here the two routes become ONE
   DISPATCH on shape data: `RelPos l` = a related-body star sits
   at a FACTOR position (the data is the body pair `RP m` —
   decidable by `rp?`, spelled at every battery);
   `RelPos-zeroGap` runs (79)'s class calculus
   (`ZeroGap-★rel`→`ZeroGap-●ˡ/●ʳ/+ˡ/+ʳ`) by induction on that
   position data — no engine hypothesis, no with-abstraction, the
   induction is pure class data (this is why no (115)/(116) wall
   is hit: the first compile passed); `RowCover l` offers the
   bridge route (`inj₁`: the (117) `●-row★-core-NoRel` at the
   spine) or the class route (`inj₂`: the (107) router fed the
   computed class) at a `●` spine, and the class route ONLY at a
   `+` root — honest, because the bare `+`-law (75) asks leg
   records carrying minima (the (92)-(B)/n7 pattern). Top stars
   need no data ((115)); ε/`$ c` need none (`rp` absurd). The
   two branches genuinely differ at mixed trees: `g118-deep` —
   ` b ● ( d2★ ● mb★ ) ` 4758/4757 over ` d2★ ` 4759, NOT on
   file before — has a pair-free star (`¬ RP d2`, `g90-¬rp-d2`)
   AND a related-body star among its factors: the bridge route
   fails there (the ` mb★ ` factor's chain really declines, (89)/
   `g103`), the class route succeeds from the OTHER star found at
   DEPTH TWO. The (107) trio (n5/n6/n7 — the (92)-(A) padded
   node, the near-star spine over the kind-(iii) right, the
   `+` root) restates as three one-line calls with a bare shape
   term (`inj₂ (inj₂ g90-rp-mb)` etc.). NOT covered, stated
   exactly: trees carrying a BARE `+` factor or root (no
   related-body star anywhere inside that `+`-subtree) — the
   (103) list minus (107)/(112)/(115)/(116)/(117)/(118) is
   exactly that shape (`Dich` itself is a theorem, `Dich-pf`
   (112), the star side carries no residual). COST:
   2 predicates + 2 theorems (1 induction, 1 flat dispatch),
   4 battery terms.
   (119) THE FIRST MACHINE-CHECKED `¬ Iso` VERDICT — AT A BARE-`+`
   NODE, AND THE ENGINE ANSWERS `no` (`SumTests` §7 (119)): the
   (118) frontier left exactly one open shape for `Row★-core` —
   trees with a bare `+` subtree. Testing whether that class can
   REFUTE the row claim, the node ` lC = b + d2★ ` over ` r32-b `
   (non-star-free row ` rC = lC ● b ` at 4760/4761) was measured.
   THE VERDICT: `Iso` FAILS there — `ShortPair rC` with
   ` uC = "bb" ` (LeftU at the choice, length 2) and ` vC = "ddb" `
   (RightU one `dd` iteration, length 3): greedy prefers the left
   alternative (`choice-lr`) although it is STRICTLY SHORTER, and
   POSIX's top level compares word LENGTHS first (`len->`/`len-≡`),
   so no POSIX derivation exists; `g119-¬iso` (and the same at the
   `+` root alone, `g119-¬isoL`). THE ENGINE DECIDES IT:
   `dec-Iso? rC` is `just` — the answer is `no` by soundness —
   and the record side publishes at the same node
   (`g119-scan`/`g119-chain`/`g119-oracle`), so (C) is NOT a
   `Row★-core` residual: the bare-`+` class stays OPEN (unproven),
   not falsified. PROCESS CORRECTION, recorded deliberately: an
   earlier probe at this node was written WITHOUT ```agda fences
   and produced "measurements" Agda never checked (the file was an
   empty module) — including a claimed `Row★-core` counterexample
   and mutually contradictory verdict bits (`crossShort?` both yes
   and no). That counterexample claim is RETRACTED; the tell was
   the contradiction. Every number in this entry is inside the
   file's checked fence. For the future bare-`+` work the useful
   fact is the SHAPE of this node: residual scan AND free chain
   both publish here, so the two-hypothesis residual does not
   arise — whether ANY bare-`+` node has both declining is still
   the open measurement, and the next step is a small survey of
   bare-`+` nodes varying right-record polarity and star/letter
   legs before any proof attempt. COST: 16 battery terms.
   (120) THE BARE-`+` RESIDUAL SURVEY — CLEAN (`SumTests` §7
   (120)): the (119) follow-up, run BEFORE any proof attempt.
   Five shapes of the (118) open class, each measured for the
   `Row★-core` residual: N1 both legs pair-free NON-STAR over a
   pair-free right with cross gap 1 (the riskiest cell — both
   leg records `inj₂`); N5 equal-length letter legs (gap 0);
   N6 the longer leg on the LEFT; N3 the N1 left over a
   pair-CARRYING right (` d2★ `); N7 a SPINE whose near factor
   is the bare `+`. AT EVERY NODE: the residual scan `●-goM`
   publishes, the free chain `●-min-★rn-go` publishes, and
   `dec-Iso?` answers — NO residual exists. So the bare-`+`
   class is not falsified, and the survey points the next
   increment at a single lemma instead of a case analysis:
   `+-goM` PUBLISHES whenever both leg records are `just` —
   the (100) induction's `base` at the merge decline is never
   reached at these nodes, and if that lemma holds, the bare-`+`
   row case follows from the (117) leg recursion alone (the
   merge can then never be the reason `h` declines). If the
   lemma turns out false, the node where it fails is the first
   real counterexample to the row claim. COST: 28 battery terms.
   (121) THE (75) MERGE DECLINE IS NOT A RESIDUAL — THE NAIVE
   LEMMA IS FALSE, THE ROW CASE IS A BRIDGE LAW (`SumTests` §7
   (121)): the (120) survey pointed at proving "`+-goM` publishes
   on `just` inputs" as the last step. THAT LEMMA IS FALSE IN
   GENERAL — the (75) note already measured the counterexample
   (`$ a + ($ c ● $ d) `: both records present, both empty, no
   cross NRP, `+-lb`'s "all three families empty" `nothing`).
   Measuring the same shape AS A ROW tells the real story: at
   ` $a + ($c ● $d) ` over a letter the residual scan PUBLISHES
   the empty verdict and the free chain PUBLISHES via the exact
   star-free search `sfM` (the row is star-free), `dec-Iso?`
   answers (N8); over ` d2★ ` — NON-star-free, no exact-search
   rescue possible — the merge publishes by itself (N9, padded
   star pairs give both leg-rights an NRP); a star in the right
   `+` leg over a letter publishes too (N10). So the residual
   never arises at a bare-`+` left, and the correct next lemma is
   NOT merge totality but the BRIDGE law: the free chain never
   declines at a `+` left whose legs are pair-free over a record
   right. Two rescue routes, both measured: `sfM` at star-free
   rows, `+-goM-pub⊎` at non-star-free rows (some leg-right has
   an NRP, so some leg record is `inj₁`). This also closes the
   question the (100) induction's `base` at the merge decline
   had left open: that case is always rescued downstream, it
   never produces a `Row★-core` residual. COST: 14 battery terms.
   (122) THE BARE-`+` BRIDGE LAW (`●-rn-never-sum-nsf`, `SumTests`
   §7 (122)): at a NON-STAR-FREE row with pair-free legs, the free
   chain NEVER declines at a `+` left — the engine-level reason
   for the (120)/(121) measurements, now proved. The `+` clause
   computes both leg chains and merges through `+-goM`; leg
   declines are impossible by the (117) induction
   (`●-rn-never-NoRel`), and the merge's `nothing` case is
   impossible at a non-star-free row: some factor carries a star,
   `nrp-of-¬sf` turns it into a related pair, `nrp-●ˡ-pad`/
   `nrp-●ʳ-pad` lifts it into that leg's accumulated right, so
   that leg's record MUST be `inj₁` (its `inj₂` polarity would
   refute the constructed pair), and `+-goM-pub⊎` publishes the
   merge on an `inj₁` record of EITHER side. So `h` never holds
   at these nodes — the bare-`+` row case is closed for
   NON-STAR-FREE rows; star-free rows are `KnownM?-sf` territory
   (no `sfM` walk needed). TOOLCHAIN (measured): (a) the (98)
   sibling-with wall (`UnexpectedWithPatterns`) is avoided by
   putting the polarity splits `with ka | kb` BEFORE the
   star-position split, which is LAST — no sibling section ever
   follows a nested with; (b) with-refined variables must be
   NAMED and then used (`kb` vs the wildcard `w`, `ka` vs
   `inj₁ pL` — the with refines the merge in `em` but NOT in the
   application term); (c) `+-goM-pub⊎`'s first argument is the
   SUM record (`inj₂ nL`), not the `¬ NRP` proof component.
   INSTANCES: N9 (star in the right factor — the `s`-case) and
   N10 (a star in the right `+` leg — the `b`-case), restated as
   one call each; the pair-free witness is `RP-●¬` + `no-RP-$`.
   COST: 1 theorem (with-walk + pair-data contradiction), 3
   battery terms + 1 refutation.
   (123) THE CAPSTONE AT `+` ROOTS (`NoRel★ (+)`, bridge-induction
   `+` clause, `RowCover (+)`, `SumTests` §7 (123)): the pair-free
   shape data now REACHES `+` roots — `NoRel★ b (a₁ + a₂ ` l)` is
   the strict leg pair, the (117) bridge induction gains a real
   `+` clause, and `RowCover (+)` gains the legs branch beside
   `RelPos`. The `+` clause splits `sf?` of the ROW FIRST (its own
   first-line split — the only position where the engine's `sfM`
   fallback can be moved, see (b)) and then runs the (122) walk:
   star-free rows are closed by the exact search, non-star-free
   rows by the pair-data argument (`+-goM-pub⊎` + `nrp-of-¬sf`).
   `●-rn-never-sum-nsf` becomes a ONE-LINE wrapper of the extended
   induction (`¬sf` kept in the signature for the battery); the
   row claim at a `+` left with pair-free legs is `●-row★-core-sum`
   — both halves in one named lemma — and the capstone
   `●-row★-core-RowCover` accepts `inj₁ ( nr-a , nr-b )` at `+`
   roots. TOOLCHAIN (measured): (a) the (115) wall (A) FINAL
   FORM: `sfM-go r`/`●-min-★rn-go` do NOT reduce at VARIABLE
   regexes even with `sf : StarFree r` in the context — `sf?` is
   a decision procedure stuck on variables, and a `let`-equation
   or `refl` about the reduced value NEVER type-checks (five
   attempts measured); the ONLY working position for the star-free
   equation is `sfM-go-nothing`'s OWN parameter — its first-line
   `with sf? r` rewrites the parameter's type (exactly how
   `KnownM?-sf` composes `●-goM-sf`'s output); so every star-free
   refutation routes `●-goM-sf`/`●-goM-r0-sf` THROUGH
   `sfM-go-nothing` and never through `just≢nothing` at a new
   type; (b) at a `+` left the engine's own `rp?` fallback BUILDS
   the pair (`LeftU` of the min trees), so the `rl` bound by MY
   split is an opaque projection ≠ the refined occurrence in the
   with-abstraction — pass the RP witness as `_` and let
   unification read it from the with-refined `h`; (c) a helper
   whose head takes explicit `a b loc₂` must be called with them
   (`{s} {loc}` implicit-only looks identical but misapplies).
   INSTANCES: N8 (star-free row over a letter — the new exact-
   search branch) and N9/N10 (the (122) nodes) as ONE capstone
   call each, plus the bridge law at a `+` root as one direct
   induction call (`g123-h8`). The (118) honest gap "a tree
   carrying a BARE `+` factor" is closed for the pair-free-legs
   shape at EVERY row. COST: 4 lemmas + 1 wrapper, 5 battery
   terms, 1 battery call re-wrapped.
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
   `dec-Short?-known`, `dec-Iso?-known` all consume it), and
   `dec-Iso : ( r ) → Dec (Iso r)` extracts `dec-Iso?`'s answer
   at every input — the `nothing` branch absurd by the dispatch.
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
   The don't-know §7 (25)
  observed at the former `+-rowM` exception is CLOSED: the `+-ub` window at
  a PAIR of concatenation sides is decided from the sides' descent
  data (`desc-cls`/`win-cc`, Semilinear §8) and §7 (25) answers `0`
  — NO constructed shape declines at `KnownM?` any more; the
  declined-side exception is closed by the no-side theorem
  (`sfSide-bdd`/`noSide-zeroPair`/`noSide-zeroMin` — the §7 (26)
  pre-emption promoted to a proof). The strongest `●` shape probed
  against the row, a MIXED UNION UNDER a concatenation over a related
  star-free left, PUBLISHES at four taggings (§7 (28), `SumRow`);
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
   proof gap is the RELATED-left `●` row AT A STAR-CONTAINING NODE
   (`KnownM-known-sf`: the row is asked only where
   `sf? ( l ● s ` loc ) ≡ no ¬sf`, because `KnownM?-sf` settles every
   star-free regex)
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
  answered by the enumeration — NOW A THEOREM AT EVERY STAR-FREE REGEX
  (`KnownM?-sf`, §6 TOTALITY-M; read back at the §7 (29) row shape with
  its star replaced by letters) —, a derivation-free left by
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
  a right whose side has no computable description at all — which DOES
  still occur for regexes, and is witnessed: the `mon`-over-a-
  concatenation shape of `Semilinear` §9 item (ii) survives at
  `SumTests §7 (27)`'s `ns-star = ( ( ( a b )★ + c ) ● ( d e f ) )★ `
  (`ns-noside`), whose body has NO member at 1 (`ns-min3`), and at the
  description level in `Semilinear mc2-none`. The SECOND witness of that
  item — the star over ` ( ( b ● b + b ) + ( b ● b )★ ) ● ( b ● b ) `,
  §9 (ii)'s pinned `sd-⊕∪★` — had never been put into a node; §7 (45)
  does that, and the outcome is the one the theorem predicts: the side is
  `nothing` (`g45-side-is ≡ 132`, its body's side in hand), the regex
  still publishes a record at minimum `0` with the zero bit set
  (`g45-ns-rec-is ≡ 1`, `g45-ns-zrm-is ≡ 1`), and as a `●` right, a `●`
  left and a `+` branch it stalls nothing (`g45-stall-is ≡ 0`), answers
  `0` at all four nodes (`g45-nd-is ≡ 4369`) and is not a residual
  instance (`g45-resid-is ≡ 0`). NARROWED THIS INCREMENT: the
  former witness §7 (39)'s `g39-S3 = ( ( h ● ( ( a b c d ) ★
  + e f g i j ) ) )★ ` is DESCRIBED now — its body reaches 1 (the letter
  `h `), so `mon-cat-1` gives period 1 at head bound 0 (`g39-side-is`
  moved `2100 → 564`: code `8 → 2`), and the star-record lift reads it
  (`g39-spec` moved `18 → 54`). What the no-side case does when it DOES
  occur is unchanged and harmless AT THE ROW: `noSide-zeroMin` proves that
  a no-side regex WITH A KNOWN STATUS publishes its ZERO minimum, so the
  zero arm answers before the description is missed, and (39) measures the
  zero path at its S3 nodes (`g39-zrm-is ≡ 4`, bit 2 set, and
  `g39-stall-is` clear there);
   and a right whose MIXED-UNION side sits UNDER a concatenation,
   ` ((d●d)★ + eee) ● f `: the §6.3 union dispatch is keyed to the
   right BEING a `+` REGEX (`mix-union? ( s₁ + s₂ ` loc )`), so that
   arm is NOT reached there — read from the SIDE the descriptor already
   computes it would be. MEASURED NOW, §7 (44), at six nodes of that
   right shape with the star-free left the arm serves and a star left:
   `g44-mu-is ≡ 4` (`mix-union?` recognises the union as a TOP-LEVEL
   right and declines on the same one `●` deep — the blindness is the
   depth, not the union), `g44-pair-is ≡ 4` (the scan itself: DECLINES
   at the `●`-deep right, PUBLISHES at the top-level control, same left),
   and the gap costs nothing — `g44-rule-is ≡ 0`: at ALL SIX nodes the
   first record-level rule to publish is `●-dist`; the bridge publishes
   at each star-left node too (`g44-rn-is ≡ 7`); the residual
   conjunction is FALSE at every one (`g44-resid-is ≡ 0`); and all six
   publish at minimum `0` (`g44-stall-is ≡ 0`, `g44-nd-is ≡ 1118481`).
   That entry also records the control that was designed WRONG: the
   bounded twin ` ((d●d) + bbc) ● f ` carries NO ordered pair, and
   `g44-s2-pub`/`g44-s2-empty` pin the status as PUBLISHED-AND-EMPTY
   (`¬ NRP`) rather than a don't-know — ` d ● d ` has no ordered pair
   (irreflexivity), and the union's `choice-lr` pair puts the SHORTER
   tree first, which `NRP` refuses. THE FOUR TAGGINGS OF (28) are NOT the
   whole shape: §7 (39) builds one whose `+` branches have DISJOINT length sets
   — `g39-S1 = ( h ● ( ( a b c d ) ★ + ( e f g i j ) ) ) `, a side that
   IS computed and IS an `sdd-cat` (`g39-side-is`, code 4) with a
   POSITIVE record (`g39-rec-is ≡ 66052`, first field 3) — and at
   `g39-L1 ● g39-S1 ` and `g39-L2 ● g39-S1 ` NOTHING ANSWERED: the row's
   own predicate failed (`g39-cex` was `9`) and the oracle published
   nothing (`g39-stall` was `9`). `●-dist` covered the four control nodes
   of that battery (`g39-dist` was `54`) and was the ONE search that
   declined at the cat, so the missing arm was a cat case for the distance
   search. IT IS WRITTEN — `Semilinear §8 Dist?` lifts a pair that lives
   inside ONE component of a concatenation through a member of the other —
   and the same battery now answers the true minimum at all six nodes
   (`g39-cex-is ≡ 0`, `g39-stall-is ≡ 0`, `g39-dist-is ≡ 63`, `g39-nd-is`
   is `1` = minimum `0` everywhere). WHAT STAYS OPEN at such a right: a
   pair whose values sit in DIFFERENT components of the cat — and no
   two-sided lift applies to THIS right, because its first component is the
   single letter `h `: a bounded component has no pumpable member to move,
   which is exactly the hypothesis the two-sided arm of §9 needs. The
   descent datum of `desc-cls` still moves ONE value and never produces a
   pair, so `nothing` at a cat side is still a
   DON'T-KNOW; and the other searches, which read the cat no better than
   before (`g39-spec-is ≡ 18` reaches only the two bare-union nodes,
   `g39-pair-is ≡ 0` needs a star-free left). THE TWO-PERIOD ARM DOES
   GET REACHED, at another right: §7 (40)'s
   `g40-R1 = ( ( fgh )★ + bcd ) ● ( ( pq )★ + de ) ` has TWO pumpable
   components and the exact-distance rule publishes at its node and
   declines at the bounded-factor twin (`g40-dist-is ≡ 1`, with the four
   length-set search `g40-dc-is ≡ 101` pinning why) — but the row there
   answers through a ZERO arm (`g40-zrm-is ≡ 3`,
   `g40-nd-is ≡ ( 1 ∷ 1 ∷ [] )`), a shape-dependent fact that §9 of
   `Semilinear` now flags as the open question about WHICH leg answers.
   NARROWED BY §7 (41): that zero is not an artefact of (40)'s branch
   collisions. At ` ( ( a b c d )★ + x y ) ● ( p q r )★ ` both components
   are POSITIVE (`g41-crec-is ≡ 1027`, `g41-czrm-is ≡ 0`) and the cat
   still answers `0` (`g41-rec-is ≡ 769`); the record's own gap-0 pair
   splits the common multiple of 4 and 3 (`g41-zsp-is`: left halves `12`
   and `0`), which is the pair `Semilinear ⊕-amb` constructs. And the leg
   that puts it there, measured at that node, is the star-record spectrum
   lift — `g41-rul-is ≡ 2`, with the exact-distance leg declining there and
   the three legs silent at the twin (`g41-rul2-is ≡ 0`). The pair itself is
   now BUILT, not just measured: `Semilinear cross-NRP` makes it an `NRP`
   with `keyN ≡ zero` at a top-`+` left over a bare star. The row half was
   then MEASURED (§7 (42), (43)): four two-pump cats, zero-free components,
   gaps no component reaches alone, every cat publishing a KNOWN `0`
   — so at every shape the arm applies at, the zero arm applies too and is
   tried first, and no row is known where arm (b) decides. The LEG, though,
   does decide at one of them: `g42-rul1-is ≡ 3` at ` A₁ ● ( ( p q r )★ + t
   ) ` — `●-dist` reaches that record where at (41)'s cat it declined, using
   the two factors' own minimum pairs (arm (a)). Whether a
   zero is forced for EVERY pair of pumpable components stays open, as does
   the row-level mask measurement itself: at (41) the node-level masks
   exceed the build budget (past 7 min, 10 GB exhausted).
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
  `dec-Short?`/`dec-Long?`/`dec-Iso?`), TOTAL AT EVERY STAR-FREE REGEX
  WITH NO HYPOTHESIS (`dec-Short?-sf`, `dec-Long?-total`,
  `dec-Iso?-sf`, §6.5; read back at the star-free (29) node as §7 (30),
  where it publishes WITH a `yes` certificate), total everywhere under
  the ONE named row `●-Row★` (`dec-Iso?-known`), and TOTAL ON ITS LONG
  LEG AT EVERY REGEX WITH NO HYPOTHESIS AT ALL (`dec-Long?-total`, §6.5;
  §7 (31) reads the mechanism back: at six star-containing lefts the
  exact dual test DOES decline, and at every one of them the left factor
  itself answers YES for `LongPair` — the shape the decline needs IS
  that pair, so the clause is never REACHED at such a left),
  assembled
  from the IFF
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
  TOTAL `dec-Iso` stays blocked on ONE NAMED ROW, and on nothing
  else: §6.5 states it as a type (`●-Row★` — the RELATED-left `●`
  clause of the M-oracle at a node `sf?` MARKS STAR-CONTAINING, no
  star-free node being asked about since `KnownM?-sf` settles those)
  and BRIDGES it: `dec-Short?-known` (the short leg, whose only oracle
  gate is `sp-●-resid?`) and `dec-Iso?-known` (the headline under
  exactly that one). THE ROW ITSELF IS NOW PART THEOREM: its three
  record-level shapes — a ZERO minimum published by the LEFT, by the
  RIGHT, and a single-valued, pair-free right, i.e. everything the `●`
  clause tests before any scan rule — carry no hypothesis
  (`●-row★-0ˡ`/`●-row★-0ʳ`/`●-row★-flat`, each a with-tree over the
  same dispatch, with the shape's polarity pinned as a Boolean equation),
  and §7 (32) instances all three. What is left of the row is the shape
  NONE of those tests sees: both records publishing a POSITIVE minimum,
  the right multi-valued or pair-carrying. §7 (32) probes it at
  EIGHTEEN nodes (seven related lefts × eight star-containing rights,
  both records published) and the row does NOT fail once; the verdicts
  come from `●-dist` at ten nodes, from `●-goM-★` at six of those, and
  from the §6.3 pair-set scan at eight — and their union is EXACTLY the
  fourteen nodes where the row's premises hold (`r32-cover-is`; the other
  four have an UNRELATED left and belong to the `●-go` clause). So the
  open part of the row is one specific shape — an instance at which NONE
  of those rules AND NOT the re-association bridge fires (`●-row★-rn` is
  the fourth proved piece, and §7 (33) shows the bridge publishing at
  every one of fourteen nodes whose left is a `+` spine with a star in
  it, a shape no scan rule reads — (78)+(79) turn that bit into a
  theorem at EVERY left over a right whose record carries a gap-ZERO
  minimum, `●-rn-go-0`: the class is invariant under the bridge's own
  `+` descent and under its `●` step) — not a region where the machine
  declines: five batteries, one hundred and sixty-six nodes, no
  counterexample of the
  row's leftover shape — and §7 (34) measures the leftover directly as
  the single conjunction "`●-goM` declines AND the bridge declines"
  (`r34-resid?`), finding it false at all twenty nodes of a family of
  stars over `+` bodies. THE LONG LEG IS
  NOT A GATE: `dec-Long?-total`
  refutes `dec-Long? r ≡ nothing` for EVERY regex, with no row and no
  star-free proof. An earlier version of this file named a SECOND row
  for it (`LP-Row`: "the dual test never declines at a star-containing
  left") — §7 (31) REFUTES that row: six lefts where the test really
  does answer the DON'T-KNOW. What the probe found instead is that the
  decline is a WITNESS — the test declines exactly when the min-diff
  pair is the LONGER side, and a DNP pair of that shape IS a `LongPair`
  of the left (MinGap `residLP-●?-ok`), while the driver reads the
  residual only after the left has answered `no` for `LongPair`.
  AT A STAR-FREE REGEX NO ROW IS
  ASKED: `dec-Short?-sf`, `dec-Long?-total` and `dec-Iso?-sf` decide
  `Iso` there outright (§7 (30) reads that back at the (29) node, where
  the headline publishes WITH a YES certificate — `Iso` PROVED).
  The M-oracle gap itself is reduced (§6 TOTALITY-M, `KnownM-known-sf`)
  to the first of those rows: the RELATED-left `●` row at known children
  at a star-containing node (no star-free regex can decline:
  `KnownM?-sf`); the blanket
  `+` row is now a THEOREM (`+-row` — the `+-ub` window leaf total at
  every pair of published sides, and a declined-side child pre-empted
  on the zero arms by the no-side theorem — no constructed shape
  declines at `KnownM?` any more: the
  last pinned instance, §7 (25), answers `0` from the descent data
  `desc-cls`/`win-cc`, and the §7 (24) shape — a side the descriptor
  did not compute — is CLOSED too; and the strongest `●` shape probed
  against the row, §7 (28), publishes); the induction, the star row, the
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
  ARE complete at a star-free regex now — A THEOREM (`KnownM?-sf`):
  every `+`/`●` dispatch falls
  through to the exact enumeration, §7 `KnownM-sum₄?`,
  `KnownM-chain`, `dgap-chain-+`, `dgap-chain`), and the same in-test
  stall at a STAR-CONTAINING left — there the pair list is not
  enumerable, so there is no fit record to search — that stall is real,
  §7 (31) forces it six times, but it does not make the headline
  decline: a stall is only possible at a left that HAS a `LongPair`
  (MinGap `residLP-●?-ok`), and the driver reaches the residual only
  after the left has answered `no`. The list is not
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

