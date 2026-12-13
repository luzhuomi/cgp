# SumBattery: the measurement surface of the `SumDriver` engine

The definitions here are what the §7 battery (`cgp.robust.greedyposix.test.SumTests`),
the verdict probes (`cgp.robust.greedyposix.test.IsoDecProbe`) and the
`●`-row probe (`cgp.robust.greedyposix.SumRow`) reach in `SumDriver`
that the DECISION layer (`cgp.robust.greedyposix.Iso`) does NOT:
instance witnesses (the `0ˡ/0ʳ/flat` rows, the `●-goM-*` publishing
witnesses), battery readings (`KnownM?-★*`, the `ZeroGap-*`/`Dich*`
classes, `per?`/`Periodic`), the free-arm chain (`Row★-core-free`,
`●-min-★rn-*`) and the support lemmas only they consume. Moved
verbatim from `SumDriver` by (132); the audit log there records the
analysis. `open SumDriver` supplies the engine and the base
(`SumCompose` via its public re-export).

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.test.SumBattery where

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver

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

-- helper: the zero-minimum test AT THE `Maybe` LEVEL — the polarity of
--   the record the oracle ACTUALLY publishes for a regex, which is what
--   the `●` dispatch inspects.
-- Used by: ●-row★-0ˡ, ●-row★-0ʳ.
zm? : {r : RE} → Maybe ( KGap r ) → Bool
zm? (just k) = is-just (zeroMin? k)
zm? nothing  = false


¬t≡f : ( e : true ≡ false ) → ⊥
¬t≡f ()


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


zeroMin?-witness : ∀ { s : RE } ( ks : KGap s )
  → ( z : is-just (zeroMin? { s } ks) ≡ true ) → ZeroGap s
zeroMin?-witness {s} ks z with zeroMin? { s } ks
... | just w  = w
... | nothing = ⊥-elim (¬f≡t z)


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


-- THE CLASS: the right's window language has a period `p ≥ 1` with a
--   member `b` and all of `b + p · m` — `Semilinear Side-pmp`, the
--   datum the (63) construction consumes. Inhabiting it PROVES the
--   language unbounded, so it is disjoint from a bound by meaning
--   (`Periodic-¬bdd`). THE CLASS, NOT THE TEST, IS THE HYPOTHESIS of
--   the rule below: (82) adds the introduction rules that make it
--   available where `per?` cannot decide it.
-- Used by: per?-witness, ZeroGap-★per, Periodic-●ˡ,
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


gapped≤MaxLen : ∀ { l s : RE } { jl : ℕ } → ( p : Pair₂ l s )
  → ( m₁ : MaxLen l jl ) → gapped p Nat.≤ jl
gapped≤MaxLen {l} {s} ( u , ( v , _ ) ) m₁
  = ≤-trans (m∸n≤m (lenU {l} u) (lenU {s} v)) (len-MaxLen m₁ u)


ZeroGap→Dich : ∀ { m : RE } ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( zq : Σ[ q ∈ NRP s ] ( keyN { s } q ≡ zero ) )
  → Dich m nε loc₂ loc s ks
ZeroGap→Dich {m} nε loc₂ loc s (inj₁ p) zq hl eq z₀
    = Maybe-polarity (zeroMin?-yes {r = s} p zq) z₀
ZeroGap→Dich {m} nε loc₂ loc s (inj₂ ¬nrp) ( q , eq ) hl eq₂ z₀
    = ⊥-elim (¬nrp q)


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

```
