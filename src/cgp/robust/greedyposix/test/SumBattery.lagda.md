# SumBattery: the measurement surface of the `SumDriver` engine

The definitions here are what the §7 battery (`cgp.robust.greedyposix.test.SumTests`),
the verdict probes (`cgp.robust.greedyposix.test.IsoDecProbe`) and the
`●`-row probe below reach in `SumDriver`
that the DECISION layer (`cgp.robust.greedyposix.IsoCheck`) does NOT:
instance witnesses (the `0ˡ/0ʳ/flat` rows, the `●-goM-*` publishing
witnesses), battery readings (`KnownM-go-★*`, the `ZeroGap-*`/`Dich*`
classes, `per-go`/`Periodic`), the free-arm chain (`Row★-core-free`,
`●-min-★rn-*`) and the support lemmas only they consume. Moved
verbatim from `SumDriver` by (132); the audit log there records the
analysis. `open SumDriver` supplies the combined composition and engine API.

```agda
{-# OPTIONS --rewriting #-}

module cgp.robust.greedyposix.test.SumBattery where

import cgp.robust.greedyposix.SumDriver as SumDriver
open SumDriver

import cgp.RE as RE
open RE using ( $_`_; RE; _*_`_; _+_`_; _●_`_; ε; ε∉; ε∉$; ε∉_+_; ε∉fst; ε∉snd )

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
open StarBound using ( MaxLen; MinLen; NormLong; NormShort; Unbounded
        ; anyTree; b2b; bigTree; bounds; flat-LeftU-len; flat-PairU-len
        ; flat-RightU-len; inv-★-der; len-ListU; len-MaxLen; len-MinLen; len-replicate
        ; len≥1; long-★-normalize; mb2; minTree; nε-b2b; nε-mb2
        ; short-★-normalize; star-b2b; star-●-b1; star-★-mb2; tree-≟; wlen )

import cgp.robust.greedyposix.Nrp as Nrp
open Nrp using (NRP; sp-★-←nrp)

import cgp.robust.greedyposix.Dnp as Dnp
open Dnp using (DNP; dnp-★; lp-★-←dnp)

import cgp.robust.greedyposix.StarFreeDecide as StarFreeDecide
open StarFreeDecide using ( StarFree; sf? ; is-yes?
        ; case-ᵍ-LL; case-ᵍ-RR; case-ᵍ-Pair
        ; sf-ε; sf-$; sf-+; sf-● )

import cgp.robust.greedyposix.Descend as Descend
open Descend
  using ( nrp-+ˡ; nrp-+ʳ; der-+LL; der-+RR; no-ᵍ-+RL; rp?; RP; dnp-go; nrp-go
        ; dnp-+; dnp-●-go; dnp-★-go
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
open MinGap using ( DGP; MGP; SR; Uniq; Xl; allPairs; allPairs∈; allTrees; allTrees∈; b2b★
        ; dgap-●-pad-self; dgap-●-pad²; dgapP; dgp-●ʳ; dgp-●ˡ-flat0; dgp-●ˡ-uniq
        ; dgp-●ˡ-uniq-no; dgpSR; dgpSF?; dgpZ-go; dnp-●ʳ-pad-self; dnp-●ˡ-pad
        ; dnp-●ˡ-pad²
        ; flatVal; flatVal-go; found; from-yes; gap-●-pad; gap-●ˡ-fit; gapP; inv-DNP-●
        ; inv-NRP-●
        ; inv-NRP-●ˡ-flat; inv-NRP-●ˢ; is-no; is-yes; lb-DNP-●; lb-DNP-●-pairR; mgp-●ʳ
        ; mgp-●ˡ-flat; mgpSF?; mgpSR; mgpZ-go; mgp★; none; nrp-●ʳ-pad; nrp-●ˡ-fit
        ; nrp-●ˡ-pad
        ; resid-●?; residLP-fit?; residLP-●-go; residLP-●-go-ok; srch; uniq-$; uniq-ε
        ; uniq-●; uniq?; ¬dnp; ¬nrp; ∈l-map; ∈l-ʳ; ∈l-ˡ; ∸-ext; ★-der-diff
        ; ★-min-bound )

import cgp.robust.greedyposix.WindowDecide as WindowDecide
open WindowDecide using ( MinD; Pair₂; SRl; Window; dec-×; found; gapped; minDiff⊎-lb?
        ; minDiff⊎-rb?; minDiff⊎?; none; pair-of-win; srch-list; sr→dec; win-of-pair
        ; win-↑ⁿ )

import cgp.robust.greedyposix.LenSearch as LenSearch
open LenSearch using ( _∈l_; at-dec; lenU; upto; ∈-upto; ∈l-upto≤ )

import cgp.robust.greedyposix.Semilinear as Semilinear
open Semilinear using ( +ʳ; +ˡ; >; AllP; AllP-repl; Cat-Meet; Closed; Ctx; Dist-go; SL
        ; Sem; Sem-dec; Sem-side; Side; Side-bdd; Side-pmp; Tot; Tot-repl; Tot-unique
        ; Tot-wlen; WindowSide-go; _∪_; _⊕_; addP≡*; cat-zero-pmp-go; cons; dist-ge
        ; dist-iter; dist-ub; d≤p*d; exact-∀; fail; handle-go; head-bdd; idy; lb-minVal
        ; lenSL; len∈; lift; meet-cat-pair; meet-pmp; minDiff-ub-go; minDiff-ub-go-just
        ; minVal; mix-zero; mix-zero-key; mon; nil; ok; pair₂-ub; posVal
        ; posVal-lenSL-known; pt; pump-pair; realize; realize-Tot; repl; sdd-bdd
        ; sdd-cat; sdd-pmp; sdd-sum; side-form?; suc-*-≡; zero-MGP; ¬1≤0; ∪-liftʳ
        ; ∪-liftˡ; ⊕-liftʳ; ⊕-liftˡ; ●ʳ; ●ˡ; ★-forest; []; _∷_ )

import Data.Bool as Bool
open Bool using (Bool; true; false)

import Data.List as List
open List using ( List; []; _++_; _∷_; length; map )

import Data.Maybe as Maybe
open Maybe using (Maybe; just; nothing; is-just)

import Data.Char as Char
open Char using (Char)

import Data.Nat as Nat
open Nat using ( _*_; _+_; _<_; _∸_; _≤_; _⊔_; suc; s≤s; zero; z≤n; ℕ )

import Data.Nat.Properties as NatProperties
open NatProperties using ( *-comm; *-distribˡ-+; *-mono-≤; *-monoʳ-≤; *-monoˡ-≤; *-suc
        ; *-zeroʳ; +-assoc; +-cancelʳ-<; +-cancelʳ-≤; +-cancelˡ-<; +-cancelˡ-≡
        ; +-cancelˡ-≤; +-comm; +-identityʳ; +-mono-<-≤; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤
        ; +-suc; +-∸-assoc; <-irrefl; <-trans; <-≤-trans; <⇒≤; [m+n]∸[m+o]≡n∸o; _<?_
        ; _≟_; _≤?_; m+[n∸m]≡n; m+n∸m≡n; m+n∸n≡m; m+n≤o⇒m≤o; m<m+n; m∸n+n≡m; m∸n≡0⇒m≤n
        ; m∸n≤m; m≤m+n; m≤m⊔n; m≤n+m; m≤n+m∸n; m≤n⇒m∸n≡0; m≤n⇒m≤1+n; m≤n⇒m≤n+o; m≤n⊔m
        ; n∸n≡0; n≤1+n; ∸-+-assoc; ∸-mono; ∸-monoʳ-≤; ∸-monoˡ-<; ∸-monoˡ-≤; ≤-<-trans
        ; ≤-antisym; ≤-pred; ≤-refl; ≤-trans; ≰⇒>; ⊔-lub; ⊔-mono-≤ )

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
zm? (just k) = is-just (zeroMin-go k)
zm? nothing  = false


¬t≡f : ( e : true ≡ false ) → ⊥
¬t≡f ()


-- THE ROW AT A LEFT PUBLISHING A ZERO MINIMUM.
●-row★-0ˡ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM-go l) ≡ true )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-0ˡ {l} {s} {loc} hl hs z e with rp? l | KnownM-go l | KnownM-go s
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | nothing = hs refl
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | nothing | _ = hl refl
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      with zeroMin-go (inj₁ qL)
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      | just q  = just≢nothing e
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | _
      | nothing = ¬f≡t z
●-row★-0ˡ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | _ = ¬f≡t z

-- THE ROW AT A RIGHT PUBLISHING A ZERO MINIMUM.
●-row★-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM-go s) ≡ true )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-0ʳ {l} {s} {loc} hl hs z e with rp? l | KnownM-go l | KnownM-go s
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | nothing = hs refl
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | nothing | _ = hl refl
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | _ | just (inj₂ ¬nR) = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      with zeroMin-go (inj₁ qL)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | just qL₀ = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing with rp? s | flatVal-go s
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | just ( n , fv ) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing with zeroMin-go (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | no ¬rs | nothing | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ with zeroMin-go (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₁ qL) | just (inj₁ qR)
      | nothing | yes rpW | _ | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      with rp? s | flatVal-go s
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | just ( n , fv ) = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing with zeroMin-go (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | no ¬rs | nothing | nothing = ¬f≡t z
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ with zeroMin-go (inj₁ qR)
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ | just q  = just≢nothing e
●-row★-0ʳ {l} {s} {loc} hl hs z e | yes rp | just (inj₂ ¬nL) | just (inj₁ qR)
      | yes rpW | _ | nothing = ¬f≡t z

-- THE ROW AT A SINGLE-VALUED, PAIR-FREE RIGHT.
●-row★-flat : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( fv : is-just (flatVal-go s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e
    with rp? l | KnownM-go l | KnownM-go s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | just (inj₁ _) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | no ¬rl | _ | just (inj₂ _) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | nothing | _ = hl refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | nothing = hs refl
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      with zeroMin-go (inj₁ qL)
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | just q  = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing with rp? s | flatVal-go s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | yes rpW | _              = ¬t≡f ¬rs
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | nothing        = ¬f≡t fv
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      with rp? s | flatVal-go s
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | yes rpW | _                = ¬t≡f ¬rs
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | nothing          = ¬f≡t fv
●-row★-flat {l} {s} {loc} hl hs fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
-- THE ROW WHERE THE RE-ASSOCIATION BRIDGE PUBLISHES. `KnownM-go`'s `●`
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
-- Used by: SumTests §7 (33)/(34) (`r33-Trn`, `r34-Trn`).
-- Cited by: the SumDriver §8 audit (the shape the open row still has).
●-row★-rn : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( rn : is-just (●-min-★rn-go {s} {loc} l (KnownM-go s)) ≡ true )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-rn {l} {s} {loc} hl hs rn e with rp? l | KnownM-go l | KnownM-go s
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
--   `zeroMin-go (KnownM-go l)` is the only form that closes the excluded
--   arm. A `with (zeroMin-go kl)` over a VARIABLE `kl` is STUCK — Agda
--   abstracts the scrutinee rather than reducing it — so the test cannot
--   be run inside the proof; it has to be pinned at the call site, as in
--   `●-row★-0ˡ`/`●-row★-0ʳ`. Note also that NO hypothesis about the
--   RIGHT is needed: the arm fires before the right factor is read.
-- Used by: §7 (35) of `SumTests` (`r35-T0ˡ`, `r35-T0ˡ-nd`).
-- Cited by: the SumDriver §8 audit (the chain, a theorem at its first link).
●-goM-0ˡ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM-go l) ≡ true )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp ≡ nothing ) → ⊥
●-goM-0ˡ {l} {s} {loc} hl z rp e with rp? l | KnownM-go l
●-goM-0ˡ {l} {s} {loc} hl z rp e | no ¬rp′ | _ = ¬rp′ rp
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | nothing = hl refl
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₂ ¬nL) = ¬f≡t z
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL)
      with zeroMin-go (inj₁ qL)
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL) | just qL₀
      = just≢nothing e
●-goM-0ˡ {l} {s} {loc} hl z rp e | yes rp′ | just (inj₁ qL) | nothing
      = ¬f≡t z



-- helper: the zero arm of `●-goM-r0`, isolated. The hypothesis is an
--   equation about `zeroMin-go ks` itself — see the note above for why
--   that shape, and no other, is what makes the arm reduce.
-- Used by: ●-goM-0ʳ.
goM-r0-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( kl : Maybe ( KGap l ) ) → ( ks : KGap s ) → ( p : RP l )
  → ( e : ●-goM-r0 {l} {s} {loc} kl (just ks) p ≡ nothing )
  → ( z : is-just (zeroMin-go ks) ≡ true ) → ⊥
goM-r0-0ʳ {l} {s} {loc} kl ks p e z with zeroMin-go ks
goM-r0-0ʳ {l} {s} {loc} kl ks p e z | just q₀ = just≢nothing e
goM-r0-0ʳ {l} {s} {loc} kl ks p e z | nothing = ¬f≡t z

-- THE SECOND LINK IS ALSO A THEOREM: a zero minimum of the RIGHT factor
--   makes `●-goM` publish — past the left's zero arm, past the
--   single-valued-right lift `●-goM-flat`, into `●-goM-r0`, whose FIRST
--   action is the zero test. This is the engine-level strengthening of
--   `●-row★-0ʳ` (which concludes about the oracle).
--
--   The shape that makes it go through — and the whole difficulty — is
--   WHERE the hypothesis is pinned: an equation about `zeroMin-go` applied
--   DIRECTLY to the record (`goM-r0-0ʳ`) lets the `with` refine both the
--   hypothesis and the goal, because the goal's normal form is stuck
--   exactly at the `with (zeroMin-go ks)` of `●-goM-r0`, so that subterm
--   is present to be abstracted. Pinning it through `zm?` at the `Maybe`
--   level does NOT: there the scrutinee is hidden inside another
--   definition and the abstraction never fires.
-- Used by: §7 (35) of `SumTests`.
-- Cited by: the SumDriver §8 audit (the chain, its second link).
●-goM-0ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp ≡ nothing )
  → ( z : zm? (KnownM-go s) ≡ true ) → ⊥
●-goM-0ʳ {l} {s} {loc} hl hs rp e z
    with KnownM-go l | KnownM-go s
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | nothing | _ = hl refl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | nothing = hs refl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′
      with zeroMin-go kl
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-0ʳ {l} {s} {loc} hl hs rp e z | just kl | just ks′ | nothing
      with rp? s | flatVal-go s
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
-- Used by: §7 (35) of `SumTests`.
-- Cited by: the SumDriver §8 audit (the chain, its third link).
●-goM-dist : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp ≡ nothing )
  → ( d : is-just (●-dist {l} {s} {loc} (KnownM-go l) rp) ≡ true ) → ⊥
●-goM-dist {l} {s} {loc} hl hs rp e d
    with KnownM-go l | KnownM-go s
●-goM-dist {l} {s} {loc} hl hs rp e d | nothing | _ = hl refl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | nothing = hs refl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′
      with zeroMin-go kl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      with rp? s | flatVal-go s
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
●-goM-dist {l} {s} {loc} hl hs rp e d | just kl | just ks′ | nothing
      | no ¬rs | nothing with zeroMin-go ks′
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
      | yes rpS | _ with zeroMin-go ks′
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
-- Used by: §7 (35) of `SumTests`.
-- Cited by: the SumDriver §8 audit (the chain, its third link, whole).
●-goM-block : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp ≡ nothing )
  → ( j : is-just (●-goM-d {l} {s} {loc} (KnownM-go l) rp) ≡ true ) → ⊥
●-goM-block {l} {s} {loc} hl hs rp e j
    with KnownM-go l | KnownM-go s
●-goM-block {l} {s} {loc} hl hs rp e j | nothing | _ = hl refl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | nothing = hs refl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′
      with zeroMin-go kl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      with rp? s | flatVal-go s
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) with kl
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₁ q = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | just ( n , fv ) | inj₂ ¬ns = just≢nothing e
●-goM-block {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      | no ¬rs | nothing with zeroMin-go ks′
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
      | yes rpS | _ with zeroMin-go ks′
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
    with zeroMin-go ks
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
--   (Semilinear §8 `Dist-go`) — and the same battery now measures
--   `g39-cex-is ≡ 0`, `g39-stall-is ≡ 0`, `g39-dist-is ≡ 63`. THE
--   CONVERSE IS STILL OPEN: no counterexample is known. A pair that pumps
--   BOTH components of a cat is now built when each side offers a pumpable
--   member and the gap is `p₁ · k + p₂ · l` (Semilinear §9, `coins-go`);
--   other gaps at a cat are still out of reach of the search — including
--   every shape whose component has nothing to pump, which is what (39)'s
--   right is: its first component is the single letter `h `.
-- Used by: SumTests §7 (35)/(39).
-- Cited by: the SumDriver §8 audit (the chain, soundness complete,
--   converse open — its one counterexample closed by the arm).
●-goM-r0-publish : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( rp : RP l )
  → ( e : ●-goM {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp ≡ nothing )
  → ( j : is-just (●-goM-r0 {l} {s} {loc} (KnownM-go l) (KnownM-go s) rp)
          ≡ true ) → ⊥
●-goM-r0-publish {l} {s} {loc} hl hs rp e j
    with KnownM-go l | KnownM-go s
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | nothing | _ = hl refl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | nothing = hs refl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′
      with zeroMin-go kl
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | just qL₀
      = just≢nothing e
●-goM-r0-publish {l} {s} {loc} hl hs rp e j | just kl | just ks′ | nothing
      with rp? s | flatVal-go s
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


zeroMin-go-witness : ∀ { s : RE } ( ks : KGap s )
  → ( z : is-just (zeroMin-go { s } ks) ≡ true ) → ZeroGap s
zeroMin-go-witness {s} ks z with zeroMin-go { s } ks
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
  ( z : is-just (zeroMin-go { s } ks) ≡ true )
  → ( l : RE ) → ( r : KGap ( l ● s ` loc ) )
  → ( e : ●-min-★rn-go {s} {loc} l (just ks) ≡ just r )
  → is-just (zeroMin-go { ( l ● s ` loc ) } r) ≡ true

●-rn-go-0-closure : Closure-0
●-rn-go-0-closure {s} {loc} ks z l (inj₁ p) e
    = zeroMin-go-yes p (ZeroGap-●ʳ (zeroMin-go-witness ks z))
●-rn-go-0-closure {s} {loc} ks z l (inj₂ ¬nrp) e
    = ⊥-elim (¬nrp (proj₁ (ZeroGap-●ʳ (zeroMin-go-witness ks z))))

-- THE CLASS THEOREM: at a gap-zero right record the bridge does not
--   decline, at ANY left. Case by case on the left's shape, in the
--   order `●-min-★rn-go` itself dispatches (the unreachable `rp?` arms
--   of a STAR and a `+` are closed by the very pair `rp?` builds).
●-rn-go-0 : ∀ { s : RE } { loc : ℕ } ( ks : KGap s )
  ( z : is-just (zeroMin-go { s } ks) ≡ true )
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
--   right factor's own record; `KnownM-go l` is never asked about, and
--   the left's shape is not either.
●-row★-rn-0 : ∀ { l s : RE } { loc : ℕ }
  → ( z : zm? (KnownM-go s) ≡ true )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-rn-0 {l} {s} {loc} z e with rp? l | KnownM-go l | KnownM-go s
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
--   FIRST arm: when `rp? l` answers `no`, `KnownM-go` (SumCompose §6)
--   evaluates the node as `●-go ¬rl (KnownM-go s)`, and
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
  → ( p : is-just (KnownM-go s) ≡ true )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-¬rp {l} {s} {loc} ¬rl p e
    with rp? l | KnownM-go l | KnownM-go s
...   | no ¬rl₂ | _  | just k = ●-go-≢nothing ¬rl₂ k e
...   | no ¬rl₂ | _  | nothing = ⊥-elim (¬f≡t p)
...   | yes rp  | _  | _ = ⊥-elim (¬rl rp)


-- THE TEST'S WITNESS. `flatVal-go` is a recursion over the SYNTAX: no
--   clause for `*`, and the `+`/`●` clauses require BOTH parts to pass.
--   So a positive answer is a star-free regex — this is the FLAT CASE OF
--   THE STAR-FREE TOTALITY, and it needs no rule of the oracle. The
--   recursion hands the inner polarities over as EQUATIONS (`with … in e`
--   then `cong is-just`), because a with-pattern rewrites the scrutinee
--   only in types that already mention it, NOT in a goal created later by
--   elaborating a recursive call.
-- Used by: flat?-known.
flat?-sf : ∀ { s : RE } ( z : is-just (flatVal-go s) ≡ true ) → StarFree s
flat?-sf {ε} z = sf-ε
flat?-sf { $ c ` loc } z = sf-$
flat?-sf { m * nε ` loc } z with flatVal-go ( m * nε ` loc )
...   | nothing = ⊥-elim (¬f≡t z)
...   | just _  = ⊥-elim (¬f≡t z)
flat?-sf { l + s ` loc } z with flatVal-go l in e₁
...   | nothing = ⊥-elim (¬f≡t z)
...   | just ( n₁ , fl ) with flatVal-go s in e₂
...     | nothing = ⊥-elim (¬f≡t z)
...     | just ( n₂ , fs )
        = sf-+ (flat?-sf (cong is-just e₁)) (flat?-sf (cong is-just e₂))
flat?-sf { l ● s ` loc } z with flatVal-go l in e₁
...   | nothing = ⊥-elim (¬f≡t z)
...   | just ( n₁ , fl ) with flatVal-go s in e₂
...     | nothing = ⊥-elim (¬f≡t z)
...     | just ( n₂ , fs )
        = sf-● (flat?-sf (cong is-just e₁)) (flat?-sf (cong is-just e₂))

-- The corollary: a single-valued right ALWAYS gets a verdict. This is
--   what makes `hs` in `●-row★-flat` redundant.
-- Used by: ●-row★-flat-0.
flat?-known : ∀ { s : RE } ( z : is-just (flatVal-go s) ≡ true )
  → ( e : KnownM-go s ≡ nothing ) → ⊥
flat?-known {s} z e = KnownM-go-sf s (flat?-sf z) e

-- THE ROW AT THIS CLASS, RIGHT-SIDE HYPOTHESIS FREE. The case tree is
--   `●-row★-flat`'s, unchanged: the arms that used `hs` now use
--   `flat?-known`, i.e. the class test itself. `hl` stays — see the
--   note above for why the bridge cannot take it here.
-- Used by: §7 (80) of `SumTests`.
●-row★-flat-0 : ∀ { l s : RE } { loc : ℕ }
  → ( hl : ( KnownM-go l ≡ nothing ) → ⊥ )
  → ( fv : is-just (flatVal-go s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false )
  → ( e : KnownM-go ( l ● s ` loc ) ≡ nothing ) → ⊥
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e
    with rp? l | KnownM-go l | KnownM-go s in e₃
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
      with zeroMin-go (inj₁ qL)
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | just q  = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing with rp? s | flatVal-go s
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | yes rpW | _              = ¬t≡f ¬rs
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | nothing        = ¬f≡t fv
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₁ qL) | just ks
      | nothing | no ¬rsW | just ( n , fv₁ ) = just≢nothing e
●-row★-flat-0 {l} {s} {loc} hl fv ¬rs e | yes rp | just (inj₂ ¬nL) | just ks
      with rp? s | flatVal-go s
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
flat?-¬zm : ∀ { s : RE } ( fv : is-just (flatVal-go s) ≡ true )
  → ( ¬rs : is-yes? (rp? s) ≡ false ) → zm? (KnownM-go s) ≡ false
flat?-¬zm {s} fv ¬rs with rp? s | KnownM-go s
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
--   available where `per-go` cannot decide it.
-- Used by: per-go-witness, ZeroGap-★per, Periodic-●ˡ,
--   Periodic-¬bdd, Periodic-★.
Periodic : RE → Set
Periodic s = Side-pmp (lenSL s)

-- THE TEST: the two calls the search rule `●-min-★meet-go` reads, in
--   one package. `nothing` means the engine cannot see a period — at a
--   BOUNDED side (`side-form?` answers `inj₂`) it deliberately declines
--   and (62)/(69) decide there.
-- Used by: per-go-witness; §7 (81) of `SumTests`.
per-go : ( s : RE ) → Maybe (Periodic s)
per-go s with Sem-side (lenSL s)
... | nothing    = nothing
... | just sd with side-form? sd
...   | inj₁ D   = just D
...   | inj₂ _   = nothing

-- the test ⟶ the class. Splitting a value BOUND IN THE HYPOTHESIS is
--   what makes this statable: `z` mentions the call, so its type is
--   rewritten. A Bool copy of the test would not be (the (80) lesson).
--   MEASURED LIMIT: the with-abstraction makes the ARGUMENT's expected
--   type the with-APPLICATION `is-just (per-go s | Sem-side …)`, and a
--   defined call does not unify with it, so an instance has to PIN the
--   right (`per-go-witness {s = r32-d2★} …`) — see §7 (81).
-- Used by: ZeroGap-★per instances in §7 (81).
per-go-witness : ∀ { s : RE } ( z : is-just (per-go s) ≡ true ) → Periodic s
per-go-witness {s} z with per-go s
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
  → ( e : KnownM-go r ≡ just (inj₁ p) ) → zm? (KnownM-go r) ≡ true
zm?-class {r} {p} z e rewrite e = zeroMin-go-yes p z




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
--   right passes `per-go` and that the two classes never meet; this is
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
--   `Sem-side` declines, so it reaches the §9 rights `per-go` cannot see.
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
--   `zeroMin-go-no` at the engine's own verdict). So "the class at a `●`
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
--   no zero pair exists (`zeroMin-go-witness` and `zeroMin-go-yes` are the
--   two directions; the `inj₂` verdict has no pair at all). So the
--   engine's bit and the class agree in BOTH polarities — (80)'s
--   `flat?-¬zm` and (79)'s `zm?-class` were only half of it.
-- Used by: §7 (83) of `SumTests`.
zeroMin-go-no : ∀ { r : RE } ( ks : KGap r )
  → ( z : is-just (zeroMin-go { r } ks) ≡ false ) → ¬ ZeroGap r
zeroMin-go-no {r} (inj₁ p) z ( q , eq )
  = ¬f≡t (trans (sym z) (zeroMin-go-yes p ( q , eq )))
zeroMin-go-no {r} (inj₂ ¬nrp) z ( q , eq ) = ¬nrp q

zeroMin-go-no-2 : ∀ { r : RE } ( ks : KGap r ) → ¬ ZeroGap r
  → is-just (zeroMin-go { r } ks) ≡ false
zeroMin-go-no-2 {r} (inj₁ p) ¬zg with keyN { r } (proj₁ p) ≤? zero
... | yes p₀ = ⊥-elim (¬zg ( proj₁ p , ≤-antisym p₀ z≤n ))
... | no ¬p₀ = refl
zeroMin-go-no-2 {r} (inj₂ ¬nrp) ¬zg = refl

-- and at the record as the engine hands it out (`Maybe` level), which
--   is the form the row's corollaries consume.
zm?-no : ∀ { r : RE } ( kr : Maybe ( KGap r ) ) → ¬ ZeroGap r
  → zm? kr ≡ false
zm?-no nothing  ¬zg = refl
zm?-no (just k) ¬zg = zeroMin-go-no-2 k ¬zg




-- THE RESIDUAL LOCALIZED: WHERE THE LEFT'S RECORD CAN MATTER (this
--   increment). Reading the chain the residual talks about, the left's
--   record `kl` reaches the computation through EXACTLY THREE PLACES:
--   * `●-goM`'s FIRST arm, `zeroMin-go kl` → `mgp-●-0` (a zero minimum of
--     the left settles the node through `seq₁`);
--   * `●-goM-r`'s exact lift `●-goM-flat`, reached when the right is
--     PAIR-FREE and SINGLE-VALUED (`rp? s ≡ no`, `flatVal-go s ≡ just`):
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
--   * `●-goM`'s FIRST arm, `zeroMin-go kl` → `mgp-●-0` (a zero minimum of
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
--   whose minimum sits at LONG-GAP ZERO (`zeroMin-go ks`, a test) is
--   settled there, bridge and all, AT EVERY LEFT (`●-rn-go-0`,
--   `●-row★-rn-0`): the class is invariant under the bridge's `+`
--   descent (both calls read the same `s`) and under its `●` step,
--   where the right factor is a record the engine PRODUCES — that step
--   goes through the semantic form (`ZeroGap`, `ZeroGap-●ʳ`,
--   `zeroMin-go-yes`, `●-rn-go-0-closure`). So what `Row★-core-free`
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
--   right-side content is the TEST alone (`flatVal-go s ≡ just`, `rp? s ≡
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
--   period with a member (`Periodic`, decided by `per-go` — the very pair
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
--   when no zero pair exists (`zeroMin-go-no`). So at a pair-free left
--   such a node is PROVABLY outside the class, the engine test there is
--   provably false, and §7 (83)'s table computes it: at one letter left
--   the node's test reproduces the right's own class bit (0 for the
--   kind-(iii) and thin rights, 1 for every class right INCLUDING the
--   (82) no-side star). The open cell is therefore NOT "a stronger
--   zero-pair construction is missing": no such construction reaches
--   those nodes. What is open is a PUBLICATION question — which rule
--   publishes a record at a node whose language has no gap-zero pair.
--   (82) REMOVES THE QUALIFICATION ON THE RIGHT. `per-go` is a PARTIAL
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
--   declines, `KnownM-go` (§6) evaluates the node as `●-go ¬rl (KnownM-go s)`,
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
--   (`zeroMin-go-no` at each), all three regexes star-free, so no star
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
--   answers - `zeroMin-go` says `nothing` at the right and at what the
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
--   pair and sits at gap 0 (the `lift-swap` pair `mgpZ-go` publishes),
--   so the record's OWN zero test is YES (`zeroMin-go-min`) and the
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
--   whole family ` (m ★) ● s ` with a body ORDER pair, `KnownM-go`
--   NEVER declines (`KnownM-go-★rel`) — no hypothesis on the right,
--   not its record, not its decidability. The proof mirrors the
--   oracle's `●` clause one with-level at a time (the reduce
--   pattern, and its documented mechanism: unfolding a clause EXPOSES
--   the next scrutinee — past the published left record the goal
--   shows `●-goM`'s own zero test, whose `nothing` polarity is
--   refuted standalone by `zeroMin-go≢no-★rel` and whose `just`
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
--   shapes. NO LAW COVERS these lefts — `KnownM-go-★rel` and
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
  → ( g₀ : zeroMin-go {s} ks ≡ nothing )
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
    with zeroMin-go {s} ks in z₀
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
  → zeroMin-go {s} ks ≡ just ( q , eq )
  → is-just (●-min-★rn-go {s} {loc} ( m * nε ` loc₂ ) (just ks))
    ≡ true
●-min-★rn★-zero {s} m nε loc₂ loc ks q eq h with zeroMin-go {s} ks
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
●-min-★rn★-block {s} m nε loc₂ loc ks k h with zeroMin-go {s} ks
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
  → ( h : zeroMin-go { l } kl ≡ just ( q , eq ) )
  → is-just (+-goM { l } { s } { loc } (just kl) (just ks)) ≡ true
+-goM-zˡ {l} {s} {loc} kl ks q eq h
    with at-dec l zero | at-dec s zero | zeroMin-go { l } kl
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
--   machine measurement) feeds this. Used by: SumTests §7 (88).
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
--   from `mgp-●ʳ`. Used by: ●-min-★rn-go-¬rp-pub, SumTests §7 (86).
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
--   record data the law produces for them (SumTests §7 (75)). Used by:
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
--   with a related leg. Used by: SumTests §7 (86).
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
-- Used by: KnownM-go-★rel.
zeroMin-go≢no-★rel : ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m ) → ( kl : KGap ( m * nε ` loc₂ ) )
  → ( z : zeroMin-go { r = ( m * nε ` loc₂ ) } kl ≡ nothing ) → ⊥
zeroMin-go≢no-★rel m nε loc₂ rp (inj₂ ¬nl) z
    = ⊥-elim (¬nl ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , ( GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]})
                , z≤n ) ) ))
zeroMin-go≢no-★rel m nε loc₂ rp (inj₁ q) z
    with star-zeroPair-RP {m} {nε} {loc₂} rp
... | ( qz , z0 )
      = ⊥-elim (¬f≡t (subst (λ w → is-just w ≡ true) z
                 (zeroMin-go-min q qz z0)))

-- THE ORACLE IS TOTAL AT THE STAR FAMILY (§7 (91)): at a node whose
--   left is a star over a body carrying an ORDER pair, `KnownM-go`
--   NEVER declines — NO hypothesis on the right, not its record, not
--   its decidability. The proof mirrors `KnownM-go`'s `●` clause one
--   with-level at a time (the `●-row★-reduce` pattern): the `no` arm
--   of `rp?` at the star is absurd against the structural pair; a
--   declining LEFT record is absurd against `★-knownM`; and past the
--   published left record the goal EXPOSES `●-goM`'s own first
--   scrutinee (`zeroMin-go kL`), whose `nothing` polarity is refuted
--   by `zeroMin-go≢no-★rel` and whose `just` polarity publishes the
--   clause outright. The clause's BRIDGE arm — the (89) decline — is
--   never REACHED: the star-with-related-body family is OFF the
--   row's open list entirely.
KnownM-go-★rel : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( rp : RP m )
  → ( e : KnownM-go ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
    with rp? ( m * nε ` loc₂ ) | KnownM-go ( m * nε ` loc₂ ) in q | KnownM-go s
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
  | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε} {anyTree m} {[]}) ) ))
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks
    with zeroMin-go { r = ( m * nε ` loc₂ ) } kL in z
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks | just ( q₀ , eq ) = just≢nothing e
KnownM-go-★rel {s} {loc} m nε loc₂ rp e
  | yes r★ | just kL | ks | nothing
    = ⊥-elim (zeroMin-go≢no-★rel m nε loc₂ rp kL z)


-- (98) THE ORACLE SIDE OF THE FAMILY: the SAME three laws stated
--   for the ORACLE `KnownM-go` at a pair-free-body star left. The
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
KnownM-go-★¬rp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( ¬rm : ¬ RP m )
  → ( ¬Us : Unbounded s → ⊥ )
  → ( e : KnownM-go ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM-go-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
    with rp? ( m * nε ` loc₂ ) | KnownM-go ( m * nε ` loc₂ ) in q | KnownM-go s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin-go kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal-go s
...       | yes rs | _ with ( zeroMin-go ks₁ )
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
KnownM-go-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin-go ks₁ )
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
KnownM-go-★¬rp {s} {loc} m nε loc₂ hs ¬rm ¬Us e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin-go ks₁ )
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

KnownM-go-★pmp : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( ¬rm : ¬ RP m )
  → ( p0 : is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true )
  → ( e : KnownM-go ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
    with rp? ( m * nε ` loc₂ ) | KnownM-go ( m * nε ` loc₂ ) in q | KnownM-go s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin-go kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal-go s
...       | yes rs | _ with ( zeroMin-go ks₁ )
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
...               | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...                 | nothing = ⊥-elim (¬f≡t p0)
...                 | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                               ( m * nε ` loc₂ ) ks₁ )
...                   | just m₂ = just≢nothing e
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | yes rs | _ | nothing
    | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin-go ks₁ )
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
...         | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...           | nothing = ⊥-elim (¬f≡t p0)
...           | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                          ( m * nε ` loc₂ ) ks₁ )
...             | just m₂ = just≢nothing e
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing | nothing
    | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin-go ks₁ )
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
...           | inj₁ hl with ( cat-zero-pmp-go m nε loc₂ loc s )
...             | nothing = ⊥-elim (¬f≡t p0)
...             | just ( q , peq ) with ( ●-min-★meet-go {s} {loc}
                                            ( m * nε ` loc₂ ) ks₁ )
...               | just m₂ = just≢nothing e
KnownM-go-★pmp {s} {loc} m nε loc₂ hs ¬rm p0 e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
    | nothing | nothing | nothing | no ¬rp | inj₂ bb
  with ( ●-min-★-go {s} {loc} ( m * nε ` loc₂ ) ks₁ )
...   | just m₃ = just≢nothing e

-- (98c) ZERO-MIN right: the value-level bit (the `●-row★-0ʳ`
--   form — the split's record is not nameable in a signature);
--   the case refinement rewrites `KnownM-go s` inside `z` and the
--   chain's own `zeroMin-go` split refutes it at `nothing`.
KnownM-go-★0ʳ : ∀ { s : RE } { loc : ℕ } ( m : RE ) ( nε : ε∉ m ) ( loc₂ : ℕ )
  → ( hs : ( KnownM-go s ≡ nothing ) → ⊥ )
  → ( z : zm? (KnownM-go s) ≡ true )
  → ( e : KnownM-go ( ( m * nε ` loc₂ ) ● s ` loc ) ≡ nothing ) → ⊥
KnownM-go-★0ʳ {s} {loc} m nε loc₂ hs z e
    with rp? ( m * nε ` loc₂ ) | KnownM-go ( m * nε ` loc₂ ) in q | KnownM-go s
...   | no ¬r★ | _ | _
    = ⊥-elim (¬r★ ( ListU {m} {nε} {loc₂} (anyTree m ∷ [])
            , ( ListU {m} {nε} {loc₂} [] , GreedyOrder.sub
                (GreedyOrder.star-cons-nil {m} {loc₂} {nε}
                  {anyTree m} {[]}) ) ))
...   | yes r★ | nothing | _ = ⊥-elim (★-knownM m nε loc₂ q)
...   | yes r★ | just kL | nothing = ⊥-elim (hs refl)
...   | yes r★ | just kL | just ks₁ with ( zeroMin-go kL )
...     | just ( q₀ , eq ) = just≢nothing e
...     | nothing with rp? s | flatVal-go s
...       | yes rs | _ with ( zeroMin-go ks₁ )
...         | just ( q₁ , eq₁ ) = just≢nothing e
...         | nothing = ¬f≡t z
KnownM-go-★0ʳ {s} {loc} m nε loc₂ hs z e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | nothing
  with ( zeroMin-go ks₁ )
...   | just ( q₁ , eq₁ ) = just≢nothing e
...   | nothing = ¬f≡t z
KnownM-go-★0ʳ {s} {loc} m nε loc₂ hs z e
  | yes r★ | just kL | just ks₁ | nothing | no ¬rs | just ( n , fv )
  with ( ●-goM-flat {l = ( m * nε ` loc₂ )} {s} {loc} {n}
           (just kL) ¬rs fv )
...   | just k = just≢nothing e
...   | nothing with ( zeroMin-go ks₁ )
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
    = Maybe-polarity (zeroMin-go-yes {r = s} p zq) z₀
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
  → ( eq : cat-zero-pmp-go m nε loc₂ loc s ≡ nothing )
  → zeroMin-go {r = s} ks ≡ nothing → ⊥

-- the connection read one way: `Unbounded` proves witness-absence
--   (`sd-bdd-¬ub`), so the weakened claim IMPLIES the named one
--   at every point.
Dich-β→Dich : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → Dich-β m nε loc₂ loc s ks
  → Dich m nε loc₂ loc s ks
Dich-β→Dich m nε loc₂ loc s ks d hl eq z₀ = d (λ b → sd-bdd-¬ub b hl) eq z₀

-- THE GENERALIZED THEOREM: the (112) descent verbatim, the ONE
--   arm that used `hl` now refuted by the hypothesis ITSELF.
-- Used by: SumTests §7 (113).
Dich-β-pf : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s ) → ( ¬rm : ¬ RP m )
  → Dich-β m nε loc₂ loc s ks
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ with ks
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p
    with rp? m | Sem-side (lenSL s) in sa
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | yes rp | _
    = ⊥-elim (¬rm rp)
Dich-β-pf m nε loc₂ loc s ks ¬rm ¬b eq z₀ | inj₁ p | no ¬rm′ | nothing
    = Maybe-polarity (zeroMin-go-yes p (noSide-ZeroGap s sa)) z₀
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
-- Used by: SumTests §7 (113).
Dich-rp⊎ : ∀ ( m : RE ) ( nε : ε∉ m ) ( loc₂ loc : ℕ ) ( s : RE )
  → ( ks : KGap s )
  → Unbounded s
  → ( eq : cat-zero-pmp-go m nε loc₂ loc s ≡ nothing )
  → RP m ⊎ ( zeroMin-go {r = s} ks ≡ nothing → ⊥ )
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
  → ( is-just ( zeroMin-go {r = s} ks ) ≡ true )
    Sum.⊎ ( ( Unbounded s → ⊥ )
          Sum.⊎ ( is-just ( cat-zero-pmp-go m nε loc₂ loc s ) ≡ true ) )
★-cls-Dich {s} {loc} m nε loc₂ ¬rm ks dich
    with bounds s | zeroMin-go {r = s} ks
...   | _ | just w  = inj₁ refl
...   | inj₂ ( _ , ( _ , ( mk , _ ) ) ) | nothing
      = inj₂ (inj₁ (¬ub-of-ml mk))
...   | inj₁ hl | nothing with cat-zero-pmp-go m nε loc₂ loc s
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
--   rows are the `KnownM-go-sf` territory (the exact search), so
--   no `sfM` walk is needed here.
-- Used by: the `IsoDecProbe` (122) probe (the N9/N10 non-star-free bare-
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
    with at-dec l zero | at-dec s zero | zeroMin-go { l } kl | zeroMin-go { s } ks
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


-- ============================================================
-- Moved from cgp.robust.greedyposix.SumDriver (133): the four
-- search-layer readings only the §7 battery takes.

-- the computed numbers (mgapAny/dgap-of style).
mgapSC : ( r : RE ) → Maybe ℕ
mgapSC r with KnownM-go r
... | nothing = nothing
... | just (inj₁ p) = just ( keyN {r} (proj₁ p) )
... | just (inj₂ ¬q) = nothing
dgapSC : ( r : RE ) → Maybe ℕ
dgapSC r with KnownD-go r
... | nothing = nothing
... | just (inj₁ p) = just ( keyD {r} (proj₁ p) )
... | just (inj₂ ¬q) = nothing
-- Purpose: the NRP fuel of the ● ShortPair residual, served OPTIMAL
--   first: when the min-gap status of the left is KNOWN its record
--   carries a MINIMAL-gap pair, and the residual's bounds test is
--   monotone in the fuel gap — a failed test at the minimum pair is
--   a failed test at EVERY pair, and an inj₂ status refutes the
--   fuel's existence outright. Only at an unknown status does the
--   structural search stand in.
-- Used by: sp-●-right-min, the §7 checks.
minNrp-go : ( r : RE ) → Maybe ( NRP r )
minNrp-go r with KnownM-go r
... | just (inj₁ mgp) = just ( proj₁ mgp )
... | just (inj₂ ¬nrp) = nothing
... | nothing = nrp-go r
-- Purpose: the ● residual leg of the witness search (Descend
--   `sp-●-right`) fed by `minNrp-go`. At a left with a KNOWN min-gap
--   status the leg is EXACT for its shape: `nothing` means no
--   seq₁-residual witness exists at the node (no fuel, or no pair
--   of right trees absorbs even the minimum head gap).
-- Used by: the §7 checks (witness and ablation).
sp-●-right-min : ∀ { l s : RE } { loc : ℕ }
  → Maybe ( ShortPair ( l ● s ` loc ) )
sp-●-right-min {l} {s} {loc} = sp-●-right {l} {s} {loc} (minNrp-go l)

-- ============================================================
-- Moved from cgp.robust.greedyposix.Semilinear (133): the
-- measured half of the semilinear layer and the pump/meet
-- machinery the window design superseded but the battery
-- still reads. (133): signatures and clauses interleaved
-- with kept code moved block by block, unit intact.

-- helper: the two split points the lemma would build, as NUMBERS, read off
--   the side data of a concatenation: the left's pump value with the common
--   multiple of the periods added, and that value alone. `nothing` says one
--   component offers no pumpable member, which is exactly arm (b)'s failure.
-- Used by: g41-amb1/g41-amb2 (SumTests §7 (41)). The `amb-cat3` node
--   was removed with the (133) split.
amb-splits : ( A₁ A₂ : SL ) → ( s₁ : Side A₁ ) → ( s₂ : Side A₂ )
           → Maybe ( ℕ × ℕ )
amb-splits A₁ A₂ s₁ s₂ with handle-go A₁ s₁ | handle-go A₂ s₂
...   | just ( v₁ , ( p₁ , ( _ , _ ) ) ) | just ( _ , ( p₂ , ( _ , _ ) ) )
      = just ( v₁ + p₁ * p₂ , v₁ )
...   | _ | _ = nothing
-- THE GENERAL PRICE OF A ZERO PAIR AT A CONCATENATION. The corpus uses the
--   asymmetry of `seq₁` in five batteries without ever stating it: that
--   rule's RIGHT halves are INDEPENDENT variables, so a related pair in the
--   LEFT factor lifts through ANY two trees of the right factor, and the two
--   totals can then be BALANCED by choosing those trees. Read backwards,
--   that is what a zero at `l ● r` COSTS: a pair at gap `g` on the left,
--   and TWO MEMBERS of the right `g` apart. The other rule says the rest:
--   `seq₂` REQUIRES equal left halves, so a pair living in the RIGHT factor
--   keeps its gap — the same fact `★-der-diff` states at a star, where a
--   pair's difference is pinned to a non-empty forest weight. So a
--   concatenation can only be zero through its LEFT factor's pairs; the
--   right contributes members. That is exactly the pattern §7 (41)–(45)
--   measure over and over — the left pump supplies the pair, the right pump
--   supplies the two members, and the gap is a multiple of both periods —
--   and `cross-NRP` above is this lemma at one shape (its `choice-lr` pair,
--   its balance length). Stated here, the arithmetic is the whole content:
--   `keyN ≡ (|u| ∸ |u′|) ∸ (|w′| ∸ |w|)` and both halves are `g`.
cat-zeroˡ : ∀ { l r : RE } { loc : ℕ }
  → ( q : NRP l )
  → ( g : ℕ ) → ( hg : keyN { l } q ≡ g )
  → ( w w′ : U r )
  → ( hw : lenU { r } w′ ≡ lenU { r } w + g )
  → Σ[ p ∈ NRP ( l ● r ` loc ) ]
       ( keyN { l ● r ` loc } p ≡ zero )
cat-zeroˡ {l} {r} {loc} q g hg w w′ hw = ( pair , key-zero )
  where
  cat : RE
  cat = l ● r ` loc
  u : U l
  u = proj₁ q
  u′ : U l
  u′ = proj₁ (proj₂ q)
  der : l GreedyOrder.⊢ u > u′
  der = proj₁ (proj₂ (proj₂ q))
  le₀ : lenU { l } u′ ≤ lenU { l } u
  le₀ = proj₂ (proj₂ (proj₂ q))
  t₁ : U cat
  t₁ = PairU {l} {r} {loc} u w
  t₂ : U cat
  t₂ = PairU {l} {r} {loc} u′ w′
  -- `lenU` IS the flat length `keyN` reads (LenSearch §1), so the two
  --   spellings meet at `refl`; the explicit steps are kept because on this
  --   build they are what makes the arithmetic move.
  raw₁ : lenU { l } u ≡ length (proj₁ (flat { l } u))
  raw₁ = refl
  raw₂ : lenU { l } u′ ≡ length (proj₁ (flat { l } u′))
  raw₂ = refl
  gap₁ : lenU { l } u ∸ lenU { l } u′ ≡ g
  gap₁ = trans (cong₂ _∸_ (sym raw₁) (sym raw₂)) hg
  -- the left pair's two trees, at distance exactly `g`.
  u≡ : lenU { l } u ≡ lenU { l } u′ + g
  u≡ = trans (sym (m∸n+n≡m {lenU { l } u} {lenU { l } u′} le₀))
       (trans (cong ( _+ lenU { l } u′ ) gap₁)
              (+-comm g (lenU { l } u′)))
  tot₁ : lenU { cat } t₁ ≡ lenU { l } u + lenU { r } w
  tot₁ = trans (flat-PairU-len {l} {r} {loc} {u} {w})
           (cong₂ _+_ raw₁ refl)
  tot₂ : lenU { cat } t₂ ≡ lenU { l } u′ + lenU { r } w′
  tot₂ = trans (flat-PairU-len {l} {r} {loc} {u′} {w′})
           (cong₂ _+_ raw₂ refl)
  X : ℕ
  X = lenU { l } u′ + (lenU { r } w + g)
  t₁≡ : lenU { cat } t₁ ≡ X
  t₁≡ = trans (trans tot₁ (cong₂ _+_ u≡ refl))
        (trans (+-assoc (lenU { l } u′) g (lenU { r } w))
               (cong ( λ x → lenU { l } u′ + x )
                     (+-comm g (lenU { r } w))))
  t₂≡ : lenU { cat } t₂ ≡ X
  t₂≡ = trans tot₂ (cong₂ _+_ refl hw)
  -- the two trees have the SAME length, so this is a zero-gap pair and the
  --   `NRP` side condition is `≤` through equality.
  le₂ : lenU { cat } t₂ ≤ lenU { cat } t₁
  le₂ = subst₂ _≤_ (sym t₂≡) (sym t₁≡) ≤-refl
  pair : NRP cat
  pair = t₁ , ( t₂ , ( GreedyOrder.sub (GreedyOrder.seq₁
              {l} {r} {loc} {u} {u′} der) , le₂ ) )
  ∸-self : ( x : ℕ ) → x ∸ x ≡ zero
  ∸-self zero    = refl
  ∸-self (suc x) = ∸-self x
  key₀ : keyN { cat } pair ≡ lenU { cat } t₁ ∸ lenU { cat } t₂
  key₀ = refl
  key₁ : lenU { cat } t₁ ∸ lenU { cat } t₂ ≡ X ∸ X
  key₁ = cong₂ _∸_ t₁≡ t₂≡
  key-zero : keyN { cat } pair ≡ zero
  key-zero = trans (trans key₀ key₁) (∸-self X)
-- THE LEFT SIDE OF THE HYPOTHESIS, DISCHARGED AT A STAR. A star needs no
--   pump record to supply a pair: ANY non-empty forest gives one through
--   `star-cons-nil`, its gap the forest's WEIGHT. So the lemma's first
--   hypothesis is available at `m ★` for every weight the monoid realises —
--   the reading the (41)–(45) cats exhibit, where the pair's left halves
--   measure `p · k` and `0`.
★-pair-at : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → ( v : U m ) ( vs : List (U m) )
  → Σ[ q ∈ NRP ( m * nε ` loc ) ]
       ( keyN { m * nε ` loc } q ≡ wlen (v ∷ vs) )
★-pair-at {m} {nε} {loc} v vs = ( pair , key≡ )
  where
  ★ : RE
  ★ = m * nε ` loc
  t₁ : U ★
  t₁ = ListU {m} {nε} {loc} (v ∷ vs)
  t₂ : U ★
  t₂ = ListU {m} {nε} {loc} []
  der : ★ GreedyOrder.⊢ t₁ > t₂
  der = GreedyOrder.sub (GreedyOrder.star-cons-nil {m} {loc} {nε} {v} {vs})
  -- the EMPTY forest is the empty word, so this is `zero ≤ _` by reduction.
  le : lenU { ★ } t₂ ≤ lenU { ★ } t₁
  le = m≤m+n zero _
  pair : NRP ★
  pair = t₁ , ( t₂ , ( der , le ) )
  -- the forest's weight, read through `len-ListU` (`wlen` computes on the
  --   list; `flat` at a neutral tree does not).
  key≡ : keyN { ★ } pair ≡ wlen (v ∷ vs)
  key≡ with len-ListU {m} {nε} {loc} (v ∷ vs)
        | len-ListU {m} {nε} {loc} []
  ... | e₁ | e₂ rewrite e₁ | e₂ = refl
-- THE GENERAL ZERO AT A CAT OF TWO STARS. `cat-zeroˡ` reduces a zero at a
--   concatenation to two ingredients; both are available at any pair of
--   STARS over ε-free bodies, with no computation and no case split: every
--   regex has a tree (`anyTree`), an ε-free body's tree has length ≥ 1
--   (`len≥1`), and a replicated forest weighs the product (`len-replicate`).
--   The gap is then the PRODUCT of the two body lengths — the common
--   multiple of the two periods, supplied to the left as a PAIR (forest
--   against the empty one) and to the right as two MEMBERS (empty forest
--   against a forest). This is the general form of what §7 (41)–(46) measure.
two★-body-len : ( r : RE ) → ℕ
two★-body-len r = lenU { r } (anyTree r)
-- the arithmetic of the left ingredient: one tree plus `b ∸ 1` copies is
--   `b` copies, GIVEN `b` is positive. Induction on `b`; the zero case is
--   absurd at `len≥1`.
+-*-∸¹ : ( a b : ℕ ) → suc zero ≤ b → a + a * (b ∸ suc zero) ≡ a * b
+-*-∸¹ a zero ()
+-*-∸¹ a (suc b) _ = sym (*-suc a b)
two★-zero-pair : ∀ { l r : RE } { nεl : ε∉ l } { nεr : ε∉ r }
  { loc₁ loc₂ loc₃ : ℕ }
  → Σ[ p ∈ NRP ( ( l * nεl ` loc₁ ) ● ( r * nεr ` loc₂ ) ` loc₃ ) ]
       ( keyN
         { ( l * nεl ` loc₁ ) ● ( r * nεr ` loc₂ ) ` loc₃ } p ≡ zero )
two★-zero-pair {l} {r} {nεl} {nεr} {loc₁} {loc₂} {loc₃} =
    cat-zeroˡ {★l} {★r} {loc₃} left-pair (a * b) gap-l empty-forest big-forest
              apart
  where
  ★l : RE
  ★l = l * nεl ` loc₁
  ★r : RE
  ★r = r * nεr ` loc₂
  v : U l
  v = anyTree l
  w : U r
  w = anyTree r
  a : ℕ
  a = two★-body-len l
  b : ℕ
  b = two★-body-len r
  -- `a` and `b` ARE `lenU v` and `lenU w` (both sides unfold to the same
  --   term), so the length facts below need no transport.
  b≥1 : suc zero ≤ b
  b≥1 = len≥1 nεr w
  -- left: the star pair, `b` copies of `v` above the empty forest.
  left-star : Σ[ q ∈ NRP ★l ]
    ( keyN { ★l } q ≡ wlen (v ∷ List.replicate (b ∸ suc zero) v) )
  left-star = ★-pair-at {l} {nεl} {loc₁} v (List.replicate (b ∸ suc zero) v)
  left-pair : NRP ★l
  left-pair = proj₁ left-star
  gap-l : keyN { ★l } left-pair ≡ a * b
  gap-l = trans (proj₂ left-star)
          (trans (cong ( lenU { l } v +_ ) (len-replicate (b ∸ suc zero) v))
                 (+-*-∸¹ a b b≥1))
  -- right: the two members `a * b` apart.
  empty-forest : U ★r
  empty-forest = ListU []
  big-forest : U ★r
  big-forest = ListU (List.replicate a w)
  apart : lenU { ★r } big-forest ≡ lenU { ★r } empty-forest + a * b
  apart = trans (trans (len-ListU (List.replicate a w)) (len-replicate a w))
                (*-comm b a)
-- THE RECORD HALF, IN TWO STEPS. (1) A zero PAIR forces the RECORD to a
--   zero: `MGP`'s minimality is quantified over ALL ordered pairs (MinGap
--   §1), so at a concatenation that carries a pair of gap `0`, ANY minimal
--   pair has gap `≤ 0`. Stated with the pair as an argument, the trees stay
--   rigid and `keyN` (SumCompose §2) and `gapP` (MinGap §1) meet at `refl`
--   — spelling them at a concrete pair instead leaves the unifier with
--   `length (x ++ y)` against `length x + length y` and no way back. (2) The
--   two-star shape supplies such a pair unconditionally, which is the general
--   statement §9 lists as open — the record being a zero for EVERY pair of
--   pumpable components — proved at the shape where pumpability is a
--   constructor: a star over an ε-free body. It says nothing about what the
--   SEARCH publishes: `KnownM-go` returning `nothing` at such a cat is not
--   ruled out here; §7 (42)–(46) are the measurements that say it does not
--   happen on the sampled shapes.
cat-min-zero : ∀ { l r : RE } { loc : ℕ }
  → ( q : NRP ( l ● r ` loc ) )
  → ( q0 : keyN { l ● r ` loc } q ≡ zero )
  → ( m : MGP ( l ● r ` loc ) )
  → keyN { l ● r ` loc } (proj₁ m) ≡ zero
cat-min-zero {l} {r} {loc} q q0 m = ≤-antisym lb-0 z≤n
  where
  cat : RE
  cat = l ● r ` loc
  gb-0 : gapP cat ( proj₁ q , proj₁ (proj₂ q) ) ≡ zero
  gb-0 = q0
  min-≤ : gapP cat ( proj₁ (proj₁ m) , proj₁ (proj₂ (proj₁ m)) )
       ≤ gapP cat ( proj₁ q , proj₁ (proj₂ q) )
  min-≤ = proj₂ m q
  lb-0 : gapP cat ( proj₁ (proj₁ m) , proj₁ (proj₂ (proj₁ m)) ) ≤ zero
  lb-0 = subst ( gapP cat ( proj₁ (proj₁ m)
                        , proj₁ (proj₂ (proj₁ m)) ) ≤_ )
               gb-0 min-≤
two★-min-zero : ∀ { l r : RE } { nεl : ε∉ l } { nεr : ε∉ r }
  { loc₁ loc₂ loc₃ : ℕ }
  → ( m : MGP ( ( l * nεl ` loc₁ ) ● ( r * nεr ` loc₂ ) ` loc₃ ) )
  → keyN
      { ( l * nεl ` loc₁ ) ● ( r * nεr ` loc₂ ) ` loc₃ } (proj₁ m) ≡ zero
two★-min-zero {l} {r} {nεl} {nεr} {loc₁} {loc₂} {loc₃} m
  = cat-min-zero { l * nεl ` loc₁ } { r * nεr ` loc₂ } {loc₃} zp zp0 m
  where
  cat : RE
  cat = ( l * nεl ` loc₁ ) ● ( r * nεr ` loc₂ ) ` loc₃
  -- the implicits of `cat-min-zero` are given by hand: `NRP` is a SIGMA over
  --   trees, so its regex argument cannot be recovered by unification.
  -- every implicit of `two★-zero-pair` is pinned: its regex arguments cannot
  --   be recovered from `NRP cat` (a sigma over trees), so a bare reference
  --   leaves them as blocked metas.
  zp : NRP cat
  zp = proj₁ (two★-zero-pair {l} {r} {nεl} {nεr} {loc₁} {loc₂} {loc₃})
  zp0 : keyN { cat } zp ≡ zero
  zp0 = proj₂ (two★-zero-pair {l} {r} {nεl} {nεr} {loc₁} {loc₂} {loc₃})
-- A LENGTH SUPPLIES A PAIR. `two★-zero-pair` chose the gap to be the PRODUCT
--   of two body lengths because that is the first value its ingredients were
--   certain to share. It is not the only one: at a STAR, ANY value the
--   description realises is the gap of an ordered pair. `realize-Tot` turns
--   the description proof (`Sem (lenSL (m ★)) n`, which `Sem-dec` decides)
--   into a FOREST of body trees with that total, `Tot-unique` says the total
--   IS the number, and a non-empty forest against the empty one is a pair by
--   `star-cons-nil` — the positivity hypothesis only rules out the empty
--   forest, which at an ε-free body is the only tree of length 0. This is the
--   constructive mate of `SumCompose ●-mult` (which characterises a star's
--   pair differences as its lengths); here the length is the INPUT.
★-pair-len : ∀ { m : RE } { nε : ε∉ m } { loc n : ℕ }
  → ( sv : Sem (lenSL ( m * nε ` loc )) n )
  → ( n≥1 : suc zero ≤ n )
  → Σ[ q ∈ NRP ( m * nε ` loc ) ] ( keyN { m * nε ` loc } q ≡ n )
★-pair-len {m} {nε} {loc} {n} (xs , ( ap , tot )) n≥1
    with ( realize-Tot m (realize m) xs ap tot )
... | ( [] , tot′ )
    = ⊥-elim (¬1≤0 (subst (suc zero ≤_)
                          (Tot-unique tot′ (Tot-wlen {m} [])) n≥1))
... | ( (v ∷ ws) , tot′ )
    = ( proj₁ (★-pair-at {m} {nε} {loc} v ws)
      , trans (proj₂ (★-pair-at {m} {nε} {loc} v ws))
              (sym (Tot-unique tot′ (Tot-wlen {m} (v ∷ ws)))) )
-- THE TWO-PUMP ZERO AT ANY COMMON REALISED VALUE. Same construction as
--   (46), with the gap supplied by the two DESCRIPTIONS instead of by the
--   body lengths: `k` is any value the left star realises (as a non-empty
--   forest, so a pair) and the right star realises (as a member beside its
--   empty forest, so two members `k` apart). The product `|v| · |w|` is one
--   such `k`, and it is the least the syntactic argument can promise — the
--   real minimum is a common multiple, and any larger common value works too.
two★-zero-at : ∀ { m n : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ k : ℕ }
  → ( sl : Sem (lenSL ( m * nεm ` loc₁ )) k )
  → ( k≥1 : suc zero ≤ k )
  → ( sr : Sem (lenSL ( n * nεn ` loc₂ )) k )
  → Σ[ q ∈ NRP ( ( m * nεm ` loc₁ ) ● ( n * nεn ` loc₂ ) ` loc₃ ) ]
       ( keyN { ( m * nεm ` loc₁ ) ● ( n * nεn ` loc₂ ) ` loc₃ } q
         ≡ zero )
two★-zero-at {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {k} sl k≥1 sr
    = cat-zeroˡ { m * nεm ` loc₁ } { n * nεn ` loc₂ } {loc₃}
        (proj₁ (★-pair-len {m} {nεm} {loc₁} {k} sl k≥1)) k
        (proj₂ (★-pair-len {m} {nεm} {loc₁} {k} sl k≥1))
        zero-tree k-tree apart
  where
  ★n : RE
  ★n = n * nεn ` loc₂
  zero-sem : Sem (lenSL ★n) zero
  zero-sem = ( [] , ( [] , nil ) )
  r₀ : Σ[ u ∈ U ★n ] ( lenU { ★n } u ≡ zero )
  r₀ = realize ★n zero zero-sem
  rₖ : Σ[ u ∈ U ★n ] ( lenU { ★n } u ≡ k )
  rₖ = realize ★n k sr
  zero-tree : U ★n
  zero-tree = proj₁ r₀
  k-tree : U ★n
  k-tree = proj₁ rₖ
  e₀ : lenU { ★n } zero-tree ≡ zero
  e₀ = proj₂ r₀
  eₖ : lenU { ★n } k-tree ≡ k
  eₖ = proj₂ rₖ
  apart : lenU { ★n } k-tree ≡ lenU { ★n } zero-tree + k
  apart = trans eₖ (sym (cong ( λ x → x + k ) e₀))
-- THE OTHER PUMPABLE FACTOR: A UNION WITH A STAR BRANCH. `handle-go` calls a
--   factor pumpable when it offers a pump — a star, or the pumped branch of
--   a union — so the general claim fails at the second of those. The order
--   has the rule for it: `choice-ll` relates two LEFT injections with NO
--   condition on the other branch, so a pair in a branch stays a pair of the
--   union, at the same gap. `two∪-zero-pair` is `two★-zero-pair` at that
--   shape: the (43) witness class, a cat of two MIXED UNIONS.
∪-pairˡ : ∀ { l s : RE } { loc : ℕ }
  → ( q : NRP l )
  → Σ[ p ∈ NRP ( l + s ` loc ) ] ( keyN { l + s ` loc } p ≡ keyN { l } q )
∪-pairˡ {l} {s} {loc} q = ( pair , cong₂ _∸_ raw₁ raw₂ )
  where
  u : U l
  u = proj₁ q
  u′ : U l
  u′ = proj₁ (proj₂ q)
  raw₁ : length (proj₁ (flat { l + s ` loc } (LeftU {l} {s} {loc} u)))
      ≡ length (proj₁ (flat { l } u))
  raw₁ = flat-LeftU-len {l} {s} {loc} {u}
  raw₂ : length (proj₁ (flat { l + s ` loc } (LeftU {l} {s} {loc} u′)))
      ≡ length (proj₁ (flat { l } u′))
  raw₂ = flat-LeftU-len {l} {s} {loc} {u′}
  le : length (proj₁ (flat { l + s ` loc } (LeftU {l} {s} {loc} u′)))
    ≤ length (proj₁ (flat { l + s ` loc } (LeftU {l} {s} {loc} u)))
  le = subst₂ _≤_ (sym raw₂) (sym raw₁) (proj₂ (proj₂ (proj₂ q)))
  pair : NRP ( l + s ` loc )
  pair = LeftU {l} {s} {loc} u ,
           ( LeftU {l} {s} {loc} u′ ,
           ( GreedyOrder.sub (GreedyOrder.choice-ll {l} {s} {loc}
               (proj₁ (proj₂ (proj₂ q))))
           , le ) )
-- the same transport for MEMBERS, which is all the right factor of a
--   concatenation is asked for.
∪-mem-len : ∀ { l s : RE } { loc : ℕ } ( t : U l )
  → lenU { l + s ` loc } (LeftU {l} {s} {loc} t) ≡ lenU { l } t
∪-mem-len {l} {s} {loc} t = flat-LeftU-len {l} {s} {loc} {t}
two∪-zero-pair : ∀ { m u n v : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ loc₄ loc₅ : ℕ }
  → Σ[ p ∈ NRP
         ( ( ( m * nεm ` loc₁ ) + u ` loc₂ )
         ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ ) ]
       ( keyN
         { ( ( m * nεm ` loc₁ ) + u ` loc₂ )
         ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ } p ≡ zero )
two∪-zero-pair {m} {u} {n} {v} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
  = cat-zeroˡ {∪m} {∪n} {loc₅} left-pair (a * b) gap-l empty-forest
                big-forest apart
  where
  ∪m : RE
  ∪m = ( m * nεm ` loc₁ ) + u ` loc₂
  ∪n : RE
  ∪n = ( n * nεn ` loc₃ ) + v ` loc₄
  v̂ : U m
  v̂ = anyTree m
  ŵ : U n
  ŵ = anyTree n
  a : ℕ
  a = two★-body-len m
  b : ℕ
  b = two★-body-len n
  b≥1 : suc zero ≤ b
  b≥1 = len≥1 nεn ŵ
  -- left: a pair of the STAR BRANCH, lifted into the union.
  star-left : Σ[ q ∈ NRP ( ( m * nεm ` loc₁ ) ) ]
    ( keyN { ( m * nεm ` loc₁ ) } q ≡ wlen (v̂ ∷ List.replicate (b ∸ suc zero) v̂) )
  star-left = ★-pair-at {m} {nεm} {loc₁} v̂ (List.replicate (b ∸ suc zero) v̂)
  up : Σ[ q ∈ NRP ∪m ] ( keyN { ∪m } q ≡ keyN { ( m * nεm ` loc₁ ) }
                                                  (proj₁ star-left) )
  up = ∪-pairˡ { ( m * nεm ` loc₁ ) } {u} {loc₂} (proj₁ star-left)
  left-pair : NRP ∪m
  left-pair = proj₁ up
  gap-l : keyN { ∪m } left-pair ≡ a * b
  gap-l = trans (proj₂ up)
          (trans (proj₂ star-left)
            (trans (cong ( lenU { m } v̂ +_ )
                          (len-replicate (b ∸ suc zero) v̂))
                   (+-*-∸¹ a b b≥1)))
  -- right: two members of the union's STAR BRANCH, `a * b` apart.
  empty-forest : U ∪n
  empty-forest = LeftU { ( n * nεn ` loc₃ ) } {v} {loc₄} (ListU [])
  big-forest : U ∪n
  big-forest = LeftU { ( n * nεn ` loc₃ ) } {v} {loc₄}
                 (ListU (List.replicate a ŵ))
  apart : lenU { ∪n } big-forest ≡ lenU { ∪n } empty-forest + a * b
  -- the empty forest's length computes to `0` — both injections reduce — so
  --   the goal's right-hand side IS `a * b`.
  apart = trans (∪-mem-len { ( n * nεn ` loc₃ ) } {v} {loc₄}
                   (ListU (List.replicate a ŵ)))
            (trans (trans (len-ListU (List.replicate a ŵ))
                          (len-replicate a ŵ))
                   (*-comm b a))
-- the record half at that shape, for the same price.
two∪-min-zero : ∀ { m u n v : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ loc₄ loc₅ : ℕ }
  → ( mgp : MGP
            ( ( ( m * nεm ` loc₁ ) + u ` loc₂ )
            ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ ) )
  → keyN
      { ( ( m * nεm ` loc₁ ) + u ` loc₂ )
      ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ } (proj₁ mgp) ≡ zero
two∪-min-zero {m} {u} {n} {v} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
    mgp
  = cat-min-zero { ( m * nεm ` loc₁ ) + u ` loc₂ }
                 { ( n * nεn ` loc₃ ) + v ` loc₄ } {loc₅} zp zp0 mgp
  where
  cat : RE
  cat = ( ( m * nεm ` loc₁ ) + u ` loc₂ )
      ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅
  zp : NRP cat
  zp = proj₁ (two∪-zero-pair {m} {u} {n} {v} {nεm} {nεn}
                           {loc₁} {loc₂} {loc₃} {loc₄} {loc₅})
  zp0 : keyN { cat } zp ≡ zero
  zp0 = proj₂ (two∪-zero-pair {m} {u} {n} {v} {nεm} {nεn}
                            {loc₁} {loc₂} {loc₃} {loc₄} {loc₅})
-- the context's own contribution to a word length: a fixed number, because
--   each of its sides is filled with `anyTree`.
ctx-len : ∀ { h o : RE } → Ctx h o → ℕ
ctx-len idy = zero
ctx-len (●ˡ c s) = ctx-len c + lenU { s } (anyTree s)
ctx-len (●ʳ l c) = ctx-len c + lenU { l } (anyTree l)
ctx-len (+ˡ c s) = ctx-len c
ctx-len (+ʳ l c) = ctx-len c
fill : ∀ { h o : RE } → ( c : Ctx h o ) → ( t : U h ) → U o
fill idy t = t
fill (●ˡ c s) t = PairU (fill c t) (anyTree s)
fill (●ʳ l c) t = PairU (anyTree l) (fill c t)
fill (+ˡ c s) t = LeftU (fill c t)
fill (+ʳ l c) t = RightU (fill c t)
-- three-term permutation, used by the `●ʳ` clause.
∴-perm : ( a b c : ℕ ) → a + (b + c) ≡ b + (c + a)
∴-perm a b c = trans (+-comm a (b + c)) (+-assoc b c a)
fill-len : ∀ { h o : RE } ( c : Ctx h o ) ( t : U h )
  → lenU { o } (fill c t) ≡ lenU { h } t + ctx-len c
fill-len idy t = sym (+-identityʳ (lenU t))
fill-len (●ˡ {o = inner} {loc = loc} c s) t
  = trans (flat-PairU-len {inner} {s} {loc} {fill c t} {anyTree s})
    (trans (cong₂ _+_ (fill-len c t) refl)
           (+-assoc (lenU t) (ctx-len c) (lenU { s } (anyTree s))))
fill-len (●ʳ {o = inner} {loc = loc} l c) t
  = trans (flat-PairU-len {l} {inner} {loc} {anyTree l} {fill c t})
    (trans (cong₂ _+_ refl (fill-len c t))
           (∴-perm (lenU { l } (anyTree l)) (lenU t) (ctx-len c)))
fill-len (+ˡ {o = inner} {loc = loc} c s) t
  = trans (flat-LeftU-len {inner} {s} {loc} {fill c t}) (fill-len c t)
fill-len (+ʳ {o = inner} {loc = loc} l c) t
  = trans (flat-RightU-len {l} {inner} {loc} {fill c t}) (fill-len c t)
-- The VALUE of a minimum is determined, not just the pair: two minimal pairs
--   bound each other. So once `zero-MGP` supplies one at `0`, the minimum of
--   that regex IS `0` — a statement about the regex, with no search in it.
MGP-uniq : ∀ { r : RE } → ( m₁ m₂ : MGP r )
  → keyN { r } (proj₁ m₁) ≡ keyN { r } (proj₁ m₂)
MGP-uniq {r} m₁ m₂ = ≤-antisym b₁₂ b₂₁
  where
  b₁₂ : gapP r ( proj₁ (proj₁ m₁) , proj₁ (proj₂ (proj₁ m₁)) )
      ≤ gapP r ( proj₁ (proj₁ m₂) , proj₁ (proj₂ (proj₁ m₂)) )
  b₁₂ = proj₂ m₁ (proj₁ m₂)
  b₂₁ : gapP r ( proj₁ (proj₁ m₂) , proj₁ (proj₂ (proj₁ m₂)) )
      ≤ gapP r ( proj₁ (proj₁ m₁) , proj₁ (proj₂ (proj₁ m₁)) )
  b₂₁ = proj₂ m₂ (proj₁ m₁)
two★-MGP : ∀ { m n : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ k : ℕ }
  → ( sl : Sem (lenSL ( m * nεm ` loc₁ )) k )
  → ( k≥1 : suc zero ≤ k )
  → ( sr : Sem (lenSL ( n * nεn ` loc₂ )) k )
  → MGP ( ( m * nεm ` loc₁ ) ● ( n * nεn ` loc₂ ) ` loc₃ )
two★-MGP {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {k} sl k≥1 sr
  = zero-MGP (proj₁ zp) (proj₂ zp)
  where
  zp : Σ[ q ∈ NRP ( ( m * nεm ` loc₁ ) ● ( n * nεn ` loc₂ ) ` loc₃ ) ]
         ( keyN { ( m * nεm ` loc₁ ) ● ( n * nεn ` loc₂ ) ` loc₃ } q ≡ zero )
  zp = two★-zero-at {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {k} sl k≥1 sr
two∪-MGP : ∀ { m u n v : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ loc₄ loc₅ : ℕ }
  → MGP ( ( ( m * nεm ` loc₁ ) + u ` loc₂ )
        ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ )
two∪-MGP {m} {u} {n} {v} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
  = zero-MGP (proj₁ zp) (proj₂ zp)
  where
  zp : Σ[ q ∈ NRP
         ( ( ( m * nεm ` loc₁ ) + u ` loc₂ )
         ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ ) ]
         ( keyN
           { ( ( m * nεm ` loc₁ ) + u ` loc₂ )
           ● ( ( n * nεn ` loc₃ ) + v ` loc₄ ) ` loc₅ } q ≡ zero )
  zp = two∪-zero-pair {m} {u} {n} {v} {nεm} {nεn}
                      {loc₁} {loc₂} {loc₃} {loc₄} {loc₅}
-- THE GENERAL TWO-PUMP ZERO. Two regexes, each a star over an ε-free body
--   wrapped in an arbitrary context of concatenations and unions: the left
--   supplies the PAIR at any value its star realises (`★-pair-len` then
--   `lift`), the right supplies the two MEMBERS `k` apart (`realize` at `0`
--   and at `k`, then `fill`: the context adds the same number to both). The
--   shape assumptions of (46) and (47) are both instances, and so is a star
--   buried under a concatenation — the shape this whole chain was missing.
pump-cat-zero : ∀ { m n : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ : ℕ } { l r : RE } { k : ℕ }
  → ( cl : Ctx ( m * nεm ` loc₁ ) l )
  → ( cr : Ctx ( n * nεn ` loc₂ ) r )
  → ( sl : Sem (lenSL ( m * nεm ` loc₁ )) k )
  → ( k≥1 : suc zero ≤ k )
  → ( sr : Sem (lenSL ( n * nεn ` loc₂ )) k )
  → Σ[ q ∈ NRP ( l ● r ` loc₃ ) ] ( keyN { l ● r ` loc₃ } q ≡ zero )
pump-cat-zero {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {l} {r} {k}
              cl cr sl k≥1 sr
  = cat-zeroˡ {l} {r} {loc₃} (proj₁ lp) k (proj₂ lp) mem₀ memₖ apart
  where
  starₙ : RE
  starₙ = n * nεn ` loc₂
  starₘ : RE
  starₘ = m * nεm ` loc₁
  lq : NRP starₘ
  lq = proj₁ (★-pair-len {m} {nεm} {loc₁} {k} sl k≥1)
  lk : keyN { starₘ } lq ≡ k
  lk = proj₂ (★-pair-len {m} {nεm} {loc₁} {k} sl k≥1)
  lp : Σ[ p ∈ NRP l ] ( keyN { l } p ≡ k )
  lp = proj₁ (lift cl lq) , trans (proj₂ (lift cl lq)) lk
  r₀ : Σ[ u ∈ U starₙ ] ( lenU { starₙ } u ≡ zero )
  r₀ = realize starₙ zero ( [] , ( [] , nil ) )
  rₖ : Σ[ u ∈ U starₙ ] ( lenU { starₙ } u ≡ k )
  rₖ = realize starₙ k sr
  mem₀ : U r
  mem₀ = fill cr (proj₁ r₀)
  memₖ : U r
  memₖ = fill cr (proj₁ rₖ)
  mem₀-len : lenU { r } mem₀ ≡ ctx-len cr
  mem₀-len = trans (fill-len cr (proj₁ r₀))
             (trans (cong ( λ x → x + ctx-len cr ) (proj₂ r₀)) refl)
  apart : lenU { r } memₖ ≡ lenU { r } mem₀ + k
  apart = trans (fill-len cr (proj₁ rₖ))
    (trans (cong ( λ x → x + ctx-len cr ) (proj₂ rₖ))
      (trans (+-comm k (ctx-len cr))
             (cong ( λ x → x + k ) (sym mem₀-len))))
pump-cat-MGP : ∀ { m n : RE } { nεm : ε∉ m } { nεn : ε∉ n }
  { loc₁ loc₂ loc₃ : ℕ } { l r : RE } { k : ℕ }
  → ( cl : Ctx ( m * nεm ` loc₁ ) l )
  → ( cr : Ctx ( n * nεn ` loc₂ ) r )
  → ( sl : Sem (lenSL ( m * nεm ` loc₁ )) k )
  → ( k≥1 : suc zero ≤ k )
  → ( sr : Sem (lenSL ( n * nεn ` loc₂ )) k )
  → MGP ( l ● r ` loc₃ )
pump-cat-MGP {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {l} {r} {k}
             cl cr sl k≥1 sr
  = zero-MGP (proj₁ zp) (proj₂ zp)
  where
  zp : Σ[ q ∈ NRP ( l ● r ` loc₃ ) ] ( keyN { l ● r ` loc₃ } q ≡ zero )
  zp = pump-cat-zero {m} {n} {nεm} {nεn} {loc₁} {loc₂} {loc₃} {l} {r} {k}
                     cl cr sl k≥1 sr
-- PAIRS COME BACK DOWN TOO — THE CONVERSE OF `lift`. Everything above
--   BUILDS pairs upward through a context. The record audit needs the other
--   direction: is a pair of the WRAPPED regex a pair of the buried one? At
--   a side that offers NOTHING — no ordered pair, and one length for all its
--   trees (a single letter is the standing example) — yes, gap for gap: the
--   `seq₂` branch would be a pair INSIDE the side (absurd), and the `seq₁`
--   branch cancels because both side-halves weigh the same (`+-cancelʳ-≤`
--   for the order side, `[m+n]∸[m+o]≡n∸o` for the value). So at these
--   shapes the PAIR SPECTRUM of the wrapped factor is exactly that of the
--   buried star: `lift` + `★-pair-len` put every realised value `≥ 1` in as
--   a pair, `cap-●ˡ`/`cap-●ʳ` take every published pair out again.
noPair-$ : ∀ { c : Char } { loc : ℕ } ( u v : U ( $ c ` loc ) )
  → ¬ ( ( $ c ` loc ) GreedyOrder.⊢ u > v )
noPair-$ {c} {loc} u v (GreedyOrder.sub ())
flatLen-$ : ∀ { c : Char } { loc : ℕ } ( u v : U ( $ c ` loc ) )
  → lenU { $ c ` loc } u ≡ lenU { $ c ` loc } v
flatLen-$ (LetterU c₁) (LetterU c₂) = refl
cap-●ˡ : ∀ { h s : RE } { loc : ℕ }
  → ( nopair : ( u v : U s ) → ¬ ( s GreedyOrder.⊢ u > v ) )
  → ( flen : ( u v : U s ) → lenU { s } u ≡ lenU { s } v )
  → ( q : NRP ( h ● s ` loc ) )
  → Σ[ q′ ∈ NRP h ] ( keyN { h } q′ ≡ keyN { h ● s ` loc } q )
cap-●ˡ {h} {s} {loc} nopair flen
  ( (PairU {h} {s} {loc} u₁ u₂) ,
    ( (PairU {h} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₁ d₁)) , le ) ) )
  = ( u₁ , ( v₁ , ( d₁ , le′ ) ) ) , key-eq
  where
  raw₁ : lenU { h ● s ` loc } (PairU {h} {s} {loc} v₁ v₂)
       ≡ lenU { h } v₁ + lenU { s } v₂
  raw₁ = flat-PairU-len {h} {s} {loc} {v₁} {v₂}
  raw₂ : lenU { h ● s ` loc } (PairU {h} {s} {loc} u₁ u₂)
       ≡ lenU { h } u₁ + lenU { s } u₂
  raw₂ = flat-PairU-len {h} {s} {loc} {u₁} {u₂}
  fe : lenU { s } v₂ ≡ lenU { s } u₂
  fe = flen v₂ u₂
  le′ : lenU { h } v₁ ≤ lenU { h } u₁
  le′ = +-cancelʳ-≤ (lenU { s } u₂) (lenU { h } v₁) (lenU { h } u₁)
          (subst ( λ z → lenU { h } v₁ + z ≤ lenU { h } u₁ + lenU { s } u₂ )
             fe (subst₂ _≤_ raw₁ raw₂ le))
  key-eq : keyN { h } ( u₁ , ( v₁ , ( d₁ , le′ ) ) )
         ≡ keyN { h ● s ` loc }
             ( (PairU {h} {s} {loc} u₁ u₂) ,
             ( (PairU {h} {s} {loc} v₁ v₂) ,
             ( (GreedyOrder.sub (GreedyOrder.seq₁ d₁)) , le ) ) )
  key-eq = sym (trans (cong₂ _∸_ raw₂ raw₁)
    (trans (cong ( λ z → (lenU { h } u₁ + lenU { s } u₂) ∸
                       (lenU { h } v₁ + z) ) fe)
      (trans (cong₂ _∸_ (+-comm (lenU { h } u₁) (lenU { s } u₂))
                      (+-comm (lenU { h } v₁) (lenU { s } u₂)))
             ([m+n]∸[m+o]≡n∸o (lenU { s } u₂) (lenU { h } u₁)
                             (lenU { h } v₁)))))
cap-●ˡ {h} {s} {loc} nopair flen
  ( (PairU {h} {s} {loc} u₁ u₂) ,
    ( (PairU {h} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₂ e d₂)) , le ) ) )
  = ⊥-elim (nopair u₂ v₂ d₂)
cap-●ʳ : ∀ { l s : RE } { loc : ℕ }
  → ( nopair : ( u v : U l ) → ¬ ( l GreedyOrder.⊢ u > v ) )
  → ( flen : ( u v : U l ) → lenU { l } u ≡ lenU { l } v )
  → ( q : NRP ( l ● s ` loc ) )
  → Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ keyN { l ● s ` loc } q )
cap-●ʳ {l} {s} {loc} nopair flen
  ( (PairU {l} {s} {loc} u₁ u₂) ,
    ( (PairU {l} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₁ d₁)) , le ) ) )
  = ⊥-elim (nopair u₁ v₁ d₁)
cap-●ʳ {l} {s} {loc} nopair flen
  ( (PairU {l} {s} {loc} u₁ u₂) ,
    ( (PairU {l} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₂ e d₂)) , le ) ) )
  = ( u₂ , ( v₂ , ( d₂ , le′ ) ) ) , key-eq
  where
  raw₁ : lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ v₂)
       ≡ lenU { l } v₁ + lenU { s } v₂
  raw₁ = flat-PairU-len {l} {s} {loc} {v₁} {v₂}
  raw₂ : lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ u₂)
       ≡ lenU { l } u₁ + lenU { s } u₂
  raw₂ = flat-PairU-len {l} {s} {loc} {u₁} {u₂}
  fe : lenU { l } v₁ ≡ lenU { l } u₁
  fe = flen v₁ u₁
  le′ : lenU { s } v₂ ≤ lenU { s } u₂
  le′ = +-cancelˡ-≤ (lenU { l } u₁) (lenU { s } v₂) (lenU { s } u₂)
          (subst ( λ z → z + lenU { s } v₂ ≤ lenU { l } u₁ + lenU { s } u₂ )
             fe (subst₂ _≤_ raw₁ raw₂ le))
  key-eq : keyN { s } ( u₂ , ( v₂ , ( d₂ , le′ ) ) )
         ≡ keyN { l ● s ` loc }
             ( (PairU {l} {s} {loc} u₁ u₂) ,
             ( (PairU {l} {s} {loc} v₁ v₂) ,
             ( (GreedyOrder.sub (GreedyOrder.seq₂ e d₂)) , le ) ) )
  key-eq = sym (trans (cong₂ _∸_ raw₂ raw₁)
    (trans (cong ( λ z → (lenU { l } u₁ + lenU { s } u₂) ∸
                       (z + lenU { s } v₂) ) fe)
           ([m+n]∸[m+o]≡n∸o (lenU { l } u₁) (lenU { s } u₂)
                           (lenU { s } v₂))))
-- THE FULL INVERSION: EVERY PAIR, NOT ONLY PAIRS OF FEATURELESS SIDES.
--   `cap-●ˡ`/`cap-●ʳ` needed the other side EMPTY of pairs; the honest
--   statement for a pair-carrying side is a DISJUNCTION, and it is exactly
--   the case tree of the order at the constructor — nothing else is added:
--   at `●` every pair is `seq₁` (a left DERIVATION plus two right members,
--   the two-dimensional shape: gap = a left pair and a right member-length
--   difference) or `seq₂` (the left halves equal, a pair of the right);
--   at `+` every pair is `choice-ll`, `choice-rr`, or the cross `choice-lr`
--   (two unrelated members, one per branch — a cross PAIR, no descent).
--   `inv-cat-pair`/`inv-+-der` run that case tree; the descent is the pair
--   SPECTRUM in the form the descriptor computes with: sums over a side's
--   pairs, and the union of two sides' MEMBER sets at `choice-lr`.
data Inv-● : ( l s : RE ) { loc : ℕ }
  → ( Q : NRP ( l ● s ` loc ) ) → Set where
  seq₁ : ∀ { l s : RE } { loc : ℕ }
    → ( u₁ v₁ : U l ) → ( der : l GreedyOrder.⊢ u₁ > v₁ )
    → ( w₁ w₀ : U s )
    → ( le : lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ w₀)
           ≤ lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ w₁) )
    → Inv-● l s ( ( PairU {l} {s} {loc} u₁ w₁ ) ,
        ( ( PairU {l} {s} {loc} v₁ w₀ ) ,
        ( GreedyOrder.sub (GreedyOrder.seq₁ der) , le ) ) )
  seq₂ : ∀ { l s : RE } { loc : ℕ }
    → ( u₁ v₁ : U l ) → ( e : u₁ ≡ v₁ )
    → ( u₂ v₂ : U s ) → ( der : s GreedyOrder.⊢ u₂ > v₂ )
    → ( le : lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ v₂)
           ≤ lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ u₂) )
    → Inv-● l s ( ( PairU {l} {s} {loc} u₁ u₂ ) ,
        ( ( PairU {l} {s} {loc} v₁ v₂ ) ,
        ( GreedyOrder.sub (GreedyOrder.seq₂ e der) , le ) ) )
inv-cat-pair : ∀ { l s : RE } { loc : ℕ }
  → ( Q : NRP ( l ● s ` loc ) )
  → Inv-● l s Q
inv-cat-pair {l} {s} {loc}
  ( (PairU {l} {s} {loc} u₁ w₁) ,
    ( (PairU {l} {s} {loc} v₁ w₀) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₁ der)) , le ) ) )
  = seq₁ u₁ v₁ der w₁ w₀ le
inv-cat-pair {l} {s} {loc}
  ( (PairU {l} {s} {loc} u₁ u₂) ,
    ( (PairU {l} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₂ e der)) , le ) ) )
  = seq₂ u₁ v₁ e u₂ v₂ der le
data Inv-+ : ( l s : RE ) { loc : ℕ }
  → ( u v : U ( l + s ` loc ) )
  → ( ( l + s ` loc ) GreedyOrder.⊢ u > v ) → Set where
  ll : ∀ { l s : RE } { loc : ℕ } ( u₁ v₁ : U l )
    → ( der : l GreedyOrder.⊢ u₁ > v₁ )
    → Inv-+ l s (LeftU {l} {s} {loc} u₁) (LeftU {l} {s} {loc} v₁)
        (GreedyOrder.sub (GreedyOrder.choice-ll der))
  rr : ∀ { l s : RE } { loc : ℕ } ( u₂ v₂ : U s )
    → ( der : s GreedyOrder.⊢ u₂ > v₂ )
    → Inv-+ l s (RightU {l} {s} {loc} u₂) (RightU {l} {s} {loc} v₂)
        (GreedyOrder.sub (GreedyOrder.choice-rr der))
  lr : ∀ { l s : RE } { loc : ℕ } ( u₁ : U l ) ( v₂ : U s )
    → Inv-+ l s (LeftU {l} {s} {loc} u₁) (RightU {l} {s} {loc} v₂)
        (GreedyOrder.sub GreedyOrder.choice-lr)
inv-+-der : ∀ { l s : RE } { loc : ℕ }
  → ( u v : U ( l + s ` loc ) )
  → ( der : ( l + s ` loc ) GreedyOrder.⊢ u > v )
  → Inv-+ l s u v der
inv-+-der {l} {s} {loc} (LeftU {l} {s} {loc} u₁) (LeftU {l} {s} {loc} v₁)
  (GreedyOrder.sub (GreedyOrder.choice-ll der)) = ll u₁ v₁ der
inv-+-der {l} {s} {loc} (RightU {l} {s} {loc} u₂) (RightU {l} {s} {loc} v₂)
  (GreedyOrder.sub (GreedyOrder.choice-rr der)) = rr u₂ v₂ der
inv-+-der {l} {s} {loc} (LeftU {l} {s} {loc} u₁) (RightU {l} {s} {loc} v₂)
  (GreedyOrder.sub GreedyOrder.choice-lr) = lr u₁ v₂
inv-+-der {l} {s} {loc} (RightU {l} {s} {loc} u₂) (LeftU {l} {s} {loc} v₁)
  (GreedyOrder.sub ())
-- THE DESCENT CODE: WHAT THE FULL INVERSION MEANS ARITHMETICALLY. At a
--   concatenation, a `seq₁` pair splits into TWO ONE-DIMENSIONAL PIECES —
--   the gap of its left pair and the length difference of its right
--   MEMBERS — and these mix: the published gap is zero exactly when the
--   two agree. `mix-●` reports those two numbers, `nothing` for a `seq₂`
--   pair (those come down through `cap-●ˡ` untouched); `mix-+` reports
--   which SIDE a union pair descends to, `nothing` for the cross.
mix-● : ( l s : RE ) { loc : ℕ }
  → ( Q : NRP ( l ● s ` loc ) ) → Maybe (ℕ × ℕ)
mix-● l s Q with inv-cat-pair Q
... | seq₁ u₁ v₁ der w₁ w₀ le
  = just ( (lenU { l } u₁ ∸ lenU { l } v₁) , (lenU { s } w₀ ∸ lenU { s } w₁) )
... | seq₂ u₁ v₁ e u₂ v₂ der le = nothing
mix-+ : ( l s : RE ) { loc : ℕ }
  → ( u v : U ( l + s ` loc ) )
  → ( ( l + s ` loc ) GreedyOrder.⊢ u > v ) → Maybe ℕ
mix-+ l s u v der with inv-+-der u v der
... | ll u₁ v₁ der′ = just 0
... | rr u₂ v₂ der′ = just 1
... | lr u₁ v₂ = nothing
--   `arm-★` reads a star pair's DERIVATION SPINE directly: `0` when it
--   ends in the collapsing `star-cons-nil` arm (a pure non-empty forest —
--   the `★-der-diff` shape), `1` when a real pair of the BODY is needed
--   at some head; equal-head `star-tail` steps just recurse. `mix-★`
--   applies it to the derivation slot of a published record.
arm-★ : ∀ { m : RE } { nε : ε∉ m } { loc : ℕ }
  → { xs ys : List ( U m ) }
  → ( d : ( m * nε ` loc ) GreedyOrder.⊢ ListU {m} {nε} {loc} xs
        > ListU {m} {nε} {loc} ys )
  → Maybe ℕ
arm-★ {xs = []} {ys = (w ∷ ys₂)} (GreedyOrder.sub ())
arm-★ {xs = (v ∷ xs₂)} {ys = (v ∷ ys₂)}
  (GreedyOrder.sub (GreedyOrder.star-tail refl d₂)) = arm-★ d₂
arm-★ {xs = (v₁ ∷ xs₂)} {ys = (v₂ ∷ ys₂)}
  (GreedyOrder.sub (GreedyOrder.star-head der)) = just 1
arm-★ {xs = (v ∷ xs₂)} {ys = []}
  (GreedyOrder.sub GreedyOrder.star-cons-nil) = just 0
mix-★ : ( m : RE ) { nε : ε∉ m } { loc : ℕ }
  → ( Q : NRP ( m * nε ` loc ) ) → Maybe ℕ
mix-★ m {nε} {loc} ( ( ListU {m} {nε} {loc} xs ,
    ( ListU {m} {nε} {loc} ys , ( d , le ) ) ) ) = arm-★ d
Cat-Zero : ( l s : RE ) { loc : ℕ }
  → ( Q : NRP ( l ● s ` loc ) ) → Set
Cat-Zero l s {loc} Q = ( Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) )
  ⊎ ( Σ[ u₁ ∈ U l ] Σ[ v₁ ∈ U l ] Σ[ w₁ ∈ U s ] Σ[ w₀ ∈ U s ]
        ( l GreedyOrder.⊢ u₁ > v₁ ×
          lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ w₁)
          ≡ lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ w₀) ) )
cat-zero-arms : ∀ { l s : RE } { loc : ℕ }
  → ( Q : NRP ( l ● s ` loc ) )
  → keyN { l ● s ` loc } Q ≡ zero → Cat-Zero l s Q
cat-zero-arms {l} {s} {loc}
  ( ( (PairU {l} {s} {loc} u₁ w₁) ,
    ( (PairU {l} {s} {loc} v₁ w₀) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₁ der)) , le ) ) ) ) k0
  = inj₂ ( u₁ , ( v₁ , ( w₁ , ( w₀
    , ( der , ≤-antisym (m∸n≡0⇒m≤n k0) le ) ) ) ) )
cat-zero-arms {l} {s} {loc}
  ( ( (PairU {l} {s} {loc} u₁ u₂) ,
    ( (PairU {l} {s} {loc} v₁ v₂) ,
    ( (GreedyOrder.sub (GreedyOrder.seq₂ e der)) , le ) ) ) ) k0
  = inj₁ ( ( u₂ , ( v₂ , ( der , le′ ) ) ) , key′ )
  where
  raw₁ : lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ v₂)
       ≡ lenU { l } v₁ + lenU { s } v₂
  raw₁ = flat-PairU-len {l} {s} {loc} {v₁} {v₂}
  raw₂ : lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ u₂)
       ≡ lenU { l } u₁ + lenU { s } u₂
  raw₂ = flat-PairU-len {l} {s} {loc} {u₁} {u₂}
  fe : lenU { l } v₁ ≡ lenU { l } u₁
  fe = cong (lenU { l }) (sym e)
  le′ : lenU { s } v₂ ≤ lenU { s } u₂
  le′ = +-cancelˡ-≤ (lenU { l } u₁) (lenU { s } v₂) (lenU { s } u₂)
          (subst ( λ z → z + lenU { s } v₂ ≤ lenU { l } u₁
                             + lenU { s } u₂ )
             fe (subst₂ _≤_ raw₁ raw₂ le))
  key′ : lenU { s } u₂ Nat.∸ lenU { s } v₂ ≡ zero
  key′ = trans (sym ([m+n]∸[m+o]≡n∸o (lenU { l } u₁) (lenU { s } u₂)
                        (lenU { s } v₂)))
         (subst ( λ z → ( lenU { l } u₁ + lenU { s } u₂ )
                     Nat.∸ ( z + lenU { s } v₂ ) ≡ zero ) fe
           (subst ( λ w → w ≡ zero ) (cong₂ _∸_ raw₂ raw₁) k0))
-- THE CRITERION, DESCRIPTOR-DRIVEN: the mixed zero at a cat whose left
--   side is a STAR. The inputs are exactly the facts the corpus computes
--   about the two sides: `k` a realized length of the body — giving the
--   star pair `[ w ]` vs `[]` at gap `k` through `realize` and
--   `star-cons-nil` — and `B`, `D` realized member lengths of the right
--   with `B + k ≡ D`. The length equation `mix-zero` needs is then pure
--   arithmetic on realized lengths. At (39)'s counterexample cat the
--   inputs ARE the (52) descriptor bits, turned into witnesses by
--   `MinGap.from-yes` (`SumTests §7 (55)`).
★-mix-zero : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( k B D : ℕ )
  → ( sk : Sem (lenSL r) k )
  → ( sB : Sem (lenSL s) B )
  → ( sD : Sem (lenSL s) D )
  → ( eq : B + k ≡ D )
  → MGP ( ( r * nε ` loc ) ● s ` loc₂ )
★-mix-zero {r} {s} {nε} {loc} {loc₂} k B D sk sB sD eq
  = zero-MGP q q0
  where
  cat : RE
  cat = ( r * nε ` loc ) ● s ` loc₂
  rw : Σ[ u ∈ U r ] ( lenU {r} u ≡ k )
  rw = realize r k sk
  w : U r
  w = proj₁ rw
  ew : lenU { r } w ≡ k
  ew = proj₂ rw
  rb : Σ[ u ∈ U s ] ( lenU {s} u ≡ B )
  rb = realize s B sB
  w₁ : U s
  w₁ = proj₁ rb
  eB : lenU { s } w₁ ≡ B
  eB = proj₂ rb
  rd : Σ[ u ∈ U s ] ( lenU {s} u ≡ D )
  rd = realize s D sD
  w₀ : U s
  w₀ = proj₁ rd
  eD : lenU { s } w₀ ≡ D
  eD = proj₂ rd
  t₁ : U ( r * nε ` loc )
  t₁ = ListU {r} {nε} {loc} (w ∷ [])
  t₂ : U ( r * nε ` loc )
  t₂ = ListU {r} {nε} {loc} []
  der : ( r * nε ` loc ) GreedyOrder.⊢ t₁ > t₂
  der = GreedyOrder.sub
          (GreedyOrder.star-cons-nil {r} {loc} {nε} {w} {[]})
  l1 : lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₁ w₁)
     ≡ lenU { r * nε ` loc } t₁ + lenU { s } w₁
  l1 = flat-PairU-len {r * nε ` loc} {s} {loc₂} {t₁} {w₁}
  l2 : lenU { r * nε ` loc } t₁ ≡ lenU { r } w + zero
  l2 = len-ListU {r} {nε} {loc} (w ∷ [])
  l3 : lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₂ w₀)
     ≡ lenU { r * nε ` loc } t₂ + lenU { s } w₀
  l3 = flat-PairU-len {r * nε ` loc} {s} {loc₂} {t₂} {w₀}
  eL : lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₁ w₁)
     ≡ ( k + zero ) + B
  eL = trans (trans (trans l1
           (cong ( λ z → z + lenU { s } w₁ ) l2))
           (cong ( λ z → ( z + zero ) + lenU { s } w₁ ) ew))
       (cong ( λ z → ( k + zero ) + z ) eB)
  eR : lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₂ w₀)
     ≡ lenU { s } w₀
  eR = trans l3
       (cong ( λ z → z + lenU { s } w₀ )
             (len-ListU {r} {nε} {loc} []))
  ar : ( k + zero ) + B ≡ lenU { s } w₀
  ar = trans (trans (trans (cong ( λ z → z + B ) (+-identityʳ k))
                            (+-comm k B))
                    eq)
             (sym eD)
  eq′ : lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₁ w₁)
      ≡ lenU { cat } (PairU {r * nε ` loc} {s} {loc₂} t₂ w₀)
  eq′ = trans eL (trans ar (sym eR))
  q : NRP ( ( r * nε ` loc ) ● s ` loc₂ )
  q = mix-zero t₁ t₂ w₁ w₀ der eq′
  q0 : keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero
  q0 = mix-zero-key {r * nε ` loc} {s} {loc₂} t₁ t₂ w₁ w₀ der eq′
pump-step : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( q B : ℕ )
  → ( v : U r ) ( ws : List ( U r ) )
  → ( tq : Tot (map (lenU {r}) (v ∷ ws)) q )
  → ( w₁ w₀ : U s )
  → ( eB : lenU { s } w₁ ≡ B )
  → ( eD : lenU { s } w₀ ≡ B + q )
  → MGP ( ( r * nε ` loc ) ● s ` loc₂ )
pump-step {r} {s} {nε} {loc} {loc₂} q B v ws tq w₁ w₀ eB eD
  = zero-MGP ( proj₁ pp ) ( proj₂ pp )
  where pp = pump-pair {r} {s} {nε} {loc} {loc₂} q B v ws tq w₁ w₀ eB eD
pump-★-zero : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( q B : ℕ )
  → ( q<0 : suc zero ≤ q )
  → ( sk : Sem (lenSL (r * nε ` loc)) q )
  → ( sB : Sem (lenSL s) B )
  → ( cq : Closed (lenSL s) q )
  → MGP ( ( r * nε ` loc ) ● s ` loc₂ )
pump-★-zero {r} {s} {nε} {loc} {loc₂} q B q<0
  ( xs , ( ap , tot ) ) sB cq
  with realize-Tot r (realize r) xs ap tot
... | ( [] , tot′ )
  = ⊥-elim (¬1≤0 (subst ( suc zero ≤_ )
             (Tot-unique tot′ (Tot-wlen { r } [])) q<0))
... | ( (v ∷ ws) , tot′ )
  = pump-step q B v ws tot′ w₁ w₀ eB eD
  where
  rb : Σ[ u ∈ U s ] ( lenU {s} u ≡ B )
  rb = realize s B sB
  w₁ : U s
  w₁ = proj₁ rb
  eB : lenU { s } w₁ ≡ B
  eB = proj₂ rb
  rc : Σ[ u ∈ U s ] ( lenU {s} u ≡ B + q )
  rc = realize s (B + q) (cq B sB)
  w₀ : U s
  w₀ = proj₁ rc
  eD : lenU { s } w₀ ≡ B + q
  eD = proj₂ rc
-- THE NO SIDE, LENGTH FORM. At a star over a body with NO ordered pair
--   (a single letter is the standing example) and members of weight
--   ≥ 1, no ORDER pair relates trees of equal length: the `nil` arm's
--   gap is the forest's weight (`lb` gives ≥ 1 against the empty
--   forest's 0); the `head` arm would BE a body pair (absurd); equal
--   `tail` heads cancel (`+-cancelˡ-≡`) and the claim recurses on the
--   derivation. This is what refutes the mixed arm of `cat-zero-arms`
--   when the right side contributes equal-length members only — a
--   letter does — and it is the first NO-side result of the criterion
--   line: (56) said WHEN a zero exists; this says WHEN ONE CANNOT.
★-neq-len : ∀ { r : RE } { nε : ε∉ r } { loc : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( u v : U ( r * nε ` loc ) )
  → ( d : ( r * nε ` loc ) GreedyOrder.⊢ u > v )
  → lenU { r * nε ` loc } u ≡ lenU { r * nε ` loc } v → ⊥
★-neq-len {r} {nε} {loc} nopair lb
  ( ListU {r} {nε} {loc} [] ) v ( GreedyOrder.sub () )
★-neq-len {r} {nε} {loc} nopair lb
  ( ListU {r} {nε} {loc} ( x ∷ xs ) ) ( ListU {r} {nε} {loc} [] )
  ( GreedyOrder.sub ( GreedyOrder.star-cons-nil {r} {loc} {nε} {x} {xs} ) )
  = λ eq → ¬1≤0
      ( subst ( suc zero ≤_ )
          (trans (sym (len-ListU {r} {nε} {loc} (x ∷ xs)))
             (trans eq refl))
          (≤-trans (lb x) (m≤m+n (lenU { r } x) (wlen { r } xs))) )
★-neq-len {r} {nε} {loc} nopair lb
  ( ListU {r} {nε} {loc} ( x₁ ∷ xs ) ) ( ListU {r} {nε} {loc} ( x₂ ∷ ys ) )
  ( GreedyOrder.sub ( GreedyOrder.star-head d₀ ) )
  = λ _ → nopair x₁ x₂ d₀
★-neq-len {r} {nε} {loc} nopair lb
  ( ListU {r} {nε} {loc} ( x ∷ xs ) ) ( ListU {r} {nε} {loc} ( x ∷ ys ) )
  ( GreedyOrder.sub ( GreedyOrder.star-tail refl d₂ ) )
  = λ eq → ★-neq-len nopair lb
      ( ListU {r} {nε} {loc} xs ) ( ListU {r} {nε} {loc} ys ) d₂
      ( trans (len-ListU {r} {nε} {loc} xs)
          (trans ( +-cancelˡ-≡ (lenU { r } x) (wlen { r } xs) (wlen { r } ys)
                   (subst₂ ( λ p q → p ≡ q )
                      (len-ListU {r} {nε} {loc} (x ∷ xs))
                      (len-ListU {r} {nε} {loc} (x ∷ ys)) eq ))
            (sym (len-ListU {r} {nε} {loc} ys))) )
-- and the NRP form: a zero GAP is an equal-length pair (the record's
--   own inequality plus `m∸n≡0⇒m≤n`, as in `cat-zero-arms`).
★-nozero : ∀ { r : RE } { nε : ε∉ r } { loc : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ¬ ( Σ[ q ∈ NRP ( r * nε ` loc ) ] ( keyN { r * nε ` loc } q ≡ zero ) )
★-nozero {r} {nε} {loc} nopair lb
  ( ( ListU u₁ , ( ListU u₂ , ( (GreedyOrder.sub d) , le ) ) ) , q0 )
  = ★-neq-len nopair lb ( ListU u₁ ) ( ListU u₂ )
      ( GreedyOrder.sub d )
      ( sym ( ≤-antisym le (m∸n≡0⇒m≤n q0) ) )
rep-forests : ( n : ℕ ) → ∀ { r : RE } → ( v : U r ) → List ( U r )
rep-forests zero    v = []
rep-forests ( suc n ) v = v ∷ rep-forests n v
rep-Tot-f : ∀ { r : RE } → ( n : ℕ ) → ( v : U r )
  → Tot ( map (lenU { r }) (rep-forests n v) ) ( n * lenU { r } v )
rep-Tot-f { r } zero    v = nil
rep-Tot-f { r } ( suc n ) v
  = subst ( λ z → Tot ( map (lenU { r }) ( v ∷ rep-forests n v ) ) z )
      ( sym (suc-*-≡ n (lenU { r } v) ))
      ( cons ( rep-Tot-f { r } n v ) )
★-★-zero-suc : ∀ ( r s : RE ) { nεr : ε∉ r } { nεs : ε∉ s }
  { loc loc₂ loc₃ : ℕ }
  → ( x m k : ℕ )
  → ( sk : Sem (lenSL r) x )
  → ( sy : Sem (lenSL s) (suc m) )
  → ( eq : x * suc m ≡ k )
  → MGP ( ( r * nεr ` loc ) ● ( s * nεs ` loc₂ ) ` loc₃ )
★-★-zero-suc r s { nεr } { nεs } { loc } { loc₂ } { loc₃ }
  x m k sk sy eq
  = pump-step { r = r } { s = s * nεs ` loc₂ }
      { nε = nεr } { loc = loc } { loc₂ = loc₃ }
      k zero v ( rep-forests m v ) tq w₁ w₀ eB eD
  where
  rv : Σ[ u ∈ U r ] ( lenU {r} u ≡ x )
  rv = realize r x sk
  v : U r
  v = proj₁ rv
  ev : lenU { r } v ≡ x
  ev = proj₂ rv
  sw : Σ[ u ∈ U s ] ( lenU {s} u ≡ suc m )
  sw = realize s (suc m) sy
  w : U s
  w = proj₁ sw
  ew : lenU { s } w ≡ suc m
  ew = proj₂ sw
  tq : Tot ( map (lenU { r }) ( v ∷ rep-forests m v ) ) k
  tq = subst ( λ z → Tot ( map (lenU { r })
               ( v ∷ rep-forests m v ) ) z )
       ( trans (trans (cong ( suc m Nat.*_ ) ev)
                      (*-comm ( suc m ) x ))
         eq )
       ( rep-Tot-f ( suc m ) v )
  w₁ : U ( s * nεs ` loc₂ )
  w₁ = ListU { s } { nεs } { loc₂ } []
  eB : lenU { s * nεs ` loc₂ } w₁ ≡ zero
  eB = refl
  w₀ : U ( s * nεs ` loc₂ )
  w₀ = ListU { s } { nεs } { loc₂ } ( rep-forests x w )
  eD : lenU { s * nεs ` loc₂ } w₀ ≡ zero + k
  eD = trans (len-ListU { s } { nεs } { loc₂ } ( rep-forests x w ))
       ( trans (sym (Tot-unique (rep-Tot-f x w)
                       (Tot-wlen { s } ( rep-forests x w ))))
         ( trans (cong ( λ z → x Nat.* z ) ew)
           ( trans eq (sym (trans (+-comm zero k) (+-identityʳ k)))) ) )
★-★-zero : ∀ ( r s : RE ) { nεr : ε∉ r } { nεs : ε∉ s }
  { loc loc₂ loc₃ : ℕ }
  → ( x y k : ℕ )
  → ( sk : Sem (lenSL r) x )
  → ( sy : Sem (lenSL s) y )
  → ( k<0 : suc zero ≤ k )
  → ( eq : x * y ≡ k )
  → MGP ( ( r * nεr ` loc ) ● ( s * nεs ` loc₂ ) ` loc₃ )
★-★-zero r s { nεr } { nεs } { loc } { loc₂ } { loc₃ }
  x y k sk sy k<0 eq
  with y
... | zero
  = ⊥-elim (¬1≤0 (subst ( suc zero ≤_ )
             (trans (sym eq) (*-zeroʳ x)) k<0))
... | suc m = ★-★-zero-suc r s x m k sk sy eq
-- THE EXACT ZERO-CASES AT A STAR-LEFT CAT. (54) classified a zero pair
--   of `l ● s` into the two arms; under a PAIR-FREE body (nopair) the
--   left arm refines to arithmetic: every order pair of the star has
--   its loser no longer (`★-ge-len` — `nil` is `0 ≤ _`, `head` is
--   absurd, equal `tail` heads cancel and recurse), and its gap is
--   NON-NEGATIVE and NON-ZERO (`★-neq-len`), so a zero pair of the cat
--   yields `k ≥ 1`, a star pair of gap `k`, and two right members whose
--   lengths differ by `k` — exactly the data `pump-step` consumes
--   (`★-zero-if` turns an NRP star pair into the forest form via
--   `★-forest`: with nopair, every derivation bottoms in `nil`, equal
--   heads cancel, and the bottom forest carries the gap). Read together:
--   ZERO at `r★ ● s` ⟺ (right has a zero pair) ∨ (a star gap meets a
--   right member-difference) — the characterization the decision
--   procedure will consume.
★-ge-len : ∀ { r : RE } { nε : ε∉ r } { loc : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( u v : U ( r * nε ` loc ) )
  → ( d : ( r * nε ` loc ) GreedyOrder.⊢ u > v )
  → lenU { r * nε ` loc } v ≤ lenU { r * nε ` loc } u
★-ge-len nopair ( ListU [] ) v ( GreedyOrder.sub () )
★-ge-len nopair ( ListU ( x ∷ xs ) ) ( ListU [] )
  ( GreedyOrder.sub ( GreedyOrder.star-cons-nil {r} {loc} {nε} {x} {xs} ) )
  = z≤n
★-ge-len nopair ( ListU ( x₁ ∷ xs ) ) ( ListU ( x₂ ∷ ys ) )
  ( GreedyOrder.sub ( GreedyOrder.star-head d₀ ) )
  = ⊥-elim ( nopair x₁ x₂ d₀ )
★-ge-len {r} {nε} {loc} nopair
  ( ListU ( x ∷ xs ) ) ( ListU ( x ∷ ys ) )
  ( GreedyOrder.sub ( GreedyOrder.star-tail refl d₂ ) )
  = subst₂ ( λ p q → p ≤ q )
      ( sym ( len-ListU {r} {nε} {loc} (x ∷ ys) ) )
      ( sym ( len-ListU {r} {nε} {loc} (x ∷ xs) ) )
      ( +-monoʳ-≤ ( lenU { r } x )
          ( subst₂ ( λ p q → p ≤ q )
              ( len-ListU {r} {nε} {loc} ys )
              ( len-ListU {r} {nε} {loc} xs )
              ( ★-ge-len nopair ( ListU xs ) ( ListU ys ) d₂ ) ) )
nz⇒1≤ : ∀ { n : ℕ } → ( n ≡ zero → ⊥ ) → suc zero ≤ n
nz⇒1≤ { zero }  h = ⊥-elim (h refl)
nz⇒1≤ { suc _ } _ = s≤s z≤n
-- the transport chain of (⟹), on its own: the length equation of a
--   cat pair, solved for the right member's length:
--   D ≡ (C+D)∸C ≡ (A+B)∸C ≡ (B+A)∸C ≡ (B+(A∸C)+C)∸C ≡ B+(A∸C).
cat-eq : ∀ { l s : RE } { loc : ℕ }
  → ( u₁ v₁ : U l ) ( w₁ w₀ : U s )
  → ( le : lenU { l } v₁ ≤ lenU { l } u₁ )
  → ( eq : lenU { l ● s ` loc } (PairU {l} {s} {loc} u₁ w₁)
          ≡ lenU { l ● s ` loc } (PairU {l} {s} {loc} v₁ w₀) )
  → lenU { s } w₀ ≡ lenU { s } w₁ + ( lenU { l } u₁ ∸ lenU { l } v₁ )
cat-eq {l} {s} {loc} u₁ v₁ w₁ w₀ le eq
  = trans (sym (m+n∸m≡n (lenU { l } v₁) (lenU { s } w₀)))
    ( trans (cong ( λ z → z ∸ lenU { l } v₁ )
              ( sym (trans (sym (flat-PairU-len {l} {s} {loc}
                                        {u₁} {w₁}))
                     (trans eq (flat-PairU-len {l} {s} {loc}
                                       {v₁} {w₀})))))
      ( trans (cong ( λ z → z ∸ lenU { l } v₁ )
                (+-comm ( lenU { l } u₁ ) ( lenU { s } w₁ )))
        ( trans (cong ( λ z → ( lenU { s } w₁ + z ) ∸ lenU { l } v₁ )
                  ( sym (m∸n+n≡m le) ))
          ( trans (cong ( λ z → z ∸ lenU { l } v₁ )
                    ( sym (+-assoc ( lenU { s } w₁ )
                          ( lenU { l } u₁ ∸ lenU { l } v₁ )
                          ( lenU { l } v₁ ))))
            ( m+n∸n≡m ( lenU { s } w₁
                 + ( lenU { l } u₁ ∸ lenU { l } v₁ ) )
                 ( lenU { l } v₁ ) ) ) ) ) )
-- (⟹) EVERY ZERO PAIR MEETS: under nopair + lb, a zero pair of the cat
--   is either a zero pair of the right, or gives `k ≥ 1`, a star pair of
--   gap `k` (the order pair's own trees — its loser is not longer, by
--   `★-ge-len`), and two right members whose lengths differ by `k`. The
--   arithmetic is one transport chain on the length equation:
--   D ≡ (C+D)∸C ≡ (A+B)∸C ≡ (B+A)∸C ≡ (B+(A∸C)+C)∸C ≡ B+(A∸C).
★-zero-cases : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( q : NRP ( ( r * nε ` loc ) ● s ` loc₂ ) )
  → keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero
  → ( Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) )
  ⊎ ( Σ[ k ∈ ℕ ] ( suc zero ≤ k ×
        Σ[ q₂ ∈ NRP ( r * nε ` loc ) ]
          ( keyN { r * nε ` loc } q₂ ≡ k ×
            Σ[ w₁ ∈ U s ] Σ[ w₀ ∈ U s ]
              ( lenU { s } w₀ ≡ lenU { s } w₁ + k ) ) ) )
meet-from-arm : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( u₁ v₁ : U ( r * nε ` loc ) )
  → ( der : ( r * nε ` loc ) GreedyOrder.⊢ u₁ > v₁ )
  → ( w₁ w₀ : U s )
  → ( eq : lenU { ( r * nε ` loc ) ● s ` loc₂ }
             (PairU {r * nε ` loc} {s} {loc₂} u₁ w₁)
          ≡ lenU { ( r * nε ` loc ) ● s ` loc₂ }
             (PairU {r * nε ` loc} {s} {loc₂} v₁ w₀) )
  → ( Σ[ k ∈ ℕ ] ( suc zero ≤ k ×
      Σ[ q₂ ∈ NRP ( r * nε ` loc ) ]
        ( keyN { r * nε ` loc } q₂ ≡ k ×
          Σ[ w₁′ ∈ U s ] Σ[ w₀′ ∈ U s ]
            ( lenU { s } w₀′ ≡ lenU { s } w₁′ + k ) ) ) )
meet-from-arm {r} {s} {nε} {loc} {loc₂} nopair lb u₁ v₁ der w₁ w₀ eq
  = ( lenU { r * nε ` loc } u₁ ∸ lenU { r * nε ` loc } v₁ ,
      ( nz⇒1≤ nz ,
      ( ( u₁ , ( v₁ , ( der , ge ) ) ) ,
        ( keyN≡ , ( w₁ , ( w₀ ,
            cat-eq { r * nε ` loc } { s } { loc₂ }
                   u₁ v₁ w₁ w₀ ge eq ) ) ) ) ) )
  where
  ge : lenU { r * nε ` loc } v₁ ≤ lenU { r * nε ` loc } u₁
  ge = ★-ge-len nopair u₁ v₁ der
  nz : ( lenU { r * nε ` loc } u₁
        ∸ lenU { r * nε ` loc } v₁ ≡ zero → ⊥ )
  nz eq0 = ★-neq-len nopair lb u₁ v₁ der
             ( sym ( ≤-antisym ge (m∸n≡0⇒m≤n eq0)) )
  keyN≡ : keyN { r * nε ` loc }
            ( u₁ , ( v₁ , ( der , ge ) ) )
       ≡ lenU { r * nε ` loc } u₁ ∸ lenU { r * nε ` loc } v₁
  keyN≡ = refl
★-zero-cases {r} {s} {nε} {loc} {loc₂} nopair lb q k0
  with cat-zero-arms { r * nε ` loc } { s } { loc₂ } q k0
... | inj₁ ( q′ , k0′ ) = inj₁ ( q′ , k0′ )
... | inj₂ ( u₁ , ( v₁ , ( w₁ , ( w₀ , ( der , eq ) ) ) ) )
  = inj₂ ( meet-from-arm { r } { s } { nε } { loc }
             { loc₂ } nopair lb u₁ v₁ der w₁ w₀ eq )
-- THE RIGID-RIGHT NO SIDE, GENERALIZING (57): when every member of the
--   right weighs the SAME (a letter does — `flatLen-$`), the mixed arm
--   of `cat-zero-arms` dies: its length equation cancels to an
--   EQUAL-LENGTH pair of the left star, and `★-neq-len` (pair-free
--   body, members ≥ 1) refutes those; the right-zero arm dies at the
--   right's own pair-freeness. So a star-left cat over a rigid,
--   pair-free right has NO zero pair — a theorem at every such node,
--   from four descriptor-level hypotheses. (57) was this shape at one
--   node with hand-proved hypotheses; here they are the arguments.
★-zero-none : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( eqmem : ( w₁ w₀ : U s ) → lenU { s } w₁ ≡ lenU { s } w₀ )
  → ( nopair-s : ( u v : U s ) → ¬ ( s GreedyOrder.⊢ u > v ) )
  → ¬ ( Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
       ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero ) )
★-zero-none {r} {s} {nε} {loc} {loc₂} nopair lb eqmem nopair-s
  ( q , k0 )
  with cat-zero-arms { r * nε ` loc } { s } { loc₂ } q k0
... | inj₁ ( ( u , ( v , ( (GreedyOrder.sub d) , le ) ) ) , k1 )
  = nopair-s u v ( GreedyOrder.sub d )
... | inj₂ ( u₁ , ( v₁ , ( w₁ , ( w₀ , ( der , eq ) ) ) ) )
  = ★-neq-len nopair lb u₁ v₁ der eq₁
  where
  fw : lenU { s } w₁ ≡ lenU { s } w₀
  fw = eqmem w₁ w₀
  r1 : lenU { ( r * nε ` loc ) ● s ` loc₂ }
       ( PairU {r * nε ` loc} {s} {loc₂} u₁ w₁ )
     ≡ lenU { r * nε ` loc } u₁ + lenU { s } w₁
  r1 = flat-PairU-len {r * nε ` loc} {s} {loc₂} {u₁} {w₁}
  r2 : lenU { ( r * nε ` loc ) ● s ` loc₂ }
       ( PairU {r * nε ` loc} {s} {loc₂} v₁ w₀ )
     ≡ lenU { r * nε ` loc } v₁ + lenU { s } w₀
  r2 = flat-PairU-len {r * nε ` loc} {s} {loc₂} {v₁} {w₀}
  step : lenU { r * nε ` loc } u₁ + lenU { s } w₁
       ≡ lenU { r * nε ` loc } v₁ + lenU { s } w₁
  step = trans (sym r1)
         (trans eq (trans r2 (cong ( λ z → lenU { r * nε ` loc } v₁
                            + z ) (sym fw))))
  eq₁ : lenU { r * nε ` loc } u₁ ≡ lenU { r * nε ` loc } v₁
  eq₁ = +-cancelˡ-≡ ( lenU { s } w₁ )
          ( lenU { r * nε ` loc } u₁ )
          ( lenU { r * nε ` loc } v₁ )
          ( trans (trans (sym ( +-comm ( lenU { r * nε ` loc } u₁ )
                            ( lenU { s } w₁ ) ))
                       step)
              (+-comm ( lenU { r * nε ` loc } v₁ )
                      ( lenU { s } w₁ ) ))
nosuc-¬ : { P : ℕ → Set } ( q : ℕ )
  → ( ¬q : ( Σ[ n ∈ ℕ ] ( n ≤ q × P n ) ) → ⊥ )
  → ( ¬p : P ( suc q ) → ⊥ )
  → ( Σ[ n ∈ ℕ ] ( n ≤ suc q × P n ) ) → ⊥
nosuc-¬ {P} q ¬q ¬p ( n , ( n≤1+q , p ) ) with n ≤? q
... | yes n≤q = ¬q ( n , ( n≤q , p ) )
... | no ¬n≤q = ¬p (subst P (≤-antisym n≤1+q (≰⇒> ¬n≤q)) p)
find≤ : ( q : ℕ ) { P : ℕ → Set }
  → ( P? : ( n : ℕ ) → Dec (P n) )
  → Dec ( Σ[ n ∈ ℕ ] ( n ≤ q × P n ) )
find≤ zero P? with P? zero
... | yes p = yes ( zero , ( z≤n , p ) )
... | no ¬p = no ( λ { ( zero , ( _ , p ) ) → ¬p p
                     ; ( suc n , () ) } )
find≤ ( suc q ) P? with find≤ q P?
... | yes ( n , ( n≤q , p ) ) = yes ( n , ( m≤n⇒m≤1+n n≤q , p ) )
... | no ¬q with P? ( suc q )
...   | yes p = yes ( suc q , ( ≤-refl {x = suc q} , p ) )
...   | no ¬p = no ( nosuc-¬ q ¬q ¬p )
meet-step? : ( r : RE ) → ( nε : ε∉ r ) → ( loc : ℕ )
  → ( A : SL ) → ( p : ℕ )
  → ( bdd : ( n : ℕ ) → Sem A n → n ≤ p )
  → ( k : ℕ )
  → Dec ( suc zero ≤ k
    × Sem (lenSL (r * nε ` loc)) k
    × Σ[ B ∈ ℕ ] ( Sem A B × Sem A (B + k) ) )
meet-step? r nε loc A p bdd zero = no ( λ { ( () , _ ) } )
meet-step? r nε loc A p bdd ( suc k )
  with Sem-dec (lenSL (r * nε ` loc)) ( suc k )
... | no ¬g = no ( λ { ( _ , ( g , _ ) ) → ¬g g } )
... | yes g with find≤ ( p ∸ suc k )
        ( λ B → dec-× (Sem-dec A B) (Sem-dec A ( B + suc k )) )
...   | yes ( B , ( _ , ( b₁ , b₂ ) ) )
  = yes ( s≤s z≤n , g , ( B , ( b₁ , b₂ ) ) )
...   | no ¬b = no ( λ { ( _ , ( _ , ( B , ( b₁ , b₂ ) ) ) ) →
      ¬b ( B , ( subst₂ ( _≤_ ) (m+n∸n≡m B (suc k)) refl
              (∸-mono (bdd (B + suc k) b₂) (≤-refl {x = suc k}))
            , ( b₁ , b₂ ) ) ) } )
meet-bdd-dec : ∀ { r : RE } { nε : ε∉ r } { loc : ℕ }
  → ( A : SL ) → ( p : ℕ )
  → ( bdd : ( n : ℕ ) → Sem A n → n ≤ p )
  → Dec ( Cat-Meet r nε loc A )
meet-bdd-dec {r} {nε} {loc} A p bdd
  with find≤ p ( meet-step? r nε loc A p bdd )
... | yes ( k , ( _ , ( k<1 , gk , ( B , ( b₁ , b₂ ) ) ) ) )
  = yes ( k , ( k<1 , gk , ( B , ( b₁ , b₂ ) ) ) )
... | no ¬m = no ( λ { ( k , ( k<1 , gk , ( B , ( b₁ , b₂ ) ) ) ) →
    ¬m ( k , ( ≤-trans (m≤n+m k B) (bdd (B + k) b₂)
            , ( k<1 , gk , ( B , ( b₁ , b₂ ) ) ) ) ) } )
meet-MGP : ∀ { r s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → Cat-Meet r nε loc (lenSL s)
  → MGP ( ( r * nε ` loc ) ● s ` loc₂ )
meet-MGP {r} {s} {nε} {loc} {loc₂} nopair m
  = zero-MGP ( proj₁ mc ) ( proj₂ mc )
  where mc = meet-cat-pair {r} {s} {nε} {loc} {loc₂} nopair m
-- THE ZERO AT A STAR-LEFT, BOUNDED-RIGHT CAT — FULLY DECIDED. (59)
--   gave the exact cases; (60) settled the star half and (61) made
--   the meet decidable under a bound. Two pieces remain for a genuine
--   `Dec`: the ⟹ direction of the star half (a star PAIR's gap IS a
--   realized length — `★-pair-sem`), and the right-zero half, which
--   arrives as a decision HYPOTHESIS `rz?` (deciding NRP-existence is
--   the engine's `nrp-go` question, not this line's). With `rz-cat-yes`
--   assembling the right-zero YES arm (the right's pair under an
--   IDENTICAL left tree, `seq₂ refl` — the left contributing nothing),
--   `cat-zero-bdd?` decides the criterion's zero predicate at every
--   star-left bounded-right node — both arms, both answers.
allp-len∈ : { r : RE } → ( ws : List ( U r ) )
  → AllP (Sem (lenSL r)) (map (lenU { r }) ws)
allp-len∈ { r } []         = []
allp-len∈ { r } ( w ∷ ws ) = len∈ { r } w ∷ allp-len∈ ws
-- (⟹) THE STAR HALF CLOSED IN THIS DIRECTION TOO: `★-forest` (nopair)
--   turns a star pair into a NON-EMPTY forest whose lengths carry the
--   gap, and `allp-len∈` makes every tree's length a `Sem` witness.
★-pair-sem : ∀ { r : RE } { nε : ε∉ r } { loc : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( k : ℕ )
  → ( q₂ : NRP ( r * nε ` loc ) )
  → ( k0 : keyN { r * nε ` loc } q₂ ≡ k )
  → Sem (lenSL ( r * nε ` loc )) k
★-pair-sem {r} {nε} {loc} nopair k
  ( ( ListU {r} {nε} {loc} xs ,
      ( ListU {r} {nε} {loc} ys ,
      ( ( GreedyOrder.sub d ) , _ ) ) ) ) k0
  with ★-forest nopair xs ys ( GreedyOrder.sub d )
... | ( ws , ( ne , tq ) ) with ws
... | ( v ∷ ws′ )
  = ( map (lenU { r }) ( v ∷ ws′ ) ,
      ( allp-len∈ ( v ∷ ws′ ) ,
        subst ( λ z → Tot ( map (lenU { r }) ( v ∷ ws′ ) ) z )
          ( trans (sym (cong₂ _∸_ ( len-ListU {r} {nε} {loc} xs )
                               ( len-ListU {r} {nε} {loc} ys )))
              k0 )
          tq ) )
... | []
  = ⊥-elim ( ne refl )
-- THE RIGHT-ZERO YES ARM AS A CONSTRUCTION: a zero pair of the RIGHT,
--   placed under an identical star tree (`seq₂ refl`): the cat pair
--   balances on the right's own equal lengths (`keyN ≡ 0` ⟹ equal).
rz-cat-yes : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( z : Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) )
  → Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
      ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero )
rz-cat-yes {r} {s} {nε} {loc} {loc₂}
  ( ( w₁ , ( w₀ , ( ( GreedyOrder.sub d ) , le ) ) ) , k0 )
  = ( qpair , keyN≡ )
  where
  u : U ( r * nε ` loc )
  u = ListU {r} {nε} {loc} []
  flat₁ : lenU { ( r * nε ` loc ) ● s ` loc₂ }
          ( PairU {r * nε ` loc} {s} {loc₂} u w₁ )
        ≡ lenU { r * nε ` loc } u + lenU { s } w₁
  flat₁ = flat-PairU-len {r * nε ` loc} {s} {loc₂} {u} {w₁}
  flat₀ : lenU { ( r * nε ` loc ) ● s ` loc₂ }
          ( PairU {r * nε ` loc} {s} {loc₂} u w₀ )
        ≡ lenU { r * nε ` loc } u + lenU { s } w₀
  flat₀ = flat-PairU-len {r * nε ` loc} {s} {loc₂} {u} {w₀}
  le′ : lenU { ( r * nε ` loc ) ● s ` loc₂ }
        ( PairU {r * nε ` loc} {s} {loc₂} u w₀ )
      ≤ lenU { ( r * nε ` loc ) ● s ` loc₂ }
        ( PairU {r * nε ` loc} {s} {loc₂} u w₁ )
  le′ = subst₂ ( λ p q → p ≤ q ) (sym flat₀) (sym flat₁)
          ( +-monoʳ-≤ ( lenU { r * nε ` loc } u ) le )
  qpair : NRP ( ( r * nε ` loc ) ● s ` loc₂ )
  qpair = ( ( PairU {r * nε ` loc} {s} {loc₂} u w₁ ) ,
          ( ( PairU {r * nε ` loc} {s} {loc₂} u w₀ ) ,
          ( ( GreedyOrder.sub
              ( GreedyOrder.seq₂ refl ( GreedyOrder.sub d ) ) )
          , le′ ) ) )
  keyN≡ : keyN { ( r * nε ` loc ) ● s ` loc₂ } qpair ≡ zero
  keyN≡ = trans refl
    (m≤n⇒m∸n≡0 (subst₂ ( λ p q → p ≤ q ) (sym flat₁) (sym flat₀)
       ( +-monoʳ-≤ ( lenU { r * nε ` loc } u )
          ( m∸n≡0⇒m≤n k0 ) ) ))
-- (59)'s second arm, READ AS meet data: the star-pair half becomes a
--   `Sem` witness through `★-pair-sem`; the right members' own lengths
--   are witnesses (`len∈`).
meet-of-arm : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( Σ[ k ∈ ℕ ] ( suc zero ≤ k
      × Σ[ q₂ ∈ NRP ( r * nε ` loc ) ]
          ( keyN { r * nε ` loc } q₂ ≡ k
          × Σ[ w₁ ∈ U s ] Σ[ w₀ ∈ U s ]
              ( lenU { s } w₀ ≡ lenU { s } w₁ + k ) ) ) )
  → Cat-Meet r nε loc (lenSL s)
meet-of-arm {r} {s} {nε} {loc} {loc₂} nopair
  ( k , ( k<1 , ( q₂ , ( k0 , ( w₁ , ( w₀ , eD ) ) ) ) ) )
  = ( k , ( k<1 , ★-pair-sem nopair k q₂ k0
      , ( lenU { s } w₁
        , ( len∈ { s } w₁ , subst ( Sem (lenSL s) ) eD (len∈ { s } w₀) ) ) ) )
-- The NO arm of the decision: both hypotheses refuting their arms,
--   through (59)'s exact cases. (Top-level: a `with` under nested
--   patterns belongs in its own definition — the (61) `nosuc-¬` note.)
¬cat-zero : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( ¬meet : Cat-Meet r nε loc (lenSL s) → ⊥ )
  → ( ¬rz : ( Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) ) → ⊥ )
  → ( Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
      ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero ) )
  → ⊥
¬cat-zero {r} {s} {nε} {loc} {loc₂} nopair lb ¬meet ¬rz ( q , k0 )
  with ★-zero-cases {r} {s} {nε} {loc} {loc₂} nopair lb q k0
... | inj₁ ( q′ , k0′ ) = ¬rz ( q′ , k0′ )
... | inj₂ arm = ¬meet ( meet-of-arm {r} {s} {nε} {loc} {loc₂} nopair arm )
-- THE DECISION. A star-left cat over a BOUNDED right (a bound
--   certificate plus a decision of the right's own zero-pair question)
--   has its zero pair DECIDED: right-zero YES builds it (`rz-cat-yes`),
--   meet YES builds it (`meet-cat-pair` — the whole pipeline), and NO
--   refutes both arms through (59). Every bounded-right star-left node
--   in this class: a computation, in both directions.
cat-zero-bdd? : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( p : ℕ )
  → ( bdd : ( n : ℕ ) → Sem (lenSL s) n → n ≤ p )
  → ( rz? : Dec ( Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) ) )
  → Dec ( Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
        ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero ) )
cat-zero-bdd? {r} {s} {nε} {loc} {loc₂} nopair lb p bdd (yes z)
  = yes ( rz-cat-yes z )
cat-zero-bdd? {r} {s} {nε} {loc} {loc₂} nopair lb p bdd (no ¬rz)
  with meet-bdd-dec {r} {nε} {loc} (lenSL s) p bdd
... | yes meet = yes ( meet-cat-pair nopair meet )
... | no ¬meet
  = no ( ¬cat-zero {r} {s} {nε} {loc} {loc₂} nopair lb ¬meet ¬rz )
-- THE PERIODIC CLASS THEOREM: zero EXISTS at a star-left (pair-free
--   body, members ≥ 1) over ANY right closed under a positive period.
cat-zero-pmp : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( p : ℕ ) → ( p+ : suc zero ≤ p )
  → ( cl : Closed (lenSL s) p )
  → Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
      ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero )
cat-zero-pmp {r} {s} {nε} {loc} {loc₂} nopair lb p p+ cl
  = meet-cat-pair {r} {s} {nε} {loc} {loc₂} nopair
      (meet-pmp {r} {nε} {loc} lb A D)
  where
  A : SL
  A = lenSL s
  m₀ : ℕ
  m₀ = proj₁ (minVal A)
  m₀w : Sem A m₀
  m₀w = proj₁ (proj₂ (minVal A))
  D : Side-pmp A
  D = ( p , ( p+ , ( m₀ , ( m₀w
      , λ m → dist-iter A p cl m m₀ m₀w ) ) ) )
-- THE DESCRIPTOR-DRIVEN DECISION: at ANY right whose Side computes —
--   the engine's own classification — the cat's zero is DECIDED:
--   bounded leaves → (62)'s scan on the merged bound, a period leaf
--   anywhere → the construction, always YES.
cat-zero-side? : ∀ { r : RE } { s : RE } { nε : ε∉ r } { loc loc₂ : ℕ }
  → ( nopair : ( u v : U r ) → ¬ ( r GreedyOrder.⊢ u > v ) )
  → ( lb : ( t : U r ) → suc zero ≤ lenU { r } t )
  → ( rz? : Dec ( Σ[ q′ ∈ NRP s ] ( keyN { s } q′ ≡ zero ) ) )
  → ( sd : Side (lenSL s) )
  → Dec ( Σ[ q ∈ NRP ( ( r * nε ` loc ) ● s ` loc₂ ) ]
        ( keyN { ( r * nε ` loc ) ● s ` loc₂ } q ≡ zero ) )
cat-zero-side? {r} {s} {nε} {loc} {loc₂} nopair lb rz? sd
  with side-form? sd
... | inj₂ ( p , bdd )
  = cat-zero-bdd? {r} {s} {nε} {loc} {loc₂} nopair lb p bdd rz?
... | inj₁ D
  = yes ( meet-cat-pair {r} {s} {nε} {loc} {loc₂} nopair
            (meet-pmp {r} {nε} {loc} lb (lenSL s) D) )
```

```agda
-- ============================================================
-- MinGap §3 WITHOUT `Maybe`: the NO-`Maybe` readings of that
--   machinery. `mgpSF?` DECIDES `MGP` at a star-free regex — `yes` is
--   the record of the complete enumeration, `no` is that enumeration's
--   evidence that NO ordered pair exists — and `mgp★` needs no verdict
--   at all: `MGP` at a star root always exists. The `Xl` readings are
--   the machine content of MinGap §5's demo: the winner of the COMPLETE
--   enumeration is the gap-0 cross pair, which the sampled search
--   misses.

sf-b2b : StarFree b2b
sf-b2b = sf-● sf-$ sf-$

sf-Xl : StarFree Xl
sf-Xl = sf-+ sf-b2b (sf-+ sf-b2b sf-$)

-- b2b: two letters in series, UNIQUE, so no ordered pair exists and the
--   exact verdict is NO (the enumeration, not a fallback).
mgpSF-no-b2b : is-no (mgpSF? b2b sf-b2b) ≡ true
mgpSF-no-b2b = refl

-- Xl = b2b + mb2 (loc 97): the cross pair of two length-2 trees IS
--   ordered (choice-lr), so the search publishes a record — and its
--   gap is 0, the least a truncated subtraction can be.
mgpSF-yes-Xl : is-yes (mgpSF? Xl sf-Xl) ≡ true
mgpSF-yes-Xl = refl

mgp-Xl : MGP Xl
mgp-Xl = from-yes (mgpSF? Xl sf-Xl) mgpSF-yes-Xl

mgp-Xl-gap : gapP Xl ( proj₁ (proj₁ mgp-Xl)
           , proj₁ (proj₂ (proj₁ mgp-Xl)) ) ≡ zero
mgp-Xl-gap = refl

-- The two star bodies, read with NO decision involved: a PAIR-FREE body
--   (b2b) gives the minLen pair ([minTree] , []), gap = minLen b2b = 2;
--   a body WITH a derivation (mb2: its summand order pair) gives the
--   swap forests, gap 0.
mgp★-minlen : gapP b2b★ ( proj₁ (proj₁ (mgp★ b2b nε-b2b 145))
             , proj₁ (proj₂ (proj₁ (mgp★ b2b nε-b2b 145))) )
             ≡ suc (suc zero)
mgp★-minlen = refl

mgp★-swap0 : gapP star-★-mb2 ( proj₁ (proj₁ (mgp★ mb2 nε-mb2 96))
                , proj₁ (proj₂ (proj₁ (mgp★ mb2 nε-mb2 96))) )
              ≡ zero
mgp★-swap0 = refl

-- The DGP-side twin, added with the (164) retyping: `dgpSF?` DECIDES
--   `DGP` at a star-free regex by the same enumeration with the key
--   flipped. b2b has ONE tree, so no DNP pair exists and the exact
--   verdict is NO (the enumeration, not a fallback); at Xl the FLIP of
--   the ordered cross pair is a DNP pair, and its long-gap is 0.
dgpSF-no-b2b : is-no (dgpSF? b2b sf-b2b) ≡ true
dgpSF-no-b2b = refl

dgpSF-yes-Xl : is-yes (dgpSF? Xl sf-Xl) ≡ true
dgpSF-yes-Xl = refl

dgp-Xl : DGP Xl
dgp-Xl = from-yes (dgpSF? Xl sf-Xl) dgpSF-yes-Xl

dgp-Xl-gap : dgapP Xl ( proj₁ (proj₁ dgp-Xl)
             , proj₁ (proj₂ (proj₁ dgp-Xl)) ) ≡ zero
dgp-Xl-gap = refl
```

## Related-left row probe (formerly `SumRow`)

```agda
-- the shape, at the tags 1457-1470

rA-b : RE
rA-b = $ 'b' ` 1457

rA-b2 : RE
rA-b2 = ( rA-b ● rA-b ` 1458 )

rA-L : RE
rA-L = rA-b2 + rA-b ` 1459

rA-d : RE
rA-d = $ 'd' ` 1460

rA-d2 : RE
rA-d2 = ( rA-d ● rA-d ` 1461 )

nε-rA-d2 : ε∉ rA-d2
nε-rA-d2 = RE.ε∉snd RE.ε∉$

rA-e : RE
rA-e = $ 'e' ` 1462

rA-e3 : RE
rA-e3 = ( ( rA-e ● rA-e ` 1463 ) ● rA-e ` 1464 )

rA-f : RE
rA-f = $ 'f' ` 1465

rA-R : RE
rA-R = ( rA-d2 * nε-rA-d2 ` 1466 ) + rA-e3 ` 1467

rA-R2 : RE
rA-R2 = ( rA-R ● rA-f ` 1468 )

rA-N : RE
rA-N = ( rA-L ● rA-R2 ` 1470 )

-- the same shape, at the tags 9900-9920

rB-b : RE
rB-b = $ 'b' ` 9900

rB-b2 : RE
rB-b2 = ( rB-b ● rB-b ` 9901 )

rB-L : RE
rB-L = rB-b2 + rB-b ` 9902

rB-d : RE
rB-d = $ 'd' ` 9903

rB-d2 : RE
rB-d2 = ( rB-d ● rB-d ` 9904 )

nε-rB-d2 : ε∉ rB-d2
nε-rB-d2 = RE.ε∉snd RE.ε∉$

rB-e : RE
rB-e = $ 'e' ` 9905

rB-e3 : RE
rB-e3 = ( ( rB-e ● rB-e ` 9906 ) ● rB-e ` 9907 )

rB-f : RE
rB-f = $ 'f' ` 9908

rB-R : RE
rB-R = ( rB-d2 * nε-rB-d2 ` 9910 ) + rB-e3 ` 9911

rB-R2 : RE
rB-R2 = ( rB-R ● rB-f ` 9912 )

rB-N : RE
rB-N = ( rB-L ● rB-R2 ` 9920 )

-- the two MIXED taggings: one family's left, the other's right

rC-N : RE
rC-N = ( rA-L ● rB-R2 ` 1470 )

rD-N : RE
rD-N = ( rB-L ● rA-R2 ` 9920 )

-- THE CHILDREN, at exact values: the left's minimum is `1` (the letter
--   branch of the union), the right's is `1` too (the star's EMPTY
--   forest beside the letter), and neither is zero, so no zero arm of
--   the `●` chain fires at any of the four nodes.
rA-L-min : mgapSC rA-L ≡ just 1
rA-L-min = refl

rA-R2-min : mgapSC rA-R2 ≡ just 1
rA-R2-min = refl

rB-L-min : mgapSC rB-L ≡ just 1
rB-L-min = refl

rB-R2-min : mgapSC rB-R2 ≡ just 1
rB-R2-min = refl

rB-R2-just : is-just (KnownM-go rB-R2) ≡ true
rB-R2-just = refl

-- THE ARM THAT IS NOT REACHED: the §6.3 union dispatch reads the right
--   as a `+` regex, and this right is a `●`.
rA-mix : mix-union-go rA-R2 ≡ nothing
rA-mix = refl

rB-mix : mix-union-go rB-R2 ≡ nothing
rB-mix = refl

-- THE ARM THAT ANSWERS INSTEAD: the re-association/distribution bridge
--   at the node (its record then comes back through `mgp-ldist`).
rB-rn : is-just (●-min-★rn-go {rB-R2} {9920} rB-L (KnownM-go rB-R2))
          ≡ true
rB-rn = refl

-- THE FOUR NODES publish, at the same value: the minimum is `0` — the
--   left pair `(b●b) > (b)` differs by `1`, and a pair of the right at
--   the OPPOSITE difference ( `(d●d)f` against `eeef` , `3` against
--   `4` , balanced by the letter both end with) cancels it.
rA-N-min : mgapSC rA-N ≡ just 0
rA-N-min = refl

rB-N-min : mgapSC rB-N ≡ just 0
rB-N-min = refl

rC-N-min : mgapSC rC-N ≡ just 0
rC-N-min = refl

rD-N-min : mgapSC rD-N ≡ just 0
rD-N-min = refl

-- and the verdicts are not tag-dependent: the same value at the two
--   mixed taggings is the point of the two claims above.
rA-N-just : is-just (KnownM-go rA-N) ≡ true
rA-N-just = refl

rB-N-just : is-just (KnownM-go rB-N) ≡ true
rB-N-just = refl

rC-N-just : is-just (KnownM-go rC-N) ≡ true
rC-N-just = refl

rD-N-just : is-just (KnownM-go rD-N) ≡ true
rD-N-just = refl
```
