import SingularityLab.Geometry.SG29RSpec
import SingularityLab.Geometry.SG24Spec
import SingularityLab.Geometry.SG25Spec

/-!
# SG-30 C1 (general part): actual length-maximal causal geodesic segments have no strict interior
# conjugate pair

Written and type-checked **before** any SG-30 proof.  Every target is a transparent `Prop` over an
arbitrary actual `LorentzSpacetimeC2` and an arbitrary open `C`; no target asks the caller for a
longer curve, a deformation staying in `C`, a uniform small parameter, an additive length of the
spliced curve, a unit parametrisation or a common-geodesic certificate.

* `pw3` (construction): `σ₀` on `(−∞,t₀]`, `σ₁` on `(t₀,t₁]`, `σ₂` beyond.
* `PW3Props` (§3): three actual `C¹` future timelike pieces with equal junction values give an actual
  finite piecewise future timelike (and causal) curve on the **original** `[a,b]` with the original
  outer values, closed-piece agreement and the additive actual length; `a = t₀` is allowed (the
  zero first piece is dropped, no `TLPiece σ a a` is formed).
* `FamilyStayIn` (§4): an actual jointly continuous family through the segment at `s = 0`, inside an
  open `C`, stays in `C` for one common `|s| < δ` on the whole compact `[a,b]`.
* `ConjugateScaleProps` (§6): the positive-multiple parameter bridge of actual `C²` Jacobi fields,
  covariant derivatives and point-point conjugacy (`γ̂(s) = γ(l s)`).
* `UnitTLConjugateLongerIn` / `NullConjugateLongerIn` (§5): actual conjugacy on a unit future
  timelike / nonzero null segment gives an actual finite piecewise future timelike competitor on the
  same `[a,b]`, with the same outer endpoints, entirely in `C`, of strictly larger actual length.
* `CausalConjugateLongerIn` (§6): the same for an arbitrary nonzero future causal actual affine
  segment (any speed), without any maximality hypothesis.
* `MaximalCausalNoInteriorConjugate` (§1): length maximality in `C` forbids `a ≤ t₀ < t₁ < b`
  conjugacy.  The right end `t₁ = b` is not excluded.
* `SpliceNoInteriorConjugate` (§7): the SG-29R strong root's same `Γ`, `J`, `T` carries no strict
  interior conjugate pair on `[a,T]`.

Nothing here proves focusing, global causality, limit curves, the three HP triggers or any part of
the complete `C²` Hawking–Penrose statement.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG29RSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Construction) §3 the three-piece curve. -/
noncomputable def pw3 (σ₀ σ₁ σ₂ : ℝ → X) (t₀ t₁ : ℝ) : ℝ → X :=
  fun t => if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t

/-- §3 **actual three-piece joining on the original interval**. -/
def PW3Props (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (σ₀ σ₁ σ₂ : ℝ → X) (a t₀ t₁ b : ℝ), a ≤ t₀ → t₀ < t₁ → t₁ < b →
    S.IsFutureTimelikeC1On σ₀ a t₀ → S.IsFutureTimelikeC1On σ₁ t₀ t₁ →
    S.IsFutureTimelikeC1On σ₂ t₁ b → σ₀ t₀ = σ₁ t₀ → σ₁ t₁ = σ₂ t₁ →
    S.IsPWFutureTimelikeC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
    S.IsPWFutureCausalC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
    pw3 σ₀ σ₁ σ₂ t₀ t₁ a = σ₀ a ∧ pw3 σ₀ σ₁ σ₂ t₀ t₁ b = σ₂ b ∧
    EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₀ (Icc a t₀) ∧ EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₁ (Icc t₀ t₁) ∧
    EqOn (pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₂ (Icc t₁ b) ∧
    S.properTimeC2 (pw3 σ₀ σ₁ σ₂ t₀ t₁) a b
      = S.properTimeC2 σ₀ a t₀ + S.properTimeC2 σ₁ t₀ t₁ + S.properTimeC2 σ₂ t₁ b ∧
    0 < S.properTimeC2 σ₁ t₀ t₁ ∧ 0 ≤ S.properTimeC2 σ₀ a t₀ ∧ 0 ≤ S.properTimeC2 σ₂ t₁ b

variable (X) in
/-- §4 **one common small parameter on the compact segment, inside an arbitrary open `C`**. -/
def FamilyStayIn : Prop :=
  ∀ (C : Set X) (F : ℝ → ℝ → X) (η L R a b : ℝ), IsOpen C → 0 < η → L < a → a ≤ b → b < R →
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) →
    (∀ t ∈ Icc a b, F 0 t ∈ C) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b, F s t ∈ C

/-- §6 **positive-multiple parameter bridge** of actual `C²` geodesics, Jacobi fields, covariant
derivatives along the curve and point-point conjugacy: `γ̂(s) = γ(l s)`, `Ĵ(s) = J(l s)`. -/
def ConjugateScaleProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ), 0 < l → S.IsSpacetimeGeodesic γ I →
    S.IsSpacetimeGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) ∧
    (∀ (J : ℝ → E) (s : ℝ),
      S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s)) ∧
    (∀ J : ℝ → E, S.IsJacobiAlong γ J I →
      S.IsJacobiAlong (fun r => γ (l * r)) (fun r => J (l * r)) ((fun s => l * s) ⁻¹' I)) ∧
    (∀ a b : ℝ, S.IsConjugateAlong γ I a b →
      S.IsConjugateAlong (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) (a / l) (b / l))

/-- §5 **unit timelike constructive root** (no maximality hypothesis). -/
def UnitTLConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b = b - a ∧ S.properTimeC2 γ a b < S.properTimeC2 d a b

/-- §5 **null constructive root** (no maximality hypothesis): the original length is `0`, the
competitor's actual length is strictly positive. -/
def NullConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    vel (E := E) γ t₀ ≠ 0 → S.gA γ (vel γ) (vel γ) t₀ = 0 →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b = 0 ∧ 0 < S.properTimeC2 d a b

/-- §6 **full-speed causal constructive root** (any nonzero future causal affine speed; no
maximality hypothesis). -/
def CausalConjugateLongerIn (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → S.CCPiece γ a b → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, γ t ∈ C) →
    ∃ d : ℝ → X,
      S.IsPWFutureTimelikeC2 d a b ∧ S.IsPWFutureCausalC2 d a b ∧
      d a = γ a ∧ d b = γ b ∧ (∀ t ∈ Icc a b, d t ∈ C) ∧
      S.properTimeC2 γ a b < S.properTimeC2 d a b

/-- §1 **length maximality in an arbitrary open `C` forbids strict interior conjugacy**. -/
def MaximalCausalNoInteriorConjugate (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → S.CCPiece γ a b → LengthMaxIn S C γ a b →
    ∀ t₀ t₁ : ℝ, a ≤ t₀ → t₀ < t₁ → t₁ < b → ¬ S.IsConjugateAlong γ I t₀ t₁

/-- §7 **the same SG-29R common geodesic**: for the two actual affine pieces of a length-maximal
splice, the SG-29R strong root's `k`, `Γ`, `J`, `T = m + k(b−m)` (with all their fields) and no
strict interior conjugate pair of that same `Γ` on `[a,T]`. -/
def SpliceNoInteriorConjugate (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ₀ : ℝ → X) (I₀ : Set ℝ) (γ₁ : ℝ → X) (I₁ : Set ℝ),
    S.IsSpacetimeGeodesic γ₀ I₀ → S.IsSpacetimeGeodesic γ₁ I₁ →
  ∀ a m b : ℝ, a < m → m < b → Icc a m ⊆ I₀ → Icc m b ⊆ I₁ →
    S.CCPiece γ₀ a m → S.CCPiece γ₁ m b → γ₀ m = γ₁ m →
    (∀ t ∈ Icc a m, γ₀ t ∈ C) → (∀ t ∈ Icc m b, γ₁ t ∈ C) →
    LengthMaxIn S C (splice γ₀ γ₁ m) a b →
    ∃ (k : ℝ) (Γ : ℝ → X) (J : Set ℝ),
      0 < k ∧ S.IsMaximalSpacetimeGeodesic Γ J ∧ Γ m = γ₀ m ∧
      vel (E := E) γ₁ m = k • vel (E := E) γ₀ m ∧
      Icc a (m + k * (b - m)) ⊆ J ∧
      Γ a = γ₀ a ∧ Γ (m + k * (b - m)) = γ₁ b ∧
      S.CCPiece Γ a (m + k * (b - m)) ∧
      LengthMaxIn S C Γ a (m + k * (b - m)) ∧
      S.properTimeC2 Γ a (m + k * (b - m)) = S.properTimeC2 (splice γ₀ γ₁ m) a b ∧
      (∀ t ∈ Icc a b, splice γ₀ γ₁ m t = Γ (geodesicTheta m k t)) ∧
      ∀ r s : ℝ, a ≤ r → r < s → s < m + k * (b - m) → ¬ S.IsConjugateAlong Γ J r s

/-- **SG-30 main root**: the full-speed constructive root, the maximality exclusion that consumes it,
and the same-`Γ` application to the SG-29R output. -/
def MainRoot30 (S : LorentzSpacetimeC2 E X) : Prop :=
  CausalConjugateLongerIn S ∧ MaximalCausalNoInteriorConjugate S ∧ SpliceNoInteriorConjugate S

end SG30Spec

end SingularityLab.Geometry
