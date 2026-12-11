import SingularityLab.Geometry.C2TrappedFocalEvent
import SingularityLab.Geometry.SG40Q2

/-!
# Focal certificate to corrected timelike family

The SG40 surface-family theorem still needs explicit chart, correction-vector, source,
normalization, and affine-compatibility data.  This module records those inputs alongside one
focal certificate and exposes only the actual endpoint-preserving future-timelike conclusion.
No provider is constructed from the focal certificate or from trappedness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec SG35Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

structure C2FocalSG40Provider
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J) where
  b : ℝ
  b_mem : b ∈ normalDom S σ ℓ u₀
  b_gt : F.t₁ < b
  τ : ℝ
  τ_pos : 0 < τ
  τ_lt : τ < F.t₁
  V₁ : ℝ → E
  V₂ : ℝ → E
  v₁_c1 : C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀)
  v₂_c1 : C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀)
  v₁_orth : ∀ t ∈ normalDom S σ ℓ u₀,
    S.gA (normalGeo S σ ℓ u₀) V₁ (vel (normalGeo S σ ℓ u₀)) t = 0
  v₂_orth : ∀ t ∈ normalDom S σ ℓ u₀,
    S.gA (normalGeo S σ ℓ u₀) V₂ (vel (normalGeo S σ ℓ u₀)) t = 0
  v₁_start : V₁ 0 = surfTan σ u₀ (∑ a, F.c a • u a)
  v₁₂ : V₁ F.t₁ = V₂ F.t₁
  v₂_end : V₂ b = 0
  e₂ : OpenPartialHomeomorph X E
  he₂ : e₂ ∈ atlas E X
  L₁ : ℝ → E
  L₂ : ℝ → E
  source₁ : ∀ t ∈ Icc 0 F.t₁,
    normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source
  source₂ : ∀ t ∈ Icc F.t₁ b,
    normalGeo S σ ℓ u₀ t ∈ e₂.source
  L₁_c1 : ContDiff ℝ 1 L₁
  L₂_c1 : ContDiff ℝ 1 L₂
  L₁_norm : ∀ t ∈ Icc 0 F.t₁,
    (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (L₁ t)
      (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) = -1
  L₂_norm : ∀ t ∈ Icc F.t₁ b,
    (S.metric e₂ he₂).g (e₂ (normalGeo S σ ℓ u₀ t)) (L₂ t)
      (deriv (fun r => e₂ (normalGeo S σ ℓ u₀ r)) t) = -1
  affine : IsAffineAlongAt (chartAt E (σ u₀)) e₂
    (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ F.t₁)) (L₁ F.t₁) (L₂ F.t₁)
  surface_index_negative :
    surfaceIndex S σ ℓ u₀ (∑ a, F.c a • u a) V₁ V₂ F.t₁ b < 0

def C2FocalTimelikeResult
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F) : Prop :=
  ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν D.b = 0 ∧ ContinuousOn ν (Icc 0 D.b) ∧
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s 0 =
          σ (u₀ + s • (∑ a, F.c a • u a)) ∧
      corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s D.b =
          normalGeo S σ ℓ u₀ D.b ∧
      S.IsPWFutureTimelikeC2
        (corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s)
        0 D.b

/-- Explicit typed output of the SG40 timelike correction: the profile, endpoint constraints,
continuity interval, and one uniform small-parameter radius are retained as data.  This is
interface-level bookkeeping; it does not construct any SG40 provider. -/
structure C2TimelikeCorrectionEstimate
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F) where
  ν : ℝ → ℝ
  ν_zero : ν 0 = 0
  ν_end : ν D.b = 0
  ν_continuous : ContinuousOn ν (Icc 0 D.b)
  δ : ℝ
  δ_pos : 0 < δ
  endpoint_start : ∀ {s : ℝ}, s ≠ 0 → |s| < δ →
    corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s 0 =
      σ (u₀ + s • (∑ a, F.c a • u a))
  endpoint_end : ∀ {s : ℝ}, s ≠ 0 → |s| < δ →
    corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s D.b =
      normalGeo S σ ℓ u₀ D.b
  future_timelike : ∀ {s : ℝ}, s ≠ 0 → |s| < δ →
    S.IsPWFutureTimelikeC2
      (corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s)
      0 D.b

/-- The typed estimate is equivalent to the existential SG40 result. -/
theorem C2TimelikeCorrectionEstimate.to_result
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F)
    (H : C2TimelikeCorrectionEstimate (S := S) F D) : C2FocalTimelikeResult F D := by
  exact ⟨H.ν, H.ν_zero, H.ν_end, H.ν_continuous, H.δ, H.δ_pos,
    fun s hs0 hs => ⟨H.endpoint_start hs0 hs, H.endpoint_end hs0 hs,
      H.future_timelike hs0 hs⟩⟩

/-- Unpack a proved focal/timelike result into the explicit correction estimate.  The
construction is noncomputable because the source result is existential. -/
noncomputable def C2FocalTimelikeResult.to_correction_estimate
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F)
    (H : C2FocalTimelikeResult F D) : C2TimelikeCorrectionEstimate F D := by
  classical
  let ν : ℝ → ℝ := Classical.choose H
  have hν : ν 0 = 0 ∧ ν D.b = 0 ∧ ContinuousOn ν (Icc 0 D.b) ∧
      ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
        corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s 0 =
            σ (u₀ + s • (∑ a, F.c a • u a)) ∧
        corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s D.b =
            normalGeo S σ ℓ u₀ D.b ∧
        S.IsPWFutureTimelikeC2
          (corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s)
          0 D.b := Classical.choose_spec H
  let hsmall := hν.2.2.2
  let δ : ℝ := Classical.choose hsmall
  have hδ : 0 < δ ∧ ∀ s : ℝ, s ≠ 0 → |s| < δ →
      corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s 0 =
          σ (u₀ + s • (∑ a, F.c a • u a)) ∧
      corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s D.b =
          normalGeo S σ ℓ u₀ D.b ∧
      S.IsPWFutureTimelikeC2
        (corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s)
        0 D.b := Classical.choose_spec hsmall
  exact
    { ν := ν
      ν_zero := hν.1
      ν_end := hν.2.1
      ν_continuous := hν.2.2.1
      δ := δ
      δ_pos := hδ.1
      endpoint_start := fun hs0 hs => (hδ.2 _ hs0 hs).1
      endpoint_end := fun hs0 hs => (hδ.2 _ hs0 hs).2.1
      future_timelike := fun hs0 hs => (hδ.2 _ hs0 hs).2.2 }

theorem C2FocalSG40Provider.to_corrected_timelike
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (hconn : SG40Spec.SurfaceFamilyConnection S)
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (hfuture : S.IsFutureVecC2 (σ u₀) (ℓ u₀))
    (D : C2FocalSG40Provider (S := S) F) :
    C2FocalTimelikeResult (S := S) F D := by
  obtain ⟨ν, hν0, hνb, hνc, hνd, hcorr, δ, hδ, hout⟩ :=
    hconn d σ ℓ u₀ (∑ a, F.c a • u a) hσ hfuture D.V₁ D.V₂ D.τ F.t₁ D.b
      D.v₁_c1 D.v₂_c1 D.τ_pos D.τ_lt D.b_gt
      D.b_mem D.v₁_start D.v₁₂ D.v₂_end D.v₁_orth D.v₂_orth D.e₂ D.he₂ D.L₁ D.L₂
      D.source₁ D.source₂ D.L₁_c1 D.L₂_c1 D.L₁_norm D.L₂_norm D.affine
      D.surface_index_negative
  exact ⟨ν, hν0, hνb, hνc, δ, hδ, hout⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
