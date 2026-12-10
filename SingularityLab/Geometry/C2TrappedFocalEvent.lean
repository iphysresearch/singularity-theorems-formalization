import SingularityLab.Geometry.C2TrappedSurface
import SingularityLab.Geometry.SG34Bridge
import SingularityLab.Geometry.SG35Spec
import SingularityLab.Geometry.C2GeodesicFuture

/-!
# Typed focal-time certificate for a trapped null normal

`SG34Spec.TrappedFocalIndexPackage` is proved, but its nested disjunction is intentionally close to
the SG-32/34 registration.  This module exposes the part needed by a Q4 consumer as a compact
certificate: either a bounded focal time with a negative broken surface index beyond it, or the
positive-affine obstruction branch.  No congruence, embedded atlas, or global Cauchy projection is
constructed here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The focal branch of SG34, with the null-frame and negative-index data retained explicitly. -/
structure C2FocalTimeCertificate
    (d : ℕ) [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (J : Fin d → ℝ → E) where
  n : ℝ → E
  e : Fin d → ℝ → E
  nullFrame : S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀)
  frameAnchor : ∀ a, e a 0 = SG32Spec.surfTan σ u₀ (u a)
  t₁ : ℝ
  t₁_mem : t₁ ∈ normalDom S σ ℓ u₀
  t₁_pos : 0 < t₁
  t₁_bound : t₁ ≤ (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u
  t₁_segment : Icc 0 t₁ ⊆ normalDom S σ ℓ u₀
  focalData : SG31Spec.IsNullFocalForData S (normalGeo S σ ℓ u₀)
    (normalDom S σ ℓ u₀) e (SG32Spec.chiMat S σ ℓ u₀ u) 0 t₁
  c : Fin d → ℝ
  c_ne : c ≠ 0
  β : ℝ
  focalComb_eq : SG34Spec.focalComb J c t₁ = β • vel (E := E) (normalGeo S σ ℓ u₀) t₁
  zero_index : S.indexForm (normalGeo S σ ℓ u₀)
      (SG34Spec.screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
      SG32Spec.chiForm S σ ℓ u₀
        (∑ a, c a • u a) (∑ a, c a • u a) = 0
  endpoint_exists : ∃ b ∈ normalDom S σ ℓ u₀, t₁ < b
  negative_index : ∀ b ∈ normalDom S σ ℓ u₀, t₁ < b →
    ∃ V₁ V₂ : ℝ → E,
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) ∧
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) ∧
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) V₁ (vel (E := E) (normalGeo S σ ℓ u₀)) t = 0 ∧
        S.gA (normalGeo S σ ℓ u₀) V₂ (vel (E := E) (normalGeo S σ ℓ u₀)) t = 0) ∧
      V₁ 0 = SG32Spec.surfTan σ u₀ (∑ a, c a • u a) ∧
      V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
      SG34Spec.surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0

/-- The exact SG34 dichotomy, with the focal branch represented by the typed certificate. -/
inductive C2TrappedFocalDichotomy (S : LorentzSpacetimeC2 E X)
    (d : ℕ) [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (J : Fin d → ℝ → E) : Prop
  | focal : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J →
      C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J
  | affine : (∀ t ∈ normalDom S σ ℓ u₀,
      t < (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u) →
      C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J

/-- SG34's proved package yields the typed focal-time/affine dichotomy. -/
theorem c2_trapped_focal_dichotomy
    (d : ℕ) [NeZero d] (hdim : Module.finrank ℝ E = d + 1 + 1) (hdpos : 0 < d)
    (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (hσ : SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀)
    (hu : SG32Spec.IsOrthonormalTangent S σ u₀ u)
    (hθ : SG32Spec.nullExpansion S σ ℓ u₀ u < 0)
    (hRic : ∀ t ∈ normalDom S σ ℓ u₀, 0 ≤ t →
      0 ≤ S.ricA (normalGeo S σ ℓ u₀) t)
    (J : Fin d → ℝ → E)
    (hJ : SG32Spec.IsSurfaceJacobi S σ ℓ u₀ u J) :
    C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J := by
  obtain ⟨n, e, hframe, hanchor, hbranch⟩ :=
    SG34Spec.trappedFocalIndexPackage S d hdim hdpos σ ℓ u₀ u hσ hu hθ hRic J hJ
  rcases hbranch with hfocus | haffine
  · rcases hfocus with ⟨t₁, ht₁D, ht₁pos, ht₁bound, ht₁seg, hdata, c, hc, β,
      hcomb, hzero, hexists, hneg⟩
    exact C2TrappedFocalDichotomy.focal (S := S)
      ⟨n, e, hframe, hanchor, t₁, ht₁D, ht₁pos, ht₁bound, ht₁seg, hdata,
        c, hc, β, hcomb, hzero, hexists, hneg⟩
  · exact C2TrappedFocalDichotomy.affine (S := S) haffine

/-- The positive-affine obstruction branch is incompatible with causal completeness once the
normal geodesic is supplied as an actual future-causal line.  The future condition is explicit:
the trapped-surface data alone do not choose a time orientation. -/
theorem c2_affine_obstruction_not_complete
    {d : ℕ} [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (haffine : ∀ t ∈ normalDom S σ ℓ u₀,
      t < (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u)
    (hfuture : ∀ t ∈ normalDom S σ ℓ u₀,
      S.C2ConeAt (normalGeo S σ ℓ u₀ t)
        (vel (E := E) (normalGeo S σ ℓ u₀) t)) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomp
  have hmax := (normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)).2.2.2
  have hD : normalDom S σ ℓ u₀ = Set.univ := hcomp
    (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) hmax hfuture
  let B : ℝ := (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u
  have hB : B + 1 ∈ normalDom S σ ℓ u₀ := by
    rw [hD]
    exact Set.mem_univ _
  have hlt := haffine (B + 1) hB
  dsimp [B] at hlt
  linarith

/-- The same obstruction consumes only the initial future orientation of the null normal: the
geodesic propagation theorem supplies the future-causal hypothesis used above. -/
theorem c2_affine_obstruction_not_complete_of_initial_future
    {d : ℕ} [NeZero d] (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (hσ : SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀)
    (haffine : ∀ t ∈ normalDom S σ ℓ u₀,
      t < (d : ℝ) / -SG32Spec.nullExpansion S σ ℓ u₀ u)
    (hfuture₀ : S.IsFutureVecC2 (σ u₀) (ℓ u₀)) :
    ¬ S.C2IsCausallyComplete := by
  have hspec := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hinitne : vel (E := E) (normalGeo S σ ℓ u₀) 0 ≠ 0 := by
    rw [hspec.2.2.1]
    exact hσ.2.2.2.2.2
  have hinitfuture : S.IsFutureVecC2 (normalGeo S σ ℓ u₀ 0)
      (vel (E := E) (normalGeo S σ ℓ u₀) 0) := by
    rw [hspec.2.1, hspec.2.2.1]
    exact hfuture₀
  have hprop := hspec.2.2.2.1.future_causal_of_initial hspec.1 hinitne
    (normalGeo_null S hσ hspec.1).le hinitfuture
  exact c2_affine_obstruction_not_complete (S := S) σ ℓ u₀ u haffine
    (fun t ht =>
      let hp := hprop t ht
      ⟨hp.1, hp.2.1, hp.2.2⟩)

end LorentzSpacetimeC2

end SingularityLab.Geometry
