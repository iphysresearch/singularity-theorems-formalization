import SingularityLab.Geometry.C2TrappedFocalEvent
import SingularityLab.Geometry.C2Completeness

/-!
# Selected future null normals and the actual focal/finite-end dichotomy

Orientation is imposed on two selected normals of one selected local surface, never on every
normal to every local surface.  Distinct positive rays are explicit.  This local data is not yet
a compact embedded trapped surface: no carrier or global atlas is asserted by this module.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A choice of the two different future null normal rays at one local spacelike surface. -/
structure C2SelectedFutureNullPair where
  σ : (Fin 2 → ℝ) → X
  ellPlus : (Fin 2 → ℝ) → E
  ellMinus : (Fin 2 → ℝ) → E
  u₀ : Fin 2 → ℝ
  frame : Fin 2 → Fin 2 → ℝ
  plus_normal : IsNullNormalSurfaceAt S σ ellPlus u₀
  minus_normal : IsNullNormalSurfaceAt S σ ellMinus u₀
  orthonormal : IsOrthonormalTangent S σ u₀ frame
  plus_future : S.IsFutureVecC2 (σ u₀) (ellPlus u₀)
  minus_future : S.IsFutureVecC2 (σ u₀) (ellMinus u₀)
  different_rays : ∀ a : ℝ, 0 < a → ellMinus u₀ ≠ a • ellPlus u₀

/-- The two selected future expansions contract at the same local surface point. -/
structure C2SelectedFutureTrappedPoint extends C2SelectedFutureNullPair S where
  plus_contracting : nullExpansion S σ ellPlus u₀ frame < 0
  minus_contracting : nullExpansion S σ ellMinus u₀ frame < 0

variable {S}

/-- A selected future null normal remains nonzero, null and future on its entire actual
maximal affine domain. -/
theorem C2SelectedFutureNullPair.plus_maximal_future_null
    (P : C2SelectedFutureNullPair S) :
    S.IsMaximalSpacetimeGeodesic (normalGeo S P.σ P.ellPlus P.u₀)
      (normalDom S P.σ P.ellPlus P.u₀) ∧
      ∀ t ∈ normalDom S P.σ P.ellPlus P.u₀,
        S.C2ConeAt (normalGeo S P.σ P.ellPlus P.u₀ t)
          (vel (E := E) (normalGeo S P.σ P.ellPlus P.u₀) t) ∧
        S.gA (normalGeo S P.σ P.ellPlus P.u₀)
          (vel (normalGeo S P.σ P.ellPlus P.u₀))
          (vel (normalGeo S P.σ P.ellPlus P.u₀)) t = 0 := by
  obtain ⟨h0, hp, hv, hmax⟩ :=
    normalGeo_spec S (σ := P.σ) (ℓ := P.ellPlus) (u₀ := P.u₀)
  have hn : ∀ {t}, t ∈ normalDom S P.σ P.ellPlus P.u₀ →
      S.gA (normalGeo S P.σ P.ellPlus P.u₀)
        (vel (normalGeo S P.σ P.ellPlus P.u₀))
        (vel (normalGeo S P.σ P.ellPlus P.u₀)) t = 0 :=
    fun ht => normalGeo_null S P.plus_normal ht
  have hprop := hmax.1.future_causal_of_initial h0
    (by rw [hv]; exact P.plus_normal.2.2.2.2.2)
    (hn h0).le (by rw [hp, hv]; exact P.plus_future)
  exact ⟨hmax, fun t ht => ⟨hprop t ht, hn ht⟩⟩

/-- On a chosen contracting future normal, pointwise Ricci convergence yields either a genuine
finite future affine endpoint of that maximal null geodesic or a surface focal certificate.
The Jacobi family is constructed by the proved SG32 existence theorem, not assumed as a provider.
This is a local dichotomy; its focal branch is not a global singularity theorem. -/
theorem C2SelectedFutureTrappedPoint.finite_end_or_focal
    (P : C2SelectedFutureTrappedPoint S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    (∃ T : ℝ, IsLUB (normalDom S P.σ P.ellPlus P.u₀) T ∧
      ∀ t ∈ normalDom S P.σ P.ellPlus P.u₀, t < T) ∨
    ∃ J : Fin 2 → ℝ → E, IsSurfaceJacobi S P.σ P.ellPlus P.u₀ P.frame J ∧
      Nonempty (C2FocalTimeCertificate (S := S) 2 P.σ P.ellPlus P.u₀ P.frame J) := by
  have hd : Module.finrank ℝ E = 2 + 1 + 1 := by omega
  have hframe := adaptedNullFrame S 2 hd P.σ P.ellPlus P.u₀ P.plus_normal
  obtain ⟨J, hJ⟩ := (hframe.2.2.2.2.2.2 P.frame P.orthonormal).2
  have hmax := P.toC2SelectedFutureNullPair.plus_maximal_future_null
  have hR : ∀ t ∈ normalDom S P.σ P.ellPlus P.u₀, 0 ≤ t →
      0 ≤ S.ricA (normalGeo S P.σ P.ellPlus P.u₀) t := by
    intro t ht _
    exact hRic _ _ (hmax.2 t ht).1
  have hDich := c2_trapped_focal_dichotomy 2 hd (by norm_num) P.σ P.ellPlus
    P.u₀ P.frame P.plus_normal P.orthonormal P.plus_contracting hR J hJ
  rcases hDich with hfocus | haffine
  · exact Or.inr ⟨J, hJ, ⟨hfocus⟩⟩
  · exact Or.inl (c2_finite_upper_end hmax.1
      ⟨2 / -nullExpansion S P.σ P.ellPlus P.u₀ P.frame, fun t ht => (haffine t ht).le⟩)

/-- The finite-end branch contradicts completeness using the actual selected maximal ray. -/
theorem C2SelectedFutureTrappedPoint.incomplete_or_focal
    (P : C2SelectedFutureTrappedPoint S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    (¬ S.C2IsCausallyComplete) ∨
    ∃ J : Fin 2 → ℝ → E, IsSurfaceJacobi S P.σ P.ellPlus P.u₀ P.frame J ∧
      Nonempty (C2FocalTimeCertificate (S := S) 2 P.σ P.ellPlus P.u₀ P.frame J) := by
  rcases P.finite_end_or_focal hdim hRic with ⟨T, hT, hlt⟩ | hf
  · left
    intro hc
    have hm := P.toC2SelectedFutureNullPair.plus_maximal_future_null
    have hD := hc _ _ hm.1 (fun t ht => (hm.2 t ht).1)
    have ht : T ∈ normalDom S P.σ P.ellPlus P.u₀ := by rw [hD]; exact mem_univ _
    exact (lt_irrefl T) (hlt T ht)
  · exact Or.inr hf

end LorentzSpacetimeC2
end SingularityLab.Geometry
