import SingularityLab.Geometry.C2HPDefs
import SingularityLab.Geometry.Completeness

/-!
# Finite affine endpoints for actual maximal C² causal geodesics

This is a consequence of the actual maximal affine domain being a nonempty open interval.
It does not derive incompleteness from any trapping or curvature condition.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The finite upper endpoint of a bounded actual maximal affine domain is not attained. -/
theorem c2_finite_upper_end {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (hD : BddAbove D) :
    ∃ T : ℝ, IsLUB D T ∧ ∀ t ∈ D, t < T := by
  refine ⟨sSup D, isLUB_csSup hG.1.2.2.1 hD, fun t ht => ?_⟩
  refine lt_of_le_of_ne (le_csSup hD ht) fun heq => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG.1.1 t ht
  have hd : dist (t + ε / 2) t < ε := by
    rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hb := le_csSup hD (hball hd)
  linarith

/-- The finite lower endpoint of a bounded actual maximal affine domain is not attained. -/
theorem c2_finite_lower_end {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (hD : BddBelow D) :
    ∃ T : ℝ, IsGLB D T ∧ ∀ t ∈ D, T < t := by
  refine ⟨sInf D, isGLB_csInf hG.1.2.2.1 hD, fun t ht => ?_⟩
  refine lt_of_le_of_ne (csInf_le hD ht) fun heq => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG.1.1 t ht
  have hd : dist (t - ε / 2) t < ε := by
    rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hb := csInf_le hD (hball hd)
  linarith

/-- Failure of actual C² causal completeness gives a maximal causal geodesic with a finite
unattained affine endpoint.  An arbitrary coordinate restriction cannot serve as this witness. -/
theorem c2_exists_incomplete_end (h : ¬ S.C2IsCausallyComplete) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) := by
  classical
  simp only [C2IsCausallyComplete, not_forall, exists_prop] at h
  obtain ⟨G, D, hG, hC, hD⟩ := h
  refine ⟨G, D, hG, hC, ?_⟩
  by_cases ha : BddAbove D
  · obtain ⟨T, hT⟩ := c2_finite_upper_end hG ha
    exact ⟨T, Or.inl hT⟩
  · have hb : BddBelow D := by
      by_contra hb
      exact hD (LorentzSpacetime.eq_univ_of_unbounded hG.1.2.1 ha hb)
    obtain ⟨T, hT⟩ := c2_finite_lower_end hG hb
    exact ⟨T, Or.inr hT⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
