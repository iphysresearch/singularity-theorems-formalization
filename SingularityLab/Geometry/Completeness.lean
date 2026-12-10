import SingularityLab.Geometry.HawkingPenrose

/-!
# SG-04 A: causal geodesic completeness and incompleteness witnesses

`IsCausallyComplete`: every maximal space-time geodesic (`IsMaximalSpacetimeGeodesic`, maximal
affine parameter domain) whose velocity is a non-zero future causal vector is defined on all of
`ℝ`.  This is the standard notion of causal geodesic completeness (HP 1970 p. 539): the domain is
the *maximal affine* domain, not a truncated interval, a coordinate end point, a degeneracy of the
screen Jacobi tensor, or an end point of the curve.

* `IsCausallyComplete.past`: the past-directed causal geodesics are complete as well (affine
  reversal `t ↦ −t`; a past-directed maximal geodesic reversed is a future-directed maximal one).
* `not_isCausallyComplete_iff`: incompleteness means a maximal future causal geodesic whose
  domain is not `ℝ`.
* `exists_incomplete_end`: **finite end witness** — for such a geodesic the maximal domain, an
  open interval, has a finite supremum not attained (future incompleteness) or a finite infimum not
  attained (past incompleteness).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Causal geodesic completeness**: every maximal space-time geodesic with non-zero future
causal velocity has maximal affine domain `ℝ`. -/
def IsCausallyComplete : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.CCone (G t) (vel G t)) → D = univ

variable {S}

theorem rev_isMaximalSpacetimeGeodesic {G : ℝ → X} {D : Set ℝ} :
    S.rev.IsMaximalSpacetimeGeodesic G D ↔ S.IsMaximalSpacetimeGeodesic G D := Iff.rfl

/-- Past-directed maximal causal geodesics of a causally complete space-time are complete. -/
theorem IsCausallyComplete.past (h : S.IsCausallyComplete) {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (hC : ∀ t ∈ D, S.CCone (G t) (-vel G t)) :
    D = univ := by
  have hG' := rev_isMaximalSpacetimeGeodesic.1 hG.reverse
  have hC' : ∀ t ∈ (fun u => -u) ⁻¹' D, S.CCone ((fun u => G (-u)) t) (vel (fun u => G (-u)) t) :=
    fun t ht => by rw [vel_comp_neg]; exact hC (-t) ht
  have := h _ _ hG' hC'
  ext t
  simp only [mem_univ, iff_true]
  have : -t ∈ (fun u => -u) ⁻¹' D := by rw [this]; exact mem_univ _
  simpa using this

/-- An open preconnected subset of `ℝ` unbounded in both directions is `ℝ`. -/
theorem eq_univ_of_unbounded {D : Set ℝ} (hc : IsPreconnected D) (ha : ¬ BddAbove D)
    (hb : ¬ BddBelow D) : D = univ := by
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨u, hu, hxu⟩ := not_bddAbove_iff.1 ha x
  obtain ⟨l, hl, hlx⟩ := not_bddBelow_iff.1 hb x
  exact hc.Icc_subset hl hu ⟨hlx.le, hxu.le⟩

theorem not_isCausallyComplete_iff :
    ¬ S.IsCausallyComplete ↔ ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ D ≠ univ := by
  simp only [IsCausallyComplete, not_forall, exists_prop]

/-- **Incompleteness witness with a finite affine end**: a maximal future causal geodesic whose
maximal domain `D` (an open interval) ends at a finite parameter `T` on the future side
(`T = sup D`, not attained) or on the past side (`T = inf D`, not attained). -/
theorem exists_incomplete_end (h : ¬ S.IsCausallyComplete) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) := by
  obtain ⟨G, D, hG, hC, hD⟩ := not_isCausallyComplete_iff.1 h
  refine ⟨G, D, hG, hC, ?_⟩
  have hDo : IsOpen D := hG.1.1
  have hDn : D.Nonempty := hG.1.2.2.1
  by_cases ha : BddAbove D
  · refine ⟨sSup D, Or.inl ⟨isLUB_csSup hDn ha, fun t ht => ?_⟩⟩
    refine lt_of_le_of_ne (le_csSup ha ht) fun heq => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo t ht
    have hd : dist (t + ε / 2) t < ε := by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have : t + ε / 2 ∈ D := hball hd
    have := le_csSup ha this
    linarith
  · have hb : BddBelow D := by
      by_contra hb
      exact hD (eq_univ_of_unbounded hG.1.2.1 ha hb)
    refine ⟨sInf D, Or.inr ⟨isGLB_csInf hDn hb, fun t ht => ?_⟩⟩
    refine lt_of_le_of_ne (csInf_le hb ht) fun heq => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo t ht
    have hd : dist (t - ε / 2) t < ε := by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have : t - ε / 2 ∈ D := hball hd
    have := csInf_le hb this
    linarith

end LorentzSpacetime

end SingularityLab.Geometry
