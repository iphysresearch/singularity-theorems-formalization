import SingularityLab.Geometry.ClassicalHP

/-!
# SG-04 C: controls for the classical hypotheses

* `exists_maximal_causal (x : X)`: through every given point there is a maximal geodesic with
  future causal velocity.  So on a **non-empty** space-time the universal quantifiers of
  `CausalGeneric` and `IsCausallyComplete` range over a non-empty family; for empty `X` they hold
  vacuously (the trapping data of the main theorem are themselves non-empty).
* Minkowski space (`minkowskiSpacetime`, curvature zero): it satisfies Ricci convergence
  (`minkowski_ricciConvergence`) but **not** causal genericity (`minkowski_not_causalGeneric`);
  so Ricci convergence alone does not imply genericity.  It is **not** proved here that Minkowski
  satisfies chronology or `HPTrappingCondition`, so this is not an independence result for
  genericity relative to all other hypotheses of `hawking_penrose_classical`; the expected-failure
  file only checks that the missing input is exactly the genericity goal.
* **Matrix-level control only** (not a space-time counterexample):
  `MatrixODE.generic_not_trace_pos` — the focusing hypotheses of the matrix layer (a non-zero
  symmetric tidal matrix with non-negative trace, `tidal_eq_zero_of_index_nonneg`) do not force a
  strictly positive trace; genericity is not the strict Ricci condition `Ric(T,T) > 0`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab

namespace MatrixODE

/-- **Matrix-level control**: a non-zero symmetric tidal matrix with zero trace. -/
theorem generic_not_trace_pos :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, K.transpose = K ∧ K ≠ 0 ∧ K.trace = 0 := by
  refine ⟨!![1, 0; 0, -1], ?_, fun h => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have := congrFun (congrFun h 0) 0
    simp at this
  · simp [Matrix.trace]

end MatrixODE

namespace Geometry

open Set

namespace LorentzSpacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-- Every space-time has a maximal geodesic with future causal (timelike) velocity. -/
theorem exists_maximal_causal (x : X) : ∃ (G : ℝ → X) (D : Set ℝ),
    S.IsMaximalSpacetimeGeodesic G D ∧ ∀ t ∈ D, S.CCone (G t) (vel G t) := by
  obtain ⟨h0, hp, hv, hmax, -⟩ := S.geodAt_spec x (S.timeAt x)
  have hτ := tCone_timeAt (S := S) x
  have hC : S.CCone x (S.timeAt x) := ⟨fun h0 => by
      have := hτ.1; rw [h0, map_zero] at this; exact lt_irrefl _ this,
    hτ.1.le, hτ.2⟩
  have hC0 : S.CCone (S.geodAt x (S.timeAt x) 0) (vel (S.geodAt x (S.timeAt x)) 0) := by
    rw [hp, hv]; exact hC
  exact ⟨_, _, hmax, hmax.1.cCone_const S h0 hC0⟩

end LorentzSpacetime

/-- Minkowski space satisfies the Ricci convergence condition. -/
theorem minkowski_ricciConvergence : minkowskiSpacetime.RicciConvergence := fun x v _ => by
  show 0 ≤ Minkowski.minkowski.ricci _ v v
  rw [Minkowski.minkowski_ricci]

/-- No point and direction of Minkowski space is generic (the curvature vanishes). -/
theorem minkowski_not_isGenericAt (x v : Minkowski.E4) : ¬ minkowskiSpacetime.IsGenericAt x v := by
  rintro ⟨a, b, c, d, h⟩
  apply h
  show Minkowski.minkowski.genTensor _ v a b c d = 0
  simp [LorentzMetric.genTensor, LorentzMetric.tidalForm, LorentzMetric.Rm,
    Minkowski.minkowski_riem]

/-- **Minkowski space is not causally generic.** -/
theorem minkowski_not_causalGeneric : ¬ minkowskiSpacetime.CausalGeneric := by
  intro h
  obtain ⟨G, D, hG, hC⟩ :=
    LorentzSpacetime.exists_maximal_causal (S := minkowskiSpacetime) (0 : Minkowski.E4)
  obtain ⟨t, -, ht⟩ := h G D hG hC
  exact minkowski_not_isGenericAt _ _ ht

end Geometry

end SingularityLab
