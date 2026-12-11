import Mathlib




namespace SingularityLab.Geometry

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of a continuous bilinear form. -/
def IsSymmForm (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop := ∀ u v, b u v = b v u

/-- Lorentzian signature `(-,+,…,+)`: symmetric, with a timelike `e₀` whose orthogonal complement
is positive definite. -/
def IsLorentzian (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  IsSymmForm b ∧ ∃ e₀ : E, b e₀ e₀ < 0 ∧ ∀ w, b e₀ w = 0 → w ≠ 0 → 0 < b w w





namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

theorem symm (hb : IsLorentzian b) (u v : E) : b u v = b v u := hb.1 u v







/-- Nondegeneracy: `b v · = 0` forces `v = 0`. -/
theorem eq_zero_of_forall (hb : IsLorentzian b) {v : E} (hv : ∀ w, b v w = 0) : v = 0 := by
  obtain ⟨e₀, -, hpos⟩ := hb.2
  by_contra h
  have h1 : b e₀ v = 0 := by rw [hb.symm]; exact hv e₀
  have := hpos v h1 h
  rw [hv v] at this
  exact lt_irrefl _ this

theorem injective (hb : IsLorentzian b) : Function.Injective b := by
  intro u v huv
  have : u - v = 0 := hb.eq_zero_of_forall fun w => by
    simp [map_sub, huv]
  exact sub_eq_zero.1 this

/-- In finite dimension a Lorentzian form is an isomorphism `E ≃L (E →L ℝ)`. -/
theorem isInvertible [FiniteDimensional ℝ E] (hb : IsLorentzian b) : b.IsInvertible := by
  have hinj : Function.Injective (b : E →ₗ[ℝ] E →L[ℝ] ℝ) := hb.injective
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  let e : E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearEquiv.ofBijective (b : E →ₗ[ℝ] E →L[ℝ] ℝ) ⟨hinj, hsurj⟩
  exact ⟨e.toContinuousLinearEquiv, by ext; rfl⟩











end IsLorentzian

end SingularityLab.Geometry
