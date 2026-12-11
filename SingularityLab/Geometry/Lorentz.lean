import Mathlib

/-!
# SG-02 A: Lorentzian bilinear algebra (pointwise)

A continuous bilinear form `b : E →L[ℝ] E →L[ℝ] ℝ` on a real normed space is *Lorentzian* if it is
symmetric and there is a vector `e₀` with `b e₀ e₀ < 0` whose `b`-orthogonal complement is positive
definite.  This is the signature condition `(-,+,…,+)`: the negative index (maximal dimension of a
`b`-negative definite subspace) is exactly one — `span e₀` is one (`negIndex_ge_one`), and no
subspace of dimension `≥ 2` is negative definite (`lorentz_index_one` for planes, `negIndex_le_one`
for arbitrary subspaces).  Dimension `4` is imposed separately where the space-time statements need
it (`finrank ℝ E = 4`).

Proved consequences used later (all from the definition, nothing assumed):

* nondegeneracy (`IsLorentzian.injective`, `IsLorentzian.isInvertible` in finite dimension);
* `T⊥` is positive definite for timelike `T` (`pos_of_perp_timelike`);
* for null `k ≠ 0`, `k⊥` is positive semidefinite with radical exactly `span k`
  (`nonneg_of_perp_null`, `eq_smul_of_perp_null`): this is the positive-definite screen metric on
  the quotient `k⊥ / span k`.
-/

namespace SingularityLab.Geometry

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of a continuous bilinear form. -/
def IsSymmForm (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop := ∀ u v, b u v = b v u

/-- Lorentzian signature `(-,+,…,+)`: symmetric, with a timelike `e₀` whose orthogonal complement
is positive definite. -/
def IsLorentzian (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  IsSymmForm b ∧ ∃ e₀ : E, b e₀ e₀ < 0 ∧ ∀ w, b e₀ w = 0 → w ≠ 0 → 0 < b w w

/-- Expansion of `b (a x + c y) (a x + c y)` for a symmetric form. -/
theorem symm_form_comb {b : E →L[ℝ] E →L[ℝ] ℝ} (hs : IsSymmForm b) (a c : ℝ) (x y : E) :
    b (a • x + c • y) (a • x + c • y) = a ^ 2 * b x x + 2 * a * c * b x y + c ^ 2 * b y y := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs y x]
  ring

/-- For any `e, x, y` there is a nontrivial combination `a x + c y` orthogonal to `e`. -/
theorem exists_comb_perp (b : E →L[ℝ] E →L[ℝ] ℝ) (e x y : E) :
    ∃ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) ∧ b e (a • x + c • y) = 0 := by
  by_cases h : b e y = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h]⟩
  · refine ⟨b e y, -b e x, Or.inl h, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    ring

namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

theorem symm (hb : IsLorentzian b) (u v : E) : b u v = b v u := hb.1 u v

/-- **Index one.** No two vectors span a negative definite plane. -/
theorem lorentz_index_one (hb : IsLorentzian b) (x y : E)
    (hneg : ∀ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) → b (a • x + c • y) (a • x + c • y) < 0) : False := by
  obtain ⟨e₀, -, hpos⟩ := hb.2
  obtain ⟨a, c, hac, hperp⟩ := exists_comb_perp b e₀ x y
  have hlt := hneg a c hac
  by_cases hz : a • x + c • y = 0
  · rw [hz] at hlt
    simp at hlt
  · exact absurd (hpos _ hperp hz) (not_lt.2 hlt.le)

/-- **Negative index at most one**: every `b`-negative definite subspace has dimension `≤ 1`. -/
theorem negIndex_le_one [FiniteDimensional ℝ E] (hb : IsLorentzian b) (W : Submodule ℝ E)
    (hW : ∀ w ∈ W, w ≠ 0 → b w w < 0) : Module.finrank ℝ W ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ : ∃ x : W, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Subsingleton W := ⟨fun a c => by rw [hall a, hall c]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) h hx
  refine hb.lorentz_index_one (x : E) (y : E) fun a c hac => ?_
  have hmem : a • (x : E) + c • (y : E) ∈ W := W.add_mem (W.smul_mem a x.2) (W.smul_mem c y.2)
  refine hW _ hmem fun h0 => ?_
  have h0' : a • x + c • y = 0 := by
    apply Subtype.ext
    simpa using h0
  obtain ⟨ha, hc⟩ := LinearIndependent.pair_iff.1 hxy a c h0'
  rcases hac with h | h <;> contradiction

/-- **Negative index at least one**: `span e₀` is negative definite. -/
theorem negIndex_ge_one (hb : IsLorentzian b) :
    ∃ e₀ : E, e₀ ≠ 0 ∧ ∀ c : ℝ, c ≠ 0 → b (c • e₀) (c • e₀) < 0 := by
  obtain ⟨e₀, he₀, -⟩ := hb.2
  refine ⟨e₀, fun h => by rw [h] at he₀; simp at he₀, fun c hc => ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  have : 0 < c * c := mul_self_pos.2 hc
  nlinarith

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

/-- **`T⊥` is positive definite** for every timelike `T`. -/
theorem pos_of_perp_timelike (hb : IsLorentzian b) {T w : E} (hT : b T T < 0) (hw : b T w = 0)
    (hw0 : w ≠ 0) : 0 < b w w := by
  by_contra hle
  push Not at hle
  obtain ⟨e₀, -, hpos⟩ := hb.2
  obtain ⟨a, c, hac, hperp⟩ := exists_comb_perp b e₀ T w
  have hq := symm_form_comb hb.1 a c T w
  rw [hw] at hq
  by_cases hz : a • T + c • w = 0
  · have h1 : b T (a • T + c • w) = 0 := by rw [hz, map_zero]
    simp only [map_add, map_smul, smul_eq_mul, hw, mul_zero, add_zero] at h1
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hT.ne
    rw [ha, zero_smul, zero_add] at hz
    have hc : c = 0 := by
      rcases smul_eq_zero.1 hz with h | h
      · exact h
      · exact absurd h hw0
    rcases hac with h | h <;> contradiction
  · have := hpos _ hperp hz
    rw [hq] at this
    nlinarith [sq_nonneg a, sq_nonneg c]

/-- For null `k ≠ 0`, the orthogonal complement `k⊥` is positive semidefinite. -/
theorem nonneg_of_perp_null (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) : 0 ≤ b w w := by
  by_contra hlt
  push Not at hlt
  have := hb.pos_of_perp_timelike hlt (by rw [hb.symm]; exact hw) hk0
  rw [hk] at this
  exact lt_irrefl _ this

/-- For null `k ≠ 0`, the radical of `b` on `k⊥` is exactly `span k`: the screen quotient
`k⊥ / span k` carries a positive definite induced form. -/
theorem eq_smul_of_perp_null (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) (hww : b w w = 0) : ∃ c : ℝ, w = c • k := by
  obtain ⟨e₀, -, hpos⟩ := hb.2
  obtain ⟨a, c, hac, hperp⟩ := exists_comb_perp b e₀ k w
  have hq := symm_form_comb hb.1 a c k w
  rw [hk, hw, hww] at hq
  by_cases hz : a • k + c • w = 0
  · by_cases hc : c = 0
    · rw [hc, zero_smul, add_zero] at hz
      rcases hac with ha | ha
      · rcases smul_eq_zero.1 hz with h | h
        · exact absurd h ha
        · exact absurd h hk0
      · exact absurd hc ha
    · refine ⟨-a / c, ?_⟩
      have : c • w = -(a • k) := eq_neg_of_add_eq_zero_right hz
      calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = (-a / c) • k := by rw [this, smul_neg, smul_smul, neg_div, neg_smul, div_eq_inv_mul]
  · have := hpos _ hperp hz
    rw [hq] at this
    norm_num at this

/-- Positive definiteness of the induced screen form on `k⊥ / span k`: a vector of `k⊥` outside
`span k` has strictly positive square. -/
theorem pos_of_perp_null_not_mem (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) (hspan : ∀ c : ℝ, w ≠ c • k) : 0 < b w w := by
  rcases (hb.nonneg_of_perp_null hk hk0 hw).lt_or_eq with h | h
  · exact h
  · obtain ⟨c, hc⟩ := hb.eq_smul_of_perp_null hk hk0 hw h.symm
    exact absurd hc (hspan c)

/-- The induced screen form is well defined on `k⊥ / span k`: adding multiples of the null `k`
to vectors of `k⊥` does not change their products. -/
theorem screen_form_well_defined (hb : IsLorentzian b) {k v w : E} (hk : b k k = 0)
    (hv : b k v = 0) (hw : b k w = 0) (α β : ℝ) :
    b (v + α • k) (w + β • k) = b v w := by
  have hv' : b v k = 0 := by rw [hb.symm]; exact hv
  simp [map_add, map_smul, hk, hw, hv']

end IsLorentzian

end SingularityLab.Geometry
