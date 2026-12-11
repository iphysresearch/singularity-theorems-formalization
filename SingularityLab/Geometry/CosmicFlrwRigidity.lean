import SingularityLab.Geometry.CosmicFlrwCurvature
import SingularityLab.Geometry.AverageConvergence
import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.Geometry.ClassicalHP
import SingularityLab.Geometry.CausalSets
import SingularityLab.Geometry.AlongODE
import SingularityLab.MatrixODE.PlateauAverage
import SingularityLab.MatrixODE.IndexForm

/-!
# SG-14 C: plateau-average rigidity of full-cosmic-time flat FLRW and the candidate exclusion

For an arbitrary `a : ℝ → ℝ` with `ha : ContDiff ℝ (⊤ : ℕ∞) a` and `hpos : ∀ t, 0 < a t` (no other
input), on the actual space-time `S_a = spacetime a ha hpos`:

* **Comoving lines** (`line_geodesic`, `line_maximal`, `line_unit`): for every `y ∈ ℝ³`,
  `G_y(s) = (s, y)` is a space-time geodesic on all of `ℝ` (hence maximal), future timelike with
  `g(G_y′, G_y′) = −1`; `ricA_line`: the actual `Ric(G_y′, G_y′)(s) = −3a″(s)/a(s)`
  (`= tr matK`, `ricA_line_eq_trace`).  So the averaged condition is never vacuous on `S_a`.
* **Matrix route A** (regular homogeneous data `A = aI₃`, `P = a′I₃`, `K = −(a″/a)I₃`, not a
  point-source Jacobi tensor): `A′ = P`, `P′ = −KA`, `K` continuous symmetric, `PA⁻¹` symmetric,
  `det A = a³ ≠ 0`; the old `index_nonneg_regular` gives every index form `≥ 0`
  (`index_nonneg`), and the old `tidal_eq_zero_of_index_avg` gives `K ≡ 0` from
  `PlateauAverageNonneg (tr K)` (`matK_eq_zero_of_avg`), i.e. `a″ ≡ 0` (`deriv2_eq_zero_of_avg`).
  No pointwise Ricci sign is used.
* `const_of_deriv2_eq_zero`: `a″ ≡ 0` on `ℝ` makes `a` affine; positivity on **all** of `ℝ`
  excludes a non-zero slope.
* Converse (`met_ricci_eq_zero_of_const`, `riem_eq_zero_of_const`): for constant `a` the actual
  Ricci (and Riemann) tensor vanishes, so **every** complete future timelike geodesic satisfies the
  average (`plateauAverageNonneg_of_nonneg`).
* **Main** `timelikePlateauAverage_iff`: `S_a.TimelikePlateauAverage ↔ ∃ c > 0, a ≡ c`.
* **Exclusion through the original genericity**: for constant `a` the actual tidal form along
  `e₀` vanishes, so no point of any comoving maximal line is generic (`line_not_generic`), and
  `¬ (TimelikePlateauAverage ∧ CausalGeneric)` (`not_TPA_and_causalGeneric`); in particular
  `S_a` is never a witness of `H ∧ New ∧ ¬Old` (`no_H_new_not_old`).  The HP root theorem is not
  used anywhere.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace CosmicFlrw

open ContinuousLinearMap Set Matrix MatrixODE
open Minkowski (E4 ev)
open PlaneWave (chartAt_apply vel_eq refl_mem_atlas)
open Flrw (sdot)

variable {a : ℝ → ℝ}

/-! ### The comoving lines -/

theorem hasDerivAt_line (y : Fin 3 → ℝ) (s : ℝ) : HasDerivAt (line y) (ev 0) s := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [line, ev] using hasDerivAt_id' s
  all_goals simpa [line, ev] using hasDerivAt_const s _

theorem deriv_line (y : Fin 3 → ℝ) : deriv (line y) = fun _ => ev 0 :=
  funext fun s => (hasDerivAt_line y s).deriv

theorem line_time (y : Fin 3 → ℝ) (s : ℝ) : line y s 0 = s := by simp [line]

variable (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
include ha hpos

theorem isSpacetimeGeodesic_iff (G : ℝ → E4) (I : Set ℝ) :
    (spacetime a ha hpos).IsSpacetimeGeodesic G I ↔ (metric a ha hpos).IsGeodesic G I := by
  constructor
  · intro h
    exact LorentzSpacetime.IsSpacetimeGeodesic.chart (spacetime a ha hpos) h refl_mem_atlas h.1
      h.2.1 h.2.2.1 subset_rfl fun _ _ => mem_univ _
  · intro h
    exact ⟨h.isOpen, h.isPreconnected, h.nonempty, fun _ ht =>
      ⟨OpenPartialHomeomorph.refl E4, refl_mem_atlas, I, ht, subset_rfl, fun _ _ => mem_univ _,
        h⟩⟩

/-- **Every comoving line is a space-time geodesic on all of `ℝ`.** -/
theorem line_geodesic (y : Fin 3 → ℝ) : (spacetime a ha hpos).IsSpacetimeGeodesic (line y) univ := by
  refine (isSpacetimeGeodesic_iff ha hpos _ _).2 ⟨isOpen_univ, isPreconnected_univ, univ_nonempty,
    fun _ _ => mem_univ _, fun t _ => by rw [deriv_line]; exact hasDerivAt_line y t,
    fun t _ => ?_⟩
  rw [deriv_line, (Γ_coord ha hpos _).1, neg_zero]
  exact hasDerivAt_const t _

/-- **Every comoving line is maximal** (its domain is already `ℝ`). -/
theorem line_maximal (y : Fin 3 → ℝ) :
    (spacetime a ha hpos).IsMaximalSpacetimeGeodesic (line y) univ :=
  ⟨line_geodesic ha hpos y, fun _ _ _ _ _ => subset_univ _⟩

/-- **Every comoving line is future timelike with unit speed** (`t` is proper time). -/
theorem line_unit (y : Fin 3 → ℝ) (s : ℝ) :
    (spacetime a ha hpos).TCone (line y s) (vel (line y) s) ∧
      (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s = -1 := by
  have hgA : (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s = -1 := by
    simp only [LorentzSpacetime.gA]
    rw [met_g_apply, vel_eq, deriv_line, g_apply]
    simp [ev, sdot]
  refine ⟨⟨?_, ?_⟩, hgA⟩
  · rw [show ((spacetime a ha hpos).met (line y s)).g (chartAt E4 (line y s) (line y s))
        (vel (line y) s) (vel (line y) s) =
        (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s from rfl, hgA]
    norm_num
  · rw [isFutureVec_iff, vel_eq, deriv_line]
    simp [ev]

/-- **The Ricci bridge on the actual comoving lines**: `Ric(G_y′, G_y′)(s) = −3a″(s)/a(s)`. -/
theorem ricA_line (y : Fin 3 → ℝ) (s : ℝ) :
    (spacetime a ha hpos).ricA (line y) s = -3 * (deriv (deriv a) s / a s) := by
  simp only [LorentzSpacetime.ricA]
  rw [met_ricci, vel_eq, deriv_line, line_time]
  simp [ev, sdot]

theorem ricA_line_eq_trace (y : Fin 3 → ℝ) :
    (spacetime a ha hpos).ricA (line y) = fun t => (matK a t).trace :=
  funext fun t => by rw [ricA_line, trace_matK]

/-- The averaged timelike condition is **not vacuous** on `S_a`. -/
theorem exists_complete_unit_timeline : ∃ G : ℝ → E4,
    (spacetime a ha hpos).IsMaximalSpacetimeGeodesic G univ ∧
      ∀ t, (spacetime a ha hpos).TCone (G t) (vel G t) ∧
        (spacetime a ha hpos).gA G (vel G) (vel G) t = -1 :=
  ⟨line 0, line_maximal ha hpos 0, line_unit ha hpos 0⟩

/-! ### Matrix route A -/

omit hpos in
theorem hasMDerivAt_matA (t : ℝ) : HasMDerivAt (matA a) (matP a t) t := by
  intro i j
  simp only [matA, matP, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_a ha) t).hasDerivAt.mul_const _

omit ha in
theorem neg_matK_mul_matA (t : ℝ) :
    -(matK a t * matA a t) = deriv (deriv a) t • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have ha0 : a t ≠ 0 := (hpos t).ne'
  rw [matK, matA, smul_mul_smul_comm, Matrix.one_mul, ← neg_smul]
  congr 1
  field_simp

theorem hasMDerivAt_matP (t : ℝ) : HasMDerivAt (matP a) (-(matK a t * matA a t)) t := by
  rw [neg_matK_mul_matA hpos]
  intro i j
  simp only [matP, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_deriv_a ha) t).hasDerivAt.mul_const _

theorem continuous_matK : Continuous (matK a) :=
  (((continuous_deriv2_a ha).div (differentiable_a ha).continuous fun t => (hpos t).ne').neg).smul
    continuous_const

omit ha hpos in
theorem matK_symm (t : ℝ) : (matK a t)ᵀ = matK a t := by
  simp [matK, Matrix.transpose_smul, Matrix.transpose_one]

omit ha in
theorem inv_matA (t : ℝ) : (matA a t)⁻¹ = (a t)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [matA, smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ (hpos t).ne', one_smul]

omit ha in
theorem expTensor_eq (t : ℝ) :
    expTensor (matA a t) (matP a t) = (deriv a t / a t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [expTensor, inv_matA hpos, matP, smul_mul_smul_comm, Matrix.one_mul, div_eq_mul_inv]

omit ha in
theorem expTensor_symm (t : ℝ) :
    (expTensor (matA a t) (matP a t))ᵀ = expTensor (matA a t) (matP a t) := by
  rw [expTensor_eq hpos, Matrix.transpose_smul, Matrix.transpose_one]

omit ha hpos in
theorem det_matA (t : ℝ) : (matA a t).det = a t ^ 3 := by
  simp [matA]

/-- **Every index form of the regular data is non-negative** (old `index_nonneg_regular`, on every
finite interval, for every test field vanishing at the end points). -/
theorem index_nonneg : ∀ s b : ℝ, s ≤ b → ∀ V V' : ℝ → Fin 3 → ℝ,
    (∀ t ∈ Icc s b, HasVDerivAt V (V' t) t) → (∀ t ∈ Icc s b, ContinuousAt V' t) →
      V s = 0 → V b = 0 → 0 ≤ indexForm (matK a) V V' s b := by
  intro s b hsb V V' hV hV'c hVs hVb
  exact index_nonneg_regular (S := univ) (A := matA a) (P := matP a) hsb (subset_univ _)
    (fun t _ => hasMDerivAt_matA ha t) (fun t _ => hasMDerivAt_matP ha hpos t)
    (fun t _ => (continuous_matK ha hpos).continuousAt) (fun t _ => expTensor_symm hpos t)
    (fun t _ => by rw [det_matA]; exact pow_ne_zero 3 (hpos t).ne') hV hV'c hVs hVb

/-- **Matrix rigidity**: the plateau average of `tr K` forces `K ≡ 0` (old
`tidal_eq_zero_of_index_avg`; no pointwise sign of `tr K`). -/
theorem matK_eq_zero_of_avg (hav : PlateauAverageNonneg fun t => (matK a t).trace) :
    ∀ t, matK a t = 0 :=
  tidal_eq_zero_of_index_avg (continuous_matK ha hpos) matK_symm hav (index_nonneg ha hpos)

theorem deriv2_eq_zero_of_avg
    (hav : PlateauAverageNonneg fun t => -3 * (deriv (deriv a) t / a t)) :
    ∀ t, deriv (deriv a) t = 0 := by
  have e : (fun t => (matK a t).trace) = fun t => -3 * (deriv (deriv a) t / a t) :=
    funext trace_matK
  rw [← e] at hav
  intro t
  have h := congrFun (congrFun (matK_eq_zero_of_avg ha hpos hav t) 0) 0
  simp only [matK, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.zero_apply, neg_eq_zero] at h
  exact (div_eq_zero_iff.1 h).resolve_right (hpos t).ne'

/-- **Full-line positivity excludes a non-zero slope**: `a″ ≡ 0` on `ℝ` and `a > 0` on `ℝ` force
`a` to be a positive constant. -/
theorem const_of_deriv2_eq_zero (h : ∀ t, deriv (deriv a) t = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c := by
  have hm : ∀ t, deriv a t = deriv a 0 := fun t =>
    is_const_of_deriv_eq_zero (differentiable_deriv_a ha) h t 0
  set m := deriv a 0 with hm_def
  have hf : Differentiable ℝ fun t => a t - m * t :=
    (differentiable_a ha).sub (differentiable_id.const_mul m)
  have hf' : ∀ t, deriv (fun t => a t - m * t) t = 0 := fun t => by
    have h1 : HasDerivAt (fun t => a t - m * t) (deriv a t - m * 1) t :=
      ((differentiable_a ha) t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul m)
    rw [h1.deriv, hm t, mul_one, sub_self]
  have hlin : ∀ t, a t = a 0 + m * t := fun t => by
    have := is_const_of_deriv_eq_zero hf hf' t 0
    simp only [mul_zero, sub_zero] at this
    linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1 := hpos (-(a 0) / m)
    rw [hlin, mul_div_cancel₀ _ hne] at h1
    linarith
  exact ⟨a 0, hpos 0, fun t => by rw [hlin t, hm0, zero_mul, add_zero]⟩

omit ha hpos in
theorem deriv_eq_zero_of_const (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) :
    (∀ t, deriv a t = 0) ∧ ∀ t, deriv (deriv a) t = 0 := by
  obtain ⟨c, -, hac⟩ := hc
  have e : a = fun _ => c := funext hac
  have h1 : ∀ t, deriv a t = 0 := fun t => by rw [e]; exact deriv_const t c
  have e1 : deriv a = fun _ => 0 := funext h1
  exact ⟨h1, fun t => by rw [e1]; exact deriv_const t 0⟩

/-- **Converse geometry**: for constant `a` the actual Ricci tensor vanishes. -/
theorem met_ricci_eq_zero_of_const (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) (x V W : E4) :
    ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W = 0 := by
  obtain ⟨h1, h2⟩ := deriv_eq_zero_of_const hc
  rw [met_ricci, h1, h2]
  simp

/-- For constant `a` the actual Riemann tensor vanishes. -/
theorem riem_eq_zero_of_const (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) (z u v w : E4) :
    (metric a ha hpos).riem z u v w = 0 := by
  obtain ⟨h1, h2⟩ := deriv_eq_zero_of_const hc
  rw [riem_eq]
  ext k
  fin_cases k <;> simp [Rf, h1, h2]

/-! ### Main theorem -/

/-- **SG-14 main theorem.**  On the actual full-cosmic-time flat FLRW space-time `S_a` (any smooth
positive `a`), the timelike plateau-average condition holds **iff** `a` is a positive constant.
Forward: the actual comoving line `G_0`, the Ricci bridge and matrix route A; backward: the
actual vanishing Ricci tensor along every complete future timelike geodesic. -/
theorem timelikePlateauAverage_iff :
    (spacetime a ha hpos).TimelikePlateauAverage ↔ ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c := by
  constructor
  · intro h
    have hav := h (line 0) (line_geodesic ha hpos 0) fun s => (line_unit ha hpos 0 s).1
    have e : (spacetime a ha hpos).ricA (line 0) = fun t => -3 * (deriv (deriv a) t / a t) :=
      funext (ricA_line ha hpos 0)
    rw [e] at hav
    exact const_of_deriv2_eq_zero ha hpos (deriv2_eq_zero_of_avg ha hpos hav)
  · intro hc G _ _
    have e : (spacetime a ha hpos).ricA G = fun _ => 0 :=
      funext fun t => met_ricci_eq_zero_of_const ha hpos hc (G t) (vel G t) (vel G t)
    rw [e]
    exact plateauAverageNonneg_of_nonneg fun _ => le_rfl

/-! ### Exclusion through the original genericity -/

theorem genTensor_e0_zero (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) (z u v w q : E4) :
    (metric a ha hpos).genTensor z (ev 0) u v w q = 0 := by
  obtain ⟨-, h2⟩ := deriv_eq_zero_of_const hc
  simp [LorentzMetric.genTensor, tidalForm_e0, h2]

theorem not_isGenericAt_e0 (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) (x : E4) :
    ¬ (spacetime a ha hpos).IsGenericAt x (ev 0) := by
  rintro ⟨u, v, w, q, h⟩
  rw [chartAt_apply] at h
  exact h (genTensor_e0_zero ha hpos hc x u v w q)

/-- For constant `a`, **no point** of any comoving maximal line is generic. -/
theorem line_not_generic (hc : ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) (y : Fin 3 → ℝ) (s : ℝ) :
    ¬ (spacetime a ha hpos).IsGenericAt (line y s) (vel (line y) s) := by
  rw [vel_eq, deriv_line]
  exact not_isGenericAt_e0 ha hpos hc _

/-- **Candidate exclusion**: no full-cosmic-time flat FLRW space-time satisfies both the timelike
plateau average and the original causal genericity (applied to the actual maximal comoving line). -/
theorem not_TPA_and_causalGeneric :
    ¬ ((spacetime a ha hpos).TimelikePlateauAverage ∧ (spacetime a ha hpos).CausalGeneric) := by
  rintro ⟨hT, hG⟩
  have hc := (timelikePlateauAverage_iff ha hpos).1 hT
  obtain ⟨t, -, ht⟩ := hG (line 0) univ (line_maximal ha hpos 0) fun s _ =>
    (line_unit ha hpos 0 s).1.cCone (spacetime a ha hpos)
  exact line_not_generic ha hpos hc 0 t ht

/-- In particular `S_a` is never a witness of `H ∧ New ∧ ¬Old` (all notions unchanged). -/
theorem no_H_new_not_old :
    ¬ (((spacetime a ha hpos).IsChronological ∧ (spacetime a ha hpos).CausalGeneric ∧
        (spacetime a ha hpos).HPTrappingCondition) ∧
      ((spacetime a ha hpos).TimelikePlateauAverage ∧
        (spacetime a ha hpos).NullHalfLinePlateauAverage) ∧
      ¬ (spacetime a ha hpos).RicciConvergence) := by
  rintro ⟨⟨-, hG, -⟩, ⟨hT, -⟩, -⟩
  exact not_TPA_and_causalGeneric ha hpos ⟨hT, hG⟩

end CosmicFlrw

end SingularityLab.Geometry
