import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
A genuine C-infinity cutoff with a quantitatively
small logarithmic derivative t*chi'(t). This supports strict nonzero-velocity
corner smoothing, rather than a stationary/zero-speed concatenation.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology

/-- The derivative of the genuine smooth transition is globally bounded.
Outside a fixed compact set the FUNCTION GERM is constant, not just its value. -/
theorem c2_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  let C : ℝ := max C₀ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · have hb : |deriv Real.smoothTransition t| ≤ C₀ := by
      simpa only [Real.norm_eq_abs] using hC₀ t ht
    exact hb.trans (le_max_left _ _)
  · have hconstant : Real.smoothTransition =ᶠ[𝓝 t] (fun _ : ℝ => if t < 0 then 0 else 1) := by
      rcases lt_or_ge t 0 with hneg | hnonneg
      · filter_upwards [eventually_lt_nhds hneg] with s hs
        simp only [if_pos hneg]
        exact Real.smoothTransition.zero_of_nonpos hs.le
      · have hpos : 1 < t := by
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with ht | ht <;> linarith
        filter_upwards [eventually_gt_nhds hpos] with s hs
        simp only [if_neg (not_lt.mpr hnonneg)]
        exact Real.smoothTransition.one_of_one_le hs.le
    rw [hconstant.deriv_eq, deriv_const]
    simpa only [abs_zero] using (le_max_right C₀ (1 : ℝ)).trans' zero_le_one

/-- A real quantitative two-scale cutoff. The support width delta and the
logarithmic derivative bound eps can BOTH be arbitrarily small. This is the
key estimate missing from a naive smooth convex blend of two curve positions. -/
theorem c2_exists_slow_smooth_cutoff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ -δ → χ t = 0) ∧
      (∀ t : ℝ, δ ≤ t → χ t = 1) ∧
      ∀ t : ℝ, |t * deriv χ t| < ε := by
  obtain ⟨C, hC, hCbound⟩ := c2_smoothTransition_deriv_bound
  let R : ℝ := (C + 1) / ε
  have hR : 0 < R := div_pos (by linarith) hε
  have hRe : ε * R = C + 1 := by dsimp only [R]; field_simp
  have hsR : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  let L : ℝ := Real.sinh R / δ
  have hL : 0 < L := div_pos hsR hδ
  have hLd : L * δ = Real.sinh R := by dsimp only [L]; field_simp
  let z : ℝ → ℝ := fun t => (1 / 2 : ℝ) + Real.arsinh (L * t) / (2 * R)
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (z t)
  have hz : ContDiff ℝ (⊤ : ℕ∞) z := by
    dsimp only [z]
    exact contDiff_const.add (((contDiff_const.mul contDiff_id).arsinh).div_const _)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := Real.smoothTransition.contDiff.comp hz
  have hzd : ∀ t : ℝ, HasDerivAt z
      (((Real.sqrt (1 + (L * t) ^ 2))⁻¹ * L) / (2 * R)) t := by
    intro t
    simpa only [z, id_eq, mul_one, smul_eq_mul] using
      (((hasDerivAt_id t).const_mul L).arsinh.div_const (2 * R)).const_add (1 / 2)
  have hχd : ∀ t : ℝ, deriv χ t = deriv Real.smoothTransition (z t) *
      (((Real.sqrt (1 + (L * t) ^ 2))⁻¹ * L) / (2 * R)) := by
    intro t
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt.comp t (hzd t)).deriv
  refine ⟨χ, hχ, fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_, ?_⟩
  · intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    have hLt : L * t ≤ -(Real.sinh R) := by nlinarith
    have has : Real.arsinh (L * t) ≤ -R := by
      simpa only [Real.arsinh_neg, Real.arsinh_sinh] using Real.arsinh_strictMono.monotone hLt
    dsimp only [z]
    have hquot : Real.arsinh (L * t) / (2 * R) ≤ -(1 / 2 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
      nlinarith
    linarith
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    have hLt : Real.sinh R ≤ L * t := by nlinarith
    have has : R ≤ Real.arsinh (L * t) := by
      simpa only [Real.arsinh_sinh] using Real.arsinh_strictMono.monotone hLt
    dsimp only [z]
    have hquot : (1 / 2 : ℝ) ≤ Real.arsinh (L * t) / (2 * R) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * R)).2
      nlinarith
    linarith
  · intro t
    let s : ℝ := Real.sqrt (1 + (L * t) ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (L * t)])
    have hsq : s ^ 2 = 1 + (L * t) ^ 2 := Real.sq_sqrt (by positivity)
    have hts : |L * t| ≤ s := by nlinarith [sq_abs (L * t), abs_nonneg (L * t)]
    have hratio : |L * t| / s ≤ 1 := (div_le_one hs).2 hts
    have heq : |t * deriv χ t| =
        |deriv Real.smoothTransition (z t)| * (|L * t| / s) / (2 * R) := by
      rw [hχd]
      dsimp only [s]
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_inv,
        abs_of_pos hL, abs_of_pos (by positivity : 0 < 2 * R),
        abs_of_pos (by positivity : 0 < Real.sqrt (1 + (L * t) ^ 2)),
        abs_mul, abs_of_pos hL]
      field_simp
      <;> ring
    rw [heq]
    have hprod : |deriv Real.smoothTransition (z t)| * (|L * t| / s) ≤ C := by
      calc
        _ ≤ C * (|L * t| / s) := mul_le_mul_of_nonneg_right (hCbound _) (by positivity)
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hratio hC.le
        _ = C := mul_one C
    have hfinal : C / (2 * R) < ε := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * R)).2
      nlinarith
    exact (div_le_div_of_nonneg_right hprod (by positivity)).trans_lt hfinal

end SingularityLab.Geometry
