import SingularityLab.Geometry.RadialWarpGateGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual quantitative two-gate estimates and complete timelike family members on the same connected gated spacetime. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry.RadialWarp
open Set MeasureTheory
open Minkowski (E4)

/-- Exact rationalization precedes both the sign and the quantitative bound. -/
theorem timelikeAngularDensity_error {a : ℝ→ℝ}
    (hlower : ∀ t,1≤a t) (hupper : ∀ t,a t≤Real.sqrt 2)
    {p : ℝ} (hp : 0<p) (t : ℝ) :
    0≤(a t)⁻¹-timelikeAngularDensity a p t ∧
      (a t)⁻¹-timelikeAngularDensity a p t≤Real.sqrt 2/(2*p^2) := by
  let A := a t
  let R := Real.sqrt (A^2+p^2)
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (hlower t)
  have hRsq : R^2=A^2+p^2 := Real.sq_sqrt (add_nonneg (sq_nonneg A) (sq_nonneg p))
  have hRn : 0≤R := Real.sqrt_nonneg _
  have hpR : p≤R := by nlinarith [sq_nonneg A]
  have hR : 0<R := hp.trans_le hpR
  have hden : 0<R*(R+p) := mul_pos hR (add_pos hR hp)
  have hden2 : 0<2*p^2 := mul_pos (by norm_num) (sq_pos_of_pos hp)
  have hdenle : 2*p^2≤R*(R+p) := by
    nlinarith [mul_le_mul_of_nonneg_left hpR hp.le]
  have heq : A⁻¹-p/(A*R)=A/(R*(R+p)) := by
    field_simp [hA.ne',hR.ne',(add_pos hR hp).ne']
    nlinarith [hRsq]
  change 0≤A⁻¹-p/(A*R) ∧ A⁻¹-p/(A*R)≤Real.sqrt 2/(2*p^2)
  rw [heq]
  refine ⟨div_nonneg hA.le hden.le,?_⟩
  apply (div_le_div_iff₀ hden hden2).mpr
  exact (mul_le_mul_of_nonneg_right (hupper t) hden2.le).trans
    (mul_le_mul_of_nonneg_left hdenle (Real.sqrt_nonneg 2))

/-- All SIGNED cosmic t, with both actual integrands continuous and interval-integrable. -/
theorem timelikeAngularClock_error {a : ℝ→ℝ}
    (ha : ContDiff ℝ (⊤:ℕ∞) a) (hlower : ∀ t,1≤a t)
    (hupper : ∀ t,a t≤Real.sqrt 2) {p : ℝ} (hp : 0<p) (t : ℝ) :
    |timelikeAngularClock a p t-angularClock a t|≤|t| *Real.sqrt 2/(2*p^2) := by
  have hTL := (timelikeAngularDensity_contDiff ha hlower p).continuous.intervalIntegrable
    (μ:=volume) 0 t
  have hnull : Continuous (fun u => (a u)⁻¹) :=
    ha.continuous.inv₀ (fun u => ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower u)))
  have hNL := hnull.intervalIntegrable (μ:=volume) 0 t
  change |(∫u in (0:ℝ)..t,timelikeAngularDensity a p u)-(∫u in (0:ℝ)..t,(a u)⁻¹)|≤
    |t| *Real.sqrt 2/(2*p^2)
  rw [←intervalIntegral.integral_sub hTL hNL]
  have hb : ∀ u∈Set.uIoc (0:ℝ) t,
      ‖timelikeAngularDensity a p u-(a u)⁻¹‖≤Real.sqrt 2/(2*p^2) := by
    intro u _
    have he := timelikeAngularDensity_error hlower hupper hp u
    rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg he.1]
    exact he.2
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,sub_zero] at hn
  convert hn using 1 <;> ring

/-- True E4 Pi/sup norm, using the actual coordinatewise sin/cos 1-Lipschitz estimates. -/
theorem nullUnitPoint_dist_le_angle (θ φ : ℝ) : dist (nullUnitPoint θ) (nullUnitPoint φ)≤|θ-φ| := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg (θ-φ))).mpr
  intro i
  fin_cases i
  · simpa [nullUnitPoint,Real.norm_eq_abs] using Real.abs_cos_sub_cos_le θ φ
  · simpa [nullUnitPoint,Real.norm_eq_abs] using Real.abs_sin_sub_sin_le θ φ
  · simp [nullUnitPoint,abs_nonneg]
  · simp [nullUnitPoint,abs_nonneg]

theorem nullCirclePoint_dist_le_angle (t θ φ : ℝ) :
    dist (nullCirclePoint t θ) (nullCirclePoint t φ)≤Real.exp t*|θ-φ| := by
  rw [dist_eq_norm]
  change ‖Real.exp t•nullUnitPoint θ-Real.exp t•nullUnitPoint φ‖≤Real.exp t*|θ-φ|
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos t)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using nullUnitPoint_dist_le_angle θ φ) (Real.exp_pos t).le

/-- Distance between the two ACTUAL raw points at the SAME cosmic t. -/
theorem timelikeCosmicPoint_dist_bound {a : ℝ→ℝ}
    (ha : ContDiff ℝ (⊤:ℕ∞) a) (hlower : ∀ t,1≤a t)
    (hupper : ∀ t,a t≤Real.sqrt 2) {p : ℝ} (hp : 0<p) (t : ℝ) :
    dist (nullCirclePoint t (timelikeAngularClock a p t))
      (nullCirclePoint t (angularClock a t))≤Real.exp t*(|t| *Real.sqrt 2/(2*p^2)) :=
  (nullCirclePoint_dist_le_angle t _ _).trans
    (mul_le_mul_of_nonneg_left (timelikeAngularClock_error ha hlower hupper hp t) (Real.exp_pos t).le)

end SingularityLab.Geometry.RadialWarp

namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
attribute [local instance] gateCarrier_nonempty
open Set Metric MeasureTheory
open Minkowski (E4)

/-- One actual constant works for BOTH prescribed gates h and -h, h=1/32. -/
noncomputable def timelikeGateDistanceConstant : ℝ := Real.exp height*height*Real.sqrt 2/2

theorem timelikeGateDistanceConstant_pos : 0<timelikeGateDistanceConstant :=
  div_pos (mul_pos (mul_pos (Real.exp_pos height) height_pos)
    (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

theorem timelikeCosmicPoint_plus_dist_bound {p : ℝ} (hp : 0<p) :
    dist (timelikeCosmicPoint p height) pointPlus≤timelikeGateDistanceConstant/p^2 := by
  change dist (nullCirclePoint height (timelikeAngularClock collarWarp p height))
    (nullCirclePoint height (angularClock collarWarp height))≤timelikeGateDistanceConstant/p^2
  calc
    _≤Real.exp height*(|height| *Real.sqrt 2/(2*p^2)) :=
      timelikeCosmicPoint_dist_bound collarWarp_contDiff warpLower fastTimelikeWarpUpper hp height
    _=timelikeGateDistanceConstant/p^2 := by
      rw [abs_of_pos height_pos]
      unfold timelikeGateDistanceConstant
      ring

theorem timelikeCosmicPoint_minus_dist_bound {p : ℝ} (hp : 0<p) :
    dist (timelikeCosmicPoint p (-height)) pointMinus≤timelikeGateDistanceConstant/p^2 := by
  change dist (nullCirclePoint (-height) (timelikeAngularClock collarWarp p (-height)))
    (nullCirclePoint (-height) (angularClock collarWarp (-height)))≤timelikeGateDistanceConstant/p^2
  calc
    _≤Real.exp (-height)*(|-height| *Real.sqrt 2/(2*p^2)) :=
      timelikeCosmicPoint_dist_bound collarWarp_contDiff warpLower fastTimelikeWarpUpper hp (-height)
    _≤Real.exp height*(height*Real.sqrt 2/(2*p^2)) := by
      rw [abs_neg,abs_of_pos height_pos]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [height_pos]))
        (div_nonneg (mul_nonneg height_pos.le (Real.sqrt_nonneg 2))
          (mul_nonneg (by norm_num) (sq_nonneg p)))
    _=timelikeGateDistanceConstant/p^2 := by unfold timelikeGateDistanceConstant; ring

/-- Arbitrarily LARGE actual p simultaneously hits both fixed open gate balls. -/
theorem exists_fastTimelikeGateControl_above (ε : ℝ) (hε : 0<ε) (P : ℝ) :
    ∃ p : ℝ, 0<p ∧ P<p ∧ FastTimelikeGateControl ε p := by
  let p := max 1 (max P (Real.sqrt (timelikeGateDistanceConstant/ε)))+1
  have hp : 0<p := by have hh := le_max_left (1:ℝ) (max P (Real.sqrt (timelikeGateDistanceConstant/ε))); dsimp only [p]; linarith
  have hP : P<p := by
    have hh := (le_max_left P (Real.sqrt (timelikeGateDistanceConstant/ε))).trans
      (le_max_right (1:ℝ) (max P (Real.sqrt (timelikeGateDistanceConstant/ε))))
    dsimp only [p]
    linarith
  have hroot : Real.sqrt (timelikeGateDistanceConstant/ε)<p := by
    have hh := (le_max_right P (Real.sqrt (timelikeGateDistanceConstant/ε))).trans
      (le_max_right (1:ℝ) (max P (Real.sqrt (timelikeGateDistanceConstant/ε))))
    dsimp only [p]
    linarith
  have hs : timelikeGateDistanceConstant/ε<p^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) hp.le).mpr hroot
    rwa [Real.sq_sqrt (div_nonneg timelikeGateDistanceConstant_pos.le hε.le)] at hh
  have hdist : timelikeGateDistanceConstant/p^2<ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hs
  exact ⟨p,hp,hP,(timelikeCosmicPoint_plus_dist_bound hp).trans_lt hdist,
    (timelikeCosmicPoint_minus_dist_bound hp).trans_lt hdist⟩

theorem exists_fastTimelikeGateControl (ε : ℝ) (hε : 0<ε) :
    ∃ p : ℝ,0<p ∧ FastTimelikeGateControl ε p := by
  obtain ⟨p,hp,_,hg⟩ := exists_fastTimelikeGateControl_above ε hε 0
  exact ⟨p,hp,hg⟩

/-- Pair with ANY proved normalized-matrix stability interval 0<q<δ via q=p⁻¹. -/
theorem exists_fastTimelikeGateControl_inverse_lt (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ p : ℝ,0<p ∧ FastTimelikeGateControl ε p ∧ 0<p⁻¹ ∧ p⁻¹<δ := by
  obtain ⟨p,hp,hP,hg⟩ := exists_fastTimelikeGateControl_above ε hε δ⁻¹
  have hq : p⁻¹<δ := by
    have hh := one_div_lt_one_div_of_lt (inv_pos.mpr hδ) hP
    simpa only [one_div,inv_inv] using hh
  exact ⟨p,hp,hg,inv_pos.mpr hp,hq⟩

/-- The actual GateGeometry restriction consumer now has a PROVED two-gate input. -/
theorem exists_actualGateTimelikeLine (ε : ℝ) (hε : 0<ε) :
    ∃ p : ℝ,0<p ∧ ∃ hg : FastTimelikeGateControl ε p,
      P07PlusSpec.IsCompleteTimelikeLine (gateSpacetime ε) (gateTimelikeLine ε p hg) := by
  obtain ⟨p,hp,hg⟩ := exists_fastTimelikeGateControl ε hε
  exact ⟨p,hp,hg,gateTimelikeLine_test ε p hg⟩

theorem gateSpacetime_nonemptyTimelike (ε : ℝ) (hε : 0<ε) :
    P07PlusSpec.P07PlusNonemptyTimelike (gateSpacetime ε) := by
  obtain ⟨p,_,hg,htest⟩ := exists_actualGateTimelikeLine ε hε
  exact ⟨gateTimelikeLine ε p hg,htest⟩

/-- Both complete test families are actually nonempty on the SAME gated spacetime. -/
theorem gateSpacetime_nonemptyBoth (ε : ℝ) (hε : 0<ε) :
    P07PlusSpec.P07PlusNonemptyTimelike (gateSpacetime ε) ∧
      P07PlusSpec.P07PlusNonemptyNull (gateSpacetime ε) :=
  ⟨gateSpacetime_nonemptyTimelike ε hε,gateSpacetime_nonemptyNull ε hε⟩

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
