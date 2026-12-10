import SingularityLab.Geometry.RadialWarpGateInitialO4Endpoints
import SingularityLab.Geometry.RadialWarpGateComponent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Pi.Bounds

/-! Actual finite integrals define a continuous endpoint map, with a singleton canonical fiber and compact two-cap forcing of any canonical initial neighborhood. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.GateRigidity
open Set Filter Topology MeasureTheory Metric
open Minkowski (E4 ev)
open ControlledTube.Gate

/-- Global continuous extension only; it equals v on the actual physical interval. -/
def clampSpeed (v : ℝ) : ℝ := max 0 (min 1 v)

theorem clampSpeed_bounds (v : ℝ) : 0≤clampSpeed v ∧ clampSpeed v≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clampSpeed_eq {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) : clampSpeed v=v := by
  simp only [clampSpeed,min_eq_right hv1,max_eq_right hv0]

noncomputable def extendedKernel (v t : ℝ) : ℝ := gateAngularKernel collarWarp (clampSpeed v) t
noncomputable def extendedPrimitive (v t : ℝ) : ℝ := ∫u in (0:ℝ)..t,extendedKernel v u

theorem extendedKernel_joint_continuous : Continuous extendedKernel.uncurry := by
  have ha := collarWarp_contDiff.continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ×ℝ→ℝ))
  unfold extendedKernel gateAngularKernel
  apply continuous_const.div
  · unfold clampSpeed
    fun_prop
  · intro z
    exact mul_ne_zero (collarWarp_pos z.2).ne'
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
        (gateAngularKernel_radicand_lower (fun t => (collarWarp_bounds t).1)
          (clampSpeed_bounds z.1).1 (clampSpeed_bounds z.1).2 z.2))).ne'

/-- Real compact-domain parameter integration, with signed orientation handled explicitly. -/
theorem extendedPrimitive_parameter_continuous (t : ℝ) : Continuous (fun v => extendedPrimitive v t) := by
  by_cases ht : 0≤t
  · have hc := continuous_parametric_integral_of_continuous (μ:=volume)
      extendedKernel_joint_continuous (isCompact_Icc : IsCompact (Icc (0:ℝ) t))
    simp_rw [integral_Icc_eq_integral_Ioc] at hc
    simpa only [extendedPrimitive,intervalIntegral.integral_of_le ht] using hc
  · have ht' : t≤0 := le_of_not_ge ht
    have hc := continuous_parametric_integral_of_continuous (μ:=volume)
      extendedKernel_joint_continuous (isCompact_Icc : IsCompact (Icc t (0:ℝ)))
    simp_rw [integral_Icc_eq_integral_Ioc] at hc
    convert! hc.neg using 1 <;>
      simp only [Pi.neg_apply, extendedPrimitive, intervalIntegral.integral_of_ge ht'] <;> rfl

theorem extendedPrimitive_eq {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) (t : ℝ) :
    extendedPrimitive v t=gateAngularPrimitive collarWarp v t := by
  simp only [extendedPrimitive,extendedKernel,clampSpeed_eq hv0 hv1,gateAngularPrimitive]

theorem actualKernel_continuous {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    Continuous (gateAngularKernel collarWarp v) := by
  have hc : Continuous (fun t : ℝ => extendedKernel v t) :=
    extendedKernel_joint_continuous.comp ((continuous_const : Continuous (fun _ : ℝ => v)).prodMk continuous_id)
  simpa only [Function.uncurry_apply_pair,extendedKernel,clampSpeed_eq hv0 hv1] using hc

theorem actualKernel_pos {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) (t : ℝ) :
    0<gateAngularKernel collarWarp v t :=
  div_pos zero_lt_one (mul_pos (collarWarp_pos t)
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
      (gateAngularKernel_radicand_lower (fun t => (collarWarp_bounds t).1) hv0 hv1 t))))

theorem actualPrimitive_neg (v t : ℝ) :
    gateAngularPrimitive collarWarp v (-t) = -gateAngularPrimitive collarWarp v t := by
  have he : ∀ u,gateAngularKernel collarWarp v (-u)=gateAngularKernel collarWarp v u := by
    intro u
    simp only [gateAngularKernel,collarWarp_even_for_gate]
  have hi := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=t)
    (f:=gateAngularKernel collarWarp v)
  simp_rw [he] at hi
  rw [neg_zero] at hi
  change (∫u in (0:ℝ)..(-t),gateAngularKernel collarWarp v u)=
    -(∫u in (0:ℝ)..t,gateAngularKernel collarWarp v u)
  rw [intervalIntegral.integral_symm (a := -t) (b := (0 : ℝ))]
  exact congrArg (fun r : ℝ => -r) hi.symm

noncomputable def angle (v : ℝ) : ℝ := v*gateAngularPrimitive collarWarp v height
noncomputable def coefficient (v : ℝ) : ℝ :=
  gateAngularPrimitive collarWarp v height*Real.sinc (angle v)

theorem coefficient_mul_speed (v : ℝ) : coefficient v*v=Real.sin (angle v) :=
  gate_sinc_coefficient v (gateAngularPrimitive collarWarp v height)

theorem angle_one_pos : 0<angle 1 := by
  simp only [angle,one_mul,gateAngularPrimitive]
  apply intervalIntegral.integral_pos height_pos
    (actualKernel_continuous (by norm_num) (by norm_num)).continuousOn
  · intro t _
    exact (actualKernel_pos (by norm_num) (by norm_num) t).le
  · exact ⟨0,⟨le_rfl,height_pos.le⟩,actualKernel_pos (by norm_num) (by norm_num) 0⟩

theorem angle_one_le_height : angle 1≤height := by
  rw [angle,one_mul,gateAngularPrimitive_one]
  change (∫t in (0:ℝ)..height,(collarWarp t)⁻¹)≤height
  have hc : Continuous (fun t => (collarWarp t)⁻¹) :=
    collarWarp_contDiff.continuous.inv₀ (fun t => (collarWarp_pos t).ne')
  calc
    _≤∫_ in (0:ℝ)..height,(1:ℝ) := intervalIntegral.integral_mono_on height_pos.le
      (hc.intervalIntegrable (μ:=volume) _ _) intervalIntegrable_const (fun t _ => by
        simpa only [one_div,inv_one] using
          one_div_le_one_div_of_le zero_lt_one (collarWarp_bounds t).1)
    _=height := by simp

theorem height_lt_pi_div_four : height<Real.pi/4 := by
  dsimp only [height]
  linarith [Real.pi_gt_three]

theorem angle_strict_of_speed_lt_one {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) : angle v<angle 1 := by
  have hcmp (t : ℝ) : v*gateAngularKernel collarWarp v t<(collarWarp t)⁻¹ := by
    let R := Real.sqrt (v^2+(1-v^2)*collarWarp t^2)
    have hprod : 0<(1-v^2)*collarWarp t^2 :=
      mul_pos (by nlinarith) (sq_pos_of_pos (collarWarp_pos t))
    have hR0 : 0<R := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
      (gateAngularKernel_radicand_lower (fun t => (collarWarp_bounds t).1) hv0 hv1.le t))
    have hRv : v<R := by
      have hsq : R^2=v^2+(1-v^2)*collarWarp t^2 := Real.sq_sqrt
        (lt_of_lt_of_le zero_lt_one (gateAngularKernel_radicand_lower
          (fun t => (collarWarp_bounds t).1) hv0 hv1.le t)).le
      nlinarith
    have hratio : v/R<1 := (div_lt_one hR0).mpr hRv
    calc
      _=(collarWarp t)⁻¹*(v/R) := by unfold gateAngularKernel; dsimp only [R]; ring
      _<(collarWarp t)⁻¹*1 := mul_lt_mul_of_pos_left hratio (inv_pos.mpr (collarWarp_pos t))
      _=(collarWarp t)⁻¹ := mul_one _
  rw [angle,angle,one_mul,gateAngularPrimitive_one]
  change v*(∫t in (0:ℝ)..height,gateAngularKernel collarWarp v t)<
    ∫t in (0:ℝ)..height,(collarWarp t)⁻¹
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt height_pos
    (continuous_const.mul (actualKernel_continuous hv0 hv1.le)).continuousOn
    (collarWarp_contDiff.continuous.inv₀ (fun t => (collarWarp_pos t).ne')).continuousOn
  · intro t _
    exact (hcmp t).le
  · exact ⟨0,⟨le_rfl,height_pos.le⟩,hcmp 0⟩

theorem angle_bounds {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) : 0≤angle v ∧ angle v≤angle 1 := by
  constructor
  · exact mul_nonneg hv0 (intervalIntegral.integral_nonneg height_pos.le
      (fun t _ => (actualKernel_pos hv0 hv1 t).le))
  · rcases eq_or_lt_of_le hv1 with rfl | hlt
    · exact le_rfl
    · exact (angle_strict_of_speed_lt_one hv0 hlt).le

noncomputable def stateSpeed (z : E4×E4) : ℝ := Real.sqrt (radiusSquare z.2)

theorem stateSpeed_bounds {z : E4×E4} (hz : z∈gateInitialStates) :
    0 ≤ stateSpeed z ∧ stateSpeed z≤1 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  simpa only [stateSpeed,Real.sqrt_one] using Real.sqrt_le_sqrt hz.2.2

theorem stateSpeed_sq (z : E4×E4) : stateSpeed z^2=radiusSquare z.2 :=
  Real.sq_sqrt (radiusSquare_nonneg z.2)

/-- Fixed all-space continuous extension. It equals the ACTUAL endpoint formula on K. -/
noncomputable def endpointPair (z : E4×E4) : E4×E4 :=
  let v := stateSpeed z
  let E := extendedPrimitive v height
  let D := v*E
  let F := E*Real.sinc D
  (Real.exp height•(Real.cos D•z.1+F•z.2),
   Real.exp (-height)•(Real.cos D•z.1-F•z.2))

theorem endpointPair_continuous : Continuous endpointPair := by
  have hv : Continuous stateSpeed := Real.continuous_sqrt.comp
    (radiusSquare_contDiff.continuous.comp continuous_snd)
  have hE := (extendedPrimitive_parameter_continuous height).comp hv
  have hD : Continuous (fun z : E4×E4 => stateSpeed z*extendedPrimitive (stateSpeed z) height) := hv.mul hE
  have hF := hE.mul (Real.continuous_sinc.comp hD)
  exact ((continuous_const : Continuous (fun _ : E4×E4 => Real.exp height)).smul
    (((Real.continuous_cos.comp hD).smul continuous_fst).add (hF.smul continuous_snd))).prodMk
    ((continuous_const : Continuous (fun _ : E4×E4 => Real.exp (-height))).smul
      (((Real.continuous_cos.comp hD).smul continuous_fst).sub (hF.smul continuous_snd)))

theorem endpointPair_on_state {z : E4×E4} (hz : z∈gateInitialStates) :
    endpointPair z=(Real.exp height•(Real.cos (angle (stateSpeed z))•z.1+
        coefficient (stateSpeed z)•z.2),
      Real.exp (-height)•(Real.cos (angle (stateSpeed z))•z.1-
        coefficient (stateSpeed z)•z.2)) := by
  dsimp only [endpointPair]
  rw [extendedPrimitive_eq (stateSpeed_bounds hz).1 (stateSpeed_bounds hz).2]
  rfl

/-- Negative gate formula uses the actual even warp and real signed primitive. -/
theorem endpointPair_actual_cosmic_pair {z : E4×E4} (hz : z∈gateInitialStates) :
    endpointPair z=(Real.exp height•gateEndpointDirection collarWarp (stateSpeed z) z.1 z.2 height,
      Real.exp (-height)•gateEndpointDirection collarWarp (stateSpeed z) z.1 z.2 (-height)) := by
  rw [endpointPair_on_state hz]
  simp only [gateEndpointDirection,actualPrimitive_neg,Real.cos_neg,Real.sinc_neg,
    neg_mul,mul_neg,neg_smul,sub_eq_add_neg,angle,coefficient]

/-- Exact bilinear algebra, valid also when v=0; no division by the speed is used. -/
theorem edot_sum_sub (x w : E4) (c F : ℝ) :
    edot (c•x+F•w) (c•x-F•w)=c^2*radiusSquare x-F^2*radiusSquare w := by
  simp only [edot,radiusSquare,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  calc
    (∑i:Fin 4,(c*x i+F*w i)*(c*x i-F*w i))=
      ∑i:Fin 4,(c^2*x i^2-F^2*w i^2) := Finset.sum_congr rfl (fun i _ => by ring)
    _=_ := by rw [Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]

theorem direction_pair_dot {z : E4×E4} (hz : z∈gateInitialStates) :
    edot (Real.cos (angle (stateSpeed z))•z.1+coefficient (stateSpeed z)•z.2)
      (Real.cos (angle (stateSpeed z))•z.1-coefficient (stateSpeed z)•z.2)=
        Real.cos (2*angle (stateSpeed z)) := by
  rw [edot_sum_sub,hz.1,←stateSpeed_sq z]
  have hs : coefficient (stateSpeed z)^2*stateSpeed z^2=
      Real.sin (angle (stateSpeed z))^2 := by
    rw [←mul_pow,coefficient_mul_speed]
  rw [hs,mul_one]
  nlinarith [Real.cos_two_mul (angle (stateSpeed z)),Real.sin_sq_add_cos_sq (angle (stateSpeed z))]

theorem canonical_speed : stateSpeed (ev 0,ev 1)=1 := by
  simp [stateSpeed,radiusSquare,ev,Fin.sum_univ_four,Pi.single_apply]

theorem coefficient_one : coefficient 1=Real.sin (angle 1) := by
  simpa only [mul_one] using coefficient_mul_speed 1

/-- The fixed reference pair is the TWO actual points already prescribed by GateComponent. -/
theorem canonical_endpointPair : endpointPair (ev 0,ev 1)=(pointPlus,pointMinus) := by
  rw [endpointPair_on_state canonical_gateInitialState_mem,canonical_speed,coefficient_one]
  have hpoint (t θ : ℝ) : nullCirclePoint t θ=
      Real.exp t•(Real.cos θ•ev 0+Real.sin θ•ev 1) := by
    simpa using linear_image_nullCirclePoint (ContinuousLinearEquiv.refl ℝ E4) t θ
  have hodd : angularClock collarWarp (-height) = -angularClock collarWarp height := by
    simpa only [gateAngularPrimitive_one] using actualPrimitive_neg 1 height
  simp only [pointPlus,pointMinus,cosmicNullPoint,hpoint,hodd,angle,one_mul,
    gateAngularPrimitive_one,Real.cos_neg,Real.sin_neg,neg_smul,sub_eq_add_neg]

/-- Exact reference fiber is a singleton, by true scalar integral strictness and actual bilinear algebra. -/
theorem endpointPair_fiber_canonical {z : E4×E4} (hz : z∈gateInitialStates)
    (hΦ : endpointPair z=endpointPair (ev 0,ev 1)) : z=(ev 0,ev 1) := by
  have hp := congrArg Prod.fst hΦ
  have hm := congrArg Prod.snd hΦ
  rw [endpointPair_on_state hz,endpointPair_on_state canonical_gateInitialState_mem] at hp hm
  simp only [Prod.fst,Prod.snd,canonical_speed] at hp hm
  have hpdir : Real.cos (angle (stateSpeed z))•z.1+coefficient (stateSpeed z)•z.2=
      Real.cos (angle 1)•ev 0+coefficient 1•ev 1 := by
    have hh := congrArg (fun u:E4 => (Real.exp height)⁻¹•u) hp
    simpa only [smul_smul,inv_mul_cancel₀ (Real.exp_ne_zero height),one_smul] using hh
  have hmdir : Real.cos (angle (stateSpeed z))•z.1-coefficient (stateSpeed z)•z.2=
      Real.cos (angle 1)•ev 0-coefficient 1•ev 1 := by
    have hh := congrArg (fun u:E4 => (Real.exp (-height))⁻¹•u) hm
    simpa only [smul_smul,inv_mul_cancel₀ (Real.exp_ne_zero (-height)),one_smul] using hh
  have hdot : Real.cos (2*angle (stateSpeed z))=Real.cos (2*angle 1) := by
    rw [←direction_pair_dot hz,hpdir,hmdir]
    simpa only [canonical_speed] using direction_pair_dot canonical_gateInitialState_mem
  have hv := stateSpeed_bounds hz
  have hD := angle_bounds hv.1 hv.2
  have hangle : angle (stateSpeed z)=angle 1 := by
    have hh := Real.injOn_cos
      (show 2*angle (stateSpeed z)∈Icc 0 Real.pi by
        constructor <;> linarith [angle_one_le_height,height_lt_pi_div_four])
      (show 2*angle 1∈Icc 0 Real.pi by
        constructor <;> linarith [angle_one_pos,angle_one_le_height,height_lt_pi_div_four]) hdot
    linarith
  have hv1 : stateSpeed z=1 := by
    by_contra hne
    have hlt : stateSpeed z<1 := lt_of_le_of_ne hv.2 hne
    have hh := angle_strict_of_speed_lt_one hv.1 hlt
    linarith
  rw [hv1,coefficient_one] at hpdir hmdir
  have hc : 0<Real.cos (angle 1) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,angle_one_pos],by linarith [angle_one_le_height,height_lt_pi_div_four]⟩
  have hs : 0<Real.sin (angle 1) := Real.sin_pos_of_pos_of_lt_pi angle_one_pos
    (by linarith [angle_one_le_height,height_lt_pi_div_four])
  apply Prod.ext
  · ext i
    apply mul_left_cancel₀ hc.ne'
    have hpi := congrFun hpdir i
    have hmi := congrFun hmdir i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hpi hmi
    linarith
  · ext i
    apply mul_left_cancel₀ hs.ne'
    have hpi := congrFun hpdir i
    have hmi := congrFun hmdir i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hpi hmi
    linarith

/-- Actual compact topology, with the above SPECIFIC map/fiber, produces the two-cap radius. -/
theorem small_caps_force_initial_neighborhood (W : Set (E4×E4)) (hW : IsOpen W)
    (hcanonical : (ev 0,ev 1)∈W) :
    ∃ ε : ℝ,0<ε ∧ ∀ z∈gateInitialStates,
      dist (endpointPair z).1 pointPlus<ε → dist (endpointPair z).2 pointMinus<ε → z∈W := by
  let B := endpointPair '' (gateInitialStates \ W)
  have hB : IsClosed B := ((isCompact_gateInitialStates.diff hW).image endpointPair_continuous).isClosed
  have hn : endpointPair (ev 0,ev 1)∈Bᶜ := by
    rintro ⟨z,hz,himage⟩
    have heq := endpointPair_fiber_canonical hz.1 himage
    exact hz.2 (heq.symm ▸ hcanonical)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hn)
  refine ⟨ε,hε,fun z hz hp hm => ?_⟩
  by_contra hzW
  have hd : endpointPair z∈ball (endpointPair (ev 0,ev 1)) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,canonical_endpointPair,max_lt_iff]
    exact ⟨hp,hm⟩
  exact hball hd ⟨z,⟨hz,hzW⟩,rfl⟩

end SingularityLab.Geometry.RadialWarp.GateRigidity
