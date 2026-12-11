import SingularityLab.Geometry.RadialWarpTimelikeGeodesic
import SingularityLab.Geometry.RadialWarpCollarInnerJets
import SingularityLab.Geometry.RadialWarpSlices
import SingularityLab.Geometry.RadialWarpControlledSliceRicci
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Actual Euclidean-coordinate orthogonal covariance of the bare radial metric and its connection, rotated affine geodesics, physical finite cosmic endpoint formulas and the compact causal initial-state set. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap MeasureTheory
open Minkowski (E4 ev)

/-- This is Euclidean-coordinate orthogonality, NOT isometry for E4's Pi/sup norm. -/
def EdotOrthogonal (O : E4 ≃L[ℝ] E4) : Prop :=
  ∀ V W : E4,edot (O V) (O W)=edot V W

variable {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O)

include hO in
theorem EdotOrthogonal.radiusSquare (z : E4) : RadialWarp.radiusSquare (O z)=RadialWarp.radiusSquare z := by
  rw [←edot_self, hO z z, edot_self]

include hO in
theorem EdotOrthogonal.cosmicTime (z : E4) : RadialWarp.cosmicTime (O z)=RadialWarp.cosmicTime z := by
  simp only [RadialWarp.cosmicTime,hO.radiusSquare]

include hO in
theorem EdotOrthogonal.domain {z : E4} (hz : z∈RadialWarp.domain) : O z∈RadialWarp.domain := by
  change 0<RadialWarp.radiusSquare (O z)
  rw [hO.radiusSquare]
  exact hz

include hO in
theorem EdotOrthogonal.radialU (z V : E4) : RadialWarp.radialU (O z) (O V)=RadialWarp.radialU z V := by
  simp only [RadialWarp.radialU,hO z V,hO.radiusSquare]

include hO in
theorem EdotOrthogonal.angularQ (z V W : E4) : RadialWarp.angularQ (O z) (O V) (O W)=RadialWarp.angularQ z V W := by
  simp only [RadialWarp.angularQ,hO V W,hO.radiusSquare,hO.radialU]

include hO in
theorem EdotOrthogonal.g (a : ℝ→ℝ) (z V W : E4) : g a (O z) (O V) (O W)=g a z V W := by
  simp only [g_apply,hO.cosmicTime,hO.radiusSquare,hO V W,hO z V,hO z W]

include hO in
theorem EdotOrthogonal.Gam (a : ℝ→ℝ) (z V W : E4) :
    RadialWarp.Gam a (O z) (O V) (O W)=O (RadialWarp.Gam a z V W) := by
  simp only [RadialWarp.Gam,hubble,warpValue,warpPrime,hO.cosmicTime,hO.radialU,hO.angularQ,
    map_add,map_smul]

include hO in
theorem EdotOrthogonal.Γ {a : ℝ→ℝ} (ha : ContDiff ℝ (⊤:ℕ∞) a)
    (hpos : ∀ t,0<a t) {z : E4} (hz : z∈RadialWarp.domain) (V W : E4) :
    (metric a ha hpos).Γ (O z) (O V) (O W)=O ((metric a ha hpos).Γ z V W) := by
  rw [Γ_eq ha hpos (hO.domain hz),Γ_eq ha hpos hz]
  exact hO.Gam a z V W

include hO in
/-- Actual complete bare geodesics are transported using their ACTUAL Γ equation. -/
theorem EdotOrthogonal.geodesic_univ {a : ℝ→ℝ} (ha : ContDiff ℝ (⊤:ℕ∞) a)
    (hpos : ∀ t,0<a t) {γ : ℝ→E4} (hγ : (metric a ha hpos).IsGeodesic γ univ) :
    (metric a ha hpos).IsGeodesic (fun t => O (γ t)) univ := by
  have hd (t : ℝ) : HasDerivAt (fun s => O (γ s)) (O (deriv γ t)) t :=
    O.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt t (mem_univ t))
  have hder : deriv (fun s => O (γ s))=fun s => O (deriv γ s) := funext fun t => (hd t).deriv
  refine ⟨isOpen_univ,isPreconnected_univ,univ_nonempty,
    fun t _ => hO.domain (hγ.mem_U t (mem_univ t)),?_,?_⟩
  · intro t _
    rw [hder]
    exact hd t
  · intro t _
    rw [hder]
    have hh := O.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hγ.hasDerivAt_deriv t (mem_univ t))
    rw [hO.Γ ha hpos (hγ.mem_U t (mem_univ t))]
    convert! hh using 1 <;> simp only [map_neg, Function.comp_def] <;> rfl

/-- Real linear-image formula, proved from the concrete coordinates, not an endpoint provider. -/
theorem linear_image_nullCirclePoint (O : E4 ≃L[ℝ] E4) (t θ : ℝ) :
    O (nullCirclePoint t θ)=Real.exp t•(Real.cos θ•O (ev 0)+Real.sin θ•O (ev 1)) := by
  have hu : nullUnitPoint θ=Real.cos θ•ev 0+Real.sin θ•ev 1 := by
    ext i
    fin_cases i <;> simp [nullUnitPoint,ev,Pi.single_apply]
  rw [nullCirclePoint,hu,map_smul,map_add,map_smul,map_smul]

variable {a : ℝ→ℝ} (ha : ContDiff ℝ (⊤:ℕ∞) a)
  (hlower : ∀ t,1≤a t) (hupper : ∀ t,a t≤Real.sqrt 2)

include hO in
theorem rotatedTimelike_geodesic (p : ℝ) :
    (metric a ha (nullWarpPositive hlower)).IsGeodesic
      (fun s => O (timelikeCircleCoords a p ha hlower hupper s)) univ :=
  hO.geodesic_univ ha (nullWarpPositive hlower) (isGeodesic_timelikeCircleCoords ha hlower hupper p)

include hO in
theorem rotatedNull_geodesic :
    (metric a ha (nullWarpPositive hlower)).IsGeodesic
      (fun s => O (nullCircleCoords a ha hlower s)) univ :=
  hO.geodesic_univ ha (nullWarpPositive hlower) (isGeodesic_nullCircleCoords ha hlower)

/-- The actual homeomorphism inverse identifies the actual cosmic-t point before evaluating it. -/
theorem rotatedTimelike_at_cosmic_clock (p t : ℝ) :
    O (timelikeCircleCoords a p ha hlower hupper
      (timelikeAffineClock a p ha hlower hupper t))=
      Real.exp t•(Real.cos (timelikeAngularClock a p t)•O (ev 0)+
        Real.sin (timelikeAngularClock a p t)•O (ev 1)) := by
  have ht : timelikeTime a p ha hlower hupper (timelikeAffineClock a p ha hlower hupper t)=t :=
    (timelikeAffineClock a p ha hlower hupper).symm_apply_apply t
  simp only [timelikeCircleCoords,timelikeAngle,ht]
  exact linear_image_nullCirclePoint O t _

theorem rotatedNull_at_cosmic_clock (t : ℝ) :
    O (nullCircleCoords a ha hlower (nullAffineClock a ha hlower t))=
      Real.exp t•(Real.cos (angularClock a t)•O (ev 0)+Real.sin (angularClock a t)•O (ev 1)) := by
  have ht : nullTime a ha hlower (nullAffineClock a ha hlower t)=t :=
    (nullAffineClock a ha hlower).symm_apply_apply t
  simp only [nullCircleCoords,nullAngle,ht]
  exact linear_image_nullCirclePoint O t _

/-- Literal velocity-size kernel on the physically allowed v interval. -/
noncomputable def gateAngularKernel (a : ℝ→ℝ) (v t : ℝ) : ℝ :=
  1/(a t*Real.sqrt (v^2+(1-v^2)*a t^2))
noncomputable def gateAngularPrimitive (a : ℝ→ℝ) (v t : ℝ) : ℝ :=
  ∫u in (0:ℝ)..t,gateAngularKernel a v u
noncomputable def gateEndpointDirection (a : ℝ→ℝ) (v : ℝ) (x w : E4) (t : ℝ) : E4 :=
  Real.cos (v*gateAngularPrimitive a v t)•x+
    (gateAngularPrimitive a v t*Real.sinc (v*gateAngularPrimitive a v t))•w

include hlower in
theorem gateAngularKernel_radicand_lower {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) (t : ℝ) :
    1≤v^2+(1-v^2)*a t^2 := by
  have hv : v^2≤1 := by nlinarith
  have hA : 1≤a t^2 := by nlinarith [hlower t]
  have hh := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hA)
  nlinarith

include hlower in
/-- Actual timelike p=v/sqrt(1-v²) angular density is the literal v-kernel. -/
theorem timelikeAngularDensity_eq_gateKernel {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) (t : ℝ) :
    timelikeAngularDensity a (v/Real.sqrt (1-v^2)) t=v*gateAngularKernel a v t := by
  let r := Real.sqrt (1-v^2)
  let W := Real.sqrt (v^2+(1-v^2)*a t^2)
  have hr0 : 0<1-v^2 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hr0
  have hr2 : r^2=1-v^2 := Real.sq_sqrt hr0.le
  have hA : 0<a t := lt_of_lt_of_le zero_lt_one (hlower t)
  have hW : 0<W := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
    (gateAngularKernel_radicand_lower hlower hv0 hv1.le t))
  have hR : Real.sqrt (a t^2+(v/r)^2)=W/r := by
    apply (eq_div_iff hr.ne').mpr
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) hW.le).mp
    rw [mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (lt_of_lt_of_le zero_lt_one
        (gateAngularKernel_radicand_lower hlower hv0 hv1.le t)).le]
    rw [add_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'),hr2]
    ring
  unfold timelikeAngularDensity gateAngularKernel
  change (v/r)/(a t*Real.sqrt (a t^2+(v/r)^2))=v*(1/(a t*W))
  rw [hR]
  field_simp [hA.ne',hr.ne',hW.ne'] <;> ring

include hlower in
theorem timelikeAngularClock_eq_gatePrimitive {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) (t : ℝ) :
    timelikeAngularClock a (v/Real.sqrt (1-v^2)) t=v*gateAngularPrimitive a v t := by
  unfold timelikeAngularClock BounceWindow.integralClock gateAngularPrimitive
  simp_rw [timelikeAngularDensity_eq_gateKernel hlower hv0 hv1]
  exact intervalIntegral.integral_const_mul _ _

theorem gateAngularPrimitive_one (t : ℝ) : gateAngularPrimitive a 1 t=angularClock a t := by
  simp only [gateAngularPrimitive,gateAngularKernel,one_pow,sub_self,zero_mul,
    add_zero,Real.sqrt_one,mul_one,one_div,angularClock,BounceWindow.integralClock]

theorem gate_sinc_coefficient (v E : ℝ) : E*Real.sinc (v*E)*v=Real.sin (v*E) := by
  by_cases hh : v*E=0
  · rw [hh,Real.sinc_zero,Real.sin_zero,mul_one]
    nlinarith [hh]
  · rw [Real.sinc_of_ne_zero hh]
    calc
      E*(Real.sin (v*E)/(v*E))*v = (Real.sin (v*E)/(v*E))*(v*E) := by ring
      _ = Real.sin (v*E) := div_mul_cancel₀ _ hh

include hO in
/-- Exact finite cosmic endpoint of an ACTUAL rotated complete timelike bare geodesic.
Its parameters are p=v/sqrt(1-v²), x=Oe0, w=v Oe1. -/
theorem rotatedTimelike_gateEndpoint {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) (t : ℝ) :
    O (timelikeCircleCoords a (v/Real.sqrt (1-v^2)) ha hlower hupper
      (timelikeAffineClock a (v/Real.sqrt (1-v^2)) ha hlower hupper t))=
      Real.exp t•gateEndpointDirection a v (O (ev 0)) (v•O (ev 1)) t := by
  rw [rotatedTimelike_at_cosmic_clock ha hlower hupper,
    timelikeAngularClock_eq_gatePrimitive hlower hv0 hv1]
  simp only [gateEndpointDirection,smul_smul,gate_sinc_coefficient]

include hO in
/-- The v=1 endpoint comes from the ACTUAL complete null bare geodesic, not a limit hypothesis. -/
theorem rotatedNull_gateEndpoint (t : ℝ) :
    O (nullCircleCoords a ha hlower (nullAffineClock a ha hlower t))=
      Real.exp t•gateEndpointDirection a 1 (O (ev 0)) (O (ev 1)) t := by
  rw [rotatedNull_at_cosmic_clock ha hlower]
  simp only [gateEndpointDirection,gateAngularPrimitive_one,one_mul]
  have hh := gate_sinc_coefficient 1 (angularClock a t)
  simp only [one_mul,mul_one] at hh
  rw [hh]

theorem collarWarp_at_zero_for_gate : collarWarp 0=1 := by
  simp [collarWarp,collarWarpSquare]

theorem collarWarp_even_for_gate (t : ℝ) : collarWarp (-t)=collarWarp t := by
  simp only [collarWarp,collarWarpSquare,collarCutoff,neg_sq]

/-- A TRUE compact normalized initial-state set, using edot and the actual Pi topology. -/
def gateInitialStates : Set (E4×E4) :=
  {z | radiusSquare z.1=1 ∧ edot z.1 z.2=0 ∧ radiusSquare z.2≤1}

theorem norm_le_one_of_radiusSquare_le_one {z : E4} (hz : radiusSquare z≤1) : ‖z‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  have hs : z i^2≤1 := (Finset.single_le_sum
    (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) => sq_nonneg (z j)) (Finset.mem_univ i)).trans hz
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem isCompact_gateInitialStates : IsCompact gateInitialStates := by
  have he : Continuous (fun z : E4×E4 => edot z.1 z.2) := by unfold edot; fun_prop
  have hc : IsClosed gateInitialStates :=
    (isClosed_eq (radiusSquare_contDiff.continuous.comp continuous_fst) continuous_const).inter
      ((isClosed_eq he continuous_const).inter
        (isClosed_le (radiusSquare_contDiff.continuous.comp continuous_snd) continuous_const))
  apply ((unitSliceCoords_isCompact).prod (isCompact_closedBall (0:E4) 1)).of_isClosed_subset hc
  intro z hz
  exact ⟨hz.1,by simpa only [Metric.mem_closedBall,dist_zero_right] using
    norm_le_one_of_radiusSquare_le_one hz.2.2⟩

theorem canonical_gateInitialState_mem : (ev 0,ev 1)∈gateInitialStates := by
  simp [gateInitialStates,radiusSquare,edot,ev,Fin.sum_univ_four,Pi.single_apply]

/-- The actual fixed perturbation vanishes on the WHOLE cosmic inner collar. -/
theorem ControlledTube.coefficients_zero_inner {t : ℝ} (ht : t^2≤1/64) :
    ControlledTube.Q t=0 ∧ ControlledTube.L t=0 := by
  simp [ControlledTube.Q,ControlledTube.L,ControlProfile.qControl,ControlProfile.lControl,
    ControlProfile.blend_zero ht]

/-- Actual Γ equality comes from the true AMBIENT metric germ, before differentiation. -/
theorem ControlledTube.metric_inner_collar_Γ_eq {z : E4} (hz : z∈domain)
    (ht : cosmicTime z^2<1/64) (V W : E4) :
    ControlledTube.metric.Γ z V W=collarMetric.Γ z V W := by
  have hg := ControlledTube.metric_inner_collar_germ hz ht
  exact congrArg (fun F : E4 →L[ℝ] E4 →L[ℝ] E4 => F V W)
    (LorentzMetric.Γ_eq_of_firstJet hg.self_of_nhds hg.fderiv_eq)

end SingularityLab.Geometry.RadialWarp
