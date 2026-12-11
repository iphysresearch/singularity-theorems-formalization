import SingularityLab.Geometry.RadialWarpGateInitialO4Endpoints
import SingularityLab.Geometry.RadialWarpGateRigidity
import SingularityLab.Geometry.Reparam
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual Euclidean orthonormal extension transported to the existing Pi topology, and actual normalized bare causal geodesic models with the physical two cosmic endpoint formulas. The timelike normalization has norm minus c squared. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.GateInitialExtension
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open GateRigidity ControlledTube.Gate

abbrev L2 := EuclideanSpace ℝ (Fin 4)
noncomputable def coordinates : L2 ≃L[ℝ] E4 := EuclideanSpace.equiv (Fin 4) ℝ

theorem coordinates_inner (u v : L2) : inner ℝ u v=edot (coordinates u) (coordinates v) := by
  simp [PiLp.inner_apply,edot,coordinates,mul_comm]

theorem coordinates_symm_ev (i : Fin 4) : coordinates.symm (ev i)=EuclideanSpace.basisFun (Fin 4) ℝ i := by
  apply coordinates.injective
  ext j
  simp [coordinates,EuclideanSpace.basisFun_apply,ev,Pi.single_apply]

noncomputable def transportIsometry (F : L2 ≃ₗᵢ[ℝ] L2) : E4 ≃L[ℝ] E4 :=
  coordinates.symm.trans (F.toContinuousLinearEquiv.trans coordinates)

theorem transportIsometry_orthogonal (F : L2 ≃ₗᵢ[ℝ] L2) : EdotOrthogonal (transportIsometry F) := by
  intro V W
  change edot (coordinates (F (coordinates.symm V))) (coordinates (F (coordinates.symm W)))=edot V W
  rw [←coordinates_inner,F.inner_map_map,coordinates_inner]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem transportIsometry_ev (F : L2 ≃ₗᵢ[ℝ] L2) (i : Fin 4) :
    transportIsometry F (ev i)=coordinates (F (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  change coordinates (F (coordinates.symm (ev i)))=_
  rw [coordinates_symm_ev]

/-- Extend a genuine physical orthonormal pair, keeping the specified 0 and 1 indices. -/
theorem exists_orthogonal_of_edot_pair {x n : E4}
    (hx : radiusSquare x=1) (hn : radiusSquare n=1) (hxn : edot x n=0) :
    ∃ O : E4 ≃L[ℝ] E4,EdotOrthogonal O ∧ O (ev 0)=x ∧ O (ev 1)=n := by
  classical
  let xL := coordinates.symm x
  let nL := coordinates.symm n
  have hxx : inner ℝ xL xL=1 := by
    simpa only [xL,coordinates_inner,ContinuousLinearEquiv.apply_symm_apply,edot_self] using hx
  have hnn : inner ℝ nL nL=1 := by
    simpa only [nL,coordinates_inner,ContinuousLinearEquiv.apply_symm_apply,edot_self] using hn
  have hnormx : ‖xL‖=1 := by nlinarith [real_inner_self_eq_norm_sq xL,norm_nonneg xL]
  have hnormn : ‖nL‖=1 := by nlinarith [real_inner_self_eq_norm_sq nL,norm_nonneg nL]
  have hxnL : inner ℝ xL nL=0 := by
    simpa only [xL,nL,coordinates_inner,ContinuousLinearEquiv.apply_symm_apply] using hxn
  have hnxL : inner ℝ nL xL=0 := by rw [real_inner_comm]; exact hxnL
  let f : Fin 4→L2 := fun i => if i=0 then xL else nL
  let s : Set (Fin 4) := {0,1}
  have ho : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hi' : i=0 ∨ i=1 := by simpa only [s,Set.mem_insert_iff,Set.mem_singleton_iff] using hi
    have hj' : j=0 ∨ j=1 := by simpa only [s,Set.mem_insert_iff,Set.mem_singleton_iff] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [Set.domRestrict_apply,f,hxx,hnn,hxnL,hnxL,hnormx,hnormn]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ L2=Fintype.card (Fin 4) by simp) ho
  let F := (EuclideanSpace.basisFun (Fin 4) ℝ).equiv b (Equiv.refl (Fin 4))
  refine ⟨transportIsometry F,transportIsometry_orthogonal F,?_,?_⟩
  · rw [transportIsometry_ev,OrthonormalBasis.equiv_apply_basis]
    have hh : b 0=xL := by simpa only [f,if_pos rfl] using hb 0 (by simp [s])
    change coordinates (b 0)=x
    rw [hh]
    exact coordinates.apply_symm_apply x
  · rw [transportIsometry_ev,OrthonormalBasis.equiv_apply_basis]
    have hh : b 1=nL := by simpa only [f,if_neg (by decide : (1:Fin 4)≠0)] using hb 1 (by simp [s])
    change coordinates (b 1)=n
    rw [hh]
    exact coordinates.apply_symm_apply n

/-- The zero-speed state requires extension of x alone, not a fictitious unit n=w/v. -/
theorem exists_orthogonal_of_unit_point {x : E4} (hx : radiusSquare x=1) :
    ∃ O : E4 ≃L[ℝ] E4,EdotOrthogonal O ∧ O (ev 0)=x := by
  classical
  let xL := coordinates.symm x
  have hxx : inner ℝ xL xL=1 := by
    simpa only [xL,coordinates_inner,ContinuousLinearEquiv.apply_symm_apply,edot_self] using hx
  have hnormx : ‖xL‖=1 := by nlinarith [real_inner_self_eq_norm_sq xL,norm_nonneg xL]
  let f : Fin 4→L2 := fun _ => xL
  let s : Set (Fin 4) := {0}
  have ho : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hi' : i=0 := by simpa only [s,Set.mem_singleton_iff] using hi
    have hj' : j=0 := by simpa only [s,Set.mem_singleton_iff] using hj
    subst i; subst j
    simp [Set.domRestrict_apply,f,hxx,hnormx]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ L2=Fintype.card (Fin 4) by simp) ho
  let F := (EuclideanSpace.basisFun (Fin 4) ℝ).equiv b (Equiv.refl (Fin 4))
  refine ⟨transportIsometry F,transportIsometry_orthogonal F,?_⟩
  rw [transportIsometry_ev,OrthonormalBasis.equiv_apply_basis]
  have hh : b 0=xL := hb 0 (by simp [s])
  change coordinates (b 0)=x
  rw [hh]
  exact coordinates.apply_symm_apply x

theorem edot_smul_right (x w : E4) (c : ℝ) : edot x (c•w)=c*edot x w := by
  simp [edot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

/-- The actual K state gives an actual O, including the v=0 case with w=0. -/
theorem exists_orthogonal_for_state {z : E4×E4} (hz : z∈gateInitialStates) :
    ∃ O : E4 ≃L[ℝ] E4,EdotOrthogonal O ∧ O (ev 0)=z.1 ∧ stateSpeed z•O (ev 1)=z.2 := by
  let v := stateSpeed z
  by_cases hv : v=0
  · have hw : z.2=0 := (radiusSquare_eq_zero_iff z.2).mp (by
      have hh := stateSpeed_sq z
      simpa only [show stateSpeed z=0 from hv,zero_pow (by norm_num : (2:ℕ)≠0)] using hh.symm)
    obtain ⟨O,hO,hx⟩ := exists_orthogonal_of_unit_point hz.1
    exact ⟨O,hO,hx,by rw [show stateSpeed z=0 from hv,zero_smul,hw]⟩
  · let n := v⁻¹•z.2
    have hn : radiusSquare n=1 := by
      change radiusSquare (v⁻¹•z.2)=1
      rw [radiusSquare_smul,←stateSpeed_sq z]
      change (v⁻¹)^2*v^2=1
      field_simp [hv]
    have hxn : edot z.1 n=0 := by
      change edot z.1 (v⁻¹•z.2)=0
      rw [edot_smul_right,hz.2.1,mul_zero]
    obtain ⟨O,hO,hx,hnO⟩ := exists_orthogonal_of_edot_pair hz.1 hn hxn
    refine ⟨O,hO,hx,?_⟩
    rw [hnO,smul_smul,mul_inv_cancel₀ hv,one_smul]

noncomputable def momentum (v : ℝ) : ℝ := v/Real.sqrt (1-v^2)
noncomputable def affineScale (v : ℝ) : ℝ := Real.sqrt (1-v^2)/Real.sqrt 2

theorem affineScale_pos {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) : 0<affineScale v :=
  div_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by norm_num))

theorem affineScale_sq {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) :
    affineScale v^2=(1-v^2)/2 := by
  simp only [affineScale,div_pow,Real.sq_sqrt (by nlinarith : 0≤1-v^2),
    Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem normalization_scalars {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) :
    affineScale v*Real.sqrt (1+momentum v^2)=(Real.sqrt 2)⁻¹ ∧
    affineScale v*momentum v=(Real.sqrt 2)⁻¹*v := by
  let r := Real.sqrt (1-v^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-v^2 := Real.sq_sqrt (by nlinarith)
  have hroot : Real.sqrt (1+(v/r)^2)=r⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hr.le)).mp
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hr.ne']
    nlinarith [hr2]
  have ht : (Real.sqrt 2:ℝ)≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  change (r/Real.sqrt 2)*Real.sqrt (1+(v/r)^2)=(Real.sqrt 2)⁻¹ ∧
    (r/Real.sqrt 2)*(v/r)=(Real.sqrt 2)⁻¹*v
  rw [hroot]
  constructor <;> field_simp [hr.ne',ht] <;> ring

private theorem unitTL_velocity_zero (p : ℝ) :
    timelikeCircleVelocity collarWarp p collarWarp_contDiff
      (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) 0=
      Real.sqrt (1+p^2)•ev 0+p•ev 1 := by
  ext i
  fin_cases i <;> simp [timelikeCircleVelocity,timelikeCircleCoords,timelikeCircleMovingTangent,
    timelikeTimeSpeed,timelikeAngleSpeed,timelikeTime_zero,timelikeAngle_zero,
    collarWarp_at_zero_for_gate,nullCirclePoint,nullCircleTangent,nullUnitPoint,nullUnitTangent,ev,Pi.single_apply]

private theorem nullTime_zero_here :
    nullTime collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0=0 := by
  have hF : nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0=0 := by
    change BounceWindow.integralClock (nullClockDensity collarWarp) 0=0
    simp [BounceWindow.integralClock]
  have hh := (nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)).symm_apply_apply 0
  rwa [hF] at hh

private theorem null_velocity_zero :
    nullCircleVelocity collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0=
      (Real.sqrt 2)⁻¹•(ev 0+ev 1) := by
  have hangle : nullAngle collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0=0 := by
    simp [nullAngle,nullTime_zero_here,angularClock,BounceWindow.integralClock]
  ext i
  fin_cases i <;> simp [nullCircleVelocity,nullCircleCoords,nullCircleMovingTangent,
    nullTimeSpeed,nullAngleSpeed,nullClockDensity,nullTime_zero_here,hangle,
    collarWarp_at_zero_for_gate,nullCirclePoint,nullCircleTangent,nullUnitPoint,nullUnitTangent,ev,Pi.single_apply]

noncomputable def timelikeModel (O : E4 ≃L[ℝ] E4) (v s : ℝ) : E4 :=
  O (timelikeCircleCoords collarWarp (momentum v) collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) (affineScale v*s))
noncomputable def nullModel (O : E4 ≃L[ℝ] E4) (s : ℝ) : E4 :=
  O (nullCircleCoords collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) s)

theorem timelikeModel_geodesic {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O)
    {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) : collarMetric.IsGeodesic (timelikeModel O v) univ := by
  have hh := (isGeodesic_timelikeCircleCoords collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) (momentum v)).comp_affine
      (affineScale_pos hv0 hv1).ne' 0
  have hr : collarMetric.IsGeodesic
      (fun s => timelikeCircleCoords collarWarp (momentum v) collarWarp_contDiff
        (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) (affineScale v*s)) univ := by
    simpa only [collarMetric,add_zero,preimage_univ] using hh.1
  exact hO.geodesic_univ collarWarp_contDiff collarWarp_pos hr

theorem nullModel_geodesic {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O) :
    collarMetric.IsGeodesic (nullModel O) univ :=
  hO.geodesic_univ collarWarp_contDiff collarWarp_pos
    (isGeodesic_nullCircleCoords collarWarp_contDiff (fun t => (collarWarp_bounds t).1))

theorem timelikeModel_initial {O : E4 ≃L[ℝ] E4} {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) :
    timelikeModel O v 0=O (ev 0) ∧
      deriv (timelikeModel O v) 0=(Real.sqrt 2)⁻¹•(O (ev 0)+v•O (ev 1)) := by
  have hpoint : timelikeModel O v 0=O (ev 0) := by
    simp [timelikeModel,timelikeCircleCoords_zero,nullCirclePoint,nullUnitPoint,ev,Pi.single_apply]
    ext i; fin_cases i <;> simp [Pi.single_apply]
  have hd0 := (timelikeCircleCoords_hasDerivAt collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2)
      (momentum v) (affineScale v*0)).scomp 0
      ((hasDerivAt_id (0:ℝ)).const_mul (affineScale v))
  have hd := O.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd0
  refine ⟨hpoint,?_⟩
  have hh := hd.deriv
  simp only [mul_zero,mul_one,unitTL_velocity_zero,map_smul,map_add,smul_add,smul_smul] at hh
  change deriv (timelikeModel O v) 0=_ at hh
  rw [hh]
  obtain ⟨hs1,hs2⟩ := normalization_scalars hv0 hv1
  rw [hs1,hs2]
  simp only [smul_add,smul_smul,ContinuousLinearEquiv.coe_coe]

theorem nullModel_initial (O : E4 ≃L[ℝ] E4) :
    nullModel O 0=O (ev 0) ∧ deriv (nullModel O) 0=(Real.sqrt 2)⁻¹•(O (ev 0)+O (ev 1)) := by
  have hd := O.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (nullCircleCoords_hasDerivAt collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0)
  refine ⟨?_,?_⟩
  · simp [nullModel,nullCircleCoords,nullTime_zero_here,nullAngle,angularClock,
      BounceWindow.integralClock,nullCirclePoint,nullUnitPoint,ev,Pi.single_apply]
    ext i; fin_cases i <;> simp [Pi.single_apply]
  · convert! hd.deriv using 1 <;> simp only [nullModel,null_velocity_zero,map_smul,map_add,Function.comp_def] <;> rfl

/-- Both times are explicit actual affine-clock parameters; no endpoint formula is assumed. -/
theorem timelikeModel_endpoints {z : E4×E4} (hz : z∈gateInitialStates)
    {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O) (hx : O (ev 0)=z.1)
    (hw : stateSpeed z•O (ev 1)=z.2) (hv1 : stateSpeed z<1) :
    ∃ sp sm : ℝ,cosmicTime (timelikeModel O (stateSpeed z) sp)=height ∧
      cosmicTime (timelikeModel O (stateSpeed z) sm)=-height ∧
      (timelikeModel O (stateSpeed z) sp,timelikeModel O (stateSpeed z) sm)=endpointPair z := by
  let v := stateSpeed z
  let Ψ := timelikeAffineClock collarWarp (momentum v) collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2)
  have hc := affineScale_pos (stateSpeed_bounds hz).1 hv1
  have hpoint (t : ℝ) : timelikeModel O v (Ψ t/affineScale v)=
      Real.exp t•gateEndpointDirection collarWarp v z.1 z.2 t := by
    unfold timelikeModel
    rw [mul_div_cancel₀ _ hc.ne']
    have hh := rotatedTimelike_gateEndpoint hO collarWarp_contDiff
      (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2)
      (stateSpeed_bounds hz).1 hv1 t
    convert! hh using 1 <;> simp only [momentum,v,Ψ,hx,hw] <;> rfl
  have htime (t : ℝ) : cosmicTime (timelikeModel O v (Ψ t/affineScale v))=t := by
    unfold timelikeModel
    rw [hO.cosmicTime,mul_div_cancel₀ _ hc.ne',timelikeCircleCoords_cosmicTime]
    exact Ψ.symm_apply_apply t
  refine ⟨Ψ height/affineScale v,Ψ (-height)/affineScale v,htime height,htime (-height),?_⟩
  rw [hpoint height,hpoint (-height),endpointPair_actual_cosmic_pair hz]

theorem nullModel_endpoints {z : E4×E4} (hz : z∈gateInitialStates)
    {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O) (hx : O (ev 0)=z.1)
    (hw : stateSpeed z•O (ev 1)=z.2) (hv1 : stateSpeed z=1) :
    ∃ sp sm : ℝ,cosmicTime (nullModel O sp)=height ∧cosmicTime (nullModel O sm)=-height ∧
      (nullModel O sp,nullModel O sm)=endpointPair z := by
  let Ψ := nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)
  have hw' : O (ev 1)=z.2 := by simpa only [hv1,one_smul] using hw
  have hpoint (t : ℝ) : nullModel O (Ψ t)=Real.exp t•gateEndpointDirection collarWarp 1 z.1 z.2 t := by
    have hh := rotatedNull_gateEndpoint hO collarWarp_contDiff (fun t => (collarWarp_bounds t).1) t
    simpa only [nullModel,hx,hw'] using hh
  have htime (t : ℝ) : cosmicTime (nullModel O (Ψ t))=t := by
    unfold nullModel
    rw [hO.cosmicTime,nullCircleCoords_cosmicTime]
    exact Ψ.symm_apply_apply t
  refine ⟨Ψ height,Ψ (-height),htime height,htime (-height),?_⟩
  rw [hpoint height,hpoint (-height),endpointPair_actual_cosmic_pair hz,hv1]

/-- EVERY actual normalized state has a CONSTRUCTED actual bare model with its actual two endpoints.
This does not identify arbitrary perturbed/geodesic-flow curves with that model. -/
theorem exists_normalized_bare_model {z : E4×E4} (hz : z∈gateInitialStates) :
    ∃ γ : ℝ→E4,collarMetric.IsGeodesic γ univ ∧γ 0=z.1 ∧
      deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2) ∧
      ∃ sp sm : ℝ,cosmicTime (γ sp)=height ∧cosmicTime (γ sm)=-height ∧
        (γ sp,γ sm)=endpointPair z := by
  obtain ⟨O,hO,hx,hw⟩ := exists_orthogonal_for_state hz
  have hv := stateSpeed_bounds hz
  rcases eq_or_lt_of_le hv.2 with hv1 | hv1
  · refine ⟨nullModel O,nullModel_geodesic hO,?_,?_,nullModel_endpoints hz hO hx hw hv1⟩
    · rw [(nullModel_initial O).1,hx]
    · have hw' : O (ev 1)=z.2 := by simpa only [hv1,one_smul] using hw
      rw [(nullModel_initial O).2,hx,hw']
  · refine ⟨timelikeModel O (stateSpeed z),timelikeModel_geodesic hO hv.1 hv1,?_,?_,
      timelikeModel_endpoints hz hO hx hw hv1⟩
    · rw [(timelikeModel_initial hv.1 hv1).1,hx]
    · rw [(timelikeModel_initial hv.1 hv1).2,hx,hw]

private theorem edot_add_right (x v w : E4) : edot x (v+w)=edot x v+edot x w := by
  simp [edot,mul_add,Finset.sum_add_distrib]
private theorem edot_add_left (x v w : E4) : edot (x+v) w=edot x w+edot v w := by
  simp [edot,add_mul,Finset.sum_add_distrib]
private theorem edot_smul_left (x w : E4) (c : ℝ) : edot (c•x) w=c*edot x w := by
  rw [edot_symm,edot_smul_right,edot_symm]

/-- Actual metric norm and cosmic speed of the normalized physical initial velocity. -/
theorem normalized_state_pairings {z : E4×E4} (hz : z∈gateInitialStates) :
    g collarWarp z.1 ((Real.sqrt 2)⁻¹•(z.1+z.2)) ((Real.sqrt 2)⁻¹•(z.1+z.2))=
      (radiusSquare z.2-1)/2 ∧ radialU z.1 ((Real.sqrt 2)⁻¹•(z.1+z.2))=(Real.sqrt 2)⁻¹ := by
  let c := (Real.sqrt 2)⁻¹
  have hc2 : c^2=1/2 := by
    dsimp only [c]
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hxx : edot z.1 z.1=1 := by rw [edot_self,hz.1]
  have hwx : edot z.2 z.1=0 := by rw [edot_symm,hz.2.1]
  have hxV : edot z.1 (c•(z.1+z.2))=c := by
    simp only [edot_smul_right,edot_add_right,hxx,hz.2.1,add_zero,mul_one]
  have hVV : edot (c•(z.1+z.2)) (c•(z.1+z.2))=(1+radiusSquare z.2)/2 := by
    calc
      edot (c•(z.1+z.2)) (c•(z.1+z.2))=c^2*(1+radiusSquare z.2) := by
        rw [edot_smul_left,edot_smul_right,edot_add_left,edot_add_right,edot_add_right,
          hxx,hz.2.1,hwx,edot_self]
        ring
      _=(1+radiusSquare z.2)/2 := by rw [hc2]; ring
  have hct : cosmicTime z.1=0 := by simp [cosmicTime,hz.1]
  constructor
  · change g collarWarp z.1 (c•(z.1+z.2)) (c•(z.1+z.2))=_
    rw [g_apply,hct,collarWarp_at_zero_for_gate,hz.1,hxV,hVV]
    nlinarith [hc2]
  · change edot z.1 (c•(z.1+z.2))/radiusSquare z.1=c
    rw [hxV,hz.1,div_one]

/-- The normalized timelike initial vector has square -c², not -1. -/
theorem normalized_state_timelike_square {z : E4×E4} (hz : z∈gateInitialStates)
    (hv1 : stateSpeed z<1) :
    g collarWarp z.1 ((Real.sqrt 2)⁻¹•(z.1+z.2)) ((Real.sqrt 2)⁻¹•(z.1+z.2))=
      -(affineScale (stateSpeed z))^2 := by
  rw [(normalized_state_pairings hz).1,affineScale_sq (stateSpeed_bounds hz).1 hv1,
    stateSpeed_sq]
  ring

theorem timelikeModel_radialU_pos {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O)
    {v : ℝ} (hv0 : 0≤v) (hv1 : v<1) (s : ℝ) :
    0<radialU (timelikeModel O v s) (deriv (timelikeModel O v) s) := by
  have hg := timelikeModel_geodesic hO hv0 hv1
  have heq : (fun u => cosmicTime (timelikeModel O v u))=
      fun u => timelikeTime collarWarp (momentum v) collarWarp_contDiff
        (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) (affineScale v*u) := by
    funext u
    rw [timelikeModel,hO.cosmicTime,timelikeCircleCoords_cosmicTime]
  have ht := (timelikeTime_hasDerivAt collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) (momentum v)
      (affineScale v*s)).comp s ((hasDerivAt_id s).const_mul (affineScale v))
  have hd := cosmicTime_hasDerivAt_comp (hg.hasDerivAt s (mem_univ s)) (hg.mem_U s (mem_univ s))
  rw [heq] at hd
  rw [hd.unique ht]
  simpa only [mul_one] using mul_pos (timelikeTimeSpeed_pos collarWarp_contDiff
    (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) _ _) (affineScale_pos hv0 hv1)

theorem nullModel_radialU_pos {O : E4 ≃L[ℝ] E4} (hO : EdotOrthogonal O) (s : ℝ) :
    0<radialU (nullModel O s) (deriv (nullModel O) s) := by
  have hg := nullModel_geodesic hO
  have heq : (fun u => cosmicTime (nullModel O u))=
      nullTime collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) := by
    funext u
    rw [nullModel,hO.cosmicTime,nullCircleCoords_cosmicTime]
  have hd := cosmicTime_hasDerivAt_comp (hg.hasDerivAt s (mem_univ s)) (hg.mem_U s (mem_univ s))
  rw [heq] at hd
  have ht := nullTime_hasDerivAt collarWarp_contDiff (fun t => (collarWarp_bounds t).1) s
  rw [hd.unique ht]
  exact nullTimeSpeed_pos collarWarp_contDiff (fun t => (collarWarp_bounds t).1) s

/-- The full model has actual nonzero future-causal velocity EVERYWHERE and fixed initial scale.
The model is NOT required to be unit timelike, and no unit timelike frame is fabricated. -/
theorem exists_normalized_bare_causal_model {z : E4×E4} (hz : z∈gateInitialStates) :
    ∃ γ : ℝ→E4,collarMetric.IsGeodesic γ univ ∧γ 0=z.1 ∧
      deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2) ∧
      (∀ s : ℝ,deriv γ s≠0 ∧ g collarWarp (γ s) (deriv γ s) (deriv γ s)≤0 ∧
        g collarWarp (γ s) (timeVector (γ s)) (deriv γ s)<0) ∧
      ∃ sp sm : ℝ,cosmicTime (γ sp)=height ∧cosmicTime (γ sm)=-height ∧
        (γ sp,γ sm)=endpointPair z := by
  have hcausal (γ : ℝ→E4) (hg : collarMetric.IsGeodesic γ univ)
      (hpoint : γ 0=z.1) (hvel : deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2))
      (hu : ∀ s,0<radialU (γ s) (deriv γ s)) :
      ∀ s : ℝ,deriv γ s≠0 ∧ g collarWarp (γ s) (deriv γ s) (deriv γ s)≤0 ∧
        g collarWarp (γ s) (timeVector (γ s)) (deriv γ s)<0 := by
    intro s
    have hc := hg.g_velocity_const (mem_univ s) (mem_univ 0)
    have hnorm : g collarWarp (γ s) (deriv γ s) (deriv γ s)=(radiusSquare z.2-1)/2 := by
      rw [hpoint,hvel] at hc
      exact hc.trans (normalized_state_pairings hz).1
    have hf : g collarWarp (γ s) (timeVector (γ s)) (deriv γ s)<0 := by
      rw [g_radial_left collarWarp _ (hg.mem_U s (mem_univ s))]
      exact neg_neg_of_pos (hu s)
    refine ⟨?_,?_,hf⟩
    · intro hh
      have hh0 : (0:ℝ)<0 := by simpa only [hh,map_zero] using hf
      exact (lt_irrefl (0:ℝ)) hh0
    · rw [hnorm]
      linarith [hz.2.2]
  obtain ⟨O,hO,hx,hw⟩ := exists_orthogonal_for_state hz
  have hv := stateSpeed_bounds hz
  rcases eq_or_lt_of_le hv.2 with hv1 | hv1
  · have hg := nullModel_geodesic hO
    have hp : nullModel O 0=z.1 := by rw [(nullModel_initial O).1,hx]
    have hvel : deriv (nullModel O) 0=(Real.sqrt 2)⁻¹•(z.1+z.2) := by
      have hw' : O (ev 1)=z.2 := by simpa only [hv1,one_smul] using hw
      rw [(nullModel_initial O).2,hx,hw']
    exact ⟨nullModel O,hg,hp,hvel,hcausal _ hg hp hvel (nullModel_radialU_pos hO),
      nullModel_endpoints hz hO hx hw hv1⟩
  · have hg := timelikeModel_geodesic hO hv.1 hv1
    have hp : timelikeModel O (stateSpeed z) 0=z.1 := by rw [(timelikeModel_initial hv.1 hv1).1,hx]
    have hvel : deriv (timelikeModel O (stateSpeed z)) 0=(Real.sqrt 2)⁻¹•(z.1+z.2) := by
      rw [(timelikeModel_initial hv.1 hv1).2,hx,hw]
    exact ⟨timelikeModel O (stateSpeed z),hg,hp,hvel,
      hcausal _ hg hp hvel (timelikeModel_radialU_pos hO hv.1 hv1),
      timelikeModel_endpoints hz hO hx hw hv1⟩

end SingularityLab.Geometry.RadialWarp.GateInitialExtension
