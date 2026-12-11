import SingularityLab.Geometry.RadialWarpReferenceFlowStability
import SingularityLab.Geometry.RadialWarpGateInitialO4Endpoints
import SingularityLab.Geometry.RadialWarpControlledSliceRicci

/-! Actual normalized initial two-screen Gram-Schmidt and continuous augmented initial lift into the actual negative preset-six neighborhood. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial
open Set Filter Topology MatrixODE ControlProfile
open Minkowski (E4 ev)
open Augmented

abbrev Initial := E4 × E4
abbrev K : Set Initial := gateInitialStates
def base : Initial := (ev 0,ev 1)
noncomputable def velocity (p : Initial) : E4 := (Real.sqrt 2)⁻¹ • (p.1+p.2)
noncomputable def W (p : Initial) (i : Fin 2) : E4 :=
  nullScreenAxis i + (edot (nullScreenAxis i) p.2-edot (nullScreenAxis i) p.1) • p.1

private theorem dot_add_left (u v w : E4) : edot (u+v) w=edot u w+edot v w := by
  simp [edot,add_mul,Finset.sum_add_distrib]
private theorem dot_add_right (u v w : E4) : edot u (v+w)=edot u v+edot u w := by
  rw [edot_symm,dot_add_left,edot_symm v u,edot_symm w u]
private theorem dot_smul_left (r : ℝ) (u v : E4) : edot (r • u) v=r*edot u v := by
  simp [edot,mul_assoc,Finset.mul_sum]
private theorem dot_smul_right (r : ℝ) (u v : E4) : edot u (r • v)=r*edot u v := by
  rw [edot_symm,dot_smul_left,edot_symm v u]

/-- Exact ACTUAL parent metric on S0, from the actual ambient collar germ. -/
theorem metric_unit_slice_apply {x : E4} (hx : radiusSquare x=1) (U V : E4) :
    metric.g x U V=edot U V-2*edot x U*edot x V := by
  have hdom : x ∈ domain := by change 0<radiusSquare x; rw [hx]; norm_num
  have hct : cosmicTime x=0 := by simp [cosmicTime,hx]
  have hg := (metric_inner_collar_germ hdom (by rw [hct]; norm_num)).self_of_nhds
  rw [hg]
  change g collarWarp x U V= _
  rw [g_apply,hct,collarWarp_zero,hx]
  ring

theorem W_perp_velocity {p : Initial} (hp : p ∈ K) (i : Fin 2) :
    metric.g p.1 (velocity p) (W p i)=0 := by
  have hxx : edot p.1 p.1=1 := by rw [edot_self]; exact hp.1
  have hxw : edot p.1 p.2=0 := hp.2.1
  have hwx : edot p.2 p.1=0 := by rw [edot_symm]; exact hxw
  rw [metric_unit_slice_apply hp.1]
  simp only [W,velocity,dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,
    hxx,hxw,hwx]
  rw [edot_symm p.1 (nullScreenAxis i),edot_symm p.2 (nullScreenAxis i)]
  ring

/-- Causal normalized norm, not the original unit timelike norm. -/
theorem velocity_norm {p : Initial} (hp : p ∈ K) :
    metric.g p.1 (velocity p) (velocity p)=(radiusSquare p.2-1)/2 := by
  have hxx : edot p.1 p.1=1 := by rw [edot_self]; exact hp.1
  have hxw : edot p.1 p.2=0 := hp.2.1
  have hwx : edot p.2 p.1=0 := by rw [edot_symm]; exact hxw
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [metric_unit_slice_apply hp.1]
  simp only [velocity,dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,
    hxx,hxw,hwx]
  rw [edot_self]
  field_simp [hn]
  nlinarith [congrArg (fun r : ℝ => (radiusSquare p.2-1)*r) hs]

noncomputable def norm0 (p : Initial) : ℝ := metric.g p.1 (W p 0) (W p 0)
noncomputable def E0 (p : Initial) : E4 := (Real.sqrt (norm0 p))⁻¹ • W p 0
noncomputable def B (p : Initial) : E4 :=
  W p 1-metric.g p.1 (W p 1) (E0 p) • E0 p
noncomputable def norm1 (p : Initial) : ℝ := metric.g p.1 (B p) (B p)
noncomputable def E1 (p : Initial) : E4 := (Real.sqrt (norm1 p))⁻¹ • B p
noncomputable def screens (p : Initial) (i : Fin 2) : E4 := if i=0 then E0 p else E1 p
noncomputable def lift (p : Initial) : State := ((p.1,velocity p),(E0 p,E1 p))

private theorem actual_pair_continuousAt {p : Initial} (hp : p.1 ∈ metric.U)
    {u v : Initial → E4} (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (fun q => metric.g q.1 (u q) (v q)) p :=
  (((metric.contDiffAt_g hp).continuousAt.comp continuousAt_fst).clm_apply hu).clm_apply hv

theorem W_continuous (i : Fin 2) : Continuous (fun p : Initial => W p i) := by
  unfold W edot
  fun_prop

theorem E0_continuousAt {p : Initial} (hp : p.1 ∈ metric.U) (h0 : 0<norm0 p) :
    ContinuousAt E0 p := by
  have hn := actual_pair_continuousAt hp (W_continuous 0).continuousAt
    (W_continuous 0).continuousAt
  exact ((hn.sqrt).inv₀ (ne_of_gt (Real.sqrt_pos.mpr h0))).smul
    (W_continuous 0).continuousAt

theorem B_continuousAt {p : Initial} (hp : p.1 ∈ metric.U) (h0 : 0<norm0 p) :
    ContinuousAt B p :=
  (W_continuous 1).continuousAt.sub
    ((actual_pair_continuousAt hp (W_continuous 1).continuousAt
      (E0_continuousAt hp h0)).smul (E0_continuousAt hp h0))

theorem lift_continuousAt {p : Initial} (hp : p.1 ∈ metric.U)
    (h0 : 0<norm0 p) (h1 : 0<norm1 p) : ContinuousAt lift p := by
  have hB := B_continuousAt hp h0
  have hn := actual_pair_continuousAt hp hB hB
  have hE1 : ContinuousAt E1 p :=
    ((hn.sqrt).inv₀ (ne_of_gt (Real.sqrt_pos.mpr h1))).smul hB
  have hv : ContinuousAt velocity p := by unfold velocity; fun_prop
  exact (continuousAt_fst.prodMk hv).prodMk ((E0_continuousAt hp h0).prodMk hE1)

private theorem normalize_unit (b : E4 →L[ℝ] E4 →L[ℝ] ℝ) (v : E4)
    (h : 0<b v v) : b ((Real.sqrt (b v v))⁻¹ • v)
      ((Real.sqrt (b v v))⁻¹ • v)=1 := by
  have hs := Real.sq_sqrt h.le
  have hn := ne_of_gt (Real.sqrt_pos.mpr h)
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  field_simp [hn]
  nlinarith

/-- Algebra is for the actual metric. Positivity is the proved local domain, not
a condition inserted into the final N or final-spacetime structure. -/
theorem screens_orthonormal {p : Initial} (hp : p.1 ∈ metric.U)
    (h0 : 0<norm0 p) (h1 : 0<norm1 p) :
    ∀ i j, metric.g p.1 (screens p i) (screens p j)=if i=j then 1 else 0 := by
  have hs := (metric.lorentz p.1 hp).symm
  have h00 : metric.g p.1 (E0 p) (E0 p)=1 := normalize_unit (metric.g p.1) (W p 0) h0
  have h0B : metric.g p.1 (E0 p) (B p)=0 := by
    simp only [B,map_sub,map_smul,smul_eq_mul]
    rw [h00,hs (E0 p) (W p 1)]
    ring
  have h01 : metric.g p.1 (E0 p) (E1 p)=0 := by simp [E1,h0B]
  have h11 : metric.g p.1 (E1 p) (E1 p)=1 := normalize_unit (metric.g p.1) (B p) h1
  intro i j
  fin_cases i <;> fin_cases j <;> simp [screens,h00,h01,h11,hs (E1 p) (E0 p)]

theorem screens_perp_velocity {p : Initial} (hp : p ∈ K) :
    ∀ i, metric.g p.1 (velocity p) (screens p i)=0 := by
  have h0 : metric.g p.1 (velocity p) (E0 p)=0 := by
    simp [E0,W_perp_velocity hp 0]
  have hB : metric.g p.1 (velocity p) (B p)=0 := by
    simp [B,h0,W_perp_velocity hp 1]
  intro i
  fin_cases i <;> simp [screens,E1,h0,hB]

theorem base_data : norm0 base=1 ∧ E0 base=ev 2 ∧ B base=ev 3 ∧
    norm1 base=1 ∧ E1 base=ev 3 := by
  have hg (u v : E4) : metric.g (Pi.single 0 1) u v=
      edot u v-2*edot (Pi.single 0 1) u*edot (Pi.single 0 1) v :=
    metric_unit_slice_apply (radiusSquare_ev 0) u v
  simp [norm0,E0,B,norm1,E1,W,base,nullScreenAxis,hg,
    edot,ev,Fin.sum_univ_four,Pi.single_apply]

theorem lift_base : lift base=canonical 0 := by
  have hclk : nullAffineClock collarWarp collarWarp_contDiff warpLower 0=0 := by
    rw [nullAffineClock_apply]
    simp [BounceWindow.integralClock]
  have ht : nullTime collarWarp collarWarp_contDiff warpLower 0=0 := by
    change (nullAffineClock collarWarp collarWarp_contDiff warpLower).symm 0=0
    have hh := (nullAffineClock collarWarp collarWarp_contDiff warpLower).symm_apply_apply 0
    simpa only [hclk] using hh
  have hθ : nullAngle collarWarp collarWarp_contDiff warpLower 0=0 := by
    simp [nullAngle,ht,angularClock,BounceWindow.integralClock]
  rcases base_data with ⟨h0,he0,hB,h1,he1⟩
  change ((ev 0,velocity base),(E0 base,E1 base)) =
    ((nullCircleCoords collarWarp collarWarp_contDiff warpLower 0,
      deriv (nullCircleCoords collarWarp collarWarp_contDiff warpLower) 0),
      (nullScreenField collarWarp collarWarp_contDiff warpLower 0 0,
        nullScreenField collarWarp collarWarp_contDiff warpLower 1 0))
  rw [nullCircleCoords_deriv,he0,he1]
  apply Prod.ext <;> apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [he0,he1,velocity,base,nullCircleCoords,nullCircleVelocity,
    nullCircleMovingTangent,nullCirclePoint,nullCircleTangent,nullUnitPoint,nullUnitTangent,
    nullTimeSpeed,nullClockDensity,nullAngleSpeed,nullScreenField,nullPointScreen,
    nullScreenAxis,ht,hθ,collarWarp_zero,ev,Fin.sum_univ_four,
    Pi.single_apply,smul_add]

/-- Positivity and continuity on an actual open initial neighborhood, constructed
from the canonical values 1,1. No desired-neighborhood provider is accepted. -/
theorem exists_positive_screen_neighborhood :
    ∃ U : Set Initial, IsOpen U ∧ base ∈ U ∧ ContinuousOn lift U ∧
      ∀ p ∈ U, p.1 ∈ metric.U ∧ 0<norm0 p ∧ 0<norm1 p := by
  have hb : (ev 0 : E4) ∈ metric.U := by
    change 0<radiusSquare (ev 0)
    rw [radiusSquare_ev]
    norm_num
  have hd : ∀ᶠ p : Initial in 𝓝 base, p.1 ∈ metric.U :=
    continuousAt_fst.preimage_mem_nhds (metric.isOpen_U.mem_nhds hb)
  have hnc : ContinuousAt norm0 base := actual_pair_continuousAt hb
    (W_continuous 0).continuousAt (W_continuous 0).continuousAt
  have h0 : 0<norm0 base := by rw [base_data.1]; norm_num
  have h1 : 0<norm1 base := by rw [base_data.2.2.2.1]; norm_num
  have hbc := B_continuousAt hb h0
  have hmc : ContinuousAt norm1 base := actual_pair_continuousAt hb hbc hbc
  have he0 : ∀ᶠ p in 𝓝 base, 0<norm0 p := hnc.preimage_mem_nhds (Ioi_mem_nhds h0)
  have he1 : ∀ᶠ p in 𝓝 base, 0<norm1 p := hmc.preimage_mem_nhds (Ioi_mem_nhds h1)
  have hall : {p : Initial | p.1 ∈ metric.U ∧ 0<norm0 p ∧ 0<norm1 p} ∈ 𝓝 base := by
    filter_upwards [hd,he0,he1] with p hp h0 h1
    exact ⟨hp,h0,h1⟩
  obtain ⟨U,hUsub,hUo,hbU⟩ := mem_nhds_iff.mp hall
  exact ⟨U,hUo,hbU,fun p hp => (lift_continuousAt (hUsub hp).1
    (hUsub hp).2.1 (hUsub hp).2.2).continuousWithinAt,fun p hp => hUsub hp⟩

theorem lift_mem_stateDomain {p : Initial} (hp : p ∈ K) : lift p ∈ stateDomain := by
  refine ⟨⟨?_,mem_univ _⟩,mem_univ _⟩
  change 0<radiusSquare p.1
  rw [hp.1]
  norm_num

/-- NO ARGUMENTS: constructs actual screens, the actual legal family, and an
open initial neighborhood entering that family's produced negative-six set. -/
theorem exists_actual_negative_screen_lift :
    ∃ (U : Set Initial) (V : Set State) (ψ : State → ℝ → State),
      IsOpen U ∧ base ∈ U ∧ ContinuousOn lift U ∧
      IsOpen V ∧ canonical 0 ∈ V ∧ V ⊆ stateDomain ∧
      (∀ q ∈ V, ψ q 0=q ∧
        (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), ψ q t ∈ stateDomain) ∧
        ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12),
          HasDerivAt (ψ q) (field (ψ q t)) t) ∧
      ∀ p ∈ U ∩ K, lift p ∈ V ∧
        (∀ i,metric.g p.1 (velocity p) (screens p i)=0) ∧
        (∀ i j,metric.g p.1 (screens p i) (screens p j)=if i=j then 1 else 0) ∧
        presetSixQ ψ (lift p) < -1/4 := by
  obtain ⟨U₀,hUo,hbU,hLc,hpos⟩ := exists_positive_screen_neighborhood
  obtain ⟨V,hVo,hbV,hVdom,ψ,hsol,hdata,href,hjoint,hstate,hK,hInt,hQ,hneg⟩ :=
    exists_canonical_stable_six_family
  have hbasepos := hpos base hbU
  have hL := lift_continuousAt hbasepos.1 hbasepos.2.1 hbasepos.2.2
  have hv : lift ⁻¹' V ∈ 𝓝 base := hL.preimage_mem_nhds
    (by rw [lift_base]; exact hVo.mem_nhds hbV)
  obtain ⟨N,hNsub,hNo,hbN⟩ := mem_nhds_iff.mp hv
  refine ⟨U₀ ∩ N,V,ψ,hUo.inter hNo,⟨hbU,hbN⟩,
    hLc.mono inter_subset_left,hVo,hbV,hVdom,hsol,?_⟩
  intro p hp
  have hpin : lift p ∈ V := hNsub hp.1.2
  have hppos := hpos p hp.1.1
  exact ⟨hpin,screens_perp_velocity hp.2,
    screens_orthonormal hppos.1 hppos.2.1 hppos.2.2,hneg _ hpin⟩

/-! The actual screens and augmented negative-neighborhood lift are consumed by
the same-line parallel-IVP/window-matching interface. Actual gate endpoint forcing
and same-spacetime original smooth H are separate proved interfaces; the all-line
curvature conclusion additionally uses the original full-frame and affine bridge. -/
end SingularityLab.Geometry.RadialWarp.ControlledTube.ScreenInitial
