import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Geometry.SG32Bridge

/-!
Actual unit-slice normal, shape and expansion, with the radial clock-form
algebra used in the same-spacetime comparison.
The timelike normal is never passed to IsNullNormalSurfaceAt.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Filter Topology ContinuousLinearMap SphereChart
open Minkowski (E4)

private theorem unitSliceNormal_slice_domain {z : E4}
    (hz : radiusSquare z = 1) : z ∈ RadialWarp.domain := by
  change 0 < radiusSquare z
  rw [hz]
  norm_num

private theorem unitSliceNormal_slice_germ {z : E4}
    (hz : radiusSquare z = 1) :
    metric.g =ᶠ[𝓝 z] collarMetric.g := by
  let x : OpenMetric.Carrier metric := ⟨z, unitSliceNormal_slice_domain hz⟩
  exact metric_unitSlice_germ (x := x) hz

/-- Actual whole-sphere future unit normal, expressed in the actual coordinates. -/
theorem unitSliceNormal_slice_unit {z : E4} (hz : radiusSquare z = 1) :
    metric.g z z z = -1 := by
  rw [(unitSliceNormal_slice_germ hz).self_of_nhds]
  exact g_time_time collarWarp z (unitSliceNormal_slice_domain hz)

theorem unitSliceNormal_slice_normal {z : E4} (hz : radiusSquare z = 1)
    (V : E4) (hV : edot z V = 0) :
    metric.g z z V = 0 := by
  rw [(unitSliceNormal_slice_germ hz).self_of_nhds]
  have h := g_radial_left collarWarp z (unitSliceNormal_slice_domain hz) V
  change g collarWarp z z V = -(edot z V / radiusSquare z) at h
  change g collarWarp z z V = 0
  rw [h, hV]
  simp

/-- This is the actual covariant derivative of N(z)=z in a tangent direction.
Its proof uses the ambient metric germ before differentiating. -/
theorem unitSliceNormal_slice_shape_zero {z : E4} (hz : radiusSquare z = 1)
    (V : E4) (hV : edot z V = 0) :
    V + metric.Γ z V z = 0 := by
  have hzD : z ∈ RadialWarp.domain := unitSliceNormal_slice_domain hz
  have hg := unitSliceNormal_slice_germ hz
  have hΓ : metric.Γ z = collarMetric.Γ z :=
    LorentzMetric.Γ_eq_of_firstJet (M := collarMetric) (N := metric)
      hg.self_of_nhds hg.fderiv_eq
  have hct : cosmicTime z = 0 := by simp [cosmicTime, hz]
  have hu : radialU z V = 0 := by simp [radialU, hV]
  have hq : angularQ z V z = 0 := by
    rw [angularQ_symm]
    exact angularQ_radial hzD V
  have hH : hubble collarWarp z = 0 := by
    simp [hubble, warpPrime, warpValue, hct, collarWarp_deriv_zero]
  rw [hΓ]
  change V + (RadialWarp.metric collarWarp collarWarp_contDiff collarWarp_pos).Γ z V z = 0
  rw [Γ_eq collarWarp_contDiff collarWarp_pos hzD]
  simp [Gam, hH, hu, hq, radialU_self hzD]

/-- A genuine local sphere equation gives actual tangent vectors.
This intermediate statement is independent of any selected sphere chart. -/
theorem unitSliceNormal_sphere_tangent {φ : E3 → E4} {u₀ : E3}
    (hφ : DifferentiableAt ℝ φ u₀)
    (hSphere : (fun u => radiusSquare (φ u)) =ᶠ[𝓝 u₀] fun _ => (1 : ℝ))
    (w : E3) : edot (φ u₀) (fderiv ℝ φ u₀ w) = 0 := by
  have hR : DifferentiableAt ℝ radiusSquare (φ u₀) :=
    radiusSquare_contDiff.differentiable (by simp) _
  have hd : fderiv ℝ (fun u => radiusSquare (φ u)) u₀ =
      (fderiv ℝ radiusSquare (φ u₀)).comp (fderiv ℝ φ u₀) :=
    fderiv_comp u₀ hR hφ
  have hz : fderiv ℝ (fun u => radiusSquare (φ u)) u₀ = 0 := by
    rw [hSphere.fderiv_eq]
    simp
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L w) hz
  rw [hd, ContinuousLinearMap.comp_apply, fderiv_radiusSquare] at h
  change 2 * edot (φ u₀) (fderiv ℝ φ u₀ w) = 0 at h
  linarith

/-- Actual second fundamental form of a sphere chart in the actual metric,
paired with the actual unit radial normal N=φ. No null premise is present. -/
noncomputable def unitSliceNormal_secondFF (φ : E3 → E4) (u₀ v w : E3) : ℝ :=
  metric.g (φ u₀) (φ u₀)
    (fderiv ℝ (fderiv ℝ φ) u₀ v w +
      metric.Γ (φ u₀) (fderiv ℝ φ u₀ v) (fderiv ℝ φ u₀ w))

/-- Direct differentiated-normality proof of the actual full bilinear II=0.
The only geometric premises are C2 parameter regularity and an actual
neighborhood equation radiusSquare(φ u)=1. -/
theorem unitSliceNormal_secondFF_zero {φ : E3 → E4} {u₀ : E3}
    (hφ : ContDiffAt ℝ 2 φ u₀)
    (hSphere : (fun u => radiusSquare (φ u)) =ᶠ[𝓝 u₀] fun _ => (1 : ℝ))
    (v w : E3) : unitSliceNormal_secondFF φ u₀ v w = 0 := by
  have hz : radiusSquare (φ u₀) = 1 := hSphere.self_of_nhds
  have hzU : φ u₀ ∈ metric.U := unitSliceNormal_slice_domain hz
  have hφd : DifferentiableAt ℝ φ u₀ := hφ.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) u₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hW : DifferentiableAt ℝ (fun u => fderiv ℝ φ u w) u₀ :=
    hfd.clm_apply (differentiableAt_const w)
  have hgφ : DifferentiableAt ℝ (fun u => metric.g (φ u)) u₀ :=
    (metric.differentiableAt_g hzU).comp u₀ hφd
  have hd := ((hasDerivAt_line hgφ v).clm_apply (hasDerivAt_line hφd v)).clm_apply
    (hasDerivAt_line hW v)
  have hcomp : fderiv ℝ (fun u => metric.g (φ u)) u₀ v =
      fderiv ℝ metric.g (φ u₀) (fderiv ℝ φ u₀ v) := by
    change (fderiv ℝ (metric.g ∘ φ) u₀) v = _
    rw [fderiv_comp u₀ (metric.differentiableAt_g hzU) hφd]
    rfl
  have hsecond : fderiv ℝ (fun u => fderiv ℝ φ u w) u₀ v =
      fderiv ℝ (fderiv ℝ φ) u₀ v w := by
    rw [(hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w u₀)).fderiv]
    simp
  have hcNear : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 2 φ u :=
    hφ.eventually (by norm_num)
  have hsNear : ∀ᶠ u in 𝓝 u₀,
      (fun q => radiusSquare (φ q)) =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
    hSphere.eventuallyEq_nhds
  have hn : ∀ᶠ u in 𝓝 u₀,
      metric.g (φ u) (φ u) (fderiv ℝ φ u w) = 0 := by
    filter_upwards [hSphere, hcNear, hsNear] with u hu hc hs
    exact unitSliceNormal_slice_normal hu _
      (unitSliceNormal_sphere_tangent (hc.differentiableAt (by norm_num)) hs w)
  have hline : Tendsto (fun s : ℝ => u₀ + s • v) (𝓝 0) (𝓝 u₀) :=
    ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => u₀ + s • v)).tendsto' 0 u₀ (by simp)
  have hzero : (fun s : ℝ =>
      metric.g (φ (u₀ + s • v)) (φ (u₀ + s • v))
        (fderiv ℝ φ (u₀ + s • v) w)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    hline.eventually hn
  have h0 := (hd.congr_of_eventuallyEq hzero.symm).unique
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [zero_smul, add_zero, _root_.add_apply, hcomp, hsecond,
    metric.compat hzU] at h0
  have htan : edot (φ u₀) (fderiv ℝ φ u₀ v) = 0 :=
    unitSliceNormal_sphere_tangent hφd hSphere v
  have hshape := unitSliceNormal_slice_shape_zero hz (fderiv ℝ φ u₀ v) htan
  have hpair : metric.g (φ u₀) (fderiv ℝ φ u₀ v) (fderiv ℝ φ u₀ w) +
      metric.g (φ u₀)
        (metric.Γ (φ u₀) (fderiv ℝ φ u₀ v) (φ u₀))
        (fderiv ℝ φ u₀ w) = 0 := by
    have h := congrArg
      (fun Z : E4 => metric.g (φ u₀) Z (fderiv ℝ φ u₀ w)) hshape
    simpa only [map_add, _root_.add_apply, map_zero,
      ContinuousLinearMap.zero_apply] using h
  unfold unitSliceNormal_secondFF
  rw [map_add]
  linarith

/-- Genuine graph of the same whole sphere, before any restriction or
carrier replacement. Every frame and every pair of parameter directions
is covered by the full bilinear result. -/
theorem unitSliceNormal_rawGraph_secondFF_zero
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (v w : E3) :
    unitSliceNormal_secondFF (SphereChart.rawGraph j q) u v w = 0 := by
  apply unitSliceNormal_secondFF_zero (SphereChart.rawGraph_contDiffAt_two j q hu)
  filter_upwards [SphereChart.D_isOpen.mem_nhds hu] with y hy
  exact (SphereChart.rawGraph_hemisphere j hq hy).1

/- The following algebra is an independent S-ray reduction. It does not
assert the still-to-be-promoted actual global metric/control bounds. -/

theorem unitSliceNormal_nonPulse_dominance (R c D P : ℝ)
    (hR : 0 ≤ R) (hP : 0 < P) :
    let q := -R - c / 2
    let l := -(c ^ 2 + c + 2 + 2 * D ^ 2 / P) / 2
    l ≤ 0 ∧ q ≤ (3 / 5 : ℝ) * (-l) := by
  have hd : 0 ≤ D ^ 2 / P := div_nonneg (sq_nonneg D) hP.le
  have hc : 0 < c ^ 2 + c + 2 := by
    nlinarith [sq_nonneg (c + 1 / 2)]
  dsimp
  have he : 2 * D ^ 2 / P = 2 * (D ^ 2 / P) := by ring
  rw [he]
  clear he
  generalize hq : D ^ 2 / P = d at *
  constructor
  · linarith
  · nlinarith [sq_nonneg (3 * c + 4)]

/-- Clock domination for a double-null perturbation, including its mixed
time-angular coefficient. It is not inferred from cone orientation alone. -/
theorem unitSliceNormal_doubleNull_clock_bound
    (A B u v r : ℝ) (hB : B ≤ 0)
    (hdom : A ≤ (3 / 5 : ℝ) * (-B))
    (hamp : |A| + |B| ≤ 2 / 25) (hr : 0 ≤ r) :
    -u ^ 2 ≤ -u ^ 2 + v ^ 2 + r -
      A / 2 * (u + v) ^ 2 - B / 2 * (u - v) ^ 2 := by
  by_cases hA : A ≤ 0
  · have h1 : 0 ≤ (-A / 2) * (u + v) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (-B / 2) * (u - v) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [sq_nonneg v]
  · have hA0 : 0 ≤ A := (lt_of_not_ge hA).le
    have hAu : A ≤ 2 / 25 := by
      linarith [le_abs_self A, abs_nonneg B]
    have hV : 0 ≤ 1 - 6 * A := by linarith
    have hD : 0 ≤ -B / 2 - 3 * A / 4 := by linarith
    have hsq : (u + v) ^ 2 ≤ (3 / 2 : ℝ) * (u - v) ^ 2 + 12 * v ^ 2 := by
      nlinarith [sq_nonneg (u - 5 * v)]
    have hm := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ A / 2 by linarith)
    have h1 := mul_nonneg hV (sq_nonneg v)
    have h2 := mul_nonneg hD (sq_nonneg (u - v))
    nlinarith

namespace RestrictedSlice
variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable (hSlice : unitSliceCoords ⊆ V)
variable [Nonempty (Carrier V hV hVG)]

/-- Same actual carrier graph, with only its existing exact parameter-domain
membership. No abstract mean or zero-II field is supplied. -/
theorem unitSliceNormal_graph_secondFF_zero
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (v w : E3) :
    unitSliceNormal_secondFF
      (fun y => (graph V hV hVG hSlice j q hq y : E4)) u v w = 0 := by
  apply unitSliceNormal_secondFF_zero
    (graph_val_contDiffAt_two V hV hVG hSlice j q hq hu)
  filter_upwards [SphereChart.D_isOpen.mem_nhds hu] with y hy
  rw [graph_val_of_mem V hV hVG hSlice j q hq hy]
  exact (SphereChart.rawGraph_hemisphere j hq hy).1

/-- The existing algebraic SG32 coordinate expression is valid for any normal
vector; its historical name does not assert that this timelike vector is null.
This theorem identifies its actual value rather than using a null-normal API. -/
theorem unitSliceNormal_graph_actualSecondFF_zero
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (v w : E3) :
    SG32Spec.nullSecondFF (restrictedSpacetime V hV hVG).toC2
      (graph V hV hVG hSlice j q hq)
      (fun y => (graph V hV hVG hSlice j q hq y : E4)) u v w = 0 := by
  simp only [SG32Spec.nullSecondFF, SG32Spec.gBase, SG32Spec.surfTan,
    surfRead_eq V hV hVG]
  change unitSliceNormal_secondFF
    (fun y => (graph V hV hVG hSlice j q hq y : E4)) u v w = 0
  exact unitSliceNormal_graph_secondFF_zero V hV hVG hSlice j q hq hu v w

/-- The actual chi-form with the future unit timelike radial normal is zero,
so either usual sign of the shape/mean convention has zero trace. -/
theorem unitSliceNormal_graph_chi_zero
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (v w : E3) :
    SG32Spec.chiForm (restrictedSpacetime V hV hVG).toC2
      (graph V hV hVG hSlice j q hq)
      (fun y => (graph V hV hVG hSlice j q hq y : E4)) u v w = 0 := by
  let φ : E3 → E4 := fun y => (graph V hV hVG hSlice j q hq y : E4)
  have hs : radiusSquare (φ u) = 1 := by
    dsimp only [φ]
    rw [graph_val_of_mem V hV hVG hSlice j q hq hu]
    exact (SphereChart.rawGraph_hemisphere j hq hu).1
  have ht : edot (φ u) (fderiv ℝ φ u w) = 0 := by
    have hr := graph_val_radialU_fderiv V hV hVG hSlice j q hq hu w
    change edot (φ u) (fderiv ℝ φ u w) / radiusSquare (φ u) = 0 at hr
    simpa only [hs, div_one] using hr
  have hz := unitSliceNormal_slice_shape_zero hs (fderiv ℝ φ u w) ht
  simp only [SG32Spec.chiForm, SG32Spec.gBase, SG32Spec.nullWeingarten,
    SG32Spec.surfTan, surfRead_eq V hV hVG]
  change metric.g (φ u) (fderiv ℝ φ u v)
    (fderiv ℝ φ u w + metric.Γ (φ u) (fderiv ℝ φ u w) (φ u)) = 0
  rw [hz]
  simp

theorem unitSliceNormal_graph_expansion_zero
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (frame : Fin 3 → E3) :
    SG32Spec.nullExpansion (restrictedSpacetime V hV hVG).toC2
      (graph V hV hVG hSlice j q hq)
      (fun y => (graph V hV hVG hSlice j q hq y : E4)) u frame = 0 := by
  unfold SG32Spec.nullExpansion SG32Spec.chiMat Matrix.trace Matrix.diag
  exact Finset.sum_eq_zero fun i _ =>
    unitSliceNormal_graph_chi_zero V hV hVG hSlice j q hq hu (frame i) (frame i)

end RestrictedSlice

namespace Gate
attribute [local instance] gateCarrier_nonempty

private theorem unitSliceNormal_restricted_nonempty (ε : ℝ) :
    Nonempty (RestrictedSlice.Carrier (carrierSet ε) (isOpen_carrierSet ε)
      (carrierSet_subset_good ε)) := gateCarrier_nonempty ε
attribute [local instance] unitSliceNormal_restricted_nonempty

/-- This is the literal graph family used by gateEmbeddedUnitSlice. -/
noncomputable def unitSliceNormal_sliceGraph (ε : ℝ)
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) : E3 → GateCarrier ε :=
  RestrictedSlice.graph (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (slice_subset_carrierSet ε) j q hq

theorem unitSliceNormal_gate_actualSecondFF_zero (ε : ℝ)
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (v w : E3) :
    SG32Spec.nullSecondFF (gateSpacetime ε).toC2
      (unitSliceNormal_sliceGraph ε j q hq)
      (fun y => (unitSliceNormal_sliceGraph ε j q hq y : E4)) u v w = 0 :=
  RestrictedSlice.unitSliceNormal_graph_actualSecondFF_zero
    (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (slice_subset_carrierSet ε) j q hq hu v w

theorem unitSliceNormal_gate_expansion_zero (ε : ℝ)
    (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ SphereChart.D) (frame : Fin 3 → E3) :
    SG32Spec.nullExpansion (gateSpacetime ε).toC2
      (unitSliceNormal_sliceGraph ε j q hq)
      (fun y => (unitSliceNormal_sliceGraph ε j q hq y : E4)) u frame = 0 :=
  RestrictedSlice.unitSliceNormal_graph_expansion_zero
    (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (slice_subset_carrierSet ε) j q hq hu frame

end Gate
end SingularityLab.Geometry.RadialWarp.ControlledTube
