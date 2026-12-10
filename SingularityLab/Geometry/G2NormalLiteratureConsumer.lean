-- Promoted same-normal comparison candidate; verification is recorded separately.
import SingularityLab.Geometry.RadialWarpNormalShape
import SingularityLab.Geometry.RadialWarpNormalSRay
import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.Geometry.C2AlongBridge
import SingularityLab.Geometry.NormalExtendedScalar

/-!
Production proof layer. The first four imports are actual production sources read
after root reported their acceptance. NormalExtendedScalar is the intended
promotion name of the adjacent new scalar predicate file.
The public package chooses ONE already constructed actual maximal G/D;
it never replaces D by R or substitutes the unrelated fast timelike line.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Minkowski (E4)
open ControlledTube Gate
attribute [local instance] gateCarrier_nonempty G2Strict.carrier_nonempty
open SingularityLab.LiteratureNormalScalar

noncomputable abbrev halfNormal : ℝ → G2Strict.Carrier :=
  positiveNormalHalf G2Strict.radius G2Strict.radius_pos

private theorem future_mem_normalDomain {s : ℝ} (hs : 0 ≤ s) :
    s ∈ positiveNormalDomain := by
  change -normalEta < s
  linarith [normalEta_pos]

theorem halfNormal_vel_zero :
    vel (E := E4) halfNormal 0 = (halfNormal 0 : E4) := by
  rw [positiveNormalHalf_vel _ _ positiveNormalDomain_zero]
  change positiveNormalRaw 0 = positiveNormalStored 0
  exact (positiveNormalStored_eq positiveNormalDomain_zero).symm

theorem actual_initial_velocity_radial
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain) :
    vel (E := E4) G 0 = (G 0 : E4) := by
  have hev : halfNormal =ᶠ[𝓝 (0 : ℝ)] G :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds positiveNormalDomain_zero) heq
  have hvel := vel_congr (E := E4) hev
  rw [← hvel, halfNormal_vel_zero]
  exact congrArg (fun x : G2Strict.Carrier => (x : E4)) (heq positiveNormalDomain_zero)

/-- GS's reference normalization at the actual initial point, choosing
the actual radial future unit normal as the reference unit field on S. -/
theorem actual_GS_initial_reference_pairing
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier) :
    (G2Strict.spacetime.met (G 0)).g (chartAt E4 (G 0) (G 0))
      (vel (E := E4) G 0) (G 0 : E4) = -1 := by
  rw [actual_initial_velocity_radial G heq]
  change radiusSquare (G 0 : E4) = 1 at hmem
  change ControlledTube.metric.g (G 0 : E4) (G 0 : E4) (G 0 : E4) = -1
  exact unitSliceNormal_slice_unit hmem

/-- Actual trace of the radial unit normal's actual shape operator.
When e is an actual tangent orthonormal basis this is the hypersurface
expansion. It is not an assigned zero-mean scalar. -/
noncomputable def actualRadialMean (x : G2Strict.Carrier) (e : Fin 3 → E4) : ℝ :=
  ∑ i : Fin 3, (Gate.gateMetric G2Strict.radius).g (x : E4) (e i)
    (e i + (Gate.gateMetric G2Strict.radius).Γ (x : E4) (e i) (x : E4))

theorem actualRadialMean_zero {x : G2Strict.Carrier}
    (hx : x ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (e : Fin 3 → E4) (he : ∀ i, edot (x : E4) (e i) = 0) :
    actualRadialMean x e = 0 := by
  change radiusSquare (x : E4) = 1 at hx
  change ∑ i : Fin 3, ControlledTube.metric.g (x : E4) (e i)
    (e i + ControlledTube.metric.Γ (x : E4) (e i) (x : E4)) = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [unitSliceNormal_slice_shape_zero hx (e i) (he i)]
  simp

/-- Nonempty actual tangent orthonormal frame; its expansion zero is
computed from the actual connection rather than inserted as a witness. -/
theorem actual_initial_tangent_frame
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (hunit : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1) :
    ∃ e : Fin 3 → E4,
      (∀ i, edot (G 0 : E4) (e i) = 0) ∧
      (∀ i j, (G2Strict.spacetime.met (G 0)).g
        (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) ∧
      actualRadialMean (G 0) e = 0 := by
  have hR := hmem
  change radiusSquare (G 0 : E4) = 1 at hR
  have hvG := actual_initial_velocity_radial G heq
  obtain ⟨e, hp, hon⟩ := G2Strict.spacetime.toC2.timelike_initial_frame
    (by simpa using Minkowski.finrank_E4 : Module.finrank ℝ E4 = 3 + 1) G 0 hunit
  have ht : ∀ i, edot (G 0 : E4) (e i) = 0 := by
    intro i
    have hp' := hp i
    change ControlledTube.metric.g (G 0 : E4) (vel (E := E4) G 0) (e i) = 0 at hp'
    rw [hvG] at hp'
    have hxD : (G 0 : E4) ∈ RadialWarp.domain :=
      (carrierSet_subset_good G2Strict.radius (G 0).property).1
    let x : OpenMetric.Carrier ControlledTube.metric := ⟨(G 0 : E4), hxD⟩
    have hg : ControlledTube.metric.g (G 0 : E4) = collarMetric.g (G 0 : E4) :=
      (metric_unitSlice_germ (x := x) hR).self_of_nhds
    rw [hg] at hp'
    change g collarWarp (G 0 : E4) (timeVector (G 0 : E4)) (e i) = 0 at hp'
    rw [g_radial_left collarWarp _ hxD _, hR, div_one] at hp'
    exact neg_eq_zero.mp hp'
  exact ⟨e, ht, hon, actualRadialMean_zero hmem e ht⟩

theorem actualRicci_agrees_on_future
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain)
    {s : ℝ} (hs : 0 ≤ s) :
    G2Strict.spacetime.ricA G s = G2Strict.spacetime.ricA halfNormal s := by
  have hev : halfNormal =ᶠ[𝓝 s] G :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds (future_mem_normalDomain hs)) heq
  have hv := vel_congr (E := E4) hev
  change (G2Strict.spacetime.met (G s)).ricci (chartAt E4 (G s) (G s))
      (vel G s) (vel G s) =
    (G2Strict.spacetime.met (halfNormal s)).ricci
      (chartAt E4 (halfNormal s) (halfNormal s)) (vel halfNormal s) (vel halfNormal s)
  rw [hev.self_of_nhds, hv]

theorem actualRicci_negative_future
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain) :
    ∀ s ≥ 0, G2Strict.spacetime.ricA G s < 0 := by
  intro s hs
  rw [actualRicci_agrees_on_future G heq hs]
  exact positiveNormalHalf_ricci_neg _ _ (future_mem_normalDomain hs)

theorem actualRicci_zero
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain) :
    G2Strict.spacetime.ricA G 0 = -12 := by
  rw [actualRicci_agrees_on_future G heq (by norm_num)]
  exact positiveNormalHalf_ricci_zero _ _

theorem actual_nonnegative_weighted_prefix_nonpos
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain)
    (w : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ t ∈ Icc 0 T, 0 ≤ w t) :
    (∫ t in (0 : ℝ)..T, w t * G2Strict.spacetime.ricA G t) ≤ 0 :=
  weighted_prefix_nonpos hT
    (fun t ht => (actualRicci_negative_future G heq t ht.1).le) hw

/-- Actual finite-segment regularity, derived from the accepted metric
Ricci formula. No assumed smoothness of geodesic flow is used. -/
theorem halfNormal_ricci_continuousOn_futureSegment
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (G2Strict.spacetime.ricA halfNormal) (Icc 0 T) := by
  have hdd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv collarWarp)) :=
    (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp collarWarp_contDiff).2).2
  have hfrac : Continuous (fun s => deriv (deriv collarWarp) s / collarWarp s) :=
    hdd.continuous.div collarWarp_contDiff.continuous
      (fun s => (collarWarp_pos s).ne')
  have hQ : Continuous (fun s => (ControlledTube.Q s).trace) := by
    have h0 : Continuous (fun s : ℝ => ControlledTube.Q s 0 0) := (Q_contDiff 0 0).continuous
    have h1 : Continuous (fun s : ℝ => ControlledTube.Q s 1 1) := (Q_contDiff 1 1).continuous
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    fun_prop
  have hL : Continuous (fun s => (ControlledTube.L s).trace) := by
    have h0 : Continuous (fun s : ℝ => ControlledTube.L s 0 0) := (L_contDiff 0 0).continuous
    have h1 : Continuous (fun s : ℝ => ControlledTube.L s 1 1) := (L_contDiff 1 1).continuous
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    fun_prop
  let r : ℝ → ℝ := fun s => -3 * (deriv (deriv collarWarp) s / collarWarp s) +
    ((ControlledTube.Q s).trace + (ControlledTube.L s).trace) / 2
  have hc : Continuous r :=
    (continuous_const.mul hfrac).add ((hQ.add hL).div_const 2)
  apply hc.continuousOn.congr
  intro s hs
  change (gateSpacetime G2Strict.radius).ricA
    (positiveNormalHalf G2Strict.radius G2Strict.radius_pos) s = r s
  rw [positiveNormalHalf_ricci _ _ (future_mem_normalDomain hs.1)]
  simp only [acceleration, warpSecond, warpValue, positiveNormalRaw_cosmicTime]
  rfl

theorem actual_prefix_integrability
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (G2Strict.spacetime.ricA G) volume 0 T ∧
    IntervalIntegrable
      (fun t => Real.exp (-2 * c * t / 3) * G2Strict.spacetime.ricA G t) volume 0 T ∧
    IntervalIntegrable
      (fun t => (1 - t / T) ^ 2 * Real.exp (-2 * c * t / 3) *
        (-G2Strict.spacetime.ricA G t)) volume 0 T := by
  have hc : ContinuousOn (G2Strict.spacetime.ricA G) (Icc 0 T) :=
    (halfNormal_ricci_continuousOn_futureSegment hT).congr
      (fun t ht => actualRicci_agrees_on_future G heq ht.1)
  refine ⟨hc.intervalIntegrable_of_Icc (μ:=volume) hT, ?_, ?_⟩
  · exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-2 * c * t / 3))).continuousOn.mul hc).intervalIntegrable_of_Icc (μ:=volume) hT
  · exact ((by fun_prop : Continuous (fun t : ℝ => (1 - t / T) ^ 2 *
      Real.exp (-2 * c * t / 3))).continuousOn.mul hc.neg).intervalIntegrable_of_Icc (μ:=volume) hT

theorem actual_ricci_improper_limit
    (G : ℝ → G2Strict.Carrier) (heq : EqOn halfNormal G positiveNormalDomain) :
    Tendsto (fun T : ℝ => (integralPrefix (G2Strict.spacetime.ricA G) T : EReal)) atTop
      (𝓝 (actualHalfImproperValue (G2Strict.spacetime.ricA G))) :=
  prefix_tendsto_actualHalfImproperValue
    (fun t ht => (actualRicci_negative_future G heq t ht).le)
    (fun T hT => (actual_prefix_integrability G heq 0 hT).1)

/-- Exact actual full 3-screen contraction for GS codim1. This is the
metric-curvature dictionary, independent of a supplied scalar density. -/
theorem GS_fullScreen_density
    {G : ℝ → G2Strict.Carrier} {D : Set ℝ} {e : Fin 3 → ℝ → E4}
    (hF : G2Strict.spacetime.toC2.IsTimelikeFrameAlong G e D)
    {t : ℝ} (ht : t ∈ D) :
    (G2Strict.spacetime.toC2.tidalA G e t).trace = G2Strict.spacetime.ricA G t := by
  rw [G2Strict.spacetime.toC2.tidalA_trace_timelike hF
    (by simpa using Minkowski.finrank_E4 : Module.finrank ℝ E4 = 3 + 1) ht]
  exact G2Strict.spacetime.toC2_ricA G t

theorem GS_fullScreen_exists_on_actual_maximal
    {G : ℝ → G2Strict.Carrier} {D : Set ℝ}
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D)
    (hunit : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1) :
    ∃ e : Fin 3 → ℝ → E4,
      G2Strict.spacetime.toC2.IsTimelikeFrameAlong G e D ∧
      ∀ t ∈ D, (G2Strict.spacetime.toC2.tidalA G e t).trace =
        G2Strict.spacetime.ricA G t := by
  obtain ⟨e0, hp, hon⟩ := G2Strict.spacetime.toC2.timelike_initial_frame
    (by simpa using Minkowski.finrank_E4 : Module.finrank ℝ E4 = 3 + 1) G 0 hunit
  obtain ⟨e, hF, _⟩ := G2Strict.spacetime.toC2.transport_timelikeFrame
    hmax.1 h0 hunit e0 hp hon
  exact ⟨e, hF, fun t ht => GS_fullScreen_density hF ht⟩

/-- Pointwise original FK4.6(ii) obstruction in the same G2 spacetime.
This does not fabricate a codim2 submanifold or call S3 a null initial
surface. Any actual normalized future null input would fail this bound. -/
theorem FK46_initial_square_bound_impossible
    (x : G2Strict.Carrier) (v Hhat : E4)
    (hv : v ≠ 0)
    (hnull : (G2Strict.spacetime.met x).g (chartAt E4 x x) v v = 0)
    (hfuture : G2Strict.spacetime.IsFutureVec x v)
    {rho0 : ℝ} (hrho0 : rho0 ≤ 0) :
    ¬ (-(G2Strict.spacetime.met x).ricci (chartAt E4 x x) v v ≤
      rho0 * ((G2Strict.spacetime.met x).g (chartAt E4 x x) v Hhat) ^ 2) := by
  have hx := carrierSet_subset_good G2Strict.radius x.property
  have hc : ControlledTube.metric.g (x : E4) v v ≤ 0 := by
    change ControlledTube.metric.g (x : E4) v v = 0 at hnull
    exact hnull.le
  have hRic : 0 < -(G2Strict.spacetime.met x).ricci (chartAt E4 x x) v v := by
    change 0 < -ControlledTube.metric.ricci (x : E4) v v
    exact neg_pos.mpr (hx.2 v hv hc)
  exact positive_not_nonpositive_square hRic hrho0

/-- One common actual maximal normal and ambient S-ray witnesses all the
timelike necessary-condition failures. This retains D and the actual
whole-S3 normal witness supplied by the accepted production theorem. -/
theorem same_actual_maximal_normal_literature_failures :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧ EqOn halfNormal G positiveNormalDomain ∧
      G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier ∧
      (∀ s ≥ 0, s ∈ D ∧ G2Strict.spacetime.gA G (vel G) (vel G) s = -1 ∧
        G2Strict.spacetime.properTime G 0 s = s) ∧
      (∀ s ≥ 0, ∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ),
        G2Strict.spacetime.IsCausalCurve c a b →
        c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier → c b = G s →
        G2Strict.spacetime.properTime c a b ≤ G2Strict.spacetime.properTime G 0 s) ∧
      (∀ s ∈ D, G2Strict.spacetime.toC2.C2ConeAt (G s) (vel (E := E4) G s)) ∧
      (∀ V : E4, edot (G 0 : E4) V = 0 →
        (G2Strict.spacetime.met (G 0)).g (chartAt E4 (G 0) (G 0)) (vel G 0) V = 0) ∧
      (∃ e : Fin 3 → E4,
        (∀ i, edot (G 0 : E4) (e i) = 0) ∧
        (∀ i j, (G2Strict.spacetime.met (G 0)).g
          (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) ∧
        actualRadialMean (G 0) e = 0) ∧
      G2Strict.spacetime.ricA G 0 = -12 ∧
      (∀ s ≥ 0, G2Strict.spacetime.ricA G s < 0) ∧
      ¬ GSProp2ImproperAbove (G2Strict.spacetime.ricA G) 0 ∧
      ¬ GSLiminfAbove (G2Strict.spacetime.ricA G) 0 ∧
      ¬ FG51LineCriterion (G2Strict.spacetime.ricA G) 0 ∧
      ¬ FK31LineCriterion (fun s => -G2Strict.spacetime.ricA G s) 0 ∧
      (¬ ∃ rho0 : ℝ, rho0 ≤ 0 ∧ ∃ tau0 : ℝ, 0 < tau0 ∧
        ∀ t ∈ Icc 0 tau0, -G2Strict.spacetime.ricA G t ≤ rho0) := by
  obtain ⟨G, D, hmax, hsub, heq, hmem, hunit, hRay, hC, hNormal⟩ :=
    g2_positiveNormalHalf_actual_maximal_S_ray
  have hneg := actualRicci_negative_future G heq
  have hnonpos : ∀ s ≥ 0, G2Strict.spacetime.ricA G s ≤ 0 :=
    fun s hs => (hneg s hs).le
  have hRho : ∀ s ≥ 0, 0 ≤ -G2Strict.spacetime.ricA G s :=
    fun s hs => (neg_pos.mpr (hneg s hs)).le
  have h0 := actualRicci_zero G heq
  exact ⟨G, D, hmax, hsub, heq, hmem, hunit, hRay, hC, hNormal,
    actual_initial_tangent_frame G heq hmem (hunit 0 (by norm_num)).2.1, h0, hneg,
    no_GSProp2ImproperAbove_zero hnonpos, no_GSLiminfAbove_zero hnonpos,
    no_FG51LineCriterion_zero hnonpos, no_FK31LineCriterion_zero hRho,
    no_initial_nonpositive_upper (by rw [h0]; norm_num)⟩

/-- Literal actual-geometric qualification for the maximal future-complete
unit-normal necessary subclass of original FG's all-halfline quantifier. -/
def ActualFutureUnitNormal (G : ℝ → G2Strict.Carrier) (D : Set ℝ) : Prop :=
  G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
  G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier ∧
  (∀ t ≥ 0, t ∈ D ∧ G2Strict.spacetime.gA G (vel G) (vel G) t = -1 ∧
    G2Strict.spacetime.toC2.C2ConeAt (G t) (vel (E := E4) G t)) ∧
  (∀ V : E4, edot (G 0 : E4) V = 0 →
    (G2Strict.spacetime.met (G 0)).g (chartAt E4 (G 0) (G 0)) (vel G 0) V = 0)

def AmbientPWSRayMaximizing (G : ℝ → G2Strict.Carrier) : Prop :=
  ∀ s ≥ 0, ∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ),
    G2Strict.spacetime.IsCausalCurve c a b →
    c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier → c b = G s →
    G2Strict.spacetime.properTime c a b ≤ G2Strict.spacetime.properTime G 0 s

/-- Every original future-complete unit normal must satisfy the curvature
condition; hence so must this actual maximal subclass. Initial expansion
is the actual tangent orthonormal shape trace, not a free parameter. -/
def FG51MaximalNormalNecessary : Prop :=
  ∀ (G : ℝ → G2Strict.Carrier) (D : Set ℝ) (e : Fin 3 → E4),
    ActualFutureUnitNormal G D →
    (∀ i, edot (G 0 : E4) (e i) = 0) →
    (∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) →
    FG51LineCriterion (G2Strict.spacetime.ricA G) (actualRadialMean (G 0) e)

/-- Original Remark3's ambient ray restriction, stated with the exact
finite PW causal length class used by the accepted production ray theorem.
No D(S) containment premise is added. -/
def FG51AmbientPWSRayNecessary : Prop :=
  ∀ (G : ℝ → G2Strict.Carrier) (D : Set ℝ) (e : Fin 3 → E4),
    ActualFutureUnitNormal G D → AmbientPWSRayMaximizing G →
    (∀ i, edot (G 0 : E4) (e i) = 0) →
    (∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) →
    FG51LineCriterion (G2Strict.spacetime.ricA G) (actualRadialMean (G 0) e)

theorem not_FG51MaximalNormalNecessary : ¬ FG51MaximalNormalNecessary := by
  intro hAll
  obtain ⟨G, D, hmax, _, _, hmem, hunit, _, hC, hNormal, hFrame, _, _, _, _, hFG, _, _⟩ :=
    same_actual_maximal_normal_literature_failures
  obtain ⟨e, ht, hon, htheta⟩ := hFrame
  have hData : ActualFutureUnitNormal G D :=
    ⟨hmax, hmem, fun t ht => ⟨(hunit t ht).1, (hunit t ht).2.1,
      hC t (hunit t ht).1⟩, hNormal⟩
  have h := hAll G D e hData ht hon
  rw [htheta] at h
  exact hFG h

theorem not_FG51AmbientPWSRayNecessary : ¬ FG51AmbientPWSRayNecessary := by
  intro hAll
  obtain ⟨G, D, hmax, _, _, hmem, hunit, hRay, hC, hNormal, hFrame, _, _, _, _, hFG, _, _⟩ :=
    same_actual_maximal_normal_literature_failures
  obtain ⟨e, ht, hon, htheta⟩ := hFrame
  have hData : ActualFutureUnitNormal G D :=
    ⟨hmax, hmem, fun t ht => ⟨(hunit t ht).1, (hunit t ht).2.1,
      hC t (hunit t ht).1⟩, hNormal⟩
  have h := hAll G D e hData hRay ht hon
  rw [htheta] at h
  exact hFG h

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
