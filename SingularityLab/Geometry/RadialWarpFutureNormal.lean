import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Geometry.C2StrongCausalBase

/-!
Actual future radial normal half-geodesic in the same gated spacetime.
The stored function is clamped outside the legal open geodesic domain.
No claim identifies that convenient domain with its actual maximal domain.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section

namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Metric Filter Topology ContinuousLinearMap
open Minkowski (E4)

attribute [local instance] gateCarrier_nonempty

private theorem positiveNormalRestricted_nonempty (ε : ℝ) :
    Nonempty (OpenMetric.Carrier (restrictedMetric (carrierSet ε)
      (isOpen_carrierSet ε) (carrierSet_subset_good ε))) := gateCarrier_nonempty ε
attribute [local instance] positiveNormalRestricted_nonempty

def normalEta : ℝ := height / 2
def positiveNormalDomain : Set ℝ := Ioi (-normalEta)
noncomputable def positiveNormalAngle : ℝ := angularClock collarWarp height
noncomputable def positiveNormalRaw (s : ℝ) : E4 :=
  nullCirclePoint s positiveNormalAngle
noncomputable def positiveNormalStored (s : ℝ) : E4 :=
  positiveNormalRaw (max s (-normalEta))

theorem normalEta_pos : 0 < normalEta := by norm_num [normalEta, height]
theorem normalEta_lt_height : normalEta < height := by norm_num [normalEta, height]
theorem positiveNormalDomain_zero : (0 : ℝ) ∈ positiveNormalDomain := by
  change -normalEta < 0
  linarith [normalEta_pos]

theorem positiveNormalRaw_cosmicTime (s : ℝ) :
    cosmicTime (positiveNormalRaw s) = s :=
  nullCirclePoint_cosmicTime _ _

theorem positiveNormalRaw_radiusSquare (s : ℝ) :
    radiusSquare (positiveNormalRaw s) = Real.exp s ^ 2 :=
  nullCirclePoint_radiusSquare _ _

theorem positiveNormalRaw_mem_domain (s : ℝ) :
    positiveNormalRaw s ∈ RadialWarp.domain :=
  nullCirclePoint_mem_domain _ _

theorem positiveNormalRaw_hasDerivAt (s : ℝ) :
    HasDerivAt positiveNormalRaw (positiveNormalRaw s) s := by
  change HasDerivAt (fun t => Real.exp t • nullUnitPoint positiveNormalAngle)
    (Real.exp s • nullUnitPoint positiveNormalAngle) s
  simpa only [one_smul] using
    (Real.hasDerivAt_exp s).smul_const (nullUnitPoint positiveNormalAngle)

theorem positiveNormalRaw_continuous : Continuous positiveNormalRaw :=
  continuous_iff_continuousAt.mpr fun s => (positiveNormalRaw_hasDerivAt s).continuousAt

theorem positiveNormalStored_continuous : Continuous positiveNormalStored :=
  positiveNormalRaw_continuous.comp (continuous_id.max continuous_const)

theorem positiveNormalStored_eq {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    positiveNormalStored s = positiveNormalRaw s := by
  unfold positiveNormalStored
  rw [max_eq_left (le_of_lt hs)]

theorem positiveNormalStored_eq_on :
    EqOn positiveNormalStored positiveNormalRaw positiveNormalDomain :=
  fun _ hs => positiveNormalStored_eq hs

theorem positiveNormalStored_germ {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    positiveNormalStored =ᶠ[𝓝 s] positiveNormalRaw :=
  Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs) positiveNormalStored_eq_on

theorem positiveNormalStored_zero :
    positiveNormalStored 0 = nullUnitPoint positiveNormalAngle := by
  rw [positiveNormalStored_eq positiveNormalDomain_zero]
  simp [positiveNormalRaw, nullCirclePoint]

theorem positiveNormalStored_mem_domain {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    positiveNormalStored s ∈ domain ε := by
  have hg : positiveNormalStored s ∈ good :=
    axis_mem_good _ _
  refine ⟨hg, ?_, ?_⟩
  · by_cases ht : cosmicTime (positiveNormalStored s) = height
    · right
      have hc : max s (-normalEta) = height := by
        simpa only [positiveNormalStored, positiveNormalRaw_cosmicTime] using ht
      have heq : positiveNormalStored s = pointPlus := by
        unfold positiveNormalStored
        rw [hc]
        rfl
      rw [heq]
      exact mem_ball_self hε
    · exact Or.inl ht
  · left
    intro ht
    have hc : max s (-normalEta) = -height := by
      simpa only [positiveNormalStored, positiveNormalRaw_cosmicTime] using ht
    have hm : -normalEta ≤ max s (-normalEta) := le_max_right _ _
    rw [hc] at hm
    linarith [normalEta_lt_height]

/-- The new normal begins at a different point of the SAME full S3.
The union with that sphere discharges the exact anchor-component issue. -/
theorem positiveNormalStored_mem_carrierSet {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    positiveNormalStored s ∈ carrierSet ε := by
  have hSphere : positiveNormalStored 0 ∈ unitSliceCoords := by
    rw [positiveNormalStored_zero]
    exact radiusSquare_nullUnitPoint _
  have hr : IsPreconnected (range positiveNormalStored) := by
    simpa only [image_univ] using
      isPreconnected_univ.image positiveNormalStored positiveNormalStored_continuous.continuousOn
  have hpre : IsPreconnected (unitSliceCoords ∪ range positiveNormalStored) :=
    IsPreconnected.union (positiveNormalStored 0) hSphere (mem_range_self 0)
      isPreconnected_slice hr
  have hsub : unitSliceCoords ∪ range positiveNormalStored ⊆ domain ε := by
    apply union_subset (slice_subset_domain ε)
    rintro _ ⟨t, rfl⟩
    exact positiveNormalStored_mem_domain hε t
  exact hpre.subset_connectedComponentIn
    (Or.inl anchor_mem_slice) hsub (Or.inr (mem_range_self s))

noncomputable def positiveNormalHalf (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    GateCarrier ε :=
  ⟨positiveNormalStored s, positiveNormalStored_mem_carrierSet hε s⟩

theorem positiveNormalHalf_val (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    (positiveNormalHalf ε hε s : E4) = positiveNormalStored s := rfl

/-- All-angle metric contact, not a symmetry assumption about the full metric. -/
theorem positiveNormalRaw_firstJet (s : ℝ) :
    ControlledTube.metric.g (positiveNormalRaw s) = collarMetric.g (positiveNormalRaw s) ∧
      fderiv ℝ ControlledTube.metric.g (positiveNormalRaw s) =
        fderiv ℝ collarMetric.g (positiveNormalRaw s) :=
  Tube.metric_axis_firstJet collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
    s positiveNormalAngle

theorem positiveNormalRaw_geodesic :
    ControlledTube.metric.IsGeodesic positiveNormalRaw univ := by
  let y : RadialWarp.Carrier := ⟨nullUnitPoint positiveNormalAngle, by
    change 0 < radiusSquare (nullUnitPoint positiveNormalAngle)
    rw [radiusSquare_nullUnitPoint]
    norm_num⟩
  have hbase : collarMetric.IsGeodesic positiveNormalRaw univ := by
    change (RadialWarp.metric collarWarp collarWarp_contDiff collarWarp_pos).IsGeodesic
      (fun t => Real.exp t • nullUnitPoint positiveNormalAngle) univ
    exact isGeodesic_radialCurveCoords collarWarp collarWarp_contDiff collarWarp_pos y
  exact hbase.of_firstJet
    (fun s _ => positiveNormalRaw_mem_domain s)
    (fun s _ => (positiveNormalRaw_firstJet s).1)
    (fun s _ => (positiveNormalRaw_firstJet s).2)

theorem positiveNormalStored_geodesic :
    ControlledTube.metric.IsGeodesic positiveNormalStored positiveNormalDomain := by
  have hraw := positiveNormalRaw_geodesic.mono isOpen_Ioi isPreconnected_Ioi
    ⟨0, positiveNormalDomain_zero⟩ (subset_univ _)
  exact hraw.congr positiveNormalStored_eq_on.symm

theorem positiveNormalStored_restricted_geodesic (ε : ℝ) (hε : 0 < ε) :
    (gateMetric ε).IsGeodesic positiveNormalStored positiveNormalDomain := by
  apply (LorentzMetric.restrictDomain_isGeodesic_iff ControlledTube.metric
    (carrierSet ε) (isOpen_carrierSet ε)
    (fun _ hx => (carrierSet_subset_good ε hx).1)).mpr
  exact ⟨positiveNormalStored_geodesic,
    fun s _ => positiveNormalStored_mem_carrierSet hε s⟩

theorem positiveNormalHalf_geodesic (ε : ℝ) (hε : 0 < ε) :
    (gateSpacetime ε).IsSpacetimeGeodesic
      (positiveNormalHalf ε hε) positiveNormalDomain := by
  exact (OpenMetric.spacetime_geodesic_iff
    (restrictedMetric (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε))
    timeVector (restrictedMetric_time_cont _ _ _)
    (fun _ hz => restrictedMetric_time_timelike _ _ _ hz)).mpr
      (positiveNormalStored_restricted_geodesic ε hε)

theorem positiveNormalHalf_vel (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    vel (E := E4) (positiveNormalHalf ε hε) s = positiveNormalRaw s := by
  change deriv positiveNormalStored s = positiveNormalRaw s
  exact ((positiveNormalRaw_hasDerivAt s).congr_of_eventuallyEq
    (positiveNormalStored_germ hs)).deriv

theorem positiveNormalHalf_unit (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    (gateSpacetime ε).gA (positiveNormalHalf ε hε)
      (vel (E := E4) (positiveNormalHalf ε hε))
      (vel (E := E4) (positiveNormalHalf ε hε)) s = -1 := by
  change ControlledTube.metric.g (positiveNormalStored s)
    (vel (E := E4) (positiveNormalHalf ε hε) s)
    (vel (E := E4) (positiveNormalHalf ε hε) s) = -1
  rw [positiveNormalHalf_vel ε hε hs, positiveNormalStored_eq hs,
    (positiveNormalRaw_firstJet s).1]
  exact g_time_time collarWarp _ (positiveNormalRaw_mem_domain s)

theorem positiveNormalHalf_future (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    (gateSpacetime ε).IsFutureVec (positiveNormalHalf ε hε s)
      (vel (E := E4) (positiveNormalHalf ε hε) s) := by
  change ControlledTube.metric.g (positiveNormalStored s)
    (timeVector (positiveNormalStored s))
    (vel (E := E4) (positiveNormalHalf ε hε) s) < 0
  rw [positiveNormalHalf_vel ε hε hs, positiveNormalStored_eq hs,
    (positiveNormalRaw_firstJet s).1]
  have h := g_time_time collarWarp _ (positiveNormalRaw_mem_domain s)
  change g collarWarp (positiveNormalRaw s) (positiveNormalRaw s) (positiveNormalRaw s) = -1 at h
  change g collarWarp (positiveNormalRaw s) (positiveNormalRaw s) (positiveNormalRaw s) < 0
  rw [h]
  norm_num

theorem positiveNormalHalf_tCone (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    (gateSpacetime ε).TCone (positiveNormalHalf ε hε s)
      (vel (E := E4) (positiveNormalHalf ε hε) s) := by
  refine ⟨?_, positiveNormalHalf_future ε hε hs⟩
  change (gateSpacetime ε).gA (positiveNormalHalf ε hε)
    (vel (E := E4) (positiveNormalHalf ε hε))
    (vel (E := E4) (positiveNormalHalf ε hε)) s < 0
  rw [positiveNormalHalf_unit ε hε hs]
  norm_num

theorem positiveNormalHalf_initial_mem (ε : ℝ) (hε : 0 < ε) :
    positiveNormalHalf ε hε 0 ∈ (gateEmbeddedUnitSlice ε).carrier := by
  change radiusSquare (positiveNormalStored 0) = 1
  rw [positiveNormalStored_zero]
  exact radiusSquare_nullUnitPoint _

theorem positiveNormalHalf_initial_normal (ε : ℝ) (hε : 0 < ε)
    (V : E4) (hV : edot (positiveNormalHalf ε hε 0 : E4) V = 0) :
    ((gateSpacetime ε).met (positiveNormalHalf ε hε 0)).g
      (chartAt E4 (positiveNormalHalf ε hε 0) (positiveNormalHalf ε hε 0))
      (vel (E := E4) (positiveNormalHalf ε hε) 0) V = 0 := by
  have hz : radiusSquare (positiveNormalStored 0) = 1 :=
    positiveNormalHalf_initial_mem ε hε
  let x : OpenMetric.Carrier ControlledTube.metric :=
    ⟨positiveNormalStored 0, (carrierSet_subset_good ε
      (positiveNormalStored_mem_carrierSet hε 0)).1⟩
  have hg := metric_unitSlice_germ (x := x) hz
  change ControlledTube.metric.g (positiveNormalStored 0)
    (vel (E := E4) (positiveNormalHalf ε hε) 0) V = 0
  rw [positiveNormalHalf_vel ε hε positiveNormalDomain_zero,
    ← positiveNormalStored_eq positiveNormalDomain_zero, hg.self_of_nhds]
  have hr := g_radial_left collarWarp (positiveNormalStored 0) x.property V
  change g collarWarp (positiveNormalStored 0) (positiveNormalStored 0) V =
    -(edot (positiveNormalStored 0) V / radiusSquare (positiveNormalStored 0)) at hr
  change g collarWarp (positiveNormalStored 0) (positiveNormalStored 0) V = 0
  change edot (positiveNormalStored 0) V = 0 at hV
  rw [hr, hV]
  simp

/-- Full same-embedded-carrier normality. This consumes an actual chart of
gateEmbeddedUnitSlice, rather than exposing only a coordinate kernel condition.
The exact carrier image proves the sphere equation on a true neighborhood. -/
theorem positiveNormalHalf_initial_normal_chart (ε : ℝ) (hε : 0 < ε)
    {σ : (Fin 3 → ℝ) → GateCarrier ε} {u₀ : Fin 3 → ℝ}
    (C : C2EmbeddedCarrierChart (gateEmbeddedUnitSlice ε).carrier σ u₀)
    (hσ : ContDiffAt ℝ 2 (fun u => (σ u : E4)) u₀)
    (hbase : σ u₀ = positiveNormalHalf ε hε 0) (w : Fin 3 → ℝ) :
    SG32Spec.gBase (gateSpacetime ε).toC2 σ u₀
      (vel (E := E4) (positiveNormalHalf ε hε) 0)
      (SG32Spec.surfTan σ u₀ w) = 0 := by
  let φ : (Fin 3 → ℝ) → E4 := fun u => (σ u : E4)
  have hSphere : (fun u => radiusSquare (φ u)) =ᶠ[𝓝 u₀] fun _ => (1 : ℝ) := by
    filter_upwards [C.parameterOpen.mem_nhds C.base_mem] with u hu
    have hmem : σ u ∈ σ '' C.parameterDomain := ⟨u, hu, rfl⟩
    rw [C.image_eq] at hmem
    exact hmem.1
  have hdφ : DifferentiableAt ℝ φ u₀ := hσ.differentiableAt (by norm_num)
  have hdR : DifferentiableAt ℝ radiusSquare (φ u₀) :=
    radiusSquare_contDiff.differentiable (by simp) _
  have hc : fderiv ℝ (fun u => radiusSquare (φ u)) u₀ =
      (fderiv ℝ radiusSquare (φ u₀)).comp (fderiv ℝ φ u₀) :=
    fderiv_comp u₀ hdR hdφ
  have hz : fderiv ℝ (fun u => radiusSquare (φ u)) u₀ = 0 := by
    rw [hSphere.fderiv_eq]
    simp
  have hT := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w) hz
  rw [hc, ContinuousLinearMap.comp_apply, fderiv_radiusSquare] at hT
  have hperp : edot (φ u₀) (fderiv ℝ φ u₀ w) = 0 := by
    change 2 * edot (φ u₀) (fderiv ℝ φ u₀ w) = 0 at hT
    linarith
  have hread : SG32Spec.surfRead (E := E4) σ u₀ = φ := by
    funext u
    exact OpenMetric.chartAt_apply _ _ _
  unfold SG32Spec.gBase SG32Spec.surfTan
  rw [hread]
  change ControlledTube.metric.g (φ u₀)
    (vel (E := E4) (positiveNormalHalf ε hε) 0) (fderiv ℝ φ u₀ w) = 0
  have hp : φ u₀ = (positiveNormalHalf ε hε 0 : E4) :=
    congrArg Subtype.val hbase
  rw [hp]
  exact positiveNormalHalf_initial_normal ε hε _
    (by simpa only [hp] using hperp)

/-- Same actual metric Ricci on the same normal; no independently assigned density. -/
theorem positiveNormalHalf_ricci (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    (gateSpacetime ε).ricA (positiveNormalHalf ε hε) s =
      -3 * acceleration collarWarp (positiveNormalRaw s) +
        ((Q s).trace + (L s).trace) / 2 := by
  change ControlledTube.metric.ricci (positiveNormalStored s)
    (vel (E := E4) (positiveNormalHalf ε hε) s)
    (vel (E := E4) (positiveNormalHalf ε hε) s) = _
  rw [positiveNormalHalf_vel ε hε hs, positiveNormalStored_eq hs]
  have hd := Tube.metric_ricci_all collarWarp_contDiff collarWarp_pos
    Q_contDiff L_contDiff s positiveNormalAngle (positiveNormalRaw s)
  have hp : doubleNullPlus collarWarp (positiveNormalRaw s) (positiveNormalRaw s) =
      (Real.sqrt 2)⁻¹ := by
    unfold positiveNormalRaw
    simpa only [nullCircleVector, one_smul, zero_smul, add_zero,
      mul_zero, zero_mul, mul_one] using
      doubleNullPlus_nullCircleVector collarWarp s positiveNormalAngle 1 0
  have hm : doubleNullMinus collarWarp (positiveNormalRaw s) (positiveNormalRaw s) =
      (Real.sqrt 2)⁻¹ := by
    unfold positiveNormalRaw
    simpa only [nullCircleVector, one_smul, zero_smul, add_zero,
      mul_zero, zero_mul, sub_zero, mul_one] using
      doubleNullMinus_nullCircleVector collarWarp s positiveNormalAngle 1 0
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change ControlledTube.metric.ricci (positiveNormalRaw s) (positiveNormalRaw s) (positiveNormalRaw s) -
      (RadialWarp.metric collarWarp collarWarp_contDiff collarWarp_pos).ricci
        (positiveNormalRaw s) (positiveNormalRaw s) (positiveNormalRaw s) =
      (Q s).trace * (doubleNullPlus collarWarp (positiveNormalRaw s) (positiveNormalRaw s)) ^ 2 +
      (L s).trace * (doubleNullMinus collarWarp (positiveNormalRaw s) (positiveNormalRaw s)) ^ 2 at hd
  rw [hp, hm, hsq,
    ricci_radial_radial collarWarp_contDiff collarWarp_pos
      (positiveNormalRaw_mem_domain s)] at hd
  linarith

theorem positiveNormalHalf_ricci_zero (ε : ℝ) (hε : 0 < ε) :
    (gateSpacetime ε).ricA (positiveNormalHalf ε hε) 0 = -12 := by
  rw [positiveNormalHalf_ricci ε hε positiveNormalDomain_zero]
  simp [acceleration, warpSecond, warpValue, positiveNormalRaw_cosmicTime,
    collarWarp_second_zero, collarWarp_zero, Q, L, ControlProfile.qControl,
    ControlProfile.lControl, ControlProfile.blend_zero (t := 0) (by norm_num)] <;> norm_num

theorem positiveNormalHalf_ricci_neg (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    (gateSpacetime ε).ricA (positiveNormalHalf ε hε) s < 0 := by
  have hg : positiveNormalStored s ∈ good :=
    carrierSet_subset_good ε (positiveNormalStored_mem_carrierSet hε s)
  have hu := positiveNormalHalf_unit ε hε hs
  change ControlledTube.metric.g (positiveNormalStored s)
    (vel (E := E4) (positiveNormalHalf ε hε) s)
    (vel (E := E4) (positiveNormalHalf ε hε) s) = -1 at hu
  have hv : vel (E := E4) (positiveNormalHalf ε hε) s ≠ 0 := by
    intro h0
    rw [h0] at hu
    simpa using hu
  exact hg.2 _ hv (by linarith)

/-- The output retains the actual maximal affine domain. It proves only
that the legal halfline lies in it, and never assumes or concludes D=R. -/
theorem positiveNormalHalf_actual_maximal (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : ℝ → GateCarrier ε) (D : Set ℝ),
      (gateSpacetime ε).toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧
      EqOn (positiveNormalHalf ε hε) G positiveNormalDomain ∧
      (∀ s : ℝ, 0 ≤ s → s ∈ D) ∧
      (∀ s ∈ D, (gateSpacetime ε).toC2.C2ConeAt
        (G s) (vel (E := E4) G s)) := by
  let S := (gateSpacetime ε).toC2
  let p := positiveNormalHalf ε hε 0
  let v := vel (E := E4) (positiveNormalHalf ε hε) 0
  let G := S.maxGeo p v 0
  let D := S.maxDom p v 0
  obtain ⟨h0, hp, hv, hmax, _⟩ := S.maxGeo_spec p v 0
  have hhalf : S.IsSpacetimeGeodesic (positiveNormalHalf ε hε) positiveNormalDomain :=
    ((gateSpacetime ε).toC2_isSpacetimeGeodesic_iff _ _).mpr
      (positiveNormalHalf_geodesic ε hε)
  obtain ⟨hsub, heq⟩ := hmax.extend hhalf positiveNormalDomain_zero h0 hp.symm hv.symm
  have hn : (S.met p).g (chartAt E4 p p) v v = -1 :=
    positiveNormalHalf_unit ε hε positiveNormalDomain_zero
  have hf : S.IsFutureVecC2 p v :=
    positiveNormalHalf_future ε hε positiveNormalDomain_zero
  have hvne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hn
    simpa using hn
  have hc0 : S.C2ConeAt (G 0) (vel (E := E4) G 0) := by
    change S.C2ConeAt (S.maxGeo p v 0 0) (vel (E := E4) (S.maxGeo p v 0) 0)
    rw [hp, hv]
    exact ⟨hvne, by linarith, hf⟩
  refine ⟨G, D, hmax, hsub, heq, ?_, ?_⟩
  · intro s hs
    apply hsub
    change -normalEta < s
    linarith [normalEta_pos]
  · exact hmax.1.future_causal_of_initial h0 hc0.1 hc0.2.1 hc0.2.2

/-- No new choice of metric, radius or initial carrier: this wrapper uses
the existing fixed G2Strict definitions. -/
theorem g2_positiveNormalHalf_actual_maximal :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧
      EqOn (positiveNormalHalf G2Strict.radius G2Strict.radius_pos) G positiveNormalDomain ∧
      (∀ s : ℝ, 0 ≤ s → s ∈ D) ∧
      (∀ s ∈ D, G2Strict.spacetime.toC2.C2ConeAt
        (G s) (vel (E := E4) G s)) :=
  positiveNormalHalf_actual_maximal G2Strict.radius G2Strict.radius_pos

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
