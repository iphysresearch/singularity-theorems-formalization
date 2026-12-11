import SingularityLab.Geometry.C2TwoChartDefs
import SingularityLab.Geometry.C2Spacetime
import SingularityLab.Geometry.C2Example

/-!
# SG-19 control: actual cross-chart continuation in an explicit two-proper-chart strict `C²` atlas

On the input object `TwoChart.S` (fresh `Carrier`, atlas exactly `{eMinus, ePlus}`, smooth
transitions `id/P/Pinv`, chart metrics = actual SG-18 pullbacks of the SG-17 strict metric
`g = −dt² + (1+|t|³)² dx² + dy² + dz²`, time orientation = transported physical `e₀`):

* `control_atlas`: the atlas, chart selection, domains and actual transitions;
* `control_metric`: `eMinus` reads the strict metric itself (hence not `C³` at `0`), `ePlus` reads
  the actual `Pinv` pullback `−v⁰w⁰ + a(t)²(v¹−2tv⁰)(w¹−2tw⁰) + v²w² + v³w³`; time orientation
  `e₀` resp. `e₀ + 2t e₁` (unit), while a constant `e₀` would be spacelike in `ePlus` at `t = 1`;
* `control_curve`: `γ(s) = H⁻¹(s e₀)` is a space-time geodesic on all of `ℝ` (actual chart
  geodesic `s e₀` on `Iio 1` in `eMinus`, `s e₀ + s² e₁` on `Ioi (−1)` in `ePlus`, both through the
  general SG-18 iff), unit timelike (general norm conservation + one chart value), velocities related
  by the actual transition derivative, piecewise preferred-chart velocity, and neither chart
  contains `γ(ℝ)` (witnesses `γ 2`, `γ (−2)`);
* `control_maximal`: the general maximal extension and uniqueness identify every maximal solution
  with the data of `γ` at `0` with `γ` on `univ`;
* `control_chartBoundary` (negative control): the `eMinus` coordinate geodesic `s e₀` has maximal
  coordinate domain `Iio 1` (SG-17 uniqueness, time coordinate `= s`), while the space-time geodesic
  `γ` continues to all of `ℝ`: a chart boundary is not space-time incompleteness.

This is a control for the general theory only (not an HP premise package; no H/Old/New, no
completeness of other initial data).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### Atlas readings -/

theorem transition_mp_coe : ⇑(transition eMinus ePlus) = P := coe_trans_mp

theorem transition_pm_coe : ⇑(transition ePlus eMinus) = Pinv := coe_trans_pm

theorem transition_mp_source : (transition eMinus ePlus).source = {y | -1 < y 0 ∧ y 0 < 1} := by
  ext y
  simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    eMinus_target, ePlus_source, mem_inter_iff, mem_preimage, eMinus_symm_apply]
  exact and_comm

/-- **§5.1 atlas readings.** -/
theorem control_atlas :
    atlas E4 Carrier = {eMinus, ePlus} ∧
    (∀ p : Carrier, chartAt E4 p = if (H p) 0 < 0 then eMinus else ePlus) ∧
    eMinus.source = {p | (H p) 0 < 1} ∧ eMinus.target = {y | y 0 < 1} ∧
    ePlus.source = {p | -1 < (H p) 0} ∧ ePlus.target = {y | -1 < y 0} ∧
    (∀ p : Carrier, eMinus p = H p) ∧ (∀ p : Carrier, ePlus p = P (H p)) ∧
    (∀ y : E4, P y = y + (y 0 ^ 2) • StrictC2.ev 1) ∧
    (transition eMinus ePlus).source = {y | -1 < y 0 ∧ y 0 < 1} ∧
    (∀ y : E4, transition eMinus ePlus y = P y) ∧ (∀ y : E4, transition ePlus eMinus y = Pinv y) ∧
    (∀ y ∈ eMinus.target, transition eMinus eMinus y = y) ∧
    (∀ y ∈ ePlus.target, transition ePlus ePlus y = y) :=
  ⟨atlas_eq, chartAt_eq, eMinus_source, eMinus_target, ePlus_source, ePlus_target, eMinus_apply,
    ePlus_apply, fun _ => rfl, transition_mp_source, fun y => congrFun transition_mp_coe y,
    fun y => congrFun transition_pm_coe y, fun y _ => congrFun coe_trans_mm y,
    fun y _ => congrFun coe_trans_pp y⟩

/-! ### Metric readings -/

theorem metric_g (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) (y u v : E4) :
    (S.metric e he).g y u v =
      StrictC2.g (phys e y) (fderiv ℝ (phys e) y u) (fderiv ℝ (phys e) y v) := rfl

theorem metric_eMinus_g : (S.metric eMinus eMinus_mem).g = StrictC2.g := by
  funext y
  ext u v
  rw [metric_g, fderiv_phys_eMinus, phys_eMinus]
  rfl

theorem metric_ePlus_g (y u v : E4) :
    (S.metric ePlus ePlus_mem).g y u v =
      -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * ((u 1 - 2 * y 0 * u 0) * (v 1 - 2 * y 0 * v 0)) +
        u 2 * v 2 + u 3 * v 3 := by
  rw [metric_g, fderiv_phys_ePlus, phys_ePlus, StrictC2.g_apply, Pinv_zero, DPinv_apply,
    DPinv_apply]
  simp [StrictC2.ev]

theorem timeField_eq (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) :
    S.timeField e he = timeF e := rfl

/-- **§5.2 metric and time-orientation readings.** -/
theorem control_metric :
    (S.metric eMinus eMinus_mem).U = eMinus.target ∧ (S.metric ePlus ePlus_mem).U = ePlus.target ∧
    (∀ y ∈ eMinus.target, (S.metric eMinus eMinus_mem).g y = StrictC2.metric.g y) ∧
    (∀ y ∈ ePlus.target, ∀ u v : E4, (S.metric ePlus ePlus_mem).g y u v =
      -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * ((u 1 - 2 * y 0 * u 0) * (v 1 - 2 * y 0 * v 0)) +
        u 2 * v 2 + u 3 * v 3) ∧
    ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
    (∀ y ∈ eMinus.target, S.timeField eMinus eMinus_mem y = StrictC2.ev 0) ∧
    (∀ y ∈ ePlus.target,
      S.timeField ePlus ePlus_mem y = StrictC2.ev 0 + (2 * y 0) • StrictC2.ev 1) ∧
    (∀ y ∈ ePlus.target, (S.metric ePlus ePlus_mem).g y (S.timeField ePlus ePlus_mem y)
      (S.timeField ePlus ePlus_mem y) = -1) ∧
    0 < (S.metric ePlus ePlus_mem).g (StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) := by
  refine ⟨rfl, rfl, fun y _ => by rw [metric_eMinus_g]; rfl, fun y _ u v => metric_ePlus_g y u v,
    by rw [metric_eMinus_g]; exact StrictC2.not_contDiffAt_three_g,
    fun y _ => timeF_eMinus y, fun y _ => timeF_ePlus y, fun y _ => ?_, ?_⟩
  · rw [metric_g, timeField_eq, fderiv_phys_timeF ePlus_mem, g_e0_e0]
  · rw [metric_ePlus_g]
    simp [StrictC2.ev, StrictC2.a]
    norm_num

/-! ### The control curve -/

theorem H_gamma (s : ℝ) : H (gamma s) = s • StrictC2.ev 0 := H.apply_symm_apply _

theorem H_gamma_zero (s : ℝ) : (H (gamma s)) 0 = s := by
  rw [H_gamma]; simp [StrictC2.ev]

theorem eMinus_gamma : (fun s => eMinus (gamma s)) = StrictC2.gam := funext fun s => H_gamma s

/-- The `ePlus` reading `s e₀ + s² e₁`. -/
noncomputable def cPlus (s : ℝ) : E4 := s • StrictC2.ev 0 + (s ^ 2) • StrictC2.ev 1

theorem ePlus_gamma : (fun s => ePlus (gamma s)) = cPlus := by
  funext s
  rw [ePlus_apply, H_gamma, P]
  simp [cPlus, StrictC2.ev]

theorem cPlus_zero (s : ℝ) : (cPlus s) 0 = s := by simp [cPlus, StrictC2.ev]

theorem Pinv_cPlus (s : ℝ) : Pinv (cPlus s) = StrictC2.gam s := by
  rw [Pinv, cPlus_zero]; simp [cPlus, StrictC2.gam]

theorem hasDerivAt_cPlus (s : ℝ) :
    HasDerivAt cPlus (StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) s := by
  have h1 : HasDerivAt (fun r : ℝ => r • (StrictC2.ev 0 : E4)) ((1 : ℝ) • StrictC2.ev 0) s :=
    (hasDerivAt_id s).smul_const _
  have h2 := (hasDerivAt_pow 2 s).smul_const (StrictC2.ev 1 : E4)
  refine (h1.add h2).congr_deriv ?_
  simp

theorem contDiff_cPlus : ContDiff ℝ 2 cPlus :=
  (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)

theorem contDiff_gam : ContDiff ℝ 2 StrictC2.gam := contDiff_id.smul contDiff_const

theorem gam_isGeodesic (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (hIn : I.Nonempty) :
    StrictC2.metric.IsGeodesic StrictC2.gam I :=
  StrictC2.gam_isGeodesic_univ.mono hI hIc hIn (subset_univ I)

/-- **Actual `eMinus` chart geodesic** `s e₀` on `Iio 1` (general SG-18 iff). -/
theorem eMinus_geodesic : (S.metric eMinus eMinus_mem).IsGeodesic StrictC2.gam (Iio 1) := by
  have hn : (Iio (1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
  refine ((physChart eMinus eMinus_mem).isGeodesic_iff isOpen_Iio isPreconnected_Iio hn
    (fun s hs => ?_) contDiff_gam.contDiffOn).2 ?_
  · show (StrictC2.gam s) 0 < 1
    simpa [StrictC2.gam, StrictC2.ev] using hs
  · have : (fun s => (physChart eMinus eMinus_mem).φ (StrictC2.gam s)) = StrictC2.gam := by
      funext s; rw [physChart_φ, phys_eMinus]; rfl
    rw [this]
    exact gam_isGeodesic _ isOpen_Iio isPreconnected_Iio hn

/-- **Actual `ePlus` chart geodesic** `s e₀ + s² e₁` on `Ioi (−1)` (general SG-18 iff). -/
theorem ePlus_geodesic : (S.metric ePlus ePlus_mem).IsGeodesic cPlus (Ioi (-1)) := by
  have hn : (Ioi (-1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
  refine ((physChart ePlus ePlus_mem).isGeodesic_iff isOpen_Ioi isPreconnected_Ioi hn
    (fun s hs => ?_) contDiff_cPlus.contDiffOn).2 ?_
  · show -1 < (cPlus s) 0
    rw [cPlus_zero]; exact hs
  · have : (fun s => (physChart ePlus ePlus_mem).φ (cPlus s)) = StrictC2.gam := by
      funext s; rw [physChart_φ, phys_ePlus, Pinv_cPlus]
    rw [this]
    exact gam_isGeodesic _ isOpen_Ioi isPreconnected_Ioi hn

theorem gamma_mem_eMinus {s : ℝ} (hs : s < 1) : gamma s ∈ eMinus.source := by
  show (H (gamma s)) 0 < 1
  rw [H_gamma_zero]; exact hs

theorem gamma_mem_ePlus {s : ℝ} (hs : -1 < s) : gamma s ∈ ePlus.source := by
  show -1 < (H (gamma s)) 0
  rw [H_gamma_zero]; exact hs

theorem gamma_not_mem_eMinus {s : ℝ} (hs : 1 ≤ s) : gamma s ∉ eMinus.source := by
  show ¬ (H (gamma s)) 0 < 1
  rw [H_gamma_zero]; exact not_lt.2 hs

theorem gamma_not_mem_ePlus {s : ℝ} (hs : s ≤ -1) : gamma s ∉ ePlus.source := by
  show ¬ -1 < (H (gamma s)) 0
  rw [H_gamma_zero]; exact not_lt.2 hs

/-- **`γ` is a space-time geodesic on all of `ℝ`.** -/
theorem gamma_isSpacetimeGeodesic : S.IsSpacetimeGeodesic gamma univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ?_⟩
  by_cases ht : t < 1
  · refine ⟨eMinus, eMinus_mem, Iio 1, ht, subset_univ _, fun s hs => gamma_mem_eMinus hs, ?_⟩
    rw [eMinus_gamma]; exact eMinus_geodesic
  · refine ⟨ePlus, ePlus_mem, Ioi (-1), show -1 < t by linarith [not_lt.1 ht], subset_univ _,
      fun s hs => gamma_mem_ePlus hs, ?_⟩
    rw [ePlus_gamma]; exact ePlus_geodesic

theorem vel_gamma (s : ℝ) :
    vel (E := E4) gamma s =
      if s < 0 then StrictC2.ev 0 else StrictC2.ev 0 + (2 * s) • StrictC2.ev 1 := by
  simp only [vel, chartAt_eq, H_gamma_zero]
  by_cases hs : s < 0
  · simp only [if_pos hs]
    rw [eMinus_gamma, StrictC2.deriv_gam]
  · simp only [if_neg hs]
    rw [ePlus_gamma]; exact (hasDerivAt_cPlus s).deriv

theorem fderiv_transition_mp (y u : E4) :
    fderiv ℝ (transition eMinus ePlus) y u = DP y u := by
  rw [transition_mp_coe, (hasFDerivAt_P y).fderiv]

/-- **The metric velocity norm of `γ` is `−1` everywhere** (general conservation on `univ` and a
single `eMinus` chart value at `0`). -/
theorem gA_gamma (s : ℝ) : S.gA gamma (vel gamma) (vel gamma) s = -1 := by
  have hgeo := gamma_isSpacetimeGeodesic
  rw [hgeo.gA_vel_const S (mem_univ s) (mem_univ 0),
    S.gA_vel_chart (hgeo.curveDiffAt S (mem_univ 0)) eMinus_mem (gamma_mem_eMinus (by norm_num)),
    eMinus_gamma, StrictC2.deriv_gam, metric_eMinus_g, g_e0_e0]

/-- **§5.3 the actual cross-chart unit timelike geodesic.** -/
theorem control_curve :
    S.IsSpacetimeGeodesic gamma univ ∧
    (∀ s : ℝ, S.gA gamma (vel gamma) (vel gamma) s = -1) ∧
    (∀ s : ℝ, s < 1 → gamma s ∈ eMinus.source ∧ eMinus (gamma s) = s • StrictC2.ev 0) ∧
    (∀ s : ℝ, -1 < s → gamma s ∈ ePlus.source ∧
      ePlus (gamma s) = s • StrictC2.ev 0 + (s ^ 2) • StrictC2.ev 1) ∧
    (S.metric eMinus eMinus_mem).IsGeodesic (fun s => eMinus (gamma s)) (Iio 1) ∧
    (S.metric ePlus ePlus_mem).IsGeodesic (fun s => ePlus (gamma s)) (Ioi (-1)) ∧
    (∀ s : ℝ, s < 1 → HasDerivAt (fun r => eMinus (gamma r)) (StrictC2.ev 0) s) ∧
    (∀ s : ℝ, -1 < s →
      HasDerivAt (fun r => ePlus (gamma r)) (StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) s) ∧
    (∀ s ∈ Ioo (-1 : ℝ) 1, fderiv ℝ (transition eMinus ePlus) (eMinus (gamma s))
      (StrictC2.ev 0) = StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
    (∀ s : ℝ, vel (E := E4) gamma s =
      if s < 0 then StrictC2.ev 0 else StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
    gamma 2 ∉ eMinus.source ∧ gamma (-2) ∉ ePlus.source ∧
    ¬ (range gamma ⊆ eMinus.source) ∧ ¬ (range gamma ⊆ ePlus.source) := by
  refine ⟨gamma_isSpacetimeGeodesic, gA_gamma, fun s hs => ⟨gamma_mem_eMinus hs, H_gamma s⟩,
    fun s hs => ⟨gamma_mem_ePlus hs, congrFun ePlus_gamma s⟩, ?_, ?_, fun s _ => ?_,
    fun s _ => ?_, fun s _ => ?_, vel_gamma, gamma_not_mem_eMinus (by norm_num),
    gamma_not_mem_ePlus (by norm_num), fun h => gamma_not_mem_eMinus (s := 2) (by norm_num)
      (h (mem_range_self 2)),
    fun h => gamma_not_mem_ePlus (s := -2) (by norm_num) (h (mem_range_self (-2)))⟩
  · rw [eMinus_gamma]; exact eMinus_geodesic
  · rw [ePlus_gamma]; exact ePlus_geodesic
  · rw [eMinus_gamma]; exact StrictC2.hasDerivAt_gam s
  · rw [ePlus_gamma]; exact hasDerivAt_cPlus s
  · rw [fderiv_transition_mp, eMinus_apply, H_gamma, DP_apply]
    simp [StrictC2.ev]

/-! ### Maximality through the general theorems -/

theorem gamma_isMaximal : S.IsMaximalSpacetimeGeodesic gamma univ :=
  ⟨gamma_isSpacetimeGeodesic, fun _ _ _ _ _ => subset_univ _⟩

/-- Every maximal space-time geodesic with the data of `γ` at `0` is `γ` on `univ` (general
uniqueness + maximality). -/
theorem maximal_eq_gamma {γ' : ℝ → Carrier} {I' : Set ℝ} (h : S.IsMaximalSpacetimeGeodesic γ' I')
    (h0 : (0 : ℝ) ∈ I') (hx : γ' 0 = gamma 0) (hv : vel (E := E4) γ' 0 = vel gamma 0) :
    I' = univ ∧ EqOn γ' gamma univ := by
  have huniq := (h.1.eqOn S gamma_isSpacetimeGeodesic h0 (mem_univ 0) hx hv).1
  have hI' : univ ⊆ I' := h.2 gamma univ gamma_isSpacetimeGeodesic (subset_univ _)
    fun t ht => huniq ⟨ht, mem_univ t⟩
  have hI : I' = univ := Subset.antisymm (subset_univ _) hI'
  refine ⟨hI, fun t _ => huniq ⟨hI ▸ mem_univ t, mem_univ t⟩⟩

/-- **§5.3 maximal identification.** -/
theorem control_maximal :
    S.IsMaximalSpacetimeGeodesic gamma univ ∧
    (∀ (γ' : ℝ → Carrier) (I' : Set ℝ), S.IsMaximalSpacetimeGeodesic γ' I' → (0 : ℝ) ∈ I' →
      γ' 0 = gamma 0 → vel (E := E4) γ' 0 = vel gamma 0 → I' = univ ∧ EqOn γ' gamma univ) ∧
    ∃ (γm : ℝ → Carrier) (I : Set ℝ), (0 : ℝ) ∈ I ∧ γm 0 = gamma 0 ∧
      vel (E := E4) γm 0 = vel gamma 0 ∧ S.IsMaximalSpacetimeGeodesic γm I ∧
      (∀ (γ' : ℝ → Carrier) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → (0 : ℝ) ∈ J →
        γ' 0 = gamma 0 → vel (E := E4) γ' 0 = vel gamma 0 → J ⊆ I ∧ EqOn γ' γm J) ∧
      I = univ ∧ EqOn γm gamma univ := by
  refine ⟨gamma_isMaximal, fun γ' I' h h0 hx hv => maximal_eq_gamma h h0 hx hv, ?_⟩
  obtain ⟨γm, I, -, h0, hx, hv, hmax, hall⟩ :=
    S.exists_maximal_spacetimeGeodesic (gamma 0) (vel (E := E4) gamma 0) 0
  obtain ⟨hI, heq⟩ := maximal_eq_gamma hmax h0 hx hv
  exact ⟨γm, I, h0, hx, hv, hmax, hall, hI, heq⟩

/-! ### Negative control: a chart boundary is not space-time incompleteness -/

/-- In the `eMinus` coordinate metric, every coordinate geodesic extending `s e₀` from `Iio 1`
with the same parameter has its domain inside `Iio 1`. -/
theorem eMinus_coord_maximal (c : ℝ → E4) (J : Set ℝ)
    (hc : (S.metric eMinus eMinus_mem).IsGeodesic c J) (hJ : Iio 1 ⊆ J)
    (heq : EqOn c StrictC2.gam (Iio 1)) : J ⊆ Iio 1 := by
  -- lift to the strict metric on its whole domain (same `g`)
  have hlift : StrictC2.metric.IsGeodesic c J :=
    LorentzMetricC2.IsGeodesic.of_eqOn isOpen_univ
      (fun y _ => by rw [metric_eMinus_g]; rfl) hc (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  have h0 : (0 : ℝ) ∈ Iio (1 : ℝ) := by norm_num
  have hx : c 0 = 0 := by rw [heq h0]; simp [StrictC2.gam]
  have hv : deriv c 0 = StrictC2.ev 0 := by
    have hev : c =ᶠ[𝓝 0] StrictC2.gam := Filter.mem_of_superset (isOpen_Iio.mem_nhds h0) heq
    rw [hev.deriv_eq, StrictC2.deriv_gam]
  have hall := StrictC2.eqOn_gam c J hlift (hJ h0) hx hv
  intro s hs
  have hU := hc.mem_U s hs
  change (c s) 0 < 1 at hU
  rw [hall hs] at hU
  simpa [StrictC2.gam, StrictC2.ev] using hU

/-- **§5.4 negative control.** -/
theorem control_chartBoundary :
    (S.metric eMinus eMinus_mem).IsGeodesic StrictC2.gam (Iio 1) ∧
    (∀ (c : ℝ → E4) (J : Set ℝ), (S.metric eMinus eMinus_mem).IsGeodesic c J → Iio 1 ⊆ J →
      EqOn c StrictC2.gam (Iio 1) → J ⊆ Iio 1) ∧
    (∀ s : ℝ, s < 1 → eMinus (gamma s) = StrictC2.gam s) ∧
    S.IsSpacetimeGeodesic gamma univ ∧
    (∀ s : ℝ, 1 ≤ s → gamma s ∉ eMinus.source) :=
  ⟨eMinus_geodesic, eMinus_coord_maximal, fun s _ => congrFun eMinus_gamma s,
    gamma_isSpacetimeGeodesic, fun _ hs => gamma_not_mem_eMinus hs⟩

end TwoChart

end SingularityLab.Geometry
