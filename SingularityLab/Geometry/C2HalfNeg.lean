import SingularityLab.Geometry.C2CompactJacobi
import SingularityLab.Geometry.C2HalfDefs

/-!
# SG-22 F: no common whole-`ℝ` strip in the actual flat open half-space (§7.2)

For `SH` (`C2HalfDefs`): the single chart has target the true half-space `U`, metric `η`, actual
`Γ = 0` (constant metric, `fderiv` of a constant), time field `e₀`; `gammaH t = t e₀` is an actual
unit-timelike space-time geodesic on `ℝ`.  Any actual space-time geodesic `σ` on a parameter set
`K ∋ 0` with `σ 0 = gammaH 0` and velocity `e₀ + s e₁` has, **from its own geodesic equation**
(`Γ = 0`, derivative constant on the open connected `K`), coordinates `t (e₀ + s e₁)` on all of
`K` — no out-of-domain straight line is ever used as an `X`-valued solution — hence `s t < 1`
on `K`; so for `s ≠ 0` it cannot be defined on all of `ℝ`, and no `δ > 0` and family `F` have all
slices `|s| < δ` actual whole-`ℝ` geodesics with these data (no joint regularity assumed).  The
general compact-segment family still exists on every `[a,b] ∋ 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)

/-- The actual constructed Christoffel map of `η` vanishes. -/
theorem flat_Γ (e : OpenPartialHomeomorph HX E4) : (flat e).Γ = fun _ => 0 := by
  funext x
  show (compL ℝ E4 (E4 →L[ℝ] ℝ) E4 (Minkowski.eta).inverse ∘L
    koszulL (fderiv ℝ (fun _ : E4 => Minkowski.eta) x)) = 0
  rw [fderiv_const_apply, map_zero, ContinuousLinearMap.comp_zero]

theorem met_g (x : HX) (y : E4) : (SH.met x).g y = Minkowski.eta := rfl

theorem met_Γ (x : HX) : (SH.met x).Γ = fun _ => 0 := flat_Γ _

theorem gammaH_chart (t : ℝ) : chart (gammaH t) = t • e0 := rfl

theorem gammaH_isGeodesic :
    (SH.metric chart chart_mem).IsGeodesic (fun t => chart (gammaH t)) univ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => chart (gammaH t)) e0 t := fun t => by
    simp only [gammaH_chart]
    simpa using (hasDerivAt_id t).smul_const e0
  have hdd : deriv (fun t => chart (gammaH t)) = fun _ => e0 := funext fun t => (hd t).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · show chart (gammaH t) ∈ chart.target
    rw [chart_target, gammaH_chart, mem_U]
    simp [StrictC2.ev]
  · rw [hdd]; exact hd t
  · rw [hdd]
    show HasDerivAt (fun _ => e0) (-((flat chart).Γ _ e0 e0)) t
    rw [flat_Γ]
    simpa using hasDerivAt_const t e0

theorem gammaH_isSpacetimeGeodesic : SH.IsSpacetimeGeodesic gammaH univ :=
  ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ⟨chart, chart_mem, univ,
    mem_univ t, subset_rfl, fun s _ => by rw [chart_source]; exact mem_univ _,
    gammaH_isGeodesic⟩⟩

theorem vel_gammaH (t : ℝ) : vel (E := E4) gammaH t = e0 := by
  show deriv (fun s => chart (gammaH s)) t = e0
  simp only [gammaH_chart]
  simpa using ((hasDerivAt_id t).smul_const e0).deriv

/-- **Coordinates of any actual geodesic from `gammaH 0` with velocity `e₀ + s e₁`**, from its own
geodesic equation on its whole (open, connected) domain. -/
theorem chart_of_geodesic {s : ℝ} {σ : ℝ → HX} {K : Set ℝ} (hσ : SH.IsSpacetimeGeodesic σ K)
    (h0 : (0 : ℝ) ∈ K) (hσ0 : σ 0 = gammaH 0)
    (hv : vel (E := E4) σ 0 = e0 + s • e1) :
    ∀ t ∈ K, chart (σ t) = t • (e0 + s • e1) ∧ s * t < 1 := by
  have hg : (SH.metric chart chart_mem).IsGeodesic (fun t => chart (σ t)) K :=
    hσ.chart SH chart_mem hσ.1 hσ.2.1 hσ.2.2.1 subset_rfl fun r _ => by
      rw [chart_source]; exact mem_univ _
  set c := fun t => chart (σ t) with hc_def
  have hdd : ∀ t ∈ K, HasDerivAt (deriv c) 0 t := fun t ht => by
    have h := hg.hasDerivAt_deriv t ht
    have hz : (SH.metric chart chart_mem).Γ (c t) (deriv c t) (deriv c t) = 0 := by
      rw [show (SH.metric chart chart_mem).Γ = fun _ => 0 from flat_Γ chart]
      rfl
    rwa [hz, neg_zero] at h

  have hconst : ∀ t ∈ K, deriv c t = deriv c 0 := fun t ht =>
    hσ.1.is_const_of_deriv_eq_zero hσ.2.1
      (fun r hr => (hdd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hdd r hr).deriv) ht h0
  have hv0 : deriv c 0 = e0 + s • e1 := hv
  set g := fun t => c t - t • (e0 + s • e1) with hg_def
  have hgd : ∀ t ∈ K, HasDerivAt g 0 t := fun t ht => by
    have h1 := hg.hasDerivAt t ht
    rw [hconst t ht, hv0] at h1
    exact (h1.sub ((hasDerivAt_id t).smul_const (e0 + s • e1))).congr_deriv (by simp)

  have hgc : ∀ t ∈ K, g t = g 0 := fun t ht =>
    hσ.1.is_const_of_deriv_eq_zero hσ.2.1
      (fun r hr => (hgd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hgd r hr).deriv) ht h0
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hc_def, hσ0, gammaH_chart, zero_smul, sub_zero]
  intro t ht
  have hct : chart (σ t) = t • (e0 + s • e1) := by
    have := hgc t ht
    rw [hg0, hg_def] at this
    exact sub_eq_zero.1 this
  refine ⟨hct, ?_⟩
  have hU := coord_mem (σ t)
  rw [← chart_apply, hct, mem_U] at hU
  have : (t • (e0 + s • e1)) 1 = s * t := by simp [StrictC2.ev]; ring
  linarith

/-- **§7.2 negative control.** -/
theorem negative_halfspace : SG22Spec.NegativeHalfspace := by
  have hnoR : ∀ s : ℝ, s ≠ 0 → ¬ ∃ σ : ℝ → HX, SH.IsSpacetimeGeodesic σ univ ∧
      σ 0 = gammaH 0 ∧ vel (E := E4) σ 0 = e0 + s • e1 := by
    rintro s hs ⟨σ, hσ, h0, hv⟩
    have h := (chart_of_geodesic hσ (mem_univ 0) h0 hv (1 / s) (mem_univ _)).2
    rw [mul_one_div_cancel hs] at h
    exact lt_irrefl _ h
  refine ⟨fun e he => ?_, fun h => ?_, gammaH_isSpacetimeGeodesic, fun t => ?_, fun s hs => ?_,
    fun s σ K hσ h0 hσ0 hv t ht => chart_of_geodesic hσ h0 hσ0 hv t ht, hnoR, ?_, ?_⟩
  · obtain rfl := mem_atlas_iff.1 he
    exact ⟨rfl, chart_source, chart_target, rfl, flat_Γ chart, rfl⟩
  · have : e1 ∈ HalfSpace.U := h ▸ mem_univ _
    rw [mem_U] at this
    simp [StrictC2.ev] at this
  · show Minkowski.eta (vel gammaH t) (vel gammaH t) = -1
    rw [vel_gammaH, eta_e0]
  · rw [Minkowski.eta_apply]
    simp [StrictC2.ev]
    have := abs_lt.1 hs
    nlinarith
  · rintro ⟨δ, hδ, F, hF⟩
    have hs : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2, h3⟩ := hF (δ / 2) hs
    exact hnoR (δ / 2) (by positivity) ⟨F (δ / 2), h1, h2, h3⟩
  · intro a b ha hb
    obtain ⟨L, R, V, C, hF, -⟩ := LorentzSpacetimeC2.compact_segment SH gammaH univ a b 0
      gammaH_isSpacetimeGeodesic (ha.trans hb) (subset_univ _) ⟨ha, hb⟩
    exact ⟨L, R, V, C, hF⟩

end HalfSpace

end SingularityLab.Geometry
