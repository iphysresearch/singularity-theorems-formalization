import SingularityLab.Geometry.C2ExpRadial
import SingularityLab.Geometry.SG26CtlSpec
import SingularityLab.Geometry.C2HalfNeg

/-!
# SG-26 M4a: actual flat half-space controls (§7.1)

`SH` (single chart, target `U = {x₁ < 1}`, metric `η`, actual `Γ = 0`):

* `chart_affine`: every actual space-time geodesic on an open connected parameter set `K ∋ 0` has
  affine chart reading `x + t v` there (its own geodesic equation; no out-of-domain line is used
  as an `X`-valued solution).
* `line_isSpacetimeGeodesic`: a coordinate line staying in `U` on an open interval is an actual
  space-time geodesic there.
* `controlHalfExp`: such lines are the actual `expCurve` readings, `expRead x v = x + v`; the
  general main root at `chart.symm 0` (`x₀ = 0`) is called, and on its balls `expRead = x + v`,
  `D_v expRead = id`, the Gauss identity reads back `η`, and the log is `Φ x y = y − x` (read back
  through the actual log identity, not a hand-written inverse).
* `negativeHalfExpDomain`: for `(0, e₁)` every legal time has reading `t e₁` with `t < 1`, so
  `1 ∉ domC`, and the total `expRead` value is not the flat-line value `e₁`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold

/-- Affine chart reading of every actual `SH` geodesic. -/
theorem chart_affine {σ : ℝ → HX} {K : Set ℝ} (hσ : SH.IsSpacetimeGeodesic σ K)
    (h0 : (0 : ℝ) ∈ K) :
    ∀ t ∈ K, chart (σ t) = chart (σ 0) + t • deriv (fun s => chart (σ s)) 0 := by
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
  set g := fun t => c t - t • deriv c 0 with hg_def
  have hgd : ∀ t ∈ K, HasDerivAt g 0 t := fun t ht => by
    have h1 := hg.hasDerivAt t ht
    rw [hconst t ht] at h1
    exact (h1.sub ((hasDerivAt_id t).smul_const (deriv c 0))).congr_deriv (by simp)
  have hgc : ∀ t ∈ K, g t = g 0 := fun t ht =>
    hσ.1.is_const_of_deriv_eq_zero hσ.2.1
      (fun r hr => (hgd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hgd r hr).deriv) ht h0
  intro t ht
  have h := hgc t ht
  simp only [hg_def, zero_smul, sub_zero] at h
  show c t = c 0 + t • deriv c 0
  rw [← h, sub_add_cancel]


/-- A coordinate line staying in `U` on an open interval is an actual space-time geodesic. -/
theorem line_isSpacetimeGeodesic {x v : StrictC2.E4} {a b : ℝ}
    (hl : ∀ t ∈ Ioo a b, x + t • v ∈ HalfSpace.U) (ha : a < 0) (hb : 0 < b) :
    SH.IsSpacetimeGeodesic (fun t => chart.symm (x + t • v)) (Ioo a b) := by
  have hcs : ∀ s ∈ Ioo a b, chart (chart.symm (x + s • v)) = x + s • v := fun s hs =>
    chart.right_inv (by rw [chart_target]; exact hl s hs)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun s => chart (chart.symm (x + s • v))) v s :=
    fun s hs => (hline s).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => hcs r hr)
  have hdd : ∀ s ∈ Ioo a b, deriv (fun s => chart (chart.symm (x + s • v))) =ᶠ[𝓝 s]
      fun _ => v :=
    fun s hs => Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => (hd r hr).deriv
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨0, ha, hb⟩, fun t ht => ⟨chart, chart_mem, Ioo a b, ht,
    subset_rfl, fun s _ => by rw [chart_source]; exact mem_univ _, ?_⟩⟩
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨0, ha, hb⟩, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · show chart (chart.symm (x + s • v)) ∈ chart.target
    rw [hcs s hs, chart_target]
    exact hl s hs
  · rw [(hd s hs).deriv]
    exact hd s hs
  · rw [(hd s hs).deriv]
    show HasDerivAt _ (-((flat chart).Γ _ v v)) s
    rw [flat_Γ]
    exact ((hasDerivAt_const s v).congr_of_eventuallyEq (hdd s hs)).congr_deriv (by simp)

/-- **§7.1 positive control.** -/
theorem controlHalfExp : SG26Spec.ControlHalfExp := by
  have hx0 : chart (chart.symm (0 : StrictC2.E4)) = 0 :=
    chart.right_inv (by rw [chart_target, mem_U]; simp)
  refine ⟨fun x v a b ha hb hl => ?_, hx0, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
    have h1 : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
    have hσ := line_isSpacetimeGeodesic hl ha (by linarith)
    obtain ⟨-, -, -, -, huniq⟩ :=
      LorentzSpacetimeC2.famC_spec (S := SH) (e₀ := chart) (t₀ := 0) (x, v)
    have hcs : ∀ s ∈ Ioo a b, chart (chart.symm (x + s • v)) = x + s • v := fun s hs =>
      chart.right_inv (by rw [chart_target]; exact hl s hs)
    have hσ0 : (fun t : ℝ => chart.symm (x + t • v)) 0 = chart.symm x := by simp

    have hd0 : deriv (fun s : ℝ => chart (chart.symm (x + s • v))) 0 = v := by

      have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact (hline.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0) fun r hr => hcs r hr)).deriv
    have hvel : vel (E := StrictC2.E4) (fun t => chart.symm (x + t • v)) 0 =
        trD chart (chartAt StrictC2.E4 (chart.symm x)) (chart.symm x) v := by
      rw [chartAt_eq, trD_self (by rw [chart_source]; exact mem_univ _),
        ContinuousLinearMap.id_apply]
      exact hd0
    obtain ⟨hsub, heq⟩ := huniq _ _ hσ h0 hσ0 hvel
    have hread : ∀ t ∈ Ioo a b, chart (SH.expCurve chart x v t) = x + t • v := fun t ht => by
      show chart (SH.famC chart 0 (x, v) t) = x + t • v
      rw [← heq ht]
      exact hcs t ht
    refine ⟨hsub, hread, ?_⟩
    have := hread 1 h1
    rw [one_smul] at this
    exact this
  · have hp : chart.symm (0 : StrictC2.E4) ∈ chart.source := by
      rw [chart_source]; exact mem_univ _
    obtain ⟨ρ, κ, r, Φ, hρ, hκ, hD, hZ, hL, hR, hG⟩ :=
      LorentzSpacetimeC2.uniformLocalExp SH chart chart_mem _ hp
    rw [hx0] at hD hZ hL hR hG
    have hexp : ∀ x ∈ Metric.ball (0 : StrictC2.E4) ρ, ∀ w ∈ Metric.ball (0 : StrictC2.E4) ρ,
        SH.expRead chart x w = x + w := by
      intro x hx w hw
      obtain ⟨hdomJ, hgeo, -, hc0, hv0, -⟩ := hD.2.1 x hx w hw
      have hJ0 : (0 : ℝ) ∈ Ioo (-κ) (1 + κ) := ⟨by linarith, by linarith⟩
      have hJ1 : (1 : ℝ) ∈ Ioo (-κ) (1 + κ) := ⟨by linarith, by linarith⟩
      have h := chart_affine hgeo hJ0 1 hJ1
      rw [hc0, hv0, one_smul] at h
      exact h
    have hfd : ∀ x ∈ Metric.ball (0 : StrictC2.E4) ρ, ∀ v ∈ Metric.ball (0 : StrictC2.E4) ρ,
        fderiv ℝ (SH.expRead chart x) v = ContinuousLinearMap.id ℝ StrictC2.E4 := by
      intro x hx v hv
      have h := ((hasFDerivAt_id (𝕜 := ℝ) v).const_add x).congr_of_eventuallyEq

        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hv)
          fun w hw => (hexp x hx w hw : SH.expRead chart x w = x + id w))
      exact h.fderiv
    refine ⟨ρ, κ, r, Φ, hρ, hκ, hD, hZ, hL, hR, hG, fun x hx v hv => ⟨hexp x hx v hv, hfd x hx v hv,
      fun u => ?_⟩, fun x hx y hy => ?_⟩
    · rw [hfd x hx v hv]
      rfl
    · obtain ⟨hΦb, hΦr, -⟩ := hL.2.2.2.1 x hx y hy
      have hxρ : x ∈ Metric.ball (0 : StrictC2.E4) ρ := Metric.ball_subset_ball hL.2.1 hx
      rw [hexp x hxρ _ hΦb] at hΦr
      exact eq_sub_of_add_eq' hΦr

/-- **§7.1 negative control.** -/
theorem negativeHalfExpDomain : SG26Spec.NegativeHalfExpDomain := by
  have hdom : ∀ t ∈ SH.domC chart 0 (0, StrictC2.ev 1),
      chart (SH.expCurve chart 0 (StrictC2.ev 1) t) = t • StrictC2.ev 1 ∧ t < 1 := by
    obtain ⟨h0, -, -, hgeo, -⟩ :=
      LorentzSpacetimeC2.famC_spec (S := SH) (e₀ := chart) (t₀ := 0) ((0 : StrictC2.E4), StrictC2.ev 1)
    have hPR := LorentzSpacetimeC2.phaseRead_famC_init (S := SH) chart_mem
      (z := ((0 : StrictC2.E4), StrictC2.ev 1)) (by rw [chart_target, mem_U]; simp)
    intro t ht
    have h := chart_affine hgeo h0 t ht
    have hc0 : chart (SH.famC chart 0 ((0 : StrictC2.E4), StrictC2.ev 1) 0) = 0 :=
      congrArg Prod.fst hPR
    have hv0 : deriv (fun s => chart (SH.famC chart 0 ((0 : StrictC2.E4), StrictC2.ev 1) s)) 0 =
        StrictC2.ev 1 := congrArg Prod.snd hPR
    rw [hc0, hv0, zero_add] at h
    refine ⟨h, ?_⟩
    have hU := coord_mem (SH.famC chart 0 ((0 : StrictC2.E4), StrictC2.ev 1) t)
    rw [← chart_apply, h, mem_U] at hU
    simpa [StrictC2.ev] using hU
  refine ⟨by rw [chart_target, mem_U]; simp, hdom, fun h1 => lt_irrefl _ (hdom 1 h1).2, ?_⟩
  intro h
  have hU := coord_mem (SH.expPoint chart 0 (StrictC2.ev 1))
  rw [← chart_apply] at hU
  have h' : chart (SH.expPoint chart 0 (StrictC2.ev 1)) =
      (0 : StrictC2.E4) + (1 : ℝ) • StrictC2.ev 1 := h
  rw [h', mem_U] at hU
  simp [StrictC2.ev] at hU

end HalfSpace

end SingularityLab.Geometry
