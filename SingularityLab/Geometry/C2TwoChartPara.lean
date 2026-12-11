import SingularityLab.Geometry.C2TwoChartPhys
import SingularityLab.Geometry.C2Along

/-!
# SG-20 (controls): covariant derivative of physical fields along curves of the two-chart space-time

For `γ : ℝ → Carrier` differentiable at `t` and a physical field `w` (differentiable at `t`):

* `alongDiffAt_physField`: the preferred reading `physField γ w` is fixed-chart differentiable;
* `covDA_physField`: `covDA γ (physField γ w) t` is the preferred reading of the **physical**
  covariant derivative `StrictC2.metric.covD (H ∘ γ) w t` (SG-18 pullback law
  `ChartMapC3.covD_pullback` for the actual physical-coordinate chart map `physChart`);
* `parallelAt_physField_iff`: such a field is parallel iff its physical covariant derivative vanishes.

No parallelism, Jacobi or frame property of a specific field is proved here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem physField_eq_zero_iff (γ : ℝ → Carrier) (w : ℝ → E4) (t : ℝ) :
    physField γ w t = 0 ↔ w t = 0 := by
  have hc := chart_mem_atlas E4 (γ t)
  have hI := isInvertible_fderiv_phys hc (chartAt E4 (γ t) (γ t))
  constructor
  · intro h
    have h' : (fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ t))).inverse (w t) = 0 := h
    have h2 := hI.self_apply_inverse (w t)
    rw [h', map_zero] at h2
    exact h2.symm
  · intro h
    show (fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ t))).inverse (w t) = 0
    rw [h, map_zero]

theorem differentiableAt_invPhys {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier)
    {y w : ℝ → E4} {t : ℝ} (hy : DifferentiableAt ℝ y t) (hw : DifferentiableAt ℝ w t) :
    DifferentiableAt ℝ (fun s => (fderiv ℝ (phys e) (y s)).inverse (w s)) t := by
  rcases mem_atlas_iff.1 he with rfl | rfl
  · have h : (fun s => (fderiv ℝ (phys eMinus) (y s)).inverse (w s)) = w :=
      funext fun s => inv_phys_eMinus _ _
    rw [h]
    exact hw
  · have h : (fun s => (fderiv ℝ (phys ePlus) (y s)).inverse (w s)) =
        fun s => w s + (2 * y s 0 * w s 0) • StrictC2.ev 1 :=
      funext fun s => by rw [inv_phys_ePlus, DP_apply]
    rw [h]
    have hy0 : DifferentiableAt ℝ (fun s => y s 0) t := (differentiableAt_pi.1 hy) 0
    have hw0 : DifferentiableAt ℝ (fun s => w s 0) t := (differentiableAt_pi.1 hw) 0
    exact hw.fun_add (((hy0.const_mul 2).fun_mul hw0).smul_const (StrictC2.ev 1))

theorem alongDiffAt_physField {γ : ℝ → Carrier} {w : ℝ → E4} {t : ℝ}
    (hγ : CurveDiffAt (E := E4) γ t) (hw : DifferentiableAt ℝ w t) :
    AlongDiffAt γ (physField γ w) t := by
  have hc : chartAt E4 (γ t) ∈ atlas E4 Carrier := chart_mem_atlas E4 (γ t)
  have htc : γ t ∈ (chartAt E4 (γ t)).source := mem_chart_source E4 (γ t)
  have hev : rep (chartAt E4 (γ t)) γ (physField γ w) =ᶠ[𝓝 t] fun s =>
      (fderiv ℝ (phys (chartAt E4 (γ t))) (chartAt E4 (γ t) (γ s))).inverse (w s) := by
    filter_upwards [eventually_mem_source hγ.1 htc] with s hs
    exact rep_physField hc γ w hs
  exact (differentiableAt_invPhys hc hγ.2 hw).congr_of_eventuallyEq hev

/-- **The covariant derivative along `γ` of a physical field is the preferred reading of the
physical covariant derivative** (actual pullback law for the physical-coordinate chart map). -/
theorem covDA_physField {γ : ℝ → Carrier} {w : ℝ → E4} {t : ℝ}
    (hγ : CurveDiffAt (E := E4) γ t) (hw : DifferentiableAt ℝ w t) :
    S.covDA γ (physField γ w) t =
      physField γ (fun s => StrictC2.metric.covD (fun r => H (γ r)) w s) t := by
  set c := chartAt E4 (γ t)
  have hc : c ∈ atlas E4 Carrier := chart_mem_atlas E4 (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E4 (γ t)
  have hmem : c (γ t) ∈ (physChart c hc).V := c.map_source htc
  have hV : DifferentiableAt ℝ (rep c γ (physField γ w)) t := alongDiffAt_physField hγ hw
  have key := LorentzMetricC2.ChartMapC3.covD_pullback (C := physChart c hc)
    (c := fun s => c (γ s)) (Vf := rep c γ (physField γ w)) hmem hγ.2 hV
  have hcurve : (fun s => (physChart c hc).φ (c (γ s))) =ᶠ[𝓝 t] fun s => H (γ s) := by
    filter_upwards [eventually_mem_source hγ.1 htc] with s hs
    exact phys_chart hs
  have hfield : (fun s => fderiv ℝ (physChart c hc).φ (c (γ s))
      (rep c γ (physField γ w) s)) =ᶠ[𝓝 t] w := by
    filter_upwards [eventually_mem_source hγ.1 htc] with s hs
    show fderiv ℝ (phys c) (c (γ s)) (rep c γ (physField γ w) s) = w s
    rw [rep_physField hc γ w hs]
    exact (isInvertible_fderiv_phys hc (c (γ s))).self_apply_inverse (w s)
  rw [LorentzMetricC2.covD_congr₂ hcurve hfield] at key
  refine (physChart c hc).Dφ_injective hmem ?_
  have h1 : fderiv ℝ (physChart c hc).φ (c (γ t)) (S.covDA γ (physField γ w) t) =
      StrictC2.metric.covD (fun s => H (γ s)) w t := key.symm
  rw [h1]
  show StrictC2.metric.covD (fun s => H (γ s)) w t =
    fderiv ℝ (phys c) (c (γ t)) ((fderiv ℝ (phys c) (c (γ t))).inverse
      (StrictC2.metric.covD (fun r => H (γ r)) w t))
  exact ((isInvertible_fderiv_phys hc (c (γ t))).self_apply_inverse _).symm

/-- A physical field is parallel (actual `ParallelAt`) iff its physical covariant derivative
vanishes. -/
theorem parallelAt_physField_iff {γ : ℝ → Carrier} {w : ℝ → E4} {t : ℝ}
    (hγ : CurveDiffAt (E := E4) γ t) (hw : DifferentiableAt ℝ w t) :
    S.ParallelAt γ (physField γ w) t ↔
      StrictC2.metric.covD (fun r => H (γ r)) w t = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨alongDiffAt_physField hγ hw, ?_⟩⟩
  · have h0 := h.2
    rw [covDA_physField hγ hw] at h0
    exact (physField_eq_zero_iff γ _ t).1 h0
  · rw [covDA_physField hγ hw]
    exact (physField_eq_zero_iff γ _ t).2 h

theorem isParallelAlong_physField {γ : ℝ → Carrier} {w : ℝ → E4} {I : Set ℝ}
    (hγ : ∀ t ∈ I, CurveDiffAt (E := E4) γ t) (hw : ∀ t ∈ I, DifferentiableAt ℝ w t)
    (h : ∀ t ∈ I, StrictC2.metric.covD (fun r => H (γ r)) w t = 0) :
    S.IsParallelAlong γ (physField γ w) I := fun t ht =>
  (parallelAt_physField_iff (hγ t ht) (hw t ht)).2 (h t ht)

end TwoChart

end SingularityLab.Geometry
