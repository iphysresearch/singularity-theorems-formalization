import SingularityLab.Geometry.RadialWarpCosmicAnnulus
import SingularityLab.Analysis.PositiveClockQuadratic
import SingularityLab.Geometry.RadialWarpRestrictedChronology

/-! Actual affine geodesic cosmic-clock coverage; arbitrary domains are retained until an explicit complete-line guard or completeness contradiction. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.CosmicCoverage
open Set Filter Topology
open Minkowski (E4)

noncomputable def clockSpeed (γ : ℝ → E4) (s : ℝ) : ℝ := radialU (γ s) (deriv γ s)

/-- Actual first derivative on the ORIGINAL interval. No complete-domain premise. -/
theorem geodesic_clock_hasDerivAt {γ : ℝ → E4} {D : Set ℝ}
    (hG : metric.IsGeodesic γ D) {s : ℝ} (hs : s ∈ D) :
    HasDerivAt (fun r => cosmicTime (γ r)) (clockSpeed γ s) s :=
  cosmicTime_hasDerivAt_comp (hG.hasDerivAt s hs) (hG.mem_U s hs)

/-- Actual second derivative, with the true metric geodesic sign γ''=−Γ(γ',γ').
radialUForm is the ACTUAL d(cosmicTime), so its Frechet derivative is the ACTUAL Hessian. -/
theorem geodesic_clockSpeed_hasDerivAt {γ : ℝ → E4} {D : Set ℝ}
    (hG : metric.IsGeodesic γ D) {s : ℝ} (hs : s ∈ D) :
    HasDerivAt (clockSpeed γ) (cosmicAcceleration (γ s) (deriv γ s)) s := by
  have hR : DifferentiableAt ℝ radialUForm (γ s) :=
    (radialUForm_contDiffOn.contDiffAt
      (RadialWarp.isOpen_domain.mem_nhds (hG.mem_U s hs))).differentiableAt (by simp)
  have hform : HasDerivAt (fun r => radialUForm (γ r))
      (cosmicHessian (γ s) (deriv γ s)) s :=
    hR.hasFDerivAt.comp_hasDerivAt s (hG.hasDerivAt s hs)
  have hh := hform.clm_apply (hG.hasDerivAt_deriv s hs)
  convert! hh using 1 <;>
    simp only [clockSpeed, cosmicAcceleration, radialUForm_apply, map_neg, sub_eq_add_neg] <;>
    rfl

/-- Actual clock speed is the actual scalar derivative at every original-domain point. -/
theorem geodesic_clock_deriv_eq {γ : ℝ → E4} {D : Set ℝ}
    (hG : metric.IsGeodesic γ D) {s : ℝ} (hs : s ∈ D) :
    deriv (fun r => cosmicTime (γ r)) s = clockSpeed γ s :=
  (geodesic_clock_hasDerivAt hG hs).deriv

/-- Differentiate the first derivative only AFTER the actual open-domain germ equality. -/
theorem geodesic_clock_second_hasDerivAt {γ : ℝ → E4} {D : Set ℝ}
    (hG : metric.IsGeodesic γ D) {s : ℝ} (hs : s ∈ D) :
    HasDerivAt (deriv (fun r => cosmicTime (γ r)))
      (cosmicAcceleration (γ s) (deriv γ s)) s := by
  have heq : deriv (fun r => cosmicTime (γ r)) =ᶠ[𝓝 s] clockSpeed γ := by
    filter_upwards [hG.isOpen.mem_nhds hs] with r hr
    exact geodesic_clock_deriv_eq hG hr
  exact (geodesic_clockSpeed_hasDerivAt hG hs).congr_of_eventuallyEq heq

theorem geodesic_clock_second_deriv_eq {γ : ℝ → E4} {D : Set ℝ}
    (hG : metric.IsGeodesic γ D) {s : ℝ} (hs : s ∈ D) :
    deriv (deriv (fun r => cosmicTime (γ r))) s = cosmicAcceleration (γ s) (deriv γ s) :=
  (geodesic_clock_second_hasDerivAt hG hs).deriv

/-- Coverage theorem for an ACTUAL complete future causal test line. The complete-line
hypothesis itself is explicit, not an assertion that every maximal D is ℝ. -/
theorem complete_parent_geodesic_clock_cover {γ : ℝ → E4}
    (hG : metric.IsGeodesic γ univ) (hC : ∀ s, futureCausal (γ s) (deriv γ s)) :
    StrictMono (fun s => cosmicTime (γ s)) ∧
      Function.Surjective (fun s => cosmicTime (γ s)) := by
  apply Analysis.PositiveClockQuadratic.clock_surjective_of_annular_acceleration
    (fun s => geodesic_clock_hasDerivAt hG (mem_univ s))
    (fun s => futureCausal_radial_pos (hG.mem_U s (mem_univ s)) (hC s))
    (fun s => geodesic_clockSpeed_hasDerivAt hG (mem_univ s))
  intro l u
  obtain ⟨C, hC0, hbound⟩ := annulus_cosmicAcceleration_bound l u
  exact ⟨C, hC0, fun s hs => hbound (γ s)
    (mem_annulus_of_time_mem (hG.mem_U s (mem_univ s)) hs) (deriv γ s) (hC s)⟩

section Restricted
variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]

/-- Whole actual raw curve/velocity dictionary precedes all derivative use. -/
theorem restricted_complete_geodesic_clock_cover
    {G : ℝ → OpenMetric.Carrier (restrictedMetric V hV hVG)}
    (hG : (restrictedSpacetime V hV hVG).IsSpacetimeGeodesic G univ)
    (hC : ∀ s, (restrictedSpacetime V hV hVG).CCone (G s) (vel (E := E4) G s)) :
    StrictMono (fun s => cosmicTime (G s : E4)) ∧
      Function.Surjective (fun s => cosmicTime (G s : E4)) := by
  let γ : ℝ → E4 := fun s => (G s : E4)
  have hvelocity : ∀ s, vel (E := E4) G s = deriv γ s := fun _ => rfl
  letI : Nonempty (OpenMetric.Carrier (metric.restrictDomain V hV
      (fun _ hz => (hVG hz).1))) := by
    change Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))
    infer_instance
  have hraw : metric.IsGeodesic γ univ :=
    ((LorentzMetric.restrictDomain_isGeodesic_iff metric V hV
      (fun _ hz => (hVG hz).1)).mp
      ((OpenMetric.spacetime_geodesic_iff _ _ _ _).mp hG)).1
  apply complete_parent_geodesic_clock_cover hraw
  intro s
  obtain ⟨hne, hcausal, hfuture⟩ := hC s
  refine ⟨by simpa only [hvelocity s] using hne, ?_, ?_⟩
  · change metric.g (G s : E4) (vel (E := E4) G s) (vel (E := E4) G s) ≤ 0 at hcausal
    rw [hvelocity s] at hcausal
    exact hcausal
  · change metric.g (G s : E4) (timeVector (G s : E4)) (vel (E := E4) G s) < 0 at hfuture
    rw [hvelocity s] at hfuture
    exact hfuture

/-- For a general ACTUAL maximal affine G/D, D=univ is DERIVED only from the displayed
causal-completeness reductio. No final G2 hypothesis may pre-load this equality. -/
theorem restricted_maximal_clock_cover_of_complete
    (hcomplete : (restrictedSpacetime V hV hVG).toC2.C2IsCausallyComplete)
    {G : ℝ → OpenMetric.Carrier (restrictedMetric V hV hVG)} {D : Set ℝ}
    (hG : (restrictedSpacetime V hV hVG).toC2.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ s ∈ D, (restrictedSpacetime V hV hVG).toC2.C2ConeAt (G s) (vel (E := E4) G s)) :
    D = univ ∧ StrictMono (fun s => cosmicTime (G s : E4)) ∧
      Function.Surjective (fun s => cosmicTime (G s : E4)) := by
  have hD : D = univ := hcomplete G D hG hC
  refine ⟨hD, ?_⟩
  subst D
  exact restricted_complete_geodesic_clock_cover V hV hVG
    (((restrictedSpacetime V hV hVG).toC2_isSpacetimeGeodesic_iff G univ).mp hG.1)
    (fun s => ((restrictedSpacetime V hV hVG).toC2_causalVelocity_iff G s).mp
      (hC s (mem_univ s)))

end Restricted
end SingularityLab.Geometry.RadialWarp.ControlledTube.CosmicCoverage
