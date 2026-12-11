import SingularityLab.Geometry.C2PastMaximalCoverage
import SingularityLab.Geometry.C2ConjAlong

/-!
# Nonzero future causal velocity on an actual connected C² geodesic

Uniqueness against the actual constant geodesic propagates nonzero velocity.
A fixed-chart time pairing is continuous and cannot vanish on nonzero
causal vectors. Its negative sign propagates over the actual connected
parameter domain. The application supplies an actual regular future null
maximal geodesic whose entire past trace lies on the boundary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- A nonzero actual initial velocity cannot vanish anywhere on the same
actual connected geodesic domain, by uniqueness against a constant curve. -/
theorem IsSpacetimeGeodesic.vel_ne_zero_of_initial {γ : ℝ → X} {I : Set ℝ}
    (hgeo : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hv₀ : vel (E := E) γ t₀ ≠ 0) : ∀ t ∈ I, vel (E := E) γ t ≠ 0 := by
  intro t ht hz
  have hc := S.isSpacetimeGeodesic_const (γ t)
  have heq := (hgeo.eqOn S hc ht (mem_univ t) rfl (by simpa only [vel_const_curve] using hz)).2
  exact hv₀ (by simpa only [vel_const_curve] using heq ⟨ht₀, mem_univ t₀⟩)

/-- Fixed-chart time pairing near one parameter. Its continuity is entirely
in that chart; no continuity of changing preferred charts is assumed. -/
private theorem geodesic_future_local_pairing {γ : ℝ → X} {I : Set ℝ}
    (hgeo : S.IsSpacetimeGeodesic γ I)
    (hne : ∀ t ∈ I, vel (E := E) γ t ≠ 0)
    (hcausal : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t ≤ 0)
    {t : ℝ} (ht : t ∈ I) :
    ∃ φ : ℝ → ℝ, ContinuousAt φ t ∧ φ t ≠ 0 ∧
      ∀ᶠ s in 𝓝 t, S.IsFutureVecC2 (γ s) (vel γ s) ↔ φ s < 0 := by
  obtain ⟨e, he, K, htK, hKI, hsrc, hg⟩ := hgeo.2.2.2 t ht
  let η : ℝ → E := fun s => e (γ s)
  let φ : ℝ → ℝ := fun s => (S.metric e he).g (η s)
    (S.timeField e he (η s)) (deriv η s)
  have hy : ContinuousAt η t :=
    (hgeo.hasDerivAt_chart S (hKI htK) he (hsrc t htK)).continuousAt
  have hd : ContinuousAt (deriv η) t := (hg.hasDerivAt_deriv t htK).continuousAt
  have hgcont : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := fun y : E => (S.metric e he).g y) (f := η)
      ((S.metric e he).contDiffAt_g (S.metric_mem_U he (hsrc t htK))).continuousAt hy
  have hTcont : ContinuousAt (fun s => S.timeField e he (η s)) t :=
    ContinuousAt.comp (g := fun y : E => S.timeField e he y) (f := η)
      ((S.timeField_cont e he).continuousAt
        (e.open_target.mem_nhds (e.map_source (hsrc t htK)))) hy
  have hφcont : ContinuousAt φ t := (hgcont.clm_apply hTcont).clm_apply hd
  have hdne : deriv η t ≠ 0 := by
    intro hz
    apply hne t ht
    rw [S.vel_eq_trD_deriv hgeo ht he (hsrc t htK), hz, map_zero]
  have hnorm := hcausal t ht
  rw [S.gA_vel_chart (hgeo.curveDiffAt S ht) he (hsrc t htK)] at hnorm
  have hφne : φ t ≠ 0 := SG27Cone.T_ne_of_causal
    ((S.metric e he).lorentz _ (S.metric_mem_U he (hsrc t htK)))
    (S.timeField_timelike e he _ (e.map_source (hsrc t htK))) hnorm hdne
  refine ⟨φ, hφcont, hφne, ?_⟩
  filter_upwards [hg.isOpen.mem_nhds htK] with s hs
  have hiff := S.isFutureVecC2_iff_chart (hcausal s (hKI hs)) (hne s (hKI hs)) he (hsrc s hs)
  have hderiv : deriv (fun r => e (γ r)) s =
      trD (chartAt E (γ s)) e (γ s) (vel γ s) := by
    simpa only [trD] using (hgeo.hasDerivAt_chart S (hKI hs) he (hsrc s hs)).deriv
  rw [← hderiv] at hiff
  exact hiff

/-- Nonzero future causal initial velocity propagates over the entire
actual connected C² geodesic domain. -/
theorem IsSpacetimeGeodesic.future_causal_of_initial {γ : ℝ → X} {I : Set ℝ}
    (hgeo : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hv₀ : vel (E := E) γ t₀ ≠ 0) (hcausal₀ : S.gA γ (vel γ) (vel γ) t₀ ≤ 0)
    (hfuture₀ : S.IsFutureVecC2 (γ t₀) (vel γ t₀)) :
    ∀ t ∈ I, vel (E := E) γ t ≠ 0 ∧ S.gA γ (vel γ) (vel γ) t ≤ 0 ∧
      S.IsFutureVecC2 (γ t) (vel γ t) := by
  have hne := hgeo.vel_ne_zero_of_initial ht₀ hv₀
  have hcausal : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t ≤ 0 := by
    intro t ht
    rw [hgeo.gA_vel_const S ht ht₀]
    exact hcausal₀
  have hprop : I ⊆ {t | S.IsFutureVecC2 (γ t) (vel γ t)} := by
    refine subset_of_open_closed hgeo.2.1 ?_ ?_ ht₀ hfuture₀
    · intro t ht hf
      obtain ⟨φ, hc, hn, he⟩ := geodesic_future_local_pairing hgeo hne hcausal ht
      have hneg : φ t < 0 := he.self_of_nhds.mp hf
      filter_upwards [he, hc.eventually_lt continuousAt_const hneg] with s hs hns
      exact hs.mpr hns
    · intro t ht hf
      obtain ⟨φ, hc, hn, he⟩ := geodesic_future_local_pairing hgeo hne hcausal ht
      have hle : ∃ᶠ s in 𝓝 t, φ s ≤ 0 :=
        (hf.and_eventually he).mono fun s hs => (hs.2.mp hs.1).le
      exact he.self_of_nhds.mpr (lt_of_le_of_ne (le_of_tendsto_of_frequently hc.tendsto hle) hn)
  exact fun t ht => ⟨hne t ht, hcausal t ht, hprop ht⟩

/-- Every closed subinterval of the actual geodesic domain is an actual
future causal C¹ piece once the initial velocity is future causal nonzero. -/
theorem IsSpacetimeGeodesic.ccPiece_of_initial {γ : ℝ → X} {I : Set ℝ}
    (hgeo : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hv₀ : vel (E := E) γ t₀ ≠ 0) (hcausal₀ : S.gA γ (vel γ) (vel γ) t₀ ≤ 0)
    (hfuture₀ : S.IsFutureVecC2 (γ t₀) (vel γ t₀))
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I) : S.CCPiece γ a b := by
  have hprop := hgeo.future_causal_of_initial ht₀ hv₀ hcausal₀ hfuture₀
  refine ⟨hab, fun t ht => ?_⟩
  have htI := hsub ht
  obtain ⟨hne, hnorm, hf⟩ := hprop t htI
  refine ⟨hgeo.continuousAt S htI, ?_, hne, hnorm, hf⟩
  obtain ⟨ρ, hρ, hKsub, hKsource⟩ := S.exists_chart_interval hgeo htI
  let K : Set ℝ := Ioo (t - ρ) (t + ρ)
  have hK : IsOpen K := isOpen_Ioo
  have htK : t ∈ K := by
    change t ∈ Ioo (t - ρ) (t + ρ)
    constructor <;> linarith
  have hgc := hgeo.chart S (chart_mem_atlas E (γ t)) hK isPreconnected_Ioo
    ⟨t, htK⟩ hKsub hKsource
  have hC1 : ContDiffAt ℝ 1 (fun s => chartAt E (γ t) (γ s)) t := by
    refine contDiffAt_of_hasDerivAt_on hK htK (fun s hs => hgc.hasDerivAt s hs) ?_
    intro s hs
    exact (hgc.hasDerivAt_deriv s hs).continuousAt.continuousWithinAt
  exact (contDiffAt_chart_of_pref (hgeo.continuousAt S htI) hC1
    (chart_mem_atlas E (γ t)) (mem_chart_source E (γ t))).of_le (by norm_num)

/-- A closed source's nonreachable boundary point has an actual maximal
regular future null geodesic whose entire maximal past part stays on the
boundary. All velocity properties are proved on the whole maximal domain. -/
theorem exists_c2PastNullBoundaryGenerator_of_closed {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0, vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
        S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (S.maxGeo z v₀ 0) t) ∧
        S.gA (S.maxGeo z v₀ 0) (vel (S.maxGeo z v₀ 0)) (vel (S.maxGeo z v₀ 0)) t = 0) ∧
      ∀ t ∈ S.maxDom z v₀ 0, t ≤ 0 → S.maxGeo z v₀ 0 t ∈ frontier (S.C2IFut A) := by
  obtain ⟨v₀, hvne, hvfuture, hmax, hnull, hfront⟩ :=
    exists_c2PastMaximalBoundaryTrace_of_closed hA hz hzJ
  obtain ⟨h0D, hp, hv, hm, hext⟩ := S.maxGeo_spec z v₀ 0
  have hinitne : vel (E := E) (S.maxGeo z v₀ 0) 0 ≠ 0 := by rwa [hv]
  have hinitfuture : S.IsFutureVecC2 (S.maxGeo z v₀ 0 0) (vel (S.maxGeo z v₀ 0) 0) := by
    rwa [hp, hv]
  have hprop := hmax.1.future_causal_of_initial h0D hinitne (hnull 0 h0D).le hinitfuture
  exact ⟨v₀, hvne, hvfuture, hmax, fun t ht =>
    ⟨(hprop t ht).1, (hprop t ht).2.2, hnull t ht⟩, hfront⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
