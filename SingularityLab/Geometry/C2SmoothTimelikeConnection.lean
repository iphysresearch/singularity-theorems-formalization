import SingularityLab.Geometry.C2SmoothVelocityIntegral
import SingularityLab.Geometry.C2HPCurveClassLocal
import SingularityLab.Geometry.C2ChartRepresentativeExtension
import SingularityLab.Geometry.C2CausalLengthBase
import Mathlib.Topology.MetricSpace.Thickening

/-!
This proves actual C-infinity endpoint-preserving
smoothing on one genuine atlas cell, using the actual compact open timelike
phase tube and the integral-preserving smooth velocity construction.
It DOES NOT claim arbitrary finite-PW smoothing: smooth gluing across a genuine
corner remains a separate obligation. No zero-speed reparameterization is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Any actual compact C1 phase trace inside an open position/velocity region
has a genuine C-infinity replacement with the SAME endpoints and still inside
that open region. The replacement velocity is the derivative, not a provider. -/
theorem c2_exists_smooth_phase_same_endpoints {F : ℝ → E}
    (hF : ContDiff ℝ 1 F) {a b : ℝ} (hab : a < b)
    {P : Set (E × E)} (hP : IsOpen P)
    (hphase : ∀ t ∈ Icc a b, (F t, deriv F t) ∈ P) :
    ∃ ξ : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) ξ ∧ ξ a = F a ∧ ξ b = F b ∧
      ∀ t ∈ Icc a b, (ξ t, deriv ξ t) ∈ P := by
  let v : ℝ → E := deriv F
  have hv : Continuous v := hF.continuous_deriv_one
  have hFd : ∀ t : ℝ, HasDerivAt F (v t) t :=
    fun t => (hF.differentiable (by simp)).differentiableAt.hasDerivAt
  let K : Set (E × E) := (fun t => (F t, v t)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image (hF.continuous.prodMk hv)
  have hKP : K ⊆ P := by
    rintro _ ⟨t, ht, rfl⟩
    exact hphase t ht
  obtain ⟨δ, hδ, hδP⟩ := hK.exists_thickening_subset_open hP hKP
  let ε : ℝ := δ / (2 * (b - a + 1))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεeq : ε * (b - a + 1) = δ / 2 := by
    dsimp only [ε]
    field_simp
    <;> ring
  have hεδ : ε < δ := by nlinarith
  have hεLδ : ε * (b - a) < δ := by nlinarith
  obtain ⟨w, hw, hwI, hwv⟩ := c2_exists_smooth_velocity_same_integral hv hab hε
  let ξ : ℝ → E := c2SmoothPrimitive a (F a) w
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := contDiff_c2SmoothPrimitive hw a (F a)
  have hξd : ∀ t : ℝ, deriv ξ t = w t :=
    fun t => (hasDerivAt_c2SmoothPrimitive hw.continuous a (F a) t).deriv
  have hvI : ∀ t : ℝ, (∫ u in a..t, v u) = F t - F a :=
    fun t => integral_eq_sub_of_hasDerivAt (fun u _ => hFd u)
      (hv.intervalIntegrable a t)
  have hξclose : ∀ t ∈ Icc a b, ‖ξ t - F t‖ ≤ ε * (b - a) := by
    intro t ht
    have herr : ξ t - F t = ∫ u in a..t, (w u - v u) := by
      rw [integral_sub (hw.continuous.intervalIntegrable a t)
        (hv.intervalIntegrable a t), hvI]
      dsimp only [ξ, c2SmoothPrimitive]
      abel
    rw [herr]
    calc
      ‖∫ u in a..t, (w u - v u)‖ ≤ ε * |t - a| :=
        norm_integral_le_of_norm_le_const (fun u _ => (hwv u).le)
      _ = ε * (t - a) := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      _ ≤ ε * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hε.le
  refine ⟨ξ, hξ, c2SmoothPrimitive_left a (F a) w,
    c2SmoothPrimitive_right_of_same_integral hwI (hvI b), ?_⟩
  intro t ht
  apply hδP
  rw [Metric.mem_thickening_iff]
  refine ⟨(F t, v t), ⟨t, ht, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, hξd]
  exact ⟨(hξclose t ht).trans_lt hεLδ, (hwv t).trans hεδ⟩

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Lift an ACTUAL smooth chart curve with its ACTUAL strictly future timelike
velocity into the primary smooth class, including strict endpoints. -/
theorem c2SmoothTLPiece_chart {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {ξ : ℝ → E} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, ξ t ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (ξ t) (deriv ξ t)) :
    S.C2SmoothTLPiece (fun t => e.symm (ξ t)) a b := by
  refine ⟨hab, ?_⟩
  intro t ht
  let σ : ℝ → X := fun r => e.symm (ξ r)
  have htarget := hmem t ht
  have hsrc : σ t ∈ e.source := e.map_target htarget
  have hct : e (σ t) = ξ t := e.right_inv htarget
  have hc : ContinuousAt σ t := (e.continuousAt_symm htarget).comp hξ.continuous.continuousAt
  have hread : (fun r => e (σ r)) =ᶠ[𝓝 t] ξ := by
    filter_upwards [hξ.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)] with r hr
    exact e.right_inv hr
  have hc1 : ContDiffAt ℝ 1 (fun r => e (σ r)) t :=
    (hξ.of_le (by simp)).contDiffAt.congr_of_eventuallyEq hread
  have hdiff := curveDiffAt_of_c1 he hsrc hc hc1
  have hder : deriv (fun r => e (σ r)) t = deriv ξ t := hread.deriv_eq
  have hneg : S.gA σ (vel σ) (vel σ) t < 0 := by
    rw [S.gA_vel_chart hdiff he hsrc, hder, hct]
    exact (hcone t ht).1
  have hv0 : vel (E := E) σ t ≠ 0 := by
    intro hzero
    simp [gA, hzero] at hneg
  have htrans : trD (chartAt E (σ t)) e (σ t) (vel σ t) = deriv ξ t :=
    (deriv_chart hdiff he hsrc).symm.trans hder
  have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r => chartAt E (σ t) (σ r)) t := by
    have hτ := transition_contDiffAt he (chart_mem_atlas E (σ t))
      (mem_transition_source hsrc (mem_chart_source E (σ t)))
    have hτ' : ContDiffAt ℝ (⊤ : ℕ∞)
        (transition e (chartAt E (σ t))) (ξ t) := by
      rw [← hct]
      exact hτ
    exact hτ'.comp t hξ.contDiffAt
  refine ⟨hc, hsmooth, hneg, ?_⟩
  apply (S.isFutureVecC2_iff_chart hneg.le hv0 he hsrc).2
  rw [htrans, hct]
  exact (hcone t ht).2

/-- Actual one-atlas-cell endpoint smoothing, with image in an arbitrary given
open G. Both the compact phase tube and the extension are constructed. There
is no regularity, compactness or timelike-connection provider in the premises. -/
theorem TLPiece.smoothChronIn_of_chart {σ : ℝ → X} {a b : ℝ}
    (hσ : S.TLPiece σ a b) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a b, σ t ∈ e.source)
    {G : Set X} (hG : IsOpen G) (him : ∀ t ∈ Icc a b, σ t ∈ G) :
    S.C2SmoothChronIn G (σ a) (σ b) := by
  obtain ⟨F, hF, hFcpt, hFeq, hFnear⟩ := c2_exists_global_c1_extension_on_cell
    (fun t ht => contDiffAt_chart_of_pref (hσ.2 t ht).1 (hσ.2 t ht).2.1 he (hsrc t ht))
  let P : Set (E × E) := {q | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2} ∩
    Prod.fst ⁻¹' (e.target ∩ e.symm ⁻¹' G)
  have hP : IsOpen P := (isOpen_c2ChartT he).inter
    ((e.isOpen_inter_preimage_symm hG).preimage continuous_fst)
  have hphase : ∀ t ∈ Icc a b, (F t, deriv F t) ∈ P := by
    intro t ht
    have hd : deriv F t = deriv (fun r => e (σ r)) t := (hFnear t ht).deriv_eq
    have hh := hσ.2 t ht
    have hcone := piece_chart_coneT he (hsrc t ht) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    rw [hFeq ht, hd]
    exact ⟨⟨e.map_source (hsrc t ht), hcone⟩,
      e.map_source (hsrc t ht), by change e.symm (e (σ t)) ∈ G; rw [e.left_inv (hsrc t ht)]; exact him t ht⟩
  obtain ⟨ξ, hξ, hξa, hξb, hξP⟩ := c2_exists_smooth_phase_same_endpoints hF hσ.1 hP hphase
  refine ⟨fun t => e.symm (ξ t), a, b,
    c2SmoothTLPiece_chart he hξ hσ.1 (fun t ht => (hξP t ht).1.1)
      (fun t ht => (hξP t ht).1.2), ?_, ?_, fun t ht => (hξP t ht).2.2⟩
  · change e.symm (ξ a) = σ a
    rw [hξa, hFeq ⟨le_rfl, hσ.1.le⟩, e.left_inv (hsrc a ⟨le_rfl, hσ.1.le⟩)]
  · change e.symm (ξ b) = σ b
    rw [hξb, hFeq ⟨hσ.1.le, le_rfl⟩, e.left_inv (hsrc b ⟨hσ.1.le, le_rfl⟩)]

end LorentzSpacetimeC2
end SingularityLab.Geometry
