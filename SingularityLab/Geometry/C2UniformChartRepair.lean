import SingularityLab.Geometry.C2NonlinearChartSplice
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Constructed compact phase-image Lipschitz bounds for nonlinear chart repair

The actual C² metric supplies C¹ phase energy. Compactness and actual phase continuity
construct a uniform Lipschitz bound on a smaller parameter strip. A timelike junction repair
and the full specified post-focal connection remain separate obligations.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : Type*} [TopologicalSpace T]

/-- An actual C¹ function has one proved Lipschitz bound on the compact phase image of a
small parameter strip. The phase image and its actual domain membership are constructed. -/
theorem c2_uniform_lipschitz_image_strip {K : Set T} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) {φ : ℝ × T → E} {O : Set E} (hO : IsOpen O)
    (hφ : ContinuousOn φ (Icc (-R) R ×ˢ K))
    (hφ0 : ∀ t ∈ K, ContinuousAt φ (0, t)) (hmem : ∀ t ∈ K, φ (0, t) ∈ O)
    {f : E → F} (hf : ∀ q ∈ O, ContDiffAt ℝ 1 f q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∃ L : NNReal,
      IsCompact (φ '' (Icc (-δ) δ ×ˢ K)) ∧
      φ '' (Icc (-δ) δ ×ˢ K) ⊆ O ∧
      LipschitzOnWith L f (φ '' (Icc (-δ) δ ×ˢ K)) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, φ (s, t) ∈ O :=
    hK.eventually_forall_of_forall_eventually fun t ht =>
      (hφ0 t ht).eventually (hO.mem_nhds (hmem t ht))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hev
  let δ : ℝ := min R (η / 2)
  have hδ : 0 < δ := lt_min hR (half_pos hη)
  have hδR : δ ≤ R := min_le_left _ _
  have hδη : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hstrip : Icc (-δ) δ ×ˢ K ⊆ Icc (-R) R ×ˢ K := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans hδR⟩, hp.2⟩
  have hC : IsCompact (φ '' (Icc (-δ) δ ×ˢ K)) :=
    (isCompact_Icc.prod hK).image_of_continuousOn (hφ.mono hstrip)
  have hCO : φ '' (Icc (-δ) δ ×ˢ K) ⊆ O := by
    rintro q ⟨⟨s, t⟩, hp, rfl⟩
    have hs : |s| < η := (abs_le.mpr hp.1).trans_lt hδη
    exact hηsub (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs) t hp.2
  have hloc : LocallyLipschitzOn (φ '' (Icc (-δ) δ ×ˢ K)) f := by
    intro q hq
    obtain ⟨L, N, hN, hLip⟩ := (hf q (hCO hq)).exists_lipschitzOnWith
    exact ⟨L, N, mem_nhdsWithin_of_mem_nhds hN, hLip⟩
  obtain ⟨L, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC hloc
  exact ⟨δ, hδ, hδR, L, hC, hCO, hLip⟩

namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)
noncomputable def chartPhaseEnergy (q : E × E) : ℝ := M.g q.1 q.2 q.2

/-- Actual chart-phase energy is C¹ from the actual C² metric, with no Lipschitz provider. -/
theorem contDiffAt_chartPhaseEnergy {q : E × E} (hq : q.1 ∈ M.U) :
    ContDiffAt ℝ 1 M.chartPhaseEnergy q := by
  have hg : ContDiffAt ℝ 1 (fun p : E × E => M.g p.1) q :=
    ((M.contDiffAt_g hq).of_le (by norm_num)).comp q contDiffAt_fst
  exact (hg.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd

/-- Apply the actual C¹ energy lemma to any explicit intermediate repair-phase family.
In the intended application the compact extra parameter is (t,r), r∈[0,1], and
φ(s,t,r)=rawPhase(s,t)+r•(β(t)Δ(s),β'(t)Δ(s)). Continuity is then proved from the
actual family/cutoff/readings. This theorem does not itself construct that family. -/
theorem exists_uniform_chartPhaseEnergy_lipschitz {K : Set T} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) {φ : ℝ × T → E × E}
    (hφ : ContinuousOn φ (Icc (-R) R ×ˢ K))
    (hφ0 : ∀ t ∈ K, ContinuousAt φ (0, t))
    (hmem : ∀ t ∈ K, (φ (0, t)).1 ∈ M.U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∃ L : NNReal,
      IsCompact (φ '' (Icc (-δ) δ ×ˢ K)) ∧
      φ '' (Icc (-δ) δ ×ˢ K) ⊆ {q : E × E | q.1 ∈ M.U} ∧
      LipschitzOnWith L M.chartPhaseEnergy (φ '' (Icc (-δ) δ ×ˢ K)) := by
  exact c2_uniform_lipschitz_image_strip hK hR (M.isOpen_U.preimage continuous_fst)
    hφ hφ0 hmem (fun q hq => M.contDiffAt_chartPhaseEnergy hq)

end LorentzMetricC2
end SingularityLab.Geometry
