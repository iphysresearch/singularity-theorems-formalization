import SingularityLab.Geometry.C2UniformChartRepair

/-!
# Uniform metric-energy cost of negligible nonlinear phase repairs

Actual C¹ phase energy and compactness construct the comparison constants. A proved uniformly
o(s²) phase repair preserves a strict negative quadratic margin. Constructing the finite
repaired future timelike connection remains a separate geometric step.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type*} [TopologicalSpace T]
namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)

/-- Both actual phase images enter one compact metric-domain subset. Local C¹ energy then
constructs a single Lipschitz constant comparing the TWO images, not one assumed provider. -/
theorem exists_paired_chartPhaseEnergy_lipschitz {K : Set T} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) {P Q : ℝ × T → E × E}
    (hP : ContinuousOn P (Icc (-R) R ×ˢ K)) (hQ : ContinuousOn Q (Icc (-R) R ×ˢ K))
    (hP0 : ∀ t ∈ K, ContinuousAt P (0, t)) (hQ0 : ∀ t ∈ K, ContinuousAt Q (0, t))
    (hMP : ∀ t ∈ K, (P (0, t)).1 ∈ M.U) (hMQ : ∀ t ∈ K, (Q (0, t)).1 ∈ M.U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∃ L : NNReal, ∀ s : ℝ, |s| ≤ δ → ∀ t ∈ K,
      |M.chartPhaseEnergy (P (s, t)) - M.chartPhaseEnergy (Q (s, t))| ≤
        (L : ℝ) * ‖P (s, t) - Q (s, t)‖ := by
  obtain ⟨δP, hδP, hδPR, _, hCP, hCPO, _⟩ :=
    M.exists_uniform_chartPhaseEnergy_lipschitz hK hR hP hP0 hMP
  obtain ⟨δQ, hδQ, hδQR, _, hCQ, hCQO, _⟩ :=
    M.exists_uniform_chartPhaseEnergy_lipschitz hK hR hQ hQ0 hMQ
  let C := (P '' (Icc (-δP) δP ×ˢ K)) ∪ (Q '' (Icc (-δQ) δQ ×ˢ K))
  have hC : IsCompact C := hCP.union hCQ
  have hCO : C ⊆ {q : E × E | q.1 ∈ M.U} := union_subset hCPO hCQO
  have hloc : LocallyLipschitzOn C M.chartPhaseEnergy := by
    intro q hq
    obtain ⟨L, N, hN, hLip⟩ := (M.contDiffAt_chartPhaseEnergy (hCO hq)).exists_lipschitzOnWith
    exact ⟨L, N, mem_nhdsWithin_of_mem_nhds hN, hLip⟩
  obtain ⟨L, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC hloc
  refine ⟨min δP δQ, lt_min hδP hδQ, (min_le_left _ _).trans hδPR, L, ?_⟩
  intro s hs t ht
  have hpC : P (s, t) ∈ C := Or.inl ⟨(s, t),
    ⟨abs_le.mp (hs.trans (min_le_left _ _)), ht⟩, rfl⟩
  have hqC : Q (s, t) ∈ C := Or.inr ⟨(s, t),
    ⟨abs_le.mp (hs.trans (min_le_right _ _)), ht⟩, rfl⟩
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul (P (s, t)) hpC (Q (s, t)) hqC

/-- A proved uniform o(s²) phase change has uniformly o(s²) actual metric-energy cost.
All Lipschitz/domain constants are derived from the actual C² metric and compact phases. -/
theorem chartPhaseEnergy_uniform_small_shift {K : Set T} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) {P Q : ℝ × T → E × E}
    (hP : ContinuousOn P (Icc (-R) R ×ˢ K)) (hQ : ContinuousOn Q (Icc (-R) R ×ˢ K))
    (hP0 : ∀ t ∈ K, ContinuousAt P (0, t)) (hQ0 : ∀ t ∈ K, ContinuousAt Q (0, t))
    (hMP : ∀ t ∈ K, (P (0, t)).1 ∈ M.U) (hMQ : ∀ t ∈ K, (Q (0, t)).1 ∈ M.U)
    (hPQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      ‖P (s, t) - Q (s, t)‖ ≤ ε * s ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      |M.chartPhaseEnergy (P (s, t)) - M.chartPhaseEnergy (Q (s, t))| ≤ ε * s ^ 2 := by
  obtain ⟨δ, hδ, hδR, L, hLip⟩ := M.exists_paired_chartPhaseEnergy_lipschitz
    hK hR hP hQ hP0 hQ0 hMP hMQ
  intro ε hε
  have hL : 0 ≤ (L : ℝ) := L.2
  have hL1 : 0 < (L : ℝ) + 1 := by linarith
  have he : 0 < ε / ((L : ℝ) + 1) := div_pos hε hL1
  have hscale : (L : ℝ) * (ε / ((L : ℝ) + 1)) ≤ ε := by
    calc
      _ = (ε * (L : ℝ)) / ((L : ℝ) + 1) := by ring
      _ ≤ ε := (div_le_iff₀ hL1).mpr (by nlinarith)
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    exact (show |s| < δ by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs).le
  filter_upwards [hsmall, hPQ _ he] with s hs hpq
  intro t ht
  calc
    _ ≤ (L : ℝ) * ‖P (s, t) - Q (s, t)‖ := hLip s hs t ht
    _ ≤ (L : ℝ) * ((ε / ((L : ℝ) + 1)) * s ^ 2) :=
      mul_le_mul_of_nonneg_left (hpq t ht) hL
    _ = ((L : ℝ) * (ε / ((L : ℝ) + 1))) * s ^ 2 := by ring
    _ ≤ ε * s ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg s)

/-- Explicit negative quadratic margin after a uniformly negligible actual phase repair.
Future orientation and the fact that Q is a real curve's phase are separate geometric tasks. -/
theorem chartPhaseEnergy_negative_after_small_shift {K : Set T} (hK : IsCompact K)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) {P Q : ℝ × T → E × E}
    (hP : ContinuousOn P (Icc (-R) R ×ˢ K)) (hQ : ContinuousOn Q (Icc (-R) R ×ˢ K))
    (hP0 : ∀ t ∈ K, ContinuousAt P (0, t)) (hQ0 : ∀ t ∈ K, ContinuousAt Q (0, t))
    (hMP : ∀ t ∈ K, (P (0, t)).1 ∈ M.U) (hMQ : ∀ t ∈ K, (Q (0, t)).1 ∈ M.U)
    (hPQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      ‖P (s, t) - Q (s, t)‖ ≤ ε * s ^ 2)
    (hneg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, M.chartPhaseEnergy (P (s, t)) ≤ -η * s ^ 2) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K,
      M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 ∧
        (s ≠ 0 → M.chartPhaseEnergy (Q (s, t)) < 0) := by
  have herror := M.chartPhaseEnergy_uniform_small_shift hK hR hP hQ hP0 hQ0 hMP hMQ hPQ
    (η / 2) (half_pos hη)
  filter_upwards [hneg, herror] with s hs he
  intro t ht
  have hq : M.chartPhaseEnergy (Q (s, t)) ≤ -(η / 2) * s ^ 2 := by
    have hlo := (abs_le.mp (he t ht)).1
    linarith [hs t ht]
  refine ⟨hq, fun hs0 => ?_⟩
  exact hq.trans_lt (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hs0))

end LorentzMetricC2
end SingularityLab.Geometry
