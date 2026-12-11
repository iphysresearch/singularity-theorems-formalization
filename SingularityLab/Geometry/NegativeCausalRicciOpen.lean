import SingularityLab.Geometry.C2Bridge
import SingularityLab.Geometry.SG31Generic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Filter Topology Metric ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)

/-- Geometric predicate only: actual domain, metric and actual Ricci tensor. -/
def strictNegativeCausalRicciRegion : Set E :=
  {x | x ∈ M.U ∧ ∀ v : E, v ≠ 0 → M.g x v v ≤ 0 → M.ricci x v v < 0}

theorem g_smul_smul_actual (x v : E) (c : ℝ) :
    M.g x (c • v) (c • v) = c^2 * M.g x v v := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- Normalize genuine nonzero vectors with the existing norm, no chosen Euclidean norm. -/
theorem causalRicciNegative_iff_unit (x : E) :
    (∀ v : E, v ≠ 0 → M.g x v v ≤ 0 → M.ricci x v v < 0) ↔
      (∀ v ∈ sphere (0 : E) 1, M.g x v v ≤ 0 → M.ricci x v v < 0) := by
  constructor
  · intro h v hv hc
    have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := by
      intro he
      subst v
      norm_num at hn
    exact h v hv0 hc
  · intro h v hv hc
    let c : ℝ := ‖v‖⁻¹
    have hcpos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hcsq : 0 < c^2 := sq_pos_of_pos hcpos
    have hnorm : ‖c • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    have hmem : c • v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hnorm
    have hcone : M.g x (c • v) (c • v) ≤ 0 := by
      rw [M.g_smul_smul_actual]
      exact mul_nonpos_of_nonneg_of_nonpos hcsq.le hc
    have hr := h (c • v) hmem hcone
    rw [M.ricci_smul_smul] at hr
    by_contra hn
    have hnonneg : 0 ≤ M.ricci x v v := le_of_not_gt hn
    have hproduct := mul_nonneg hcsq.le hnonneg
    exact (not_lt_of_ge hproduct) hr

theorem continuousAt_g_diag_joint {x : E} (hx : x ∈ M.U) (v : E) :
    ContinuousAt (fun p : E × E => M.g p.1 p.2 p.2) (x, v) := by
  have hg : ContinuousAt (fun p : E × E => M.g p.1) (x, v) :=
    (M.contDiffAt_g hx).continuousAt.comp continuousAt_fst
  exact (hg.clm_apply continuousAt_snd).clm_apply continuousAt_snd

theorem continuousAt_ricci_diag_joint {x : E} (hx : x ∈ M.U) (v : E) :
    ContinuousAt (fun p : E × E => M.ricci p.1 p.2 p.2) (x, v) := by
  have hs : (M.U ×ˢ (univ : Set (E × E))) ∈ 𝓝 (x, v, v) :=
    (M.isOpen_U.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩
  have hr : ContinuousAt (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) (x, v, v) :=
    M.continuousOn_ricci.continuousAt hs
  have hc : Continuous (fun p : E × E => (p.1, p.2, p.2)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  exact hr.comp_of_eq (f := fun p : E × E => (p.1, p.2, p.2)) hc.continuousAt rfl

/-- Compact-direction openness handles the varying causal cone by an open disjunction. -/
theorem isOpen_strictNegativeCausalRicciRegion : IsOpen M.strictNegativeCausalRicciRegion := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxU : x ∈ M.U := hx.1
  have hunit := (M.causalRicciNegative_iff_unit x).mp hx.2
  have hnear : ∀ᶠ y : E in 𝓝 x, ∀ v ∈ sphere (0 : E) 1,
      0 < M.g y v v ∨ M.ricci y v v < 0 := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hg := M.continuousAt_g_diag_joint hxU v
    have hr := M.continuousAt_ricci_diag_joint hxU v
    by_cases hp : 0 < M.g x v v
    · exact (continuousAt_const.eventually_lt hg hp).mono fun p h => Or.inl h
    · have hn := hunit v hv (le_of_not_gt hp)
      exact (hr.eventually_lt continuousAt_const hn).mono fun p h => Or.inr h
  filter_upwards [M.isOpen_U.mem_nhds hxU, hnear] with y hyU hy
  refine ⟨hyU, (M.causalRicciNegative_iff_unit y).mpr ?_⟩
  intro v hv hc
  rcases hy v hv with hp | hn
  · exact False.elim ((not_lt_of_ge hc) hp)
  · exact hn

end LorentzMetricC2

namespace LorentzMetric
/-- Actual smooth metric application through its proved same-tensor C2 lowering. -/
theorem isOpen_strictNegativeCausalRicciRegion (M : LorentzMetric E) :
    IsOpen {x | x ∈ M.U ∧ ∀ v : E, v ≠ 0 → M.g x v v ≤ 0 → M.ricci x v v < 0} := by
  simpa only [LorentzMetricC2.strictNegativeCausalRicciRegion,
    M.toC2_U, M.toC2_g, M.toC2_ricci] using M.toC2.isOpen_strictNegativeCausalRicciRegion

end LorentzMetric
end SingularityLab.Geometry
