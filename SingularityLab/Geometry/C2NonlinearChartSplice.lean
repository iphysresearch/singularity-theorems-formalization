import SingularityLab.Geometry.C2EmbeddedExpansionCompatibility
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Quantitative nonlinear atlas-junction mismatch

This proves an actual chart mismatch is o(s²) when the two correction vectors correspond by
actual tangent transport. It is only a local estimate, not a constructed timelike connection.
The finite-chart repair and negative-density preservation remain separate obligations.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Strict differentiability controls a quadratic perturbation of a moving base point.
Only continuity of the base curve is needed. No derivative of a pointwise identity is used. -/
theorem c2_strictFDeriv_quadratic_shift {f : E → F} {L : E →L[ℝ] F}
    {a : ℝ → E} (hf : HasStrictFDerivAt f L (a 0)) (ha : ContinuousAt a 0)
    (c : ℝ) (v : E) :
    (fun s : ℝ => f (a s + (s ^ 2 * c) • v) - f (a s) -
      (s ^ 2 * c) • L v) =o[𝓝 0] (fun s : ℝ => s ^ 2) := by
  have hshift : ContinuousAt (fun s : ℝ => a s + (s ^ 2 * c) • v) 0 :=
    ha.add (((continuousAt_id.pow 2).mul continuousAt_const).smul continuousAt_const)
  have hpair : Tendsto (fun s : ℝ => (a s + (s ^ 2 * c) • v, a s))
      (𝓝 0) (𝓝 (a 0, a 0)) := by
    simpa only [ContinuousAt, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_smul, add_zero]
      using hshift.prodMk ha
  have h := hf.isLittleO.comp_tendsto hpair
  have hcomp :
      (fun s : ℝ => f (a s + (s ^ 2 * c) • v) - f (a s) -
        (s ^ 2 * c) • L v) =o[𝓝 0] (fun s : ℝ => (s ^ 2 * c) • v) := by
    simpa only [Function.comp_def, add_sub_cancel_left, map_smul] using h
  apply isLittleO_iff.mpr
  intro ε hε
  let C : ℝ := |c| * ‖v‖
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg c) (norm_nonneg v)
  have hC1 : 0 < C + 1 := by linarith
  have he : 0 < ε / (C + 1) := div_pos hε hC1
  have hscale : ε / (C + 1) * C ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hC1).mpr
    nlinarith
  filter_upwards [(isLittleO_iff.mp hcomp) he] with s hs
  have hnorm : ‖(s ^ 2 * c) • v‖ = s ^ 2 * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    dsimp [C]
    ring
  calc
    _ ≤ (ε / (C + 1)) * (s ^ 2 * C) := by rwa [hnorm] at hs
    _ = (ε / (C + 1) * C) * s ^ 2 := by ring
    _ ≤ ε * s ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg s)
    _ = ε * ‖s ^ 2‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual mismatch between correcting before and after a nonlinear atlas transition,
with the correction vector transported by the actual tangent derivative at the junction. -/
noncomputable def c2ChartSpliceError (e e' : OpenPartialHomeomorph X E) (x : X)
    (a : ℝ → E) (c : ℝ) (v : E) (s : ℝ) : E :=
  transition e e' (a s + (s ^ 2 * c) • v) - transition e e' (a s) -
    (s ^ 2 * c) • trD e e' x v

theorem c2ChartSpliceError_isLittleO {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {a : ℝ → E}
    (ha : ContinuousAt a 0) (ha0 : a 0 = e x) (c : ℝ) (v : E) :
    c2ChartSpliceError e e' x a c v =o[𝓝 0] (fun s : ℝ => s ^ 2) := by
  have hstrict : HasStrictFDerivAt (transition e e') (trD e e' x) (a 0) := by
    rw [ha0]
    exact (transition_contDiffAt he he' (mem_transition_source hx hx')).hasStrictFDerivAt (by simp)
  exact c2_strictFDeriv_quadratic_shift hstrict ha c v

/-- Explicit local inequality, stronger than merely saying that the second jets agree. -/
theorem c2ChartSpliceError_small {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {a : ℝ → E}
    (ha : ContinuousAt a 0) (ha0 : a 0 = e x) (c : ℝ) (v : E) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ →
      ‖c2ChartSpliceError e e' x a c v s‖ ≤ ε * s ^ 2 := by
  intro ε hε
  have h := (isLittleO_iff.mp (c2ChartSpliceError_isLittleO he he' hx hx' ha ha0 c v)) hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hm : s ∈ Metric.ball (0 : ℝ) δ := by simpa only [Metric.mem_ball, Real.dist_eq,
    sub_zero] using hs
  simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] using hsub hm

end SingularityLab.Geometry
