import SingularityLab.Geometry.C2TwoChartMatrix
import SingularityLab.Geometry.C2AlongMain

/-!
# SG-20 controls: timelike and null controls and the two forced negative controls

On the SG-19 strict two-chart space-time `TwoChart.S` (same carrier, atlas, strict `C²` metric),
along `gamma` (timelike) and `gammaN` (null), both crossing the chart switch.  Every matrix
equation, uniqueness identification and point-source family is obtained by **applying the general
SG-20 theorems** (`tidal_timelike`, `tidal_null`, `point_source`, `IsJacobiAlong.eqOn`,
`tidalA_trace_*`) to the actual control frames and fields; the explicit entries come from
`C2TwoChartMatrix`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem finrank_E4_t : Module.finrank ℝ E4 = 3 + 1 := by simp

theorem finrank_E4_n : Module.finrank ℝ E4 = 2 + 1 + 1 := by simp

theorem tJcol_perp0 (j : Fin 3) : S.gA gamma (vel gamma) (tJcol j) 0 = 0 := by
  rw [vel_gamma_eq, tJcol_eq, gA_physField, StrictC2.g_apply]
  fin_cases j <;> simp [StrictC2.ev]

theorem tJcol_perp1 (j : Fin 3) : S.gA gamma (vel gamma) (S.covDA gamma (tJcol j)) 0 = 0 := by
  rw [vel_gamma_eq, covDA_tJcol, gA_physField, StrictC2.g_apply]
  fin_cases j <;> simp [StrictC2.ev]

theorem nJcol_perp0 (j : Fin 2) : S.gA gammaN (vel gammaN) (nJcol j) 0 = 0 := by
  rw [vel_gammaN_eq, nJcol_eq, gA_physField, StrictC2.g_apply]
  fin_cases j <;> simp [StrictC2.ev]

theorem nJcol_perp1 (j : Fin 2) :
    S.gA gammaN (vel gammaN) (S.covDA gammaN (nJcol j)) 0 = 0 := by
  rw [vel_gammaN_eq, covDA_nJcol, gA_physField, StrictC2.g_apply]
  fin_cases j <;> simp [StrictC2.ev]

/-- Matrix equations for the explicit timelike columns (general tidal bridge applied). -/
theorem tJcol_matrix :
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame tJcol)
      (S.jacobiMatA' gamma tFrame tJcol s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame tJcol)
      (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame tJcol s)) s) := by
  obtain ⟨-, hA, hP⟩ := (S.tidal_timelike 3 finrank_E4_t gamma univ tFrame
    tFrame_isTimelikeFrame).2.2.2 tJcol tJcol_isJacobi 0 (mem_univ 0) tJcol_perp0 tJcol_perp1
  exact ⟨fun s => hA s (mem_univ s), fun s => hP s (mem_univ s)⟩

theorem nJcol_matrix :
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gammaN nFrame nJcol)
      (S.jacobiMatA' gammaN nFrame nJcol s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gammaN nFrame nJcol)
      (-(S.tidalA gammaN nFrame s * S.jacobiMatA gammaN nFrame nJcol s)) s) := by
  obtain ⟨-, hA, hP⟩ := (S.tidal_null 2 finrank_E4_n gammaN univ nAux nFrame
    nFrame_isNullFrame).2.2.2 nJcol nJcol_isJacobi 0 (mem_univ 0) nJcol_perp0 nJcol_perp1
  exact ⟨fun s => hA s (mem_univ s), fun s => hP s (mem_univ s)⟩

theorem ricA_gamma_value (s : ℝ) : S.ricA gamma s = -(6 * |s|) / (1 + |s| ^ 3) :=
  (S.tidalA_trace_timelike tFrame_isTimelikeFrame finrank_E4_t (mem_univ s)).symm.trans
    (tidalA_gamma_trace s)

theorem tidalA_gammaN_trace (s : ℝ) :
    (S.tidalA gammaN nFrame s).trace = -(6 * |s|) / (1 + |s| ^ 3) := by
  rw [tidalA_gammaN, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp [StrictC2.dda, StrictC2.a, neg_div]

/-- **§5.1 timelike control.** -/
theorem control_timelike :
    S.IsTimelikeFrameAlong gamma tFrame univ ∧
    S.IsJacobiAlong gamma tJ univ ∧ tJ 0 = StrictC2.ev 1 ∧ S.covDA gamma tJ 0 = 0 ∧
    (∀ s : ℝ, S.covDA gamma tJ s =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s) ∧
    (∀ J : ℝ → E4, S.IsJacobiAlong gamma J univ → J 0 = StrictC2.ev 1 → S.covDA gamma J 0 = 0 →
      EqOn J tJ univ) ∧
    (∀ (s : ℝ) (i : Fin 3), S.gA gamma (tFrame i) tJ s = if i = 0 then StrictC2.a s else 0) ∧
    (∀ (s : ℝ) (i : Fin 3),
      S.gA gamma (tFrame i) (S.covDA gamma tJ) s = if i = 0 then StrictC2.da s else 0) ∧
    (∀ s : ℝ, S.tidalA gamma tFrame s =
      Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0, 0]) ∧
    (∀ s : ℝ, (S.tidalA gamma tFrame s).trace = -(6 * |s|) / (1 + |s| ^ 3)) ∧
    (∀ s : ℝ, S.ricA gamma s = -(6 * |s|) / (1 + |s| ^ 3)) ∧
    S.tidalA gamma tFrame 1 0 0 = -3 ∧
    (∀ j, S.IsJacobiAlong gamma (tJcol j) univ) ∧
    (∀ s : ℝ, S.jacobiMatA gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.a s, 1, 1]) ∧
    (∀ s : ℝ, S.jacobiMatA' gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.da s, 0, 0]) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame tJcol)
      (S.jacobiMatA' gamma tFrame tJcol s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame tJcol)
      (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame tJcol s)) s) ∧
    ∃ J : Fin 3 → ℝ → E4, (∀ j, S.IsJacobiAlong gamma (J j) univ) ∧
      S.jacobiMatA gamma tFrame J 0 = 0 ∧ S.jacobiMatA' gamma tFrame J 0 = 1 ∧
      (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame J)
        (S.jacobiMatA' gamma tFrame J s) s) ∧
      (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame J)
        (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame J s)) s) := by
  obtain ⟨J, hJ, -, -, hA0, hP0, hA, hP, -, -⟩ :=
    S.point_source.1 3 finrank_E4_t gamma univ tFrame tFrame_isTimelikeFrame 0 (mem_univ 0)
  exact ⟨tFrame_isTimelikeFrame, tJ_isJacobi, tJ_zero, covDA_tJ_zero, covDA_tJ, tJ_unique,
    gA_tFrame_tJ, gA_tFrame_covDA_tJ, tidalA_gamma, tidalA_gamma_trace, ricA_gamma_value,
    tidalA_gamma_one, tJcol_isJacobi, jacobiMatA_gamma, jacobiMatA'_gamma, tJcol_matrix.1,
    tJcol_matrix.2, J, hJ, hA0, hP0, fun s => hA s (mem_univ s), fun s => hP s (mem_univ s)⟩

/-- **§5.2 null control.** -/
theorem control_null :
    S.IsSpacetimeGeodesic gammaN univ ∧
    (∀ s : ℝ, vel (E := E4) gammaN s =
      physField gammaN (fun _ => StrictC2.ev 0 + StrictC2.ev 2) s) ∧
    (∀ s : ℝ, vel (E := E4) gammaN s ≠ 0) ∧
    (∀ s : ℝ, S.gA gammaN (vel gammaN) (vel gammaN) s = 0) ∧
    (∀ s : ℝ, -1 < s → s < 1 → gammaN s ∈ eMinus.source ∧ gammaN s ∈ ePlus.source) ∧
    gammaN 2 ∉ eMinus.source ∧ gammaN (-2) ∉ ePlus.source ∧
    S.IsNullFrameAlong gammaN nAux nFrame univ ∧
    S.IsJacobiAlong gammaN nJ univ ∧ nJ 0 = StrictC2.ev 1 ∧ S.covDA gammaN nJ 0 = 0 ∧
    (∀ s : ℝ, S.covDA gammaN nJ s =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s) ∧
    (∀ J : ℝ → E4, S.IsJacobiAlong gammaN J univ → J 0 = StrictC2.ev 1 →
      S.covDA gammaN J 0 = 0 → EqOn J nJ univ) ∧
    (∀ (s : ℝ) (i : Fin 2), S.gA gammaN (nFrame i) nJ s = if i = 0 then StrictC2.a s else 0) ∧
    (∀ (s : ℝ) (i : Fin 2),
      S.gA gammaN (nFrame i) (S.covDA gammaN nJ) s = if i = 0 then StrictC2.da s else 0) ∧
    (∀ s : ℝ, S.tidalA gammaN nFrame s = Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0]) ∧
    (∀ s : ℝ, (S.tidalA gammaN nFrame s).trace = S.ricA gammaN s) ∧
    (∀ s : ℝ, S.ricA gammaN s = -(6 * |s|) / (1 + |s| ^ 3)) ∧
    (∀ j, S.IsJacobiAlong gammaN (nJcol j) univ) ∧
    (∀ s : ℝ, S.jacobiMatA gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.a s, 1]) ∧
    (∀ s : ℝ, S.jacobiMatA' gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.da s, 0]) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gammaN nFrame nJcol)
      (S.jacobiMatA' gammaN nFrame nJcol s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gammaN nFrame nJcol)
      (-(S.tidalA gammaN nFrame s * S.jacobiMatA gammaN nFrame nJcol s)) s) ∧
    ∃ J : Fin 2 → ℝ → E4, (∀ j, S.IsJacobiAlong gammaN (J j) univ) ∧
      S.jacobiMatA gammaN nFrame J 0 = 0 ∧ S.jacobiMatA' gammaN nFrame J 0 = 1 ∧
      (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gammaN nFrame J)
        (S.jacobiMatA' gammaN nFrame J s) s) ∧
      (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gammaN nFrame J)
        (-(S.tidalA gammaN nFrame s * S.jacobiMatA gammaN nFrame J s)) s) := by
  obtain ⟨J, hJ, -, -, hA0, hP0, hA, hP, -, -⟩ :=
    S.point_source.2 2 finrank_E4_n gammaN univ nAux nFrame nFrame_isNullFrame 0 (mem_univ 0)
  have htr : ∀ s : ℝ, (S.tidalA gammaN nFrame s).trace = S.ricA gammaN s := fun s =>
    S.tidalA_trace_null nFrame_isNullFrame finrank_E4_n (mem_univ s)
  exact ⟨gammaN_isSpacetimeGeodesic, vel_gammaN_phys, vel_gammaN_ne_zero, gA_gammaN,
    fun s h1 h2 => ⟨gammaN_mem_eMinus h2, gammaN_mem_ePlus h1⟩,
    gammaN_not_mem_eMinus (by norm_num), gammaN_not_mem_ePlus (by norm_num), nFrame_isNullFrame,
    nJ_isJacobi, nJ_zero, covDA_nJ_zero, covDA_nJ, nJ_unique, gA_nFrame_nJ, gA_nFrame_covDA_nJ,
    tidalA_gammaN, htr, fun s => (htr s).symm.trans (tidalA_gammaN_trace s), nJcol_isJacobi,
    jacobiMatA_gammaN, jacobiMatA'_gammaN, nJcol_matrix.1, nJcol_matrix.2,
    J, hJ, hA0, hP0, fun s => hA s (mem_univ s), fun s => hP s (mem_univ s)⟩

theorem trace_gamma_fun :
    (fun s : ℝ => (S.tidalA gamma tFrame s).trace) =
      fun s => StrictC2.metric.ricci (s • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) :=
  funext fun s =>
    (S.tidalA_trace_timelike tFrame_isTimelikeFrame finrank_E4_t (mem_univ s)).trans
      (ricA_gamma_eq s)

/-- **§5.3 (1) negative control**: actual `tr K = Ric(γ',γ')` = SG-17 strict `Ric₀₀`, continuous,
not differentiable at `0`, while the frame/Jacobi/matrix theory holds on `ℝ`. -/
theorem negative_trace :
    (∀ s : ℝ, (S.tidalA gamma tFrame s).trace = S.ricA gamma s) ∧
    (∀ s : ℝ, S.ricA gamma s =
      StrictC2.metric.ricci (s • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0)) ∧
    Continuous (fun s : ℝ => (S.tidalA gamma tFrame s).trace) ∧
    ¬ DifferentiableAt ℝ (fun s : ℝ => (S.tidalA gamma tFrame s).trace) 0 ∧
    S.IsTimelikeFrameAlong gamma tFrame univ ∧ (∀ j, S.IsJacobiAlong gamma (tJcol j) univ) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame tJcol)
      (S.jacobiMatA' gamma tFrame tJcol s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame tJcol)
      (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame tJcol s)) s) := by
  refine ⟨fun s => S.tidalA_trace_timelike tFrame_isTimelikeFrame finrank_E4_t (mem_univ s),
    ricA_gamma_eq, ?_, ?_, tFrame_isTimelikeFrame, tJcol_isJacobi, tJcol_matrix.1,
    tJcol_matrix.2⟩
  · rw [trace_gamma_fun]; exact StrictC2.continuous_ricci_line
  · rw [trace_gamma_fun]; exact StrictC2.not_differentiableAt_ricci_line

/-- **§5.3 (2) negative control**: the actual tangent of `gamma` is parallel on `ℝ` with
differentiable fixed-chart representatives, but its raw preferred reading is not differentiable at
`0`. -/
theorem negative_velocity :
    S.IsParallelAlong gamma (vel gamma) univ ∧
    (∀ s : ℝ, vel (E := E4) gamma s = physField gamma (fun _ => StrictC2.ev 0) s) ∧
    (∀ s : ℝ, vel (E := E4) gamma s =
      if s < 0 then StrictC2.ev 0 else StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
    (∀ (e : OpenPartialHomeomorph Carrier E4), e ∈ atlas E4 Carrier → ∀ s : ℝ,
      gamma s ∈ e.source → DifferentiableAt ℝ (rep e gamma (vel gamma)) s) ∧
    ¬ DifferentiableAt ℝ (vel (E := E4) gamma) 0 := by
  have hpar := gamma_isSpacetimeGeodesic.parallel_vel S
  exact ⟨hpar, vel_gamma_phys, vel_gamma, fun e he s hs =>
    (LorentzSpacetimeC2.alongDiffAt_iff_chart (gamma_curveDiff s) he hs).1 (hpar s (mem_univ s)).1,
    not_differentiableAt_vel_gamma⟩

end TwoChart

end SingularityLab.Geometry
