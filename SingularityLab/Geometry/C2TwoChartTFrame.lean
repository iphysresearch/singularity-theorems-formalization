import SingularityLab.Geometry.C2TwoChartPair

/-!
# SG-20 (controls): the timelike control frame of the two-chart space-time

Along `gamma` (crossing the chart switch) the physical screen `tPhys = (e₁/a(s), e₂, e₃)`, read in
preferred charts (`tFrame = physField gamma tPhys`), is an actual parallel orthonormal frame:
parallel (the `covD` computations of `C2TwoChartCov` through `isParallelAlong_physField`), unit
timelike velocity (`gA_gamma`), orthogonal to the velocity and orthonormal (`gA_physField` with the
strict metric).  No Jacobi or matrix statement is made here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem tPhys_zero : tPhys 0 = fun s => (StrictC2.a s)⁻¹ • (StrictC2.ev 1 : E4) :=
  funext fun s => by simp [tPhys]

theorem tPhys_one : tPhys 1 = fun _ => (StrictC2.ev 2 : E4) :=
  funext fun _ => by simp [tPhys]

theorem tPhys_two : tPhys 2 = fun _ => (StrictC2.ev 3 : E4) :=
  funext fun _ => by simp [tPhys]

theorem differentiableAt_tPhys (i : Fin 3) (t : ℝ) : DifferentiableAt ℝ (tPhys i) t := by
  fin_cases i
  · show DifferentiableAt ℝ (tPhys 0) t
    rw [tPhys_zero]
    exact ((hasDerivAt_invA t).smul_const (StrictC2.ev 1)).differentiableAt
  · show DifferentiableAt ℝ (tPhys 1) t
    rw [tPhys_one]
    exact differentiableAt_const _
  · show DifferentiableAt ℝ (tPhys 2) t
    rw [tPhys_two]
    exact differentiableAt_const _

/-- Every physical screen field is parallel along `s e₀` for the strict metric. -/
theorem covD_gam_tPhys (i : Fin 3) (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (tPhys i) t = 0 := by
  fin_cases i
  · show StrictC2.metric.covD StrictC2.gam (tPhys 0) t = 0
    rw [tPhys_zero]
    exact covD_gam_invA t
  · show StrictC2.metric.covD StrictC2.gam (tPhys 1) t = 0
    rw [tPhys_one]
    exact covD_gam_const (v := StrictC2.ev 2) (by simp [StrictC2.ev]) t
  · show StrictC2.metric.covD StrictC2.gam (tPhys 2) t = 0
    rw [tPhys_two]
    exact covD_gam_const (v := StrictC2.ev 3) (by simp [StrictC2.ev]) t

/-- The actual (cross-chart) screen fields are parallel on all of `ℝ`. -/
theorem tFrame_parallel (i : Fin 3) : S.IsParallelAlong gamma (tFrame i) univ := by
  show S.IsParallelAlong gamma (physField gamma (tPhys i)) univ
  refine isParallelAlong_physField (fun t _ => gamma_curveDiff t)
    (fun t _ => differentiableAt_tPhys i t) (fun t _ => ?_)
  rw [H_comp_gamma]
  exact covD_gam_tPhys i t

/-- The screen is orthogonal to the actual velocity. -/
theorem gA_vel_tFrame (i : Fin 3) (s : ℝ) : S.gA gamma (vel gamma) (tFrame i) s = 0 := by
  rw [vel_gamma_eq]
  show S.gA gamma (physField gamma (fun _ => StrictC2.ev 0)) (physField gamma (tPhys i)) s = 0
  rw [gA_physField, StrictC2.g_apply]
  fin_cases i <;> simp [tPhys, StrictC2.ev]

/-- The screen is orthonormal for the actual pairing. -/
theorem gA_tFrame (i j : Fin 3) (s : ℝ) :
    S.gA gamma (tFrame i) (tFrame j) s = if i = j then 1 else 0 := by
  show S.gA gamma (physField gamma (tPhys i)) (physField gamma (tPhys j)) s = _
  rw [gA_physField, StrictC2.g_apply]
  rw [H_gamma_zero]
  have ha := (StrictC2.a_pos s).ne'
  fin_cases i <;> fin_cases j <;> simp [tPhys, StrictC2.ev, Fin.ext_iff]; field_simp

/-- **The timelike control frame** is an actual parallel orthonormal frame along `gamma` on `ℝ`. -/
theorem tFrame_isTimelikeFrame : S.IsTimelikeFrameAlong gamma tFrame univ :=
  ⟨gamma_isSpacetimeGeodesic, tFrame_parallel, fun s _ => gA_gamma s,
    fun s _ i => gA_vel_tFrame i s, fun s _ i j => gA_tFrame i j s⟩

end TwoChart

end SingularityLab.Geometry
