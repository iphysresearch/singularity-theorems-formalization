import SingularityLab.Geometry.C2TwoChartPair

/-!
# SG-20 (controls): the null control frame of the two-chart space-time

Along `gammaN` (crossing the chart switch) the physical screen `nPhys = (e₁/a(s), e₃)` and the
physical auxiliary null `(e₀ − e₂)/2`, read in preferred charts, form an actual parallel null
frame with the actual velocity `k = e₀ + e₂`: parallel (the `covD` computations of
`C2TwoChartCov` through `isParallelAlong_physField`), `g(k,k) = 0` (`gA_gammaN`), `g(k,l) = −1`,
`g(l,l) = 0`, `k ⊥ screen`, `l ⊥ screen`, screen orthonormal (`gA_physField` with the strict
metric).  No Jacobi or matrix statement is made here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem nFrame_eq (i : Fin 2) : nFrame i = physField gammaN (nPhys i) := rfl

theorem nAux_eq :
    nAux = physField gammaN (fun _ => (1 / 2 : ℝ) • (StrictC2.ev 0 - StrictC2.ev 2)) := rfl

theorem nPhys_zero : nPhys 0 = fun s => (StrictC2.a s)⁻¹ • (StrictC2.ev 1 : E4) :=
  funext fun s => by simp [nPhys]

theorem nPhys_one : nPhys 1 = fun _ => (StrictC2.ev 3 : E4) :=
  funext fun _ => by simp [nPhys]

theorem differentiableAt_nPhys (i : Fin 2) (t : ℝ) : DifferentiableAt ℝ (nPhys i) t := by
  fin_cases i
  · show DifferentiableAt ℝ (nPhys 0) t
    rw [nPhys_zero]
    exact ((hasDerivAt_invA t).smul_const (StrictC2.ev 1)).differentiableAt
  · show DifferentiableAt ℝ (nPhys 1) t
    rw [nPhys_one]
    exact differentiableAt_const _

/-- Every physical screen field is parallel along `s (e₀ + e₂)` for the strict metric. -/
theorem covD_null_nPhys (i : Fin 2) (t : ℝ) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4)) (nPhys i) t =
      0 := by
  fin_cases i
  · show StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4)) (nPhys 0) t = 0
    rw [nPhys_zero]
    exact covD_null_invA t
  · show StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4)) (nPhys 1) t = 0
    rw [nPhys_one]
    exact covD_null_const (v := StrictC2.ev 3) (by simp [StrictC2.ev]) t

/-- The actual (cross-chart) screen fields are parallel on all of `ℝ`. -/
theorem nFrame_parallel (i : Fin 2) : S.IsParallelAlong gammaN (nFrame i) univ := by
  rw [nFrame_eq i]
  refine isParallelAlong_physField (fun t _ => gammaN_curveDiff t)
    (fun t _ => differentiableAt_nPhys i t) (fun t _ => ?_)
  rw [H_comp_gammaN]
  exact covD_null_nPhys i t

/-- The auxiliary null field is parallel on all of `ℝ`. -/
theorem nAux_parallel : S.IsParallelAlong gammaN nAux univ := by
  rw [nAux_eq]
  refine isParallelAlong_physField (fun t _ => gammaN_curveDiff t)
    (fun t _ => differentiableAt_const _) (fun t _ => ?_)
  rw [H_comp_gammaN]
  exact covD_null_const (v := (1 / 2 : ℝ) • (StrictC2.ev 0 - StrictC2.ev 2))
    (by simp [StrictC2.ev]) t

/-- The screen is orthogonal to the actual velocity. -/
theorem gA_vel_nFrame (i : Fin 2) (s : ℝ) : S.gA gammaN (vel gammaN) (nFrame i) s = 0 := by
  rw [vel_gammaN_eq, nFrame_eq i, gA_physField, StrictC2.g_apply]
  fin_cases i <;> simp [nPhys, StrictC2.ev]

/-- The screen is orthogonal to the auxiliary null. -/
theorem gA_nAux_nFrame (i : Fin 2) (s : ℝ) : S.gA gammaN nAux (nFrame i) s = 0 := by
  rw [nAux_eq, nFrame_eq i, gA_physField, StrictC2.g_apply]
  fin_cases i <;> simp [nPhys, StrictC2.ev]

/-- `g(k, l) = −1` for the actual velocity `k` and the auxiliary null `l`. -/
theorem gA_vel_nAux (s : ℝ) : S.gA gammaN (vel gammaN) nAux s = -1 := by
  rw [vel_gammaN_eq, nAux_eq, gA_physField, StrictC2.g_apply]
  simp [StrictC2.ev]; norm_num

/-- `g(l, l) = 0`. -/
theorem gA_nAux_nAux (s : ℝ) : S.gA gammaN nAux nAux s = 0 := by
  rw [nAux_eq, gA_physField, StrictC2.g_apply]
  simp [StrictC2.ev]

/-- The screen is orthonormal for the actual pairing. -/
theorem gA_nFrame (i j : Fin 2) (s : ℝ) :
    S.gA gammaN (nFrame i) (nFrame j) s = if i = j then 1 else 0 := by
  rw [nFrame_eq i, nFrame_eq j, gA_physField, StrictC2.g_apply, H_gammaN_zero]
  have ha := (StrictC2.a_pos s).ne'
  fin_cases i <;> fin_cases j <;> simp [nPhys, StrictC2.ev, Fin.ext_iff]; field_simp

/-- **The null control frame** is an actual parallel null frame `(k, l, e)` along `gammaN` on `ℝ`. -/
theorem nFrame_isNullFrame : S.IsNullFrameAlong gammaN nAux nFrame univ :=
  ⟨gammaN_isSpacetimeGeodesic, nAux_parallel, nFrame_parallel, fun s _ => gA_gammaN s,
    fun s _ => gA_nAux_nAux s, fun s _ => gA_vel_nAux s, fun s _ i => gA_vel_nFrame i s,
    fun s _ i => gA_nAux_nFrame i s, fun s _ i j => gA_nFrame i j s⟩

end TwoChart

end SingularityLab.Geometry
