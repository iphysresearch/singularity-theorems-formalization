import SingularityLab.Geometry.C2TwoChartJacobi
import SingularityLab.Geometry.C2AlongFrame

/-!
# SG-20 (controls): explicit tidal and Jacobi matrices of the two-chart controls

All entries are actual pairings `S.gA` of preferred readings of physical fields, evaluated through
`gA_physField` / `riemA_physField` (same strict metric, same constructed `Γ`, same curvature):

* timelike (`gamma`, frame `tFrame`): `K = diag(−a''/a, 0, 0)`, the column of `tJ` is `(a,0,0)`,
  of `D_t tJ` is `(a',0,0)`; for `tJcol`: `A = diag(a,1,1)`, `P = diag(a',0,0)`; `tr K = −6|s|/(1+|s|³)`;
* null (`gammaN`, screen `nFrame`): `K = diag(−a''/a, 0)`, columns `(a,0)`, `(a',0)`,
  `A = diag(a,1)`, `P = diag(a',0)`;
* the actual `Ric(γ',γ')` along `gamma` is the SG-17 strict `Ric₀₀` along `s e₀` (identified through
  the actual Ricci pullback law, not through the trace), hence continuous and not differentiable
  at `0`; the actual tangent of `gamma` has a non-differentiable raw preferred reading at `0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem riemA_physField_fun (γ : ℝ → Carrier) (u v w : ℝ → E4) :
    S.riemA γ (physField γ u) (physField γ v) (physField γ w) =
      physField γ (fun r => StrictC2.metric.riem (H (γ r)) (u r) (v r) (w r)) :=
  funext (riemA_physField γ u v w)

theorem physField_zero_fun (γ : ℝ → Carrier) : physField γ (fun _ => (0 : E4)) = fun _ => 0 :=
  funext fun s => (physField_eq_zero_iff γ _ s).2 rfl

theorem riem_smul_first (c : ℝ) (y u v w : E4) :
    StrictC2.metric.riem y (c • u) v w = c • StrictC2.metric.riem y u v w := by
  have h := (StrictC2.metric.riemOp y v w).map_smul c u
  simpa only [LorentzMetricC2.riemOp_apply] using h

/-! ### Timelike -/

theorem riem_tPhys (s : ℝ) (j : Fin 3) (y : E4) :
    StrictC2.metric.riem y (tPhys j s) (StrictC2.ev 0) (StrictC2.ev 0) =
      ![((StrictC2.a s)⁻¹ * -(StrictC2.dda (y 0) / StrictC2.a (y 0))) • (StrictC2.ev 1 : E4),
        0, 0] j := by
  fin_cases j
  · show StrictC2.metric.riem y ((StrictC2.a s)⁻¹ • StrictC2.ev 1) (StrictC2.ev 0)
      (StrictC2.ev 0) = _
    rw [riem_smul_first _, riem_e1_e0_e0, smul_smul]; rfl
  · exact riem_u_e0_e0 _ _ (by simp [tPhys, StrictC2.ev]) (by simp [tPhys, StrictC2.ev])
  · exact riem_u_e0_e0 _ _ (by simp [tPhys, StrictC2.ev]) (by simp [tPhys, StrictC2.ev])

/-- **The full actual tidal matrix of the timelike control** is `diag(−a''/a, 0, 0)`. -/
theorem tidalA_gamma (s : ℝ) :
    S.tidalA gamma tFrame s = Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0, 0] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.tidalA, tFrame]
  rw [vel_gamma_eq, riemA_physField_fun, gA_physField, riem_tPhys, StrictC2.g_apply,
    H_gamma_zero]
  fin_cases i <;> fin_cases j <;> simp [tPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

theorem tidalA_gamma_trace (s : ℝ) :
    (S.tidalA gamma tFrame s).trace = -(6 * |s|) / (1 + |s| ^ 3) := by
  rw [tidalA_gamma, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp [StrictC2.dda, StrictC2.a, neg_div]

theorem tidalA_gamma_one : S.tidalA gamma tFrame 1 0 0 = -3 := by
  rw [tidalA_gamma]
  norm_num [Matrix.diagonal, StrictC2.dda, StrictC2.a]

theorem gA_tFrame_tJ (s : ℝ) (i : Fin 3) :
    S.gA gamma (tFrame i) tJ s = if i = 0 then StrictC2.a s else 0 := by
  have ha := (StrictC2.a_pos s).ne'
  simp only [tFrame, tJ_eq]
  rw [gA_physField, StrictC2.g_apply, H_gamma_zero]
  fin_cases i <;> simp [tPhys, StrictC2.ev]
  field_simp

theorem gA_tFrame_covDA_tJ (s : ℝ) (i : Fin 3) :
    S.gA gamma (tFrame i) (S.covDA gamma tJ) s = if i = 0 then StrictC2.da s else 0 := by
  have ha := (StrictC2.a_pos s).ne'
  simp only [tFrame]
  rw [tJ_eq, covDA_gamma_eq_e1, gA_physField, StrictC2.g_apply, H_gamma_zero]
  fin_cases i <;> simp [tPhys, StrictC2.ev]
  field_simp

theorem covDA_tJcol (j : Fin 3) :
    S.covDA gamma (tJcol j) =
      physField gamma (fun r => ![(StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4), 0, 0] j) := by
  fin_cases j
  · show S.covDA gamma (tJcol 0) = _
    rw [tJcol_zero, tJ_eq, covDA_gamma_eq_e1]; rfl
  · show S.covDA gamma (tJcol 1) = _
    rw [tJcol_eq]
    exact (covDA_gamma_eq_const (v := StrictC2.ev 2) (by simp [StrictC2.ev])).trans
      (physField_zero_fun gamma).symm
  · show S.covDA gamma (tJcol 2) = _
    rw [tJcol_eq]
    exact (covDA_gamma_eq_const (v := StrictC2.ev 3) (by simp [StrictC2.ev])).trans
      (physField_zero_fun gamma).symm

theorem jacobiMatA_gamma (s : ℝ) :
    S.jacobiMatA gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.a s, 1, 1] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.jacobiMatA, tFrame]
  rw [tJcol_eq, gA_physField, StrictC2.g_apply, H_gamma_zero]
  fin_cases i <;> fin_cases j <;> simp [tPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

theorem jacobiMatA'_gamma (s : ℝ) :
    S.jacobiMatA' gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.da s, 0, 0] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.jacobiMatA', tFrame]
  rw [covDA_tJcol, gA_physField, StrictC2.g_apply, H_gamma_zero]
  fin_cases i <;> fin_cases j <;> simp [tPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

/-! ### Null -/

theorem riem_nPhys (s : ℝ) (j : Fin 2) (y : E4) :
    StrictC2.metric.riem y (nPhys j s) (StrictC2.ev 0 + StrictC2.ev 2)
        (StrictC2.ev 0 + StrictC2.ev 2) =
      ![((StrictC2.a s)⁻¹ * -(StrictC2.dda (y 0) / StrictC2.a (y 0))) • (StrictC2.ev 1 : E4),
        0] j := by
  fin_cases j
  · show StrictC2.metric.riem y ((StrictC2.a s)⁻¹ • StrictC2.ev 1) _ _ = _
    rw [riem_smul_first _, riem_e1_null_null, smul_smul]; rfl
  · exact riem_u_null_null _ _ (by simp [nPhys, StrictC2.ev]) (by simp [nPhys, StrictC2.ev])

/-- **The full actual tidal matrix of the null control** is `diag(−a''/a, 0)`. -/
theorem tidalA_gammaN (s : ℝ) :
    S.tidalA gammaN nFrame s = Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.tidalA, nFrame]
  rw [vel_gammaN_eq, riemA_physField_fun, gA_physField, riem_nPhys, StrictC2.g_apply,
    H_gammaN_zero]
  fin_cases i <;> fin_cases j <;> simp [nPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

theorem gA_nFrame_nJ (s : ℝ) (i : Fin 2) :
    S.gA gammaN (nFrame i) nJ s = if i = 0 then StrictC2.a s else 0 := by
  have ha := (StrictC2.a_pos s).ne'
  simp only [nFrame, nJ_eq]
  rw [gA_physField, StrictC2.g_apply, H_gammaN_zero]
  fin_cases i <;> simp [nPhys, StrictC2.ev]
  field_simp

theorem gA_nFrame_covDA_nJ (s : ℝ) (i : Fin 2) :
    S.gA gammaN (nFrame i) (S.covDA gammaN nJ) s = if i = 0 then StrictC2.da s else 0 := by
  have ha := (StrictC2.a_pos s).ne'
  simp only [nFrame]
  rw [nJ_eq, covDA_gammaN_eq_e1, gA_physField, StrictC2.g_apply, H_gammaN_zero]
  fin_cases i <;> simp [nPhys, StrictC2.ev]
  field_simp

theorem covDA_nJcol (j : Fin 2) :
    S.covDA gammaN (nJcol j) =
      physField gammaN (fun r => ![(StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4), 0] j) := by
  fin_cases j
  · show S.covDA gammaN (nJcol 0) = _
    rw [nJcol_zero, nJ_eq, covDA_gammaN_eq_e1]; rfl
  · show S.covDA gammaN (nJcol 1) = _
    rw [nJcol_eq]
    exact (covDA_gammaN_eq_const (v := StrictC2.ev 3) (by simp [StrictC2.ev])).trans
      (physField_zero_fun gammaN).symm

theorem jacobiMatA_gammaN (s : ℝ) :
    S.jacobiMatA gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.a s, 1] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.jacobiMatA, nFrame]
  rw [nJcol_eq, gA_physField, StrictC2.g_apply, H_gammaN_zero]
  fin_cases i <;> fin_cases j <;> simp [nPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

theorem jacobiMatA'_gammaN (s : ℝ) :
    S.jacobiMatA' gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.da s, 0] := by
  ext i j
  have ha := (StrictC2.a_pos s).ne'
  simp only [LorentzSpacetimeC2.jacobiMatA', nFrame]
  rw [covDA_nJcol, gA_physField, StrictC2.g_apply, H_gammaN_zero]
  fin_cases i <;> fin_cases j <;> simp [nPhys, StrictC2.ev, Matrix.diagonal]
  field_simp

/-! ### The actual Ricci term and the negative controls -/

/-- **The actual `Ric(γ',γ')` along `gamma` is the SG-17 strict `Ric₀₀` along `s e₀`** (actual Ricci
pullback law of the physical-coordinate chart map; same object, not a trace computation). -/
theorem ricA_gamma_eq (s : ℝ) :
    S.ricA gamma s =
      StrictC2.metric.ricci (s • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) := by
  have hc : chartAt E4 (gamma s) ∈ atlas E4 Carrier := chart_mem_atlas E4 (gamma s)
  have htc : gamma s ∈ (chartAt E4 (gamma s)).source := mem_chart_source E4 (gamma s)
  have hV : chartAt E4 (gamma s) (gamma s) ∈ (physChart (chartAt E4 (gamma s)) hc).V :=
    (chartAt E4 (gamma s)).map_source htc
  have key := (physChart (chartAt E4 (gamma s)) hc).ricci_pullback hV (vel gamma s) (vel gamma s)
  simp only [physChart_φ] at key
  have hv : fderiv ℝ (phys (chartAt E4 (gamma s))) (chartAt E4 (gamma s) (gamma s))
      (vel gamma s) = StrictC2.ev 0 := by
    rw [vel_gamma_phys]
    exact (isInvertible_fderiv_phys hc _).self_apply_inverse _
  rw [hv, phys_chart htc, H_gamma] at key
  exact key

theorem ricA_gamma_fun :
    (fun s => S.ricA gamma s) =
      fun s => StrictC2.metric.ricci (s • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) :=
  funext ricA_gamma_eq

/-- The raw preferred reading of the actual tangent: component `1` is `s + |s|`. -/
theorem vel_gamma_one (s : ℝ) : (vel (E := E4) gamma s) 1 = s + |s| := by
  rw [vel_gamma]
  by_cases hs : s < 0
  · rw [if_pos hs, abs_of_neg hs]; simp [StrictC2.ev]
  · rw [if_neg hs, abs_of_nonneg (not_lt.1 hs)]; simp [StrictC2.ev]; ring

/-- **The raw preferred reading of the (parallel) tangent is not differentiable at `0`.** -/
theorem not_differentiableAt_vel_gamma : ¬ DifferentiableAt ℝ (vel (E := E4) gamma) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun s => (vel (E := E4) gamma s) 1) 0 :=
    (differentiableAt_pi.1 h) 1
  have h2 : DifferentiableAt ℝ (fun s : ℝ => s + |s|) 0 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (vel_gamma_one s).symm)
  have h3 : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 :=
    (h2.sub differentiableAt_id).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp)
  exact not_differentiableAt_abs_zero h3

end TwoChart

end SingularityLab.Geometry
