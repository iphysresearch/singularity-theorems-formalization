import SingularityLab.Geometry.C2TwoChartJField

/-!
# SG-20 (controls): the Jacobi control fields of the two-chart space-time

Along `gamma` (timelike) and `gammaN` (null), both crossing the chart switch, the physical
constant field `e₁` read in preferred charts (`tJ`, `nJ`) and the physical column families
(`tJcol = (e₁, e₂, e₃)`, `nJcol = (e₁, e₃)`) are actual Jacobi fields on all of `ℝ`
(`isJacobiAlong_physField`: the actual `covDA`/curvature terms are the preferred readings of the
physical ones computed in `C2TwoChartJField`).  `tJ`, `nJ` have the data `(e₁, 0)` at `0` and, by the
**general** uniqueness theorem `IsJacobiAlong.eqOn`, every actual Jacobi field with that data equals
them on `ℝ`.  No tidal or matrix statement is made here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-- A physical field is an actual Jacobi field when the physical second covariant derivative plus
the physical curvature term vanishes (checked through the preferred readings). -/
theorem isJacobiAlong_physField {γ : ℝ → Carrier} {w P : ℝ → E4} {I : Set ℝ}
    (hγ : ∀ t ∈ I, CurveDiffAt (E := E4) γ t) (hw : ∀ t ∈ I, DifferentiableAt ℝ w t)
    (hP : ∀ t ∈ I, DifferentiableAt ℝ P t)
    (hcov : S.covDA γ (physField γ w) = physField γ P)
    (heq : ∀ t ∈ I, S.covDA γ (physField γ P) t +
      S.riemA γ (physField γ w) (vel γ) (vel γ) t = 0) :
    S.IsJacobiAlong γ (physField γ w) I := fun t ht =>
  ⟨⟨alongDiffAt_physField (hγ t ht) (hw t ht), by
      rw [hcov]; exact alongDiffAt_physField (hγ t ht) (hP t ht)⟩, by
    rw [hcov]; exact heq t ht⟩

/-! ### Timelike control -/

theorem tJ_eq : tJ = physField gamma (fun _ => (StrictC2.ev 1 : E4)) := rfl

theorem tJ_isJacobi : S.IsJacobiAlong gamma tJ univ := by
  rw [tJ_eq]
  refine isJacobiAlong_physField (fun t _ => gamma_curveDiff t) (fun t _ => differentiableAt_const _)
    (fun t _ => differentiableAt_ratio_e1 t) covDA_gamma_eq_e1 (fun t _ => ?_)
  rw [← covDA_gamma_eq_e1, covDA2_gamma_e1, riemA_gamma_e1, physField_add]
  rw [physField_eq_zero_iff]
  simp only [neg_smul, add_neg_cancel]

theorem tJ_zero : tJ 0 = StrictC2.ev 1 := by
  rw [tJ_eq, physField_gamma_nonneg le_rfl, DP_apply]
  simp [cPlus_zero]

theorem covDA_tJ (s : ℝ) :
    S.covDA gamma tJ s =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s :=
  covDA_gamma_e1 s

theorem covDA_tJ_zero : S.covDA gamma tJ 0 = 0 := by
  rw [covDA_tJ, physField_eq_zero_iff]
  simp [StrictC2.da]

/-- **General Jacobi uniqueness identifies the control field**: every actual Jacobi field along
`gamma` with data `(e₁, 0)` at `0` equals `tJ` on `ℝ`. -/
theorem tJ_unique (J : ℝ → E4) (hJ : S.IsJacobiAlong gamma J univ) (h0 : J 0 = StrictC2.ev 1)
    (h1 : S.covDA gamma J 0 = 0) : EqOn J tJ univ :=
  LorentzSpacetimeC2.IsJacobiAlong.eqOn S gamma_isSpacetimeGeodesic isOpen_univ
    isPreconnected_univ subset_rfl hJ tJ_isJacobi (mem_univ 0) (h0.trans tJ_zero.symm)
    (h1.trans covDA_tJ_zero.symm)

theorem tJcol_eq (j : Fin 3) :
    tJcol j = physField gamma (fun _ => ![StrictC2.ev 1, StrictC2.ev 2, StrictC2.ev 3] j) := rfl

theorem tJcol_zero : tJcol 0 = tJ := by
  rw [tJcol_eq, tJ_eq]; rfl

theorem tJcol_isJacobi (j : Fin 3) : S.IsJacobiAlong gamma (tJcol j) univ := by
  fin_cases j
  · show S.IsJacobiAlong gamma (tJcol 0) univ
    rw [tJcol_zero]; exact tJ_isJacobi
  · show S.IsJacobiAlong gamma (tJcol 1) univ
    rw [tJcol_eq]
    have hv : (![StrictC2.ev 1, StrictC2.ev 2, StrictC2.ev 3] 1 : E4) = StrictC2.ev 2 := rfl
    simp only [hv]
    refine isJacobiAlong_physField (P := fun _ => 0) (fun t _ => gamma_curveDiff t)
      (fun t _ => differentiableAt_const _) (fun t _ => differentiableAt_const _) ?_ (fun t _ => ?_)
    · rw [covDA_gamma_eq_const (by simp [StrictC2.ev])]
      funext s; exact ((physField_eq_zero_iff gamma (fun _ => 0) s).2 rfl).symm
    · rw [covDA_gamma_const (v := 0) (by simp), riemA_gamma_const (by simp [StrictC2.ev])
        (by simp [StrictC2.ev]), add_zero]
  · show S.IsJacobiAlong gamma (tJcol 2) univ
    rw [tJcol_eq]
    have hv : (![StrictC2.ev 1, StrictC2.ev 2, StrictC2.ev 3] 2 : E4) = StrictC2.ev 3 := rfl
    simp only [hv]
    refine isJacobiAlong_physField (P := fun _ => 0) (fun t _ => gamma_curveDiff t)
      (fun t _ => differentiableAt_const _) (fun t _ => differentiableAt_const _) ?_ (fun t _ => ?_)
    · rw [covDA_gamma_eq_const (by simp [StrictC2.ev])]
      funext s; exact ((physField_eq_zero_iff gamma (fun _ => 0) s).2 rfl).symm
    · rw [covDA_gamma_const (v := 0) (by simp), riemA_gamma_const (by simp [StrictC2.ev])
        (by simp [StrictC2.ev]), add_zero]

/-! ### Null control -/

theorem nJ_eq : nJ = physField gammaN (fun _ => (StrictC2.ev 1 : E4)) := rfl

theorem nJ_isJacobi : S.IsJacobiAlong gammaN nJ univ := by
  rw [nJ_eq]
  refine isJacobiAlong_physField (fun t _ => gammaN_curveDiff t)
    (fun t _ => differentiableAt_const _) (fun t _ => differentiableAt_ratio_e1 t)
    covDA_gammaN_eq_e1 (fun t _ => ?_)
  rw [← covDA_gammaN_eq_e1, covDA2_gammaN_e1, riemA_gammaN_e1, physField_add]
  rw [physField_eq_zero_iff]
  simp only [neg_smul, add_neg_cancel]

theorem nJ_zero : nJ 0 = StrictC2.ev 1 := by
  rw [nJ_eq, physField_gammaN_nonneg le_rfl, DP_apply]
  simp [cN_zero]

theorem covDA_nJ (s : ℝ) :
    S.covDA gammaN nJ s =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s :=
  covDA_gammaN_e1 s

theorem covDA_nJ_zero : S.covDA gammaN nJ 0 = 0 := by
  rw [covDA_nJ, physField_eq_zero_iff]
  simp [StrictC2.da]

/-- **General Jacobi uniqueness identifies the null control field.** -/
theorem nJ_unique (J : ℝ → E4) (hJ : S.IsJacobiAlong gammaN J univ) (h0 : J 0 = StrictC2.ev 1)
    (h1 : S.covDA gammaN J 0 = 0) : EqOn J nJ univ :=
  LorentzSpacetimeC2.IsJacobiAlong.eqOn S gammaN_isSpacetimeGeodesic isOpen_univ
    isPreconnected_univ subset_rfl hJ nJ_isJacobi (mem_univ 0) (h0.trans nJ_zero.symm)
    (h1.trans covDA_nJ_zero.symm)

theorem nJcol_eq (j : Fin 2) :
    nJcol j = physField gammaN (fun _ => ![StrictC2.ev 1, StrictC2.ev 3] j) := rfl

theorem nJcol_zero : nJcol 0 = nJ := by
  rw [nJcol_eq, nJ_eq]; rfl

theorem nJcol_isJacobi (j : Fin 2) : S.IsJacobiAlong gammaN (nJcol j) univ := by
  fin_cases j
  · show S.IsJacobiAlong gammaN (nJcol 0) univ
    rw [nJcol_zero]; exact nJ_isJacobi
  · show S.IsJacobiAlong gammaN (nJcol 1) univ
    rw [nJcol_eq]
    have hv : (![StrictC2.ev 1, StrictC2.ev 3] 1 : E4) = StrictC2.ev 3 := rfl
    simp only [hv]
    refine isJacobiAlong_physField (P := fun _ => 0) (fun t _ => gammaN_curveDiff t)
      (fun t _ => differentiableAt_const _) (fun t _ => differentiableAt_const _) ?_ (fun t _ => ?_)
    · rw [covDA_gammaN_eq_const (by simp [StrictC2.ev])]
      funext s; exact ((physField_eq_zero_iff gammaN (fun _ => 0) s).2 rfl).symm
    · rw [covDA_gammaN_const (v := 0) (by simp), riemA_gammaN_const (by simp [StrictC2.ev])
        (by simp [StrictC2.ev]), add_zero]

end TwoChart

end SingularityLab.Geometry
