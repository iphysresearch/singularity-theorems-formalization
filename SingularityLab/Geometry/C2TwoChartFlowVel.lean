import SingularityLab.Geometry.C2TwoChartFlowPos

/-!
# SG-21 L (controls): the actual velocity variation (§6.2)

The general `eMinus` chart phase flow applied to the physical data `zV s = (0, e₀ + s e₁)` gives a
**genuinely nonlinear** family (its finite-`s` slices are never assumed).  Its actual parameter
derivatives are identified by the general variation theory (`variationJacobi_of_flow`,
`variation_of_flow`) and the SG-20 two-data uniqueness `IsJacobiAlong.eqOn₂` with the explicit
actual Jacobi field `B e₁` (`bField_isJacobi`): `W = B e₁`, `Z = a⁻² e₁`, data `(0, e₁)`,
`W ≠ 0` for small `t > 0`, and the matrix column `A = aB`, `P = a′B + 1/a` against `tFrame`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)

theorem rep_injective_at {γ γ' : ℝ → Carrier} {V V' : ℝ → E4} {t : ℝ} (hγ : γ t = γ' t)
    (ht : γ t ∈ eMinus.source) (h : rep eMinus γ V t = rep eMinus γ' V' t) : V t = V' t := by
  simp only [rep, ← hγ] at h
  exact trD_injective (chart_mem_atlas E4 (γ t)) eMinus_mem (mem_chart_source E4 (γ t)) ht h

theorem rep_congr_point {γ γ' : ℝ → Carrier} {V V' : ℝ → E4} {t : ℝ} (hγ : γ t = γ' t)
    (hV : V t = V' t) : rep eMinus γ V t = rep eMinus γ' V' t := by
  simp only [rep, hγ, hV]

theorem gB_zero : gB 0 = 1 := by simp [gB, Bint_zero, StrictC2.a, StrictC2.da]

theorem physField_gamma_zero (w : ℝ → E4) (hw : (w 0) 0 = 0) : physField gamma w 0 = w 0 := by
  rw [physField_gamma_nonneg le_rfl, DP_apply, hw]
  simp

theorem zV_zero : zV 0 = (0, e0) := by simp [zV]

/-- **§6.2 velocity variation** (full statement). -/
theorem control_velocity :
    Bint 0 = 0 ∧ (∀ t : ℝ, HasDerivAt Bint ((StrictC2.a t ^ 2)⁻¹) t) ∧ Continuous Bint ∧
    (∀ u v : ℝ, IntervalIntegrable (fun r => (StrictC2.a r ^ 2)⁻¹) MeasureTheory.volume u v) ∧
    (∀ t : ℝ, 0 < t → 0 < Bint t) ∧
    S.IsJacobiAlong gamma (physField gamma (fun r => Bint r • StrictC2.ev 1)) univ ∧
    (∀ t : ℝ, S.covDA gamma (physField gamma (fun r => Bint r • StrictC2.ev 1)) t =
      physField gamma
        (fun r => ((StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r) • StrictC2.ev 1)
          t) ∧
    ∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
      (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
      (∀ s ∈ Ioo (-δ) δ, zV s ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (phaseCurve eMinus Φ (zV s)) (Ioo (-ε) ε)) ∧
      (∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zV 0) t = gamma t) ∧
      (∀ t ∈ Ioo (-ε) ε,
        varPos Φ zV t = Bint t • StrictC2.ev 1 ∧
        varVel Φ zV t = (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1 ∧
        initDeriv Φ t (zV 0) (0, StrictC2.ev 1) =
          (Bint t • StrictC2.ev 1, (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1)) ∧
      (∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zV s)) t =
        physField gamma (fun r => Bint r • StrictC2.ev 1) t) ∧
      S.IsJacobiAlong gamma (varField fun s => phaseCurve eMinus Φ (zV s)) (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, S.covDA gamma (varField fun s => phaseCurve eMinus Φ (zV s)) t =
        physField gamma
          (fun r => ((StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r) •
            StrictC2.ev 1) t) ∧
      varField (E := E4) (fun s => phaseCurve eMinus Φ (zV s)) 0 = 0 ∧
      S.covDA gamma (varField fun s => phaseCurve eMinus Φ (zV s)) 0 = StrictC2.ev 1 ∧
      (∀ t ∈ Ioo (-ε) ε, 0 < t → varField (E := E4) (fun s => phaseCurve eMinus Φ (zV s)) t ≠ 0) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ i : Fin 3,
        S.jacobiMatA gamma tFrame (fun _ => varField fun s => phaseCurve eMinus Φ (zV s)) t i 0 =
          (if i = 0 then StrictC2.a t * Bint t else 0) ∧
        S.jacobiMatA' gamma tFrame (fun _ => varField fun s => phaseCurve eMinus Φ (zV s)) t i 0 =
          (if i = 0 then StrictC2.da t * Bint t + (StrictC2.a t)⁻¹ else 0)) := by
  set M := S.metric eMinus eMinus_mem
  set WB : ℝ → E4 := physField gamma (fun r => Bint r • e1)
  have hcovB : ∀ t, S.covDA gamma WB t = physField gamma (fun r => gB r • e1) t := covDA_bField
  refine ⟨Bint_zero, hasDerivAt_Bint, continuous_Bint, intervalIntegrable_aInvSq,
    fun t ht => Bint_pos ht, bField_isJacobi, hcovB, ?_⟩
  -- the general `eMinus` chart phase flow at `zV 0`
  have hz₀ : zV 0 ∈ M.phaseDom := by
    refine ⟨?_, mem_univ _⟩
    rw [S.domain, zV_zero]; exact zero_mem_eMinus_target
  obtain ⟨ε, V, Φ, hΦ, hz₀V, huniq, -, hY, -, hY0, hYd, -⟩ := M.exists_localPhaseFlow 0 hz₀
  have hε := hΦ.pos
  have hI : Ioo (0 - ε) (0 + ε) = Ioo (-ε) ε := by simp
  have hzd : ∀ s, HasDerivAt zV (0, e1) s := fun s =>
    (hasDerivAt_const s (0 : E4)).prodMk
      (by simpa using ((hasDerivAt_id s).smul_const e1).const_add e0 :
        HasDerivAt (fun s : ℝ => e0 + s • e1) e1 s)
  have hzc : Continuous zV := continuous_iff_continuousAt.2 fun s => (hzd s).continuousAt
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zV s ∈ V := by
    have hN : zV ⁻¹' V ∈ 𝓝 (0 : ℝ) := hzc.continuousAt.preimage_mem_nhds (hΦ.isOpen.mem_nhds hz₀V)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
  have hzC : ContDiffOn ℝ 1 zV (Ioo (-δ) δ) := by
    have : ContDiff ℝ 1 zV := contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact this.contDiffOn
  have hzd0 : deriv zV 0 = (0, e1) := (hzd 0).deriv
  obtain ⟨-, -, hpt, -, -, -⟩ := LorentzMetricC2.variation_of_flow hΦ hY hY0 hYd hδ hδV hzC
  obtain ⟨hslices, hjacF, hreadF, hrep0, hcov0, -⟩ :=
    LorentzSpacetimeC2.variationJacobi_of_flow hΦ hY hY0 hYd hδ hδV hzC
  set F : ℝ → ℝ → Carrier := fun s => phaseCurve eMinus Φ (zV s)
  set J' := varField (E := E4) F
  -- the central solution
  have hz0V : (0, e0) ∈ V := by rw [← zV_zero]; exact hz₀V
  have hcen : ∀ t ∈ Ioo (-ε) ε, Φ (t, zV 0) = (t • e0, e0) := fun t ht => by
    rw [zV_zero, flow_line_eMinus huniq ev01 hz0V (by rw [hI]; exact ht), add_zero]
  have hF0 : ∀ t ∈ Ioo (-ε) ε, F 0 t = gamma t := fun t ht => by
    simp only [F, phaseCurve, hcen t ht, eMinus_symm_apply, gamma]
  have hlt1 : ∀ t ∈ Ioo (-ε) ε, t < 1 := fun t ht => by
    have h := (hΦ.mem _ hz₀V t (by rw [hI]; exact ht)).1
    rw [S.domain, hcen t ht] at h
    have h2 : (t • e0) 0 < 1 := h
    simpa [StrictC2.ev] using h2
  have hγe : ∀ t ∈ Ioo (-ε) ε, gamma t ∈ eMinus.source := fun t ht =>
    gamma_mem_eMinus (hlt1 t ht)
  have hγF : EqOn (F 0) gamma (Ioo (-ε) ε) := fun t ht => hF0 t ht
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  rw [hI] at hjacF hreadF
  have hjac' : S.IsJacobiAlong gamma J' (Ioo (-ε) ε) :=
    LorentzSpacetimeC2.isJacobiAlong_congr_curve isOpen_Ioo hγF hjacF
  have hcovF : ∀ t ∈ Ioo (-ε) ε, S.covDA (F 0) J' t = S.covDA gamma J' t := fun t ht =>
    LorentzSpacetimeC2.covDA_congr_curve
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hγF)
  -- initial data of `J'` and of `B e₁` at `0`
  have hcovBf : S.covDA gamma WB = physField gamma (fun r => gB r • e1) := funext hcovB
  have hJ0 : J' 0 = WB 0 := by
    refine rep_injective_at rfl (hγe 0 h0I) ?_
    have h1 : rep eMinus (F 0) J' 0 = 0 := by rw [hrep0, hzd0]
    calc rep eMinus gamma J' 0 = rep eMinus (F 0) J' 0 := rep_congr_point (hF0 0 h0I).symm rfl
      _ = 0 := h1
      _ = rep eMinus gamma WB 0 := by
        rw [rep_physField_eMinus gamma _ (hγe 0 h0I), Bint_zero, zero_smul]
  have hP0 : S.covDA gamma J' 0 = S.covDA gamma WB 0 := by
    refine rep_injective_at rfl (hγe 0 h0I) ?_
    have h1 : rep eMinus (F 0) (S.covDA (F 0) J') 0 = e1 := by
      rw [hcov0, hzd0, zV_zero]; simp
    calc rep eMinus gamma (S.covDA gamma J') 0 = rep eMinus (F 0) (S.covDA (F 0) J') 0 :=
          rep_congr_point (hF0 0 h0I).symm (hcovF 0 h0I).symm
      _ = e1 := h1
      _ = rep eMinus gamma (S.covDA gamma WB) 0 := by
        rw [hcovBf, rep_physField_eMinus gamma _ (hγe 0 h0I), gB_zero, one_smul]
  have hWBI : S.IsJacobiAlong gamma WB (Ioo (-ε) ε) := fun t _ => bField_isJacobi t (mem_univ t)
  have heq := LorentzSpacetimeC2.IsJacobiAlong.eqOn₂ S gamma_isSpacetimeGeodesic isOpen_Ioo
    isPreconnected_Ioo (subset_univ _) hjac' hWBI h0I hJ0 hP0
  have hJW : ∀ t ∈ Ioo (-ε) ε, J' t = WB t := fun t ht => (heq ht).1
  have hPW : ∀ t ∈ Ioo (-ε) ε, S.covDA gamma J' t = S.covDA gamma WB t := fun t ht => (heq ht).2
  -- the actual parameter derivatives
  have hWpos : ∀ t ∈ Ioo (-ε) ε, varPos Φ zV t = Bint t • e1 := fun t ht => by
    rw [← (hreadF t ht).1, rep_congr_point (hF0 t ht) (hJW t ht),
      rep_physField_eMinus gamma _ (hγe t ht)]
  have hWvel : ∀ t ∈ Ioo (-ε) ε, varVel Φ zV t = (StrictC2.a t ^ 2)⁻¹ • e1 := fun t ht => by
    have h := (hreadF t ht).2
    have hΓv : (S.metric eMinus eMinus_mem).Γ (t • e0) e0 (Bint t • e1) =
        (StrictC2.da t / StrictC2.a t * Bint t) • e1 := by
      rw [Γ_eMinus, StrictC2.Γ_eq, Gam_noE1 _ _ _ ev01]
      simp [StrictC2.ev]
    rw [rep_congr_point (hF0 t ht) ((hcovF t ht).trans (hPW t ht)), hcovBf,
      rep_physField_eMinus gamma _ (hγe t ht), hcen t ht, hWpos t ht] at h
    dsimp only at h
    rw [hΓv, eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h, ← sub_smul]
    simp only [gB]
    congr 1
    ring
  have hY1 : ∀ t ∈ Ioo (-ε) ε, initDeriv Φ t (zV 0) (0, e1) =
      (Bint t • e1, (StrictC2.a t ^ 2)⁻¹ • e1) := fun t ht => by
    rw [← hzd0, ← (hpt t (by rw [hI]; exact ht)).1, hWpos t ht, hWvel t ht]
  -- matrix entries
  have hgA : ∀ (t : ℝ) (U U' V' : ℝ → E4), U t = U' t →
      S.gA gamma V' U t = S.gA gamma V' U' t := fun t U U' V' h => by
    simp only [LorentzSpacetimeC2.gA, h]
  have hx0 : ∀ t, (H (gamma t)) 0 = t := H_gamma_zero
  refine ⟨ε, δ, V, Φ, hΦ, hδ, hδV, fun s hs => by rw [← hI]; exact hslices s hs, hF0,
    fun t ht => ⟨hWpos t ht, hWvel t ht, hY1 t ht⟩, hJW, hjac',
    fun t ht => by rw [hPW t ht, hcovB]; rfl, ?_, ?_, ?_, ?_⟩
  · show J' 0 = 0
    rw [hJW 0 h0I]
    show physField gamma (fun r => Bint r • e1) 0 = 0
    rw [physField_eq_zero_iff, Bint_zero, zero_smul]
  · show S.covDA gamma J' 0 = e1
    rw [hPW 0 h0I, hcovB, physField_gamma_zero _ (by simp [StrictC2.ev]), gB_zero, one_smul]
  · intro t ht htpos
    show J' t ≠ 0
    rw [hJW t ht]
    show physField gamma (fun r => Bint r • e1) t ≠ 0
    rw [Ne, physField_eq_zero_iff]
    intro h
    have := congrFun h 1
    simp [StrictC2.ev] at this
    exact (Bint_pos htpos).ne' this
  · intro t ht i
    show S.jacobiMatA gamma tFrame (fun _ => J') t i 0 = _ ∧
      S.jacobiMatA' gamma tFrame (fun _ => J') t i 0 = _
    have hA : S.jacobiMatA gamma tFrame (fun _ => J') t i 0 =
        StrictC2.g (H (gamma t)) (tPhys i t) (Bint t • e1) := by
      show S.gA gamma (tFrame i) J' t = _
      rw [hgA t J' WB _ (hJW t ht)]
      exact gA_physField gamma (tPhys i) (fun r => Bint r • e1) t
    have hP : S.jacobiMatA' gamma tFrame (fun _ => J') t i 0 =
        StrictC2.g (H (gamma t)) (tPhys i t) (gB t • e1) := by
      show S.gA gamma (tFrame i) (S.covDA gamma J') t = _
      rw [hgA t _ _ _ ((hPW t ht).trans (hcovB t))]
      exact gA_physField gamma (tPhys i) (fun r => gB r • e1) t
    rw [hA, hP]
    have ha := (StrictC2.a_pos t).ne'
    fin_cases i
    · simp only [tPhys, StrictC2.g_apply, hx0, gB]
      simp [StrictC2.ev]
      constructor
      · field_simp
      · field_simp
        ring
    · simp [tPhys, StrictC2.g_apply, StrictC2.ev]
    · simp [tPhys, StrictC2.g_apply, StrictC2.ev]

end TwoChart

end SingularityLab.Geometry
