import SingularityLab.Geometry.C2TwoChartFlowCtl

/-!
# SG-21 K (controls): position variations and the connection correction (§6.1)

On the same `TwoChart.S`:

* `famT`, `famN` are actual timelike / nonzero null space-time geodesic families on `ℝ`, with
  central curves `gamma`, `gammaN`; their actual variation fields are the SG-20 `tJ`, `nJ`
  (physical `e₁`), Jacobi, with actual `D_t` physical `(a′/a)e₁`; explicit left/right phase
  readings related by the actual transition `P`, `DP`;
* `flow_line_eMinus`: for the general `eMinus` chart phase flow, every datum `(x, u)` with
  `u¹ = 0` flows along the physical line (actual uniqueness clause of the general flow);
  hence the general flow families of `zT`, `zN` coincide with `famT`, `famN`, their actual
  initial-value derivative maps `(e₁, 0)` to `(e₁, 0)` and their variation fields are `tJ`, `nJ`;
* `control_correction`: at physical `t₀ = 1` (preferred chart `ePlus`), `j = e₁`, the actual
  coordinate velocity parameter derivative is `w = 0`, `D_tJ(1) = (3/2)e₁`, and the actual `ePlus`
  Christoffel term `Γ(x₀)(v₀,e₁) = (3/2)e₁` (obtained from the SG-20 covariance `rep_covDA`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)
local notation "e2" => (StrictC2.ev 2 : E4)

theorem ev00 : e0 0 = 1 := by simp [StrictC2.ev]
theorem ev01 : e0 1 = 0 := by simp [StrictC2.ev]
theorem ev10 : e1 0 = 0 := by simp [StrictC2.ev]
theorem ev11 : e1 1 = 1 := by simp [StrictC2.ev]

/-! ### The translation families -/

theorem famT_isGeodesic (s : ℝ) : S.IsSpacetimeGeodesic (famT s) univ :=
  physLine_isSpacetimeGeodesic (u := e0) (y := s • e1) ev00 ev01 (by simp [StrictC2.ev])

theorem famN_isGeodesic (s : ℝ) : S.IsSpacetimeGeodesic (famN s) univ :=
  physLine_isSpacetimeGeodesic (u := e0 + e2) (y := s • e1) (by simp [StrictC2.ev])
    (by simp [StrictC2.ev]) (by simp [StrictC2.ev])

theorem famT_zero : famT 0 = gamma := by funext t; simp [famT, gamma]

theorem famN_zero : famN 0 = gammaN := by funext t; simp [famN, gammaN]

theorem gA_famT (s t : ℝ) : S.gA (famT s) (vel (famT s)) (vel (famT s)) t = -1 := by
  have hv : vel (E := E4) (famT s) = physField (famT s) (fun _ => e0) :=
    funext (vel_physLine e0 (s • e1))
  rw [hv, gA_physField, g_e0_e0]

theorem gA_famN (s t : ℝ) :
    S.gA (famN s) (vel (famN s)) (vel (famN s)) t = 0 ∧ vel (E := E4) (famN s) t ≠ 0 := by
  have hv : vel (E := E4) (famN s) = physField (famN s) (fun _ => e0 + e2) :=
    funext (vel_physLine (e0 + e2) (s • e1))
  refine ⟨by rw [hv, gA_physField, g_null_null], ?_⟩
  rw [hv, Ne, physField_eq_zero_iff]
  exact kN_ne_zero

theorem varField_famT (t : ℝ) : varField famT t = tJ t := by
  have hc : HasDerivAt (fun s : ℝ => t • e0 + s • e1) e1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add (t • e0)
  show vel (fun s => H.symm (t • e0 + s • e1)) 0 = _
  rw [vel_H_symm hc]
  simp [tJ, physField, gamma]

theorem varField_famN (t : ℝ) : varField famN t = nJ t := by
  have hc : HasDerivAt (fun s : ℝ => t • (e0 + e2) + s • e1) e1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add (t • (e0 + e2))
  show vel (fun s => H.symm (t • (e0 + e2) + s • e1)) 0 = _
  rw [vel_H_symm hc]
  simp [nJ, physField, gammaN]

theorem phaseRead_eMinus_line (u : E4) (y : ℝ → E4) (s t : ℝ) :
    phaseRead eMinus (fun s t => H.symm (t • u + y s)) s t = (t • u + y s, u) := by
  simp only [phaseRead, eMinus_apply, H_H_symm, (hasDerivAt_line u (y s) t).deriv]

theorem phaseRead_ePlus_line {u : E4} (hu0 : u 0 = 1) (y : ℝ → E4) (hy0 : ∀ s, y s 0 = 0)
    (s t : ℝ) :
    phaseRead ePlus (fun s t => H.symm (t • u + y s)) s t =
      (t • u + y s + t ^ 2 • e1, u + (2 * t) • e1) := by
  have hfun : (fun τ : ℝ => ePlus (H.symm (τ • u + y s))) = fun τ : ℝ => P (τ • u + y s) :=
    funext fun τ => by rw [ePlus_apply, H_H_symm]
  have hd0 := (hasFDerivAt_P (t • u + y s)).comp_hasDerivAt t (hasDerivAt_line u (y s) t)
  have hd : HasDerivAt (fun τ => P (τ • u + y s)) (DP (t • u + y s) u) t := hd0
  simp only [phaseRead]
  rw [hfun, hd.deriv, ePlus_apply, H_H_symm]
  simp only [P, DP_apply, line_zero hu0 (hy0 s), hu0]
  simp

theorem phaseRead_transition {u : E4} (hu0 : u 0 = 1) (y : ℝ → E4) (hy0 : ∀ s, y s 0 = 0)
    (s t : ℝ) :
    phaseRead ePlus (fun s t => H.symm (t • u + y s)) s t =
      (transition eMinus ePlus (phaseRead eMinus (fun s t => H.symm (t • u + y s)) s t).1,
        fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus (fun s t => H.symm (t • u + y s)) s t).1
          (phaseRead eMinus (fun s t => H.symm (t • u + y s)) s t).2) := by
  rw [phaseRead_ePlus_line hu0 y hy0, phaseRead_eMinus_line, transition_mp_coe,
    (hasFDerivAt_P _).fderiv]
  simp only [P, DP_apply, line_zero hu0 (hy0 s), hu0]
  simp

/-! ### Identification with the general `eMinus` chart phase flow -/

/-- Every datum `(x, u)` with `u¹ = 0` flows along the physical line (actual uniqueness clause). -/
theorem flow_line_eMinus {ε : ℝ} {V : Set (E4 × E4)} {Φ : ℝ × (E4 × E4) → E4 × E4}
    (huniq : ∀ z ∈ V, ∀ (σ : ℝ → E4 × E4) (J : Set ℝ), IsOpen J → IsPreconnected J →
      (0 : ℝ) ∈ J → σ 0 = z →
      (∀ t ∈ J, HasDerivAt σ ((S.metric eMinus eMinus_mem).geodesicField (σ t)) t) →
      EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (0 - ε) (0 + ε)))
    {x u : E4} (hu1 : u 1 = 0) (hz : (x, u) ∈ V) {t : ℝ} (ht : t ∈ Ioo (0 - ε) (0 + ε)) :
    Φ (t, (x, u)) = (t • u + x, u) := by
  have hσ : ∀ τ ∈ (univ : Set ℝ), HasDerivAt (fun τ : ℝ => (τ • u + x, u))
      ((S.metric eMinus eMinus_mem).geodesicField (τ • u + x, u)) τ := by
    intro τ _
    have h := (hasDerivAt_line u x τ).prodMk (hasDerivAt_const τ u)
    convert h using 1
    rw [geodesicField_eMinus]
    dsimp only
    rw [Gam_noE1 _ _ _ hu1]
    simp [hu1]
  exact (huniq (x, u) hz (fun τ => (τ • u + x, u)) univ isOpen_univ isPreconnected_univ
    (mem_univ 0) (by simp) hσ ⟨mem_univ t, ht⟩).symm

theorem zero_mem_eMinus_target : (0 : E4) ∈ eMinus.target := by
  show (0 : E4) 0 < 1; simp

/-- The general `eMinus` flow of a translation family `(s e₁, u)`, `u¹ = 0`. -/
theorem flow_translation {u : E4} (hu1 : u 1 = 0) :
    ∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
      (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
      (∀ s ∈ Ioo (-δ) δ, (s • e1, u) ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, Φ (t, (s • e1, u)) = (t • u + s • e1, u)) ∧
      (∀ t ∈ Ioo (-ε) ε, initDeriv Φ t ((0 : ℝ) • e1, u) (e1, 0) = (e1, 0)) := by
  have hz₀ : ((0 : ℝ) • e1, u) ∈ (S.metric eMinus eMinus_mem).phaseDom := by
    refine ⟨?_, mem_univ _⟩
    rw [S.domain, zero_smul]; exact zero_mem_eMinus_target
  obtain ⟨ε, V, Φ, hΦ, hz₀V, huniq, -, hY, -⟩ :=
    (S.metric eMinus eMinus_mem).exists_localPhaseFlow 0 hz₀
  set zc : ℝ → E4 × E4 := fun s => (s • e1, u)
  have hzcd : ∀ s, HasDerivAt zc (e1, 0) s := fun s =>
    (by simpa using (hasDerivAt_id s).smul_const e1 : HasDerivAt (fun s : ℝ => s • e1) e1 s).prodMk
      (hasDerivAt_const s u)
  have hzcc : Continuous zc := continuous_iff_continuousAt.2 fun s => (hzcd s).continuousAt
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
    have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hzcc.continuousAt.preimage_mem_nhds (hΦ.isOpen.mem_nhds hz₀V)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
  have hI : Ioo (0 - ε) (0 + ε) = Ioo (-ε) ε := by simp
  have hline : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, Φ (t, zc s) = (t • u + s • e1, u) :=
    fun s hs t ht => flow_line_eMinus huniq hu1 (hδV s hs) (by rw [hI]; exact ht)
  refine ⟨ε, δ, V, Φ, hΦ, hδ, hδV, hline, fun t ht => ?_⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have h1 := (hY (zc 0) hz₀V t (by rw [hI]; exact ht)).comp_hasDerivAt (0 : ℝ) (hzcd 0)
  have hev : (fun s => Φ (t, zc s)) =ᶠ[𝓝 (0 : ℝ)] fun s => (t • u + s • e1, u) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0δ) fun s hs => hline s hs t ht
  have h2 : HasDerivAt (fun s : ℝ => (t • u + s • e1, u)) (e1, 0) 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add (t • u) :
      HasDerivAt (fun s : ℝ => t • u + s • e1) e1 0).prodMk (hasDerivAt_const 0 u)
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

theorem vel_eventually {F G : ℝ → ℝ → Carrier} {t δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Ioo (-δ) δ, F s t = G s t) : varField (E := E4) F t = varField G t := by
  have hev : (fun s => F s t) =ᶠ[𝓝 (0 : ℝ)] fun s => G s t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩) fun s hs => h s hs
  exact LorentzSpacetimeC2.vel_congr_curve hev

/-- **§6.1 position variations** (full statement). -/
theorem control_position :
    (∀ s : ℝ, S.IsSpacetimeGeodesic (famT s) univ) ∧
    (∀ s : ℝ, S.IsSpacetimeGeodesic (famN s) univ) ∧
    famT 0 = gamma ∧ famN 0 = gammaN ∧
    (∀ s t : ℝ, S.gA (famT s) (vel (famT s)) (vel (famT s)) t = -1) ∧
    (∀ s t : ℝ, S.gA (famN s) (vel (famN s)) (vel (famN s)) t = 0 ∧
      vel (E := E4) (famN s) t ≠ 0) ∧
    (∀ t : ℝ, varField famT t = tJ t) ∧ (∀ t : ℝ, varField famN t = nJ t) ∧
    S.IsJacobiAlong gamma (varField famT) univ ∧ S.IsJacobiAlong gammaN (varField famN) univ ∧
    (∀ t : ℝ, S.covDA gamma (varField famT) t =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
    (∀ t : ℝ, S.covDA gammaN (varField famN) t =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
    (∀ s t : ℝ, t < 1 →
      phaseRead eMinus famT s t = (t • StrictC2.ev 0 + s • StrictC2.ev 1, StrictC2.ev 0)) ∧
    (∀ s t : ℝ, -1 < t → phaseRead ePlus famT s t =
      (t • StrictC2.ev 0 + (s + t ^ 2) • StrictC2.ev 1,
        StrictC2.ev 0 + (2 * t) • StrictC2.ev 1)) ∧
    (∀ s t : ℝ, t < 1 → phaseRead eMinus famN s t =
      (t • (StrictC2.ev 0 + StrictC2.ev 2) + s • StrictC2.ev 1, StrictC2.ev 0 + StrictC2.ev 2)) ∧
    (∀ s t : ℝ, -1 < t → phaseRead ePlus famN s t =
      (t • (StrictC2.ev 0 + StrictC2.ev 2) + (s + t ^ 2) • StrictC2.ev 1,
        StrictC2.ev 0 + StrictC2.ev 2 + (2 * t) • StrictC2.ev 1)) ∧
    (∀ s t : ℝ, -1 < t → t < 1 →
      phaseRead ePlus famT s t = (transition eMinus ePlus (phaseRead eMinus famT s t).1,
        fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus famT s t).1
          (phaseRead eMinus famT s t).2) ∧
      phaseRead ePlus famN s t = (transition eMinus ePlus (phaseRead eMinus famN s t).1,
        fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus famN s t).1
          (phaseRead eMinus famN s t).2)) ∧
    (∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
      (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
      (∀ s ∈ Ioo (-δ) δ, zT s ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zT s) t = famT s t) ∧
      (∀ t ∈ Ioo (-ε) ε, initDeriv Φ t (zT 0) (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
      ∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zT s)) t = tJ t) ∧
    (∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
      (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
      (∀ s ∈ Ioo (-δ) δ, zN s ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zN s) t = famN s t) ∧
      (∀ t ∈ Ioo (-ε) ε, initDeriv Φ t (zN 0) (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
      ∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zN s)) t = nJ t) := by
  have hvT : varField famT = tJ := funext varField_famT
  have hvN : varField famN = nJ := funext varField_famN
  have hy0 : ∀ s : ℝ, (s • e1) 0 = 0 := fun s => by simp [StrictC2.ev]
  have hk0 : (e0 + e2) 0 = 1 := by simp [StrictC2.ev]
  have hk1 : (e0 + e2) 1 = 0 := by simp [StrictC2.ev]
  refine ⟨famT_isGeodesic, famN_isGeodesic, famT_zero, famN_zero, gA_famT, gA_famN,
    varField_famT, varField_famN, by rw [hvT]; exact tJ_isJacobi, by rw [hvN]; exact nJ_isJacobi,
    fun t => by rw [hvT]; exact covDA_tJ t, fun t => by rw [hvN]; exact covDA_nJ t,
    fun s t _ => phaseRead_eMinus_line e0 (fun s => s • e1) s t, fun s t _ => ?_,
    fun s t _ => phaseRead_eMinus_line (e0 + e2) (fun s => s • e1) s t, fun s t _ => ?_,
    fun s t _ _ => ⟨phaseRead_transition ev00 (fun s => s • e1) hy0 s t,
      phaseRead_transition hk0 (fun s => s • e1) hy0 s t⟩, ?_, ?_⟩
  · rw [show famT = fun s t => H.symm (t • e0 + (fun s : ℝ => s • e1) s) from rfl,
      phaseRead_ePlus_line ev00 _ hy0, add_smul]
    simp only [add_assoc]
  · rw [show famN = fun s t => H.symm (t • (e0 + e2) + (fun s : ℝ => s • e1) s) from rfl,
      phaseRead_ePlus_line hk0 _ hy0, add_smul]
    simp only [add_assoc]
  · obtain ⟨ε, δ, V, Φ, hΦ, hδ, hV, hline, hY⟩ := flow_translation ev01
    have hcurve : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zT s) t = famT s t :=
      fun s hs t ht => by
        simp only [phaseCurve, zT, hline s hs t ht, eMinus_symm_apply, famT]
    refine ⟨ε, δ, V, Φ, hΦ, hδ, hV, hcurve, hY, fun t ht => ?_⟩
    rw [vel_eventually hδ fun s hs => hcurve s hs t ht, varField_famT]
  · obtain ⟨ε, δ, V, Φ, hΦ, hδ, hV, hline, hY⟩ := flow_translation hk1
    have hcurve : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zN s) t = famN s t :=
      fun s hs t ht => by
        simp only [phaseCurve, zN, hline s hs t ht, eMinus_symm_apply, famN]
    refine ⟨ε, δ, V, Φ, hΦ, hδ, hV, hcurve, hY, fun t ht => ?_⟩
    rw [vel_eventually hδ fun s hs => hcurve s hs t ht, varField_famN]

/-! ### The connection correction at `t₀ = 1` -/

theorem chartAt_gamma_one : chartAt E4 (gamma 1) = ePlus := by
  rw [chartAt_eq, H_gamma_zero, if_neg (by norm_num)]

/-- **§6.1 connection correction** (full statement). -/
theorem control_correction :
    chartAt E4 (gamma 1) = ePlus ∧
    ePlus (gamma 1) = StrictC2.ev 0 + StrictC2.ev 1 ∧
    deriv (fun τ => ePlus (gamma τ)) 1 = StrictC2.ev 0 + (2 : ℝ) • StrictC2.ev 1 ∧
    deriv (fun s => ePlus (famT s 1)) 0 = StrictC2.ev 1 ∧
    deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 = 0 ∧
    S.covDA gamma (varField famT) 1 = (3 / 2 : ℝ) • StrictC2.ev 1 ∧
    (S.metric ePlus ePlus_mem).Γ (ePlus (gamma 1)) (deriv (fun τ => ePlus (gamma τ)) 1)
      (StrictC2.ev 1) = (3 / 2 : ℝ) • StrictC2.ev 1 ∧
    S.covDA gamma (varField famT) 1 =
      deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 +
        (S.metric ePlus ePlus_mem).Γ (ePlus (gamma 1)) (deriv (fun τ => ePlus (gamma τ)) 1)
          (deriv (fun s => ePlus (famT s 1)) 0) ∧
    S.covDA gamma (varField famT) 1 ≠ deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 := by
  have hvT : varField famT = tJ := funext varField_famT
  have hg1 : ePlus (gamma 1) = e0 + e1 := by
    rw [show ePlus (gamma 1) = cPlus 1 from congrFun ePlus_gamma 1]; simp [cPlus]
  have hv1 : deriv (fun τ => ePlus (gamma τ)) 1 = e0 + (2 : ℝ) • e1 := by
    rw [ePlus_gamma, (hasDerivAt_cPlus 1).deriv]; norm_num
  -- the family read in `ePlus`
  have hread : ∀ s τ : ℝ, ePlus (famT s τ) = τ • e0 + (s + τ ^ 2) • e1 := fun s τ => by
    have := phaseRead_ePlus_line ev00 (fun s : ℝ => s • e1) (fun s => by simp [StrictC2.ev]) s τ
    simp only [phaseRead, Prod.mk.injEq] at this
    rw [show famT s τ = H.symm (τ • e0 + s • e1) from rfl, this.1, add_smul, add_assoc]
  have hj : deriv (fun s => ePlus (famT s 1)) 0 = e1 := by
    have h : HasDerivAt (fun s : ℝ => ePlus (famT s 1)) e1 0 := by
      have hf : (fun s : ℝ => ePlus (famT s 1)) = fun s => (1 : ℝ) • e0 + (s + 1) • e1 := by
        funext s; rw [hread]; norm_num
      rw [hf]
      simpa using (((hasDerivAt_id (0 : ℝ)).add_const 1).smul_const e1).const_add ((1 : ℝ) • e0)
    exact h.deriv
  have hvel : ∀ s : ℝ, deriv (fun τ => ePlus (famT s τ)) 1 = e0 + (2 : ℝ) • e1 := fun s => by
    have := phaseRead_ePlus_line ev00 (fun s : ℝ => s • e1) (fun s => by simp [StrictC2.ev]) s 1
    simp only [phaseRead, Prod.mk.injEq] at this
    rw [show (fun τ => ePlus (famT s τ)) = fun τ => ePlus (H.symm (τ • e0 + s • e1)) from rfl,
      this.2]
    norm_num
  have hw : deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 = 0 := by
    rw [show (fun s => deriv (fun τ => ePlus (famT s τ)) 1) = fun _ => e0 + (2 : ℝ) • e1 from
      funext hvel]
    exact deriv_const _ _
  have hp : S.covDA gamma (varField famT) 1 = (3 / 2 : ℝ) • e1 := by
    rw [hvT, covDA_tJ, physField_gamma_nonneg (by norm_num : (0 : ℝ) ≤ 1), DP_apply]
    simp [StrictC2.ev, StrictC2.da, StrictC2.a]
    norm_num
  -- the actual `ePlus` Christoffel term from the SG-20 covariance of `D_t`
  have hγ1 : gamma 1 ∈ ePlus.source := gamma_mem_ePlus (by norm_num)
  have hcd : CurveDiffAt (E := E4) gamma 1 := gamma_curveDiff 1
  have hal : AlongDiffAt gamma tJ 1 := (tJ_isJacobi 1 (mem_univ 1)).1.1
  have hcov := S.rep_covDA hcd hal ePlus_mem hγ1
  have hrepJ : rep ePlus gamma tJ =ᶠ[𝓝 (1 : ℝ)] fun _ => e1 := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with s hs
    rw [tJ_eq, rep_physField_ePlus gamma _ (gamma_mem_ePlus hs), DP_apply]
    simp [StrictC2.ev]
  have hΓ : (S.metric ePlus ePlus_mem).Γ (ePlus (gamma 1)) (deriv (fun τ => ePlus (gamma τ)) 1)
      e1 = (3 / 2 : ℝ) • e1 := by
    have hl : rep ePlus gamma (S.covDA gamma tJ) 1 = (3 / 2 : ℝ) • e1 := by
      rw [show S.covDA gamma tJ =
          physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • e1) from funext covDA_tJ,
        rep_physField_ePlus gamma _ hγ1, hg1, DP_apply]
      simp [StrictC2.ev, StrictC2.da, StrictC2.a]
      norm_num
    rw [hcov, LorentzMetricC2.covD, hrepJ.deriv_eq, deriv_const, zero_add, hrepJ.self_of_nhds]
      at hl
    exact hl
  refine ⟨chartAt_gamma_one, hg1, hv1, hj, hw, hp, hΓ, ?_, ?_⟩
  · rw [hp, hw, hj, zero_add, hΓ]
  · rw [hp, hw]
    intro h
    have := congrFun h 1
    simp [StrictC2.ev] at this

end TwoChart

end SingularityLab.Geometry
