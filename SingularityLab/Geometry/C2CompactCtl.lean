import SingularityLab.Geometry.C2CompactJacobi
import SingularityLab.Geometry.C2TwoChartFlowVel

/-!
# SG-22 E: controls on the same strict-`C²` two-chart space-time across `[-2,2]`

All statements use the **general** compact-segment family `C` of `compact_segment` for
`TwoChart.S`, `gamma` / `gammaN`, `t₀ = 0`, `[a,b] = [-2,2]` (neither given chart contains the
central curve on `[-2,2]`).  Identifications on the whole common `J`:

* position families: the general slices from the data `zT s`, `zN s` are the explicit `famT s`,
  `famN s` on all of `J` (SG-19 uniqueness from equal `ePlus`-phase at `0`); variation fields
  `tJ`, `nJ`; left/right chart initial-value derivatives `(e₁,0) ↦ (e₁,0)` (uniqueness of the
  actual derivative of the same reading);
* the output-chart Christoffel term along `gamma` in the direction `e₁` is `(a′/a)e₁` in `eMinus`
  (`t < 1`) and in `ePlus` (`t > −1`), read off from the general variation identity;
* the nonlinear velocity family `zV`: variation `B e₁` (SG-20 `eqOn₂` with the SG-21 field
  `bField`), covariant derivative `(a⁻² + (a′/a)B)e₁`, left/right readings `(B e₁, a⁻² e₁)`,
  matrix column `A = aB`, `P = a′B + 1/a`;
* endpoint derivatives through the general `EndpointProps` formula: `(0,e₁) ↦
  ((B(−2)e₁,(1/81)e₁),(B(2)e₁,(1/81)e₁))`, `(e₁,0) ↦ ((e₁,0),(e₁,0))`;
* §7.1: SG-19 `control_chartBoundary` together with the general `[-2,2]` family.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)
local notation "e2" => (StrictC2.ev 2 : E4)

theorem chartAt_gamma_zero : chartAt E4 (gamma 0) = ePlus := by
  rw [chartAt_eq, H_gamma_zero, if_neg (by norm_num)]

theorem chartAt_gammaN_zero : chartAt E4 (gammaN 0) = ePlus := by
  rw [chartAt_eq, H_gammaN_zero, if_neg (by norm_num)]

theorem famT_mem_ePlus (s : ℝ) : famT s 0 ∈ ePlus.source := by
  show -1 < (H (famT s 0)) 0
  simp [famT, StrictC2.ev]

theorem famN_mem_ePlus (s : ℝ) : famN s 0 ∈ ePlus.source := by
  show -1 < (H (famN s 0)) 0
  simp [famN, StrictC2.ev]


theorem a_two : StrictC2.a 2 = 9 := by norm_num [StrictC2.a]

theorem a_neg_two : StrictC2.a (-2) = 9 := by norm_num [StrictC2.a]

theorem Bint_neg_two : Bint (-2) < 0 := by
  have hmono : StrictMono Bint := strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_Bint x).deriv]
    exact inv_pos.2 (pow_pos (StrictC2.a_pos x) 2)
  have := hmono (show (-2 : ℝ) < 0 by norm_num)
  rwa [Bint_zero] at this

theorem z0_gamma : SG22Spec.z0 (E := E4) gamma 0 = (0, e0) := by
  simp only [SG22Spec.z0, chartAt_gamma_zero]
  rw [show ePlus (gamma 0) = cPlus 0 from congrFun ePlus_gamma 0, ePlus_gamma,
    (hasDerivAt_cPlus 0).deriv]
  simp [cPlus]

theorem z0_gammaN : SG22Spec.z0 (E := E4) gammaN 0 = (0, e0 + e2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrPN, -, -, -⟩ := control_position
  simp only [SG22Spec.z0, chartAt_gammaN_zero]
  rw [← famN_zero]
  have h := hrPN 0 0 (by norm_num)
  simp only [phaseRead] at h
  rw [h]
  simp

theorem hasDerivAt_zT (s : ℝ) : HasDerivAt zT (e1, 0) s :=
  (((hasDerivAt_id s).smul_const e1).prodMk (hasDerivAt_const s e0)).congr_deriv (by simp)

theorem hasDerivAt_zN (s : ℝ) : HasDerivAt zN (e1, 0) s :=
  (((hasDerivAt_id s).smul_const e1).prodMk (hasDerivAt_const s (e0 + e2))).congr_deriv
    (by simp)

theorem hasDerivAt_zV (s : ℝ) : HasDerivAt zV (0, e1) s :=
  ((hasDerivAt_const s (0 : E4)).prodMk
    (((hasDerivAt_id s).smul_const e1).const_add e0)).congr_deriv (by simp)

theorem contDiff_zT : ContDiff ℝ 1 zT :=
  (contDiff_id.smul contDiff_const).prodMk contDiff_const

theorem contDiff_zN : ContDiff ℝ 1 zN :=
  (contDiff_id.smul contDiff_const).prodMk contDiff_const

theorem contDiff_zV : ContDiff ℝ 1 zV :=
  contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))

/-- Equal phase readings in one chart at one time identify two space-time geodesics. -/
theorem eqOn_of_phaseRead {σ₁ σ₂ : ℝ → Carrier} {K₁ K₂ : Set ℝ}
    (h₁ : S.IsSpacetimeGeodesic σ₁ K₁) (h₂ : S.IsSpacetimeGeodesic σ₂ K₂) {t : ℝ}
    (ht₁ : t ∈ K₁) (ht₂ : t ∈ K₂) {e : OpenPartialHomeomorph Carrier E4}
    (he : e ∈ atlas E4 Carrier) (hs₁ : σ₁ t ∈ e.source) (hs₂ : σ₂ t ∈ e.source)
    (hr : (e (σ₁ t), deriv (fun τ => e (σ₁ τ)) t) = (e (σ₂ t), deriv (fun τ => e (σ₂ τ)) t)) :
    EqOn σ₁ σ₂ (K₁ ∩ K₂) := by
  have hx : σ₁ t = σ₂ t := e.injOn hs₁ hs₂ (congrArg Prod.fst hr)
  have hd : deriv (fun τ => e (σ₁ τ)) t = deriv (fun τ => e (σ₂ τ)) t := congrArg Prod.snd hr
  have hv : vel (E := E4) σ₁ t = vel σ₂ t := by
    rw [S.vel_eq_trD_deriv h₁ ht₁ he hs₁, S.vel_eq_trD_deriv h₂ ht₂ he hs₂, hx, hd]
  exact (h₁.eqOn S h₂ ht₁ ht₂ hx hv).1

/-- The general family contains an explicit geodesic family on the whole `J`. -/
theorem family_ident {γ : ℝ → Carrier} {L R : ℝ} {V : Set (E4 × E4)}
    {C : E4 × E4 → ℝ → Carrier} (hF : SG22Spec.FamilyProps S γ univ (-2) 2 0 L R V C)
    {fam : ℝ → ℝ → Carrier} (hfam : ∀ s, S.IsSpacetimeGeodesic (fam s) univ)
    {zf : ℝ → E4 × E4} (hzf : Continuous zf) (hzf0 : zf 0 = SG22Spec.z0 γ 0)
    (hsrc : ∀ s, fam s 0 ∈ (chartAt E4 (γ 0)).source)
    (hrd : ∀ s, phaseRead (chartAt E4 (γ 0)) fam s 0 = zf s) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zf s ∈ V ∧ ∀ t ∈ Ioo L R, C (zf s) t = fam s t := by
  obtain ⟨hL2, h2R, -, hVo, -, hz₀V, hslice, ⟨η, hη, -, hηsrc⟩, -⟩ := hF
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zf s ∈ V := by
    have hN : zf ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hzf.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hzf0]; exact hz₀V))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  refine ⟨δ, hδ, fun s hs => ⟨hδV s hs, fun t ht => ?_⟩⟩
  have h0J : (0 : ℝ) ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have h0η : (0 : ℝ) ∈ Ioo (0 - η) (0 + η) := ⟨by linarith, by linarith⟩
  obtain ⟨hg, -, hpr, -⟩ := hslice (zf s) (hδV s hs)
  exact eqOn_of_phaseRead hg (hfam s) h0J (mem_univ 0) (chart_mem_atlas E4 (γ 0))
    (hηsrc _ (hδV s hs) 0 h0η) (hsrc s) (hpr.trans (hrd s).symm) ⟨ht, mem_univ t⟩

/-- The actual initial-value derivative of a reading of the general family, read off from an
explicit family contained in it. -/
theorem read_deriv {γ : ℝ → Carrier} {L R : ℝ} {V : Set (E4 × E4)}
    {C : E4 × E4 → ℝ → Carrier}
    (hVP : SG22Spec.VariationProps S γ univ (-2) 2 0 L R V C)
    {fam : ℝ → ℝ → Carrier} {zf : ℝ → E4 × E4} (hzfC : ContDiff ℝ 1 zf)
    (hzf0 : zf 0 = SG22Spec.z0 γ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfamC : ∀ s ∈ Ioo (-δ) δ, zf s ∈ V ∧ ∀ t ∈ Ioo L R, C (zf s) t = fam s t)
    {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier) {t : ℝ}
    (ht : t ∈ Ioo L R) (hte : γ t ∈ e.source) {D : E4 × E4}
    (hD : HasDerivAt (fun s => phaseRead e fam s t) D 0) :
    fderiv ℝ (fun q => phaseRead e C q t) (SG22Spec.z0 γ 0) (deriv zf 0) = D := by
  obtain ⟨-, -, -, -, -, -, hout⟩ :=
    hVP zf δ hδ (fun s hs => (hfamC s hs).1) hzfC.contDiffOn hzf0
  obtain ⟨hd, -, -⟩ := hout e he t ht hte
  have hev : (fun s => phaseRead e C (zf s) t) =ᶠ[𝓝 (0 : ℝ)] fun s => phaseRead e fam s t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩) fun s hs =>
      phaseRead_congr_nhds e (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
        fun τ hτ => (hfamC s hs).2 τ hτ)
  exact hd.unique (hD.congr_of_eventuallyEq hev)

theorem hasDerivAt_eMinus_famT {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => phaseRead eMinus famT s t) (e1, 0) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hrMT, -, -, -, -, -, -⟩ := control_position
  have h : HasDerivAt (fun s : ℝ => (t • e0 + s • e1, e0)) ((1 : ℝ) • e1, (0 : E4)) 0 :=
    (((hasDerivAt_id 0).smul_const e1).const_add (t • e0)).prodMk (hasDerivAt_const 0 e0)
  rw [show (fun s => phaseRead eMinus famT s t) = fun s : ℝ => (t • e0 + s • e1, e0) from
    funext fun s => hrMT s t ht]
  simpa using h

theorem hasDerivAt_ePlus_famT {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s => phaseRead ePlus famT s t) (e1, 0) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrPT, -, -, -, -, -⟩ := control_position
  have h : HasDerivAt (fun s : ℝ => (t • e0 + (s + t ^ 2) • e1, e0 + (2 * t) • e1))
      ((1 : ℝ) • e1, (0 : E4)) 0 :=
    ((((hasDerivAt_id 0).add_const (t ^ 2)).smul_const e1).const_add (t • e0)).prodMk
      (hasDerivAt_const 0 _)
  rw [show (fun s => phaseRead ePlus famT s t) =
    fun s : ℝ => (t • e0 + (s + t ^ 2) • e1, e0 + (2 * t) • e1) from
    funext fun s => hrPT s t ht]
  simpa using h

theorem hasDerivAt_eMinus_famN {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => phaseRead eMinus famN s t) (e1, 0) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrMN, -, -, -, -⟩ := control_position
  have h : HasDerivAt (fun s : ℝ => (t • (e0 + e2) + s • e1, e0 + e2)) ((1 : ℝ) • e1, (0 : E4))
      0 :=
    (((hasDerivAt_id 0).smul_const e1).const_add (t • (e0 + e2))).prodMk
      (hasDerivAt_const 0 _)
  rw [show (fun s => phaseRead eMinus famN s t) = fun s : ℝ => (t • (e0 + e2) + s • e1, e0 + e2)
    from funext fun s => hrMN s t ht]
  simpa using h

theorem hasDerivAt_ePlus_famN {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s => phaseRead ePlus famN s t) (e1, 0) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrPN, -, -, -⟩ := control_position
  have h : HasDerivAt
      (fun s : ℝ => (t • (e0 + e2) + (s + t ^ 2) • e1, e0 + e2 + (2 * t) • e1))
      ((1 : ℝ) • e1, (0 : E4)) 0 :=
    ((((hasDerivAt_id 0).add_const (t ^ 2)).smul_const e1).const_add (t • (e0 + e2))).prodMk
      (hasDerivAt_const 0 _)
  rw [show (fun s => phaseRead ePlus famN s t) =
    fun s : ℝ => (t • (e0 + e2) + (s + t ^ 2) • e1, e0 + e2 + (2 * t) • e1) from
    funext fun s => hrPN s t ht]
  simpa using h

theorem rep_physField_e1 {γ : ℝ → Carrier} {c : ℝ → ℝ} {e : OpenPartialHomeomorph Carrier E4}
    (he : e = eMinus ∨ e = ePlus) {t : ℝ} (ht : γ t ∈ e.source) :
    rep e γ (physField γ fun r => c r • e1) t = c t • e1 := by
  rcases he with rfl | rfl
  · exact rep_physField_eMinus γ _ ht
  · rw [rep_physField_ePlus γ _ ht, DP_apply]
    simp [StrictC2.ev]

theorem varField_congr_family {C : E4 × E4 → ℝ → Carrier} {zf : ℝ → E4 × E4}
    {fam : ℝ → ℝ → Carrier} {L R δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, C (zf s) t = fam s t) {t : ℝ} (ht : t ∈ Ioo L R) :
    varField (E := E4) (fun s => C (zf s)) t = varField fam t := by
  show vel (E := E4) (fun s => C (zf s) t) 0 = vel (fun s => fam s t) 0
  exact LorentzSpacetimeC2.vel_congr_curve
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩) fun s hs => h s hs t ht)

/-- **§6 timelike controls on `[-2,2]`.** -/
theorem control_compactT : SG22Spec.ControlCompactT := by
  obtain ⟨-, -, -, -, -, -, -, -, hjT, -, hcT, -, hrMT, hrPT, -, -, -, -, -⟩ := control_position
  have hz0 := z0_gamma
  obtain ⟨L, R, V, C, hF, hVP, hRP, hEP⟩ := LorentzSpacetimeC2.compact_segment S gamma univ
    (-2) 2 0 gamma_isSpacetimeGeodesic (by norm_num) (subset_univ _) ⟨by norm_num, by norm_num⟩
  obtain ⟨hL2, h2R, -, hVo, -, hz₀V, hslice, -, hcent, -, -, htrans, -⟩ := id hF
  have hJ : ∀ {t : ℝ}, -2 ≤ t → t ≤ 2 → t ∈ Ioo L R := fun h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hJopen : ∀ t ∈ Ioo L R, Ioo L R ∈ 𝓝 t := fun t ht => isOpen_Ioo.mem_nhds ht
  -- the position family
  have hzT0 : zT 0 = SG22Spec.z0 gamma 0 := by rw [hz0]; simp [zT]
  obtain ⟨δT, hδT, hT⟩ := family_ident hF famT_isGeodesic contDiff_zT.continuous hzT0
    (fun s => by rw [chartAt_gamma_zero]; exact famT_mem_ePlus s)
    (fun s => by
      rw [chartAt_gamma_zero, hrPT s 0 (by norm_num)]
      simp [zT])
  have hvT : ∀ t ∈ Ioo L R, varField (fun s => C (zT s)) t = tJ t := fun t ht =>
    (varField_congr_family hδT (fun s hs => (hT s hs).2) ht).trans (varField_famT t)
  have hcovT : ∀ t ∈ Ioo L R, S.covDA gamma (varField fun s => C (zT s)) t =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • e1) t := fun t ht => by
    have hev : (varField fun s => C (zT s)) =ᶠ[𝓝 t] varField famT :=
      Filter.mem_of_superset (hJopen t ht) fun r hr =>
        varField_congr_family hδT (fun s hs => (hT s hs).2) hr
    rw [S.covDA_congr hev]
    exact hcT t
  have hdzT : deriv zT 0 = (e1, 0) := (hasDerivAt_zT 0).deriv
  have hrdM : ∀ t ∈ Ioo L R, t < 1 →
      fderiv ℝ (fun q => phaseRead eMinus C q t) (zT 0) (e1, 0) = (e1, 0) := fun t ht ht1 => by
    have h := read_deriv hVP contDiff_zT hzT0 hδT hT eMinus_mem ht (gamma_mem_eMinus ht1)
      (hasDerivAt_eMinus_famT ht1)
    rw [hdzT, ← hzT0] at h
    exact h
  have hrdP : ∀ t ∈ Ioo L R, -1 < t →
      fderiv ℝ (fun q => phaseRead ePlus C q t) (zT 0) (e1, 0) = (e1, 0) := fun t ht ht1 => by
    have h := read_deriv hVP contDiff_zT hzT0 hδT hT ePlus_mem ht (gamma_mem_ePlus ht1)
      (hasDerivAt_ePlus_famT ht1)
    rw [hdzT, ← hzT0] at h
    exact h
  -- the output-chart Christoffel term in the direction `e₁`, from the general variation identity
  have hΓ : ∀ (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier),
      (e = eMinus ∨ e = ePlus) → ∀ t ∈ Ioo L R, gamma t ∈ e.source →
      fderiv ℝ (fun q => phaseRead e C q t) (zT 0) (e1, 0) = (e1, 0) →
      (S.metric e he).Γ (e (gamma t)) (deriv (fun τ => e (gamma τ)) t) e1 =
        (StrictC2.da t / StrictC2.a t) • e1 := by
    intro e he hee t ht hte hrd
    obtain ⟨-, -, -, -, -, -, hout⟩ := hVP zT δT hδT (fun s hs => (hT s hs).1)
      contDiff_zT.contDiffOn hzT0
    obtain ⟨-, -, hZ⟩ := hout e he t ht hte
    rw [hdzT, ← hzT0, hrd] at hZ
    have hl : rep e gamma (S.covDA gamma (varField fun s => C (zT s))) t =
        (StrictC2.da t / StrictC2.a t) • e1 := by
      rw [show rep e gamma (S.covDA gamma (varField fun s => C (zT s))) t =
        rep e gamma (physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • e1)) t by
          simp only [rep, hcovT t ht]]
      exact rep_physField_e1 hee hte
    rw [hl] at hZ
    simp only [zero_add] at hZ
    exact hZ.symm
  -- `Γ₀(x₀)(v₀, e₁) = 0` at `t₀ = 0`
  have hΓ0 : (S.met (gamma 0)).Γ (SG22Spec.z0 (E := E4) gamma 0).1
      (SG22Spec.z0 (E := E4) gamma 0).2 e1 = 0 := by
    obtain ⟨-, -, -, -, -, hc0, -⟩ := hVP zT δT hδT (fun s hs => (hT s hs).1)
      contDiff_zT.contDiffOn hzT0
    rw [hdzT, hcovT 0 (hJ (by norm_num) (by norm_num))] at hc0
    simp only [zero_add] at hc0
    rw [← hc0, physField_gamma_zero _ (by simp [StrictC2.ev])]
    simp [StrictC2.da]
  -- the velocity family
  have hzV0 : zV 0 = SG22Spec.z0 gamma 0 := by rw [hz0]; simp [zV]
  obtain ⟨δV, hδV, hδVV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zV s ∈ V := by
    have hN : zV ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      contDiff_zV.continuous.continuousAt.preimage_mem_nhds
        (hVo.mem_nhds (by rw [hzV0]; exact hz₀V))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  have hdzV : deriv zV 0 = (0, e1) := (hasDerivAt_zV 0).deriv
  obtain ⟨-, -, -, hjacV, hv0V, hc0V, houtV⟩ :=
    hVP zV δV hδV hδVV contDiff_zV.contDiffOn hzV0
  rw [hdzV] at hv0V hc0V houtV
  have h0J : (0 : ℝ) ∈ Ioo L R := hJ (by norm_num) (by norm_num)
  have hBJ : S.IsJacobiAlong gamma (physField gamma (fun r => Bint r • e1)) (Ioo L R) :=
    fun t _ => bField_isJacobi t (mem_univ t)
  have hB0 : physField gamma (fun r => Bint r • e1) 0 = 0 := by
    rw [physField_gamma_zero _ (by simp [StrictC2.ev]), Bint_zero, zero_smul]
  have hcB0 : S.covDA gamma (physField gamma (fun r => Bint r • e1)) 0 = e1 := by
    rw [covDA_bField, physField_gamma_zero _ (by simp [StrictC2.ev]), gB_zero, one_smul]
  have heqV := LorentzSpacetimeC2.IsJacobiAlong.eqOn₂ S gamma_isSpacetimeGeodesic isOpen_Ioo
    isPreconnected_Ioo (subset_univ _) hjacV hBJ h0J (hv0V.trans hB0.symm)
    (by rw [hc0V, hcB0]; simp)
  have hvV : ∀ t ∈ Ioo L R, varField (fun s => C (zV s)) t =
      physField gamma (fun r => Bint r • e1) t := fun t ht => (heqV ht).1
  have hcovV : ∀ t ∈ Ioo L R, S.covDA gamma (varField fun s => C (zV s)) t =
      physField gamma (fun r => ((StrictC2.a r ^ 2)⁻¹ +
        StrictC2.da r / StrictC2.a r * Bint r) • e1) t := fun t ht =>
    (heqV ht).2.trans (covDA_bField t)
  have hrdV : ∀ (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier),
      (e = eMinus ∨ e = ePlus) → ∀ t ∈ Ioo L R, gamma t ∈ e.source →
      fderiv ℝ (fun q => phaseRead e C q t) (zT 0) (e1, 0) = (e1, 0) →
      fderiv ℝ (fun q => phaseRead e C q t) (zV 0) (0, e1) =
        (Bint t • e1, (StrictC2.a t ^ 2)⁻¹ • e1) := by
    intro e he hee t ht hte hrd
    obtain ⟨-, hW, hZ⟩ := houtV e he t ht hte
    rw [← hzV0] at hW hZ
    have hWv : rep e gamma (varField fun s => C (zV s)) t = Bint t • e1 := by
      rw [show rep e gamma (varField fun s => C (zV s)) t =
        rep e gamma (physField gamma (fun r => Bint r • e1)) t by simp only [rep, hvV t ht]]
      exact rep_physField_e1 hee hte
    have hZv : rep e gamma (S.covDA gamma (varField fun s => C (zV s))) t =
        ((StrictC2.a t ^ 2)⁻¹ + StrictC2.da t / StrictC2.a t * Bint t) • e1 := by
      rw [show rep e gamma (S.covDA gamma (varField fun s => C (zV s))) t =
        rep e gamma (physField gamma (fun r => ((StrictC2.a r ^ 2)⁻¹ +
          StrictC2.da r / StrictC2.a r * Bint r) • e1)) t by simp only [rep, hcovV t ht]]
      exact rep_physField_e1 hee hte
    rw [hWv] at hW
    rw [hZv, ← hW, map_smul, hΓ e he hee t ht hte hrd, smul_smul] at hZ
    refine Prod.ext hW.symm ?_
    rw [eq_comm, ← eq_sub_iff_add_eq] at hZ
    rw [hZ, ← sub_smul]
    congr 1
    ring
  refine ⟨gamma_not_mem_eMinus (by norm_num), gamma_not_mem_ePlus (by norm_num),
    chartAt_gamma_zero, hz0, by simp [zT], by simp [zV], a_two, a_neg_two, Bint_pos (by norm_num),
    Bint_neg_two, L, R, V, C, hF, hVP, hRP, hEP, ⟨δT, hδT, hT⟩,
    fun t ht => ⟨hvT t ht, hcovT t ht⟩, hrdM, hrdP, ⟨δV, hδV, hδVV⟩,
    fun t ht => ⟨hvV t ht, hcovV t ht⟩,
    fun t ht ht1 => hrdV eMinus eMinus_mem (Or.inl rfl) t ht (gamma_mem_eMinus ht1)
      (hrdM t ht ht1),
    fun t ht ht1 => hrdV ePlus ePlus_mem (Or.inr rfl) t ht (gamma_mem_ePlus ht1)
      (hrdP t ht ht1), ?_, ?_, ?_, ?_, ?_⟩
  · -- matrix column
    intro t ht i
    have hgA : ∀ (U U' V' : ℝ → E4), U t = U' t → S.gA gamma V' U t = S.gA gamma V' U' t :=
      fun U U' V' h => by simp only [LorentzSpacetimeC2.gA, h]
    have hx0 : (H (gamma t)) 0 = t := H_gamma_zero t
    have hA : S.jacobiMatA gamma tFrame (fun _ => varField fun s => C (zV s)) t i 0 =
        StrictC2.g (H (gamma t)) (tPhys i t) (Bint t • e1) := by
      show S.gA gamma (tFrame i) (varField fun s => C (zV s)) t = _
      rw [hgA _ (physField gamma (fun r => Bint r • e1)) _ (hvV t ht)]
      exact gA_physField gamma (tPhys i) (fun r => Bint r • e1) t
    have hP : S.jacobiMatA' gamma tFrame (fun _ => varField fun s => C (zV s)) t i 0 =
        StrictC2.g (H (gamma t)) (tPhys i t) (gB t • e1) := by
      show S.gA gamma (tFrame i) (S.covDA gamma (varField fun s => C (zV s))) t = _
      rw [hgA _ (physField gamma (fun r => gB r • e1)) _ (hcovV t ht)]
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
  all_goals
    obtain ⟨-, hEPab⟩ := hEP
    obtain ⟨V', -, -, -, -, -, -, -, -, hform, -⟩ := hEPab eMinus eMinus_mem ePlus ePlus_mem
      (gamma_mem_eMinus (by norm_num)) (gamma_mem_ePlus (by norm_num))
  · -- endpoint position derivative, velocity direction
    obtain ⟨h1, -⟩ := hform (0, e1) _ hBJ hB0 (by rw [hcB0, hz0]; simp)
    rw [hzV0, h1, rep_physField_e1 (Or.inl rfl) (gamma_mem_eMinus (by norm_num)),
      rep_physField_e1 (Or.inr rfl) (gamma_mem_ePlus (by norm_num))]
  · -- endpoint phase derivative, velocity direction
    obtain ⟨-, h2⟩ := hform (0, e1) _ hBJ hB0 (by rw [hcB0, hz0]; simp)
    have hm := hrdV eMinus eMinus_mem (Or.inl rfl) (-2) (hJ le_rfl (by norm_num))
      (gamma_mem_eMinus (by norm_num)) (hrdM (-2) (hJ le_rfl (by norm_num)) (by norm_num))
    have hp := hrdV ePlus ePlus_mem (Or.inr rfl) 2 (hJ (by norm_num) le_rfl)
      (gamma_mem_ePlus (by norm_num)) (hrdP 2 (hJ (by norm_num) le_rfl) (by norm_num))
    rw [hzV0, h2]
    obtain ⟨-, -, -, -, -, -, houtV'⟩ := hVP zV δV hδV hδVV contDiff_zV.contDiffOn hzV0
    have hWm := houtV' eMinus eMinus_mem (-2) (hJ le_rfl (by norm_num))
      (gamma_mem_eMinus (by norm_num))
    have hWp := houtV' ePlus ePlus_mem 2 (hJ (by norm_num) le_rfl)
      (gamma_mem_ePlus (by norm_num))
    rw [hdzV, ← hzV0, hm] at hWm
    rw [hdzV, ← hzV0, hp] at hWp
    obtain ⟨-, hWm1, hWm2⟩ := hWm
    obtain ⟨-, hWp1, hWp2⟩ := hWp
    have e_m : rep eMinus gamma (physField gamma fun r => Bint r • e1) (-2) =
        rep eMinus gamma (varField fun s => C (zV s)) (-2) := by
      simp only [rep, hvV (-2) (hJ le_rfl (by norm_num))]
    have e_p : rep ePlus gamma (physField gamma fun r => Bint r • e1) 2 =
        rep ePlus gamma (varField fun s => C (zV s)) 2 := by
      simp only [rep, hvV 2 (hJ (by norm_num) le_rfl)]
    have c_m : rep eMinus gamma (S.covDA gamma (physField gamma fun r => Bint r • e1)) (-2) =
        rep eMinus gamma (S.covDA gamma (varField fun s => C (zV s))) (-2) := by
      simp only [rep, (heqV (hJ le_rfl (by norm_num))).2]
    have c_p : rep ePlus gamma (S.covDA gamma (physField gamma fun r => Bint r • e1)) 2 =
        rep ePlus gamma (S.covDA gamma (varField fun s => C (zV s))) 2 := by
      simp only [rep, (heqV (hJ (by norm_num) le_rfl)).2]
    rw [e_m, e_p, c_m, c_p, hWm1, hWm2, hWp1, hWp2, add_sub_cancel_right,
      add_sub_cancel_right, a_neg_two, a_two]
    norm_num
  · -- endpoint phase derivative, position direction
    have hTJ : S.IsJacobiAlong gamma tJ (Ioo L R) := fun t ht => by
      have := hjT t (mem_univ t)
      rwa [show varField famT = tJ from funext varField_famT] at this
    have htJ0 : tJ 0 = e1 := by
      show physField gamma (fun _ => e1) 0 = e1
      rw [physField_gamma_zero _ (by simp [StrictC2.ev])]
    have hctJ0 : S.covDA gamma tJ 0 = 0 := by
      have := hcT 0
      rw [show varField famT = tJ from funext varField_famT] at this
      rw [this, physField_gamma_zero _ (by simp [StrictC2.ev])]
      simp [StrictC2.da]
    obtain ⟨-, h2⟩ := hform (e1, 0) tJ hTJ htJ0 (by
      rw [hctJ0]
      show (0 : E4) = 0 + (S.met (gamma 0)).Γ (SG22Spec.z0 (E := E4) gamma 0).1
        (SG22Spec.z0 (E := E4) gamma 0).2 e1
      rw [hΓ0, add_zero])
    rw [hzT0, h2]
    have hm := hrdM (-2) (hJ le_rfl (by norm_num)) (by norm_num)
    have hp := hrdP 2 (hJ (by norm_num) le_rfl) (by norm_num)
    have hΓm := hΓ eMinus eMinus_mem (Or.inl rfl) (-2) (hJ le_rfl (by norm_num))
      (gamma_mem_eMinus (by norm_num)) hm
    have hΓp := hΓ ePlus ePlus_mem (Or.inr rfl) 2 (hJ (by norm_num) le_rfl)
      (gamma_mem_ePlus (by norm_num)) hp
    have r_m : rep eMinus gamma tJ (-2) = e1 := by
      have := rep_physField_e1 (c := fun _ => (1 : ℝ)) (γ := gamma) (Or.inl rfl)
        (gamma_mem_eMinus (show (-2 : ℝ) < 1 by norm_num))
      simpa [tJ] using this
    have r_p : rep ePlus gamma tJ 2 = e1 := by
      have := rep_physField_e1 (c := fun _ => (1 : ℝ)) (γ := gamma) (Or.inr rfl)
        (gamma_mem_ePlus (show (-1 : ℝ) < 2 by norm_num))
      simpa [tJ] using this
    have cv : ∀ (e : OpenPartialHomeomorph Carrier E4), (e = eMinus ∨ e = ePlus) →
        ∀ t : ℝ, gamma t ∈ e.source → rep e gamma (S.covDA gamma tJ) t =
          (StrictC2.da t / StrictC2.a t) • e1 := fun e hee t hte => by
      have := hcT t
      rw [show varField famT = tJ from funext varField_famT] at this
      rw [show rep e gamma (S.covDA gamma tJ) t = rep e gamma
        (physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • e1)) t by
          simp only [rep, this]]
      exact rep_physField_e1 hee hte
    rw [r_m, r_p, cv eMinus (Or.inl rfl) (-2) (gamma_mem_eMinus (by norm_num)),
      cv ePlus (Or.inr rfl) 2 (gamma_mem_ePlus (by norm_num)), hΓm, hΓp, sub_self, sub_self]
  · -- transition on the overlap
    intro z hz t ht hsM hsP
    exact htrans eMinus ePlus eMinus_mem ePlus_mem (t, z)
      ⟨hJ (by linarith [ht.1]) (by linarith [ht.2]), hz⟩ hsM hsP

/-- The actual derivative of the pair of endpoint phase readings is the pair of the actual
derivatives of the readings (same family). -/
theorem fderiv_endPhase {γ : ℝ → Carrier} {L R : ℝ} {V : Set (E4 × E4)}
    {C : E4 × E4 → ℝ → Carrier} (hF : SG22Spec.FamilyProps S γ univ (-2) 2 0 L R V C)
    {ea eb : OpenPartialHomeomorph Carrier E4} (hea : ea ∈ atlas E4 Carrier)
    (heb : eb ∈ atlas E4 Carrier) {a' b' : ℝ} (ha : a' ∈ Ioo L R) (hb : b' ∈ Ioo L R)
    (hsa : γ a' ∈ ea.source) (hsb : γ b' ∈ eb.source) (h : E4 × E4) :
    fderiv ℝ (fun z => (phaseRead ea C z a', phaseRead eb C z b')) (SG22Spec.z0 γ 0) h =
      (fderiv ℝ (fun q => phaseRead ea C q a') (SG22Spec.z0 γ 0) h,
        fderiv ℝ (fun q => phaseRead eb C q b') (SG22Spec.z0 γ 0) h) := by
  obtain ⟨-, -, -, -, -, hz₀V, -, -, hcent, -, hread, -, -⟩ := hF
  have hda : ContDiffAt ℝ 1 (fun z => phaseRead ea C z a') (SG22Spec.z0 γ 0) :=
    contDiffAt_comp_of_eq (hread ea hea (a', SG22Spec.z0 γ 0) ⟨ha, hz₀V⟩
      (by rw [(hcent a' ha).1]; exact hsa)) (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hdb : ContDiffAt ℝ 1 (fun z => phaseRead eb C z b') (SG22Spec.z0 γ 0) :=
    contDiffAt_comp_of_eq (hread eb heb (b', SG22Spec.z0 γ 0) ⟨hb, hz₀V⟩
      (by rw [(hcent b' hb).1]; exact hsb)) (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hpa := (hda.differentiableAt (by norm_num)).hasFDerivAt
  have hpb := (hdb.differentiableAt (by norm_num)).hasFDerivAt
  rw [(hpa.prodMk hpb).fderiv]
  rfl

/-- **§6 nonzero null controls on `[-2,2]`.** -/
theorem control_compactN : SG22Spec.ControlCompactN := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcN, -, -, -, hrPN, -, -, -⟩ := control_position
  have hz0 := z0_gammaN
  obtain ⟨L, R, V, C, hF, hVP, hRP, hEP⟩ := LorentzSpacetimeC2.compact_segment S gammaN univ
    (-2) 2 0 gammaN_isSpacetimeGeodesic (by norm_num) (subset_univ _) ⟨by norm_num, by norm_num⟩
  obtain ⟨hL2, h2R, -⟩ := id hF
  have hJ : ∀ {t : ℝ}, -2 ≤ t → t ≤ 2 → t ∈ Ioo L R := fun h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hzN0 : zN 0 = SG22Spec.z0 gammaN 0 := by rw [hz0]; simp [zN]
  obtain ⟨δN, hδN, hN⟩ := family_ident hF famN_isGeodesic contDiff_zN.continuous hzN0
    (fun s => by rw [chartAt_gammaN_zero]; exact famN_mem_ePlus s)
    (fun s => by
      rw [chartAt_gammaN_zero, hrPN s 0 (by norm_num)]
      simp [zN])
  have hvN : ∀ t ∈ Ioo L R, varField (fun s => C (zN s)) t = nJ t := fun t ht =>
    (varField_congr_family hδN (fun s hs => (hN s hs).2) ht).trans (varField_famN t)
  have hcovN : ∀ t ∈ Ioo L R, S.covDA gammaN (varField fun s => C (zN s)) t =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • e1) t := fun t ht => by
    have hev : (varField fun s => C (zN s)) =ᶠ[𝓝 t] varField famN :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun r hr =>
        varField_congr_family hδN (fun s hs => (hN s hs).2) hr
    rw [S.covDA_congr hev]
    exact hcN t
  have hdzN : deriv zN 0 = (e1, 0) := (hasDerivAt_zN 0).deriv
  have hm2 : (-2 : ℝ) ∈ Ioo L R := hJ le_rfl (by norm_num)
  have hp2 : (2 : ℝ) ∈ Ioo L R := hJ (by norm_num) le_rfl
  have hrdM : fderiv ℝ (fun q => phaseRead eMinus C q (-2)) (SG22Spec.z0 gammaN 0) (e1, 0) =
      (e1, 0) := by
    have h := read_deriv hVP contDiff_zN hzN0 hδN hN eMinus_mem hm2
      (gammaN_mem_eMinus (by norm_num)) (hasDerivAt_eMinus_famN (by norm_num))
    rwa [hdzN] at h
  have hrdP : fderiv ℝ (fun q => phaseRead ePlus C q 2) (SG22Spec.z0 gammaN 0) (e1, 0) =
      (e1, 0) := by
    have h := read_deriv hVP contDiff_zN hzN0 hδN hN ePlus_mem hp2
      (gammaN_mem_ePlus (by norm_num)) (hasDerivAt_ePlus_famN (by norm_num))
    rwa [hdzN] at h
  refine ⟨gammaN_not_mem_eMinus (by norm_num), gammaN_not_mem_ePlus (by norm_num),
    chartAt_gammaN_zero, hz0, by simp [zN], L, R, V, C, hF, hVP, hRP, hEP, ⟨δN, hδN, hN⟩,
    fun t ht => ⟨hvN t ht, hcovN t ht⟩, ?_⟩
  rw [hzN0, fderiv_endPhase hF eMinus_mem ePlus_mem hm2 hp2 (gammaN_mem_eMinus (by norm_num))
    (gammaN_mem_ePlus (by norm_num)), hrdM, hrdP]

/-- **§7.1 chart boundary is not space-time incompleteness** (SG-19 `control_chartBoundary`
with the general `[-2,2]` family). -/
theorem negative_chartBoundary : SG22Spec.NegativeChartBoundary := by
  obtain ⟨L, R, V, C, hF, -⟩ := LorentzSpacetimeC2.compact_segment S gamma univ (-2) 2 0
    gamma_isSpacetimeGeodesic (by norm_num) (subset_univ _) ⟨by norm_num, by norm_num⟩
  refine ⟨control_chartBoundary, fun s hs => gamma_not_mem_ePlus hs, fun h => ?_, L, R, V, C, hF⟩
  have h2 : (2 : ℝ) ∈ Iio 1 := h ⟨by norm_num, le_rfl⟩
  exact absurd (show (2 : ℝ) < 1 from h2) (by norm_num)

end TwoChart

end SingularityLab.Geometry
