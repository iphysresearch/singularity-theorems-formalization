import SingularityLab.Geometry.NullGenerator

/-!
# SG-04 B: chart-described variations and a variation whose initial curve is prescribed

SG-02's pointwise energy argument for the exponential variation `expVar γ V Z`
(`energy_neg_null`, `expVar_future`, `expVar_c1`) only uses that near every `(0,t₁)` the family
has a `C³` chart representative with base `γ`, variation field `V` and covariant `s`-acceleration
`Z`.  This module isolates that property (`ChartVarAt`) and proves the three conclusions for any
family having it (`ChartVarAt.energy_derivs`, `energy_neg_of_chartVar`,
`future_of_chartVar`, `c1_of_chartVar`).

It then constructs the **modified chart variation**
`F(s,t) = exp_{γ(t)}(s V(t) + (s²/2) Z(t) + h(t) R(s))` (`LorentzMetric.expVarModC`), where
`R(0) = R'(0) = R''(0) = 0`; it has the same base, variation field and acceleration
(`expVarModC_local`), hence the same first and second energy variation, but if `h(0) = 1` and
`R(s) = Φ_{x₀}(β(s)) − s β'(0) − (s²/2)(β''(0) + Γ(β'(0),β'(0)))` its initial curve is exactly
the given chart curve `β` (`expVarModC_start`, using `exp_{x₀} ∘ Φ_{x₀} = id` of the uniform
normal data).  This is the variation **with initial end point on the surface** required for the
focal-point exit of trapped surfaces (the SG-02 `surface_energy_variation` only matched the
2-jet).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- **General exponential `s`-curves**: for `W(0) = 0`, `W'(0) = v`, `W''(0) = z`, the curve
`s ↦ exp_x(W(s))` has velocity `v` and acceleration `z − Γ(v,v)` at `0`. -/
theorem scurveW {x : E} (hx : x ∈ M.U) {W W' : ℝ → E} {v z : E} (hW0 : W 0 = 0)
    (hW : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt W (W' s) s) (hW'0 : W' 0 = v)
    (hW' : HasDerivAt W' z 0) :
    HasDerivAt (fun s : ℝ => M.expC x (W s)) v 0 ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => M.expC x (W s))
      (fderiv ℝ (M.expC x) (W s) (W' s)) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ (M.expC x) (W s) (W' s)) (-M.Γ x v v + z) 0 := by
  have hWc : ContinuousAt W 0 := hW.self_of_nhds.continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ((1 : ℝ), (x, W s)) ∈ M.flowDom := by
    have hc : ContinuousAt (fun s : ℝ => (x, W s)) 0 := continuousAt_const.prodMk hWc
    exact hc.preimage_mem_nhds (by rw [hW0]; exact expC_nhds hx)
  have hsm : ContDiffAt ℝ 2 (M.expC x) 0 :=
    ((contDiffAt_expC (flowDom_one_zero hx).1).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (M.expC x)) 0 :=
    (hsm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => M.expC x (W s))
      (fderiv ℝ (M.expC x) (W s) (W' s)) s := by
    filter_upwards [hev, hW] with s hs hWs
    exact (differentiableAt_expC_right hs).hasFDerivAt.comp_hasDerivAt s hWs
  refine ⟨?_, hloc, ?_⟩
  · have := hloc.self_of_nhds
    simpa [hW0, hW'0, fderiv_expC_zero hx] using this
  · have h1 : HasDerivAt (fun s => fderiv ℝ (M.expC x) (W s))
        (fderiv ℝ (fderiv ℝ (M.expC x)) 0 v) 0 := by
      have := hdd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hW.self_of_nhds hW0.symm
      rwa [hW'0] at this
    have := h1.clm_apply hW'
    simp only [hW0, hW'0] at this
    rw [fderiv2_expC_zero hx, fderiv_expC_zero hx] at this
    exact this

/-- **Modified chart exponential variation** `(s,t) ↦ exp_{γ t}(s V t + (s²/2) Z t + h t • R s)`. -/
noncomputable def expVarModC (M : LorentzMetric E) (γ V Z : ℝ → E) (h : ℝ → ℝ) (R : ℝ → E)
    (q : ℝ × ℝ) : E :=
  M.expC (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2 + h q.2 • R q.1)

/-- **Local structure of the modified variation**: a `C³` variation near `(0,t₁)` with base
slice `γ`, variation field `V` and acceleration `Z`, provided `R(0) = R'(0) = R''(0) = 0`. -/
theorem expVarModC_local {γ V Z : ℝ → E} {I : Set ℝ} (hγ : M.IsGeodesic γ I) {t₁ : ℝ}
    (ht₁ : t₁ ∈ I) (hV : ContDiffAt ℝ 3 V t₁) (hZ : ContDiffAt ℝ 3 Z t₁) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 3 h) {R : ℝ → E} (hR : ContDiffAt ℝ 3 R 0) (hR0 : R 0 = 0)
    (hR1 : deriv R 0 = 0) (hR2 : deriv (deriv R) 0 = 0) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧
      (∀ q ∈ O, q.2 ∈ I ∧
        ((1 : ℝ), (γ q.2, q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2 + h q.2 • R q.1)) ∈ M.flowDom) ∧
      M.IsVariation (M.expVarModC γ V Z h R) O ∧
      ∀ t, ((0 : ℝ), t) ∈ O → M.expVarModC γ V Z h R (0, t) = γ t ∧
        fderiv ℝ (M.expVarModC γ V Z h R) (0, t) (1, 0) = V t ∧
        IsVariation.acc (M.expVarModC γ V Z h R) M t = Z t := by
  set G : ℝ × ℝ → E × E := fun q => (γ q.2, q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2 + h q.2 • R q.1)
  have hγs : ∀ t ∈ I, ContDiffAt ℝ 3 γ t := fun t ht =>
    ((hγ.contDiffOn.contDiffAt (hγ.isOpen.mem_nhds ht))).of_le (WithTop.coe_le_coe.2 le_top)
  have hGs : ∀ q : ℝ × ℝ, q.2 ∈ I → ContDiffAt ℝ 3 V q.2 → ContDiffAt ℝ 3 Z q.2 →
      ContDiffAt ℝ 3 R q.1 → ContDiffAt ℝ 3 G q := fun q hq hVq hZq hRq => by
    refine ((hγs _ hq).comp q contDiffAt_snd).prodMk ?_
    refine ((contDiffAt_fst.smul (hVq.comp q contDiffAt_snd)).add ?_).add ?_
    · exact ((contDiffAt_fst.pow 2).div_const 2).smul (hZq.comp q contDiffAt_snd)
    · exact (hh.contDiffAt.comp q contDiffAt_snd).smul (hRq.comp q contDiffAt_fst)
  have hG0 : G (0, t₁) = (γ t₁, 0) := by simp [G, hR0]
  have hU1 : γ t₁ ∈ M.U := hγ.mem_U t₁ ht₁
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), t₁), q.2 ∈ I ∧ ContDiffAt ℝ 3 V q.2 ∧ ContDiffAt ℝ 3 Z q.2 ∧
      ContDiffAt ℝ 3 R q.1 ∧ ((1 : ℝ), G q) ∈ M.flowDom := by
    have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((0 : ℝ), t₁)) (𝓝 t₁) :=
      continuous_snd.continuousAt
    have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 ((0 : ℝ), t₁)) (𝓝 0) :=
      continuous_fst.continuousAt
    have hGc : ContinuousAt G ((0 : ℝ), t₁) := (hGs _ ht₁ hV hZ hR).continuousAt
    have hG' := hGc.tendsto
    rw [hG0] at hG'
    filter_upwards [hsnd.eventually (hγ.isOpen.mem_nhds ht₁),
      hsnd.eventually (hV.eventually (by simp)), hsnd.eventually (hZ.eventually (by simp)),
      hfst.eventually (hR.eventually (by simp)), hG'.eventually (expC_nhds hU1)] with
      q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨O, hOsub, hOo, hOmem⟩ := mem_nhds_iff.1 hev
  have hF : ∀ q ∈ O, ContDiffAt ℝ 3 (M.expVarModC γ V Z h R) q ∧ M.expVarModC γ V Z h R q ∈ M.U := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hOsub hq
    refine ⟨?_, expC_mem_U h5⟩
    have hE := ((contDiffAt_expC h5).of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiffAt ℝ 3 (fun q : E × E => M.expC q.1 q.2) (G q))
    exact hE.comp q (hGs q h1 h2 h3 h4)
  have hvar : M.IsVariation (M.expVarModC γ V Z h R) O := ⟨hOo, fun q hq => (hF q hq).1,
    fun q hq => (hF q hq).2⟩
  refine ⟨O, hOo, hOmem, fun q hq => ⟨(hOsub hq).1, (hOsub hq).2.2.2.2⟩, hvar, fun t ht => ?_⟩
  have htI : t ∈ I := (hOsub ht).1
  have hUt : γ t ∈ M.U := hγ.mem_U t htI
  -- the `s`-slice
  set W : ℝ → E := fun s => s • V t + (s ^ 2 / 2) • Z t + h t • R s
  set W' : ℝ → E := fun s => V t + s • Z t + h t • deriv R s
  have hRd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt R (deriv R s) s := by
    filter_upwards [hR.eventually (by simp)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt
  have hW : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt W (W' s) s := by
    filter_upwards [hRd] with s hs
    have h1 := (hasDerivAt_id s).smul_const (V t)
    have h2 := ((hasDerivAt_pow 2 s).div_const 2).smul_const (Z t)
    have h3 := hs.const_smul (h t)
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp only [one_smul, W']
    congr 2; congr 1; norm_num
  have hR'd : HasDerivAt (deriv R) 0 0 := by
    have hd : DifferentiableAt ℝ (deriv R) 0 := by
      have h2 : ContDiffAt ℝ 2 (fun s => fderiv ℝ R s 1) 0 :=
        (hR.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      exact h2.differentiableAt (by norm_num)
    have := hd.hasDerivAt
    rwa [hR2] at this
  have hW'd : HasDerivAt W' (Z t) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Z t)).const_add (V t)
    have h2 := hR'd.const_smul (h t)
    have := h1.fun_add h2
    simpa [W'] using this
  have hW0 : W 0 = 0 := by simp [W, hR0]
  have hW'0 : W' 0 = V t := by simp [W', hR1]
  obtain ⟨hs1, hs2, hs3⟩ := scurveW (M := M) hUt hW0 hW hW'0 hW'd
  have hslice : ∀ σ, (σ, t) ∈ O → fderiv ℝ (M.expVarModC γ V Z h R) (σ, t) (1, 0) =
      deriv (fun σ' => M.expVarModC γ V Z h R (σ', t)) σ := fun σ hσ =>
    (hasDerivAt_slice_fst (hvar.differentiableAt hσ)).deriv.symm
  have hF0 : M.expVarModC γ V Z h R (0, t) = γ t := by
    simp only [expVarModC]; simp [hR0, expC_zero hUt]
  have hFV : fderiv ℝ (M.expVarModC γ V Z h R) (0, t) (1, 0) = V t := by
    rw [hslice 0 ht]; exact hs1.deriv
  refine ⟨hF0, hFV, ?_⟩
  have hevO := hvar.eventually_mem_fst ht
  have heq : (fun σ => fderiv ℝ (M.expVarModC γ V Z h R) (σ, t) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun σ => fderiv ℝ (M.expC (γ t)) (W σ) (W' σ) := by
    filter_upwards [hevO, hs2] with σ hσ h2
    rw [hslice σ hσ]; exact h2.deriv
  have hd2 : HasDerivAt (fun σ => fderiv ℝ (M.expVarModC γ V Z h R) (σ, t) (1, 0))
      (fderiv ℝ (fderiv ℝ (M.expVarModC γ V Z h R)) (0, t) (1, 0) (1, 0)) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => fderiv ℝ (M.expVarModC γ V Z h R) r (1, 0))
      (s := 0) (t := t) (differentiableAt_fderiv_apply (hvar.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hvar.differentiableAt_fderiv ht)] at h
  have h2 := hd2.unique (hs3.congr_of_eventuallyEq heq)
  simp only [IsVariation.acc, h2, hF0, hFV]
  abel

/-- **Normal coordinates of a curve through the base point**: for `w(s) = Φ_{x₀}(β(s))`,
`w(0) = 0`, `w'(0) = β'(0)`, `w''(0) = β''(0) + Γ(β'(0),β'(0))`, and `exp_{x₀}(w(s)) = β(s)` near
`0`. -/
theorem UNData.Φ_curve {x₀ : E} (D : M.UNData x₀) {β : ℝ → E} (hβ : ContDiffAt ℝ 3 β 0)
    (hβ0 : β 0 = x₀) :
    D.Φ x₀ (β 0) = 0 ∧ ContDiffAt ℝ 3 (fun s => D.Φ x₀ (β s)) 0 ∧
      deriv (fun s => D.Φ x₀ (β s)) 0 = deriv β 0 ∧
      deriv (deriv (fun s => D.Φ x₀ (β s))) 0 =
        deriv (deriv β) 0 + M.Γ x₀ (deriv β 0) (deriv β 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), M.expC x₀ (D.Φ x₀ (β s)) = β s := by
  set w : ℝ → E := fun s => D.Φ x₀ (β s)
  have hx₀ : x₀ ∈ Metric.ball x₀ D.r := Metric.mem_ball_self D.r_pos
  have hxU : x₀ ∈ M.U := D.mem_U (D.ball_r_sub hx₀)
  have hβb : ∀ᶠ s in 𝓝 (0 : ℝ), β s ∈ Metric.ball x₀ D.r :=
    hβ.continuousAt.preimage_mem_nhds (by rw [hβ0]; exact Metric.isOpen_ball.mem_nhds hx₀)
  have hβ0m : β 0 ∈ Metric.ball x₀ D.r := by rw [hβ0]; exact hx₀
  have hw : ContDiffAt ℝ 3 w 0 := by
    have h1 : ContDiffAt ℝ 3 (fun q : E × E => D.Φ q.1 q.2) (x₀, β 0) :=
      (D.contDiffAt_Φ hx₀ hβ0m).of_le (WithTop.coe_le_coe.2 le_top)
    exact h1.comp (g := fun q : E × E => D.Φ q.1 q.2) (f := fun s => (x₀, β s)) 0
      (contDiffAt_const.prodMk hβ)
  have hw0 : w 0 = 0 := by simp only [w, hβ0]; exact D.Φ_self hx₀
  have hexp : ∀ᶠ s in 𝓝 (0 : ℝ), M.expC x₀ (w s) = β s := by
    filter_upwards [hβb] with s hs
    exact D.exp_Φ x₀ hx₀ _ hs
  -- derivatives of `w`
  have hwd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt w (deriv w s) s := by
    filter_upwards [hw.eventually (by simp)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt
  have hw2 : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 := by
    have h2 : ContDiffAt ℝ 2 (fun s => fderiv ℝ w s 1) 0 :=
      (hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (h2.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨hs1, hs2, hs3⟩ := scurveW (M := M) hxU hw0 hwd rfl hw2
  -- comparison with `β`
  have hβd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt β (deriv β s) s := by
    filter_upwards [hβ.eventually (by simp)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ (M.expC x₀) (w s) (deriv w s) = deriv β s := by
    have hexp' := hexp.eventually_nhds
    filter_upwards [hs2, hexp', hβd] with s h1 h2 h3
    exact h1.unique (h3.congr_of_eventuallyEq h2)
  have hv : deriv w 0 = deriv β 0 := by
    have := hfirst.self_of_nhds
    rwa [hw0, fderiv_expC_zero hxU] at this
  have hβ2 : HasDerivAt (deriv β) (deriv (deriv β) 0) 0 := by
    have h2 : ContDiffAt ℝ 2 (fun s => fderiv ℝ β s 1) 0 :=
      (hβ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (h2.differentiableAt (by norm_num)).hasDerivAt
  have hsecond := hs3.unique (hβ2.congr_of_eventuallyEq hfirst)
  refine ⟨hw0, hw, hv, ?_, hexp⟩
  rw [hv] at hsecond
  rw [← hsecond]
  abel

/-- The correction term `R(s) = Φ_{x₀}(β(s)) − s v − (s²/2) z`, `v = β'(0)`,
`z = β''(0) + Γ(β'(0),β'(0))`. -/
noncomputable def UNData.corr {x₀ : E} (D : M.UNData x₀) (β : ℝ → E) : ℝ → E := fun s =>
  D.Φ x₀ (β s) - s • deriv β 0 - (s ^ 2 / 2) • (deriv (deriv β) 0 + M.Γ x₀ (deriv β 0) (deriv β 0))

/-- The correction term vanishes to second order and restores the curve. -/
theorem UNData.correction {x₀ : E} (D : M.UNData x₀) {β : ℝ → E} (hβ : ContDiffAt ℝ 3 β 0)
    (hβ0 : β 0 = x₀) :
    ContDiffAt ℝ 3 (D.corr β) 0 ∧ D.corr β 0 = 0 ∧ deriv (D.corr β) 0 = 0 ∧
      deriv (deriv (D.corr β)) 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), M.expC x₀ (s • deriv β 0 +
        (s ^ 2 / 2) • (deriv (deriv β) 0 + M.Γ x₀ (deriv β 0) (deriv β 0)) + D.corr β s) = β s := by
  set v := deriv β 0
  set z := deriv (deriv β) 0 + M.Γ x₀ (deriv β 0) (deriv β 0)
  set R := D.corr β
  have hRdef : R = fun s => D.Φ x₀ (β s) - s • v - (s ^ 2 / 2) • z := rfl
  obtain ⟨hw0, hw, hv, hz, hexp⟩ := D.Φ_curve hβ hβ0
  set w : ℝ → E := fun s => D.Φ x₀ (β s)
  have hRs : ContDiffAt ℝ 3 R 0 := by
    rw [hRdef]
    exact (hw.sub (contDiffAt_id.smul contDiffAt_const)).sub
      (((contDiffAt_id.pow 2).div_const 2).smul contDiffAt_const)
  have hwd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt w (deriv w s) s := by
    filter_upwards [hw.eventually (by simp)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt
  have hRd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt R (deriv w s - v - s • z) s := by
    filter_upwards [hwd] with s hs
    have h1 := (hasDerivAt_id s).smul_const v
    have h2 := ((hasDerivAt_pow 2 s).div_const 2).smul_const z
    rw [hRdef]
    refine ((hs.sub h1).sub h2).congr_deriv ?_
    simp only [one_smul]
    congr 1; congr 1; norm_num
  have hR1 : deriv R 0 = 0 := by
    rw [hRd.self_of_nhds.deriv]; simp [hv, v]
  have hderR : deriv R =ᶠ[𝓝 (0 : ℝ)] fun s => deriv w s - v - s • z :=
    hRd.mono fun s hs => hs.deriv
  have hw2 : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 := by
    have h2 : ContDiffAt ℝ 2 (fun s => fderiv ℝ w s 1) 0 :=
      (hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (h2.differentiableAt (by norm_num)).hasDerivAt
  have hR2' : HasDerivAt (fun s => deriv w s - v - s • z) (deriv (deriv w) 0 - z) 0 := by
    have := (hw2.sub_const v).fun_sub ((hasDerivAt_id (0 : ℝ)).smul_const z)
    simpa using this
  have hR2 : deriv (deriv R) 0 = 0 := by
    rw [hderR.deriv_eq, hR2'.deriv, hz]; simp [z]
  refine ⟨hRs, by simp [hRdef, hw0], hR1, hR2, ?_⟩
  filter_upwards [hexp] with s hs
  rw [hRdef]
  simp only
  rw [show s • v + (s ^ 2 / 2) • z + (D.Φ x₀ (β s) - s • v - (s ^ 2 / 2) • z) = D.Φ x₀ (β s) by
    abel]
  exact hs

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Chart-described variation** near `(0,t₁)`: in some atlas chart the family `c` has a `C³`
representative `Fe` with base `γ`, variation field `V` and covariant acceleration `Z`. -/
def ChartVarAt (c : ℝ × ℝ → X) (γ : ℝ → X) (V Z : ℝ → E) (I : Set ℝ) (t₁ : ℝ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (O : Set (ℝ × ℝ)) (Fe : ℝ × ℝ → E),
    IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧
    (∀ q ∈ O, q.2 ∈ I ∧ γ q.2 ∈ e.source ∧ c q ∈ e.source ∧ e (c q) = Fe q) ∧
    (S.metric e he).IsVariation Fe O ∧
    ∀ t, ((0 : ℝ), t) ∈ O → Fe (0, t) = e (γ t) ∧ fderiv ℝ Fe (0, t) (1, 0) = rep e γ V t ∧
      LorentzMetric.IsVariation.acc Fe (S.metric e he) t = rep e γ Z t

variable {S}

/-- The exponential variation is chart-described at every parameter. -/
theorem chartVarAt_expVar {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V Z : ℝ → E}
    (hV : SmoothAlong γ V I) (hZ : SmoothAlong γ Z I) {t₁ : ℝ} (ht₁ : t₁ ∈ I) :
    S.ChartVarAt (S.expVar γ V Z) γ V Z I t₁ := by
  obtain ⟨O, hOo, hOmem, hOI, hvar, hbase⟩ := S.expVar_local hγ ht₁ (hV t₁ ht₁) (hZ t₁ ht₁)
  exact ⟨_, chart_mem_atlas E (γ t₁), O, _, hOo, hOmem, hOI, hvar, hbase⟩

/-- **Energy variations of a chart-described family** (first and second, pointwise), and the
energy of the base slice. -/
theorem ChartVarAt.energy_derivs {c : ℝ × ℝ → X} {γ : ℝ → X} {V Z : ℝ → E} {I : Set ℝ} {t₁ : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (hc : S.ChartVarAt c γ V Z I t₁) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧ (∀ q ∈ O, q.2 ∈ I) ∧
      (∀ q ∈ O, ContDiffAt ℝ 2 (S.energyV c) q) ∧
      (∀ q ∈ O, CurveDiffAt (E := E) (fun t => c (q.1, t)) q.2) ∧
      ∀ t, ((0 : ℝ), t) ∈ O →
        S.energyV c (0, t) = S.gA γ (vel γ) (vel γ) t ∧
        HasDerivAt (fun s => S.energyV c (s, t)) (2 * S.gA γ (S.covDA γ V) (vel γ) t) 0 ∧
        HasDerivAt (fun s => deriv (fun s' => S.energyV c (s', t)) s)
          (2 * (S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t)) 0 := by
  obtain ⟨e, he, O, Fe, hOo, hOmem, hOI, hvar, hbase⟩ := hc
  have hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q :=
    fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
  refine ⟨O, hOo, hOmem, fun q hq => (hOI q hq).1, fun q hq => S.contDiffAt_energyV he hmem hvar hq,
    fun q hq => (S.curve_of_chart he hmem hvar hq).1, fun t ht => ?_⟩
  obtain ⟨hF0, hFV, hFZ⟩ := hbase t ht
  have htI : t ∈ I := (hOI _ ht).1
  have hte : γ t ∈ e.source := (hOI _ ht).2.1
  have hγd := hγ.curveDiffAt S htI
  have hevO := hvar.eventually_mem_snd ht
  have hbase_ev : (fun τ => Fe (0, τ)) =ᶠ[𝓝 t] fun τ => e (γ τ) :=
    hevO.mono fun τ hτ => (hbase τ hτ).1
  have hV_ev : (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) =ᶠ[𝓝 t] rep e γ V :=
    hevO.mono fun τ hτ => (hbase τ hτ).2.1
  have hZ_ev : LorentzMetric.IsVariation.acc Fe (S.metric e he) =ᶠ[𝓝 t] rep e γ Z :=
    hevO.mono fun τ hτ => (hbase τ hτ).2.2
  have hT : fderiv ℝ Fe (0, t) (0, 1) = rep e γ (vel γ) t := by
    rw [← hvar.deriv_snd ht, hbase_ev.deriv_eq, deriv_chart hγd he hte]
  have hEev : (fun s => S.energyV c (s, t)) =ᶠ[𝓝 0]
      fun s => (S.metric e he).g (Fe (s, t)) (fderiv ℝ Fe (s, t) (0, 1)) (fderiv ℝ Fe (s, t) (0, 1)) :=
    (hvar.eventually_mem_fst ht).mono fun s hs => S.energyV_chart he hmem hvar hs
  have hVd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t := by
    have h1 : DifferentiableAt ℝ (rep e γ V) t := by
      have := hvar.differentiableAt_fderiv ht
      have h2 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ Fe r (1, 0)) (s := 0) (t := t)
        (differentiableAt_fderiv_apply this _)
      exact (h2.differentiableAt).congr_of_eventuallyEq hV_ev.symm
    exact differentiableAt_rep hγd he (chart_mem_atlas E (γ t)) hte (mem_chart_source E (γ t)) h1
  have hZd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ Z) t := by
    have h1 : DifferentiableAt ℝ (rep e γ Z) t := by
      have hd2 := hvar.differentiableAt_fderiv2 ht
      have ha : DifferentiableAt ℝ (LorentzMetric.IsVariation.acc Fe (S.metric e he)) t := by
        unfold LorentzMetric.IsVariation.acc
        have h11 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ (fderiv ℝ Fe) r (1, 0) (1, 0))
          (s := 0) (t := t) (differentiableAt_fderiv_fderiv_apply hd2 _ _)
        have hF0' : DifferentiableAt ℝ (fun τ => Fe (0, τ)) t :=
          (hasDerivAt_slice_snd (hvar.differentiableAt ht)).differentiableAt
        have hΓ : DifferentiableAt ℝ (fun τ => (S.metric e he).Γ (Fe (0, τ))) t :=
          DifferentiableAt.comp (g := (S.metric e he).Γ) (f := fun τ => Fe (0, τ)) t
            ((S.metric e he).differentiableAt_Γ (hvar.mem_U _ ht)) hF0'
        have hV1 := (hasDerivAt_slice_snd (G := fun r => fderiv ℝ Fe r (1, 0)) (s := 0) (t := t)
          (differentiableAt_fderiv_apply (hvar.differentiableAt_fderiv ht) _)).differentiableAt
        exact h11.differentiableAt.add ((hΓ.clm_apply hV1).clm_apply hV1)
      exact ha.congr_of_eventuallyEq hZ_ev.symm
    exact differentiableAt_rep hγd he (chart_mem_atlas E (γ t)) hte (mem_chart_source E (γ t)) h1
  have hcovV : (S.metric e he).covD (fun τ => Fe (0, τ)) (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) t =
      rep e γ (S.covDA γ V) t := by
    rw [LorentzMetric.covD_congr hbase_ev hV_ev, S.rep_covDA hγd hVd he hte]
  have hcovZ : (S.metric e he).covD (fun τ => Fe (0, τ))
      (LorentzMetric.IsVariation.acc Fe (S.metric e he)) t = rep e γ (S.covDA γ Z) t := by
    rw [LorentzMetric.covD_congr hbase_ev hZ_ev, S.rep_covDA hγd hZd he hte]
  refine ⟨?_, ?_, ?_⟩
  · rw [S.energyV_chart he hmem hvar ht, hF0, hT, ← S.gA_chart he hte]
  · have h1 := (hvar.hasDerivAt_energy ht).congr_of_eventuallyEq hEev
    rw [← hvar.covDs_N ht, hvar.covDs_eq_covDt ht, hcovV, hT, hF0, ← S.gA_chart he hte] at h1
    exact h1
  · have hderiv_ev : (fun s => deriv (fun s' => S.energyV c (s', t)) s) =ᶠ[𝓝 0]
        fun σ => 2 * (S.metric e he).g (Fe (σ, t)) (fderiv ℝ (fderiv ℝ Fe) (σ, t) (1, 0) (0, 1) +
          (S.metric e he).Γ (Fe (σ, t)) (fderiv ℝ Fe (σ, t) (1, 0)) (fderiv ℝ Fe (σ, t) (0, 1)))
          (fderiv ℝ Fe (σ, t) (0, 1)) := by
      have h2 := hEev.eventuallyEq_nhds
      filter_upwards [h2, hvar.eventually_mem_fst ht] with σ hσ hσO
      rw [hσ.deriv_eq]
      exact (hvar.hasDerivAt_energy hσO).deriv
    have h2 := (hvar.hasDerivAt_energy_deriv ht).congr_of_eventuallyEq hderiv_ev
    have hidx : (S.metric e he).indexIntegrandGeom (fun τ => Fe (0, τ))
        (fun τ => fderiv ℝ Fe (0, τ) (1, 0)) t = S.indexIntegrandA γ V t := by
      obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 htI (hγ.continuousAt S htI) hte
      have hL : ChartPiece γ I e (Ioo (t - ε) (t + ε)) :=
        ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨t, by constructor <;> linarith⟩, hsub, hse⟩
      rw [LorentzMetric.indexIntegrandGeom_congr hbase_ev hV_ev,
        S.indexIntegrandA_chart he hγ hL ⟨by linarith, by linarith⟩ hVd]
    rw [hidx, hcovZ, hT, hF0, ← S.gA_chart he hte] at h2
    exact h2

/-- **Pointwise negativity of the energy for a chart-described null variation** (the argument of
`energy_neg_null` for any chart-described family). -/
theorem energy_neg_of_chartVar {c : ℝ × ℝ → X} {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {α β : ℝ}
    (hnull : ∀ t ∈ Icc α β, S.gA γ (vel γ) (vel γ) t = 0) {V Z : ℝ → E}
    (hcv : ∀ t ∈ Icc α β, S.ChartVarAt c γ V Z I t)
    (hperp : ∀ t ∈ Icc α β, S.gA γ (S.covDA γ V) (vel γ) t = 0) {c₀ : ℝ} (hc₀ : c₀ < 0)
    (hq : ∀ t ∈ Icc α β, S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (vel γ) t = c₀) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc α β,
      (s ≠ 0 → S.energyV c (s, t) < 0) ∧ CurveDiffAt (E := E) (fun t => c (s, t)) t := by
  classical
  have hloc := fun t₁ (ht₁ : t₁ ∈ Icc α β) => (hcv t₁ ht₁).energy_derivs hγ
  choose O hOo hOmem hOI hOC hOcurve hOder using hloc
  set N : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc α β), O t₁ h
  have hNo : IsOpen N := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hOo t₁ h
  have hNC : ∀ q ∈ N, ContDiffAt ℝ 2 (S.energyV c) q ∧
      CurveDiffAt (E := E) (fun t => c (q.1, t)) q.2 := by
    intro q hq
    simp only [N, mem_iUnion] at hq
    obtain ⟨t₁, h, hq⟩ := hq
    exact ⟨hOC t₁ h q hq, hOcurve t₁ h q hq⟩
  set E₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ (S.energyV c) q (1, 0)
  set E₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ E₁ q (1, 0)
  have hE₁C : ∀ q ∈ N, ContDiffAt ℝ 1 E₁ q := fun q hq =>
    ((hNC q hq).1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hE₂c : ∀ q ∈ N, ContinuousAt E₂ q := fun q hq =>
    ((hE₁C q hq).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have h0N : ∀ t ∈ Icc α β, ((0 : ℝ), t) ∈ N := fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hOmem t ht⟩⟩
  have hslice1 : ∀ q ∈ N, HasDerivAt (fun s => S.energyV c (s, q.2)) (E₁ (q.1, q.2)) q.1 :=
    fun q hq => hasDerivAt_slice_fst ((hNC q hq).1.differentiableAt (by norm_num))
  have hslice2 : ∀ q ∈ N, HasDerivAt (fun s => E₁ (s, q.2)) (E₂ (q.1, q.2)) q.1 :=
    fun q hq => hasDerivAt_slice_fst ((hE₁C q hq).differentiableAt (by norm_num))
  have hE₂0 : ∀ t ∈ Icc α β, E₂ (0, t) = 2 * c₀ := by
    intro t ht
    obtain ⟨-, -, hD2⟩ := hOder t ht t (hOmem t ht)
    have hev : (fun s => deriv (fun s' => S.energyV c (s', t)) s) =ᶠ[𝓝 0] fun s => E₁ (s, t) := by
      have hsl : Tendsto (fun s : ℝ => (s, t)) (𝓝 0) (𝓝 ((0 : ℝ), t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hsl.eventually (hNo.mem_nhds (h0N t ht))] with s hs
      exact (hslice1 (s, t) hs).deriv
    have := (hD2.congr_of_eventuallyEq hev.symm).unique (hslice2 (0, t) (h0N t ht))
    rw [← this, hq t ht]
  have hE₁0 : ∀ t ∈ Icc α β, E₁ (0, t) = 0 := by
    intro t ht
    obtain ⟨-, hD1, -⟩ := hOder t ht t (hOmem t ht)
    rw [(hslice1 (0, t) (h0N t ht)).unique hD1, hperp t ht, mul_zero]
  have hE0 : ∀ t ∈ Icc α β, S.energyV c (0, t) = 0 := fun t ht => by
    rw [(hOder t ht t (hOmem t ht)).1]; exact hnull t ht
  set N' : Set (ℝ × ℝ) := N ∩ E₂ ⁻¹' Iio c₀
  have hN'o : IsOpen N' := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hE₂c q hq).continuousWithinAt) hNo isOpen_Iio
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    ⟨h0N t ht, by show E₂ (0, t) < c₀; rw [hE₂0 t ht]; linarith⟩
  refine ⟨δ, hδ, fun s hs t ht => ⟨fun hs0 => ?_, (hNC _ (hδN s hs t ht).1).2⟩⟩
  exact neg_of_deriv2_neg (φ := fun s => S.energyV c (s, t)) (φ₁ := fun s => E₁ (s, t))
    (φ₂ := fun s => E₂ (s, t)) hδ (fun s hs => hslice1 (s, t) (hδN s hs t ht).1)
    (fun s hs => hslice2 (s, t) (hδN s hs t ht).1) (hE0 t ht) (hE₁0 t ht)
    (fun s hs => lt_trans (hδN s hs t ht).2 hc₀) s hs hs0

/-- **Uniform time orientation of a chart-described variation.** -/
theorem future_of_chartVar {c : ℝ × ℝ → X} {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hsub : Icc a b ⊆ I) {V Z : ℝ → E}
    (hcv : ∀ t ∈ Icc a b, S.ChartVarAt c γ V Z I t)
    (hcaus : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t ≤ 0) (hne : ∀ t ∈ Icc a b, vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      S.energyV c (s, t) ≤ 0 → vel (E := E) (fun t => c (s, t)) t ≠ 0 →
        S.IsFutureVec (c (s, t)) (vel (fun t => c (s, t)) t) := by
  classical
  have hloc : ∀ t₁ ∈ Icc a b, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ ((0 : ℝ), t₁) ∈ N ∧
      ∀ q ∈ N, S.energyV c q ≤ 0 → vel (E := E) (fun t => c (q.1, t)) q.2 ≠ 0 →
        S.IsFutureVec (c q) (vel (fun t => c (q.1, t)) q.2) := by
    intro t₁ ht₁
    obtain ⟨e, he, O, Fe, hOo, hOmem, hOI, hvar, hbase⟩ := hcv t₁ ht₁
    have hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q :=
      fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
    set φ : ℝ × ℝ → ℝ := fun q => (S.metric e he).g (Fe q) (S.timeField e he (Fe q))
      (fderiv ℝ Fe q (0, 1))
    have hFt : ∀ q ∈ O, Fe q ∈ e.target := fun q hq => by
      have := hvar.mem_U q hq; rwa [S.domain] at this
    have hφc : ∀ q ∈ O, ContinuousAt φ q := fun q hq => by
      have hF := (hvar.contDiffAt q hq).continuousAt
      have hg : ContinuousAt (fun q => (S.metric e he).g (Fe q)) q :=
        ContinuousAt.comp (g := (S.metric e he).g) (f := Fe) (x := q)
          ((S.metric e he).contDiffAt_g (hvar.mem_U q hq)).continuousAt hF
      have hT : ContinuousAt (fun q => S.timeField e he (Fe q)) q :=
        ContinuousAt.comp (g := S.timeField e he) (f := Fe) (x := q)
          ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hFt q hq))) hF
      have hD : ContinuousAt (fun q => fderiv ℝ Fe q (0, 1)) q :=
        ((hvar.contDiffAt q hq).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      exact (hg.clm_apply hT).clm_apply hD
    have hte : γ t₁ ∈ e.source := (hOI _ hOmem).2.1
    have hφ0 : φ (0, t₁) < 0 := by
      obtain ⟨hF0, -, -⟩ := hbase t₁ hOmem
      have hcd := hγ.curveDiffAt S (hsub ht₁)
      have hT : fderiv ℝ Fe (0, t₁) (0, 1) = rep e γ (vel γ) t₁ := by
        rw [← hvar.deriv_snd hOmem]
        have hbev : (fun τ => Fe (0, τ)) =ᶠ[𝓝 t₁] fun τ => e (γ τ) :=
          (hvar.eventually_mem_snd hOmem).mono fun τ hτ => (hbase τ hτ).1
        rw [hbev.deriv_eq, deriv_chart hcd he hte]
      simp only [φ, hF0, hT]
      exact (S.isFutureVec_iff_chart (hcaus t₁ ht₁) (hne t₁ ht₁) he hte).1 (hfut t₁ ht₁)
    refine ⟨O ∩ φ ⁻¹' Iio 0, ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hφc q hq).continuousWithinAt) hOo isOpen_Iio, ⟨hOmem, hφ0⟩,
      fun q hq hcq hvq => ?_⟩
    obtain ⟨hcd, hder⟩ := S.curve_of_chart he hmem hvar hq.1
    have hmemq := hmem q hq.1
    rw [S.isFutureVec_iff_chart hcq hvq he hmemq.1]
    have h1 := deriv_chart hcd he hmemq.1
    rw [hder] at h1
    have := hq.2
    simp only [mem_preimage, mem_Iio, φ] at this
    rw [← hmemq.2, h1] at this
    exact this
  choose N hNo hNmem hNfut using hloc
  set N' : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), N t₁ h
  have hN'o : IsOpen N' := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hNo t₁ h
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hNmem t ht⟩⟩
  refine ⟨δ, hδ, fun s hs t ht hcq hvq => ?_⟩
  have := hδN s hs t ht
  simp only [N', mem_iUnion] at this
  obtain ⟨t₁, h, hq⟩ := this
  exact hNfut t₁ h (s, t) hq hcq hvq

/-- **Uniform `C¹` regularity of a chart-described variation.** -/
theorem c1_of_chartVar {c : ℝ × ℝ → X} {γ : ℝ → X} {I : Set ℝ} {a b : ℝ} {V Z : ℝ → E}
    (hcv : ∀ t ∈ Icc a b, S.ChartVarAt c γ V Z I t) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      ContinuousAt (fun t => c (s, t)) t ∧
      ContDiffAt ℝ 1 (fun t' => chartAt E (c (s, t)) (c (s, t'))) t := by
  classical
  have hloc : ∀ t₁ ∈ Icc a b, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ ((0 : ℝ), t₁) ∈ N ∧
      ∀ q ∈ N, ContinuousAt (fun t => c (q.1, t)) q.2 ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (c q) (c (q.1, t'))) q.2 := by
    intro t₁ ht₁
    obtain ⟨e, he, O, Fe, hOo, hOmem, hOI, hvar, -⟩ := hcv t₁ ht₁
    have hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q :=
      fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
    refine ⟨O, hOo, hOmem, fun q hq => ?_⟩
    obtain ⟨s, t⟩ := q
    have hcd := (S.curve_of_chart he hmem hvar hq).1
    have hev : (fun τ => e (c (s, τ))) =ᶠ[𝓝 t] fun τ => Fe (s, τ) :=
      (hvar.eventually_mem_snd hq).mono fun τ hτ => (hmem _ hτ).2
    have hFs : ContDiffAt ℝ 1 (fun τ => Fe (s, τ)) t :=
      ((hvar.contDiffAt _ hq).of_le (by norm_num)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)
    have hce : ContDiffAt ℝ 1 (fun τ => e (c (s, τ))) t := hFs.congr_of_eventuallyEq hev
    have hτ : ContDiffAt ℝ 1 (transition e (chartAt E (c (s, t)))) (e (c (s, t))) :=
      (transition_contDiffAt he (chart_mem_atlas E _)
        (mem_transition_source (hmem _ hq).1 (mem_chart_source E _))).of_le (by norm_num)
    exact ⟨hcd.1, (hτ.comp t hce).congr_of_eventuallyEq
      (chart_curve_eventuallyEq hcd.1 (hmem _ hq).1)⟩
  choose N hNo hNmem hNc using hloc
  set N' : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), N t₁ h
  have hN'o : IsOpen N' := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hNo t₁ h
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hNmem t ht⟩⟩
  refine ⟨δ, hδ, fun s hs t ht => ?_⟩
  have := hδN s hs t ht
  simp only [N', mem_iUnion] at this
  obtain ⟨t₁, h, hq⟩ := this
  exact hNc t₁ h (s, t) hq

variable (S)

/-- **Variation with prescribed initial curve** in a fixed atlas chart `e`:
`(s,t) ↦ e⁻¹(exp_{e γ(t)}(s V_e(t) + (s²/2) Z_e(t) + h(t) R(s)))`. -/
noncomputable def surfVar (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (γ : ℝ → X)
    (V Z : ℝ → E) (h : ℝ → ℝ) (R : ℝ → E) (q : ℝ × ℝ) : X :=
  e.symm ((S.metric e he).expVarModC (fun t => e (γ t)) (rep e γ V) (rep e γ Z) h R q)

variable {S}

/-- `surfVar` is chart-described wherever the base curve is in the chart. -/
theorem chartVarAt_surfVar {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V Z : ℝ → E} (hV : SmoothAlong γ V I)
    (hZ : SmoothAlong γ Z I) {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) {R : ℝ → E}
    (hR : ContDiffAt ℝ 3 R 0) (hR0 : R 0 = 0) (hR1 : deriv R 0 = 0) (hR2 : deriv (deriv R) 0 = 0)
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) (hte : γ t₁ ∈ e.source) :
    S.ChartVarAt (S.surfVar e he γ V Z h R) γ V Z I t₁ := by
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht₁ (hγ.continuousAt S ht₁) hte
  have hg := hγ.chart_Ioo S he hε hsub hse
  have ht₁' : t₁ ∈ Ioo (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨O, hOo, hOmem, hOI, hvar, hbase⟩ := LorentzMetric.expVarModC_local hg ht₁'
    (S.smoothAlong_chart hγ hV ht₁ he hte) (S.smoothAlong_chart hγ hZ ht₁ he hte) hh hR hR0 hR1 hR2
  refine ⟨e, he, O, _, hOo, hOmem, fun q hq => ⟨hsub (hOI q hq).1, hse _ (hOI q hq).1, ?_, ?_⟩,
    hvar, hbase⟩
  · have := hvar.mem_U q hq; rw [S.domain] at this; exact e.map_target this
  · have := hvar.mem_U q hq; rw [S.domain] at this; exact e.right_inv this

/-- Where the cut-off vanishes, `surfVar` is the exponential variation. -/
theorem surfVar_eq_expVar {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {V Z : ℝ → E} {h : ℝ → ℝ} {R : ℝ → E} {s t : ℝ} (hte : γ t ∈ e.source) (ht : h t = 0)
    (hdom : ((1 : ℝ), (e (γ t), s • rep e γ V t + (s ^ 2 / 2) • rep e γ Z t)) ∈
      (S.metric e he).flowDom) :
    S.surfVar e he γ V Z h R (s, t) = S.expVar γ V Z (s, t) := by
  have hw : trD (chartAt E (γ t)) e (γ t) (s • V t + (s ^ 2 / 2) • Z t) =
      s • rep e γ V t + (s ^ 2 / 2) • rep e γ Z t := by
    simp only [map_add, map_smul, rep]
  rw [← hw] at hdom
  obtain ⟨-, hsrc, heq⟩ := S.expS_chart he hte hdom
  simp only [surfVar, LorentzMetric.expVarModC, ht, zero_smul, add_zero]
  rw [← hw, ← heq, e.left_inv hsrc]
  rfl

/-- **The initial curve of `surfVar` is the prescribed chart curve** `β` (with the correction of
`UNData.correction`, `h(0) = 1`, `V_e(0) = β'(0)`, `Z_e(0) = β''(0) + Γ(β'(0),β'(0))`). -/
theorem surfVar_start {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {V Z : ℝ → E} {h : ℝ → ℝ} (h0 : h 0 = 1) {β : ℝ → E} (hβ : ContDiffAt ℝ 3 β 0)
    (hβ0 : β 0 = e (γ 0)) (D : (S.metric e he).UNData (e (γ 0)))
    (hv : rep e γ V 0 = deriv β 0)
    (hz : rep e γ Z 0 = deriv (deriv β) 0 + (S.metric e he).Γ (e (γ 0)) (deriv β 0) (deriv β 0)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), S.surfVar e he γ V Z h (D.corr β) (s, 0) = e.symm (β s) := by
  obtain ⟨-, -, -, -, hexp⟩ := D.correction hβ hβ0
  filter_upwards [hexp] with s hs
  simp only [surfVar, LorentzMetric.expVarModC, h0, one_smul, hv, hz]
  rw [hs]

end LorentzSpacetime

end SingularityLab.Geometry
