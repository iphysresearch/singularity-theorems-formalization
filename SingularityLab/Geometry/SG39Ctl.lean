import SingularityLab.Geometry.SG39Spec
import SingularityLab.Geometry.SG38Ctl
import SingularityLab.Geometry.SG38Main
import SingularityLab.Geometry.C2NullCtlTwo
import SingularityLab.Geometry.C2CompactCtl
import SingularityLab.Geometry.C2Example

/-!
# SG-39 direct controls (written before any SG-39 general proof; imports no SG-39 general module)

Same actual object as SG-38: the strict `C²` two-chart space-time `TwoChart.S`
(`g = −dt² + a(t)²dx² + dy² + dz²`, `a = 1 + |t|³`, `a′ = 3t|t|`, `a″ = 6|t|`), surface `σ = sigTC`,
null normal `ℓ = ellTC`, base `γ = gamTC` (`τ = −5/4 + t`), `b = 5/2`.  The frozen SG-38 general
theorems G30/G31 (`SG38Main`) may be used; no SG-39 general module is imported.

* Ctl-1: the `x`-screen field `V = f e₁` (`f = 1 − 2t/5`): actual `riemA`, `q_V = (af′ + a′f)² + a a″ f²`,
  `χ(∂_p,∂_p) = a a′(−5/4) = −14175/1024`.
* Ctl-2: two actual `x`-families with the same `V`; closed-form coefficients; equal integrals.
* N1: the `x` direction admits no correction (`I + χ > 0`).
* N2: the averaging-corrected curvature-visible family breaks the SG-38 joint-`C²` premise at
  `t = 5/4`.
* Ctl-4: mixed direction; closed-form correction identity; actual cross-chart connection (SG-38 G30).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec.Control

open ContinuousLinearMap Filter Topology Set MeasureTheory SG32Spec SG35Spec SG36Spec SG38Spec
  SG38Spec.Control TwoChart SG39Spec

local notation "e1" => (StrictC2.ev 1 : StrictC2.E4)

/-! ### Scalar facts -/

theorem hasDerivAt_aS (t : ℝ) : HasDerivAt StrictC2.a (StrictC2.da t) t :=
  StrictC2.hasDerivAt_a t

theorem hasDerivAt_daS (t : ℝ) : HasDerivAt StrictC2.da (StrictC2.dda t) t :=
  StrictC2.hasDerivAt_da t

theorem continuous_aS : Continuous StrictC2.a := StrictC2.contDiff_a.continuous

theorem continuous_daS : Continuous StrictC2.da := by
  show Continuous fun t : ℝ => 3 * t * |t|
  fun_prop

theorem continuous_ddaS : Continuous StrictC2.dda := by
  show Continuous fun t : ℝ => 6 * |t|
  fun_prop

theorem hasDerivAt_aτ (t : ℝ) :
    HasDerivAt (fun r => StrictC2.a (-5 / 4 + r)) (StrictC2.da (-5 / 4 + t)) t :=
  (hasDerivAt_aS (-5 / 4 + t)).comp_const_add (-5 / 4) t

theorem hasDerivAt_daτ (t : ℝ) :
    HasDerivAt (fun r => StrictC2.da (-5 / 4 + r)) (StrictC2.dda (-5 / 4 + t)) t :=
  (hasDerivAt_daS (-5 / 4 + t)).comp_const_add (-5 / 4) t

theorem hasDerivAt_fX (t : ℝ) : HasDerivAt fX (-(2 / 5)) t := hasDerivAt_theta t

theorem continuous_fX : Continuous fX := by
  show Continuous fun t : ℝ => 1 - 2 * t / 5
  fun_prop

/-- `m(t) = f²(a a′ − c₀)` at `τ`. -/
noncomputable def mA (t : ℝ) : ℝ :=
  fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero)

theorem hasDerivAt_mA (t : ℝ) : HasDerivAt mA (kA t) t := by
  have h := ((hasDerivAt_fX t).pow 2).mul
    (((hasDerivAt_aτ t).mul (hasDerivAt_daτ t)).sub_const cZero)
  refine h.congr_deriv ?_
  simp only [kA, Pi.mul_apply, Pi.pow_apply]
  ring

theorem continuous_kA : Continuous kA := by
  have hl : Continuous fun t : ℝ => -5 / 4 + t := by fun_prop
  have h1 := continuous_aS.comp hl
  have h2 := continuous_daS.comp hl
  have h3 := continuous_ddaS.comp hl
  have hf := continuous_fX
  show Continuous fun t => 2 * fX t * (-(2 / 5)) *
      (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero) +
    fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t))
  exact (((continuous_const.mul hf).mul continuous_const).mul ((h1.mul h2).sub continuous_const)).add
    ((hf.pow 2).mul ((h2.pow 2).add (h1.mul h3)))

theorem continuous_aτsq : Continuous fun t : ℝ => StrictC2.a (-5 / 4 + t) ^ 2 :=
  (continuous_aS.comp (continuous_const.add continuous_id)).pow 2

theorem continuous_qA : Continuous qA :=
  (continuous_const.mul continuous_kA).add (continuous_const.mul continuous_aτsq)

theorem continuous_qB : Continuous qB :=
  ((continuous_const.mul continuous_fX).add (continuous_const.mul continuous_aτsq)).add
    continuous_const

/-! ### The coefficient lemma for `s² F(s)` -/

theorem hasDerivAt_sq_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s : ℝ => s ^ 2 * g s) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto (fun s : ℝ => s * g s) (𝓝 0) (𝓝 (0 * g 0)) :=
    (continuous_id.tendsto 0).mul hg
  rw [zero_mul] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  simp only [zero_add, smul_eq_mul]
  field_simp
  simp

/-- `D(s) = s² F(s)` with `F` differentiable and `F′` continuous at `0`: coefficients
`(0, 2F(0))`. -/
theorem coeffs_sq_mul {F F' : ℝ → ℝ} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : ContinuousAt F' 0) :
    ∃ D₁ : ℝ → ℝ, (∀ s, HasDerivAt (fun r => r ^ 2 * F r) (D₁ s) s) ∧ D₁ 0 = 0 ∧
      HasDerivAt D₁ (2 * F 0) 0 := by
  refine ⟨fun s => 2 * s * F s + s ^ 2 * F' s, fun s => ?_, by simp, ?_⟩
  · have h := (hasDerivAt_pow 2 s).mul (hF s)
    refine h.congr_deriv ?_
    simp
  · have h1 : HasDerivAt (fun s : ℝ => 2 * s * F s) (2 * F 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul (hF 0)
      refine this.congr_deriv ?_
      simp
    have h2 := hasDerivAt_sq_mul_zero hF'
    exact (h1.add h2).congr_deriv (by ring)

/-- The common density form `α + β s² + (4/25) a(τ + s² m)²`. -/
noncomputable def formF (α β m τ : ℝ) (s : ℝ) : ℝ :=
  α + β * s ^ 2 + 4 / 25 * StrictC2.a (τ + s ^ 2 * m) ^ 2

theorem coeffs_form (α β m τ : ℝ) :
    ∃ D₁ : ℝ → ℝ, (∀ s, HasDerivAt (fun r => r ^ 2 * formF α β m τ r) (D₁ s) s) ∧ D₁ 0 = 0 ∧
      HasDerivAt D₁ (2 * (α + 4 / 25 * StrictC2.a τ ^ 2)) 0 := by
  have hin : ∀ s : ℝ, HasDerivAt (fun r : ℝ => τ + r ^ 2 * m) (2 * s * m) s := fun s => by
    have := ((hasDerivAt_pow 2 s).mul_const m).const_add τ
    refine this.congr_deriv ?_
    simp
  have hF : ∀ s, HasDerivAt (formF α β m τ) (β * (2 * s) + 4 / 25 *
      (2 * StrictC2.a (τ + s ^ 2 * m) * (StrictC2.da (τ + s ^ 2 * m) * (2 * s * m)))) s := by
    intro s
    have ha := (hasDerivAt_aS (τ + s ^ 2 * m)).comp s (hin s)
    have hsq := ha.pow 2
    have h := (((hasDerivAt_pow 2 s).const_mul β).const_add α).add (hsq.const_mul (4 / 25))
    refine h.congr_deriv ?_
    simp
  have hc : ContinuousAt (fun s : ℝ => β * (2 * s) + 4 / 25 *
      (2 * StrictC2.a (τ + s ^ 2 * m) * (StrictC2.da (τ + s ^ 2 * m) * (2 * s * m)))) 0 := by
    have h1 : Continuous fun s : ℝ => StrictC2.a (τ + s ^ 2 * m) :=
      continuous_aS.comp (by fun_prop)
    have h2 : Continuous fun s : ℝ => StrictC2.da (τ + s ^ 2 * m) :=
      continuous_daS.comp (by fun_prop)
    exact (by fun_prop : Continuous fun s : ℝ => β * (2 * s) + 4 / 25 *
      (2 * StrictC2.a (τ + s ^ 2 * m) * (StrictC2.da (τ + s ^ 2 * m) * (2 * s * m)))).continuousAt
  obtain ⟨D₁, h1, h2, h3⟩ := coeffs_sq_mul hF hc
  refine ⟨D₁, h1, h2, ?_⟩
  simpa [formF] using h3

/-! ### Densities of physical families -/

theorem famDensity_phys {Φ Φ' : ℝ → ℝ → StrictC2.E4} (hΦ : ∀ s r, HasDerivAt (Φ s) (Φ' s r) r)
    (s t : ℝ) :
    famDensity TwoChart.S (fun s t => H.symm (Φ s t)) s t =
      StrictC2.g (Φ s t) (Φ' s t) (Φ' s t) :=
  gA_physCurve (hΦ s) t

/-- `HasFamCoeffs` from a global density form. -/
theorem hasFamCoeffs_of_form {c : ℝ → ℝ → TwoChart.Carrier} {t α β m τ : ℝ}
    (h : ∀ s, famDensity TwoChart.S c s t = s ^ 2 * formF α β m τ s) :
    HasFamCoeffs TwoChart.S c t 0 (2 * (α + 4 / 25 * StrictC2.a τ ^ 2)) := by
  obtain ⟨D₁, h1, h2, h3⟩ := coeffs_form α β m τ
  have hfun : (fun r => famDensity TwoChart.S c r t) = fun r => r ^ 2 * formF α β m τ r :=
    funext h
  exact ⟨D₁, Eventually.of_forall fun s => by rw [hfun]; exact h1 s, h2, h3⟩

theorem famSecond_of_coeffs {S : LorentzSpacetimeC2 StrictC2.E4 TwoChart.Carrier}
    {c : ℝ → ℝ → TwoChart.Carrier} {t Q₁ Q₂ : ℝ} (h : HasFamCoeffs S c t Q₁ Q₂) :
    famFirst S c t = Q₁ ∧ famSecond S c t = Q₂ := by
  obtain ⟨D₁, h1, h2, h3⟩ := h
  have hev : deriv (fun s => famDensity S c s t) =ᶠ[𝓝 0] D₁ := h1.mono fun s hs => hs.deriv
  refine ⟨?_, ?_⟩
  · rw [famFirst, hev.eq_of_nhds, h2]
  · rw [famSecond, hev.deriv_eq, h3.deriv]

/-- The `t`-velocity of `famXAPhys`. -/
noncomputable def famXAVel (s t : ℝ) : StrictC2.E4 :=
  ![1 - s ^ 2 / 2 * kA t, s * (-(2 / 5)), 1, 0]

theorem hasDerivAt_famXAPhys (s r : ℝ) : HasDerivAt (famXAPhys s) (famXAVel s r) r := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t - s ^ 2 / 2 * mA t) (1 - s ^ 2 / 2 * kA r) r
    exact ((hasDerivAt_id r).const_add (-5 / 4 : ℝ)).sub ((hasDerivAt_mA r).const_mul (s ^ 2 / 2))
  · show HasDerivAt (fun t : ℝ => s * fX t) (s * (-(2 / 5))) r
    exact (hasDerivAt_fX r).const_mul s
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t) 1 r
    simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
    exact hasDerivAt_const r (0 : ℝ)

theorem famXAPhys_time (s t : ℝ) :
    famXAPhys s t 0 = -5 / 4 + t + s ^ 2 * (-(mA t) / 2) := by
  simp only [famXAPhys, mA]
  simp
  ring

theorem famDensity_famXA (s t : ℝ) :
    famDensity TwoChart.S famXA s t =
      s ^ 2 * formF (kA t) (-(kA t ^ 2) / 4) (-(mA t) / 2) (-5 / 4 + t) s := by
  have h := famDensity_phys hasDerivAt_famXAPhys s t
  have hfun : famXA = fun s t => H.symm (famXAPhys s t) := rfl
  rw [hfun, h, show famXAVel s t = ![1 - s ^ 2 / 2 * kA t, s * (-(2 / 5)), 1, 0] from rfl,
    strictC2_g_vec, famXAPhys_time, formF]
  ring

/-- The `t`-velocity of SG-38's `famXTC` reading. -/
theorem hasDerivAt_famXTCPhys (s r : ℝ) :
    HasDerivAt (fun t : ℝ => (![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0] : StrictC2.E4))
      (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) r := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t) 1 r
    simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
  · show HasDerivAt (fun t : ℝ => s * (1 - 2 * t / 5)) (-(2 / 5) * s) r
    have h := (hasDerivAt_theta r).const_mul s
    refine h.congr_deriv ?_
    ring
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t) 1 r
    simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
    exact hasDerivAt_const r (0 : ℝ)

theorem famDensity_famXTC (s t : ℝ) :
    famDensity TwoChart.S famXTC s t = s ^ 2 * formF 0 0 0 (-5 / 4 + t) s := by
  have h := famDensity_phys (Φ := fun s t => (![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0] :
    StrictC2.E4)) (fun s r => hasDerivAt_famXTCPhys s r) s t
  have hfun : famXTC = fun s t => H.symm
      (![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0] : StrictC2.E4) := rfl
  rw [hfun, h, strictC2_g_vec, formF]
  simp
  ring

theorem coeffs_famXA (t : ℝ) : HasFamCoeffs TwoChart.S famXA t 0 (qA t) := by
  have h := hasFamCoeffs_of_form (famDensity_famXA (t := t))
  have he : 2 * (kA t + 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) = qA t := by
    simp only [qA]; ring
  rwa [he] at h

theorem coeffs_famXTC (t : ℝ) :
    HasFamCoeffs TwoChart.S famXTC t 0 (8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) := by
  have h := hasFamCoeffs_of_form (famDensity_famXTC (t := t))
  have he : 2 * ((0 : ℝ) + 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) =
      8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by ring
  rwa [he] at h

/-! ### Ctl-1: the `x`-screen field along `γ` -/

theorem gamTC_geo : TwoChart.S.IsSpacetimeGeodesic gamTC univ := by
  have hfun : (fun t : ℝ => H.symm (t • (![1, 0, 1, 0] : StrictC2.E4) + ![-5 / 4, 0, -5 / 4, 0]))
      = gamTC := by
    funext t
    show H.symm _ = H.symm _
    congr 1
    funext k
    fin_cases k <;> simp <;> ring
  rw [← hfun]
  exact shiftLine_isSpacetimeGeodesic (by simp) (by simp)

theorem H_gamTC (t : ℝ) : H (gamTC t) = (![-5 / 4 + t, 0, -5 / 4 + t, 0] : StrictC2.E4) :=
  H_H_symm' _

theorem H_gamTC_time (t : ℝ) : (H (gamTC t)) 0 = -5 / 4 + t := by
  rw [H_gamTC]; simp

theorem kv_eq : (![1, 0, 1, 0] : StrictC2.E4) = StrictC2.ev 0 + StrictC2.ev 2 := by
  funext k; fin_cases k <;> simp [StrictC2.ev]

theorem vel_gamTC_fun :
    vel (E := StrictC2.E4) gamTC = physField gamTC (fun _ => (![1, 0, 1, 0] : StrictC2.E4)) :=
  funext fun t => vel_H_symm (hasDerivAt_gamPhys t)

theorem gA_ptT {A B : ℝ → StrictC2.E4} {u w : StrictC2.E4} {t : ℝ}
    (hA : A t = physField gamTC (fun _ => u) t) (hB : B t = physField gamTC (fun _ => w) t) :
    TwoChart.S.gA gamTC A B t = StrictC2.g (H (gamTC t)) u w := by
  show (TwoChart.S.met (gamTC t)).g _ (A t) (B t) = _
  rw [hA, hB]
  exact gA_physField gamTC (fun _ => u) (fun _ => w) t

/-- Covariant derivative along `γ` of a physical field `f • v`. -/
theorem covDA_phys_smul {f : ℝ → ℝ} {f' : ℝ} {v : StrictC2.E4} {t : ℝ} (hf : HasDerivAt f f' t) :
    TwoChart.S.covDA gamTC (physField gamTC (fun r => f r • v)) t =
      physField gamTC (fun _ => f' • v +
        (StrictC2.da (-5 / 4 + t) / StrictC2.a (-5 / 4 + t) * (f t * v 1)) • e1) t := by
  have hw : HasDerivAt (fun r => f r • v) (f' • v) t := hf.smul_const v
  rw [covDA_physField (gamTC_geo.curveDiffAt TwoChart.S (mem_univ t)) hw.differentiableAt]
  simp only [physField]
  congr 1
  have hc : (fun r => H (gamTC r)) = fun r : ℝ => (![-5 / 4 + r, 0, -5 / 4 + r, 0] : StrictC2.E4) :=
    funext H_gamTC
  rw [hc, covD_phys_field (hasDerivAt_gamPhys t) hw (by simp)]
  simp

theorem riemA_VX (t : ℝ) :
    TwoChart.S.riemA gamTC VX (vel gamTC) (vel gamTC) t =
      physField gamTC (fun _ => (fX t * (-(StrictC2.dda (-5 / 4 + t) /
        StrictC2.a (-5 / 4 + t)))) • e1) t := by
  rw [vel_gamTC_fun, VX, riemA_physField]
  simp only [physField]
  congr 1
  rw [kv_eq]
  have h1 := (StrictC2.metric.riemOp (H (gamTC t)) (StrictC2.ev 0 + StrictC2.ev 2)
    (StrictC2.ev 0 + StrictC2.ev 2)).map_smul (fX t) e1
  simp only [LorentzMetricC2.riemOp_apply] at h1
  rw [h1, riem_e1_null_null, H_gamTC_time, smul_smul]

theorem covDA_VX (t : ℝ) :
    TwoChart.S.covDA gamTC VX t = physField gamTC (fun _ =>
      (-(2 / 5) + StrictC2.da (-5 / 4 + t) / StrictC2.a (-5 / 4 + t) * fX t) • e1) t := by
  rw [VX, covDA_phys_smul (hasDerivAt_fX t)]
  simp only [physField]
  congr 1
  rw [add_smul]
  simp [StrictC2.ev]

theorem smul_e1_vec (c : ℝ) : (c • e1 : StrictC2.E4) = ![0, c, 0, 0] := by
  funext k; fin_cases k <;> simp [StrictC2.ev]

theorem alg_VX (A D DD F : ℝ) (hA : A ≠ 0) :
    -(0 * 0) + A ^ 2 * ((-(2 / 5) + D / A * F) * (-(2 / 5) + D / A * F)) + 0 * 0 + 0 * 0 -
      (-(0 * 0) + A ^ 2 * (F * -(DD / A) * F) + 0 * 0 + 0 * 0) =
      (A * (-(2 / 5)) + D * F) ^ 2 + A * DD * F ^ 2 := by
  field_simp
  ring

theorem indexDensity_VX (t : ℝ) :
    TwoChart.S.indexDensity gamTC VX t =
      (StrictC2.a (-5 / 4 + t) * (-(2 / 5)) + StrictC2.da (-5 / 4 + t) * fX t) ^ 2 +
        StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t) * fX t ^ 2 := by
  have ha := (StrictC2.a_pos (-5 / 4 + t)).ne'
  simp only [LorentzSpacetimeC2.indexDensity]
  have hB : VX t = physField gamTC (fun _ => fX t • e1) t := physField_pt _ _ t
  rw [gA_ptT (covDA_VX t) (covDA_VX t), gA_ptT (riemA_VX t) hB]
  simp only [smul_e1_vec]
  rw [strictC2_g_vec, strictC2_g_vec, H_gamTC_time]
  linear_combination alg_VX (StrictC2.a (-5 / 4 + t)) (StrictC2.da (-5 / 4 + t))
    (StrictC2.dda (-5 / 4 + t)) (fX t) ha

theorem chi_p : chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0) = cZero := by
  rw [chiForm, nullWeingarten, gBase_sigTC, met_Γ_sigTC, sigTC_chartAt, eMinus_sigTC,
    ellTC_fderiv, surfTan_sigTC, ellTC_zero, StrictC2.Γ_eq, sigPhys_zero]
  have ha := (StrictC2.a_pos (-5 / 4)).ne'
  have hGam : StrictC2.Gam (![-5 / 4, 0, -5 / 4, 0] : StrictC2.E4) ![0, (uStd 0) 0, 0, (uStd 0) 1]
      (StrictC2.ev 0 + StrictC2.ev 2) =
      ![0, StrictC2.da (-5 / 4) / StrictC2.a (-5 / 4), 0, 0] := by
    funext k; fin_cases k <;> simp [StrictC2.Gam, StrictC2.ev, uStd]
  rw [hGam, StrictC2.g_apply]
  simp [uStd, cZero]
  field_simp

theorem chi_wB : chiForm TwoChart.S sigTC ellTC 0 wB wB = cZero - 9 := by
  rw [chiForm, nullWeingarten, gBase_sigTC, met_Γ_sigTC, sigTC_chartAt, eMinus_sigTC,
    ellTC_fderiv, surfTan_sigTC, ellTC_zero, StrictC2.Γ_eq, sigPhys_zero]
  have ha := (StrictC2.a_pos (-5 / 4)).ne'
  have hw0 : wB 0 = 1 := by simp [wB, uStd]
  have hw1 : wB 1 = 3 := by simp [wB, uStd]
  have hGam : StrictC2.Gam (![-5 / 4, 0, -5 / 4, 0] : StrictC2.E4) ![0, wB 0, 0, wB 1]
      (StrictC2.ev 0 + StrictC2.ev 2) =
      ![0, StrictC2.da (-5 / 4) / StrictC2.a (-5 / 4), 0, 0] := by
    rw [hw0, hw1]
    funext k; fin_cases k <;> simp [StrictC2.Gam, StrictC2.ev]
  rw [hGam, StrictC2.g_apply, hw0, hw1]
  simp [cZero]
  field_simp
  ring

theorem cZero_val : cZero = -(14175 / 1024) := by
  simp only [cZero, StrictC2.a, StrictC2.da]
  rw [abs_of_neg (by norm_num : (-5 / 4 : ℝ) < 0)]
  norm_num

theorem rep_eventually_VX (t : ℝ) :
    rep (chartAt StrictC2.E4 (gamTC t)) gamTC VX =ᶠ[𝓝 t] fun r => fX r • e1 := by
  have hc := chart_mem_atlas StrictC2.E4 (gamTC t)
  filter_upwards [eventually_mem_source (gamTC_geo.continuousAt TwoChart.S (mem_univ t))
    (mem_chart_source StrictC2.E4 (gamTC t))] with r hr
  exact rep_physField_e1 (mem_atlas_iff.1 hc) hr

theorem contDiff_fX : ContDiff ℝ 1 fX := by
  show ContDiff ℝ 1 fun t : ℝ => 1 - 2 * t / 5
  fun_prop

theorem c1Along_VX : C1Along gamTC VX univ := fun t _ =>
  (contDiff_fX.smul contDiff_const).contDiffAt.congr_of_eventuallyEq (rep_eventually_VX t)

theorem not_differentiableAt_dda : ¬ DifferentiableAt ℝ StrictC2.dda 0 := by
  intro h
  have h2 : DifferentiableAt ℝ (fun t : ℝ => (1 / 6) * StrictC2.dda t) 0 := h.const_mul _
  have hfun : (fun t : ℝ => (1 / 6) * StrictC2.dda t) = (abs : ℝ → ℝ) := by
    funext t; simp only [StrictC2.dda]; ring
  rw [hfun] at h2
  exact not_differentiableAt_abs_zero h2

theorem dda_val : StrictC2.dda (-5 / 4) = 15 / 2 := by
  simp only [StrictC2.dda]; rw [abs_of_neg (by norm_num : (-5 / 4 : ℝ) < 0)]; norm_num

theorem tcXIndexData : TCXIndexData := by
  refine ⟨riemA_VX, indexDensity_VX, chi_p, cZero_val, ?_, ?_, ?_, c1Along_VX, ?_,
    not_differentiableAt_dda⟩
  · rw [surfTan_sigTC]; funext k; fin_cases k <;> simp [StrictC2.ev, uStd]
  · simp only [VX, physField]
    rw [toPref_neg (by rw [H_gamTC_time]; norm_num)]
    simp [fX]
  · simp only [VX, physField, fX]
    norm_num
    simp [toPref]
  · have ha := StrictC2.a_pos (-5 / 4)
    rw [dda_val]
    simp only [fX]
    positivity

/-! ### Ctl-2: two actual `x`-families -/

/-- `m_X(t) = f² a a′` and its derivative. -/
noncomputable def mX (t : ℝ) : ℝ := fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t))

noncomputable def kX (t : ℝ) : ℝ :=
  2 * fX t * (-(2 / 5)) * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t)) +
    fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t))

theorem hasDerivAt_mX (t : ℝ) : HasDerivAt mX (kX t) t := by
  have h := ((hasDerivAt_fX t).pow 2).mul ((hasDerivAt_aτ t).mul (hasDerivAt_daτ t))
  refine h.congr_deriv ?_
  simp only [kX, Pi.mul_apply, Pi.pow_apply]
  ring

theorem continuous_kX : Continuous kX := by
  have hl : Continuous fun t : ℝ => -5 / 4 + t := by fun_prop
  have h1 := continuous_aS.comp hl
  have h2 := continuous_daS.comp hl
  have h3 := continuous_ddaS.comp hl
  have hf := continuous_fX
  show Continuous fun t => 2 * fX t * (-(2 / 5)) *
      (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t)) +
    fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t))
  exact (((continuous_const.mul hf).mul continuous_const).mul (h1.mul h2)).add
    ((hf.pow 2).mul ((h2.pow 2).add (h1.mul h3)))

theorem indexDensity_VX_eq (t : ℝ) :
    TwoChart.S.indexDensity gamTC VX t = 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + kX t := by
  rw [indexDensity_VX]; simp only [kX, fX]; ring

theorem ii_a2 (c a b : ℝ) :
    IntervalIntegrable (fun t => c * StrictC2.a (-5 / 4 + t) ^ 2) volume a b :=
  (continuous_const.mul continuous_aτsq).intervalIntegrable _ _

theorem ii_kA2 (a b : ℝ) : IntervalIntegrable (fun t => 2 * kA t) volume a b :=
  (continuous_const.mul continuous_kA).intervalIntegrable _ _

theorem integral_a2_pos : 0 < ∫ t in (0 : ℝ)..(5 / 2), 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_const.mul continuous_aτsq).intervalIntegrable _ _) (fun t _ => ?_) (by norm_num)
  have := StrictC2.a_pos (-5 / 4 + t)
  positivity

theorem indexForm_VX :
    TwoChart.S.indexForm gamTC VX 0 (5 / 2) =
      (∫ t in (0 : ℝ)..(5 / 2), 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) - cZero := by
  have hfun : TwoChart.S.indexDensity gamTC VX =
      fun t => 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + kX t := funext indexDensity_VX_eq
  have hftc : ∫ t in (0 : ℝ)..(5 / 2), kX t = mX (5 / 2) - mX 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_mX t)
      (continuous_kX.intervalIntegrable _ _)
  have h0 : mX 0 = cZero := by simp [mX, fX, cZero]
  have h1 : mX (5 / 2) = 0 := by norm_num [mX, fX]
  unfold LorentzSpacetimeC2.indexForm
  rw [hfun]
  simp only []
  rw [intervalIntegral.integral_add (ii_a2 _ _ _) (continuous_kX.intervalIntegrable _ _), hftc, h0,
    h1]
  ring

theorem integral_qA : (∫ t in (0 : ℝ)..(5 / 2), qA t) =
    ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
  have hftc : ∫ t in (0 : ℝ)..(5 / 2), kA t = mA (5 / 2) - mA 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_mA t)
      (continuous_kA.intervalIntegrable _ _)
  have h0 : mA 0 = 0 := by simp [mA, fX, cZero]
  have h1 : mA (5 / 2) = 0 := by norm_num [mA, fX]
  have hq : qA = fun t => 2 * kA t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := rfl
  rw [hq]
  simp only []
  rw [intervalIntegral.integral_add (ii_kA2 _ _) (ii_a2 _ _ _),
    intervalIntegral.integral_const_mul, hftc, h0, h1]
  ring

theorem kA_zero_pos : 0 < kA 0 := by
  have ha := StrictC2.a_pos (-5 / 4)
  have e0 : (-5 / 4 + (0 : ℝ)) = -5 / 4 := by norm_num
  have hf0 : fX 0 = 1 := by norm_num [fX]
  have hdpos : 0 < StrictC2.dda (-5 / 4) := by rw [dda_val]; norm_num
  simp only [kA, e0, cZero, sub_self, mul_zero, zero_add, hf0, one_pow, one_mul]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha hdpos)

theorem tcTwoFamilies : TCTwoFamilies := by
  refine ⟨fun s => ⟨?_, ?_⟩, fun t => ?_, coeffs_famXA, coeffs_famXTC, fun t => ?_, fun t => ?_,
    ?_, integral_qA, ?_⟩
  · show H.symm (famXAPhys s 0) = H.symm (sigPhys (0 + s • uStd 0))
    congr 1
    funext k
    fin_cases k <;> simp [famXAPhys, sigPhys, uStd, fX, cZero]
  · show H.symm (famXAPhys s (5 / 2)) = H.symm ![-5 / 4 + 5 / 2, 0, -5 / 4 + 5 / 2, 0]
    congr 1
    funext k
    fin_cases k <;> simp [famXAPhys, fX] <;> norm_num
  · show H.symm (famXAPhys 0 t) = H.symm ![-5 / 4 + t, 0, -5 / 4 + t, 0]
    congr 1
    funext k
    fin_cases k <;> simp [famXAPhys]
  · rw [indexDensity_VX]; simp only [qA, kA, fX]; ring
  · rw [indexDensity_VX]; simp only [fX]; ring
  · have h := kA_zero_pos
    simp only [qA]
    intro heq
    have h2 : (-5 / 4 + (0 : ℝ)) = -5 / 4 := by norm_num
    rw [h2] at heq
    linarith
  · rw [indexForm_VX, chi_p, sub_add_cancel, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring

/-! ### N1: the `x` direction admits no correction -/

theorem famSecond_famXTC : famSecond TwoChart.S famXTC =
    fun t => 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 :=
  funext fun t => (famSecond_of_coeffs (coeffs_famXTC t)).2

theorem famSecond_famXA : famSecond TwoChart.S famXA = qA :=
  funext fun t => (famSecond_of_coeffs (coeffs_famXA t)).2

theorem tcXNoCorrection : TCXNoCorrection := by
  have hI : TwoChart.S.indexForm gamTC VX 0 (5 / 2) +
      chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0) =
      ∫ t in (0 : ℝ)..(5 / 2), 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
    rw [indexForm_VX, chi_p]; ring
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
    positivity
  refine ⟨by rw [cZero_val]; norm_num, by rw [hI]; exact integral_a2_pos,
    fun ν ν' hν' hder h0 hb => ⟨?_, ?_⟩⟩
  · rw [famSecond_famXTC]
    exact longitudinalAveraging.2 _ ν ν' (5 / 2) (by norm_num)
      (continuous_const.mul continuous_aτsq).continuousOn hν' hder h0 hb hnn
  · rw [famSecond_famXA]
    exact longitudinalAveraging.2 _ ν ν' (5 / 2) (by norm_num) continuous_qA.continuousOn hν' hder
      h0 hb (by rw [integral_qA]; exact hnn)

/-! ### N2: the averaging-corrected curvature-visible family (precise obstruction) -/

theorem hasDerivAt_nuA (t : ℝ) : HasDerivAt nuA ((qA t - avgA) / 4) t := by
  have hc : Continuous fun r => qA r - avgA := continuous_qA.sub continuous_const
  have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := h.const_mul (1 / 4 : ℝ)
  refine h2.congr_deriv ?_
  ring

theorem nuA_zero : nuA 0 = 0 := by simp [nuA]

theorem nuA_end : nuA (5 / 2) = 0 := by
  simp only [nuA]
  rw [intervalIntegral.integral_sub (continuous_qA.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, avgA, smul_eq_mul]
  ring

/-- The `t`-velocity of the corrected curvature-visible family. -/
noncomputable def famXAcVel (ν' : ℝ → ℝ) (s t : ℝ) : StrictC2.E4 :=
  famXAVel s t + (s ^ 2 * ν' t) • lVec

theorem hasDerivAt_famXAcPhys {ν ν' : ℝ → ℝ} (hν : ∀ r, HasDerivAt ν (ν' r) r) (s r : ℝ) :
    HasDerivAt (fun t => famXAPhys s t + (s ^ 2 * ν t) • lVec) (famXAcVel ν' s r) r :=
  (hasDerivAt_famXAPhys s r).add (((hν r).const_mul (s ^ 2)).smul_const lVec)

theorem famXAcVel_eq (ν' : ℝ → ℝ) (s t : ℝ) :
    famXAcVel ν' s t = ![1 - s ^ 2 / 2 * kA t + s ^ 2 * ν' t / 2, s * (-(2 / 5)),
      1 - s ^ 2 * ν' t / 2, 0] := by
  funext k; fin_cases k <;> simp [famXAcVel, famXAVel, lVec] <;> ring

theorem famXAcPhys_eq (ν : ℝ → ℝ) (s t : ℝ) :
    famXAPhys s t + (s ^ 2 * ν t) • lVec = ![-5 / 4 + t + s ^ 2 * (-(mA t) / 2 + ν t / 2),
      s * fX t, -5 / 4 + t - s ^ 2 * ν t / 2, 0] := by
  funext k; fin_cases k <;> simp [famXAPhys, mA, lVec] <;> ring

theorem famDensity_famXAc {ν ν' : ℝ → ℝ} (hν : ∀ r, HasDerivAt ν (ν' r) r) (s t : ℝ) :
    famDensity TwoChart.S (famXAc ν) s t =
      s ^ 2 * formF (kA t - 2 * ν' t) (-(kA t * (kA t - 2 * ν' t)) / 4)
        (-(mA t) / 2 + ν t / 2) (-5 / 4 + t) s := by
  have h := famDensity_phys (Φ := fun s t => famXAPhys s t + (s ^ 2 * ν t) • lVec)
    (fun s r => hasDerivAt_famXAcPhys hν s r) s t
  have hfun : famXAc ν = fun s t => H.symm (famXAPhys s t + (s ^ 2 * ν t) • lVec) := rfl
  rw [hfun, h, famXAcVel_eq, famXAcPhys_eq, strictC2_g_vec]
  simp only [Matrix.cons_val_zero, formF]
  ring

theorem coeffs_famXAc_nuA (t : ℝ) : HasFamCoeffs TwoChart.S (famXAc nuA) t 0 avgA := by
  have h := hasFamCoeffs_of_form (famDensity_famXAc hasDerivAt_nuA (t := t))
  have he : 2 * (kA t - 2 * ((qA t - avgA) / 4) + 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) = avgA := by
    simp only [qA]; ring
  rwa [he] at h

theorem avgA_pos : 0 < avgA := by
  have h : 0 < ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (ii_a2 _ _ _) (fun t _ => ?_)
      (by norm_num)
    have := StrictC2.a_pos (-5 / 4 + t)
    positivity
  rw [avgA, integral_qA]
  positivity

theorem differentiable_aS : Differentiable ℝ StrictC2.a := fun t => (hasDerivAt_aS t).differentiableAt

theorem differentiable_daS : Differentiable ℝ StrictC2.da :=
  fun t => (hasDerivAt_daS t).differentiableAt

theorem differentiable_fX : Differentiable ℝ fX := fun t => (hasDerivAt_fX t).differentiableAt

/-- `kA` is not differentiable at the chart-switch time `t = 5/4` (`a″ = 6|τ|`, `τ = 0`). -/
theorem not_differentiableAt_kA : ¬ DifferentiableAt ℝ kA (5 / 4) := by
  intro hk
  have da := differentiable_aS
  have dd := differentiable_daS
  have df := differentiable_fX
  set P : ℝ → ℝ := fun r => 2 * fX r * (-(2 / 5)) *
      (StrictC2.a (-5 / 4 + r) * StrictC2.da (-5 / 4 + r) - cZero) +
    fX r ^ 2 * StrictC2.da (-5 / 4 + r) ^ 2 with hP
  set G : ℝ → ℝ := fun r => fX r ^ 2 * StrictC2.a (-5 / 4 + r) with hG
  have hPd : DifferentiableAt ℝ P (5 / 4) := by rw [hP]; fun_prop
  have hGd : DifferentiableAt ℝ G (5 / 4) := by rw [hG]; fun_prop
  have hG0 : G (5 / 4) ≠ 0 := by
    have := StrictC2.a_pos (-5 / 4 + 5 / 4)
    simp only [hG, fX]
    positivity
  have hq : DifferentiableAt ℝ (fun r => (kA r - P r) / G r) (5 / 4) := (hk.sub hPd).div hGd hG0
  have hev : (fun r => (kA r - P r) / G r) =ᶠ[𝓝 (5 / 4)] fun r => StrictC2.dda (-5 / 4 + r) := by
    have hc : ContinuousAt G (5 / 4) := hGd.continuousAt
    filter_upwards [hc.eventually_ne hG0] with r hr
    rw [div_eq_iff hr]
    simp only [kA, hP, hG]
    ring
  have h1 : DifferentiableAt ℝ (fun r => StrictC2.dda (-5 / 4 + r)) (5 / 4) :=
    hq.congr_of_eventuallyEq hev.symm
  have hl : DifferentiableAt ℝ (fun x : ℝ => x + 5 / 4) 0 := by fun_prop
  have h1' : DifferentiableAt ℝ (fun r => StrictC2.dda (-5 / 4 + r)) ((0 : ℝ) + 5 / 4) := by
    rwa [zero_add]
  have h2 := DifferentiableAt.comp (g := fun r => StrictC2.dda (-5 / 4 + r))
    (f := fun x : ℝ => x + 5 / 4) (0 : ℝ) h1' hl
  have hfun : ((fun r => StrictC2.dda (-5 / 4 + r)) ∘ fun x : ℝ => x + 5 / 4) = StrictC2.dda := by
    funext x; simp only [Function.comp]; congr 1; ring
  rw [hfun] at h2
  exact not_differentiableAt_dda h2

theorem not_differentiableAt_nuA' :
    ¬ DifferentiableAt ℝ (fun r => (qA r - avgA) / 4) (5 / 4) := by
  intro h
  apply not_differentiableAt_kA
  have ha2 : DifferentiableAt ℝ (fun r => StrictC2.a (-5 / 4 + r) ^ 2) (5 / 4) := by
    have := differentiable_aS; fun_prop
  have hk : DifferentiableAt ℝ (fun r => (4 * ((qA r - avgA) / 4) + avgA -
      8 / 25 * StrictC2.a (-5 / 4 + r) ^ 2) / 2) (5 / 4) :=
    ((((h.const_mul 4).add_const avgA).sub (ha2.const_mul _)).div_const 2)
  refine hk.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [qA]
  ring

/-- `P ∘ c` has derivative `c′ + 2 c⁰ c′⁰ e₁`. -/
theorem hasDerivAt_P_comp {c : ℝ → StrictC2.E4} {c' : StrictC2.E4} {r : ℝ}
    (hc : HasDerivAt c c' r) :
    HasDerivAt (fun x => P (c x)) (c' + (2 * c r 0 * c' 0) • e1) r := by
  have h := (hasFDerivAt_P (c r)).comp_hasDerivAt r hc
  rw [DP_apply] at h
  exact h

/-- In either atlas chart the time component of the `t`-velocity reading is the physical one. -/
theorem famVelRead_time {Φ Φ' : ℝ → ℝ → StrictC2.E4} (hΦ : ∀ s r, HasDerivAt (Φ s) (Φ' s r) r)
    {e : OpenPartialHomeomorph TwoChart.Carrier StrictC2.E4} (he : e ∈ atlas StrictC2.E4 Carrier)
    (s r : ℝ) :
    famVelRead e (fun s t => H.symm (Φ s t)) (s, r) 0 = Φ' s r 0 := by
  rcases (mem_atlas_iff.1 he) with rfl | rfl
  · show (deriv (fun x => eMinus (H.symm (Φ s x))) r) 0 = _
    have h : (fun x => eMinus (H.symm (Φ s x))) = Φ s :=
      funext fun x => by rw [eMinus_apply', H_H_symm']
    rw [h, (hΦ s r).deriv]
  · show (deriv (fun x => ePlus (H.symm (Φ s x))) r) 0 = _
    have h : (fun x => ePlus (H.symm (Φ s x))) = fun x => P (Φ s x) :=
      funext fun x => by rw [ePlus_apply, H_H_symm']
    rw [h, (hasDerivAt_P_comp (hΦ s r)).deriv]
    simp [StrictC2.ev]

theorem not_chartC2_famXAc : ¬ IsChartC2FamilyAt (E := StrictC2.E4) (famXAc nuA) (5 / 4) := by
  rintro ⟨e, he, -, -, hvel⟩
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (5 / 4 : ℝ)), DifferentiableAt ℝ (famVelRead e (famXAc nuA)) p :=
    (hvel.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hline : Tendsto (fun s : ℝ => ((s, (5 / 4 : ℝ)) : ℝ × ℝ)) (𝓝 0) (𝓝 ((0 : ℝ), 5 / 4)) :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.tendsto
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ (famVelRead e (famXAc nuA)) (s, 5 / 4) :=
    (hline.eventually hev).filter_mono nhdsWithin_le_nhds
  obtain ⟨s₀, hd, hs₀⟩ := (hs.and self_mem_nhdsWithin).exists
  have hs₀' : s₀ ≠ 0 := hs₀
  have hslice : DifferentiableAt ℝ (fun r => famVelRead e (famXAc nuA) (s₀, r)) (5 / 4) :=
    hd.comp (5 / 4 : ℝ) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hcomp : DifferentiableAt ℝ (fun r => famVelRead e (famXAc nuA) (s₀, r) 0) (5 / 4) :=
    differentiableAt_pi.1 hslice 0
  have hfun : (fun r => famVelRead e (famXAc nuA) (s₀, r) 0) = fun r =>
      1 - s₀ ^ 2 / 2 * kA r + s₀ ^ 2 * ((qA r - avgA) / 4) / 2 := by
    funext r
    have h := famVelRead_time (Φ := fun s t => famXAPhys s t + (s ^ 2 * nuA t) • lVec)
      (fun s r => hasDerivAt_famXAcPhys hasDerivAt_nuA s r) he s₀ r
    rw [show famXAc nuA = fun s t => H.symm (famXAPhys s t + (s ^ 2 * nuA t) • lVec) from rfl, h,
      famXAcVel_eq]
    simp
  rw [hfun] at hcomp
  apply not_differentiableAt_kA
  have ha2 : DifferentiableAt ℝ (fun r => StrictC2.a (-5 / 4 + r) ^ 2) (5 / 4) := by
    have := differentiable_aS; fun_prop
  have hs2 : s₀ ^ 2 ≠ 0 := pow_ne_zero 2 hs₀'
  have hk : DifferentiableAt ℝ (fun r => 4 / s₀ ^ 2 *
      (1 - (1 - s₀ ^ 2 / 2 * kA r + s₀ ^ 2 * ((qA r - avgA) / 4) / 2)) +
      4 / 25 * StrictC2.a (-5 / 4 + r) ^ 2 - avgA / 2) (5 / 4) :=
    (((differentiableAt_const _).sub hcomp).const_mul _ |>.add (ha2.const_mul _)).sub_const _
  refine hk.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [qA]
  field_simp
  ring

theorem tcRegularityObstruction : TCRegularityObstruction := by
  refine ⟨hasDerivAt_nuA, nuA_zero, nuA_end, fun s => ⟨?_, ?_⟩, coeffs_famXAc_nuA, avgA_pos,
    not_differentiableAt_nuA', not_chartC2_famXAc⟩
  · show H.symm (famXAPhys s 0 + (s ^ 2 * nuA 0) • lVec) = H.symm (sigPhys (0 + s • uStd 0))
    rw [nuA_zero, mul_zero, zero_smul, add_zero]
    congr 1
    funext k
    fin_cases k <;> simp [famXAPhys, sigPhys, uStd, fX, cZero]
  · show H.symm (famXAPhys s (5 / 2) + (s ^ 2 * nuA (5 / 2)) • lVec) =
      H.symm ![-5 / 4 + 5 / 2, 0, -5 / 4 + 5 / 2, 0]
    rw [nuA_end, mul_zero, zero_smul, add_zero]
    congr 1
    funext k
    fin_cases k <;> simp [famXAPhys, fX] <;> norm_num

/-! ### Ctl-4: the mixed direction (positive control) -/

/-- The `t`-velocity of `famBPhys ν`. -/
noncomputable def famBVel (ν' : ℝ → ℝ) (s t : ℝ) : StrictC2.E4 :=
  ![1 + 9 / 5 * s ^ 2 * fX t + s ^ 2 * ν' t / 2, s * (-(2 / 5)),
    1 - 9 / 5 * s ^ 2 * fX t - s ^ 2 * ν' t / 2, s * (3 * (-(2 / 5)))]

theorem hasDerivAt_famBPhys {ν ν' : ℝ → ℝ} (hν : ∀ r, HasDerivAt ν (ν' r) r) (s r : ℝ) :
    HasDerivAt (famBPhys ν s) (famBVel ν' s r) r := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t - s ^ 2 * (3 * fX t) ^ 2 / 4 + s ^ 2 * ν t / 2)
      (1 + 9 / 5 * s ^ 2 * fX r + s ^ 2 * ν' r / 2) r
    have h := (((hasDerivAt_id r).const_add (-5 / 4 : ℝ)).sub
      (((((hasDerivAt_fX r).const_mul 3).pow 2).const_mul (s ^ 2)).div_const 4)).add
      (((hν r).const_mul (s ^ 2)).div_const 2)
    exact h.congr_deriv (by simp only [fX]; ring)
  · show HasDerivAt (fun t : ℝ => s * fX t) (s * (-(2 / 5))) r
    exact (hasDerivAt_fX r).const_mul s
  · show HasDerivAt (fun t : ℝ => -5 / 4 + t + s ^ 2 * (3 * fX t) ^ 2 / 4 - s ^ 2 * ν t / 2)
      (1 - 9 / 5 * s ^ 2 * fX r - s ^ 2 * ν' r / 2) r
    have h := (((hasDerivAt_id r).const_add (-5 / 4 : ℝ)).add
      (((((hasDerivAt_fX r).const_mul 3).pow 2).const_mul (s ^ 2)).div_const 4)).sub
      (((hν r).const_mul (s ^ 2)).div_const 2)
    exact h.congr_deriv (by simp only [fX]; ring)
  · show HasDerivAt (fun t : ℝ => s * (3 * fX t)) (s * (3 * (-(2 / 5)))) r
    exact ((hasDerivAt_fX r).const_mul 3).const_mul s

theorem famBPhys_time (ν : ℝ → ℝ) (s t : ℝ) :
    famBPhys ν s t 0 = -5 / 4 + t + s ^ 2 * (-(9 * fX t ^ 2) / 4 + ν t / 2) := by
  simp only [famBPhys]
  simp
  ring

theorem famDensity_famB {ν ν' : ℝ → ℝ} (hν : ∀ r, HasDerivAt ν (ν' r) r) (s t : ℝ) :
    famDensity TwoChart.S (famB ν) s t =
      s ^ 2 * formF (-(36 / 5) * fX t - 2 * ν' t + 36 / 25) 0 (-(9 * fX t ^ 2) / 4 + ν t / 2)
        (-5 / 4 + t) s := by
  have h := famDensity_phys (Φ := famBPhys ν) (fun s r => hasDerivAt_famBPhys hν s r) s t
  have hfun : famB ν = fun s t => H.symm (famBPhys ν s t) := rfl
  rw [hfun, h, show famBVel ν' s t = ![1 + 9 / 5 * s ^ 2 * fX t + s ^ 2 * ν' t / 2, s * (-(2 / 5)),
    1 - 9 / 5 * s ^ 2 * fX t - s ^ 2 * ν' t / 2, s * (3 * (-(2 / 5)))] from rfl,
    strictC2_g_vec, famBPhys_time, formF]
  ring

theorem coeffs_famB {ν ν' : ℝ → ℝ} (hν : ∀ r, HasDerivAt ν (ν' r) r) (t : ℝ) :
    HasFamCoeffs TwoChart.S (famB ν) t 0 (qB t - 4 * ν' t) := by
  have h := hasFamCoeffs_of_form (famDensity_famB hν (t := t))
  have he : 2 * (-(36 / 5) * fX t - 2 * ν' t + 36 / 25 + 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) =
      qB t - 4 * ν' t := by
    simp only [qB]; ring
  rwa [he] at h

theorem famB_start (ν : ℝ → ℝ) (h0 : ν 0 = 0) (s : ℝ) : famB ν s 0 = sigTC (0 + s • wB) := by
  show H.symm (famBPhys ν s 0) = H.symm (sigPhys (0 + s • wB))
  congr 1
  funext k
  fin_cases k
  · simp [famBPhys, sigPhys, wB, uStd, fX, h0]; ring
  · simp [famBPhys, sigPhys, wB, uStd, fX]
  · simp [famBPhys, sigPhys, wB, uStd, fX, h0]; ring
  · simp [famBPhys, sigPhys, wB, uStd, fX]

theorem famB_end (ν : ℝ → ℝ) (h1 : ν (5 / 2) = 0) (s : ℝ) :
    famB ν s (5 / 2) = gamTC (5 / 2) := by
  show H.symm (famBPhys ν s (5 / 2)) = H.symm ![-5 / 4 + 5 / 2, 0, -5 / 4 + 5 / 2, 0]
  congr 1
  funext k
  fin_cases k <;> simp [famBPhys, fX, h1] <;> norm_num

theorem famB_base (ν : ℝ → ℝ) (t : ℝ) : famB ν 0 t = gamTC t := by
  show H.symm (famBPhys ν 0 t) = H.symm ![-5 / 4 + t, 0, -5 / 4 + t, 0]
  congr 1
  funext k
  fin_cases k <;> simp [famBPhys]

/-- The mixed field `V_B`: covariant derivative, curvature, index density. -/
theorem vB1 : ((StrictC2.ev 1 : StrictC2.E4) + (3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4)) 1 = 1 := by
  simp [StrictC2.ev]

theorem covDA_VB (t : ℝ) :
    TwoChart.S.covDA gamTC VB t = physField gamTC (fun _ =>
      (![0, -(2 / 5) + StrictC2.da (-5 / 4 + t) / StrictC2.a (-5 / 4 + t) * fX t, 0,
        3 * (-(2 / 5))] : StrictC2.E4)) t := by
  rw [VB, covDA_phys_smul (hasDerivAt_fX t)]
  simp only [physField]
  congr 1
  funext k
  fin_cases k <;> simp [StrictC2.ev, mul_comm]

theorem VB_pt (t : ℝ) :
    VB t = physField gamTC (fun _ => (![0, fX t, 0, 3 * fX t] : StrictC2.E4)) t := by
  simp only [VB, physField]
  congr 1
  funext k
  fin_cases k <;> simp [StrictC2.ev, mul_comm]

theorem riemA_VB (t : ℝ) :
    TwoChart.S.riemA gamTC VB (vel gamTC) (vel gamTC) t =
      physField gamTC (fun _ => (fX t * (-(StrictC2.dda (-5 / 4 + t) /
        StrictC2.a (-5 / 4 + t)))) • e1) t := by
  rw [vel_gamTC_fun, VB, riemA_physField]
  simp only [physField]
  congr 1
  rw [kv_eq]
  have h1 := (StrictC2.metric.riemOp (H (gamTC t)) (StrictC2.ev 0 + StrictC2.ev 2)
    (StrictC2.ev 0 + StrictC2.ev 2)).map_smul (fX t)
    ((StrictC2.ev 1 : StrictC2.E4) + (3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4))
  have h2 := (StrictC2.metric.riemOp (H (gamTC t)) (StrictC2.ev 0 + StrictC2.ev 2)
    (StrictC2.ev 0 + StrictC2.ev 2)).map_add (StrictC2.ev 1 : StrictC2.E4)
    ((3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4))
  have h3 := (StrictC2.metric.riemOp (H (gamTC t)) (StrictC2.ev 0 + StrictC2.ev 2)
    (StrictC2.ev 0 + StrictC2.ev 2)).map_smul (3 : ℝ) (StrictC2.ev 3 : StrictC2.E4)
  simp only [LorentzMetricC2.riemOp_apply] at h1 h2 h3
  rw [h1, h2, h3, riem_e1_null_null, riem_u_null_null _ (StrictC2.ev 3) (by simp [StrictC2.ev])
    (by simp [StrictC2.ev]), smul_zero, add_zero, H_gamTC_time, smul_smul]

theorem alg_VB (A D DD F : ℝ) (hA : A ≠ 0) :
    -(0 * 0) + A ^ 2 * ((-(2 / 5) + D / A * F) * (-(2 / 5) + D / A * F)) + 0 * 0 +
        3 * (-(2 / 5)) * (3 * (-(2 / 5))) -
      (-(0 * 0) + A ^ 2 * (F * -(DD / A) * F) + 0 * 0 + 0 * (3 * F)) =
      (A * (-(2 / 5)) + D * F) ^ 2 + A * DD * F ^ 2 + 36 / 25 := by
  field_simp
  ring

theorem indexDensity_VB (t : ℝ) :
    TwoChart.S.indexDensity gamTC VB t = TwoChart.S.indexDensity gamTC VX t + 36 / 25 := by
  have ha := (StrictC2.a_pos (-5 / 4 + t)).ne'
  rw [indexDensity_VX]
  simp only [LorentzSpacetimeC2.indexDensity]
  rw [gA_ptT (covDA_VB t) (covDA_VB t), gA_ptT (riemA_VB t) (VB_pt t), smul_e1_vec,
    strictC2_g_vec, strictC2_g_vec, H_gamTC_time]
  linear_combination alg_VB (StrictC2.a (-5 / 4 + t)) (StrictC2.da (-5 / 4 + t))
    (StrictC2.dda (-5 / 4 + t)) (fX t) ha

theorem ii_indexDensity_VX (a b : ℝ) :
    IntervalIntegrable (fun t => TwoChart.S.indexDensity gamTC VX t) volume a b := by
  have h : (fun t => TwoChart.S.indexDensity gamTC VX t) =
      fun t => 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + kX t := funext indexDensity_VX_eq
  rw [h]
  exact ((continuous_const.mul continuous_aτsq).add continuous_kX).intervalIntegrable _ _

theorem indexForm_VB :
    TwoChart.S.indexForm gamTC VB 0 (5 / 2) = TwoChart.S.indexForm gamTC VX 0 (5 / 2) + 18 / 5 := by
  unfold LorentzSpacetimeC2.indexForm
  have h : (fun t => TwoChart.S.indexDensity gamTC VB t) =
      fun t => TwoChart.S.indexDensity gamTC VX t + 36 / 25 := funext indexDensity_VB
  rw [h, intervalIntegral.integral_add (ii_indexDensity_VX _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem integral_fX : ∫ t in (0 : ℝ)..(5 / 2), fX t = 5 / 4 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) (5 / 2), HasDerivAt (fun x : ℝ => x - x ^ 2 / 5) (fX r) r := by
    intro r _
    have h := (hasDerivAt_id r).sub ((hasDerivAt_pow 2 r).div_const 5)
    refine h.congr_deriv ?_
    simp only [fX]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_fX.intervalIntegrable _ _)]
  norm_num

theorem ii_fX (c a b : ℝ) : IntervalIntegrable (fun t => c * fX t) volume a b :=
  (continuous_const.mul continuous_fX).intervalIntegrable _ _

theorem ii_fXa2 (a b : ℝ) : IntervalIntegrable
    (fun t => -(72 / 5) * fX t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) volume a b :=
  ((continuous_const.mul continuous_fX).add (continuous_const.mul continuous_aτsq)).intervalIntegrable
    _ _

theorem integral_qB : (∫ t in (0 : ℝ)..(5 / 2), qB t) =
    -(54 / 5) + ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
  have hq : qB = fun t => -(72 / 5) * fX t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + 72 / 25 := rfl
  rw [hq]
  simp only []
  rw [intervalIntegral.integral_add (ii_fXa2 _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (ii_fX _ _ _) (ii_a2 _ _ _), intervalIntegral.integral_const_mul,
    integral_fX, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_a2_double : (∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) =
    2 * ∫ t in (0 : ℝ)..(5 / 2), 4 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

theorem a_sq_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (5 / 2)) : StrictC2.a (-5 / 4 + t) ^ 2 ≤ 9 := by
  have h1 : |(-5 / 4 + t)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : |(-5 / 4 + t)| ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have h3 : StrictC2.a (-5 / 4 + t) ≤ 189 / 64 := by
    simp only [StrictC2.a]; norm_num at h2 ⊢; linarith
  have h4 := StrictC2.a_pos (-5 / 4 + t)
  nlinarith

theorem avgB_neg : avgB < 0 := by
  have hle : (∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) ≤
      ∫ _t in (0 : ℝ)..(5 / 2), 8 / 25 * (9 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (ii_a2 _ _ _) intervalIntegrable_const
      fun t ht => by have := a_sq_le t ht; nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [avgB, integral_qB]
  nlinarith

theorem mixedIndex :
    TwoChart.S.indexForm gamTC VB 0 (5 / 2) + chiForm TwoChart.S sigTC ellTC 0 wB wB =
      5 / 4 * avgB := by
  rw [indexForm_VB, indexForm_VX, chi_wB, avgB, integral_qB, integral_a2_double]
  ring

/-- `ν_B′ = (qB − avgB)/4`. -/
noncomputable def nuBD (t : ℝ) : ℝ := (qB t - avgB) / 4

theorem hasDerivAt_nuB (t : ℝ) : HasDerivAt nuB (nuBD t) t := by
  have hc : Continuous fun r => qB r - avgB := continuous_qB.sub continuous_const
  have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := h.const_mul (1 / 4 : ℝ)
  refine h2.congr_deriv ?_
  simp only [nuBD]
  ring

theorem nuB_zero : nuB 0 = 0 := by simp [nuB]

theorem nuB_end : nuB (5 / 2) = 0 := by
  simp only [nuB]
  rw [intervalIntegral.integral_sub (continuous_qB.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, avgB, smul_eq_mul]
  ring

theorem coeffs_famB_nuB (t : ℝ) : HasFamCoeffs TwoChart.S (famB nuB) t 0 avgB := by
  have h := coeffs_famB hasDerivAt_nuB t
  have he : qB t - 4 * nuBD t = avgB := by simp only [nuBD]; ring
  rwa [he] at h

theorem contDiff_fX2 : ContDiff ℝ 2 fX := by
  show ContDiff ℝ 2 fun t : ℝ => 1 - 2 * t / 5
  fun_prop

theorem contDiff_qB : ContDiff ℝ 2 qB := by
  have ha : ContDiff ℝ 2 fun t : ℝ => StrictC2.a (-5 / 4 + t) :=
    StrictC2.contDiff_a.comp (by fun_prop)
  exact ((contDiff_const.mul contDiff_fX2).add (contDiff_const.mul (ha.pow 2))).add contDiff_const

theorem contDiff_nuBD : ContDiff ℝ 2 nuBD :=
  (contDiff_qB.sub contDiff_const).div_const 4

theorem contDiff_nuB : ContDiff ℝ 2 nuB := by
  have hd : deriv nuB = nuBD := funext fun t => (hasDerivAt_nuB t).deriv
  have h : ContDiff ℝ (1 + 1) nuB := contDiff_succ_iff_deriv.2
    ⟨fun t => (hasDerivAt_nuB t).differentiableAt, by simp,
      by rw [hd]; exact contDiff_nuBD.of_le (by norm_num)⟩
  exact h

theorem contDiff_famBPhys_joint : ContDiff ℝ 2 (fun p : ℝ × ℝ => famBPhys nuB p.1 p.2) := by
  have hν := contDiff_nuB
  have hf := contDiff_fX2
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      -5 / 4 + p.2 - p.1 ^ 2 * (3 * fX p.2) ^ 2 / 4 + p.1 ^ 2 * nuB p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 * fX p.2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
      -5 / 4 + p.2 + p.1 ^ 2 * (3 * fX p.2) ^ 2 / 4 - p.1 ^ 2 * nuB p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 * (3 * fX p.2)
    fun_prop

theorem contDiff_famBVel_joint : ContDiff ℝ 2 (fun p : ℝ × ℝ => famBVel nuBD p.1 p.2) := by
  have hν := contDiff_nuBD
  have hf := contDiff_fX2
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => 1 + 9 / 5 * p.1 ^ 2 * fX p.2 + p.1 ^ 2 * nuBD p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 * (-(2 / 5) : ℝ)
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => 1 - 9 / 5 * p.1 ^ 2 * fX p.2 - p.1 ^ 2 * nuBD p.2 / 2
    fun_prop
  · show ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 * (3 * (-(2 / 5)) : ℝ)
    fun_prop

theorem famBTime_continuous : Continuous fun p : ℝ × ℝ => (famBPhys nuB p.1 p.2) 0 :=
  (continuous_apply 0).comp contDiff_famBPhys_joint.continuous

theorem famBTime_base (t : ℝ) : (famBPhys nuB 0 t) 0 = -5 / 4 + t := by
  simp [famBPhys]

/-- **Chart-local regularity of the corrected mixed family** (chart depends on `t`). -/
theorem chartC2_famB (t : ℝ) : IsChartC2FamilyAt (E := StrictC2.E4) (famB nuB) t := by
  by_cases ht : t < 2
  · refine ⟨eMinus, eMinus_mem, ?_, ?_, ?_⟩
    · have hlt : (famBPhys nuB (0 : ℝ) t) 0 < 1 := by rw [famBTime_base]; linarith
      have hev := famBTime_continuous.continuousAt.eventually_lt continuousAt_const
        (show (fun p : ℝ × ℝ => (famBPhys nuB p.1 p.2) 0) ((0 : ℝ), t) < 1 from hlt)
      filter_upwards [hev] with p hp
      rw [eMinus_source]
      show (H (famB nuB p.1 p.2)) 0 < 1
      rw [show famB nuB p.1 p.2 = H.symm (famBPhys nuB p.1 p.2) from rfl, H_H_symm']; exact hp
    · have hfun : famRead eMinus (famB nuB) = fun p : ℝ × ℝ => famBPhys nuB p.1 p.2 := by
        funext p; show eMinus (H.symm _) = _; rw [eMinus_apply', H_H_symm']
      rw [hfun]; exact contDiff_famBPhys_joint.contDiffAt
    · have hfun : famVelRead eMinus (famB nuB) = fun p : ℝ × ℝ => famBVel nuBD p.1 p.2 := by
        funext p
        show deriv (fun r => eMinus (H.symm (famBPhys nuB p.1 r))) p.2 = _
        have h : (fun r => eMinus (H.symm (famBPhys nuB p.1 r))) = famBPhys nuB p.1 :=
          funext fun r => by rw [eMinus_apply', H_H_symm']
        rw [h]; exact (hasDerivAt_famBPhys hasDerivAt_nuB p.1 p.2).deriv
      rw [hfun]; exact contDiff_famBVel_joint.contDiffAt
  · refine ⟨ePlus, ePlus_mem, ?_, ?_, ?_⟩
    · have hlt : -1 < (famBPhys nuB (0 : ℝ) t) 0 := by rw [famBTime_base]; linarith [not_lt.1 ht]
      have hev := continuousAt_const.eventually_lt famBTime_continuous.continuousAt
        (show (-1 : ℝ) < (fun p : ℝ × ℝ => (famBPhys nuB p.1 p.2) 0) ((0 : ℝ), t) from hlt)
      filter_upwards [hev] with p hp
      rw [ePlus_source]
      show -1 < (H (famB nuB p.1 p.2)) 0
      rw [show famB nuB p.1 p.2 = H.symm (famBPhys nuB p.1 p.2) from rfl, H_H_symm']; exact hp
    · have hfun : famRead ePlus (famB nuB) = fun p : ℝ × ℝ => P (famBPhys nuB p.1 p.2) := by
        funext p; show ePlus (H.symm _) = _; rw [ePlus_apply, H_H_symm']
      rw [hfun]; exact (contDiff_P.comp contDiff_famBPhys_joint).contDiffAt
    · have hfun : famVelRead ePlus (famB nuB) = fun p : ℝ × ℝ =>
          famBVel nuBD p.1 p.2 + (2 * (famBPhys nuB p.1 p.2) 0 * (famBVel nuBD p.1 p.2) 0) •
            (StrictC2.ev 1 : StrictC2.E4) := by
        funext p
        show deriv (fun r => ePlus (H.symm (famBPhys nuB p.1 r))) p.2 = _
        have h : (fun r => ePlus (H.symm (famBPhys nuB p.1 r))) =
            fun r => P (famBPhys nuB p.1 r) :=
          funext fun r => by rw [ePlus_apply, H_H_symm']
        rw [h, (hasDerivAt_P_comp (hasDerivAt_famBPhys hasDerivAt_nuB p.1 p.2)).deriv]
      rw [hfun]
      have h0 : ContDiff ℝ 2 fun p : ℝ × ℝ => (famBPhys nuB p.1 p.2) 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_famBPhys_joint
      have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (famBVel nuBD p.1 p.2) 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_famBVel_joint
      exact (contDiff_famBVel_joint.add (((contDiff_const.mul h0).mul h1).smul
        contDiff_const)).contDiffAt

theorem tcMixedConnection : TCMixedConnection := by
  obtain ⟨hσ, -, hfut, -, hdom, hgeo⟩ := tcSurfaceData
  have hc := fun t => famSecond_of_coeffs (coeffs_famB_nuB t)
  have hbase : famB nuB 0 = normalGeo TwoChart.S sigTC ellTC 0 :=
    funext fun t => (famB_base nuB t).trans (hgeo t).symm
  have hend : ∀ s, famB nuB s (5 / 2) = normalGeo TwoChart.S sigTC ellTC 0 (5 / 2) := by
    intro s; rw [hgeo]; exact famB_end nuB nuB_end s
  refine ⟨fun ν ν' hν t => coeffs_famB hν t, fun ν s h0 => famB_start ν h0 s,
    fun ν s h1 => famB_end ν h1 s, fun ν t => famB_base ν t, mixedIndex, avgB_neg,
    hasDerivAt_nuB, nuB_zero, nuB_end, coeffs_famB_nuB, ?_⟩
  exact normalFamilyCriterion TwoChart.S 2 sigTC ellTC 0 wB (5 / 2) (famB nuB)
    (by norm_num) hσ hfut (by rw [hdom]; exact subset_univ _) hbase
    (fun s => famB_start nuB nuB_zero s) hend (fun t _ => chartC2_famB t)
    (fun t _ => (hc t).1) (fun t _ => lt_of_eq_of_lt (hc t).2 avgB_neg)

/-- **All SG-39 direct controls.** -/
theorem sg39Controls : SG39Controls :=
  ⟨tcXIndexData, tcTwoFamilies, tcXNoCorrection, tcRegularityObstruction, tcMixedConnection⟩

end SG39Spec.Control

end SingularityLab.Geometry
