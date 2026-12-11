import SingularityLab.Geometry.SG34Spec
import SingularityLab.Geometry.SG33Ctl

/-!
# SG-34 direct controls (actual `C²` Minkowski `Smink`, unit sphere, `d = 2`)

Proves `CtlFocalZeroIndex`, `CtlFocalIndexNumbers`, `CtlOutgoingIndex` of `SG34Spec` by **direct
computation** (this file imports only the C1 file `SG34Spec` and the frozen SG-32/SG-33 control
files; it does not import any SG-34 general proof).  The consumer control
`CtlFocalIndexConsumer` (which must go through the general package) is in `SG34CtlConsumer.lean`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
  LorentzSpacetimeC2 intervalIntegral
open Minkowski (E4 ev)

/-! ### Index densities on `Smink` -/

/-- On `Smink` (flat, `Γ = 0`) the index density of a field with derivative `V'` is `η(V', V')`. -/
theorem indexDensity_smink (G : ℝ → E4) {V V' : ℝ → E4} (h : ∀ t, HasDerivAt V (V' t) t)
    (t : ℝ) : Smink.indexDensity G V t = Minkowski.eta (V' t) (V' t) := by
  have hc : Smink.covDA G V = V' := funext fun t => covDA_smink (h t)
  simp only [LorentzSpacetimeC2.indexDensity, smink_gA, hc, riemA_smink, map_zero,
    _root_.zero_apply, sub_zero]

/-- Scalar multiples `f(t) v`: the index density is `f'(t)² η(v, v)`. -/
theorem indexDensity_fsmul (G : ℝ → E4) {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (v : E4) : Smink.indexDensity G (fun t => f t • v) = fun t => f' t ^ 2 * Minkowski.eta v v := by
  funext t
  rw [indexDensity_smink G (V' := fun t => f' t • v) (fun t => (hf t).smul_const v)]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem eta_e1 : Minkowski.eta (surfTan (E := E4) sphS 0 (uStd 0))
    (surfTan (E := E4) sphS 0 (uStd 0)) = 1 := by
  simp [sph_surfTan, Minkowski.eta_apply, uStd]

theorem chiForm_ellE (ε : ℝ) (v w : Fin 2 → ℝ) :
    chiForm Smink sphS (ellE ε) 0 v w = ε * (v 0 * w 0 + v 1 * w 1) := by
  simp only [chiForm, weingarten_ellE, gBase_E4, map_smul, sph_surfTan, smul_eq_mul]
  rw [Minkowski.eta_apply]
  simp

theorem focalComb_single (J : Fin 2 → ℝ → E4) (t : ℝ) :
    focalComb J (Pi.single 0 1) t = J 0 t := by
  simp [focalComb]

theorem sum_single_uStd : (∑ a, (Pi.single 0 1 : Fin 2 → ℝ) a • uStd a) = uStd 0 := by
  simp

theorem hasDerivAt_affine' (a b t : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-! ### Ctl-12 -/

/-- **Ctl-12.** -/
theorem ctlFocalZeroIndex : CtlFocalZeroIndex := by
  intro J hJ
  rw [ellIn_eq'] at hJ ⊢
  have hJ0 : ∀ t, J 0 t = (1 - t) • surfTan (E := E4) sphS 0 (uStd 0) := fun t => by
    rw [surfJac_ellE hJ 0 t]; congr 1; ring
  have hY : ∀ t, focalComb J (Pi.single 0 1) t = (1 - t) • surfTan (E := E4) sphS 0 (uStd 0) :=
    fun t => by rw [focalComb_single, hJ0]
  have hS : ∀ t, screenFocal Smink sphS (ellE (-1)) 0 J (Pi.single 0 1) 0 1 t =
      (1 - t) • surfTan (E := E4) sphS 0 (uStd 0) := fun t => by
    simp only [screenFocal, hY, neg_zero, zero_div, zero_mul, zero_smul, add_zero]
  have hSf : screenFocal Smink sphS (ellE (-1)) 0 J (Pi.single 0 1) 0 1 =
      fun t => (1 + (-1) * t) • surfTan (E := E4) sphS 0 (uStd 0) :=
    funext fun t => by rw [hS]; congr 1; ring
  refine ⟨hY, by rw [hY]; simp, hS, ?_, ?_, ?_⟩
  · rw [hSf]
    have := covDA_smink (G := normalGeo Smink sphS (ellE (-1)) 0)
      (((hasDerivAt_affine' 1 (-1) 1).smul_const (surfTan (E := E4) sphS 0 (uStd 0))))
    rw [this, neg_one_smul]
  · rw [hSf, indexDensity_fsmul _ (fun t => hasDerivAt_affine' 1 (-1) t) _ |> fun h =>
      show Smink.indexForm _ _ 0 1 = 1 by
        unfold LorentzSpacetimeC2.indexForm
        rw [h, eta_e1]
        simp]
  · rw [sum_single_uStd, chiForm_ellE]
    simp [uStd]

/-! ### Ctl-13 -/

theorem conjCorrector_e1 (t : ℝ) :
    conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2 t =
      (2 * t - t ^ 2) • surfTan (E := E4) sphS 0 (uStd 0) := by
  simp only [conjCorrector, conjBump]
  congr 1
  ring

theorem hasDerivAt_bump (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) (2 - 2 * t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  exact h1.sub h2

/-- `∫_a^b (c₀ + c₁ t + c₂ t²) = …` by the antiderivative. -/
theorem integral_quad (c₀ c₁ c₂ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3) - (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => c₀ * t + c₁ / 2 * t ^ 2 + c₂ / 3 * t ^ 3)
      (c₀ + c₁ * x + c₂ * x ^ 2) x := fun x _ => by
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h := (((hasDerivAt_id' x).const_mul c₀).add (hp2.const_mul (c₁ / 2))).add
      (hp3.const_mul (c₂ / 3))
    exact h.congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt hd (by
    exact (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).intervalIntegrable a b))]

/-- **Ctl-13.** -/
theorem ctlFocalIndexNumbers : CtlFocalIndexNumbers := by
  unfold CtlFocalIndexNumbers
  rw [ellIn_eq']
  set v := surfTan (E := E4) sphS 0 (uStd 0) with hv
  have hW : conjCorrector (fun _ => v) 0 1 2 = fun t => (2 * t - t ^ 2) • v :=
    funext conjCorrector_e1
  have hIW : ∀ a b : ℝ, Smink.indexForm (normalGeo Smink sphS (ellE (-1)) 0)
      (conjCorrector (fun _ => v) 0 1 2) a b = ∫ t in a..b, (4 + (-8) * t + 4 * t ^ 2) := by
    intro a b
    unfold LorentzSpacetimeC2.indexForm
    rw [hW, indexDensity_fsmul _ hasDerivAt_bump, eta_e1]
    congr 1; funext t; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hIW, hIW, integral_quad, integral_quad]; norm_num
  · simp [conjEps]; norm_num
  · have h1 : (fun t => (1 - t) • v + (3 / 11 : ℝ) • conjCorrector (fun _ => v) 0 1 2 t) =
        fun t => ((1 - t) + 3 / 11 * (2 * t - t ^ 2)) • v := by
      funext t; rw [hW]; module
    have h2 : (fun t => (3 / 11 : ℝ) • conjCorrector (fun _ => v) 0 1 2 t) =
        fun t => (3 / 11 * (2 * t - t ^ 2)) • v := by
      funext t; rw [hW]; module
    have d1 : ∀ t, HasDerivAt (fun t : ℝ => (1 - t) + 3 / 11 * (2 * t - t ^ 2))
        (-1 + 3 / 11 * (2 - 2 * t)) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact h1.add ((hasDerivAt_bump t).const_mul (3 / 11))
    have d2 : ∀ t, HasDerivAt (fun t : ℝ => 3 / 11 * (2 * t - t ^ 2)) (3 / 11 * (2 - 2 * t)) t :=
      fun t => (hasDerivAt_bump t).const_mul (3 / 11)
    unfold surfaceIndex LorentzSpacetimeC2.indexForm
    rw [h1, h2, indexDensity_fsmul _ d1, indexDensity_fsmul _ d2, eta_e1, chiForm_ellE]
    have e1 : (fun t : ℝ => (-1 + 3 / 11 * (2 - 2 * t)) ^ 2 * 1) =
        fun t => (25 / 121 + 60 / 121 * t + 36 / 121 * t ^ 2) := by funext t; ring
    have e2 : (fun t : ℝ => (3 / 11 * (2 - 2 * t)) ^ 2 * 1) =
        fun t => (36 / 121 + (-72 / 121) * t + 36 / 121 * t ^ 2) := by funext t; ring
    rw [e1, e2, integral_quad, integral_quad]
    simp [uStd]
    norm_num

/-! ### Ctl-15 -/

/-- **Ctl-15.** -/
theorem ctlOutgoingIndex : CtlOutgoingIndex := by
  intro J hJ c hc t ht
  rw [ellOut_eq'] at hJ ⊢
  set u : E4 := ∑ a, c a • surfTan (E := E4) sphS 0 (uStd a) with hu
  have hY : focalComb J c = fun t => (1 + t) • u := by
    funext τ
    simp only [focalComb, surfJac_ellE hJ, one_mul, hu, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  have hu' : u = ![0, c 0, c 1, 0] := by
    rw [hu, ← surfTan_sum, sph_surfTan]
    simp [uStd, Fin.sum_univ_two]
  have heta : Minkowski.eta u u = c 0 ^ 2 + c 1 ^ 2 := by
    rw [hu', Minkowski.eta_apply]; simp; ring
  have hpos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    exact hc (funext fun i => by fin_cases i <;> simp [h0, h1])
  refine ⟨fun β => ?_, ?_, mul_pos (by linarith) hpos⟩
  · rw [vel_normal_ellE]
    have := no_focal_ellE (ε := 1) (t := t) (by linarith) hc β
    simpa [focalComb, surfJac_ellE hJ] using this
  · have d : ∀ τ, HasDerivAt (fun τ : ℝ => 1 + τ) 1 τ := fun τ => by
      simpa using (hasDerivAt_id τ).const_add 1
    unfold LorentzSpacetimeC2.indexForm
    rw [hY, indexDensity_fsmul _ d, heta, chiForm_ellE]
    simp [uStd, Fin.sum_univ_two]
    ring

/-! ### Anti-control added after the independent review (finding F1; not a C1 target) -/

/-- **Outgoing anti-control for the G10/G11 conclusion** (added after the semantic review, not
registered at C1): on the outgoing sphere **no** admissible broken screen field has negative surface
index — for every `0 ≤ t₁ ≤ b`, every direction `w` and all fields `C¹` along `γ` and orthogonal to
`γ′`, `surfaceIndex ≥ 0` (flat space: `V′ ⊥ γ′` null ⇒ `η(V′,V′) ≥ 0`; `χ(w,w) = |w|² ≥ 0`).  So the
negative-index conclusion of G10/G11 is not automatic. -/
theorem ctlOutgoingNoNegIndex (w : Fin 2 → ℝ) {t₁ b : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ ≤ b)
    {V₁ V₂ : ℝ → E4}
    (hV₁ : C1Along (normalGeo Smink sphS ellOut 0) V₁ (normalDom Smink sphS ellOut 0))
    (hV₂ : C1Along (normalGeo Smink sphS ellOut 0) V₂ (normalDom Smink sphS ellOut 0))
    (hperp : ∀ t ∈ normalDom Smink sphS ellOut 0,
      Smink.gA (normalGeo Smink sphS ellOut 0) V₁ (vel (normalGeo Smink sphS ellOut 0)) t = 0 ∧
      Smink.gA (normalGeo Smink sphS ellOut 0) V₂ (vel (normalGeo Smink sphS ellOut 0)) t = 0) :
    0 ≤ surfaceIndex Smink sphS ellOut 0 w V₁ V₂ t₁ b := by
  rw [ellOut_eq'] at hV₁ hV₂ hperp ⊢
  obtain ⟨hD, -⟩ := normal_ellE 1
  have hL : IsLorentzian Minkowski.eta := by
    have := (Smink.met (0 : E4)).lorentz _ (Smink.met_mem_U (0 : E4))
    rwa [smink_g] at this
  have hk : Minkowski.eta (ellE 1 0) (ellE 1 0) = 0 := by
    rw [ellE_zero, Minkowski.eta_apply]; simp
  have hk0 : ellE 1 0 ≠ 0 := by
    rw [ellE_zero]; intro h; simpa using congrFun h 0
  have key : ∀ V : ℝ → E4,
      C1Along (normalGeo Smink sphS (ellE 1) 0) V (normalDom Smink sphS (ellE 1) 0) →
      (∀ t, Smink.gA (normalGeo Smink sphS (ellE 1) 0) V
        (vel (normalGeo Smink sphS (ellE 1) 0)) t = 0) →
      ∀ t, 0 ≤ Smink.indexDensity (normalGeo Smink sphS (ellE 1) 0) V t := by
    intro V hV hp t
    have hd : ∀ τ, HasDerivAt V (deriv V τ) τ := fun τ => by
      have := hV τ (by rw [hD]; exact mem_univ τ)
      rw [rep_E4] at this
      exact (this.differentiableAt (by norm_num)).hasDerivAt
    rw [indexDensity_smink _ hd]
    have hz : (fun τ => Minkowski.eta (V τ) (ellE 1 0)) = fun _ => 0 := funext fun τ => by
      have := hp τ
      rwa [smink_gA, vel_normal_ellE] at this
    have h2 : HasDerivAt (fun τ => Minkowski.eta (V τ) (ellE 1 0))
        (Minkowski.eta (deriv V t) (ellE 1 0)) t := by
      have h1 := Minkowski.eta.hasFDerivAt.comp_hasDerivAt t (hd t)
      simpa using h1.clm_apply (hasDerivAt_const t (ellE 1 0))
    rw [hz] at h2
    have hperp0 : Minkowski.eta (deriv V t) (ellE 1 0) = 0 := h2.unique (hasDerivAt_const t 0)
    have hw : Minkowski.eta (ellE 1 0) (deriv V t) = 0 := by
      rw [Minkowski.eta_apply] at hperp0 ⊢; linarith
    exact hL.nonneg_of_perp_null hk hk0 hw
  unfold surfaceIndex LorentzSpacetimeC2.indexForm
  have i1 : 0 ≤ ∫ t in (0 : ℝ)..t₁,
      Smink.indexDensity (normalGeo Smink sphS (ellE 1) 0) V₁ t :=
    intervalIntegral.integral_nonneg h0 fun t _ =>
      key V₁ hV₁ (fun τ => (hperp τ (by rw [hD]; exact mem_univ τ)).1) t
  have i2 : 0 ≤ ∫ t in t₁..b, Smink.indexDensity (normalGeo Smink sphS (ellE 1) 0) V₂ t :=
    intervalIntegral.integral_nonneg h1 fun t _ =>
      key V₂ hV₂ (fun τ => (hperp τ (by rw [hD]; exact mem_univ τ)).2) t
  have hχ : 0 ≤ chiForm Smink sphS (ellE 1) 0 w w := by
    rw [chiForm_ellE]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  linarith

end SG34Spec

end SingularityLab.Geometry
