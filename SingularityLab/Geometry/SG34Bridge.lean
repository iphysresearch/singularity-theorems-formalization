import SingularityLab.Geometry.SG34Spec
import SingularityLab.Geometry.SG33Bridge
import SingularityLab.Geometry.C2NullScreen

/-!
# SG-34 main line: the surface focal index core (general `S`)

Closes the three general C1 targets of `SG34Spec` for every actual `C²` space-time
`S : LorentzSpacetimeC2 E X`:

* `surfaceFocalScreen` (G9): the focal combination `Y = Σ c_a J_a` of the actual surface Jacobi
  fields (frozen SG-32 `b0EqChi`: `Y ⊥ γ′`, `D_tY ⊥ γ′`) minus the tangential Jacobi field
  `(β/t₁) t γ′` (frozen `jacobi_add_tangent`) is an actual screen Jacobi field `Y_s` vanishing at `t₁`
  with `Y_s(0) = ∂_wσ`; `D_tY_s(t₁)` is not tangential (otherwise frozen `tangent_jacobi` +
  `IsJacobiAlong.eqOn₂` force `∂_wσ ∈ ℝℓ`, contradicting the spacelike immersion) and has positive
  norm (frozen Lorentz algebra `pos_of_perp_null_not_mem`); integration by parts (frozen
  `hasDerivAt_gA_covDA_jacobi`) gives `I(Y_s; 0, t₁) = −g(D_tY_s(0), Y_s(0)) = −χ(w,w)`.
* `surfaceFocalIndex` (G10): the SG-25 broken construction with a free surface endpoint at `0`
  (actual parallel `P`, `W = conjCorrector P 0 t₁ b`, `ε = conjEps α β′`): the surface index of
  `(Y_s + εW, εW)` is `−2εα + ε²β′` (the boundary term `χ(w,w)` cancels `I(Y_s; 0, t₁)`), negative
  for `ε = conjEps α β′`; `Σ c_a J_a` is the actual variation field of SG-33 `normalVar … w` on a box
  containing `[0, b]` (SG-33 `normalVarRegular` + Jacobi uniqueness).
* `trappedFocalIndexPackage` (G11): the frozen SG-32 `trappedNormalDichotomy` (same frame, same
  maximal domain) with G9/G10 in the focal branch; `b > t₁` in `D` exists since `D` is open.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
  LorentzSpacetimeC2 intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}

/-! ### The focal combination -/

theorem gA_sum_right (γ : ℝ → X) (V : ℝ → E) (c : Fin d → ℝ) (W : Fin d → ℝ → E) (t : ℝ) :
    S.gA γ V (fun τ => ∑ a, c a • W a τ) t = ∑ a, c a * S.gA γ V (W a) t := by
  simp only [LorentzSpacetimeC2.gA, map_sum, map_smul, smul_eq_mul]

/-- The focal combination is an actual Jacobi field on `D` with surface data `(∂_wσ, ∇_wℓ)` and is
a screen field (`Y ⊥ γ′`, `D_tY ⊥ γ′`). -/
theorem focalComb_props (hdim : Module.finrank ℝ E = d + 1 + 1) (h : IsNullNormalSurfaceAt S σ ℓ u₀)
    {u : Fin d → Fin d → ℝ} (hu : IsOrthonormalTangent S σ u₀ u) {J : Fin d → ℝ → E}
    (hJ : IsSurfaceJacobi S σ ℓ u₀ u J) (c : Fin d → ℝ) :
    S.IsJacobiAlong (normalGeo S σ ℓ u₀) (focalComb J c) (normalDom S σ ℓ u₀) ∧
    focalComb J c 0 = surfTan σ u₀ (∑ a, c a • u a) ∧
    S.covDA (normalGeo S σ ℓ u₀) (focalComb J c) 0 = nullWeingarten S σ ℓ u₀ (∑ a, c a • u a) ∧
    ∀ t ∈ normalDom S σ ℓ u₀,
      S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (focalComb J c) t = 0 ∧
      S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
        (S.covDA (normalGeo S σ ℓ u₀) (focalComb J c)) t = 0 := by
  obtain ⟨h0, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨n, e, hF, he0, -⟩ := exists_adaptedFrame S hdim h hu
  obtain ⟨-, -, -, -, hperp, -⟩ := b0EqChi S d hdim σ ℓ u₀ u h hu n e hF he0 J hJ
  obtain ⟨hJc, hDJc⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun a _ => hJ.1 a
  refine ⟨hJc, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · show (∑ a, c a • J a 0) = _
    rw [surfTan_sum]; simp only [hJ.2.1]
  · rw [show focalComb J c = fun τ => ∑ a, c a • J a τ from rfl, hDJc 0 h0, nullWeingarten_sum]
    simp only [hJ.2.2]
  · rw [show focalComb J c = fun τ => ∑ a, c a • J a τ from rfl, gA_sum_right]
    simp [fun a => (hperp a t ht).1]
  · have hcov : S.covDA (normalGeo S σ ℓ u₀) (focalComb J c) =ᶠ[𝓝 t]
        fun τ => ∑ a, c a • S.covDA (normalGeo S σ ℓ u₀) (J a) τ :=
      Filter.mem_of_superset (hγ.1.mem_nhds ht) fun τ hτ => hDJc τ hτ
    have : S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
        (S.covDA (normalGeo S σ ℓ u₀) (focalComb J c)) t =
        S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
          (fun τ => ∑ a, c a • S.covDA (normalGeo S σ ℓ u₀) (J a) τ) t := by
      simp only [LorentzSpacetimeC2.gA, hcov.self_of_nhds]
    rw [this, gA_sum_right]
    simp [fun a => (hperp a t ht).2]

/-- The screen focal field written in the form of frozen `jacobi_add_tangent`. -/
theorem screenFocal_eq (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) :
    screenFocal S σ ℓ u₀ J c β t₁ = fun τ => focalComb J c τ +
      ((-β / t₁) * (τ - 0)) • vel (normalGeo S σ ℓ u₀) τ := by
  funext τ; simp only [screenFocal, sub_zero]

/-! ### G9 -/

/-- **G9.** -/
theorem surfaceFocalScreen : SurfaceFocalScreen S := by
  intro d hdim σ ℓ u₀ u h hu J hJ c t₁ β hc ht₁ ht₁pos hfoc
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  set w : Fin d → ℝ := ∑ a, c a • u a with hw
  set μ : ℝ := -β / t₁ with hμ
  obtain ⟨hYJ, hY0, hDY0, hYperp⟩ := focalComb_props S hdim h hu hJ c
  obtain ⟨hYsJ, hDYs⟩ := jacobi_add_tangent S hγ hYJ μ
  rw [← screenFocal_eq] at hYsJ hDYs
  set Ys := screenFocal S σ ℓ u₀ J c β t₁ with hYs
  have ht₁0 : t₁ ≠ 0 := ht₁pos.ne'
  have hnull : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0 := fun t ht => normalGeo_null S h ht
  have hsymm : ∀ t (x y : E), (S.met ((normalGeo S σ ℓ u₀) t)).g (chartAt E ((normalGeo S σ ℓ u₀) t) ((normalGeo S σ ℓ u₀) t)) x y =
      (S.met ((normalGeo S σ ℓ u₀) t)).g (chartAt E ((normalGeo S σ ℓ u₀) t) ((normalGeo S σ ℓ u₀) t)) y x := fun t x y =>
    (S.met ((normalGeo S σ ℓ u₀) t)).symm (S.met_mem_U ((normalGeo S σ ℓ u₀) t)) x y
  -- values
  have hYs0 : Ys 0 = surfTan σ u₀ w := by
    simp only [hYs, screenFocal, mul_zero, zero_smul, add_zero]; exact hY0
  have hYst₁ : Ys t₁ = 0 := by
    simp only [hYs, screenFocal]
    rw [hfoc, ← add_smul]
    have : β + -β / t₁ * t₁ = 0 := by field_simp; ring
    rw [this, zero_smul]
  -- screen
  have hperp : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) Ys (vel (normalGeo S σ ℓ u₀)) t = 0 ∧ S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) (vel (normalGeo S σ ℓ u₀)) t = 0 := by
    intro t ht
    have h1 := (hYperp t ht).1
    have h2 := (hYperp t ht).2
    have hn := hnull t ht
    simp only [LorentzSpacetimeC2.gA] at h1 h2 hn ⊢
    refine ⟨?_, ?_⟩
    · simp only [hYs, screenFocal, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, hn, mul_zero, add_zero]
      rw [hsymm]; exact h1
    · rw [hDYs t ht, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hn,
        mul_zero, add_zero, hsymm]
      exact h2
  -- non-tangential `D_t` at `t₁`
  have hw0 : w ≠ 0 := by
    intro hw0
    apply surfTan_comb_ne S hu hc
    show surfTan (E := E) σ u₀ w = 0
    rw [hw0]; simp [surfTan]
  have hspan : ∀ μ' : ℝ, S.covDA (normalGeo S σ ℓ u₀) Ys t₁ ≠ μ' • vel (normalGeo S σ ℓ u₀) t₁ := by
    intro μ' hμ'
    obtain ⟨hTJ, hTcov⟩ := S.tangent_jacobi hγ μ' t₁
    have hsub := IsJacobiAlong.eqOn₂ S hγ hγ.1 hγ.2.1 subset_rfl hYsJ hTJ ht₁
      (by rw [hYst₁, sub_self, mul_zero, zero_smul]) (by rw [hμ', hTcov t₁ ht₁])
    have heq := (hsub h0).1
    rw [hYs0, hv0] at heq
    have hpos := h.2.2.2.1 w hw0
    rw [heq] at hpos
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, gBase_ell_ell S h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  -- positive norm
  have hne : vel (E := E) (normalGeo S σ ℓ u₀) t₁ ≠ 0 := by
    intro hz
    have hvpar : S.IsParallelAlong (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (normalDom S σ ℓ u₀) := fun t ht => hγ.parallel_vel S t ht
    have hzp : S.IsParallelAlong (normalGeo S σ ℓ u₀) (fun _ => (0 : E)) (normalDom S σ ℓ u₀) := fun r hr =>
      ⟨(c1Along_zero_field (γ := normalGeo S σ ℓ u₀) (I := normalDom S σ ℓ u₀)).alongDiffAt hr, S.covDA_zero_field⟩
    have := IsParallelAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hvpar hzp ht₁ hz h0
    rw [hv0] at this
    exact h.2.2.2.2.2 this
  have hα : 0 < S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) (S.covDA (normalGeo S σ ℓ u₀) Ys) t₁ := by
    have hk : (S.met ((normalGeo S σ ℓ u₀) t₁)).g (chartAt E ((normalGeo S σ ℓ u₀) t₁) ((normalGeo S σ ℓ u₀) t₁)) (vel (normalGeo S σ ℓ u₀) t₁) (vel (normalGeo S σ ℓ u₀) t₁) = 0 :=
      hnull t₁ ht₁
    have hkw : (S.met ((normalGeo S σ ℓ u₀) t₁)).g (chartAt E ((normalGeo S σ ℓ u₀) t₁) ((normalGeo S σ ℓ u₀) t₁)) (vel (normalGeo S σ ℓ u₀) t₁) (S.covDA (normalGeo S σ ℓ u₀) Ys t₁) = 0 := by
      have := (hperp t₁ ht₁).2
      simp only [LorentzSpacetimeC2.gA] at this
      rw [hsymm]; exact this
    exact ((S.met ((normalGeo S σ ℓ u₀) t₁)).lorentz _ (S.met_mem_U ((normalGeo S σ ℓ u₀) t₁))).pos_of_perp_null_not_mem hk hne hkw hspan
  -- zero surface index
  have hIcc : Icc 0 t₁ ⊆ (normalDom S σ ℓ u₀) := hγ.2.1.Icc_subset h0 ht₁
  have hYsC := S.c1Along_of_jacobi hγ hYsJ
  have hI : S.indexForm (normalGeo S σ ℓ u₀) Ys 0 t₁ = -chiForm S σ ℓ u₀ w w := by
    have hu1 : uIcc 0 t₁ = Icc 0 t₁ := uIcc_of_le ht₁pos.le
    have hd : ∀ x ∈ uIcc 0 t₁, HasDerivAt (S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys) (S.indexDensity (normalGeo S σ ℓ u₀) Ys x) x :=
      fun x hx => by
        have hxI := hIcc (by rwa [hu1] at hx)
        exact S.hasDerivAt_gA_covDA_jacobi hγ hxI (hYsJ x hxI) (hYsC.alongDiffAt hxI)
    show (∫ t in (0 : ℝ)..t₁, S.indexDensity (normalGeo S σ ℓ u₀) Ys t) = _
    rw [integral_eq_sub_of_hasDerivAt hd (S.indexDensity_intervalIntegrable hγ hYsC ht₁pos hIcc)]
    have e1 : S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys t₁ = 0 := by
      simp only [LorentzSpacetimeC2.gA, hYst₁, map_zero]
    have e0 : S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys 0 = chiForm S σ ℓ u₀ w w := by
      rw [gA_zero S, hDYs 0 h0, hYs0, hDY0, hv0]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [gBase_ell_tan S h, mul_zero, add_zero, gBase_symm]
      rfl
    rw [e1, e0, zero_sub]
  refine ⟨hYsJ, hYs0, hYst₁, hperp, hspan, hα, ?_⟩
  rw [hI, neg_add_cancel]

/-! ### G10 -/

/-- **G10.** -/
theorem surfaceFocalIndex : SurfaceFocalIndex S := by
  intro d hdim σ ℓ u₀ u h hu J hJ c t₁ β b hc ht₁ ht₁pos hfoc hb h1b
  obtain ⟨h0, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  set w : Fin d → ℝ := ∑ a, c a • u a with hw
  obtain ⟨hYsJ, hYs0, hYst₁, hperp, -, hαpos, hzero⟩ :=
    surfaceFocalScreen S d hdim σ ℓ u₀ u h hu J hJ c t₁ β hc ht₁ ht₁pos hfoc
  set Ys := screenFocal S σ ℓ u₀ J c β t₁ with hYs
  set α := S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) (S.covDA (normalGeo S σ ℓ u₀) Ys) t₁ with hα_def
  obtain ⟨P, hP, hPt⟩ := S.exists_parallelAlong hγ ht₁ (-S.covDA (normalGeo S σ ℓ u₀) Ys t₁)
  set W := conjCorrector P 0 t₁ b with hW_def
  have hIcc : Icc 0 b ⊆ (normalDom S σ ℓ u₀) := hγ.2.1.Icc_subset h0 hb
  have hYsC := S.c1Along_of_jacobi hγ hYsJ
  have hPC := S.c1Along_of_parallel hγ hP
  have hWC : C1Along (normalGeo S σ ℓ u₀) W (normalDom S σ ℓ u₀) := c1Along_fsmul (contDiff_conjBump 0 t₁ b) hPC
  have hv := hγ.parallel_vel S
  have hPv : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) P (vel (normalGeo S σ ℓ u₀)) t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ hP hv ht ht₁]
    show (S.met ((normalGeo S σ ℓ u₀) t₁)).g _ (P t₁) (vel (normalGeo S σ ℓ u₀) t₁) = 0
    rw [hPt, map_neg, _root_.neg_apply]
    have := (hperp t₁ ht₁).2
    simp only [LorentzSpacetimeC2.gA] at this
    rw [this, neg_zero]
  have horthW : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) W (vel (normalGeo S σ ℓ u₀)) t = 0 := fun t ht => by
    show (S.met ((normalGeo S σ ℓ u₀) t)).g _ (conjBump 0 t₁ b t • P t) (vel (normalGeo S σ ℓ u₀) t) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    have := hPv t ht
    simp only [LorentzSpacetimeC2.gA] at this
    rw [this, mul_zero]
  have hden : (t₁ - 0) * (b - t₁) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hW0 : W 0 = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hWb : W b = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hW1 : W t₁ = P t₁ := by
    simp only [hW_def, conjCorrector, conjBump, div_self hden, one_smul]
  have hsub1 : Icc 0 t₁ ⊆ (normalDom S σ ℓ u₀) := fun t ht => hIcc ⟨ht.1, ht.2.trans h1b.le⟩
  have hsub2 : Icc t₁ b ⊆ (normalDom S σ ℓ u₀) := fun t ht => hIcc ⟨ht₁pos.le.trans ht.1, ht.2⟩
  have hu1 : uIcc 0 t₁ = Icc 0 t₁ := uIcc_of_le ht₁pos.le
  have hIYs : S.indexForm (normalGeo S σ ℓ u₀) Ys 0 t₁ = -chiForm S σ ℓ u₀ w w := by linarith
  have hB : S.indexBilin (normalGeo S σ ℓ u₀) Ys W 0 t₁ = -α := by
    have hd : ∀ x ∈ uIcc 0 t₁, HasDerivAt (S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) W) (S.bilinDensity (normalGeo S σ ℓ u₀) Ys W x) x :=
      fun x hx => by
        have hxI := hsub1 (by rwa [hu1] at hx)
        exact S.hasDerivAt_gA_covDA_jacobi hγ hxI (hYsJ x hxI) (hWC.alongDiffAt hxI)
    show (∫ t in (0 : ℝ)..t₁, S.bilinDensity (normalGeo S σ ℓ u₀) Ys W t) = -α
    rw [integral_eq_sub_of_hasDerivAt hd
      (S.bilinDensity_intervalIntegrable hγ hYsC hWC ht₁pos hsub1)]
    simp only [LorentzSpacetimeC2.gA, hW0, hW1, hPt, map_zero, sub_zero, map_neg, hα_def]
  have hqY := S.indexDensity_intervalIntegrable hγ hYsC ht₁pos hsub1
  have hqW := S.indexDensity_intervalIntegrable hγ hWC ht₁pos hsub1
  have hbYW := S.bilinDensity_intervalIntegrable hγ hYsC hWC ht₁pos hsub1
  have hquad : ∀ ε : ℝ, surfaceIndex S σ ℓ u₀ w (fun t => Ys t + ε • W t) (fun t => ε • W t) t₁ b =
      -2 * ε * α + ε ^ 2 * (S.indexForm (normalGeo S σ ℓ u₀) W 0 t₁ + S.indexForm (normalGeo S σ ℓ u₀) W t₁ b) := by
    intro ε
    have e1 : S.indexForm (normalGeo S σ ℓ u₀) (fun t => Ys t + ε • W t) 0 t₁ =
        S.indexForm (normalGeo S σ ℓ u₀) Ys 0 t₁ + 2 * ε * S.indexBilin (normalGeo S σ ℓ u₀) Ys W 0 t₁ +
          ε ^ 2 * S.indexForm (normalGeo S σ ℓ u₀) W 0 t₁ := by
      show (∫ t in (0 : ℝ)..t₁, S.indexDensity (normalGeo S σ ℓ u₀) (fun t => Ys t + ε • W t) t) =
        (∫ t in (0 : ℝ)..t₁, S.indexDensity (normalGeo S σ ℓ u₀) Ys t) +
          2 * ε * (∫ t in (0 : ℝ)..t₁, S.bilinDensity (normalGeo S σ ℓ u₀) Ys W t) +
          ε ^ 2 * (∫ t in (0 : ℝ)..t₁, S.indexDensity (normalGeo S σ ℓ u₀) W t)
      rw [integral_congr (g := fun t => S.indexDensity (normalGeo S σ ℓ u₀) Ys t + 2 * ε * S.bilinDensity (normalGeo S σ ℓ u₀) Ys W t +
        ε ^ 2 * S.indexDensity (normalGeo S σ ℓ u₀) W t) fun t ht => by
          have htI := hsub1 (by rwa [hu1] at ht)
          exact S.indexDensity_add_smul (hYsC.alongDiffAt htI) (hWC.alongDiffAt htI) ε]
      rw [integral_add (hqY.add (hbYW.const_mul (2 * ε))) (hqW.const_mul (ε ^ 2)),
        integral_add hqY (hbYW.const_mul (2 * ε)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have e2 : S.indexForm (normalGeo S σ ℓ u₀) (fun t => ε • W t) t₁ b = ε ^ 2 * S.indexForm (normalGeo S σ ℓ u₀) W t₁ b := by
      show (∫ t in t₁..b, S.indexDensity (normalGeo S σ ℓ u₀) (fun t => ε • W t) t) =
        ε ^ 2 * (∫ t in t₁..b, S.indexDensity (normalGeo S σ ℓ u₀) W t)
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t ht => ?_
      have htI := hsub2 (by rwa [uIcc_of_le h1b.le] at ht)
      exact S.indexDensity_smul (hWC.alongDiffAt htI) ε
    unfold surfaceIndex
    rw [e1, e2, hIYs, hB]
    ring
  set β' := S.indexForm (normalGeo S σ ℓ u₀) W 0 t₁ + S.indexForm (normalGeo S σ ℓ u₀) W t₁ b with hβ_def
  have hεpos : 0 < conjEps α β' := div_pos hαpos (by positivity)
  -- the SG-33 actual variation carries the focal combination on a box containing `[0, b]`
  obtain ⟨hYJ, hY0, hDY0, -⟩ := focalComb_props S hdim h hu hJ c
  obtain ⟨L, R, δ, hR, hbox⟩ := normalVarRegular S d σ ℓ u₀ h b (ht₁pos.le.trans h1b.le) hIcc w
  have heq := hbox.2.2.2.2.2.2.2.2.2 (focalComb J c) hYJ hY0 hDY0
  refine ⟨P, hP, hPt, hYsC, hWC, horthW, hW0, hWb, hW1, hεpos, fun ε => ⟨?_, ?_, hquad ε,
    fun hε => ?_, L, R, δ, hR, hbox, fun t ht => (heq ht).symm⟩⟩
  · show Ys 0 + ε • W 0 = _
    rw [hYs0, hW0, smul_zero, add_zero]
  · show Ys t₁ + ε • W t₁ = ε • W t₁
    rw [hYst₁, zero_add]
  · rw [hquad ε, hε]
    have hden' : 0 < |β'| + 1 := by positivity
    have hb' : β' ≤ |β'| := le_abs_self β'
    have h1 : conjEps α β' * |β'| < α := by
      have hkey : conjEps α β' * (|β'| + 1) = α := div_mul_cancel₀ α hden'.ne'
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg (conjEps α β'))]

/-! ### G11 -/

/-- **G11.** -/
theorem trappedFocalIndexPackage : TrappedFocalIndexPackage S := by
  intro d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  obtain ⟨h0, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨n, e, hF, he0, hdich⟩ := trappedNormalDichotomy S d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  refine ⟨n, e, hF, he0, ?_⟩
  rcases hdich with ⟨t₁, ht₁D, ht₁pos, ht₁le, hIcc, hfoc, c, hc, β, hβ⟩ | hinc
  · left
    have hfoc' : focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ := hβ
    obtain ⟨-, -, -, -, -, -, hzero⟩ :=
      surfaceFocalScreen S d hdim σ ℓ u₀ u h hu J hJ c t₁ β hc ht₁D ht₁pos hfoc'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hγ.1 t₁ ht₁D
    have hbD : t₁ + r / 2 ∈ normalDom S σ ℓ u₀ := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (by linarith : (0 : ℝ) < r / 2)]
      linarith
    refine ⟨t₁, ht₁D, ht₁pos, ht₁le, hIcc, hfoc, c, hc, β, hfoc', hzero,
      ⟨t₁ + r / 2, hbD, by linarith⟩, fun b hb h1b => ?_⟩
    obtain ⟨P, -, -, hYsC, hWC, horthW, -, hWb, -, -, hall⟩ :=
      surfaceFocalIndex S d hdim σ ℓ u₀ u h hu J hJ c t₁ β b hc ht₁D ht₁pos hfoc' hb h1b
    obtain ⟨-, -, -, hperp, -⟩ :=
      surfaceFocalScreen S d hdim σ ℓ u₀ u h hu J hJ c t₁ β hc ht₁D ht₁pos hfoc'
    set ε₀ := conjEps
      (S.gA (normalGeo S σ ℓ u₀)
        (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
        (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁)
      (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
        S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) with hε₀
    obtain ⟨hV0, hV1, -, hneg, -⟩ := hall ε₀
    refine ⟨fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε₀ • conjCorrector P 0 t₁ b t,
      fun t => ε₀ • conjCorrector P 0 t₁ b t, c1Along_add_smul hYsC hWC ε₀, c1Along_smul hWC ε₀,
      fun t ht => ⟨?_, ?_⟩, hV0, hV1, by simp only [hWb, smul_zero], hneg rfl⟩
    · have h1 := (hperp t ht).1
      have h2 := horthW t ht
      simp only [LorentzSpacetimeC2.gA] at h1 h2 ⊢
      rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h1, h2, smul_zero, add_zero]
    · have h2 := horthW t ht
      simp only [LorentzSpacetimeC2.gA] at h2 ⊢
      rw [map_smul, _root_.smul_apply, h2, smul_zero]
  · right
    exact hinc

/-- **SG-34 main root.** -/
theorem sg34MainRoot : SG34MainRoot S :=
  ⟨surfaceFocalScreen S, surfaceFocalIndex S, trappedFocalIndexPackage S⟩

end SG34Spec

end SingularityLab.Geometry
