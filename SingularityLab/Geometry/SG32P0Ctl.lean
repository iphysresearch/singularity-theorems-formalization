import SingularityLab.Geometry.SG32P0Spec
import SingularityLab.Geometry.SG31Ctl

/-!
# SG-32 P0 proofs: consumer control and positive genericity witnesses on `Spw`

Closes the twelve C1-P0 targets of `SG32P0Spec` on the frozen actual plane wave `Spw` (`q ≡ 2`).

* On the axes (`x = y = 0`) the metric is `−2 du dv + dx² + dy²` (`gA_axis`), `Γ = 0`, so `D_t` is
  the ordinary derivative for every field (`covDA_gamN`, `covDA_gamT`), and
  `R(U, γ')γ' = U_x ∂_x + U_y ∂_y` on both axes (`riemA_gamN`, `riemA_gamT_axis`).
* Null axis: `(γ', ∂_v, ∂_x, ∂_y)` is an actual parallel null frame; `sin t ∂_x`, `sin t ∂_y` are
  actual Jacobi fields; `A = sin t • 1`, `P = cos t • 1`, `θ = 2 cot t`, so `θ(3π/4) = −2` and the
  frozen consumer `c2ActualFocusingConsumer` is **applied** to these data; its bounded-domain
  alternative is impossible on `D = ℝ`, so its conjugate-point alternative holds with bound
  `3π/4 + 1`.  The conjugate point `π` is a **separate** witness (`pw_conjN`, `det A(π) = 0`).
* Genericity: through the frozen `genericTidalIff` (screen tidal matrix `1` on `gamN`,
  `diag(0,1,1)` on `gamT`).
* The premise bundles feed the frozen roots (`m1_fires`, `m2_fires`, `m4_fires`,
  `consumer_fires`), and they hold jointly in `Spw` on `gamT` / `gamN`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32P0Spec

open Set MatrixODE SG31Spec PlaneWave
open Minkowski (E4 ev)

/-! ### The premise bundles feed the frozen SG-31 roots -/

section Fires

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem m1_fires (S : LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} (h : M1Premises S d γ) :
    M1Conclusion S γ :=
  S.c2ActualTimelikeFocusing d h.1 γ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem m2_fires (S : LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} (h : M2Premises S d γ) :
    M2Conclusion S γ :=
  S.c2ActualNullFocusing d h.1 γ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem m4_fires (S : LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} (h : M4Premises S d γ) :
    M4Conclusion S γ :=
  S.completeFocusNoMax d h.1 γ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem consumer_fires (S : LorentzSpacetimeC2 E X) {d : ℕ} {G : ℝ → X} {D : Set ℝ}
    {t₁ θ₁ : ℝ} (h : ConsumerPremises S d G D t₁ θ₁) :
    ConsumerFirstAlt S G D t₁ (t₁ + d / (-θ₁)) ∨ ∀ t ∈ D, t < t₁ + d / (-θ₁) :=
  S.c2ActualFocusingConsumer d h.1 h.2.1 G D t₁ θ₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2

end Fires

/-! ### Calculus on the two axes of `Spw` -/

/-- On the axes (`x = y = 0`) the metric pairing is `−(V⁰W¹ + V¹W⁰) + V²W² + V³W³`. -/
theorem gA_axis {G : ℝ → E4} {t : ℝ} (h2 : G t 2 = 0) (h3 : G t 3 = 0) (V W : ℝ → E4) :
    SG23Spec.Spw.gA G V W t =
      -(V t 0 * W t 1) - V t 1 * W t 0 + V t 2 * W t 2 + V t 3 * W t 3 := by
  rw [gA_pw, g_apply]
  simp only [PlaneWave.H, h2, h3]
  ring

/-- On the timelike axis the actual covariant derivative is the ordinary derivative. -/
theorem covDA_gamT {F : ℝ → E4} {F' : E4} {t : ℝ} (hF : HasDerivAt F F' t) :
    SG23Spec.Spw.covDA gamT F t = F' := by
  have h1 : (fun s => chartAt E4 (gamT t) (gamT s)) = gamT := funext fun s => chartAt_apply _ _
  unfold LorentzSpacetimeC2.covDA
  rw [h1, rep_pwT gamT F t]
  show deriv F t + (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (gamT t)
    (deriv gamT t) (F t) = _
  rw [Γ_axis contDiff_const (gamT_two t) (gamT_three t), hF.deriv]
  simp

theorem alongDiffAt_gamT {F : ℝ → E4} {t : ℝ} (hF : DifferentiableAt ℝ F t) :
    AlongDiffAt gamT F t := by
  unfold AlongDiffAt
  rw [rep_pwT gamT _ t]
  exact hF

/-- `R(U, vT) vT = U² ∂_x + U³ ∂_y` along the timelike axis. -/
theorem riemA_gamT_axis (U : ℝ → E4) (t : ℝ) :
    SG23Spec.Spw.riemA gamT U (vel gamT) (vel gamT) t = (U t 2) • ev 2 + (U t 3) • ev 3 := by
  show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).riem (chartAt E4 (gamT t) (gamT t))
    (U t) (vel gamT t) (vel gamT t) = _
  rw [chartAt_apply, vel_gamT, riem_eq contDiff_const]
  ext k
  fin_cases k <;> simp [Rf, vT, ev]

/-- A constant field is parallel along the null axis. -/
theorem parallel_const_gamN (v : E4) :
    SG23Spec.Spw.IsParallelAlong gamN (fun _ => v) univ := fun t _ =>
  ⟨alongDiffAt_gamN (differentiableAt_const v), covDA_gamN (hasDerivAt_const t v)⟩

/-- A constant field is parallel along the timelike axis. -/
theorem parallel_const_gamT (v : E4) :
    SG23Spec.Spw.IsParallelAlong gamT (fun _ => v) univ := fun t _ =>
  ⟨alongDiffAt_gamT (differentiableAt_const v), covDA_gamT (hasDerivAt_const t v)⟩

/-! ### P0-1, P0-2: the explicit null frame and the point-source tensor -/

theorem ePW_apply (i : Fin 2) (t : ℝ) : ePW i t = ![ev 2, ev 3] i := rfl

/-- P0-1. -/
theorem p0NullFrame : P0NullFrame where
  geod := gamN_geo_pw
  parallel_l := parallel_const_gamN (ev 1)
  parallel i := parallel_const_gamN (![ev 2, ev 3] i)
  null t _ := gamN_nullC2 t
  null_l t _ := by
    rw [gA_axis (gamN_two t) (gamN_three t)]
    simp [lPW, ev]
  cross t _ := by
    rw [gA_axis (gamN_two t) (gamN_three t), vel_gamN_ev]
    simp [lPW, ev]
  perp_k t _ i := by
    rw [gA_axis (gamN_two t) (gamN_three t), vel_gamN_ev]
    fin_cases i <;> simp [ePW, ev]
  perp_l t _ i := by
    rw [gA_axis (gamN_two t) (gamN_three t)]
    fin_cases i <;> simp [ePW, lPW, ev]
  orthonormal t _ i j := by
    rw [gA_axis (gamN_two t) (gamN_three t)]
    fin_cases i <;> fin_cases j <;> simp [ePW, ev]

theorem hasDerivAt_jPS (j : Fin 2) (t : ℝ) :
    HasDerivAt (jPS j) (Real.cos t • ePW j t) t :=
  (Real.hasDerivAt_sin t).smul_const (![ev 2, ev 3] j)

theorem covDA_jPS (j : Fin 2) (t : ℝ) :
    SG23Spec.Spw.covDA gamN (jPS j) t = Real.cos t • ePW j t :=
  covDA_gamN (hasDerivAt_jPS j t)

theorem covDA_covDA_jPS (j : Fin 2) (t : ℝ) :
    SG23Spec.Spw.covDA gamN (SG23Spec.Spw.covDA gamN (jPS j)) t = -(Real.sin t • ePW j t) := by
  have hcov : SG23Spec.Spw.covDA gamN (jPS j) = fun r => Real.cos r • ![ev 2, ev 3] j :=
    funext fun r => covDA_jPS j r
  rw [hcov, covDA_gamN ((Real.hasDerivAt_cos t).smul_const (![ev 2, ev 3] j))]
  rw [ePW_apply, neg_smul]

theorem jPS_jacobi (j : Fin 2) : SG23Spec.Spw.IsJacobiAlong gamN (jPS j) univ := by
  intro t _
  have hcov : SG23Spec.Spw.covDA gamN (jPS j) = fun r => Real.cos r • ![ev 2, ev 3] j :=
    funext fun r => covDA_jPS j r
  refine ⟨⟨alongDiffAt_gamN (hasDerivAt_jPS j t).differentiableAt, ?_⟩, ?_⟩
  · rw [hcov]; exact alongDiffAt_gamN (Real.differentiableAt_cos.smul_const _)
  · rw [covDA_covDA_jPS, riemA_gamN]
    fin_cases j <;> simp [jPS, ePW, ev]

theorem jacobiMatA_jPS (t : ℝ) :
    SG23Spec.Spw.jacobiMatA gamN ePW jPS t = Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [LorentzSpacetimeC2.jacobiMatA]
  rw [gA_axis (gamN_two t) (gamN_three t)]
  fin_cases i <;> fin_cases j <;> simp [jPS, ePW, ev]

theorem jacobiMatAP_jPS (t : ℝ) :
    SG23Spec.Spw.jacobiMatA' gamN ePW jPS t = Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [LorentzSpacetimeC2.jacobiMatA']
  rw [gA_axis (gamN_two t) (gamN_three t)]
  simp only [covDA_jPS]
  fin_cases i <;> fin_cases j <;> simp [ePW, ev]

/-- P0-2. -/
theorem p0PointSource : P0PointSource :=
  ⟨jPS_jacobi, fun j => by simp [jPS], fun j => by rw [covDA_jPS, Real.cos_zero, one_smul],
    fun t => ⟨jacobiMatA_jPS t, jacobiMatAP_jPS t⟩⟩

/-! ### Scalar point-source tensors: determinant and expansion -/

theorem det_scalar (s : ℝ) : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = s ^ 2 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

theorem theta_scalar {s c : ℝ} (hs : s ≠ 0) :
    theta (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (c • 1) = 2 * (c / s) := by
  have hinv : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = s⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hs, one_smul]
  rw [theta, expTensor, hinv, smul_mul_smul_comm, one_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

theorem sqrt_two_div_two_ne : √2 / 2 ≠ 0 := by positivity

/-! ### P0-3 … P0-6: reconverging data, the consumer, and the separate `π` witness -/

theorem theta_three_pi_div_four :
    theta (SG23Spec.Spw.jacobiMatA gamN ePW jPS (3 * Real.pi / 4))
      (SG23Spec.Spw.jacobiMatA' gamN ePW jPS (3 * Real.pi / 4)) = -2 := by
  rw [jacobiMatA_jPS, jacobiMatAP_jPS, sin_three_pi_div_four, cos_three_pi_div_four,
    theta_scalar sqrt_two_div_two_ne, neg_div, div_self sqrt_two_div_two_ne]
  ring

theorem det_three_pi_div_four :
    (SG23Spec.Spw.jacobiMatA gamN ePW jPS (3 * Real.pi / 4)).det ≠ 0 := by
  rw [jacobiMatA_jPS, det_scalar, sin_three_pi_div_four]
  exact pow_ne_zero 2 sqrt_two_div_two_ne

theorem reconverging_gamN :
    C2ReconvergingAt SG23Spec.Spw 2 gamN univ (3 * Real.pi / 4) (-2) :=
  ⟨lPW, ePW, jPS, p0NullFrame, jPS_jacobi, fun j => by simp [jPS],
    fun j => by rw [covDA_jPS, Real.cos_zero, one_smul], mem_univ _,
    by positivity, det_three_pi_div_four, theta_three_pi_div_four, by norm_num⟩

/-- P0-3. -/
theorem p0ReconvergingAt : P0ReconvergingAt :=
  ⟨⟨det_three_pi_div_four, theta_three_pi_div_four⟩, reconverging_gamN⟩

/-- P0-4. -/
theorem p0ConsumerPremises : P0ConsumerPremises :=
  ⟨by simp, by norm_num, ctl_maximal_gamN, mem_univ _, gamN_nullC2 0, reconverging_gamN,
    fun t _ _ => by rw [ctl_ricA_gamN t]; norm_num⟩

/-- P0-5: the frozen consumer **applied** to the P0-4 data. -/
theorem p0ConsumerOutcome : P0ConsumerOutcome := by
  have hb : (3 * Real.pi / 4 + ((2 : ℕ) : ℝ) / (-(-2 : ℝ))) = 3 * Real.pi / 4 + 1 := by norm_num
  have h := consumer_fires SG23Spec.Spw p0ConsumerPremises
  rw [hb] at h
  refine ⟨fun hall => lt_irrefl _ (hall (3 * Real.pi / 4 + 1) (mem_univ _)), ?_⟩
  rcases h with h | h
  · exact h
  · exact absurd (h (3 * Real.pi / 4 + 1) (mem_univ _)) (lt_irrefl _)

/-- P0-6: the separate `π` witness. -/
theorem p0PiWitness : P0PiWitness := by
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_le_four], pw_conjN, ?_, ?_, ?_⟩
  · rw [jacobiMatA_jPS, det_scalar, Real.sin_pi]; norm_num
  · intro t ht
    rw [jacobiMatA_jPS, det_scalar]
    exact pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  · intro c hc hcc C hC _ hLM
    exact SG23Spec.Spw.maximalCausalNoInteriorConjugate C hC gamN univ 0 c gamN_geo_pw
      (subset_univ _) hcc hLM (t₀ := 0) (t₁ := Real.pi) le_rfl Real.pi_pos hc pw_conjN

/-! ### P0-7 … P0-9: positive genericity through the frozen `genericTidalIff` -/

theorem tidalA_gamN (t : ℝ) : SG23Spec.Spw.tidalA gamN ePW t = 1 := by
  ext i j
  simp only [LorentzSpacetimeC2.tidalA]
  rw [gA_axis (gamN_two t) (gamN_three t)]
  simp only [riemA_gamN]
  fin_cases i <;> fin_cases j <;> simp [ePW, ev]

theorem generic_gamN (t : ℝ) : IsGenericAtC2 SG23Spec.Spw (gamN t) (vel gamN t) :=
  ((LorentzSpacetimeC2.genericTidalIff SG23Spec.Spw).2 2 (by simp) gamN univ lPW ePW t
    p0NullFrame (mem_univ t)).2 (by rw [tidalA_gamN]; exact one_ne_zero)

/-- P0-7. -/
theorem p0GenericNull : P0GenericNull := ⟨tidalA_gamN, generic_gamN⟩

/-- P0-8. -/
theorem p0TimelikeFrame : P0TimelikeFrame where
  geod := gamT_geo_pw
  parallel i := parallel_const_gamT (![wT, ev 2, ev 3] i)
  unit t _ := pw_unit t
  perp t _ i := by
    rw [gA_axis (gamT_two t) (gamT_three t), vel_gamT]
    fin_cases i
    all_goals simp [eTPW, wT, vT, ev]
    all_goals norm_num
  orthonormal t _ i j := by
    rw [gA_axis (gamT_two t) (gamT_three t)]
    fin_cases i <;> fin_cases j
    all_goals simp [eTPW, wT, ev]
    all_goals norm_num

theorem tidalA_gamT (t : ℝ) :
    SG23Spec.Spw.tidalA gamT eTPW t = Matrix.diagonal ![0, 1, 1] := by
  ext i j
  simp only [LorentzSpacetimeC2.tidalA]
  rw [gA_axis (gamT_two t) (gamT_three t)]
  simp only [riemA_gamT_axis]
  fin_cases i <;> fin_cases j <;> simp [eTPW, wT, ev]

theorem diag011_ne : (Matrix.diagonal ![0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this

theorem generic_gamT (t : ℝ) : IsGenericAtC2 SG23Spec.Spw (gamT t) (vel gamT t) :=
  ((LorentzSpacetimeC2.genericTidalIff SG23Spec.Spw).1 3 (by simp) gamT univ eTPW t
    p0TimelikeFrame (mem_univ t)).2 (by rw [tidalA_gamT]; exact diag011_ne)

/-- P0-9. -/
theorem p0GenericTimelike : P0GenericTimelike := ⟨tidalA_gamT, generic_gamT⟩

/-! ### P0-10, P0-11: joint premises and the roots firing -/

theorem vT_ne : (vT : E4) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [vT] at this

theorem plateau_gamT : PlateauAverageNonneg (SG23Spec.Spw.ricA gamT) :=
  plateauAverageNonneg_of_nonneg fun t => by rw [ctl_ricA_gamT t]; norm_num

theorem plateau_gamN : PlateauAverageNonneg (SG23Spec.Spw.ricA gamN) :=
  plateauAverageNonneg_of_nonneg fun t => by rw [ctl_ricA_gamN t]; norm_num

theorem m1Premises_gamT : M1Premises SG23Spec.Spw 3 gamT :=
  ⟨by simp, gamT_geo_pw, fun t => by rw [pw_unit]; norm_num, plateau_gamT, ⟨0, generic_gamT 0⟩⟩

theorem m2Premises_gamN : M2Premises SG23Spec.Spw 2 gamN :=
  ⟨by simp, gamN_geo_pw, ctl_gA_gamN, ⟨0, ctl_vel_gamN_ne 0⟩, plateau_gamN, ⟨0, generic_gamN 0⟩⟩

theorem m4Premises_gamT : M4Premises SG23Spec.Spw 2 gamT :=
  ⟨by simp, gamT_geo_pw, fun t => by rw [pw_unit]; norm_num,
    ⟨0, by rw [vel_gamT]; exact vT_ne⟩, plateau_gamT, ⟨0, generic_gamT 0⟩⟩

theorem m4Premises_gamN : M4Premises SG23Spec.Spw 2 gamN :=
  ⟨by simp, gamN_geo_pw, fun t => (ctl_gA_gamN t).le, ⟨0, ctl_vel_gamN_ne 0⟩, plateau_gamN,
    ⟨0, generic_gamN 0⟩⟩

/-- P0-10. -/
theorem p0JointPremises : P0JointPremises :=
  ⟨m1Premises_gamT, m2Premises_gamN, m4Premises_gamT, m4Premises_gamN, p0ConsumerPremises⟩

/-- P0-11: the frozen roots fire on the jointly satisfied premises. -/
theorem p0RootsFire : P0RootsFire :=
  ⟨m1_fires SG23Spec.Spw m1Premises_gamT, m2_fires SG23Spec.Spw m2Premises_gamN,
    m4_fires SG23Spec.Spw m4Premises_gamT, m4_fires SG23Spec.Spw m4Premises_gamN⟩

/-! ### P0-12: negative controls -/

theorem theta_pi_div_four :
    theta (SG23Spec.Spw.jacobiMatA gamN ePW jPS (Real.pi / 4))
      (SG23Spec.Spw.jacobiMatA' gamN ePW jPS (Real.pi / 4)) = 2 := by
  rw [jacobiMatA_jPS, jacobiMatAP_jPS, Real.sin_pi_div_four, Real.cos_pi_div_four,
    theta_scalar sqrt_two_div_two_ne, div_self sqrt_two_div_two_ne]
  ring

theorem gamK_geo_pw : SG23Spec.Spw.IsSpacetimeGeodesic gamK univ :=
  ((LorentzSpacetime.toC2_isMaximal_iff _ _ _).2
    (isMaximal_gamK (q := fun _ : ℝ => (2 : ℝ)) contDiff_const)).1

theorem gamK_nullC2 (t : ℝ) : SG23Spec.Spw.gA gamK (vel gamK) (vel gamK) t = 0 :=
  (gamK_null (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).2.1

theorem vK_eq_ev : (vK : E4) = ev 1 := by
  ext k; fin_cases k <;> simp [vK, ev]

theorem ricA_gamK_pw (t : ℝ) : SG23Spec.Spw.ricA gamK t = 0 := by
  show (spacetime (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2.ricA gamK t = 0
  rw [LorentzSpacetime.toC2_ricA]
  exact ricA_gamK (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t

/-- P0-12. -/
theorem p0NegControls : P0NegControls := by
  refine ⟨theta_pi_div_four, ⟨gamK_geo_pw, gamK_nullC2, ⟨0, ?_⟩,
    plateauAverageNonneg_of_nonneg fun t => by rw [ricA_gamK_pw t], ?_⟩, ?_⟩
  · rw [vel_gamK, vK_eq_ev]
    intro h
    have := congrFun h 1
    simp [ev] at this
  · rintro ⟨t, ht⟩
    rw [vel_gamK, vK_eq_ev] at ht
    exact ctlNonGenericK _ ht
  · rintro S d d' γ ⟨h1, h2⟩
    have a := h1.2.2.1 0
    have b := h2.2.2.1 0
    linarith

end SG32P0Spec

end SingularityLab.Geometry
