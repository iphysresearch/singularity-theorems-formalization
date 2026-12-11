import SingularityLab.MatrixODE.RotatingSixCertificate

/-!
The actual prescribed tests span SIX dimensions. Three evaluations in the
fixed cutoff plateau determine the three scalar coefficients in each screen
component. These evaluation points are fixed from pi, not from Jacobi data.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set

noncomputable def rotatingSixTests : TidalSix → ℝ → Fin 2 → ℝ :=
  tidalSixBasis (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
    (2 * (200 * Real.pi + 2))

theorem rotatingSixTests_coefficients_eq_zero (c : TidalSix → ℝ)
    (hz : ∀ t, finiteTestField rotatingSixTests c t = 0) : c = 0 := by
  let L : ℝ := 200 * Real.pi
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hn : L + 2 ≠ 0 := by linarith
  have hd : L + 1 - -1 = L + 2 := by ring
  have hphase (t : ℝ) : 2 * (L + 2) * tidalUnitParameter (-1) (L + 1) t = 2 * t + 2 := by
    unfold tidalUnitParameter
    field_simp [hd, hn]
    <;> ring
  have hval (t : ℝ) (ht : t ∈ Icc 0 L) : finiteTestField rotatingSixTests c t =
      ![c (0, 0) + c (1, 0) * Real.cos (2 * t + 2) + c (2, 0) * Real.sin (2 * t + 2),
        c (0, 1) + c (1, 1) * Real.cos (2 * t + 2) + c (2, 1) * Real.sin (2 * t + 2)] := by
    change finiteTestField (tidalSixBasis (tidalUnitRampCutoff L) (-1) (L + 1) (2 * (L + 2))) c t = _
    rw [tidalSix_expansion, tidalUnitRampCutoff_affine hL t, tidalRampCutoff_plateau ht, hphase]
    simp
  have ht₁ : Real.pi / 2 - 1 ∈ Icc 0 L := by
    dsimp [L]
    constructor <;> nlinarith [Real.pi_gt_three]
  have ht₂ : Real.pi - 1 ∈ Icc 0 L := by
    dsimp [L]
    constructor <;> nlinarith [Real.pi_gt_three]
  have ht₃ : 5 * Real.pi / 4 - 1 ∈ Icc 0 L := by
    dsimp [L]
    constructor <;> nlinarith [Real.pi_gt_three]
  have hθ₁ : 2 * (Real.pi / 2 - 1) + 2 = Real.pi := by ring
  have hθ₂ : 2 * (Real.pi - 1) + 2 = 2 * Real.pi := by ring
  have hθ₃ : 2 * (5 * Real.pi / 4 - 1) + 2 = Real.pi / 2 + 2 * Real.pi := by ring
  have h₁ := (hval _ ht₁).symm.trans (hz _)
  have h₂ := (hval _ ht₂).symm.trans (hz _)
  have h₃ := (hval _ ht₃).symm.trans (hz _)
  rw [hθ₁] at h₁
  rw [hθ₂] at h₂
  rw [hθ₃] at h₃
  have ha (j : Fin 2) : c (0, j) - c (1, j) = 0 := by
    have h := congrFun h₁ j
    fin_cases j <;> simpa [sub_eq_add_neg] using h
  have hb (j : Fin 2) : c (0, j) + c (1, j) = 0 := by
    have h := congrFun h₂ j
    fin_cases j <;> simpa using h
  have hc (j : Fin 2) : c (0, j) + c (2, j) = 0 := by
    have h := congrFun h₃ j
    fin_cases j <;> simpa [Real.cos_add, Real.sin_add] using h
  apply funext
  rintro ⟨i, j⟩
  change c (i, j) = 0
  have h₀ := ha j
  have h₁ := hb j
  have h₂ := hc j
  fin_cases i
  · change c (0, j) = 0
    linarith
  · change c (1, j) = 0
    linarith
  · change c (2, j) = 0
    linarith

theorem rotatingSixTests_linearIndependent : LinearIndependent ℝ rotatingSixTests := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hz (t : ℝ) : finiteTestField rotatingSixTests c t = 0 := by
    have h := congrFun hc t
    simpa [finiteTestField, Finset.sum_apply, Pi.smul_apply] using h
  exact congrFun (rotatingSixTests_coefficients_eq_zero c hz) i

theorem rotatingSixTests_finrank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range rotatingSixTests)) = 6 := by
  simpa only [tidalSix_card] using finrank_span_eq_card rotatingSixTests_linearIndependent

end SingularityLab.MatrixODE
