import SingularityLab.Geometry.RadialWarpTubeCurvature

/-! A quantitative quadratic estimate for the proposed actual null-coframe traces.
This is an algebra lemma, not a new spacetime curvature provider. The actual
metric/Ricci identification must be proved separately before using it. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.RicciControl

noncomputable def starQuadratic (P c eta cs x y z : ℝ) : ℝ :=
  -(P / 2) * x ^ 2 - ((c ^ 2 + 2 + 2 * (eta + cs ^ 2 + 1) ^ 2 / P) / 2) * y ^ 2 +
    eta * x * y + cs * z

/-- No sign condition on eta or eta+cs²+1 is needed: Young's estimate uses its square. -/
theorem starQuadratic_neg {P c eta cs x y z : ℝ} (hP : 0 < P)
    (hz : 0 ≤ z) (hcone : z ≤ x * y) (hxy : x ≠ 0 ∨ y ≠ 0) :
    starQuadratic P c eta cs x y z < 0 := by
  let d : ℝ := eta + cs ^ 2 + 1
  have hcs : cs ≤ cs ^ 2 + 1 := by nlinarith [sq_nonneg (cs - 1 / 2)]
  have hcz : cs * z ≤ (cs ^ 2 + 1) * x * y := by
    have h₁ := mul_le_mul_of_nonneg_right hcs hz
    have h₂ := mul_le_mul_of_nonneg_left hcone (show 0 ≤ cs ^ 2 + 1 by positivity)
    nlinarith
  have hyoung : d * x * y ≤ P / 4 * x ^ 2 + d ^ 2 / P * y ^ 2 := by
    have hs : 0 ≤ (P * x - 2 * d * y) ^ 2 / (4 * P) := by positivity
    have he : (P * x - 2 * d * y) ^ 2 / (4 * P) =
        P / 4 * x ^ 2 - d * x * y + d ^ 2 / P * y ^ 2 := by
      field_simp [ne_of_gt hP]
      ring
    rw [he] at hs
    linarith
  have hbound : starQuadratic P c eta cs x y z ≤
      -(P / 4) * x ^ 2 - ((c ^ 2 + 2) / 2) * y ^ 2 := by
    change -(P / 2) * x ^ 2 - ((c ^ 2 + 2 + 2 * d ^ 2 / P) / 2) * y ^ 2 +
      eta * x * y + cs * z ≤ _
    calc
      _ ≤ -(P / 2) * x ^ 2 - ((c ^ 2 + 2 + 2 * d ^ 2 / P) / 2) * y ^ 2 +
          eta * x * y + (cs ^ 2 + 1) * x * y := add_le_add (le_refl _) hcz
      _ = -(P / 2) * x ^ 2 - ((c ^ 2 + 2 + 2 * d ^ 2 / P) / 2) * y ^ 2 + d * x * y := by
        dsimp [d]
        ring
      _ ≤ -(P / 2) * x ^ 2 - ((c ^ 2 + 2 + 2 * d ^ 2 / P) / 2) * y ^ 2 +
          (P / 4 * x ^ 2 + d ^ 2 / P * y ^ 2) := add_le_add (le_refl _) hyoung
      _ = _ := by ring
  have hneg : -(P / 4) * x ^ 2 - ((c ^ 2 + 2) / 2) * y ^ 2 < 0 := by
    rcases hxy with hx | hy
    · have hp := mul_pos (show 0 < P / 4 by positivity) (sq_pos_of_ne_zero hx)
      have hn : 0 ≤ ((c ^ 2 + 2) / 2) * y ^ 2 := by positivity
      linarith
    · have hp := mul_pos (show 0 < (c ^ 2 + 2) / 2 by positivity) (sq_pos_of_ne_zero hy)
      have hn : 0 ≤ (P / 4) * x ^ 2 := by positivity
      linarith
  exact lt_of_le_of_lt hbound hneg

end SingularityLab.Geometry.RadialWarp.RicciControl
