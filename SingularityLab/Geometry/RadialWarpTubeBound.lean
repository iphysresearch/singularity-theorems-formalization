import SingularityLab.Geometry.RadialWarpTubeScalar

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

def matrixAbsSum (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((|K 0 0| + |K 0 1|) + |K 1 0|) + |K 1 1|
noncomputable def absEnergy (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℝ :=
  matrixAbsSum (Q t) + matrixAbsSum (L t)

theorem abs_le_one_add_square (c : ℝ) : |c| ≤ 1 + c^2 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (c + 1), sq_nonneg c]
  · nlinarith [sq_nonneg (c - 1), sq_nonneg c]

theorem absEnergy_nonneg (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    0 ≤ absEnergy Q L t := by
  unfold absEnergy matrixAbsSum
  positivity

theorem absEnergy_le (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    absEnergy Q L t ≤ 8 + energy Q L t := by
  unfold absEnergy matrixAbsSum energy matrixSquareSum
  linarith [abs_le_one_add_square (Q t 0 0), abs_le_one_add_square (Q t 0 1),
    abs_le_one_add_square (Q t 1 0), abs_le_one_add_square (Q t 1 1),
    abs_le_one_add_square (L t 0 0), abs_le_one_add_square (L t 0 1),
    abs_le_one_add_square (L t 1 0), abs_le_one_add_square (L t 1 1)]

theorem transverse_product_abs_le (z : E4) (i j : Fin 2) :
    |transverseCoordinate i z * transverseCoordinate j z| ≤ transverseSquare z := by
  fin_cases i <;> fin_cases j
  all_goals first
    | change |z 2 * z 2| ≤ transverseSquare z
    | change |z 2 * z 3| ≤ transverseSquare z
    | change |z 3 * z 2| ≤ transverseSquare z
    | change |z 3 * z 3| ≤ transverseSquare z
  all_goals
    apply abs_le.mpr
    constructor <;> unfold transverseSquare <;>
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 2 + z 3), sq_nonneg (z 2 - z 3)]

theorem quadraticTerm_abs_le (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) (i j : Fin 2) :
    |transverseQuadraticTerm a Q i j z| ≤
      a (cosmicTime z)^2 * ratio z * |Q (cosmicTime z) i j| := by
  have hs : 0 ≤ spatialCoefficient a z := div_nonneg (sq_nonneg _) (le_of_lt hz)
  calc
    _ = spatialCoefficient a z * |Q (cosmicTime z) i j| *
        |transverseCoordinate i z * transverseCoordinate j z| := by
      simp only [transverseQuadraticTerm, transverseCoefficient, abs_mul, abs_of_nonneg hs]
      ring
    _ ≤ spatialCoefficient a z * |Q (cosmicTime z) i j| * transverseSquare z :=
      mul_le_mul_of_nonneg_left (transverse_product_abs_le z i j) (mul_nonneg hs (abs_nonneg _))
    _ = _ := by unfold spatialCoefficient ratio; ring

private theorem abs_four (x y z w : ℝ) :
    |((x+y)+z)+w| ≤ ((|x|+|y|)+|z|)+|w| := by
  linarith [abs_add_le x y, abs_add_le (x+y) z, abs_add_le ((x+y)+z) w]

theorem quadraticAmplitude_abs_le (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    |quadraticAmplitude a Q z| ≤ a (cosmicTime z)^2 * ratio z * matrixAbsSum (Q (cosmicTime z)) := by
  have h := add_le_add (add_le_add (add_le_add (quadraticTerm_abs_le a Q hz 0 0)
    (quadraticTerm_abs_le a Q hz 0 1)) (quadraticTerm_abs_le a Q hz 1 0))
    (quadraticTerm_abs_le a Q hz 1 1)
  have ht := abs_four (transverseQuadraticTerm a Q 0 0 z) (transverseQuadraticTerm a Q 0 1 z)
    (transverseQuadraticTerm a Q 1 0 z) (transverseQuadraticTerm a Q 1 1 z)
  change |quadraticAmplitude a Q z| ≤ _ at ht
  calc
    _ ≤ _ := ht
    _ ≤ _ := h
    _ = _ := by unfold matrixAbsSum; ring

theorem amplitude_sum_abs_le (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    |quadraticAmplitude a Q z + quadraticAmplitude a L z| ≤
      a (cosmicTime z)^2 * ratio z * absEnergy Q L (cosmicTime z) := by
  calc
    _ ≤ |quadraticAmplitude a Q z| + |quadraticAmplitude a L z| := abs_add_le _ _
    _ ≤ _ := add_le_add (quadraticAmplitude_abs_le a Q hz) (quadraticAmplitude_abs_le a L hz)
    _ = _ := by unfold absEnergy; ring

theorem rho_weight_bound (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    a (cosmicTime z)^2 * rhoSquare a Q L z * (8 + energy Q L (cosmicTime z)) ≤ 2 / 25 := by
  have hs := energy_nonneg Q L (cosmicTime z)
  have hx := sq_nonneg (a (cosmicTime z))
  have hd : 0 < 100 * (1 + a (cosmicTime z)^2) * (1 + energy Q L (cosmicTime z)) := by positivity
  unfold rhoSquare
  have he : a (cosmicTime z)^2 *
      (1 / (100 * (1 + a (cosmicTime z)^2) * (1 + energy Q L (cosmicTime z)))) *
      (8 + energy Q L (cosmicTime z)) =
      (a (cosmicTime z)^2 * (8 + energy Q L (cosmicTime z))) /
        (100 * (1 + a (cosmicTime z)^2) * (1 + energy Q L (cosmicTime z))) := by ring
  rw [he]
  apply (div_le_iff₀ hd).2
  nlinarith [mul_nonneg hx hs]

/-- Actual uniform scalar amplitude bound; no smoothness or Q/L symmetry is needed. -/
theorem cutoff_amplitude_bound (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    |cutoff a Q L z * (quadraticAmplitude a Q z + quadraticAmplitude a L z)| ≤ 2 / 25 := by
  by_cases hc : cutoff a Q L z = 0
  · norm_num [hc]
  have hχ := cutoff_bounds a Q L z
  have hq := cutoff_ne_zero_ratio_lt a Q L hc
  have hs := absEnergy_nonneg Q L (cosmicTime z)
  have hx := sq_nonneg (a (cosmicTime z))
  calc
    _ = cutoff a Q L z * |quadraticAmplitude a Q z + quadraticAmplitude a L z| := by
      rw [abs_mul, abs_of_nonneg hχ.1]
    _ ≤ 1 * |quadraticAmplitude a Q z + quadraticAmplitude a L z| :=
      mul_le_mul_of_nonneg_right hχ.2 (abs_nonneg _)
    _ = |quadraticAmplitude a Q z + quadraticAmplitude a L z| := one_mul _
    _ ≤ a (cosmicTime z)^2 * ratio z * absEnergy Q L (cosmicTime z) := amplitude_sum_abs_le a Q L hz
    _ ≤ a (cosmicTime z)^2 * rhoSquare a Q L z * absEnergy Q L (cosmicTime z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq.le hx) hs
    _ ≤ a (cosmicTime z)^2 * rhoSquare a Q L z * (8 + energy Q L (cosmicTime z)) :=
      mul_le_mul_of_nonneg_left (absEnergy_le Q L (cosmicTime z))
        (mul_nonneg hx (rhoSquare_pos a Q L z).le)
    _ ≤ 2 / 25 := rho_weight_bound a Q L z

theorem cutoff_amplitude_le_tenth (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    |cutoff a Q L z * (quadraticAmplitude a Q z + quadraticAmplitude a L z)| ≤ 1 / 10 :=
  (cutoff_amplitude_bound a Q L hz).trans (by norm_num)

theorem cutoff_amplitude_lt_two (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    |cutoff a Q L z * (quadraticAmplitude a Q z + quadraticAmplitude a L z)| < 2 :=
  lt_of_le_of_lt (cutoff_amplitude_bound a Q L hz) (by norm_num)

end SingularityLab.Geometry.RadialWarp.Tube
