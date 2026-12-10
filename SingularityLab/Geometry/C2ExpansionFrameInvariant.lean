import SingularityLab.Geometry.C2SurfaceHessianCovariance
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Frame independence of actual two-dimensional expansion

The inverse-Gram contraction is unchanged by every invertible parameter-frame change.
All transformed matrices below are the actual Gram/covariant-Hessian matrices. No
orthonormal-frame choice is assumed continuous.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology Matrix ContinuousLinearMap

abbrev C2Mat2 := Matrix (Fin 2) (Fin 2) ℝ

def c2Det2 (G : C2Mat2) : ℝ := G 0 0 * G 1 1 - G 0 1 * G 1 0

def c2Mixed2 (G H : C2Mat2) : ℝ :=
  G 1 1 * H 0 0 - G 0 1 * H 1 0 - G 1 0 * H 0 1 + G 0 0 * H 1 1

def c2Congruence2 (U G : C2Mat2) : C2Mat2 := fun i j =>
  U 0 i * U 0 j * G 0 0 + U 0 i * U 1 j * G 0 1 +
  U 1 i * U 0 j * G 1 0 + U 1 i * U 1 j * G 1 1

noncomputable def c2ExpansionTrace (G H : C2Mat2) : ℝ := -(c2Mixed2 G H) / c2Det2 G

theorem c2Det2_congruence (U G : C2Mat2) :
    c2Det2 (c2Congruence2 U G) = c2Det2 U ^ 2 * c2Det2 G := by
  dsimp [c2Det2, c2Congruence2]
  ring

theorem c2Mixed2_congruence (U G H : C2Mat2) :
    c2Mixed2 (c2Congruence2 U G) (c2Congruence2 U H) =
      c2Det2 U ^ 2 * c2Mixed2 G H := by
  dsimp [c2Mixed2, c2Congruence2, c2Det2]
  ring

/-- Algebraic invariance; no nonsingular-Gram premise is needed for this identity.
The nonzero-Gram premise used for continuity is proved separately from spacelikeness. -/
theorem c2ExpansionTrace_congruence (U G H : C2Mat2) (hU : c2Det2 U ≠ 0) :
    c2ExpansionTrace (c2Congruence2 U G) (c2Congruence2 U H) = c2ExpansionTrace G H := by
  dsimp only [c2ExpansionTrace]
  rw [c2Mixed2_congruence, c2Det2_congruence, ← mul_neg]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hU)

def c2StandardFrame (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

def c2TransformFrame (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) : Fin 2 → Fin 2 → ℝ :=
  fun i => U 0 i • b 0 + U 1 i • b 1

def c2FrameMatrix (b : Fin 2 → Fin 2 → ℝ) : C2Mat2 := fun j i => b i j

theorem c2TransformFrame_standard (b : Fin 2 → Fin 2 → ℝ) :
    c2TransformFrame c2StandardFrame (c2FrameMatrix b) = b := by
  funext i j
  fin_cases j <;> simp [c2TransformFrame, c2StandardFrame, c2FrameMatrix]

theorem c2_vector_eq (v : Fin 2 → ℝ) :
    v = v 0 • c2StandardFrame 0 + v 1 • c2StandardFrame 1 := by
  funext j
  fin_cases j <;> simp [c2StandardFrame]

theorem c2FrameMatrix_det_ne_zero_of_injective
    (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (hL : Function.Injective L) :
    c2Det2 (c2FrameMatrix (fun i => L (c2StandardFrame i))) ≠ 0 := by
  let U := c2FrameMatrix (fun i => L (c2StandardFrame i))
  have hmul : U.mulVec = L := by
    funext v j
    change (∑ i : Fin 2, U j i * v i) = L v j
    rw [Fin.sum_univ_two]
    conv_rhs => rw [c2_vector_eq v]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [U, c2FrameMatrix]
    ring
  have hinj : Function.Injective U.mulVec := by rw [hmul]; exact hL
  have hunit : IsUnit U := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : U.det ≠ 0 := (U.isUnit_iff_isUnit_det.mp hunit).ne_zero
  simpa only [Matrix.det_fin_two, c2Det2] using hdet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)

theorem surfaceGramRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) :
    M.surfaceGramRead φ (c2TransformFrame b U) u =
      c2Congruence2 U (M.surfaceGramRead φ b u) := by
  ext i j
  simp only [surfaceGramRead, c2TransformFrame, c2Congruence2,
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem surfaceSecondRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) (n : E) :
    M.surfaceSecondRead φ (c2TransformFrame b U) u n =
      c2Congruence2 U (M.surfaceSecondRead φ b u n) := by
  ext i j
  simp only [surfaceSecondRead, c2TransformFrame, c2Congruence2,
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Every actual invertible parameter-frame change preserves expansion. -/
theorem surfaceExpansionRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) (n : E)
    (hU : c2Det2 U ≠ 0) :
    M.surfaceExpansionRead φ (c2TransformFrame b U) u n =
      M.surfaceExpansionRead φ b u n := by
  change c2ExpansionTrace (M.surfaceGramRead φ (c2TransformFrame b U) u)
    (M.surfaceSecondRead φ (c2TransformFrame b U) u n) =
      c2ExpansionTrace (M.surfaceGramRead φ b u) (M.surfaceSecondRead φ b u n)
  rw [M.surfaceGramRead_transform, M.surfaceSecondRead_transform]
  exact c2ExpansionTrace_congruence U _ _ hU

theorem surfaceGramRead_frame (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    M.surfaceGramRead φ b u =
      c2Congruence2 (c2FrameMatrix b) (M.surfaceGramRead φ c2StandardFrame u) := by
  rw [← M.surfaceGramRead_transform, c2TransformFrame_standard]

theorem surfaceExpansionRead_frame (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (n : E)
    (hb : c2Det2 (c2FrameMatrix b) ≠ 0) :
    M.surfaceExpansionRead φ b u n = M.surfaceExpansionRead φ c2StandardFrame u n := by
  rw [← M.surfaceExpansionRead_transform φ c2StandardFrame (c2FrameMatrix b) u n hb,
    c2TransformFrame_standard]

/-- Actual spacelikeness implies a nonsingular standard Gram matrix, without assuming
an orthonormal frame exists or varies continuously. -/
theorem surfaceGramRead_standard_nondegenerate_of_positive
    (φ : (Fin 2 → ℝ) → E) (u : Fin 2 → ℝ)
    (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < M.g (φ u) (fderiv ℝ φ u v) (fderiv ℝ φ u v)) :
    c2Det2 (M.surfaceGramRead φ c2StandardFrame u) ≠ 0 := by
  let G := M.surfaceGramRead φ c2StandardFrame u
  have hstd : c2StandardFrame 0 ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [c2StandardFrame, Pi.single_apply] at this
  have h00 : 0 < G 0 0 := hpos (c2StandardFrame 0) hstd
  let w : Fin 2 → ℝ := -(G 0 1) • c2StandardFrame 0 + G 0 0 • c2StandardFrame 1
  have hw : w ≠ 0 := by
    intro h
    have hw1 := congrFun h 1
    have : G 0 0 = 0 := by
      simpa [w, c2StandardFrame, Pi.single_apply] using hw1
    exact h00.ne' this
  have hquad : M.g (φ u) (fderiv ℝ φ u w) (fderiv ℝ φ u w) = G 0 0 * c2Det2 G := by
    dsimp [w, G, c2Det2, surfaceGramRead]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  intro hd
  have hp := hpos w hw
  rw [hquad, hd, mul_zero] at hp
  exact (lt_irrefl 0) hp

/-- An actually orthonormal surface frame is an invertible parameter frame, and its
existence proves nondegeneracy of the actual Gram matrix in the fixed coordinate basis. -/
theorem surfaceGramRead_standard_nondegenerate_of_orthonormal
    (φ : (Fin 2 → ℝ) → E) (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ)
    (hb : M.surfaceGramRead φ b u = 1) :
    c2Det2 (c2FrameMatrix b) ≠ 0 ∧ c2Det2 (M.surfaceGramRead φ c2StandardFrame u) ≠ 0 := by
  have hdet : c2Det2 (M.surfaceGramRead φ b u) = 1 := by
    rw [hb]
    norm_num [c2Det2, Matrix.one_apply]
  rw [M.surfaceGramRead_frame, c2Det2_congruence] at hdet
  constructor
  · intro h
    rw [h] at hdet
    norm_num at hdet
  · intro h
    rw [h, mul_zero] at hdet
    norm_num at hdet

/-- The actual second-chain parameter-change identity, now with the derivative frame
removed by proved invertibility, rather than by an assumed compatibility provider. -/
theorem surfaceExpansionRead_reparam {φ : (Fin 2 → ℝ) → E}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (f u)) (hf : ContDiffAt ℝ 2 f u)
    (hinj : Function.Injective (fderiv ℝ f u)) (n : E)
    (hn : ∀ v, M.g (φ (f u)) n (fderiv ℝ φ (f u) v) = 0) :
    M.surfaceExpansionRead (φ ∘ f) c2StandardFrame u n =
      M.surfaceExpansionRead φ c2StandardFrame (f u) n := by
  rw [M.surfaceExpansionRead_comp hφ hf c2StandardFrame n hn]
  exact M.surfaceExpansionRead_frame φ _ _ n
    (c2FrameMatrix_det_ne_zero_of_injective _ hinj)

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace SG32Spec
variable (S : LorentzSpacetimeC2 E X) {σ : (Fin 2 → ℝ) → X}
  {ell : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ} {b : Fin 2 → Fin 2 → ℝ}

/-- The fixed coordinate-frame reading agrees with actual SG32 expansion for every actual
orthonormal frame and genuine C¹ local null normal field. -/
theorem surfaceExpansionRead_standard_eq_nullExpansion
    (hell : IsNullNormalSurfaceAt S σ ell u₀) (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀)
      c2StandardFrame u₀ (ell u₀) = nullExpansion S σ ell u₀ b := by
  have hframe := (S.met (σ u₀)).surfaceGramRead_standard_nondegenerate_of_orthonormal
    (surfRead (E := E) σ u₀) b u₀ (surfaceGramRead_eq_one S hb)
  rw [← (S.met (σ u₀)).surfaceExpansionRead_frame _ b _ _ hframe.1]
  exact surfaceExpansionRead_eq_nullExpansion S hell hb

end SG32Spec
end SingularityLab.Geometry
