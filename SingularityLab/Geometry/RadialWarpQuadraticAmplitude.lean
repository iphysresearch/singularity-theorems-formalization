import SingularityLab.Geometry.RadialWarpNullFrame
import SingularityLab.Geometry.QuadraticScalarJets
import SingularityLab.Geometry.DoubleCoframeMetricJets

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4)

noncomputable def transverseCoordinate (i : Fin 2) : E4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj ⟨i.val + 2, by omega⟩
@[simp] theorem transverseCoordinate_zero_apply (V : E4) : transverseCoordinate 0 V = V 2 := rfl
@[simp] theorem transverseCoordinate_one_apply (V : E4) : transverseCoordinate 1 V = V 3 := rfl
noncomputable def transverseCoefficient (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (z : E4) : ℝ := spatialCoefficient a z * Q (cosmicTime z) i j
noncomputable def transverseQuadraticTerm (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (z : E4) : ℝ :=
  transverseCoefficient a Q i j z * transverseCoordinate i z * transverseCoordinate j z
noncomputable def quadraticAmplitude (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : E4) : ℝ :=
  ((transverseQuadraticTerm a Q 0 0 z + transverseQuadraticTerm a Q 0 1 z) +
    transverseQuadraticTerm a Q 1 0 z) + transverseQuadraticTerm a Q 1 1 z

theorem transverseCoefficient_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transverseCoefficient a Q i j) domain :=
  (spatialCoefficient_contDiffOn ha).mul ((hQ i j).fun_comp_contDiffOn cosmicTime_contDiffOn)

theorem transverseQuadraticTerm_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transverseQuadraticTerm a Q i j) domain :=
  ((transverseCoefficient_contDiffOn ha hQ i j).mul (transverseCoordinate i).contDiff.contDiffOn).mul
    (transverseCoordinate j).contDiff.contDiffOn

theorem quadraticAmplitude_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (quadraticAmplitude a Q) domain :=
  (((transverseQuadraticTerm_contDiffOn ha hQ 0 0).add
    (transverseQuadraticTerm_contDiffOn ha hQ 0 1)).add
    (transverseQuadraticTerm_contDiffOn ha hQ 1 0)).add
    (transverseQuadraticTerm_contDiffOn ha hQ 1 1)

theorem transverseCoordinate_nullCirclePoint (t φ : ℝ) (i : Fin 2) :
    transverseCoordinate i (nullCirclePoint t φ) = 0 := by
  fin_cases i <;> simp [transverseCoordinate, nullCirclePoint, nullUnitPoint]

theorem quadraticAmplitude_zeroJet (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (t φ : ℝ) : quadraticAmplitude a Q (nullCirclePoint t φ) = 0 := by
  simp [quadraticAmplitude, transverseQuadraticTerm, transverseCoordinate_nullCirclePoint]

theorem transverseQuadraticTerm_firstJet {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (i j : Fin 2) :
    fderiv ℝ (transverseQuadraticTerm a Q i j) (nullCirclePoint t φ) = 0 := by
  exact weighted_linear_product_firstJet
    (((transverseCoefficient_contDiffOn ha hQ i j).contDiffAt
      (isOpen_domain.mem_nhds (nullCirclePoint_mem_domain t φ))).differentiableAt (by simp))
    (transverseCoordinate i) (transverseCoordinate j)
    (transverseCoordinate_nullCirclePoint t φ i) (transverseCoordinate_nullCirclePoint t φ j)

theorem transverseQuadraticTerm_contDiffAt_two {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (i j : Fin 2) :
    ContDiffAt ℝ 2 (transverseQuadraticTerm a Q i j) (nullCirclePoint t φ) :=
  ((transverseQuadraticTerm_contDiffOn ha hQ i j).contDiffAt
    (isOpen_domain.mem_nhds (nullCirclePoint_mem_domain t φ))).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem quadraticAmplitude_firstJet {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) :
    fderiv ℝ (quadraticAmplitude a Q) (nullCirclePoint t φ) = 0 := by
  have hd (i j : Fin 2) : HasFDerivAt (transverseQuadraticTerm a Q i j)
      (0 : E4 →L[ℝ] ℝ) (nullCirclePoint t φ) := by
    simpa only [transverseQuadraticTerm_firstJet ha hQ t φ i j] using
      ((transverseQuadraticTerm_contDiffAt_two ha hQ t φ i j).differentiableAt
        (by norm_num)).hasFDerivAt
  unfold quadraticAmplitude
  convert ((((hd 0 0).add (hd 0 1)).add (hd 1 0)).add (hd 1 1)).fderiv using 1 <;>
    first | rfl | simp only [zero_add]

theorem transverseQuadraticTerm_secondJet {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (i j : Fin 2) (U V : E4) :
    fderiv ℝ (fderiv ℝ (transverseQuadraticTerm a Q i j)) (nullCirclePoint t φ) U V =
      (a t ^ 2 / Real.exp t ^ 2 * Q t i j) *
        (transverseCoordinate i U * transverseCoordinate j V +
          transverseCoordinate j U * transverseCoordinate i V) := by
  have hc : ContDiffAt ℝ 2 (transverseCoefficient a Q i j) (nullCirclePoint t φ) :=
    ((transverseCoefficient_contDiffOn ha hQ i j).contDiffAt
      (isOpen_domain.mem_nhds (nullCirclePoint_mem_domain t φ))).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have h := weighted_linear_product_secondJet hc (transverseCoordinate i) (transverseCoordinate j)
    (transverseCoordinate_nullCirclePoint t φ i) (transverseCoordinate_nullCirclePoint t φ j) U V
  unfold transverseQuadraticTerm
  convert h using 1 <;> first | rfl |
    simp only [transverseCoefficient, spatialCoefficient,
      nullCirclePoint_cosmicTime, nullCirclePoint_radiusSquare]

/-- The real Hessian of the actual variable-coefficient amplitude; no derivatives of Q are frozen. -/
theorem quadraticAmplitude_secondJet {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (U V : E4) :
    fderiv ℝ (fderiv ℝ (quadraticAmplitude a Q)) (nullCirclePoint t φ) U V =
      a t ^ 2 / Real.exp t ^ 2 * (2 * Q t 0 0 * U 2 * V 2 +
        (Q t 0 1 + Q t 1 0) * (U 2 * V 3 + U 3 * V 2) + 2 * Q t 1 1 * U 3 * V 3) := by
  have ht := transverseQuadraticTerm_contDiffAt_two ha hQ t φ
  unfold quadraticAmplitude
  rw [secondJet_add (((ht 0 0).add (ht 0 1)).add (ht 1 0)) (ht 1 1) U V,
    secondJet_add ((ht 0 0).add (ht 0 1)) (ht 1 0) U V,
    secondJet_add (ht 0 0) (ht 0 1) U V,
    transverseQuadraticTerm_secondJet ha hQ t φ 0 0 U V,
    transverseQuadraticTerm_secondJet ha hQ t φ 0 1 U V,
    transverseQuadraticTerm_secondJet ha hQ t φ 1 0 U V,
    transverseQuadraticTerm_secondJet ha hQ t φ 1 1 U V]
  simp only [transverseCoordinate_zero_apply, transverseCoordinate_one_apply]
  ring

/-- The normalization exp(t)/a(t) of each actual screen vector exactly cancels the coefficient.
For a symmetric Q this is 2Q; without that separate hypothesis it is Q+Qᵀ. -/
theorem quadraticAmplitude_secondJet_screen {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (hA : a t ≠ 0) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ (quadraticAmplitude a Q)) (nullCirclePoint t φ)
      (nullPointScreen a t i) (nullPointScreen a t j) = Q t i j + Q t j i := by
  rw [quadraticAmplitude_secondJet ha hQ]
  fin_cases i <;> fin_cases j <;>
    simp [nullPointScreen, nullScreenAxis, Minkowski.ev] <;>
    field_simp [hA, Real.exp_ne_zero t] <;> ring

end SingularityLab.Geometry.RadialWarp
