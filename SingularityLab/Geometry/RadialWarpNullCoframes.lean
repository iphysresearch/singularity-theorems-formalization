import SingularityLab.Geometry.RadialWarpNullFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

def circleSquare (z : E4) : ℝ := z 0 ^ 2 + z 1 ^ 2
def angularDomain : Set E4 := {z | 0 < circleSquare z}
noncomputable def circleForm (z : E4) : E4 →L[ℝ] ℝ :=
  z 0 • ContinuousLinearMap.proj 1 - z 1 • ContinuousLinearMap.proj 0
noncomputable def angularEtaCoefficient (a : ℝ → ℝ) (z : E4) : ℝ :=
  a (cosmicTime z) / (Real.sqrt (radiusSquare z) * Real.sqrt (circleSquare z))
noncomputable def angularEta (a : ℝ → ℝ) (z : E4) : E4 →L[ℝ] ℝ :=
  angularEtaCoefficient a z • circleForm z
noncomputable def doubleNullPlus (a : ℝ → ℝ) (z : E4) : E4 →L[ℝ] ℝ :=
  (Real.sqrt 2)⁻¹ • (radialUForm z + angularEta a z)
noncomputable def doubleNullMinus (a : ℝ → ℝ) (z : E4) : E4 →L[ℝ] ℝ :=
  (Real.sqrt 2)⁻¹ • (radialUForm z - angularEta a z)

theorem circleSquare_contDiff : ContDiff ℝ (⊤ : ℕ∞) circleSquare :=
  ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)
theorem isOpen_angularDomain : IsOpen angularDomain :=
  isOpen_lt continuous_const circleSquare_contDiff.continuous

theorem angularDomain_subset_domain : angularDomain ⊆ domain := by
  intro z hz
  change 0 < radiusSquare z
  simp only [radiusSquare, Fin.sum_univ_four]
  change 0 < circleSquare z at hz
  unfold circleSquare at hz
  nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]

theorem circleForm_apply (z V : E4) : circleForm z V = z 0 * V 1 - z 1 * V 0 := by
  simp [circleForm, smul_eq_mul]
theorem circleForm_contDiff : ContDiff ℝ (⊤ : ℕ∞) circleForm :=
  ((contDiff_apply ℝ ℝ 0).smul contDiff_const).sub
    ((contDiff_apply ℝ ℝ 1).smul contDiff_const)

/-- The actual constructed radial covector is the actual Frechet differential. -/
theorem radialUForm_eq_fderiv_cosmicTime {z : E4} (hz : z ∈ domain) :
    radialUForm z = fderiv ℝ cosmicTime z := by
  ext V
  rw [radialUForm_apply, fderiv_cosmicTime hz]

theorem radialUForm_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) radialUForm domain := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (radiusSquare z)⁻¹) domain := by
    exact radiusSquare_contDiff.contDiffOn.inv (fun z hz => ne_of_gt hz)
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => euclideanForm z) :=
    ContinuousLinearMap.contDiff _
  exact hc.smul he.contDiffOn

theorem angularEtaCoefficient_contDiffOn {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (angularEtaCoefficient a) angularDomain := by
  have ht := cosmicTime_contDiffOn.mono angularDomain_subset_domain
  have hA := ha.fun_comp_contDiffOn ht
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (radiusSquare z)) angularDomain :=
    radiusSquare_contDiff.contDiffOn.sqrt (fun z hz => ne_of_gt (angularDomain_subset_domain hz))
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (circleSquare z)) angularDomain :=
    circleSquare_contDiff.contDiffOn.sqrt (fun z hz => ne_of_gt hz)
  exact hA.div (hR.mul hW) (fun z hz => mul_ne_zero
    (ne_of_gt (Real.sqrt_pos.mpr (angularDomain_subset_domain hz)))
    (ne_of_gt (Real.sqrt_pos.mpr hz)))

theorem angularEta_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (angularEta a) angularDomain :=
  (angularEtaCoefficient_contDiffOn ha).smul circleForm_contDiff.contDiffOn

theorem doubleNullPlus_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (doubleNullPlus a) angularDomain := by
  unfold doubleNullPlus
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E4 => (Real.sqrt 2)⁻¹) angularDomain := contDiffOn_const
  convert hc.smul ((radialUForm_contDiffOn.mono angularDomain_subset_domain).add
    (angularEta_contDiffOn ha)) using 1 <;> rfl

theorem doubleNullMinus_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (doubleNullMinus a) angularDomain := by
  unfold doubleNullMinus
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : E4 => (Real.sqrt 2)⁻¹) angularDomain := contDiffOn_const
  convert hc.smul ((radialUForm_contDiffOn.mono angularDomain_subset_domain).sub
    (angularEta_contDiffOn ha)) using 1 <;> rfl

end SingularityLab.Geometry.RadialWarp
