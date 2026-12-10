-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import SingularityLab.Geometry.Minkowski

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Geometry.ACChartBridge
open Set Filter Topology MeasureTheory

/-- Postcomposition by a map Lipschitz on the actual compact-interval image
preserves AC. This follows directly from the actual epsilon-delta definition;
uniform continuity alone is not used as an AC substitute. -/
theorem comp_lipschitzOn_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {z : ℝ → X} {f : X → Y} {a b : ℝ} {K : NNReal}
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hf : LipschitzOnWith K f (z '' uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun t => f (z t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hz ⊢
  intro ε hε
  have hKpos : 0 < (K:ℝ)+1 := by positivity
  have hsmall : 0 < ε / ((K:ℝ)+1) := div_pos hε hKpos
  obtain ⟨δ,hδ,hzδ⟩ := hz (ε / ((K:ℝ)+1)) hsmall
  refine ⟨δ,hδ,?_⟩
  intro E hE hsum
  have hzsum := hzδ E hE hsum
  calc
    (∑ i ∈ Finset.range E.1,dist (f (z (E.2 i).1)) (f (z (E.2 i).2)))
        ≤ ∑ i ∈ Finset.range E.1,(K:ℝ)*dist (z (E.2 i).1) (z (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hf.dist_le_mul _ (mem_image_of_mem z (hE.1 i hi).1)
        _ (mem_image_of_mem z (hE.1 i hi).2)
    _ = (K:ℝ)*(∑ i ∈ Finset.range E.1,dist (z (E.2 i).1) (z (E.2 i).2)) := by
      rw [Finset.mul_sum]
    _ ≤ (K:ℝ)*(ε / ((K:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hzsum.le K.2
    _ < ((K:ℝ)+1)*(ε / ((K:ℝ)+1)) := by
      exact mul_lt_mul_of_pos_right (by linarith) hsmall
    _ = ε := by field_simp [hKpos.ne']

/-- Smoothness near the actual compact curve image gives a Lipschitz
constant on that image, then the preceding proved AC composition theorem.
The image itself need not be convex. -/
theorem comp_contDiffAt_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ → E} {f : E → F} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hf : ∀ x∈z '' uIcc a b,ContDiffAt ℝ 1 f x) :
    AbsolutelyContinuousOnInterval (fun t => f (z t)) a b := by
  have hcompact : IsCompact (z '' uIcc a b) :=
    isCompact_uIcc.image_of_continuousOn hz.continuousOn
  have hlocal : LocallyLipschitzOn (z '' uIcc a b) f := by
    intro x hx
    obtain ⟨K,t,ht,hKt⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hKt⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hlocal
  exact comp_lipschitzOn_image hz hK

/-- Local Lipschitz regularity on a compact parameter interval is enough
for coordinate AC there. No global curve regularity is assumed. -/
theorem locallyLipschitzOn_absolutelyContinuous {X : Type*} [PseudoMetricSpace X]
    {z : ℝ → X} {a b : ℝ}
    (hz : LocallyLipschitzOn (uIcc a b) z) :
    AbsolutelyContinuousOnInterval z a b := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc hz
  exact hK.absolutelyContinuousOnInterval

/-- The concrete four coordinate projections preserve AC. -/
theorem coordinate_absolutelyContinuous_E4 {z : ℝ → Minkowski.E4} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => z t i) a b := by
  exact comp_contDiffAt_image (f := fun x : Minkowski.E4 => x i) hz (fun x _ =>
    (contDiff_apply ℝ ℝ i).contDiffAt)

/-- The Mathlib AC differentiability theorem is scalar; the actual E4
statement follows from FOUR scalar AC coordinates and the finite Pi rule.
It is not assumed as a vector-valued AC field. -/
theorem ae_differentiableAt_E4 {z : ℝ → Minkowski.E4} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b) :
    ∀ᵐ t, t∈uIcc a b → DifferentiableAt ℝ z t := by
  have hcoord : ∀ i : Fin 4,∀ᵐ t,
      t∈uIcc a b → DifferentiableAt ℝ (fun s => z s i) t := by
    intro i
    exact (coordinate_absolutelyContinuous_E4 hz i).ae_differentiableAt
  have hall : ∀ᵐ t,∀ i : Fin 4,
      t∈uIcc a b → DifferentiableAt ℝ (fun s => z s i) t := ae_all_iff.mpr hcoord
  filter_upwards [hall] with t ht hmem
  exact differentiableAt_pi.mpr (fun i => ht i hmem)

/-- Expose actual scalar derivative integrability and AC FTC after the
proved composition theorem. The clock's AC is a conclusion, not a field. -/
theorem scalar_comp_deriv_integrable_FTC {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ → E} {f : E → ℝ} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b)
    (hf : ∀ x∈z '' uIcc a b,ContDiffAt ℝ 1 f x) :
    IntervalIntegrable (deriv (fun t => f (z t))) volume a b ∧
      (∫ t in a..b,deriv (fun s => f (z s)) t)=f (z b)-f (z a) := by
  have hcomp := comp_contDiffAt_image hz hf
  exact ⟨hcomp.intervalIntegrable_deriv,hcomp.integral_deriv_eq_sub⟩

end SingularityLab.Geometry.ACChartBridge
