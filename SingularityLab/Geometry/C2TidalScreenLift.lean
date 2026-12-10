import SingularityLab.Geometry.C2TidalSixCriterion
import SingularityLab.Geometry.C2ConjIndex

/-!
The physical vector field represented by the two screen coefficients.
The actual covariant derivative, metric and Riemann contractions prove
the index identity; it is not an interpretation imposed on a free matrix.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Matrix MatrixODE MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

noncomputable def c2ScreenLift (e : Fin 2 → ℝ → E) (w : ℝ → Fin 2 → ℝ) (t : ℝ) : E :=
  w t 0 • e 0 t + w t 1 • e 1 t

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2ScreenLift_covDA {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {t : ℝ} (ht : t ∈ I)
    (hw : HasVDerivAt w (w' t) t) :
    S.covDA γ (c2ScreenLift e w) t = c2ScreenLift e w' t := by
  have h₀ : AlongDiffAt γ (fun s => w s 0 • e 0 s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact (hw 0).differentiableAt.smul (hF.parallel 0 t ht).1
  have h₁ : AlongDiffAt γ (fun s => w s 1 • e 1 s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact (hw 1).differentiableAt.smul (hF.parallel 1 t ht).1
  change S.covDA γ ((fun s => w s 0 • e 0 s) + (fun s => w s 1 • e 1 s)) t = _
  rw [S.covDA_add h₀ h₁,
    S.covDA_fsmul (hw 0).differentiableAt (hF.parallel 0 t ht).1,
    S.covDA_fsmul (hw 1).differentiableAt (hF.parallel 1 t ht).1,
    (hw 0).deriv, (hw 1).deriv, (hF.parallel 0 t ht).2, (hF.parallel 1 t ht).2]
  simp [c2ScreenLift]

theorem c2ScreenLift_pairing {γ : ℝ → X} {e : Fin 2 → ℝ → E} {t : ℝ}
    (hon : ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0)
    (w z : ℝ → Fin 2 → ℝ) :
    S.gA γ (c2ScreenLift e w) (c2ScreenLift e z) t = w t ⬝ᵥ z t := by
  simp only [gA] at hon
  simp [c2ScreenLift, gA, map_add, map_smul, hon, dotProduct, Fin.sum_univ_two]
  ring

theorem c2ScreenLift_tidal {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (w : ℝ → Fin 2 → ℝ) (t : ℝ) :
    S.gA γ (S.riemA γ (c2ScreenLift e w) (vel γ) (vel γ)) (c2ScreenLift e w) t =
      (S.tidalA γ e t *ᵥ w t) ⬝ᵥ w t := by
  have hR : S.riemA γ (c2ScreenLift e w) (vel γ) (vel γ) t =
      w t 0 • S.riemA γ (e 0) (vel γ) (vel γ) t +
        w t 1 • S.riemA γ (e 1) (vel γ) (vel γ) t := by
    change (S.met (γ t)).riemOp _ _ _ (w t 0 • e 0 t + w t 1 • e 1 t) = _
    rw [map_add, map_smul, map_smul]
    rfl
  change (S.met (γ t)).g _ (S.riemA γ (c2ScreenLift e w) (vel γ) (vel γ) t)
    (c2ScreenLift e w t) = _
  rw [(S.met (γ t)).symm (S.met_mem_U (γ t)), hR]
  simp [c2ScreenLift, tidalA, gA, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    map_add, map_smul]
  ring

theorem c2ScreenLift_indexDensity {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {t : ℝ} (ht : t ∈ I)
    (hw : HasVDerivAt w (w' t) t) :
    S.indexDensity γ (c2ScreenLift e w) t =
      indexIntegrand (S.tidalA γ e t) (w t) (w' t) := by
  have hd := c2ScreenLift_covDA hF ht hw
  have hg : S.gA γ (S.covDA γ (c2ScreenLift e w))
      (S.covDA γ (c2ScreenLift e w)) t = w' t ⬝ᵥ w' t := by
    change (S.met (γ t)).g _ (S.covDA γ (c2ScreenLift e w) t)
      (S.covDA γ (c2ScreenLift e w) t) = _
    rw [hd]
    exact c2ScreenLift_pairing (hF.orthonormal t ht) w' w'
  unfold indexDensity indexIntegrand
  rw [hg, c2ScreenLift_tidal]

theorem c2ScreenLift_indexForm {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hw : ∀ t ∈ Icc a b, HasVDerivAt w (w' t) t) :
    S.indexForm γ (c2ScreenLift e w) a b = MatrixODE.indexForm (S.tidalA γ e) w w' a b := by
  unfold LorentzSpacetimeC2.indexForm MatrixODE.indexForm
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact c2ScreenLift_indexDensity hF (hsub ht) (hw t ht)

/-- The six-matrix quadratic form equals the ACTUAL physical index integral. -/
theorem c2_tidalSixMatrix_physical_index {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ c) =
      S.indexForm γ (c2ScreenLift e (finiteTestField (tidalSixBasis χ a b ω) c)) a b := by
  have hKI : ContinuousOn (S.tidalA γ e) I :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      S.continuousOn_tidalA hF.geod (fun k t ht => (hF.parallel k t ht).1) i j
  have hKu : ContinuousOn (S.tidalA γ e) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hKI.mono hsub
  have hc1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hd : ∀ s, HasDerivAt χ (deriv χ s) s :=
    fun s => (hc1.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [tidalSixMatrix_quadratic hχ hKu ω c]
  symm
  exact c2ScreenLift_indexForm hF hab.le hsub
    (fun t _ => finiteTestField_deriv (fun i => tidalSixBasis_hasDerivAt hd a b ω i t) c)

/-- Changing a screen representative by ANY multiple of the tangent leaves
the tidal matrix unchanged. This is pointwise quotient descent; no artificial
claim that a varying lift is parallel in the full tangent bundle is made. -/
theorem c2_tidalA_add_tangent (γ : ℝ → X) (e : Fin 2 → ℝ → E)
    (ρ : Fin 2 → ℝ → ℝ) (t : ℝ) :
    S.tidalA γ (fun i s => e i s + ρ i s • vel γ s) t = S.tidalA γ e t := by
  ext i j
  have hR : (S.met (γ t)).riemOp (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t)
      (e j t + ρ j t • vel γ t) =
      (S.met (γ t)).riemOp (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t) (e j t) := by
    rw [map_add, map_smul]
    simp only [LorentzMetricC2.riemOp_apply, LorentzMetricC2.riem_self,
      smul_zero, add_zero]
  change (S.met (γ t)).g _ (e i t + ρ i t • vel γ t)
    ((S.met (γ t)).riemOp _ _ _ (e j t + ρ j t • vel γ t)) =
    (S.met (γ t)).g _ (e i t) ((S.met (γ t)).riemOp _ _ _ (e j t))
  rw [hR]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    LorentzMetricC2.riemOp_apply]
  rw [(S.met (γ t)).g_riem_tangent (S.met_mem_U (γ t))]
  simp

theorem c2_tidalSixMatrix_add_tangent (γ : ℝ → X) (e : Fin 2 → ℝ → E)
    (ρ : Fin 2 → ℝ → ℝ) (χ : ℝ → ℝ) (a b ω : ℝ) :
    tidalSixMatrix (S.tidalA γ (fun i s => e i s + ρ i s • vel γ s)) χ a b ω =
      tidalSixMatrix (S.tidalA γ e) χ a b ω := by
  have h : S.tidalA γ (fun i s => e i s + ρ i s • vel γ s) = S.tidalA γ e :=
    funext fun t => c2_tidalA_add_tangent γ e ρ t
  rw [h]

end LorentzSpacetimeC2
end SingularityLab.Geometry
