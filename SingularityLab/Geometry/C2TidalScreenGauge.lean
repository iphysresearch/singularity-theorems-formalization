import SingularityLab.Geometry.C2TidalScreenLift

/-!
Physical null-screen gauge invariance in an ACTUAL C² spacetime.
The same real geodesic/domain are kept. A varying tangent lift is not
claimed parallel: its actual derivative includes rho' k, which cancels
from the index density. Endpoint admissibility is stated separately.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2ScreenLift_alongDiffAt {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w : ℝ → Fin 2 → ℝ} {p : Fin 2 → ℝ} {t : ℝ} (ht : t ∈ I)
    (hw : HasVDerivAt w p t) : AlongDiffAt γ (c2ScreenLift e w) t := by
  have h0 : AlongDiffAt γ (fun s => w s 0 • e 0 s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact (hw 0).differentiableAt.smul (hF.parallel 0 t ht).1
  have h1 : AlongDiffAt γ (fun s => w s 1 • e 1 s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact (hw 1).differentiableAt.smul (hF.parallel 1 t ht).1
  exact AlongDiffAt.add h0 h1

theorem c2ScreenLift_perp {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {t : ℝ} (ht : t ∈ I) (w : ℝ → Fin 2 → ℝ) :
    S.gA γ (vel γ) (c2ScreenLift e w) t = 0 := by
  have h0 := hF.perp_k t ht 0
  have h1 := hF.perp_k t ht 1
  simp only [gA] at h0 h1
  simp [gA, c2ScreenLift, map_add, map_smul, h0, h1]

theorem c2ScreenLift_gauge_covDA {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {ρ : ℝ → ℝ} {r t : ℝ} (ht : t ∈ I)
    (hw : HasVDerivAt w (w' t) t) (hρ : HasDerivAt ρ r t) :
    S.covDA γ (fun s => c2ScreenLift e w s + ρ s • vel γ s) t =
      c2ScreenLift e w' t + r • vel γ t := by
  have hk := hF.geod.parallel_vel S t ht
  have hρk : AlongDiffAt γ (fun s : ℝ => ρ s • vel (E := E) γ s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact hρ.differentiableAt.smul hk.1
  change S.covDA γ (c2ScreenLift e w + (fun s : ℝ => ρ s • vel (E := E) γ s)) t = _
  rw [S.covDA_add (c2ScreenLift_alongDiffAt hF ht hw) hρk,
    S.covDA_fsmul hρ.differentiableAt hk.1, hρ.deriv, hk.2, c2ScreenLift_covDA hF ht hw]
  simp

theorem c2ScreenLift_indexDensity_gauge {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {ρ : ℝ → ℝ} {r t : ℝ} (ht : t ∈ I)
    (hw : HasVDerivAt w (w' t) t) (hρ : HasDerivAt ρ r t) :
    S.indexDensity γ (fun s => c2ScreenLift e w s + ρ s • vel γ s) t =
      S.indexDensity γ (c2ScreenLift e w) t := by
  have hd := c2ScreenLift_gauge_covDA hF ht hw hρ
  have hd0 := c2ScreenLift_covDA hF ht hw
  have hp := c2ScreenLift_perp hF ht w'
  have hkk := hF.null t ht
  simp only [gA] at hp hkk
  have hp' : (S.met (γ t)).g (chartAt E (γ t) (γ t))
      (c2ScreenLift e w' t) (vel γ t) = 0 := by
    rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
    exact hp
  have hR : S.riemA γ (fun s => c2ScreenLift e w s + ρ s • vel γ s) (vel γ) (vel γ) t =
      S.riemA γ (c2ScreenLift e w) (vel γ) (vel γ) t := by
    change (S.met (γ t)).riemOp _ _ _ (c2ScreenLift e w t + ρ t • vel γ t) =
      (S.met (γ t)).riemOp _ _ _ (c2ScreenLift e w t)
    rw [map_add, map_smul]
    simp [LorentzMetricC2.riemOp_apply, LorentzMetricC2.riem_self]
  have hRk : (S.met (γ t)).g (chartAt E (γ t) (γ t))
      (S.riemA γ (c2ScreenLift e w) (vel γ) (vel γ) t) (vel γ t) = 0 := by
    rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
    exact (S.met (γ t)).g_riem_tangent (S.met_mem_U (γ t)) _ _
  simp only [indexDensity, gA]
  rw [hd, hd0, hR]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [hp, hp', hkk, hRk]
  ring

theorem c2ScreenLift_indexForm_gauge {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    {w w' : ℝ → Fin 2 → ℝ} {ρ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hw : ∀ t ∈ Icc a b, HasVDerivAt w (w' t) t)
    (hρ : ∀ t ∈ Icc a b, DifferentiableAt ℝ ρ t) :
    S.indexForm γ (fun s => c2ScreenLift e w s + ρ s • vel γ s) a b =
      S.indexForm γ (c2ScreenLift e w) a b := by
  unfold indexForm
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact c2ScreenLift_indexDensity_gauge hF (hsub ht) (hw t ht) (hρ t ht).hasDerivAt

theorem c2ScreenLift_gauge_zero {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    {w : ℝ → Fin 2 → ℝ} {ρ : ℝ → ℝ} {t : ℝ} (hw : w t = 0) (hρ : ρ t = 0) :
    c2ScreenLift e w t + ρ t • vel γ t = 0 := by
  simp [c2ScreenLift, hw, hρ]

end LorentzSpacetimeC2
end SingularityLab.Geometry
