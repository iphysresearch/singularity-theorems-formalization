import SingularityLab.Geometry.C2HPConvention
import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.MatrixODE.Riccati

/-!
The actual C² Raychaudhuri equation in the primary HP curvature convention.

The actual C2 geodesic, parallel physical frame and genuine Jacobi columns
give A'=P and P'=-K A by C2AlongFrame, with K=the actual S.tidalA.
The actual frame/dimension trace theorem and the proved HP Ricci dictionary
give tr K=-Ric_HP. MatrixODE.raychaudhuri then gives the HP-sign equation.

Inputs are LOCAL mathematical conditions: actual frame, actual Jacobi fields,
transversality along their actual interval, det A(t)!=0, and symmetry of the
actual optical matrix B=P A^-1 at the legal evaluation point. The latter is
the twist-free condition; no derivative, Ricci trace or Raychaudhuri identity
is supplied as a hypothesis. No completeness, causal, energy, genericity or
other global hypothesis is introduced. These local parameters are not new
hypotheses of the final global HP theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- The actual HP Ricci contraction along this SAME physical curve/velocity. -/
noncomputable def hpRicA (γ : ℝ → X) (t : ℝ) : ℝ :=
  (S.met (γ t)).hpRicci (chartAt E (γ t) (γ t))
    (vel (E := E) γ t) (vel γ t)

theorem hpRicA_eq_neg_ricA (γ : ℝ → X) (t : ℝ) :
    S.hpRicA γ t = -S.ricA γ t :=
  (S.met (γ t)).hpRicci_diag (chartAt E (γ t) (γ t)) (vel γ t)

/-- Actual timelike-frame trace, derived rather than assumed. -/
theorem c2_tidalA_trace_timelike_hp {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    {t : ℝ} (ht : t ∈ I) : (S.tidalA γ e t).trace = -S.hpRicA γ t := by
  rw [S.tidalA_trace_timelike hF hdim ht, S.hpRicA_eq_neg_ricA]
  simp only [neg_neg]

/-- Actual null-screen trace, with screen dimension dim(E)-2. -/
theorem c2_tidalA_trace_null_hp {γ : ℝ → X} {l : ℝ → E}
    {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    {t : ℝ} (ht : t ∈ I) : (S.tidalA γ e t).trace = -S.hpRicA γ t := by
  rw [S.tidalA_trace_null hF hdim ht, S.hpRicA_eq_neg_ricA]
  simp only [neg_neg]

/-- Local C2 timelike Raychaudhuri in the actual primary HP curvature sign.
Both matrix derivatives are proved from the actual Jacobi equation and frame. -/
theorem c2_raychaudhuri_timelike_hp {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hd : 0 < d) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    (hperp : ∀ j, ∀ s ∈ I, S.gA γ (vel γ) (J j) s = 0)
    {t : ℝ} (ht : t ∈ I) (hdet : (S.jacobiMatA γ e J t).det ≠ 0)
    (hB : (expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t))ᵀ =
      expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / (d : ℝ)) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) +
        S.hpRicA γ t) t := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hA := S.hasMDerivAt_jacobiMatA hF.geod hF.parallel
    (fun j s hs => (hJ j s hs).1.1) ht
  have hP := S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ hperp ht
  have h := MatrixODE.raychaudhuri hd' hA hP hdet hB
  rw [S.c2_tidalA_trace_timelike_hp hF hdim ht] at h
  simpa only [sub_neg_eq_add] using h

/-- Local C2 Sachs/Raychaudhuri on the actual null screen, in the HP sign. -/
theorem c2_raychaudhuri_null_hp {γ : ℝ → X} {l : ℝ → E}
    {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hd : 0 < d) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    (hperp : ∀ j, ∀ s ∈ I, S.gA γ (vel γ) (J j) s = 0)
    {t : ℝ} (ht : t ∈ I) (hdet : (S.jacobiMatA γ e J t).det ≠ 0)
    (hB : (expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t))ᵀ =
      expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / (d : ℝ)) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) +
        S.hpRicA γ t) t := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hA := S.hasMDerivAt_jacobiMatA hF.geod hF.parallel
    (fun j s hs => (hJ j s hs).1.1) ht
  have hP := S.hasMDerivAt_jacobiMatA'_null hF hdim hJ hperp ht
  have h := MatrixODE.raychaudhuri hd' hA hP hdet hB
  rw [S.c2_tidalA_trace_null_hp hF hdim ht] at h
  simpa only [sub_neg_eq_add] using h

/-- Four physical dimensions: timelike coefficient 1/3, not 1/2. -/
theorem c2_raychaudhuri_timelike_hp_four {γ : ℝ → X}
    {e J : Fin 3 → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = 4)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    (hperp : ∀ j, ∀ s ∈ I, S.gA γ (vel γ) (J j) s = 0)
    {t : ℝ} (ht : t ∈ I) (hdet : (S.jacobiMatA γ e J t).det ≠ 0)
    (hB : (expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t))ᵀ =
      expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / 3) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) +
        S.hpRicA γ t) t := by
  simpa using S.c2_raychaudhuri_timelike_hp hF hdim (by norm_num) hJ hperp ht hdet hB

/-- Four physical dimensions: null screen coefficient 1/2. -/
theorem c2_raychaudhuri_null_hp_four {γ : ℝ → X} {l : ℝ → E}
    {e J : Fin 2 → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = 4)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    (hperp : ∀ j, ∀ s ∈ I, S.gA γ (vel γ) (J j) s = 0)
    {t : ℝ} (ht : t ∈ I) (hdet : (S.jacobiMatA γ e J t).det ≠ 0)
    (hB : (expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t))ᵀ =
      expTensor (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / 2) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) +
        S.hpRicA γ t) t := by
  simpa using S.c2_raychaudhuri_null_hp hF hdim (by norm_num) hJ hperp ht hdet hB

end LorentzSpacetimeC2
end SingularityLab.Geometry
