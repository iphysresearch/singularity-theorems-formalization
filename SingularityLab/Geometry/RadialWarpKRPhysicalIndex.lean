-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpKRFailure

/-! Production physical-index dictionary, 2026-11-26.
Module: SingularityLab.Geometry.RadialWarpKRPhysicalIndex.
Actual parallel-field calculations are imported from RadialWarpKRFailure.
This exposes actual covDA/Riem index integrals on the THREE smooth branches;
no derivative of the global kinked hat is asserted at a knot.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.Analysis.KRHat
open Set MeasureTheory intervalIntegral

theorem hatIndex_congr_segment {k q : ℝ→ℝ} {A D δ : ℝ}
    (hδ : 0<δ) (hgap : A+δ ≤ D-δ) (heq : ∀t∈Icc A D,k t=q t) :
    hatIndex k A D δ=hatIndex q A D δ := by
  have hcell (i : Fin 3) (x y : ℝ) (hxy : x ≤ y) (hs : Icc x y⊆Icc A D) :
      scalarIndex k (hatBranches A D δ i) (hatJets δ i) x y=
        scalarIndex q (hatBranches A D δ i) (hatJets δ i) x y := by
    unfold scalarIndex
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hxy] at ht
    dsimp only
    rw [heq t (hs ht)]
  unfold hatIndex index3
  rw [hcell 0 A (A+δ) (by linarith) (by intro t ht;constructor <;> linarith [ht.1,ht.2]),
      hcell 1 (A+δ) (D-δ) hgap (by intro t ht;constructor <;> linarith [ht.1,ht.2]),
      hcell 2 (D-δ) D (by linarith) (by intro t ht;constructor <;> linarith [ht.1,ht.2])]
end SingularityLab.Analysis.KRHat

namespace SingularityLab.Geometry.RadialWarp.G2Strict.KRComparison
open Set MeasureTheory intervalIntegral
open SingularityLab.Analysis.KRHat
open Minkowski (E4)
attribute [local instance] SingularityLab.Geometry.RadialWarp.G2Strict.carrier_nonempty

/-- Genuine original geometry. V may have a null-tangent component. -/
theorem actual_scalar_branch_density (V : ℝ→E4) {t : ℝ}
    (hpar : S.ParallelAt γ V t) (hunit : S.gA γ V V t=1)
    {f : ℝ→ℝ} {v : ℝ} (hf : HasDerivAt f v t) :
    S.indexDensity γ (fun s=>f s • V s) t=v^2-actualPotential V t*(f t)^2 := by
  have hd : S.covDA γ (fun s=>f s • V s) t=v • V t := by
    rw [S.covDA_fsmul hf.differentiableAt hpar.1,hf.deriv,hpar.2,smul_zero,add_zero]
  have hR : S.riemA γ (fun s=>f s • V s) (vel γ) (vel γ) t=
      f t • S.riemA γ V (vel γ) (vel γ) t := by
    change (S.met (γ t)).riemOp _ _ _ (f t • V t)=_
    rw [map_smul]
    rfl
  unfold LorentzSpacetimeC2.indexDensity LorentzSpacetimeC2.gA
  rw [hd,hR]
  unfold actualPotential
  simp only [LorentzSpacetimeC2.gA] at hunit ⊢
  rw [(S.met (γ t)).symm (S.met_mem_U (γ t))
    (f t • S.riemA γ V (vel γ) (vel γ) t) (f t • V t)]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,hunit]
  ring

/-- Original piecewise-smooth index form; the original hat is continuous at both
interfaces. The three integrals use actual covariant derivatives and Riemann. -/
noncomputable def actualHatIndex (V : ℝ→E4) (A D δ : ℝ) : ℝ :=
  S.indexForm γ (fun t=>hatBranches A D δ 0 t • V t) A (A+δ)+
  S.indexForm γ (fun t=>hatBranches A D δ 1 t • V t) (A+δ) (D-δ)+
  S.indexForm γ (fun t=>hatBranches A D δ 2 t • V t) (D-δ) D

theorem actualHatIndex_eq_scalar (V : ℝ→E4) {A D δ : ℝ}
    (hδ : 0<δ) (hgap : A+δ ≤ D-δ)
    (hpar : S.IsParallelAlong γ V (Icc A D))
    (hunit : ∀t∈Icc A D,S.gA γ V V t=1) :
    actualHatIndex V A D δ=hatIndex (actualPotential V) A D δ := by
  have hcell (i : Fin 3) (x y : ℝ) (hxy : x ≤ y) (hs : Icc x y⊆Icc A D) :
      S.indexForm γ (fun t=>hatBranches A D δ i t • V t) x y=
        scalarIndex (actualPotential V) (hatBranches A D δ i) (hatJets δ i) x y := by
    unfold LorentzSpacetimeC2.indexForm scalarIndex
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact actual_scalar_branch_density V (hpar t (hs ht)) (hunit t (hs ht))
      (hat_branches_jet A D δ i t)
  unfold actualHatIndex hatIndex index3
  rw [hcell 0 A (A+δ) (by linarith) (by intro t ht;constructor <;> linarith [ht.1,ht.2]),
      hcell 1 (A+δ) (D-δ) hgap (by intro t ht;constructor <;> linarith [ht.1,ht.2]),
      hcell 2 (D-δ) D (by linarith) (by intro t ht;constructor <;> linarith [ht.1,ht.2])]

/-- Strict positivity for every actual parallel Lorentz-unit perpendicular field
on exactly the hat's original finite segment. No global field extension needed. -/
theorem actual_segment_hat_physical_positive (V : ℝ→E4) {A D δ : ℝ}
    (hδ : 0<δ) (hgap : A+δ ≤ D-δ)
    (hpar : S.IsParallelAlong γ V (Icc A D))
    (hperp : ∀t∈Icc A D,S.gA γ (vel γ) V t=0)
    (hunit : ∀t∈Icc A D,S.gA γ V V t=1) :
    0<actualHatIndex V A D δ := by
  have hAD : A ≤ D:=by linarith
  obtain ⟨φ,hφ⟩:=actualPotential_model_segment V hAD hpar hperp hunit
  rw [actualHatIndex_eq_scalar V hδ hgap hpar hunit,
    hatIndex_congr_segment hδ hgap hφ]
  exact pulseScalar_hat_positive ControlProfile.pulseLength φ
    actualR_continuous ControlledTube.canonicalEffectiveR_pos hδ hgap

end SingularityLab.Geometry.RadialWarp.G2Strict.KRComparison
