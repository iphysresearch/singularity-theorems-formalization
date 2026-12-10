import SingularityLab.Geometry.C2TidalScreenGauge

/-! Arbitrary differentiable tangent shifts of a null-screen representative.
Their true derivatives are tangent, rather than zero. Their physical index
is the same, and the finite six-matrix still computes that physical index. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2ScreenRepresentative_covDA {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    (i : Fin 2) {η : ℝ → ℝ} {r t : ℝ} (ht : t ∈ I) (hη : HasDerivAt η r t) :
    S.covDA γ (fun s => e i s + η s • vel γ s) t = r • vel γ t := by
  have hk := hF.geod.parallel_vel S t ht
  have hηk : AlongDiffAt γ (fun s : ℝ => η s • vel (E := E) γ s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact hη.differentiableAt.smul hk.1
  change S.covDA γ (e i + (fun s : ℝ => η s • vel (E := E) γ s)) t = _
  rw [S.covDA_add (hF.parallel i t ht).1 hηk,
    (hF.parallel i t ht).2, S.covDA_fsmul hη.differentiableAt hk.1, hη.deriv, hk.2]
  simp

theorem c2ScreenRepresentative_perp {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    (η : Fin 2 → ℝ → ℝ) {t : ℝ} (ht : t ∈ I) (i : Fin 2) :
    S.gA γ (vel γ) (fun s => e i s + η i s • vel γ s) t = 0 := by
  have hp := hF.perp_k t ht i
  have hk := hF.null t ht
  simp only [gA] at hp hk
  simp [gA, map_add, map_smul, hp, hk]

theorem c2ScreenRepresentative_orthonormal {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    (η : Fin 2 → ℝ → ℝ) {t : ℝ} (ht : t ∈ I) (i j : Fin 2) :
    S.gA γ (fun s => e i s + η i s • vel γ s)
      (fun s => e j s + η j s • vel γ s) t = if i = j then 1 else 0 := by
  have hki := hF.perp_k t ht i
  have hkj := hF.perp_k t ht j
  have hkk := hF.null t ht
  have hij := hF.orthonormal t ht i j
  simp only [gA] at hki hkj hkk hij ⊢
  have hik : (S.met (γ t)).g (chartAt E (γ t) (γ t)) (e i t) (vel γ t) = 0 := by
    rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
    exact hki
  simp [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hki, hkj, hkk, hij, hik]

theorem c2ScreenLift_representative_eq (γ : ℝ → X) (e : Fin 2 → ℝ → E)
    (η : Fin 2 → ℝ → ℝ) (w : ℝ → Fin 2 → ℝ) :
    c2ScreenLift (fun i s => e i s + η i s • vel γ s) w =
      fun s => c2ScreenLift e w s + (w s 0 * η 0 s + w s 1 * η 1 s) • vel γ s := by
  funext t
  simp [c2ScreenLift, smul_add, add_smul, smul_smul]
  abel

theorem c2ScreenLift_representative_indexForm {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {e : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l e I)
    (η : Fin 2 → ℝ → ℝ) {w w' : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hw : ∀ t ∈ Icc a b, HasVDerivAt w (w' t) t)
    (hη : ∀ i t, t ∈ Icc a b → DifferentiableAt ℝ (η i) t) :
    S.indexForm γ (c2ScreenLift (fun i s => e i s + η i s • vel γ s) w) a b =
      S.indexForm γ (c2ScreenLift e w) a b := by
  rw [c2ScreenLift_representative_eq]
  apply c2ScreenLift_indexForm_gauge hF hab hsub hw
  intro t ht
  exact (((hw t ht 0).differentiableAt.mul (hη 0 t ht)).add
    ((hw t ht 1).differentiableAt.mul (hη 1 t ht)))

/-- The same finite matrix is the ACTUAL index in any differentiable
screen representative. No false full-parallel claim is made. -/
theorem c2_tidalSixMatrix_physical_representative_index
    {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (η : Fin 2 → ℝ → ℝ)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hη : ∀ i t, t ∈ Icc a b → DifferentiableAt ℝ (η i) t)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ c) =
      S.indexForm γ (c2ScreenLift (fun i s => e i s + η i s • vel γ s)
        (finiteTestField (tidalSixBasis χ a b ω) c)) a b := by
  have hc1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hd : ∀ s, HasDerivAt χ (deriv χ s) s :=
    fun s => (hc1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hw : ∀ t ∈ Icc a b, HasVDerivAt (finiteTestField (tidalSixBasis χ a b ω) c)
      (finiteTestField (tidalSixBasisPrime χ (deriv χ) a b ω) c t) t :=
    fun t _ => finiteTestField_deriv (fun i => tidalSixBasis_hasDerivAt hd a b ω i t) c
  rw [c2ScreenLift_representative_indexForm hF η hab.le hsub hw hη]
  exact c2_tidalSixMatrix_physical_index hF hab hsub hχ ω c

theorem c2ScreenLift_representative_zero {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (η : Fin 2 → ℝ → ℝ) {w : ℝ → Fin 2 → ℝ} {t : ℝ} (hw : w t = 0) :
    c2ScreenLift (fun i s => e i s + η i s • vel γ s) w t = 0 := by
  simp [c2ScreenLift, hw]

end LorentzSpacetimeC2
end SingularityLab.Geometry
