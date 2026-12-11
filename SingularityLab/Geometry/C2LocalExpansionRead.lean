import SingularityLab.Geometry.C2FixedScaleFocalInput

/-!
# Actual local expansion readings and their C⁰ regularity

The two-dimensional inverse-Gram formula contracts the actual covariant surface Hessian with
the normal value. C² geometry proves joint continuity in parameter and normal value, and the
Weingarten identity identifies it with SG32 expansion at an orthonormal surface point.
The local strict negative margin is proved. Parameter/ambient-chart invariance and a global
expansion function with a uniform compact-carrier margin remain separate obligations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- Actual induced Gram matrix of a frozen parameter frame. -/
noncomputable def surfaceGramRead (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => M.g (φ u) (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j))

/-- Actual normal contraction of the covariant surface Hessian; the normal is only a value,
so no derivative of a possibly merely continuous global normalization is used. -/
noncomputable def surfaceSecondRead (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (n : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => M.g (φ u) n (fderiv ℝ (fderiv ℝ φ) u (b i) (b j) +
    M.Γ (φ u) (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j)))

/-- The explicit two-dimensional inverse-Gram trace of the actual contracted Hessian.
It is a local chart reading; chart/parameter invariance is a separate geometric proof. -/
noncomputable def surfaceExpansionRead (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (n : E) : ℝ :=
  let G := M.surfaceGramRead φ b u;
  let H := M.surfaceSecondRead φ b u n;
  -(G 1 1 * H 0 0 - G 0 1 * H 1 0 - G 1 0 * H 0 1 + G 0 0 * H 1 1) /
    (G 0 0 * G 1 1 - G 0 1 * G 1 0)

theorem continuousAt_surfaceGramRead {φ : (Fin 2 → ℝ) → E}
    (b : Fin 2 → Fin 2 → ℝ) {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hx : φ u ∈ M.U) :
    ContinuousAt (M.surfaceGramRead φ b) u := by
  have hg := (M.contDiffAt_g hx).continuousAt.comp_of_eq hφ.continuousAt rfl
  have hD := hφ.continuousAt_fderiv (by norm_num)
  exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (hg.clm_apply (hD.clm_apply continuousAt_const)).clm_apply
      (hD.clm_apply continuousAt_const)

theorem continuousAt_surfaceSecondRead_entry {φ : (Fin 2 → ℝ) → E}
    (b : Fin 2 → Fin 2 → ℝ) {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hx : φ u ∈ M.U) (n : E) (i j : Fin 2) :
    ContinuousAt (fun p : (Fin 2 → ℝ) × E => M.surfaceSecondRead φ b p.1 p.2 i j) (u, n) := by
  have hφp : ContinuousAt (fun p : (Fin 2 → ℝ) × E => φ p.1) (u, n) :=
    hφ.continuousAt.comp_of_eq continuousAt_fst rfl
  have hg := (M.contDiffAt_g hx).continuousAt.comp_of_eq hφp rfl
  have hΓ := (M.contDiffAt_Γ hx).continuousAt.comp_of_eq hφp rfl
  have hD : ContinuousAt (fun p : (Fin 2 → ℝ) × E => fderiv ℝ φ p.1) (u, n) :=
    (hφ.continuousAt_fderiv (by norm_num)).comp_of_eq continuousAt_fst rfl
  have hH : ContinuousAt (fun p : (Fin 2 → ℝ) × E =>
      fderiv ℝ (fderiv ℝ φ) p.1) (u, n) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)).comp_of_eq
      continuousAt_fst rfl
  have hHi := (hH.clm_apply (continuousAt_const (y := b i))).clm_apply
    (continuousAt_const (y := b j))
  have hGi := (hΓ.clm_apply (hD.clm_apply (continuousAt_const (y := b i)))).clm_apply
    (hD.clm_apply (continuousAt_const (y := b j)))
  exact (hg.clm_apply continuousAt_snd).clm_apply (hHi.fun_add hGi)

theorem continuousAt_surfaceExpansionRead {φ : (Fin 2 → ℝ) → E}
    (b : Fin 2 → Fin 2 → ℝ) {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hx : φ u ∈ M.U)
    (hdet : M.surfaceGramRead φ b u 0 0 * M.surfaceGramRead φ b u 1 1 -
      M.surfaceGramRead φ b u 0 1 * M.surfaceGramRead φ b u 1 0 ≠ 0) (n : E) :
    ContinuousAt (fun p : (Fin 2 → ℝ) × E => M.surfaceExpansionRead φ b p.1 p.2) (u, n) := by
  have hGbase := M.continuousAt_surfaceGramRead b hφ hx
  have hG (i j : Fin 2) : ContinuousAt (fun p : (Fin 2 → ℝ) × E =>
      M.surfaceGramRead φ b p.1 i j) (u, n) :=
    (continuousAt_pi.1 (continuousAt_pi.1 hGbase i) j).comp_of_eq continuousAt_fst rfl
  have hH := M.continuousAt_surfaceSecondRead_entry b hφ hx n
  exact (((((hG 1 1).fun_mul (hH 0 0)).fun_sub ((hG 0 1).fun_mul (hH 1 0))).fun_sub
    ((hG 1 0).fun_mul (hH 0 1))).fun_add ((hG 0 0).fun_mul (hH 1 1))).neg.div
      (((hG 0 0).fun_mul (hG 1 1)).fun_sub ((hG 0 1).fun_mul (hG 1 0))) hdet

theorem surfaceExpansionRead_of_gram_eq_one {φ : (Fin 2 → ℝ) → E}
    {b : Fin 2 → Fin 2 → ℝ} {u : Fin 2 → ℝ}
    (hG : M.surfaceGramRead φ b u = 1) (n : E) :
    M.surfaceExpansionRead φ b u n =
      -(M.surfaceSecondRead φ b u n 0 0 + M.surfaceSecondRead φ b u n 1 1) := by
  dsimp only [surfaceExpansionRead]
  rw [hG]
  norm_num [Matrix.one_apply]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace SG32Spec

variable (S : LorentzSpacetimeC2 E X) {σ : (Fin 2 → ℝ) → X}
  {ell : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ} {b : Fin 2 → Fin 2 → ℝ}

theorem surfaceGramRead_eq_one (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceGramRead (surfRead (E := E) σ u₀) b u₀ = 1 := by
  ext i j
  exact hb i j

/-- The local inverse-Gram expression is the actual SG32 expansion at an orthonormal surface
point. This uses the proved Weingarten identity, not derivatives of a normalized field. -/
theorem surfaceExpansionRead_eq_nullExpansion (hell : IsNullNormalSurfaceAt S σ ell u₀)
    (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀) b u₀ (ell u₀) =
      nullExpansion S σ ell u₀ b := by
  rw [(S.met (σ u₀)).surfaceExpansionRead_of_gram_eq_one (surfaceGramRead_eq_one S hb)]
  simp only [nullExpansion, Matrix.trace, Matrix.diag, Fin.sum_univ_two, chiMat,
    chiForm_eq S hell]
  change -(nullSecondFF S σ ell u₀ (b 0) (b 0) + nullSecondFF S σ ell u₀ (b 1) (b 1)) =
    -nullSecondFF S σ ell u₀ (b 0) (b 0) + -nullSecondFF S σ ell u₀ (b 1) (b 1)
  ring

/-- Actual local C⁰ regularity jointly in surface parameter and normal value, from C² geometry.
This is a fixed-chart reading; no global expansion invariance is asserted. -/
theorem continuousAt_surfaceExpansionRead (hell : IsNullNormalSurfaceAt S σ ell u₀)
    (hb : IsOrthonormalTangent S σ u₀ b) (n : E) :
    ContinuousAt (fun p : (Fin 2 → ℝ) × E =>
      (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀) b p.1 p.2) (u₀, n) := by
  apply (S.met (σ u₀)).continuousAt_surfaceExpansionRead b hell.2.1 (S.met_mem_U (σ u₀)) _ n
  rw [surfaceGramRead_eq_one S hb]
  norm_num [Matrix.one_apply, Fin.ext_iff]

/-- Strict negativity of an actual SG32 expansion has a genuine local quantitative margin
in the displayed parameter/normal-value chart. It is not a global uniform ε theorem. -/
theorem exists_local_surfaceExpansion_margin (hell : IsNullNormalSurfaceAt S σ ell u₀)
    (hb : IsOrthonormalTangent S σ u₀ b) (hneg : nullExpansion S σ ell u₀ b < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : (Fin 2 → ℝ) × E in 𝓝 (u₀, ell u₀),
      (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀) b p.1 p.2 ≤ -ε := by
  let ε : ℝ := -(nullExpansion S σ ell u₀ b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hbound : (S.met (σ u₀)).surfaceExpansionRead
      (surfRead (E := E) σ u₀) b u₀ (ell u₀) < -ε := by
    rw [surfaceExpansionRead_eq_nullExpansion S hell hb]
    dsimp [ε]
    linarith
  have hlocal : ∀ᶠ p : (Fin 2 → ℝ) × E in 𝓝 (u₀, ell u₀),
      (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀) b p.1 p.2 < -ε :=
    (continuousAt_surfaceExpansionRead S hell hb (ell u₀)).eventually (gt_mem_nhds hbound)
  exact ⟨ε, hε, hlocal.mono fun _ h => h.le⟩

end SG32Spec
end SingularityLab.Geometry
