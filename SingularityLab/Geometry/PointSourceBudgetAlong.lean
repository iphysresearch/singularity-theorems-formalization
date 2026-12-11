import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.Geometry.NullPlateauBudget

/-!
# SG-09 A: point-source finite-window conjugate criterion

Along an actual null geodesic with a parallel null frame and a point-source Jacobi family
(`J_j(a) = 0`, `D J_j(a) = e_j(a)`), a **single** finite window `[t₁, t₁+2R]` of negative index
cost below the expansion at `t₁` gives a genuine conjugate point of the source parameter `a`:

* `conjugate_of_budget_null_along` (main): `a < t₁`, `R > 0`, `Icc t₁ (t₁+2R) ⊆ I`,
  `det A(t₁) ≠ 0` and `J₂(Ric(γ',γ'), t₁, R) < −θ(t₁)` give `a < b`, `b ≤ t₁ + 2R` and
  `S.IsConjugateAlong γ I a b`.  **No sign of `θ(t₁)` beyond the budget itself is assumed, no
  half-line condition is used, and `A` is never inverted at the source `a`** (where `A(a) = 0`).
* `exists_conjugate_of_pointBudget_along`: the same with the window supplied by
  `PlateauFocusingBudget`.

Proof chain: the point-source initial data give `A(a) = 0`, `P(a) = I` and zero Wronskian at `a`
(`point_source_matricesA`); Jacobi orthogonality propagates to `t₁` (`IsJacobiAlong.perp`);
Wronskian conservation on the open preconnected domain gives zero Wronskian at `t₁`
(`wronskian_const`); the SG-08 finite-window criterion `exists_det_zero_null_budget_along`
degenerates the screen tensor at some `t₁ < b ≤ t₁ + 2R`; the original bridge
`conjugate_of_det_zero_null_along` turns that degeneration into `(a,b)` conjugate.  The domain
relation between `a` and the window is the preconnectedness of the geodesic domain only.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **SG-09 A: point-source finite-window conjugate criterion.**  Point-source screen data at `a`
(`J_j(a) = 0`, `D J_j(a) = e_j(a)`), an invertible screen tensor at some `t₁ > a`, the closed
window `[t₁,t₁+2R]` inside the domain and the finite-window inequality
`J₂(Ric(γ',γ'),t₁,R) < −θ(t₁)` give a conjugate point `b` of `a` with `t₁ < b ≤ t₁ + 2R`. -/
theorem conjugate_of_finiteWindow_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {a t₁ R : ℝ} (ha : a ∈ I) (hat₁ : a < t₁) (hR : 0 < R)
    (hsub : Icc t₁ (t₁ + 2 * R) ⊆ I)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hJc : indexCost 2 (S.ricA γ) t₁ R <
      -theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁)) :
    ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := hF.geod
  have ht₁ : t₁ ∈ I := hsub ⟨le_rfl, by linarith⟩
  -- point-source initial data: `A(a) = 0`, `P(a) = I`, perpendicularity at `a`
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp_k a ha j
  have hperp := fun j {t : ℝ} (ht : t ∈ I) => IsJacobiAlong.perp S hγ (hJ j) ha (hp0 j) (hp1 j) ht
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  -- Wronskian conservation from `a` to `t₁`; it vanishes at `a`
  have hW1 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 := by
    rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht₁ ha, hAa, hPa]; simp [wronskian]
  -- the SG-08 finite-window criterion on `[t₁, t₁+2R]`
  obtain ⟨b, hb, hbR, hdet⟩ := S.exists_det_zero_null_budget_along hF hJ hR hsub
    (fun j => (hperp j ht₁).1) (fun j => (hperp j ht₁).2) h1 hW1 hJc
  exact ⟨b, hb, hbR,
    S.conjugate_of_det_zero_null_along hF hdim hJ ha (hsub ⟨hb.le, hbR⟩) (hat₁.trans hb) hJa hDJa hdet⟩

/-- **SG-09 A, existence form**: the finite budget at `t₁` alone (no preassigned width) gives a
conjugate point of `a` inside the corresponding window. -/
theorem exists_conjugate_of_pointBudget_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {a t₁ : ℝ} (ha : a ∈ I) (hat₁ : a < t₁) (hsub : Ici t₁ ⊆ I)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hbud : PlateauFocusingBudget 2 (S.ricA γ) t₁
      (theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁))) :
    ∃ R, 0 < R ∧ ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b := by
  obtain ⟨R, hR, hJc⟩ := hbud
  obtain ⟨b, hb, hbR, hconj⟩ := S.conjugate_of_finiteWindow_null_along hF hJ ha hat₁ hR
    (fun t ht => hsub ht.1) hJa hDJa h1 hJc
  exact ⟨R, hR, b, hb, hbR, hconj⟩

end LorentzSpacetime

end SingularityLab.Geometry
