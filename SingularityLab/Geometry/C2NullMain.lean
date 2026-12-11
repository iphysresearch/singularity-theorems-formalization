import SingularityLab.Geometry.C2NullScreen

/-!
# SG-25 §5: the general null main root

Interior conjugate pair `a ≤ t₀ < t₁ < b` along a null geodesic (non-zero null at `t₀`, future on
`[a,b]`): the null screen gives `α > 0`, an actual parallel `P` with `P(t₁) = −D_tJ(t₁)` gives the
null broken field `V₀ = 0`, `V₁ = J + εW`, `V₂ = εW` with negative total index, the actual parallel
`L` is constructed from the normalized time field at `γ t₀`, and the correction bridge gives three
actual corrected `C¹` future-timelike pieces (the `V₀ = 0` piece is corrected by `Z₀` too; no
uncorrected null piece is prepended).  Piecewise `C¹` only.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- **§5 general null main root** (`NullConjugateConnection`). -/
theorem nullConjugateConnection : SG25Spec.NullConjugateConnection (E := E) (X := X) := by
  intro S γ I a b t₀ t₁ hγ habI hat₀ ht₁b hconj hv0 hnull0 hfut
  obtain ⟨-, ht₀I, ht₁I, h01, J, hJ, hJ0, hP0, hJ1⟩ := hconj
  have hab : a < b := by linarith
  have hbI : b ∈ I := habI ⟨hab.le, le_rfl⟩
  obtain ⟨hNI, -, -, -, -⟩ :=
    nullConjugateScreen S γ I t₀ t₁ J hγ ht₀I ht₁I h01 hJ hJ0 hP0 hJ1 hv0 hnull0
  obtain ⟨P, hP, hPt⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  obtain ⟨-, -, hJC, -, hWC, horthJW, hW0, hWb, -, -, -, hquad⟩ :=
    nullBrokenIndex S γ I t₀ t₁ b J P hγ ht₀I hbI h01 ht₁b hJ hJ0 hP0 hJ1 hv0 hnull0 hP hPt
  set W := conjCorrector P t₀ t₁ b with hW_def
  set ε := conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
    (S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b) with hε_def
  obtain ⟨hsum, hneg⟩ := hquad ε
  have hIneg : S.indexForm γ (fun _ => (0 : E)) a t₀ +
      S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ + S.indexForm γ (fun t => ε • W t) t₁ b < 0 := by
    rw [S.indexForm_zero_field, zero_add, hsum]; exact hneg rfl
  have hV1C : C1Along γ (fun t => J t + ε • W t) I := c1Along_add_smul hJC hWC ε
  have hV2C : C1Along γ (fun t => ε • W t) I := c1Along_smul hWC ε
  have ho1 : ∀ t ∈ I, S.gA γ (fun t => J t + ε • W t) (vel γ) t = 0 := fun t ht => by
    have h1 := (horthJW t ht).1
    have h2 := (horthJW t ht).2
    simp only [gA] at h1 h2 ⊢
    rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1, h2]
    ring
  have ho2 : ∀ t ∈ I, S.gA γ (fun t => ε • W t) (vel γ) t = 0 := fun t ht => by
    have h2 := (horthJW t ht).2
    simp only [gA] at h2 ⊢
    rw [map_smul, _root_.smul_apply, smul_eq_mul, h2, mul_zero]
  have ho0 : ∀ t ∈ I, S.gA γ (fun _ => (0 : E)) (vel γ) t = 0 := fun t _ => by
    simp [gA]
  have hV1t₀ : J t₀ + ε • W t₀ = 0 := by rw [hJ0, hW0, smul_zero, add_zero]
  have hV12 : J t₁ + ε • W t₁ = ε • W t₁ := by rw [hJ1, zero_add]
  have hV2b : ε • W b = 0 := by rw [hWb, smul_zero]
  -- the internal parallel `L` from the normalized time field at `γ t₀`
  have ht₀ab : t₀ ∈ Icc a b := ⟨hat₀, by linarith⟩
  have hx : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ < 0 := by
    rw [S.gA_comm]; exact hfut t₀ ht₀ab
  obtain ⟨L, hL, hLt₀⟩ := S.exists_parallelAlong hγ ht₀I
    ((-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀)⁻¹) • S.timeVecC2 (γ t₀))
  have hLg0 : S.gA γ (vel γ) L t₀ = -1 := by
    have hne0 : S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ ≠ 0 := hx.ne
    have hlin : S.gA γ (vel γ) L t₀ = (-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀)⁻¹) *
        S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀ := by
      show (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (L t₀) = _
      rw [hLt₀, map_smul, smul_eq_mul]
      rfl
    rw [hlin, neg_mul, inv_mul_cancel₀ hne0]
  have hLg : ∀ t ∈ I, S.gA γ (vel γ) L t = -1 := fun t ht => by
    rw [S.gA_vel_parallel_eq hγ hL ht₀I ht, hLg0]
  have hbridge := nullCorrectionBridge S γ I (fun _ => (0 : E)) (fun t => J t + ε • W t)
    (fun t => ε • W t) L a t₀ t₁ b hγ hab habI hat₀ h01.le ht₁b.le
    (fun t ht => (hNI t (habI ht)).1) (fun t ht => (hNI t (habI ht)).2) hfut
    c1Along_zero_field hV1C hV2C ho0 ho1 ho2 rfl hV1t₀.symm hV12 hV2b hIneg hL hLg
  exact ⟨fun _ => (0 : E), fun t => J t + ε • W t, fun t => ε • W t, L, fun _ => rfl, hV1C, hV2C,
    fun t ht => ⟨ho1 t ht, ho2 t ht⟩, hV1t₀, hV12, hV2b, hIneg, hL, hLt₀, hLg, hbridge⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
