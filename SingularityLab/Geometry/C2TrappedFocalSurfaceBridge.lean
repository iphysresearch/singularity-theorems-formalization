import SingularityLab.Geometry.C2TrappedFocalEvent

/-!
# Trapped-surface data plus explicit Jacobi/Ricci input

`C2TrappedSurfaceData` supplies the same-spacetime compact carrier, two null normals, an
orthonormal tangent frame, and negative expansions.  The SG34 focal package additionally needs a
surface Jacobi family and a Ricci sign along the chosen null normal.  This module keeps those two
inputs explicit and combines them with the trapped-surface witness to obtain the typed focal-time
versus positive-affine dichotomy.  It does not construct a Jacobi family, a congruence, an embedded
atlas, or a Cauchy projection.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The Jacobi/Ricci input consumed at one trapped carrier point. -/
def C2JacobiRicciAt (x : X) : Prop :=
  ∀ (σ : (Fin 2 → ℝ) → X)
    (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
    (u : Fin 2 → Fin 2 → ℝ),
    σ u₀ = x →
    IsNullNormalSurfaceAt S σ ellPlus u₀ →
    IsNullNormalSurfaceAt S σ ellMinus u₀ →
    IsOrthonormalTangent S σ u₀ u →
    ∃ J : Fin 2 → ℝ → E,
      (∀ t ∈ normalDom S σ ellPlus u₀, 0 ≤ t →
        0 ≤ S.ricA (normalGeo S σ ellPlus u₀) t) ∧
      IsSurfaceJacobi S σ ellPlus u₀ u J

/-- Same-spacetime trapped data with an explicit Jacobi family and Ricci input for each local
trapped normal.  The provider is separate from the geometric trapped-surface witness. -/
structure C2TrappedFocalSurfaceData where
  trapped : C2TrappedSurfaceData S
  dim4 : Module.finrank ℝ E = 2 + 1 + 1
  jacobiRicci : ∀ x ∈ trapped.carrier, C2JacobiRicciAt (S := S) x

/-- Minimal same-spacetime focal witness: one trapped point carries the Jacobi/Ricci input.

The focal consumer below only uses the displayed point, so no all-carrier or all-chart provider is
required at this interface.
-/
structure C2TrappedFocalPointData where
  trapped : C2TrappedSurfaceData S
  dim4 : Module.finrank ℝ E = 2 + 1 + 1
  point : X
  point_mem : point ∈ trapped.carrier
  jacobiRicciAt : C2JacobiRicciAt (S := S) point

/-- Forget the unnecessary universal quantifier in an existing focal provider by selecting one
nonempty trapped point. -/
noncomputable def C2TrappedFocalSurfaceData.toPointData
    (D : C2TrappedFocalSurfaceData (S := S)) :
    C2TrappedFocalPointData (S := S) := by
  classical
  let x : X := Classical.choose D.trapped.nonempty
  have hx : x ∈ D.trapped.carrier := Classical.choose_spec D.trapped.nonempty
  exact
    { trapped := D.trapped
      dim4 := D.dim4
      point := x
      point_mem := hx
      jacobiRicciAt := D.jacobiRicci x hx }

/-- The explicit Jacobi/Ricci provider turns every trapped carrier point into the typed SG34
focal-time/affine dichotomy, while retaining both null-normal and negative-expansion data. -/
theorem C2TrappedFocalSurfaceData.toDichotomy
    (D : C2TrappedFocalSurfaceData (S := S)) {x : X} (hx : x ∈ D.trapped.carrier) :
    ∃ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E),
      σ u₀ = x ∧
      IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
      IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
      IsOrthonormalTangent S σ u₀ u ∧
      nullExpansion S σ ellPlus u₀ u < 0 ∧
      nullExpansion S σ ellMinus u₀ u < 0 ∧
      C2TrappedFocalDichotomy S 2 σ ellPlus u₀ u J := by
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσx, hPlus, hMinus, hu, hθPlus, hθMinus⟩ :=
    D.trapped.local_trapped x hx
  obtain ⟨J, hRic, hJ⟩ :=
    D.jacobiRicci x hx σ ellPlus ellMinus u₀ u hσx hPlus hMinus hu
  have hDich := c2_trapped_focal_dichotomy (S := S) 2 D.dim4 (by norm_num)
    σ ellPlus u₀ u hPlus hu hθPlus hRic J hJ
  exact ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu,
    hθPlus, hθMinus, hDich⟩

/-- The selected-point focal witness produces the same typed SG34 dichotomy. -/
theorem C2TrappedFocalPointData.toDichotomy
    (D : C2TrappedFocalPointData (S := S)) :
    ∃ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E),
      σ u₀ = D.point ∧
      IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
      IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
      IsOrthonormalTangent S σ u₀ u ∧
      nullExpansion S σ ellPlus u₀ u < 0 ∧
      nullExpansion S σ ellMinus u₀ u < 0 ∧
      C2TrappedFocalDichotomy S 2 σ ellPlus u₀ u J := by
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσx, hPlus, hMinus, hu, hθPlus, hθMinus⟩ :=
    D.trapped.local_trapped D.point D.point_mem
  obtain ⟨J, hRic, hJ⟩ :=
    D.jacobiRicciAt σ ellPlus ellMinus u₀ u hσx hPlus hMinus hu
  have hDich := c2_trapped_focal_dichotomy (S := S) 2 D.dim4 (by norm_num)
    σ ellPlus u₀ u hPlus hu hθPlus hRic J hJ
  exact ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu,
    hθPlus, hθMinus, hDich⟩

/-- A pointwise future-orientation selector consumes the affine branch of the typed dichotomy.

LEGACY: the universal `hfuture` premise is inconsistent; see
`c2_legacy_universal_future_false`.  This historical consumer is retained for regression only.
Use `C2SelectedFutureTrappedPoint.finite_end_or_focal` for selected future normal data.

The focal branch is returned as an explicit `C2FocalTimeCertificate`; the affine branch yields
causal incompleteness through the already proved initial-future consumer.  No future orientation is
inferred from the trapped-surface fields, and no SG40 or Q5 construction is performed here.
-/
theorem C2TrappedFocalPointData.to_incomplete_or_focal
    (D : C2TrappedFocalPointData (S := S))
    (hfuture : ∀ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ),
      σ u₀ = D.point →
      IsNullNormalSurfaceAt S σ ellPlus u₀ →
      IsNullNormalSurfaceAt S σ ellMinus u₀ →
      IsOrthonormalTangent S σ u₀ u →
      S.IsFutureVecC2 (σ u₀) (ellPlus u₀)) :
    (¬ S.C2IsCausallyComplete) ∨
      ∃ (σ : (Fin 2 → ℝ) → X)
        (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
        (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E),
        σ u₀ = D.point ∧
        IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
        IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
        IsOrthonormalTangent S σ u₀ u ∧
        nullExpansion S σ ellPlus u₀ u < 0 ∧
        nullExpansion S σ ellMinus u₀ u < 0 ∧
        Nonempty (C2FocalTimeCertificate (S := S) 2 σ ellPlus u₀ u J) := by
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu,
      hθPlus, hθMinus, hDich⟩ := D.toDichotomy
  rcases hDich with hfocus | haffine
  · exact Or.inr ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus, hu,
      hθPlus, hθMinus, ⟨hfocus⟩⟩
  · have hfuture₀ := hfuture σ ellPlus ellMinus u₀ u hσx hPlus hMinus hu
    exact Or.inl (c2_affine_obstruction_not_complete_of_initial_future
      (S := S) σ ellPlus u₀ u hPlus haffine hfuture₀)

end LorentzSpacetimeC2

end SingularityLab.Geometry
