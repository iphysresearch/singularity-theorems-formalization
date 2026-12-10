import SingularityLab.Geometry.C2WholeLineScalarBridge
import SingularityLab.Geometry.C2TidalSixCriterion
import SingularityLab.Geometry.C2FiniteTimelikeTidalConjugate

/-! Transparent complete-line scalar OR actual six-matrix curvature data. The cutoff and frequency are fixed globally before Jacobi solutions. This is the whole-line layer, not the missing surface/cone boundary budget. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.G3WholeLine
open Set Matrix MatrixODE P07PlusSpec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- Actual 2×2 principal block in a full THREE-dimensional timelike normal frame. -/
noncomputable def timelikeScreenTwoTidal (S : LorentzSpacetimeC2 E X)
    (γ : ℝ → X) (e : Fin 3 → ℝ → E) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => S.tidalA γ e t i.castSucc j.castSucc

def NegSixTimelike (S : LorentzSpacetimeC2 E X) (χ : ℝ → ℝ) (ω : ℝ) (γ : ℝ → X) : Prop :=
  ∃ (e : Fin 3 → ℝ → E) (a b : ℝ), S.IsTimelikeFrameAlong γ e univ ∧ a < b ∧
    ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (timelikeScreenTwoTidal S γ e) χ a b ω *ᵥ c) < 0

def NegSixNull (S : LorentzSpacetimeC2 E X) (χ : ℝ → ℝ) (ω : ℝ) (γ : ℝ → X) : Prop :=
  ∃ (l : ℝ → E) (e : Fin 2 → ℝ → E) (a b : ℝ),
    S.IsNullFrameAlong γ l e univ ∧ a < b ∧
    ∃ c : TidalSix → ℝ, c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ c) < 0

/-- The scalar OR matrix is chosen independently for EACH actual complete test line. -/
def WholeLineMix (S : LorentzSpacetimeC2 E X) (χ : ℝ → ℝ) (ω : ℝ) : Prop :=
  (∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ →
    (∀ t, S.C2TimelikeAt (γ t) (vel γ t)) →
    (∀ t, S.gA γ (vel γ) (vel γ) t = -1) →
      PlateauAverageNonneg (S.ricA γ) ∨ NegSixTimelike S χ ω γ) ∧
  (∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ →
    (∀ t, S.C2ConeAt (γ t) (vel γ t)) →
    (∀ t, S.gA γ (vel γ) (vel γ) t = 0) →
      PlateauAverageNonneg (S.ricA γ) ∨ NegSixNull S χ ω γ)

/-- Both old averages enter through the scalar LEFT branches; no NCC is added. -/
theorem scalarAverageInputs_wholeLineMix (S : LorentzSpacetimeC2 E X)
    (hT : S.C2UnitTimelikePlateauAverage) (hN : S.C2NullHalfLinePlateauAverage)
    (χ : ℝ → ℝ) (ω : ℝ) : WholeLineMix S χ ω := by
  constructor
  · intro γ hG hTγ hunit
    exact Or.inl (hT γ hG hTγ hunit)
  · intro γ hG hC hnull
    exact Or.inl (S.c2_null_half_to_full_average hG hC hnull (hN γ hG hC hnull))

theorem newFixed_toC2_wholeLineMix (S : LorentzSpacetime E X)
    (hnew : NewFixed S) (χ : ℝ → ℝ) (ω : ℝ) : WholeLineMix S.toC2 χ ω := by
  obtain ⟨hT, hN⟩ := S.newFixed_toC2_scalarAverageInputs hnew
  exact scalarAverageInputs_wholeLineMix S.toC2 hT hN χ ω

theorem oldFixed_toC2_wholeLineMix (S : LorentzSpacetime E X)
    (hold : OldFixed S) (χ : ℝ → ℝ) (ω : ℝ) : WholeLineMix S.toC2 χ ω :=
  newFixed_toC2_wholeLineMix S (p07Plus_old_to_new S hold) χ ω

end SingularityLab.Geometry.G3WholeLine
