import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Q3Spec




set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A compact set causally disconnects the actual C² curve class. -/
def C2CausalDisconnectionBy (K : Set X) : Prop :=
  ∃ p q : ℕ → X,
    Tendsto p atTop (cocompact X) ∧ Tendsto q atTop (cocompact X) ∧
      (∀ n, S.C2Chron (p n) (q n)) ∧
      ∀ n (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
        c a = p n → c b = q n → ∃ t ∈ Icc a b, c t ∈ K

/-- No compact set causally disconnects the actual C² curve class. -/
def C2NoCompactCausalDisconnection : Prop :=
  ∀ K : Set X, IsCompact K → ¬ S.C2CausalDisconnectionBy K







end LorentzSpacetimeC2

end SingularityLab.Geometry
