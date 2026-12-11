import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPCurveClassLocal
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Q3Spec



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}





variable (S)

/-- Original smooth timelike endpoint chronology, with actual nonzero future
velocity INCLUDING both endpoints. No finite-PW conclusion appears here. -/
def C2HPChronEndpoint (x y : X) : Prop :=
  ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧ σ a = x ∧ σ b = y

/-- PRIMARY HP continuous limiting causal curve endpoint relation. The actual
curve lives on a closed connected compact interval; a=b genuinely allows the
singleton reflexive case. No finite-PW endpoint assertion is a field. -/
def C2HPCausEndpoint (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), a ≤ b ∧ S.C2HPCausalCurveOn c (Icc a b) ∧
    c a = x ∧ c b = y

def C2HPIsChronological : Prop := ∀ x : X, ¬ S.C2HPChronEndpoint x x

def C2HPIsAchronal (Z : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ¬ S.C2HPChronEndpoint x y




def C2HPEFut (Z : Set X) : Set X :=
  {y | (∃ x ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ x ∈ Z, S.C2HPChronEndpoint x y}

def C2HPEPast (Z : Set X) : Set X :=
  {x | (∃ y ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ y ∈ Z, S.C2HPChronEndpoint x y}

def C2HPIsFutureTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEFut Z)

def C2HPIsPastTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEPast Z)

variable {S}























end LorentzSpacetimeC2
end SingularityLab.Geometry
