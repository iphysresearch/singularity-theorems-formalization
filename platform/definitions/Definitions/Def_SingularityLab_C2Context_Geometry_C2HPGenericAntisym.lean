import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPConvention




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec

namespace HPConvention

variable {A : Type*}

/-- Independent half-weight antisymmetrization in the first and last pairs.
The operation is metric-independent and is defined on an arbitrary raw F. -/
noncomputable def doubleAntisym (F : A → A → A → A → ℝ) (a b e f : A) : ℝ :=
  (F a b e f - F b a e f - F a b f e + F b a f e) / 4



end HPConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-- Actual unantisymmetrized product k_a R_bcde k_f k^c k^d.
The free slots are a,b,e,f.  Both contracted slots are the same actual T. -/
noncomputable def hpGenericRaw (x T a b e f : E) : ℝ :=
  M.hpG x T a * M.hpLoweredRiem x b T T e * M.hpG x T f

/-- The actual normalized tensor in HP 1970 (3.10), obtained by applying the
independent generic double-antisymmetrization operation to the raw product. -/
noncomputable def hpGenericAntisym (x T a b e f : E) : ℝ :=
  HPConvention.doubleAntisym (M.hpGenericRaw x T) a b e f











/-- There is a real evaluation of the original normalized tensor which is nonzero. -/
def HPIsGenericVecAntisym (x T : E) : Prop :=
  ∃ a b e f : E, M.hpGenericAntisym x T a b e f ≠ 0





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Actual preferred-chart reading of the raw, normalized HP tensor. -/
def C2HPIsGenericAtAntisym (p : X) (v : E) : Prop :=
  (S.met p).HPIsGenericVecAntisym (chartAt E p p) v



/-- Original maximal causal geodesic quantifiers applied to the actual
normalized HP tensor: every actual maximal G/D has a legal generic point.
This is not a selected line, a complete-test family, or a Ricci positivity field. -/
def C2HPCausalGenericAntisym : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) →
    ∃ t ∈ D, S.C2HPIsGenericAtAntisym (G t) (vel G t)



end LorentzSpacetimeC2
end SingularityLab.Geometry
