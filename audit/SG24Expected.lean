import SingularityLab

/-!
# SG-24: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG24Spec.lean` / `SG24CtlSpec.lean`, which were written, type-checked
and committed at C1 = `63a9a48af7dac8c3804783357f9b0bc0f8ef9961` **before** any SG-24 main proof
(`SG24Spec.lean`, `SG24CtlSpec.lean`, `C2ConjDefs.lean` must be byte-identical to their C1 blobs,
checked by `scripts/sg24_identity.py`).  No revision of any C1 proposition was made.  Each proof is
a production theorem applied directly.

* §3: `ConjugateBridge`.
* §4: `JacobiParallelC1`, `JacobiTangentAffine`, `ConjugateOrthogonal`, `BrokenJacobiIndex`.
* §5: `TimelikeFreeVariation`, `TimelikeSplice`, `ConjugateLonger` (general main root).
* §6 controls: `ControlPWConjugate`, `ControlTwoChartSplice`.
* §7 negative controls: `NegativeEndConjugate`, `NegativeFlatNoConjugate`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG24Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example [Fact (Module.finrank ℝ E = 4)] : SG24Spec.ConjugateBridge (E := E) (X := X) :=
  conjugateBridge

example : SG24Spec.JacobiParallelC1 (E := E) (X := X) := jacobiParallelC1

example : SG24Spec.JacobiTangentAffine (E := E) (X := X) := jacobiTangentAffine

example : SG24Spec.ConjugateOrthogonal (E := E) (X := X) := conjugateOrthogonal

example : SG24Spec.BrokenJacobiIndex (E := E) (X := X) := brokenJacobiIndex

example : SG24Spec.TimelikeFreeVariation (E := E) (X := X) := timelikeFreeVariation

example : SG24Spec.TimelikeSplice (E := E) (X := X) := timelikeSplice

example : SG24Spec.ConjugateLonger (E := E) (X := X) := conjugateLonger

end General

example : SG24Spec.ControlPWConjugate := controlPWConjugate

example : SG24Spec.ControlTwoChartSplice := controlTwoChartSplice

example : SG24Spec.NegativeEndConjugate := negativeEndConjugate

example : SG24Spec.NegativeFlatNoConjugate := negativeFlatNoConjugate

end SG24Expected

end SingularityLab
