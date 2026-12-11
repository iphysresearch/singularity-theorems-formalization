import SingularityLab

/-!
# SG-25: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG25Spec.lean` / `SG25CtlSpec.lean`, which were written, type-checked
and committed at C1 = `e526409b965355b91cce55623d21aef9f11a3444` **before** any SG-25 main proof
(`SG25Spec.lean`, `SG25CtlSpec.lean`, `C2NullDefs.lean` must be byte-identical to their C1 blobs,
checked by `scripts/sg25_identity.py`).  No revision of any C1 proposition was made.  Each proof is
a production theorem applied directly.

* §3: `CorrCommonFamily`, `CorrEnergyUniform`.
* §4: `NullCorrectionBridge`, `NullCorrectionExists`.
* §5: `NullConjugateScreen`, `NullBrokenIndex`, `NullConjugateConnection` (general main root).
* §6 controls: `ControlPWNullConjugate`, `ControlPWCorrection`, `ControlTwoChartPeano`.
* §7 negative controls: `NegativeUncorrectedPW`, `NegativeFlatNullNoConnection`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab
namespace SG25Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example : SG25Spec.CorrCommonFamily (E := E) (X := X) := LorentzSpacetimeC2.corrCommonFamily
example : SG25Spec.CorrEnergyUniform (E := E) (X := X) := LorentzSpacetimeC2.corrEnergyUniform
example : SG25Spec.NullCorrectionBridge (E := E) (X := X) :=
  LorentzSpacetimeC2.nullCorrectionBridge
example : SG25Spec.NullCorrectionExists (E := E) (X := X) :=
  LorentzSpacetimeC2.nullCorrectionExists
example : SG25Spec.NullConjugateScreen (E := E) (X := X) :=
  LorentzSpacetimeC2.nullConjugateScreen
example : SG25Spec.NullBrokenIndex (E := E) (X := X) := nullBrokenIndex
example : SG25Spec.NullConjugateConnection (E := E) (X := X) :=
  LorentzSpacetimeC2.nullConjugateConnection

end General

example : SG25Spec.ControlPWNullConjugate := controlPWNullConjugate
example : SG25Spec.ControlPWCorrection := controlPWCorrection
example : SG25Spec.ControlTwoChartPeano := controlTwoChartPeano
example : SG25Spec.NegativeUncorrectedPW := negativeUncorrectedPW
example : SG25Spec.NegativeFlatNullNoConnection := negativeFlatNullNoConnection

end SG25Expected
end SingularityLab
