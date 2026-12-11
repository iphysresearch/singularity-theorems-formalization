import SingularityLab

/-!
# SG-20: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG20Spec.lean`, which were written, type-checked and committed at
C1 = `a3eb00ddee75be09df972197f4cae1c79040a12a` (2026-11-03 21:33 +08) **before** any SG-20 main
proof (`SG20Spec.lean` must be byte-identical to its C1 blob `a5a09585…`).  No revision of any C1
proposition was made.  Each proof is a production theorem applied directly; the C1 definitions are
unfolded only definitionally, never weakened.

* §4 general: `CurvatureAlgebra`, `JacobiSystem`, `ChartDictionary`, `AlongGerm`,
  `ParallelTransport`, `JacobiIVP`, `TimelikeFrame`, `NullFrame`, `TidalTimelike`, `TidalNull`,
  `MatrixInitTimelike`, `MatrixInitNull`, `PointSource`, `OldBridge`.
* §5 control: `ControlTimelike`, `ControlNull`, `NegativeTrace`, `NegativeVelocity`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG20Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

/-! ### §4 general -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example : SG20Spec.CurvatureAlgebra E := curvature_algebra E

example : SG20Spec.JacobiSystem E := jacobi_system E

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG20Spec.ChartDictionary S := S.chart_dictionary

example (S : LorentzSpacetimeC2 E X) : SG20Spec.AlongGerm S := S.along_germ

example (S : LorentzSpacetimeC2 E X) : SG20Spec.ParallelTransport S := S.parallel_transport

example (S : LorentzSpacetimeC2 E X) : SG20Spec.JacobiIVP S := S.jacobi_ivp

example (S : LorentzSpacetimeC2 E X) : SG20Spec.TimelikeFrame S := S.timelike_frame

example (S : LorentzSpacetimeC2 E X) : SG20Spec.NullFrame S := S.null_frame

example (S : LorentzSpacetimeC2 E X) : SG20Spec.TidalTimelike S := S.tidal_timelike

example (S : LorentzSpacetimeC2 E X) : SG20Spec.TidalNull S := S.tidal_null

example (S : LorentzSpacetimeC2 E X) : SG20Spec.MatrixInitTimelike S := S.matrixInit_timelike

example (S : LorentzSpacetimeC2 E X) : SG20Spec.MatrixInitNull S := S.matrixInit_null

example (S : LorentzSpacetimeC2 E X) : SG20Spec.PointSource S := S.point_source

example [Fact (Module.finrank ℝ E = 4)] (S : LorentzSpacetime E X) : SG20Spec.OldBridge S :=
  S.toC2_alongBridge

end General

/-! ### §5 control -/

example : SG20Spec.ControlTimelike := TwoChart.control_timelike

example : SG20Spec.ControlNull := TwoChart.control_null

example : SG20Spec.NegativeTrace := TwoChart.negative_trace

example : SG20Spec.NegativeVelocity := TwoChart.negative_velocity

end SG20Expected

end SingularityLab
