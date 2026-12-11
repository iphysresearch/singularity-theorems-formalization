import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs




set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace StrictC2

open ContinuousLinearMap Filter Topology Set Asymptotics

/-- The four-dimensional coordinate space. -/
abbrev E4 := Fin 4 → ℝ

/-- Standard basis vector. -/
def ev (i : Fin 4) : E4 := Pi.single i 1

























































end StrictC2

end SingularityLab.Geometry
