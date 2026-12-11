import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzMetricC2
variable (M : LorentzMetricC2 E) {x : E}

theorem SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem :
    ContinuousOn (fun p : E × E × E × E => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ univ) := by sorry
