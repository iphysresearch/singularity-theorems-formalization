import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_eqOn_two
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsParallelAlong_eqOn
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_gA_vel_const
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c1Along_of_jacobi
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energyProps
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isSpacetimeGeodesic_const
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_uniform
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_tangent_jacobi
import Theorems.Thm_SingularityLab_Geometry_SG32Spec_jacobi_add_tangent
import Theorems.Thm_SingularityLab_Geometry_SG33Spec_surfTan_comb_ne
import Theorems.Thm_SingularityLab_Geometry_SG34Spec_focalComb_props

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




namespace SingularityLab.Geometry

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]









namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

















/-- For null `k ≠ 0`, the orthogonal complement `k⊥` is positive semidefinite. -/
private theorem nonneg_of_perp_null (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) : 0 ≤ b w w := by
  by_contra hlt
  push Not at hlt
  have := hb.pos_of_perp_timelike hlt (by rw [hb.symm]; exact hw) hk0
  rw [hk] at this
  exact lt_irrefl _ this



/-- Positive definiteness of the induced screen form on `k⊥ / span k`: a vector of `k⊥` outside
`span k` has strictly positive square. -/
private theorem pos_of_perp_null_not_mem (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) (hspan : ∀ c : ℝ, w ≠ c • k) : 0 < b w w := by
  rcases (hb.nonneg_of_perp_null hk hk0 hw).lt_or_eq with h | h
  · exact h
  · obtain ⟨c, hc⟩ := hb.eq_smul_of_perp_null hk hk0 hw h.symm
    exact absurd hc (hspan c)



end IsLorentzian

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring



variable {M}





variable (M)







variable {M}







variable (M)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)












/-- **Zero initial velocity**: the radial curve is constant for every `s`. -/
private theorem radialVar_of_zero {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (h : V t = 0) (s : ℝ) :
    S.radialVar γ V s t = γ t ∧ s ∈ S.radialDom γ V t := by
  obtain ⟨-, -, -, -, huniq⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hvel : vel (E := E) (fun _ : ℝ => γ t) 0 = V t := by
    rw [h]; simp only [vel]; exact deriv_const _ _
  obtain ⟨hsub, heq⟩ := huniq (fun _ => γ t) univ (S.isSpacetimeGeodesic_const (γ t))
    (mem_univ _) rfl hvel
  exact ⟨(heq (mem_univ s)).symm, hsub (mem_univ s)⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



variable (S)







end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}









end LorentzSpacetimeC2

/-- **SG-23 §3–§4 main theorem.** -/
private theorem radialSecondVariation : SG23Spec.RadialSecondVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  refine ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox, hE,
    fun hVa hVb => ⟨fun s => ⟨(S.radialVar_of_zero hVa s).1, (S.radialVar_of_zero hVb s).1⟩, ?_⟩⟩
  obtain ⟨δ, -, -, -, hftc, -⟩ := hE.2.2.2.2.2.2.2
  rw [hftc]
  simp [LorentzSpacetimeC2.gA, hVa, hVb]

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]











private theorem C1Along.alongDiffAt {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (hV : C1Along γ V I) {t : ℝ}
    (ht : t ∈ I) : AlongDiffAt γ V t :=
  (hV t ht).differentiableAt (by norm_num)



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}













/-- Integrability of the actual index density (read off the SG-23 general root). -/
private theorem indexDensity_intervalIntegrable (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : C1Along γ V I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    IntervalIntegrable (S.indexDensity γ V) volume a b := by
  obtain ⟨η, L, R, -, -, -, -, -, -, hE, -⟩ := radialSecondVariation S γ I V a b hγ hab habI hV
  exact hE.2.2.2.2.2.1



/-- `t ↦ g(D_tJ, W)` has derivative the bilinear density (actual Jacobi equation). -/
private theorem hasDerivAt_gA_covDA_jacobi (hγ : S.IsSpacetimeGeodesic γ I) {J W : ℝ → E} {t : ℝ}
    (htI : t ∈ I) (hJ : S.JacobiAt γ J t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) hJ.1.2 hW
  have heq := eq_neg_of_add_eq_zero_left hJ.2
  refine h.congr_deriv ?_
  simp only [bilinDensity, gA, heq, map_neg, _root_.neg_apply]
  ring

end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_zero_field (e : OpenPartialHomeomorph X E) (γ : ℝ → X) :
    rep e γ (fun _ => (0 : E)) = fun _ => 0 :=
  funext fun s => by simp only [rep, map_zero]

private theorem c1Along_zero_field {γ : ℝ → X} {I : Set ℝ} : C1Along γ (fun _ => (0 : E)) I :=
  fun t _ => by rw [rep_zero_field]; exact contDiffAt_const

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

private theorem covDA_zero_field {t : ℝ} : S.covDA γ (fun _ => (0 : E)) t = 0 := by
  simp only [covDA, LorentzMetricC2.covD, rep_zero_field, deriv_const, map_zero, add_zero]











end LorentzSpacetimeC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}





































private theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

private theorem normalGeo_geod : S.IsSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  (normalGeo_spec S).2.2.2.1

private theorem met_normalGeo_zero :
    (S.met (normalGeo S σ ℓ u₀ 0)).g (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0)) =
      gBase S σ u₀ := by
  rw [(normalGeo_spec S).2.1]; rfl

private theorem gA_zero (V W : ℝ → E) :
    S.gA (normalGeo S σ ℓ u₀) V W 0 = gBase S σ u₀ (V 0) (W 0) := by
  simp only [LorentzSpacetimeC2.gA]; rw [met_normalGeo_zero]





private theorem gBase_symm (x y : E) : gBase S σ u₀ x y = gBase S σ u₀ y x :=
  (S.met (σ u₀)).symm (S.met_mem_U (σ u₀)) x y

private theorem normalGeo_null (h : IsNullNormalSurfaceAt S σ ℓ u₀) {t : ℝ}
    (ht : t ∈ normalDom S σ ℓ u₀) :
    S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0 := by
  rw [(normalGeo_geod S).gA_vel_const S ht (normalGeo_spec S).1, gA_zero,
    (normalGeo_spec S).2.2.1]
  exact gBase_ell_ell S h































end SG32Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
  LorentzSpacetimeC2 intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}







/-- The screen focal field written in the form of frozen `jacobi_add_tangent`. -/
private theorem screenFocal_eq (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) :
    screenFocal S σ ℓ u₀ J c β t₁ = fun τ => focalComb J c τ +
      ((-β / t₁) * (τ - 0)) • vel (normalGeo S σ ℓ u₀) τ := by
  funext τ; simp only [screenFocal, sub_zero]



/-- **G9.** -/
private theorem __p2m_sourceProof_2ce95e98b59d2a2e : SurfaceFocalScreen S := by
  intro d hdim σ ℓ u₀ u h hu J hJ c t₁ β hc ht₁ ht₁pos hfoc
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  set w : Fin d → ℝ := ∑ a, c a • u a with hw
  set μ : ℝ := -β / t₁ with hμ
  obtain ⟨hYJ, hY0, hDY0, hYperp⟩ := focalComb_props S hdim h hu hJ c
  obtain ⟨hYsJ, hDYs⟩ := jacobi_add_tangent S hγ hYJ μ
  rw [← screenFocal_eq] at hYsJ hDYs
  set Ys := screenFocal S σ ℓ u₀ J c β t₁ with hYs
  have ht₁0 : t₁ ≠ 0 := ht₁pos.ne'
  have hnull : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0 := fun t ht => normalGeo_null S h ht
  have hsymm : ∀ t (x y : E), (S.met ((normalGeo S σ ℓ u₀) t)).g (chartAt E ((normalGeo S σ ℓ u₀) t) ((normalGeo S σ ℓ u₀) t)) x y =
      (S.met ((normalGeo S σ ℓ u₀) t)).g (chartAt E ((normalGeo S σ ℓ u₀) t) ((normalGeo S σ ℓ u₀) t)) y x := fun t x y =>
    (S.met ((normalGeo S σ ℓ u₀) t)).symm (S.met_mem_U ((normalGeo S σ ℓ u₀) t)) x y
  -- values
  have hYs0 : Ys 0 = surfTan σ u₀ w := by
    simp only [hYs, screenFocal, mul_zero, zero_smul, add_zero]; exact hY0
  have hYst₁ : Ys t₁ = 0 := by
    simp only [hYs, screenFocal]
    rw [hfoc, ← add_smul]
    have : β + -β / t₁ * t₁ = 0 := by field_simp; ring
    rw [this, zero_smul]
  -- screen
  have hperp : ∀ t ∈ (normalDom S σ ℓ u₀), S.gA (normalGeo S σ ℓ u₀) Ys (vel (normalGeo S σ ℓ u₀)) t = 0 ∧ S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) (vel (normalGeo S σ ℓ u₀)) t = 0 := by
    intro t ht
    have h1 := (hYperp t ht).1
    have h2 := (hYperp t ht).2
    have hn := hnull t ht
    simp only [LorentzSpacetimeC2.gA] at h1 h2 hn ⊢
    refine ⟨?_, ?_⟩
    · simp only [hYs, screenFocal, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, hn, mul_zero, add_zero]
      rw [hsymm]; exact h1
    · rw [hDYs t ht, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hn,
        mul_zero, add_zero, hsymm]
      exact h2
  -- non-tangential `D_t` at `t₁`
  have hw0 : w ≠ 0 := by
    intro hw0
    apply surfTan_comb_ne S hu hc
    show surfTan (E := E) σ u₀ w = 0
    rw [hw0]; simp [surfTan]
  have hspan : ∀ μ' : ℝ, S.covDA (normalGeo S σ ℓ u₀) Ys t₁ ≠ μ' • vel (normalGeo S σ ℓ u₀) t₁ := by
    intro μ' hμ'
    obtain ⟨hTJ, hTcov⟩ := S.tangent_jacobi hγ μ' t₁
    have hsub := SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ hγ.1 hγ.2.1 subset_rfl hYsJ hTJ ht₁
      (by rw [hYst₁, sub_self, mul_zero, zero_smul]) (by rw [hμ', hTcov t₁ ht₁])
    have heq := (hsub h0).1
    rw [hYs0, hv0] at heq
    have hpos := h.2.2.2.1 w hw0
    rw [heq] at hpos
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, gBase_ell_ell S h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  -- positive norm
  have hne : vel (E := E) (normalGeo S σ ℓ u₀) t₁ ≠ 0 := by
    intro hz
    have hvpar : S.IsParallelAlong (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (normalDom S σ ℓ u₀) := fun t ht => hγ.parallel_vel S t ht
    have hzp : S.IsParallelAlong (normalGeo S σ ℓ u₀) (fun _ => (0 : E)) (normalDom S σ ℓ u₀) := fun r hr =>
      ⟨(c1Along_zero_field (γ := normalGeo S σ ℓ u₀) (I := normalDom S σ ℓ u₀)).alongDiffAt hr, S.covDA_zero_field⟩
    have := IsParallelAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hvpar hzp ht₁ hz h0
    rw [hv0] at this
    exact h.2.2.2.2.2 this
  have hα : 0 < S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) (S.covDA (normalGeo S σ ℓ u₀) Ys) t₁ := by
    have hk : (S.met ((normalGeo S σ ℓ u₀) t₁)).g (chartAt E ((normalGeo S σ ℓ u₀) t₁) ((normalGeo S σ ℓ u₀) t₁)) (vel (normalGeo S σ ℓ u₀) t₁) (vel (normalGeo S σ ℓ u₀) t₁) = 0 :=
      hnull t₁ ht₁
    have hkw : (S.met ((normalGeo S σ ℓ u₀) t₁)).g (chartAt E ((normalGeo S σ ℓ u₀) t₁) ((normalGeo S σ ℓ u₀) t₁)) (vel (normalGeo S σ ℓ u₀) t₁) (S.covDA (normalGeo S σ ℓ u₀) Ys t₁) = 0 := by
      have := (hperp t₁ ht₁).2
      simp only [LorentzSpacetimeC2.gA] at this
      rw [hsymm]; exact this
    exact ((S.met ((normalGeo S σ ℓ u₀) t₁)).lorentz _ (S.met_mem_U ((normalGeo S σ ℓ u₀) t₁))).pos_of_perp_null_not_mem hk hne hkw hspan
  -- zero surface index
  have hIcc : Icc 0 t₁ ⊆ (normalDom S σ ℓ u₀) := hγ.2.1.Icc_subset h0 ht₁
  have hYsC := S.c1Along_of_jacobi hγ hYsJ
  have hI : S.indexForm (normalGeo S σ ℓ u₀) Ys 0 t₁ = -chiForm S σ ℓ u₀ w w := by
    have hu1 : uIcc 0 t₁ = Icc 0 t₁ := uIcc_of_le ht₁pos.le
    have hd : ∀ x ∈ uIcc 0 t₁, HasDerivAt (S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys) (S.indexDensity (normalGeo S σ ℓ u₀) Ys x) x :=
      fun x hx => by
        have hxI := hIcc (by rwa [hu1] at hx)
        exact S.hasDerivAt_gA_covDA_jacobi hγ hxI (hYsJ x hxI) (hYsC.alongDiffAt hxI)
    show (∫ t in (0 : ℝ)..t₁, S.indexDensity (normalGeo S σ ℓ u₀) Ys t) = _
    rw [integral_eq_sub_of_hasDerivAt hd (S.indexDensity_intervalIntegrable hγ hYsC ht₁pos hIcc)]
    have e1 : S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys t₁ = 0 := by
      simp only [LorentzSpacetimeC2.gA, hYst₁, map_zero]
    have e0 : S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) Ys) Ys 0 = chiForm S σ ℓ u₀ w w := by
      rw [gA_zero S, hDYs 0 h0, hYs0, hDY0, hv0]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [gBase_ell_tan S h, mul_zero, add_zero, gBase_symm]
      rfl
    rw [e1, e0, zero_sub]
  refine ⟨hYsJ, hYs0, hYst₁, hperp, hspan, hα, ?_⟩
  rw [hI, neg_add_cancel]











end SG34Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG34Spec.__p2m_sourceProof_2ce95e98b59d2a2e) := @SingularityLab.Geometry.SG34Spec.__p2m_sourceProof_2ce95e98b59d2a2e
