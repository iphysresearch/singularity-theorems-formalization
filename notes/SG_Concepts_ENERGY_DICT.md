# SG-15 概念/引理映射（快速定位；细节见 SG_15_TYPES.md）

| 概念 | 声明 | 文件 |
|---|---|---|
| type-I 基读数 | `TypeI.IsFrame`（g00/g0i/gij/T00/T0i/Tij） | EnergyConditions |
| 实际 metric trace | `IsFrame.formTrace_eq`、`TypeIFrame.traceT_eq`、`traceAt` | PrincipalPressure / EnergyConditions |
| 帧坐标分解 | `TypeI.decomp`、`frameVec`、`frameVec_zero`、`frameVec_single` | PrincipalPressure |
| 二次型读数 | `metric_quad`、`stress_quad`、`sec_quad`、`ricci_quad` | PrincipalPressure |
| 真实见证 | `null_witness`（b₀+bᵢ）、`boost_witness`（l b₀+bᵢ） | PrincipalPressure |
| 点态判据 | `nullPos_stress_iff`、`timelikePos_sec_iff`、`causalPos_ricci_iff`、`nullPos_ricci_iff` | PrincipalPressure |
| 点/chart 级判据 | `matterNECAt_iff_typeI`、`matterSECAt_iff_typeI`、`ricciConvergenceAt_iff_typeI`、`nullRicciConvergenceAt_iff_typeI` | PrincipalPressure |
| 一般 T 桥 | `matterSECUnit(At)_iff`、`matterNEC(At)_iff_nullRicci*`、`lambdaThreshold_iff_ricciConvergence`、`matterSEC_iff_ricciConvergence`、`ricciConvergence_of_matterSEC` | EnergyDictionary |
| 全局 type-I | `ricciConvergence_iff_typeI`、`nullRicciConvergence_iff_typeI`、`matterNEC_iff_typeI`、`matterSEC_iff_typeI` | EnergyDictionary |
| HP 约定 | `HPConvention.{trace_eq,scalar_eq,einstein_eq,efe_iff,unit_iff,timelike_iff,convergence_iff,sec_iff,effective_efe_iff,effective_sec_iff,neg_inverse}`、`einsteinEquationAt_iff_hp` | EnergyDictionary |
| HP 应用 | `hawking_penrose_matterSEC` | EnergyDictionary |
| 控制 A/B/C/D | `minkowski_*`、`CosmicFlrw.exp_*`、`stressA_control`/`stressB_control`、`kappa_zero_NEC_control` | EnergyControls |
| 控制数据 | `StressTensorField.zero`、`TypeI.diagE4/stressA/stressB/constStress/stressAT/stressBT`、`minkowskiFrame` | EnergyControlData |
