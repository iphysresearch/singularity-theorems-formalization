# SG-15 摘要（DIGEST；压缩/新会话先读本文件与 HANDOFF 最新段）

- 阶段：SG-15，唯一目标 = HP1970 p539–540 能量—主压力—Λ 精确一般字典。**已完成并验证**：V=`a386722a46ae05402cff55d927ce9548ea57c4d2`，run `sg15_run1`，`FINAL VERDICT: PASS (steps + structure)`；基线 D=`33ed267`（SG-14）。
- 环境锁：Lean v4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；`autoImplicit=false`；仅标准三公理；无 sorry/admit/新 axiom/unsafe/native_decide（禁用词扫描 0）。
- 新模块（root +5 imports，旧 138 非 root 逐字冻结）：`EnergyConditions`（定义）、`EnergyControlData`（控制数据）、`PrincipalPressure`（trace/读数/点态判据）、`EnergyDictionary`（一般桥/全局 type-I/HP 约定/HP 应用）、`EnergyControls`（A–D）。
- 关键声明：`TypeI.IsFrame.formTrace_eq`（tr_gT=−ρ+Σp，真实逆）、`IsFrame.ricci_quad`（D(α²−Σβ²)+Σκ(ρ+p)β²）、`nullPos_stress_iff`/`timelikePos_sec_iff`/`causalPos_ricci_iff`/`nullPos_ricci_iff`、
  `matterSECUnit_iff_matterSEC`、`matterNEC_iff_nullRicciConvergence`、`lambdaThreshold_iff_ricciConvergence`、`matterSEC_iff_ricciConvergence`、`ricciConvergence_of_matterSEC`、
  `ricciConvergence_iff_typeI` 等 4 条全局、`HPConvention.*`（11）+`einsteinEquationAt_iff_hp`、`hawking_penrose_matterSEC`、
  `minkowski_typeI_control`/`minkowski_old_via_typeI`/`minkowski_lambda_pos_old`、`CosmicFlrw.exp_ricci_eq`/`exp_scalar`/`exp_EFE`/`exp_zero_energy`/`exp_line_ricci`/`exp_not_ricciConvergence`/`matterSEC_not_implies_old`、`stressA_control`/`stressB_control`、`kappa_zero_NEC_control`。
- 数字：144 模块闭包、4779 常量、3616 公开列出；SG-15 226 常量/5 模块；旧 3449 不同公开名不变、新增 160（总 3609 不同名）；190 步 0 例外；144 elaboration 0 诊断；129 条 `#print axioms` 标准三公理。
- 桥接矩阵：`notes/SG_Concepts_ENERGY_DICT.md`。
- 口径：等价翻译/适用判别；type-I 只是压力表达的谱型范围（一般 SEC/NEC 桥不输入 type-I，审计证明）；Ric_HP=−Ric 记录为 HP 曲率约定条目（非由 g↦−g 推出）；(3.9) 按公式为 NCC。不称条件严格放松、不称新颖、不称 C²。
- P-07 = CLOSED / VACUOUS_STRICTNESS（不变）；**P-07+ = OPEN**；C²、高维/双覆盖、文献精确包含与新颖性开。
- 下一步（不自动进入 SG16）：N 文档冻结 → review 记录 → D → core → outer → 只回传 `SingularityLab_SG15_review.zip` 与真实 SHA256/bytes。
