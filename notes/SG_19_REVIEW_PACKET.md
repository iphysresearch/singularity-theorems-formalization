# SG-19 审查包：一般实际 C² 时空的跨图测地线局部存在、共同区间唯一与同一仿射参数最大延拓

日期：2026-11-03（Asia/Shanghai）。状态：**验证通过**——V=`91733db38ce4ea1b39f1db7a5c5aad464ff68472`，唯一正式运行 `sg19_run1`（run_id `20261103T090005Z-589928-sg19_run1`，17:00:05–17:55:40 +08）`FINAL VERDICT: PASS (steps + structure)`；本文件为文档冻结 N 的一部分。

合同：`/home/disk/lean-work/SingularityLab-SG18-Review-and-SG19-20261103/SG19_CONTRACT.md`（SHA256 `093c18d4c6ad17eef8d208753d10a90948e748a285deeae9a630d7211feb9c63`；行号索引 `notes/SG19_DIGEST.md`）。基线 D=`c0fc2937b0621ac845b6c1057868c24e0c2efb2c`（SG-18 已封存；post-seal 记录后继 `c059a1d` 保留未 reset），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a…`。
SG-18 审查（任务包 `REVIEW.md`、`SG18_REVIEW_FOLLOWUP.md`）要求的两条控制补证在本轮新文件证明；SG-18 冻结源、封存包、运行目录原字节未改，未为补证单独重跑 SG-18。

<!-- SG19-SCIENCE:BEGIN -->
### 状态
完成：合同 §2 两条 SG-18 控制补证、§4 一般结果（germ、overlap 四律、chart 独立、速度与范数、任意初值局部存在、整个共同区间唯一、同一仿射参数最大延拓、旧 smooth 单向桥）与 §5 两 proper 图实际控制及 chart 边界负控制全部为 Lean 证明；V `91733db38ce4ea1b39f1db7a5c5aad464ff68472` / 唯一正式运行 `sg19_run1` `FINAL VERDICT: PASS (steps + structure)`。SG-18 两条补证于本轮 M 提交 `6d75a8c` 证明、经 `sg19_run1` 验证闭合（不倒填 SG-18 旧期待类型或旧运行）。

### 唯一科学目标
依据合同 `SG19_CONTRACT.md`（SHA256 `093c18d4c6ad17eef8d208753d10a90948e748a285deeae9a630d7211feb9c63`）。在光滑底流形图册上接纳实际 C² Lorentz 度量：新独立结构 `LorentzSpacetimeC2 E X`（任意有限维 E，不锁维数；X Hausdorff、第二可数、smooth atlas），字段恰为每个 atlas chart 的 `LorentzMetricC2 E`（域 = chart target，只 C²）、overlap 上沿真实 transition 导数的 pullback 相容、chartwise 时间定向（连续 timelike 场与同锥相容）；无 Γ/曲率律、局部或全局解、唯一性、最大域、流、完备性字段。目标：任意初值的真实时空测地线跨图局部存在、整个共同参数区间唯一、同一仿射参数最大延拓（最大域 = 同初值实际解区间之并，所有同初值解为其限制，最大性相对整个 X）。

### 一般结果
- metric germ（C² 层）：`metric_germ`（开集上 g 相等 ⇒ 该处真实 Γ、Riemann、Ricci 相等，测地线可传递）。
- overlap 律（经 smooth transition 降阶的 SG-18 `ChartMapC3`，`transitionChart`）：`transitionChart_pullback_g`（拉回 = chart 度量）、`Γ_transition`（Dτ Γ_e(u,v) = D²τ(u,v) + Γ_{e′}(Dτ u, Dτ v)，非张量项保留）、`geodesic_transition`、`riem_transition`、`ricci_transition`。
- chart 独立：`IsSpacetimeGeodesic`（每个参数附近存在实际 chart 与参数段，使 chart 读数为该 chart C² 度量的实际测地线；不把“所有 chart 成立”或全局解作字段）；`IsSpacetimeGeodesic.chart`（在每个 atlas chart、每个落入该 chart 的非空开连通子区间上给出真实坐标测地线）。
- 速度：`IsSpacetimeGeodesic.continuousAt`、`IsSpacetimeGeodesic.hasDerivAt_chart`（(e∘γ)′(t) = D(transition)(vel γ t)，vel 为 preferred-chart 读数，不要求其作为 E 值函数全局 C¹）、`vel_eq_iff_deriv`（任意共同 chart 读数相等 ⇔ preferred 速度相等）。
- 度量速度范数：`gA_vel_chart`（preferred-chart 配对 = 任意 chart 中真实坐标速度的配对）、`IsSpacetimeGeodesic.gA_vel_const`（由 chart 内 SG-17 守恒与开闭传播得整个连通参数集上恒定）。
- 局部存在：`exists_spacetimeGeodesic`（任意 p、v（含 0）、t₀；SG-17 IVP 于 chartAt p，经 chart 逆映回 X）。
- 共同区间唯一：`IsSpacetimeGeodesic.eqOn`（共同 chart 内 SG-17 唯一 + Hausdorff + 连通开闭传播；曲线可离开任何 chart，无单图假设）。
- 最大延拓：`exists_maximal_spacetimeGeodesic`（I = 所有同初值实际解区间之并；开、连通、含 t₀；粘合曲线为时空测地线且最大；每个同初值解 J ⊆ I 且为限制；同一仿射参数，不重参数化）。
- 时间定向：作为时空几何输入保留（chartwise 连续 timelike 场与同锥相容）；如实记录：一般动力学定理（局部存在、唯一、最大延拓、范数）的陈述与证明均不使用该字段（`C2Spacetime.lean` 中无 `timeField` 出现）。
- 旧 smooth 单向桥：`LorentzSpacetime.toC2`（同 atlas、metric 降 C²、同 compat/定向）、`toC2_bridge`（测地线与最大谓词在同 γ/I 上等价、速度范数相同）；核心定理不接收旧 smooth 对象，任意 C² 时空不回造 smooth。
- SG-18 两条控制补证（P0，新文件 `SG18ControlCompletion`）：`g_velocity`（`ShearStrict` 同 c 的真实 g(c′,c′) = −1，由冻结完整拉回公式、`Shear.deriv_c`、`Shear.c_zero` 推出）、`Γ_pullback_e0_ne_zero`（`ShearFlat` 实际 Γ(e₀)(e₀,e₀) ≠ 0，由冻结 `Γ_pullback_e0` 读 e₁ 坐标 12 ≠ 0）。勘误（冻结源不改）：`C3ShearFlat.lean:17` 注释应为 h 为 C³ 非 C⁴、g′ 为 C² 非 C³。

### 控制
- fresh `Carrier`（唯一字段 coord : E4），诱导拓扑，实际同胚 `H`；T2/第二可数沿 H 运输。P(t,x,y,z)=(t,x+t²,y,z) 及多项式逆（全局 C∞，不用 SG-18 的 C³ 非 C⁴ shear 作图册过渡）。
- 显式两图 atlas：`eMinus` = H 于 {t<1}、`ePlus` = P∘H 于 {t>−1}，atlas 恰为 {eMinus, ePlus}，chartAt 按 t<0 选 eMinus；四个 transition 为 id/P/Pinv/id，HasGroupoid smooth（`control_atlas`）。不声称 maximalAtlas 无全局图，不声称载体无全局坐标。
- 同一 StrictC2 实际度量：每图为 `StrictC2.metric` 沿 phys e = H∘e⁻¹ 的 SG-18 实际 pullback；eMinus 读数即该度量（原点附近非 C³），ePlus 读数 −v⁰w⁰ + a(t)²(v¹−2tv⁰)(w¹−2tw⁰) + v²w² + v³w³；overlap 相容由链式法则证；时间定向为物理 e₀ 运输（eMinus 读 e₀，ePlus 读 e₀+2t e₁，范数 −1；常 e₀ 在 ePlus 的 t=1 处为类空）（`control_metric`）。
- 跨图曲线 γ(s)=H⁻¹(s e₀)：全 ℝ 上实际时空测地线（eMinus 内 s e₀ 于 Iio 1、ePlus 内 s e₀+s² e₁ 于 Ioi (−1)，均经一般 SG-18 iff），速度范数恒 −1（一般守恒 + 一个 chart 值），速度读数由实际 D transition 联系，preferred 速度分段，γ 2 ∉ eMinus.source、γ(−2) ∉ ePlus.source（`control_curve`、`gamma_isSpacetimeGeodesic`）。
- 最大识别：调用一般 `exists_maximal_spacetimeGeodesic` 与 `IsSpacetimeGeodesic.eqOn`，任意同初值最大解的参数域为 univ 且等于 γ（`control_maximal`、`maximal_eq_gamma`）。
- 负控制（chart 边界 ≠ 时空不完备）：eMinus 坐标度量中 s e₀ 在 Iio 1 上为实际坐标测地线，任何同参数延伸的坐标解域 ⊆ Iio 1（SG-17 唯一 + 时间坐标 = s，`eMinus_coord_maximal`）；同时时空 γ 全域为 ℝ（`control_chartBoundary`）。γ 全 ℝ 与一般最大域可能有界分开表述；不证明所有初值完备。

### C1 链
- C1 = `74730dd`（2026-11-03 16:37 +08）：`SingularityLab/Geometry/SG19Spec.lean` 16 个透明具名 Prop（P0 两条、一般 9 条、控制 5 条），C1 前仅有输入构造模块（`C2SpacetimeDefs`、`C2SpacetimeBridgeDefs`、`C2TwoChartDefs`），无主证明；Prop 定义 `#print axioms` 标准三项、无 sorryAx。
- C1 之后生产证明（M `6d75a8c`）；`audit/SG19Expected.lean` 16 条，每条类型即 C1 具名 Prop 原样，以生产定理证明；C1 后无任何修订（`SG19Spec.lean` 与 C1 blob 逐字相同，身份检查强制）。
- 过程披露：开发中一次补丁脚本把占位记号写入输入构造文件一行，在任何编译前删除，从未 elaborate（详见 `notes/SG19_C1.md`）；SG-18 的 C1 事后同证明提交、`sg18_run1` 中断等历史保留，不回填。

### 未闭
- P-03 仍 OPEN（只记跨图测地线存在/唯一/最大延拓子项进展）；P-07=CLOSED/VACUOUS_STRICTNESS 不变；P-07+ 仍 OPEN；固定 H/Old/New 未改。
- 不在本轮：有限阶 flow 参数依赖、指数映射、沿线 parallel/Jacobi/潮汐与指标形式、variation/非极大性、因果主干、三类触发、C² HP 根；不称完整 C² HP、一般测地完备性、有限端点奇异性或曲率发散、事件视界、非空完整 H 严格放松或数学新颖。
- 审查边界：提交方自审；无独立内核复跑或隔离重建。
<!-- SG19-SCIENCE:END -->

## 1. 合同逐项映射

| 合同项 | 实现（源码点） | 说明 |
|---|---|---|
| §2 两条补证 | `SG18ControlCompletion.lean`：`ShearStrict.g_velocity`、`ShearFlat.Γ_pullback_e0_ne_zero` | C1 目标 `StrictUnitNorm`、`FlatGammaNonzero`；冻结 SG-18 源未改 |
| §3 输入 | `C2SpacetimeDefs.lean`：`LorentzSpacetimeC2`（7 字段）、`transitionChart` | 审计 `dep-fields` 逐字段核对；smooth atlas 不升阶 metric |
| §4.1 germ/overlap/chart 独立 | `C2Spacetime.lean`：`metric_germ`、`transitionChart_pullback_g`、`Γ_transition`、`geodesic_transition`、`riem_transition`、`ricci_transition`、`IsSpacetimeGeodesic.chart` | 复用冻结 metric 无关工具见 §2 |
| §4.2 速度/范数 | `IsSpacetimeGeodesic.continuousAt`、`.curveDiffAt`、`.hasDerivAt_chart`、`vel_eq_iff_deriv`、`g_trD`、`gA_vel_chart`、`IsSpacetimeGeodesic.gA_vel_const` | vel 复用冻结 `Along.vel` |
| §4.3 局部存在 | `exists_spacetimeGeodesic` | 含零速度 |
| §4.4 共同区间唯一 | `geodesic_chart_pair`、`IsSpacetimeGeodesic.eqOn` | 新证 `exists_Ioo_chart`（旧版带 4 维 Fact） |
| §4.5 最大延拓 | `IsSpacetimeGeodesic.congr_mono`、`exists_maximal_spacetimeGeodesic` | I = 区间之并（C1 目标显式写出） |
| §4.6 旧桥 | `C2SpacetimeBridgeDefs.lean`：`LorentzSpacetime.toC2`；`C2SpacetimeBridge.lean`：`toC2_isSpacetimeGeodesic_iff`、`toC2_isMaximal_iff`、`toC2_gA`、`toC2_bridge` | 单向 |
| §5.1 carrier/atlas | `C2TwoChartDefs.lean`：`Carrier`、`H`、`P`/`Pinv`、`eMinus`/`ePlus`、ChartedSpace/HasGroupoid 实例；`C2TwoChart.lean`：`control_atlas` | 锁定 API 实测见 digest |
| §5.2 metric/定向 | `phys`、`physChart`、`timeF`、`S`；`metric_eMinus_g`、`metric_ePlus_g`、`control_metric` | 真实 pullback 与链式法则相容 |
| §5.3 曲线/最大 | `eMinus_geodesic`、`ePlus_geodesic`、`gamma_isSpacetimeGeodesic`、`vel_gamma`、`gA_gamma`、`control_curve`、`maximal_eq_gamma`、`control_maximal` | 调用一般最大域与唯一 |
| §5.4 负控制 | `eMinus_coord_maximal`、`control_chartBoundary` | SG-17 唯一 + 时间坐标 |
| §6 C1 | `SG19Spec.lean`（C1 `74730dd`）、`audit/SG19Expected.lean`（16 条） | 无修订 |

## 2. 依赖边界（运行 `logs/sg19_run1/audit.log`）

- 核心（`#sg19_dep_check`，`SG-DEP PASS`）：8 个 SG-19 模块共 295 常量；34 个核心常量（`C2SpacetimeDefs`、`C2Spacetime`）的依赖闭包不含 smooth `LorentzMetric`、smooth `LorentzSpacetime`、ChartChange、模型（Minkowski/StrictC2）、控制、桥、flow、HP 或 Analysis 常量；项目依赖限于 Lorentz/LeviCivita 点态代数（67 个）、SG-17 C² 层、SG-18 核心协变层与自身，以及冻结 `Spacetime`/`Along`/`AlongODE` 中**仅白名单**的 metric 无关 chart 工具——实到 28 个（含编译器辅助项）：`transition`、`transition_contDiffOn`、`transition_contDiffAt`、`transition_isInvertible`、`transition_apply`、`transition_apply_chart`、`transition_comp_eventuallyEq`、`mem_transition_source`、`trD`、`trD_comp`、`trD_self`、`trD_inv`、`trD_injective`、`rep`、`vel`、`CurveDiffAt`、`eventually_mem_source`、`chart_curve_eventuallyEq`、`hasDerivAt_chart`、`curveDiffAt_of_chart`、`deriv_chart`、`vel_congr`、`subset_of_open_closed`、`isPreconnected_inter_real`（另 4 个 `._simp_*`/`.match_*` 辅助项）。
- 控制：101 个控制常量（`C2TwoChartDefs`、`C2TwoChart`、`SG18ControlCompletion`）不达 smooth `LorentzSpacetime`、ChartChange、GeodesicFlow、FlowSmooth、ExpMap、Jacobi、HP、Analysis 或桥模块。
- 透明：22 个输入定义与 16 个 C1 目标 Prop 不含任何 SG-19 生产定理；`LorentzSpacetimeC2` 字段恰 metric/domain/compat/timeField/timeField_timelike/timeField_cont/timeField_compat。
- 18 条正对照：核心调用 SG-17 `exists_geodesic`/`IsGeodesic.eqOn`/`g_velocity_const` 与 SG-18 `isGeodesic_comp`/`Γ_pullback_apply`/`riem_pullback`/`ricci_pullback`；控制调用一般 `exists_maximal_spacetimeGeodesic`、`IsSpacetimeGeodesic.eqOn`、`gA_vel_const`、`gA_vel_chart`、SG-18 `isGeodesic_iff`、`ChartMapC3.pullback`；P0 调用冻结 `ShearStrict.pullback_g_apply`、`ShearFlat.Γ_pullback_e0`。
- 输入/前提（`SG-REG-INPUT PASS`）：14 个核心定理共 253 binder，无 binder 提到 smooth 层、ChartChange、Minkowski、StrictC2、控制、`Fact` 或固定维数；无存在/唯一/EqOn/最大性/Lipschitz 前提，无对构造对象的正则性前提；`CurveDiffAt` 只作测试曲线（阶 1）；3 条桥定理为 smooth 降阶一致性陈述。`metric_germ` 的 EqOn 前提是 germ 假设本身，未列入该检查。
- 导入：仅导入 `C2Spacetime` 的闭包为 33 个项目模块，不含两图控制、C1 目标、各桥、StrictC2、shear 控制、GeodesicFlow/FlowSmooth/ExpMap、HP；**披露**：闭包经冻结 `Along→Spacetime→ChartChange` 含 `Jacobi`、`Analysis.LinearODE`/`Partial` 等，故模块级不排除，隔离以常量级 SG-DEP 为准。

## 3. 证据边界（不得扩大）

- 只完成一般 C² 时空跨图测地线局部存在、共同区间唯一与最大仿射延拓；无 flow 参数依赖、exp、Jacobi/指标、因果三触发；**P-03 不关闭**，P-07+ 不变（OPEN），P-07 仍 CLOSED/VACUOUS_STRICTNESS。
- 两图控制只检验一般跨图理论与 chart 边界区别，不是 HP 前提包；不验证 H/Old/New，不证明所有初值完备；“最大域存在”不等于“最大域为 ℝ”。
- 不声称新颖，不声称发现原定理漏洞；无独立内核复跑或隔离重建时不写“已隔离重建”；Mathlib 既有未跟踪草稿按实际状态披露。

## 4. 正式验证证据（提交方自审）

- 唯一正式运行 `logs/sg19_run1/`（17:00:05–17:55:40 +08，项目锁独占，`RUN_INFO` git_head = V，porcelain 仅本运行自身日志未跟踪）：234 个唯一步骤，`EXIT_CODES.txt` 每步实际退出码与预期一致；其中 17 个负控制（15 个导入负控 + autoImplicit 负控 + generic 期望失败）按预期非零且在目标处失败（`ANNOTATIONS.txt`），不能写成所有命令 exit 都为 0。
- 172 个闭包模块（171 个库模块 + root；`ANNOTATIONS` 的 `module_coverage 171` 只数非 root）各 1 条 elaboration，0 error/warning；`SOURCE_IDENTITY.txt` = sources unchanged during run（312 路径）；结构检查 `logs/sg19_run1.integrity.json` verdict PASS、0 失败（172 elaboration 行、234 命令行；scope：transcript structure and byte coverage only，不是独立 Lean 重跑）。
- 审计：`SG-AUDIT PASS`（172 模块、5617 常量、4225 公开列出，全部公理闭包 ⊆ 标准三）、`SG-ELISIONS 166`（159 证明参数 + 7 深层截断已深打印，未解析 0）、`SG-DEP PASS`、`SG-REG-INPUT PASS`、`SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`；SG-19 全部 157 个声明的 `#print axioms` 恰为 {propext, Classical.choice, Quot.sound}。
- 期待目标：`audit/SG19Expected.lean` 16 条（步骤 `expected_types` exit 0、0 诊断），各条类型即 C1 具名 Prop。
- 身份（运行内 `identity.log`，BASE=D2 `c0fc293`）：163/163 非 root 旧模块 blob 相同；root 仅追加 8 个 import；三锁/CLAUDE 不变；SG-01…SG-18 audit（含 SG18 四件）不变；旧脚本 0 改动；旧 4008 不同公开名 0 类型变化/0 缺失/0 迁移；新增 209；SG-17 3846 名单模块可见性 0 违例；`SG19Spec.lean` 与 C1 blob `7cb10ed4…` 相同；`IDENTITY VERDICT: PASS`；git 失败封闭负控 PASS。
- 导入控制：`SG19ImportControl` PASS；`SG19ImportNegative` 在 `LorentzSpacetime.toC2` 处恰 1 条 unknown-constant error；SG-18…SG-06 导入正负控、Chain.noConfusion 回归、禁用词扫描（233 文件 0 发现）均按预期。
- 回归：SG-18…SG-06（含 SG-11R）共 14 个旧审计与 SG-18…SG-11R 共 8 个旧期待类型 harness 均 PASS。
- 增量构建：`lake build` 使用既有缓存，未清缓存、未隔离重建；Mathlib 既有未跟踪草稿按 review 记录披露。
- 类型附录：`notes/SG_19_TYPES.md`（`scripts/gen_types_appendix_sg19.py logs/sg19_run1/audit.log` 生成）。
