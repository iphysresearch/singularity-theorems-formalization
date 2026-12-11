# Tidal G1/G2/G3 数学验收与最终源码验证合同

2026-11-25，Asia/Shanghai。**MATH_AND_STAGE45_ACCEPTED；NEW_FINAL_V_NOTEXECUTED；LITERATURE_COMPLETENESS_OPEN。** Stage45 实际有界检查与独立最终判词 `SUPPORTED_BOUNDED_STAGE45_LITERATURE_FAILURES_AND_FINAL_V_SOURCE_PREPARATION` 已接受；本件是正式源码验证准备合同，须与代码同一提交 V 后才由根启动新31步。它不是最终内核V回执。

**原 A∧B∧V 的 COMPLETE 保持；G1/G2/G3 数学链已按 Stage44 的实际源码与有界独立验收接受；本次新 combined final V 尚未执行。** 新 epoch 的总 goal 仍保持 ACTIVE。旧 ABV 的 clean/fresh 回执仅认证其原源码，不能代替本次验证。

## 已接受的数学范围

| 项目 | 实际入口与验收边界 |
|---|---|
| G1 | 实际 C² finite/six tidal matrix、实际 Riem/Jacobi/共轭点与 affine/frame/gauge/time-reflection 链；实际 rotating wave 的 ALL fixed parallel unit-field 指标非负与负矩阵/共轭分离。该 wave 的原 causal genericity 失败已证，只作为 G1 独立控制例。 |
| G2 | `RadialWarp.G2Strict.actual_global_strict_instance` 在一个固定、连通、四维 smooth spacetime S 和同一个实际 whole embedded S³ 初始 I 上给原 H、frozen N、两规定完整测试族各自实际非空、同一完整 null 线的 L¹ 负 Ricci 全积分与负原 six-M、实际共轭点及 ¬NewFixed。 |
| 同 S/I 严格性 | `baseline_implies_same_N` 保留原 New⇒N 及相同 S/I；`no_reverse_rule_on_common_H` 用上述同一个实际实例证明原 H 下逆向规则失败。未改 Old/New 定义、平均等号情形或冻结 N。 |
| G3 | 原三几何入口及过去/未来 dual 共五 case，经实际 curvature budgets 与 ALL-Mix 推到 literal HP p.538 primary causal core；`c2_tidalHP_finiteAffineEndpoint` 无外部 global-core、incompleteness 或 endpoint 参数。G2 实际消费 compact-hypersurface case，不声称五个 case 各有独立严格反例。 |
| 实际最大域端点 | `G2Strict.finite_actual_affine_endpoint` 及 smooth 版保留同一实际最大 G/D，∀t∈D 为非零未来 causal 速度，存在有限实数 T，使 `(IsLUB D T ∧ ∀t∈D,t<T) ∨ (IsGLB D T ∧ ∀t∈D,T<t)`。D 从未预设为 ℝ；未取到的有限端点给实际 proper D。完整 negativeNullLine 本身不被说成这条不完备 G。 |
| 原 B 正向见证 | `BounceWindow.actual_goalWitness` 继续在同一生产根被实际消费，给其自身同一 Bounce spacetime 的 H/New/¬Old 与原同线补偿。它与新 G2 的 H/N/¬New 实例分列。 |

保留原 HP 的 chronology、genericity、几何入口、曲线类别与时间量词；结论是有限上端点或下端点，不强化为未来不完备。不加入非紧 Cauchy 面或未经定义的 global-hyperbolicity 假设。SCC/WCCC 的场方程、最大 globally-hyperbolic development 与 metric-inextendibility 不由本端点结论推出。

数学基线是 `93c940c4de936569a271d545bbcbad7b4df91dd5`；Stage44 独立判词为 `SUPPORTED_BOUNDED_STAGE44_ALL_LINE_FROZEN_N_AND_SAME_S_I_STRICT_G2`。实际范围见已验 [Stage44 report](SG_TIDAL_STAGE44_REPORT_20261125.md) 与 [G123 closeout](SG_TIDAL_G123_MATH_CLOSEOUT_20261125.md)。冻结 N 源 `SingularityLab/Geometry/C2TidalHPBranchTotal.lean` 的 SHA256 为 `19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f`。

## 文献比较的明确边界

绑定的 [Stage44 文献更新表](SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md) 保留 SHA256 `04f05f15f4731dcd6cc093d391f96f5b40240701c129b3cd871e73f6fe92827e`，旧矩阵保持原字节。该表冻结的是当时实际 primary 读取与解析/形式状态；本草稿不改表、不把表内待包装项追溯成当时已经编译。

本次新增 `RadialWarpLiteratureFailures` 的 25 个公共声明，对同一实际 G2 分别给 NCC、timelike SEC 必要条件及 CE 独立双端严格正 liminf 条件的精确失败包装。CE 使用 `(atBot : Filter ℝ).prod (atTop : Filter ℝ)`，不是对称截断子网；真实 L¹ 极限与 real/ereal liminf 的有界性分别处理。root 已报告其增量 r2 实际 PASS；Stage45 整根/完整类型公理/消费者/依赖/scan/独立 FINAL 尚须在正式 readiness 中登记实际回执。

**Borde 1987 为 `UNKNOWN / PRIMARY_ACCESS_OPEN`；文献完整性仍 OPEN。** 未取得原文的精确平均、重复区间、曲线类别、genericity、全球入口与方向量词不得用二手材料补齐。KR 原分段 C¹/H¹ 严格触发条件、FG/FK 的全部未来 normal/S-ray、初始 θ、QEI 与量子 SEE/state/T-regularity 等未对齐项继续 UNKNOWN。缺乏某项证书不是该原条件的反证。

本阶段可声称指定生产谓词已形式化失败、指定同 S/I 原 New⇒N 严格逆失败；不能声称排除全部 averaged/QEI 文献、超越 Borde 或完成所有论文比较。一般向量场指标方法容许转动早有文献基础；项目 six-M 为实际可计算证书，不作变分原理优先性声明。

## 新最终 V 的源码合同

当前已安装 `audit/TidalFinalGoalCheck.lean`：只 import `SingularityLab`，2146 个实际 full-name 类型及 axiom 命令、306 个实际 example 应用；覆盖 G1、五支/dual、same-S/I New⇒N、actual strict G2/两非空完整族/同线 L¹ 负 Ricci 与矩阵、直接新总定理的实际 G/D 端点、原 Bounce 正向见证和四个实际文献失败消费者。`audit/TidalFinalDependencies.lean` 在候选基础上将 Gate→matrix 的不存在单跳修为经实际 restricted 包装的两条直接边，逐声明模块递归 TYPE+实际 VALUE（含 private/off-prefix），76 条直接 VALUE 路线及具体 G2 不替换为 wave spacetime 的控制；通用 form 代数与 Minkowski.E4 允许。静态计数和源码存在不替代运行结果。

正式 readiness、实际消费者/依赖审计、三份新脚本及数学源码必须在**同一个源码提交 V**。已安装 harness 的 CLI 仅三参数：

```sh
bash scripts/sg_tidal_final_verify.sh TAG V40 notes/SG_TIDAL_FINAL_READINESS_20261125.md
```

其中 V40 必须为当次真实 40 位提交；TAG 必须独占且新建。ISO 固定为本项目物理路径 `.lake/tidal-final-isolated-TAG`，无第四路径参数，support 与 external integrity 都检查 realpath。锁定 Lean `leanprover/lean4:v4.33.1` 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。只允许 serial 唯一 validator；不得清理原缓存、重建 Mathlib 或共享可变依赖缓存。

新 31 步须实际完成隔离 clone、物理独立依赖副本、Mathlib no-build gate、干净自身 `lake build SingularityLab`、全根全传依赖 `lake env leanchecker --fresh SingularityLab`、两新 only-root 真实消费者/依赖命令、全传依赖/import/placeholder/standard-three-axiom 控制、负控制、全 manifest/HEAD 同一性和外部 integrity。仅允许 `propext`、`Classical.choice`、`Quot.sound` 或子集。每步保留真实八字段返回码；旧步骤计数/旧常数总数/旧 HEAD/旧 ABV 回执不能替代新值。

## 已取得的实际 Stage45 证据与待执行项

root_r2、consumer_r2、dependencies_r2、harness_static_r1、scan_r1 五个独占运行均FINISHED、真八字段rc0/external integrityPASS；1052 pre/post清单同 `fd526083e6e980b2a693f1a10729af3f657df0387e178933b47dcc60a973da63`。root9477jobs，scan772files0findings，35实际依赖目标与76直接VALUE边均PASS。2146actualtype/std3/306examples；旧2121type与181source精确保留。实际全部hyp见inventory，不由本文缩略说明取代。

- Stage45 report `1a5a43123878fb059f8fcf720ef148123be6ef0340e5bb179fc292de524f9527`，追加独立验收前 `eb6d6a1c9d63d10d934da5e8dad54b94fbce10aef3c958e5bc4908a33831ce46`。
- actual inventory `af2ccd60a2435b7dc1fcbe760df31eba6884c45e3cbee8013e40a2ce7e6d7c4c`。
- review `b7a0ced73fa573289c2a38078d8e6fd05eee6d832834f4d3680e3fa0e36e8fb1` / snapshot `10109838906b6e92b8fde294adc046357e5813f4202abc2502b425b463f5c5a2` / actual readback `869713aa4ed689c22802b312fdb67a577b027cb9b9c6a041a60db5b3fe3522e9`。

本合同连同安装脚本内 READINESS_ARTIFACTS 全部真实路径须tracked于同一源码提交V；每项实字节SHA由新RUN_CONTRACT在bind_pre核对。新三harness脚本已实际静态验收固定本项目物理ISO拒extraarg/clone越界；脚本不从文字自行推断数学验收。

失败历史保持不可改：literature_r1 API/类型推断和deps_r1错误direct单跳均FAIL；真实修复后新tag通过。未改生产N、Old/New、矩阵或HP结论，无新增axiom/sorry或生产heartbeat/recDepth。

下一步：全部上述源码与合同同一次local checkpoint后，使用实际 `git rev-parse HEAD` 的40位V启动唯一31步新最终运行。新V在真正运行前保持NOTEXECUTED，运行后仅依实际全31步真实退出码、全root fresh、独立物理依赖、源码同一性和external integrity给结论。Borde一手原文缺失仍使文献完整性OPEN，r7补查见 `notes/SG_TIDAL_BORDE_PRIMARY_BOUNDED_R7_20261125.md`；即使形式内核V通过也不把此项自动闭合。
