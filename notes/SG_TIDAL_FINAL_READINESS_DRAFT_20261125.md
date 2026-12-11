# Tidal G1/G2/G3 最终验证准备草稿

2026-11-25，Asia/Shanghai。**DRAFT；NEW_FINAL_V_NOTEXECUTED；LITERATURE_COMPLETENESS_OPEN。** 本件供 root 在 Stage45 实际 root/type/consumer/dependency/scan 与独立 FINAL 收口后，适配为 tracked `notes/SG_TIDAL_FINAL_READINESS_20261125.md`。它不是该正式 readiness，不授权提前启动最终验证，也不构成 Lean 或 final V 回执。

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

当前已安装 `audit/TidalFinalGoalCheck.lean`：只 import `SingularityLab`，2146 个实际 full-name 类型及 axiom 命令、306 个实际 example 应用；覆盖 G1、五支/dual、same-S/I New⇒N、actual strict G2/两非空完整族/同线 L¹ 负 Ricci 与矩阵、直接新总定理的实际 G/D 端点、原 Bounce 正向见证和四个实际文献失败消费者。`audit/TidalFinalDependencies.lean` 保持已封字节，逐声明模块递归 TYPE+实际 VALUE（含 private/off-prefix），75 条直接 VALUE 路线及具体 G2 不替换为 wave spacetime 的控制；通用 form 代数与 Minkowski.E4 允许。静态计数和源码存在不替代运行结果。

正式 readiness、实际消费者/依赖审计、三份新脚本及数学源码必须在**同一个源码提交 V**。已安装 harness 的 CLI 仅三参数：

```sh
bash scripts/sg_tidal_final_verify.sh TAG V40 notes/SG_TIDAL_FINAL_READINESS_20261125.md
```

其中 V40 必须为当次真实 40 位提交；TAG 必须独占且新建。ISO 固定为本项目物理路径 `.lake/tidal-final-isolated-TAG`，无第四路径参数，support 与 external integrity 都检查 realpath。锁定 Lean `leanprover/lean4:v4.33.1` 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。只允许 serial 唯一 validator；不得清理原缓存、重建 Mathlib 或共享可变依赖缓存。

新 31 步须实际完成隔离 clone、物理独立依赖副本、Mathlib no-build gate、干净自身 `lake build SingularityLab`、全根全传依赖 `lake env leanchecker --fresh SingularityLab`、两新 only-root 真实消费者/依赖命令、全传依赖/import/placeholder/standard-three-axiom 控制、负控制、全 manifest/HEAD 同一性和外部 integrity。仅允许 `propext`、`Classical.choice`、`Quot.sound` 或子集。每步保留真实八字段返回码；旧步骤计数/旧常数总数/旧 HEAD/旧 ABV 回执不能替代新值。

## 正式 readiness 尚需的实际证据

root 须先完成并接受 Stage45 的实际 root/type/std3/consumer/dependency/scan 及独立 FINAL，再将其实际源码、声明库存与有界判词写入以下 tracked artifacts：`notes/SG_TIDAL_STAGE45_REPORT_20261125.md`、`logs/tidal_stage45_public_declarations_20261125.json`、`logs/tidal_g123_stage45_independent_review_20261125.md` 及对应 `_snapshot.json`、`_readback.json`。这些文件连同安装脚本内 `READINESS_ARTIFACTS` 的全部既定项目在 V 下共同绑定；harness 不从 readiness 文字自行推断数学验收。

随后适配正式 readiness，完成源码提交，才启动上述同 V 的唯一新最终运行。新 V 状态在真实运行前始终为 **NOTEXECUTED**，运行后只按实际八字段返回码、完整记录与 external integrity 更新。没有这些新回执，不把本轮总 goal 标为完成。文献 OPEN 独立保留，即使形式内核 V 通过也不能据此写成全部文献已闭。
