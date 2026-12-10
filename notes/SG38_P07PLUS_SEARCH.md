# SG38 P-07+ 独立见证搜索记录（2026-11-14；P-07+ 独立轨，与 P-03 分离）

依据：任务书 `SG38-Q2GENERAL-20261113`——在同一实际时空中独立寻找 `H ∧ New ∧ ¬Old` 的非平凡见证，测试族非空、负 Ricci 被平均补偿；见证找到并形式验证之前不声称弱化条件或创新。冻结定义见 `notes/P07PLUS_CONTRACT.md` §1（`HFixed`/`NewFixed`/`OldFixed`，光滑层 `LorentzSpacetime`，`Fact (finrank = 4)`）。

## 1. 结论

**未找到见证。P-07+ = `OPEN_WITH_CONTROLS`（不变）。** 不声称弱化条件或创新结论。本轮新增两条形式记录（`SG38P07Spec`/`SG38P07`，C1 先于证明，审计见 `audit/SG38Check.lean`）：

| 记录 | Lean | 内容 |
|---|---|---|
| P07-S1 | `SG38P07Spec.planeWaveFamilyNotPackage` | 任一光滑平面波 `PlaneWave.spacetime q`（含 SG37 的 `q ≡ 2`、`q ≡ −2` 及**符号变化**的剖面——沿测试线 `Ric` 局部为负而平均可补偿的那类）都不承载 `P07PlusSameSpacetimePackage`：冻结消除 `p07Plus_planeWave_elimination`（平面波非 causal generic）的消费者 |
| P07-S2 | `SG38P07Spec.twoChartNotSmooth` | SG38 P-03 控制对象 `TwoChart.S` 的 `eMinus` 图卡度规在原点任一邻域非 `C³`（冻结 `StrictC2.not_contDiffOn_three_g`）：它不是光滑层时空的 `C²` 读数，P-07+ 的光滑层谓词对它不适用（类型层面不在候选域内） |

“同一时空”的含义：P-07+ 合同要求 `H`、`New`、`¬Old`、非空测试族、负 Ricci 与补偿都在**同一** `S` 中（不拼接模型/度规/测试线）。本轮的 P-03 控制对象（严格 `C²` 两图卡时空）不在光滑层，因此不能兼作 P-07+ 候选；两条轨道分离（审计 `SG38-INDEP … imports*` 16 行全假）。

## 2. 结构约束（已形式化，冻结）

- 任一见证必因果不完备（`p07PlusWitnessIncomplete`，冻结 SG-06 `hawking_penrose_halfline`）。
- 同时须含完整类时与完整类光测试线（非空测试族）——即不完备只能是**部分的**：有完整测地线、也有不完备测地线。
- `CausalGeneric` 须沿每条因果测地线成立；`HPTrappingCondition` 须成立；时序性须成立。

## 3. 本轮筛选（解析；除 §1 两条外均未形式化，不作结论依据）

| 候选族 | 结果 | 理由 |
|---|---|---|
| 平面波（含符号变化剖面） | 排除（形式，P07-S1） | 非 causal generic；且因果完整 ⇒ `¬(H ∧ New)`（冻结） |
| 平直 FLRW | 排除（冻结） | `TPA ↔ a` 常数；`¬(TPA ∧ CausalGeneric)` |
| 大爆炸型 FLRW/Kasner（非平直、有初始奇点） | 不可作见证（手算） | 所有过去方向因果测地线不完备 ⇒ 无完整测试线 ⇒ 测试族空（`New` 空真，违反非空要求） |
| Schwarzschild/Kruskal 型真空黑洞 | 不可作见证（手算） | `Ric = 0` ⇒ `Old` 成立（`¬Old` 失败）；另：径向类光测地线沿主类光方向，生成条件可能失败（待文献核对） |
| 上述黑洞的局部 NEC 违反物质扰动 | 未构造 | 原则上可能同时含完整与不完备测地线、局部负 Ricci；但须在光滑层构造整体光滑时空并验证 `CausalGeneric`、`HPTrapping` 及**所有**完整测地线上的平台平均——本轮未尝试，不作任何候选声称 |
| SG38 P-03 控制对象 `TwoChart.S` | 不在候选域（形式，P07-S2） | 非光滑 |

## 4. 文献对照（待核，不作结论）

沿用 `notes/NEXT_ROUND_ROUTE.md` §4：Fewster–Galloway arXiv:1012.6038；Fewster–Kontou doi:10.1088/1361-6382/ab685b。元数据与维度对照未核；不以 ANEC/AWEC/Tipler/Fewster 条件替代冻结的 `New`。

## 5. 下一步（若授权）

在光滑层构造一个同时含完整/不完备测地线的具体候选（例如带补偿性局部负能量壳的球对称黑洞），先做解析筛选（合同 §3 顺序），再登记 C1；或尝试证明更强的不可能性（`IMPOSSIBILITY_CLOSED` 方向）。
