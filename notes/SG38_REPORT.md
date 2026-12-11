# SG38 报告（2026-11-14；P-03 主线 general Q2 续：实际曲线族的非直基线、跨图卡、纵向修正判据；P-07+ 独立搜索）

<!-- SG38-VERDICT:BEGIN -->
**SG38 提交方结论（P-03 主线 general Q2 续，判据层）：一般 C² 时空中实际曲线族的一致二阶未来类时判据——基底为实际 null 法测地线（可非图卡直线）、正则性逐 `t` 在可变 atlas 图卡中局部成立（跨图卡）——及纵向修正的抽象平均机制；同一严格 C² 两图卡对象中的正/反控制（机器验证见 §4）。G30 是判据，其二阶前提与 `χ`/曲率/曲面指标的联系仍 OPEN。**
- 机器：**唯一正式运行 `sg38_run1`（V2 `b5637908`）`FINAL VERDICT: PASS (steps + structure)`**（32/32 步；in-place（磁盘门：未建隔离副本）；资源门 PASS；`lake build` 0 模块需重建、0 warning；6 个新模块零输出重新 elaboration 与逐模块 leanchecker；绑定检查 40 依赖边/112 独立性/195 声明三公理/20 条 `#print axioms`；**新根 `leanchecker --fresh SingularityLab` 全闭包 rc 0（40m37s）**；olean 352/352 与 `sg37_run1` 隔离 clean build 逐字节相同 + 6 新；4 负控按因失败）。
- 复核：独立语义复核 ACCEPT_WITH_MINOR_ISSUES（M1 正族在平直扇区、曲率与严格 C² 系数未进入；M2 基线物理上为直线，“非直”是 `ePlus` 读数效应；M3 纵向修正只对三次剖面必要——均以措辞与 OPEN 登记处置）。
- 状态：P-03 = OPEN；P-07+ = `OPEN_WITH_CONTROLS`（独立搜索未找到见证）；不称弱化或创新。
<!-- SG38-VERDICT:END -->

## 0. 起点与封存

- 起点 `c7d9afa7`（SG37 N readback）。SG37 证据复验与封存：`notes/SG38_SEAL_SG37.md`（`sg37_run1` 34/34、结构检查复跑逐字节相同、V2 收口复核 CLOSE_ACCEPT_WITH_NOTES）。
- **SG37 封存范围**：固定图卡 `chartAt E (σ u₀)` 中 `σ(u₀+sw)` 到 `γ(b)` 的**直**弦一致二阶判据（要求 `s=0` 直弦 null）；非一般 Q2。

## 1. 提交链（C1 先于证明）

| 点 | 提交 | 内容 |
|---|---|---|
| BASE | `c7d9afa7` | SG37 N readback |
| S0 | `35baa8e0` | SG37 证据复验、收口复核、封存、磁盘门运行方案 |
| C1 | `99ab05e6` | `SG38Spec.lean`、`SG38P07Spec.lean`、合同（**无证明**） |
| WIP | `173724f8` | `SG38Ctl.lean` 部分计算（检查点） |
| Ctl | `654025ff` | 全部直接控制（不 import 一般证明模块） |
| Main | `405f74d5` | G27–G31 + 根（起草早于 Ctl 提交完成；合同 §6 披露） |
| Consumer/P07 | `7fbb01f7` | 经 G30 的消费者；P-07+ 记录证明 |
| V | `0769592c` | 根 import、审计、4 负控、in-place 运行脚本、合同 §6 |

## 2. 精确结果（一般 `C²` 时空 `S`；`SG38Main`）

| 目标 | 定理 | 内容 |
|---|---|---|
| G27 | `familyDensityC2` | 族在 `(0,t)` 于**某个** atlas 图卡（可随 `t` 变）中读数与 `t` 速度读数联合 `C²` ⇒ 实际密度 `famDensity`（优先图卡范数，图卡无关）在 `(0,t)` 联合 `C²`；一般点版本 `famDensity_contDiffAt_of_chart` |
| G28 | `familyUniformCriterion` | 每个 `t∈[0,b]` 图卡局部正则、基底 null、一阶 0、二阶 <0、基底起点速度相对 `timeField` 未来 ⇒ 一个一致 `δ`：每片 `0<|s|<δ` 连续、逐点 `C¹`、逐点类时、`IsFutureTimelikeC1On`、能量负。跨图卡：图卡集合 `O` 开、紧致盒（`SG35Chart.exists_box`）；未来传播用 SG37 G22 |
| G29 | `normalBaseNullFuture` | `IsNullNormalSurfaceAt` ⇒ 实际最大 null 法测地线在整个最大域上速度范数为 0；`ℓ(u₀)` 未来 ⇒ `γ′(0)` 未来（**用到** `γ` 为测地线与 `ℓ` 为 null 法向） |
| G30 | `normalFamilyCriterion` | 以 `γ` 为基底片、起点 `σ(u₀+sw)`、末端 `γ(b)` 的实际族：G28 的 null 基底与未来基底由 G29 **推出**；端点恒等是族的性质（前提，原样转入结论）；类时/未来/`C¹`/能量/一致 `δ` 推出 |
| G31 | `longitudinalAveraging` | 抽象标量机制：(a) `∫₀^b Q<0` ⇒ 存在 `ν(0)=ν(b)=0` 使 `Q−4ν′ ≡ avg Q < 0`；(b) `∫₀^b Q ≥ 0` ⇒ 任一可容许 `ν` 都使某点 `Q−4ν′ ≥ 0`。“校正族二阶系数 = `Q−4ν′`”的一般几何恒等**未证**（OPEN），只在控制中由闭式核对 |
| 根 | `sg38MainRoot` | G27 ∧ G28 ∧ G29 ∧ G30 ∧ G31 |

## 3. 控制（同一实际对象 `TwoChart.S`：严格 `C²`、两图卡；`SG38Ctl`/`SG38CtlConsumer`）

`g = −dt² + a(t)²dx² + dy² + dz²`，`a = 1+|t|³`；atlas `{eMinus (t<1), ePlus (t>−1)}`，优先图卡在 `t=0` 切换。

- Ctl-A `tcSurfaceData`：`σ(p,q)=(−5/4−q²/4, p, −5/4+q²/4, q)` 在 `eMinus=chartAt(σ 0)` 中 `IsNullNormalSurfaceAt`、`ℓ(0)` 相对 `timeField` 未来、`χ(∂_q,∂_q)=−1`、`normalDom = univ`、`normalGeo = γ`，`γ(t)=(−5/4+t,0,−5/4+t,0)`（新引理 `shiftLine_isSpacetimeGeodesic`：任意时间偏移的物理直线是实际时空测地线）。
- Ctl-B `tcFamilyClosedForm`：修正族密度 `−(14/125)s²`；未修正族 `s²(φ′+φ′²)`；两族能量同为 `−(7/50)s²`。
- Ctl-C `tcFamilyWitness`：对每个 `δ>0`，修正族给出 `IsFamilySurfaceConnection`（跨图卡：每片从 `eMinus` 区域进入 `ePlus` 区域）。
- 消费者 `tcFamilyViaCriterion`：逐 `t` 选图卡（`t<2` 用 `eMinus`，否则 `ePlus`）验证 `IsChartC2FamilyAt`、一阶 0、二阶 `−28/125`，**经 G30** 得连接；审计证实不到达直接见证引理。
- 反控：N1 `tcZeroParamNull`（`s=0` 即 `γ`，非逐点类时）；N2 `tcUncorrectedSpacelike`（未修正实际族：同端点、同负能量，但 `t=0` 处 `(6/25)s²>0`，二阶系数 `12/25>0`——**对该三次剖面**纵向修正承重；复核 M3：线性剖面 `ν=0` 已给出 `−(6/25)s²`，故不声称 `TwoChart.S` 中连接需要修正）；N3 `tcReversedPast`（反向片逐点类时但处处过去指向）；N4 `tcDirectionX`（`x` 方向坐标位移族密度 `(4/25)s²a(−5/4+t)²>0`，全程类空：族的选取承重）；N5 `tcCrossChart`（无 atlas 图卡在 `[0,5/2]` 上含基线；`γ(5/2)∉ source(chartAt(σ 0))` ⇒ SG37 G26 前提失败；`ePlus` 读数非直线；每片优先图卡由 `eMinus` 切到 `ePlus`）。

## 4. 机器验证（A 类）

唯一正式运行 `sg38_run1`（run_id `20261113T162424Z-479841-sg38_run1`，2026-11-14 00:24:24 → 01:07:3x +08；`setsid nohup` 脱离、worktree 内 in-place、运行期间未提交、未写项目树）：

- 资源门：`/home/disk` 可用 399 GiB（95%）、可用内存 1473 GiB、负载 4.15、`/dev/null` 为字符设备 ⇒ `RESOURCE GATE: PASS`。
- 项目侧：HEAD == V2 且已跟踪树干净（始末）；`c1_unchanged`（C1 `99ab05e6` → Ctl `654025ff` → V2 祖先链；`SG38Spec.lean`/`SG38P07Spec.lean` blob C1 = V2；证明文件在 C1 不存在；`SG38Main`/`SG38CtlConsumer` 在 Ctl 不存在）；`lean_scope`（BASE `c7d9afa7` → V2 只新增 SG38 Lean 文件、审计、负控与根追加 import）；源码绑定；`lean_source_scan` 8 文件 0 发现；原始扫描 CLEAN（`sorry/admit/extern/unsafe` 词边界，合同 §6）。
- **in-place 构建（未建隔离副本，磁盘门）**：`lake build --no-build Mathlib` rc 0；`lake build SingularityLab` rc 0，`Built SingularityLab` 0 行（V2 源码下已是最新）、`Built Mathlib` 0、warning 0；6 个 SG38 模块重新 elaboration 输出为空。**工程外隔离 clean build：NOT EXECUTED（磁盘门）**——等价性证据：352 个既有 olean 与 SG37 隔离 clean build（`sg37_run1`）逐字节相同。
- **绑定检查** `audit/SG38Check.lean`：`SG38-BIND PASS`；40 条依赖边全真；112 行独立性全假（9 个直接控制 × 10 个一般定理（含 SG37 G22/G23/G26）、消费者不到达 4 个直接见证引理、`SG38Ctl` 传递 import 不含 Main/Consumer、P-03/P-07+ 传递 import 分离 16 行）；声明表 195（spec 62 / 其他 133），非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 5；20 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **内核**：6 个新模块逐模块 `leanchecker` rc 0、输出为空；**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0、输出为空（00:26:59 → 01:07:36，40m37s）**。
- **olean 同一性**：`OLEAN-IDENTITY PASS unchanged=352/352 new=6`（对照 `logs/sg37_run1/oleans.sha256`；根 olean 因新增 import 而变化）。
- **负控**：`SG38-NEGDEP false edge not reached`（真边先确认）、`SG38-NEGAX nonstandard axiom: [sorryAx]`、`SG38NegUncorrected.lean:9:2` linarith 失败（tactic 层 smoke test，N2 的重复）、`skipKernelTC` 注入的 `SG38Neg.bad`：`#print axioms` 显示无公理而 `leanchecker` 报 `(kernel) declaration type mismatch`；4 个 `EXPECTED-FAIL OK`。
- 结论文件：`logs/sg38_run1/FINAL_VERDICT.txt` SHA256 `ba58a2192ce1ed37b2887e559362e837915fc2971c748d98e7568a50dd2b4a53`；`logs/sg38_run1.integrity.json` SHA256 `49e95ffb4873aedf2834be92fa8ee1fa89fbe461e5b8d4afc06ab58c702bcb5d`（PASS，failures 空，32 行，375 源码路径）。控制台副本 `logs/sg38_run1.console.log`（运行时写在工程外，运行后复制）。
- 运行前演练（不计为运行）：同一脚本的工程外副本（日志根/锁/报告在 job 临时目录、仅 fresh 重放替换为空操作）端到端 `FINAL VERDICT: PASS (steps + structure)`；项目树未受影响。

## 5. 独立语义复核（B 类）

`review/sg38/SEMANTIC_REVIEW.md` = **ACCEPT_WITH_MINOR_ISSUES**（无 soundness 问题；3 medium、4 low、4 info；被审 V `0769592c`）。复核者手算核实密度、修正常数、能量、`ℓ` null/法向、`χ = −1`。处置（合同 §7/§8；Lean 不改）：
- **M1**：正族在完全测地、平直的 `x=0` 扇区中运动——严格 `C²` 系数 `a(τ)` 与曲率不进入正族；负二阶只来自 `χ_zz=−1`。如实披露；曲率决定性跨图卡控制 OPEN（本族型中不可得：`x` 方向坐标族二阶平均 `≥0`，手算）。
- **M2**：控制的“非直基线”是坐标效应：`γ` 物理上为直线（在 `eMinus` 与整体坐标 `H` 中直），只在 `ePlus` 读数中非仿射；一般性在**定理层**（G27–G30 不含直线性或单一图卡前提）。
- **M3**：纵向修正只对所选三次剖面承重；不声称其在 `TwoChart.S` 中必要。
- **L1**：G30 是判据——几何内容在一阶/二阶前提中；与 `χ`/指标形式/曲率的联系 OPEN。L2 登记；L3 合同散文勘误；L4 C1 dev 日志未落 rc（构建日志显示成功）。

## 6. 剩余缺口（P-03 仍 OPEN）

- 一般构造：由任意非直基线 `γ` 构造满足 G30 前提的族（需 `γ` 图卡读数高于 `C²` 的正则性等）未形式化；G30 的族是前提。
- 纵向修正的一般几何恒等（校正族二阶系数 = `Q − 4ν′`，需测地方程与 Christoffel 恒等）未形式化；G31 为抽象机制。
- G28 的二阶系数与曲面指标 `I(V)+χ`（SG34/SG35）在一般族上的对应未形式化。
- 控制正族在 `TwoChart.S` 的完全测地平直扇区 `x=0` 中运动：严格 `C²` 系数 `a(τ)` 与曲率不进入正族密度（`a` 只进入 N4）；控制基线物理上为直线，“非直”只是 `ePlus` 读数效应（复核 M1/M2）。曲率决定性的跨图卡控制、真正非测地直线（物理弯曲）基线的控制：OPEN。
- G30 的几何内容全在一阶/二阶前提中；它与 `χ`、指标形式、曲率的联系（即真正的 Q2 后半）未形式化（复核 L1）。
- Q3（全局因果）、Q4（紧性）、Q5（Cauchy 矛盾）、完整 C² HP、pre-focal 锐性：OPEN。
- P-07+：未找到见证（`notes/SG38_P07PLUS_SEARCH.md`），`OPEN_WITH_CONTROLS`。不声称弱化条件或创新。

## 7. 环境与边界

Lean v4.33.1、Mathlib `0df444a`；worktree `.lake` 非共享；`/home/disk` 95%：本轮**不建隔离副本**（in-place 运行，见合同 §4/§6）；未 push/上传/删除/改依赖/改他工程。
