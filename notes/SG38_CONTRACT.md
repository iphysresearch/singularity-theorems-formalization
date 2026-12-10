# SG-38 合同与 C1 登记（2026-11-13；P-03 主线 general Q2 续轮 + P-07+ 独立搜索；先于任何 SG38 证明）

## 0. 范围、起点、指令回执

- 起点：SG37 N readback `c7d9afa7`（`sg37_run1` PASS，本轮已复验并收口：`notes/SG38_SEAL_SG37.md`）。分支 `worktree-sg35-q2a`；主检出 `singularity-lab` 仍 `282fac33`，不 merge/push/upload。
- 指令：`SG38-Q2GENERAL-20261113`（首条）+ `SG38-EFF-20261113`（工作中途；定点读取/复用已证引理/简洁日志/不重复构建；不省略证明、非空控制、独立语义复核、全闭包验证与安全门）。两条均已回执于 `notes/SG38_SEAL_SG37.md` §5。
- SG37 封存范围（先决）：固定图卡**直**基弦的 G26 判据，不是一般 Q2；非直/非 null 基线、跨图卡、一般纵向修正均 OPEN（`notes/SG38_SEAL_SG37.md` §4）。
- 目标：同一实际 `C²` 时空 `S`、同一 `σ`/`ℓ`/`u₀`/`w`/`γ = normalGeo`/固定末端 `γ(b)` 下，**取消 SG36 弦**，用任意实际曲线族 `c : ℝ → ℝ → X`：
  (i) 非直基线（`γ` 不是图卡直线也可）；
  (ii) 跨图卡（正则性只要求逐 `t` 在**某个** atlas 图卡中局部成立，图卡可随 `t` 变）；
  (iii) 纵向修正（由 `ν` 参数化的族；抽象平均机制 G31 证明负二阶可被补偿，正二阶不可）。
- 资源（21:09 +08）：96 核、内存 1.5 TiB、负载 ~1.7；`/home/disk` **95%**（399 GiB 可用）。用户明确低写串行、不做全树复制/清理、不放宽门；正式运行计划见 §5。

## 1. C1 文件（先于证明；已在 C1 提交）

`SingularityLab/Geometry/SG38Spec.lean`（P-03 轨）：
- 构造 `famDensity S c s t = gA (c s) (vel (c s)) (vel (c s)) t`（优先图卡范数，图卡无关）、`famRead e c`、`famVelRead e c`。
- 前提 `IsChartC2FamilyAt c t`：`∃ e ∈ atlas`，(0,t) 附近 `c·∈ e.source`，`famRead e c` 与 `famVelRead e c` 在 (0,t) 联合 `C²`。
- 结论 `IsFamilyTimelikeConnection S c b δ`（每片连续、逐点 `C¹`、逐点类时、相对 `timeField` 未来类时、能量负）与 `IsFamilySurfaceConnection …`（再加基底片 = `γ`、起点 `σ(u₀+sw)`、末端 `γ(b)`）。
- 目标 G27 `FamilyDensityC2`、G28 `FamilyUniformCriterion`、G29 `NormalBaseNullFuture`、G30 `NormalFamilyCriterion`、G31 `LongitudinalAveraging`、根 `SG38MainRoot S = G27∧G28∧G29∧G30∧G31`。
- 控制：`sigTC`/`ellTC`/`gamTC`/`phiTC`/`nuTC`/`famPhys`/`famTC`/`revTC`/`famXTC`；`TCSurfaceData`、`TCFamilyClosedForm`、`TCFamilyWitness`、`TCFamilyViaCriterion`、`TCZeroParamNull`、`TCUncorrectedSpacelike`、`TCReversedPast`、`TCDirectionX`、`TCCrossChart`、`SG38Controls`。

`SingularityLab/Geometry/SG38P07Spec.lean`（P-07+ 独立轨；不 import 任何 SG38 P-03 模块）：
- `PlaneWaveFamilyNotPackage`（任一光滑平面波 `q`，含符号变化的 q 与 SG37 的 `q≡±2`，均不承载 `P07PlusSameSpacetimePackage`）、`TwoChartNotSmooth`（`TwoChart.S` 的 `eMinus` 图卡度规在原点邻域非 `C³`，故不是光滑层的 `C²` 读数）、`SG38P07Records`。
- `P07PlusWitness` 未声明存在、不闭合；状态 `OPEN_WITH_CONTROLS`。

独立 typecheck：`logs/sg38_dev/SG38Spec_c1.log`、`logs/sg38_dev/SG38P07Spec_c1.log`（各 `lake env lean -DautoImplicit=false`，rc 0、0 error）。

## 2. 控制设计（同一实际对象 `TwoChart.S`：严格 `C²` 两图卡时空）

`g = −dt² + a(t)²dx² + dy² + dz²`，`a = 1 + |t|³`（原点仅 `C²`），atlas `{eMinus (t<1), ePlus (t>−1)}`，优先图卡在 `t=0` 切换；`timeField` 为输运的物理 `e₀`。

- 曲面 `σ(p,q) = (−5/4 − q²/4, p, −5/4 + q²/4, q)`；`eMinus = chartAt (σ 0)`；`ℓ = (1 + q²/4, 0, 1 − q²/4, −q)`（null 且切于 σ）；`w = ∂_q`；`χ(∂_q,∂_q) = −1`。
- `γ(t) = (−5/4 + t, 0, −5/4 + t, 0)`（物理直线，`y = x` 非零，避开 SG-21 的物理直线族；`ePlus` 读数 `(t, −4t + t², …)` 非直线 ⇒ 非 straight baseline）。
- `b = 5/2`：`γ(0)` 仅在 `eMinus`、`γ(b)` 仅在 `ePlus`（`γ(5/2) = H⁻¹(5/4, 0, 5/4, 0)`，`u₀ = 5/4` 不在 `eMinus.target` 的补集之外）——**无 atlas 图卡包含整条基弦**；且 `γ(5/2) ∉ source(chartAt (σ 0))` ⇒ SG37 G26 前提失败（`TCCrossChart` 第 1、2 条）。
- 族 `Φ_ν(s,t) = γ(t) + φ(t)(σ(0,s) − σ(0,0)) + s²ν(t)L`，`φ(t) = (1 − 2t/5)³`，`L = (1/2,0,−1/2,0)`；密度 `g = s²(φ′ + φ′² − 2ν′)`（手算；`φ′ = −(6/5)(1−2t/5)²`；`eMinus` 中 `x = y = z = 0` 时 `g(ẋ,ẋ) = ẋ₁² + …`，`ePlus` 中 `x − y = 0` 且速度保持该关系）。
- `ν = nuTC`：`ν(0)=ν(b)=0`，`ν′ = (φ − 1 + (18/25)(1 − φ^{5/3}) + 14/125)/2` 使 `φ′ + φ′² − 2ν′ ≡ −14/125 < 0` ⇒ 密度恒 `−(14/125)s²`（全程类时，含两图表与切换点 `t=0`：`t=0` 处 `φ′(0)=−36/25`，`x=z=0`，`g=−1+2.0736−1.288=−14/125`）。
- 未修正 `ν ≡ 0`：同一端点、同能量 `−(7/50)s²`，但 `t=0` 处密度 `(6/25)s² > 0`（非类时）⇒ 纵向修正确实改变判据结局（N2）。
- 能量：`t↦ −5/4 + t` 且 `a(γ⁰)=1` ⇒ `∫ g = −b + (14/25)·(5/2)`… 精确值由证明给出，C1 登记为 `−(7/50)s²`（两族相同；不受纵向修正影响，因为 `∫ν′ = 0`）。
- 反控：`TCZeroParamNull`（`s=0` 即 `γ`，密度 0）；`TCReversedPast`（反向校正片逐点类时但过去指向）；`TCDirectionX`（`x` 方向位移族密度 `(4/25)s²a² > 0`：同一端点、全程类空）；`TCCrossChart`（无图卡包含基弦、`γ(b)` 不在 `chartAt(σ 0)` source、`ePlus` 读数不直、每片优先图卡从 `eMinus` 切到 `ePlus`）。
- P-07+ 记录：`PlaneWaveFamilyNotPackage`、`TwoChartNotSmooth`（见 §1）。

## 3. 规则

- C1 提交后不改 `SG38Spec.lean` / `SG38P07Spec.lean`；若目标原样不可证，先登记 C1b（新文件）再证明。
- 三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控注入除外）；不改冻结文件（根只追加 import）。
- 顺序：C1 → 直接控制（`SG38Ctl.lean`，不 import 任何 SG38 一般证明模块）→ 一般证明（`SG38Main.lean`）→ 消费者（`SG38CtlConsumer.lean`，经 G27/G28/G30）→ 绑定/依赖/公理审计（`audit/SG38Check.lean`）+ 负控 → V → 一次独立只读语义复核与处置 → 唯一正式运行（`sg38_run1`，`setsid`，运行中不改 HEAD）→ N/readback。
- G31 是抽象标量机制；"校正族的二阶系数 = `Q − 4ν′`" 的几何恒等**不**作一般目标（OPEN），只在控制中以闭式验证（如实写进报告）。
- 不弱化、不创新：P-03 OPEN、P-07+ `OPEN_WITH_CONTROLS`。

## 4. 验证与资源（对应 SG38 任务书的安全门）

- 隔离副本 17 GiB/次（SG37 实测）；`/home/disk` 95%、399 GiB ⇒ **不建新隔离副本**（全树复制被用户明确禁止）。
- 正式运行改为 worktree 内：HEAD==V 与树干净（始末）、`lake build` 增量、新模块逐模块 `leanchecker`、**新根 `leanchecker --fresh SingularityLab` 全闭包重放**、绑定/依赖/公理审计、负控、olean 同一性对照 `logs/sg37_run1/oleans.sha256`（346 旧 olean 未变 + 新模块）。
- 工程外隔离 clean build：**NOT EXECUTED（磁盘门）**，作为本轮验证强度相对 SG37 的差异如实登记，不在报告中写成"同 SG37 强度"。

## 5. 交付

真实证明源码、控制、审计、负控、`review/sg38/`（独立语义复核 + 处置）、`logs/sg38_run1/`（退出码/哈希/FINAL_VERDICT）、`notes/SG38_REPORT.md`、`notes/SG38_READBACK_N.md`、HANDOFF/PROGRESS/CROSS_PROJECT_LOG、GAP_LEDGER/P03_MAINLINE/P07+ 状态更新；本地提交，不 push/上传。

## 6. V 阶段记录（2026-11-14；先于独立语义复核与正式运行）

- 提交链：C1 `99ab05e6`（SG38Spec + SG38P07Spec + 合同，先于证明）→ WIP `173724f8`（SG38Ctl 部分计算）→ Ctl `654025ff`（全部直接控制；不 import 任何 SG38 一般证明模块）→ Main `405f74d5`（G27–G31 + 根）→ Consumer/P07 `7fbb01f7` → V（本提交：根 import、审计、负控、脚本）。
- **程序偏差（如实登记）**：`SG38Main.lean` 在工作区中**先于**最后一批直接控制完成即已起草并编译；提交顺序为 Ctl 先、Main 后。缓解：直接控制陈述在 C1 冻结；`SG38Ctl` 的传递 import 闭包不含 `SG38Main`/`SG38CtlConsumer`（审计 `SG38-INDEP SG38Ctl imports*`）；9 个直接控制 × 10 个一般定理（含 SG37 G22/G23/G26）的可达性全部为假。
- **更正**：中途曾以为 `IsChartC2FamilyAt` 需 C1b（读数 `C²` 推不出 `t` 速度 `C²`）；实际 C1 定义已同时要求读数与 `t` 速度读数 `C²`，**无需 C1b**，未登记 C1b。
- 新增（非 C1 冻结物，为证明所需）：`SG38Ctl.shiftLine_isSpacetimeGeodesic`（冻结 SG-21 `physLine_isSpacetimeGeodesic` 只覆盖时间偏移 0 的物理直线；本轮基测地线时间偏移 −5/4）。登记辅助定义 5 个：`famVelOf`、`phiD`、`nuD`、`famVel`、`phiAnti`（审计 `rfl` 绑定）。
- 原始扫描（注释盲）在 C1 冻结文件 `SG38Spec.lean:36` 的英文 `admits` 上会命中子串 `admit`；SG38 原始扫描对 `sorry/admit/extern/unsafe` 用词边界（`\b`），其余记号仍按子串（与 SG37 相同）；注释感知的 `lean_source_scan.py` 8 文件 0 发现。此为扫描模式细化，如实登记。
- 负控（4 个，`review/sg38/negctl/`）：`SG38NegFalseDep`（假依赖边：直接见证不到达 G30）、`SG38NegSorryAxiom`（`sorryAx` 门）、`SG38NegKernel`（`skipKernelTC` 注入，`leanchecker` 必须拒绝）、`SG38NegUncorrected`（**tactic 层 smoke test**，N2 的重复，非反例）。语义反控为已证定理 N1–N5（`SG38Ctl`）。
- 正式运行方式（磁盘门，§4）：`scripts/sg38_verify.sh`（in-place，32 步；首步资源门：`/home/disk` 可用 ≥100 GiB、可用内存 ≥64 GiB、1 分钟负载 <64、`/dev/null` 为字符设备）。开发期核对：worktree 中 352 个既有 olean 与 `sg37_run1` 隔离 clean build **逐字节相同**；新增 6 个 SG38 olean；`lake build SingularityLab` 第二次为 0 模块重建、0 warning。
- 审计开发运行（`logs/sg38_dev/bind_dev1.log`）：`SG38-BIND PASS`；40 依赖边全真；112 独立性行全假（含 P-03/P-07+ 传递 import 分离 16 行）；声明表 spec 62 / other 133，非标准公理 0，spec 中定理 0，未登记用户定义 0，登记辅助定义 5；20 条 `#print axioms` 全为三公理（按冻结式正则预核：请求 = 输出，无撇号名）。

## 7. 勘误（复核 L3、L4；不改 §2 原文）

§2 中以下散文有误（Lean 陈述与证明正确，以 `SG38Spec.lean` 为准）：
- “`ePlus` 读数 `(t, −4t + t², …)`”应为：`ePlus(γ(t)) = (τ, τ², τ, 0)`，`τ = −5/4 + t`（`P(y) = y + y₀² e₁`）。
- “`γ(5/2) = H⁻¹(5/4, 0, 5/4, 0)`，`u₀ = 5/4` 不在 `eMinus.target` 的补集之外”语句错乱，应为：`γ(5/2)` 的物理时间 `5/4 ≥ 1`，故 `γ(5/2) ∉ eMinus.source`；`γ(0)` 的物理时间 `−5/4 ≤ −1`，故 `γ(0) ∉ ePlus.source`。
- “`ν′ = (φ − 1 + (18/25)(1 − φ^{5/3}) + 14/125)/2`”实为 `ν` 本身且缺 `t`：`ν(t) = (φ(t) − 1 + (18/25)(1 − (1−2t/5)⁵) + (14/125)t)/2`；其导数 `ν′ = (φ′ + φ′² + 14/125)/2`。
- “`t=0` 处 `φ′(0) = −36/25` … `g = −1+2.0736−1.288 = −14/125`”有误：`φ′(0) = −6/5`；修正族在一切 `(s,t)` 上 `φ′ + φ′² − 2ν′ ≡ −14/125`（由 `ν′` 的定义直接得出）。
- 能量行语句错乱，应为：修正族能量 `½·(−14/125)s²·(5/2) = −(7/50)s²`；未修正族 `½ s² ∫₀^{5/2}(φ′+φ′²) = ½ s²(φ(5/2) − φ(0) + 18/25) = −(7/50)s²`。
- L4：`logs/sg38_dev/SG38Spec_c1.log`、`SG38P07Spec_c1.log` 为空且日志内未记录 rc；§1 的“rc 0”来自当时的控制台输出（未落盘），`logs/sg38_dev/sg38spec_build1.log` 记录了两模块构建成功（rc 0）。今后 dev 日志内记录 rc。

## 8. 独立语义复核处置（`review/sg38/SEMANTIC_REVIEW.md`，ACCEPT_WITH_MINOR_ISSUES）

- **M1（曲率/严格 C² 未被正族考验）**：如实披露。正族位于完全测地、平直的 `x=0` 扇区；`a(τ)` 与曲率不进入正族密度；负二阶只来自 `χ_zz = −1`。不登记 C1b：本族型中曲率决定性控制不可得——`x` 方向坐标位移族二阶平均 `(1/b)∫a²f′² ≥ 0`，由 G31(b) 任何纵向修正都不能使其逐点为负（手算，未形式化）。曲率决定性的跨图卡控制登记为 OPEN。
- **M2（非直线性为坐标效应）**：一般性在定理层；控制只展示 atlas 图卡切换与 `ePlus` 非仿射读数；`γ` 物理上是直线，在 `eMinus` 与整体坐标 `H`（不在 atlas）中为直线。
- **M3（纵向修正非必要）**：N2 只说明“对该三次剖面”修正承重；线性剖面 `ν=0` 已给出 `−(6/25)s²`（手算）；不声称 `TwoChart.S` 中连接需要纵向修正。
- **L1**：G30 是**判据**（几何内容在一阶/二阶前提中），不是 Q2 定理；与 `χ`、指标形式、曲率的联系 OPEN。
- **L2**：前提强于所需（整体函数相等、一切 `s` 的端点恒等、起点为参数直线）——仅登记，C1 冻结。
- I1–I4：无需处置。
- Lean 源码不改；V2 只改 notes/review。正式运行在 V2 上进行。
