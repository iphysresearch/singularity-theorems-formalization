# SG-40 合同与 C1 登记（2026-11-14；P-03 主线 Q2 续：实际修正 SG35 族 + 弱于联合 C² 的一致桥；有界；先于任何 SG40 证明）

## 0. 范围、起点、指令回执

- 起点：SG39 HEAD `64c26f63ffd642e61bd0e6938f9e3d48d4aace67`（隔离补验 readback）；分支 `worktree-sg35-q2a`（worktree `.claude/worktrees/sg35-q2a`）；主检出 `singularity-lab` 不触碰，不 merge/push/upload/清理/改认证/代理/安全模式。旧会话 `8547f804` 不操作。
- 指令：本轮 SG40 / P-03 Q2 任务书（2026-11-14 用户消息，含粘贴段）与同日效率补充（窄读、先落盘 C1 与非空控制、不重跑旧验收；不削减证明/反控/独立语义/clean 与 fresh 全闭包；256 MiB 初期预算；正式验证前报容量/并发待核准）——本节为回执。SG39 系数桥与 in-place/隔离补验 PASS、Lean 未变的独立语义复核：沿用，不重做。历史 A1 本地输入身份不作本轮授权。
- S0（只读，2026-11-14 11:04–11:30 +08）：HEAD = SG39 `64c26f63`，树干净；96 核、可用内存 1469 GiB、负载 ≈3.2；`/home/disk` used/(used+f_bavail) = 92.8846460%，到 93% 余 7.773 GiB（f_bavail 479.5 GiB）；`/dev/null` 字符设备；`.lake/sg08r_verify.lock` 可取；本工程无 lean/lake 进程（他工程 AtlasVIII cc 进程只观察）；`.lake/build` 基线 2 772 695 900 B。
- 预算（初期）：新增文件 + 日志 + 增量构建产物 ≤ 256 MiB；超预算或 `/home/disk` 达 93% 即停对应写入并报告。dev 只用 `lake env lean`（不写产物）与必要的单模块 `lake build`。

## 1. 目标（一般实际 `C²` 时空 `S`；`SingularityLab/Geometry/SG40Spec.lean`）

构造：`chartCorr e c ν L s t = e⁻¹(e(c s t) + s²ν(t)L(t))`；`corrSurfFam`（头图卡 `c₀ = chartAt(σ u₀)` 在 `t ≤ t₁` 修正 `s²νL₁`，atlas 图卡 `e₂` 在 `t > t₁` 修正 `s²νL₂`）；`revC2 S`（时间定向取反）。前提谓词：`IsAffineAlongAt e₁ e₂ y₀ v₁ v₂`（过渡映射沿修正方向仿射——只关于 atlas 与方向，不关于族）；`IsChartCorrectionIn`（`IsChartCorrectionAt` 的定图卡版本）。

- **G36a `SurfFamChartRegular`**：SG35 实际族在开段每点、在**任一**含基点的 atlas 图卡中：读数与 `t` 速度读数在 `s` 上固定 `t` `C²`、`t` 方向可微（SG39 未闭的径向段固定 `t` 正则）。
- **G36 `CorrectedSurfaceFamily`**：对任意可容许 `ν`（`[0,b]` 连续、开段可微、`ν(0)=ν(b)=0`）：起点 `σ(u₀+sw)`、末端 `γ(b)`、切片在 `[0,b]` 连续（`t₁` 处由仿射相容**证明**精确拼接）、中央曲线 `γ`、变分场 `V₁`/`V₂`、开段每点 `IsChartCorrectionAt`、`famSecond c′ = famSecond c − 4ν′`。
- **G36b `CorrectionClauseInstance`**：G35(a) 剖面存在且其修正子句由 `corrSurfFam` 实例化（非空）：开段上 `famSecond c′ ≡ 2·surfaceIndex/b`。
- **G37 `CorrectedPieceCriterion`**（一致桥，弱于联合 C²）：实际族 `F` 在实际测地线上的图卡修正；前提只要求盒上读数与 `t` 速度读数连续、**未修正**密度的 `s` 方向一/二阶导数且二阶导数联合连续（不要求任何 `s` 导数的 `t` 正则）、`L` 归一、零阶与一阶系数为 0；结论 (a) 修正密度的一致二阶展开（系数 `D₂(0,t) − 4ν′(t)`，余项一致控制由紧性**证明**）；(b) 若系数在 `[a,b]` 负且基点未来，则单一 `δ` 使 `0<|s|<δ` 每条切片为实际 `C¹` 未来类时段 `TLPiece`。
- **G38 `SurfaceFamilyConnection`**（实际修正 SG35 族的 Q2）：屏场 `g(Vᵢ,γ′) ≡ 0`、`ℓ(u₀)` 未来、G36 的图卡数据、`surfaceIndex < 0` ⇒ 存在 G35(a) 剖面 `ν`，其修正子句成立，且单一 `δ` 使每条切片 `0<|s|<δ` 是从 `σ(u₀+sw)` 到 `γ(b)` 的实际分段 `C¹` 未来类时曲线（`IsPWFutureTimelikeC2`）。
- 根 `SG40MainRoot = G36a ∧ G36 ∧ G36b ∧ G37 ∧ G38`。

## 2. 控制（同一实际对象 `TwoChart.S`；冻结 `σ = sigTC`、`ℓ = ellTC`、`γ = gamTC`、`b = 5/2`；混合向 `w_B`、`V_B`；`τ = 1`、`t₁ = 2`）

- **Ctl-1 `TCCorrectionData`**（直接）：`lB = (0,0,−1,0)`（时间分量 0）在 `eMinus`/`ePlus` 两图卡中沿 `γ` 归一 `g(lB,γ′) = −1`；过渡 `P` 沿 `lB` 仿射；`g(lB,lB) = 1`（类空——如实：只用 `g(L,γ′) = −1`）；头图卡 = `eMinus`；`γ[0,2] ⊆ eMinus.source`、`γ[2,5/2] ⊆ ePlus.source`；任意两端为 0 的 `ν`，`corrB ν` 端点保持。
- **N-splice `TCNaiveSplice`**（直接，负）：SG39 `lVec`（时间分量 1/2）使过渡沿其非仿射；基族的两图卡修正在切换点 `t = 2` 对 `s ≠ 0` 不等——朴素逐图卡拼接不连续。
- **N-unif `TCNoUniformRemainder`**（直接，负）：`TwoChart.S` 平直 `t–y` 扇区中的实际族 `famNU`，`[0,1]` 上每个固定 `t` 系数为 `(0,−2)`，但对任何 `δ` 存在 `0<|s|<δ`、`t ∈ [0,1]` 使密度 `> 0`（`t = s` 处为 `s²`）——缺一致余项（其二阶 `s` 导数在 `(0,0)` 非联合连续，正是 G37 的前提）。
- **N-rev `TCReversedPast`**（直接，负）：`revC2 TwoChart.S` 中基点 `γ′(0)` 非未来；`S` 中未来 ⇒ `revC2` 中非未来。
- **N-null `TCZeroSliceNull`**（直接，负）：修正族 `s = 0` 切片为 `γ`、密度 0（非类时）。
- **N-energy `TCNegEnergySpacelike`**（直接，负）：**未修正**混合 SG35 族 `surfaceIndex < 0`、小 `s ≠ 0` 能量为负，但径向点 `t₀ ∈ (2,5/2)` 处 `famSecond > 0` 且小 `s ≠ 0` 密度 `> 0`（局部类空）。
- **消费者 A `TCCorrectedInstance`**（经 G36a/G36/G36b）：`TwoChart.S` 中 G35(a) 修正子句实例化、系数 `≡ avgB < 0`、重叠开段上**两个** atlas 图卡中均为归一修正。
- **消费者 B `TCCorrectedConnection`**（经 G38 + N-rev）：跨两图卡的实际分段 `C¹` 未来类时修正切片，从 `σ(s w_B)` 到 `γ(5/2)`；同一切片对 `revC2` 不是分段未来类时。

如实边界：`TwoChart.S` 中曲率只散焦；混合向 `q_V` 含可见曲率项 `a a″ f²`，但负性来自平直 `z` 扇区与 `χ`——控制**不是**曲率驱动，曲率决定性正控制不可得。

## 3. 规则与顺序

- C1 提交后不改 `SG40Spec.lean`；若目标原样不可证，先登记 C1b（新文件）再证明，或如实登记未证。
- 三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控注入除外）；不改冻结文件（根只追加 import）；目标不等价改写进假设。
- 顺序：C1 → 直接控制 `SG40Ctl.lean`（不 import SG40 一般证明模块；可用冻结的 SG23/SG35/SG38/SG39 一般定理）→ 一般证明 → 消费者（经 G36a/G36/G36b/G38）→ 绑定/依赖/公理/同对象审计 + 针对性负控 → V → 一次独立只读语义复核与处置 → **正式验证（隔离 clean build + 新根 fresh 全闭包 + 逐模块 kernel/olean 同一性）前报具体命令/写入预算/硬上限/并发预留/只读依赖保护/停止阈值，待协调核准** → N/readback。
- dev 日志在日志内记 `rc=`，`noclobber` 独占创建；新 tag。

## 4. 非目标 / OPEN（如实）

一般非线性过渡下的图卡切换拼接（需 `s²` 光滑除法/Hadamard 型引理，Mathlib `0df444a` 无参数积分 `ContDiff`）；多于两图卡的覆盖；曲率决定性正控制；Q3–Q5；完整 `C²` HP；pre-focal 锐性；P-07+ witness（独立轨，本轮只做轻量筛选记录，无 Lean 目标）。不称弱化或创新。

## 5. V 阶段记录（2026-11-14 下午；先于独立语义复核与正式验证）

- 提交链：C1 `c81c8eed`（先于证明）→ Ctl `01693d26`（全部直接控制；不 import SG40 一般证明模块）→ WIP（`SG40Main` G36a、`SG40Corr` G36/G36b、`SG40Bridge` G37、`SG40Conn` 支撑）→ Main+Consumer `38e2dedc`（`SG40Q2` G38 + 根；`SG40CtlConsumer`）→ V（本提交）。
- **结论层不变更**：C1 后 `SG40Spec.lean` 未改；无 C1b。登记辅助定义：`SG40Ctl` 的 `aNUt`/`nuPhys`/`nuVel`/`fNU`（审计 `rfl` 绑定）与 `SG40Corr` 的结构 `GluedData`（G34/G35 前提的打包，仅作证明内参数）。
- 工程披露：G38 初版单体证明精化 >20 min（`conn10.log` 手动终止 rc=143）；定位为径向段 `ContinuousOn.comp` 的定义等价检查展开 `gSecond`（`radE.log` 二分：只此一步超时），改为显式 `comp` + `simp only [Function.comp_def]` 后 `SG40Q2` 精化 9 s。`SG40Corr` 的 `corr_at` 改为定图卡 `corr_in`（结论更强，`IsChartCorrectionAt` 由 `⟨_, ·⟩` 得到）。
- 开发运行：8 模块 `lake build` 0 warning；`audit/SG40Check.lean`：`SG40-BIND PASS`，58 依赖边全真，75 独立性全假，声明表 spec 39 / other 190，非标准公理 0，spec 中定理 0，未登记用户定义 0，16 条 `#print axioms` 三公理（4 条换行，结构检查须按 `]` 收尾解析）；负控 `SG40NegFalseDep`（`SG40-NEGDEP false edge not reached`）、`SG40NegSorryAxiom`（`[sorryAx]`）、`SG40NegCurvatureB`（`linarith failed` @10:2，tactic 层 smoke test）、`SG40NegKernel`（`#print axioms` 无公理、`leanchecker` 报 `(kernel) declaration type mismatch`）均按因失败；词法扫描 10 文件 0 发现。
- 正式验证：未运行，方案与容量账本 `notes/SG40_VERIFY_PLAN.md`，待协调核准。

## 6. 独立语义复核处置（`review/sg40/SEMANTIC_REVIEW.md`，ACCEPT_WITH_MINOR_ISSUES；Lean 不改）

- F1：“不要求任何 `t` 正则”改为“不要求任何 `s` 导数的 `t` 正则”（盒上读数 `t` 可微、`famVelRead`/`D₂` 联合连续仍为前提）。
- F2：§1 G37 的“弱于联合 C²”读作“前提由联合 C² 蕴含（非形式；Lean 未证此蕴含，亦无分离例）”；G38 在径向段经 SG23 盒（`radial_box`），不需 `exp` 联合 C²。
- F3：§2 N-unif 括注“其二阶 `s` 导数在 `(0,0)` 非联合连续”为非形式说明。
- F4：N-splice 读作“对任意 `v` 过渡沿 `lVec` 非仿射；中央曲线（常值族）在 `t=2` 的两图卡修正不等”；显式差为手算。
- F5：N-energy 的 `famSecond` 下界 Lean 只证 `> 0`（`≥ 72/25` 为手算）。
- F6：消费者 A 的“两图卡”限定于重叠开段 `(1/4, 9/4)`。
- F7：门禁负控检验门禁逻辑副本；`SG40NegCurvatureB` 为 smoke test。
- F8/F9：登记（`IsAffineAlongAt` 迫使 `L₂(t₁) = D(transition)L₁(t₁)`；`L₁,L₂` 整体 C¹ 归一、头图卡覆盖 `γ[0,t₁]`、切换恰在 `t₁` 为前提）。
- 追加开发证据：8 模块逐模块 `leanchecker`（in-place，开发级）rc 0、零输出（`logs/sg40_dev/leanchecker_dev1.log`）。
- V2：只改 notes/review；Lean 与 V `a0f677d8` 逐字节相同。正式验证仍待核准。
