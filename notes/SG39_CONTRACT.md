# SG-39 合同与 C1 登记（2026-11-14；P-03 主线 Q2 真实几何桥，有界；P-07+ 独立有界推进；先于任何 SG39 证明）

## 0. 范围、起点、指令回执

- 起点：SG38 final `0f4d9438e5db148358162d6c089fc35540e09895`（N readback）。分支 `worktree-sg35-q2a`（worktree `.claude/worktrees/sg35-q2a`）；主检出 `singularity-lab` 不触碰，不 merge/push/upload。
- 指令：`SG39-Q2-GEOMETRY-20261113`（本轮任务书）；`SG39-EFF-20261113`（主任务启动后另发的效率指令：减少全文重读/长日志回显/无意义轮询，定位搜索与小增量，复用已核证据但不冒充新证明；必要节点才做重检查，保留完整 Lean 闭包/fresh 内核、非空正负控制、独立语义复核、哈希与全部安全门；日志写文件，聊天只报关键阶段/阻碍/最终结果；遵守原资源预算与容量门，不大复制/封包，不清理/改配置；不另起轮次）——均已消费，本节为回执。
- AGENTS：工程内无 `AGENTS.md`（`find -maxdepth 3 -iname '*agents*'` 无结果）；项目指令为 `CLAUDE.md`（已读）。
- S0 复核（只读，2026-11-14 01:4x +08）：`logs/sg38_run1/FINAL_VERDICT.txt` SHA256 `ba58a2192ce1ed37b2887e559362e837915fc2971c748d98e7568a50dd2b4a53`、`logs/sg38_run1.integrity.json` SHA256 `49e95ffb4873aedf2834be92fa8ee1fa89fbe461e5b8d4afc06ab58c702bcb5d`（复算与 HANDOFF 一致）；`EXIT_CODES.txt` 32 行全 `OK`（含 `leanchecker_fresh`）；`.lake/sg08r_verify.lock` 可取（`flock -n` 成功，持有者记录为已结束的 `sg38_run1`）；本工程无 lean/lake 进程；`logs/` 与 notes 无既有 SG39 记录（无重复账本）。
- SG38 验收边界（继续披露）：SG38 只在**判据层**验收——G28/G30 把实际族的存在与一/二阶密度前提当假设；正控制在平直扇区 `x=0`、基线物理上是直线（“非直”是 `ePlus` 读数效应）。SG39 不把这些当已闭合的几何桥。
- 资源（S0）：96 核；可用内存 1475 GiB；1 分钟负载 1.71；`/home/disk` 93%（484 GiB 可用）；`/dev/null` 字符设备。

## 1. 目标（一般实际 `C²` 时空 `S`；`SingularityLab/Geometry/SG39Spec.lean`）

构造：`famFirst`/`famSecond`（SG38 实际密度 `famDensity` 在 `s=0` 的一/二阶 `s` 导数）、`radialFam`（SG23 径向族）、`surfFam`（SG35 曲面起点实际族 `surfStartVar`）、`headAcc`/`headPair`（头段图卡 `c=chartAt(σ u₀)` 中的协变 `s` 加速度 `A = (1−t/τ)K₀″(0) + (t/τ)K₁″(0) + Γ_c(V_c,V_c)` 及 `g_c(A,γ′)`）、`pieceSet τ t₁ b`。
谓词：`HasFamCoeffs S c t Q₁ Q₂`（结论用）；`IsChartCorrectionAt S c c′ t ν`（某 atlas 图卡 `e`（可随 `t` 变）中 `e(c′) = e(c) + s²N`，`N(0,·) = νL`，`g(L,γ′) = −1`；对 `c` 只要求**固定 t** 的读数与 `t` 速度读数在 `s` 上 `C²`，**不要求** SG38 的联合 `C²`）。

- **G32 `RadialDensityCoeff`**：实际测地线上 SG23 径向族的密度系数 `(2g(D_tV,γ′), 2q_V)`，`q_V = g(D_tV,D_tV) − g(R(V,γ′)γ′,V)`——曲率逐点进入二阶系数。
- **G33 `CorrectionCoefficient`**（一般、图卡局部、跨图卡）：`Q_{c′}(t) = Q_c(t) + 4(νλ)′(t)`，`λ = g(L,γ′)`；归一 `λ ≡ −1` 时 `Q − 4ν′`（且 `famSecond c′ = famSecond c − 4ν′`）。由测地方程与度规相容性**证明**，不作假设。
- **G34 `SurfaceDensityIndex`**：SG35 实际曲面起点族：径向段逐点 `Q = 2q_{Vᵢ}`；头段 `Q = 2(q_{V₁} + (g(A,γ′))′)`；边界 `g(A,γ′)(0) = II_ℓ(w,w)`（起点在 `σ`）、`g(A,γ′)(τ) = 0`（径向接缝）；分段连续；`∫₀^τ Q = 2(I(V₁;0,τ) + χ(w,w))`、`∫₀^b Q = 2·surfaceIndex`、`∫₀^b famFirst = 0`（末端固定 `V₂(b)=0`、法向 `g(∂_wσ,ℓ)=0`）。
- **G35 `SurfaceCorrectionDichotomy`**：(a) 存在连续、分段 `C¹`、两端为 0 的 `ν` 使开段上 `Q − 4ν′ ≡ 2·surfaceIndex/b`，且任一以此 `ν` 的实际图卡局部归一修正 `c′` 在开段上 `famSecond c′ ≡ 2·surfaceIndex/b`；(b) `surfaceIndex ≥ 0` 时任一可容许 `ν` 都在某开段点留下 `Q − 4ν′ ≥ 0`。
- 根 `SG39MainRoot = G32 ∧ G33 ∧ G34 ∧ G35`。

## 2. 控制（同一实际对象 `TwoChart.S`：严格 `C²`、两图卡；沿用 SG38 冻结的 `σ = sigTC`、`ℓ = ellTC`、`γ = gamTC`、`b = 5/2`）

`g = −dt² + a(t)²dx² + dy² + dz²`，`a = 1+|t|³`，`a′ = 3t|t|`，`a″ = 6|t|`（`t=0` 不可微：严格 `C²`）；`τ = −5/4 + t`；`f = 1 − 2t/5`。

- **Ctl-1 `TCXIndexData`**：`x` 屏方向 `V = f e₁`：实际 `riemA`：`R(V,γ′)γ′ = −(a″/a) f e₁`；`q_V = (a f′ + a′ f)² + a a″ f²`（曲率与严格 `C²` 系数 `a″` 进入指标密度）；`χ(∂_p,∂_p) = c₀ = a a′(−5/4) = −14175/1024 < 0`（收敛）；`V(0) = ∂_pσ = e₁`、`V(5/2) = 0`、`C1Along`。
- **Ctl-2 `TCTwoFamilies`**：同一 `V` 的两个实际 `x` 族（均从 `σ(s e_p)` 到 `γ(5/2)`）：`famXA`（二阶项取使 `A = c₀ f² e₀`：`Q_A = qA = 2q_V + (8/5)c₀ f`，曲率项 `a a″ f²` **逐点**可见）与 SG38 的 `famXTC`（`Q = (8/25)a²`，曲率被全导数吸收）；两者逐点不同（`t=0`），积分相同 `= 2(I(V) + χ(∂_p,∂_p))`。
- **N1 `TCXNoCorrection`**：`χ(∂_p,∂_p) < 0` 但 `I + χ = (4/25)∫a² > 0`（曲率散焦压过曲面收敛；手算：`x` 向曲面 Jacobi 场为 `a(τ)` 无焦点）；任一两端为 0 的 `C¹` 剖面都使两个 `x` 族的 `Q − 4ν′` 某处 `≥ 0`。
- **N2 `TCRegularityObstruction`**（精确障碍）：`famXA` 的平均修正 `nuA` 使系数恒为 `avgA`，端点不变；但 `nuA′ = (qA − avgA)/4` 在图卡切换时刻 `t = 5/4`（`τ = 0`）不可微（继承 `a″ = 6|τ|`），故 SG38 联合 `C²` 前提 `IsChartC2FamilyAt` 在该处失败——G28/G30 不适用；最小有效假设为 G33 的固定 `t` 形式。
- **Ctl-4 `TCMixedConnection`**（正控制）：混合方向 `w_B = ∂_p + 3∂_q`，`V_B = f(e₁ + 3e₃)`；任意剖面 `ν` 下闭式 `Q = qB − 4ν′`（`qB = −(72/5)f + (8/25)a² + 72/25`，严格 `C²` 系数 `a²` 逐点进入）；`I(V_B) + χ(w_B,w_B) = (5/4)avgB < 0`（`χ(w_B,w_B) = c₀ − 9`，指标含曲率项）；平均剖面 `nuB` 给出恒定系数 `avgB < 0` 并经冻结 SG38 G30 得到跨两图卡的实际未来类时族曲面连接。
- **消费者**（经 SG39 一般定理）：`TCCorrectionViaG33`（`famXTC → famXA` 在两 atlas 图卡中均为归一图卡修正，剖面 `nuX = −f²(a a′ − c₀)/2`（`nuX′` 含 `a a″`）；G33 给出系数关系）；`TCSurfaceFamilyViaG34`（SG35 实际曲面起点族（径向段为实际 exp 族）在 `TwoChart.S`，`τ=1, t₁=2, b=5/2`：`x` 向 `∫Q = (8/25)∫a² > 0` 且无可容许剖面；混合向 `∫Q = (5/2)avgB < 0` 且平均剖面存在）。

## 3. 规则与顺序

- C1 提交后不改 `SG39Spec.lean`；若目标原样不可证，先登记 C1b（新文件）再证明。
- 三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控注入除外）；不改冻结文件（根只追加 import）。
- 顺序：C1 → 直接控制 `SG39Ctl.lean`（不 import 任何 SG39 一般证明模块；可用已冻结的 SG38 一般定理）→ 一般证明 `SG39Main.lean` → 消费者 `SG39CtlConsumer.lean`（经 G33/G34/G35）→ 绑定/依赖/公理审计 `audit/SG39Check.lean` + 负控 → V → 一次独立只读语义复核与处置 → 唯一正式运行 `sg39_run1`（`setsid` 脱离，运行中不改 HEAD）→ N/readback。
- dev 日志一律在日志内记 `rc=`（SG38 L4 教训）。

## 4. 验证与资源

- 资源门沿用 SG38（不弱化）：`/home/disk` 可用 ≥100 GiB、可用内存 ≥64 GiB、1 分钟负载 <64、`/dev/null` 为字符设备；并发锁 `.lake/sg08r_verify.lock`（`flock`）+ 原子 `mkdir` run 目录。
- `/home/disk` 93%（任务书：大复制/大封包禁止）⇒ **不建工程外隔离副本**；正式运行在 worktree 内 in-place：HEAD==V 与树干净（始末）、增量 `lake build`、新模块逐模块 `leanchecker`、**新根 `leanchecker --fresh SingularityLab` 全闭包重放**、绑定/依赖/公理审计、负控、olean 同一性对照 `logs/sg38_run1/oleans.sha256`（既有 olean 未变 + 新模块）。工程外隔离 clean build：**NOT EXECUTED（磁盘门）**，如实登记，不写 isolated。

## 5. P-07+（独立轨，有界）

本轮只做解析筛选与文献逐项比对（量词、权重、正则性、结论），记录于 `notes/SG39_P07PLUS_SEARCH.md`；**不登记 Lean 目标**（无见证可供形式化）。未找到见证 ⇒ `OPEN_WITH_CONTROLS`；不把形式化进展称条件弱化、创新或新物理。

## 6. 非目标 / OPEN（如实）

一般跨图卡的修正曲面族构造、SG35 族径向段固定 `t` 读数正则性（G35(a) 修正子句对一般 SG35 族的非空性）；最小假设下的分段一致类时判据（SG38 G28 需联合 `C²`，N2 证其失败）；Q3–Q5；完整 `C²` HP；pre-focal 锐性。不称弱化或创新。

## 7. V 阶段记录（2026-11-14；先于独立语义复核与正式运行）

- 提交链：C1 `2943af51`（先于证明）→ Ctl `6904eaa6`（全部直接控制；不 import SG39 一般证明模块）→ Main（G32/G33 `…`、G34 助手 `…`、G34/G35/根 `20b9f39f`）→ Consumer `2f472fbc` → V（本提交：根 import、审计、负控、脚本）。顺序如实：Main 文件在 Ctl 提交之后才创建（`c1_unchanged` 步骤核验 CTL 时无 Main/Consumer）。
- **结论层不变更**：C1 后 `SG39Spec.lean` 未改；无 C1b。
- 新增辅助定义（证明所需，审计 `rfl` 绑定）10 个：`Control.mA/formF/famXAVel/mX/kX/famXAcVel/famBVel/nuBD/fxPhys`、`SG39Spec.chartQ`。
- 消费者 B 在 V 前一次修改：其 `I(V)+χ` 闭式由 `indexForm_VX`/`chi_p` 直接给出，不经 `tcTwoFamilies`（使“消费者不触及直接系数闭式”的独立性检查成立）；Lean 结论不变。
- 审计开发运行（`logs/sg39_dev/bind_dev1.log`）：`SG39-BIND PASS`；61 依赖边全真；71 独立性行全假（6 个直接控制 × 10 个一般定理、两消费者不触及直接系数闭式 8 行、`SG39Ctl` 不 import Main/Consumer、`SG39Main` 不 import `SG39Ctl`）；声明表 spec 61 / other 242，非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 10；15 条 `#print axioms` 全为三公理（按冻结式正则预核：请求 = 输出，无撇号名、无无公理名）。
- 负控（4，`review/sg39/negctl/`）：`SG39NegFalseDep`（假依赖边：G33 消费者不触及 `coeffs_famXA`）、`SG39NegSorryAxiom`（`sorryAx` 门）、`SG39NegKernel`（`skipKernelTC` 注入，`leanchecker` 必须拒绝）、`SG39NegCurvature`（tactic 层 smoke test：丢掉曲率项 `a a″ f²` 的无曲率指标密度在 `t=0` 不成立）。dev 预跑：前三者按因失败（`SG39-NEGDEP false edge not reached`、`SG39-NEGAX nonstandard axiom: [sorryAx]`、`linarith failed` @10:2），kernel 负控 `(kernel) declaration type mismatch, 'SG39Neg.bad'`。
- `lake build SingularityLab`：dev `root_dev2` 重建根 1 个；`root_dev3` 0 模块重建、0 warning（正式运行 `build_facts` 期望 0）。
- 正式运行脚本 `scripts/sg39_{verify,steps,expect_fail,integrity}`：由 sg38 版本经断言计数的替换派生（`$CLAUDE_JOB_DIR/tmp/derive_sg39_scripts.py`，模式 `x` 新建、可执行位已设）；资源门阈值不变（≥100 GiB 盘、≥64 GiB 内存、负载 <64、`/dev/null` 字符设备）；28 步；olean 同一性对照 `logs/sg38_run1/oleans.sha256`（期望 358/358 不变 + 4 新）。

## 8. 独立语义复核处置（`review/sg39/SEMANTIC_REVIEW.md`，ACCEPT_WITH_MINOR_ISSUES；Lean 不改）

- **M1（N2 表述过度）**：§2 中“精确障碍”“最小有效假设”改读为：SG38 联合 C² 前提在 `τ=0` 对曲率可见（exp 型、`Q = 2q_V`）族失败的**例子**——未修正 `famXA` 本身即失败，障碍不由平均修正造成，依族的选取而定；`avgA > 0`，不阻挡连接；G33 固定 `t` 前提在该处成立（消费者 A）；**不声称最小性**，G33 是系数恒等而非类时判据。
- **M2（G35(a) 修正子句无见证）**：§6 补充——该子句对任何 SG35 族（含 `TwoChart.S` 中的）均未实例化；`IsChartCorrectionAt` 只在手造 `famXTC → famXA` 上实例化；G35(a) 不断言 `c′` 保持端点。OPEN。
- **L1**：“图卡切换时刻 `t=5/4`”改读“`τ=0`（`a ∉ C³`；恰与 `chartAt` 切换重合；证明覆盖两个 atlas 图卡）”。
- **L2**：Ctl-4 负性来自平直 `q` 扇区；N1 的“曲率决定”为手算；`SG39NegCurvature` 为 smoke test。
- **L3/L4**：“分段 `C¹`/连续”只指开段；“两图卡”指每个 `t` 一个图卡。
- **I1/I2**：登记；V2 提交（notes/review）后正式运行。
- 时间戳勘误：HANDOFF/PROGRESS 中 SG39 WIP 的“05:xx +08”为笔误，实际约 03:0x +08（不改历史原文）。

## 9. 同轮验收修复指令回执（2026-11-14 09:2x +08；§0–§8 原文不改）

- 协调指令：不开 SG40、不 clear、不 merge；原派发保留完整验收，无批准取消工程外隔离 clean build；故 §4“工程外隔离 clean build：NOT EXECUTED（磁盘门）”是**验收缺口**而非可接受的替代；修正当前“完整验收”措辞、新增缺口记录、不改旧回执；本步只做低写入方案与事实账本，正式补验前报回精确命令/最大写入预算/隔离与只读不变性/恢复路径并等待容量核准；完整原语义、非空反控、kernel 全闭包要求不减。
- 执行：`notes/SG39_ISO_PLAN.md`（事实账本 + 方案，未执行）；HANDOFF 首行/SG39 小节、报告 §8 与结论块、P03_MAINLINE、GAP_LEDGER 措辞修正（旧回执 `notes/SG39_READBACK_N.md`、`logs/sg39_run1/`、`review/sg39/SEMANTIC_REVIEW.md` 不改）。

## 10. 隔离补验核准与 V3（2026-11-14 09:4x +08；§0–§9 原文不改）

- 协调核准：**A1**；隔离目录硬上限 **3.6 GiB**（3 865 470 566 B）；启动门 `/home/disk` 到 93% 余量 **≥ 7.6 GiB**（8 160 437 862 B）；先提交 V3 并演练。
- V3 只新增补验脚本（Lean、Lake 配置与 V2 `4ef047e6` 逐字节相同，由运行步骤 `lean_same_as_v2` 核验）：`scripts/sg39iso_verify.sh`（42 步）、`scripts/sg39iso_steps.sh`（共享子命令委托已提交的 `sg39_steps.sh`）、`scripts/sg39iso_manifest.py`（元数据清单 gzip，写/比较）、`scripts/sg39iso_integrity.py`（由 `sg39_integrity.py` 经断言计数派生）。
- 安全设计：Lake 唯一破坏性路径（`Materialize.lean` `updateGitRepo` → `removeDirAll` + 重新克隆）仅当包的 git HEAD ≠ manifest rev 时可达；隔离树中每次 Lake/Lean 调用前经 `iso_guard`（符号链接目标、manifest 字节、9 包 HEAD = manifest rev），不满足即拒绝执行（rc 9）。watchdog（每 15 s）：隔离目录 > 3.6 GiB 或到 93% 余量 < 2 GiB ⇒ SIGTERM 本次运行进程组（运行须由 `setsid` 启动为组长，否则 watchdog 拒绝启动）。
- 新增非空隔离反控 `iso_preclean_neg`：构建前隔离树中 `lake env lean audit/SG39Check.lean` 必须因 `SG39CtlConsumer` 目标文件缺失而失败；构建后 `iso_setup_paths` 核验所有 SingularityLab 导入产物均在隔离树内、无一指向 worktree 构建产物。
- 期望：`Built SingularityLab` 363 行（362 文件 + 根；SG37 隔离构建 352+1=353 同法核对）、Mathlib 0、warning 0；olean 清单与 `logs/sg39_run1/oleans.sha256` 逐字节相同（363/363，记录数据比对）；依赖与 worktree 构建产物元数据清单前后相同。
- 演练 `reh1`（V3 `16de189c`，job 临时目录，锁/日志/报告/隔离树均在工程外，仅 17 个重型步骤空操作）：42 步中 41 步符合；`iso_preclean_neg` 因所需诊断模式写错而失败——Lean v4.33.1 实际报 `unknown module prefix 'SingularityLab'` 且 `No directory 'SingularityLab' or file 'SingularityLab.olean' in the search path`（检索路径 12 条：9 依赖 lib、隔离树空构建 lib、工具链，**无 worktree `.lake/build`**）——反控本身成立，模式更正于 V4。真实 Lake 调用（`lake env`、`lake build --no-build Mathlib` "All targets up-to-date"）经符号链接后依赖清单 147 740 条与 worktree 构建清单 2 920 条**前后完全相同**；watchdog 组长校验、启动、停止正常；归档身份 371/371；结构检查 28 条失败全部来自空操作步骤与该模式。另以只读假树核验：`setup_paths` 对 worktree 自身产物必 FAIL（28 145 违例）、olean 清单比对格式产生 `identical=363/363`、`build_facts` 在 SG37 隔离日志上 PASS。
- V4：只改 `scripts/sg39iso_steps.sh` 的 `preclean_neg` 判据（要求上述两条诊断、隔离构建 lib 在检索路径中、worktree 构建产物不在检索路径中），在 `reh1` 实际输出上预核成立。

## 11. 隔离补验结果（2026-11-14 10:4x +08；§0–§10 原文不改）

- 演练 `reh2`（V4）：42/42 退出码符合，结构失败只来自空操作步骤；watchdog 中止路径对一次性进程组测试通过。
- 唯一正式补验 `sg39iso_run1`（V4 `b2566fc0`）`FINAL VERDICT: PASS (steps + structure)`；详见报告 §9。完整验收按核准方案 A1 完成；数学结论与 OPEN 项不变。
