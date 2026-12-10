# SG39 报告（2026-11-14；P-03 主线 Q2 真实几何桥，有界；P-07+ 独立有界推进）

<!-- SG39-VERDICT:BEGIN -->
**SG39 提交方结论（P-03 主线 Q2 几何桥，有界部分闭合）：在一般实际 C² 时空中，SG35 实际曲面起点族的 SG38 实际密度二阶系数被严格接到 SG34 曲面指标——径向段逐点 `Q = 2q_V`（曲率逐点进入）、头段 `Q = 2(q_V + (g(A,γ′))′)`、`g(A,γ′)(0) = II_ℓ(w,w)`、`g(A,γ′)(τ) = 0`、`∫₀^b Q = 2·surfaceIndex = 2(I(V)+χ(w,w))`、`∫₀^b famFirst = 0`；实际纵向修正的系数恒等 `Q′ = Q + 4(νλ)′`（归一 `λ ≡ −1` 时 `Q − 4ν′`）由测地方程与度规相容性证明（不作假设，只要求固定 `t` 的 `s`-方向 `C²`）；修正二分：`surfaceIndex < 0` ⇔ 存在两端为 0 的分段 `C¹` 剖面使开段上修正系数恒为 `2·surfaceIndex/b < 0`。同一严格 C² 两图卡对象中的正/负控制（曲率 `a″ = 6|τ|` 真正进入指标与二阶系数）与一个正则障碍例子（SG38 联合 C² 前提在 `τ=0` 对曲率可见族失败，而 G33 的固定 `t` 前提在该处成立；不声称最小性）。Q2 只在**二阶密度系数层**闭合：没有实际的修正 SG35 族（G35(a) 修正子句未实例化），也没有最小假设下的分段一致类时判据——均 OPEN。**
- 机器：**唯一正式运行 `sg39_run1`（V2 `4ef047e6`）`FINAL VERDICT: PASS (steps + structure)`**（28/28 步；in-place（磁盘门：未建隔离副本）；资源门 PASS；`lake build` 0 模块需重建、0 warning；4 个新模块零输出重新 elaboration 与逐模块 leanchecker；绑定检查 61 依赖边/71 独立性/303 声明三公理/15 条 `#print axioms`；**新根 `leanchecker --fresh SingularityLab` 全闭包 rc 0（03:34:52 → 04:15:29，40m37s）**；olean 358/358 与 `sg38_run1` 逐字节相同 + 4 新；4 负控按因失败）。
- **完整验收（2026-11-14 10:4x 隔离补验后）：按协调核准方案 A1 完成**——工程外隔离补验 `sg39iso_run1`（V4 `b2566fc0`；Lean 与 V2 逐字节相同）`FINAL VERDICT: PASS (steps + structure)`：42/42；clean `lake build SingularityLab` 363 模块、0 warning、Mathlib 0；隔离产物上 4 模块 elaboration 零输出、绑定 61/71/303/15 三公理、逐模块 leanchecker、**`leanchecker --fresh SingularityLab` 全闭包 rc 0（09:58:11→10:38:46，40m35s）**；olean 清单与 `sg39_run1` 记录逐字节相同 363/363；4 负控 + 新隔离反控按因失败；依赖缓存（147 740 条）与 worktree 构建产物（2 920 条）元数据清单前后相同；隔离目录 3 168 300 614 B ≤ 3.6 GiB。与原标准的唯一（已核准）偏离：依赖缓存经目录符号链接接入而非 8.8 GB 副本，只读不变性为检测式（容器无法内核强制）。见 §9。
- 补验前状态（历史，保留）：**完整验收：未完成**（2026-11-14 验收修复）——原派发完整验收要求工程外隔离 clean build（及其上的 elaboration、绑定、逐模块与 fresh 内核检查）；本轮 **NOT EXECUTED**（磁盘门，无取消批准）。in-place 运行 PASS 与历史 olean 同一性不充当本轮 clean build。低写入补验方案与事实账本：`notes/SG39_ISO_PLAN.md`（待协调核准，未执行）；见 §8。
- 复核：独立语义复核 ACCEPT_WITH_MINOR_ISSUES（`review/sg39/SEMANTIC_REVIEW.md`；M1 N2 表述过度、M2 G35(a) 修正子句未实例化——均以措辞处置，Lean 不改）。
- 状态：P-03 = OPEN；P-07+ = `OPEN_WITH_CONTROLS`（未找到见证）；不称弱化、创新或新物理。
<!-- SG39-VERDICT:END -->

## 0. 起点、指令与 SG38 边界

- 起点 SG38 final `0f4d9438e5db148358162d6c089fc35540e09895`；指令 `SG39-Q2-GEOMETRY-20261113`、`SG39-EFF-20261113`（回执：合同 §0）。
- SG38 只在**判据层**验收（G28/G30 以实际族存在与一/二阶密度为前提；正控制在平直扇区、基线物理上为直线）——继续披露；SG39 不把它当作已闭合的几何桥。

## 1. 提交链（C1 先于证明）

| 点 | 提交 | 内容 |
|---|---|---|
| BASE | `0f4d9438` | SG38 N readback |
| C1 | `2943af51` | `SG39Spec.lean`（G32–G35 + 根 + 控制/消费者 Prop）、合同（**无证明**） |
| Ctl | `6904eaa6` | 全部直接控制（不 import SG39 一般证明模块） |
| Main | `20b9f39f` | G32–G35 + `sg39MainRoot` |
| Consumer | `2f472fbc` | 经 G33/G34/G35 的消费者 |
| V | `549c8239` | 根 import、审计、4 负控、in-place 运行脚本、合同 §7 |
| V2 | `4ef047e6` | 独立复核记录与处置（合同 §8）、报告草稿、P-07+ 记录、账本；**Lean 与 V 逐字节相同** |

## 2. 精确结果（一般 `C²` 时空 `S`；`SingularityLab/Geometry/SG39Main.lean`）

| 目标 | 定理 | 内容 |
|---|---|---|
| G32 | `radialDensityCoeff` | 实际测地线上 SG23 径向族（`exp_{γ(t)}(sV(t))`）的实际密度系数 `(2g(D_tV,γ′), 2q_V)`，`q_V = g(D_tV,D_tV) − g(R(V,γ′)γ′,V)`——曲率逐点进入二阶系数 |
| G33 | `correctionCoefficient`（含 `correction_general`） | 实际族 `c` 与 `c′`，某 atlas 图卡 `e`（可随 `t` 变）中 `e(c′) = e(c) + s²N`、`N(0,·) = νL`，基底为实际测地线：`Q_{c′} = Q_c + 4(νλ)′`，`λ = g(L,γ′)`；`λ ≡ −1` 时 `famSecond c′ = famSecond c − 4ν′`。正则性只要求**固定 `t`** 的读数与 `t` 速度读数在 `s` 上 `C²`（不要求 SG38 联合 `C²`）。证明：固定 `t` 链式法则 `chartQ` 对二阶数据线性（`chartQ_shift`）+ 图卡测地方程 `T′ = −Γ(T,T)` + 度规相容性（`correction_algebra`，Koszul 消去） |
| G34 | `surfaceDensityIndex`（含 `head_piece`） | SG35 实际曲面起点族：径向段 `Q = 2q_{Vᵢ}`；头段 `Q = 2(q_{V₁} + (g(A,γ′))′)`，`A = (1−t/τ)K₀″(0) + (t/τ)K₁″(0) + Γ_c(V_c,V_c)`；`g(A,γ′)(0) = II_ℓ(w,w)`（起点在 `σ`）、`g(A,γ′)(τ) = 0`（径向接缝）；`famSecond` 各开段连续、`[0,b]` 可积；`∫₀^τ Q = 2(I(V₁;0,τ) + χ(w,w))`、`∫₀^b Q = 2·surfaceIndex`、`∫₀^b famFirst = 0`（`V₂(b)=0`、法向 `g(∂_wσ,ℓ)=0`、`V₁(t₁)=V₂(t₁)`） |
| G35 | `surfaceCorrectionDichotomy` | (a) 连续、开段可微、两端为 0 的 `ν` 使开段上 `Q − 4ν′ ≡ 2·surfaceIndex/b`，且任一以此 `ν` 的实际图卡局部归一修正 `c′` 在开段上 `famSecond c′ ≡ 2·surfaceIndex/b`；(b) `surfaceIndex ≥ 0` ⇒ 任一可容许 `ν` 都在某开段点留下 `Q − 4ν′ ≥ 0` |
| 根 | `sg39MainRoot` | G32 ∧ G33 ∧ G34 ∧ G35 |

## 3. 控制（同一实际对象 `TwoChart.S`；`SG39Ctl`/`SG39CtlConsumer`）

`g = −dt² + a(t)²dx² + dy² + dz²`，`a = 1+|t|³`，`a′ = 3t|t|`，`a″ = 6|t|`（`t=0` 不可微）；沿用 SG38 冻结 `σ = sigTC`、`ℓ = ellTC`、`γ = gamTC`（`τ = −5/4+t`）、`b = 5/2`；`f = 1 − 2t/5`。

- Ctl-1 `tcXIndexData`：`x` 屏方向 `V = f e₁` 的实际 `riemA = −(a″/a) f e₁`、`q_V = (af′+a′f)² + a a″ f²`；`χ(∂_p,∂_p) = c₀ = a a′(−5/4) = −14175/1024`；`C1Along`；`a a″ f²(0) > 0`；`a″` 在 0 不可微。
- Ctl-2 `tcTwoFamilies`：两个实际 `x` 族 `famXA`（`Q = qA = 2q_V + (8/5)c₀f`，曲率项逐点可见）与 SG38 `famXTC`（`Q = (8/25)a²`），逐点不同（`t=0`），积分相同 `= 2(I(V) + χ(∂_p,∂_p))`。
- N1 `tcXNoCorrection`：`χ(∂_p,∂_p) < 0` 但 `I + χ = (4/25)∫a² > 0`：两个 `x` 族都不能被任何可容许剖面修正到处处负（经冻结 SG38 G31(b)）。
- N2 `tcRegularityObstruction`：平均修正的 `famXAc nuA` 系数恒为 `avgA > 0`、端点不变；`nuA′` 在 `τ = 0`（`t = 5/4`；`a ∉ C³`，恰与 `chartAt` 切换重合）不可微；`¬ IsChartC2FamilyAt (famXAc nuA) (5/4)`。如实范围（复核 M1）：这是 SG38 G27/G28/G30 联合 C² 前提对曲率可见（exp 型、`Q = 2q_V`）族失败的**例子**——未修正的 `famXA` 本身在该处已失败（时间分量 `1 − s²kA/2`，`kA ∉ C¹`），障碍不由平均修正造成，且依族的选取而定（`famXTC` 型二阶数据的平均修正联合 C²，见 `chartC2_famB`）；`avgA > 0`，N2 不阻挡任何连接；G33 的固定 `t` 前提在该处成立（消费者 A）；不声称最小性。
- Ctl-4 `tcMixedConnection`（正）：混合方向 `w_B = ∂_p + 3∂_q`、`V_B = f(e₁+3e₃)`；任意剖面闭式 `Q = qB − 4ν′`；`I(V_B) + χ(w_B,w_B) = (5/4)avgB < 0`（`χ(w_B,w_B) = c₀ − 9`，指标含曲率项）；平均剖面 `nuB` 给系数 `≡ avgB < 0` 并经冻结 SG38 G30 得跨两图卡的实际未来类时族曲面连接。
- 消费者 A `tcCorrectionViaG33`：`famXTC → famXA` 在每个 `t` 的一个 atlas 图卡中（`t<2` 用 `eMinus`、`t≥2` 用 `ePlus`）为归一图卡修正，剖面 `nuX = −f²(aa′ − c₀)/2`（`nuX′` 含 `a a″`）；经 G33 得 `Q_{famXA} = Q_{famXTC} − 4ν_X′`（与直接闭式 `coeffs_famXA` 独立一致；`famXA` 的 `t` 速度在 `t=5/4` 非联合 C²，该点在 SG38 正则类之外）。
- 消费者 B `tcSurfaceFamilyViaG34`：G34/G35 用于 `TwoChart.S` 中的**实际 SG35 族**（径向段为实际 exp 族，`τ=1, t₁=2, b=5/2`）：`x` 向 `∫Q = (8/25)∫a² > 0` 且无可容许剖面；混合向 `∫Q = (5/2)avgB < 0` 且平均剖面存在。

如实边界：控制基线 `γ` 物理上仍是 `t–y` 平面中的直线（SG38 M2 照旧披露）；SG39 不以坐标弯曲冒充物理非直线——曲率的进入来自 `x` 屏方向的潮汐 `R(e₁,γ′)γ′ = −(a″/a)e₁`（散焦；`Ric(γ′,γ′) = −a″/a ≤ 0`，NEC 失败）。本对象中曲率只能**散焦**：曲率决定性的**正**控制（曲率促成连接）不可得。Ctl-4 的负性来自平直 `q` 扇区（−27/5）压过弯曲扇区（≈ +1.01），`avgB_neg` 用粗界 `a² ≤ 9`，`qB` 含 `a²` 不含 `a″`——应读作“指标含曲率”，不可读作“曲率促成连接”。N1 中“曲率决定”是手算（去掉 `∫aa″f² ≈ 6.66` 则 `I+χ ≈ −5.65`），Lean 只证 `I+χ > 0` 与无可容许剖面；`SG39NegCurvature` 只是逐点 smoke test。“跨图卡”检验的是形式化的图卡无关性（两图卡相差多项式剪切 `P`），不是几何（复核 I1）。G34/G35 的“分段”只指开段上的导数、连续与 `[0,b]` 可积性，不含接缝单侧极限（复核 L3）。

## 4. 机器验证（A 类）

唯一正式运行 `sg39_run1`（run_id `20261113T193226Z-621331-sg39_run1`，2026-11-14 03:32:26 → 04:15:29 +08；`setsid nohup` 脱离、worktree 内 in-place、运行期间未提交、未写项目树；控制台副本运行时写在工程外，运行后复制为 `logs/sg39_run1.console.log`）：

- 资源门：`/home/disk` 可用 484 GiB（93%）、可用内存 1475 GiB、负载 1.74、`/dev/null` 为字符设备 ⇒ `RESOURCE GATE: PASS`（阈值与 SG38 相同：≥100 GiB、≥64 GiB、<64）。
- 项目侧：HEAD == V2 且已跟踪树干净（始末）；`c1_unchanged`（C1 `2943af51` → Ctl `6904eaa6` → V2 祖先链；`SG39Spec.lean` blob C1 = V2；证明文件在 C1 不存在；`SG39Main`/`SG39CtlConsumer` 在 Ctl 不存在）；`lean_scope`（BASE `0f4d9438` → V2 只新增 SG39 Lean 文件、审计、负控与根追加 import）；源码绑定；`lean_source_scan` 6 文件 0 发现；原始扫描 CLEAN。
- **in-place 构建（未建隔离副本，磁盘门）**：`lake build --no-build Mathlib` rc 0；`lake build SingularityLab` rc 0，`Built SingularityLab` 0 行、`Built Mathlib` 0、warning 0；4 个 SG39 模块重新 elaboration 输出为空。**工程外隔离 clean build：NOT EXECUTED（磁盘门）**——等价性证据：358 个既有 olean 与 `sg38_run1` 记录逐字节相同（`sg38_run1` 的 352 个又与 `sg37_run1` 隔离 clean build 相同）。本报告不把本轮写成 isolated。
- **绑定检查** `audit/SG39Check.lean`：`SG39-BIND PASS`；61 条依赖边全真；71 行独立性全假（6 个直接控制 × 10 个一般定理、两消费者不触及直接系数闭式 8 行、`SG39Ctl` 不 import Main/Consumer、`SG39Main` 不 import `SG39Ctl`）；声明表 303（spec 61 / 其他 242），非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 10；15 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **内核**：4 个新模块逐模块 `leanchecker` rc 0、输出为空；**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0、输出为空（03:34:52 → 04:15:29，40m37s）**——**本轮实际重放**：新根全闭包（含 Mathlib、全部 SG 模块与 SG39 新模块）的 fresh 内核检查、4 模块逐模块检查、4 模块重新 elaboration、绑定检查、负控；**沿用**：工程外隔离 clean build 的字节级等价链（`sg37_run1` 隔离构建 → `sg38_run1` → 本轮 olean 同一性）。
- **olean 同一性**：`OLEAN-IDENTITY PASS unchanged=358/358 new=4`（对照 `logs/sg38_run1/oleans.sha256`；根 olean 因新增 import 而变化）。
- **负控**：`SG39-NEGDEP false edge not reached`（真边先确认）、`SG39-NEGAX nonstandard axiom: [sorryAx]`、`SG39NegCurvature.lean:10:2` linarith 失败（tactic 层 smoke test）、`skipKernelTC` 注入的 `SG39Neg.bad`：`#print axioms` 显示无公理而 `leanchecker` 报 `(kernel) declaration type mismatch`；4 个 `EXPECTED-FAIL OK`。
- 结论文件：`logs/sg39_run1/FINAL_VERDICT.txt` SHA256 `0e32fef9f732aa04920b2f7079f587a556bc09c0284965a1f270dd29924fe95f`；`logs/sg39_run1.integrity.json` SHA256 `339740c4f2e9526563832c64c79d0be05bb7c636864871d51e3fdfaca4f7e4ca`（PASS，failures 空，28 行，379 源码路径）；`EXIT_CODES.txt` SHA256 `d3d87903aaa56dc037d5c8b3112f00631ec402586033467957a44751e30a770f`；`STEP_MANIFEST.tsv` SHA256 `db7185b7f6ef0a9059d5fa0269f46df0bbee9303eae6c804e31d4fc8182d6e33`；`oleans.sha256` SHA256 `0d9f1b04241348121c76d177f9abcc78870a00e2c16758732efc61429a6ee396`；`sources_pre.sha256` SHA256 `5f85c38aba328b9c0a547b076df80010357ee08743f0bf817e9ca189fde2f417`。
- 运行前演练（不计为运行）：同一脚本的工程外副本（日志根/锁/报告/负控目录在 job 临时目录、仅 fresh 重放替换为空操作，V `549c8239`）端到端 `FINAL VERDICT: PASS (steps + structure)`（03:17:50 → 03:20:16）；项目树未受影响。

## 5. 独立语义复核（B 类）

`review/sg39/SEMANTIC_REVIEW.md` = **ACCEPT_WITH_MINOR_ISSUES**（形式陈述正确、无结论藏入前提；2 medium、4 low、2 info；被审 V `549c8239`）。复核者手算核实：`correction_algebra` 的 Koszul 消去、`chartQ` 与头段边界项、`R(e₁,k)k = −(a″/a)e₁`、`qA`/`qB` 闭式（`qB` 两途径一致）、`χ(∂_p,∂_p) = −14175/1024`、`χ(w_B,w_B) = c₀ − 9`、`I(V_B)+χ = (5/4)avgB ≈ −4.39`、`x` 向 `I+χ ≈ +1.01`。处置（合同 §8；Lean 不改）：M1 N2 改为“联合 C² 前提对曲率可见族失败的例子、`famXA` 本身即失败、不声称最小性”；M2 “G35(a) 修正子句对任何 SG35 族未实例化——OPEN”；L1 “`τ=0`（`a ∉ C³`，与图卡切换重合）”；L2 Ctl-4 负性来自平直扇区、N1 决定性为手算；L3/L4 措辞；I1 跨图卡是形式化检验；I2 V2 提交后运行。复核者可背书范围：Q2 桥在**二阶密度系数层**闭合，**未**在 SG35 族的实际类时连接层闭合。

## 6. 剩余缺口（P-03 仍 OPEN）

- G35(a) 的修正子句对**任何** SG35 族（含 `TwoChart.S` 中的）均未实例化（复核 M2）：`IsChartCorrectionAt` 只在手造 `famXTC → famXA` 上实例化，`famB` 只有闭式恒等；需要一般实际修正族的跨图卡构造（图卡切换处拼接）与 SG35 族径向段固定 `t` 读数 `C²` 正则性——OPEN。G35(a) 亦不断言 `c′` 保持 `σ` 起点与 `γ(b)` 终点。
- 最小假设（`s`-方向 `C²`、`t`-方向分段连续）下的分段一致类时判据：SG38 G28 需联合 C²，N2 证其对曲率可见修正族失败；把 G35(a) 的负系数推进到实际分段 `C¹` 未来类时曲线仍 OPEN（即 Q2 的“曲面指标负 ⇒ 实际类时连接”的一般版本）。
- Q3（全局因果）、Q4（紧性）、Q5（Cauchy 矛盾）、完整 C² HP、pre-focal 锐性：OPEN。
- P-07+：未找到见证（`notes/SG39_P07PLUS_SEARCH.md`），`OPEN_WITH_CONTROLS`；不声称弱化或创新。

## 7. 环境与边界

Lean v4.33.1、Mathlib `0df444a`；worktree `.lake` 非共享；`/home/disk` 93%：不建隔离副本（in-place）；文献只读获取 arXiv 元数据与 e-print TeX（job 临时目录、未执行）；未 push/上传/删除/改依赖/改他工程/改配置。

## 8. 验收缺口与补验方案（2026-11-14 同轮验收修复；§4 原文不改）

- 缺口：工程外隔离 clean build NOT EXECUTED ⇒ 完整原标准验收**未完成**；§4 中“本轮实际重放”的 fresh 全闭包是在 in-place 产物上；“沿用”的隔离等价链（`sg37_run1` → `sg38_run1` → 本轮 olean 同一性）**不是**本轮 clean build，不作完整验收依据。
- 事实账本与方案：`notes/SG39_ISO_PLAN.md`（容量/进程/锁/输入/工具链/依赖/输出预算；不可行方案逐项；A1/A2/B 精确步骤、写入预算与硬上限、启动门、watchdog、检测式只读不变性、恢复路径）。**未执行**，等待协调核准。
- 数学结论、控制与复核结论不变；Q2 实际修正 SG35 族与 P-07+ 仍 OPEN。

## 9. 工程外隔离补验 `sg39iso_run1`（2026-11-14；协调核准 A1：硬上限 3.6 GiB、启动门 7.6 GiB）

- 提交：V3 `16de189c`（补验脚本）→ 演练 `reh1`（隔离反控诊断模式写错，反控本身成立）→ V4 `b2566fc0`（只改该判据）→ 演练 `reh2`（42/42 步退出码符合；结构失败只来自 17 个空操作重型步骤）→ watchdog 中止路径单独测试（对一次性进程组 SIGTERM，无残留）→ 唯一正式补验 `sg39iso_run1`。
- 运行：run_id `20261114T014405Z-713062-sg39iso_run1`，2026-11-14 09:44:05 → 10:39:00 +08；`setsid` 组长；隔离目录 `/home/disk/lean-work/SingularityLab-SG39-isolated-sg39iso_run1`（**保留**）。
- 资源门：到 93% 余量 12 408 537 825 B ≥ 8 160 437 862 B（7.6 GiB）、可用 484 GiB、内存 1474 GiB、负载 2.55、`/dev/null` 字符设备 ⇒ PASS。watchdog：最大隔离目录 3 168 300 614 B（上限 3 865 470 566）、最低到 93% 余量 8 406 041 313 B（下限 2 GiB），无中止。
- 身份：HEAD == V4、树干净（始末）；C1/CTL 链；`lean_same_as_v2`（Lean、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain` 与 V2 无差异）；源码绑定；扫描 6 文件 0 发现；`git archive` 子集 371 文件逐个 blob 相同、无 `.git`/`.lake`。
- 依赖：目录符号链接（不复制、不硬链接），9 包 HEAD = manifest rev；每次 Lake/Lean 调用前经 `iso_guard`（Lake 唯一破坏性路径仅在 HEAD ≠ rev 时可达）。
- **隔离反控（新增，非空）**：构建前 `lake env lean audit/SG39Check.lean` 在隔离树中失败：`unknown module prefix 'SingularityLab'`、`No directory 'SingularityLab' or file 'SingularityLab.olean' in the search path`；检索路径 12 条，worktree 构建产物 0 条、隔离构建 lib 在内。
- **clean 构建**：`lake build --no-build Mathlib` up-to-date；`lake build SingularityLab` 09:44:24 → 09:55:46：`Built SingularityLab` **363** 行、`Built Mathlib` 0、warning 0；`setup_paths`：363 个 setup 文件、15 757 045 条导入路径、违例 0（项目导入全部在隔离树内，无一指向 worktree 构建产物）。
- 隔离产物上：4 模块 elaboration 零输出；绑定检查 `SG39-BIND PASS`（61 依赖边全真、71 独立性全假、303 声明三公理、10 登记辅助定义、15 条 `#print axioms` 三公理）；4 模块逐模块 `leanchecker` rc 0、零输出；**`leanchecker --fresh SingularityLab` 全闭包（含 Mathlib）rc 0、零输出（09:58:11 → 10:38:46，40m35s）**。
- olean：隔离 clean 产物清单与 `logs/sg39_run1/oleans.sha256`（**记录数据**）逐字节相同 `identical=363/363`（清单文件 SHA256 同为 `0d9f1b04…a6ee396`）。
- 负控（隔离树）：`SG39-NEGDEP false edge not reached`、`SG39-NEGAX nonstandard axiom: [sorryAx]`、`SG39NegCurvature.lean:10:2` linarith 失败、`skipKernelTC` 注入的 `SG39Neg.bad` 被 `leanchecker` 拒绝（`#print axioms` 显示无公理）；4 个 `EXPECTED-FAIL OK`。
- **只读不变性**：依赖缓存元数据清单（147 740 条，含 mtime_ns/ctime_ns/inode）与 worktree `.lake/build` 清单（2 920 条）运行前后 `MANIFEST IDENTICAL`（gzip 文件哈希因头部时间戳不同，内容逐行相同）；源码前后 `SOURCES UNCHANGED DURING RUN`。
- 结论文件：`logs/sg39iso_run1/FINAL_VERDICT.txt` SHA256 `2bd706bc08c206a4939b49ee081c9fa926c98bda223fbf2347c97535d42fb718`；`logs/sg39iso_run1.integrity.json` SHA256 `00de0cad73f67a639709705290769c888dc95e34f0b8b7d4bf38beb670c2b48d`（PASS，failures 空，42 行，381 源码路径）；`EXIT_CODES.txt` `ba62e9f0…d7e0`；`STEP_MANIFEST.tsv` `01c33822…1434`；`watchdog.log` `ad46d277…8067`；控制台副本 `logs/sg39iso_run1.console.log`（与 FINAL_VERDICT 同哈希，内容即最终判定）。
- 实际重放与沿用的边界：本补验在**本轮 clean 产物**上实际执行了构建、elaboration、绑定、逐模块与 fresh 全闭包内核检查、负控；依赖（Mathlib 等）沿用固定的预构建缓存（原标准亦复制同一缓存），其声明由 fresh 全闭包内核重放再检。in-place 运行 `sg39_run1` 与其记录原样保留。
- 磁盘：运行后 `/home/disk` 92.883943%、到 93% 余 7.821 GiB（10:40 +08；含他工程同期写入）。隔离目录 2.95 GiB 保留，删除或瘦身只按协调指令。

