# SG32-P0 报告（2026-11-11；有界 P0 修补，不含 SG32 主线）

<!-- SG32P0-VERDICT:BEGIN -->
**SG32-P0 提交方结论：P0 范围内 12/12 目标闭合（机器 PASS）；独立语义复核 ACCEPT_WITH_MINOR_ISSUES（无 high/medium）；待协调方验收。**
- 机器：唯一一次 P0 验证运行 `sg32p0_run1`（V `5a12bfe153e3b4721c258d0a40394a45aa57cae7`）`FINAL VERDICT: PASS (steps + structure)`，25/25 步符合预期，结构检查 `failures` 空。
- 关闭 SG31-R S2(a)：合同 §2.6 消费者控制（`Spw`/`gamN`/`t₁ = 3π/4`/`θ = −2`）已在显式平行 null 标架与点源场 `sin t e_i` 上机器证明，并**应用**冻结消费者得到 `b ∈ (3π/4, 3π/4+1]` 的共轭点与非最大性；`π` 为**单独**见证。消费者定理本身不强制 `b = π`，本轮亦未从消费者推出 `b = π`（L1）。
- 关闭 SG31-R S2(b)：经冻结 `GenericTidalIff` 的正向 genericity（`gamN`：`K = 1`；`gamT`：`K = diag(0,1,1)`）；M1（`gamT`）、M2（`gamN`）、M4（`gamT`、`gamN`）与消费者（`gamN`）前提在同一 `Spw` 中同时成立并触发冻结根；M1 与 M2 必须用不同测地线（P0-12(c)）。
- S3：仅在新 notes 中更正表述为“13 项事前登记 + 4 项控制于 C1 后登记”；封存 SG-31 历史/包未改，时序**未被修复**。
- 状态不变：P-07+ = `OPEN_WITH_CONTROLS`；P-03 = OPEN；不称完成 C² HP；SG32 主线（trapped-surface 桥）未开始。SG31-R 的 PARTIAL 是其历史结论，不回写。
<!-- SG32P0-VERDICT:END -->

## 1. 提交链（branch `singularity-lab`，无 remote）

| 点 | 提交 | 时间（+08） | 内容 |
|---|---|---|---|
| BASE | `8acae19a49915030307544ce854389d554b4b00e` | 12:55:21 | SG31-R 记录（PARTIAL） |
| C1-P0 | `dc6884891036364db2d8c96147cc62df0c80b599` | 13:13:43 | `SG32P0Spec.lean`（12 Prop + 构造 + 前提包）、根 +1 import、`notes/SG32P0_CONTRACT.md`、dev wrapper；**不含任何 P0 证明** |
| V | `5a12bfe153e3b4721c258d0a40394a45aa57cae7` | 13:32:59 | `SG32P0Ctl.lean`、根 +1 import、`audit/SG32P0Check.lean`、5 个负控、`scripts/sg32p0_{verify.sh,steps.sh,expect_fail.sh,integrity.py}`、dev 日志 |
| N | 本记录提交 | — | 运行记录、复核记录、本报告、HANDOFF/PROGRESS/CROSS_PROJECT_LOG、回读 |

运行内 `c1_unchanged` 步以 Git 证明：C1 是 V 的祖先、`SG32P0Spec.lean` blob 在 C1 与 V 相同、`SG32P0Ctl.lean` 在 C1 不存在。`lean_scope` 步证明 BASE→V 的 `.lean` 变更只有 P0 新文件与根文件追加的 2 行 import（0 行删除）。

## 2. 12 个登记目标与闭合定理（全部在 `SingularityLab/Geometry/SG32P0Ctl.lean`）

| 编号 | 目标 | 闭合定理 | 证明路线 |
|---|---|---|---|
| P0-1 | `P0NullFrame` | `p0NullFrame` | 轴上 `gA_axis`（`H = 0`）、常值场平行（`covDA_gamN`，`Γ = 0`） |
| P0-2 | `P0PointSource` | `p0PointSource` | `jPS_jacobi`（`D²J = −sin t e`、`R(J,k)k = sin t e`）、`jacobiMatA_jPS`、`jacobiMatAP_jPS` |
| P0-3 | `P0ReconvergingAt` | `p0ReconvergingAt` | `theta_scalar`（`θ = 2c/s`）、`sin/cos(3π/4) = ±√2/2`；`det = 1/2` |
| P0-4 | `P0ConsumerPremises` | `p0ConsumerPremises` | `ctl_maximal_gamN`、`gamN_nullC2`、`reconverging_gamN`、`Ric = 2` |
| P0-5 | `P0ConsumerOutcome` | `p0ConsumerOutcome` | `consumer_fires` = 冻结 `c2ActualFocusingConsumer`；界改写 `2/2 = 1`；第二分支在 `univ` 上自相矛盾 |
| P0-6 | `P0PiWitness` | `p0PiWitness` | `pw_conjN`、`det A = sin²t`、`sin_pos_of_pos_of_lt_pi`、SG-30 `maximalCausalNoInteriorConjugate` |
| P0-7 | `P0GenericNull` | `p0GenericNull` | `tidalA_gamN = 1` + 冻结 `genericTidalIff`（null 支） |
| P0-8 | `P0TimelikeFrame` | `p0TimelikeFrame` | `wT = (1,−1/2,0,0)`，`covDA_gamT`（`Γ = 0`） |
| P0-9 | `P0GenericTimelike` | `p0GenericTimelike` | `riemA_gamT_axis`、`tidalA_gamT = diag(0,1,1)` + `genericTidalIff`（类时支） |
| P0-10 | `P0JointPremises` | `p0JointPremises` | `m1Premises_gamT`、`m2Premises_gamN`、`m4Premises_gamT/gamN`、`p0ConsumerPremises` |
| P0-11 | `P0RootsFire` | `p0RootsFire` | `m1_fires`/`m2_fires`/`m4_fires` = 冻结 `c2ActualTimelikeFocusing`/`c2ActualNullFocusing`/`completeFocusNoMax` |
| P0-12 | `P0NegControls` | `p0NegControls` | `θ(π/4) = 2`；`gamK` 满足 M2 除 genericity 外全部前提且处处非 generic（`ctlNonGenericK`）；M1∧M2 前提包互斥 |

## 3. 机器验证（A 类）：`sg32p0_run1`

- 入口 `scripts/sg32p0_verify.sh sg32p0_run1 5a12bfe1…`（setsid 脱离），经 `scripts/sg08r_harness.sh` 取项目锁（run id `20261111T053334Z-1965318-sg32p0_run1`），13:33:34→13:47:08 +08；console `logs/sg32p0_run1.console.log`（`verify_rc=0`）；`FINAL_VERDICT.txt` SHA256 `74bcb6f1…a436`；结构报告 `logs/sg32p0_run1.integrity.json`（SHA256 `46968a3a…5192`，25 行、0 failures、源码校验路径 339 个）。
- 项目侧：HEAD == V 且已跟踪树干净（始末两次）；C1-P0 未变；Lean 变更范围；源码绑定（每个 P0 文件 SHA256、V 中 blob、工作文件 blob 三者一致）；`lean_source_scan` 4 文件 0 发现；原始扫描（`skipKernelTC|ofReduceBool|debug.|sorry|…`）对 3 个生产 P0 文件为空。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG32P0-isolated-sg32p0_run1/`；`git clone --no-hardlinks` 于 V、detach、去 remote、起始无 `.lake`；依赖缓存 `.lake/packages` 以 `cp -a` 复制（9 包 rev = manifest；披露：复用固定依赖缓存，Mathlib olean 不重建）；`lake build --no-build Mathlib` rc 0。
- **clean build**：`lake build SingularityLab` rc 0，13:34:13→13:45:52；`Built SingularityLab` 322 行（320 既有 + 2 新）、`Built Mathlib` 0、warning 0。
- **新进程 elaboration**：`SG32P0Spec.lean`、`SG32P0Ctl.lean` 各 `lake env lean -DautoImplicit=false` rc 0 且输出为空（0 warning）。
- **绑定检查**（新进程，`audit/SG32P0Check.lean`）：12 条 `example : P0… := p0…` 通过；四个前提/结论包与冻结根的双向等价（`C2ActualTimelikeFocusing S ↔ ∀ d γ, M1Premises → M1Conclusion` 等）通过；10 条依赖边全 true（P0-5→消费者、P0-11→三根、P0-7/9/10→`genericTidalIff`、P0-6→SG-30 与 `pw_conjN`、P0-12→`ctlNonGenericK`）；声明表 92 条（Spec 33：25 个 def + 8 个自动 `_proof_`；Ctl 59 个 theorem），每条含行号区间与公理闭包，全部 ⊆ {propext, Classical.choice, Quot.sound}；Spec 无用户 theorem、Ctl 无用户 def；16 条 `#print axioms` 请求与输出逐一对应，均为三公理。
- **新进程内核重放**：`lake env leanchecker SingularityLab.Geometry.SG32P0Spec` 与 `…SG32P0Ctl` 各 rc 0、输出为空。
- **复用已独立验证证据（不重复昂贵全量审计）**：既有 319 个模块的 olean 与 SG31-R `sg31r_iso_run1` 记录（`review/sg31r/runs/sg31r_iso_run1/oleans.sha256`）**逐一相同**（319/319），新增恰为 2 个 P0 olean（`SG32P0Spec` `c58db576…7d99`、`SG32P0Ctl` `0c755842…f505`），根 `SingularityLab.olean` 因新增 import 改变。SG31-R 已对该闭包做 `leanchecker --fresh SingularityLab`（rc 0）与逐模块重放，故本轮只对新增两模块做逐模块内核重放；本轮**未**对含 P0 的新根做 `--fresh` 全闭包重放（如实说明）。
- **负控**（每个都核对失败原因与“非基础设施失败”，原始输出保留为 `negout_*.txt`）：`P0NegWrongTheta`（声称 `θ(3π/4) = −1` → `unsolved goals ⊢ False`）；`P0NegEarlyReconverging`（`t₁ = π/4` 用 `θ₁ = −2` → `Application type mismatch` 于 θ 字段）；`P0NegFalseDep`（真边报 true，假边“genericity 见证用到消费者”→ 抛错）；`P0NegSorryAxiom`（`sorry` 证明 → 公理闸报 `[sorryAx]`）；`SG32P0NegKernel`（`debug.skipKernelTC` 注入 `False := True.intro`：`#print axioms` 显示“无公理”，`leanchecker` rc 1 `(kernel) declaration type mismatch`）。
- 收尾：隔离树 HEAD == V 且 `git status` 为空；源码运行前后快照相同。

## 4. 独立语义复核（B 类，人工；不是机器结论）

记录 `review/sg32p0/SEMANTIC_REVIEW.md`：总结论 **ACCEPT_WITH_MINOR_ISSUES**（无 high/medium），条件是正式运行通过——已通过（§3）。处置：

| 问题 | 处置 |
|---|---|
| L1 未从消费者推出 `b = π`（收窄 SG31-R §9 建议原文） | 按协调方任务书（“不要声称消费者定理本身强制相等”）只取消费者界 + 独立 π 见证；**如实登记为未做**：本实例上 `b = π` 数学上确被迫（共轭点恰 `kπ`），但需对沿 `gamN` 的 Jacobi 场分类（ODE 唯一性），本轮未形式化。P0-6 文档串“not forced by the consumer”应读作“not derived from the consumer”（C1 文件不改，此处勘误）。 |
| L2 Spec 文档串“no reconvergence before π/2” | 勘误：只证明了 `θ(π/4) = +2`；“`π/2` 前不收敛”未形式化（数学上 `θ = 2cot t > 0` 于 `(0, π/2)` 成立）。 |
| L3 合同称 P0-12(c)“对任意实际 S” | 勘误：Lean 只对 `S : LorentzSpacetimeC2 E4 E4` 陈述；且为平凡 `linarith` 事实，仅作“两条测地线必要”的记录。 |
| L4 两个数值负控只否定特定证明项 | 如实登记：未证明 `¬ C2ReconvergingAt … (π/4) (−2)`（需对一切标架/场的 θ 不变性）。前提包错配由双向 iff 覆盖。 |
| L5 依赖可达性只查出现 | 如实登记；复核者人工核对证明确实使用冻结根输出（`consumer_fires`/`m*_fires` 直接应用，结论原样返回）。 |
| L6 见证只以最易形式触发前提 | 未声称；`Ric ≡ 2` 不检验平台平均弱化、`D = univ` 使不完备分支平凡、未证 genericity 的必要性——登记为未做。 |
| L7 V 中 HANDOFF 首行陈旧 | 确认（V `5a12bfe1` 首行仍为 C1 时状态）；V 不改，本 N 提交更正首行并在此披露。 |
| 外观 `vK_eq_ev` 与 `PlaneWave.vK_eq_ev` 同名重复 | 确认；V 冻结不改，记录为外观问题。 |

## 5. S3 更正（只在新 notes；封存史不改）

SG-31 科学块与 `SG31CtlSpec.lean` 文档串所称“17 项事前登记（13 通用 + 4 控制）”不准确。Git 事实：C1 `e622c2015f85b0631ccc61b117e2b1a543d1aa39`（2026-11-10 18:15:07 +08）只含 `SG31Spec.lean` 的 13 个通用目标；`SG31CtlSpec.lean` 在 C1 不存在，与全部证明一起首次出现在 `35d801a8913ac811968b457a79f0d71932570287`（19:35:02 +08），其首次 typecheck 日志 `logs/sg31_dev/s31ctlspec_c1.20261110T105659Z.767250.*`（18:56:59 +08）晚于 C1。正确表述：**13 个通用目标事前登记 + 4 个控制目标于 C1 之后登记**。SG-31 notes/科学块/core/outer/运行目录保持原文；本更正不意味着时序已被修复。

## 6. 保留的失败与开发证据（`logs/sg32p0_dev/`，68 个文件，全部保留）

- `p0ctl_dev1`：2 条 `unnecessarySeqFocus` linter warning（`<;> norm_num` 只作用一个目标）；`p0ctl_dev2` rc 1：`norm_num` 不展开 `![…] i`（未解目标保留）→ `dev3` 改 `all_goals simp; all_goals norm_num`，rc 0、0 输出。
- `p0check_dev1` rc 1：`let mut … := 0` 被推断为 `MessageData`（与 SG31-R 根检查同类）；`dev2` rc 0 但 `List Name` 在 `m!` 中折行（结构检查无法逐行解析）→ `dev3` 改为 `s!` 单行字符串。
- 负控首版：`neg_P0NegWrongTheta`/`neg_P0NegEarlyReconverging` 因 `unknown namespace MatrixODE`（错因失败）；`neg_P0NegSorryAxiom` 因 `!` 后紧跟 `[` 被解析为 `![…]` 向量字面量（错因失败）；`neg2_P0NegSorryAxiom` 过滤器丢失否定，报出的是三公理而非 `sorryAx`（错因失败）→ 修正后 `neg2/neg3` 按所述原因失败。教训：负控必须核对失败原因（正式运行的 `sg32p0_expect_fail.sh` 因此要求预期诊断且排除基础设施失败）。
- 本轮无失败的正式运行；无被替代的 V。

## 7. 未闭与边界

- 本轮只做 P0；SG32 主线（嵌入类空余维 2 曲面 `B₀ = χ` 识别桥、沿 `maxGeo` 最大域的标架/Jacobi 构造）未开始。
- 全局因果/极限曲线、三触发到真实不完备、完整 C² HP：未做（P-03 OPEN）。P-07+：`OPEN_WITH_CONTROLS`，无 witness、无不可能性证明。
- 控制仅在单一模型 `Spw` 上；不证明一般定理在更弱前提下的锐性。
- 本轮未产出封存包（core/outer）；任务未要求，不打包、不上传。

## 8. 复现

- 正式运行（新 tag，HEAD 须为 V）：`scripts/sg32p0_verify.sh <新标签> 5a12bfe153e3b4721c258d0a40394a45aa57cae7`（会新建 `/home/disk/lean-work/SingularityLab-SG32P0-isolated-<新标签>/`，约 14 分钟、约 17 GB）。注意：当前 HEAD 为 N，需在 V 的 worktree/克隆中运行。
- 单项：`lake env lean -DautoImplicit=false audit/SG32P0Check.lean`；`lake env leanchecker SingularityLab.Geometry.SG32P0Ctl`；结构检查 `python3 -I scripts/sg32p0_integrity.py . logs/sg32p0_run1 --report <新路径>`。
- 隔离目录 `/home/disk/lean-work/SingularityLab-SG32P0-isolated-sg32p0_run1/`（tree、negbuild、oleans.sha256；17 GB）保留不删。
