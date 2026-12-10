# SG31-R 独立验收报告（SG-31 / P-07+ 封存包）

<!-- SG31R-VERDICT:BEGIN -->
**SG31-R 总结论：PARTIAL。**
- A 类（kernel / build / 现有正式验证，机器）：**PASS**——隔离 clean build（包树与 V4 克隆两棵）、逐模块与 `--fresh` 全闭包内核重放、负控、独立根类型与公理闭包、两次正式运行均通过；olean 与提交方运行逐一相同。
- B 类（数学语义独立复核，人工）：**PARTIAL**——一般定理的陈述有实质数学内容、与科学块一致、未见空洞定义；但合同 §2.6 指定的消费者控制实例缺失且未披露、M1/M2/M4/消费者前提无机器非空见证、“17 项事前登记”中 4 项控制不被 Git 支持（§7 S2/S3）。故“合同口径内完成”不予全额接受。
- P-07+：维持 **OPEN_WITH_CONTROLS**（无 witness，无不可能性证明，不称证明严格性）。不称完成 C² HP；P-03 OPEN。非 BLOCKED：无资源/依赖阻塞（两次资源性失败均已按原样保留并以等价、不降门槛的方式重做）。
<!-- SG31R-VERDICT:END -->

- 日期：2026-11-11（Asia/Shanghai）。审查人：本地 cc 会话（上一封存会话已 `/clear`，本会话不承载其上下文；同一模型，独立性限于“重新取证、不读提交方结论先行”）。
- 被审对象：outer `/home/disk/lean-work/SingularityLab_SG31_review.zip`（外部已核对 SHA256 `5f761992e7eee32e2eb81e0a0cc677e9e8b89fa05f12f038cc0f56713f4c877e`，本轮复算一致）；V4 `26494db6271701a36db19921475e8275507f5ba9`，N2 `8fe4e9db428cde573283ee64185bac74b7ad6f72`，D2 `99e5b58ba2f0384ea3b54efef6559b74b0856d46`；冻结基线 SG30_D `823bebe6ab01a71b72e49889bcdc3bab8de516b2`（SG30 原包 SHA256 `263266364645d266e2c884f81e5faf3ba2e7405b5c849848afb17cf6a2e4c409`）。
- 任务书要求先读的 `AGENTS.md`：仓库与 core 中均**不存在**（如实记录）；已读 `CLAUDE.md`、`notes/SG_HANDOFF.md` 封存段、`notes/SG_31_REVIEW_PACKET.md`、`notes/P07PLUS_REVIEW_PACKET.md`、`notes/SG31_CONTRACT.md`、`notes/P07PLUS_CONTRACT.md`、core 内 `DELIVERY_README_SG31.md` 与外层 `FINAL_HANDOFF`。
- 边界：未改封存包、未改原工程源码与 `.lake`、未 push/上传/Proposal、未改其他工程；未开始 SG32。

## 0. 两类验证严格区分

| 类别 | 本轮做了什么 | 能说明什么 | 不能说明什么 |
|---|---|---|---|
| A. kernel / build（机器） | 隔离 clean build（两棵树）、逐模块 `leanchecker` 内核重放、`leanchecker --fresh`、负控、独立根类型 ascription、`#print axioms`、现有正式验证原样重跑 | 交付源码在锁定工具链下可从零编译；全部声明经 Lean 内核（重新）检查；根定理类型逐字等于 C1 具名 Prop；公理闭包 ⊆ {propext, Classical.choice, Quot.sound} | 定义是否表达了声称的数学含义；假设是否可同时满足（非空真）；合同口径是否满足 |
| B. 数学语义独立复核（人工） | 逐条阅读 C1 定义与其依赖定义（`IsConjugateAlong`、`IsMaximalSpacetimeGeodesic`、`IsSpacetimeGeodesic`、帧结构、`PlateauAverageNonneg`、`LengthMaxIn`、`CCPiece`、`IsLorentzian` 等），对照合同与科学块 | 陈述的含义、强弱、空真风险、与合同/科学块文字的出入 | 不是第二套形式证明；不是外部独立内核（lean4lean 本机不可得） |

词法扫描（`sorry`/`axiom`/`native_decide`/`unsafe`/`extern`/`implemented_by`/`skipKernelTC`/`addDecl` 等）只作辅助，**不计入**上述任一类结论。

## 1. 包清单复核（A 类，机器）

- outer：4 成员（core / FINAL_HANDOFF / receipt / SHA256SUMS），`testzip` 无坏块、无越界路径，`sha256sum -c` 3/3 OK；core 与 `release/sg31/core/` 原件 `cmp` 一致。
- core：SHA256 `d0a1940a9822e8c8147f23625f1f08563821ce87621beac1186d874fe13442e6`，114641956 B，4891 成员，ZIP 注释 = D2；包内 `SHA256SUMS`（578297 B，SHA256 `90312394…035a`）4890/4890 OK，覆盖除自身外全部文件。
- **core 成员 vs D2 Git blob（独立重算 git blob SHA-1）**：4889 个非生成文件全部与 `git ls-tree -r D2` 的 blob 逐字节一致（0 不一致、0 不在 D2）；README 与 SHA256SUMS 为打包生成。
- receipt 字段逐项复算一致：core 字节/成员/注释、清单字节与哈希、core 内 HANDOFF（453757 B，`05e98a29…`）与 PROGRESS（`a9eabd4a…`）、两份合同 SHA256（`a8a9fbb0…`、`4c28edac…`）、notes 148 / history 1438、Expected 34 / 11 条 example、五个 SG-31/P-07+ 运行目录的 FINAL_VERDICT 原文。
- 未随包集合：D2 已跟踪而不在 core 的 19420 个文件中，`logs/` 18969 个**恰等于** `review/SG31_OMITTED_LOGS.tsv`；另有 451 个非日志已跟踪文件不随包（旧轮 `review/` 384、`scratch/` 48、`env/` 6、`research/` 3、`sources/` 2、根目录旧 README/`CHECKS.json`/`START_CC_PROMPT.txt`/`.gitignore` 8），README 只点名了 `scratch/`——**披露缺口（轻）**，不影响构建（`lakefile.toml`、manifest、toolchain、全部 `SingularityLab/**.lean` 与 `audit/` 均随包）。
- 提交链：SG30_D ≤ C1 `e622c201` ≤ V4 ≤ N2 ≤ D2（`merge-base --is-ancestor` 全真）；V4→D2 只改 `history/`、`logs/`、`notes/`、`review/`（代码/脚本/配置/审计/`CLAUDE.md` 零差异）；C1→V4 `SG31Spec.lean`、`P07PlusSpec.lean` 零差异。

## 2. 源树与文档重放（A 类，机器；基线取自 SG30 **原包**而非 Git）

| 重放 | BASE tar | BASE vs SG30 原包 core | patch | `git apply` | 结果 |
|---|---|---|---|---|---|
| SOURCE | `SG31_SOURCE_BASE.tar` `1fe68183…eb48`，669 文件 | 669/669 逐字节一致（= SG30 core 同根全部文件） | `d9ab4889…ec28` | rc 0 | 698 文件与 SG31 core 同根集合相等、0 差异：**IDENTICAL** |
| DOCS | `SG31_DOCS_BASE.tar` `0c162d89…872a`，1377 文件 | 1377/1377 一致（= SG30 core notes+history 全部） | `6a32744c…56fd` | rc 0 | 1586 文件、0 差异：**IDENTICAL** |

SG30 原包：outer `sha256sum -c` 3/3 OK；SG30 core SHA256 `b8fcf3b9…c7a9`（= omitted 表表头所记），注释 = SG30_D，内部清单全 OK。

## 3. 隔离 clean build（A 类，机器）

隔离目录（工程外新建）：`/home/disk/lean-work/SingularityLab-SG31R-isolated-20261111/`。

- **依赖缓存复用（披露）**：原工程 `.lake/packages`（9 包）以 `cp -a` 复制进两棵树；各包 HEAD 与 `lake-manifest.json` 一致（mathlib `0df444a…`）；mathlib 目录内既有未跟踪草稿 `SingularityLab/Geometry/Lorentz.lean`（已披露旧事故，SHA256 `3e050e3c…db48`）随复制，mathlib 构建目录中无任何 `SingularityLab*` olean，不进入搜索路径。项目自身 `.lake/build` **未复制**（两棵树起始均无 `.lake/build`）。Mathlib olean 视为固定依赖信任边界（但见 §4 `--fresh` 重放）。
- treeP（core 解包原样 + 依赖副本）：`lake build --no-build Mathlib` rc 0；`lake build SingularityLab` rc 0，`Build completed successfully (9026 jobs)`，320 个 SingularityLab 模块全部新建、Mathlib 0 重建、日志 0 error/warning/sorry；wall 685 s（user 3174 s）。
- treeG（`git clone --no-hardlinks` 于 V4，HEAD = V4，去 remote，工作区干净）：正式运行内 `lake_build` 步 08:39:48→08:51:13 rc 0（见 §6）。

## 4. 内核复核（A 类，机器）

- 工具：Lean v4.33.1 自带 `leanchecker`（源 `src/lean/LeanChecker.lean`，`Lean.Environment.replay`）。其自述“not an external verifier, simply a tool to detect environment hacking”：它用**同一** Lean 内核从 olean 重新加入并检查声明；不是独立实现的内核。
- 首次全库单进程运行（320 模块并行任务）**FAIL**（rc 1，207 s）：`leanchecker found a problem in SingularityLab.Scalar.ThetaBridge` / `uncaught exception: failed to read file '…/Mathlib/Algebra/Homology/ShortComplex/RightHomology.olean.private'`；该文件存在可读，`vm.max_map_count = 65530`、sys 时间 3271 s，判定为单进程大量 mmap 的资源失败而非内核拒绝。原样保留（`evidence/treeP/leanchecker.log`）。
- 改为每模块一进程（12 并发）：**319/319 模块 rc 0、日志空**（08:57:59→09:05:19 +08）；`--verbose` 抽查 `SG31Main` 打印 `replaying …` rc 0。根模块 `SingularityLab.lean` 仅 312 条 import、无声明，由下条覆盖。
- `leanchecker --fresh SingularityLab`（把 Init/Std/Lean/Batteries/Mathlib/SingularityLab 闭包中**每一个**常量在空环境里经内核重放）：**rc 0**，日志仅 `replaying SingularityLab with --fresh`；08:58:00→09:38:50 +08，wall 2450 s（user 2407 s），峰值 RSS 约 10 GB（`ps` 抽样）。由此 Mathlib olean 中被闭包用到的声明也经内核重新检查；残余信任仅在 Lean 内核实现本身与 Mathlib/本库**定义**的含义。
- 负控（证明检查器是活的）：`negctl/SG31RNeg.lean` 以 `debug.skipKernelTC` 注入假定理 `SG31RNeg.bad : False := True.intro`；`#print axioms` 报 “does not depend on any axioms”；`leanchecker` 与 `--fresh` 均 rc 1：`(kernel) declaration type mismatch, 'SG31RNeg.bad' has type True but it is expected to have type False`。（首两次尝试分别因结构字面量换行语法、elan 默认 v4.35 sysroot 失败，均保留于 `negctl/attempt*/`。）

## 5. 根定理真实类型、前提与公理闭包（A 类，机器；审查人自写文件，不用包内审计）

`indep/SG31R_RootCheck.lean`（treeP 中 `lake env lean -DautoImplicit=false`，rc 0；首版因元程序 `OfNat MessageData` 推断错误 rc 1，保留为 `attempt1_*`）：

- 13 个通用目标、4 个控制、2 个 P-07+ 目标：每个生产定理以 `example : <C1 具名 Prop> := <定理>` 逐个由内核接受；`SG31MainRoot S ↔ (六项合取)` 为 `Iff.rfl`。
- `#check`：`sg31MainRoot : ∀ {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid ⊤ 𝓘(ℝ,E))] (S : LorentzSpacetimeC2 E X), SG31MainRoot S`——除结构性类型类外**无额外前提**；P-07+ 两根另有且仅有 `[Fact (finrank ℝ E = 4)]`。
- `#print axioms`：19/19 根 ⊆ {propext, Classical.choice, Quot.sound}。
- 全环境扫描：803069 个常量；类型字面为 `P07PlusWitness` 或 `¬ P07PlusWitness` 的常量 **0 个**（与 P-07+ `OPEN_WITH_CONTROLS` 一致）；环境中 12 个非三公理的 `axiom` 全部来自 `Init.Prelude`/`Init.Core`（`sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler`、`lc*` 等内建），均不在任何根的闭包中。
- 依赖分层（`indep/SG31R_DepCheck.lean`，类型+值的传递常量闭包）：`sg31MainRoot` 闭包 55459 常量，触及平滑层 `SingularityLab.Geometry.LorentzSpacetime.*` **0 个**；四个控制经 `Spw`（由既有平滑平面波模型构造）触及平滑层 10–34 个（合同允许“控制只用既有模型 Spw”）；P-07+ 两根触及 C² 层 `LorentzSpacetimeC2.*` **0 个**（不拼接 C²）。
- C1 时序（Git）：`SG31Spec.lean`、`P07PlusSpec.lean` 在 C1 `e622c201`（2026-11-10 18:15 +08）已存在且至 V4 未改；`audit/SG31Expected.lean`、`audit/P07PlusExpected.lean`、`SG31CtlSpec.lean` 在 C1 **不存在**，与全部证明一起首次出现在 `35d801a8`（19:35 +08）；`SG31CtlSpec` 的 dev typecheck 日志时刻 `20261110T105739Z`（18:57 +08，晚于 C1）。见 §7 S3。

## 6. 现有正式验证原样重跑（A 类，机器；treeG = V4 克隆，全新 `.lake/build`）

脚本不改一字（`scripts/sg31_verify.sh` / `scripts/p07plus_verify.sh` 即 V4 blob），串行、项目锁互斥、setsid 脱离会话；外层包装 `review/sg31r/scripts/run_formal.sh`（v2；v1 因本机无 `/usr/bin/time` 在任何 run 目录创建前 rc 127，原样保留于 `review/sg31r/runs/failed_launch1_no_usr_bin_time/`）。

| 运行 | 时间（+08） | 结论 | 步骤 | 结构检查 | 关键行 |
|---|---|---|---|---|---|
| `sg31r_iso_run1`（run id `20261111T003938Z-1546816-sg31r_iso_run1`） | 08:39:38→10:50:10，wall 7832 s | `FINAL VERDICT: PASS (steps + structure)`，包装 rc 0 | 426/426 符合预期（0 意外） | PASS，`failures` 空；`#print axioms` 请求/输出 91/91；闭包模块 320 | `lake_build` 320 模块新建；`module_coverage 319`；0 elab 诊断；审计六行齐（SG-AUDIT 320 模块 / 7862 常量、SG-DEP 9 模块 120 常量、SG-DEP-PRIVATE、SG-REG-INPUT 13 目标 179 binder、SG-AUDIT-LOCAL、SG-ELISIONS）；`IDENTITY VERDICT: PASS`；HEAD == V 首尾；源码运行中不变；全部 import/autoImplicit/generic 负控按预期失败 |
| `p07plusr_iso_run1`（`20261111T025010Z-1770341-p07plusr_iso_run1`） | 10:50:10→12:47:06，wall 7016 s | `FINAL VERDICT: PASS (steps + structure)`，rc 0 | 426/426 | PASS，`failures` 空；20/20；审计源 `audit/SG3107Audit.lean` 可解析 | SG-DEP 2 模块 24 常量；SG-REG-INPUT 2 目标；含 witness 未闭合证书；IDENTITY PASS；HEAD == V |

与提交方有效运行逐文件比对（`review/sg31r/runs/rundiff_*.txt`）：两组各 446 文件、文件集合相同；13 个逐字节相同，431/432 个仅在时间戳/路径/标签/PID 行不同；`audit.log` 去掉起止两行时间戳后与 `sg31_run3`/`p07plus_run2` 完全一致；仅余差异 `RUN_INFO.txt`（标签、run id、PID、分离 HEAD 无分支名、未跟踪集合）与 `sg31r_iso_run1/lake_build.log`（本轮 clean build 320 模块新建，原运行为增量 0 新建）。**可重复性**：本轮两次运行的 320 个 SingularityLab olean SHA256 与原 `sg31_run3`/`p07plus_run2` 记录**逐一相同**，且与 treeP（从 core 包构建）产出的 olean 逐一相同——从包、从 Git V4、提交方增量构建三方产物一致。

结构检查器自述范围为“transcript structure and byte coverage only; not an independent Lean rerun”；本节的 Lean 重跑独立性来自全新隔离树与全新构建，不来自该检查器。

## 7. 数学语义独立复核（B 类，人工；不是机器结论）

逐条读定义后的判断（a/b/c 分类沿用 GAP_LEDGER：S = 本库陈述/流程层面，不是原论文缺陷）：

- 一般结果的数学内容：`DetZeroConj*`（点源 Jacobi 矩阵退化 ⇒ 真实共轭；null 情形减去切向场 `λ(t−a)/(b−a)·γ'` 得非切向共轭场）、`TangentJacobiNoConj`、`GenericTidalIff`、M1/M2 平均条件 + 一点 generic ⇒ 共轭对、预算/曲面数据焦点（`θ = −dκ`、`−dα ≤ Ric`、`1 ≤ (κ−∫α)(t₂−t₁)`）、M3 消费者二择一（共轭点 `b ≤ t₁ + d/(−θ₁)` 或最大仿射域上有界）、M4 与 SG-30 只按矛盾方向组合——陈述与科学块文字一致，形式与标准 Raychaudhuri/Jacobi 论证相符。`IsConjugateAlong` 要求 `D_tJ(a) ≠ 0`（非平凡），`IsSpacetimeGeodesic` 要求参数集开、连通、非空，`IsMaximalSpacetimeGeodesic` 是真正的“不可延拓”，`IsLorentzian` 是真 Lorentz 符号（存在类时向量且其正交补正定），`LengthMaxIn` 为 C 内与全部分段因果竞争者比较固有时——未见把结论藏进定义。
- **S1（轻，表述）**：M1/M2 结论中的 `IsMaximalSpacetimeGeodesic γ univ` 由前提 `IsSpacetimeGeodesic γ univ` 直接推出（`J ⊆ univ` 恒真），不携带额外信息；科学块“γ 为 IsMaximalSpacetimeGeodesic（域 ℝ）”字面正确但不应被读作新结论。
- **S2（中，非空真/合同）**：(a) 合同 §2.6 明文要求的消费者控制实例“`Spw` 类光轴 `gamN` 在 `t₁ = 3π/4` 的实际数据 `θ = −2`”在 `SG31Ctl`/`SG31CtlSpec` 中**不存在**，也未在科学块/DIGEST/TODO 中披露为未做（人工核算该实例数学上成立：`A = sin t·I`，`θ = 2cot t`，`θ(3π/4) = −2`，界 `3π/4 + 1 > π`，共轭点 `π`，但未形式化）。(b) 没有任何机器证明的实例同时满足 M1/M2/M4 全部前提（含 genericity）或消费者的 `C2ReconvergingAt`：四个控制直接在 `Spw` 上验证结论（共轭对 `(0,π)`），唯一的 genericity 控制是**反向**的 `ctlNonGenericK`；`ctlRootsOnSpw` 只是对 ∀S 定理的实例化。故一般定理“非空真”目前只有人工论证（如 `Ric = tr K = 2 ≠ 0 ⇒ K ≠ 0 ⇒ generic`），无机器见证。
- **S3（中，流程/披露）**：科学块“17 项事前登记：13 通用 + 4 控制”与 `SG31CtlSpec.lean` 文档串“Written and type-checked before any SG-31 proof, together with SG31Spec”不被 Git 支持：C1 提交只含 13 通用目标；4 个控制 Prop 与全部证明同一提交进入历史（见 §5）。Git 可验证的事前登记只有 13 个通用目标；README 的“`SG31CtlSpec.lean` 为已披露的 C1 后控制文件”与 `notes/SG31_C1.md` 把它列在“C1（先于任何 SG31 证明）”标题下相互矛盾。
- **S4（已披露，边界）**：消费者以 `IsMaximalSpacetimeGeodesic G D` 为输入；仓库已有 `maxGeo`/`maxGeo_spec`（SG-19 `exists_maximal_spacetimeGeodesic`）可提供最大测地线，但沿最大域构造平行 null 标架与点源 Jacobi 张量以满足 `C2ReconvergingAt` 未做；曲面型数据 `B₀` 与嵌入曲面第二基本形式的识别未做（定义文档串已声明）。
- **S5（P-07+）**：两条结果是冻结 SG-06 `hawking_penrose_halfline` 的直接推论与既有平面波/FLRW 控制的重新打包，状态 `OPEN_WITH_CONTROLS` 恰当；无 witness（§5 扫描 0 个）、无不可能性证明——**不得称证明严格性**，本报告不改此状态。
- 不称完成 C² HP：全局因果/极限曲线、trapped surface 识别、三触发到真实不完备均未做；P-03 仍 OPEN。

## 8. 结论

| 项 | 结论 | 依据 |
|---|---|---|
| 包清单 / receipt / 成员 = D2 blob | PASS | §1 |
| 源树与文档重放（基线绑定 SG30 原包） | PASS | §2 |
| 隔离 clean build（treeP 包树、treeG V4） | PASS | §3、§6 |
| 内核重放（逐模块 319/319、`--fresh` 全闭包、负控） | PASS（单进程全库一次资源性 FAIL 已保留） | §4 |
| 根类型 / 前提 / 公理闭包 / 平滑层分层 / witness 扫描 | PASS | §5 |
| 现有正式验证 `sg31r_iso_run1`、`p07plusr_iso_run1` | PASS（各 426 步，结构 PASS） | §6 |
| 数学语义：一般定理含义 | 与科学块一致 | §7 |
| 数学语义：合同完成度 / 非空真 / C1 时序 | PARTIAL（S2、S3） | §7 |
| P-07+ | OPEN_WITH_CONTROLS（维持） | §5、§7 S5 |
| **SG31-R 总结论** | **PARTIAL** | 上表 |

本结论不修改封存包、不回写提交方 notes/科学块（历史保持原文）；S1–S3 的更正属于下一轮的新文件。

## 9. SG32 建议（仅建议，本轮未开始）

最有依据的 SG32 数学任务：**嵌入式 trapped surface 的 `B₀` 识别桥**，前置一个小的 P0 补件。

- **P0（关闭本报告 S2/S3，机器见证，合同先登记）**：在 `Spw` 上构造显式平行 null 标架与点源 Jacobi 场 `sin t·e_i`，证明 `C2ReconvergingAt Spw 2 gamN univ (3π/4) (−2)` 并据消费者得到 `b = π`（合同 §2.6 原定控制）；证明 `gamT`/`gamN` 上某点 `IsGenericAtC2`（经 `GenericTidalIff`：`tr K = Ric = 2 ≠ 0`），使 M1/M2/M4 前提在实际测地线上同时成立（非空真机器见证）；在新 notes 中如实更正“17 项事前登记”为“13 项事前 + 4 项控制 C1 后登记”。
- **主线**：给定实际 `C²` 时空中嵌入的类空余维 2 曲面（只需沿曲面的局部数据：曲面、类光法场、其第二基本形式 `χ`），沿每条类光法测地线（用已证的 `maxGeo`/`maxGeo_spec` 取最大仿射域）证明横向 Jacobi 场满足 `SurfaceDataFocalNull` 的曲面型初值且 `B₀ = χ`（对称、`tr χ = θ`），从而得到“`(0, d/(−θ)]` 内焦点，或该最大类光法测地线未来仿射不完备”的二择一——即 Penrose/HP 论证中 trapped surface 步骤的真实 `C²` 版本。控制：Minkowski 圆球内向族焦点恰在界 `r` 处（锐性），外向族 `θ > 0` 无焦点（反控）。
- 依据：`SG31Spec` 中 `IsNullFocalForData` 文档串明言 “the identification of `B₀` with its second fundamental form [is] not constructed here”；GAP_LEDGER P-03 未闭清单首项即全局因果/最大测地线/`B₀` 识别；最大测地线存在已在 SG-19 证出（`exists_maximal_spacetimeGeodesic`），使该桥只缺沿最大域的标架/Jacobi 构造与曲面初值识别，规模可控且不依赖具体模型（李老师“模型无关”取向）。
- 不纳入 SG32 主线：全局因果与极限曲线、三触发到不完备、完整 `C²` HP（继续登记为未闭）；P-07+ 保持独立轨道 `OPEN_WITH_CONTROLS`，除非出现可信解析候选。

## 10. 证据与复现

- 仓库内（本轮新增，小体量）：`review/sg31r/`——`package/`（哈希、清单、blob 比对、receipt 复算、提交链、两套重放、词法扫描）、`treeP/`（构建/内核重放/根检查日志与耗时、失败原件）、`indep/`（两份审查人 Lean 文件）、`negctl/`（负控源与日志、olean SHA256）、`runs/`（两次正式运行的精简文件 + 全目录 446 文件 SHA256 清单 `FULL_DIR_SHA256.txt` + 结构报告 + console + 与原运行的逐文件比对 + 失败启动原件）、`scripts/`、`tools/`。
- 完整原始目录（工程外，保留不删）：`/home/disk/lean-work/SingularityLab-SG31R-isolated-20261111/`（`treeG/logs/<tag>/` 全部 446 文件、`evidence/` 全部、`treeP/`、`negctl/`；约 2×8.7 GB 依赖副本与两套构建产物）。
- 复现（在隔离树内）：`scripts/sg31_verify.sh <新标签> 26494db6271701a36db19921475e8275507f5ba9`（treeG，HEAD = V4）；`lake build SingularityLab`、`lake env leanchecker <模块>`、`lake env leanchecker --fresh SingularityLab`、`lake env lean -DautoImplicit=false <indep 文件>`（treeP）；重放：`python3 -I review/sg31r/tools/replay.py <BASE.tar> <patch> <SG30 core 根> <SG31 core 根> <新工作目录> <标签>`。
- 资源：96 核 / 1.5 TB 内存 / 磁盘余量约 1.1 TB；`vm.max_map_count = 65530`；本机无 `/usr/bin/time`。
