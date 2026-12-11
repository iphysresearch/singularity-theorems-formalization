# SG33 报告（2026-11-11；同一实际类光法测地线变分：联合 C¹ 导出与焦点/不完备打包）

<!-- SG33-VERDICT:BEGIN -->
**SG33 提交方结论：3/3 一般目标 + 根 + 6/6 控制闭合（机器 PASS）；独立语义复核 ACCEPT_WITH_MINOR_ISSUES（无 high/medium；处置后复查维持）。SG32 复核 L1（联合 C¹/类光未导出）与 L2（G3/G5 未打包）在同一实际变分 `normalVar` 上闭合。**
- 机器：唯一正式运行 `sg33_run1`（V `57e513161d6aaf9997480ebf04136f86efce5b0f`）`FINAL VERDICT: PASS (steps + structure)`，31/31 步符合预期，结构检查 `failures` 空；含隔离 clean build 329 模块 0 warning、**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0**（40m00s）、既有 324 olean = `sg32_run2` 记录。
- sg32_run2 回执（SG32 最终版本 V2 `080e3844`）经只读核对可信，明确复用、未重跑。
- 数学：同一 SG32 局部类光法测地线变分与最大域构造：G6 同一对象、G7 联合 C¹/各切片类光/Jacobi 数据、G8 与冻结 G5“焦点于 `(0, d/(−θ)]` 或沿 ℓ 正向仿射参数不完备”二择一打包（焦点组合 = 方向 `Σc_au_a` 的实际变分场）。
- 状态不变：P-07+ = `OPEN_WITH_CONTROLS`；P-03 = OPEN；不称全局不完备、未来方向、闭 trapped surface、θ 基无关性或完整 C² HP。P-03 主线下一缺口登记见 `notes/P03_MAINLINE.md`。
<!-- SG33-VERDICT:END -->

## 1. 提交链（branch `singularity-lab`，无 remote）

| 点 | 提交 | 时间（+08） | 内容 |
|---|---|---|---|
| BASE | `7332b6f5831f82a78fb560a11886aa1ad202fb72` | 17:02 | 最终 SG32（N 记录） |
| C1 | `762acd20f631fd1b5da385efab090eb0becf77de` | 21:20:55 | `SG33Spec.lean`（构造 + G6–G8 + 根 + Ctl-6–11，**无证明**）、根 +1 import、`notes/SG33_CONTRACT.md`、`scripts/sg33_run_logged.sh`、dev 日志、notes |
| V | `57e513161d6aaf9997480ebf04136f86efce5b0f` | 21:55 | `SG33Bridge.lean`、`SG33Ctl.lean`、`SG33CtlConsumer.lean`、根 +3 import、`audit/SG33Check.lean`、6 负控、`scripts/sg33_*`、复核记录、dev 日志、notes |
| N | 本记录提交 | — | 正式运行记录、本报告、P-03 主线登记、HANDOFF/PROGRESS/CROSS_PROJECT_LOG 与回读 |

`AGENTS.md` 在本工程不存在，项目指令以 `CLAUDE.md` 为准（已读）。先前未发送的“打包 SG32 交付包供验收”与“continue SG33 after the review; stop before SG34”均经用户同意登记并清空、未提交，不是本轮任务。

## 2. 精确结果（全部在任意实际 `S : LorentzSpacetimeC2 E X`）

同一对象：曲面 `σ`、类光法场 `ℓ`（图 `c = chartAt E (σ u₀)` 分量）、`normalGeo = maxGeo (σ u₀) (ℓ u₀) 0`、`normalDom`（冻结 SG32）。**构造**：`normalVel σ ℓ u₀ w s = trD c (chartAt σ(u₀+sw)) σ(u₀+sw) ℓ(u₀+sw)`；`normalVar S σ ℓ u₀ w s = maxGeo (σ(u₀+sw)) (normalVel … s) 0`；`normalVarDom` 为其最大域。

| 目标 | 定理（`SingularityLab/Geometry/SG33Bridge.lean`） | 内容 |
|---|---|---|
| G6 `NormalVarIdentity` | `normalVarIdentity` | `normalVel … 0 = ℓ u₀`、`normalVar … w 0 = normalGeo`、`normalVarDom … w 0 = normalDom`（字面相等，一切 w，无前提）；任何具 G3 切片数据（`(L,R) ∋ 0` 上实际测地线、起点 `σ(u₀+sw) ∈ c.source`、图 c 初速 `ℓ(u₀+sw)`）的族在 `(L,R)` 上等于 `normalVar` 且变分场相同；曲面前提下冻结 SG32 G3 的**任一见证**（`IsG3Witness`，审计 `Iff.rfl` 绑定冻结体）在 `|s| < δ' ≤ δ` 上与 `normalVar` 重合且变分场在 `(L,R)` 上相同 |
| G7 `NormalVarRegular` | `normalVarRegular` | **闭合 SG32 L1**：`[0,T] ⊆ normalDom` ⇒ 存在 `T < R` 的盒使 `NormalVarBox`：`(L,R) ⊆ normalVarDom s`、切片起于 `σ(u₀+sw) ∈ c.source`、图 c 初速 `ℓ(u₀+sw)`、**各切片在其整个最大域上类光**、**任一 atlas 图中相读数 `(s,t) ↦ phaseRead e (normalVar …) s t` 联合 C¹**、`varField` 为 Jacobi 场且 `J(0) = ∂_wσ`、`D_tJ(0) = ∇_wℓ`、同初值 Jacobi 场唯一 |
| G8 `FocalVariationPackage` | `focalVariationPackage` | **闭合 SG32 L2**：冻结 G5 前提 ⇒ 同一标架（整个 `normalDom`）下：要么 G5 焦点分支全部合取 + `w = Σc_au_a` 满足 `∂_wσ ≠ 0`、`t₁ < R` 的 `NormalVarBox`、`varField (normalVar … w) = Σc_aJ_a` 于 `(L,R)`、`varField(normalVar … w)(t₁) = βγ′(t₁)`；要么沿 ℓ 正向仿射参数不完备且中心切片 = `normalGeo`（直接调用冻结 `trappedNormalDichotomy`） |
| 根 | `sg33MainRoot` | G6 ∧ G7 ∧ G8 |

控制（`Smink`、单位球、d = 2）：`SG33Ctl.lean`（直接计算，**不 import 主证明**，先于主证明编译；审计 12 条独立性为 false）：Ctl-6 `ctlVarSphereIn`（显式族 `σ(sw) + tℓ(sw)`、最大域 `univ`、`t = 1` 所有切片交于 `(1,0,0,0)`、中心切片 = `normalGeo`、`(0,t)` 处图相读数联合 C¹）；Ctl-7 `ctlVarFieldIn`（变分场 `(1−t)∂_wσ`）；Ctl-9 `ctlMismatchVar`（反控：同起点同中心切片的新族 `transVar`，`D_tJ(0) = 0 ≠ ∇_wℓ = −∂_wσ`、变分场恒 `∂_wσ`、s ≠ 0 时 `t = 1` 处与 `normalVar` 不同；另 `transVar_not_tangent`：`t = 1` 处对一切 β 不与 γ′ 共线）；Ctl-10 `ctlEndpointIn`（`d/(−θ) = 1 ∈ normalDom`，w ≠ 0 时变分场与 γ′ 共线 ⇔ `t = 1`）；Ctl-11 `ctlVarSphereOut`（外向 `(1+t)∂_wσ`，t ≥ 0 不共线）。`SG33CtlConsumer.lean`：Ctl-8 `ctlPackageConsumer`（经 G8：焦点 `t₁ = 1`、`1 < R` 的盒、打包变分场 `= Σc_aJ_a` 且在 1 处为 0）与 `sg33Controls`。

## 3. 机器验证（A 类）

唯一正式运行 **`sg33_run1`**：入口 `scripts/sg33_verify.sh sg33_run1 57e51316…`（`setsid` 脱离；启动前等待持续容量：首个等待器 2 h 内 5 分钟 load 未降到 30 以下而超时，重新布置后 02:44 达到 load5 < 30 连续 4 分钟，启动时 load 3.45/96 核、内存约 1.47 TB 可用、磁盘 890 GB；无竞争的本工程 verify/leanchecker；重型步骤在运行内串行），经 `scripts/sg08r_harness.sh` 取项目锁（run id `20261111T184439Z-2709371-sg33_run1`），2026-11-12 02:44:39→03:38:01 +08；console `logs/sg33_run1.console.log`（`verify_rc=0`）；`FINAL_VERDICT.txt` SHA256 `ef6fd4bd2a845407a15d961c7d670a9c503652a841644a5c9183775268f2dfa3`；结构报告 `logs/sg33_run1.integrity.json`（SHA256 `407f888468064ab1025546a6b226dae7f31ed968fd246200f6eb2b0bf0e2e6bf`；31 行、0 failures、21 依赖边、12 独立性行、56 声明、11 条 `#print axioms`、源码校验路径 347 个）。

- 项目侧：HEAD == V 且已跟踪树干净（始末两次）；`c1_unchanged`：C1 是祖先、`SG33Spec.lean` blob C1 = V、`SG33Bridge/Ctl/CtlConsumer.lean` 在 C1 不存在；`lean_scope`：BASE→V 的 `.lean` 变更只有 SG33 新文件与根追加 4 行 import（0 删除）；源码绑定（SHA256 / V blob / 工作文件 blob 一致）；`lean_source_scan` 6 文件 0 发现；原始扫描对 5 个生产文件为空。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG33-isolated-sg33_run1/`（17 GB，保留）；`git clone --no-hardlinks` 于 V、detach、去 remote、起始无 `.lake`；依赖缓存 `cp -a`（9 包 rev = manifest；披露：复用固定依赖缓存，Mathlib olean 不重建）；`lake build --no-build Mathlib` rc 0。
- **clean build**：`lake build SingularityLab` rc 0（02:45:16→02:56:18），`Built SingularityLab` 329 行、`Built Mathlib` 0、warning 0。
- **新进程 elaboration**：`SG33Spec/Bridge/Ctl/CtlConsumer.lean` 各 rc 0、输出为空。
- **绑定检查**（新进程，`audit/SG33Check.lean`）：C1 目标全部 `example` 类型闭合（3 一般 + 根 + 6 控制 + 合取）；根 `Iff.rfl`；`normalVel/normalVar/normalVarDom` 展开为冻结 `trD`/`maxGeo`/`maxDom` 的 `rfl`；`IsG3Witness` 与冻结 `NullNormalVariation` 体 `Iff.rfl`；**冻结 `nullNormalVariation` 的见证与 `normalVar` 重合**（`example`）；`transVar_not_tangent`（`example`）；21 条依赖边全 true（G6→`trD_self`/`vel_eq_trD_deriv`/`maxGeo_spec`；G7→`compact_segment`/`maxGeo_spec`/`vel_eq_trD_deriv`/`gA_vel_chart`/`gA_vel_const`/`JacobiAt.congr`/`covDA_congr`/`IsJacobiAlong.eqOn`；G8→`trappedNormalDichotomy`/`normalVarRegular`/`IsJacobiAlong.sum`；Ctl-8→`focalVariationPackage`/`ctlSphereConsumer`；直接控制→`maxGeo_spec`/`line_geod`）；12 条独立性全 false（直接控制不达 SG33 一般定理；`SG33Ctl` 不 import `SG33Bridge`）；声明表 56 条（Spec 22、其余 34），全部公理 ⊆ {propext, Classical.choice, Quot.sound}，Spec 无 theorem、其余模块无用户 def；11 条 `#print axioms` 请求与输出逐一对应且均为三公理。
- **新进程内核重放**：`lake env leanchecker` 对 4 个 SG33 模块各 rc 0、输出为空。
- **新根 fresh 全闭包内核重放**：`lake env leanchecker --fresh SingularityLab`（隔离树，根含既有 324 模块 + SG33 4 模块，Mathlib 一并从头重放）rc 0、输出为空，02:58:00→03:38:00（40m00s）。
- **olean 同一性**：既有 324 个非根模块 olean 与 `sg32_run2` 记录逐一相同（324/324），新增恰为 4 个 SG33 olean（`SG33Spec` `153145bc…`、`SG33Bridge` `19fb4730…`、`SG33Ctl` `dd14bdc2…`、`SG33CtlConsumer` `5ef95ebd…`）；根因新 import 改变。
- **负控**（核对失败原因、排除基础设施失败，原始输出 `negout_*.txt` 保留）：`SG33NegEarlyFocal`（声称固定方向 `uStd 0` 的变分场在 `t = 1/2` 为 0 → `8:94 unsolved goals ⊢ False`）；`SG33NegMismatch`（声称新族 `transVar` 变分场在 `t = 1` 为 0 → `9:68 unsolved goals`）；`SG33NegEndpoint`（声称 `d/(−θ) < 1` → `7:66 unsolved goals`）；`SG33NegFalseDep`（真边报 true，假边“G7 用到冻结焦点二择一”→ 抛错）；`SG33NegSorryAxiom`（`sorry` → 公理闸报 `[sorryAx]`）；`SG33NegKernel`（`debug.skipKernelTC` 注入 `False := True.intro`：`#print axioms` 显示无公理，`leanchecker` rc 1 `(kernel) declaration type mismatch`）。
- 收尾：隔离树 HEAD == V 且 `git status` 为空；源码运行前后快照相同（`SOURCES UNCHANGED DURING RUN`）。

## 4. 独立语义复核（B 类，人工；不是机器结论）

记录 `review/sg33/SEMANTIC_REVIEW.md`：一次本地只读子代理，**ACCEPT_WITH_MINOR_ISSUES**（无 high/medium；7 low + 1 info），V 前处置后复查维持。处置与披露：

- 1（更正）：合同 L35 称 G7 用 `FamilyProps` 第 4 子句 `vel = trD …`；实际经初相子句（`C (zc s) 0 = σ(u₀+sw)`、图 c 速度）+ `vel_eq_trD_deriv` + `maxGeo_spec`（`slice_eq_normalVar`）识别切片；只有 `VariationProps` 联合 C¹ 子句是 SG32 丢弃而本轮保留的。Bridge 头注释 V 前已改；合同（C1 文件）不改，以此更正。
- 2（披露）：G8 不完备分支附加的“中心切片 = normalGeo、最大域 = normalDom”与 `NormalVarBox` 中“各切片最大”“`normalVar s 0 = σ(u₀+sw)`”是构造恒等式（G6 第 1 条 / `maxGeo_spec`），不是打包实质内容；实质导出是 c.source、图 c 速度、类光、联合 C¹、Jacobi 数据与唯一性、焦点组合 = 实际变分场。
- 3（说明）：SG32 L1 关于 `varField` 为 Mathlib `deriv` 的顾虑只被隐式闭合：`(0,t)` 处在 `chartAt (normalGeo t)` 中联合 C¹ 蕴含 s 方向可微；显式 `HasDerivAt` 推论未做。
- 4（处置）：Spec 文档串称 `transVar`“在 t = 1 不聚焦”超过 Ctl-9 形式内容（只证变分场 ≠ 0）；V 前新增 `transVar_not_tangent`（对一切 β 不与 γ′(1) 共线）+ 审计 `example`；Spec 为 C1 文件不改。
- 5（更正）：合同 L52 “打包变分场在 t = 1/2 为 0”的负控实际用固定方向 `w = uStd 0` 的 `normalVar`，不是 G8 输出的打包方向；负控头注释 V 前已改。
- 6（披露）：负控 FalseDep/SorryAxiom 检查的是审计逻辑的拷贝（方法有效性），不是 `#sg33_bind` 本身。
- 7（限制）：无“邻域前提对类光导出必要”的反控（如 `planeP/ellP` 切片 s 速度 `(1,0,sw₀,1)`、η = s²w₀² > 0）；Ctl-6 的 C¹ 只在 s = 0、单一图直接检查。
- 负控只表明该证明尝试失败；陈述为假的反驳来自 Ctl-9/10/11（同 SG32 L5）。

## 5. 失败与开发证据（全部保留）

- `logs/sg33_dev/`：`spec_dev1`（缺 `(E := E)`，rc 1）→ `spec_dev2`；`ctl_dev1`（ℕ/ℝ 推断与 simp 无进展，rc 1）→ `ctl_dev2`；`bridge_dev1`（两处集合成员目标未闭，rc 1）→ `bridge_dev2`；复核处置后 `ctl_dev3`、`bridge_dev3`、`consumer_dev2`、`check_dev2`、`neg2_*`、`leanchecker_dev2_*`；初版 `consumer_dev1`、`check_dev1`、`neg_*`、`negkernel_dev_*`、`leanchecker_dev_*`、`olean_dev{1,2,3}`、`scan_dev1`、`rawscan_dev1`。
- 正式运行：本轮唯一一次 `sg33_run1` 即 PASS，无失败正式运行；首个容量等待器超时（只是等待，未启动任何运行）。

## 6. 精确范围与未闭项

- 已证：同一实际类光法测地线变分的同一对象识别（G6）、联合 C¹/类光/Jacobi 数据导出（G7，闭 L1）、与冻结 G5 二择一的打包（G8，闭 L2），附 Minkowski 球正控/反控/端点控制。
- 未做（未闭）：关于整个曲面参数 u（不只沿直线）的联合正则；显式 `HasDerivAt` 推论；邻域前提必要性反控；时间定向/“未来”表述；闭 trapped surface（紧嵌入子流形）；θ 与基无关性；全局因果、极限曲线、三触发到实际不完备、完整 C² HP（**P-03 OPEN**）；P-07+ 保持 **OPEN_WITH_CONTROLS**。
- P-03 主线下一缺口登记：`notes/P03_MAINLINE.md`（Q1–Q5、明确假设、非空控制、文献对照）；下一有界任务 SG34 = Q1（合同 `notes/SG34_CONTRACT.md`）。
- 本轮未打包、未上传、未 push。

## 7. 复现

- 正式运行（新 tag，HEAD 须为被验提交）：`scripts/sg33_verify.sh <新标签> <40hex>`（新建 `/home/disk/lean-work/SingularityLab-SG33-isolated-<新标签>/`，约 55 分钟，其中 `--fresh` 约 40 分钟、约 17 GB）。
- 单项：`lake env lean -DautoImplicit=false audit/SG33Check.lean`；`lake env leanchecker SingularityLab.Geometry.SG33Bridge`；结构检查 `python3 -I scripts/sg33_integrity.py . logs/<tag> --report <新路径>`。

## 8. 补充披露（N 提交之后发现；2026-11-12 03:43 +08）

- **主机异常**：主机 `/dev/null` 已不是字符设备，而是普通文件（`stat`：birth `2026-11-11 23:38:11.54 +08`，`/dev` 目录 ctime 同一时刻；内容为其他 shell 初始化写入的一行 `unalias` 报错）。发生时刻早于 `sg33_run1`（02:44–03:38），且本会话在 23:38 只有只读的容量等待器在运行，不是本会话造成。恢复需要 `rm /dev/null && mknod -m 666 /dev/null c 1 3`，属全局主机改动，本会话未做，已请用户决定。
- **对 `sg33_run1` 的影响评估**：运行中各处只把 `/dev/null` 当写入目标（`2>/dev/null` 在非 noclobber 外壳中写入该普通文件，无害）；运行 stdin 为该文件，但没有步骤读 stdin。全部 31 步按预期，既有 324 个 olean 与 `sg32_run2` 记录**逐字节相同**，`leanchecker` 逐模块与 `--fresh` 全闭包均 rc 0、输出为空——构建与内核重放结果未受影响。因此本结论维持，未重跑；SG34 的正式运行会在新隔离树中重建并 `--fresh` 重放含 SG33 模块的新根，届时再次覆盖。若用户要求，可在 `/dev/null` 恢复后用新 tag 定向重跑 `sg33_run1` 的同一步骤集。
- 受影响的开发记录：`logs/sg34_dev/spec_dev1.*` 的日志头因 noclobber 拒绝 `2>/dev/null` 而缺 `git HEAD`/`lean-toolchain`（命令本身 rc 0、0 输出，原文件保留）；新 `scripts/sg34_run_logged.sh` 改为 `2>&1` 捕获（文件第 2 行注明），`spec_dev2.*` 头部完整。
