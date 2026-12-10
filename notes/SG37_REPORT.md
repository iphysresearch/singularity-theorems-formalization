# SG37 报告（2026-11-13；P-03 主线 general Q2：一般曲时空中实际弦的一致二阶逐点类时判据，有界）

<!-- SG37-VERDICT:BEGIN -->
**SG37 提交方结论（P-03 主线 general Q2，有界）：一般 C² 时空中实际弦的一致二阶逐点未来类时判据（G26，适用于基弦 null 情形）+ SG36 原 G18 去前提（G22）+ 同一实际弯曲平面波中的正/反/曲率决定性控制（机器验证见 §4）；基弦非 null 的一般图卡情形仍 OPEN。**
- 机器：**唯一正式运行 `sg37_run1`（V `905fdf3a`）`FINAL VERDICT: PASS (steps + structure)`**（34/34 步；隔离 clean build 353 模块 0 warning；绑定检查 44 依赖边/124 独立性/2 登记辅助定义/22 条 `#print axioms` 全为三公理；6 个新模块逐模块 leanchecker；**新根 `leanchecker --fresh SingularityLab` 全闭包 rc 0（39m58s）**；olean 346/346 不变 + 6 新；6 负控按因失败）。
- 数学：(a) G22：SG36 C1 **原**目标 `ChordTimelikeOfDensity` 在一切实际 C² 时空成立，不再需要移动优先图卡时间配对连续性前提（不对该连续性本身声称）；(b) G23：联合 C² + 紧致 ⇒ 关于曲线参数一致的二阶符号（抽象，经 G24/G25 绑定实际弦）；(c) G26：基弦 null + 一阶 0 + 二阶严格负 + 起点配对负（相对 `timeField`）⇒ `∃δ, IsChordSurfaceConnection`；(d) `Spw`（`q≡2`，`Ric=2`）同对象见证与消费者（经 G26）；散焦 `q≡−2` 同一坐标弦在 `t=0` 处 `(3/4)s²>0`：曲率符号翻转结局；N1–N5b 反控。
- 状态不变：P-03 = OPEN（基弦非 null 情形、可行修正曲线一般判据、Q3–Q5、完整 C² HP 未做）；P-07+ = `OPEN_WITH_CONTROLS`；不称弱化或创新。
<!-- SG37-VERDICT:END -->

## 1. 提交链（C1 先于证明；直接控制先于一般证明）

| 点 | 提交 | 内容 |
|---|---|---|
| BASE | `91254169` | SG36 N readback（`sg36_run4` PASS） |
| C1 | `7ba0eccb` | `SG37Spec.lean`（构造 `chordDensity`/`chordTimePair`、目标 G23–G26、根、`Spw` 控制与反控 Prop；**无证明**）+ `notes/SG37_CONTRACT.md` |
| Ctl | `8f127fbc` | `SG37Ctl.lean` 直接弯曲控制与 N1–N5b（不 import 任何 SG37 证明模块） |
| 证明 | `6658fc59` | `SG37Main.lean`（G22–G26、根）、`SG37CtlConsumer.lean`（经 G26 的消费者；经 G23 的 N4 推论） |
| WIP 交接 | `6ef05969` | HANDOFF/PROGRESS/CROSS_PROJECT_LOG |
| V | `99e03c3b` | 审计 `audit/SG37Check.lean`、5 个编译失败负控、`scripts/sg37_*` |
| C1b | `31f68f7a` | `SG37SpecB.lean`：复核 M2 后登记曲率决定性控制 `PWDefocusFlip`（**先于其证明**） |
| V2 | `905fdf3a` | `SG37CtlB.lean` 证明 + 复核处置（docstring/合同勘误、负控重标、消费者反依赖）+ 审计/脚本更新 |
| N | 本记录提交 | 运行记录、报告、GAP_LEDGER、P03_MAINLINE、HANDOFF/PROGRESS/CROSS_PROJECT_LOG 与回读 |

## 2. 精确结果

| 目标 | 定理 | 内容 |
|---|---|---|
| G22 | `SG37Main.chordTimelikeOfDensity` | SG36 C1 **原**陈述 `ChordTimelikeOfDensity S`：`C1CurveAt` + 逐点类时 + 起点未来 ⇒ `IsFutureTimelikeC1On`；**去掉** SG36 C1b′ 的移动优先图卡配对连续性前提（局部：该点优先图卡 `e` 中以 `e` 自身 `timeField` 的配对连续且非零 ⇒ 符号局部恒定；`isFutureVecC2_iff_chart`；G17 连通性）。不对移动图卡配对本身的连续性作任何声称 |
| 辅助 | `SG37Main.future_locally_const` | 未来性质在 `[0,b]` 上局部恒定 |
| G23 | `SG37Main.uniformSecondOrderSign` | 抽象：`(0,t)` 处联合 `C²` + `F(0,t)=0`、`∂ₛF(0,t)=0`、`∂ₛ²F(0,t)<0`（`t∈[0,b]`）⇒ 一个对所有 `t` 一致的 `δ`（`{p | C² at p}` 开 + `Q=∂ₛ²F` 在其上连续 + 冻结 `SG35Chart.exists_box` 紧致盒 + 两次中值定理） |
| G24 | `SG37Main.chordDensityBinding` | 实际弦切片优先图卡速度范数 = 固定图卡 `chordDensity`；密度负时实际 `IsFutureVecC2`（相对 `timeField`）⇔ `chordTimePair < 0` |
| G25 | `SG37Main.chordDensityC2` | 由 `C²` 图卡度规与 `IsNullNormalSurfaceAt` 的 `C²` 曲面读数推出 `(s,t) ↦ chordDensity` 在 `(0,t)` 联合 `C²` |
| G26 | `SG37Main.chordUniformCriterion` | `0<b`、`IsNullNormalSurfaceAt`、`γ(b)∈c.source`、基弦在 `c.target`、基弦 null、一阶 0、二阶严格负、起点基配对负 ⇒ `∃δ, IsChordSurfaceConnection`；移动起点在 source、切片读数在 target、起点未来均对小 `s` 推出 |
| 根 | `SG37Main.sg37MainRoot` | G22 ∧ G23 ∧ G24 ∧ G25 ∧ G26 |
| 消费者 | `SG37CtlConsumer.pwChordViaCriterion` | `Spw`、`b=2`：G26 前提（基弦 null、一阶 0、二阶 `−2(1/4+(1−t/2)²)`、起点配对 `−1/2`）成立，经 G26 得 `∃δ` 连接 |
| N4 推论 | `SG37CtlConsumer.nuF_not_jointC2` | 由 G23 + `noUniformRemainder`：`nuF` 在 `(0,0)` 非联合 `C²`（G23 的联合正则前提承重） |
| C1b 控制 | `SG37CtlB.pwDefocusFlip` | 散焦平面波 `SpwNeg`（`q≡−2`，`Ric(γ′,γ′)=−2`）、同一 `σ`、`ℓ=(1,p²+q²,−p,−q)`、同一 `γ`、同一坐标弦：密度 `s²(1/4−1/2+(1−t/2)²)`，`t=0` 处 `(3/4)s²>0`，非逐点类时，G26 二阶前提在 `t=0` 为 `3/2>0`（`Spw` 中 `t=0` 为 `−(5/4)s²`）：曲率符号翻转结局 |

## 3. 控制（同一实际弯曲对象 `SG23Spec.Spw`，`q≡2` 平面波）

`g = −H du² − 2du dv + dx² + dy²`，`H = x²+y²`，`τ = ∂_u + ½(1−H)∂_v`；曲面 `σ(p,q)=(0,−(p²+q²)/2,p,q)`、`ℓ=(1,0,−p,−q)`；`γ(t)=(t,0,0,0)`。

- Ctl-A `pwSurfaceData`：`IsNullNormalSurfaceAt`、正交归一切基、`χ=−1`、`θ=−2`、`normalDom=univ`、`γ(t)=(t,0,0,0)`（冻结 `maxGeo_spec` 唯一性 + `gamN_geo_pw`）、`R(e_x,γ′)γ′=e_x`、`Ric(γ′,γ′)=2`。
- Ctl-B `pwChordClosedForm`：弦 `(t, −(s²/2)(1−t/b), s(1−t/b), 0)`；密度 `s²(1/b²−1/b−(1−t/b)²)`（`−s²(1−t/b)²` 为曲率项）；配对 `−s²/(2b) − (1+s²(1−t/b)²)/2`。
- Ctl-C `pwChordWitness`：`b=2`，对每个 `δ>0` 均为 `IsChordSurfaceConnection`（一切 `s≠0`）；Ctl-D `pwChordEnergy`：能量 `−(7/12)s²`。
- 反控：N1 `pwZeroParamNull`（`s=0` 即 `γ`，密度恒 0）；N2 `pwReversedPast`（反向弦逐点类时但处处过去指向）；N3 `pwNegEnergySpacelike`（`b=4/5`：能量 `−s²/120`，`t=b` 处密度 `5s²/16>0`，G26 二阶前提在 `t=b` 为 `5/8>0`）；N3b `pwFocalBoundary`（C1 名为误称：平直端点系数阈值 `b=1/|χ|=1`，非聚焦点；`t=b` 处密度恒 0、二阶 0）；Ctl-E `pwDefocusFlip`（C1b：散焦 `q≡−2`、同一坐标弦，`t=0` 处 `(3/4)s²>0`，曲率翻转结局）；N4 `noUniformRemainder`（抽象函数，非曲线）；N5 `pwEndpointFree`（错过 `γ(2)`）；N5b `pwBrokenSplice`（拼接 `γ`，`(1,2)` 上 null）。编译失败负控：`s=0` 弦类时（`12:74` unsolved goals）、去图卡 source 前提的起点等式（`14:52` unsolved goals；**谓词/证明层**，非具体反例）、假依赖边、`sorryAx`、`skipKernelTC` 内核注入。

## 4. 机器验证（A 类）

唯一正式运行 `sg37_run1`（run_id `20261113T000859Z-043559-sg37_run1`，08:08:59 → 09:03:07 +08；`setsid` 脱离、worktree 内运行、运行期间不提交）：

- 项目侧：HEAD == V 且已跟踪树干净（始末两次）；`c1_unchanged`（C1 `7ba0eccb` → Ctl `8f127fbc` → C1b `31f68f7a` → V 祖先链；`SG37Spec.lean` blob C1 = V，`SG37SpecB.lean` blob C1b = V；证明文件在 C1 不存在；一般证明在 Ctl 不存在；`SG37CtlB.lean` 在 C1b 不存在）；`lean_scope`（BASE `91254169` → V 只新增 SG37 Lean 文件、审计、负控与根追加 import）；源码绑定；`lean_source_scan` 8 文件 0 发现；原始扫描 CLEAN。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG37-isolated-sg37_run1/`；`git clone --no-hardlinks` 于 V、detach、去 remote、起始无 `.lake`；依赖缓存 `cp -a`（包 rev = manifest：PASS；Mathlib olean 不重建）。
- **clean build**：`lake build SingularityLab` rc 0（08:09:37 → 08:20:41），`Built SingularityLab` 353 行、`Built Mathlib` 0、warning 0；6 个 SG37 模块单独 elaboration 输出为空。
- **绑定检查** `audit/SG37Check.lean`：`SG37-BIND PASS`；44 条依赖边全真（含 `chordUniformCriterion → uniformSecondOrderSign/chordDensityC2/chordDensityBinding/chordTimelikeOfDensity/exists_box/timeField_cont`、`chordTimelikeOfDensity → future_locally_const/futureSignPersists`、`future_locally_const → isFutureVecC2_iff_chart/deriv_chart/pos_of_perp_timelike`、`pwChordViaCriterion → chordUniformCriterion`、`nuF_not_jointC2 → uniformSecondOrderSign`）；124 行独立性全假（13 个直接控制 × 9 个一般定理；消费者不到达直接见证引理；`SG37Ctl`/`SG37CtlB` 不 import 一般证明模块）；声明表 225（spec 52 / 其他 173），非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 2；22 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **内核**：6 个新模块逐模块 `leanchecker` rc 0、输出为空；**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0、输出为空（08:23:08 → 09:03:06，39m58s）**。
- **olean 同一性**：`OLEAN-IDENTITY PASS unchanged=346/346 new=6`（对照 `logs/sg36_run4/oleans.sha256`）。
- **负控**（须带指定诊断且非基础设施失败）：`SG37NegNullChord.lean:12:74` unsolved goals（`s=0` 弦为 `γ`，N1 的 tactic 层重复）、`SG37NegChartDomain.lean:14:52` unsolved goals（tactic 层 smoke test，非反例）、`SG37-NEGDEP false edge not reached`（真边先被确认）、`SG37-NEGAX nonstandard axiom: [sorryAx]`、`skipKernelTC` 注入的 `SG37Neg.bad`：`#print axioms` 显示无公理而 `leanchecker` 报 `(kernel) declaration type mismatch`。
- 结论文件：`logs/sg37_run1/FINAL_VERDICT.txt` SHA256 `fe5441047fcefad21ed12e786a4be09df902a063aef6c1e0f16f4d6fdabeac08`；`logs/sg37_run1.integrity.json` SHA256 `b2aef46938f6501e65136b0b4861ba7e734fe09fc6a5f29eb977a245ce8811e1`（PASS，failures 空，34 行，370 源码路径）。

## 5. 独立语义复核（B 类）

`review/sg37/SEMANTIC_REVIEW.md` = **ACCEPT_WITH_MINOR_ISSUES**（无 soundness 问题；3 medium、7 low、2 info；被审 V `99e03c3b`）。处置：
- **M1**：“focal boundary”命名错误——`Spw` 中真实聚焦点 `t=π/4`（手算，未形式化）；C1 名冻结，合同 §7 勘误，`SG37Ctl` 文件头改正；判据在 `b∈(π/4,1]` 不锐（登记）。
- **M2**：原控制中曲率不决定 G26 结局——**C1b 新增并证明** `pwDefocusFlip`（散焦 `q≡−2`，同一坐标弦，`t=0` 处 `(3/4)s²>0` vs `Spw` 的 `−(5/4)s²`）。
- **M3**：G26 适用范围（null 基弦 ⇐ `γ` 为 atlas 图卡直线；atlas 依赖；未用测地/null 法向结构；未要求 `b∈normalDom`）写入定理 docstring、合同与本报告。
- L1/L2 负控重标（pin 不变，dev 复核）；L3 审计新增 3 条反依赖；L7 措辞；I1 关于 SG36 措辞的勘误注记（不改冻结文件）；L4–L6、I2 登记。

## 6. 剩余缺口（P-03 仍 OPEN）

- **基弦非 null 情形**：G26 要求 `s=0` 的图卡直弦为 null（`γ` 在 atlas 图卡 `chartAt E (σ u₀)` 中为直线是充分条件；依赖 atlas 选择，否则 G26 空真）。G26 的证明不使用 `γ` 为测地线、`ℓ` 为 null 法向，也不要求 `b∈normalDom`。一般图卡中 `γ` 非图卡直线时无判据——OPEN。
- `Spw` 中 `σ` 沿 `γ` 的真实聚焦点为 `t=π/4`（手算，未形式化）；弦判据在 `b∈(π/4,1]` 不锐（C1 名 `PWFocalBoundary` 为误称）。
- 曲率：`Spw` 族中起决定作用的系数在 `t=b`（与曲率无关）；曲率决定结局的只有 C1b 负向翻转控制 `pwDefocusFlip`；该族中正向翻转不可能（未形式化）。
- 控制密度均为精确 `s²K(t)`：G23 的一致余项部分未在实际曲线上被非平凡考验；N4 为抽象函数且混合两种失败模式。
- 移动优先图卡时间配对本身的连续性：未证、不需要、不声称不可证（G22 已绕过）。
- 具体多图卡图卡域反例、跨图卡切换的具体控制：未做（单图卡对象 `Spw`/`SpwNeg` 中图卡域与图卡切换不会出现；仅 tactic 层负控）。
- 可行修正曲线（非弦）的一般判据、Q3（全局因果）、Q4（紧性）、Q5（Cauchy 面矛盾）、完整 C² HP、内向 pre-focal 锐性：OPEN。
- P-07+ = `OPEN_WITH_CONTROLS`；不声称弱化/创新。

## 7. 环境与边界

Lean v4.33.1、Mathlib `0df444a`；worktree `.lake` 非共享；验证互斥锁在 worktree 内；未 push/上传/删除/改依赖/改他工程；未用 exp 映射（未假设 exp `C²`）。
