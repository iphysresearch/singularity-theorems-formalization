# SG37 合同与 C1 登记（2026-11-13；P-03 主线 general Q2，有界；先于任何 SG37 证明）

## 0. 范围与起点

- 起点：SG36 N `d23b4e81` / readback `9125416974c58fce3b3e26ec3e0537a4360f942c`（`sg36_run4` PASS，独立复核 ACCEPT_WITH_MINOR_ISSUES）。分支 `worktree-sg35-q2a`（worktree `.claude/worktrees/sg35-q2a`）；主检出 `singularity-lab` 仍 `282fac33`，不 merge/push/upload。
- 依据：用户 2026-11-13 SG37 任务书（一般曲时空 Q2 最小续轮）+ `notes/NEXT_ROUND_ROUTE.md` §5 第 1 条（原文保留，不改）。不跳 Q3。
- SG36 范围不变：只得有范围的常密度纵向修正不可能性（`surfaceStartObstruction_impossibility` 等）与 Minkowski 弦见证；**不**说所有纵向修正不可行、**不**说 Q2b 闭合。SG36 的 C1b′（`9ae4964d`）晚于证明冻结的程序偏差保留原样，不重写历史。
- 资源（开工核查，2026-11-13 06:56 +08）：96 核、内存 1.5 TiB（可用 ~1.47 TiB）、负载 ~3.3；`/home/disk` 94%、可用 463 GiB；同机他工程（GravityGrail GG41 打包）进程在跑，未触碰。本轮先做轻量合同与证明；正式重型验证前再核空间预算（每次隔离副本约数 GiB 级，见 §5）。

## 1. 本轮目标（一般曲时空，同一实际对象）

同一实际 `C²` 时空 `S`、同一曲面 `σ`/null 法向 `ℓ`（`IsNullNormalSurfaceAt`）/方向 `w`/最大 null 法测地线 `γ = normalGeo`/固定末端 `γ(b)`、同一 SG36 弦 `chordRead/chordPoint/chordSlice`（图卡 `c = chartAt E (σ u₀)`）：

- **G22**（SG36 C1 原目标，陈述不改）`SG36Spec.ChordTimelikeOfDensity S`：`C1CurveAt` + 逐点类时 + 起点未来 ⇒ `IsFutureTimelikeC1On`，**不带** SG36 C1b′ 的“移动优先图卡时间配对连续性”前提。路线：每点用该点优先图卡 `e` 的固定图卡配对（`timeField_cont`、`C²` 度规、`C¹` 图卡导数连续）得局部符号恒定 + `isFutureVecC2_iff_chart`（冻结 `timeField_compat` 推论）+ G17 连通性。对“移动图卡配对本身是否连续”不作任何声称（图卡切换处可能跳变；不需要它）。
- **G23** `UniformSecondOrderSign`（抽象分析引理，**必须**经 G24–G26 绑定实际曲线）：`(s,t) ↦ F` 在每个 `(0,t)` 联合 `C²`，且 `F(0,t)=0`、`∂ₛF(0,t)=0`、`∂ₛ²F(0,t)<0` 对每个 `t∈[0,b]` ⇒ 存在**一个** `δ`，对所有 `0<|s|<δ`、**所有** `t∈[0,b]` 有 `F<0`。一致性来自联合正则 + `{0}×[0,b]` 紧致（冻结 `SG35Chart.exists_box`），不是逐点参数极限。
- **G24** `ChordDensityBinding`：弦读数在图卡 target 内时，实际弦切片的优先图卡速度范数 = 固定图卡 `chordDensity`；密度为负时，实际 `IsFutureVecC2`（相对 `timeField`）⇔ 固定图卡配对 `chordTimePair < 0`。
- **G25** `ChordDensityC2`：由 `C²` 图卡度规与 `IsNullNormalSurfaceAt` 的 `C²` 曲面读数推出 `(s,t) ↦ chordDensity` 在 `(0,t)` 联合 `C²`（只需基弦点在 target）。
- **G26** `ChordUniformCriterion`（主判据）：`0<b`、`IsNullNormalSurfaceAt`、`γ(b) ∈ c.source`、基弦 `chordRead 0 t ∈ c.target`（`t∈[0,b]`）、基弦 null（`chordDensity 0 t = 0`）、一阶为零、二阶严格负（每个 `t∈[0,b]`）、起点基配对 `chordTimePair 0 0 < 0` ⇒ `∃δ, IsChordSurfaceConnection`（SG36 冻结谓词：起点 `σ(u₀+sw)`、末端 `γ(b)`、连续、`C¹`、逐点类时、未来、负能量，对一切 `0<|s|<δ`）。
  - **显式/推出的条件**：端点（起点在 σ、末端 `γ(b)`）——由图卡 source 条件推出；拼接——弦为单段，无拼接；图卡源/目标——`γ(b)∈c.source`、基弦在 `c.target` 为前提，移动起点 `σ(u₀+sw)∈c.source` 与所有切片读数在 `c.target` 对小 `s` **推出**（`IsNullNormalSurfaceAt` 的最终包含 + 紧致盒）；联合正则——G25 推出；切向量非零——由逐点类时推出（`vel ≠ 0`）。
  - **不得**把逐点类时或其等价结论包装成假设：G26 的前提只在 `s = 0` 处（值、一阶、二阶）与起点 `t=0` 处给出；`s ≠ 0` 的逐点类时、未来与一致 `δ` 全部推出。
  - **局限（如实）**：“基弦 null”前提要求 `s=0` 弦（`σ(u₀)` 到 `γ(b)` 的图卡直线）为 null，即 `γ` 在该图卡中为直线（Minkowski、Brinkmann 平面波轴线等）。一般图卡中 `γ` 非图卡直线时，本判据不适用——该情形 **OPEN**（不在本轮）。备注（未形式化）：基弦 = `γ` 时一阶为零 ⇔ 常向量 `∂_wσ` 沿 `γ` 与 `γ′` 正交；二阶系数含 `χ` 项与曲率项。
- 根：`SG37MainRoot S := G22 ∧ G23 ∧ G24 ∧ G25 ∧ G26`。

## 2. 控制（同一实际弯曲对象 `SG23Spec.Spw`，`q ≡ 2` 平面波；直接控制先于一般证明）

Brinkmann 坐标 `(u,v,x,y)`，`g = −H du² − 2du dv + dx² + dy²`，`H = x²+y²`。曲面 `σ(p,q) = (0, −(p²+q²)/2, p, q)`，null 法向 `ℓ(p,q) = (1,0,−p,−q)`；`γ(t) = (t,0,0,0)`。弦密度 `s²(1/b² − 1/b − (1−t/b)²)`，最后一项是平面波曲率（聚焦）贡献——非 Minkowski、非常数曲率不可约去。

- Ctl-A `PWSurfaceData`：`IsNullNormalSurfaceAt`、正交归一切基、`χ = −1`、`θ = −2`、`normalDom = univ`、`γ(t) = (t,0,0,0)`、`R(e_x,γ′)γ′ = e_x`、`Ric(γ′,γ′) = 2`（非零曲率，同一 γ）。
- Ctl-B `PWChordClosedForm`：`chordRead`、`chordDensity`、`chordTimePair` 闭式（`b>0`）。
- Ctl-C `PWChordWitness`（直接，`b=2`）：对每个 `δ>0`，`IsChordSurfaceConnection Spw sigPW ellPW 0 (uStd 0) 2 δ`（同对象：起点 `σ(s)`、末端 `γ(2)`、`C¹`、逐点类时、相对 `timeField` 未来、负能量）。Ctl-D `PWChordEnergy`：能量 `−(7/12)s²`。
- 消费者 `PWChordViaCriterion`：核 G26 全部前提（基弦 null、一阶 0、二阶 `−2(1/4+(1−t/2)²)`、起点配对 `−1/2`），**经 G26** 得 `∃δ, IsChordSurfaceConnection`；审计须证实依赖边 `→ chordUniformCriterion`。

## 3. 针对性反控（区分类型）

| id | Prop | 类型 | 内容 |
|---|---|---|---|
| N1 | `PWZeroParamNull` | 具体反例（同对象） | `s=0` 弦即 `γ`，密度恒 0，非逐点类时 |
| N2 | `PWReversedPast` | 具体反例（同对象） | 反向弦逐点类时但处处相对 `timeField` 过去指向，非 `IsFutureTimelikeC1On` |
| N3 | `PWNegEnergySpacelike` | 具体反例（同对象） | `b=4/5`：能量 `−s²/120<0`，但 `t=b` 处严格类空；G26 二阶前提在 `t=b` 为正 |
| N3b | `PWFocalBoundary` | 具体边界（同对象） | `b=1`：`t=b` 处密度恒 0，二阶系数 0（判据锐于端点） |
| N4 | `NoUniformRemainder` | **抽象分析反例（非曲线）** | 每个 `t` 的 G23 逐点前提成立，但无一致 `δ`（联合正则缺失）；消费者另由 G23 推出其在 `(0,0)` 非联合 `C²` |
| N5 | `PWEndpointFree` | 具体反例（同对象） | 从 `σ(s)` 出发的未来类时曲线很容易，但错过固定末端 `γ(2)` |
| N5b | `PWBrokenSplice` | 具体反例（同对象） | 弦到 `γ(1)` 再沿 `γ` 拼接：端点对、连续，但 `(1,2)` 上 null |
| 图卡域 | `review/sg37/negctl` 编译失败控制 | **谓词/证明层失败（非具体反例）** | 去掉图卡包含前提后 `chordPoint s 0 = σ(u₀+sw)` 不可证（单图卡对象中图卡域无法失效；具体多图卡反例本轮不做，登记） |

另按 SG36 惯例保留基础设施负控：假依赖边、`sorryAx`、`skipKernelTC` 内核注入。

## 4. 规则

- C1 提交后不改 `SG37Spec.lean`；若发现目标原样不可证，先登记 C1b（新文件）再证明，不事后冻结冒充预登记。
- 三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控注入除外）；不改冻结文件（根只追加 import）。
- 顺序：C1 → 直接控制（`SG37Ctl.lean`，不 import 任何 SG37 证明模块）→ 一般证明（`SG37Main.lean`）→ 消费者（`SG37CtlConsumer.lean`）→ 绑定/依赖/公理审计（`audit/SG37Check.lean`）+ 负控 → V → 一次独立只读语义复核与处置 → 唯一正式运行（`sg37_run1`，`setsid`，运行中不改 HEAD）→ N/readback。

## 6. C1b 登记（2026-11-13 08:0x +08；独立复核之后、其证明之前；`SingularityLab/Geometry/SG37SpecB.lean`）

- 起因：独立只读复核（`review/sg37/SEMANTIC_REVIEW.md`，ACCEPT_WITH_MINOR_ISSUES）M2：`Spw` 控制中曲率进入密度（`−s²(1−t/b)²`），但**从不决定** G26 的结局——起决定作用的二阶系数在 `t=b`（轴上 `H=0`），与平直情形相同；`b=2` 见证在平直情形同样成立。C1 §2 的“曲率不可约去”只对密度值成立，对 G26 判定不成立（如实更正）。
- 新增控制 Ctl-E `PWDefocusFlip`（只登记、未证）：实际 `C²` 散焦平面波 `SpwNeg = (PlaneWave.spacetime (fun _ => −2)).toC2`（`Ric(γ′,γ′) = −2 < 0`，NEC 不成立；作为控制对象，不作物理声称），**同一**曲面 `sigPW`、null 法向 `ellNeg(p,q) = (1, p²+q², −p, −q)`、同一 `γ(t)=(t,0,0,0)`、**同一坐标弦**（与 `Spw` 的 `b=2` 弦读数逐点相等）；密度 `s²(1/4 − 1/2 + (1−t/2)²)`，`t=0` 处 `(3/4)s² > 0`（`Spw` 中为 `−(5/4)s²`）：对 `s≠0` 切片非逐点类时，G26 二阶前提在 `t=0` 为正。即曲率符号翻转 G26 结局（具体反例，同一坐标弦）。
- 规则：C1b 提交后不改 `SG37SpecB.lean`；证明放 `SG37CtlB.lean`（直接控制，不 import 任何 SG37 一般证明模块）；审计、脚本、计数随之更新后再正式运行。

## 7. 复核处置与勘误（2026-11-13 08:1x +08；`review/sg37/SEMANTIC_REVIEW.md`，ACCEPT_WITH_MINOR_ISSUES）

- **勘误 M1**：N3b `PWFocalBoundary`（C1 名，冻结不改）是平直端点系数阈值 `b = 1/|χ| = 1`，**不是**聚焦点。`Spw` 中 `σ` 沿 `γ` 的真实聚焦点为 `t = π/4`（`x″ = −x`，`x(t) = p(cos t − sin t)`；手算，未形式化）。N3（`b = 4/5`）与 N3b（`b = 1`）都在真实聚焦点之后：弦判据在 `b ∈ (π/4, 1]` 不锐（标准聚焦理论提示存在其他类时连接——文献线索，本库未证）。
- **更正 M2**：§2 “曲率不可约去”只对密度值成立；在 `Spw` 族中曲率不决定 G26 结局（`t=b` 系数与曲率无关且为最大值）。已由 §6 C1b 控制 `PWDefocusFlip` 给出曲率决定（负向翻转）的具体控制；该族中正向翻转（曲率使平直失败者通过）不可能（未形式化）。
- **范围 M3**：G26 的 null 基弦前提只在 `γ` 于 atlas 图卡 `chartAt E (σ u₀)` 中为直线（依赖 atlas 选择）等情形可满足，否则 G26 空真；证明不使用 `γ` 为测地线、`ℓ` 为 null 法向，也不要求 `b ∈ normalDom`（控制中 `normalDom = univ`）。G26 实为“`σ(u₀+sw)` 到图卡 source 中给定点的图卡弦”的判据。
- **措辞 L7**：§1 关于基弦 null 与 `γ` 图卡直线关系的表述以本条为准（§1 原文保留）：`γ` 在该图卡中为直线是**充分**条件；必要方向不声称。
- **登记 L4–L6、I2**：N4 混合非连续与 `∂ₛ²→0` 两种失败模式；单图卡对象未触发 G22 的图卡切换与 G26 的推出包含；控制密度为精确 `s²K(t)`，G23 一致余项未在实际曲线上被考验；G25/G26 只用 `IsNullNormalSurfaceAt` 的图卡源最终包含与 `C²` 曲面读数。
- **勘误 I1（关于 SG36 措辞，不改冻结文件）**：SG36 称移动优先图卡时间配对连续性“可能可由图卡变换链式法则推出”；实际上图卡间只有因果锥不变、配对值不不变，SG36 G18′ 的该前提可能对跨图卡切换的正常曲线不成立（未构造具体例子）。SG37 G22 已不需要它。
- 负控文件头（L1/L2）、审计反依赖（L3）、`SG37Ctl`/`SG37Main`/`SG37CtlConsumer` 文件头/定理 docstring（M1/M3/L3）为 V2 处置（仅注释与审计；证明未改）。

## 5. 验证与资源

单次正式运行：工程外新隔离 clean build、绑定/依赖/公理审计、负控、逐模块 leanchecker、新根 `leanchecker --fresh`、olean 同一性对照 `sg36_run4`。前置：脚本可执行位、scope、计数与诊断 pin 先用干跑核对；`scripts/__pycache__` 为空。隔离副本沿用 SG36 方案（依赖缓存 `cp -a`，同一份 Mathlib olean 不重建）；运行前核实 `/home/disk` 可用空间 ≥ 本次副本预算的 3 倍，不足则登记阻塞、不运行。不删除历史隔离目录/日志。
