# SG-04 审阅包：光滑经典 Hawking–Penrose 推论（04A/04B/04C）

- 日期：2026-10-30（本机时区 +08:00）。工程 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`。
- 任务包（只读）：`/home/disk/lean-work/SingularityLab-SG03-Review-and-SG04-20261029/`。
- 起点：HEAD `daa0726`（SG-03 交接提交，干净）；SG-03 验证源码 `e0c1cc0e81070aaa90f7a63534b64604dcad7441`，
  SG-03 交付 head `e91e62ba9f98946a30bc360f5785e1683c825e67`。
- checkpoint 提交：`4b798b2`（04A）、`f47b4f3`（04B 前半）、`b26dd0c`（04B）、`929502e`（04C）、
  `d5ad3f2`（04C：曲率假设的图无关性）、验证脚本修正提交（**最终验证源码点**，hash 见 §6 与交付 README）。交付 head 为在 `d5ad3f2` 之后只加日志、附录和文档的提交，
  其 hash 记在交付 ZIP 的 `DELIVERY_README_SG04.md` 与 ZIP 注释中（提交不能写入自身 hash）。
- 工具链：Lean 4.33.1，Mathlib `0df444a3…`（`lake-manifest.json` 锁定，未更新），`autoImplicit = false`；
  未清缓存，未重建 Mathlib。三个锁文件相对 `e91e62b` 无改动（`review/SG04_IDENTITY_CHECKS.txt`）。
- 审阅状态：本文件是**提交方自审**。2026-10-30 外部静态实物复核已接受 SG-04 光滑几何 Ricci 版（点分支以显式 Jacobi 重汇聚谓词为准；
  复核方未重跑内核），并列出文字勘误；勘误已以“2026-10-30 勘误”标注在下文相应位置（SG05 第一轮处理），原始日志未改。
- 编号勘误：本文与 `ClassicalHP` 所称 “HP 1970 Theorem 2” 改为 HP 1970 §3 的 **Corollary (3.20)–(3.23)**（原文定理本身未编号为 Theorem 2）。

## 0. 完成范围（一句话）

在实际的光滑四维时间定向 Lorentz 时空 `LorentzSpacetime E X` 上证明：
**chronology + Ricci 收敛（因果向量 `Ric(v,v) ≥ 0`）+ HP (3.10) 曲率 genericity（每条最大因果测地线上某点）
+（闭陷获曲面 ∨ 过去光锥重汇聚的点 ∨ 紧 spacelike 超曲面）⟹ ¬ 因果完备**，并给出最大仿射域意义下的不完备见证。
每个分支有独立定理，另有析取版、时间对偶版、类时收敛版。几何 Ricci 版是本阶段主目标；
**Einstein 方程/物质能量条件到 Ricci 收敛的桥未证明**；**C² 降阶未做**（独立未闭项）；条件放松、严格性、新颖性属 SG05，本阶段不声称。

## 1. 约定字典（核对实际代码）

| 对象 | 本库定义（文件） | 说明 |
|---|---|---|
| 度规签名 | `(-+++)`（`Minkowski.sgn = ![-1,1,1,1]`；`IsLorentzian`） | |
| Riemann | `riem x u v w = R(u,v)w`，`R(X,Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y] Z`（`Curvature.lean` 头注释） | |
| Ricci | `ricci x v w = tr(u ↦ R(u,v)w)` | |
| 四协变 | `Rm(u,v,w,z) = g(R(u,v)w, z)` | |
| 潮汐 | `tidalForm x T a b = Rm(a,T,T,b) = g(R(a,T)T, b)`；沿线 `K_ij = g(e_i, R(e_j,T)T)`，`tr K = Ric(T,T)` | 合同 §1 公式一致 |
| 收敛条件 | `RicciConvergence`：未来因果 `v` 有 `Ric(v,v) ≥ 0`（首选图读取） | 符号由已证 Raychaudhuri 定式：`raychaudhuri_null_along`/`raychaudhuri_timelike_along` 中 Ricci 项以 `−Ric(T,T)` 进入 `θ'`，本条件恰使其为聚焦项 |
| 原文 | HP 1970 (3.4)–(3.5)：任务合同记原文 `(+---)` 下写作 `Ric ≤ 0` | 签名翻转本身不决定 Ricci 号；本库以 Raychaudhuri 中的实际作用核对，不按 OCR 抄号 |
| genericity | `genTensor x T a b c d = g(T,a)ρ(b,c)g(T,d) − g(T,b)ρ(a,c)g(T,d) − g(T,a)ρ(b,d)g(T,c) + g(T,b)ρ(a,d)g(T,c)`，`ρ = tidalForm x T`；`IsGenericVec`：存在 `a b c d` 使其 ≠ 0 | 即 `4·T_[a R_b]cd[e T_f] T^c T^d`（HP (3.10)） |

图、标架、缩放无关性（均已证明）：`isGenericVec_iff`（generic ⇔ 存在 `v,w ⊥ T` 使 `ρ(v,w) ≠ 0`，即 `T⊥`（类光时为 `T⊥/span T`）上横向潮汐非零；
不用标架、不用辅助类光向量）；`isGenericVec_smul`（`T ↦ cT`，`c ≠ 0`）；`isGenericAt_iff_chart`、`isGenericVec_trD`、`ricci_chart`
（首选图与任意 atlas 图等价，经 `riem_transition`/`ricci_transition` 与度规相容性）。

## 2. 合同逐项映射（`SG04_MATH_CONTRACT.md`）

### §1 时空、约定与完备性
- 时空：沿用 `LorentzSpacetime E X`，`[T2Space X] [SecondCountableTopology X] [Fact (finrank ℝ E = 4)]`，光滑 atlas、时间定向场。
- 因果完备 `IsCausallyComplete`（`Geometry/Completeness`）：每条最大时空测地线，若沿其域速度处处为未来非零因果，则最大域为 `univ`。
  过去方向：`IsCausallyComplete.past`（过去定向因果的最大测地线域亦为 `univ`，经仿射反参 `t ↦ −t` 与 `rev_isMaximalSpacetimeGeodesic`）。
- 不完备见证 `exists_incomplete_end`：`¬ IsCausallyComplete ⇒` 存在最大测地线 `G` 与最大域 `D`（开、非空、连通）、速度未来因果，
  且 `∃ T, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t)`，即有限一侧仿射端点不被达到。未用截断区间、局部坐标终点、screen 行列式零或曲线无端点替代。
  主定理见证版：`hawking_penrose_classical_witness`。

### §2 Ricci 收敛与 genericity（04A）
- `RicciConvergence`（因果）、`TimelikeRicciConvergence`（类时），等价 `ricciConvergence_iff_timelike`（连续性）。未用 `Ric > 0`。
- `CausalGeneric`：每条最大、速度未来非零因果的测地线上存在 `t` 使 `IsGenericAt (G t) (vel G t)`（HP (3.22)）。
- 全线共轭：`allCausalGeodesicsConjugate_of_complete (hcomp) (hric) (hgen) : S.AllCausalGeodesicsConjugate`，直接接入 SG-03 的
  `AllCausalGeodesicsConjugate`。证明：反设某线无共轭对 ⇒ 全线每个紧支横向场指数型非负（SG-02/03 的真实平行标架、Jacobi、
  `IsConjugateAlong`；类时横向维数 3、类光 screen 维数 2）⇒ 矩阵层 `MatrixODE.tidal_eq_zero_of_index_nonneg`（截断平台函数、极化、
  `tr K ≥ 0` 与能量趋零 ⇒ `K ≡ 0`）⇒ 与 `isGenericVec_iff` 的横向潮汐非零矛盾。没有给定负初始 θ、无焦 congruence、共轭对或 Riccati 全线解。
- 强因果由 SG-03 `stronglyCausal_of_HP` 在反设完备的上下文导出（`stronglyCausal_of_classical`、`classical_core`），不是主定理假设。

### §3 通用约化（04B）
- `TrappedReduce`：局部 achronal `IsLocallyAchronal`；`isFutureTrapped_inner (hZc : IsCompact Z) (hloc) (hZn) (hE : IsCompact (E⁺ Z))
  : IsFutureTrapped (Z \ I⁺(Z))`；`EFut_inner`（`E⁺(Z \ I⁺ Z) = E⁺ Z`）、`inner_nonempty`（`no_descending_chain`，Senovilla Prop 4.3 型论证）；
  过去版 `isPastTrapped_inner` 经 `S.rev`。非空、achronal、闭与 `E⁺` 相等均已证明。不需要整体 achronal 假设。
- 生成线引理 `exists_null_geodesic_of_not_chron`（强因果下 `J⁺ \ I⁺` 的点在从源点出发的类光测地上；复用 SG-03 (2.11) 链机制）。
- 多参数测地族连续 `continuousAt_geodFamily`（`GeodesicFamilyP`）；有限紧方向族 + 退出持续 ⇒ 紧性 `isCompact_EFut_of_exits`
  （`HorismosCompact`；不需要焦点参数连续，紧性由有限子覆盖的统一时间界与闭性实际推出）。

### §3.1 闭陷获曲面
- 定义：`SpacelikePatch Sg F2`（`F2 = EuclideanSpace ℝ (Fin 2)`；atlas 图 `e` 中的光滑 `φ : V → e.target`，诱导度规正定，像为 `Sg ∩ U`（`U` 开），
  `φ` 在像上有连续左逆 ⇒ 嵌入、无边界）；`IsTrappedPatch`：每点、**每个**未来类光法向 `k`、每个诱导正交基 `u`：`Σ_i II_k(u_i,u_i) > 0`
  （即 `θ_k = −Σ II_k < 0`，`II_k(u,v) = g(k, ∇_u ∂_v φ)` = `secondFFv`）；`IsClosedTrappedSurface Sg`：非空、紧、被 trapped patch 覆盖。
  条件对 `k` 逐点，故两支法向都含在内；`II_k` 关于 `k` 线性，正缩放不改变符号；未假设全局法向场、法向丛平凡化或两支标号。
- 初端严格在曲面上的变分：`ChartVariation.surfVar`、`surfVar_start`（变分初曲线恰为曲面曲线 `s ↦ φ(y₀ + s w)`）、`chartVarAt_surfVar`、
  `SurfaceFocal.chron_from_curve`（两段类光变分，边界形状项为真实第二基本形式，分段 C¹，接入 SG-03 `Chron`）。
- 焦点后退出：`exists_surfaceJacobiData`（沿类光法向测地的 screen Jacobi 资料：`J(0) = Dφ(u_j)`、`D_tJ(0)` 由第二基本形式给出、法向/类光/类空字段）；
  `exit_of_trapped_normal`（负初始 expansion + Ricci 收敛 ⇒ `focusing_null_along` 给出 `det A(b) = 0`，`b ≤ 2/|θ|`；
  `exit_of_screen_degenerate` 在 `b+1` 进入 `I⁺(Sg)`）。非法向类光方向立即进入 `I⁺(Sg)`：`exit_of_nonnormal`。
- 紧方向与稳定退出：`SpacelikePatch.unitNullBundle`（参数闭球 × 图中单位球面上的类光、图未来方向；**同一 atlas 图内**连续，
  有限局部平凡化，未用首选图的全局连续性）、`isCompact_unitNullBundle`；`isCompact_EFut_trapped`（有限子覆盖、生成线引理、
  方向归一化 `geodAt_smul`）；`isFutureTrapped_trappedSurface : IsFutureTrapped (Sg \ I⁺(Sg))`（`isLocallyAchronal_of_patches` + 约化）；
  过去版 `IsClosedPastTrappedSurface`、`isPastTrapped_trappedSurface`。
- 路线说明：未单独陈述“`E⁺(Sg)` 的点由**正交**发出的类光测地实现”；改为对所有类光方向（法向与非法向）证明退出，再由生成线引理覆盖 `E⁺(Sg) \ Sg`，效果相同。

### §3.2 重汇聚光锥的点
- `IsReconvergingDir p k`：沿 `geodAt p k` 的点源 screen Jacobi 张量（`J(0) = 0`、`D_tJ(0) = f(0)`，即 `A(0) = 0`、`A'(0) = I`），
  或已有与 `p` 共轭的点，或存在 `t₁ > 0` 使 `det A(t₁) ≠ 0` 且 `θ(t₁) = tr(A'A⁻¹)(t₁) < 0`。`IsFutureReconvergingCone`、
  `IsPastReconvergingCone p := S.rev.IsFutureReconvergingCone p`（原文 (3.23)(ii) 为过去方向）。
  第二支不要求“`[0,t₁]` 无共轭”（更弱的假设；证明不需要）。**未声称与原文文字表述的等价桥**，此为本库对 (3.23)(ii) 的形式化。
- 退出 `exit_of_reconverging`（从 `t₁` 起零预算聚焦 `conjugate_of_budget_null_along`，不在奇异顶点套用 `a(0) > 0` 的预算定理）；
  紧性 `isCompact_EFut_point`（首选图单位类光未来方向 `unitNullCone p` 紧、退出开放稳定、生成线引理）；
  `isFutureTrapped_point`、`isPastTrapped_point`（单点在 chronology 下 achronal，闭、非空已给出）。

### §3.3 紧 spacelike 超曲面
- `IsCompactSpacelikeHypersurface Sg`：非空、紧、被 `EuclideanSpace ℝ (Fin 3)` 参数的嵌入类空片覆盖；无外曲率/expansion 条件，非 Cauchy，非 achronal。
- `exists_not_perp_hypersurface`（非零类光向量不正交于 3 维类空子空间）、`EFut_subset_hypersurface`（`E⁺(Sg) ⊆ Sg`，只用强因果）、
  `isCompact_EFut_hypersurface`（`E⁺(Sg) = Sg \ I⁺(Sg)` 紧）、`isFutureTrapped_hypersurface`。未用覆盖空间，未加整体 achronal。
- 注意（2026-10-30 SG05 勘误）：HP 1970 印刷页 544 的 (3.23)(iii) 原文就是 “a compact spacelike hypersurface”；本阶段实现的
  **光滑紧 spacelike 超曲面**分支（不要求 achronal）与之对应。此前把原文写成“无 edge 紧 achronal 集”并登记为原文缺口，不准确；
  一般无 edge 紧 achronal 集版本只是可选的后续推广，不是该原文分支的未闭项。

### §4 最终光滑定理（04C，`Geometry/ClassicalHP`）
- 触发谓词 `HPTrappingCondition := (∃ Sg, IsClosedTrappedSurface Sg) ∨ (∃ p, IsPastReconvergingCone p) ∨ ∃ Sg, IsCompactSpacelikeHypersurface Sg`，
  只含几何数据；不含 trapped set、共轭对假设或结论。时间对偶 `HPTrappingConditionDual`（闭过去陷获曲面 ∨ 未来重汇聚光锥）。
- 分支定理：`incomplete_of_trappedSurface`、`incomplete_of_pastReconvergingCone`、`incomplete_of_compactHypersurface`、
  `incomplete_of_pastTrappedSurface`、`incomplete_of_futureReconvergingCone`；析取 `hawking_penrose_classical`、`hawking_penrose_classical_dual`；
  见证 `hawking_penrose_classical_witness`；类时收敛 `hawking_penrose_classical_timelike`。证明均调用 SG-03 抽象核心 `hawking_penrose`。
- 公开假设：`IsChronological`、`RicciConvergence`（或 `TimelikeRicciConvergence`）、`CausalGeneric`、触发谓词；正则性 `C^∞`（atlas `contDiffGroupoid ⊤`）。
- Einstein/物质版：**未证明**（未定义应力张量、`κ > 0`、`Λ` 约定与 Einstein 方程；不把旧文 “weak energy” 名称等同于现代 WEC/NCC/SEC）。

### §5 控制（`Geometry/ClassicalHPControls`、`audit/SG04ExpectedFailure.lean`）
- `exists_maximal_causal (x : X)`：给定一点后存在过该点、速度未来类时的最大测地线；故在**非空**时空上 `CausalGeneric`、`IsCausallyComplete` 的全称量词不空（2026-10-30 勘误：不假设 `X` 非空时不能称“永不空洞”；主定理的几何触发本身含非空资料）。
- Minkowski：`minkowski_ricciConvergence`（曲率零 ⇒ Ricci 收敛成立）；`minkowski_not_isGenericAt`、`minkowski_not_causalGeneric`（不 generic）。
  Minkowski 的完备性/chronology 本轮未形式化，不声称。
- 矩阵层控制（**仅矩阵层，不冒充时空反例**）：`MatrixODE.generic_not_trace_pos`：非零对称迹零潮汐矩阵，说明 genericity 不是 `Ric(T,T) > 0`。
  时空层的 “generic 但 Ric 非严格正” 例（如 Weyl 潮汐）未形式化，记为后续。
- 预期失败（数学闭合处）：对 Minkowski 实例化 `hawking_penrose_classical`，唯一错误必须是未解目标 `⊢ minkowskiSpacetime.CausalGeneric`
  （验证脚本检查退出码 1、恰一个 error、错误指向该目标）。2026-10-30 勘误：该例还假设了未证成立的 `htrap`（及 chronology），
  因此它只是“缺 generic 输入”的编译/接口控制，**不**证明 genericity 独立于其余全部前提；矩阵 `diag(1,-1)` 也只是迹与潮汐非零的代数控制。autoImplicit 负对照（`SingularityLab/Env/AutoImplicitOff.lean` 含两个独立检查）：须恰好两个错误，分别为第 13 行
`SingularityLab must be built with autoImplicit = false` 与第 26 行 `#guard_msgs` 不匹配（autoImplicit 开启时 `x` 被自动绑定），无其他错误。

## 3. `SG_04_CC.md` 其余项
- SG-03 文档边界与文献编号：Minguzzi 2019 arXiv:1709.06494v4 Lemma 2.247 / Thm 2.257 / Thm 2.259（4 个 `.lean` docstring、notes 3 份）；
  GGKS 2018（arXiv:1706.08426，去掉误列的 Vickers）；C² 精度改为独立未闭项。旧 `.lean` 的修改**仅在注释内**（`review/SG04_IDENTITY_CHECKS.txt`：去注释/字符串后代码逐字相同）。
- `Chain.noConfusion` 补印：`audit/SG04ChainNoConfusion.lean`（`pp.deepTerms true`、`pp.maxSteps 10⁸`、`pp.proofs true`，并附 `pp.all`），
  输出无 `⋯`（验证日志 `chain_noConfusion.log`）。全库默认打印的 `⋯` 逐项分类见 `notes/SG_04_TYPES.md` §2：
  共 100 个公开常量含 `⋯`，其中 94 个仅为证明参数，6 个（`Chain.noConfusion`、`SpacelikePatch.noConfusion`、`SurfaceJacobiData.mk/casesOn/rec/recOn`，
  均为自动生成或结构体构造子）有深层项截断，深层完整打印已给出；加 `pp.proofs` 后无残余 `⋯`（审计强制）。
- 复用：未重建 Raychaudhuri、标量 bootstrap、正规邻域、全局因果矛盾；新增接口均为新模块。旧定理类型逐字不变（同上身份检查：1777 个共同常量类型 0 变化）。

## 4. 独立条件与剩余缺口（未闭项）
1. **C² 降阶**（含 SG-02 原文 C² 精度）：独立未闭，本阶段未做。
2. **Einstein/物质条件桥**：未证明。
3. （2026-10-30 勘误）原文 (3.23)(iii) 即紧 spacelike 超曲面，已由光滑分支覆盖（C² 精度另记）；一般无 edge 紧 achronal 集只是可选推广，不是原文缺口。
4. `IsReconvergingDir` 与 HP 文字表述的等价桥未声称。
5. 时空层 genericity 非 Ricci 正的实例、Minkowski 完备性与 chronology：未形式化。
6. 条件放松、严格性见证、文献新颖性比较：SG05。
7. SG-03 继承未闭项（HP (2.7)/(2.9)、edge、一般极限曲线定理等，见 SG-03 审阅包）不变。

## 5. 验证（最终运行）
- 最终命令：`scripts/sg04_verify.sh sg04_run3`（在最终验证源码点、工作区干净时运行）；日志 `logs/sg04_run3/`。
- 此前两次运行保留为历史、不作验证依据：`sg04_run1`（中途被操作者中止，以加入图无关性引理；附 `ABORTED.txt`）；
  `sg04_run2`（源码点 `d5ad3f2`，`RUN VERDICT: FAIL`）：唯一偏差是验证脚本对 autoImplicit 负对照写了“恰一个错误”的错误期望，
  而该对照文件按设计有两个独立检查、两处都在目标处失败（日志 `logs/sg04_run2/autoImplicit_negative_control.log`）；
  `EXIT_CODES.txt` 99 行中仅此一行偏差，其余（构建、87 模块 elaboration、审计、补印、数学预期失败、禁项扫描；源码身份另见 `SOURCE_IDENTITY.txt`）均符合期望。修正只改 `scripts/sg04_verify.sh` 的该项检查，
  未改任何 `.lean`；修正后重新完整运行 `sg04_run3`。
- 内容：`lake build --no-build Mathlib`、增量 `lake build SingularityLab`（未清缓存；不是隔离重建）、模块覆盖检查
  （`SingularityLab/**/*.lean` 与根导入闭包完全一致）、闭包内全部项目模块逐文件 elaboration（`lake env lean -DautoImplicit=false`）、
  全库审计 `audit/SG04Audit.lean`、`Chain.noConfusion` 无截断打印、autoImplicit 负对照、数学预期失败、注释/字符串感知禁项扫描、源码 pre/post 哈希。
  结果见 `logs/sg04_run3/EXIT_CODES.txt`、`VERDICT.txt`（§6）。
- 身份检查：`scripts/sg04_identity.py`（相对 `e91e62b`）。类型附录：`scripts/gen_types_appendix_sg04.py logs/sg04_run3/audit.log > notes/SG_04_TYPES.md`。

## 6. 最终运行结果（`logs/sg04_run3/`）
- 最终验证源码点 `17f58c22cc4f0e02c9a018f6a0c700a25eaf7404`（`RUN_INFO.txt`：cwd `/home/disk/lean-work/Prove2Me-SingularityLab`，
  分支 `singularity-lab`；2026-10-30 勘误：`git status --porcelain` 未见跟踪数学源码变更，但记录了本次运行新建的日志路径未跟踪项，不称完全干净）；开始 2026-10-30T02:43:29+08:00，结束 02:57:33+08:00；`RUN VERDICT: PASS`，脚本退出码 0。
- `EXIT_CODES.txt` 99 行全部符合期望：模块覆盖 86 个库文件 = 根导入闭包（另加根模块共 87）；`lake build --no-build Mathlib` 0；
  增量 `lake build SingularityLab` 0；87 个模块逐文件 elaboration 全部 0，含 error/warning 的日志 0 个；审计 0；`Chain.noConfusion` 补印 0 且无 `⋯`；
  autoImplicit 负对照 1（恰两个目标错误）；数学预期失败 1（唯一错误为 `⊢ minkowskiSpacetime.CausalGeneric`）；禁项扫描 0。
- 审计：`SG-AUDIT PASS: 87 SingularityLab modules in the import closure, 2719 constants checked (2053 public listed); every axiom closure ⊆ [propext, Classical.choice, Quot.sound]`；
  `SG-AUDIT-LOCAL PASS`（审计文件自身 13 个常量）；`SG-ELISIONS: 100 … 94 proof arguments only, 6 with deep-term truncation …; unresolved after pp.proofs: []`。
- 源码身份：`sources_pre.sha256` 与 `sources_post.sha256` 相同（`SOURCE_IDENTITY.txt`：sources unchanged during run）；工具链与包 revision：`versions.txt`、`package_revs.txt`。
- 类型附录 `notes/SG_04_TYPES.md` 由本次 `audit.log` 生成（SG-04 17 个模块全部公开声明）。
- 身份检查 `review/SG04_IDENTITY_CHECKS.txt`：`IDENTITY VERDICT: PASS`（锁文件、SG-01/02/03 审计文件相对 `e91e62b` 无改动；旧模块 4 个只改注释、根只增 import；
  SG-03 审计 1777 个公开常量全部仍在且打印类型逐字相同）。
- 可重放 diff：`review/SG04_SOURCE_DIFF.patch`（`e91e62b` → `17f58c2`，代码/审计/脚本/配置路径）；`review/SG04_DIFF_REPLAY_CHECK.txt`：
  对 `e91e62b` 的 `git archive` 树 `git apply` 后与 `17f58c2` 的树逐文件相同（113 个文件）。文档 diff `review/SG04_DOCS_DIFF.patch`。

## 7. 跨项目
只读记录任务包 `CROSS_PROJECT_NOTE.md`（GG09、AtlasVII VII05 报告边界），并在交付前只读查看 GravityGrail GG-11 与 AtlasVII VII-06
的最新可见交接文件头部（未运行、未写入、未共享构建目录、未导入其定义或结论）。见 `notes/CROSS_PROJECT_LOG.md`。
