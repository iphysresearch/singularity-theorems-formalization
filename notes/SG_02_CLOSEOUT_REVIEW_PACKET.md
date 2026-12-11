# SG-02 收束审阅包（多图沿线拼接、真实变分与非极大性、余维2类空子流形的类光法向初值）

日期：2026-10-29（Asia/Shanghai）。分支 `singularity-lab`（本地 Git，无 remote，未 push）。
任务书与契约（只读）：`/home/disk/lean-work/SingularityLab-SG02-Review-and-Closeout-20261029/`
（`SG_02_CLOSEOUT_CC.md`、`SG02_CLOSEOUT_CONTRACT.md`、`REVIEW_AND_NEXT.md`、`CROSS_PROJECT_NOTE.md`、`CHECKS.json`）。
起点：最终验证源码点 `5b10c29`、交付 head `2ca0f60`，两者保留，未回退、未覆盖。
本轮后继 checkpoint（全部为本地 commit）：

| checkpoint | commit | 子块 |
|---|---|---|
| 6 | `c9ebb8d` | 多图沿线层：表示 cocycle、协变导数、乘积规则、时空测地线跨图唯一/最大延拓、整区间平行输运与 Jacobi 场、内在标架与 Jacobi 张量、聚焦/共轭/指标结论提升到任意闭段；只读环境证据 |
| 7 | `eb91270` | 初值光滑依赖（`C([a,b],F)` 上隐函数定理、Nemytskii 算子、Volterra）、图内测地流 `C^∞`、指数映射与指数变分、能量逐点一/二阶变分、固有时一/二阶变分 |
| 8 | `b4b898c` | 时间锥与图无关未来方向、变分曲线的一致定向、负分段指标 ⇒ 更长未来类时折线、内部共轭对 ⇒ 非极大 |
| 9 | `690ab19` | 类光分支：纵向修正 `Z = −hL`、能量逐点为负、负 screen 指标 ⇒ 未来类时连接、内部共轭对 ⇒ 端点类时相关 |
| 10 | `f46d1c1` | 跨图光滑测地族（开闭论证链接图内流）、变分场为整域 Jacobi 场、任意 Jacobi 场由真实测地变分实现 |
| 11 | `9908b3b` | 余维2类空曲面与类光法向：Weingarten/`II_k`、法向测地族与法向 Jacobi 场、焦点 ⇔ `det A = 0`、预算 ⇒ 焦点、指标边界项 `−II_k(w,w)` 由真实能量二阶变分推得、初始曲线二阶密切 |
| 12 | `2534c5c` | 法向正缩放下焦点与收缩符号相容、两支未来类光法向（光滑第二法向、逐点二分、同锥引理、内在未来条件） |
| 13 | `6a27ae0` | 超曲面焦点的变分实现（跨图法向测地族）及与旧 `IsFocal` 的桥；审计扩充 |
| 14 | `547a357` | 审阅处置：超曲面焦点结论沿时空法测地线提升（初始张量、焦点 ⇔ det A、预算、带边界项的指标、边界项的二阶变分来源）；类光点源指标判据与类光振幅提升到多图层；docstring 更正；审计清单补列 |

其后为文档、验证日志与交付提交（见 `git log`）。
关于“不提交”：本轮不对 Prove2Me 平台 Submit/Confirm，不建 Proposal，不 push，不上传。本地 git commit 只作 checkpoint，
做法与 SG-01/SG-02 相同。

## 0. 结论先行

**SG-02 原冻结 A–F 的剩余数学义务（`notes/SG_02_REVIEW_PACKET.md` §0 第 1–4 项）本轮已在 Lean 中闭合。**
第 5 项（原文 C² 精度）按契约继续单独记账，保持未闭：本轮是光滑版，度规 `C^∞`，变分 `C³`。
本轮 21 个新增模块（8509 行）的全部声明都进入全库审计，公理闭包 ⊆ {propext, Classical.choice, Quot.sound}，
无 sorry/admit/axiom。审计结果见 §8。

**关键定理不再要求整个闭段包含于单图。** 所有沿线定理的几何前提都写成 `S.IsSpacetimeGeodesic γ I`
（跨图的时空测地线）加 `Icc a b ⊆ I`。坐标图只在证明内部使用：经 `exists_chartPiece` 取局部片，
经 `glue_exists`/`subset_of_open_closed` 作开闭拼接。
唯一出现“给定图 `e`”的地方是子流形的**局部参数化**，即余维2面片 `NullNormalPatch` 与超曲面面片的 `φ, k`/`φ, N`
在一个图册图中给出。它限制的是初始曲面片，不是测地段。法测地线 `normalGeod`/`surfGeod` 是跨图的
**极大**时空测地线，焦点参数 `b` 可以落在任意图中。

**不宣称**：
- 法指数映射临界点刻画（契约 §3.1 允许不做；未给定义，也未证明）；
- 共轭点恰在终端时的严格增益（契约 §3.4；本轮只做严格内部共轭对，端点缓冲 `t₁ < b` 写在前提里）；
- C² 精度；全局因果、紧性、horismos（SG-03 起）；任何奇异性/不完备结论。

## 1. “chart transport”与本轮真正完成的沿线拼接

- **已有，SG-02 前段**：`IsSpacetimeGeodesic.chart` 只把一条已给时空测地线在另一图中读出（chart transport）；
  `tidal_pullback`、`jacobiMat_pullback` 等是单图结论的换图协变。这些都不提供跨图的存在性或拼接。
- **本轮完成的沿线拼接**，均在 `Geometry/{Along,AlongODE,AlongFrame}.lean`：
  - 首选图表示 `rep e γ V t = trD (chartAt (γ t)) e (γ t) (V t)`，以及换图导数 cocycle
    `trD_comp`/`trD_self`/`trD_inv`/`trD_injective`；
  - 代表无关的协变导数 `covDA`：`rep_covDA` 在任意图中等于该图的 `covD`；乘积规则 `hasDerivAt_gA`；
  - 时空测地线：跨图唯一 `IsSpacetimeGeodesic.eqOn`（用 T2）；局部存在 `exists_spacetimeGeodesic`；
    **流形层**最大延拓 `IsMaximalSpacetimeGeodesic`/`exists_maximal_spacetimeGeodesic`。后者是同一仿射参数、
    同一初值意义下的最大，不是坐标相对最大。离开一个坐标域**不**被当作测地线终止。
  - 平行输运与 Jacobi 场在整个区间上的存在唯一：`exists_parallelAlong`、`IsParallelAlong.eqOn`、
    `exists_jacobiAlong`、`IsJacobiAlong.eqOn`，用开闭论证在重叠上证明唯一并在接点相容；
    `isJacobiAlong_iff_chart` 给出与图内 Jacobi 方程的等价。

## 2. 契约逐项对照（`SG02_CLOSEOUT_CONTRACT.md`）

| 契约条目 | 关键 Lean 声明（模块） | 状态 |
|---|---|---|
| §1.1 表示与代表无关 | `trD`、`rep`、`vel`、`CurveDiffAt`；`trD_comp`、`trD_inv`、`rep_eventuallyEq`、`differentiableAt_rep`；`gA_chart`、`riemA_chart`、`ricA_chart`、`g_trD`、`riem_trD`（`Along`） | 闭合 |
| §1.1 速度、配对、协变导数、乘积规则 | `vel`、`gA`、`covDA`、`rep_covDA`、`hasDerivAt_gA`（`Along`） | 闭合 |
| §1.1 测地线存在唯一、跨图延拓/最大性 | `exists_spacetimeGeodesic`、`IsSpacetimeGeodesic.eqOn`、`IsMaximalSpacetimeGeodesic`、`exists_maximal_spacetimeGeodesic`（`AlongODE`）；`geodAt`/`geodDom`/`geodAt_spec`（`ExpMap`） | 闭合（流形层最大） |
| §1.1 平行输运与 Jacobi 拼接 | `IsParallelAlong`、`exists_parallelAlong`、`IsParallelAlong.gA_const`；`JacobiAt`、`IsJacobiAlong`、`exists_jacobiAlong`、`IsJacobiAlong.eqOn`、`isJacobiAlong_iff_chart`（`AlongODE`） | 闭合 |
| §1.2 平行标架与 screen | `IsTimelikeFrameAlong`、`IsNullFrameAlong`、`exists_timelikeFrameAlong`、`exists_nullFrameAlong`（`AlongFrame`）、`exists_nullFrameAlong_of`（`NullFocal`）；`vel_ne_zero`（类光切向非零）；`ChartPiece.chartFrame`（复用既有 `FrameChange`） | 闭合 |
| §1.2 K、A/P、Wronskian、θ、剪切代表无关 | `tidalA`、`jacobiMatA`、`jacobiMatA'` 及 `*_chart`；`matrix_data_of_local`、`timelike_matrix_data_along`、`null_matrix_data_along`（`AlongFrame`） | 闭合 |
| §2 任意闭段上的两支 Raychaudhuri | `raychaudhuri_timelike_along`、`raychaudhuri_null_along`、`tidalA_trace_timelike/null`（`AlongFrame`） | 闭合 |
| §2 振幅、预算聚焦（A 可逆分支，真实导数） | `hasDerivAt_amplitude_along`、`focusing_timelike_along`、`focusing_null_along`（`AlongFrame`）；`hasDerivAt_amplitude_null_along`（`HyperFocalAlong`） | 闭合（两支）；不要求 W 跨焦点 C² |
| §2 点共轭与指标 | `IsConjugateAlong`、`conjugate_of_det_zero_along(_null)`、`conjugate_of_budget_along`、`conjugate_of_budget_null_along`；`indexIntegrandA`、`indexA`（内在配对，无分图积分，故无接点边界项）、`conjugate_of_indexA_neg`（`AlongFrame`）、`conjugate_of_indexA_neg_null`（`HyperFocalAlong`） | 闭合（两支） |
| §2 类空超曲面（类时法向）聚焦结论的提升 | `HyperData`、`exists_hyperData`、`HyperData.init_data`、`HyperData.isFocalAlong_iff_det`、`HyperData.focalAlong_of_budget`、`HyperData.focalAlong_of_index_neg`（边界项 `−II(w,w)`）、`HyperData.surface_energy_variation`（`HyperFocalAlong`）；旧单图版 `focal_of_det_zero`/`focal_of_budget`/`focal_of_index_neg` 保留不改 | 闭合（审阅 B1 的处置） |
| §3.1 初值光滑依赖 | `nem`、`contDiffAt_nem_top`（`Analysis/Nemytskii`）；`volterra_exists`、`volterra_unique`、`exists_smooth_solution`（`Analysis/FlowSmooth`）；`flowDom`、`flowGeod`、`isOpen_flowDom`、`contDiffOn_flowGeod`（`GeodesicFlow`） | 闭合（光滑） |
| §3.1 Jacobi 初值的真实测地变分 | `GoodPt`、`geodFamily_good`、`geodFamily_jacobi`、`varField`、`exists_geodesicVariation_of_jacobi`（`GeodesicFamily`） | 闭合 |
| §3.1 子流形法向测地族 | 余维2：`normalFam`、`normalJac_spec`（`NullFocal`）；超曲面：`surfFam`、`surfJac_spec`、`IsFocalAlong`、`isFocalAlong_iff_variation`、`isFocalAlong_of_isFocal`（`HyperFocal`） | 闭合；旧 `IsFocal` 保留不改 |
| §3.1 固定端点试验场的真实曲线变分 | `expC`、`expS`、`expS_chart`、`expVar`、`expVar_local`（真实开参数邻域、`C³`）（`ExpMap`） | 闭合 |
| §3.1 法指数临界点刻画 | — | 不宣称 |
| §3.2 固有时与一、二阶变分 | `properTime`（`∫ √(−g(σ',σ'))`）；`length_variation`、`length_variation_fixed`（单位类时、`g(D_tV,γ') = 0`：`L'(0) = 0`、`L''(0) = −I(V,V)`）（`LengthVariation`）；能量版 `hasDerivAt_energy_deriv`（`SecondVariation`）、`energy_variation`（`EnergyVariation`） | 闭合 |
| §3.2 `I < 0` ⇒ 同端点、更长的未来类时变分曲线；类时性在紧参数段上一致保持 | `cone_same`、`timeAt`、`IsFutureVec`、`isFutureVec_iff_chart`、`IsFutureTimelikeOn`（`Causal`）；`expVar_future`（一致定向）、`exists_longer_pw`（`NonMaximal`），一致小参数由管引理 `exists_delta_of_open` 给出 | 闭合（比较曲线为有限段 `C^∞` 折线） |
| §3.3 类光非极大性 | `energy_neg_null`（小 `s ≠ 0` 时**逐点** `g(∂_tc,∂_tc) < 0`，不是积分为负）、`exists_timelike_pw_null`（纵向修正 `Z = −hL`）（`NullNonMax`） | 闭合 |
| §3.4 内部共轭对 ⇒ 非极大 | `not_maximal_of_conjugate`（类时：`a ≤ t₀ < t₁ < b` ⇒ 同端点、严格更长的未来类时折线）（`ConjugateNonMax`）；`timelike_of_conjugate_null`（类光：⇒ 同端点的未来类时折线）（`NullNonMax`） | 闭合；终端共轭不宣称 |
| §4 类光法向的真实条件（正交、零长、未来） | `NullNormalPatch`（`normal`、`null`、`ne_zero`）（`NullSurface`）；`IsFutureNullPatch`、`isFutureVec_normalGeod_iff`（图条件 ⇔ 法测地线初速内在未来）（`NullNormalPair`） | 闭合 |
| §4 `J(0) = Dφ(v)`、`D_tJ(0) = ∇_v k`，允许沿 k 分量 | `normalJac_spec`；`weingarten_perp`（只证 `g(k,∇k) = 0`） | 闭合 |
| §4 screen 投影：形算子对称、初始 Wronskian 0、θ(0) 为膨胀 | `weingarten_secondFF`、`weingarten_symm`、`secondFF_symm`；`ScreenData.init_data`（`A(0) = I`，`A'(0)_{ij} = −II_k(u_j,u_i)`，`W = 0`，`θ(0) = −Σ II_k(u_j,u_j)`） | 闭合 |
| §4 Jacobi screen 退化与焦点的几何桥 | `IsNullFocal`（真实法向族变分场在 b 处切向）、`ScreenData.isNullFocal_iff_det` | 闭合 |
| §4 预算与负指标接入 | `ScreenData.nullFocal_of_budget`、`ScreenData.nullFocal_of_index_neg`（`I(V) − II_k(w,w) < 0` ⇒ `(0,b]` 内焦点） | 闭合 |
| §4 边界项由真实二阶变分推得 | `ScreenData.surface_energy_variation`（`E'(0) = 0`，`E''(0) = 2(I(V) − II_k(w,w))`）、`ScreenData.surface_osculation`（初始曲线与曲面曲线同点、同速、同协变加速度）（`EnergyVariation`） | 闭合 |
| §4 两支未来类光法向分别覆盖 | `IsLorentzian.null_normal_dichotomy`（每个类光法向是 k 或 l 的倍数）、`IsLorentzian.future_of_null_pair`、`NullNormalPatch.exists_partner`（光滑第二法向 `g(k,l) = −1`）、`exists_future_partner`（未来性传递、两条未来射线）；全部定理对任意 `NullNormalPatch` 成立，因而两支都适用 | 闭合 |
| §4 正缩放相容、无全局归一化 | `NullNormalPatch.rescale`、`rescale_secondFF`、`rescale_weingarten`、`normalGeod_rescale`、`normalJac_rescale`、`isNullFocal_rescale`（`IsNullFocal P' y₀ b ↔ IsNullFocal P y₀ (f(y₀) b)`） | 闭合；未引入任何全局归一化/拓扑假设 |
| §4 不把余维1公式原样贴到类光法向 | `II_k` 只取 k 分量，商方向用 screen（`ScreenData`），沿 k 分量单独处理（`weingarten_perp`） | 闭合 |
| §5 保留 Minkowski 控制例 | `Geometry/Minkowski.lean` 未改 | 保留；本轮未新增回归实例 |
| §5 光滑版与 C² 范围差别 | 见 §5 | 保留 |

## 3. 原 A–F 剩余义务逐项（对照 `SG_02_REVIEW_PACKET.md` §0）

| 原未闭项 | 涉及 A–F | 本轮结果 |
|---|---|---|
| 1. 沿线量（Jacobi/标架/潮汐/Raychaudhuri/预算）只做到单图 + 换图协变；预算聚焦要求闭区间落在单图；时间定向未使用 | A、B、C、D1–D3 | **闭合**：§1、§2 中 §1.1–§2 各行（含类光指标、类光振幅与超曲面焦点结论的提升）；时间定向已在 `Causal`、`NonMaximal`、`NullNonMax`、`NullNormalPair` 中实际使用 |
| 2. 指标形式与真实长度二阶变分的桥、几何非极大性 | E（及 D3） | **闭合**：`length_variation(_fixed)`、`exists_longer_pw`、`not_maximal_of_conjugate`、`exists_timelike_pw_null`、`timelike_of_conjugate_null` |
| 3. 余维2/类光法向子流形初值焦点 | D3、E | **闭合**：§2 第 §4 组各行；同时把既有类空超曲面焦点结论沿线提升（`HyperFocalAlong`） |
| 4. 每个 Jacobi 场/焦点初值来自显式测地变分（需光滑依赖）；法指数临界点刻画 | B、D3 | **闭合**：`exists_smooth_solution`、`contDiffOn_flowGeod`、`exists_geodesicVariation_of_jacobi`、`normalJac_spec`、`isFocalAlong_iff_variation`；**法指数临界点刻画仍不宣称** |
| 5. 正则性只到光滑版 | 全部 | **保持未闭**（契约：C² 精度单独记账，不作本轮门槛） |
| F 控制例 | F | 原有，未改 |

## 4. 约定与符号字典（本轮新增）

| 数学对象 | Lean | 说明 |
|---|---|---|
| 换图导数 | `trD e e' x = fderiv (transition e e') (e x)` | cocycle：`trD_comp`、`trD_inv` |
| 沿线向量场的表示 | `V : ℝ → E` 按 `chartAt (γ t)` 读；`rep e γ V t = trD (chartAt (γ t)) e (γ t) (V t)` | 任意图中的代表 |
| 速度 | `vel γ t = deriv (fun s => chartAt (γ t) (γ s)) t` | `deriv_chart`：任意图中是 `rep e γ (vel γ)` |
| 配对、曲率、Ricci | `gA`、`riemA`、`ricA`，在首选图中计算 | `gA_chart`、`riemA_chart`、`ricA_chart` |
| 协变导数 `D_t` | `covDA γ V t` | `rep_covDA`：任意图中为 `covD` |
| 平行/Jacobi | `IsParallelAlong`、`JacobiAt`、`IsJacobiAlong`（`D_t²J + R(J,γ')γ' = 0`，冻结曲率约定） | 整区间 |
| 共轭点 | `IsConjugateAlong γ I a b`：`γ` 为 `I` 上时空测地线，`a, b ∈ I`，`a < b`，存在整域 Jacobi 场 `J(a) = 0`、`D_tJ(a) ≠ 0`、`J(b) = 0` | |
| 指标形式 | `indexIntegrandA`、`indexA γ V a b = ∫_a^b (g(D_tV,D_tV) − g(R(V,γ')γ',V))`，与冻结 `indexGeom` 一致（`indexIntegrandA_chart`） | 内在配对 |
| 测地流、指数映射 | `flowDom`、`flowGeod`（图内）；`geodAt`、`geodDom`（流形层极大）；`expS p w = geodAt p w 1` | |
| 指数变分 | `expVar γ V Z (s,t) = expS (γ t) (s V(t) + s²/2 Z(t))` | 变分场 `V`，横向协变加速度 `Z` |
| 能量、固有时 | `energyV c (s,t) = g(∂_tc, ∂_tc)`；`properTime σ a b = ∫_a^b √(−g(σ',σ'))` | 真实 Lorentz 弧长 |
| 时间定向 | `timeAt x`、`IsFutureVec x v`（`g(T,v) < 0`）、`IsFutureTimelikeOn` | `isFutureVec_iff_chart`：与图无关 |
| 余维2类光法向面片 | `NullNormalPatch`；`weingarten y u = ∇_u k`；`secondFF y u v = II_k(u,v) = g(k, ∇_u Dφ v)`；`accel y w` | |
| 法向族、焦点 | `normalFam`、`normalGeod`、`normalDom`、`normalJac`；`IsNullFocal P y₀ b`（某非零方向的法向变分场在 b 处 ∈ span γ'） | |
| 超曲面法向族、焦点 | `surfFam`、`surfGeod`、`surfDom`；`IsFocalAlong`（Jacobi 边界定义，跨图） | 旧 `LorentzMetric.IsFocal` 不改 |
| 未来类光法向、缩放 | `IsFutureNullPatch`；`NullNormalPatch.rescale f` | |

符号约定沿用冻结契约：签名 `(−,+,+,+)`，`R(X,Y)Z = ∇_X∇_YZ − ∇_Y∇_XZ − ∇_{[X,Y]}Z`，潮汐 `K_{ij} = g(E_i,R(E_j,T)T)`，
`θ = tr(A'A⁻¹)`。

**来源（待校勘）**：Jacobi 场、共轭/焦点、变分公式与指数映射是标准半黎曼几何内容，参照 O'Neill,
*Semi-Riemannian Geometry with Applications to Relativity*（1983）第 3、8、10 章；焦点按此前记录的 10.29–10.31。
Hawking–Ellis（1973）§4.5–4.6 与 Penrose（1965）/ Hawking–Penrose（1970）原文是类光法向与陷获面的语境来源。
**本轮没有取得这些书本原页，也没有独立校勘；上述编号只作来源待核记录，不作“已逐字核对”的声明。**
Lean 中的定义以本仓库实际源码为准（`CROSS_PROJECT_NOTE.md`：不凭书号扩大已证明的几何解释）。

## 5. 正则性：光滑版与原文 C²

本轮所有几何对象是光滑版：`LorentzSpacetime` 的图册 `C^∞`，度规 `C^∞`，`NullNormalPatch` 的 `φ, k` 为 `C^∞`，
超曲面变分实现额外要求 `φ, N` 为 `C^∞`（旧 `HypersurfacePatch` 只要求 `C²/C¹`，其旧定理不变）。
测地流 `C^∞`，指数变分 `C³`；指标被积式只用到 `C²`（`contDiffAt_indexIntegrandA`），那只是证明需要的阶数，
**不是**降到 C² 度规的定理。原文（1970）的 C² 度规精度**未**达到，按契约单独记账，不作本轮门槛。

## 6. 只读环境证据（契约要求的一次检查）

`logs/sg02c_env/`（checkpoint 6 提交）：
- `readonly_state.log`：当时项目 HEAD `2ca0f60`，工作区干净（只有新建的日志目录）；9 个依赖包的 HEAD 与 manifest 一致，
  跟踪文件无差异；mathlib 只有已披露的未跟踪草稿 `.lake/packages/mathlib/SingularityLab/Geometry/Lorentz.lean`
  （SHA-256 `3e050e3c…`，与本项目 `Lorentz.lean` 的 `7a0debb4…` 不同），以及 `.lake/packages/mathlib/.lake/config/0/`，
  逐路径列出并给出哈希；
- `import_resolution.log`、`import_sources.log`：`lake env` 的 `LEAN_PATH` 中，除本项目 `.lake/build` 外没有任何条目含
  SingularityLab olean；关键模块的 `--deps` 中没有指向 mathlib 草稿目录的行（计数 0）；Mathlib 根 olean 取自
  `.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean`。结论：导入来源正常，不需要隔离方案。
- 本轮没有删除事故目录，没有清理/重建 Mathlib，没有 `lake update`，没有升级。

## 7. 审阅

- **Codex**：按此前做法以 stdin 内联输入启动的 4 部分 Codex 只读审阅，被 Claude Code auto mode 分类器判为外传源码而拦截；
  已立即停止，没有产出，记录见 `review/sg02c/CODEX_ATTEMPT_BLOCKED.md`。四份输入在进程启动时可能已发往 Codex 后端，如实记录。
  输入文件与 SHA-256 保留（`review/sg02c/INPUT_PART*.txt`、`INPUT_SHA256.txt`），如用户放行可原样补做。
- **本地只读子代理**（集中审阅，一次，两轮）：见 `review/sg02c/LOCAL_REVIEW_RECORD.md`。第 1 轮（源码点 `6a27ae0`）认为
  §§1、3、4 的核心桥真实闭合，并给出 2 个阻断问题：B1 超曲面焦点结论未沿线提升；B2 类光点源指标未提升。
  另有 10 条非阻断建议。B1、B2 及建议 4、7、10 已在 `547a357` 修复；其余建议在本包 §10 披露。
  第 2 轮复核差异 `6a27ae0..547a357`：B1、B2 均已真实闭合，没有新的阻断问题；5 条新的非阻断发现已处置或在 §10 披露。

## 8. 验证运行

`logs/sg02c_run1/`（`scripts/sg02_verify.sh sg02c_run1`；运行时 HEAD `4b53cbb`，工作区干净，只有新建的日志目录；`RUN VERDICT: PASS`）：

| 步骤 | 结果（期望） |
|---|---|
| `lake build --no-build Mathlib` | exit 0（0） |
| `lake build SingularityLab`（**增量**；`Build completed successfully (8758 jobs)`，只重建了 `HyperFocalAlong` 与根；8758 含上游缓存作业，不是本项目模块数） | exit 0（0） |
| 闭包 52 个项目模块逐个 `lake env lean -DautoImplicit=false`（**逐文件 elaboration**；`elab_with_diagnostics.txt` 为空） | 52 × exit 0（0） |
| 全库审计 `audit/SG02Audit.lean`：`SG-AUDIT PASS: 1582 constants checked (1157 public listed)`、`SG-AUDIT-LOCAL PASS`；182 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`；无 `sorryAx` | exit 0（0） |
| autoImplicit 负对照 | exit 1（1） |
| 注释感知禁项扫描（54 个文件，0 发现） | exit 0（0） |
| 运行前后源码哈希（60 项） | 一致 |

全部 57 个步骤退出码符合期望。环境：Lean v4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`；9 个依赖包 HEAD 见
`package_revs.txt`。收束新增 21 个模块的 512 个公开声明（398 theorem、93 def、21 其他）的完整类型见 `notes/SG_02_CLOSEOUT_TYPES.md`。

记账区分：上表的**增量 build** 与**逐文件 elaboration** 分开列出；**隔离重建本轮未做**。任务书禁止清理旧缓存或重建 Mathlib；
为避免向依赖包目录写入新的 lake 产物，也没有另建软链接工作区做全新构建。开发过程中的构建/审计输出见 `logs/sg02c_dev/`
（checkpoint 11–14）。完整类型由 `scripts/gen_types_appendix_sg02c.py` 从 `logs/sg02c_run1/audit.log` 生成。
源码 diff：`review/SG02C_SOURCE_DIFF.patch`（相对 `2ca0f60`，24 个文件，+8715 行，含根导入、审计与脚本）；
身份核对：`review/SG02C_IDENTITY_CHECKS.txt`（3 份锁定配置与 SG-01 冻结模块零差异；既有库模块全部未改，只有新增文件）。

## 10. 不宣称事项

- 不宣称法指数映射临界点刻画；不宣称终端共轭的严格增益；不宣称 C² 精度。
- 不宣称任何全局因果结论（极大曲线存在、horismos、紧性）或奇异性/测地不完备结论；SG-03 及以后未开始。
- 非极大性的比较曲线是有限段 `C^∞` 折线（接点连续），不是单段光滑曲线。这是分段光滑因果曲线的标准用法；
  若后续需要光滑化，另行记账。
- 本轮没有新增 Minkowski 回归实例；Minkowski 控制例保持原样。
- 能量二阶变分的边界项定理（`surface_energy_variation`，余维2与超曲面两版）用的初始曲线 `s ↦ c(s,0)` 只与曲面
  **二阶密切**（`surface_osculation`），不在曲面上。边界项只依赖 2-jet，所以仍然正确。checkpoint 11 提交说明中的
  “initial point on the surface”措辞过强，以本包为准。本轮不宣称“焦点 ⇒ 从曲面出发的类时曲线”，那是 SG-04 的需要。
- 指标 ⇒ 共轭/焦点只对单一 `C¹/C³` 试验场陈述，没有分段试验场版本；部分定理要求 `SmoothAlong` 在整个测地线定义域上成立，
  而不只是在所用闭段附近。这些前提偏强但真实，记为后续可放宽项。
- 新层上没有单独陈述换平行标架不变性：新层的 K/A/θ 由内在配对 `gA` 定义，与表示无关。
  `IsNullFocal`/`IsFocalAlong`/θ(0) 只证明了正缩放法向下的相容，面片换图/重参数化不变性未证明。
- `IsFutureTimelikeOn` 只导出逐点可微性；SG-03 若以分段 C¹ 曲线定义 I⁺，需要另行加强。
- 超曲面的变分实现与沿线提升另加了 `φ, N` 为 `C^∞` 的假设（§5）。
- 类光点源指标只提升了严格端点版（`V(a) = V(b) = 0`）；旧单图版中“端点只需属于 `span k`”的变体（`conjugate_of_index_neg_null_quot`）没有多图版。
- 超曲面版的二阶密切定理（对应 `surface_osculation`）未单独陈述；边界项定理的 docstring 已说明只用到 2-jet。
