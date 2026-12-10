# SG-05 第一轮审阅包：类时平台加权平均条件 + 点态 NCC（05A–05D）

- 日期：2026-10-30（本机时区 +08:00）。工程 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote，未 push）。
- 任务包（只读）：`/home/disk/lean-work/SingularityLab-SG04-Review-and-SG05-20261030/`（`SG_05_CC.md`、`SG05_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`、
  `AUTO_HANDOFF.md`、`HANDOFF.md`、`SOURCE_MAP_SG05.md`、`CROSS_PROJECT_NOTE.md`、`CHECKS.json`）。
- 起点：SG-04 交付 head `c1ce26be5330336061481450f081e63f790c9109`（干净），SG-04 验证源码 `17f58c22cc4f0e02c9a018f6a0c700a25eaf7404`；未回退。
- checkpoint 提交：`b906f7e`（复核文字修正 + 项目指令 `CLAUDE.md`）、`4177ac6`（05A–05C 与 05D 标量/矩阵控制）、`9fea4c8`（显式控制引理、SG-05 审计与脚本；
  **最终验证源码点**，见 §7）。交付 head 为其后只加日志、类型附录、审阅/身份/diff 记录与文档的提交（hash 见交付 README 与 ZIP 注释）。
- 工具链：Lean 4.33.1，Mathlib `0df444a3…`（锁文件未改，未 `lake update`，未清缓存，未重建 Mathlib），`autoImplicit = false`；允许公理仅 `propext/Classical.choice/Quot.sound`。
- 审阅状态：**提交方自审**；待外部复核。

## 0. 完成范围（一句话）与未完成范围

在 SG-04 的同一实际 C∞ 四维时间定向 Lorentz 时空 `LorentzSpacetime E X` 上证明：

**chronology + 点态 NCC（只对未来非零类光向量）+ 类时平台加权平均条件 `TimelikePlateauAverage` + 原 `CausalGeneric` + 同一 SG-04 `HPTrappingCondition`
⟹ `¬ IsCausallyComplete`**（`LorentzSpacetime.hawking_penrose_average`），并给出有限最大仿射端点见证（`hawking_penrose_average_witness`）、
三个分支与两个时间对偶分支的独立定理、析取版与对偶析取版。新根及全部新接口的依赖闭包（类型与证明项）不含 `RicciConvergence`、
`TimelikeRicciConvergence`、`ricciConvergence_iff_timelike` 与点态类时潮汐引理（审计 `SG-DEP PASS`，§7）。

正式比较：`RicciConvergence ⟹ NullRicciConvergence ∧ TimelikePlateauAverage`（`RicciConvergence.null_and_average`；`TimelikeRicciConvergence` 同，
经 SG-04 连续性桥），SG-04 定理由新定理重新导出（`hawking_penrose_classical_via_average`）。

**未完成（如实登记）**：严格性只证到**标量/矩阵层**；**完整时空曲率前提包的严格性**与**完整奇异性前提包的严格性**均未证（§5）。因此本轮只能说：
旧条件正式蕴含新条件、新全局定理已证、低层严格性已证；**不能**说完整物理前提已被严格放松。C²、Einstein/物质桥、光锥文字与显式 Jacobi 重汇聚谓词的完整等价、
与 Tipler 1978 / Chicone–Ehrlich 1980 条件的数学桥，均未闭。

## 1. 约定（沿用 SG-04，核对实际代码）

签名 `(−,+,+,+)`；`R(u,v)w = ∇_u∇_v w − ∇_v∇_u w − ∇_[u,v] w`；`Ric(v,w) = tr(u ↦ R(u,v)w)`（首选图读取）；`ricA γ t = Ric(γ'(t), γ'(t))`；
沿线潮汐矩阵 `K_ij = g(e_i, R(e_j,T)T)`，`tr K = Ric(T,T)`（类时单位标架 d=3、类光 screen d=2）。Raychaudhuri 中 Ricci 项以 `−Ric(T,T)` 进入，
故 `Ric ≥ 0` 为聚焦方向（SG-04 已核对）。平台 `plateau u = smoothTransition(u+2)·smoothTransition(2−u)`（C∞；`|u|≤1` 时为 1，`|u|≥2` 时为 0；偶函数 `plateau_neg`）。

## 2. 合同逐项映射（`SG05_MATH_CONTRACT.md`）

### §1 平均条件（`MatrixODE/PlateauAverage`）
- `plateauQ r t₀ R = ∫_{t₀−2R}^{t₀+2R} bumpAt t₀ R t ^ 2 * r t`，`bumpAt t₀ R t = plateau((t−t₀)/R)`（复用 SG-04 `plateau`/`bumpAt`）。
- `PlateauAverageNonneg r := ∀ t₀, ∀ ε > 0, ∃ R₀, 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → −ε ≤ plateauQ r t₀ R`（`pp.all` 展开见类型附录 §3）。**没有除以 R**；
  ε–R₀ 依赖、所有足够大 R、所有中心 t₀ 的量词均保留。即 `liminf_{R→∞} Q_r(t₀,R) ≥ 0`（对每个 t₀）的 ε 表述；未建扩展实数积分框架。
- `plateauAverageNonneg_of_nonneg`：逐点 `r ≥ 0` ⇒ 条件；不要求 r 全线可积（区间积分非负，无可积假设）。
- 只用所有中心版本；未改成单中心。

### §2 矩阵全线聚焦（05A）
- `tidal_eq_zero_of_index_avg`：K 连续、对称、每个有限区间上端点为零的 C¹ 场指数型非负、`PlateauAverageNonneg (tr K)` ⇒ `K ≡ 0`；d 任意有限（涵盖 3 与 2）。
  **不含点态 trace ≥ 0**。
- 证明：共用估计 `sum_indexForm_wide_le`：`Σ_i I(f_R e_i) = d∫f_R'² − Q_{tr K}(t₀,R) ≤ 4dM²/R − Q`；每个 `I ≥ 0`；窄平台 `φ e_j` 在宽平台支撑上恒乘 1，
  `0 ≤ 4dM²/R − Q − 2λ∫φK_ji + λ²I(φe_j)`；若 `B = ∫φK_ji ≠ 0`，取 `λ = B/(2c)` 得 λ 项 `≤ −η`，**先取 ε = η/2 得 R₀(ε)，后取 R ≥ max(R₀, 16dM²/η + 1)** 使 `4dM²/R < η/2`，矛盾；
  再由连续性与窄平台识别 `K_ji(t₀) = 0`（SG-04 `eq_zero_of_bump_integral`）。
- 旧 `tidal_eq_zero_of_index_nonneg`（类型不变）移到本模块，作为 `tidal_eq_zero_of_index_avg ∘ plateauAverageNonneg_of_nonneg` 的推论；审计确认新定理不依赖旧推论。
- 没有以 `indexForm ≥ 0` 的反面定义曲率假设；“无共轭 ⇒ 指数型非负”仍走 SG-04 点源 Jacobi 桥（`ClassicalFocusing.tidalA_eq_zero_timelike_avg` 内部，原证明不变）。

### §3 实际时空条件与全线共轭（05B，`Geometry/AverageConvergence`、`Geometry/ClassicalFocusing`）
- `NullRicciConvergence`：`∀ x v, CCone x v → g(v,v) = 0 → 0 ≤ Ric(v,v)`（未来非零类光；不要求所有因果向量）。
- `TimelikePlateauAverage`：`∀ G, IsSpacetimeGeodesic G univ → (∀ t, TCone (G t) (vel G t)) → PlateauAverageNonneg (ricA G)`——每条定义在全 ℝ 上的
  **实际未来类时仿射时空测地线**；被积函数是 `Ric(G',G')` 的实际曲率读数。无任意曲线、任意辅助标量或截断域；没有“有共轭点/无完整解”结构字段。
  **空洞性披露**：在没有完整类时测地线的时空中该条件空洞成立；本包不以空洞性充当任何严格性见证（定义 docstring 与 §5 均写明）。
- 图读取无关：`ricA_eq_chart`（任意 atlas 图中 `Ric` 对图速度 `deriv (e ∘ G)` 的读数等于首选图读数，经 SG-02 `ricci_transition` 与 SG-03 `trD_vel`）、
  `plateauAverage_ricA_iff_chart`（任意逐点图选择下读出的函数相同）。条件本身不需要全局首选图连续标架。
- 参数桥：`ricA_comp_affine`（`Ric` 的二次缩放 `a²`）、`plateauQ_comp_affine`（`Q_{a²r(a·+b)}(s₀,R) = |a|·Q_r(as₀+b, |a|R)`，积分变量一次缩放、平台权重随参数平移/缩放）、
  `plateauAverageNonneg_comp_affine_iff` / `plateauAverage_ricA_comp_affine_iff`（`a ≠ 0`：正缩放、平移、反向均不变）、`timelike_comp_affine`、
  `timelikePlateauAverage_iff_unit`（等价于只对单位速度完整未来类时测地线施加；重参数桥覆盖证明所用对象）。时间反演：`NullRicciConvergence.rev`、`TimelikePlateauAverage.rev`。
- 正式比较：`RicciConvergence.nullRicciConvergence`、`.timelikePlateauAverage`、`.null_and_average`；`TimelikeRicciConvergence.null_and_average`。
- 全线共轭：`allCausalGeodesicsConjugate_of_avg (hcomp) (hncc) (havg) (hgen) : AllCausalGeodesicsConjugate`。类时分支：单位速度重参数 `G(μ⁻¹ s)` 本身是完整未来类时测地线，
  `havg` 直接作用于它，再经 `tidalA_eq_zero_timelike_avg`（平均矩阵定理）与原 genericity 矛盾；类光分支：沿测地线 `g(G',G')` 恒为 0，用点态 NCC 与 SG-04 `tidalA_eq_zero_null`。
  强因果 `stronglyCausal_of_avg` 由 SG-03 (2.10) 导出，无外部强因果/全局双曲假设。
- 旧 `tidalA_eq_zero_timelike`、`allCausalGeodesicsConjugate_of_complete`（类型不变）改为新定理的推论。

### §4 旧 Ricci 使用点（05C）
- 逐处核对：SG-04 中 `RicciConvergence` 的实际使用只有 (a) 全线聚焦（已替换），(b) `TrappedSurface.exit_of_trapped_normal` 与 (c) `ReconvergingCone.exit_of_reconverging`，
  二者只在沿类光测地线的 `focusing_null_along` / `conjugate_of_budget_null_along` 处用 `Ric(γ',γ') ≥ 0`；其余下游（紧性、trapped set、过去版）只是传递该假设；
  `CompactHypersurface` 分支只用强因果。
- NCC 版：`exit_of_trapped_normal_ncc`、`isCompact_EFut_trapped_ncc`、`isFutureTrapped_trappedSurface_ncc`、`isPastTrapped_trappedSurface_ncc`、
  `exit_of_reconverging_ncc`、`isCompact_EFut_point_ncc`、`isFutureTrapped_point_ncc`、`isPastTrapped_point_ncc`。在两处退出证明中逐点证明速度为非零未来类光
  （`hnullAll`：测地线 `gA_vel_const` + 初值 `g(v,v)=0`；非零未来性来自 `CCone`），再调用 NCC。过去分支经 `NullRicciConvergence.rev` 实际时间反演。
  没有从 NCC 构造 full Ricci 收敛。旧公开定理全部保留原类型，改为 `_ncc` 版的推论（`hric.nullRicciConvergence`）。曲面变分、紧方向、全局因果证明未重做。
- 新根（`Geometry/AverageHP`）：`average_core`；`incomplete_of_trappedSurface_avg`、`incomplete_of_pastReconvergingCone_avg`、`incomplete_of_compactHypersurface_avg`、
  `incomplete_of_pastTrappedSurface_avg`、`incomplete_of_futureReconvergingCone_avg`；析取 `hawking_penrose_average`、`hawking_penrose_average_dual`；见证 `hawking_penrose_average_witness`。
  触发谓词沿用同一 `HPTrappingCondition`（未加初始收缩/Cauchy 条件）；正则性同为 C∞（atlas `contDiffGroupoid ⊤`）；平均条件、genericity、触发均不含目标结论。

### §5 严格性与控制（05D）
三层分开登记：

| 层次 | 结果 | 证据 |
|---|---|---|
| 1. 标量/矩阵层 | **已证** | `MatrixODE.scalar_strictness`：`controlQ t = 2·plateau t − plateau(t−5)` 为 C∞（`contDiff_controlQ`）、紧支（`controlQ_eq_zero`、`hasCompactSupport_controlQ`）、`controlQ 5 = −1`、全积分为正（`integral_controlQ_pos`）、宽平台最终在支撑 `[−2,7]` 上恒为 1（`bumpAt_eq_one_on_support`）、`Q = ∫_{−2}^{2} plateau ≥ 2`（`plateauQ_controlQ`），故满足 `PlateauAverageNonneg` 而非逐点非负。`matrix_strictness`：`controlK t = diag(q(t),0,0)` 连续、对称、`controlK 5 ≠ 0`、迹满足平均条件、迹非逐点非负。`controlK_exists_neg_index`：由平均矩阵定理，沿 `controlK` 某有限区间某场的指数型为负（指数型假设不被平均迹条件蕴含）。 |
| 2. 完整时空曲率前提包 | **未证** | 未构造满足 NCC、（非空洞的）全称类时平均条件与所声明 genericity、但某处违反 TCC 的实际 Lorentz 时空。矩阵函数不能替代。 |
| 3. 同一完整奇异性前提包 | **未证** | 还需同时核对 chronology 与同一 `HPTrappingCondition`，且不能靠“无完整类时线”使平均谓词空洞。 |

- 可满足性（非严格性）：`minkowski_nullRicciConvergence`、`minkowski_timelikePlateauAverage`（Minkowski 曲率零）；Minkowski 非 generic，且其 chronology/触发未形式化，故不是完整前提包实例。
- 负对照：本轮数学控制是**已证定理**（上表第 1 层），不是编译失败。沿用 SG-04 的 Minkowski 预期失败只作回归运行，并按复核意见明确：它假设了未证成立的
  `htrap`，只是“缺 generic 输入”的接口控制，不是 genericity 对其余全部前提的独立性。autoImplicit 负对照（两个独立检查）照旧。

### §6 文献对照（逐篇读取范围）
见下文 §6 表与 `notes/SOURCE_MAP.md` “2026-10-30 SG-05” 段。结论：本轮是已有**平均/弱能量 + 指数型**思想在 HP 1970 三分支框架中的形式化与依赖审计，
不是新奇异性定理；本合同的平台平均条件与任一篇文献条件的蕴含/等价桥**未证**，不以换一个 cutoff 名字宣称新物理。

## 3. 复核文字项处理（`REVIEW_AND_NEXT.md` “必须顺手修正”）

均已处理（checkpoint `b906f7e`；`.lean` 仅改注释，`ClassicalHP`/`ClassicalHPControls` 的身份检查为 documentation-only）：
(3.23)(iii) 原文即 compact spacelike hypersurface（SG-04 审阅包/HANDOFF/PROGRESS/SOURCE_MAP 标注勘误，撤销“原文缺口”登记）；`ClassicalHP` 改引 HP1970 §3 Corollary (3.20)–(3.23)；
HANDOFF/PROGRESS 顶部状态与日期统一、CROSS_PROJECT_LOG 日期更新；SG-04 审阅包 §6 改写 RUN_INFO（未跟踪数学源码变更、存在本次日志未跟踪项）；
Minkowski 控制只称“Ricci 收敛不蕴含 genericity”，不称独立于其余全部前提；`exists_maximal_causal` 改为“非空时空上量词不空”；曲率文案只列由已证对称性联系的排列；
重汇聚谓词等价边界保留（`ClassicalHP` docstring 写明）。历史原始日志未改。

## 4. 改动清单

- 新增模块（5）：`MatrixODE/PlateauAverage`、`MatrixODE/AverageControls`、`Geometry/AverageConvergence`、`Geometry/AverageHP`、`Geometry/AverageHPControls`。
- SG-04 模块代码改动（4，旧公开类型全部不变）：`MatrixODE/TidalVanish`（主定理移到 `PlateauAverage`）、`Geometry/ClassicalFocusing`（导入改为 `AverageConvergence`；
  比较定理；平均版本；旧定理改推论）、`Geometry/ReconvergingCone`、`Geometry/TrappedSurface`（`_ncc` 版本；旧定理改推论）。仅注释：`Geometry/ClassicalHP`、`Geometry/ClassicalHPControls`。
- 根 `SingularityLab.lean` 只增 import。审计 `audit/SG05Audit.lean`（新）；SG-01…SG-04 审计、预期失败、`Chain.noConfusion` 文件未改。
- 脚本：`scripts/sg05_verify.sh`、`sg05_identity.py`、`gen_types_appendix_sg05.py`、`sg05_package.py`（新）。项目指令 `CLAUDE.md`（新）。

## 5. 未闭项（最新）

1. 完整时空曲率前提包严格性见证（第 2 层）与完整奇异性前提包严格性（第 3 层）。
2. 与 Tipler 1978、Chicone–Ehrlich 1980、Wald–Yurtsever 1991（mollifier liminf）条件的数学蕴含/等价桥；Tipler 与 Chicone–Ehrlich 原文未读。
3. 单中心版平均条件与全中心版的关系（本轮只用全中心版，未证转换）。
4. C² 精度；Einstein/物质能量条件桥；光锥文字与 `IsReconvergingDir` 的完整等价；一般无 edge 紧 achronal 集推广（可选，非原文缺口）。
5. NCC 本身的平均化（本轮按合同保留点态 NCC）。
6. SG-03 继承未闭项不变。

## 6. 文献对照表

| 来源 | 本轮实际读取 | 全线/半线 | 权重与积分下界量词 | genericity | 初始触发 | 因果层级 | 与本合同的关系 |
|---|---|---|---|---|---|---|---|
| Tipler, PRD 17, 2521 (1978) | **未读原文与摘要页**（APS 页面需 JS/cookie，本轮不可访问）；仅二手：FG2011 §1 引为平均能量条件 [10]，FK2020 §1 称“Tipler [42,43] 以平均能量条件代替点态条件”，多走 Riccati/共轭 ODE 路线 | 未核对 | 未核对 | 未核对 | 未核对 | 未核对 | 同一思想谱系（平均条件替代 SEC）；**不声称**与本合同条件等价或互相蕴含 |
| Fewster–Galloway, CQG 28 (2011) 125009（arXiv 页面 journal reference，DOI 10.1088/0264-9381/28/12/125009），arXiv:1012.6038v3 | arXiv 摘要页与 v3 HTML 全文文本：§1 引言、Thm 5.1/5.2 陈述及其 remarks 逐段读过；§2–§4 引理只经关键词检索核对公式形状；PDF SHA256 `4fa86a3b…5e01`（本机临时目录，未入库） | **半线** `[0,∞)`，从 Cauchy 面 S（5.1）或余维 2 Σ（5.2）正交出发 | 指数阻尼 `e^{−2ct/(n−1)}`（类光 `n−2`），`liminf_{T→∞} ∫_0^T e^{−2ct/·} r dt > θ(p) + c/2`（**严格下界依赖初始 expansion**）；§1 记 Wald–Yurtsever 型 `f(λ/λ₀)²` mollifier 的 liminf 处理（文献 [13]） | 无 | 有：S 的平均曲率 θ(p)（5.1）、θ±（5.2） | 全局双曲（紧 Cauchy 面 / 非紧 Cauchy 面 + 紧 acausal Σ） | Hawking 型与 Penrose 型，不是 HP 1970 三分支 + genericity；权重、下界常数、半线、初始触发均不同；无蕴含桥 |
| Fewster–Kontou, arXiv:1907.13604（arXiv 页面所列 related DOI 10.1088/1361-6382/ab685b；卷期 CQG 37, 065010 (2020) 据任务包来源表，本轮未独立核对出版页） | arXiv 摘要页；arXiv **v1** PDF 文本（自写最小解析器，§1 引言、条件 (35)、Thm 4.2/4.4/4.6/4.8 陈述片段）；PDF SHA256 `7559ccfe…b9ac`；正式出版版本未逐条比对 | 有限段（从 S 或 P 出发长度 τ / ℓ，可向过去延拓） | Sobolev 型下界 `∫ f² Ric ≥ −(Q_m‖f^{(m)}‖² + Q_0‖f‖²)` 对区间内紧支 f（(35)/(70)） | 无 | 有：初始 expansion/平均曲率条件 | 全局双曲 | **指数型（index form）方法**，与本轮 05A 证明路线同类；FK2020 §1 记 Chicone–Ehrlich [7] 曾用 index form 与 ANEC 或可比 SEC 条件在**完整测地线**上证共轭点——与本轮 05B 最接近；不能把 index-form 路线本身称为新发现 |
| Chicone–Ehrlich, Manuscripta Math. 31 (1980) 297–316 | **未读**；仅 FK2020 §1 二手描述 | 完整测地线（据二手） | 未核对 | 未核对 | — | — | 最可能的直接前驱（完整测地线 + 平均 Ricci + index form ⇒ 共轭点）；须取得原文比较 |

本合同对象：**全线**（定义在 ℝ 上的完整未来类时仿射测地线）；权重 `plateau((t−t₀)/R)²`（固定 C∞ 平台，所有中心 t₀）；下界 `liminf_{R→∞} Q ≥ 0`（非严格、无初始项）；
**有** HP (3.10) genericity；初始触发为同一 HP 三分支；因果层级只有 chronology（强因果由共轭对导出），无全局双曲。NCC 保持点态。

## 7. 验证（最终运行 `logs/sg05_run1/`）

- 命令：`scripts/sg05_verify.sh sg05_run1`（脚本 SHA256 `eb79f00f…2859`，见 `RUN_INFO.txt`）。最终验证源码点 `9fea4c858bd2bec6f5304f5dc5ac13f1424a92d2`；
  cwd `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`；`git status --porcelain` 只有本次运行新建的 `?? logs/sg05_run1/`（未见跟踪源码变更，存在本次日志未跟踪项）。
  开始 2026-10-30T09:22:21+08:00，结束 09:37:32+08:00；**`RUN VERDICT: PASS`**，脚本退出码 0。
- `EXIT_CODES.txt` 105 行全部符合期望：模块覆盖 91 个库文件 = 根导入闭包（另加根共 92）；`lake build --no-build Mathlib` 0；增量 `lake build SingularityLab` 0
  （**增量回放**：0 个新 `Built`、1 个 `Replayed FlowSmooth` 提示；8798 jobs 不是模块数；不是隔离重建）；92 个模块逐文件 elaboration 全部 0，含 error/warning 的日志 0 个；
  SG-05 审计 0；SG-04 审计回归 0；`Chain.noConfusion` 补印 0 且无 `⋯`；autoImplicit 负对照 1（恰两个目标错误）；SG-04 预期失败回归 1（唯一错误 `⊢ minkowskiSpacetime.CausalGeneric`）；禁项扫描 0。
- 审计（`audit.log`）：`SG-AUDIT PASS: 92 SingularityLab modules in the import closure, 2817 constants checked (2130 public listed); every axiom closure ⊆ [propext, Classical.choice, Quot.sound]`；
  `SG-ELISIONS: 102 … 96 proof arguments only, 6 with deep-term truncation …; unresolved after pp.proofs: []`；
  **`SG-DEP PASS`**：21 个 SG-05 根/接口的依赖闭包（类型与证明项）不含 `RicciConvergence`、`TimelikeRicciConvergence`、`ricciConvergence_iff_timelike`、`tidalA_eq_zero_timelike`；
  `tidal_eq_zero_of_index_avg` 不用其点态推论；正对照 `hawking_penrose_classical ∋ RicciConvergence`；`SG-AUDIT-LOCAL PASS`（审计文件自身 17 个常量）。
  SG-04 审计文件（未改）在 SG-05 库上回归通过（`audit_sg04_regression.log`，同样 2817 常量白名单内）。
- 源码身份：`sources_pre.sha256` 与 `sources_post.sha256` 相同（`SOURCE_IDENTITY.txt`）；`versions.txt`（Lean 4.33.1，Lake 5.0.0-src+819816b）、`package_revs.txt`。
- 类型附录 `notes/SG_05_TYPES.md` 由本次 `audit.log` 生成（`scripts/gen_types_appendix_sg05.py`）：5 个新模块与 4 个代码改动的 SG-04 模块的全部公开声明、全库 `⋯` 分类、
  依赖检查与定义/根的 `pp.all` 展开（尾段 0 处 `⋯`）。
- 身份检查 `review/SG05_IDENTITY_CHECKS.txt`（`scripts/sg05_identity.py`，相对 SG-04 交付 head `c1ce26b`）：**`IDENTITY VERDICT: PASS`**——三锁文件无改动；SG-01…SG-04 审计、
  SG-04 预期失败与 `Chain.noConfusion` 文件无改动；根只增 import；`ClassicalHP`、`ClassicalHPControls` 只改注释；`TidalVanish`、`ClassicalFocusing`、`ReconvergingCone`、`TrappedSurface`
  有代码改动（SG-05 重构，如实报告）；SG-04 审计的 2050 个公开名称全部仍在且打印类型逐字相同；新增 77 个公开名称（含自动生成项）。
- 可重放 diff：`review/SG05_SOURCE_DIFF.patch`（`c1ce26b` → `9fea4c8`，代码/审计/脚本/配置/`CLAUDE.md`）；`review/SG05_DIFF_REPLAY_CHECK.txt`：对 `c1ce26b` 的 `git archive` 树
  `git apply` 后与 `9fea4c8` 的树逐文件相同（124 个文件）。文档 diff `review/SG05_DOCS_DIFF.patch`；checkpoint 列表 `review/SG05_GIT_LOG.txt`。
- 开发期日志 `logs/sg05_dev/`（单文件检查、开发公理检查 `ax_dev.log`、开发审计）只作过程记录，不作验证依据。
