# SG-06 审阅包：类光双向半线平台平均 + 同一 HP 三分支（06A–06D）

更新：2026-10-30（Asia/Shanghai）。状态：**提交方自审完成；待外部复核**（未经外部静态审阅，未经独立内核复验）。
基线：SG-05 交付 head `3659e30e9385d7f48ac8a30564c031c41b6b6af0`（验证源码 `9fea4c858bd2bec6f5304f5dc5ac13f1424a92d2`），起点 HEAD `d2d4bfc`（其后只有交接提交）。
本轮最终验证源码点见 §8（最终运行 `logs/sg06_run2/`）；交付 head 见交付 README 与 ZIP 注释。`logs/sg06_run1/`（源码点 `992a656`，PASS）为历史运行：其后只新增 `halfQ_comp_affine_neg` 及其审计行，故重跑。
任务包（只读）：`/home/disk/lean-work/SingularityLab-SG05-Review-and-SG06-20261030/`（`SG_06_CC.md`、`SG06_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`）。

## 0. 完成范围（一句话）与未完成范围

在 SG-04/SG-05 的同一实际 C∞ 四维时间定向 Lorentz 时空 `LorentzSpacetime E X` 上证明：

**chronology + 类时平台平均 `TimelikePlateauAverage`（SG-05）+ 类光双向半线平台平均 `NullHalfLinePlateauAverage` + 原 `CausalGeneric` + 同一 SG-04
`HPTrappingCondition` ⟹ `¬ IsCausallyComplete`**（`LorentzSpacetime.hawking_penrose_halfline`），有限最大仿射端点见证 `hawking_penrose_halfline_witness`，
三分支（`incomplete_of_trappedSurface_halfavg`、`incomplete_of_pastReconvergingCone_halfavg`、`incomplete_of_compactHypersurface_halfavg`）、
两个时间对偶分支、对偶根 `hawking_penrose_halfline_dual` 与对偶见证。**主根没有点态 NCC / TCC / full Ricci 收敛**：按实际模块归属遍历（含 private/生成常量）的依赖检查
`SG-DEP PASS`，覆盖 4 个 SG-06 模块全部常量（4 个比较结论除外）与 2 个拆出的无曲率引理，共 119 个（§8）。触发谓词、完备性、genericity、chronology 定义未改；
未新增 Cauchy、全局双曲、全局 achronal 或更强初始收缩条件。

两处类光用途已分开：全线共轭点（→ 强因果）只用**全线**类光平均 `NullPlateauAverage`（`allCausalGeodesicsConjugate_of_fullavg`；紧超曲面分支
`incomplete_of_compactHypersurface_fullavg` 也只需它）；两处 null 退出（闭陷获曲面法向、点源负膨胀之后）用**正向半线**条件从负膨胀起点出发
（`exit_of_trapped_normal_halfavg`、`exit_of_reconverging_halfavg`）。全线条件不推出半线条件（`MatrixODE.fullLine_not_forwardHalf`，标量层非蕴含；不是时空反例）。

正式比较：NCC ⟹ `NullHalfLinePlateauAverage`（`NullRicciConvergence.nullHalfLinePlateauAverage`），双向半线 ⟹ 全线（`NullHalfLinePlateauAverage.nullPlateauAverage`）；
SG-05 根由新根重导出（`hawking_penrose_average_via_halfline`，类型与 `hawking_penrose_average` 相同），SG-04 根亦然（`hawking_penrose_classical_via_halfline`）。

**未完成（如实登记）**：严格性只证到**标量/矩阵层**（`halfline_scalar_strictness`、`halfline_matrix_strictness`；`controlP` 非紧支）；**完整时空曲率前提包**与
**完整奇异性前提包**的严格性均未证（§5）。新半线下界 ≥ 0 只是一个可复用的充分条件，不宣称必要、最优或由量子能量不等式导出；依赖初始膨胀的更宽下界
（如 FG2011 (5.4) 型）留待后续。C²、Einstein/物质桥、光锥文字与显式 Jacobi 重汇聚谓词的完整等价、与 Tipler 1978 / Chicone–Ehrlich 1980 / FG2011 条件的数学桥均未闭。

## 1. 约定（沿用 SG-04/SG-05，核对实际代码）

签名 (−+++)；`Ric(v,v) = tr(u ↦ R(u,v)v)`（`LorentzMetric.ricci`），聚焦方向 `Ric ≥ 0`。被积函数 `ricA G t = (S.met (G t)).ricci (chartAt …) (vel G t) (vel G t)`
是实际速度的实际 Ricci 形式（任意 atlas 图读取相同：`ricA_eq_chart`、`twoSidedHalf_ricA_iff_chart`）。`CCone x v`：`v ≠ 0`、`g(v,v) ≤ 0`、未来；类光另加
`gA G (vel G) (vel G) t = 0`（实际度规）。null screen 维数 `d = 2`，`tr K = Ric(k,k)`（`tidalA_trace_null`）。

半线量（`MatrixODE/HalfLineAverage`）：`halfQ r a R = ∫_a^{a+2R} plateau((t−a)/R)² r(t) dt`（`bumpAt a R`；`= 1` 于 `[a, a+R]`，`a+2R` 处为 0；**不除以 R**）。
`ForwardHalfPlateauAverage r := ∀ a, ∀ ε > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, −ε ≤ halfQ r a R`；
`TwoSidedHalfPlateauAverage r := ForwardHalfPlateauAverage r ∧ ForwardHalfPlateauAverage (fun t => r (−t))`（反向参数从 0 增加，测度无额外负号）。
`NullHalfLinePlateauAverage := ∀ G, IsSpacetimeGeodesic G univ → (∀ t, CCone (G t) (vel G t)) → (∀ t, gA G (vel G) (vel G) t = 0) → TwoSidedHalfPlateauAverage (ricA G)`。
**空洞性披露**：无完整 null 测地线的时空上此谓词空洞成立（与 SG-05 类时条件同），不用作物理严格性见证。

## 2. 合同逐项映射（`SG06_MATH_CONTRACT.md`）

### §1 半线条件（`MatrixODE/HalfLineAverage`、`MatrixODE/HalfLineControls`）

| 合同项 | Lean | 状态 |
|---|---|---|
| 精确量词（所有起点、每个 ε、各自阈值、所有足够大 R；两方向；不除以 R） | `halfQ`、`ForwardHalfPlateauAverage`、`TwoSidedHalfPlateauAverage`（定义 `pp.all` 展开见类型附录 §3） | 已定义 |
| 点态 r ≥ 0 ⇒ 双向半线 | `forwardHalfPlateauAverage_of_nonneg`、`twoSidedHalfPlateauAverage_of_nonneg` | 已证 |
| 双向半线 ⇒ 全线（可加性、负向换元、ε/2、max 阈值） | `plateauQ_eq_halfQ_add`（局部可积 r：`∫_{a−2R}^{a+2R} = ∫_a^{a+2R} + ∫_{−a}^{−a+2R}(r∘neg)`，`integral_add_adjacent_intervals` 带可积性、`integral_comp_neg`、`bumpAt_neg`）、`TwoSidedHalfPlateauAverage.plateauAverageNonneg`（局部可积）、`…_of_continuous` | 已证 |
| 仿射 `r̃(s)=c²r(cs+b)`：c>0 保向、c<0 换向、|c| 缩放 | `halfQ_comp_affine_pos`（`Q⁺_{r̃}(s₀,R) = c·Q⁺_r(cs₀+b, cR)`）、`halfQ_comp_affine_neg`（c<0：`Q⁺_{r̃}(s₀,R) = |c|·Q⁺_{r(−·)}(−(cs₀+b), |c|R)`）、`ForwardHalfPlateauAverage.comp_pos`、`forwardHalfPlateauAverage_comp_pos_iff`、`forwardHalfPlateauAverage_comp_neg_iff`、`twoSidedHalfPlateauAverage_comp_affine_iff`（c ≠ 0）、`twoSidedHalfPlateauAverage_neg_iff` | 已证 |
| controlQ 全线成立而正向半线失败（a=3） | `halfQ_controlQ_three`（R ≥ 4：`Q⁺ = −∫_{−2}^{2} plateau ≤ −2`）、`not_forwardHalf_controlQ`、`fullLine_not_forwardHalf`、`not_forall_fullLine_imp_forwardHalf` | 已证（标量非蕴含，不升级为时空反例） |

### §2 半线聚焦矩阵核心（06A）

`exists_det_zero_of_halfAvg`：S 开连通 ⊇ `[a,∞)`，`A′=P`、`P′=−KA`（真导数），K 在 S 上对称、在 `[a,∞)` 上连续，`det A(a) ≠ 0`、零 Wronskian、`θ(a) < 0`，
且 `tr K` 只在起点 a 满足半线条件 ⟹ `∃ b > a, det A(b) = 0`。证明走合同路线 1：反设 `[a,∞)` 上可逆 ⇒ `B = PA⁻¹` 对称（`wronskian_const`、`B_symm`）；
`V_k = f_{a,R} e_k` 用 `index_eq_picone` **保留 a 端边界项**得 `−B_kk(a) ≤ I(V_k)`；求和与 `sum_indexForm_half_le` 得
`−θ(a) ≤ d∫f′² − Q⁺ ≤ 2dM²/R − Q⁺`；先取 ε = c/4（c = −θ(a)）的阈值，再取 R 使 `2dM²/R ≤ c/4`，得 `c ≤ c/2` 矛盾。不用点态 trace 符号、不用 Riccati 全局解假设；
只给有限 b，不承诺 `b ≤ d/|θ|`。全称版 `exists_det_zero_of_forwardHalf`；全线潮汐零的双向半线版 `tidal_eq_zero_of_index_twoSided`。

### §3 实际时空条件与全线共轭（06B，`Geometry/NullHalfAverage`）

| 合同项 | Lean | 状态 |
|---|---|---|
| 定义（全 ℝ 实际 null 测地线，CCone + 实际 g=0，实际 Ric） | `NullHalfLinePlateauAverage`；全线版 `NullPlateauAverage` | 已定义 |
| NCC ⇒ 新条件 | `NullRicciConvergence.nullHalfLinePlateauAverage`；双向半线 ⇒ 全线 `NullHalfLinePlateauAverage.nullPlateauAverage` | 已证 |
| 图读取无关 | `twoSidedHalf_ricA_iff_chart` | 已证 |
| 正/负仿射参数 | `twoSidedHalf_ricA_comp_affine_iff`、`forwardHalf_ricA_comp_pos_iff`、`forwardHalf_ricA_comp_neg_iff`、`null_comp_affine`（c>0 仍是完整未来 null 测地线） | 已证 |
| 时向反演 | `NullHalfLinePlateauAverage.rev`（`G(−s)`，`rev_cCone`，`neg_one_smul`，二次性） | 已证 |
| ricA 连续性（几何导出） | `continuous_ricA_null`（null 平行标架 `exists_nullFrameAlong`，`tidalA_trace_null` + `continuousAt_tidalA_trace`） | 已证 |
| 全线平均的 null 潮汐零 | `tidalA_eq_zero_null_avg`（点源 Jacobi/指标形式桥同 SG-05 类时版，d=2） | 已证 |
| 无点态 NCC 的全线共轭 + 强因果 | `allCausalGeodesicsConjugate_of_fullavg`/`_halfavg`、`stronglyCausal_of_fullavg`/`_halfavg`（类时分支逐字沿用 SG-05 证明；类光分支用全线平均） | 已证 |
| 沿实际 null 测地线的半线聚焦 | `exists_det_zero_null_halfavg_along`（`[t₀,∞) ⊆ I`；`index_frame_null_local` 给 tidalA 连续）、点源版 `conjugate_of_halfavg_null_along` | 已证 |

### §4 两处类光退出与下游（06C，`Geometry/HalfLineHP`；拆分 `TrappedSurface`/`ReconvergingCone`）

- 4.1 闭陷获曲面：`exit_of_trapped_normal_halfavg`。现有 `SurfaceJacobiData`：`A(0)=I`、`P(0)=−II`、零 Wronskian（II 对称）、`θ(0) = −tr II = −2κ < 0`；
  因果完备下法向 null 测地线定义在全 ℝ（`geodDom_eq_univ`）；在 a = 0 用半线条件（`htwo.1 0`）得 `b > 0` 退化，再用原 `exit_of_screen_degenerate` 在 `b+1` 进入 `I⁺(Sg)`。
  曲面/法向/II/screen/变分沿用已验收来源，未改为定义假设。
- 4.2 点源重汇聚：`exit_of_reconverging_halfavg`。共轭点分支直接退出；负膨胀分支在其实际 `t₁ > 0`（`det A(t₁) ≠ 0`、`θ(t₁) < 0`）处用 a = t₁ 的半线下界，
  零 Wronskian 来自点源初值（顶点不作 Riccati 起点），得 `b > t₁` 与 (0,b) 共轭，再用原 `chron_of_conjugate_null` 进入 `I⁺(p)`。
- 4.3 下游：SG-05 的两个 EFut 紧性证明中曲率只经退出引理进入，现拆为无曲率引理 `isCompact_EFut_trapped_of_exit`、`isCompact_EFut_point_of_exit`
  （证明体逐字为 SG-05 原证明，仅把退出调用换成假设；HorismosCompact 有限覆盖、逐方向严格退出，不需退出时刻连续）；SG-05 的 `isCompact_EFut_trapped_ncc`、
  `isCompact_EFut_point_ncc` **原类型保留**为其推论。新版本：`isCompact_EFut_trapped_halfavg`、`isFutureTrapped_trappedSurface_halfavg`、`isPastTrapped_trappedSurface_halfavg`、
  `isCompact_EFut_point_halfavg`、`isFutureTrapped_point_halfavg`、`isPastTrapped_point_halfavg`（过去版为真时间反演 `S.rev`）。非正交方向立即退出（`exit_of_nonnormal`）与
  紧超曲面分支无曲率修改。
- 根：`halfline_core`、五个 `incomplete_of_*`、`hawking_penrose_halfline`/`_dual`/`_witness`/`_dual_witness` 使用**同一** `HPTrappingCondition` / `HPTrappingConditionDual`；
  见证来自实际最大域的有限 LUB/GLB（`exists_incomplete_end`）。

### §5 严格性与数学控制（06D）

| 层 | 内容 | 状态 |
|---|---|---|
| 标量 | `controlP(t) = 1 − 2·plateau(t)`：C∞（`contDiff_controlP`）、`controlP 0 = −1`、`|t| ≥ 2` 时 `= 1`、偶；`halfQ_controlP_ge`：对所有起点 `Q⁺ ≥ R − 8`（`∫ f² ≥ R`；`∫ f² plateau ≤ ∫ plateau ≤ 4`，`integral_plateau_le_four`）；`halfline_scalar_strictness`（含 `¬ HasCompactSupport controlP`） | 已证 |
| 矩阵 | `controlKP = diag(controlP, 0)`（d=2）连续、对称、`controlKP 0 ≠ 0`，trace 满足双向半线、非点态非负（`halfline_matrix_strictness`）；由 `tidal_eq_zero_of_index_twoSided` 得某有限区间指标形式为负（`controlKP_exists_neg_index`） | 已证（任意 K 不当作 Lorentz 时空） |
| 非蕴含 | SG-05 `controlQ`：全线成立、正向半线失败（§2 §1 表末行） | 已证 |
| 时空可满足性 | Minkowski 满足两条曲率条件且非 generic（`minkowski_halfline_curvature`；完整 null 测地线存在性未在此形式化） | 已证（仅一致性检查） |
| 完整时空曲率包严格性 | 满足类时平均 + 非空洞类光半线 + genericity 而某处违反 NCC 的实际时空 | **未证** |
| 完整奇异性前提包严格性 | 再加 chronology 与 `HPTrappingCondition` | **未证** |

### §6 验收与不变项

见 §8：SG-05 全部 2127 个不同公开名称打印类型逐字不变（另加 SG-04 2050 名的单模块可见性检查）；新根依赖禁止检查按实际模块归属；全部常量公理闭包与审计文件自覆盖；
定义/根/触发展开；省略分类；源码 pre/post；单模块 import 控制；逐模块 elaboration；真实 build 范围。

## 3. 首修（`REVIEW_AND_NEXT.md` §5）

1. **单模块 import**：`MatrixODE/TidalVanish` 恢复 SG-04 原证明（逐字取自 SG-04 交付 `c1ce26b` 的该文件第 227–407 行）；SG-05 平均推论改名
   `tidal_eq_zero_of_index_nonneg_via_avg`（新名）；`tidal_eq_zero_of_index_avg` 证明未变且不调用两者（依赖检查）。控制：`audit/SG06ImportControl.lean`（只 import
   TidalVanish，`SG-IMPORT PASS`：定理声明于 TidalVanish、PlateauAverage 不在闭包、平均定理不可见）与负对照 `audit/SG06ImportNegative.lean`（只在第 10 行报 unknown identifier）；
   `scripts/sg06_identity.py` 对 SG-05 2127 名与 SG-04 2050 名逐一检查：声明模块若改变，新模块须在原模块导入闭包内（0 违例）。
2. **构建输出与退出码**：`CLAUDE.md` §2.2 示例改为先完整重定向、保存实际 rc、再离线查看；`scripts/sg06_verify.sh` 沿用 SG-05 的逐命令原始日志与 `EXIT_CODES.txt`。
3. **README 与重现命令**：SG-06 打包器 `scripts/sg06_package.py` 不含 SG-05 打包器末行残片 `能**脱离 Mathlib 缓存独立构建。`（SG-05 历史打包器与已交付包不改）；
   类型附录重现命令写为 `python3 -I scripts/gen_types_appendix_sg06.py logs/sg06_run2/audit.log > notes/SG_06_TYPES.md`（生成器写 stdout）。
4. **文献表**：补 FG2011 Thm 5.1 Remark 2；“index form”统一称“指标形式”，与 FG 的指数阻尼权重分开（§6）。Tipler 只追加本轮来源记录。
5. **依赖检查健壮性**：`#sg06_dep_check` 按 `Environment.getModuleIdxFor?` 判定项目常量并穿过 private/生成/`_root_` 常量；private 正对照
   `SG-DEP-PRIVATE PASS`（`Scalar.Example.hasDerivAt_W` 经私有 `hasDerivAt_one_sub`：模块遍历 7 个项目常量，前缀遍历 6 个）。

## 4. 改动清单

- 新模块：`MatrixODE/HalfLineAverage`、`MatrixODE/HalfLineControls`、`Geometry/NullHalfAverage`、`Geometry/HalfLineHP`、`Geometry/HalfLineHPControls`；根 `SingularityLab.lean` 只加 import。
- 改动既有模块：`MatrixODE/TidalVanish`（恢复 SG-04 证明 + 文档）、`MatrixODE/PlateauAverage`（推论改名 + 文档）、`Geometry/TrappedSurface`、`Geometry/ReconvergingCone`
  （EFut 证明拆成 `_of_exit` + 原类型推论）。其余 SG-01…SG-05 模块未改。
- 审计/脚本：`audit/SG06Audit.lean`、`audit/SG06ImportControl.lean`、`audit/SG06ImportNegative.lean`；`scripts/sg06_verify.sh`、`scripts/sg06_identity.py`、
  `scripts/gen_types_appendix_sg06.py`、`scripts/sg06_package.py`（均由 SG-05 版本小改）。旧审计文件 SG-01…SG-05 未改。
- 文档：`CLAUDE.md`（§2.2 示例）、本审阅包、`notes/SG_06_TYPES.md`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/SOURCE_MAP.md`、`notes/CROSS_PROJECT_LOG.md`。

## 5. 严格性分层（结论）

第 1 层（标量/矩阵）：已证（§2 §5 表）。第 2 层（完整时空曲率包：类时平均 + 非空洞类光半线 + genericity 而违反 NCC）：**未证**。
第 3 层（完整奇异性前提包）：**未证**。两种平均谓词在无完整因果测地线的时空上空洞成立，未被当作见证。

## 6. 文献对照（本轮实际读取范围，非穷尽新颖性调查）

读取方式：`curl` 到本机临时目录（未入库/包），`python3 -I` 自写去标签脚本（脚本目录与数据目录分离）。

| 来源 | 本轮实际读取 | 指纹 | 与本合同条件的关系 |
|---|---|---|---|
| Fewster–Galloway, CQG 28 (2011) 125009，arXiv:1012.6038v3 HTML | 重新获取 v3 HTML，读 Thm 5.1 全文陈述与 Remarks 1–3、Thm 5.2 陈述与其后 Remarks（文本第 437–507 行段落） | HTML SHA256 `307febb6886523ffb36ee17593a8996c11aad3ba4c616af2fe2e03dc08eb13d4` | Thm 5.2（类光、Penrose 型）：沿从余维 2 紧 acausal Σ 正交出发的**半线** `η:[0,∞)`，存在 `c ≥ 0` 使 `liminf_{T→∞} ∫_0^T e^{−2ct/(n−2)} r dt > θ±(p) + c/2`，`r = Ric(η′,η′)`，并设非紧 Cauchy 面。**Thm 5.1 Remark 2**：Thm 5.1 的全局双曲可放松为存在光滑紧 acausal 类空超曲面 S（在 `D⁺(S)` 中构造 S-ray，S 是 `D(S)` 的 Cauchy 面）；Remark 3：(5.1) 只需在 S-ray 上成立。对照：FG 用**锐截断**的指数阻尼权重、**严格**下界且依赖初始 expansion（θ<0 时允许负积分），只沿从初始曲面出发的半线；本合同用光滑平台权重 `plateau((t−a)/R)²`、下界 0（与 θ 无关）、要求**所有起点、两个方向**（为全线共轭点），HP 1970 三分支 + genericity，仅 chronology（紧超曲面分支经 HP 共轭对与 SG-03 强因果，不经 Cauchy/GH）。二者之间**尚未建立精确蕴含或等价关系**（SG-07 首修：原写“一般互不蕴含”过宽；未给各方向真实反例，不断言互不蕴含）。 |
| Fewster–Kontou, CQG 37 (2020) 065010，arXiv:1907.13604 | 本轮未重读（SG-05 记录：v1 引言、Prop 2.7、Thm 3.1/3.2 等片段） | SG-05 记录 PDF v1 SHA256 `7559ccfe…` | 以**指标形式**（index form）与半线试验函数处理焦点；与本合同的半线平台试验场同一方法谱系；符号/约定需转换；其全局结论不含 HP 共轭对分支。不声称等价。 |
| Tipler, PRD 17 (1978) 2521 | cc 本轮再次尝试 APS 摘要页：返回 JS/cookie 拦截页（“Just a moment… Enable JavaScript and cookies”），**未读**；任务包审阅方称已读官方摘要（其记录，非 cc 读取） | — | 平均强能量条件替换 SEC 的前期工作；量词/权重未核对，不声称等价。 |
| Chicone–Ehrlich (1980) | 未读 | — | 条件桥未闭。 |
| HP 1970 用户附件 | 本轮未重读（沿用 SG-04/05 来源字典，印刷页 544 §3 Corollary (3.20)–(3.23)） | — | 三分支来源不变。 |

符号字典：FG `r(t) = R_ab γ′^aγ′^b` ↔ `ricA γ t`；FG `θ(p)`（S 的平均曲率 / Σ 的 null expansion θ±）↔ `theta (A t₀) (P t₀) = tr(P A⁻¹)`（曲面数据 `A(0)=I, P(0)=−II`，
`θ(0) = −tr II`，trapped 即 `tr II > 0`）；FG 的 `n−2` ↔ screen 维数 `d = 2`（n = 4）。FK 的 index form 即本库 `indexForm`（“指标形式”），与 FG 指数阻尼权重是两件不同的东西。

## 7. 未闭项（最新）

1. 完整时空曲率包严格性（第 2 层）与完整奇异性前提包严格性（第 3 层）。
2. 依赖初始膨胀的更宽半线下界（FG2011 (5.4) 型 `> θ(p)` 或带 c 的指数阻尼）及其与本条件的比较；最优性/必要性；由 QEI 导出。
3. 与 Tipler 1978、Chicone–Ehrlich 1980、Wald–Yurtsever 1991、FG2011、FK2020 条件的精确数学桥（Tipler、Chicone–Ehrlich 原文未读）。
4. C² 精度；Einstein/物质桥；光锥文字与 `IsReconvergingDir` 的完整等价；单中心/全中心转换；一般无 edge 推广（可选）。
5. Minkowski 完整 null 测地线存在性的形式化（使可满足性检查非空洞）。

## 8. 验证（最终运行 `logs/sg06_run2/`）

- **最终验证源码点 `219717766f5bdb5227f6c769ba67967ac2f9abac`**；`scripts/sg06_verify.sh sg06_run2`，上海 12:23:57–12:41:10，`RUN VERDICT: PASS`；`RUN_INFO.txt`
  记 `git_head=2197177…`，工作区只有本次运行目录未跟踪；源码 pre/post 哈希 114 项相同（`SOURCE_IDENTITY.txt`）。`EXIT_CODES.txt` 113 行，107 条实际命令全部符合期望。
- 构建范围：`lake build --no-build Mathlib` 与 `lake build SingularityLab` 均退出 0；后者 **0 Built**、1 条 `Replayed SingularityLab.Analysis.FlowSmooth` 提示、
  “8803 jobs” 不是重建模块数；增量构建，未清缓存，**不是隔离重建**。开发期全库构建见 `logs/sg06_dev/build_full_{1,2}.log`。
- 模块覆盖：根导入闭包 = 96 个库源文件（`module_coverage 96 modules OK`）；逐模块 `lake env lean -DautoImplicit=false` elaboration 97 次（含根）全部退出 0，0 个日志含 error/warning。
- 审计 `audit/SG06Audit.lean`：`SG-AUDIT PASS`（97 模块，2952 常量含 private/生成，2225 公开条目；公理闭包 ⊆ {propext, Classical.choice, Quot.sound}，无 axiom 声明）；
  `SG-ELISIONS`（105 个含 `⋯` 的公开常量：99 仅证明参数、6 深层截断已给深层打印，`pp.proofs` 后 0 遗留）；`SG-DEP PASS`（119 个受检常量 × 23 个禁止常量，87 条 `[dep]` 行；
  7 条正对照）；`SG-DEP-PRIVATE PASS`；`SG-AUDIT-LOCAL PASS`（审计文件 22 常量）；90 条具名 `#print axioms`；定义深层打印、根与主引理 `pp.all`、条件/触发谓词 `pp.all` 展开。
- 回归：未改的 `audit/SG05Audit.lean` 在 SG-06 库上 PASS（含其 `SG-DEP PASS` 21 根）；SG-04 审计回归已在 sg05_run1 跑过，本轮不重复。`audit/SG04ChainNoConfusion.lean` 无 `⋯`；
  autoImplicit 负对照只在两处目标失败；SG-04 预期失败只卡在 `minkowskiSpacetime.CausalGeneric`。
- 单模块 import：`SG-IMPORT PASS`；负对照只在 `audit/SG06ImportNegative.lean:10:8` 报 unknown identifier。
- 禁项扫描：107 个 Lean 文件 0 发现（sorry/admit/axiom/native_decide/unsafe/extern/implemented_by 等，注释/字符串感知）。
- 身份（`review/SG06_IDENTITY_CHECKS.txt`，`IDENTITY VERDICT: PASS`）：三锁与 SG-01…SG-05 审计文件相对 `3659e30` 无 diff；SG-05 审计 2127 个不同公开名称全部保留且打印类型逐字不变，新增 95；
  单模块可见性：SG-05 2127 名中 1 名声明模块改变（`tidal_eq_zero_of_index_nonneg`：PlateauAverage → TidalVanish，在原模块导入闭包内），SG-04 2050 名 0 改变、0 违例。
  既有模块代码改动：`TidalVanish`、`PlateauAverage`、`TrappedSurface`、`ReconvergingCone`；根只加 import。
- 可重放 diff：`review/SG06_SOURCE_DIFF.patch`（`3659e30` → 验证源码点，18 个路径）在 base 归档上 `git apply` 后与目标树 136 个文件逐字相同（`review/SG06_DIFF_REPLAY_CHECK.txt`）。
- 类型附录：`python3 -I scripts/gen_types_appendix_sg06.py logs/sg06_run2/audit.log > notes/SG_06_TYPES.md`（退出 0）。
- 历史运行：`logs/sg06_run1/`（源码点 `992a656`，PASS），其后仅新增 `halfQ_comp_affine_neg` 与对应审计行。

## 9. 证据边界

- 本包所有“已证”均为**提交方自审**：本机 Lean 4.33.1 内核检查 + 本地审计；**未经**外部静态审阅、**未经**独立内核复验或隔离重建（增量构建，不清缓存）。
- 跨项目：只读任务包 `CROSS_PROJECT_NOTE.md`（GG12/VII06 报告由任务包作者读取），cc 未读取/运行/写入其他工程；无跨库几何桥（`notes/CROSS_PROJECT_LOG.md`）。
- 外部：未 push、未上传、未建 Proposal、未 Submit/Confirm、未访问账户 API。
