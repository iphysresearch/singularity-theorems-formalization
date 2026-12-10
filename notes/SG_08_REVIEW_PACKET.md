# SG-08 审阅包：有限窗口指标预算与陷获曲面 HP 分支

更新日期：2026-10-30（Asia/Shanghai）。状态：**SG-08 已实施，提交方自审，待外部复核**。任务包（只读）：
`/home/disk/lean-work/SingularityLab-SG07-Review-and-SG08-20261030/`（`SG_08_CC.md`、`SG08_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`、
`AUTO_HANDOFF.md`、`HANDOFF.md`、`CROSS_PROJECT_NOTE.md`、`SOURCE_MAP_SG08.md`、`CHECKS.json`）。
起点：SG-07 交付 head `956955478ff6c3e0f3923b139eeb98eea2e9c095`（验证源码 `b33b3445db8951cced36c1c6315ab86c84b1d478`，交接提交 `81144b8`），
工作区干净，三锁未变（`lake-manifest.json` SHA256 `d9fd5e80…`，`lean-toolchain` `7bc3447c…`，`lakefile.toml` `c1652b5f…`）。
验证源码点与最终运行见 §8；交付 head 见 ZIP 注释与 `DELIVERY_README_SG08.md`。

## 0. 完成范围（一句话）与未完成范围

在**冻结的** C∞ 四维时间定向 Lorentz 时空框架上，把陷获曲面退出所用的“所有大半线平台 Ricci 积分最终 ≥ −ε”放松为**一个有限窗口的指标预算**，
并以真实几何实现：08A 精确有限窗指标恒等式与退化判据；08B 接到实际 null screen 与曲面法向；08C 未来/过去 HP 曲面分支根与有限最大仿射端点见证；
08D 有真实 ODE 的严格性控制（预算严格弱于半线条件，且只有初始负膨胀不足以保证焦点）。

**未完成（如实登记，本轮不尝试）**：层 2b（SG-07 平面波加 genericity）与层 3（完整奇异性前提包）的实际时空严格性；点源光锥/紧类空超曲面两个旧分支的
预算版本（本轮只推进曲面分支，旧分支不改、不重写）；C² 正则性、Einstein/物质桥、光锥文字与 `IsReconvergingDir` 的完整等价、与
Fewster–Kontou/Fewster–Galloway 条件的精确蕴含或等价。本轮**不**把 `2R` 当不完备端点的统一上界，也**不**承诺未来定理一定产出未来端（而非过去端）。

## 1. 约定（核对实际代码）

- 签名 `(−+++)`，聚焦符号 `Ric ≥ 0`；`R(X,Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y]Z`，`Ric(V,W) = tr(A ↦ R(A,V)W)`（SG-07 审阅包 §1 已核对，本轮未改）。
- 平台函数：`plateau`（`1` 在 `[-1,1]`、`0` 在 `|u| ≥ 2`、值域 `[0,1]`、C¹ 且 `deriv plateau` 连续有界），`bumpAt a R t = plateau((t−a)/R)`，
  `bumpAt' a R t = deriv plateau((t−a)/R)/R`；`halfQ r a R = ∫_a^{a+2R} bumpAt a R t ^ 2 * r t`（SG-06 原定义，**本轮未改**）。
- 指数映射：`geodAt p v` 为原库最大测地线，`geodDom p v` 为其最大域；`IsSpacetimeGeodesic γ I`、`IsMaximalSpacetimeGeodesic γ I`、
  `vel G = deriv G`、`gA`、`CCone`、`Chron`、`IFut`、`EFut` 均为原库对象（未改）。
- 曲面：`S.SpacelikePatch Sg F2`（`F2 = EuclideanSpace ℝ (Fin 2)`）、`IsTrappedPatch`（每个 chart null 未来法向、每个诱导度规正交归一 `u`，`Σ_i II_k(u_i,u_i) > 0`）、
  `IsClosedTrappedSurface`（非空、紧、被陷获 patch 覆盖）、`SurfaceJacobiData`（含 `A(0)=I`、`P(0)=−II`、Wronskian 条件）、`exit_of_screen_degenerate`。
- 时空级谓词：`TimelikePlateauAverage`、`NullPlateauAverage`（全线）、`NullHalfLinePlateauAverage`（双向半线）、`CausalGeneric`、`IsChronological`、
  `IsCausallyComplete`、`HPTrappingCondition`；本轮**只新增** `PlateauFocusingBudget`、`SpacelikePatch.HasNullFiniteBudget`、`TrappedSurfaceFiniteBudget`。

## 2. 合同逐项映射（`SG08_MATH_CONTRACT.md`）

### §1 08A：精确有限指标准则（`SingularityLab/MatrixODE/PlateauBudget.lean`，新增）

| 合同条目 | Lean 实现 | 说明 |
|---|---|---|
| `E(a,R) = ∫_a^{a+2R} (bumpAt')²` | `plateauEnergy` | 真实 `intervalIntegral`，无“预期积分值”字段 |
| `J_d(r,a,R) = dE − Q⁺_r` | `indexCost`；`indexCost_two`（`d = 2` 展开） | |
| `PlateauFocusingBudget d r a θ := ∃ R, 0<R ∧ J_d(r,a,R) < −θ` | `PlateauFocusingBudget` | 量词与严格不等式按合同冻结；命名按合同允许调整 |
| `R>0` 时连续/可积、`E ≥ 0` | `continuous_bumpAt'_sq`、`intervalIntegrable_bumpAt'_sq`、`intervalIntegrable_halfQ_integrand`、`plateauEnergy_nonneg` | |
| `E(a,R) = E(0,1)/R` | `plateauEnergy_eq`（经 `integral_comp_mul_add` 的真实变量替换 `u = (t−a)/R`）、`plateauEnergy_zero_one` | `E(0,1)` 是固定光滑平台函数的真实能量，**不作数值近似**（未给闭式常数） |
| 导数能量上界 | `plateauEnergy_le`（`|plateau'| ≤ M ⇒ E(a,R) ≤ 2M²/R`） | |
| 指定窗口主要定理 | `exists_det_zero_of_indexCost`：`S` 开、preconnected、`R>0`、`Icc a (a+2R) ⊆ S`、`A'=P`、`P'=−KA`、`K` 对称（`S` 上）且在该闭段连续、`det A(a)≠0`、Wronskian(a)=0、`J_d(trK,a,R) < −θ(a)` ⟹ `∃ b, a<b ∧ b ≤ a+2R ∧ det(A b)=0` | 反设段内无零点 ⟹ `B=PA⁻¹` 对称（`B_symm`+`wronskian_const`）；对 `f_R e_i` 用 `index_eq_picone`（保留 a 端边界项、`f(a+2R)=0`）⟹ `−θ(a) ≤ Σ_k I = J_d`（`neg_theta_le_indexCost`）⟹ 矛盾 |
| 精确求和等式（非不等式） | `sum_indexForm_half_eq_indexCost`：`Σ_k I_{[a,a+2R]}(f_{a,R}e_k) = J_d(tr K,a,R)` | 只要求 `K` 在该闭段连续；**不设 θ 符号、不设任何半线条件**；旧 `sum_indexForm_half_le` 与其证明未改，新模块独立给出等式版 |
| 预算驱动版 | `exists_det_zero_of_plateauBudget`（`Ici a ⊆ S`，给出窗口 `R` 存在形式） | |
| 半线 ⇒ 预算（比较） | `plateauFocusingBudget_of_halfAvg`（`ε=−θ/4`，取 `R ≥ max R₀ (8dM²/c+1)`）、`ForwardHalfPlateauAverage.plateauFocusingBudget` | **只作比较**，新根不用；预算本身**不限定 `R ≥ 1`** |
| 正仿射协变 | `indexCost_comp_affine_pos`（`c>0`：`J_d(r_c,s₀,R) = c·J_d(r,c s₀+b,c R)`）、`plateauFocusingBudget_comp_pos_iff`（`r_c(s)=c²r(cs+b)`，`θ_c=cθ`，宽度 `R ↔ cR`） | 用 SG-06 `halfQ_comp_affine_pos` 与 `E` 缩放；**负 c 不作预算对称性**（过去几何走 `S.rev`），未形式化任意非仿射变换 |
| 窗口无关性 | `halfQ_congr`、`indexCost_congr` | 支撑 08B 的 trace 替换 |

### §2 08B：实际 null screen 与曲面法向预算（`SingularityLab/Geometry/NullPlateauBudget.lean`，新增）

| 合同条目 | Lean 实现 | 说明 |
|---|---|---|
| 有限准则接 `IsNullFrameAlong`/`IsJacobiAlong`/`jacobiMatA/A'` | `exists_det_zero_null_budget_along`：`hF : IsNullFrameAlong γ l e I`、`hJ`、`0<R`、`Icc t₀ (t₀+2R) ⊆ I`、`g(γ',J_j)(t₀)=0`、`g(γ',DJ_j)(t₀)=0`、`det A(t₀)≠0`、Wronskian=0、`J₂(Ric(γ',γ'),t₀,R) < −θ(t₀)` ⟹ `∃ b, t₀<b ∧ b ≤ t₀+2R ∧ det A(b)=0` | `K = tidalA γ e` 经 `null_matrix_data_along`（真实对称 + 真实矩阵 ODE）；trace 桥 `tidalA_trace_null` + `indexCost_congr`；连续性用原 `index_frame_null_local`；**只用闭段在 geodesic 域内** |
| 退化结论保留 `b ≤ a+2R` | 同上（返回 `b ≤ t₀+2R`） | 非抽象矩阵结果 |
| 曲面版：`A(0)=I`、`P(0)=−II`、Wronskian=0、`θ₀=−ΣII` | `SurfaceJacobiData.exists_det_zero_budget` | 由原 `matA_zero` 得三类初值；对称性用 `secondFFv_symm`；结论 `0<b≤2R` |
| 法向预算谓词（完整定义须打印） | `SpacelikePatch.HasNullFiniteBudget`（见下；“文档与打印”给出完整正文） | 量词按合同：每个 `y∈P.V`、每个 chart 零且法向正交、并与实际 `timeField` 配对 `<0` 的 `k`；每个诱导度规正交归一 `u`（沿用 `IsTrappedPatch` 的关系）；`x = P.e.symm (P.φ y)`，`v = trD P.e (chartAt E x) x k`；**若** `G = geodAt x v` 是全 ℝ 时空测地线，则 `∃ R>0, 2E(0,R) − Q⁺_{ricA G}(0,R) < Σ_i secondFFv …` |
| 谓词不含捷径字段 | 同上 | 无 `SurfaceJacobiData`、`det=0`、焦点/共轭/Chron/IFut 退出、不完备结论字段；只有实际曲率积分与实际第二基本形式 |
| “全 ℝ 测地线”前件必须真正使用 | `normal_cCone`（chart null 未来法向 ⟹ 初始 `v` 未来因果且 null）、`geodAt_null_of_univ`（由 `hγ` 推出全线 `CCone` 与 `g(γ',γ')=0`） | 比较定理与退出都从 `hγ` 真实推出，未用域外总化值 |
| 覆盖版本或全 patch 版本 | `TrappedSurfaceFiniteBudget Sg := ∀ P, P.IsTrappedPatch → P.HasNullFiniteBudget`（采用合同建议的全 patch 版本，未改 `IsClosedTrappedSurface`） | 不额外引入覆盖接口 |
| `hhalf ⇒ 预算`（比较） | `SpacelikePatch.hasNullFiniteBudget_of_halfavg`、`trappedSurfaceFiniteBudget_of_halfavg` | 完整前件下得真实完整 null 测地线；`hhalf` 给 `a=0` 半线下界；`IsTrappedPatch` 给 `ΣII>0`；08A 取窗口 |
| 真实 `A(0)=I`、`P(0)=−II` 后接有限预算 ⇒ `0<b≤2R` 退化 | `SurfaceJacobiData.exists_det_zero_budget` | |
| 以 `exit_of_screen_degenerate` 在 `b+1` 产生实际 IFut 退出 | `exit_of_trapped_normal_budget` | 无“预算 = 退出”的包装：退出由真实退化 + 原 focal exit 得到 |
| `R` 可随方向变化 | 同上（`R` 来自预算，无统一性假设） | |

### §3 08C：HP 曲面分支、过去版和有限最大仿射端点（`SingularityLab/Geometry/SurfaceBudgetHP.lean`，新增）

| 合同条目 | Lean 实现 | 说明 |
|---|---|---|
| 预算版 EFut 紧性 | `isCompact_EFut_trapped_budget` | 复用 SG-04/06 `isCompact_EFut_trapped_of_exit`，只替换退出引理；未加全局 achronal 假设 |
| `IsFutureTrapped (Sg \ S.IFut Sg)` | `isFutureTrapped_trappedSurface_budget` | 经 `isFutureTrapped_inner` 与原库局部 achronal 链 |
| 过去版（真正时间反演） | `NullPlateauAverage.rev`、`CausalGeneric.rev`、`isPastTrapped_trappedSurface_budget`、`incomplete_of_pastTrappedSurface_budget` | 用 `S.rev` 几何：`rev_met` 使 `met`/`ricA` 不变，`rev_cCone` 翻转锥；`NullPlateauAverage.rev` 只用全线仿射桥（`plateauAverage_ricA_comp_affine_iff`），**不从 `hfull` 偷推 `hhalf`** |
| 主根（实质类型） | `hawking_penrose_surfaceBudget (hchr) (havg) (hnull : NullPlateauAverage) (hgen) {Sg} (hSg : IsClosedTrappedSurface Sg) (hbud : TrappedSurfaceFiniteBudget Sg) : ¬ S.IsCausallyComplete` | 反设 hcomp ⟹ `allCausalGeodesicsConjugate_of_fullavg`（全线 null 平均）⟹ `stronglyCausal_of_HP` ⟹ 预算退出给 trapped set ⟹ SG-03 的 `hawking_penrose`。**不额外假设强因果、共轭、焦点、退出或 hcomp** |
| 过去根 | `hawking_penrose_surfaceBudget_past`（`S.rev.TrappedSurfaceFiniteBudget Sg`） | |
| 有限最大仿射端点见证 | `hawking_penrose_surfaceBudget_witness`、`hawking_penrose_surfaceBudget_past_witness` | 经原 `exists_incomplete_end`；精确形式为 `IsMaximalSpacetimeGeodesic G D ∧ (∀t∈D, CCone …) ∧ ∃T, (IsLUB D T ∧ ∀t∈D, t<T) ∨ (IsGLB D T ∧ ∀t∈D, T<t)`；**未**承诺未来定理给未来端，**未**把 `2R` 当端点统一上界 |
| 与 SG-06 曲面分支比较 | `incomplete_of_trappedSurface_halfavg_via_budget`、`incomplete_of_pastTrappedSurface_halfavg_via_budget` | 旧条件 ⟹ 新根所需全线 `NullPlateauAverage`（`NullHalfLinePlateauAverage.nullPlateauAverage`，SG-06 已证）**及**曲面预算（`trappedSurfaceFiniteBudget_of_halfavg`），再从新根重导出该分支；旧定理体未改 |
| 不声称完成全部分支 | — | 点源光锥与紧类空超曲面分支**未**给预算版本；文档、HANDOFF、审阅包一致登记 |

### §4 08D：有真实 ODE 的严格性与控制（`SingularityLab/MatrixODE/PlateauBudgetControls.lean`，新增）

| 合同条目 | Lean 实现 | 说明 |
|---|---|---|
| `d=2`、`a=0`、`K = −I₂` | `budgetK`（`fun _ => -1`）、`budgetK_trace`（`= −2`） | |
| `E₁ = E(0,1)`、`λ = E₁+3` | `budgetLambda`、`budgetLambda_ge_three`（`3 ≤ λ`） | `E₁ ≥ 0` 由 `plateauEnergy_nonneg` 真实给出 |
| `A = (cosh t − λ sinh t)•I₂`、`P = (sinh t − λ cosh t)•I₂` | `budgetA`、`budgetP` | |
| C∞、`A'=P`、`P'=−KA` | `contDiff_budgetA`/`budgetP`（**分量式** `ContDiff`）、`hasMDerivAt_budgetA`、`hasMDerivAt_budgetP`（后者经 `neg_budgetK_mul_budgetA : −K A = A`） | 真实 `HasMDerivAt`（分量导数），由 `Real.hasDerivAt_cosh/sinh` 构造；未用 `native_decide` |
| `K` 对称连续 | `budgetK_symm`、`budgetK_continuous`、`contDiff_budgetK` | |
| `A(0)=I`、`P(0)=−λI`、Wronskian=0、`θ₀=−2λ<0` | `budgetA_zero`、`budgetP_zero`、`wronskian_budget_zero`、`theta_budget_zero`、`theta_budget_zero_neg` | |
| `R=1` 时 `bump² ≤ 1` 给 `Q⁺(trK,0,1) ≥ −4`，`J₂ ≤ 2E₁+4 < 2λ` | `halfQ_neg_two_ge`、`halfQ_neg_two_le`、`indexCost_budgetK_le`、`plateauFocusingBudget_budgetK` | |
| 由新根得 `0<b≤2` 内 `det A(b)=0` | `exists_det_zero_budgetA` | 用 `exists_det_zero_of_indexCost`（`S = univ`）；**结论是真实退化** |
| 同 trace 不满足 `ForwardHalfPlateauAverage`，进而非双向 | `not_forwardHalf_neg_two`（`Q⁺(−2,0,R) ≤ −2R`）、`not_twoSidedHalf_neg_two` | 条件非蕴含：预算成立而半线条件失败 |
| 负控制 `A₋ = exp(−t)I₂`、`P₋ = −exp(−t)I₂` | `flatA`、`flatP`、`hasMDerivAt_flatA`、`hasMDerivAt_flatP`、`det_flatA`（`= exp(−t)²`）、`det_flatA_ne_zero`、`wronskian_flat_zero`、`theta_flat_zero`（`= −2`） | 真实 ODE、Wronskian=0、`θ₀<0`、`det > 0` 处处 |
| 它不满足新预算 | `not_plateauFocusingBudget_flat` | **Lean 数学定理**（用有限准则反证：预算 ⟹ 某 `b` 有 `det=0`，与 `det>0` 矛盾）；不以语法/缺名/导入失败替代 |
| 层级声明 | 本模块文档注释、审阅包 §5 | 严格性只在标量/矩阵 ODE 层；**不冒充**实际时空层 2b 或完整 HP 前提包层 3；未造新实际时空 |

### §5 冻结、审计、证据与范围

| 合同条目 | 实现/证据 |
|---|---|
| 旧公开类型与模块曝光保留；三锁与旧 audit/control 保留；原 101 库模块冻结、根只追加 import | `review/SG08_IDENTITY_CHECKS.txt`（§8），`review/SG08_SOURCE_DIFF.patch`（只新增 4 个 `.lean` + 4 行 root import + 新审计/脚本） |
| 必要文档修正可做；数学辅助只进新模块 | 本轮只改 `notes/`、新增审计与脚本；无 `.lean` 既有模块改动 |
| 审计覆盖 public/private/generated 及自身 | `audit/SG08Audit.lean` 的 `#sg_audit`（全库）与 `#sg_audit_local`（自身）；见 §8 数字 |
| 打印新定义真正文、主根完整类型、公理和省略分类 | 审计文件的 `#print`/`#check`（`pp.all`）段与 `notes/SG_08_TYPES.md` |
| 核心闭包排除 NCC/TCC/full Ricci convergence、`NullHalfLinePlateauAverage`、SG-06 半线退出/聚焦/HP 根、点态⇒平均捷径；比较定理单独分层 | `#sg08_dep_check` tier A / tier B（§8；tier A 禁 26 个常量、tier B 禁 pointwise+shortcuts） |
| 新 global 根需要 `NullPlateauAverage`/`TimelikePlateauAverage`，**不误禁** | 正对照含 `hawking_penrose_surfaceBudget ∋ NullPlateauAverage, TimelikePlateauAverage` |
| 从实际声明筛选 comparison descendants 并列排除名单 | tier B 名单在审计源中显式列出（9 个常量及其 `*.eq_*` 变体） |
| 正对照验证能看见旧半线根和真实 Picone/trace/surfaceJacobiData/exit/HP 依赖 | 19 个正对照（§8） |
| 新根不以预算定义展开绕过检查；打印谓词正文与实际几何桥输入 | tier A 覆盖新根自身；`#print` 给三个新谓词完整正文 |
| 指定窗口局部定理只假设该闭段在域内 | `exists_det_zero_of_indexCost`、`exists_det_zero_null_budget_along` 的域假设分别为 `Icc a (a+2R) ⊆ S` 与 `Icc t₀ (t₀+2R) ⊆ I` |
| 全库增量 build、逐模块 fresh elaboration、单模块 import 控制、旧审计回归、pre/post 源身份、完整退出码、源码禁项、旧类型与模块可见性、可重放 diff 与准确总数 | `scripts/sg08_verify.sh`、`scripts/sg08_identity.py`、`scripts/sg08_review_diffs.sh`；§8 汇总 |
| 核验提交源码点与交付 head 区分；封存后包外 receipt | §8、`SingularityLab_SG08_receipt.json` |
| 新 SG08 身份脚本 git 必须检查非零退出并保留 stderr，无效 ref 负控制退出非零；旧 SG07 脚本不改 | `scripts/sg08_identity.py` 的 `git()` 失败即 `exit 3` 并写 stderr；`--git-negative-control`；`sg07_identity.py` 未改 |

## 3. 改动清单

- 新增库模块（4 个，全部在 `SingularityLab/`）：
  `MatrixODE/PlateauBudget.lean`、`MatrixODE/PlateauBudgetControls.lean`、`Geometry/NullPlateauBudget.lean`、`Geometry/SurfaceBudgetHP.lean`。
- `SingularityLab.lean`：只追加 4 行 import（`MatrixODE.PlateauBudget`、`MatrixODE.PlateauBudgetControls`、`Geometry.NullPlateauBudget`、`Geometry.SurfaceBudgetHP`）。
- 新增审计/控制：`audit/SG08Audit.lean`、`audit/SG08ImportControl.lean`、`audit/SG08ImportNegative.lean`。
- 新增脚本：`scripts/sg08_verify.sh`、`scripts/sg08_identity.py`、`scripts/sg08_package.py`、`scripts/sg08_review_diffs.sh`、`scripts/gen_types_appendix_sg08.py`。
- 文档：`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`、`notes/SG_08_REVIEW_PACKET.md`、`notes/SG_08_TYPES.md`。
- **未改**：任何既有库模块数学定义/证明、既有审计文件、SG-05/06/07 全部脚本与包、三锁文件、`CLAUDE.md`。

## 4. 严格性分层（结论）

| 层级 | 内容 | 本轮状态 |
|---|---|---|
| 标量/矩阵 ODE 层 | 预算 vs SG-06 半线条件；负初始膨胀 vs 焦点 | **已证严格弱（条件非蕴含，双向：预算成立而半线失败；半线 ⟹ 预算）；负膨胀不足（`not_plateauFocusingBudget_flat`）** |
| 实际时空纯曲率条件对（层 2a） | SG-07 平面波 | 已证（SG-07，本轮未改） |
| 实际时空 + genericity（层 2b） | — | **开放**，本轮不尝试 |
| 完整奇异性前提包（层 3） | — | **开放**，本轮不尝试 |
本轮的严格性证据不是新实际时空，也不是 SG-07 的平面波（该例证明**不** generic），而是同一真实 Jacobi 矩阵 ODE 上的 Lean 定理与真实曲率控制。

## 5. 文献对照（本轮实际读取范围，非穷尽新颖性调查）

- Fewster–Kontou, arXiv:1907.13604v1, §2.2（Prop 2.6/2.7、式 19–25、§1 conventions）：有限指标测试与初始收缩的关系是**方法参照**；论文签名取 `+---` 且其 NCC 写 `Ric ≤ 0`，
  本库为 `−+++` 且聚焦符号 `Ric ≥ 0`，按 Raychaudhuri/收敛符号对齐 `r_lit = −r_project`、曲面初始 `θ = −ΣII`，得到本库的 `dE − Q < −θ` 结构。
  **未建立**两个形式系统之间的等价定理，也未复制其 GH/非紧 Cauchy 前提。
- Fewster–Galloway, arXiv:1012.6038v3, Thm 5.2 与式 5.4：依赖初始膨胀的指数阻尼下界与全局因果前提；**只说明问题背景**，不宣称与本预算条件等价或互不蕴含。
- 两文均只读指定段落，未分发全文；本库推导独立使用 SG-06 Picone 链与 SG-08 新模块的等式版恒等式。

## 6. 未闭项（最新）

- 层 2b / 层 3 严格性（见 §4）。
- 点源光锥与紧类空超曲面两个分支的预算版本（本轮只推进曲面分支）。
- 与本预算条件的正定/最优阈值问题；`R` 的统一有界性（不假设、不研究）。
- C² 正则性、Einstein/物质桥、光锥文字与 `IsReconvergingDir` 的完整等价、与上文文献条件的精确蕴含关系。
- 一般无 edge 推广等（沿用 SG-04/05/06 清单）。

## 7. 证据边界

- 本包是**提交方自审**，未经外部静态复核，未经独立内核复验或隔离重建；`logs/sg08_run1/` 是增量构建（不清缓存），不是隔离重建。
- 包内日志是本机真实运行结果（完整标准输出、真实退出码、源码 pre/post 哈希）；包外 receipt 记录 ZIP hash 与本地保存时间。
- `E(0,1)` 是真实积分，未给数值；`2R` 是局部退化位置的界，不是不完备端点的统一上界。
- 本轮未读取、运行或写入其他工程；未 push、未上传、未建 Proposal、未 Submit/Confirm。

## 8. 验证（最终运行 `logs/sg08_run1/`）

- 验证源码点 `c4dde2f8b14165ed4fd999aa656e801a90f3ceed`（`logs/sg08_run1/RUN_INFO.txt` 记 `git_head=c4dde2f…`）；`RUN VERDICT: PASS`，
  `EXIT_CODES.txt` 共 237 条 `OK`、无 `UNEXPECTED`/`ERROR_IN_LOG`。源码 pre/post 哈希一致（`SOURCE_IDENTITY.txt`：`sources unchanged during run`）。
- 工具链与包版本：`versions.txt`、`package_revs.txt`（Lean 4.33.1，Mathlib `0df444a3…`；三锁未改）。
- 模块覆盖：导入闭包（去根）105 个模块，与 `SingularityLab/**/*.lean` 集合精确一致（`module_coverage 105 modules OK`）。
- 构建：`lake build --no-build Mathlib` 与 `lake build SingularityLab` 均退出 0（`Build completed successfully (8812 jobs)`）；增量构建，未清缓存，非隔离重建。
- 逐模块 fresh elaboration：205 个 `elab_*` 步骤（根 + 105 个模块及其控制文件）全部退出 0；`elab_logs_with_error_or_warning 0`（无 error、无 warning）。
- 全库审计 `audit`：`SG-AUDIT PASS`（106 个 `SingularityLab` 模块、**3294** 个常量，含 private 与生成项；2509 个公开列出），
  `SG-ELISIONS`（109 个公开常量默认打印含 `⋯`：103 仅证明参数、6 深层项截断并已记录深层打印，`unresolved after pp.proofs: []`），
  `SG-AUDIT-LOCAL PASS`（审计文件自身 22 个常量，无 axiom 声明）。
- 依赖审计 `#sg08_dep_check`：`SG-DEP PASS` — tier A **109** 个常量（4 个新模块除比较/严格性语句外的全部常量）避开 **26** 个禁项
  （`RicciConvergence`/`TimelikeRicciConvergence`/`NullRicciConvergence`/`ricciConvergence_iff_timelike`、6 个点态⇒平均捷径、
  `NullHalfLinePlateauAverage` 及其 15 个退出/聚焦/HP 后代）；tier B **9** 个比较/严格性语句避开 10 个点态/捷径常量；**19 个正对照**全部命中
  （`index_eq_picone`、`indexForm`、`halfQ`、`tidalA_trace_null`、`jacobiMatA`、`matA_zero`、`secondFFv_symm`、`exit_of_screen_degenerate`、
  `isCompact_EFut_trapped_of_exit`、`hawking_penrose`、`NullPlateauAverage`、`TimelikePlateauAverage`、`allCausalGeodesicsConjugate_of_fullavg`、
  `exists_incomplete_end`、旧半线根 `incomplete_of_trappedSurface_halfavg`、`NullHalfLinePlateauAverage`、真实 ODE）；
  `SG-DEP-PRIVATE PASS`（模块归属遍历 7 个工程常量含 1 个命名空间外，命名空间前缀遍历 6 个：模块归属遍历确实穿透 private）。
- 旧审计回归：`audit_sg07_regression`（SG-07 全库审计 + 其依赖检查）与 `audit_sg06_regression` 均退出 0 且 PASS 行齐全。
- 导入控制正负：`import_control`（SG-06）、`import_control_sg07`（SG-07）、`import_control_sg08`（只导入 `MatrixODE.PlateauBudget` 即见预算定理、精确恒等式与谓词，
  且 `Geometry.NullPlateauBudget`、`Geometry.SurfaceBudgetHP`、`MatrixODE.PlateauBudgetControls` **不在**闭包内，曲面预算谓词不可见）全 PASS；
  三个负控制均**恰好 1 个** error 且落在目标 unknown identifier 上（SG-08 的目标为 `LorentzSpacetime.TrappedSurfaceFiniteBudget`）。
- 身份脚本 git 失败关闭：`identity_git_negative_control` PASS（`git rev-parse <无效 ref>` 退出 **128**；经 fail-closed 包装的脚本退出 **3**，非零）。
- 其它控制：`chain_noConfusion` 无省略；`autoImplicit_negative_control` 恰在两处目标失败；SG-04 `expected_failure_generic` 恰停在 `⊢ minkowskiSpacetime.CausalGeneric`；
  `forbidden_scan`（115 个 Lean 文件，嵌套注释/字符串感知）退出 0；`oleans.sha256` 记录全部工程 olean 哈希。
- 类型附录 `notes/SG_08_TYPES.md`（3849 行）由 `python3 -I scripts/gen_types_appendix_sg08.py logs/sg08_run1/audit.log` 逐字生成：
  SG-08 四个新模块全部公开声明的类型/公理/`⋯` 分类、全库省略号逐项表、依赖检查原文、三个新谓词的完整 `#print`、主根/退出/矩阵层主引理的 `pp.all` 类型。
- 身份检查 `review/SG08_IDENTITY_CHECKS.txt`（`python3 -I scripts/sg08_identity.py logs/sg07_run1/audit.log logs/sg08_run1/audit.log c4dde2f logs/sg06_run2/audit.log`）：
  `IDENTITY VERDICT: PASS` — 三锁 diff 为空；SG-01…SG-07 全部审计/控制文件 diff 为空；**0** 个既有库模块有代码改动（`SingularityLab.lean` 仅追加 4 行 import）；
  SG-07 审计 **2416** 个公开名打印类型**全部不变**、0 缺失，新增 **89** 个（SG-08 的 4 个新模块，含生成项）；单模块可见性对 SG-07（2416 名）与 SG-06（2222 名）均 **0 违例**、0 声明模块迁移。
- diff 与重放 `review/SG08_SOURCE_DIFF.patch`（13 个路径）+ `review/SG08_DIFF_STAT.txt`、`review/SG08_GIT_LOG.txt`、`review/SG08_DOCS_DIFF.patch`；
  `review/SG08_DIFF_REPLAY_CHECK.txt`：`RESULT: IDENTICAL (patched base tree == target tree, 161 files)`，补丁 sha256 `8774de0b…16d696`。
- **证据边界**：以上为本机真实运行输出（完整标准输出 + 真实退出码 + 源码前后哈希），但**不是**独立外部复核，也**不是**隔离重建或脱离缓存的独立构建；
  `2456`/`3294`/`109`/`89` 等数字均取自本次实际日志，未沿用旧轮数字。
