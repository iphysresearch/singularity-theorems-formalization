# SG-02 审阅包（真实沿线几何与聚焦桥）

> **历史文档（2026-10-28）**：本包描述的是 SG-02 前段检查点（`5b10c29`/`2ca0f60`）。其 §0 所列未闭项 1–4 已在
> 2026-10-29 收束中闭合，最新状态见 `notes/SG_02_CLOSEOUT_REVIEW_PACKET.md`。术语更正：本包中的“测地线跨图拼接”指
> `IsSpacetimeGeodesic.chart`（chart transport，只运输一条已给曲线），不是沿线对象的存在性/拼接。

日期：2026-10-28（Asia/Shanghai）。分支 `singularity-lab`（本地，无 remote，无 push）。
冻结契约：`/home/disk/lean-work/SingularityLab-SG01-Review-and-SG02-20261028/SG02_MATH_CONTRACT.md`；
任务书：同目录 `SG_02_CC.md`。SG-01 的四个 Scalar 模块冻结未改（`git diff 74858c3 -- SingularityLab/Scalar/{BudgetFocusing,ClassicalLimit,Example,ThetaBridge}.lean` 为空）。

完整类型：`notes/SG_02_TYPES.md`（SG-02 新增模块全部公开声明，由最终审计日志自动生成）；
任务书要求单独打印的声明（区间端点、最大性、类光商、焦点边界）：`notes/SG_02_SELECTED_TYPES.md`。
最终验证运行：`logs/sg02_run2/`（见 §8）。

## 0. 结论先行

**本轮状态：SG-02 部分完成。** A–F 的数学内容（度规→联络→曲率→测地线→Jacobi→矩阵 Riccati / 两支
Raychaudhuri → 振幅与局部预算 → 点共轭（类时/类光）/ 类空超曲面焦点 → 指标形式（类时/类光 screen/超曲面初端）
→ Minkowski 控制例）全部在 Lean 中证明，公理闭包 ⊆ {propext, Classical.choice, Quot.sound}，无 sorry/axiom。
几何层先在坐标开集上实施（`LorentzMetric`），再证明换图协变（`ChartMap`），并以 Mathlib `ChartedSpace`
建立 `LorentzSpacetime`（光滑图册、无边界、Hausdorff、第二可数、4 维、图间相容度规、时间定向），证明图间
曲率/Ricci/测地线变换律与**测地线跨图拼接**（`IsSpacetimeGeodesic.chart`），Minkowski 为其实例。
**未闭**（不宣称完成）：

1. 流形层只做到：度规/曲率/Ricci/测地线的图间一致与测地线跨图拼接。Jacobi 场、平行标架、潮汐矩阵、
   Raychaudhuri 与预算聚焦等**沿线量**仍以“单个坐标图内成立 + 换图协变（`tidal_pullback`、`jacobiMat_pullback`）”
   的形式给出；没有把它们定义为流形上切丛截面并跨图拼接；预算聚焦定理要求所用闭区间落在一个坐标图内。
   时间定向已作为结构数据给出，但本轮结论都不使用它。
2. 指标形式与“曲线长度二阶变分”的桥：未证明，因此**不宣称几何非极大性**；已证的是指标形式的几何定义、
   帧无关、Jacobi 分部积分、Picone、无共轭/焦点时非负（含点源奇异端点）、负值 ⇒ 共轭点/焦点。
3. 余维 2 / 类光法向的子流形初值（陷获面一类，SG-04 需要）：未做；类空超曲面（类时法向）已完成。
4. `exists_jacobi` 给出 Jacobi **方程**解的存在；逆命题“每个 Jacobi 场/每组焦点初值来自某个显式测地变分”
   （需要测地线对初值的光滑依赖）未形式化。焦点按 O'Neill 10.29–10.31 的标准定义（子流形边界数据的 Jacobi 场）
   给出；“法指数映射临界点”刻画未形式化。
5. 正则性：全部为光滑版（度规 `C^∞`，测地变分 `C³`），**未**达到原文 C² 精度。

SG-03（全局因果）、SG-04（原三分支与全线聚焦组合）、SG-05（预算判据全局接入与新颖性）均未开始，
本包任何结论都不是奇异性定理或测地不完备结论。

## 1. 模块与契约对照

| 契约 | 模块（新增） | 关键声明 | 状态 |
|---|---|---|---|
| A 签名 | `Geometry/Lorentz.lean` | `IsLorentzian`；`negIndex_le_one`、`negIndex_ge_one`（负惯性指数恰为 1）；`pos_of_perp_timelike`；`nonneg_of_perp_null`、`eq_smul_of_perp_null`、`pos_of_perp_null_not_mem`（screen 商正定）；`isInvertible`（非退化） | 已证 |
| A 联络 | `Geometry/LeviCivita.lean` | `LorentzMetric`（坐标局部）；`Γ` 由 Koszul 公式+度规求逆**构造**；`g_Γ`、`Γ_symm`（无挠）、`compat`（相容）、`Γ_unique`（唯一）、`contDiffAt_Γ` | 已证 |
| A 曲率 | `Geometry/Curvature.lean` | `riem`；`riem_eq_nabla`（冻结约定 `R(X,Y)Z=∇X∇YZ−∇Y∇XZ−∇[X,Y]Z`，`[X,Y]` 为 Mathlib `VectorField.lieBracket`）；`ricci := trace (u ↦ R(u,v)w)`；`bianchi`、`g_riem_antisymm`、`Rm_pair` | 已证 |
| A 曲线/测地线 | `Geometry/Curve.lean`、`Geometry/Reparam.lean`、`Analysis/LinearODE.lean` | `covD`；`hasDerivAt_g_along`（乘积/度规求导规则）；`IsGeodesic`（非空开连通区间）；`exists_geodesic`、`IsGeodesic.eqOn`（局部存在/唯一）；`IsMaximalGeodesic`、`exists_maximal_geodesic`（同一仿射参数、同一初值的区间扩张意义下最大，相对坐标域）；`exists_parallel`；`IsGeodesic.deriv_ne_zero`（类光切向非零）；`exists_unit_reparam`（类时可单位化） | 已证（坐标局部） |
| A 换图 | `Geometry/ChartChange.lean` | `pullback`（拉回仍为 Lorentz 度规）；`Γ_pullback`；`covD_pullback`；`isGeodesic_comp`；`riem_pullback`；`ricci_pullback`；`tidal_pullback`；`jacobiMat_pullback` | 已证 |
| A 时空/拼接 | `Geometry/Spacetime.lean` | `LorentzSpacetime`；`transition_isInvertible`；`Γ_eq_of_eqOn`、`riem_eq_of_eqOn`；`geodesic_transition`、`riem_transition`、`ricci_transition`；`IsSpacetimeGeodesic`、`IsSpacetimeGeodesic.chart`（跨图拼接）；`minkowskiSpacetime` | 已证；沿线量多图版本未建（§0-1） |
| B Jacobi | `Analysis/Partial.lean`、`Geometry/Jacobi.lean` | `IsJacobiField`（`D²J + R(J,T)T = 0`）；`IsGeodesicVariation.jacobi`（**测地变分推出 Jacobi 方程**，用三阶偏导交换）；`covD_variation_symm`（`D_t∂_sF = D_s∂_tF`）；`exists_jacobi` | 已证 |
| B 标架 | `Geometry/Frame.lean`、`Geometry/FrameExist.lean`、`Geometry/FrameChange.lean` | `tidal`（`K_ij=g(E_i,R(E_j,T)T)`，完整 K）；`tidal_symm`；`tidal_trace_timelike`、`tidal_trace_null`（`tr K = Ric`，d=dim−1 / dim−2）；`jacobi_matrix_timelike`、`jacobi_matrix_null`（`A''=−KA`）；`exists_timelike_frame`、`exists_null_frame`、`exists_orthonormal_perp_timelike`、`exists_null_frame_at`；`riem_null_well_defined`；`frameChange_timelike`、`frameChange_null`、`det_zero_iff_of_frameChange`、`invariants_of_frameChange` | 已证 |
| C 矩阵层 | `MatrixODE/Calculus.lean`、`MatrixODE/Riccati.lean` | `HasMDerivAt.det`（Jacobi 公式）、`HasMDerivAt.inv`；`riccati`；`wronskian_hasMDerivAt`、`wronskian_const`、`B_symm`；`trace_shear`、`trace_sq_eq`；`raychaudhuri`（一般 d）；`theta_frame_change`、`shear_frame_change` | 已证（标为矩阵层） |
| C 几何 Raychaudhuri | `Geometry/Raychaudhuri.lean` | `raychaudhuri_timelike`（`θ'=−θ²/d−‖Σ‖²−Ric(T,T)`）、`raychaudhuri_timelike_four`（1/3）；`raychaudhuri_null`、`raychaudhuri_null_four`（1/2）；`scalar_bridge_timelike`（SG-01 `ThetaBridge` 中 `σsq := ‖Σ‖²_F`、`R := Ric(T,T)` 的实例化） | 已证 |
| D1 振幅 | `MatrixODE/Amplitude.lean` | `amplitude`（`exp(log r / d)`）；`amplitude_pos`、`amplitude_self`、`amplitude_eq_rpow`、`amplitude_pow`；`hasDerivAt_det_theta`；`hasDerivAt_amplitude`（`W'=Wθ/d`）；`theta_eq_amplitude`（`θ=dW'/W`）；`hasDerivAt_amplitude_deriv`（`W''=−(Ric+‖Σ‖²)W/d`） | 已证（仅分支 `r>0` 上求导） |
| D2 局部预算 | `Scalar/LocalBudget.lean`（新模块，路线 1） | `budget_no_positive`、`budget_focusing_local`（仅 `[t₀,t₁]` 上的 within 导数） | 已证；旧 SG-01 定理不变 |
| D2/D3 组合 | `MatrixODE/Amplitude.lean`、`Geometry/Raychaudhuri.lean` | `matrix_budget_focusing`；`focusing_timelike`、`focusing_null`；`degenerate_timelike`、`degenerate_null` | 已证 |
| D3 点共轭 | `Geometry/Conjugate.lean`、`Geometry/ConjugateNull.lean` | `IsConjugate`（测地线、`a,b ∈ S`、`a < b`）；`wronskian_point_source`；`conjugate_of_det_zero`、`conjugate_of_budget`（在点源后的非退化时刻 `t₁ > a` 重新归一化）；`isJacobiField_tangent`、`conjugate_of_det_zero_null`（减去切向 Jacobi 场，非 `J=fk` 伪共轭）、`conjugate_of_budget_null` | 已证 |
| D3 子流形焦点 | `Geometry/Focal.lean` | `HypersurfacePatch`（浸入、余维 1、单位类时法向）；`weingarten`、`secondFF`；`secondFF_symm`、`weingarten_perp`、`weingarten_secondFF`、`weingarten_symm`；`normal_variation_data`（法测地变分 ⇒ `J(0)=Dφu`、`DJ(0)=Su`）；`IsFocalTensor`；`wronskian_focal`；`theta_focal`；`IsFocal`（测地线、`t₀<b`、初始位置/速度）、`focal_of_det_zero`、`focal_of_budget`、`focal_of_budget_secondFF` | 已证（类空超曲面） |
| E 指标形式 | `MatrixODE/IndexForm.lean`、`Geometry/IndexForm.lean`、`Geometry/IndexFormExtra.lean` | `picone`；`index_eq_picone`、`index_nonneg_regular`；`index_nonneg_point_source`（点源奇异端点极限）；`det_zero_of_index_neg`；`indexGeom`、`index_integrand_frame`、`indexGeom_eq_frame`（帧无关）；`jacobi_ibp`；`conjugate_of_index_neg`；类光：`covD_add_tangent`、`indexIntegrandGeom_quotient`、`indexGeom_quotient`（screen 商，整区间）、`index_integrand_frame_null`、`conjugate_of_index_neg_null`、`conjugate_of_index_neg_null_quot`（端点只需属于 `span k`）；超曲面初端：`index_focal_nonneg`、`focal_of_index_neg`（`I(X) − II(w,w)`） | 已证；二阶变分桥未建 |
| F 控制例 | `Geometry/Minkowski.lean` | `eta_isLorentzian`；`minkowski_Γ`、`minkowski_riem`；`geodesic_timeline`、`maximal_timeline`；`variation_timelike`（Jacobi 场来自显式测地变分）；`tidal_timeline_zero`；`jacobiMat_timelike`（`diag(1−t,1,1)`）、`jacobiMat_timelike_zero`、`wronskian_timelike_zero`、`det_timelike`、`first_degeneration_timelike`、`theta_timelike`、`theta_timelike_tendsto`、`amplitude_timelike_cube`、`amplitude_timelike_rpow`、`no_C1_extension_timelike`；类光同名 `*_null`（d=2，含 `amplitude_null_rpow`、`tidal_nullline_zero`）；`minkowskiSpacetime` | 已证 |

## 2. 约定与符号字典

| 契约符号 | Lean | 说明 |
|---|---|---|
| 签名 (-+++) | `IsLorentzian` | 对称 + 存在 `e₀`：`b e₀ e₀<0` 且 `e₀⊥` 正定；负惯性指数=1 由 `negIndex_le_one`/`negIndex_ge_one` 证明 |
| 时空（坐标局部） | `LorentzMetric E`：`U` 开、`g : E → E →L E →L ℝ`、`ContDiffOn ℝ ⊤ g U`、`∀ x ∈ U, IsLorentzian (g x)` | 4 维由 `Module.finrank ℝ E = 4` 显式加入（`*_four` 定理、Minkowski） |
| `∇`、Γ | `M.Γ x u v`；`M.nabla X Z x = DZ(X) + Γ(X,Z)` | Koszul：`g(Γ(u,v),w) = ½(Dg u v w + Dg v u w − Dg w u v)` |
| `R(X,Y)Z` | `M.riem x u v w = DΓ(u)(v,w) − DΓ(v)(u,w) + Γ(u,Γ(v,w)) − Γ(v,Γ(u,w))` | `riem_eq_nabla` 证明它就是冻结的 `∇X∇YZ−∇Y∇XZ−∇[X,Y]Z` |
| `Ric(Y,Z)` | `M.ricci x v w = trace (u ↦ R(u,v)w)` | 与契约 `tr K = Ric(T,T)` 的对应：`tidal_trace_timelike/null` |
| `D_t` | `M.covD γ V t = V'(t) + Γ(γ t)(γ'(t), V t)` | 定理中都附带可微性前提 |
| 测地线 | `IsGeodesic γ I`：`I` 开、连通、非空，`γ'' = −Γ(γ',γ')` | `covD_velocity` |
| Jacobi 方程 | `IsJacobiField`：`D_t²J + R(J,T)T = 0` | 符号与契约一致：变分推出 `D²J = R(T,J)T = −R(J,T)T` |
| `K_ij` | `M.tidal γ e t i j = g(e_i, R(e_j,γ')γ')` | 完整矩阵（含 Weyl 部分），非仅其迹 |
| `A`, `A'` | `jacobiMat`（`g(e_i,J_j)`）、`jacobiMat'`（`g(e_i,D_tJ_j)`） | `A'=P`、`P'=−KA` 是定理 |
| `B`, `θ`, `Σ` | `expTensor A P = P A⁻¹`、`theta = tr B`、`shear = B − (θ/d) I`、`frobSq` | 只在 `det A ≠ 0` 处求导 |
| Wronskian | `wronskian A P = AᵀP − PᵀA` | 守恒需 `Kᵀ=K`（由曲率对称性） |
| `W` | `amplitude d A t₀ t = exp(log(det A t / det A t₀)/d)` | 分支 `r>0` 上 `= r^{1/d}` |
| 形算子 | `HypersurfacePatch.weingarten y u = ∇_{Dφu} N`；`secondFF y u v = g(N, ∇_{Dφu}Dφv)` | `g(Su, Dφv) = −II(u,v)`；`θ(0)= tr S = −Σ II(u_j,u_j)` |
| 指标形式 | `indexGeom γ X a b = ∫ (g(DX,DX) − g(R(X,T)T,X))`；矩阵层 `indexForm` | 点-点端点；子流形初端边界项 `−⟨B(a)V,V⟩` 见 `index_eq_picone` |

原文对应（只作来源定位，未逐字校勘）：p.533 正则性约定；p.535–536 共轭点与极大性（(2.8)/(2.9)）；
p.539–540 曲率号与 Ricci 汇聚；p.541 congruence、Riccati、θ、W（(3.15)–(3.18)）；p.542 聚焦论证与类光 Sachs 对应。
本轮的符号以冻结契约的 (-+++) 与 R 槽顺序为准，未就原文符号另行证明对应（原文符号映射待 SG-04 组合时核对）。

## 3. 几何前提来自何处（逐项）

- 度规光滑、对称、Lorentz 签名：`LorentzMetric` 字段（标准几何输入，允许）。
- 非退化、`T⊥` 正定、screen 商正定：由签名**证明**（`Lorentz.lean`）。
- Γ、无挠、相容、唯一、光滑：**构造并证明**（`LeviCivita.lean`）。
- 曲率对称性（反对称、Bianchi、度规反对称、对称对）：**证明**（`Curvature.lean`）；不是任何结构字段。
- 测地方程：`IsGeodesic` 字段（测地线的定义）；Jacobi 方程：由变分**证明**（`IsGeodesicVariation.jacobi`），
  `IsGeodesicVariation` 只要求 `F ∈ C³` 与各切片满足测地方程。
- 标架：`IsTimelikeFrame`/`IsNullFrame` 字段为“平行 + 正交归一”（标架定义）；存在性由初始正交基 + 平行输运**证明**。
- `A''=−KA`、`K` 对称、`tr K = Ric`、Riccati、Wronskian 守恒、Raychaudhuri：全部为**定理**。
- 零初始 Wronskian 的几何来源：点源 `wronskian_point_source`、超曲面 `wronskian_focal`（形算子对称）、Minkowski `wronskian_*_zero`。
- 预算前提 `Ric ≥ −d a`、`θ(t₀) = −dκ`、`∫a<κ`、`(κ−∫a)(t₁−t₀) ≥ 1`：定理的显式假设（与契约 D3 一致）。

## 4. D2：处理 SG-01 全实轴 C² 前提

采用路线 1：新模块 `Scalar/LocalBudget.lean` 证明 `budget_no_positive`，只用 `[t₀,t₁]` 上的
`HasDerivWithinAt`、`W''` 在闭区间上连续与 FTC；`matrix_budget_focusing` 以“反设 `(t₀,t₁]` 无退化”开始，
由介值定理得 `det A/det A(t₀) > 0` 于整个闭区间，在该分支上构造 `W` 并调用局部定理。
**正则性来自“反设无焦点”**，不要求 `W` 越过焦点仍 `C²`；Minkowski 控制例证明一般情形下这种延拓确实不存在
（`no_C1_extension_timelike/null`）。旧 SG-01 定理与证明原样保留。

## 5. F：Minkowski 控制例

`minkowski` 为 `ℝ⁴` 上 `η = diag(−1,1,1,1)`（`U = ℝ⁴`），`Γ = 0`、`R = 0` 由一般构造算出（非人为设定）。
类时：`γ(t)=t e₀`，`e_i = e_{i+1}`，`J₀=(1−t)e₁`、`J₁=e₂`、`J₂=e₃` 各由显式测地变分 `F(s,t)=t e₀+sJ_j(t)` 产生
（`variation_timelike`）；`A=diag(1−t,1,1)`、`A(0)=I`、Wronskian(0)=0、`det A = 1−t`、首次退化 `t=1`；
`t<1` 时 `W³=1−t`、`W=(1−t)^{1/3}`、`θ=−1/(1−t)`、`W'=−1/(3W²)`；**不存在在 1 处 C¹ 且在左邻域等于 `W` 的函数**；
而 `γ` 在全体 `ℝ` 上满足测地方程（`geodesic_timeline`、`maximal_timeline`），穿过 `t=1` 继续。
类光（d=2）同样：`k=e₀+e₁`、`l=(e₀−e₁)/2`、screen `(e₂,e₃)`、`A=diag(1−t,1)`、`W²=1−t`。
结论：张架退化（焦散）与测地不完备是两回事；本例不涉及任何能量条件或全局结论。

## 6. 审计、证据与复现

见 §8 表；全部声明（新旧模块）都在 `audit/SG02Audit.lean` 的 `#sg_audit` 中逐个打印类型并检查公理闭包。

## 7. 审阅

集中只读 Codex 审阅：第 1 轮按真实子块拆为 3 块（全部 SG-02 库源码与审计/验证脚本全文内联，见记录中的覆盖表）；
第 2 轮对审阅后改动做补充审阅（新增/改动模块全文 + 其余 diff）。原文 `review/sg02/CODEX_PART{1,2,3,4}.md`，
输入及 SHA-256 `review/sg02/INPUT_*`、`INPUT_SHA256.txt`，逐条处置 `review/sg02/CODEX_SG02_REVIEW_RECORD.md`
（第 1 轮摘要 `ROUND1_DISPOSITION.md`）。两轮审阅的总体结论都是：可作为光滑、坐标局部（附换图与图册层测地线）的
SG-02 检查点，**不能**验收为契约 A–F 的完整 SG-02——本包据此只报告“部分完成”，未闭项见 §0。

## 8. 验证运行

`scripts/sg02_verify.sh <tag>`：不清除本项目 `.lake/build`（任务书：不反复清空已通过的 SG-01），改为
（i）`lake build SingularityLab`（增量）；（ii）对导入闭包中**每个**项目模块（`scripts/sg02_closure.py` 由源码 import 求得）
单独运行 `lake env lean -DautoImplicit=false <file>`（以已构建的依赖 olean 为输入，对该文件完整 elaboration）；
（iii）全库审计 `audit/SG02Audit.lean`；（iv）autoImplicit 负对照；（v）注释感知禁项扫描；（vi）运行前后源码哈希。

最终运行：`logs/sg02_run2/`（Git HEAD `5b10c29`，运行时工作区干净（仅新建该日志目录）；`RUN VERDICT: PASS`；源码前后一致）。
较早的 `logs/sg02_run1/`（HEAD `b3f71e8`，第 2 轮审阅修正之前）亦为 PASS，保留作历史。

| 步骤 | 退出码（期望） |
|---|---|
| `lake build --no-build Mathlib` | 0（0） |
| `lake build SingularityLab`（增量，`Build completed successfully (8737 jobs)`；8737 为含上游缓存的作业数，不是本项目模块数） | 0（0） |
| 闭包 31 个项目模块逐个 `lake env lean -DautoImplicit=false`（`module_elab_summary.txt`；无 error/warning：`elab_with_diagnostics.txt` 为空） | 31 × 0（0） |
| 审计 `SG-AUDIT PASS: 938 constants checked (645 public listed)` + `SG-AUDIT-LOCAL PASS`；101 条 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]` | 0（0） |
| autoImplicit 负对照 | 1（1） |
| 禁项扫描（33 个文件：库 31 + 两个审计文件，0 发现） | 0（0） |

项目模块闭包（31）：根、`Env.AutoImplicitOff`、4 个冻结 Scalar 模块、`Scalar.LocalBudget`、`Analysis.{LinearODE,Partial}`、
`MatrixODE.{Calculus,Riccati,Amplitude,IndexForm}`、`Geometry.{Lorentz,LeviCivita,Curvature,Curve,Reparam,Jacobi,Frame,FrameExist,
FrameChange,Raychaudhuri,Conjugate,ConjugateNull,Focal,IndexForm,IndexFormExtra,Minkowski,ChartChange,Spacetime}`。
新增库中**全部**声明都在 `#sg_audit` 中（它枚举所有 `SingularityLab.*` 模块的常量）：SG-02 新增 582 个公开声明的完整类型见
`notes/SG_02_TYPES.md`，加上 SG-01 的 63 个共 645；内部辅助常量（如 `match`/`proof_` 生成项）只检查公理闭包，不逐条打印。

依赖：9 个包 HEAD 与 manifest 一致；`mathlib dirty=1` 的唯一条目是本轮一次误操作留下的未跟踪目录
`.lake/packages/mathlib/SingularityLab/`（本项目早期草稿副本；删除命令被 auto-mode 拦截，未强行处理），
无任何 Mathlib 跟踪文件被改，详见 `logs/SG02_incident_mathlib_cwd.txt`。

## 9. 不宣称事项

- 不宣称完整 Hawking–Penrose 定理、任何测地不完备结论、全局因果结论或科学新颖性。
- 不宣称几何非极大性（二阶变分桥未建）。
- 焦散（Jacobi 张架退化、θ → −∞、W 无 C¹ 延拓）与测地不完备是两回事：Minkowski 控制例中二者明确分离。
- 坐标局部结果的流形层推广只到 §0-1 所述范围。
- 本轮仅本地研发：无上传、无 push、无 Proposal、无 Confirm/Submit；未读取账户凭据；未写 Atlas。
