# SG-16 复核包：绝对可积共同域内的精确 ANEC 字典与当前半线条件判别

有效运行 `sg16_run1`：`FINAL VERDICT: PASS (steps + structure)`（201 步 0 例外；151 个闭包模块各 1 条 elaboration、0 error/warning；结构检查 0 失败）。
V=`0b87671`（`RUN_INFO.txt` 的 `git_head` 同此）；N、D 见 HANDOFF。任务书：`/home/disk/lean-work/SingularityLab-SG15-Review-and-SG16-20261102/SG16_CONTRACT.md`。

## 1. 合同逐项映射（合同行号见 `notes/SG16_DIGEST.md`）

| 合同条款 | 实际结论（源码点） | 证据 |
|---|---|---|
| §2.1 实数极限 | `MatrixODE.tendsto_plateauQ`、`tendsto_halfQ`、`tendsto_halfQ_refl`：`Filter.atTop : Filter ℝ` 上的完整 `Tendsto`；旧间��积分经 `plateauQ_eq_integral`/`halfQ_eq_setIntegral` 识别为 `univ`/`Ioi a` 集合积分（窗外权 0，`bumpAt_eq_zero`），以 `‖r‖` 支配收敛 | `audit.log` 正对照：`tendsto_integral_filter_of_dominated_convergence`、`bumpAt_eq_one`、`bumpAt_eq_zero`、`intervalIntegral.integral_of_le`、`setIntegral_eq_integral_of_forall_compl_eq_zero`、`setIntegral_eq_of_subset_of_forall_sdiff_eq_zero` |
| 反射到 `Iic` | `futurePart_neg`：`∫_{(a,∞)} r(−x) = ∫_{(−∞,a]} r` 经 `integral_comp_neg_Ioi`（无端点近似） | 正对照 `integral_comp_neg_Ioi` |
| §1 端点分割 | `total_eq_pastPart_add_futurePart`（`integral_add_compl` + `compl_Iic`） | 同 |
| §2.2 四个 iff | `plateauAverageNonneg_iff`、`forwardHalfPlateauAverage_iff`、`twoSidedHalfPlateauAverage_iff`、`twoSidedHalfPlateauAverage_iff_past_le_total`；由 `nonneg_iff_of_tendsto` 直接展开原 ε/R₀/全部大 R 量词，阈值为每起点 `max 1 R₁`，不设统一 R₀ | `audit/SG16Expected.lean` 42 条精确类型 |
| §2.3 零总量 | `twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero`：夹逼得全部 past 积分 0 → `intervalIntegral.integral_Iic_sub_Iic` 得每段积分 0 → `Continuous.integral_hasStrictDerivAt` 逐点 `r t = 0`（不是 a.e.） | 正对照 FTC、`integral_Iic_sub_Iic`、`twoSidedHalfPlateauAverage_of_nonneg`（反向） |
| §3 任意 S 桥 | `Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg`（`TimelikeRicL1`）、`nullPlateauAverage_iff_nullRicNonneg`（`NullRicL1`）、`nullHalfLinePlateauAverage_iff_parts`/`_iff_past_le_total`、`new_iff_ricci_integrals`、`nullHalf_implies_nullRicNonneg`；量词与原定义逐字相同（`IsSpacetimeGeodesic G univ`、future `TCone`/`CCone`、`gA = 0`） | 依赖审计：13 条桥不达任何平面波对象/profile（模型独立）、不达 HP 定理 |
| 沿线零总量 | `ricA_eq_zero_of_nullHalf_of_total_eq_zero`：只用 `continuous_ricA_null` 得该线 Ric 收缩逐点为 0；不推出潮汐矩阵/Riemann/Weyl/genericity | 正对照 `continuous_ricA_null` |
| §3 物质 null ANEC | `integrable_ricA_iff_integrable_fluxT_null`、`setIntegral_ricA_eq_kappa_fluxT_null`（任意集合 s）、`nullRicL1_iff_nullFluxL1`、`nullPlateauAverage_iff_matterANEC`、`nullHalfLinePlateauAverage_iff_matterParts`；κ>0、任意 Λ；复用旧点态恒等式 `fluxT_eq_ricA_null_pointwise`，T 不由 Ricci 定义 | 正对照 `fluxT_eq_ricA_null_pointwise`、`EinsteinEquation` |
| §4 全部完整测地线 L¹ | `PlaneWave.ricA_integrable_total`（∃c b：`ricA = c²q(cs+b)`、L¹、`total = |c|·total q`）；c=0 恒零单列，c≠0 经 `Integrable.comp_mul_left'` + `Measure.integral_comp_mul_left` + `integral_add_right_eq_self`；`ricL1` 给出两 L¹ 域 | 正对照 `ricA_affine`、仿射换元、`Integrable.comp_mul_left'` |
| §4.A q₃ | `total_plateau3`（= J，且 J ≥ 2 > 0 由 `two_le_integral_plateau`）、`pastPart_plateau3`、`twoSidedHalf_plateau3`（经一般分类）、`plateau3_new`、`plateau3_ricA_zero`（γT 与 γN 在 0 处 = −1）、`plateau3_not_ricciConvergence`、`plateau3_not_causalGeneric`、`plateau3_control` | 正对照 `two_le_integral_plateau`、`ricA_gamT/N`、`gamN_null`、`isMaximal_gamT/N`、`gamT_timelike`、`not_causalGeneric` |
| §4.B controlQ | `total_controlQ`（= J）、`futurePart_controlQ_three`（= −J，由旧 `halfQ_controlQ_three` 沿 `atTop` 取极限）、`controlQ_ricNonneg`、`controlQ_fullLine`（经一般桥）、`controlQ_not_nullHalfLinePlateauAverage`（实际 γN、起点 3、`ricA_gamN`）、`controlQ_separation` | 正对照同上 |
| §4.C q₀（可选） | `plateauDiff_control`：total 0、PAN 真、TwoSided 假（零总量刚性） | `twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero` |
| §6 完成标准 | 全部层级齐全；非 PARTIAL | 见下节 |

## 2. 依赖分层（`SG-DEP PASS`，91 常量 / 7 模块）

- 6 个标量定义/profile（`total`、`pastPart`、`futurePart`、`IsL1`、`plateau3`、`plateauDiff`）不达任何平均条件（`plateauQ`、`halfQ`、三个标量平均谓词）、时空平均/New/H 概念、`Filter.Tendsto`、HP 定理、任何 SG-16 定理。
- 7 个时空域定义（`TimelikeRicL1`、`NullRicL1`、三个 Ric 读数、`NullFluxL1`）另不达模型对象。
- 15 条标量结果不达任何时空对象或模型 profile；13 条任意 S 桥不达平面波对象/profile 与 HP 定理；43 条控制不达 HP 定理。
- 70 条正对照（见上表证据列）。私有/生成常量控制 PASS；`SG-AUDIT-LOCAL PASS`。
- 84 条新声明 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`；`sorryAx` 0 次；`SG-ELISIONS 156`（149 证明参数、7 深层截断、未解析 0）。

## 3. 身份（运行内 `identity.log`）

143/143 非 root 旧模块 blob 相同；root 仅 +7 imports；三锁与 CLAUDE 不变；SG-01…SG-15 audit/expected/import-control 不变；旧脚本 0 改动（除新增 `scripts/sg16_*` 与 `gen_types_appendix_sg16.py`）；旧 3609 不同公开名 0 类型变化/0 缺失/0 迁移，新增 89（84 条声明 + 5 条生成等式引理）；单模块可见性 3609/3449 均 0 缺失、0 迁移。`IDENTITY VERDICT: PASS`。

## 4. 期待类型的 checkpoint 纪律与 R1 修订

- C1（提交 `07eee86`，早于全部证明）：37 条 `example … : Prop := …`，`scratch/sg16_expected_types.lean`。
- R1（早于任何时空/物质/平面波证明；标量 T/P/Z 条目一字未改）：42 条。修订四点，均为**原稿写错**而非放宽目标：
  1. `new_iff_ricci_integrals` 原稿右端为 `timelikeRicNonneg ∧ nullRicPastNonneg ∧ nullRicNonneg`——`NullHalf` 对每条 null 线要求 future 半线也非负，且 `total ≥ 0` 推不出 future 半线非负；改为 `timelikeRicNonneg ∧ nullRicPastNonneg ∧ nullRicFutureNonneg`（新增定义 `nullRicFutureNonneg`）。
  2. 平面波 L¹ 引理原稿对任意光滑 `q` 断言 `Integrable (ricA G)`——假（`q = 1` 时 c≠0 分支不可积）；改为 `∃c b, … ∧ Integrable … ∧ total = |c|·total q`，并在无 `Integrable q` 处不作断言。
  3. controlQ 总量原稿写 `= ∫_{−2}^{7} controlQ`；实际支撑在 `[−2,7]`，其值与 `∫_{−2}^{2} φ = J` 相等，直接写 `total controlQ = total plateau`。
  4. 新增 null 线零总量刚性 `ricA_eq_zero_of_nullHalf_of_total_eq_zero`（合同 §2.3/§3 明确要求"零总量刚性可沿满足两侧半线条件的任意实际完整线应用"）、物质侧域 `NullFluxL1`。
- 生产定理在标量层比期待类型更弱假设（只需 `Integrable r`；`Continuous r` 只用于零总量刚性），`audit/SG16Expected.lean` 以精确类型检查（逐条应用生产定理），全 42 条编译通过。

## 5. 证据边界（如实）

- 本轮 ANEC 只指明确 L¹ 子域；不涵盖条件收敛 improper 积分、非绝对可积 liminf/mollifier（Fewster–Galloway 1012.6038v3 导言读法）、仅 achronal 版本、量子态定理、Tipler/Fewster 整套定理的假设包含关系。初等 L¹ 极限/primitive 结果不称首次、不称新颖。
- q₃、controlQ 平面波均 `¬CausalGeneric`（旧 `not_causalGeneric`，平行 null 线），是比较条件的实际模型检验，不是完整 H 联合见证；不关闭 P-07+。
- 沿线 Ric 收缩为零不推出全潮汐矩阵、Riemann 或 Weyl 为零，也不否定 genericity。
- timelike 侧 `∫Ric ≥ 0` 是 averaged timelike convergence，不是现代 AWEC（后者为 `∫T(u,u)`）；null 侧 Λ 消失、对 Λ 符号无限制。
- 未称独立内核复验或隔离重建（增量构建，未清缓存）。
