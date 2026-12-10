# SG-10 审阅包：实际 Einstein 方程—物质条件—有限预算 HP 桥

本文件写于文档冻结点 N 之前，随 N 封存；V=`6c5c9caeeac7288f4e3ef5a78d61f216f64403b8`（run `sg10_run2`，PASS）。

## 1. 合同映射

| 合同条目 | 实现位置 | 关键声明 |
|---|---|---|
| 10A 实际度规迹、Einstein 张量、完整方程 | `Geometry/EinsteinTrace`、`Geometry/StressTensor` | `traceG`、`ricciForm`、`scalarCurvature`、`einsteinForm`；`StressTensorField`、`traceT`、`chartScal`、`EinsteinEquation` |
| 10B 物质平均与几何平均等价 | `Geometry/MatterConvergence` | `TimelikeMatterPlateauAverage`、`NullMatterPlateauAverage`、`timelikeMatter_iff_timelikePlateau`、`nullMatter_iff_nullPlateau` |
| 10C 物质有限预算、三分支、对偶、有限端点 | `Geometry/MatterBudgetHP` | `matterIndexCost`、`hasMatterNullFiniteBudget`、`HPMatterBudgetTrappingCondition(Dual)`、`hawking_penrose_matterBudget(_dual)(_witness)` |
| 10D 四个独立 T 控制 + kinetic 代数桥 | `Geometry/MatterControls`、`Geometry/MatterKinetic` | `minkowski_EFE_gT`、`qTwo_EFE`、`trace_neq_diagSum`、`negDt_kappaZero_control`；`KineticEinsteinEquation` 及推论 |

红线核对：物质侧不出现「由 Ricci 倒定义 T」。审计中 `20 independent matter definitions avoid 5 Ricci constants`（`logs/sg10_run2/audit.log`，SG-DEP PASS 行），即 20 个物质定义对 5 个 Ricci 常量做依赖遍历，无一路径到达。EFE 是显式命题谓词 `EinsteinEquation : ℝ → ℝ → Prop`，不是 axiom。

## 2. 10A：实际度规迹与独立的应力张量场

`traceG x B = LinearMap.trace ℝ E ((g x).inverse ∘L B)`，逆取的是实际 `ContinuousLinearMap.inverse`，不是坐标对角和；`traceG_self_four` 给出四维类时单位向量迹为 −1。对一般可逆 `L` 有 `traceG_eq_pullForm`（同时 pullback 下不变），其证明主线是 `trace_conj_inv` 与 `trace_pullForm`。

`StressTensorField` 每图给一个对称双线性形式，并带真实 overlap 的 Jacobian pullback 相容条件；结构字段里没有 Ric、没有度规。`traceT`、`chartScal` 的图变换律 `traceT_transition`、`chartScal_transition` 是其可良定义性的实际内容。`chartEinstein` 同样带 `chartEinstein_transition`。

`EinsteinEquationAt T κ Λ e he y` 逐图陈述 `Ric − (Scal/2)g + Λg = κT`；`EinsteinEquation` 对所有图量化。由取迹得 `scalar_of_einsteinAt`：`Scal = 4Λ − κ trT`；`ricci_eq_traceReversed` 给出 `Ric = κ(T − trT·g/2) + Λg`；`einsteinAt_of_traceReversed` 是反向，即 trace reversal 与完整方程等价。

## 3. 10B：物质平均与几何平均

`TimelikeMatterPlateauAverage T κ Λ` 与 `NullMatterPlateauAverage T` 直接按 `T` 的表达式定义（`matterFormA`、`traceTA`、`fluxT`），不引用任何 Ricci 量。桥的方向性：

- 类时：`TimelikeMatterPlateauAverage.implies_timelikePlateauAverage` 只需完整方程，**不需要 κ>0**，因为两个平均的积分核只差一个在符号上已知的常因子；
- 类光：`nullMatter_iff_nullPlateau` 需要 `hκ : 0 < κ`，因为要从 `Ric(k,k)` 反推 `κ T(k,k)` 必须先除以正数；
- 反向 `TimelikePlateauAverage.implies_timelikeMatterPlateauAverage`、`NullPlateauAverage.implies_nullMatterPlateauAverage` 是同样的桥反读。

`einsteinEquation_rev_iff := Iff.rfl`：时间反演 `S.rev` 与 `S` 共用 chart 度规，因此对同一个 `T`、`κ`、`Λ` 直接成立，不取负物质、不取负 Λ。

## 4. 10C：物质有限预算 HP

`matterIndexCost d T κ γ a R = d·plateauEnergy a R − κ·halfQ (fluxT T γ) a R`。与 SG-09 的 `indexCost` 逐项对应，桥为 `matterIndexCost_eq_indexCost`（需 κ>0）与窗口版 `matterIndexCost_eq_indexCost_window`（只需窗口内的 EFE 与类光性，这是本轮修正的关键：旧版要求整条 ℝ 上类光，实际过强）。

窗口桥 `fluxT_eq_ricA_null_at`、`halfQ_fluxT_eq_window` 只在 `[a, a+R]` 内使用方程；物质点源引理 `conjugate_of_matterFiniteWindow_null_along`、`exists_conjugate_of_matterPointBudget_along`（两者均带显式上界）调用 SG-09 的 `conjugate_of_finiteWindow_null_along`，不重证共轭点存在性。

预算谓词的等价：`trappedSurfaceMatterBudget_iff`、`reconvergingMatterBudget_iff` 在完整方程与 κ>0 下与 SG-09 的 `TrappedSurfaceFiniteBudget`、`ReconvergingFiniteBudget` 一一对应；`reconvergingMatterBudget_rev_iff` 处理过去版本（用 `S.rev`）。单方向蕴含 `hasMatterNullFiniteBudget.implies`、`HasNullFiniteBudget.implies_matter`、`ReconvergingMatterBudget.implies`、`ReconvergingFiniteBudget.implies_matter` 各自独立成立，允许审阅方只取需要的方向。

三分支触发 `HPMatterBudgetTrappingCondition` 及其对偶 `...Dual` 依次涵盖 trapped surface、类光有限预算、再收敛预算；`.implies_finiteBudget` 把它们映到 SG-09 触发。

主根 `hawking_penrose_matterBudget` 与对偶根 `..._dual` 的证明体是两行转换：物质平均转成几何平均（10B）、物质触发转成 SG-09 触发（10C），然后调用 `hawking_penrose_finiteBudget(_dual)`。两个见证 `..._witness`、`..._dual_witness` 调用 `exists_incomplete_end`。**本层不重证不完备性**，这正是「桥」的准确含义。

## 5. 10D：四个独立控制与 kinetic 代数桥

- **控制 1（Minkowski，κ=Λ=1，T=g）**：`minkowski_EFE_gT` 用真实 `ricci = 0` 与独立指定的 `minkowskiT` 验证完整方程；`minkowski_traceG_eta` 得 `traceT = 4`；`minkowskiT_unit` 得单位类时 `T(u,u) = −1`；`minkowski_withLambda_contraction` 的正确收缩与 `minkowski_dropLambda_contraction`（删 Λ 项得到 `1 ≠ 0`）构成一对。
- **控制 2（q=2 平面波，κ=2、Λ=0、T=du⊗du）**：`qTwoT` 由坐标一形式 `cf 0 0` 独立构造；`qTwo_traceG_du = 0`、`qTwo_ricciForm = 2•du⊗du`、`qTwo_chartScal_zero`、`qTwo_EFE` 全部用实际平面波度规。沿 `γN`：`qTwo_fluxT_gamN = 1`、`qTwo_kappa_flux_eq_ricA`（`κF = RicA = 2`）、`qTwo_matterBudget`、`qTwo_matter_conjugate`（由 10C 物质点源引理得到真实共轭点）。`qTwo_control_scope` 明确记录：`γN` 是最大完备未来类光测地线，时空**不**是因果 generic，且不对整光锥、不完备性或层 2b 作任何断言。
- **控制 3（度规迹符号）**：`minkowski_traceG_dtdt = −1`，普通坐标对角和 `coord_diagSum_dtdt = 1`，`trace_neq_diagSum` 是 Lean 中的明确不相等结论。可逆非正交 `shearL`：`shearL_isInvertible`、`shearL_pull_eta_ne`（pullback 不是 `η`），`shear_traceG_invariant` 直接实例化 10A 的 pullback 不变性。
- **控制 4（κ>0 范围）**：`negDtT = −dt⊗dt`，`negDt_EFE`（κ=Λ=0）成立，`negDt_kN_cCone` 给出真实未来类光非零 `k`，`negDt_kappaZero_control` 同时给出 `Ric(k,k) = 0` 与 `T(k,k) < 0`。结论是 κ>0 不能删；`κ=0` 不是引力耦合模型，只是代数范围控制。
- **kinetic 桥**：`formTrace_rankOne`：迹为 `((g x).inverse ω) ω`。`kineticStress = ω⊗ω − (n_gω/2)g`，`traceG_kineticStress = −n_gω`，`traceReversed_kineticStress` 得 `ω⊗ω`，`ricci_eq_kineticSquare` 得 `Ric(v,v) = κ(ωv)²`，`ricci_nonneg_of_kineticEFE` 在 κ≥0 时得非负。`MatterKinetic` 把同一结论包装到图兼容的 `CovectorField` 与 `KineticEinsteinEquation`（Λ=0），并给出 `ricciConvergence`、`timelikeRicciConvergence`、`null_and_average`、`average_and_halfline`。**未**包装成 `StressTensorField`：该结构的对称字段不限域，而 kinetic 对称性只在图域内成立，包装会掩盖这个差别。

## 6. 审计、身份与验证

有效验证：`logs/sg10_run2/`（V=`6c5c9ca`），`FINAL VERDICT: PASS (steps + structure)`；138 条命令行、116 条唯一 elab（0 条带 error/warning）、116 个闭包模块；`logs/sg10_run2.integrity.json` 0 项失败。

- `SG-AUDIT PASS`：116 个模块、3710 常量（2828 公开），公理闭包 ⊆ `{propext, Classical.choice, Quot.sound}`，`sorryAx` 计数 0。
- `SG-DEP PASS`：tier A 194、tier C 89 避开 31 个禁用常量与 kinetic/κ=0 层；tier K 42 单独列出（其中 4 个到达 pointwise/捷径常量，在该层允许）；20 个独立物质定义避开 5 个 Ricci 常量；0 个越过命名空间的工程常量；97 条正对照。
- `SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`（22 个本文件内常量）。`SG-ELISIONS`：116 项（110 项仅证明参数，6 项深层截断，已有 deep print）。
- 身份：`review/SG10_IDENTITY_CHECKS.txt`，以 `logs/sg09_run3/audit.log` 为基线，2590 个 SG-09R 公开常量 0 缺失、声明模块与可见性 0 违例；对 `sg08r_run2` 的 2505 个公开名同样 0 违例；配置锁与 SG-01…SG-09 的 audit/import-control/expected-failure 文件逐字不变。
- 导入控制：`SG10ImportControl` PASS（75 模块），`SG10ImportNegative` 恰 1 个目标 error。
- 互斥控制：`review/SG10_LOCK_CONTROLS.txt`，14 项 OK（原子 run 目录、锁持有者命名、重复步骤名、独占日志、manifest 字段与 PID）。
- Mathlib：`review/SG10_MATHLIB_DIRTY_READONLY.txt`，HEAD 仍为 `0df444a3…`，且有既有未跟踪路径 `SingularityLab/`（旧事故，未清理、未 stash、未 checkout）。

## 7. 失败历史（原样保留，不标 PASS）

`logs/sg10_run1/`（V=`18d0fb54`）FAIL，两个独立原因：

1. 四个新模块在 elaboration 阶段输出 lint warning（未引用绑定、未用 `simp` 参数、空 tactic）；结构检查要求 elab 日志零诊断，因此判失败；
2. `audit` 的 `#print axioms` 输出与请求序列不匹配：`SG10Audit` 中 60 条请求写在 `open SingularityLab.Geometry` 之下用短名，Lean 输出的是全限定名。

修复提交为 V=`6c5c9ca`：绑定改 `_` 前缀（位置与类型不变）、删未用 `simp` 参数与死分支、60 条请求补全限定名；随后用新 tag `sg10_run2` 重跑。`sg10_run1` 目录与结构报告原文保留，不改写为 PASS。

## 8. 记录截点（不追求自引用不动点）

`review/SG10_GIT_LOG.txt`、`SG10_DIFF_STAT.txt`、两个 `*_REPLAY_CHECK.txt` 在交付 D 的父提交上生成，随 D 封存，因此不可能与「最终 D 上重新生成的结果」逐字相等（`GIT_LOG` 少 D 自身一行等）。两份实质补丁 `SG10_SOURCE_DIFF.patch`（BASE→V）、`SG10_DOCS_DIFF.patch`（BASE→N）在 D 上逐字复算成立。

## 9. 未闭事项（如实登记）

- 层 2b（一般实际时空同时满足平均条件与 genericity）、完整奇异性前提包层 3、C² 光滑性、GG/Atlas 到本库的全局度规与解的桥：**仍开放**，本轮不尝试。
- 完整 Einstein 方程、物质平均与物质预算是额外显式假设，不是 Lean 公理；全 ℝ 前件使这些平均在没有完整测地线的时空上可能空泛，本轮未构造全局严格例。
- 新触发与 SG-09 触发在完整方程与 κ>0 下互相对应，但**不**声称放松 genericity，也**不**声称合取更弱。
- kinetic 只是代数桥：`ω = dφ` 与 Klein–Gordon 方程未实现，不是完整 Einstein–scalar 理论。
- `T = g`（κ=Λ=1）与 `T = −dt⊗dt`（κ=Λ=0）只是代数控制，不主张现实物理实现。
- 证据边界：提交方自审；未经外部静态复核，未经独立内核复验或隔离重建（增量构建，未清缓存）。
