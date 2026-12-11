# SG-18 审查包：一般 C² Lorentz 坐标度量在 C³ 局部坐标映射下的构造性协变

日期：2026-11-03（Asia/Shanghai）。状态：**验证通过**——V=`e55474e39964b9d0ff30c657448d037fa21e5e25`，有效正式运行 `sg18_run2`（run_id `20261103T043400Z-467086-sg18_run2`）`FINAL VERDICT: PASS (steps + structure)`；先前 `sg18_run1`（同一 V）于第 180 步被外部中断（INCOMPLETE，无判决），原样保留；本文件为文档冻结 N 的一部分。

合同：`/home/disk/lean-work/SingularityLab-SG17-Review-and-SG18-20261102/SG18_CONTRACT.md`（SHA256 `b6b43cbce5a790df93c517fba23d59fab9247eee2508d537329b29cdcc2432b0`；行号索引 `notes/SG18_DIGEST.md`）。基线 D=`231bc7d2ac5cb1f0ed92f3bdf862c5edd6ce47b0`（SG-17 已封存；post-seal 记录后继 `288079f` 保留未 reset），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
SG-17 外层交接更正（任务包 `SG17_HANDOFF_CORRECTION.md`）已在 SG-18 启动时追加到 `notes/SG_HANDOFF.md`；SG-17 原封存件与冻结 `scripts/sg17_outer.py` 原字节未改，未为文案重跑 SG-17。

<!-- SG18-SCIENCE:BEGIN -->
### 状态
完成：合同 §4 一般结果（实际 pullback C² Lorentz、Γ 两式、covD、测地线 forward 与 C² 共同域 iff、Riemann/Ricci 张量律、旧 smooth 单向桥）与 §5 两个严格有限正则性控制（含不可微负控制）全部为 Lean 证明；V `e55474e39964b9d0ff30c657448d037fa21e5e25` / 有效运行 `sg18_run2` `FINAL VERDICT: PASS (steps + structure)`（`sg18_run1` 于第 180 步中断，INCOMPLETE，原样保留，不计为验证）。流程偏差：C1 期待类型未先于证明落盘（见 C1 链）。P-03、P-07+ 仍 OPEN。

### 唯一科学目标
依据合同 `SG18_CONTRACT.md`（SHA256 `b6b43cbce5a790df93c517fba23d59fab9247eee2508d537329b29cdcc2432b0`）。任意有限维 E（不锁四维）上任意 `M : LorentzMetricC2 E`（SG-17 的实际 C² Lorentz 坐标度量：字段仅 U/open/g/`ContDiffOn ℝ 2`/Lorentz），在 C³ 局部坐标映射下的构造性协变。坐标输入为新结构 `LorentzMetricC2.ChartMapC3`，字段恰为 V、`isOpen_V`、φ、`c3 : ContDiffOn ℝ 3 φ V`、`maps : ∀ y ∈ V, φ y ∈ M.U`、`invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible`；不要求全局逆、C⁴ φ、C³ g 或旧 smooth `LorentzMetric`，结论均不字段化。

### 一般结果
- 实际拉回 g′(y)(u,v)=g(φ y)(Dφ_y u, Dφ_y v) 装成 `LorentzMetricC2`（`pullback`，U′=V）：C² 由 `contDiffOn_pullForm` 证（g∈C²、Dφ∈C²），Lorentz 由 `isLorentzian_pullForm` 证；C² 不作前提。
- 真实 Koszul 联络的非张量变换：`Γ_pullback`（Γ′ = 候选 `chris`，经 SG-17 `Γ_unique` 以无挠+相容认证，候选不经由任何协变律定义）、`Γ_pullback_apply`（Dφ Γ′(u,v) = D²φ(u,v) + Γ(φ y)(Dφ u, Dφ v)）、`chris_apply`（L⁻¹ 式 Γ′(u,v) = (Dφ)⁻¹(D²φ(u,v) + Γ(Dφ u, Dφ v))）。`D2φ_symm`/`D3φ_symm` 只用 φ∈C³。
- 沿曲线协变导数：`covD_pullback`（D_t(Dφ W) = Dφ(D′_t W) 沿 s ↦ φ(c s)）。
- 测地线：`isGeodesic_comp`（forward：任意实际 g′ 测地线的像是 g 测地线）；`isGeodesic_of_comp` 与 `isGeodesic_iff`（反向只在 I 开、预连通、非空，c(I)⊆V，`ContDiffOn ℝ 2 c I` 的共同域上；不对任意 c 反向）。
- 曲率张量律：`riem_pullback`（Dφ R′(u,v)w = R(Dφ u, Dφ v)(Dφ w)，D³φ 对称抵消在 Lean 内证，φ 仅 C³）；`ricci_pullback`（Ric′(v,w) = Ric(Dφ v, Dφ w)，由 riemOp 共轭与 trace 不变得到）。
- 旧 smooth 单向桥（`Geometry/C2ChartBridge`）：旧 `M.ChartMap` 经 `LorentzMetric.ChartMap.toC3` 降阶，`bridge_U`/`bridge_g`/`bridge_Γ`/`bridge_riem`/`bridge_ricci`/`bridge_covD` 均为 `rfl`，`bridge_isGeodesic_iff` 给出新旧测地线谓词等价；核心定理不接收旧 smooth 对象。

### 控制
- 剪切 h(t)=t|t|³（h′=4|t|³、h″=12t|t|、h‴=24|t|）：h 为 C³、`not_contDiffAt_four_h`；Φ(t,x,y,z)=(t,x+h(t),y,z) 为 C³、`not_contDiffAt_four_Phi`；DΦ=L 处处可逆（`invertible_L`，显式双边逆）；全局逆 Ψ 只在控制中给出。
- flat 目标（Minkowski 经 `toC2`）：完整 g′ 公式；`pullback_first`（g′(te₀)(e₀,e₁)=4|t|³）与 `not_contDiffAt_three_pullback`（拉回度量严格 C² 非 C³）；`Γ_pullback_apply_flat`（Γ′(y)(u,v)=12y₀|y₀|u₀v₀e₁）、`Γ_pullback_e0`（在 y=e₀ 处 Γ′(e₀,e₀)=12e₁）；`riem_pullback_zero`、`ricci_pullback_zero`（R′=Ric′=0）；c(s)=(s,−h(s),0,0) 经一般 `isGeodesic_iff` 得 `c_isGeodesic`（Ioo(−1,1)∋0），速度 e₀−4|s|³e₁，g′(c′,c′)=−1。
- SG-17 严格 C² 目标 `StrictC2.metric`：`pullback_e1e1`（g′(te₀)(e₁,e₁)=(1+|t|³)²）与 `not_contDiffAt_three_pullback`；同一 c 经一般 iff 得 `c_isGeodesic`；经一般 `ricci_pullback` 得 `ricci_curve`（Ric′(c′,c′)=−6|s|/(1+|s|³)），`continuous_ricci_curve` 连续而 `not_differentiableAt_ricci_curve` 在 0 不可微（负控制：不把 C² 度量的曲率写成 C¹）。
- 两控制实际调用一般定理（审计正对照：`Γ_pullback_apply`、`ricci_pullback`、`isGeodesic_iff`）；不以控制代替一般结果。

### C1 链
- C1 期待类型 51 条（A pullback/Γ 6、B covD/测地线 4、C R/Ric 2、D 桥 8、E 剪切 15、F flat 9、G strict 7）：`scratch/sg18/sg18_expected_types.lean` 首次提交于 `195ef99`，同 51 条为 `audit/SG18Expected.lean`；C1 之后无修订（R0）。
- **流程偏差（如实披露，不构成例外授权）**：C1 未先于证明落盘——核心证明模块先编译（需要其 API 写类型），期待类型与六个证明模块在同一提交 `195ef99` 中；写成后逐条与生产声明核对，无削弱一般性、无隐藏正则性；唯一字面差别是用 `fun s => φ (c s)` 代替合同的 `φ ∘ c`（定义等价）。开发全程无 sorry/admit 草稿。

### 未闭
- P-03 仍 OPEN（只记“C² 坐标协变”子项进展）；P-07=CLOSED/VACUOUS_STRICTNESS 不变；P-07+ 仍 OPEN；固定 H/Old/New 未改。
- 不在本轮：全图册/跨图时空拼接、最大测地线域、流参数依赖、Jacobi/指标形式、因果三触发、新 HP 包装；不称完整 C² HP、不称新颖。
- 审查边界：提交方自审；无独立内核复跑或隔离重建。
<!-- SG18-SCIENCE:END -->

## 1. 合同逐项映射

| 合同项 | 实现（源码点） | 说明 |
|---|---|---|
| §3 输入字段 | `Geometry/C2ChartDefs.lean` 结构 `LorentzMetricC2.ChartMapC3`（V/isOpen_V/φ/`c3 : ContDiffOn ℝ 3 φ V`/maps/invertible） | 审计 `dep-fields` 逐字段核对恰 6 项；无全局逆、无 C⁴ φ、无旧 smooth 度量 |
| §4.1 pullback C² Lorentz | `C2ChartDefs.lean`：`pullForm`、`isLorentzian_pullForm`、`contDiffAt_pullForm`、`contDiffOn_pullForm`、`pullback`、`pullback_U` | C² 由 g∈C² 与 Dφ∈C² 推出，非前提 |
| §4.2 Γ 两式与认证 | `C2ChartDefs.lean`：`chris`、`chris_apply`、`Dφ_injective`、`D2φ_symm`；`C2Chart.lean`：`fderiv_chris`、`fderiv_pullback_g`、`Γ_pullback`（经 `Γ_unique`）、`Γ_pullback_apply` | Γ′ 是 `pullback` 的真实 Koszul Γ；候选 `chris` 透明，依赖审计证其不到达任何协变律 |
| §4.3 covD / forward / iff | `C2Chart.lean`：`covD_pullback`、`isGeodesic_comp`、`isGeodesic_of_comp`、`isGeodesic_iff` | 反向精确域：I 开/预连通/非空、c(I)⊆V、`ContDiffOn ℝ 2 c I` |
| §4.4 R/Ric 张量律 | `C2Chart.lean`：`riem_pullback`（`D3φ_symm` 抵消）、`ricci_pullback`（`riemOp` 共轭 + `trace_conj'`） | Ric 由实际 R 的 trace 得到 |
| §4.5 旧 smooth 桥 | `C2ChartBridge.lean`：`LorentzMetric.ChartMap.toC3`、`bridge_U/g/Γ/riem/ricci/covD`（rfl）、`bridge_isGeodesic_iff` | 单向降阶回归桥，与核心分开分类 |
| §5.1 h/Φ | `C3ShearDefs.lean`：`hasDerivAt_h/dh/ddh`、`contDiff_h`、`not_contDiffAt_four_h`、`contDiff_Phi`、`not_contDiffAt_four_Phi`、`fderiv_Phi`、`invertible_L`、`Linv_L_apply`/`L_Linv_apply`、`Psi`、`fderiv_fderiv_Phi_apply`、`c`、`Phi_c`、`deriv_Phi_at_c` | Ψ 仅控制用 |
| §5.2 flat | `C3ShearFlat.lean`：`pullback_g_apply`、`pullback_first`、`not_contDiffAt_three_pullback`、`Γ_pullback_apply_flat`、`Γ_pullback_e0`、`riem_pullback_zero`、`ricci_pullback_zero`、`c_isGeodesic`、`deriv_c_formula`、`g_velocity` | `c_isGeodesic` 经一般 `isGeodesic_iff`；R′/Ric′ 经一般张量律 |
| §5.3 StrictC2 目标 | `C3ShearStrict.lean`：`pullback_g_apply`、`pullback_e1e1`、`not_contDiffAt_three_pullback`、`c_isGeodesic`、`ricci_curve`、`continuous_ricci_curve`、`not_differentiableAt_ricci_curve` | `ricci_curve` 经一般 `ricci_pullback` |
| §6 C1 | `scratch/sg18/sg18_expected_types.lean`、`audit/SG18Expected.lean`（51 条） | 顺序偏差见 SG18-SCIENCE 块 C1 链 |

## 2. 依赖边界（合同 §6 五条）

- 核心（`#sg18_dep_check`，运行 `logs/sg18_run2/audit.log` 的 `SG-DEP PASS` 行）：6 个 SG-18 模块共 223 常量；34 个核心协变常量的依赖闭包不含旧 smooth `LorentzMetric`、`ChartChange`、旧曲率/曲线、时空、Minkowski、StrictC2、桥或 Analysis 常量；到达的冻结常量 67 个，均为点态 Lorentz 代数或通用 Koszul 辅助（可复用纯代数：`pullForm` 所用 `Geometry.Lorentz`/`koszulL` 系）。
- 正则性（`SG-REG-INPUT PASS`）：13 个核心协变定理（任意模型空间、任意 `ChartMapC3`）共 127 个 binder：无 binder 提到 smooth 层、ChartChange、Minkowski、StrictC2 或固定维数；无存在/唯一/EqOn/Lipschitz 前提；4 个正则 binder 全部关于测试场/曲线，阶 1 或 2；g 只经 `LorentzMetricC2.c2`（恰 C²），φ 只经 `c3`（恰 C³）——无隐藏 C³ g、C⁴ φ、预设 Γ/曲率变换律。
- 透明候选：4 个核心定义不存任何 SG-18 定理（`chris`/`pullForm`/`pullback` 不经由 Γ/Ricci/测地线结论倒定义）；`ChartMapC3` 字段恰 V/isOpen_V/φ/c3(ContDiffOn 3)/maps/invertible。
- 控制：90 个控制常量只在核心 + 控制（+ 各自目标模型：Minkowski 经 `toC2`、`StrictC2`）内；4 条正对照证明控制实际调用一般定理（`Γ_pullback_apply`、`ricci_pullback`、`isGeodesic_iff`）；9 条桥定理单独分类为 smooth 降阶一致性陈述，核心不接收旧 smooth 对象。
- 身份/类型/公理/导入：见 §4。

## 3. 证据边界（不得扩大）

- 只完成坐标局部 C³ 换坐标下的协变；无图册、跨图拼接、最大域、流、Jacobi/指标形式、因果三触发；**P-03 不关闭**，P-07+ 不变（OPEN），P-07 仍 CLOSED/VACUOUS_STRICTNESS。
- 控制只是严格有限正则性接口控制，不是 HP 前提包见证；不对其验证 H/Old/New。
- 不声称新颖，不声称发现原定理漏洞；无独立内核复跑或隔离重建时不写“已隔离重建”；Mathlib 既有未跟踪草稿按实际状态披露。

## 4. 正式验证证据（提交方自审）

- 唯一有效运行 `logs/sg18_run2/`（12:34–13:27 +08）：222 个唯一步骤，`EXIT_CODES.txt` 每步实际退出码与预期一致；其中 16 个负控制（14 个导入负控 + autoImplicit 负控 + generic 期望失败）按预期非零且在目标处失败（`ANNOTATIONS.txt`），不能写成所有命令 exit 都为 0。
- 164 个闭包模块（163 个库模块 + root `SingularityLab`）各 1 条 elaboration，0 error/warning（`ANNOTATIONS.txt` 的 `module_coverage 163` 只数非 root 库模块）；`SOURCE_IDENTITY.txt` = sources unchanged during run（293 路径）；结构检查 `logs/sg18_run2.integrity.json` verdict PASS（scope：transcript structure and byte coverage only; not an independent Lean rerun）。
- 审计：`SG-AUDIT PASS`（164 模块、5322 常量、4016 公开列出，全部公理闭包 ⊆ 标准三）、`SG-ELISIONS 159`（未解析 0）、`SG-DEP PASS`（223 常量/6 模块）、`SG-REG-INPUT PASS`（13 核心定理/127 binder）、`SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`；SG-18 全部 133 个声明的 `#print axioms` 恰为 {propext, Classical.choice, Quot.sound}。
- 期待类型：`audit/SG18Expected.lean` 51 条（步骤 `expected_types` OK）；C1 `195ef99`，R0 无修订（顺序偏差见 SG18-SCIENCE 块）。
- 身份（运行内 `identity.log`，BASE=D `231bc7d`）：157/157 非 root 旧模块 blob 相同；root 仅 +6 import；三锁/CLAUDE 不变；SG-01…SG-17 audit 不变；旧脚本 0 改动；旧 3846 不同公开名 0 类型变化/0 缺失/0 迁移；新增 162；`IDENTITY VERDICT: PASS`。
- 导入控制：`SG18ImportControl` PASS；`SG18ImportNegative` 在 `LorentzMetric.ChartMap.toC3` 处按预期 1 条 unknown-constant error；SG-17…SG-06 导入正负控、Chain.noConfusion 回归、禁用词扫描（221 文件 0 发现）均按预期。
- 回归：SG-17…SG-06 共 13 个旧审计与 SG-17…SG-11R 共 7 个旧期待类型 harness 均 PASS。
- 中断历史：`logs/sg18_run1/`（run_id `20261103T032227Z-440334-sg18_run1`）179/179 已完成步骤 OK，第 180 步 `audit_sg12_regression` 仅有起始行，无 `FINAL_VERDICT.txt`/结构报告，console 日志 0 字节；上一会话结束时后台进程被终止（推断）。原样保留，不补行、不复用、不计为验证；同一 V 无任何源码改动，以新 tag `sg18_run2` 重跑。
- `logs/sg18_dev/expected_R1_1.txt`、`r1_try1.txt`：上一会话 run1 期间建的 0 字节文件，无内容；不表示存在 R1 修订。
- 增量构建：`lake build` 使用既有缓存，未清缓存、未隔离重建；Mathlib 既有未跟踪草稿按 review 记录披露。
- 类型附录：`notes/SG_18_TYPES.md`（`scripts/gen_types_appendix_sg18.py logs/sg18_run2/audit.log` 生成）。
