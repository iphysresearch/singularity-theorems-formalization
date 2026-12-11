# SG-17 审查包：一般 C² Lorentz 度量的局部测地线存在与唯一

日期：2026-11-02（Asia/Shanghai）。状态：**验证通过**——V=`7b9359115c7443336f2929b7875e0874cdc1192d`，唯一正式运行 `sg17_run1`（run_id `20261102T074801Z-035235-sg17_run1`）`FINAL VERDICT: PASS (steps + structure)`；本文件为文档冻结 N 的一部分。

合同：`/home/disk/lean-work/SingularityLab-SG16-Review-and-SG17-20261102/SG17_CONTRACT.md`（行号索引 `notes/SG17_DIGEST.md`）。基线 D=`c5e2a8daaca10c0dfff2e1369fe81e42881484ed`（SG-16 已验收），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

## 1. 合同逐项映射

| 合同项 | 实现（源码点） | 说明 |
|---|---|---|
| §3 只看 U/open/g/C²/Lorentz 的独立 C² 类型 | `Geometry/C2Defs.lean` 结构 `LorentzMetricC2`（字段恰 `U`, `isOpen_U`, `g`, `c2 : ContDiffOn ℝ 2 g U`, `lorentz`） | 自动审计 `#sg17_dep_check` 逐字段核对；任何维数 ≥ 2 的有限维 E 通吃，主定理不锁四维 |
| §4.1 Koszul Γ（对称/相容/唯一/C¹） | `C2Metric.lean`：`g_Γ`、`Γ_symm`、`compat`、`Γ_unique`、`contDiffOn_fderiv_g`(Dg∈C¹)、`contDiffOn_inverse_g`(逆∈C²)、`contDiffOn_Γ`(Γ∈C¹)、`continuousOn_fderiv_Γ` | Γ 由同一 `g` 与 `(g x)⁻¹∘koszulL(Dg)` 构造；C¹ 只用 `c2`，未调用任何 C³/C∞ 事实 |
| §4.2 同一联络的曲率、trace、C⁰ | `C2Curvature.lean`：`riem_eq_nabla`（X,Y 可微、Z C²）、`ricci_eq_trace`、`continuousOn_riem`（U×E³ 联合连续）、`continuousOn_ricci`（U×E²，`ricci_eq_sum_basis` 仅用于证明） | 未把曲率可微当结论；反例见 §5.6 的不可微断言 |
| §4.3 实际喷流、局部存在/唯一/守恒 | `C2Geodesic.lean`：`contDiffOn_geodesicField`(U×E 上 C¹)、`exists_lipschitzOnWith_geodesicField`、`exists_geodesic`（任意 x₀∈U、v₀∈E（含 0）、t₀）、`IsGeodesic.eqOn`（共同区间位置+速度）、`IsGeodesic.g_velocity_const` | 实际喷流 `(v, −Γ x v v)`；存在性来自 Mathlib Picard–Lindelöf（C¹）与 ODE 唯一性，未用 C∞ 流理论 |
| §4.4 旧 smooth→C² 单向桥 | `C2Bridge.lean`：`LorentzMetric.toC2_{U,g,Γ,nabla,riem,ricci,covD,geodesicField}`（全部 `rfl`）、`isGeodesic_toC2_iff`、`minkowski_toC2_control` | 只有单向降阶；无 C²→C∞ 映射；一般 C² 定理的类型不含旧 smooth 度量 |
| §4.5 正则性预算 | 见上四行；`#sg17_regularity_inputs` 打印每条核心定理的全部 binder 及分类 | 无 binder 对 g/Γ/DΓ/曲率/喷流假设正则性；ContDiff 阶仅 1/2 |
| §5.1 a>0 / Lorentz 签名 / g∈C² | `C2ExampleDefs.lean`：`a_pos`、`isLorentzian_g`、`contDiff_g` | 同一 `g` 的完整坐标场 |
| §5.2 g 在原点非 C³ | `C2Example.lean`：`g_line_e1`（g(te₀)(e₁,e₁)=1+2|t|³+t⁶）、`not_contDiffAt_three_g`、`not_contDiffOn_three_g` | 结论关于 **g 本身**，不只 scale factor；经由 `|t|³∉C³` 链反证 |
| §5.3 同一 g 的 Γ 完整坐标公式 | `Γ_eq`（对 `metric.Γ` 逐分量）、`Γ_coord`（Γ⁰₁₁=aa′、Γ¹₀₁=Γ¹₁₀=a′/a、其余 0）、`Γ_nontrivial`（在 e₀ 处 Γ(e₁,e₁)=6e₀≠0）、`fderiv_Γ_apply`（DΓ=DGam） | 候选 `Gam`/`DGam` 为透明定义，依赖审计证其不经由已构造对象定义 |
| §5.4 γ(s)=se₀ 跨 0 的仿射单位类时测地线 | `gam_isGeodesic`（Ioo(−1,1)∋0、γ(0)=0、γ′=e₀、g(γ′,γ′)=−1）、`gam_isGeodesic_univ`、`eqOn_gam`（经一般唯一性） | 调用新谓词 `LorentzMetricC2.IsGeodesic` |
| §5.5 实际 Riс₀₀=−6|t|/(1+|t|³) | `ricci_e0`（=−a″/a，由实际 `riemOp` 的 `LinearMap.trace` 得到）、`ricci_line` | 未另设名为 Ricci 的标量函数 |
| §5.6 连续但 0 不可微 | `continuous_ricci_line`、`not_differentiableAt_ricci_line` | 强制负控制：不把一般 C² 度量的曲率写成 C¹ |

## 2. 严格 C² 层没有暗含 smooth 层（强制负控制的落点）

- `#sg17_dep_check`：46 个核心 C² 常量与 52 个控制常量的依赖闭包中 **没有** `LorentzMetric`/`toC2`/`LorentzSpacetime`/`Minkowski`/`StrictC2`/`Analysis` 常量；冻结层只到达 `Geometry.Lorentz` 的点态代数与 `Geometry.LeviCivita` 的通用 `koszulL` 辅助。
- 结构字段恰五个（`dep-fields` 行）；`c2` 的打印类型逐字为 `ContDiffOn ℝ 2 self.g self.U`。
- 若把 C² 度量回造为 C∞ 度量，`StrictC2.not_contDiffOn_three_g` 直接矛盾，故本实例不可能由旧类型承载。

## 3. 与旧层的语义一致性

桥定理全部是 `rfl`（定义逐字相同）；`minkowski_toC2_control` 是回归控制：降阶后的 Minkowski 空间 Γ=0、Ric=0，且旧 `timeline` 在新谓词下仍是测地线。

## 4. 证据边界（不得扩大）

- 只完成**坐标局部**：无图册/坐标变换/跨图拼接，无最大测地线或有限仿射端点，无参数连续依赖、指数映射、流域，无 Jacobi/指标形式/因果主干/三类触发。
- 因此 **不关闭 P-03**：只能写“C² 坐标局部基础有进展，完整 C² HP 仍开放”。**P-07+ 不变（OPEN）**；P-07 仍为 CLOSED/VACUOUS_STRICTNESS；固定 H/Old/New 未改。
- 实例只是接口/正则性控制，不是 HP 前提包见证，不对其验证 H/Old/New。
- 不声称首次低正则 HP（文献已报道 C¹,¹ / C¹ 版本），不声称发现原经典定理漏洞，不声称新颖性已核。
- 无独立内核复跑或隔离重建时不得写“已隔离重建”；Mathlib 既有未跟踪草稿按实际状态披露。

## 5. 正式验证证据（`logs/sg17_run1/`，提交方自审）

- 212 个唯一步骤，`EXIT_CODES.txt` 每步实际退出码与预期一致；其中 14 个负控制（13 个导入负控 + autoImplicit 负控 + generic 期望失败）按预期非零且在目标处失败（`ANNOTATIONS.txt`），不能写成所有命令 exit 都为 0。
- 158 个闭包模块各 1 条 elaboration，0 error/warning；`SOURCE_IDENTITY.txt` = sources unchanged during run（276 路径）；结构检查 `logs/sg17_run1.integrity.json` verdict PASS（scope：transcript structure and byte coverage only; not an independent Lean rerun）。
- 审计：`SG-AUDIT PASS`（158 模块、5099 常量、3853 公开列出）、`SG-ELISIONS 159`（未解析 0）、`SG-DEP PASS`（229 常量/7 模块）、`SG-REG-INPUT PASS`（37 核心定理/18 头条/321 binder）、`SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`；109/109 新声明 `#print axioms` 恰为 {propext, Classical.choice, Quot.sound}。
- 期待类型：`audit/SG17Expected.lean` 47/47（步骤 `expected_types` OK）；C1 提交 `d7c2e1c` 早于任何 SG-17 证明模块，R0 无修订。
- 身份（运行内 `identity.log`）：150/150 非 root 旧模块 blob 相同；root 仅 +7 import；三锁/CLAUDE 不变；SG-01…SG-16 audit 不变；旧脚本 0 改动；旧 3698 不同公开名 0 类型变化/0 缺失/0 迁移；新增 148；`IDENTITY VERDICT: PASS`。
- 回归：SG-16…SG-06 审计与期待类型、导入正负控、Chain.noConfusion、禁用词扫描（211 文件 0 发现）均按预期。
- 增量构建：`lake build` 使用既有缓存，未清缓存、未隔离重建；Mathlib 既有未跟踪草稿按 review 记录披露。
- 类型附录：`notes/SG_17_TYPES.md`（`scripts/gen_types_appendix_sg17.py logs/sg17_run1/audit.log` 生成）。
