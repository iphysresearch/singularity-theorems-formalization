# SG-14 审阅包说明（REVIEW PACKET）

本文件对应 V=`6fbb1ca0cb839ad657514d2094616c56c9feec52`（run `sg14_run2` 内 `RUN_INFO.txt` 的 `git_head`；其 CODE 路径与冻结提交 `8ddf5ee` 逐字相同，差别仅为 `logs/sg14_run1.console.txt`）、有效运行 `logs/sg14_run2/`（`FINAL VERDICT: PASS (steps + structure)`，181 步 0 例外）。基线 D=`f1b91ecb2ecdf920cfddfe7e44f0f8f46a02274b`（SG-13）。
任务书：`/home/disk/lean-work/SingularityLab-SG13-Review-and-SG14-20261101/SG14_CONTRACT.md`；复用摘要 `notes/SG14_DIGEST.md`。

## 1 唯一科学目标与结论

对任意 `a : ℝ → ℝ`、`ha : ContDiff ℝ (⊤ : ℕ∞) a`、`hpos : ∀ t, 0 < a t`，在 E4 上实际构造 S_a = `CosmicFlrw.spacetime a ha hpos`：g = −dt² + a(t)²d𝐱²，timeField e₀，t ∈ ℝ 为宇宙固有时间（lapse 1）。

- 主定理 `CosmicFlrw.timelikePlateauAverage_iff`：`S_a.TimelikePlateauAverage ↔ ∃ c, 0 < c ∧ ∀ t, a t = c`。
- 推论 `not_TPA_and_causalGeneric`：`¬(S_a.TimelikePlateauAverage ∧ S_a.CausalGeneric)`；`no_H_new_not_old`：该族无 H∧New∧¬Old 见证。
- 结论范围：只排除“空间平直 + 全宇宙固有时间 t∈ℝ + 正 C∞ scale”的 FLRW 候选类。不排除所有 FLRW、空间曲率非零、有限/半线宇宙时间、一般非齐次时空；不称 P-07+ 闭合、所有 FLRW 被排除、新奇异性预测或 C² 完成；新颖性未核文献，不称首次。

## 2 合同逐项映射（SG14_CONTRACT §§0–5）

| 合同条目 | 声明 | 说明 |
|---|---|---|
| §1 模型 | `CosmicFlrw.g`、`metric`、`tf`、`spacetime`、`line` | 透明数据；`metric` 只用 `ha`（光滑）与 `hpos`（签名），无曲率/测地/平均输入 |
| §1 readings | `met_g_apply`、`met_ricci`、`timeAt_eq`、`isFutureVec_iff`（V⁰>0） | 首选图读数由构造对象与 `ricci_eq` 推出 |
| §1 完整 comoving 线 | `hasDerivAt_line`、`line_geodesic`、`line_maximal`、`line_unit`、`exists_complete_unit_timeline` | 全 ℝ 实际测地线；`univ` 上最大；TCone 且 gA=−1；平均判断在 S_a 上非空真 |
| §1 Ricci 桥 | `ricci_eq`、`ricA_line`、`ricA_line_eq_trace` | Ric(V,W) = −3(a″/a)V⁰W⁰+(aa″+2a′²)𝐕·𝐖（实际 trace）；`ricA G_y = −3a″/a = tr K` |
| §1 Γ 分量 | `Γ_eq`、`Γ_coord`、`fderiv_Γ_apply`、`riem_eq` | Γ⁰₀₀=0、Γ(e₀,e_j)=(a′/a)e_j、Γ(e_i,e_j)=δ_ij aa′e₀；DΓ、R 由 Koszul 构造推出 |
| §1 屏读数 | `tidalForm_e0`、`scr_orthonormal`、`tidal_screen` | ρ_{e₀} = −aa″𝐯·𝐰；正交屏标架 E_i=a⁻¹e_i 上 = `matK` |
| §2 路线 A | `hasMDerivAt_matA`、`hasMDerivAt_matP`、`continuous_matK`、`matK_symm`、`expTensor_symm`、`det_matA`、`index_nonneg` | A=aI₃、P=a′I₃、K=−(a″/a)I₃；A′=P、P′=−KA、PA⁻¹ 对称、det A=a³≠0；调用旧 `index_nonneg_regular` |
| §2 平均刚性 | `matK_eq_zero_of_avg`、`deriv2_eq_zero_of_avg`、`const_of_deriv2_eq_zero` | 调用旧 `tidal_eq_zero_of_index_avg`；无逐点 Ricci 符号；全 ℝ 仿射 + 全 ℝ 正性排除非零斜率 |
| §2 逆向 | `met_ricci_eq_zero_of_const`、`riem_eq_zero_of_const`、`timelikePlateauAverage_iff`（←） | 常 a 时实际 Ricci 为零 ⇒ 覆盖**全部**全 ℝ future timelike 测地线（`plateauAverageNonneg_of_nonneg`） |
| §3 排除 | `genTensor_e0_zero`、`not_isGenericAt_e0`、`line_not_generic`、`not_TPA_and_causalGeneric`、`no_H_new_not_old` | 常 a 时沿 e₀ 的实际 genTensor 为零；任一 comoving 最大线无 generic 点；未调用 HP 根、未假设 generic |
| §4 正控 a=1 | `one_g_eq_eta`、`one_line`、`one_new`、`one_not_causalGeneric` | 读数逐项等于 `Minkowski.eta`（两边显式公式，非结构 rfl）；完整单位线；New 真；generic 假 |
| §4 负控 a=exp | `exp_ricA_line`、`plateauQ_negThree_le`、`not_plateauAverage_negThree`、`exp_not_TPA`、`exp_not_const`、`exp_not_TPA_via_iff` | 实际完整 G₀ 上 ricA≡−3；直接 Q_{−3}(t₀,R)≤−6R ⇒ ¬PAN ⇒ ¬TPA；另经主 iff |
| §4 范围 | `sg13_clock_range`、`sg13_scope`、`Flrw.no_complete_future_timelike_geodesic` | SG-13 proper clock 取值恰为 (−∞,0)；τ 为 lapse e^τ 的对数时间，不是本轮输入；未声称坐标同构 |
| §5 汇总 | `sg14_package` | 主 iff + 排除 + 全部 comoving 线最大性/单位性/Ricci 桥 |

## 3 依赖分层（`audit/SG14Audit.lean`，`#sg14_dep_check`，运行内 PASS）

- **12 个模型定义**（`g`、`metric`、`tf`、`spacetime`、`line`、`Gam`、`DGam`、`Rf`、`matA`、`matP`、`matK`、`scr`）不触及 Γ/riem/ricci/Rm/潮汐/genericity 张量、任何包内概念、任何 HP 结论、矩阵层结论（`indexForm`/`PlateauAverageNonneg`/两条矩阵引理）：曲率是算出来的，不是规定的。
- **17 条刚性结果**（主 iff、矩阵路线、`ricA_line`、comoving 线、逆向 Ric/Riemann）不触及任何 HP 定理/结论、genericity/chronology/trapping、逐点 Ricci 收敛（Old/New/NCC）或 SG-12 点源引理（`tendsto_q_point_source`、`index_nonneg_point_source`）：**不从 HP 结论反推，不误套点源初值**。
- **18 条排除/控制结果**不触及 HP 或点源引理。
- **4 条 a=exp 直接证据**（`exp_ricA_line`、`plateauQ_negThree_le`、`not_plateauAverage_negThree`、`exp_not_TPA`）不触及主 iff 与矩阵路线：负控不是主定理的绕行。
- **65 条正对照**：Koszul `g_Γ`、`riem`、trace `ricci`、`genTensor`、comoving 线/最大性/Ricci 桥、`index_nonneg_regular`、`tidal_eq_zero_of_index_avg`、`plateauAverageNonneg_of_nonneg`、`is_const_of_deriv_eq_zero`（斜率论证）、`bumpAt_eq_one`+`integral_mono_interval`（Q≤−6R）、`eta_apply`、SG-13 `clock_neg`/`no_complete_future_timelike_geodesic` 均在实际证明路径上。
- 全库常量 4553 / 公开 3455（SG-13 时 4400/3351）；新 92 个声明的 `#print axioms` 全部为标准三公理（5 条长名折行）；`SG-AUDIT-LOCAL PASS`。

## 4 冻结与身份（运行内 `identity` 步骤，PASS）

- 基线 D=`f1b91ec`：134/134 非 root 旧模块 sha blob 逐字相同；root 仅新增 4 行 import；`lakefile.toml`/`lake-manifest.json`/`lean-toolchain`/`CLAUDE.md` 逐字不变；SG-01…SG-13 的 audit/expected/import-control/chain/expected-failure 文件逐字不变；V1 之前已存在的脚本 0 改动（`sg14_*` 与 `gen_types_appendix_sg14.py` 为新文件）。
- 旧 3345 公开名：0 类型变化、0 缺失、0 声明模块迁移、0 单模块可见性违规；新增 104（92 源声明 + 12 编译器生成 `*.eq_1`/`*.congr_simp`；无撇号结尾名）。
- 三锁与 CLAUDE 不变；`sg08r_lock_controls.sh` 输出 `review/SG14_LOCK_CONTROLS.txt`。

## 5 V1 → V2 的冻结顺序（如实登记）

V1=`3e88458` 冻结在四个后段工具（review/package/outer/类型附录）之前，而 `sg14_package.py` 要求 D 与 V 在 `scripts/` 上逐字相同；`sg14_run1` 在 V1 上启动后又因 `sg14_verify.sh`（在自身 SRC 内）被编辑而无法满足 source-identity，已在第 50 步由操作者停止。原目录 `logs/sg14_run1/` 未修改保留，`logs/sg14_run1.ABORTED.txt`（run 目录之外）记录为**中止、非 PASS、非数学失败**。V2 只增加四个工具、放宽身份脚本的新脚本过滤器、补全 SRC；`git diff 3e88458..8ddf5ee -- '*.lean'` 为空。**`sg14_run2` 是唯一一次验证运行**（新 tag 源自真实改动）。

## 6 证据边界

- 增量构建（0 Built / 大量 Replayed + 138 条逐模块 elaboration），未清缓存，无隔离重建、无独立内核复验；提交方自审，待外部复核。
- Mathlib pin 不变（`0df444a…`），`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，本轮只读记录（`review/SG14_MATHLIB_DIRTY_READONLY.txt`），未清理。
- 依赖审计是正/负对照的结构检查，不作为数学严格性证据。`audit/SG14Expected.lean` 是**类型**检查（50 条 checkpoint 陈述机械转换 + 1 条标注追加），不是证明复用。
- 自动交接：每次保存按原字节回读原件与快照并比较，记录真实时间/HEAD/status/hash/bytes（`history/autosave/*/receipt.json`）；字节回读不等于模型阅读全文。
- 跨项目：任务包内 VII16/GG21 记录未独立核验，不作前提；未写其他工程、Atlas/GG；无子代理；未 push/上传。

## 7 未闭

- **P-07+：OPEN**（非空全 ℝ 测试族上的严格性与平均补偿适用性；三项分列见 `notes/GAP_LEDGER.md`）。本轮是候选类判别，不是非空完整包严格见证。
- 原 C² 版本；一般物理能量/压力/Λ 符号字典；高维/双覆盖；与 Tipler/Fewster 等平均条件的精确包含关系与新颖性。
- 下一候选须为具有非空全 ℝ 测试族的非齐次/不同几何，并分别记录 timelike/null 非空与负 Ricci 实际发生的测试线。
