# SG-13 审阅包说明（REVIEW PACKET）

阶段：SG-13（新科学阶段；SG-12 已按合同接受，不返工旧光锥数学）。基线 D=`32f5395830fbf37a570d91d44edcdc960464c9fd`（起点 HEAD `72425a4`，其后仅 SG-12 封存后记录提交，保留）。
验证源码点 V=`45489af981324779556e7ae97d5f12b752fec3c9`；运行 `sg13_run1`（2026-11-01 22:58:44–23:35:44 +08:00）：`FINAL VERDICT: PASS (steps + structure)`，
173 步 0 例外、135 个闭包模块/135 条唯一 elaboration、结构检查 0 失败、158 条 `#print axioms` 请求与输出逐一对应且全为 `[propext, Classical.choice, Quot.sound]`；
运行内 `IDENTITY VERDICT: PASS`（旧 3164 公开名 0 类型变化/0 缺失/0 迁移，新增 181；129 个非 root 旧模块 blob 逐字相同；root 只加 5 行 import）。本轮只有一次验证运行，无失败运行。

## 1 唯一科学目标与结论

固定原定义（未改动）：H = `IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`；Old = `RicciConvergence`；New = `TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`。
同一实际时空 S₂ = `Flrw.spacetime`（全 E4、单一全局图，`LorentzMetric.globalSpacetime` 封装；g = −e^{2τ}dτ² + e^{4τ}d𝐱²；timeField −∂_τ；时钟 T = −e^τ，g = −dT² + T⁴d𝐱²，a(T)=T²）：

- `Flrw.flrw_H_new_not_old : (H S₂) ∧ (New S₂) ∧ ¬ Old S₂`；
- `Flrw.flrw_sg06_root`：实际调用一般根 `hawking_penrose_halfline`（¬IsCausallyComplete）与 `hawking_penrose_halfline_witness`（实际最大 future causal 测地线，最大仿射域有有限不达到的 LUB 或 GLB）；
- `Flrw.package_strict`：∀ S, H∧Old ⇒ H∧New（库 `RicciConvergence.average_and_halfline`）且 ∃ S, H∧New∧¬Old ⇒ 集合严格包含（在 `LorentzSpacetime E4 E4` 中；包含方向对一切 S）；
- `Flrw.sg13_package`：上述与 ¬Old 见证、陷获单位球、根/见证、空真诊断、1/4 球负控的同 S₂ 汇总。
完整类型固定于 `audit/SG13Expected.lean`（59 条；58 条由检查点 C1 的 `scratch/sg13_expected_types.lean` 仅陈述编译后机械转换，先于任何证明）。

**口径：VACUOUS_STRICTNESS。** `Flrw.no_complete_future_causal_geodesic`：S₂ 上没有定义在全 ℝ 上的 future 因果仿射测地线；故 TimelikePlateauAverage 空真，NullHalfLinePlateauAverage
（经 NCC 证明）的量词亦为空。本见证只认证**固定全 ℝ 平均定义下、含空真机制的完整包严格性**；不是非空测试族上的负曲率平均补偿，不是新奇异性预测，不是原 C² 全范围。

## 2 合同逐项映射（SG13_CONTRACT §§1–6）

| 合同 | 声明（文件） | 说明 |
|---|---|---|
| §1 实际几何 | `g`、`metric`（U=univ）、`tf`、`spacetime`（FlrwMetric）；`isLorentzian_g`、`contDiff_g`、`g_clock_form`、`clock_neg` | 号差/光滑/时间定向为证明；度规关系 −dT²+T⁴d𝐱² 为定理 |
| §1 逆/Γ/读数 | `gMat_mul_ginvMat`；`Γ_eq`（Koszul `g_Γ`）、`Γ_coord`；`fderiv_Γ_apply`；`spacetime_met`、`met_g_apply`、`timeAt_eq`、`isFutureVec_iff`（FlrwCurvature） | Γ⁰₀₀=1、Γ⁰ᵢᵢ=2e^{2τ}、Γⁱ₀ᵢ=Γⁱᵢ₀=2，其余 0 |
| §1 曲率 | `riem_eq`、`ricci_eq`、`ricci_coord`、`scalar_eq` | Ric=diag(−6,10e^{2τ}×3)、R=36e^{−2τ}，由实际 trace；与任务包符号核算一致，无差异 |
| §2 ¬Old | `negRicci_witness`（TCone 0 (−e₀)、Ric=−6、T(0)=−1）、`not_ricciConvergence` | 同一 S₂，不是另一 S 或势函数 |
| §2 null | `ricci_null`（=4(v⁰)²>0）、`nullRicciConvergence` → `nullHalfLinePlateauAverage` | 经旧引理 `NullRicciConvergence.nullHalfLinePlateauAverage` |
| §3 chronology | `coord_lt_of_piece`、`clock_lt_of_causalCurve`（PW 归纳，任意分段 C¹ future causal 曲线）、`isChronological`（FlrwCausal） | 不只检验坐标直线 |
| §3 genericity | `tidalForm_self`、`exists_perp_spatial`、`isGenericAt_of_ne`、`isGenericAt_of_cCone`、`causalGeneric` | 库 `isGenericVec_iff`；分 2e^{2τ}|𝐯|²≠(v⁰)²（空间横向见证）与 =（平面内见证 (e^{2τ}|𝐯|², v⁰𝐯)）两类；𝐯=0 落入前者；原量词（所有最大域 D），用 D 非空取点，不靠无全 ℝ 曲线空真 |
| §4 陷获球 | `sphere_nonempty`、`isCompact_sphere`、`stPatch`（`fderiv_stPhi`、`stPhi_spacelike`、`stPhi_image`、`stPsi_continuousOn`）、`isSpacelikeSubmanifold_sphere`（FlrwTrapped） | 两个立体投影 patch 覆盖 |
| §4 第二基本形式 | 任意 patch：`patch_d0/dd0/sdot_d/second`、`secondFF_eq`、`secondFF_diag`、`null_normal_cases`（库 `null_normal_dichotomy`）、`normal_trace`、`future_null_normal_trace` | 从参数化与实际 Γ 计算；全部 future null 法向、全部诱导正交基；膨胀 λ(−4±2/r) |
| §4 HP 触发 | `isTrappedPatch_one`（单位球每个 patch）、`isClosedTrappedSurface_one`、`hpTrappingCondition`（第一支） | r=1：−2λ、−6λ |
| §4 负控 | `quarter_bad`（实际 future null 外法向 kOut 与实际正交基，迹 −4 即外向膨胀 +4）、`not_isTrappedPatch_quarter`、`not_isClosedTrappedSurface_quarter`、`quarter_control` | 数学负命题（同 S₂、同 T=−1）；1/4 球本身是真实闭类空 2-面 |
| §4 范围负控 | `controlP_scope`（FlrwPackage，取自 `planeWave_curvature_pair_strictness`） | New∧¬Old 但 ¬CausalGeneric；不新增 KG 包装 |
| §5 守恒量 | `geod_momentum`、`geod_energy`（`gA_vel_const`）、`clock_hasDerivAt`、`clock_deriv_sq`（T′²=ε+|P|²/T⁴） | 任意测地线、任意区间 |
| §5 无全 ℝ | `false_of_deriv_ge`、`no_complete_future_causal_geodesic`、`no_complete_future_timelike_geodesic`、`no_complete_future_null_geodesic` | ε>0：T′≥√ε；ε=0：|P|²=K>0（否则 T′=0 与 future 矛盾），T²T′=√K，(T³)′=3√K；与 T<0 于 ℝ 矛盾。仿射参数由 `IsSpacetimeGeodesic` 本身；零速度由 CCone 排除 |
| §5 New | `timelikePlateauAverage`（空真）、`nullHalfLinePlateauAverage` | |
| §5 局部控制 | `ctrl_geodesic`：G(s)=(log(−s),0,0,0)，D=Iio 0，实际 future 单位类时仿射测地线 | 最大性不另证；最大域见证来自一般根 |
| §6 汇总 | `flrw_H_new_not_old`、`flrw_sg06_root`、`package_strict`、`vacuous_strictness`、`sg13_package` | 每项同一 S₂；条件均非结构字段 |

## 3 依赖分层（`audit/SG13Audit.lean`，`#sg13_dep_check`，运行内 PASS）

- 19 个模型定义（`sdot`、`g`、`metric`、`tf`、`spacetime`、`clock`、`sphere`、立体投影、`kOut/kIn`、显式候选 `Gam/DGam/Rf/gMat/ginvMat`、`ctrlG`）不触及 Γ/riem/ricci/Rm/潮汐/genericity 张量、任何包内概念或 HP 结论：曲率是算出来的。
- 9 条空真诊断结果（无全 ℝ 三条、守恒量、`clock_*`、`false_of_deriv_ge`、`ctrl_geodesic`）不触及任何 HP 定理、完备性、平均条件、genericity、chronology 或陷获概念：**不从 HP 结论反推**。
- 11 条 H/¬Old/NCC 证明不触及 HP 结论。57 条正对照：Koszul `g_Γ`、trace `ricci`、`isGenericVec_iff`、`strictAntiOn_of_deriv_neg`、`gA_vel_const`、`null_normal_dichotomy`、`stPatch`、`hawking_penrose_halfline(_witness)`、`RicciConvergence.average_and_halfline`、`timelikePlateauAverage → no_complete_future_causal_geodesic`、`controlP_scope → not_causalGeneric` 等确在证明路径上。

## 4 证据边界

- 增量构建，未清缓存，无隔离重建；Mathlib pin 不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，未清理。
- 任务包 `tools/model_calculation.py` 的符号核算仅作设计依据；所有结论以 Lean 定理为准。本轮 Lean 读数与任务包预期一致，无约定差异。
- 依赖审计是正/负对照的结构检查，不作为模型严格性的数学证据。
- 自动交接：每次保存均原字节回读原件与快照并比较，记录真实时间/HEAD/status/hash/bytes（`history/autosave/*/receipt.json`）；字节回读不等于模型阅读全文。
- 跨项目：任务包内 VII16/GG21 记录未独立核验，不作前提；未写其他工程、Atlas/GG；无子代理。

## 5 未闭

非空全 ℝ 测试族上的严格性（负曲率平均补偿的适用性）；原 C² 版本；一般物理能量/压力/Λ 符号字典；高维/双覆盖；与 Tipler/Fewster 等平均条件的精确包含与新颖性。一般 HP 定理保持任意 S，一个 FLRW 见证不替代一般定理。
