# SG-12 审阅包说明（REVIEW PACKET）

阶段：SG-12（新科学阶段；SG-11R 已按合同接受，不返工旧数学）。基线 D=`d2ad301718b048194024f60a94a5856e4390abfb`（起点 HEAD `1d8521d` 仅多一个封存后 notes 记录提交，保留）。
验证源码点 V=`abccc37f1e73ba14b6ccd30c352632579972f08d`；运行 `sg12_run2`：`FINAL VERDICT: PASS (steps + structure)`（164 步 0 例外，结构检查 0 失败）。

## 1 唯一主目标与结论

`LorentzSpacetime.areaReconvergingDir_iff (S) (hk : S.CCone p k) (hnull : g_p(k,k)=0) : S.AreaReconvergingDir p k ↔ S.IsReconvergingDir p k`
（`Geometry/PointConeTrigger.lean`）。任意本库 C∞ 四维 S、点 p、future null k；不输入 Ricci/NCC、EFE/KG、chronology、genericity、budget、complete、已有共轭或负膨胀；
在实际最大 `geodDom` 上证明，不假设测地线全 ℝ。完整类型固定于 `audit/SG12Expected.lean`（检查点 C1 提交 `650add8` 先于证明写入；其后仅两处说明过的修正）。

## 2 合同逐项映射（SG12_CONTRACT §§1–4）

| 合同 | 声明（文件） | 说明 |
|---|---|---|
| §1 合法 frame 与存在性 | `IsConeFrame`、`exists_coneFrame`（PointConeVariation） | 由 `exists_null_frame_at` 证明，非额外物理条件 |
| §1 k_F(w)、Ψ_F、D | `coneDir`、`coneFamily`、`coneSlice`；`coneDir_zero`、`IsConeFrame.coneDir_null`、`IsConeFrame.eventually_cCone` | null 恒等式对所有 w；future 只在 w=0 附近 |
| §1 局部开 family 域与图内光滑 | `coneFamily_goodPt`（`geodFamilyP_good`）、`coneSlice_goodPt` | 每个 (0,t)，t∈D；无统一时间盒/全 ℝ/单射假设 |
| §1 实际角向导数 | `coneJ = varField(coneSlice j)`；`coneJ_jacobi`（`geodFamily_jacobi`）；`rep_coneJ_chart`；`coneFamily_chart_data`、`trD_coneDir` | J(0)=0、D_tJ(0)=f₀_j 为推出结论；坐标相容与初值图无关 |
| §2 Gram/面积 | `coneGram`、`coneArea`；`coneJ_perp`、`coneJ_decomp`、`coneGram_eq`（B=AᵀA）、`coneArea_eq_abs_det` | 纵向 G′ 分量允许并证明不进 Gram |
| §2 Θ 与正则点 | `coneTheta`；`hasDerivAt_log_coneArea`、`coneTheta_eq_theta`、`hasDerivAt_coneArea`（a′=aΘ，Θ=a′/a） | 只在 t∈D、a(t)>0 使用；顶点不取逆 |
| §2 顶点 | `tendsto_coneMatA_div`、`tendsto_coneArea_div_sq`、`tendsto_mul_coneTheta`、`exists_vertex_divergence` | 初始发散是定理，不是字段 |
| §2 规范独立 | `coneJ_frame_change`、`frameMatrix_orth`、`coneArea_frame_indep`、`coneTheta_frame_indep`、`areaReconvergingWith_congr`、`areaReconvergingDir_iff_forall`、`coneGram_chart` | null partner、O(2)（含反射）、加 k 屏平移；图选择 |
| §2 正仿射缩放 | `IsConeFrame.smul`、`mem_geodDom_smul`、`coneJ_smul`、`coneArea_smul`、`coneTheta_smul`、`areaReconvergingWith_smul`、`areaReconvergingDir_smul` | l₀→l₀/c、f₀ 保持；a_{ck}(t)=c⁻²a_k(ct)，Θ_{ck}(t)=cΘ_k(ct) |
| §3 新谓词 | `AreaReconvergingWith`、`AreaReconvergingDir`、`IsFuture/PastAreaReconvergingCone`（PointConeVariation） | 不调用旧 IsReconvergingDir / IsConjugateAlong（审计依赖排除） |
| §3 det0↔共轭 | `IsJacobiAlong.gA_vel_affine`、`coneMatA_det_eq_zero_iff`、`coneArea_eq_zero_iff` | 反向：g(G′,J) 仿射 ⇒ D_tJ(0)⊥k；frame 分解 + Jacobi 唯一性 ⇒ 非零屏核 |
| §3 两方向 | `isReconvergingDir_of_areaReconvergingDir`；`areaReconvergingWith_of_zero`（首零 T=sInf + MVT）、`isConeFrame_of_frameAlong`、`areaReconvergingDir_of_isReconvergingDir` | 处理共轭分支与较早焦散后的负 θ 点；不加“无先前共轭” |
| §3 cone/past/trigger/HP | `isFutureAreaReconvergingCone_iff`、`isPastAreaReconvergingCone_iff`（S.rev）、`HPTrappingConditionArea(Dual)`、`hpTrappingConditionArea(Dual)_iff`、`hawking_penrose_classical_area(_dual)(_witness)` | (i)(iii) 字面不变；见证 = 实际最大 G,D 有限不达到 LUB/GLB |
| §4 正控 q=2 | `pw_coneJ`、`pw_coneArea`、`pw_coneTheta`、`pw_coneTheta_pi_div_four`、`pw_coneTheta_three_pi_div_four`、`pw_coneArea_pos`、`pw_caustic_pi`、`pw_areaReconvergingDir`、`pw_isReconvergingDir_via_area`、`pw_cone_scope`（ConeAreaControls） | 单方向局部正控；γN 全 ℝ 最大、¬CausalGeneric |
| §4 负控 Minkowski | `mink_coneJ`、`mink_coneArea`、`mink_coneTheta`、`mink_not_areaReconvergingDir`、`mink_not_isReconvergingDir`、`mink_vertex_not_conjugate` | 数学负命题（Lean 结论）；导入隔离编译负控另列（`audit/SG12ImportNegative.lean`） |
| §4 c=2 / 反射 | `mink_coneArea_two`、`mink_coneTheta_two`、`mink_coneArea_reflect` | 一般定理实例化 |

## 3 依赖分层（`audit/SG12Audit.lean` 的 `#sg12_dep_check`）

- 12 个核心定义不达旧重汇聚/共轭谓词（IsReconvergingDir、Future/Past cone、IsConjugateAlong、LorentzMetric.IsConjugate、HPTrappingCondition）、HP 结论（hawking_penrose、hawking_penrose_classical、IsFutureTrapped、AllCausalGeodesicsConjugate）及 Ricci/NCC/TCC、两种平均、CausalGeneric/IsGenericAt、IsChronological、IsCausallyComplete、EFE/标量 EFE/KG/EKG、PlateauFocusingBudget/HPFiniteBudgetTrappingCondition。
- 14 个桥结果（主 iff、两方向、cone iff、trigger iff、焦散 iff、首焦散、顶点、frame 独立、缩放、area trigger 定义）不达上述物理/因果/全局假设与 HP 结论。
- 50 条正对照：实际族（geodAt、varField、geodFamily_jacobi、geodFamilyP_good）、度规 Gram（gA）、det/sqrt/deriv/log、null_expand、Jacobi 唯一性（IsJacobiAlong.eqOn）、`conjugate_of_det_zero_null_along`、MVT、旧谓词与 `S.rev`、经典根与 `exists_incomplete_end`；q2/Minkowski 控制均到达一般桥。

## 4 验证与证据（实际）

- 有效运行：`logs/sg12_run2/`（V2 `abccc37f1e73ba14b6ccd30c352632579972f08d`，2026-11-01T16:30:28+08:00 → 17:05:01+08:00），`FINAL VERDICT: PASS (steps + structure)`。
- 步骤：164 条命令行全部按期望退出（0 例外），130 个闭包模块各一次唯一 elaboration（`elab_logs_with_error_or_warning 0`），`module_coverage 129 modules OK`（root 模块本身不计入闭包列表）。
- 结构检查：`logs/sg12_run2.integrity.json` verdict `PASS`、0 失败，覆盖 130 闭包模块 / 130 唯一 elaboration / 164 命令行；`#print axioms` 128 条请求与输出逐一对应。
- 审计：`SG-AUDIT PASS`（130 模块、4121 常量、3170 公开；公理闭包仅 propext/Classical.choice/Quot.sound）、`SG-ELISIONS`（127 个含 ⋯ 的公开常量：121 仅证明参数、6 深度截断且已给深印、`unresolved after pp.proofs: []`）、`SG-DEP PASS`、`SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`。
- 身份（运行内 `logs/sg12_run2/identity.log`，对 BASE `d2ad301`）：`IDENTITY VERDICT: PASS`；3018 个 SG-11R 公开名 0 类型变化、0 缺失、0 模块迁移、0 可见性违例；新增 146 个；配置/三锁/CLAUDE.md 空 diff；root 仅 4 行 import；旧 SG-01…SG-11R 审计与期待类型全部作为回归步骤执行。
- 固定期待类型：`audit/SG12Expected.lean` 在本运行中以 `expected_types` 步骤执行（rc 0），每个 example 直接应用生产定理。
- 导入控制：`audit/SG12ImportControl.lean` PASS（桥/cone iff/HP 根都在 PointConeTrigger，ConeAreaControls 不在闭包）；`SG12ImportNegative.lean` 恰在其唯一 `#check` 处以 unknown identifier 失败。
- 失败历史保留：`logs/sg12_run1/`（V1 `fb6a538`，164 步 PASS、结构检查 FAIL：两个新定理名以 `'` 结尾使冻结检查器无法解析 `#print axioms` 行；公理输出本身 128 条齐全）。数学零改动，只改名 `hasDerivAt_log_coneArea_theta`、`pw_coneJ_eq` 后以新 tag 重跑。

## 5 证据边界与未闭

- 本轮为提交方自审；增量构建，未清缓存；未经外部复核、独立内核复验或隔离重建。
- 原论文全范围未闭：C²、一般物理能量/符号字典、高维/双覆盖、立体角观测释义；完整前提包严格性 H∧New∧¬Old（层 2b/3）未证，q2 控制 ¬generic 不计严格例；文献新颖性未确立。
- 未发现 HP1970 证明缺口；GAP_LEDGER 按 CLASSICAL_SCOPE 复核分类（P-01 对 1970 第三支无此缺口；L-01/L-02 文献线索；P-03 本库未覆盖；新增 P-08 已由本轮在 C∞ 内结案）。
- 无 push、上传、平台操作、对外发送；未写其他工程；未启动子 agent 或第二 cc；Lean v4.33.1、Mathlib `0df444a…` 与三锁、CLAUDE.md 未改。
