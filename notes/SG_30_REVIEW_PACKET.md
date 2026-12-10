# SG30 审查包（本轮 14 件之一）

阶段：**SG30_N（`sg30_run1` PASS）**。

本件在 SG30 完成后回填：C1/V/N/D、每个目标的类型/证明点/公理、模型与负控分项、未闭项、run 证据、两个原包 SHA/bytes 身份。

R 阶段只登记：SG30 尚无产出，不复制过期状态。

SG29R 已正式封存：R_V `31cc5de` / `sg29r_run1` PASS / R_N `ff1783f` / 两套 BASE IDENTICAL / R_D `e7ab0d9` / outer `/home/disk/lean-work/SingularityLab_SG29R_review.zip` 66582795 B SHA256 `1ab261d4be42b2fa752e16ad2c42ec0f7b2d80c2f743c4efb91b76eecd639636`。SG30 已完成封存（提交方）：SG30_V `4f32e76` / `sg30_run1` PASS / SG30_N `3f53f1b` / BASE IDENTICAL / SG30_D `823bebe` / `/home/disk/lean-work/SingularityLab_SG30_review.zip` 71073148 B SHA256 `263266364645d266e2c884f81e5faf3ba2e7405b5c849848afb17cf6a2e4c409`（本件 SG30 科学块即包内原文）。

## SG29R 科学块（R_N）

<!-- SG29R-SCIENCE:BEGIN -->
### 状态

SG29R 有限收口：合同口径内完成（SG29R_CLOSEOUT.md SHA256 `2ca3b41425c99d768d974c00ead7ed84d94657a3e7020e87943be04fdfad85a1` 的 §1–§4 必需项）；不是新科研目标，不代表完整 C²HP。正式运行 `sg29r_run1`（R_V `31cc5de8a17830234194fde1d5d547008a4c6537`，显式 V 且开始/结束 HEAD == V）`FINAL VERDICT: PASS (steps + structure)`：404 步零偏差、300 条 elaboration、`elab_logs_with_error_or_warning 0`、`IDENTITY VERDICT: PASS`（295/295 非根模块逐字节、5738/5748 旧公开名/记录、0 改型、新增 14 名）、`SG-AUDIT PASS` 300 模块 / 7638 常量、`SG-DEP PASS` 18 模块 / 120 常量、`SG-REG-INPUT PASS` 4 个一般目标、79 条显式 `#print axioms` 均为标准三公理；SG28 import 正控 rc0 与负控（唯一错误于 `ControlSHNullCorner`）rc1 均已实际执行。

### 唯一科学目标

在任意实际 `LorentzSpacetimeC2` 与任意开集 C 上，补齐 SG-29 原合同欠交的同一 k、Γ、J 有限段接口与具体消费者：原 SG-29 §6 刚性根的同一个见证给出公共测地 Γ 在 [a,T]（T = m + k(b−m)）上的实际单片 `CCPiece`、继承的 `LengthMaxIn`（原比较类全部量词）、同一 k 的接点速度关系 `vel γ₁ m = k • vel γ₀ m`，以及 θ 的 `Continuous`/`StrictMono`；并让非线性 SH、SH 类时/null、strict C² 双图 Rm/Rp 各自实际调用相应根并读回其返回量。

### 一般结果

- `rigidityStrongProps`：同一 k/Γ/J；`CCPiece Γ a T` 由 Γ 自身在 J 上的测地正则性、在 m 处取得的非零速度/因果值（`gA_vel_const`）与在 m 两侧经开域 EqOn 的真实 germ（`vel_congr_curve`、正仿射重参 `vel_comp_affine_local`）转来的未来向给出；`LengthMaxIn S C Γ a T` 由原 splice 的全部竞争量词、同外端点与真实长度相等转来；k 关系由公共 Γ 自身在 m 的 germ 读回（不另取比例系数）。
- `geodesicTheta_continuous`、`geodesicTheta_strictMono`：θ(t) = t + (k−1)·max(t−m,0)，k > 0 时严格递增；k ≠ 1 时不称原 splice 全局 C¹ 或仿射。
- 比较类仍是本库有限 C¹、逐片非零 future causal 的 finite PW 类；null 仍可为 null。

### 控制

- `controlSHNonlinStrong`：同一 `npt`、δ、Φ、R；实际闭片 [0,δ/2]、[δ/2,δ] 与实际 splice（逐点等于 `npt`）送入 §5 `maxForcesProportionalProps`，由其返回的 k 与真实非零接点速度 (1+δ)e₀ 读回 k = 1；原非仿射负控保留。
- `controlSHTLStrong`：SH 类时两片送入强根，由同一返回 k 与 λe₀、2λe₀ 读回 k = 2、T = 3，公共 Γ 的 `CCPiece`/`LengthMaxIn` 与实际长度 `properTimeC2 Γ 0 3 = 3λ`。
- `controlSHNullStrong`：SH null 两片同根，k = 2、T = 3、`properTimeC2 Γ 0 3 = 0`，`gA Γ 1 = 0` 且非 `TLPiece`（不升类时）。
- `controlTwoChartStrong`：strict C² 双图在 Rm 与 Rp 中各自一次强根调用，各由其返回 k 与实际 preferred 速度 λe₀+2λ²e₁、2λe₀+4λ²e₁ 读回 k = 2、T = 3 与长度 3λ；metric 在 0 非 C³ 保留。

### C1 链

强根目标 `SG29RSpec.RigidityStrongProps` 在 C1 提交 f6c34f9、四个强控制目标在 673d420 先于证明 typecheck 并独立提交；期待目标 harness `audit/SG29RExpected.lean` 共 5 条，与冻结目标精确同型。

### 未闭

P-03 OPEN（实际 C² 共轭消费、聚焦、全局因果/极限曲线、三触发组合与真实不完备主根仍缺）；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN。本收口不证明任意 PW 最大者 pregeodesic、最大者存在或无内部共轭（SG30 主目标）。
<!-- SG29R-SCIENCE:END -->

## SG30 科学块（SG30_N）

<!-- SG30-SCIENCE:BEGIN -->
### 状态

SG-30 唯一主科学目标：合同口径内完成（任务包 SG30_CONTRACT.md SHA256 `30e666e823d3c185911f50cf0eefb2ffa9bc89d38cfebed441ca4a705fd8ff06`）。正式运行 `sg30_run1`（SG30_V `4f32e762a625b04aed546c8d12b521188e4cab4d`，显式 V 且开始/结束 HEAD == V）`FINAL VERDICT: PASS (steps + structure)`：415 步零偏差、309 条 elaboration、`elab_logs_with_error_or_warning 0`、`IDENTITY VERDICT: PASS`（以已封存 SG29R 的 R_D 为基线：299/299 非根模块逐字节、5752/5762 旧公开名/记录、0 改型、新增 52 名）、`SG-AUDIT PASS` 309 模块 / 7718 常量、`SG-DEP PASS` 9 模块 / 80 常量、`SG-REG-INPUT PASS` 5 个一般目标、51 条显式 `#print axioms` 均为标准三公理；SG29R/SG29 及更早审计与期待类型回归、SG28 import 正/负控均实际执行通过。

### 唯一科学目标

任意实际 `LorentzSpacetimeC2` 与任意开集 C：非零 future causal 实际仿射测地段在 C 内真实同端点 finite PW 比较类中 `LengthMaxIn`，则对 `a ≤ t₀ < t₁ < b` 无实际 `IsConjugateAlong`（允许 t₀ = a，右端必须 t₁ < b；末端 t₁ = b 不排除；不逆推“无共轭 ⇒ 最大”）。

### 一般结果

- `pw3Props`：三片实际 C¹ future timelike 片在原 [a,b] 上接成真实 PW（a = t₀ 时删除零首片，不造退化片）、全外端点、闭片 EqOn、整段实际长度等于三片积分和，非退化中片长度严格为正。
- `familyStayIn`：实际联合连续 + [a,b] 紧性给出整段公共 δ（管引理），不以逐点 δ 代替。
- `conjugateScaleProps`：新证 γ̂(s)=γ(ls)、Ĵ(s)=J(ls) 的实际 covDA×l、曲率项×l²、Jacobi 与 `IsConjugateAlong` 正倍参数桥（既有 geodesic/vel 重参不等于共轭重参）。
- `unitTLConjugateLongerIn`：实际调用 SG24 `conjugateLonger`，三片 `radialVar` 经 `corrCommonFamily`（零校正场）联合连续 + `familyStayIn` 统一留在开 C，取真实非零小 s，`pw3Props` 给同 [a,b]/同外端点/全留 C 的 PW TL 竞争者，实际积分严格大于 b − a。
- `nullConjugateLongerIn`：实际调用 SG25 `nullConjugateConnection`，首片为已校正 `corrSlice`（不前接未校正 null 曲线）；原段实际长度 0（守恒范数 0），竞争者实际长度严格为正。
- `causalConjugateLongerIn`：任意非零 future causal 仿射速度；内部取常范数 q；q = 0 走 null 根，q < 0 以 μ = √(−q) 单位化、经新共轭桥移到 (μt₀, μt₁)、调用单位根，再以 `pwTL_comp_mul` 与长度不变性传回原 [a,b]；不以 LengthMaxIn 为前提。
- `maximalCausalNoInteriorConjugate`：把建设根的真实 d 送入原 `LengthMaxIn` 全量词得矛盾。
- `spliceNoInteriorConjugate`：实际调用 SG29R `rigidityStrongProps`，把同一 Γ、J、a、T 及其 `CCPiece`/`LengthMaxIn` 送入排除根；`mainRoot30` 为三块合取。

### 控制

- `controlPWTimelike30` / `controlPWNull30`：Spw 中 gamT / gamN 的实际共轭 (0, π)，[a, 2π]（a = 0 零首片、a = −1 真首片），实际开集 Cpw = {−2 < x⁰ < 2π + 1}：真实更长 PW 竞争者与 ¬`LengthMaxIn`；null 原长度 0。
- `controlPWNonUnit30`：gamT2(t) = gamT(2t)，实际范数 −4，经新桥得共轭 (0, π/2)，[0, π] 长度 2π，经全速度根得真实更长竞争者与 ¬`LengthMaxIn`。
- `controlPWEndpoint30`：末端共轭 (0, π) 于 [0, π] 仅为既有 family 边界（index 0、L(s) ≤ π、实际长度 π），主根要求 t₁ < b，不应用于此例，不冒称所有 PW 端点最大。
- `controlSHTLNoConj30` / `controlSHNullNoConj30`：SH 真实最大 splice 内部取得 `LengthMaxIn`；同 Γ 根 / SG29R 强根 + 排除根给 k = 2、T = 3、[0,3] ⊆ J、Γ 的 `CCPiece`/`LengthMaxIn`、无严格内部共轭；null 长度 0、join 处 null、非 `TLPiece`。
- `controlTwoChartNoConj30`：strict C² 双图在 Rm、Rp 各自一次同 Γ 根调用，各得 k = 2、T = 3、长度 3λ 与无严格内部共轭；metric 在 0 非 C³。

### C1 链

全部 9 个一般目标与 7 个控制目标于 C1 提交 c789819 先于任何 SG30 证明 typecheck；期待目标 harness `audit/SG30Expected.lean` 共 32 条（16 条事前登记 + 16 条证明后关闭，类型即 C1 具名 Prop）。

### 未闭

P-03 OPEN：本轮只给“实际长度最大因果测地段无严格内部共轭”；聚焦（完备 + Ricci + generic ⇒ 共轭）、全局因果/极限曲线/最大线实现、三触发与真实不完备主根仍缺；不证明任意 PW 最大者完整 pregeodesic、最大者存在或末端共轭排除。P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN。基线为已封存 SG29R（R_D `e7ab0d9`）。
<!-- SG30-SCIENCE:END -->
