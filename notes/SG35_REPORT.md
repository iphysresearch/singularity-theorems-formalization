# SG35 报告（2026-11-12；P-03 主线 Q2a：曲面起点实际变分桥）

<!-- SG35-VERDICT:BEGIN -->
**SG35 提交方结论（P-03 主线 Q2a）：4/4 一般目标 + 根 + 8/8 登记控制 + 1 个复核后直接控制闭合（机器 PASS）；独立语义复核 ACCEPT_WITH_MINOR_ISSUES（无 high/medium；L1/L4 已于 V2 处置）。**
- 机器：唯一正式运行 `sg35_run1`（V2 `1d35193a1bf56eda6978bfe985740314d1444cb9`）`FINAL VERDICT: PASS (steps + structure)`，36/36 步符合预期，结构检查 `failures` 空；含隔离 clean build 339 模块 0 warning、**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0（39m58s，输出为空）**、6 个新模块逐模块 leanchecker、olean 同一性 332/332 + 6 新（对照 `sg34_run1`）、7 负控按因失败。
- 数学：在同一实际 C² 时空、同一曲面 σ、法测地线 γ、焦点 t₁ 与固定末端 γ(b) 上构造**实际分段曲面起点变分**（起点 `σ(u₀+sw)`、末端固定、中央 γ、变分场 = 给定断场，含 SG34 负断场），证明同一拼接对象的规范化能量 `E(0) = E′(0) = 0`、**`E″(0) = surfaceIndex`**（χ = −II、½ 归一化、拼接项相消），SG34 负断场被实现、焦点之后存在负能量的实际比较曲线（σ 到 γ(b)），并打包进冻结 G5/G11 二择一。
- 状态不变：P-03 = OPEN（Q2b、Q3–Q5 未做；负能量不是逐点类时）；P-07+ = `OPEN_WITH_CONTROLS`；不称未来方向、类时曲线、全局不完备、完整 C² HP、弱化或创新。
<!-- SG35-VERDICT:END -->

## 1. 提交链（worktree `.claude/worktrees/sg35-q2a`，分支 `worktree-sg35-q2a`，无 remote）

| 点 | 提交 | 时间（+08） | 内容 |
|---|---|---|---|
| BASE | `282fac33f677ffe31c4c7ad8eddaf3e9807518ff` | 05:07 | SG34 N 记录（`singularity-lab` 分支 HEAD；本轮由此分出 worktree） |
| C1 | `324ca6289292acb552b7e161ff62bdbc2ad44192` | 20:2x | `SG35Spec.lean`（构造 + G12–G15 + 根 + Ctl-16–23，**无证明**）、根 +1 import、合同、`scripts/sg35_run_logged.sh`、路线文件逐字节副本 `notes/NEXT_ROUND_ROUTE.md`、dev 日志、notes |
| V1 | `3b057d40` | 20:3x | WIP 检查点：直接控制 Ctl-16–21（**先于任何一般证明**；`SG35Ctl.lean` 只 import `SG35Spec` 与冻结控制） |
| V2' | `9341fe06` | 21:2x | WIP 检查点：G12（`SG35Chart.lean`、`SG35Head.lean`） |
| V3' | `f72ca5bf` | 21:5x | WIP 检查点：G13–G15、根、消费者控制 |
| V | `94256333e7822571b7afada74dd2548c1b6b8c40` | 22:0x | 审计 `audit/SG35Check.lean`、7 负控、`scripts/sg35_*`、notes（被复核对象） |
| V2 | `1d35193a1bf56eda6978bfe985740314d1444cb9` | 22:2x | 复核记录 `review/sg35/SEMANTIC_REVIEW.md`；复核后直接控制 `ctlSignNormDiscrimination`；负控 `SG35NegEndpoint` 残余化为 `⊢ False`；审计/结构检查计数更新（**正式运行对象**） |
| N | 本记录提交 | — | 正式运行记录、本报告、GAP_LEDGER、P03_MAINLINE、HANDOFF/PROGRESS/CROSS_PROJECT_LOG 与回读 |

依据：用户 2026-11-12 SG35-Q2a 任务书（“C1 = 每轮事前登记，不是 C¹ 正则”）与同日效率指令；长期路线 `notes/NEXT_ROUND_ROUTE.md`（逐字保存，未追改）。主检出 `singularity-lab` 仍在 `282fac33`，其未跟踪路线文件原样未动。

## 2. 精确结果（全部在任意实际 `S : LorentzSpacetimeC2 E X`）

同一 SG32/33/34 对象：曲面 σ（`IsNullNormalSurfaceAt`）、法测地线 `γ = normalGeo S σ ℓ u₀`（最大域 D）、SG34 曲面指标 `surfaceIndex w V₁ V₂ t₁ b = I(V₁;0,t₁) + I(V₂;t₁,b) + χ(w,w)`。

构造（C1，透明）：图卡 `c = chartAt E (σ u₀)` 中头片 `headRead … s t = c(γ t) + s V_c(t) + (1 − t/τ) K₀(s) + (t/τ) K₁(s)`，`K₀(s) = c σ(u₀+sw) − c σ(u₀) − s∂_wσ`（起点修正），`K₁(s) = c(radialVar γ V s τ) − c(γ τ) − s V_c(τ)`（拼接修正 = 冻结 SG-23 径向 s-测地线本身）；拼接曲线 `surfStartVar`（`t ≤ τ` 头片，`τ < t ≤ t₁` 径向 `V₁`，`t > t₁` 径向 `V₂`）；能量 `surfStartEnergy … b s = curveEnergyC2 (surfStartVar … s) 0 b = ½∫₀^b g(ẋ,ẋ)`（**同一对象**）。头片对 t 仿射、对 s 经 C² 修正项 `K₀(s)`、`K₁(s)` 依赖（复核 L3 的精确表述；目标断言 E′ 于 s 的邻域与 E″(0)，不断言 E 为 C²）。

| 目标 | 定理 | 内容 |
|---|---|---|
| G12 `HeadSecondVariation` | `SG35Head.lean` `headSecondVariation`（经 `head_aux`） | 曲面前提、V 沿 γ C¹、`V(0) = ∂_wσ`、`0 < τ ∈ D`、`γ([0,τ]) ⊆ c.source` ⇒ ∃δ：头片起点 `= σ(u₀+sw)`、`τ` 处 `= radialVar γ V s τ`、各切片 C¹；中央 γ、变分场 V；`E₀′(0) = g(V,γ′)|₀^τ`；**`E₀″(0) = I(V;0,τ) − II_ℓ(w,w)`** |
| G13 `SurfaceStartBridge` | `SG35Bridge.lean` `surfaceStartBridge` | 任意断场（V₁,V₂ 沿 γ C¹、`V₁(0) = ∂_wσ`、`V₁(t₁) = V₂(t₁)`、`V₂(b) = 0`、`0 < t₁ < b ∈ D`；**不需正交假设**）：存在小 τ₀；对每个满足图卡条件的 `0 < τ < t₁`，拼接族为实际曲面起点变分（`IsSurfaceStartVariation`：起点在 σ、末端 `γ(b)`、两处精确拼接、`[0,b]` 连续、三段闭区间 C¹、中央 γ、变分场 `(V₁,V₂)`），`E(0) = 0`、`E′(0) = 0`、**`E″(0) = surfaceIndex`** |
| G14 `FocalSurfaceVariation` | `focalSurfaceVariation` | SG34 G10 前提 ⇒ 同一平行 P（`P(t₁) = −D_tY_s(t₁)`），SG34 负断场 `(Y_s + εW, εW)`（`ε = conjEps α β′`）的曲面指标 `= −2εα + ε²β′ < 0`，被实际曲面起点变分实现（`E″(0) = −2εα + ε²β′`），且小 `s ≠ 0` 时拼接切片能量 < 0 |
| G15 `TrappedSurfaceVariationPackage` | `trappedSurfaceVariationPackage` | 冻结 G5/G11 前提 ⇒ 同一标架/最大域：焦点分支（`t₁ ≤ d/(−θ)`）中对每个 `b ∈ D, b > t₁` 存在可容许断场 `Q = surfaceIndex < 0`，被实际曲面起点变分实现、负能量切片；或沿 ℓ 正向仿射参数不完备 |
| 根 | `sg35MainRoot` | G12 ∧ G13 ∧ G14 ∧ G15 |

关键证明点：
- 纯图卡 C² 二阶变分恒等式 `LorentzMetricC2.sg35_second_var_algebra`（`SG35Chart.lean`）：`½∂_s²g(∂_tΦ,∂_tΦ)|₀ = g(D_tV,D_tV) − g(R(V,T)T,V) + (g(A,T))′`，只用 metric compat、`compat_deriv`（D²g，g 为 C² 故存在）、无挠、`DΓ` 对称、曲率度量反对称；测地方程只用于 `(g(A,T))′ = g(D_tA,T)`。
- `SG35Chart.head_chart`：积分号下两次求导（冻结 `hasDerivAt_integral_of_sDeriv`）、紧盒（`exists_box`）、FTC；边界项 `g(A,T)|₀^τ`。
- 归一化与符号：`E` 为 ½ 归一化、`indexForm` 不减半；起点 `−g(A(0),ℓ) = −II_ℓ(w,w)`，经冻结 SG32 G1 `χ(w,w) = −II_ℓ(w,w)`；τ 处 `A(τ) = K₁″(0) + Γ(V_c,V_c) = 0`；`t₁` 处两径向片同一 s-曲线（值相等），拼接项相消；`E′(0)` 伸缩为 `g(V₂(b),γ′(b)) − g(∂_wσ,ℓ) = 0`。
- 正则缺口的精确说明（为何新构造）：C² 下指数映射仅 C¹，冻结 SG-04 `surfVar`（光滑层 C³）与任何 log 型起点修正不给能量二阶导；SG-23 径向族起点只与 σ 相切、SG-33 法族末端不固定（Ctl-20 负控）。

## 3. 控制（实际 C² Minkowski `Smink`、单位球、d = 2、w = uStd 0）

| 编号 | 定理 | 方式 | 内容 |
|---|---|---|---|
| Ctl-16 | `ctlSurfaceStartNumbers` | 直接 | 内向、τ = 1/2、t₁ = 1、b = 2：起点在球面、末端 `γ(2)`、`E(s) = (79/242)s² + k + k²`（`k = √(1−s²) − 1`）、**`E″(0) = −42/121`**（归一化核对；与 SG34 Ctl-13 曲面指标一致） |
| Ctl-17 | `ctlFocalZeroEnergy` | 直接 | 焦点场 `(1−t)∂σ` 到焦点 `γ(1)`：`E = s²/2 + k + 2k²`、`E″(0) = 0` |
| Ctl-18 | `ctlOutgoingEnergy` | 直接 | 外向反控：`E = s²/2 − k + 2k²`、`E″(0) = 2 = I + χ_out` |
| Ctl-19 | `ctlBoundarySign` | 直接（II 经冻结 G1） | `χ = −1`、`II = 1`、`I = 79/121`、`surfaceIndex = −42/121 = I + χ` 且 ≠ `I − χ`、`I`、`2(I+χ)`、`(I+χ)/2` |
| Ctl-20 | `ctlNaiveEndpoints` | 直接 | SG-23 径向族起点 `(0,s,0,1)` 不在球面；SG-33 法族不固定 `γ(2)` |
| Ctl-21 | `ctlJunctionMismatch` | 直接 | 拼接值不等 ⇒ `s ≠ 0` 时拼接点不同 |
| Ctl-22 | `ctlSurfaceVariationConsumer` | 经 G15 | 内向球焦点 `t₁ = 1`，`b = 2` 实际曲面起点变分 `E″(0) < 0`、负能量切片 |
| Ctl-23 | `ctlOutgoingNoNegEnergy` | 经 G13 + 冻结 SG34 `ctlOutgoingNoNegIndex` | 外向球一切可容许断场的实际曲面起点变分 `E″(0) ≥ 0`（导数唯一性） |
| 复核后 | `ctlSignNormDiscrimination` | 直接（非 C1 目标） | 导数唯一性：Ctl-16 族的 `E″(0)` 不是 `I − χ`、`I`、`2(I+χ)`（复核 L1） |

负控（`review/sg35/negctl/`，预期失败）：错号值（`I − χ`）、×2 归一化、末端不固定（残余 `⊢ False`）、拼接不等（残余 `⊢ False`）、伪依赖边、sorry 公理闸、`skipKernelTC` 内核注入（leanchecker 拒绝）。如实说明：错号与 ×2 两负控失败于算术步（复核 L1），真正的区分由 Ctl-16 直接值 + Ctl-19 + `ctlSignNormDiscrimination` 给出。

## 4. 机器验证（A 类）

唯一正式运行 **`sg35_run1`**：入口 `scripts/sg35_verify.sh sg35_run1 1d35193a…`（在 worktree 内；`setsid` 脱离；stdin/stdout 用 worktree `.lake/` 内普通文件而非 `/dev/null`；启动前 load 3.66/3.51/3.24（96 核），无竞争的本工程 verify/leanchecker；重型步骤在运行内串行），run_id `20261112T142139Z-3471358-sg35_run1`，22:21:39 → 23:16:21（+08）。

- 项目侧：HEAD == V 且已跟踪树干净（始末两次）；`c1_unchanged`（C1 是祖先、`SG35Spec.lean` blob C1 = V、5 个证明文件在 C1 不存在）；`lean_scope`（BASE→V 只新增 SG35 Lean 文件、审计、负控与根追加 6 行 import）；源码绑定；`lean_source_scan` 8 文件 0 发现；原始扫描 CLEAN。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG35-isolated-sg35_run1/`（17 GB，保留）；`git clone --no-hardlinks` 于 V、detach、去 remote、起始无 `.lake`；依赖缓存 `cp -a`（包 rev = manifest：PASS；披露：复用固定依赖缓存，Mathlib olean 不重建）。
- **clean build**：`lake build SingularityLab` rc 0（22:22:15 → 22:33:22），`Built SingularityLab` 339 行、`Built Mathlib` 0、warning 0。6 个新模块单独 elaboration 输出为空（0 warning）。
- **绑定检查** `audit/SG35Check.lean`：`SG35-BIND PASS`；30 条依赖边全真（G12 达 `head_chart`、`sg35_second_var_algebra`、`compat_deriv`、`g_riem_antisymm`、`hasDerivAt_integral_of_sDeriv`、`contDiffAt_radialZeta`、`rep_covDA`、`riemA_chart`、`maxGeo_spec`；G13 达 `head_aux`、冻结 `radialSecondVariation`、`weingartenBridge`、`normalGeo_null`、`gBase_ell_tan`、`indexDensity_continuousOn`、`radialVar_of_zero`；G14 达冻结 SG34 `surfaceFocalIndex`、G13、`lt_of_deriv2_pos`；G15 达冻结 SG34 `trappedFocalIndexPackage`、G13；消费者控制达 G15/G13 与冻结控制）；45 行独立性全假（7 个直接控制 × 6 个 SG35 一般定理 + `SG35Ctl` 不 import 任一 SG35 证明模块）；声明表 137（spec 43 / 其他 94），非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 4（`SG35Chart.phi`/`uvel`、`HeadConcl`、`kk`，均以 rfl 绑定）；15 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`（结构检查对 Lean 的长行换行做稳健解析，见 `sg35_integrity.py` 头注）。
- **内核**：6 个新模块逐模块 `leanchecker` rc 0、输出为空；**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0、输出为空（22:36:22 → 23:16:20，39m58s）**。
- **olean 同一性**：`OLEAN-IDENTITY PASS unchanged=332/332 new=6`（对照 `logs/sg34_run1/oleans.sha256`）。
- **负控**（`scripts/sg35_expect_fail.sh`，失败须带指定诊断且非基础设施失败）：`SG35NegBoundarySign.lean:11:49`、`SG35NegNormalization.lean:10:53`、`SG35NegEndpoint.lean:8:38`（残余 `⊢ False`）、`SG35NegJunction.lean:9:70` unsolved goals；`SG35-NEGDEP false edge not reached`；`SG35-NEGAX nonstandard axiom: [sorryAx]`；`skipKernelTC` 注入的假定理 `#print axioms` 显示无公理而 `leanchecker` 报 `(kernel) declaration type mismatch, 'SG35Neg.bad'`。
- 结论文件：`logs/sg35_run1/FINAL_VERDICT.txt` SHA256 `adacffc24876af09f2f734fbdcc59289d4e7aee9777c76a312e8180c6317205a`；`logs/sg35_run1.integrity.json` SHA256 `932f2d8031a1084395cc1b88a7644a71099175ab5cd710301cc8b6ae6c7ed584`（PASS，failures 空，36 行，358 源码路径）。

## 5. 独立语义复核（B 类）

一次本地只读子代理：`review/sg35/SEMANTIC_REVIEW.md` = **ACCEPT_WITH_MINOR_ISSUES**（无 high/medium）。L1（负控只检验算术）→ 新增直接控制 `ctlSignNormDiscrimination`；L4（末端负控残余非 False）→ 负控改为分量化 `⊢ False`；L2（断场每段须在整个 D 上 C¹、单一断点）、L3（“多项式/C²”表述不精确，已在 §2 改述）、I1（Minkowski 控制不检验 τ 拼接修正与曲率符号，仅一般证明覆盖）、I2（Ctl-19 的 II 经冻结 G1）、I3（未声明 (s,t) 联合正则，Q2b 可能需要）、I4（`t₁ < b` 需虚拟分点）均在此披露。

## 6. 剩余缺口（P-03 仍 OPEN）

- **Q2b**（下一轮）：负能量不是逐点类时；纵向修正到实际分片 C¹ 类时曲线、局部未来类时曲线（未来性相对 `timeField` 显式作前提并证明修正后保持）；可能需要拼接族的 (s,t) 联合正则（I3）。
- Q3（全局因果）、Q4（闭 trapped surface 紧性）、Q5（Cauchy 面矛盾 ⇒ 真实不完备）；θ 基无关性；完整 C² HP。
- 内向球 pre-focal（`b ≤ t₁`）all-field 锐性仍 OPEN。
- 断场范围：每段在整个 D 上 C¹、单一断点（L2）。
- P-07+ = OPEN_WITH_CONTROLS；不声称弱化/创新（Fewster–Galloway / Fewster–Kontou 仅为路线文件中的待核线索，本轮未作任何对照结论）。

## 7. 环境与边界

Lean v4.33.1、Mathlib `0df444a`（锁不改）；worktree `.lake` 自主检出整体复制（未共享、未重建依赖）；验证互斥锁为 worktree 内 `.lake/sg08r_verify.lock`（运行期间主检出无任何验证进程）；未 push/上传/删除他人文件/改依赖/改他工程；同机 GG39 打包进程未触碰；主机 `/dev/null` 现为字符设备（非本会话所致）。
