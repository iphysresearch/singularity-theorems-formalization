# SG-26 审查包：一般实际 C² 时空的统一双端点 C¹ 局部指数反演与同一实际 Exp 的 Gauss 引理

日期：2026-11-05（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG25-Review-and-SG26-20261105/SG26_CONTRACT.md`（SHA256 `2974c0ed87c7d35612ca8551901a8dfd6ae02dbe6a3433ec6ce6a93c02d0969d`；节号索引 `notes/SG26_DIGEST.md`；设计复核 `SG26_PREP_REVIEW.md` SHA256 `2d579e20…2bb6`）。基线：已审 SG-25 交付 D `87c96f1d35b370e87113920a9368d99fdbb308c7`（起点 HEAD 为其 post-seal 后继 `9ee4652`，未 reset）。
SG-25 审查（任务包 `REVIEW.md` SHA256 `f080e36f…043f`）：完整数学合同静态接受；当前证据通过；开发过程不完全合规（部分语法检查绕过日志入口、自产 pyc 删除、fork-session 与旧空闲会话存活不能认证全程互斥、部分旧日志不可核）保留为历史，不回填。本轮写者情况：当前唯一活动写者为本会话（守护 2048017 下 pid 2048053，/clear 后新 transcript `902f8f82…`）；同项目旧空闲 cc 1787461（pts/7）与本会话 fork 前的前台父会话 1948660（pts/9）全程存活、空闲、未见写入，本会话未对其发信号（见 `notes/SG_HANDOFF.md` SG-26 段），不能认证全程单进程。

<!-- SG26-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 全部目标完成（Lean 证明，提交方自审）：唯一正式运行 V `e94af5f` / `sg26_run1` `FINAL VERDICT: PASS (steps + structure)`（349 步、259 闭包模块）。开发期偏差与写者情况见 `notes/SG_HANDOFF.md` SG-26 段。输出只闭零截面附近统一双端点 C¹ 局部指数反演与同一 Exp 的 Gauss（见“未闭”）。

### 唯一科学目标

任意有限维 E、任意实际 `LorentzSpacetimeC2 E X`（chart metric 仅 C²、Γ 仅 C¹、R 仅连续）、任意 atlas chart e、p∈e.source：由同一 SG-22 `famC e 0 (x,v)` 的 time-1 端点（C1 纯定义 `expCurve`/`expPoint`/`expRead`/`endPair`）证明零截面附近的双端点统一 C¹ 局部指数反演，并在同一合法域证明同一实际 Exp 的 Gauss 引理；合同 SHA256 `2974c0ed87c7d35612ca8551901a8dfd6ae02dbe6a3433ec6ce6a93c02d0969d`。无外部 normal 数据/可逆/log/Gauss/因果证书输入；端点与 log 只称 C¹；不要求 flowD²、联合 C²、Γ C² 或 R 可微；一般核心不消费旧 C∞ `UNData`/`expC`/`gauss`。

### 一般结果

`uniformLocalExp`（主根）：同一 ρ、κ=1/2、r、Φ 同时给出共同域、零截面、双端点 log、径向、Gauss 五块。
`expCommonDomain`、`expZeroSection`（§4）：`exp_tube` 沿实际常值测地线用 SG-22 `locRep_along`（任意合法输入 chart e）与紧 tube 引理在 [−1,2] 给同一乘积数据球上每个时刻 `LocRep` 与留图；J=(−1/2,3/2) 内实际 domC、留在 e.source、J 上实际测地、0 处读数 (x,v)，相读数 (t,x,v) 共同 C¹、X 值位置共同连续、expRead 联合 C¹。`LocRep.varEq` 给实际初值 Fréchet 导数及一阶变分方程；零速处实际线性化 spray `hasFDerivAt_geodesicField_zero` 为 (j,w)↦(w,0)（只用 Γ 可微），区间常值性给初值导数 (ξ+tη,η)，于每个 (x,0) 真实 HasFDerivAt：D expRead=ξ+η、D_v expRead=id，endPair 导数为可逆 shear（实际 ContinuousLinearEquiv，逆 (a,b)↦(a,b−a)）；不求流的二阶初值导数。
`expTwoPointLog`（§5）：`exists_log` 在同一实际 endPair 上用 Mathlib C¹ 反函数定理（strict 导数局部同胚）；纤维导数 `fderiv∘inr` 连续且在 (x₀,0) 为 id，可逆算子开集给较小乘积球上实际 E≃L E 并等于 fderiv、纤维单射；Φ x y=(P.symm (x,y)).2 为透明投影，读回 expRead x (Φ x y)=y 与 X 中端点 e.symm y；Φ 联合 C¹（每点实际可逆导数 `prod_fst_equiv` + `contDiffAt_symm`），Φ x x=0，明确局部唯一范围（x∈B(x₀,r)、v∈B(0,ρ)、expRead x v∈B(x₀,r)），对角 DΦ(ξ,η)=η−ξ、D_yΦ=id。
`expRadial`（§6）：本轮由链式法则与二次 spray 方程真证实际 C² 仿射重标（`IsGeodesic.comp_mul`、`IsSpacetimeGeodesic.comp_mul`），配合 SG-19 最大唯一性得 `famC_radial`：t∈domC(x,v) ⇒ famC(x,v)(t)=famC(x,t v)(1) 且 1∈domC(x,t v)（t=0 经实际常值测地线单独处理）；`radialProps_of_tube`：[0,1] 上 t•v∈B(0,ρ) 与径向相等，由开速度球与开时间段取 1 的两侧 δ 邻域并延拓径向相等，eventualEq 于 1，真实导数 ∂ₜ[e∘expCurve](1)=D_v expRead(x,v)(v)。
`expGauss`（§6）：`gaussProps_of_tube`：数据曲线 v+s•u 的实际 varField 由 SG-22 `LocRep.variation` 为 J 上实际 Jacobi，e 读数 J(0)=0、D_tJ(0)=u、J(1)=D_v expRead(x,v)(u)（同一 time-1 相读数的真实初值 fderiv 识别），速度读数 0 处 v、1 处 D_v expRead(x,v)(v)；SG-24 实际配对 `jacobi_tangent_affine` 给 g(J,γ′)(t)=t·g_x(u,v)，t=1 读出 Gauss g_{expRead x v}(Dexp u, Dexp v)=g_x(u,v)，对任意 u∈E（只依 u 缩数据参数）。
`expChartChange`（§7.2 一般）：x∈e.target、e.symm x∈e′.source ⇒ 实际 transition 点与 transition 导数作用于 v 的 e′ 数据给同一曲线与同一 domC，端点读数按 transition 相关。

### 控制

`controlHalfExp`（§7.1 SH 平直半空间）：`chart_affine` 由任意实际 SH 测地自身方程给读数 x+t v；留在 U={x₁<1} 的坐标直线为实际测地，故同一 expCurve 读数 x+t v、expRead=x+v；在 chart.symm 0 调一般主根，球内 expRead=x+v、Dexp=id、Gauss 读回 Minkowski η，Φ x y=y−x 由一般根自身读回式识别。`negativeHalfExpDomain`：(0,e₁) 的每个合法时刻读数 t e₁ 且 t<1，1∉domC；total expRead 值 ≠ e₁。
`controlTwoChartExp`（§7.2 strict C² 双图，eMinus 下 metric 在 0 非 C³）：两图各在 H.symm 0 调一般主根；本轮仿射重标 + `locRep_along` 识别两图 famC(0,c e₀)=gamma(c·)；|c|<ε 时同一实际端点 gamma c 的 eMinus 读数 c e₀、ePlus 读数 c e₀+c² e₁，两 log 各自局部唯一读回 c e₀，两图 Gauss 实例；c≠0 两读数不同（跨 chart 分量不能直接认同）；一般 chart 协调实例化。
`controlPWExpKernel`（§7.3 PW q≡2，self chart，非零数据 (0,π e₀)）：γN(πt) 为实际测地；`locRep_along` 沿同一非零实际曲线给 domC=ℝ、expCurve=γN(π·)、每时刻 LocRep；[−1,2] 紧 tube 给开数据球上 (−1/2,3/2) 合法时刻与 C¹ 端点、(0,π e₀) 真实 Fréchet；`jPWpi`=(sin(πt)/π)e₂ 为实际 Jacobi（J0=0、D_tJ0=e₂、J1=0）；v+s e₂ 的实际 varField 由 Jacobi 唯一性等于 jPWpi，time-1 读数即真实端点导数 ⇒ D_v expRead(0,π e₀)(e₂)=0、e₂≠0、该微分非单射；未用近零 IFT 球或不可微时 fderiv 默认值。

### C1 链

C1 提交 `a687b0076915c1444a2ecab439a39eab34ce1573`（主证明之前；`C2ExpDefs.lean` 纯定义、`SG26Spec.lean` 7 个一般目标、`SG26CtlSpec.lean` 4 个控制目标）；`audit/SG26Expected.lean` 11 条逐条 exact 原式；规格修订：无（C1 三文件字节不变，身份检查强制）。

### 未闭

只称统一局部指数反演/正常数据：径向测地在较大合法 chart 域存在，不称小球 geodesically convex，不给全局逆，PW 控制正说明零截面附近的可逆性不能外推到全部合法初速度。局部因果比较/最大性、C² Chron/Caus 与最大曲线类、push-up/角点/极限曲线、聚焦与原三触发的 C² 组合及完整 C² Hawking–Penrose 主根均未闭；SG-24/25 的类时/null 共轭变形尚未接入同一曲线类；高维/双覆盖、平均条件文献精确关系/新颖性另 OPEN。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG26-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | 义务 | 目标 | 生产定理（模块） |
|---|---|---|---|
| §3 | 纯 expCurve/expPoint/expRead/endPair | `C2ExpDefs` | 定义（C2ExpDefs） |
| §4.1–4.2 | 共同真实域、留图、测地、相读数共同 C¹、位置连续、expRead C¹ | `ExpCommonDomain` | `LorentzSpacetimeC2.expCommonDomain`（C2ExpDomain） |
| §4.3–4.4 | expRead(x,0)=x、真实 Fréchet ξ+η、D_v=id、endPair shear 可逆 | `ExpZeroSection` | `LorentzSpacetimeC2.expZeroSection`（C2ExpDomain） |
| §5 | 纤维单射/D_v 可逆、双端点 C¹ log、Φ(x,x)=0、局部唯一范围、DΦ=η−ξ | `ExpTwoPointLog` | `LorentzSpacetimeC2.expTwoPointLog`（C2ExpLog） |
| §6 | 径向重标、1 的两侧邻域、t=1 真实导数 | `ExpRadial` | `LorentzSpacetimeC2.expRadial`（C2ExpRadial） |
| §6 | 初值 Jacobi、配对 t·g_x(u,v)、Gauss | `ExpGauss` | `LorentzSpacetimeC2.expGauss`（C2ExpRadial） |
| §4–§6 | 主根（同一 ρ,κ,r,Φ） | `UniformLocalExp` | `LorentzSpacetimeC2.uniformLocalExp`（C2ExpRadial） |
| §7.2 | 一般 chart 协调 | `ExpChartChange` | `LorentzSpacetimeC2.expChartChange`（C2ExpRadial） |
| §7.1 | SH 正控 | `ControlHalfExp` | `HalfSpace.controlHalfExp`（C2ExpCtlHalf） |
| §7.1 | SH 负控 1∉domC(0,e₁) | `NegativeHalfExpDomain` | `HalfSpace.negativeHalfExpDomain`（C2ExpCtlHalf） |
| §7.2 | strict C² 双图 | `ControlTwoChartExp` | `TwoChart.controlTwoChartExp`（C2ExpCtlTwo） |
| §7.3 | PW 共轭核 | `ControlPWExpKernel` | `PlaneWave.controlPWExpKernel`（C2ExpCtlPW） |

## 2. 依赖边界

`#sg26_dep_check`（`audit/SG26Audit.lean`）：一般核心（C2ExpDefs/Domain/Log/Radial）常量级不触及 smooth `LorentzMetric`/`LorentzSpacetime`、旧 smooth 指数映射/正常邻域（`ExpMap`/`LocalNormal`）、二阶/长度变分、非极大、共轭、flow/Nemytskii、控制或 HP；只到 Lorentz/Koszul 代数、SG-17…SG-25 C² 层（实际用到 SG-19 最大测地、SG-21 相流、SG-22 紧族/变分、SG-23 常值测地、SG-24 配对引理）、C1 文件、复用表内的度量无关工具以及 Mathlib（C¹ IFT、连续线性代数、实分析）。正向调用检查：主根调用五块；log 调用 Mathlib 的 strict-导数局部同胚、`contDiffAt_symm`、`hasFDerivAt_symm`、可逆算子开集；tube 调用 `locRep_along` 与紧 tube 引理；零截面调用 `LocRep.varEq` 与线性化 spray；径向调用仿射重标与 `famC_spec`；Gauss 调用 `LocRep.variation` 与 `jacobi_tangent_affine`；控制调用一般根。模块级披露：核心经 SG-24 C1 文件 `SG24Spec` 间接 import `AlongFrame`/`ConjugateNull`/`Conjugate`/`C2SpacetimeBridgeDefs`（仅模块级，见 `audit/SG26ImportControl.lean`）。非 PW 控制不触及旧 smooth 层与桥；PW 控制按惯例经单向 smooth→C² 桥使用冻结平面波对象。

## 3. 证据边界（不得扩大）

提交方自审；未经独立内核复验或隔离重建；增量构建（未清缓存）。结果为零截面附近的统一局部 C¹ 指数反演与 Gauss，不是小球测地凸性、全局逆或任何因果比较；控制只检验一般根，不提供 H∧New∧¬Old 完整见证。

## 4. 正式验证证据（提交方自审）

- 唯一正式运行：V `e94af5f88f6844b5f61e5b41c329de0e6167aafe`（代码与 T `154ddff` 相同，另含 handoff/history 快照与开发日志），run_id `20261105T125708Z-2316402-sg26_run1`，2026-11-05 20:57:08–22:42:48 +08，setsid 脱离；`FINAL VERDICT: PASS (steps + structure)`；console `logs/sg26_run1.console.log` 146 B SHA256 `b641a9f2cf5db79544d3914a882be92d481c18bbb796fc77dc9aab6c63319a80`。
- 结构报告 `logs/sg26_run1.integrity.json`：PASS，0 失败；349 命令/349 唯一步/259 闭包模块/259 elaboration；349 步全符合预期（325×0、24 个预期非零均在目标处失败）；259 个 elaboration（含 root）0 error/0 warning；源 pre/post 一致（507 路径）；`lake build` 8965 jobs。
- 审计：SG-AUDIT PASS（259 模块/7146 常量/5375 公开，标准三公理）；SG-ELISIONS 189（182+7）；SG-DEP PASS（9 模块 95 常量，核心 30）；SG-REG-INPUT PASS（7 目标 32 binder）；SG-AUDIT-LOCAL PASS；67 条 `#print axioms` 请求 = 输出 67，均为 `[propext, Classical.choice, Quot.sound]`；SG-25…SG-06 审计/期待/导入控制回归 PASS；SG-26 导入控制 PASS（17 常量、74 项目模块、73 禁止模块均不在闭包）、负控在 `controlPWExpKernel` 处失败。
- 身份：PASS（249/249 非 root 模块字节同、C1 三 blob 相等、5297 名/5306 记录全保留、0 类型变化、新增 69、可见性 0 违例）；禁洞扫描 348 文件 0。
- 运行历史：本轮只有 `sg26_run1` 一次正式运行（PASS），无失败/中断/被替代运行。类型附录 `notes/SG_26_TYPES.md` 由 run1 审计生成（666353 B，SHA256 `8602bd0e…6b4a`）。
