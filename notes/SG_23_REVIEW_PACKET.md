# SG-23 审查包：一般实际 C² 时空的径向固定端点变分、实际二阶能量／固有时变分与负指数的类时非极大性

日期：2026-11-04（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG22-Review-and-SG23-20261104/SG23_CONTRACT.md`（SHA256 `e540f0f79899c8f32fa5deb929428bcab1baec95873e10ec79e9f6cad6ee747d`；行号索引 `notes/SG23_DIGEST.md`；预备审查 `SG23_PREP_REVIEW.md`）。基线：已审 SG-22 交付 D `2417b0313c1d9f6675a0f9dee5351c76bb54b342`（起点 HEAD 为其 post-seal 后继 `1e90708`）。
SG-22 审查（任务包 `REVIEW.md`）：完整数学合同接受；过程限定（两份 CLEAN 临时 Lean 文本写盘后预检、旧空闲会话未停）保留为历史，不回填。本轮开工首次自动保存后已逐个正常停止 3 个同工程空闲旧会话（`logs/sg23_dev/old_session_stop1.log`），此后本会话为唯一写者。

<!-- SG23-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 全部目标完成（Lean 证明，提交方自审）：有效验证 V3 `6da0f73` / `sg23_run4` `FINAL VERDICT: PASS (steps + structure)`；`sg23_run1`（V `b124bea`，7 条 linter warning）FAIL、`sg23_run2`（会话结束被终止）INCOMPLETE、`sg23_run3`（V2 `351ec7c`）PASS 但其 core r1/外层草稿因派生工具轮次标签错写不交付，均原样保留。合同 SHA256 前缀 e540f0f79899c8f3。

### 唯一科学目标

任意有限维 E、任意实际 `LorentzSpacetimeC2 E X`、任意实际测地线 γ、a<b、[a,b]⊆I、任意 `C1Along` 场 V（固定局部图代表 C¹，不要求 V C²、metric C³、Γ C²、R C¹ 或 F 联合 C²）：真实径向族 F(s,t)=maxGeo(γt)(Vt)0 s（s 方向实际测地、t 方向比较曲线）→ 有限 s 严格固定端点（Va=Vb=0，零初速唯一性）→ U=∂ₜF 为实际 Jacobi 场、只对 s 求导的实际二阶能量变分与合法积分求导 E''(0)=I(V) → 单位 future timelike γ、V⊥γ' 时固有时 L''(0)=−I(V) → 负指数 I(V)<0 给出实际更长的 C¹ future timelike 同端点曲线。

### 一般结果

`radialSecondVariation`（§3–§4，一般根）：共同宽度 η 与开区间 J=(L,R)⊃[a,b]（`radial_uniform`：{0}×[L,R] tube 引理，非逐点 η(t)）；`radialFamilyProps`（族连续、任意图位置/s 速度读数联合 C¹、t-slice C¹、任意图 s≈0 为该图实际 SG-21 相流∘C¹ 初相、整盒 SG-22 LocRep）；`radial_variation_at`（SG-22 `LocRep.variation` + 初相曲线 r↦ζ(t+r)：U=∂ₜF 实际 Jacobi，U 与 D_sU 读数=同族图相读数的实际 t 导数）；`radialJacobiProps`（U(0)=γ'，D_sU(0)=D_tV 由 Γ 对称；读数联合连续）；`energyProps`（∂ₛe=2g(P,U)、∂ₛ(g(P,U))=g(P,P)−g(R(U,W)W,U) 由 metric compatibility 与实际 Jacobi 方程，s=0 值经曲率对偶对称；e、e_s、e_ss 联合连续；新度量无关工具 `hasDerivAt_integral_of_sDeriv` 只用 s 导数与矩形联合连续两次合法积分求导：E'=E₁、E₁(0)=[g(V,γ')]_a^b、E₁'(0)=I(V)，未归一化 ∫e 的二阶为 2I）；Va=Vb=0 ⇒ ∀s 严格端点相等与 E₁(0)=0。
`timelikeSecondVariation`（§5）：`properTimeProps`（共同 δ：|s|≤δ 的 t-slice 在 [a,b] 为实际 C¹ future timelike 且严格同端点，`future_tube` 经固定图连续与图字典 `isFutureVecC2_iff_chart`；L(0)=b−a，L'=L₁，L₁(0)=0，L₁'(0)=−I(V)，正交在闭段两端经连续性读回）；I(V)<0 ⇒ ∃ε，0<|s|<ε 的同一 F_s 保持端点、C¹ future timelike 且 L(s)>b−a（冻结度量无关 `lt_of_deriv2_pos`）。比较曲线 F_s 一般不是测地线。

### 控制

`control_twoChart`（§6.1，冻结严格 C² 两图 TwoChart.S，γT，[-2,2]，两指定图均不单独含整段）：V=物理 (4−t²)e₁，实际 q_V=(af'+a'f)²+aa''f²（由同一时空的实际 covDA/riemA/gA 读回），实际积分 I(V)=5824/9，经一般根得 E''(0)=5824/9、L''(0)=−5824/9、有限 s 严格端点、共同 C¹ future timelike slices。`control_twoChartSharp`：Vsharp=(4−t²)·a'(t)e₁ 为 C1Along、固定图代表在 0 非 C²（否则 |·| 在 0 可微）、端点 0，并实例化一般径向/能量根。`control_planeWave`（§6.2，实际 plane wave q=2 经单向 smooth→C² 桥）：V=sin(t/2)e_x，D_tV=(1/2)cos(t/2)e_x，R(V,T)T=V，q_V=(−3+5cos t)/8，I(V)=−3π/4，实际调用一般负指数根得长度>2π 的同端点 C¹ future timelike 曲线；非空负指数分支，不是 H/New/¬Old 完整见证。
负控：`negative_endpointDrift`（§7.1，G(s,t)=famT(s²,t)：真测地族、变分场 0、两端相读数 s 导数 0，但 s≠0 时端点移动——一阶 kernel 不推出有限 s 端点固定）；`negative_tangential`（§7.2，实际平直半空间 SH，γH=te₀，V=t(1−t)e₀ 非正交：径向族 (t+sf)e₀，I(V)=−1/3，而 |s|<1 时 L(s)≡1、L''(0)=0——正交前提不可删除，不否定保留正交前提的定理）。

### C1 链

C1 提交 `bc5d02c9874ab4784f126fa90e0b26cf7fdea973`（主证明之前；`C2RadialDefs.lean` 纯定义、`SG23Spec.lean` 一般目标、`SG23CtlSpec.lean` 控制目标）；`audit/SG23Expected.lean` 7 条逐条 exact 原式；规格修订：无。

### 未闭

分段 C¹ 试验场与共轭点推出负指数场、null 非极大性、一般 normal neighborhood／指数映射逆、局部因果、原三触发与完整 C² Hawking–Penrose 主干均未闭。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG23-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | Lean 目标（C1） | 生产定理 |
|---|---|---|
| §3（径向族、U-Jacobi、联合连续、严格端点） | `SG23Spec.RadialSecondVariation`（RadialFamilyProps、RadialJacobiProps、末项端点） | `radialSecondVariation` |
| §4（s 方向二阶能量、合法积分求导） | 同上（EnergyProps） | `radialSecondVariation` |
| §5（固有时、负指数长度增益） | `SG23Spec.TimelikeSecondVariation`（ProperTimeProps、负指数蕴涵） | `timelikeSecondVariation` |
| §6.1 | `ControlTwoChart`、`ControlTwoChartSharp` | `control_twoChart`、`control_twoChartSharp` |
| §6.2 | `ControlPlaneWave` | `control_planeWave` |
| §7 | `NegativeEndpointDrift`、`NegativeTangential` | `negative_endpointDrift`、`negative_tangential` |

## 2. 依赖边界

核心（`C2RadialDefs`、`C2RadialBase`、`C2RadialFamily`、`C2RadialJacobi`、`C2RadialEnergy`、`C2RadialTime`、`Analysis.ParamIntegralS`）不触平滑 `LorentzMetric`/`LorentzSpacetime`、旧 SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm、平滑流/指数映射/HP；冻结度量无关工具仅限复用清单（含 `Analysis.lt_of_deriv2_pos`）。控制不触旧平滑二阶/长度变分与非极大模块；只有 plane-wave 控制经单向桥使用平滑 plane wave 实际公式。由 `audit/SG23Audit.lean` 的 `#sg23_dep_check` 常量级检查，`audit/SG23ImportControl.lean` 模块级检查。

## 3. 证据边界（不得扩大）

- 一般结论：上述径向固定端点族、实际 U-Jacobi、s 方向二阶能量变分 E''=I、单位 future timelike 正交场 L''=−I、负指数 ⇒ 实际更长 C¹ future timelike 同端点曲线；plane wave 非空负指数实例。
- 不得表述为：共轭点非极大性、分段场、null 非极大性、指数映射/normal neighborhood、局部因果、完整 C²HP、P-07+ 关闭、新颖性或经典漏洞。

## 4. 正式验证证据（提交方自审）

- 运行历史（全部保留）：`sg23_run1`（V `b124bea`，run_id `20261104T145947Z-1463594-sg23_run1`，22:59:47–00:17:39）`FINAL VERDICT: FAIL (steps rc=1, structure rc=1)`——306 步退出码全部符合预期、审计/身份 PASS，唯一失败为 C2RadialCtlHalf/C2RadialCtlTwo elaboration 日志 7 条 linter warning（未执行的 `ring`、`<;>`）；V2 只改这 5 处证明脚本。`sg23_run2`（V2，run_id `20261104T162042Z-1553394-sg23_run2`，00:20:43 起）INCOMPLETE：后台进程随上一会话结束被终止，103/306 步完成（全 OK），无 verdict，console 0 B。
- `sg23_run3`（V2=`351ec7cd41a65c2dcadd614b028e73ce3356ca88`，run_id `20261104T165759Z-1572885-sg23_run3`，00:57:59–02:14:55）`FINAL VERDICT: PASS (steps + structure)`，console 158 B SHA256 `bafaf8aa…af43`；随后 N `f4d6c19` → D `4582e49` → core r1 已建并通过检查，但外层草稿人工对照发现派生工具（outer 程序性正文、package README、REQUIRED 清单、若干文件头与审计注释）轮次标签错写，core r1 与草稿不交付；V3 只改这些工具文字/注释（审计文件仅注释变化），数学、C1、规格不变。
- 有效运行：V3=`6da0f73da470be925b573b69f74a35a20bb702f9`；`sg23_run4`，run_id `20261104T183127Z-1669242-sg23_run4`，02:31:27–03:49:14 +08（setsid 脱离会话）；`logs/sg23_run4/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；`logs/sg23_run4.integrity.json` PASS 0 失败（306 命令行/306 唯一步/228 闭包模块/228 elab 日志/主审计 `#print axioms` 119=119/源校验 428 路径）；console `logs/sg23_run4.console.log`（158 B，`verify_rc=0`，SHA256 `5985fb42564aa6535bd74d06430122119aebfb8fd33fca5d18c4c0367c6f2826`）。
- 306 步全部达到预期退出码（285 个 0、21 个预期非零：19 个导入负控 SG-06 … SG-23（含 SG-11R）、autoImplicit 负控、generic 负控，均在目标处失败）；228 模块 elaboration 0 error/0 warning；源 pre/post 一致；`lake build` 8934 jobs；扫描 305 文件 0 发现。
- 审计：`SG-AUDIT PASS`（228 模块 / 6726 常量 / 5051 公开，全部公理闭包 ⊆ 标准三公理）；`SG-ELISIONS` 186（179 证明参数 + 7 深项截断，0 未解析）；`SG-DEP PASS`（12 模块 196 常量，核心 55，正调用 37）；`SG-DEP-PRIVATE PASS`；`SG-REG-INPUT PASS`（两个一般 C1 目标 25 个假设 binder，唯一场正则性为 C1Along）；`SG-AUDIT-LOCAL PASS`；119 条 `#print axioms` 均为 [propext, Classical.choice, Quot.sound]（含 18 条换行打印，逐条解析核对）；`audit/SG23Expected.lean` 7/7；回归 SG-22 … SG-06 全 PASS；`SG23ImportControl` PASS、`SG23ImportNegative` 恰在 `control_planeWave` 失败。
- 身份（运行内 `logs/sg23_run4/identity.log`）：215/215 非 root 旧模块 blob 相同；旧公开名 4901、旧 (名,模块) 记录 4910（合同冻结数，均 OK，0 丢失、0 类型变化）；新增公开常量 141；C1 三文件 blob 与 C1 `bc5d02c` 相同；对 sg22/sg21 单模块可见性 0 违例；`IDENTITY VERDICT: PASS`。
- 类型附录 `notes/SG_23_TYPES.md` 由 `sg23_run4` 审计生成（788473 B，SHA256 `126fc3d290ebb1e010896424ca02f5e234509095c10832b27789a01d4fd3fd71`；与 run3 版仅首行来源路径不同）。
- 自包含：运行 `sources_pre.sha256` 所列全部 428 个输入（含 `logs/sg22_run1`、`sg21_run2`、`sg20_run2`、`sg19_run1`、`sg18_run2` 的 audit.log）将由打包器逐项哈希强制随 core。
- 证据性质：提交方自审的 Lean 运行记录；不是独立内核复验或干净重建（增量构建，未清缓存）。
