# SG-25 审查包：一般实际 C² null 内部共轭点经实际纵向修正到三片 C¹ 未来类时同端点连接

日期：2026-11-05（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG24-Review-and-SG25-20261105/SG25_CONTRACT.md`（SHA256 `20d15dcf47ec16c123d3ec21ac2b8eb1a24119967a428afd34b162a955cc536f`；节号索引 `notes/SG25_DIGEST.md`；设计复核 `SG25_PREP_REVIEW.md` SHA256 `292b4517…8bbe`）。基线：已审 SG-24 交付 D `39c372e9dd450f112f576adaf53c81a862843d4e`（起点 HEAD 为其 post-seal 后继 `d92d7ce`，未 reset）。
SG-24 审查（任务包 `REVIEW.md` SHA256 `ea03f95e…909e`）：完整数学合同接受；当前证据通过；开发过程不完全合规（失败中间日志同名覆盖记 UNAVAILABLE、空 audit 写入、r1 README 撤回、续接旧进程仍活）保留为历史，不回填。本轮写者情况：旧 SG-24 进程 1787461 全程存活、空闲、未见写入（停止信号被 auto mode 拒绝，未发出）；本对话 15:39 起由同一对话的后台 fork 会话继续（见 `notes/SG_HANDOFF.md` SG-25 段），不能认证全程单进程。

<!-- SG25-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 全部目标完成（Lean 证明，提交方自审）：唯一正式运行 V `10c9400` / `sg25_run1` `FINAL VERDICT: PASS (steps + structure)`（336 步、250 闭包模块）。开发期偏差与写者情况见 `notes/SG_HANDOFF.md` SG-25 段。输出只闭 null 共轭到分片 C¹ 未来类时连接这一机制（见“未闭”）。

### 唯一科学目标

任意有限维 E、任意实际 `LorentzSpacetimeC2 E X`（chart metric 仅 C²、Γ 仅 C¹、R 仅连续）、任意实际测地线 γ、[a,b]⊆I、a≤t₀<t₁<b 的 SG-24 实际共轭（实际 Jacobi J，J(t₀)=J(t₁)=0、D_tJ(t₀)≠0），γ′(t₀) 非零 null、闭段 future：存在 τ=(a,t₀,t₁,b) 上三片实际曲线 σ_k(t)=`corrVar γ V_k Z_k s t`=`radialVar γ (V_k+(s/2)Z_k) s t`（同一 S 的最大径向构造），对每个 0<|s|<δ 每片为实际 C¹ 未来类时（`IsFutureTimelikeC1On`），由 γ(a) 到 γ(b)、接点在 X 中严格相等；V/Z 只 `C1Along`，首片 V₀=0 也由 Z₀ 修正（不前接原 null γ），a=t₀ 零长片点态亦类时。负积分指数本身不给逐点类时：逐点负能量来自实际纵向修正与统一二阶余项。只分片 C¹。合同 SHA256 `20d15dcf47ec16c123d3ec21ac2b8eb1a24119967a428afd34b162a955cc536f`。

### 一般结果

`nullConjugateConnection`（§5 一般主根）：`nullConjugateScreen` 给 null/非零沿 I 传播、J 与 D_tJ 全 I 正交、D_tJ(t₁)≠0，并真证 D_tJ(t₁)∉span γ′(t₁)（若 =μγ′，减去实际切向 Jacobi 场 `tangent_jacobi` 的 μ(t−t₁)γ′，双初值唯一与 J(t₀)=0、γ′≠0 给 μ=0 矛盾），再由点态 null screen 正性 `pos_of_perp_null_not_mem` 得 α>0；`exists_parallelAlong` 取 P(t₁)=−D_tJ(t₁)，`nullBrokenIndex`（SG-24 broken 代数/IBP，α 步换为 null screen，无类时前提）给 V₀=0、V₁=J+εW、V₂=εW 总指数 −2εα+ε²β<0；L 由 t₀ 处 timeField 归一化初值经 SG-20 平行移动内部构造（g(γ′,L)=−1 沿 I 守恒），最后调用 `nullCorrectionBridge`。
`nullCorrectionBridge`（§4，给定 parallel L）：c=IΣ/(b−a)<0；累计原函数 h_k=H_k+∫(c−q_k) 只 C¹（q 连续性由退化段上 aux 盒的 e_rr 联合连续得到，`indexDensity_continuousAt`），Z_k=−h_kL 为 C1Along，h′_k=c−q_k、g(D_tZ_k,γ′)=c−q_k、Q≡c；望远镜和给 Z₂(b)=0、接点值匹配；`piece_timelike` 对每片用 ε=−c/2 的统一估计得 corrEnergy≤(c/2)s²<0，未来性由 timeField 固定图连续、`isFutureVecC2_iff_chart` 未来锥图字典与紧性 tube 单独证明（不从负范数推出）；外端零初速与接点同初值给 ∀s 严格相等。`nullCorrectionExists`：同上但 L 由 γ(a) 处 timeField 归一化内部构造。
`corrCommonFamily`（§3）：`aux_uniform` 在 (r,u) 平面 {(0,0)}×[L,R] 上 tube（a≤b，含 a=b），使每个 u 的 V+uZ 有同一 SG-22 `LocRep` 盒；aux G(r,u,t) 的 phase 读数在 (r,u,t) 联合 C¹（`LocRep.read` ∘ (r,ζ(u,t))）、U/P/W 读数联合连续（U,P 读数=C¹ phase 读数的 t 偏导），e_r=2g(P,U)、e_rr=2[g(P,P)−g(R(U,W)W,U)] 为逐 u 的 SG-23 实际 r 导数并在 (r,u,t) 联合连续；corrVar 合法域、位置读数联合 C¹、t 速度读数联合连续、slice C¹。`corrEnergyUniform`（§3）：紧集一致连续 + `taylor2_bound_uIcc`（两次中值不等式）在 u=s/2 对角给 |corrEnergy(s,t)−s²Q(t)|≤εs²；不用 flowD²、联合 C²、V/Z C² 或 R 可微。

### 控制

`controlPWNullConjugate`（§6.1，同一实际 PW q≡2 经 toC2）：null 轴 γN=(t,0,0,0) 为实际测地，轴上 covDA=导数、R(U,K)K=U₂e₂+U₃e₃；J=sin t e₂ 为实际 C² Jacobi，D_tJ(0)=e₂≠0，实际共轭 (0,π)；**两次调用**主根于 (0,0,π,2π)（首片退化）与 (−1,0,π,2π)（非退化），三片均为修正后的 futureTL。`controlPWCorrection`（§6.2）：V=sin(t/2)e₂，q=(−3+5cos t)/8、I=−3π/4、c=−3/8、h₀=−5sin t/8、Z₀=(5sin t/8)e₁，以最大测地唯一性识别 corrVar=(t,5s²sin t/16,s sin(t/2),0)，实际 metric 读回 energy=−3s²/8，0<|s|<1 同端点 C¹ futureTL；**调用**修正桥（给定 L=e₁，g(K,L)=−1；不与主根 timeField 选择认同）。`controlTwoChartPeano`（§6.3，严格 C² 双图，metric 在 0 非 C³，γN 跨两图）：V=f e₁、Z=ψ nAux（f=4−t²、ψ=f a′），Z 固定图代表在 0 非 C²，Q=(af′+a′f)²+aa″f²−ψ′ 由同一 covDA/riemA/gA 读回，外端 ∀s 固定，**调用** `corrCommonFamily`/`corrEnergyUniform` 给共同族块与统一二阶估计（不称 Q 负、不称该模型有共轭）。
负控：`negativeUncorrectedPW`（§7.1）：同 PW 同 V，I=−3π/4<0，但未修正实际径向族 (t,0,s sin(t/2),0) 的 energy=s²(−3+5cos t)/8，在 t=0 为 s²/4>0，故任何 s≠0 的该 slice 不是闭段 futureTL；同数据修正后 energy=−3s²/8。`negativeFlatNullNoConnection`（§7.2，SH 平直）：γF=t(e₀+e₂) 实际 null 测地、[0,1] 未来，无实际共轭 (0,1)，且不存在由 γF(0) 到 γF(1)、τ 非减、三片实际 `IsFutureTimelikeC1On` 的连接（平直图中 ℓ=x⁰−x² 沿每片导数 v⁰−v²>0，正长片严格增、零长片不变，两端 ℓ 相同矛盾）。

### C1 链

C1 提交 `e526409b965355b91cce55623d21aef9f11a3444`（主证明之前；`C2NullDefs.lean` 纯定义、`SG25Spec.lean` 7 个一般目标、`SG25CtlSpec.lean` 5 个控制目标）；`audit/SG25Expected.lean` 12 条逐条 exact 原式；规格修订：无（C1 三文件字节不变，身份检查强制）。

### 未闭

null 共轭点的一般非极大性/因果结论（把该分片 C¹ 连接接入实际 C² chronological/causal relation 与最大曲线类）、全局 C¹ 平滑化、局部 normal/causal 邻域与角点、极限曲线、聚焦与原三触发的 C² 组合及完整 C² Hawking–Penrose 主根均未闭；高维/双覆盖、平均条件文献精确关系/新颖性另 OPEN。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG25-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | 义务 | 目标 | 生产定理（模块） |
|---|---|---|---|
| §3 | 共同域/联合 C¹/联合连续/e_r,e_rr（含 a=b） | `CorrCommonFamily` | `LorentzSpacetimeC2.corrCommonFamily`（C2NullFamily） |
| §3 | 统一 Peano | `CorrEnergyUniform` | `LorentzSpacetimeC2.corrEnergyUniform`（C2NullPeano） |
| §4 | 负指数 + 给定 L ⇒ 修正连接 | `NullCorrectionBridge` | `LorentzSpacetimeC2.nullCorrectionBridge`（C2NullCorr） |
| §4 | L 内部构造 | `NullCorrectionExists` | `LorentzSpacetimeC2.nullCorrectionExists`（C2NullCorr） |
| §5.1–5.2 | null/非零传播、非切向、α>0 | `NullConjugateScreen` | `LorentzSpacetimeC2.nullConjugateScreen`（C2NullScreen） |
| §5.3 | null broken 指数 | `NullBrokenIndex` | `nullBrokenIndex`（C2NullScreen） |
| §5 | 一般 null 主根 | `NullConjugateConnection` | `LorentzSpacetimeC2.nullConjugateConnection`（C2NullMain） |
| §6.1 | PW 共轭，主根两次调用 | `ControlPWNullConjugate` | `controlPWNullConjugate`（C2NullCtlPW） |
| §6.2 | PW 显式修正 −3s²/8，桥调用 | `ControlPWCorrection` | `controlPWCorrection`（C2NullCtlPW） |
| §6.3 | 严格 C² 双图、Z 非 C²、Peano 调用 | `ControlTwoChartPeano` | `controlTwoChartPeano`（C2NullCtlTwo） |
| §7.1 | 未修正正能量负控 | `NegativeUncorrectedPW` | `negativeUncorrectedPW`（C2NullCtlPW） |
| §7.2 | SH 无三片连接负控 | `NegativeFlatNullNoConnection` | `negativeFlatNullNoConnection`（C2NullCtlHalf） |

## 2. 依赖边界

`#sg25_dep_check`（`audit/SG25Audit.lean`）：一般核心（C2NullDefs/Family/Peano/Corr/Screen/Main）常量级不触及 smooth `LorentzMetric`/`LorentzSpacetime`、旧 smooth 二阶/长度变分、非极大、共轭非极大、`NullNonMax`、`ConjugateNull`、flow/Nemytskii/exp、控制或 HP；只到 Lorentz/Koszul 代数、SG-17…SG-24 C² 层（含 SG-24 一般 C² 核心）、C1 文件及复用表内的度量无关工具。模块级披露：核心经 SG-24 C1 文件 `SG24Spec` 间接 import `AlongFrame`/`ConjugateNull`/`Conjugate`/`C2SpacetimeBridgeDefs`（仅模块级，见 `audit/SG25ImportControl.lean`）。控制不触及旧 smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/ConjugateNull/NullNonMax/IndexForm/Jacobi/AlongFrame/flow/exp/HP；只 PW 控制经单向 smooth→C² 桥。`#sg25_regularity_inputs`：7 个一般目标 143 个 binder 无 smooth/模型/正则性前提，唯一场正则性为 C1Along；§4 的负总指数（实际 `indexForm`）作为合同输入出现在 binder 中。

## 3. 证据边界（不得扩大）

提交方自审；未经独立内核复验或隔离重建；增量构建（未清缓存）。主根输出只是两端点间具体的分片 C¹ 未来类时连接，不自动成为 C² chronological/causal 关系、最大性否定或聚焦结论；控制只检验一般根，不提供 H∧New∧¬Old 完整见证。

## 4. 正式验证证据（提交方自审）

- 唯一正式运行：V `10c940056ff6cc8cd7f4c4e41c63c2962013cac9`（代码与 `92f6fbb` 相同，另含 history 快照），run_id `20261105T091022Z-2141929-sg25_run1`，2026-11-05 17:10:22–18:37:09 +08，setsid 脱离；`FINAL VERDICT: PASS (steps + structure)`；console `logs/sg25_run1.console.log` 160 B SHA256 `436e3ebeb9b40225e36e254bdf2c4a5b4c2016a03bf7fe625ba9669172d2f866`（末行 `verify_exit=0`）。
- 结构报告 `logs/sg25_run1.integrity.json`：PASS，0 失败；336 命令/336 唯一步/250 闭包模块/250 elaboration；336 步全符合预期（313×0、23 个预期非零均在目标处失败）；250 个 elaboration（含 root）0 error/0 warning；源 pre/post 一致（482 路径）；`lake build` 8956 jobs。
- 审计：SG-AUDIT PASS（250 模块/7051 常量/5306 公开，标准三公理）；SG-ELISIONS 189（182+7，0 未解析）；SG-DEP PASS（11 模块 208 常量，核心 49）；SG-REG-INPUT PASS（7 目标 143 binder）；SG-AUDIT-LOCAL PASS；138 条 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]` 子集；SG-24…SG-06 审计/期待/导入控制回归 PASS；SG-25 导入控制 PASS、负控在 `controlPWNullConjugate` 处失败。
- 身份：PASS（238/238 非 root 模块字节同、C1 三 blob 相等、5138 名/5147 记录全保留、0 类型变化、新增 159、可见性 0 违例）；禁洞扫描 335 文件 0。
- 运行历史：本轮只有 `sg25_run1` 一次正式运行（PASS），无失败/中断/被替代运行。类型附录 `notes/SG_25_TYPES.md` 由 run1 审计生成（866407 B，SHA256 `174d63c4…f0cf`）。
