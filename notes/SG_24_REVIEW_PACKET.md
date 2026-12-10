# SG-24 审查包：一般实际 C² 时空中内部共轭点到实际分片 C¹ 未来类时更长曲线

日期：2026-11-05（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG23-Review-and-SG24-20261105/SG24_CONTRACT.md`（SHA256 `f4571bff3170e37ce03dc447d9cef7b29b3a6317dddb92bb53c215fd271cd9dd`；节号索引 `notes/SG24_DIGEST.md`；预备审查 `SG24_PREP_REVIEW.md` SHA256 `023a58ba…5733`）。基线：已审 SG-23 交付 D `d8877b1c8a2d930a9b03c1b210c29ea7940be479`（起点 HEAD 为其 post-seal 后继 `6047959`，未 reset）。
SG-23 审查（任务包 `REVIEW.md` SHA256 `388cef5d…79a8`）：完整数学合同接受；run1 FAIL/run2 INCOMPLETE/run3 被替代、`sorry_placeholder` 开发占位偏差、guard_selftest2 空操作等保留为历史，不回填。本轮开工核实本工程唯一 SG cc 为本会话（另两个 claude 进程属 GravityGrail/AtlasVII，未触碰）。

<!-- SG24-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 全部目标完成（Lean 证明，提交方自审）：有效验证 V2 `8df5b2b` / `sg24_run2` `FINAL VERDICT: PASS (steps + structure)`；`sg24_run1`（V `1b9cd7c`）亦 PASS，但其 core r1（`bdad4885…05e9`）与外层草稿因打包器 README 沿用 SG-23 事实性文字而不交付，V2 只改该打包器文字，二者原样保留。开发期偏差见 `notes/SG_HANDOFF.md` SG-24 段。输出只闭分片 C¹ 类时桥（见“未闭”）。

### 唯一科学目标

任意有限维 E、任意实际 `LorentzSpacetimeC2 E X`（chart metric 仅 C²、Γ 仅 C¹、R 仅连续）、任意实际测地线 γ（`IsSpacetimeGeodesic` 的开/连通条件被真实消费）、[a,b]⊆I 且只在闭段上单位 future timelike、新 C² 点点共轭 a≤t₀<t₁<b：存在 τ=(a,t₀,t₁,b) 上三片实际曲线 σ_k(t)=`radialVar γ V_k s t`（同一 S 的径向构造），每片为实际 C¹ 未来类时（`IsFutureTimelikeC1On`），由 γ(a) 到 γ(b)、接点位置在每个有限 s 严格相等，实际固有时总和严格大于 b−a，即实际**更长**的分片 C¹ 比较曲线；只分片 C¹，不宣称跨接点速度相等、全局 C¹ 或平滑化。合同 SHA256 `f4571bff3170e37ce03dc447d9cef7b29b3a6317dddb92bb53c215fd271cd9dd`。

### 一般结果

`conjugateLonger`（§5 一般主根，含 a=t₀ 首片退化）：由共轭见证 J 与 `exists_parallelAlong` 取实际平行场 P(t₁)=−D_tJ(t₁)，调用 `brokenJacobiIndex` 得 V₀=0、V₁=J+εW、V₂=εW（W=φP，ε=α/(|β|+1)）总指数 −2εα+ε²β<0，再调用 `timelikeSplice`；首片为 γ 本身（零初速唯一性给 `radialSlice γ 0 s = γ`），固有时恒为 t₀−a；严格二阶判别给所有充分小 s≠0 的实际更长三片曲线，并输出 Λ(0)=b−a、Λ₁(0)=0、Λ₁′(0)=−ΣI。
`brokenJacobiIndex`（§4.4）：W 为实际 `C1Along`、与 γ′ 正交、W(t₀)=W(b)=0、W(t₁)=P(t₁)；I_[t₀,t₁](J)=0 与 B(J,W)=−α 由 t↦g(D_tJ,J)、t↦g(D_tJ,W) 的微积分基本定理（SG-20 乘积律 + 实际 Jacobi 方程）端点读出；`indexDensity_add_smul`（度量对称 + C² 潮汐对称 `tidal_form_symm`）给 ΣI=−2εα+ε²β；全部可积性取自 SG-23 一般根（双线性密度用极化），不假设。
`conjugateOrthogonal`/`conjugate_orthogonal`（§4.2–4.3）：`jacobiTangentAffine`/`jacobi_tangent_affine`（g(γ′,D_tJ) 常、g(γ′,J) 仿射，用 `g_riem_tangent` 与开连通 I 上常值定理）⇒ J、D_tJ 在整个 I 正交；`IsJacobiAlong.eqOn₂` 与零场 ⇒ D_tJ(t₁)≠0；`pos_of_perp_timelike` ⇒ α=g(D_tJ(t₁),D_tJ(t₁))>0——均为方程结论，非外加前提。`jacobiParallelC1`（`c1Along_of_jacobi`、`c1Along_of_parallel`）：固定 chart 一阶系统，导数右端连续 ⇒ C1Along，无 C³/R 求导。
`timelikeFreeVariation`（`properTimeFreeProps`，单片**不要求端点 0**：L(0)=b−a、L₁(0)=0、L₁′(0)=−I，L₁(0)=0 只用闭段正交）；`timelikeSplice`（两片共同 δ，外端零速唯一固定、接点同初值 ⇒ 每个有限 s 严格相等，Λ₁′(0)=−(I₁+I₂)，负总指数 ⇒ 实际更长）。`conjugateBridge`（§3）：smooth `IsConjugateAlong` ⇔ `S.toC2` 的新 C² 谓词（toC2 同对象字典逐项）。

### 控制

`controlPWConjugate`（§6.1，同一实际 PW q≡2 对象）：J=sin t e_x 由同一 metric/Γ/R 证明为实际 C² Jacobi（D_tJ=cos t e_x，R(e_x,γ′)γ′=e_x），D_tJ(0)=e_x≠0，故共轭 (0,π) 成立（非假设）；**调用** `conjugateLonger` 于 [0,2π]、t₀=0（首片退化）、t₁=π，输出三片匹配的 C¹ future timelike 同端点曲线与总固有时 >2π；不用 SG-23 sin(t/2) 场或旧 smooth 非极大结论。`controlTwoChartSplice`（§6.2，严格 C² 双图：metric 在 0 非 C³、两图均不含整段）：V=(4−t²)e₁ 拆 [-2,0]/[0,2]，V(0)=4e₁≠0，**调用** `timelikeSplice`；总 I=5824/9（SG-23 实际积分按相邻区间拆分），Λ₁(0)=0、Λ₁′(0)=−5824/9，外端 ∀s 固定（正指数，不称更长曲线、不称共轭）。
负控：`negativeEndConjugate`（§7.1，PW [0,π] 终点共轭）：实际共轭、I_[0,π](J)=0；实际径向族由最大测地唯一性识别为 (t,t/2,s sin t,0)（横向直线为测地），e=−1+s²cos2t；经 SG-23 一般根 L₁(0)=0、L₁′(0)=0；|s|<1 时每片同端点 C¹ future timelike 且 L(s)≤π（√x≤(x+1)/2、∫₀^π cos2t=0）——只说明该实际族无严格增益、零指数不能当负指数，不是所有曲线最大性。`negativeFlatNoConjugate`（§7.2，SH 平直）：实际 Jacobi 方程 ⇒ J″=0，J(0)=J(1)=0 ⇒ J≡0、D_tJ(0)=0，故 (0,1) 非共轭（非平凡性不能空真成立）。

### C1 链

C1 提交 `63a9a48af7dac8c3804783357f9b0bc0f8ef9961`（主证明之前；`C2ConjDefs.lean` 纯定义、`SG24Spec.lean` 一般目标、`SG24CtlSpec.lean` 控制目标）；`audit/SG24Expected.lean` 12 条逐条 exact 原式；规格修订：无（C1 后仅把桥证明放入独立模块 `C2ConjBridge`，C1 三文件字节不变）。

### 未闭

全局 C¹ 比较曲线/平滑化/H¹ 逼近、null 非极大性（null 负 screen 指数到实际类时连接）、局部因果/normal neighborhood/指数映射逆、一般 C² 因果关系与最大曲线类、聚焦与原三触发的 C² 组合及完整 C² Hawking–Penrose 主根均未闭；终点共轭 t₁=b 只有本径向族无严格增益的负控，未证一般最大性。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG24-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | Lean 目标（C1） | 生产定理 |
|---|---|---|
| §3（C² 共轭谓词、smooth↔C² 桥） | `SG24Spec.ConjugateBridge`（谓词 `LorentzSpacetimeC2.IsConjugateAlong`） | `conjugateBridge` |
| §4.1（J/P C1Along） | `SG24Spec.JacobiParallelC1` | `jacobiParallelC1` |
| §4.2（g(γ′,D_tJ) 常、g(γ′,J) 仿射） | `SG24Spec.JacobiTangentAffine` | `jacobiTangentAffine` |
| §4.2–4.3（正交、D_tJ(t₁)≠0、α>0） | `SG24Spec.ConjugateOrthogonal` | `conjugateOrthogonal` |
| §4.4（broken W、I(J)=0、B=−α、ΣI<0） | `SG24Spec.BrokenJacobiIndex` | `brokenJacobiIndex` |
| §5（单片不固定端点长度） | `SG24Spec.TimelikeFreeVariation` | `timelikeFreeVariation` |
| §5（两片拼接） | `SG24Spec.TimelikeSplice` | `timelikeSplice` |
| §5（一般主根） | `SG24Spec.ConjugateLonger`（输出块 `PiecewiseLongerProps`） | `conjugateLonger` |
| §6.1 | `ControlPWConjugate` | `controlPWConjugate` |
| §6.2 | `ControlTwoChartSplice` | `controlTwoChartSplice` |
| §7.1 | `NegativeEndConjugate` | `negativeEndConjugate` |
| §7.2 | `NegativeFlatNoConjugate` | `negativeFlatNoConjugate` |

## 2. 依赖边界

核心（`C2ConjDefs`、`C2ConjAlong`、`C2ConjIndex`、`C2ConjFree`、`C2ConjMain`）常量级不触平滑 `LorentzMetric`/`LorentzSpacetime`、旧 SecondVariation/LengthVariation/NonMaximal/ConjugateNonMax/Conjugate/IndexForm、平滑流/指数映射/HP（`#sg24_dep_check`）；冻结度量无关工具仅限 SG-23 复用清单。模块级：C1 文件 `SG24Spec` 因桥目标需提及 smooth 谓词而 import `AlongFrame`（含冻结 `ConjugateNull`/`Conjugate` 链）与 `C2SpacetimeBridgeDefs`，在导入控制中披露；桥证明 `C2ConjBridge` 单独成模块，只禁旧变分/非极大/焦点/指数形式/流/exp/因果/HP。控制不触旧平滑二阶/长度变分、非极大、共轭、AlongFrame；只有 PW 控制经单向 smooth→C² 桥。

## 3. 证据边界（不得扩大）

- 一般结论：任意实际 C² S 中，单位 future timelike 闭段上的内部共轭对 a≤t₀<t₁<b ⇒ 三片实际分片 C¹ 未来类时同端点曲线，实际固有时总和 > b−a；以及不固定端点单片二阶长度与两片拼接根、C² Jacobi 正交/C¹/仿射与 broken-Jacobi 负指数构造；PW 非空实例。
- 不得表述为：全局 C¹/平滑化比较、null 非极大性、指数映射/normal neighborhood、局部因果、一般 C² 因果关系、完整 C²HP、P-07+ 关闭、H 完整条件放松、新颖性或经典漏洞；终点共轭负控不是最大性定理。

## 4. 正式验证证据（提交方自审）

- 运行历史（全部保留）：`sg24_run1`（V=`1b9cd7ce8becda0e23b393a26f25277061704d0f`，run_id `20261105T022226Z-1845803-sg24_run1`，10:22:27–11:46:56 +08）`FINAL VERDICT: PASS (steps + structure)`，console 160 B SHA256 `987d352c…83d3`；随后 N `eaf615a` → D `79cd855` → core r1（3191 成员、60558583 B、`bdad4885ccebba468d08f866273624e97a0e28c15418168fa1cad67f424e05e9`，CORE CHECK 与解包树结构检查 PASS），但人工对照 core README 发现打包器两句沿用 SG-23 的事实性文字对本轮不实（开发失败日志“全部保留”、“公理读回探针”），core r1 与外层草稿不交付（保留于未跟踪 `release/sg24/`）；V2 只改 `scripts/sg24_package.py` README 文字与运行列表格式。
- 有效运行：V2=`8df5b2bfc965028f79b8b01c05af2fc4d4333875`；`sg24_run2`，run_id `20261105T035701Z-1921864-sg24_run2`，11:57:01–13:18:26 +08（setsid 脱离会话；期间用户以新进程续接对话，运行不受影响）；`logs/sg24_run2/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；console 原件 `logs/sg24_run2.console.log` 160 B，SHA256 `c5b69d77cb0077cc2f76c46c81abd273b92baec9e87cb8faf96a67cb9d7af088`。
- 结构检查 `logs/sg24_run2.integrity.json` PASS 0 失败：321 命令行/321 唯一步/239 闭包模块/239 elab 日志；主审计 `#print axioms` 88=88（同序）；源校验路径 455。
- 321 步全部达到预期退出码（299 个 0、22 个预期非零：20 个导入负控 SG-06 … SG-24（含 SG-11R）、autoImplicit 负控、generic 负控，均在目标处失败）；238 模块 elaboration（另含 root）0 error/0 warning；源 pre/post 一致；`lake build` 8945 jobs；禁洞扫描 320 文件 0 发现。
- 审计：`SG-AUDIT PASS`（239 模块 / 6843 常量 / 5147 公开，全部公理闭包 ⊆ 标准三公理）；`SG-ELISIONS` 188（181 证明参数 + 7 深项截断，0 未解析）；`SG-DEP PASS`（11 模块 117 常量，核心 44，正调用 45，桥 1 常量不触旧变分/非极大）；`SG-DEP-PRIVATE PASS`；`SG-REG-INPUT PASS`（7 个一般 C1 目标 94 个假设 binder，唯一场正则性为 C1Along）；`SG-AUDIT-LOCAL PASS`；SG-23 … SG-06 审计/期待回归与导入控制均 PASS；`audit/SG24Expected.lean` 12 条 rc0。
- 身份（运行内 `logs/sg24_run2/identity.log`）：227/227 非 root 旧模块 blob 相同；旧公开名 5042、旧 (名,模块) 记录 5051（合同冻结数，均 OK，0 丢失、0 类型变化、0 owner 增长）；新增公开常量 96；C1 三文件 blob 与 C1 `63a9a48` 相同；对 sg23/sg22 单模块可见性 0 违例；`IDENTITY VERDICT: PASS`。
- 类型附录 `notes/SG_24_TYPES.md` 由 `sg24_run2` 审计重生成（590756 B，SHA256 `90126c949947b5949b70df427971cf263285c81e69b7e34985bfbfb4ad3c7063`；与 run1 版仅首行来源路径不同）。
- 自包含：运行 `sources_pre.sha256` 所列全部 455 个输入（含 `logs/sg23_run4`、`sg22_run1`、`sg21_run2`、`sg20_run2`、`sg19_run1`、`sg18_run2` 的 audit.log）将由打包器逐项哈希强制随 core。
- 证据性质：提交方自审的 Lean 运行记录；不是独立内核复验或干净重建（增量构建，未清缓存）。
