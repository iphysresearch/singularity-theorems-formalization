# SG-28 审查包：一般实际 C² 两片因果曲线的角点严格性

日期：2026-11-07（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG27-Review-and-SG28-20261107/SG28_CONTRACT.md`（SHA256 `b41765c1f41e9e761253a55aabca9421ca7b3c315038113473d625507418cafa`；节号索引 `notes/SG28_DIGEST.md`；设计复核 `SG28_PREP_REVIEW.md` SHA256 `f10f7cb0…31f8`）。基线：已审 SG-27 交付 D `7e1ac7bfa3ba17e2e5d55a173cf2643c1bee80ff`；SG-27 有效运行 `sg27_run3`，`sg27_run1`（结构 FAIL）与 `sg27_run2` 原样保留；SG-27 侧非阻断说明见任务包 `ERRATA_SG27.md`，不回填、不改冻结工具。
SG-27 审查（任务包 `REVIEW.md` SHA256 `063d3f62…40c8`）：完整数学合同静态接受，无必须补证硬缺口；登记的过程不完全合规项与勘误保留为历史。本轮写者：本会话（transcript `78af631e…`）自 2026-11-07 接手，全程唯一写入本工程的 SG 写者（见 `notes/SG_HANDOFF.md` SG-28 段与 `notes/CROSS_PROJECT_LOG.md`）。

<!-- SG28-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 的数学内容以 Lean 证明完成（提交方自审），有效正式运行 `sg28_run2`（V2 `82c4beb`）`FINAL VERDICT: PASS (steps + structure)`；局部结论已闭、全局项未闭，按合同 §8 严格口径如实登记为 PARTIAL（见“未闭”）；C1/V/N/D 链见第 4、5 节与 `notes/SG_HANDOFF.md`。

### 唯一科学目标

在任意有限维实 E、任意实际 `LorentzSpacetimeC2 E X`、任意合法 atlas chart e 与 p∈e.source 上，从内部调用 SG-27 所得的同一实际 Exp/log/Gauss 与局部比较数据，证明：两段实际 C¹、非零、future causal 曲线若在同一 X 点形成非正比例的切向角点，则它们的实际拼接曲线严格短于同端点的局部径向测地线；该径向是真实 future timelike 连接。同一目标包括“达到径向上界只能有正比例切向”的必要等号条件、两段实际径向测地线的直接特例，以及任意实际角点的内部缩段改进。合同 SHA256 `b41765c1f41e9e761253a55aabca9421ca7b3c315038113473d625507418cafa`。

### 一般结果

`localCornerComparison`（主根，`SG28Root`）：每个实际 C² S、atlas chart e、p∈e.source 存在同一 ρ,κ,ro,ri,Φ 同时满足冻结的 SG-27 `LocalComparisonAt` 与 SG-28 全部块——splice、§4 严格角点、§4 必要等号、§6 两径向链、§6a 任意角点缩段；各块都由同一数据证明，没有任何块被写成另一块的假设。
§3 `spliceProps`：实际 splice 在两闭片 EqOn（接点用严格相同的 X 值）、PW future causal、端点 x=σ₀a / y=σ₁b、真实积分相加 `properTimeC2 splice a b = properTimeC2 σ₀ a m + properTimeC2 σ₁ m b`；不要求角点可微，不从闭段 EqOn 认同角点导数。
§4 `cornerStrictProps`：外端 x,y∈U、全段留 R、join=z、x≠z、z≠y、同点两实际速度非正比例 ⇒ 实际 splice 的固有时严格小于 rho_x(y)、`RelT(x,y)`、且同一实际 radial 为 [0,1] 留 R 的 future timelike 单片、实际长度恰 rho_x(y)（真实更长竞争者）。`cornerEqualityProps`：达到上界 ⇒ 存在 c>0 使两实际速度正比例（必要等号；不称 converse）。
§5 分析桥：`eq_smul_of_reverse_cs_eq`（点态 Lorentz 等号 ⇒ 正比例）、`continuousOn_expReadRadial`/`continuousAt_discQ`（实际 C¹ Exp 的 D_v Exp(w)w 连续，不用 D²flow）、`discQ_eq_zero`/`discQ_zero_of_eq`（Q<0 段 discriminant 单调与端点相等 ⇒ 常值；Q=0 段走向量平行）、`parallel_of_discQ`、`eq_end_parallel`/`eq_start_parallel`（片内结论经连续性与单侧极限延到端点）、`corner_saturation`（两片各达上界 ⇒ 同一 base 正比例 ⇒ 角点速度正比例）。
§6 `radialChainProps`：同一数据上两段实际 radial 的真实 shift（`vel_shift`/`gA_shift`/`ccPiece_shift`/`properTime_shift`）、实际两片构造、非正比例时真实调用 §4 根。
§6a `shrinkProps`：任意实际两片与任给 a<α<m<β<b，内部输出 α<a′<m<b′<β、该点合法 atlas chart 与同一 SG-27 数据、两短片留 R、两端点入 U 且异于 join，并真实调用 §4 根；a′、b′、chart、域与非零全部是输出而非前提，不称其替换整体为全局 C¹ 或全局因果。

### 控制

`controlSHNullCorner`（§7.1，`SG28CtlHalf`）：SH 平直半空间上 x=chart⁻¹0、z=chart⁻¹(λ(e₀+e₂))、y=chart⁻¹(2λe₀)；两实际 radial 非零 future null、join 速度 λ(e₀±e₂) 非正比例；拼接实际 L=0<2λ=rho_x(y)、RelT 成立、同端点 radial 为实际更长 future timelike 单片；并以 §6a 缩段根在两 null 片上真实消费。
`controlSHTimelikeCorner`（`SG28CtlHalf2`）：σ₀(t)=t(e₀+e₂/2)、σ₁(t)=te₀+((λ−t)/2)e₂ 的类时角点，真实调用 §4 根得 L<rho=λ、RelT 与实际更长 radial；旧数值 √3·λ/2、λ 仅作核对。
`controlSHProportionalEquality`（§7.2，`SG28CtlHalf3`）：x=0、z=λe₀、y=3λe₀ 的两段实际 radial join 速度 λe₀ 与 2λe₀ 不同但为正比例，拼接实际 L=λ+2λ=3λ=rho_x(y)；同向 null 版本 L=0=rho_x(y)、Rel0 成立而 RelT 不成立。故“速度不相等”不是正确的严格条件，必须不同正向射线；不声称所有 null 拼接变 timelike。
`controlTwoChartStrict`（§7.3，`SG28CtlTwo`）：同一 physical TwoChart.Carrier 两片 H⁻¹(te₀+(t/4)e₁)、H⁻¹(te₀+((λ−t)/4)e₁) 在 eMinus/ePlus 两图分别调用一般 §4 根（`rootM`/`rootP`，同一 ε）；接点 H-时间 λ/2>0 故优选图为 ePlus，两条实际速度 e₀+(1/4+λ)e₁ 与 e₀+(λ−1/4)e₁ 由 `HasDerivAt` 直接构造，并经 `fderiv ℝ (transition eMinus ePlus)` 从 eMinus 读数链式运送；两图都得到实际 L<ρ=λ、RelT 与实际更长 radial。该 physical 两片通常不是测地线，只消费一般角点根。

### C1 链

C1 提交 `c4923eb`（`SG28Spec.lean` 纯构造 splice/shift 与五个透明具名块 SpliceProps/CornerStrictProps/CornerEqualityProps/RadialChainProps/CornerShrinkProps + 根 LocalCornerComparison；`SG28CtlSpec.lean` 控制输入 nullA/nullB/nullChain 与四个控制目标），先于任何主证明；`audit/SG28Expected.lean` 10 条逐条 exact 原式，由生产定理关闭。
规格修订（如实登记，均为加强而非削规格）：§6a 把 `CornerShrinkProps` 由 chart 参数形式改为 S 级存在量词形式（`87be2ae`），去掉 chart/短片/log 前提；§7.3 把 `ControlTwoChartStrict` 的三条速度合取式修订 r1（`c6350fd`）——原式记录的是 eMinus 读数，实际优选图速度为 e₀+(1/4+λ)e₁ 与 e₀+(λ−1/4)e₁，修订保留 eMinus 读数并新增经 transition 的真实链式恒等式与实际速度的非正比例性。身份检查按最后一次接受陈述的 blob 强制。

### 未闭

只闭给定 R 内实际 C¹ 未来因果两片角点的严格局部非最大性、必要等号条件、两径向特例与任意实际角点的内部缩段改进。不闭任意 finite PW 最大曲线的 pregeodesic/完整正则性，不闭无角点曲线即测地线，不闭曲线类到 Lipschitz a.e. 的等价，不闭全局距离/最大曲线存在/极限曲线/push-up/聚焦三触发/完整 C² HP；SG-24/25 的共轭变形尚未接入同一实际拼接与最大性类；高维与双覆盖、平均条件文献精确关系与新颖性另 OPEN。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG28-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | 义务 | 目标（Prop） | 生产定理（模块） |
|---|---|---|---|
| §3 | 实际 splice、两闭片 EqOn、PW causal、端点、实际积分相加 | `SpliceProps` | `spliceProps`（SG28Splice） |
| §4 | splice 严格短于 rho_x(y)、RelT、实际更长 radial | `CornerStrictProps` | `cornerStrictProps`（SG28Strict） |
| §4 | 达到上界 ⇒ 正比例（必要等号） | `CornerEqualityProps` | `cornerEqualityProps`（SG28Strict） |
| §5 | 点态等号代数、判别式桥、端点/起端平行、饱和 | — | `eq_smul_of_reverse_cs_eq`（SG28Sat）、`discQ_eq_zero`、`discQ_zero_of_eq`、`parallel_of_discQ`（SG28Sat）、`eq_end_parallel`、`eq_start_parallel`、`corner_saturation`（SG28Corner/SG28Strict） |
| §6 | 两实际 radial 的 shift 与直接消费 | `RadialChainProps` | `radialChainProps`（SG28Radial） |
| §6a | 任意实际角点的内部缩段改进 | `CornerShrinkProps` | `shrinkProps`（SG28Shrink） |
| 根 | 同一 ρ,κ,ro,ri,Φ 承载全部块 | `LocalCornerComparison` | `localCornerComparison`（SG28Root） |
| §7.1 | SH null 角点正控制（L=0<2λ，消费 §6a 根） | `ControlSHNullCorner` | `controlSHNullCorner`（SG28CtlHalf） |
| §7.1 | SH 类时角点正控制（消费 §4 根） | `ControlSHTimelikeCorner` | `controlSHTimelikeCorner`（SG28CtlHalf2） |
| §7.2 | SH 正比例等号负控制（TL 与同向 null） | `ControlSHProportionalEquality` | `controlSHProportionalEquality`（SG28CtlHalf3） |
| §7.3 | strict C² 双图一般两片消费 | `ControlTwoChartStrict` | `controlTwoChartStrict`（SG28CtlTwo） |

## 2. 依赖分层（实测，`#sg28_dep_check`）

- 核心（`SG28Splice`、`SG28Sat`、`SG28Corner`、`SG28Strict`、`SG28Radial`、`SG28Shrink`、`SG28Root`）不触达旧光滑 `LorentzMetric`/`LorentzSpacetime`，只经冻结批次的 SG-17…SG-27 `C²` 层、C1 文件与列出的度量无关工具；控制（`SG28CtlHalf`、`SG28CtlHalf2`、`SG28CtlHalf3`、`SG28CtlTwo`）除模型输入外不触达旧光滑变分/非极大/共轭/Jacobi/流/exp/HP 模块。
- 纯构造与 C1 目标不存储任何 post-C1 生产定理；`LorentzSpacetimeC2` 仍是 SG-19 的七个字段。
- 阳性控制逐条核对真实调用边的词法见证后由审计复核（主根调用 SG-27 根与全部 SG-28 块；饱和调用端点/起端平行；控制在两图与两半空间构造上调用一般数据）。

## 3. 证据边界

- 全部结论是给定 R 内的局部结论；U/R 不称测地凸或因果凸，不涉及离开 R 的曲线。
- 控制只是既有冻结模型的实例检验，不是新模型族或完整 HP 见证。
- 旧冻结源、旧审计、旧工具一律未改；SG-28 新工具独立派生，失败与修订的原文全部保留。
## 4. 正式验证证据（提交方自审）

- **有效运行**：V2 = `82c4beb2575f34a3dc6379c666e587076085d59a`；`sg28_run2`，run_id `20261107T170715Z-3517941-sg28_run2`，2026-11-08 01:07:16 – 08:24:37 +08（setsid 脱离会话启动）；`logs/sg28_run2/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；console `logs/sg28_run2.console.log` 160 B，SHA256 `42483ff265269a5a83fd91a66dca010aaa88cd90d78811858c1ced3cd1a67e09`（含 `verify_exit=0`）。
- `sg28_run1`（V `ae4ee92`，run_id `20261107T121811Z-3398933-sg28_run1`，2026-11-07 20:18:11 – 2026-11-08 00:22:21 +08）同样 `FINAL VERDICT: PASS (steps + structure)`（console 160 B，SHA256 `3576b6f52d8f93127b9c69c08217bb4bea62a21cf4dea52dbc3fcfa61e88c067`），但它验证的是打包器仍未改为 SG-28 输入的源码点；该缺陷在打包时实测暴露（见第 5 节），故 V2 只改 `scripts/sg28_package.py`（无 Lean/C1/证明改动）并新跑 `sg28_run2`。两个运行目录都原样随包，交付以 V2/run2 为准。
- 结构检查 `logs/sg28_run2.integrity.json` PASS，0 失败：380 命令行 / 380 唯一步 / 380 manifest 行；主审计 `#print axioms` 请求 68 = 输出 68（同序）；SG-07 回归 73=73、SG-06 回归 90=90；282 闭包模块 / 282 条 elaboration / 282 个 elab 日志；源校验路径 562。
- 380 步全部达到预期退出码：354 个 0，26 个预期非零（24 个导入负控 SG-06 … SG-28 含 SG-11R、autoImplicit 负控、generic 负控，均在目标处失败）。
- 282 模块 elaboration 0 error / 0 warning；`lake build SingularityLab` 8988 jobs；禁洞扫描 381 文件 0 发现；`sources_pre.sha256` 与 `sources_post.sha256` 逐字相同（562 路径）。
- 审计（`logs/sg28_run2/audit.log`，4546975 B，SHA256 `9fd5d5f96907117076ffc11f2669fa3781e243a58a296c36ba02b181f4cbfbed`）：`SG-AUDIT PASS` 282 模块 / 7518 常量 / 5678 公开，全部公理闭包 ⊆ 标准三公理；`SG-ELISIONS` 201；`SG-DEP PASS`（13 模块 97 常量，核心 27，控制 27）；`SG-DEP-PRIVATE PASS`；`SG-REG-INPUT PASS` 6 个一般 SG-28 目标 76 binder（3 条逐目标合同 IF 条款豁免打印，其它目标不可见）；`SG-AUDIT-LOCAL PASS`；0 `sorryAx`；SG-27 … SG-06 审计/期待回归与导入控制均 PASS；`audit/SG28Expected.lean` 10 条 rc0。
- 身份（`logs/sg28_run2/identity.log`）：BASE 已审 SG-27 D `7e1ac7b`，268/268 非 root 旧模块 blob 相同；旧公开名 5596、旧 (名,模块) 记录 5606（合同冻结数，均 OK，0 丢失、0 类型变化）；C1 陈述文件 blob 与 `87be2ae`/`c6350fd` 相同；新增公开常量 72；owner 集增长 0；`IDENTITY VERDICT: PASS`。run2 的审计日志与 run1 仅起止时间戳行不同。
- 类型附录 `notes/SG_28_TYPES.md` 由 `logs/sg28_run2/audit.log` 生成（802009 B，SHA256 `933b9082083bb32e4bafc8b9858c1d6e9bf21b5c4184fdb58084f1fc07e8a1b8`；与 run1 版仅首行来源路径不同）。
- 证据性质：提交方自审的 Lean 运行记录；不是独立内核复验或干净重建（增量构建，未清缓存）。两个运行期间另一个工程（GravityGrail 的 `gg34_*` 链）占用机器，使本轮比 `sg27_run3` 慢约 2–5 倍，不影响结论。

## 5. 过程记录（如实）

- 正式运行侧：`sg28_run1`（V `ae4ee92`）PASS 但打包器缺陷使交付无法成立；`sg28_run2`（V2 `82c4beb`）PASS 且打包预检全通。两次运行目录都保留，不使用失败运行的“重试”语义去掩盖前者。
- 打包阶段实测的真实失败（原样保留在 `release/sg28/r1/`）：(1) 用 `sg28_run_logged.sh` 包住打包器时，包装自身在 `logs/sg28_dev/` 创建的日志使打包器的 `worktree not clean` 前置检查失败；(2) 修正后第一次打包因缺少 `review/SG28_MATHLIB_DIRTY_READONLY.txt`（我最初写成了 `review/SG28_MATHLIB_READONLY.txt`）而失败；(3) 由此发现 `scripts/sg28_package.py` 仍读 SG-27 的 `SG27Expected`/`SG_27_REVIEW_PACKET`/`SG27Spec` 并输出 `DELIVERY_README_SG27.md`，对真实 D 的语义闸报 `science block markers missing or not unique`——旧打包器根本产不出 SG-28 核。因打包器属于运行 SRC 的哈希输入、且 D 的 code 必须等于 V，修正只能走新 V（V2），并新跑 `sg28_run2`。
- V2 修正后、正式运行前做过只读预检：用 D 的真实 blob 建出草 core（`semantic_gate=PASS`，6 小节/16 头条/10 条/C1 `c4923eb`/562 自包含输入/6468 成员）并让外层 draft 闸 PASS；草 core 与 draft 存 `release/sg28/r1/preflight/`。
- dev 侧真实失败与中止按要求原样保留：`check_sg28audit9`（`chartBallSet` 未在允许名单）、`check_sg28audit10`（exit 1，正则性闸把 §4 等号块的调用方前提当禁词）、`check_sg28audit11`（我在其编译期间改生成器注释，被杀，无结论）。修正只动 `scripts/sg28_gen_audit.py` 的白名单/措辞与重新生成的 `audit/SG28Audit.lean`，不改任何 Lean 数学、C1 文件或证明。
- 规格修订两处均为加强（见“C1 链”）：§6a `CornerShrinkProps` 改为 S 级存在量词；§7.3 `ControlTwoChartStrict` 速度合取式修订 r1 保留 eMinus 读数额外增加真实 transition 链与实际速度。

