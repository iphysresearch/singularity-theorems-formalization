# G2 第九阶段：实际径向背景、连通载体与紧切片

2026-11-25 +08。**新 goal ACTIVE；G1 PARTIAL；G2/G3/最终 V OPEN。** 验证基线 singularity-lab@d441c03e48bee4b6715c788142fd385249a3eebe。本阶段四模块418行、91个新公开声明（包括8个命名instance），累计32模块3691行411个已核查声明。它们全入生产根。真实类型、全部假设、公理逐项见 `logs/tidal_stage9_public_declarations_20261125.json`，SHA256 `b5734320cc8a17f14348a67d33a4202ccc54aa33490a1db7ede302b03ddc0cf7`。

## 新定义、定理和完整假设

`RadialWarpMetric` 用现有 E4 的实际坐标连续双线性形式构造度规。R(X)=ΣXᵢ²，U={R>0}，t(X)=log R/2；dot 是实际坐标欧氏积，未冒充现有 Pi sup 范数的平方。对真实函数 a:ℝ→ℝ，定义实际 bounded bilinear form

`g_X(V,W)=a(t)² dot(V,W)/R − (1+a(t)²) dot(X,V)dot(X,W)/R²`。

R非负且零当且仅当X=0；U开。R为C∞、t在U为C∞；度规两系数和坐标CF之和提供实际 `ContDiffOn`。`g_radial_left` 直接证明 g_X(X,V)=−dot(X,V)/R，`g_time_time` 证明g_X(X,X)=−1。a(t)>0时，X正交补上g正定，故从实际定义构造Lorentz性。

公开 `metric a ha hpos : LorentzMetric E4` 的全部输入仅为 **ha:ContDiff ℝ ⊤ a** 及 **hpos:∀t,0<a t**；U、实际g、实际smooth和Lorentz证明均由计算供给，没有Γ、Ricci、Jacobi、紧性、一般性或端点字段。点wise代数式不要求a光滑，Lorentz点wise只需该点a>0；所有使用R分母的几何正性均要求X∈U。

`RadialWarpSpacetime` 的载体是 **Carrier={X:E4 // X∈U}**，不是未经构造的全局R×S³坐标。实际包含映射开嵌入，给出singleton atlas/source=univ/target=U、相交图恒等和实际fderiv=id。证明U=compl{0}，用真实rank4推出路径连通，再构造 `PathConnectedSpace Carrier`；连通性不作为额外假设。时间场就是X，在U连续、处处长度−1并满足实际换图兼容。因此 `spacetime a ha hpos` 真正构造光滑时间定向Lorentz时空；`spacetime_g`、`spacetime_timeAt` 读出的正是同一实际g、X。**时间定向未自动声称时序性。**

`RadialWarpCollar` 固定先前候选的真实函数：

`χ(t)=tidalBoundedStep((1/4−t²)/(3/16))`，`a(t)=sqrt(1+4t²χ(t))`。

从已证真实光滑step得到χ为C∞且0≤χ≤1、t²≤1/16时χ=1、t²≥1/4时χ=0。直接证明1≤a²≤2，再用严格正根的真实C∞复合证明a为C∞、**1≤a≤sqrt2**。公开精确内区间 `a=sqrt(1+4t²)` 和两端 `a=1`；无待证正性/正则性输入。`collarMetric`、`collarSpacetime` 因而都是无外部参数的实际对象；公开 `collarSpacetime_g_time_time` 消费实际时空证明其真实时间场长度−1。**这是背景时空，不是最终G2实例。**

`RadialWarpSlices` 定义 ambient R=1集与同一Carrier中R=1集 `unitSlice`。先逐坐标用ΣXᵢ²=1证明现有Pi范数≤1，以实际closedBall的紧性和实际闭集证明ambient集紧，再用同一包含嵌入的 `isCompact_iff` 与精确image等式证明 `unitSlice_isCompact`。实际单位向量给非空；T2中得闭性；同一集上t=0。`unitSlice_spacelike_plane` 对实际任意a>0、同一x∈unitSlice、非零V且dot(X,V)=0，证明实际g_X(V,V)>0。

**切片尚未构造局部嵌入图、尚未把所有实际切向量与dot(X,V)=0识别，尚未构造C2EmbeddedCompactSpacelikeHypersurface。** 当前正交平面正定引理的hx假设可弱化（证明只需x∈U），保留它不使结论变成已完成的几何入口。不能把紧性或平面代数当作原HP紧嵌入超曲面入口。

## 生产入口、消费者及真实命令

四模块均import SingularityLab。最终三个互斥run全部FINISHED、真实rc0、integrity PASS；pre/post均为同一865项SOURCE清单，SHA256 **6ef0ef931e033516e169d7d7fe0517df2b344c98c82aa8ae34f06c7794539770**。

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage9_root_r1 | lake build SingularityLab | 9327jobs，rc0 |
| tidal_stage9_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpCheck.lean | 411实际类型/公理、10根消费者，rc0 |
| tidal_stage9_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpCheck.lean | 622files、0findings，rc0 |

root-only消费者实际调用路径连通/连通实例、同一切片紧/非空/闭、t=0、真实时间场范数、a的统一上下界/C∞/内区间/两端式、实际同一collarSpacetime上正交平面正定，不是仅check名字。411声明全部公理为 `{propext,Classical.choice,Quot.sound}` 子集。阶段新命名instance也逐个打印了实际类型/公理。

增量Metric r3、Spacetime r3/r4、Collar r2、Slices r1全部通过。旧失败目录完整保留：Metric r1（import前模块doc）、r2（`ne_of_gt`分母类型推断）；Spacetime r1（Pi.single化简与缺Causal导入）、r2（剩余Fin字面量化简）；Collar r1（需先unfold closed spacetime才可rewrite）。修复后均用新tag真实重验，不改旧日志。style/unused warnings保留。本阶段不声明fresh或isolated clean最终V。

## 控制状态和精确剩余义务

以上所有基础度规、正性/光滑性、图册/时间定向、连通性、compact locus和正交平面结论均从实际定义证明，未外供物理/控制结论。但是bare g0并没有证明所需H∧N，且不替代最终扰动g。

下一步实际LC草稿 `notes/SG_TIDAL_RADIAL_CONNECTION_20261125.lean.txt`（200行，SHA 99066a7ecb20854e9e30554bf46591599204b3c0e5dec7ab169cef5f98537e0b）只是一份未编译研究草稿，未入生产。需要从实际R/logR/a与坐标CF导数，经实际Koszul和Lorentz injectivity识别实际Γ，再对其求导得到实际Riem/Ricci和仿射曲线字典。不能将解析核对的Γ或Ricci写成假设字段。

G2后续仍需：同一完整扰动g的Q/L、真实Lorentz/temporal、Good开集与同component、保留全部compact S³的actual embedded charts、双门、全部最大因果线一般性、全部double-complete TL/null逐线N和各自实际非空、同一完整null实际L¹负Ric/负矩阵以及¬NewFixed；见 `SG_TIDAL_G2_MODEL_20261124.md`。当前bare背景、已有nongeneric plane wave、几条控制线均不能充当该全局实例。N量词计划仍未冻结为生产定义。

G1实际quotient/连接、任意parallel frame常O2、actual D preimage下正负affine/时间反射及矩阵congruence未完；Stage8 physical gauge和实际六维空间不再缺。G3真实TL三维normal接口、NewFixed⇒N、原分支normal预算/shape Robin/all cone generators、三支对偶及actual最大G/D有限未取到端点仍OPEN。旧ABV和本阶段增量回执均不能替新最终V；最终isolated clean/full fresh仅在全部数学闭合后同源码提交执行。

固定Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474；root唯一编译者；仅本项目；未知untracked保留。独立审查、阶段receipt、自动三note回读及checkpoint提交后绑定另存新文件。
