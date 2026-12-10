# G2 第十阶段：实际联络、完整类时控制线与时序性

2026-11-25 +08。**新goal ACTIVE；G1 PARTIAL；G2/G3/最终V OPEN。** 验证基线 singularity-lab@6146daaeed3af62b2ba0913844e98d96274f3dd8。四个新模块411行58公开声明；累计36模块4102行469声明全部入根。完整实际Lean类型、全部参数及标准公理逐项见 `logs/tidal_stage10_public_declarations_20261125.json`，SHA256 **2e25485f7401df5d7beeaab18f928e5713f0344cf6558698b9114dd478d7b7c9**。

## 实际定义与证明范围

所有结论使用阶段9同一实际径向背景g、U={R>0}、R=ΣXᵢ²、t=logR/2；a是真实全局C∞且处处正的函数，不附加曲率、完备性、因果核心、焦点或端点字段。具体collarWarp已在阶段9闭合其全部函数假设。**bare背景仍不是最终G2扰动时空。**

`RadialWarpDerivatives` 定义实际u(V)=dot(X,V)/R，q(V,W)=dot(V,W)/R−u(V)u(W)，A=a(t)、P=deriv a(t)、H=P/A。先从实际坐标式证明g=A²q−u⊗u，再以实际方向线X+sZ和真实log/除法/复合求导证明R、t、A、u、q以及坐标CF form的真实HasDerivAt/fderiv。fderiv识别先使用已有实际ContDiffOn与U开性提供实际Fréchet differentiability，没有将仅有Gateaux导数冒充Fréchet导数。

具体地，D_ZR=2dot(X,Z)，D_Zt=u(Z)，D_ZA=P u(Z)，D_Zu(V)=q(Z,V)−u(Z)u(V)，D_Zq(V,W)=−2u(Z)q(V,W)−u(V)q(Z,W)−u(W)q(Z,V)。实际CF导数是Σᵢⱼ(ZᵢXⱼ+XᵢZⱼ)•cf i j；与实际有界双线性g求导桥接后得到

`D_Zg(V,W)=2A(P−A)u(Z)q(V,W)−(1+A²)[u(V)q(Z,W)+u(W)q(Z,V)]+2u(Z)u(V)u(W)`。

`metricDerivative`只是此透明表达式，`fderiv_g_apply`证明它等于actual g的actual fderiv；并非输入一个DG字段。上述实际微分结论要求X∈U，涉及a导数的结论要求a的真实C∞，不需要a>0来识别scalar导数。

`RadialWarpConnection` 定义透明候选Gam，再用同一实际g算出其对**任意**Z的配对，经actual `LorentzMetric.g_Γ`、上述实际Dg、Lorentz injectivity，证明

`(metric a ha hpos).Γ X V W = (H−1)(u(V)W+u(W)V)+[(1−2H)u(V)u(W)+(1+AP)q(V,W)]X`。

公开 `Γ_eq` 的全部输入为真实C∞ a、∀t a(t)>0、X∈U、V/W；actualΓ是原度规构造出来的Levi-Civita，不作为字段或假设。`Γ_radial_self`进一步证明actualΓ_X(X,X)=−X。

`RadialWarpCurves` 在同一实际Carrier上，为每个实际y构造 `radialCurve y s=exp(s)·y`。R(exp(s)y)=exp(s)²R(y)>0保证它在所有有限s都取同一载体；实际HasDerivAt给γ′=γ、γ″=γ，actualΓ(γ,γ)=−γ，故实际仿射测地线方程成立。`spacetime_geodesic_iff`用actual包含图册给同一时空/坐标度规的精确字典；`radialCurve_vel`是实际preferred velocity，不供给外部导数。实际g(γ′,γ′)=−1，实际future TCone由同一T=X证出。

公开 `isMaximal_radialCurve`证明此**显式控制曲线**在D=univ上最大，`completeTimelikeLine_radialCurve`及`spacetime_nonemptyTimelike`真正提供冻结P07PlusSpec测试族成员/非空。这里D=ℝ是显式构造后证明的事实，不是对任意最大曲线预设完备，也不是最终端点定理的假设。此结果不证明最终扰动/gated S上的非空，更不证明其全部测试线满足N。

`RadialWarpChronology` 定义真实全局时钟timeClock=logR/2，先证明其对任意实际HasDerivAt坐标曲线的真实链式法则。实际future-vector条件恰为u(V)>0。随后对冻结IsPiece CCone的每一C¹片段证明真实时钟导数处处正，用一维导数严格单调定理得严格增加；按原IsCausalCurve有限PW构造归纳，处理所有片数与折点。于是Chron x y⇒timeClock x<timeClock y，公开 `spacetime_isChronological`。它没有仅检查几条测地线或只检查一张小因果邻域，也不需要Cauchy面/全局双曲性/曲率/完备性。

## 生产根、真实消费者与命令

四模块均import SingularityLab。最终三run以同一源码清单真实检查：

| run | 实际命令 | 实际结果 |
|---|---|---|
| tidal_stage10_root_r1 | lake build SingularityLab | 9331jobs，rc0 |
| tidal_stage10_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpConnectionCheck.lean | 469实际类型/公理、10根消费者，rc0 |
| tidal_stage10_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpConnectionCheck.lean | 626files、0findings，rc0 |

三run的FINISHED、真实rc、八字段STEP_MANIFEST、pre/post与独立完整性由阶段receipt绑定；清单SHA由其真实文件计算登记。全部469声明的实际axioms均为 `{propext, Classical.choice, Quot.sound}` 子集。root-only消费者实际调用：general actualΓ式、actualΓXX、actualDg、真实cosmic-time链式导数、具体collar实际最大radial G/D、真实单位速度、冻结完整TL族非空、具体collar chronology、整个原PW因果曲线的严格时钟不等式、actualfuture-vector判据。

增量Derivatives r2、Connection r2（及Curves r1中的新增ΓXX构建）、Curves r2、Chronology r1已通过。全部早期失败原样保留：Derivatives r1为nested unfold留下radialU及HasDerivAt的实例/函数化简；Connection r1为actual(metric...).g未显式展开的rewrite；Curves r1为Subtype/Carrier在rewrite透明度下需先显式change。均新tag修复重验。style/unused warnings保留，未伪称零warning；旧日志中的原始空白不规范化。

## 控制状态及接续缺口

新actualDg/Γ、最大radial完整TL控制、非空和chronology都从真实定义证明；未外供regularity/connection/global结论。但本阶段还没有actualRiem/Ricci公式、genericity、完整null族、平均/矩阵全称条件或任何最终弱化实例。Riem/Ric的解析草稿不能借本阶段回执补PASS。

G2下一步：对已识别actualΓ求实际导数，按冻结Riemann/Jacobi符号收缩actualRicci；处理同一collar的严格Ric区间及实际仿射null/邻近TL线。随后仍需完整Q/L扰动g的Lorentz/temporal、Good开域/同component、全部紧嵌入S³图/实际切空间、双门、全部最大因果线一般性、所有double-complete TL/null逐线N和实际非空、同一完整null真实L¹负Ric/负矩阵、¬NewFixed。不能以bare g0或nongeneric plane wave代替最终S。

G1真实quotient/连接、任意parallel frame常O2、actual D preimage正负affine/反射及矩阵congruence；G3 N冻结、NewFixed⇒N、TL三维normal矩阵、shape Robin/all cone generators、三支对偶及actual最大G/D有限未取到端点；最终isolated clean/full fresh V均仍OPEN。原ABV保留已验收，不替新V。

固定Lean4.33.1/原Mathlib SHA，仅本项目，root唯一串行validator，未知untracked保留。阶段receipt/有界独立review和三note自动回读、提交后绑定另存。
