# G2 第十一阶段：实际 Riemann/Ricci 与同切片严格负 Ricci

2026-11-25 +08。**新goal ACTIVE；G1 PARTIAL；G2/G3/最终V OPEN。** 验证基线singularity-lab@8fae743af54822028e23b036d60b78eeddc9a3bd。四个新模块397行47公开声明；累计40模块4499行516声明全部入生产根。全部真实类型、所有参数和实际公理见 `logs/tidal_stage11_public_declarations_20261125.json`，SHA256 **793d432d8e348f4d81760d546c196c2c7f283bcbaff282d4ea8066a16629773b**。

## 新定义、定理和完整假设

仍使用阶段9–10同一真实E4坐标域U={R>0}、R=ΣXᵢ²、t=logR/2、实际正C∞函数a、同一构造度规g。记A=a(t)、P=a′(t)、B=a″(t)、u(V)=dot(X,V)/R、q(V,W)=dot(V,W)/R−u(V)u(W)、H=P/A、Acc=B/A。没有输入Riem/Ric、Jacobi、全局因果核心、焦点、边界退出或端点字段。

`RadialWarpConnectionDerivative` 用真实deriv a及deriv(deriv a)定义warpSecond/acceleration/hubbleDerivative，实际得到D_ZP=B u(Z)、D_ZH=(Acc−H²)u(Z)，继而对已识别actualΓ表达式逐项求实际线导数。`connectionDerivative`包括对移动径向向量X求导产生的最后一个系数乘Z，未漏掉球面曲率常数项。

`fderiv_Γ_apply`只使用实际开域U上的Γ=Gam：X+sZ连续且U开给真实𝓝0邻域，得到actualΓ与Gam沿线的eventual equality；用真实Gamma differentiability、fderiv_apply₂与线导数唯一性识别actual fderiv。没有把Γ=Gam当成全E4等式后在原点求导。全部需要真实C∞ a、∀t a(t)>0、X∈U；H分母由同一正性证明非零。

`RadialWarpCurvature` 先构造真实连续线性形式radialUForm/angularRightForm，作用分别为u(V)、q(V,Z)。用实际线性求值消去嵌套Γ的u/q分量，避免全坐标展开；Gam_nested只是实际连接表达式的有限代数展开。

公开 `riem_eq` 消费actualDΓ和actualΓ，按照项目冻结约定

`R(V,W)Z=D_VΓ(W,Z)−D_WΓ(V,Z)+Γ(V,Γ(W,Z))−Γ(W,Γ(V,Z))`

证明actualRiemann全式（D=1+P²）：

`R(V,W)Z=[Dq(W,Z)−Acc u(W)u(Z)]V−[Dq(V,Z)−Acc u(V)u(Z)]W+(AB−D)[u(V)q(W,Z)−u(W)q(V,Z)]X`。

公开 `riemOp_eq`把**真实**endomorphism V↦R(V,W)Z识别为id与两个真实rank-one operator之和；用实际LinearMap.trace、trace_smulRight和真实四维finrank得到公开 `ricci_eq`：

**`Ric(W,Z)=(AB+2(1+P²))q(W,Z)−3Acc u(W)u(Z)`。**

此处是实际operator的普通trace，没有插入Lorentz签名权重，也没有独立提供Ricci scalar字段。只有原a的真实C∞/正性、X∈U及任意真实V/W/Z，无曲率符号或完备性假设。

`RadialWarpCurvatureAt`公开实际Jacobi符号检查 `R(V,X)X=−Acc(V−u(V)X)` 及 `Ric(X,X)=−3Acc`。spacetime_ricci/spacetime_ricci_eq把同一实际metric计算读到同一Carrier的preferredchart；spacetime_ricA_radialCurve给先前真实完整单位TL径向线的actualRic。c2_radialCurve_isMaximal、c2_radialCurve_unit、c2_ricA_radialCurve复用真实smooth→C²字典，保留同一曲线、同一Carrier、同一实际最大域univ和同一曲率。这里univ仅为先前已构造的控制例的结论，不是一般最大域假设。

`RadialWarpCollarRicci`具体消费阶段9的真实collarWarp。由开邻域t²<1/16上的实际a(t)=sqrt(1+4t²)建立**真正的𝓝0函数germ**，实际求导并以germ.deriv再次传递二阶导数，证明a(0)=1、a′(0)=0、a″(0)=4。没有从一个点的函数值推导两阶导数。

同一unitSlice上cosmicTime=0，故公开collarWarp_unitSlice_jets、collarMetric_ricci_unitSlice与collarMetric_g_unitSlice给

`g(V,W)=q(V,W)−u(V)u(W)`，`Ric(V,W)=6q(V,W)−12u(V)u(W)`。

公开 **collarSpacetime_ricci_unitSlice_bound** 对同一实际x∈unitSlice、**任意非零实际因果向量V（g(V,V)≤0，不限制未来/过去）** 证明

**`Ric(V,V)≤−6u(V)²<0`。**

causal推出q(V,V)≤u(V)²；若u(V)=0，V属于同一实际时间场X的正定正交补，与非零和causal矛盾，故u(V)²>0。该公共定理读出的确是同一collarSpacetime.met/preferredchart。没有用独立witness或假定genericity代替实际曲率计算。

## 生产入口、真实消费者、命令

四模块全import SingularityLab。最终三个互斥run：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage11_root_r1 | lake build SingularityLab | 9335jobs，rc0 |
| tidal_stage11_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpCurvatureCheck.lean | 516实际types/axioms、10根消费者，rc0 |
| tidal_stage11_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpCurvatureCheck.lean | 630files、0findings，rc0 |

完整FINISHED/真实退出码/八字段STEP_MANIFEST/pre-post清单与完整性绑定见阶段receipt，清单SHA从真实文件计算登记。全部516声明实际axioms均为标准 `{propext,Classical.choice,Quot.sound}` 子集。root-only消费者实际调用actualDΓ、actualRiem、actualRic、真实Jacobi符号、same C²最大径向线/actualRic、实际第二导数、同unitSlice jets、真实同S对所有nonzero causal V的定量负Ric及其严格负结论。没有只提供一个名字列表或一个无人消费的未导入文件。

增量connection_derivative_r3、curvature_r2、curvature_at_r1、collar_ricci_r2真实通过。旧失败完整保留：DΓ r1语法/zero化简，r2尾ring无剩余goal；Curvature r1 scalar-product与SMul的括号优先级产生类型错误，Lean错误恢复后的sorry警告属于**失败日志**，不是源中的证明/公理，不作为验收；r2修正后实际公理检查通过。Collar r1为HasDerivAt实例convert与数值多项式化简，r2通过。未改旧回执，不用失败时的自动恢复声明补闭合。style/unused warnings保留。

## 控制状态、物理边界与下一步

actualDΓ/Riem/Ric、same-spacetime/C²及同切片严格负Ric均由实际定义证明；没有控制假设留给消费者补上。但是这是**bare radial背景g0**，并非最终G2扰动/gated时空，不能自动转移到后者。unitSlice仍只已知闭紧非空及实际正交平面正定；actual嵌入图/切空间识别尚未完成。

下一步先复用现有通用积分时钟：BounceWindowCircleClocks中的integralClockHomeo与逆导数定理对任意正连续ρ成立，取ρ=√2a、C=1，由a≥1构造真实全局逆及其导数；角时钟∫1/a，再用已验actualΓ证明same背景实际完整future null affine线。lookup `notes/SG_TIDAL_RADIAL_NULL_CLOCK_LOOKUP_20261125.md` 是API/解析路线，**尚未编译实现**，不借本阶段回执。实际屏幕潮汐与邻近TL控制、bare背景全部complete TL上的失败谓词也需继续精确处理。

最终G2仍需同一完整Q/L扰动g的Lorentz/temporal、Good开域/同component、完整S³嵌入载体、双门、全部最大因果线genericity、全部double-complete TL/null逐线N和各自实际非空、同一完整null真实L¹负Ric/负矩阵、¬NewFixed。不能把本次unitSlice上负Ric或背景径向TL例当作这些全称结论。

G1 quotient/连接、任意parallel frame常O2、actual D preimage正负affine/反射与矩阵congruence；G3 N冻结/NewFixed⇒N、TL三维normal矩阵、shape Robin/all cone generators、三支/对偶及actual最大G/D有限未取到端点；新最终isolated clean/full fresh V保持OPEN。原ABV仍已验收，不能替本新goal的最终V。固定Lean4.33.1/原Mathlib，root唯一串行validator，只本项目，未知untracked保留。独立有界review、阶段receipt、自动三note回读和提交后绑定另存。
