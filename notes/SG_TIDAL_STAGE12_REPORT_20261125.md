# G2 第十二阶段：同背景的实际完整仿射类光线

2026-11-25 +08。**新goal ACTIVE；G1 PARTIAL；G2/G3/最终V OPEN。** 验证基线singularity-lab@acd25825e5f54ef1988fd3316590dd2f51bac858。四个新生产模块431行67公开声明；累计44模块4930行583声明全入根。所有真实类型、全部假设和实际公理见 `logs/tidal_stage12_public_declarations_20261125.json`，SHA256 **f27a8729dbf0e22a9e0e3e779faaf62a62eb7af7b32cb11aa11a8f2cefec3f2e**。

## 新定义、定理与完整假设

本阶段仍用同一真实径向背景g0、同一实际Carrier={X∈E4 | R(X)>0}、同一时间定向X与已构造actualΓ。一般构造的全部函数输入是 **a:ℝ→ℝ真实C∞及∀t,1≤a(t)**。a的正性由下界证明；不外供全局逆、测地线解、Jacobi解、焦点、genericity、因果核心或端点。具体collarWarp在前阶段已证明这两个输入，因此具体控制对象没有未证函数条件。

`RadialWarpNullClocks` 取ρ(t)=sqrt2·a(t)，复用BounceWindow命名空间内**对任意ρ**的实际积分时钟定理，构造真实s(t)=∫0..tρ及实际ℝ≃ₜℝ。其满射由真实导数正下界/IVT证明，逆τ是真正的homeomorphism inverse。只消费这些无度规参数的通用声明，不使用BounceWindow的metric、Ricci、H/New或旧witness结论。

定义α(s)=1/(sqrt2·a(τ(s)))、θ(t)=∫0..t a(u)⁻¹du、φ(s)=θ(τ(s))、β(s)=α(s)/a(τ(s))。公开真实HasDerivAt证明τ′=α>0、φ′=β、α′=−(a′/a)α²、β′=−2(a′/a)αβ。原函数、真实逆及两阶速度关系均从actual函数求导得到，没有给定独立jet。a≥1足够保证全局逆；未要求上界a≤sqrt2。

`RadialWarpNullCoordinates` 在现有E4 Pi范数下构造actual n(φ)=(cosφ,sinφ,0,0)、m(φ)=(−sinφ,cosφ,0,0)、P(t,φ)=exp(t)n、F(t,φ)=exp(t)m与V=αP+βF。真实坐标计算证明R(P)=exp(t)²>0、cosmicTime(P)=t、dot(P,F)=0、q(F,F)=1、u(V)=α、q(V,V)=β²和实际g(V,V)=a(t)²β²−α²。未把Pi范数平方当成R，也没有构造另一个时空来替代原Carrier。

`RadialWarpNullKinematics` 定义实际γ(s)=P(τ(s),φ(s))、F(s)、实际velocity=αγ+βF。对真实Pi函数逐分量求导、用vector-valued scomp和真实乘积法则证明γ′=αγ+βF、F′=αF−βγ，以及真实

`γ″=[(1−H)α²−β²]γ+2(1−H)αβF，H=a′(τ)/a(τ)`。

α²=a(τ)²β²从真实定义证明，故同一实际g(γ′,γ′)=0。公开actual domain/cosmic-time/HasDerivAt/deriv结论；没有使用解出的Jacobi或焦点。

`RadialWarpNullGeodesic` 从阶段10的actualΓ计算一般α/β下

`Γ_P(V,V)=[(1+a a′)β²−α²]P+2(H−1)αβF`。

代入已证真实α/β/γ″后逐项得actualγ″=−actualΓ(γ′,γ′)，从而构造 `(metric ...).IsGeodesic γ univ`。`completeNullCircle`是**同一actualCarrier**上的Subtype曲线；preferred velocity是实际deriv，不是外供速度字段。actual spacetime geodesic字典给真实 `IsSpacetimeGeodesic`，再证明它的实际最大域为univ。这里全域是在每个有限s都构造actual点并证明实际方程之后的结论，仅限这条显式控制线；没有假设任意最大域D=ℝ。

实际future判据u(v)>0与α>0给未来方向；同一判据排除实际速度0；真实gA=0给null。公开 `completeNullCircle_cCone`、`completeNullCircle_test`、`spacetime_nonemptyNull` 和无额外函数参数的 **collarSpacetime_nonemptyNull**。结合原先实际径向完整单位类时线，root-only消费者证明同一collarSpacetime的冻结完整TL/null测试族各自非空。不是空族、open witness或跨时空拼接。

## 生产根、实际消费者和真实命令

四模块全import SingularityLab；最终三个独占run：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage12_root_r1 | lake build SingularityLab | 9339jobs，rc0 |
| tidal_stage12_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpNullCheck.lean | 583实际types/axioms、10消费者，rc0 |
| tidal_stage12_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpNullCheck.lean | 634files、0findings，rc0 |

FINISHED、真实退出码、八字段STEP_MANIFEST、pre/post源码清单与完整性在阶段receipt绑定；统一清单SHA从实际文件计算。全部583声明公理为标准 `{propext,Classical.choice,Quot.sound}` 子集。只import根的10个actual消费者调用：真实τ导数、β导数、γ″、actual null norm、实际仿射方程、actual maximal G/univ、future且非零、冻结complete-null test、同S的TL与null族非空、同S.toC2同曲线实际最大性。没有仅列名称或消费未导入文件。

增量Clocks r3、Coordinates r2、Kinematics r2、Geodesic r2真实通过；各早期失败原样保留。Clocks修复foldα和section ha/hlower漏入声明；Coordinates r1只需在simp后显式用sin²+cos²恒等式；Kinematics r1修复vector comp→scomp和Pi neg/常0的convert；Geodesic r1修复rw已闭合后多余norm_num。未回写三份历史NOT COMPILED草稿，未把草稿标成旧版已通过；生产copy通过只由本阶段新回执支持。style/unused warnings保留，无fresh/isolated final V声称。

## 控制状态和剩余义务

真实全局时钟、actual完整null affine/maximal/future非零/测试族非空均从实际定义证明。全部输入a的正则性与下界在具体collar已证，但结论仅属于**bare背景g0**，不是最终Q/L扰动、Good/gated时空S；不能自动转移两族非空、H或N。

下一步在这条同一actual null线上消费已验actualRicci，并证明actual screen tidal。bare背景a=1的tails仍有单位S³正曲率，解析预期Ricγ=1而非0，所以该背景本身不满足目标L¹负积分；需用真实tail germ/实际τ单调和actual nonintegrability定理登记失败谓词。当前 `notes/SG_TIDAL_RADIAL_NULL_RICCI_20261125.lean.txt` 只是未编译候选，不借本阶段回执。不能因一条完整null线上局部负Ric就声称负总积分或全局新witness。

最终G2仍需同一完整Q/L扰动g的actual Lorentz/temporal、Good开域与同component、整个S³的actual嵌入图/切空间、双门、全部最大因果线genericity、全部double-complete TL/null逐线N与各自真实非空、同一完整null真实L¹负Ric/负矩阵、¬NewFixed。unitSlice现有紧性/正交平面正性及其负Ric不能替代实际嵌入入口或全部几何量词。

G1 actualquotient/连接、任意parallel frame常O2、actual D正负affine/反射及矩阵congruence；G3 N冻结/NewFixed⇒N、TL三维normal、surface shape Robin/all cone generators、三支/对偶及actual最大G/D有限未取到端点；新最终isolated clean/full fresh V保持OPEN。原ABV仍已验收、不代新V。固定Lean4.33.1/原Mathlib、root唯一串行validator、只本项目；未知untracked与历史失败保留。独立有界审查/receipt/自动三note回读和checkpoint后绑定另存。
