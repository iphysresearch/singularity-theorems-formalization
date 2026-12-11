# Stage23：固定光滑控制与实际轴上曲率

2026-11-25 +08。**本有界阶段数学子块、最终根构建、实际类型/公理消费者与源码扫描全部通过；独立只读复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE。原A∧B∧V验收保持。** 测试HEAD `7f6986f089de9374ad5af496b939c33d11fb5e15`，checkpoint/post另绑定。

新增7模块577行89公开声明，累计97模块9980行1161公开声明。下列源码已入生产根；仅import SingularityLab的实际类型/公理消费者为audit/ControlledTubeRicciCheck.lean，127个实际example，最终真实回执见第6节。

| 新模块 | 行/public | 实际SHA256 |
|---|---:|---|
| DoubleNullRicciEstimate | 55/2 | `3443b1fbeed0adc43a9d72fb15210410cc71a22a3d7463752be06c0e5ca08859` |
| RadialWarpControlProfile | 96/17 | `d830c0c0c517ab61adc7fbcc4507846a077c712892b37f0e7c9609cadc2fbe44` |
| RadialWarpControlTraces | 119/30 | `97aa7f1d8a263b36e8f7898047ffd9f91498181c27d6ee348f3eadc563d6f531` |
| RadialWarpControlledCurvature | 72/8 | `cf20131d0647268ed0b7cedd8aa81ff046aa35bb3dc1a4b5f6a6405b2bf56add` |
| RadialWarpControlledSpacetime | 44/12 | `d2db4e8e880fbc0d958afe2f2f2decaf6cae501f5a208ddfd5d55a1f66cf8945` |
| RadialWarpAxisRicciStar | 157/16 | `3c986fb6a4996c9c583756c79ed2c8f0eae0e7ef82e6c6dbd475e9ed21ec2758` |
| RadialWarpStarRicciConsumer | 34/4 | `ca182250d071cf4ac53451f77b93661e8f6ea72b7c89599b784fe89d8d03fcbc` |

## 1. 具体函数与假设

`RadialWarpControlProfile`证明实际前向canonical nullAffineClock为C∞，用真实导数等于sqrt(2)a；不假设或声称逆时钟C∞。数据为a:C∞、∀t a(t)≥1。固定L=200π、r0(s)=1/[100(1+s²)²]、targetK(s)=rotatingPulseK L(s−10)−r0(s)Id。实际r0>0且≤1/100，targetK分量C∞、对称，trace=tracepulse−2r0<0。P(t)=−a(t)²trace(targetK(Φ(t)))>0。无L1/负矩阵结论藏在定义中。

`ControlTraces`定义A=a″/a、B=(1+a′²)/a²、c=B−A、eta=−2A−B、cs=A+2B、d=eta+cs²+1；Qstar=a²targetK(Φ)−cId/2、Lstar=−(c²+c+2+2d²/P)Id/2；逐分量C∞，实际traceQstar=−P−c、traceLstar=−(c²+c+2+2d²/P)，两矩阵对称。ζ(t)=boundedStep((256t²−4)/5)是实际C∞函数，0≤ζ≤1、t²≤1/64时0、9/256≤t²时1；qControl=ζQstar、lControl=ζLstar实际C∞。全部正则/trace来自函数计算，未供给未定义regularity字段。


## 2. 实际Ricci消费者

`DoubleNullRicciEstimate.starQuadratic_neg`是纯实代数Young估计：P>0,z≥0,z≤xy及x/y至少一个非零推出starQuadratic<0，不要求eta或d符号。

`RadialWarpAxisRicciStar`从真实Lorentz正交残差W=V−uT−eS定义z=g0(W,W)，证明z≥0及z=g0(V,V)+u²−e²。真实双null coframe平方为(u±e)²/2。用已经从实际Riemann得到的背景Ricci公式证明Ric0=−3Au²+cs(e²+z)。再实际调用Tube.metric_ricci_all，实际trace控制给新Ric=starQuadratic(P,c,eta,cs,u+e,u−e,z)。实际axis firstJet把新causal转背景causal，z≤(u+e)(u−e)，非零causal的u≠0由真实timelike正交空间正定性证明。因此`tube_axis_ricci_neg_of_star_traces`覆盖每个轴点、所有非零causal V、两个时间方向，假设a:C∞/正、Q/L分量C∞、明确两条trace恒等式及P>0；没有供Ricci字段，也不要求Q/L对称。

`RadialWarpStarRicciConsumer.starMetric_axis_ricci_neg`对实际构造的starMetric消去上述P/trace假设，全部由本阶段具体control函数证明。**starMetric为未混合Qstar/Lstar的控制度规，独立于blended ControlledTube；它不是最终Good/gates模型，也不自动证明后者全轴负Ricci。**


## 3. 混合度规与固定prototype

`controlledMetric_tidal`实际计算同一Tube度规轴潮汐矩阵为(1−ζ)C Id+ζtargetK(Φ)，C为已有实际nullPointTidalScalar；其真实Ric(k,k)=(1−ζ)2C+ζtrace(targetK(Φ))。特别t²≥9/256时实际K=targetK(Φ)、实际nullRic<0。这两条全t公式不假设实际curvature结论，直接消费新metric的Riemann/secondJet定理。

`ControlledTube`固定a=实际collarWarp及本阶段实际qControl/lControl，构造唯一明确的连通四维光滑时间定向Tube prototype。实际同S的chronology/C²chronology、真实紧嵌入S³及HPInitial、冻结完整TL与NL族各非空，以及¬allCausalGeodesicsConjugate均由既有已验实际几何定理消费；没有hchr/globalcore/nonempty外参数。maximal D仍按原定义，只有实际构造的两条完整测试线已独立证明univ。定性¬allConj不是有限端点，prototype不是G2 witness。


## 4. 本阶段精确剩余义务

- 混合度规：证明core邻域真实jets及全部非零causal背景Ric<0，再与star实际Ric凸组合，得到同一blended prototype全轴负Ric和全Σ0负Ric。
- 证明canonical null同线Ric∈L1/全积分<0，及固定[9,L+11]六维预定试探证书保持负；−r0Id会增加index，必须给显式保负估计，不能以Loewner比较冒充。
- 构造实际Good/component/gates限制，证明wholeΣ0及指定NL、高速TL的真实成员；证明ALL complete causal gate定位与有限矩阵连续传递，以及ALL最大因果一般性。全域comoving TL不自动通过gate。
- 冻结并证明N的全部整线和原几何分支量词，实际NewFixed⇒N/反例及G3三支/时间对偶/真实有限未取到仿射端点。
- G1实际quotient、任意平行标架与实际最大域上的仿射/反射一致性；文献量词对照与最终同源码提交isolated/fullfresh V。


## 5. 真实命令与失败历史

- 增量tidal_control_traces_r4：lake build DoubleNullRicciEstimate ControlTraces，真实rc0、integrityPASS，8892jobs/939项。此前pure estimate r1/r2是add方向与calc缩进；traces r1–r3是section proof变量、trace sum转换/常数推断和omit作用域，旧目录不动。
- tidal_controlled_curvature_spacetime_r1/r2真实rc1，先修field_simp已闭goal后ring与Matrix名称歧义，再修真实C2谓词名字/参数顺序。ControlledCurvature在r2真实Built，不借此冒充整个r2通过。
- tidal_actual_axis_star_r1：lake build ControlledSpacetime AxisRicciStar StarRicciConsumer，真实rc0/integrityPASS，9170jobs/943项。
- 阶段root_r1真实rc0，consumer_r1实际rc1，仅新example的E4重复open歧义；修为全名后必须新root/consumer同一清单重验。最终run另追加，不复用r1。


## 6. 最终阶段回执（实际读取后追加）

root_r2、consumer_r2、scan_r1全部FINISHED，八字段真实rc0，外部integrityPASS；944项source pre/post/current逐字节一致，统一manifest SHA `4541974fc5b3b6fb75b46b2469a16cd5d094d2164566861b0641da994d0a577a`。

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage23_root_r2 | lake build SingularityLab | rc0，9392jobs |
| tidal_stage23_consumer_r2 | lake env lean -DautoImplicit=false audit/ControlledTubeRicciCheck.lean | rc0，1161实际类型/逐项允许公理检查，127examples |
| tidal_stage23_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/ControlledTubeRicciCheck.lean | rc0，687生产/audit文件，0findings |

实际类型与公理完整清单 `logs/tidal_stage23_public_declarations_20261125.json` SHA `bdc42fb39a7e35e2f8911b0193b7886d934344a9ba814300739b7301900919a8`。全部1161项只使用允许公理propext/Classical.choice/Quot.sound或子集。7新源确实入根；实际consumer为sameS控制/compact/chrono/测试族及真实starRic调用，不是仅#check。

这是有界阶段V，不是新总目标的isolated/fullfresh V；数学G1/G2/G3未闭合前不执行/借用最终V。独立只读review及checkpoint/post实际HEAD回读后另绑定。

## 7. 独立有界复核

只读结论SUPPORTED_BOUNDED_STAGE23_CONTROLS_AND_STAR_AXIS_RICCI，无阻断；实际review `logs/tidal_g2_stage23_independent_review_20261125.md` SHA `1ba56e133ee33f367d27a6a87e1e1a382264cc1cf6e8b309eb9e1c50b027aac7`；snapshot SHA `56072ec382165b37ee9d641455a3a7a7d4ddb2598ab36fc65e1749ae133328d3`；readback SHA `844dd8c1b28bacd4343e2ea284794dad847ba54f0f095ee873b8285e7518b14b`。snapshot绑定追加本节前报告0012f2252fe0773e3f2a041af1e94322f862b24a20489af074f6de8017d8ec67及实际7源/根/audit/1161清单/944回执；本次仅追加复核记录，不改写该历史snapshot。所有未来inner/convex txt仍NOT COMPILED，不属于本阶段Lean验收。
