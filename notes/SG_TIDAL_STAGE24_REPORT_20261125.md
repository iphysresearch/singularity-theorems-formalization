# Stage24：实际内区二阶导、混合度规全轴及紧曲面负Ricci

2026-11-25 +08。**本有界阶段数学子块、根构建、实际类型/公理消费者与源码扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE。原A∧B∧V验收保持。** 测试HEAD `12ece7e6639cda0cfaa65b8aa37ea3e288cfc916`；checkpoint/post实际HEAD另绑定。

新增4模块294行21公开定理，无新增结论provider/axiom；累计101模块10274行1182公开声明。全部已入生产根。消费者audit/ControlledAxisSliceRicciCheck.lean仅import SingularityLab，133个actualexamples，最终真实类型/公理清单见第6节。

| 新模块 | 行/public | 实际SHA256 |
|---|---:|---|
| RadialWarpCollarInnerJets | 71/10 | `523822063971faf9751339b3fea24d3d6c320e60f40bb8dca27e43a49e8cd806` |
| RadialWarpCollarInnerRicciBound | 60/2 | `460e66f3e1837ceabbd63f0776f558d0e91c9b4a102bf0fee532ca16f47e2873` |
| RadialWarpControlledAxisBlend | 71/2 | `b16ddc85ce95ffae7510e2862f13138be2a16df955cb2c64592de6b1508b175c` |
| RadialWarpControlledSliceRicci | 92/7 | `d9df80bf49fc40961df5be7dff2eaad8ae491946c1ed96b0a4e70b19b3fb787b` |

## 1. 真实内区jets与定量背景Ricci

`CollarInnerJets`证明实际core=sqrt(1+4t²)在每个t的一、二阶导；对t²<1/16先构造collarWarp=core的真正邻域germ，再传递derivative germ，得到a′=4t/a、a″=4/a³及a²=1+4t²。实际函数aRatio=4/a⁴、bRatio=(1+20t²)/a⁴、spatialTrace=(6+40t²)/a⁴>0。证明使用真实deriv，不把值相等用于导数。

`CollarInnerRicciBound`实际消费背景Ricci的残差分解。实际causal给e²+z≤u²，cs>0，于每个axis点P(t,φ)得到Ric0(V,V)≤((-6+40t²)/a⁴)u²。t²≤9/256及V非零时，真实timelike正交空间正定性给u≠0，故右端严格负。这覆盖未来和过去causal向量，不附加future参数。条件a固定为原已验collarWarp，仅输入真实V≠0与实际背景causal范数条件。


## 2. 同一实际blended度规的全轴严格负性

`ControlProfile.controlledMetric_ricci_axis_blend`从两个实际Tube.metric_ricci_all公式计算
Ric_blend(V,V)=(1−ζ)Ric0(V,V)+ζRic_star(V,V)。这是曲率张量的实际代数公式；没有把一般“度规线性插值会使Ricci线性”作为假设或结论，只有本具体axis上已证明的0/1metricjet和精确2jet构造允许该式。

`ControlledTube.metric_axis_ricci_neg`在外区ζ=1使用Stage23实际starMetric轴负性；在t²<9/256的内区使用本阶段背景Ric0<0与starRic<0及0≤ζ≤1，含端值单独处理。所有P(t,φ)、所有V≠0且同一实际blended ControlledTube.metric-causal，均得到其真实Ric(V,V)<0。两个实际metric.g字典由真实axis firstJet证明，未把starMetric-causal直接假定成blended-causal。

这真实闭合Stage23报告所列“blended全轴负性OPEN”。它仍不证明off-axis任意点或所有最大测地线一般性；尚未构造最终Good/gates载体。


## 3. 全紧曲面的ambient邻域germ和真实Ricci

通用helper在同一实际z计算Q(ct(z))=L(ct(z))=0⇒真实quadraticAmplitude=0⇒实际Tube.metricField=g。无需angular域，因而不排除W0圆。

`ControlledTube.metric_inner_collar_germ`用cosmicTime在真实punctured域的连续性，得到ct(y)²<1/64的实际ambient邻域，进而ζ=0、实际Q/L为零，证明整个函数metric.g=ᶠ[nhds z]collarMetric.g。在实际same-carrier全radius1点ct=0，`metric_unitSlice_germ`成立，包括z0=z1=0的整W0圆。

`metric_unitSlice_ricci_eq`先取hg.self_of_nhds、hg.fderiv_eq，再取实际函数germ hg.fderiv的fderiv_eq，得到真实0/1/2jets；显式给定M=collarMetric/N=新metric及两域成员，消费LorentzMetric.ricci_eq_of_secondJet得到同坐标实际Ric相等。**没有以pointwise g相等转移曲率。**

`metric_unitSlice_ricci_bound`把实际新carrier点x.val明确提升为原RadialWarp.Carrier的xb，证明同一radius1成员。实际germ把new-causal转为原g-causal，再消费旧已验collarMetric_ricci_unitSlice_bound，得到新metric全曲面每个V≠0 actualcausal的Ric≤−6u²<0；公开`metric_unitSlice_ricci_neg`导出严格负。这是同一已实际紧嵌入S³载体的结论，无独立曲面/witness或额外regularity/compact假设。


## 4. 尚未闭合的准确义务

- 定义真实Good={x∈U|全部非零causal V的Ric<0}，利用实际joint Ric/g连续性及单位方向紧性证明开放。已证Σ0和整axis提供输入；不能把axis结论扩大到任意全域。
- canonical完整null同线真实Ric的L1、负全积分和预定六维负矩阵证书；r0增加index必须显式保负。完整测试线存在已经由固定prototype证明，尚未向Good/gates搬移。
- 实际Good/component/gates载体、wholeΣ0/指定NL与高速TL成员、ALL complete causal gate定位与负证书连续传递、ALL最大因果一般性，以及所有N量词。
- G1真实quotient/任意平行标架/实际D仿射与反射；G3新N冻结/旧条件严格蕴含/真实TL与三几何分支、时间对偶与有限未取到最大仿射端点；原ABV不能替新消费者/新最终V。
- 文献原文量词与失败谓词、最终同源码提交isolated clean build和全依赖fresh/audit只在G1/G2/G3数学闭合后执行。


## 5. 增量真实命令与失败历史

`tidal_controlled_inner_axis_r3`实际运行lake build CollarInnerJets CollarInnerRicciBound ControlledAxisBlend，rc0/integrityPASS，9174jobs/947项。旧r1真实rc1只因quotient求导残留id t没展开使linarith不能识别；添加dsimp only[id]，不改数学公式。旧r2真实rc1在两个命名metric alias未先change就rw，及ne端值情形未显式反证；修实际metric表达与ne分支，不加数学hyp/不提高heartbeat。旧目录完整保留；r2内jets/bound单独Built不冒整体PASS。

`tidal_controlled_slice_ricci_r1`实际lake build ControlledSliceRicci，rc0/integrityPASS，9169jobs/948项；child98行NOTCOMPILED草稿剥离header后92行生产文件无需修正即通过。

最终root/type/scan八字段真实回执与独立只读review另追加。\n

## 6. 最终实际阶段回执

最终三run全部FINISHED，八字段真实rc0、外部integrityPASS；949项source pre/post/current逐字节一致，统一manifest SHA `b35ae8b762261100a979ae4bfa9b2fea4cf41f0b400c01c20417f3850682e220`。

| run | 实际命令 | 实际结果 |
|---|---|---|
| tidal_stage24_root_r1 | lake build SingularityLab | rc0，9396jobs |
| tidal_stage24_consumer_r1 | lake env lean -DautoImplicit=false audit/ControlledAxisSliceRicciCheck.lean | rc0，1182实际types/逐项允许公理，133examples |
| tidal_stage24_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/ControlledAxisSliceRicciCheck.lean | rc0，691生产/audit文件，0findings |

完整实际类型、全部假设及逐声明公理 `logs/tidal_stage24_public_declarations_20261125.json` SHA `9682d803a4fdc84ef83cc870c624232794f94c66489b75e9ccd9c87ef838dfd0`。1182项全部只使用允许propext/Classical.choice/Quot.sound或子集；4新源真实入生产根，新的6个example实际消费二阶jets、同blended全轴负Ric、same-carrier全紧曲面真germ/Ric恒等式/量化bound和负性，不只是#check。

这是本有界阶段V；G1/G2/G3仍未全部闭合，不作为isolated/fresh新最终V，也不借原ABV回执。独立只读复核及checkpoint/post实际HEAD另绑定。

## 7. 独立最终有界复核

SUPPORTED_BOUNDED_STAGE24_BLENDED_AXIS_AND_WHOLE_SLICE_RICCI，无阻断。实际review `logs/tidal_g2_stage24_independent_review_20261125.md` SHA `d78affdd6a289b8f271a96bf5c38629d22d483665e0bcb7231a4692ba510fe8f`；snapshot SHA `f201300695dd0038f95639e3d28783d0f40977ea965dbb54dbc6d3313c8dbd8d`；readback SHA `c78708402bcc388b01f4d843872bad37d3d019c6fb0b9d2273620aa5112bb51f`。独立snapshot绑定本节追加前报告a20691efc3572564784f70b8e5cffb5699b599499035ee85525090cf96c24365，以及实际四源/根/audit/1182清单/949回执；只追加本节，不改历史snapshot。Good/L1及负矩阵未来草稿明确排除。
