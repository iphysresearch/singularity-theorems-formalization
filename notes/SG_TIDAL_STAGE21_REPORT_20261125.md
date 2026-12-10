# Stage21：真实三维球面图与同一Tube时空的紧嵌入类空超曲面

2026-11-25 +08。**本有界阶段根构建、真实类型/公理消费者、源码扫描均通过；独立最终复核另登记。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保持；此阶段回执不替新最终隔离干净/fresh验证。测试HEAD `e8927e6f3f37b88db6d4fd691e602e97615a1423`，checkpoint及实际post回读另绑定。

新5模块439行53公开声明（含@[simp]及E3 abbrev），累计86模块9118行1041公开声明全部进入生产根。真实完整类型、全部假设和逐项公理见 `logs/tidal_stage21_public_declarations_20261125.json`，SHA `821f7ef1017e79c19b55ab796690f9eef21524c9ba05de2438106db88680a01f`。

| 新模块 | 行 / public | 实际源码SHA256 |
|---|---:|---|
| RadialWarpTubeHypersurfaceRead | 55 / 4 | `bd83052df81e6f5fec18af2c1a529cf2f6b710629722dc2ccf7a835b9c3e6715` |
| SphereGraphCalculus | 52 / 3 | `a5aecc3cf8fde018478e75fdea31be9c1961c06e23d4eef10ea3d3b03dfef6d4` |
| SphereRawGraph | 147 / 23 | `86e15df77c4db321fc32358f2cdf4b823cebc5c54758e0460c2d05a9e40192fe` |
| SphereRawDifferential | 59 / 10 | `36bd78dcf8f7d4b8755d25bc8605ed68d24be58c93f8b54c37508406756e24b5` |
| RadialWarpTubeSphereGraph | 126 / 13 | `263ce813736857cc88a863f24176a4d64aed34866469b6c96d8483c29221a2b3` |

## 1. 实际读图和实际导数接口

`RadialWarpTubeHypersurfaceRead` 对同一真实Tube carrier上的任意σ:ℝ³→Carrier证明整函数surfRead=val∘σ、surfTan=其**实际fderiv**、gBase=同一实际M.g。其通用适配器输入精确定义的实际坐标函数C²、实际fderiv单射和radialU(actualDf w)=0，用已证真实平面正性推出同S.toC2.C2SpacelikeHypersurfaceAt。没有独立tangent-map provider；这些通用前提在第4节的具体球面图实例中均由实际计算消去。

`SphereGraphCalculus` 证明三个通用事实：实际连续线性投影p满足整个函数p∘f=id时，真实Df单射；实际cosmicTime∘f在整邻域恒定时，先用真实链式法则及导数唯一性，再由实际DcosmicTime=radialU推出radialU(Df w)=0；连续的实际投影p使p∘(f restricted to D)=Subtype.val时，用真实IsEmbedding.of_comp得到限制图的实际embedding。**不是对点值恒等式求导**，也不输入embedding或独立导数结论。

## 2. 全函数球面图、真实开域及半球逆

定义E3=Fin3→ℝ、r²=Σuᵢ²、实际参数域 `SphereChart.D={u | r²<1}`，与测地线最大仿射域D无关。对j:Fin4和实际q²=1，定义真实全函数

**`rawGraph j q u = Fin.insertNth j (q sqrt(1−r²)) u`**。

用真实finite sum分解证明R(rawGraph)=(q sqrt(1−r²))²+r²，**对所有u（含参数域外）R≥1**。因此图在所有参数值上都能落入同一punctured carrier，未在域外偷用未定义点。D内R=1，且q·(rawGraph)ⱼ>0。freeProjection沿j.succAbove精确读回全部u，故整函数左逆及全局单射真实成立。

r²实际C∞给D开性；sqrt全实连续给rawGraph全局连续。只有D内1−r²>0，才证明该点实际C∞/D上的C∞，**未宣称sqrt在边界或域外全局光滑**。这些连续/局部光滑结论不要求q²=1；全域R下界与半球几何保留该明确数值条件。

对每个真实z满足R(z)=1和q·zⱼ>0，实际半球逆公式证明u=freeProjection j z∈D且rawGraph j q u=z，不依赖抽象球面图册。

## 3. 真正计算图的实际微分性质

`SphereRawDifferential` 构造实际CLM freeProjectionLinear（有限坐标proj的pi），证明与freeProjection整函数相等、与rawGraph复合为id。rawGraph在D内实际可微后，调用上一节实际retraction微分结果，得到其**真实fderiv单射**；此项不需要q²=1。

q²=1时，从D内真实R=1推出实际cosmicTime(rawGraph)=0；再以D真实开性得到**整邻域CT恒零germ**。用实际链式法则导数接口证明radialU(rawGraph u)(actualDf w)=0，并明确给C²降阶。这是具体图的正则性/切映射计算，不把它们作为外部regularity字段。

## 4. 同一实际时空的精确嵌入图与C²类空性

`Tube.sphereGraph` 将每个rawGraph参数值以**真实M.U成员证明**提升到Stage19/20同一Tube.metric及own carrier；数据仍为实际a:C∞、∀t a(t)>0、Q/L每分量C∞。这些模型函数正则数据是透明输入，**没有额外输入图的正则性、compactness或embedding假设**。

实际graphHemisphere是同carrier中q·xⱼ>0的开集合。新图全局连续，实际freeProjection∘val连续；与限制图复合正是参数域Subtype.val，故实际IsEmbedding由IsEmbedding.of_comp证明。真实半球逆给精确同carrier像等式

**`sphereGraph '' D = Tube.unitSlice ∩ graphHemisphere`**。

用图的真实C²、actualDf单射和actualradialU(Df)=0消费第1节接口，证明同一新S.toC2的C2SpacelikeHypersurfaceAt。然后真正构造 `C2EmbeddedCarrierChart`：参数域/开性/base成员、实际ambient半球/开性/点成员、真实embedding与精确image逐字段都由证明供给。

对每个actual x∈unitSlice，R(x)=1保证某坐标xⱼ≠0；在该点实际选q=±1使q·xⱼ>0，再用实际半球逆得到base参数与σ(u₀)=x。以上实际图覆盖**整个**同一紧切片，特别包括此前W=0的整条S¹，无遗漏点或不相连独立witness。

因此实际构造公共

- **`Tube.embeddedUnitSlice`**：同一新S.toC2的C2EmbeddedCompactSpacelikeHypersurface；其carrier定义上等于已证nonempty/compact/closed的Tube.unitSlice。
- **`Tube.spacetime_compactEmbeddedHypersurface`**：该结构实际Nonempty。
- **`Tube.spacetime_HPInitial`**：同一新S.toC2的C2HP1970Initial第三支。

最终这三个声明的全部外部数据只有模型a/Q/L及上述明确C∞/a正证明。q、j、参数域成员、图正则性、切向量正性、embedding/精确像和compactness都实际证明或构造；不是外供结论字段。没有新增Cauchy面、非紧性、全局双曲性或全局causal-core假设。

## 5. 实际消费者与明确的C² chronology边界

仅import SingularityLab的root消费者实际检查全u半径下界、D内R1/半球、局部C∞、actualDf单射、CT真germ/actual正交、同carrier embedding/精确像、C²类空图/Nonempty embedded chart、实际结构carrier身份、Nonempty紧嵌入结构及实际HP初始第三支。

另一个消费者实际将 **这个新D对象**交给既有 `D.contradiction_of_HP`，只保留其显式原始 **hchr:C2IsChronological、hconj:C2AllCausalGeodesicsConjugate** 输入，核查与已验全球因果分支可组合；没有传外部global-core字段。

**这个有条件消费者不是新曲率N到不完备的最终定理。** Stage20证明的是smooth S.IsChronological（其冻结finitePW curve类）。HP的S.toC2.C2Chron=ChronIn univ使用另一实际C²曲线接口；本阶段没有现成Chron/toC2桥，**不能用rfl或同底层carrier冒充已证C² chronology**。需独立证明actual C² ChronIn上的时钟严格序或完整曲线类别桥，再消去hchr；hconj也必须在G3从实际N/完整性反证导出。当前最终hypotheses不以此为已闭。

## 6. Lean命令、真实退出码及公理

root经唯一互斥 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行验证。最终三run FINISHED、八字段STEP_MANIFEST真实rc0、外部integrity PASS，931项source pre/post/current一致，统一manifest SHA **`27529dc5d00be2dd13938a0490c9da8e7ae0da827f0f4c49efe8009049e76e0b`**。

| 最终run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage21_root_r1 | lake build SingularityLab | rc0，9381jobs，integrity PASS |
| tidal_stage21_consumer_r1 | lake env lean -DautoImplicit=false audit/EmbeddedTubeSliceCheck.lean | rc0，1041实际types/axioms、103 examples，integrity PASS |
| tidal_stage21_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/EmbeddedTubeSliceCheck.lean | rc0，676 files、0 findings，integrity PASS |

公理并集恰为 `{propext,Classical.choice,Quot.sound}`。5个新模块全部真实入根；新14个消费者加89个旧回归，属性前缀theorem/E3 abbrev都纳入公开清单。没有sorry/admit/新axiom或未导入文件伪造闭合。这是scope回执，仍非新goal最终隔离干净/fresh全依赖V。

增量PASS：tidal_tube_hypersurface_read_r1(9013jobs)、tidal_sphere_raw_differential_r2(8890，真实RawGraph/Calculus/Differential依赖路径)、tidal_tube_embedded_slice_r1(9017，真实完整嵌入对象)。历史失败原样保留：calculus_r1的0 CLM实数类型及domRestrict匹配；raw_calculus_r1的Fin dependent motive/ContDiffAtforall motive；raw_differential_r1部分应用rawGraph的simp不展开。实际明确类型/P参数及unfold后新tag通过；**失败组合run的单个Built不冒作总PASS**。原NOT COMPILED txt与历史报告不回写。

## 7. 剩余证明链

本阶段闭合了参数化Tube全域时空的实际紧嵌入超曲面几何入口；未闭合固定G2实例。下一步优先C² ChronIn clock/chronology桥，以及同Tube S完整timelike测试族；最终Good/gates限制域的timelike非空还要独立high-speed angular族，不能把全域comoving线自动搬入。

固定最终Q/L的正则/allaxis allcausal Ric<0、Good开性/同分量/gates、ALL complete TL/null曲率N、最终同S双族非空、同指定null负L1+已证负矩阵/¬NewFixed及固定G2 witness仍OPEN。G1 quotient/任意parallelframe/affine±、G3 N冻结/旧条件蕴含/TL及三原量词分支到primaryCore/实际有限端点、新最终isolated clean/full-fresh V仍OPEN。Borde原文全文UNKNOWN/PRIMARY_ACCESS_OPEN不变；不主张新Penrose/SCC/WCCC闭合。新goal ACTIVE，原ABV验收保持。

最终独立复核 **SUPPORTED**：`logs/tidal_g2_stage21_independent_review_20261125.md` SHA `25ca5ba6143b86a6686fc3d9215a1d5a5098692caaefcab97e542a3fa72fb90a`，snapshot `64df9f7a70de958833fbf2baac79ed5973357eb1ccb547d239d46efedbb0bfa1`，readback `e85c11a4e706ee63ab079ce5f9ef175f8e6e5a2c811cb68de22ba948feaff8b7`。逐条实际类型/公理和931源码/103消费者/最终3run已独立核对；snapshot按约定不等root报告，报告实际SHA由阶段receipt另绑，不回写独立历史。
