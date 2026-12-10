# Stage27：实际非零Ricci到原HP一般性及真实开放子域时空

2026-11-25 +08。**本有界阶段数学子块、生产根、实际类型/公理消费者与源码扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE。原A∧B∧V验收保持。** 测试HEAD `59ade7fc0252f3cf3150c1aef5ef6666bb3b76df`；checkpoint/post另绑定。

新3模块174行19公开声明，累计112模块11086行1268公开声明，实际入生产根。只import SingularityLab的audit/ControlledRicciGenericCheck.lean含158个actualexamples，最终实际类型/公理清单与三回执见第6节。

| 新模块 | 行/public | 实际SHA256 |
|---|---:|---|
| C2RicciNonzeroGeneric | 68/5 | `5808ff46631fdbc5dcf4b663c1d25c4298d61d7dd1c783f5aeadfb4b6cc543f4` |
| C2RicciGenericCurves | 36/3 | `a0e28fa24712df2482a7aa96dbaea831fe302d826833fae29e79c988732db822` |
| RadialWarpControlledRestriction | 70/11 | `03610501d914928e29461d2d63de1b83f029cb60ddf688540e8456bf2dcb5770` |

## 1. 实际Ricci非零强迫原HP泛性

`C2RicciNonzeroGeneric`在实际C² LorentzMetric及其真实Riemann/Ricci上工作。非null方向取实际genTensor(T,a,b,T)，真实ρ(T,·)=ρ(·,T)=0使其等于g(T,T)²ρ(a,b)。若nongeneric，则所有tensor evaluation为零，gTT≠0给全部ρ=0；真实Lorentz非退化性给riemOp(x,T,T)=0，实际trace Ric(T,T)=0，与输入Ric非零矛盾。此分支不引入额外unit scale、frame、因果或维数4假设。

null分支在真实四维Lorentz形式上从T≠0与gTT=0构造真实companion l和两方向正交screen。若nongeneric，则screen全部ρ项为零；实际C² ricci_null trace为零，与Ric非零矛盾。合并得到四维、点在真实domain、T≠0及**actualRic(T,T)≠0⇒IsGenericVecC2**。这也覆盖非因果非null向量；后续只在实际causal处消费。

`hpIsGenericVecAntisym_of_ricci_ne_zero`真实调用原HP归一化独立两次antisym张量与SG31 genericity的已验等价，保留原文张量convention。negative-region消费者由实际定义中的causal负Ric给非零，不供genericity字段。


## 2. 保留每一真实最大G/D的全称曲线层

`C2RicciGenericCurves`给定明确actual curvature条件：∀x,v，原C2ConeAt(x,v)⇒actual Ric(x)(v,v)≠0，或更强严格负版本。该hyp是逐点真实张量不等式，不是泛性/共轭/端点/global-core结论。

证明逐条引入**所有实际最大因果G及其原最大域D**，从实际IsSpacetimeGeodesic的D.Nonempty取t∈D，原C2ConeAt提供真实非零未来causal速度，应用上述actual pointwise HP antisym定理。这得到完整原**C2HPCausalGenericAntisym**量词，并经已验同S/同D字典得到冻结C2CausalGeneric。

没有使用完备性、D=R、指定样例线或空域。事实上只用maximality数据中的真实geodesic及其非空域；条件覆盖任意properD；点上结论不要求future，而全称曲线消费者严格保留原定义的future条件，尚不声称新的时间反射定理。


## 3. 实际Good开放子域工厂与具体中间时空

`ControlledTube.restrictedMetric(V,hV,hVG)`使用已验restrictDomain构造，实际g/Γ/Riem/Ric与固定prototype一致，domain确为V。数据为真实IsOpen V与V⊆actualgood；timeVector连续性与timelike性从真实母度规限制证明。没有另供regularity或Lorentz signature字段。

OpenMetric的真实chart factory需要Nonempty carrier。`restrictedCarrier_nonempty`把显式V.Nonempty提升为该实际carrier非空；`restrictedSpacetime`在返回类型之前明确带**[Nonempty actualCarrier]**，以构造正确chart/time-field，而非把nonempty埋在返回body里。任意V的此项是公开control输入，全部真实类型见清单。

`restrictedSpacetime_c2_hpCausalGenericAntisym`对任何这样的实际S，使用x∈V⊂good及restrictDomain实际tensor相等，证明该S每个C2ConeAt上的真实Ric<0，进而消费全称曲线一般性criterion。这里所有原G/D量词由定理得出，**没有输入hgen字段**。

具体V=good时，真实isOpen_good、subset_rfl、good_nonempty（实际轴点）全部消去控制输入；实际instance negativeRegionCarrierNonempty与**negativeRegionSpacetime**确实构造一个非空C∞时间定向中间时空，并公开证明其原ALL最大G/D HP antisym generic与C2CausalGeneric。

**这是改变carrier后的中间时空，不是最终gated G2实例。** 连通分量、chronology、wholeΣ0的新carrier真实嵌入图、旧complete TL/NL全像/actualcurve及same-line L1/负矩阵/共轭消费者都要单独证明；不能把prototype上已证性质自动继承。本阶段没有宣称这些事实、N、incompleteness或端点。


## 4. 假设状态与准确剩余义务

| 接口 | 状态 |
|---|---|
| 实际C² curvature/nondegeneracy | 来自实际metric；无额外provider |
| 四维、T非零、点在domain及Ric非零 | 通用point定理明确输入；Good真实causal处已由定义及计算提供 |
| 任意V的open/subsetGood/Nonempty | 公开control输入，具数学定义与实际构造消费者 |
| 具体V=good这些控制 | 真实isOpen/good_nonempty等定理已证明，无外参数 |
| 同新S ALLmaxG/D generic | 已证明，properD/原cone量词保持 |
| 新S连通/完整测试族/紧嵌入/同线negativeM继承 | 尚未由本阶段证明；须实际载体与全函数/同I桥 |
| 最终gates/component的全部H/N及G2实例 | OPEN |

下一步G1实际kperp/span(k)草稿210行仍NOTCOMPILED，独立于本阶段回执；需quotient/metric/Riem下降、任意平行frame/实际D的affine/reflection全链。G2需实际Good/gates/component、fullΣ0/参考null/高速TL真实全像与测试族、ALLcomplete causal门控/初值紧性/实际geodesic与parallel ODE连续传递，才完成全部N。G3新N冻结/NewFixed⇒N、实际TL矩阵criterion/原三支/时间对偶/有限未取到最大仿射端点与文献/finalV仍OPEN。


## 5. 增量命令、真实失败与历史标签校正

tidal_ricci_nonzero_generic_r1：lake build C2RicciNonzeroGeneric，真实rc0/integrityPASS，8896jobs/960项；72行root NOTCOMPILED稿剥header后68行生产无需修正即通过。

tidal_ricci_generic_restriction_r2：lake build C2RicciGenericCurves ControlledRestriction，真实rc0/integrityPASS，9186jobs/962项。r1真实rc1仅工厂返回类型合成ChartedSpace前尚无Nonempty carrier；body内letI来得太晚。修为公开[Nonempty actualCarrier]及显式V.Nonempty桥，并对good给真实instance；没有增加generic/conclusion hyp。不提升heartbeat，失败旧目录保留。

阶段26 report§7 literal标签曾漏SAME，现按实际独立report纠正为SUPPORTED_BOUNDED_STAGE26_FIXED_MATRIX_AND_ACTUAL_SAME_NULL_CONJUGACY。更正元数据logs/tidal_stage26_review_label_correction_20261125.json SHA88777f5425e718f2a545d20a4ff2528cf025d41993b8645512c9b5044282abb1；当前更正后报告e7602e481080b4f512120130835b97620d43203d8899f0738accd9e240a8b8f4。阶段26历史checkpoint/receipt原report SHA a71887d0不改，959源码与Lean回执完全不变；不以更正后的文档冒充原字节。

最终三run/实际类型/公理/独立review另追加。\n

## 6. 最终实际阶段回执

三run全部FINISHED、八字段真实rc0、外部integrityPASS；963项source pre/post/current逐字节一致，统一manifest SHA `d54ad556ec6c422ec1cb2fd49354d3dd9bb1aced6e01127d2ef8d94bbdcc1925`。

| run | 实际命令 | 实际结果 |
|---|---|---|
| tidal_stage27_root_r1 | lake build SingularityLab | rc0，9407jobs |
| tidal_stage27_consumer_r1 | lake env lean -DautoImplicit=false audit/ControlledRicciGenericCheck.lean | rc0，1268actualtypes/逐项允许公理，158examples |
| tidal_stage27_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/ControlledRicciGenericCheck.lean | rc0，702生产/audit文件，0findings |

完整实际类型/全部假设和逐声明公理 `logs/tidal_stage27_public_declarations_20261125.json` SHA `85bd8f488f0e0840c7f29d17c85ec9b7b9210e473482442a44e4b3916243767a`。1268项全部只使用允许propext/Classical.choice/Quot.sound或子集；3新源真实入生产根，新增8个examples消费真实point/HPantisym/region泛性、actualNonempty/V到actualfactory，以及直接保留G/D的原全称量词，非仅#check。

这是有界阶段V；连接最终gated载体的全部H/N、G1/G2/G3与新最终isolated clean/fullfresh V仍OPEN。独立review与checkpoint/post实际HEAD另绑定，不借旧ABV验证。

## 7. 独立最终有界复核

SUPPORTED_BOUNDED_STAGE27_ACTUAL_RICCI_GENERICITY_AND_OPEN_RESTRICTION，无阻断。实际review `logs/tidal_g2_stage27_independent_review_20261125.md` SHA `49563462e37dc6614d14b6f4a8c7ffb094b4ea96c5d0a38793465a4b77ffa5a7`；snapshot SHA `6b14d995ece97c561334fe5ff6701942eeaa9f908e2f93088954159e51ca6dea`；readback SHA `c35632b7748ae24998be49f335141f5ed2e21c6217856a5ac44813d29c24f19d`。snapshot绑定本节追加前报告8b2605c14f45af00c0788d23b94cad1f76a94fcc6f3042d104c01008822041a6及实际三源/根/audit/1268清单/963三run；仅追加复核记录，不改历史snapshot。G1 quotient未来txt明确NOTCOMPILED排除。
