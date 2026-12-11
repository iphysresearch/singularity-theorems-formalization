# Stage22：实际Smooth/C²曲线桥、同S完整单位类时线与HP因果消费者

2026-11-25 +08。**本有界阶段根构建、实际类型/公理消费者及源码扫描全部通过；独立最终复核另登记。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保持，不替新最终V。测试HEAD `1e469ba8d2d2a1c497468eff710d7e34260373fe`，checkpoint/post实际回读另绑定。

新4模块285行31公开声明，累计90模块9403行1072公开声明全部入根。真实类型、全部假设及逐项公理见 `logs/tidal_stage22_public_declarations_20261125.json`，SHA `29cd4e0d3ebbc8bee28f0b9ae5be09a4560a58bc260695c671b3f0bd3882f0b9`。namespace-aware新清单精确区分Geometry下的1个骨架helper与嵌套LorentzSpacetime下10个方法，不按首namespace误配名字。

| 新模块 | 行 / public | 实际源码SHA256 |
|---|---:|---|
| C2CausalSmoothBridge | 107 / 11 | `b9f72db654760b032520c2f1e85ac386b80d00e66e9b31b1db9310063dc011d1` |
| RadialWarpTubeC2Chronology | 18 / 1 | `92da17b96d9b06f9a49b9d5a0ac1493b1ee6b66fc1db2d571252b2ab47321013` |
| RadialWarpTubeTimelike | 125 / 17 | `2c48629a64abaf03c0d5fba122597b3e930dc0ec19c97fc3af723f2b19879482` |
| RadialWarpTubeHPCausalConsumer | 35 / 2 | `5304b5d5e8cb70e30a966339e1ab12c92a636b0d1ba6294bb1ab4695c7665d88` |

## 1. 两套实际有限曲线类别的构造桥

`C2CausalSmoothBridge` 的通用时空数据为实际四维Smooth LorentzSpacetime S、原C∞图册及已有Normed/FiniteDim/T2/第二可数/Fact(finrank=4)环境。point字典仅实际metric/time-field的定义展开，因此actual future向量/速度timelike与causal cone字典可用Iff.rfl。

**整条曲线类别没有用rfl。** Smooth IsPiece是lt/c1/cone结构，C² TLPiece/CCPiece是a<b及逐点嵌套And；逐项拆装保留同一σ、同一闭区间、相同两侧C¹条件与实际速度/范数/future。causal情形也保留非零速度。

PW与PWC2为两个独立inductive，公开helper对piece（同一σ和同一EqOn Icc）与trans两个constructor双向归纳。于是实际IsPWFutureTimelikeC2 iff S.IsTimelikeCurve、IsPWFutureCausalC2 iff S.IsCausalCurve，均保留原端点与每一段正长度；允许原有限拼接的corners，未添加全局C¹或平滑逼近假设。

ChronIn univ只比Smooth Chron多实际range⊆univ条件，逐存在子消去/添加该项，获得

**`S.toC2.ChronIn univ x y ↔ S.Chron x y`**、
**`S.toC2.C2Chron x y ↔ S.Chron x y`**、
**`S.toC2.C2IsChronological ↔ S.IsChronological`**。

这些是实际曲线/关系构造的字典，不是另一个时空或仅几条geodesic的比较。

## 2. 同一Tube模型的C² chronology无额外hyp

`Tube.c2_spacetime_isChronological` 实际消费该通用桥和Stage20已经从真实时钟证明的Smooth chronology，得到 **同一S.toC2.C2IsChronological**。外部数据只有a:C∞、∀t a(t)>0、Q/L每分量C∞；没有另供hchr、global hyperbolicity或global-core字段。

Stage21报告记录的C² chronology桥OPEN在本阶段真实闭合；不改写旧cutoff历史。bridge仍只针对项目已定义的相同finite piecewise-C¹曲线类别，不声称未经定义/比较的其他低正则曲线类。

## 3. 同S实际完整单位类时线与真实Ricci

`Tube.completeTimelike` 取实际raw径向线 exp(s)·ev0，先证明其整条坐标函数就是P(s,0)，再将所有s的真实R>0成员提升到同一Tube.metric own carrier。Stage19已经证明每个P(t,φ)的新旧实际0/1metricjet相等，因此该条线的实际Γ等于原径向Γ；调用真实IsGeodesic.of_firstJet和旧已验径向affine方程，新域全部像成员单独供给。

由真正构造的全R曲线证明新S.IsSpacetimeGeodesic G univ及maximal univ；**不把任意最大域D预设R**，不在properD上无条件转移最大性。实际vel=P(s,0)，actualgA(vel,vel)=−1及actualfuture配对均证明，因此同一新S的TCone与冻结P07PlusSpec.IsCompleteTimelikeLine成立，并明确证明真实完整timelike族非空。冻结predicate只要求真实timelike cone；本例的单位仿射尺度由额外公开unit定理实际证明。

同一S.toC2的实际maximal/unit字典也给出。此类时构造仅要求a正，不要求a≥1；a≥1只用于此前完整null的真实积分时钟。

真实Riemann/Ricci消费者把Stage19每轴点任意v的actualRic差用于actualV=T=P(s,0)。实际θ±(T)=1/sqrt2，真实null-dual trace公式给

**`RicA_T(s)=−3·acceleration a(P(s,0)) + [traceQ(s)+traceL(s)]/2`**。

acceleration是既有实际a''/a函数。没有Ricci/provider输入；该式是新S的actualricA，同一S.toC2 scalar也证明。它不声称尚未固定Q/L时已有Ric积分符号、全称平均或新N。

## 4. 同S两族非空与实际HP因果消费者

`Tube.spacetime_nonemptyTimelike_and_null` 另给∀t,1≤a(t)后，实际组合上述TL与既有canonical null成员，在**同一S**证明两个冻结完整测试族各自非空。不是两个独立时空或空族上的全称命题；两条指定曲线的全域与cone已实际构造。

**此处S仍是全punctured Tube模型**。最终Good/gates限制改变载体与最大域；不能把comoving TL的全域成员自动继承到那里。最终模型需另构造通过两gate的high-speed angular TL族和逐点component成员。

`Tube.spacetime_not_allCausalGeodesicsConjugate` 将本阶段真实C² chronology和Stage21真实紧嵌入unitSlice交给已验 `D.contradiction_of_HP`，只在局部反证中引入hconj，证明

**`¬ S.toC2.C2AllCausalGeodesicsConjugate`**。

该公共结论的全部外部数据仍只有a/Q/L及上述C∞/a正证明，没有外供hchr、焦点、trapped set、因果core、不完备或端点。实际旧HP紧超曲面分支被调用，几何入口有真实消费者。

这是真实定性因果障碍，**不是新曲率N的最终有限端点定理**。尚需固定模型H/N、由N及完整性反证导出全部所需conjugacy，才提取实际最大G/D的有限未取到端点；不能把¬allConj说成已经输出incomplete G。

## 5. Lean命令、真实退出码、根与公理

root经唯一互斥 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行验证。最终三run FINISHED、八字段STEP_MANIFEST真实rc0、外部integrity PASS，936项source pre/post/current一致，统一manifest SHA **`8c49be1150600b707ca09b13efac4b87ae0e92914eb6c8c7211b862f97af2c77`**。

| 最终run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage22_root_r1 | lake build SingularityLab | rc0，9385jobs，integrity PASS |
| tidal_stage22_consumer_r1 | lake env lean -DautoImplicit=false audit/TubeC2ChronologyTimelikeCheck.lean | rc0，1072实际types/axioms、116 examples，integrity PASS |
| tidal_stage22_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/TubeC2ChronologyTimelikeCheck.lean | rc0，680 files、0 findings，integrity PASS |

只import SingularityLab的audit保留103旧examples，新增13个：泛型两类PW桥/ChronInuniv/Chronological iff、actualTube C²chrono、新同S真实maxTL/冻结TL/unit/C²max/actualRic、同S两族非空及实际HP因果消费（不再另供hchr）。1072公开声明公理并集恰为 `{propext,Classical.choice,Quot.sound}`；4新模块全部真实入生产根。

增量PASS：tidal_tube_timelike_c2chronology_r1(8975jobs，实际同时检查TL/GenericBridge/具体C²chrono)、tidal_tube_hp_causal_consumer_r1(9156)。失败历史 **tidal_tube_timelike_r1** 原样保留：future proof的rewrite没有展开metric.g，改直接消费实际metric_time_timelike后，以新tag验证；不是数学条件失败。没有提高heartbeats、sorry/admit/new axiom。历史NOT COMPILED草稿仍原样，不用新回执改旧报告。

scope回执不是新goal的isolated clean/full-fresh最终V，原ABV最终验收不替新V。

## 6. 下一步与精确开放链

现已有参数化全域S的actualmetric/connected/timeorientation/实际紧嵌入入口/实际C²chrono/真实两族非空/实际null及TL Ricci与矩阵消费者。固定最终控制Q/L的真实C∞、actual axis allcausal Ric<0、同指定null负L1与已证明负6矩阵仍待闭；再实际Good开性/component/gates、限制域同carrier紧嵌入与C²chrono/完整双族、ALL complete TL/null的N量词、全部最大因果generic和¬NewFixed。这些都不能由目前参数化S或几条指定线替代。

G1 quotient/任意parallelframe/affine±、G3 N冻结/旧条件蕴含/TL及三原量词入口到primaryCore/实际有限端点、新最终isolated clean/full-fresh V仍OPEN；Borde原文全文UNKNOWN/PRIMARY_ACCESS_OPEN不变。原A∧B∧V保持验收，new goal ACTIVE。

最终独立复核 **SUPPORTED**：`logs/tidal_g2_stage22_independent_review_20261125.md` SHA `f4651f827df0c11ba9eaf653813229ba2992f62a2dad91d559e26667e8c1a3db`，snapshot `e6f1dcd42f6cd2899c06019c3435852f2cdecaeeab27ba78e62ebd8b077edb19`，readback `0b821e51f76de373abbe2fd1cc362736caaeb0f4bafadb61945bccf90c1909cb`。完整936源码/1072实际type与axiom/116消费者/最终3run已独立核对；snapshot按约不等root报告，报告SHA由阶段receipt另绑，不回写独立历史。
