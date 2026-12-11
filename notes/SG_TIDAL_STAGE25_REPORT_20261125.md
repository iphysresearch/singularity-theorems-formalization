# Stage25：同一实际完整null线的负L1 Ricci与严格负因果Ricci区域开放

2026-11-25 +08。**本有界阶段数学子块、根构建、实际类型/公理消费者与源码扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE。原A∧B∧V验收保持。** 测试HEAD `0d2c2b81c570739711524a104d3003dda1a96cab`；checkpoint/post另绑定。

新增4模块328行35公开声明，累计105模块10602行1217公开声明，全部已入生产根。实际消费者audit/ControlledNullL1GoodCheck.lean仅import SingularityLab，143个example，最终实际类型/公理清单与回执见第6节。

| 新模块 | 行/public | 实际SHA256 |
|---|---:|---|
| RadialWarpControlTargetL1 | 63/7 | `5154c36a97d09184e5b56a050bc4bdaf4f889eaf40cc614924331ad79d81f0c2` |
| NegativeCausalRicciOpen | 102/7 | `56dd46b6cd5516e42e095d1764ef68c9639db81d46e9c479342d167d70ebf6b1` |
| RadialWarpControlledNullL1 | 126/14 | `f27eccc4364122f5b3877b68eb671b8d4047439b14dd0edfcdec372935a911ea` |
| RadialWarpControlledGood | 37/7 | `672100f36defa8643ad0a038ea1007ddc6e4fe4776d48e3705a97f162ad3a18b` |

## 1. 固定profile的L1层

`ControlTargetL1`实际证明r0(s)≤(1/100)(1+s²)⁻¹，用标准已验Cauchy可积函数支配及r0真实连续性推出r0∈L1。平移有限pulse trace用真实平移homeomorphism保持compact support，得到targetK的trace连续/L1；已证trace严格负，用积分正性定理实际推出target trace总积分负。

这7条是具体函数分析，不是实际时空曲率。下一层明确消费实际Tube Ricci恒等式后才得到真实Ricci结论。


## 2. 同一真实时空、同一完整非零null线

`ControlledTube.nullLine`实际别名于同一固定prototype metric own carrier内已经构造的canonical完整类光线。`nullLine_test`与`nullLine_isMaximal`公开确认实际affine/geodesic/future/nonzero/null及该构造线的真实univ最大域；没有把任意最大域D设为R。固定warpLower只来自实际collarWarp_bounds。

定义真实cosmic误差e(t)=(1−ζ(t))(2C(t)−traceTarget(Φ(t)))，从实际C=c/(2a²)、已证profile正则和真实clock连续性得e连续。ζ在t²≥9/256为1，直接在紧区间[-1,1]外证明e=0，得真实HasCompactSupport。

`nullLine_ricA_eq`在同一条线、同一固定affine尺度上，实际调用Tube.completeNull_ricA和controlledMetric_ricci_null，使用真实homeo Φ(τ(s))=s，证明

**actual RicA_nullLine(s)=traceTarget(s)+e(τ(s))。**

不是把Ricci作为输入字段；e也不是任意外部函数。真实inverse clock为homeomorphism，e∘τ仍compact support且连续，故可积；加上target trace的L1得到同一actualRicA∈L1。无需逆时钟C∞、任何其他线L1或未定义正则性。

`nullLine_ricA_neg`使用这条实际曲线已证非零速度/null norm及Stage24同blended actual轴上所有非零causal负Ricci，得到每个s的真实RicA<0。实际RicA连续且L1，使用integral_pos_of_integrable_nonneg_nonzero于−RicA，公开推出**同线全R积分<0**。

`not_NewFixed`若同一S满足冻结NewFixed，则将真实nullLine_test送入其全称null half-line条件。只对该实际线的L1调用twoSidedHalfPlateauAverage_iff，在起点0得到past/future积分均≥0；用实际total=past+future与已证负总积分矛盾。因此**¬P07PlusSpec.NewFixed(ControlledTube.spacetime)**，没有ALL-lines L1假设，也没有借plane-wave或另一个S。

这仍是固定prototype上的单线分离。尚未证明同S的全部H/N，所以不能作为G2严格性见证或产生新有限端点；未来Good/gates改变carrier时需重新证明同线全像及全部消费者兼容。


## 3. 一般C²严格负causal Ricci区域确实开放

`LorentzMetricC2.strictNegativeCausalRicciRegion`为真实M.U内所有非零causal v满足actualRic(v,v)<0的点集。实际双线性给g(cv,cv)=c²g(v,v)，Ric缩放使用既有真实张量定理。对任意非零v取c=norm(v)⁻¹>0，显式证明单位norm及causal/Ric二次缩放，得到全非零向量量词与norm1球面量词等价；不另选未定义范数。

实际g的joint continuity从M.contDiffAt_g和两次clm_apply得到；实际Ric joint continuity从已验C2Curvature.continuousOn_ricci在真实开域U×E×E取ContinuousAt，再复合(x,v)↦(x,v,v)。不是另供jointcontinuity字段。

在每个单位v上使用开析取0<g(x,v,v)或Ric(x,v,v)<0，避免把变化中的causal cone当固定集合。有限维norm球面实际紧，用IsCompact.eventually_forall_of_forall_eventually将这些邻域统一成x附近的全部unit方向条件，再归一化还原全部非零v，得到实际region开放。无需Nonempty球面/非零维假设；smooth版本经真实toC2_U/g/ricci桥应用。

`ControlledGood.good`是固定实际metric的该region。实际isOpen_good由上述一般定理消费，非空/全axis成员由Stage24实际负性证明；整个unitSliceCoords⊆good由同一实际carrier提升及Stage24全Σ0负性证明，包含W0圆；真实canonical null坐标全像属于good。未定义最终gates/component或自动继承完整族至新carrier。


## 4. 明确剩余义务

- 固定[9,L+11]同一六维预定试探空间负证书及实际同null共轭点消费者。−r0Id会增加index，需显式r0尾界、trial范数界、实际区间平移与负margin，不能仅用trace或Loewner比较。
- 实际Good/gates/component metric与wholeΣ0/指定null/高速timelike全像；ALL complete causal crossing/gate定位、有限矩阵连续传递，ALL最大因果一般性及同S全部H/N。Good定义本身不能替这些全局证明。
- G1实际quotient/任意平行标架/真实D上仿射与反射；新N冻结与NewFixed⇒N、真实TL矩阵判据、G3原三几何入口/边界项/锥顶量词/时间对偶/有限未取到最大仿射端点。
- 文献量词与具体失败谓词比较、新最终同提交isolated clean/fullfresh V；原ABV回执不替新V。当前无物理Einstein方程/SCC/WCCC结论。


## 5. 增量命令及真实失败历史

`tidal_control_l1_good_open_r1`：lake build ControlTargetL1 NegativeCausalRicciOpen，真实rc0/integrityPASS，8902jobs/951项。此前target_l1_r1真实rc1为function-add尚未显式change导致rw失配，以及local integrable measure未注volume；修实际类型，旧run不动。Good原108行notes剥header后102行生产源码无需修正即PASS。

`tidal_controlled_good_null_l1_r2`：lake build ControlledGood ControlledNullL1，真实rc0/integrityPASS，9183jobs/953项。r1真实rc1仅Integrable的convert触发两个等价ENorm结构实例比较；改为已证函数逐点相等的Integrable.congr，不改数学hyp/公式。r1中Good单项Built不冒组合PASS。

最终阶段根/类型/扫描及独立review另追加。\n

## 6. 最终实际阶段回执

最终三run全部FINISHED、八字段真实rc0、外部integrityPASS；954项source pre/post/current逐字节一致，统一manifest SHA `8571279d433acb922ceb152dce95805115eb3291f55b45b22338b5841310e33b`。

| run | 实际命令 | 实际结果 |
|---|---|---|
| tidal_stage25_root_r1 | lake build SingularityLab | rc0，9400jobs |
| tidal_stage25_consumer_r1 | lake env lean -DautoImplicit=false audit/ControlledNullL1GoodCheck.lean | rc0，1217actualtypes/允许公理逐项，143examples |
| tidal_stage25_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/ControlledNullL1GoodCheck.lean | rc0，695生产/audit文件，0findings |

实际完整类型/全部假设与逐声明公理 `logs/tidal_stage25_public_declarations_20261125.json` SHA `a264d199eb07c3c81aeac0807614d3d2a725f29d9511697cee1507a27d7af335`。1217项均只使用允许propext/Classical.choice/Quot.sound或子集。4新源实际入根；新增10个examples真实调用sameS完整null/maximal/L1/Ric负/负全积分/¬NewFixed与真实Good开放/全Σ0/axis/非空消费者。

这是有界阶段V。ALL H/N、G1/G2/G3仍未闭合，新最终isolated/fullfresh V继续OPEN；独立review及checkpoint/post实际HEAD另绑定，不借旧ABV回执。

## 7. 独立最终有界复核

SUPPORTED_BOUNDED_STAGE25_SAME_NULL_L1_AND_GOOD_OPENNESS，无阻断。实际review `logs/tidal_g2_stage25_independent_review_20261125.md` SHA `53b67f480068000a8a622df63dbf1e239e2741dc2e912fc8488d2955bbefc444`；snapshot SHA `f07617892b269b6bb2630e89c07aa0f300510b607e9bac34e4030552f925200b`；readback SHA `53e54a57e79c878ce656a0c010863a0440e0a2afe69b7d87232a0975fc9aca10`。snapshot绑定本节追加前报告d4011688a9e9314926d3e6194929d90a89818b5283d336c0b5e809481315445e及实际四源/根/audit/1217清单/954三run；本节仅追加复核记录，不改历史snapshot。negativeM未来partial稿明确NOTCOMPILED、排除。
