# Stage41：实际归一化初态、裸测地线模型与门交点映射

2026-11-25 +08，testedHEAD `f672ab70811d9f32f73561444caa7c205575b662`，singularity-lab。**三新模块数学/根/真实类型与公理/消费者/扫描PASS，独立FINAL另登记。总goal ACTIVE；原ABV COMPLETE/G1mathcovered待combinedV/Stage38 N FROZEN与conditional五支总链保持。G2 ALLN/严格实例/smoothH direct bridge、新finalV OPEN。**

新增982行96public，累计170模块18943行1945已登记声明、276 only-root examples；三源直接根导入。

| 模块 | 行 | 实际SHA256 |
|---|---:|---|
| RadialWarpGateInitialO4Endpoints | 253 | `0e95e17b2d2cb3acf3fab8a115e21db2969512d8e233d0a8008ff890319dab3f` |
| RadialWarpGateRigidity | 305 | `da4960fc966e4ddfb39a62bb417e49071e2740177ad45cacd3e6a1f1c3126f73` |
| RadialWarpGateInitialExtension | 424 | `2dc160303ec0784d1779d7bdb391aa9792ad6350841d5b3f9b94cbf85b0cbcb8` |

## 新定义、定理与真实假设

`RadialWarpGateInitialO4Endpoints`（33public）定义实际连续线性等价 O:E4≃L[ℝ]E4 保持坐标内积 edot 的 `EdotOrthogonal`，**未称其保持E4的Pi/sup范数**。从实际公式证明radiusSquare/cosmicTime/radialU/angularQ/g/Gam相容，再用真实Γ_eq证明实际连接协变，直接用实际两阶导数与连接方程运输裸metric的完整affine geodesic。hO是实际正交性假设，不是“结论相容”字段；裸warp的∞正则和1≤a≤√2均按相关定理明示。

实际timelike/null圈线在真实inverse-clock参数上的点由具体坐标算出。实际角积分统一速度v∈[0,1]，核为1/[a sqrt(v²+(1−v²)a²)]；预先构造sinc公式在v=0也无除零。v<1由真实p=v/sqrt(1−v²)类时线得到，v=1由实际完整null线独立证明，非p=∞假设。公开compact初态集K={(x,w):radiusSquare x=1, edot x w=0, radiusSquare w≤1}，由实际坐标范数界证明其compact；实际扰动Q/L在whole inner collar消失，actual Γ相等来自先有的ambient metric germ，非点值相等后直接求导。

`RadialWarpGateRigidity`（33public）由实际有限parametric积分证明端点映射Φ在E4×E4全域连续（clamp只作全域连续延拓，在K保持真实公式），从warp偶性和真实signed interval integral证明负时间公式。v<1时实际angular density严格小于null angular density，有限intervalIntegrable由连续性取得；积分严格性给0≤D(v)<D(1)≤h=1/32<π/4。实际edot(y+,y−)=cos(2D(v))和cos单调区间，先推出参考pair纤维的v=1，再由实际线性加减及非零sin/cos推出x=e0,w=e1。

**只证明canonical参考纤维singleton，没有宣称Φ在全K上单射。** `small_caps_force_initial_neighborhood` 对每个ambient-open且含canonical的W，由compact Φ''(K\W)闭且避开参考pair，实际产生ε>0；当真实两坐标端点分别落在两个ε球中时推出state∈W。W的开性/包含canonical是这条纯拓扑接口的明确假设；后续须从真实负sixM构造该W，不能直接假定欲证N。

`RadialWarpGateInitialExtension`（30public，6private helpers）先用真实EuclideanSpace L2 inner和原edot的字典，在Fin4的指定0/1索引扩充orthonormal pair，再通过真实EuclideanSpace.equiv运输为既有Pi topology上的连续线性等价O。没有在E4既有Pi norm上安装不相容inner-product instance。v=0时先证明w=0，仅扩充unit x；v>0才归一化w/v。最终对每个z∈K实际构造满足Oe0=x、v Oe1=w的O，非open witness或选择了但未验证的正交矩阵。

正affine尺度c=sqrt(1−v²)/sqrt2及真实p给裸TL模型 γhat(s)=O γp(cs)，实际初值为(x+w)/sqrt2；v=1用真实null模型。实际完整裸geodesicity、原速度未来因果且非零、真实cosmic±h端点与Φ一致全部输出。初始实际metric square=(radiusSquare w−1)/2，类时情形为**−c²**，未冒充unit−1。metric compatibility将真实square传到整条裸线，实际radialU>0及g(T,v)=−radialU给原未来性。

本阶段 `exists_normalized_bare_causal_model` 构造的是**裸collarMetric模型**。未声称已将任意受扰/Restricted实际complete线识别为该模型；这一义务需要下一阶段actual inner-collar preimage、cosmic crossing、实际geodesic uniqueness和same raw curve/vel字典，不能由本页直接推出ALL N。

## 实际类型、根与消费者

完整公开type/全部参数/axiom/source/root/log在 `logs/tidal_stage41_public_declarations_20261125.json`，SHA `173ec21e34bb5bd1614328912181fc844e2200812bc6e27eb4cc5613474381f3`。1945条全部来自本次真实Lean输出，公理仅propext/Classical.choice/Quot.sound或子集。旧1849条完整type/axiom及167旧source SHA精确保持；旧only-root audit整个前缀保留。

9新only-root examples逐项消费实际O4 clock/geodesic covariance、compactK、连续Φ、canonical纤维唯一、compactcapsforcing、真实orthogonal延拓、实际完整未来因果模型和真实端点输出、normalizedTL norm−c²。不是仅#check未消费的新定理；其余96条实际type/axiom也完整输出。

## 命令与真实回执

| run | 命令 | 真实rc |
|---|---|---:|
| tidal_stage41_root_r1 | lake build SingularityLab | 0 |
| tidal_stage41_consumer_r1 | lake env lean -DautoImplicit=false audit/GateInitialModelsCheck.lean | 0 |
| tidal_stage41_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/GateInitialModelsCheck.lean | 0 |

三run均实际FINISHED/8字段真rc0/external integrity PASS；1035项统一pre/post manifest `3e034bd4473bcccd6ff597d133ad74deb8b463a51a086759aff7a5efca2335e9`。root9465jobs，扫描760production/audit files、0findings。增量 `tidal_gate_initial_r9` 真rc0/integrityPASS/9215jobs/1034项。所有directMathlib imports先确认现成olean，未升级或重建Mathlib；本阶段不是新finalV的隔离clean/fullfresh回执。

r1～r8失败不可改历史保留：r1 proof-only section hO/hlower需include，qualified theorem body与实际同名函数遮蔽需全限定，sinc直接实数消约；r2 doccomment/include次序和CL equiv coercion；r3 O4 Built，Rigidity真实function-neg连续性/const参数、integral_symm方向、≤stateSpeed词法、let展开与显式continuous composition；r4/r5/r6剩连续常数类型与冗余dsimp no progress；r7 Rigidity Built，Extension真实L2 norm由inner self派生、Subtype索引判定、basis refl化简、same metricdef/CLM coercion、scalar1和显式bilinear展开；r8仅norm1和coercion收尾，r9全PASS。失败时Lean生成的上游error/sorryAx污染没有被当作proved；本次完整type/axiom输出无sorryAx。未新增数学hyp、未提高heartbeat、未用axiom/sorry补洞。

## 后续义务

下一步由Stage40实际cosmic覆盖为ALL真正complete futurecausal线选择ct=0事件与正尺度，证明归一化初态属于K；在实际innerTimes上用actualΓ germ和真实geodesic uniqueness识别两交点，再以实际gated carrier定义把交点置于caps，消费本阶段compactforcing。之后仍需actual16D共同流窗与reference-axis joint/uniform original-six稳定性、真实initial二屏、原unitTL full3/null companion completion、正affineM回原线，才能证明冻结N的全部线量词并固定同一S/I实例。原smoothH桥须真实C∞ sphere graph，不能把C²升级为∞。

已seal ALLscreenwindow162/11、ALLMix139/2、strictinstance195/34以及其先驱只是NOTCOMPILED研究候选，不算已证。N冻结不改；Bordeprimary仍UNKNOWN（合法公开原文只读检索独立进行，旧robots/认证失败不绕过）。全数学闭合后才同源码提交做最终隔离cleanbuild/full-rootfresh、公理/import/传递依赖审计和实际G2端点消费者。

## 独立FINAL有界验收

SUPPORTED_BOUNDED_STAGE41_ACTUAL_NORMALIZED_BARE_MODELS_AND_CANONICAL_ENDPOINT_RIGIDITY。review `logs/tidal_g2_stage41_initial_independent_review_20261125.md` SHA `2e75f1b152b5f16c907920ef46607a6b7a7231c097e44cb5ff9f4f3e1f5215bf`；snapshot `36462af6b11536a680fc7633f9a8fdb45474987e26502706284488073e573795`；readback `7e70e143ebe3653424cbeb954ab6571fceb464332415400c7f63db8d02ce54ac`。绑定本追加前报告 `25c3f1f7d556c107f2513d2d09952bb42d63dc40295f9d27593f49ba0c4a106b`、当前1035实际源码、1945实际类型/公理、旧1849声明和167旧source exact、旧消费者整前缀及276examples。无bounded41数学block；ALLN/严格G2/smoothHbridge/newfinalV保持OPEN。
