# Stage39：同一实际连通门域、紧 S³ 与两类完整测试族

2026-11-25 +08，测试HEAD `730ec1ed2836ef6fa9f1bdb87c06bc18ba3ef790`，branch singularity-lab。**三新模块数学/根/实际type与axiom消费者/扫描PASS，独立FINAL另登记。原ABV COMPLETE、G1数学覆盖待combinedV与Stage38正式冻结N/conditional五支总链保持；G2 ALLN/严格全局实例、G3严格逆失败及新finalV OPEN，总goal ACTIVE。**

新增602行84public；累计164模块17398行1802已登记声明、262 only-root examples。三源直接根导入。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| RadialWarpGateComponent | 223/38 | `02a94c21a0bb47e13d368cd865f83c91c532b34cfc3c1d5ad3a784b8532d7f70` |
| RadialWarpGateGeometry | 192/31 | `2a68980b51435206a155009b09c21368d1e7233320c7fe0914dba93f5ae7ee26` |
| RadialWarpTimelikeGateHits | 187/15 | `3cd105bc7a7da0cd066812fc63532258076c2f69edea9e4ac9ae6d9242ad5dda` |

## 实际门域及同一连通分量

`RadialWarpGateComponent` 固定cosmic height h=1/32与actualcanonicalNL在cosmic ±h的真实点P±。真实clockinverse证明它们在该实际曲线上的仿射参数是Φ(±h)，没有混淆cosmic与affine时间。令Uε=Good∩({ct≠h}∪ball P+ ε)∩({ct≠−h}∪ball P− ε)，Vε为Uε内实际anchor e0的connectedComponentIn。

实际cosmicTime只在Good⊆punctured parent domain内使用其已证连续性，不宣称在removed origin全局连续。U开与局部连通E4推出V开；actualanchor证明V非空/connected及V⊆Good。整个真实radiusSquare=1的S³在U且连通并含anchor，故全在V，包括W=0圆；S³连通严格用EuclideanSpace L2 sphere经真实homeomorphism输送到E4，**未把Pi/sup norm球当S³**。同实际canonical NL wholeimage以真实ε>0门命中、actual连续性/anchor落在同V。任意实际TL曲线也先证明twoGateDistanceControl→wholeimage⊆U，再由actual连续range+anchor推出wholeimage⊆V；没把一般restriction自动当曲线生存定理。

`RadialWarpGateGeometry` 真正定义gateMetric ε、GateCarrier ε和gateSpacetime ε，前两非空实例都由同实际anchor构造，不是外部控制。exactRestricted实例只为factory正确识别实际carrier，private证明不新增数学hyp；真正ConnectedSpace由同component推出。

同一新Smooth Sε上实际构造完整嵌入S³的C² compactHyp、原primary chronology与**ALL实际最大因果线的原HP antisymgenericity**；实际restricted Γ/Riem/Ric/covD字典与已证Good每点Ric负性质填入，无外供connection/Riem。新的canonicalNL是这个Sε中的实际完整未来非零null geodesic，maxDom=univ由真实IsGeodesic univ证明；同线上actualRic可积且全积分<0、¬NewFixed/¬OldFixed、actualRiem形成的同预定sixM负方向及重新调用该新S的actualcriterion得到指定窗[9,L+11]共轭点均公开。

以上generic性是C²的原HP normalized antisympredicate，chronology是原primary smooth-curve谓词经已证字典在Sε.toC2消费。**没有新增声称已写出原P07PlusSpec.HFixed Sε的smooth封装声明**；它和smooth/C²完整桥接仍须显式交付，不能以本页概述代替真实type。目前新C²总定理用的Connected/primaryChron/HPgeneric/actualcompact初始数据均已在同S证明。

## 显式类时门控及实际两族非空

`RadialWarpTimelikeGateHits` 从实际unitTL angular密度给精确有理化：

1/A−p/(A√(A²+p²))=A/[R(R+p)]，p>0，R=√(A²+p²)。

已证1≤A≤√2给0≤差≤√2/(2p²)。两实际integrands先用连续性证明有限intervalIntegrable，再对**所有signed cosmic t**用真实interval integral差界得到 |Bp(t)−nullAngle(t)|≤|t|√2/(2p²)。真实sin/cos Lipschitz按E4 Pi/sup坐标范数给同cosmic点dist≤exp(t)|Δangle|，两个实际P±同时有共同上界C/p²，C=exp(h)h√2/2>0。

实际选择p=max1(max P sqrt(C/ε))+1，所以对每ε>0、任意P，都存在真实p>0/P使同两个门距<ε。控制随后真送给同GateGeometry的restrictedactualunitTL curve；public `exists_actualGateTimelikeLine`、`gateSpacetime_nonemptyTimelike` 和 `gateSpacetime_nonemptyBoth` 不再含未证hgate控制。每个ε>0上的TL/NL族都在**同一个实际Sε**，各有实际完整未来成员及实际maxuniv，非空不换时空。

逆参数配对定理只说对任意已给δ>0可同时选1/p∈(0,δ)和两个门控；它不假装δ已由矩阵稳定性证明，不把这些族当ALL规定线。

## 状态与假设矩阵

| 项目 | 状态 |
|---|---|
| generic ε : ℝ 的实际V开/非空/连通/wholeS³ | 定理证明，原regularity和Good包含均实际定义 |
| ε>0的wholecanonicalNL及其负L1Ric/负sixM/实际共轭/¬NewOld | 同新S的定理，无open-witness或异时空替代 |
| generic给定p的两gate control | generic接口明确保留；本轮实际任意大p存在性定理关闭其非空消费者 |
| actualTL与NL完整测试族非空 | 同Sε、每ε>0实际证明，不由空全称谓词推得 |
| 新C²总定理原H几何入口 | 同S的Connected/primaryChron/ALLmaxHPgeneric/实际compactHyp已证 |
| 原smooth HFixed direct public wrapper/完整桥接 | 尚未新增，保持精确义务；不虚称其type已验 |
| ALL规定线WholeLineMix/N、最终ε选择及严格全局实例 | OPEN；不能由本轮样例族自动推出 |
| N冻结与条件五支端点链 | Stage38已冻结/已证，源码及types未变；本轮未对Gate实例化总端点 |
| 原ABV/BounceWindow正向witness | COMPLETE保持，未用本负平均Sε替换 |
| G1/新finalV | G1mathcovered待combinedV；新isolatedclean/fullfresh尚未运行 |

## 验证、真实返回码与失败保留

| run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage39_root_r1 | lake build SingularityLab | rc0/integrityPASS，9459jobs |
| tidal_stage39_consumer_r1 | lake env lean -DautoImplicit=false audit/ConnectedGateFamiliesCheck.lean | rc0/integrityPASS，1802types/公理、262examples |
| tidal_stage39_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/ConnectedGateFamiliesCheck.lean | rc0/integrityPASS，754files/0findings |

三run均FINISHED/8字段真rc0，1027项统一pre/post manifest SHA `f228d9b272e3462252e5ecc4e4011b0a1cf56b1eba4ea8cc767e8b8d2ae45f31`。库存 `logs/tidal_stage39_public_declarations_20261125.json` SHA `2ff6af6b6e9ffe53101f1547436d708c2031536dd2fa64fa299363f596f837a6`，逐条实际完整type/全部假设/公理/source/root/log已绑定；仅propext/Classical.choice/Quot.sound或子集。旧1718条type/公理及161旧source SHA逐字未变。11新only-root examples验证Connected、C²原H三项、typed同S compact数据、sameS两非空、actualNL/max/L1/负积分、actualnegativeM/共轭、¬NewOld、任意大p、inverseδ配对及actualTL/max。

增量 gate_component_geometry_hits_r6 PASS9244jobs/1026source；此前r1两处set membership需change，r2编辑脚本误引theorem名中止未落源码却接着重复run，真实重复FAIL保留；r3 Component Built，但Geometry需exactfactory Nonempty（由真anchor证明，不加开放控制），原isDefEq timeout随此修复，无heartbeat改动；另缺open Matrix的词法已修。r4 Geometry Built但Hits的|*词法和local真Nonempty未装；r5只剩Set.uIoc notation与height乘因子非负显式；r6以实际正性定理修复后全PASS。所有FAIL回执不可改历史保留，子模块Built不冒整体PASS。新Mathlib direct imports先检查已有olean，未升级或重建Mathlib。

余链：full3 actualTL frame/主块tidal、normalizedq clocks/identity/高p负M稳定性、actualcomplete cosmic覆盖/两门初值紧控制/actualbare O4 extension和innercollar uniqueness、augmentedODE共同窗referencejoint/uniform负M开放性、actualframecompletion/正affine回unit/ALLcurve N，随后用同H/S/I的actualstrict反例消费总定理。后续cosmic/O4/rigidity/augmented草案均NOTCOMPILED，不能计为本轮成果。Bordeprimary仍UNKNOWN；全数学闭合后才同源码提交运行新最终隔离cleanbuild/full-root fresh。

## 独立FINAL有界验收

SUPPORTED_BOUNDED_STAGE39_ACTUAL_CONNECTED_GATE_AND_SAME_COMPLETE_TEST_FAMILIES，无bounded39 blocker。review SHA `42895874cd791695aad71bac21f84186f2b3c881e81fb7c50f2737670cd11d59`；snapshot `da5d9d133ac914a4be6aa6f3d728cf013c71f40b5ecaa1560906be0e41782689`；readback `7942866e94dddae6e84a32884844480f70131dadfb582b08f7395b33673bc371`。绑定追加前report cf8993c45e5bbee707b0bc4b1986804385ea1d31d24f43c1c7e63ba1a28b39c5、三run/1027当前源、1802type/axiom、旧1718/161 source exact与251旧example整前缀。只支持actual connected同S与两真实complete族，未称ALLN/strictG2/newfinalV或原smoothHFixed wrapper已闭。N frozen/原ABV COMPLETE/G1mathcovered/G3条件总链保持。
