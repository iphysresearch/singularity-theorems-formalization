# Stage35：同一实际 Good 时空的全线指标分离与完整单位类时族

2026-11-25 +08，测试 HEAD `5eadfc87d46999e90e60acec209a1bdfacc5cd98`，branch singularity-lab。**七新模块数学/生产根/实际type与axiom消费者/扫描 PASS，独立FINAL另登记。G1数学链覆盖待新combined finalV；G2/G3/新最终V OPEN，总goal ACTIVE，原A∧B∧V COMPLETE保持。**

新增1059行113public；累计148模块14825行1607public，218 only-root examples。全部新源已直接入生产根。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| RadialWarpCanonicalGlobalTidal | 115/9 | `0d56eb9cd1dd640c8a62dfff172e47f0598ccce04c8414be073510907893b2b9` |
| RadialWarpTimelikeClocks | 293/37 | `21958f6eee2ac320ba4c605b59aa8035e0b2681545689b1b49f9e1a917707cd8` |
| ShiftedPulseFixedIndex | 49/1 | `47221e58e3bab109c62af3d56f202bb78143681d0644616ded7eac32373af9b6` |
| RadialWarpCanonicalFixedIndex | 113/6 | `7cc8efae981a974462d0328b8a33419d92348bfc7487bb817ed53367b8c6e242` |
| RadialWarpTimelikeGeodesic | 172/19 | `e5ddae5381b1f599adef7dd9ba25ee53ccf5e6fbffb3ac873312753db56dfe71` |
| RadialWarpTimelikeTube | 125/12 | `4022c08e5d44acedc158f755d178e0556512b0ae162b05d032d29834a302fffa` |
| RadialWarpRestrictedTimelikeCircle | 192/29 | `b53d5d633db5ce6cec83c9ad42639aa0703685838440ce6376164959a9957156` |

## 同实际 nullLine 的全线 K 与指标

`RadialWarpCanonicalGlobalTidal` 9 public：真实 rotatingPulseA 在 t<−3 的零邻域先给A=0与A′=0，B′用已验A·angle′公式；没有单点0推出导数0。实际 ζ≠1⇒cosmic τ²<9/256⇒τ<1/2⇒实际 affine s<clock(1/2)≤1，故 s−10<−3且整个 pulse P(s)=0。这个更强界修正了旧计划s<9不够的问题。

从已验 constructed metric 的 actual controlledMetric_tidal、actual full parallel frame和actual clock求全线K的真实blend；计算 r_eff=ζr0−(1−ζ)C，得到 **K_actual=P(s−10)−r_eff Id**。ζ=1用r0>0，ζ≠1用真实P=0及actual trK=actualRicA<0推出r_eff>0。没有将K/Ric/正性作为外部字段。Good新carrier用已验actual tidal字典得到同条new nullLine上的此式。

`ShiftedPulseFixedIndex` 从whole g(u)=f(u+δ)、实际g′与真正compact-support homeomorphism，证明原pulse密度和平移密度各Integrable，再真实Lebesgue平移输送全线积分。

`RadialWarpCanonicalFixedIndex` 从actual C² geodesic/parallel frame给actualK全线continuous，f∞compact独立给actual indexIntegrand Integrable。点wise真实index(K_actual)=index(Pshift)+r_eff|f e|²，之后才用两边已证Integrable做integral_mono。所有常系数unit e:Fin2→R、所有smooth compact f均覆盖；实际covDA/Riemann的indexDensity通过本条真实fullframe的c2ScreenLift定理消费，同 prototype 和 Good newS 各自明确证明。

这是同S/同指定完整NL的新解析分离：负L1总Ric、预定负sixM/实际conj已有，现又有ALL固定unit屏幕坐标方向×ALL∞compact scalar tests的真实可积/指标非负。没有把坐标矩阵独立witness冒作实际几何。这里没有额外声称任意未给可微代表的E4沿线场；既有quotient/parallel/gauge公共定理可另组合。

## 实际单位类时族的构造

`RadialWarpTimelikeClocks` 对明确a∞、1≤a≤sqrt2和每个real p构造ν_p=a/sqrt(a²+p²)。根号正性、统一正下界1/sqrt(p²+2)、scaled_lower先证明，再用纯实积分clockHomeo API构造Ψ_p及真实inverse τ_p；证明forward/inverse/角primitive的C∞、满射及0 anchor。φ_p=(∫0^t p/[a sqrt(a²+p²)])∘τ_p。真实一二导

τ′=sqrt(a²+p²)/a，φ′=p/a²，τ″=−p²a′/a³，φ″=−2(a′/a)τ′φ′

均已核；不是把ODE或smoothness放入字段。只复用BounceWindow的纯积分-clock数学，没有引用其metric、Ricci或positive witness。p>0仅用于正angular速度；单位未来曲线允许所有real p。

`RadialWarpTimelikeGeodesic` 真正定义raw γ_p=expτ(cosφ,sinφ,0,0)、速度和加速度，并从已证clock求实际两阶HasDerivAt；用真实Γ_nullCircleVector任意radial/angular系数版本证明acceleration=−actualΓ(v,v)、bare metric的actual IsGeodesic univ、unit−1、future及0 anchor。Gam里的angularQ是角向投影，不误作edot/R。

`RadialWarpTimelikeTube` 沿同raw点用真实metric_axis_firstJet给实际metric value/fderiv相等，再调用实际geodesic first-jet迁移；真正构造parent Tube carrier上的curve、complete unit future TL test和maxuniv。原QL均为明确∞系数，Lorentz/time条件来自已验Tube metric定理，无外供geodesic/connection/completeness。具体ControlledTube任意axis point实际在Good，故所有p的whole raw-image落Good。

`RadialWarpRestrictedTimelikeCircle` 在任意Vopen⊆Good、显式whole-image hmem下，先由真实γ_p(0)/hmem0构造Nonempty，再在factory/结论类型前安装实例；subtype曲线本身不需要ChartedSpace/nonempty。whole-function坐标、actual vel/gA、actual restrictDomain geod、unit/future/test/max逐项给出。实际Good的hmem由上段定理闭合，得到**同一个negativeRegionSpacetime上∀real p的实际完整未来单位类时线**、同anchor、正p族具体p=1非空；无Nonempty/geod/future/wholeimage外控制。

新 `negativeRegionTimelikeLine_ricA_neg` 用同Good点的实际Ricci性质和实际unit速度，证明每个p、每个s的真实RicA<0。没有因此声称TL全线L1、积分极限或旧平均补偿；高p归一化到canonical null的实际负M连续性仍未证。

## 控制与同S状态

| 数据/谓词 | 状态 |
|---|---|
| generic a∞/1≤a≤sqrt2、QL逐项∞ | 明确定义的regularity/数值控制；具体collarWarp/QL由已有定理闭合 |
| generic Vopen⊆Good、whole TL image | 显式集合包含控制；image0给Nonempty，无循环假设 |
| concrete Good 的这些控制 | 真定理闭合；具体TL_test/unit/max/anchor只含p，RicA_neg只含p,s |
| 同S完整TL与完整NL族非空 | 本轮TL实际构造+旧同S NL，218消费者中显式合取，非空族不换时空 |
| 同S chronology/whole compactS3/ALLmax HPantisymgeneric | 已有实际结果保持；消费者同时使用同S generic和两非空族 |
| 同actual NL负L1 Ric/负sixM/实际conj/全固定方向Q≥0 | 前三已验，本轮补第四；无Jacobi/focal/负方向provider |
| 原Frozen NewFixed | 此S已由同NL负L1积分证明失败；不声称平均覆盖全部族；original BounceWindow正向GoalWitness保持 |
| 最终connected gate/component、全部规定线N | 尚未证明；本Good只是中间域，不是G2全局witness |

## 实际阶段验证与失败留存

| run | 命令 | 真结果 |
|---|---|---|
| tidal_stage35_root_r1 | lake build SingularityLab | rc0/integrityPASS，9443jobs |
| tidal_stage35_consumer_r1 | lake env lean -DautoImplicit=false audit/FastTimelikeCanonicalCheck.lean | rc0/integrityPASS，1607type/axiom/218examples |
| tidal_stage35_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/FastTimelikeCanonicalCheck.lean | rc0/integrityPASS，738files/0findings |

三run均FINISHED/真实八字段rc0，1007项统一pre/post manifest SHA `4b376f6b9f843c675d12b3c3a318a7463f2eb030352396d0e0d67a90bee6b102`。完整实际类型、每项全部假设与逐项公理 `logs/tidal_stage35_public_declarations_20261125.json` SHA `c0257107808d25d55ed53e0e61cb651d43ed11997f8966fe19f3d9f6b5c94fbc`；仅propext/Classical.choice/Quot.sound或子集。旧1494实际type/axiom与旧141源SHA逐字未变。新11 examples包括同S K/reff、实际物理全fixedQ、同S两非空族+actualgeneric、∀p unit future/max与正p witness、TL actualRic负、共同anchor、泛V image0实例安装、同S ¬NewFixed与非空族，以及实际clock C∞/二阶导。

增量canonical_global_tidal_r1、fast_timelike_clocks_r2、canonical_fixed_index_r4、fast_timelike_geometry_r2、restricted_timelike_circle_r1、restricted_timelike_ricci_r2全部PASS。clock r1唯一Nat2→Real cast未simp；fixed_index r1/r2的homeomorph coercion simp/HasDerivAt module diamond，专用comp_add_const和完整simp修复；r3 pure shift Built但geometry需显式w/w′、parent真实point的private local Nonempty及清晰point target；r4真PASS。geometry r1加速度convert分支tactic排版失败，改actual HasDerivAt.congr_deriv后r2通过。ricci r1 standalone vel缺E导致0默认Nat，显式E=E4后r2通过。未加新数学hyp或升heartbeat/recDepth，旧FAIL目录原样保留；子目标Built不冒整体PASS。初始handoff的provisional session号已用真实tool返回修正，原JSON与correction记录都保留，不影响Lean回执。

## 明确剩余链

G2高p normalized TL的actual full3 parallel frame/actual2主块及负M稳定性、最终gate/component连通/wholeΣ0与两完整族同分量、所有complete causal cosmic-clock覆盖与两门初值紧性、实际有限窗geod+parallel ODE连续性→ALL N仍OPEN。full3/tidal/q-clock均只有后续NOTCOMPILED notes。

G3 scalar C² bridge、WholeLineMix候选/OldNew⇒mix、TL6tests2→3真实原积分嵌入及compact支已准备NOTCOMPILED草稿，不属于本轮新结果。N三支预算仍UNFROZEN，surface Robin/II边界项、cone postemission/原全生成线量词及两时间对偶的预算/聚焦/退出/compact传递未闭，不以整线某处负M代替它们。新总goal及最终V保持OPEN；原HP causal core/ABV验收保持。

文献Borde原文仍UNKNOWN/primary-accessOPEN，未借二手量词；新最终isolated clean/full-root fresh/import/依赖/axiom审计只在G1G2G3数学全闭后同一提交执行。

## 独立FINAL有界复核

SUPPORTED_BOUNDED_STAGE35_CANONICAL_GLOBAL_FIXED_INDEX_AND_ACTUAL_TIMELIKE_GOOD_FAMILY，无本阶段数学阻断。review `logs/tidal_g2_stage35_independent_review_20261125.md` SHA `f7f62d54e3b3d04ce48258c06e475051b40770b23b6d24a8bdbfb91fbcbb3e2d`；snapshot `4dad6c4bb9cdfffb87f5ecc6277e597db25f6fcd18a81af09299e9c6bf496c14`；readback `dc8df206c84d97d82123bf4f2c93e3a01a9401656144504e28a1b08de1e9b3b3`。绑定追加前report `de7981908dab4179c3cf03799b30d19e9ae86cc8fc842479798c2226d488f9a5`，1007项真实pre/post/current/三run、1607type/axiom、旧1494与141源码不变、218only-root examples全实配。scope仅同实际canonical NL全固定方向指标及sameGood真实完整TL族；未称Good连通/ALL N/G2/G3/新最终V完成。原ABV及G1mathcovered状态保持。
