# Stage40：实际完整因果测地线的宇宙时覆盖

2026-11-25 +08，testedHEAD `3cdde830715171a6fdc10e32ffb8980b32165839`，singularity-lab。**有界数学/生产根/实际类型与公理消费者/扫描PASS，独立FINAL另登记。总goal ACTIVE；原ABV COMPLETE/G1mathcovered待combinedV/Stage38正式冻结N和conditional五支总链保持。G2 ALLN/严格实例/smooth H direct桥、新finalV OPEN。**

新增3模块563行47public，累计167模块17961行1849登记声明；267 only-root examples。三源直接根导入。

| 实际模块 | 行 | SHA256 |
|---|---:|---|
| Analysis/PositiveClockQuadratic | 200 | `997959a5d56b61a11f35d6c68ff83c0206f367fe4b49f3fb3278322d3606dd35` |
| Geometry/RadialWarpCosmicAnnulus | 239 | `99c7c0e09d0f2f80128fdeea930947b6d337428b03dd41513f3ef1198b369d62` |
| Geometry/RadialWarpCosmicCoverage | 124 | `30c44742b98e38cce0d7f5d34af42edb7ff6132a25a63dc6702a1ebd1312cb57` |

## 实际数学及假设

`Analysis.PositiveClockQuadratic` 的9声明给真实倒数速度导数、倒数仿射函数有限区间可积性和积分等式、对数下界及双向覆盖。假设为真实f'=v>0、v'=a与每个有界f区间上的实际 |a|≤C v²，C>0。先证明倒数仿射函数的有限积分真正可积并由FTC求值；clock对数下界使用真实导数和MVT比较；将过去方向写成 −f(−s) 保持正速度，证明两侧无界后用IVT得到严格单调/满射。该分析接口的有界区间估计由下面实际metric定理关闭，未在最终几何消费者中额外假定。

`RadialWarpCosmicAnnulus` 的29声明在真实punctured E4 parent内定义 exp(2l)≤radiusSquare z≤exp(2u)。这是实际compact annulus，非未闭门域；radiusSquare是坐标平方和，未误当Pi/sup范数平方。实际坐标界给compact，normalizedfuture使用真实norm=1、g(v,v)≤0、g(T,v)≤0的闭子集。实际timelike-perp代数排除g(T,v)=0，由已证实际metric future_iff得到radialU=dt(v)>0，再compact取得正δ及 ||v||≤C dt(v)。空annulus也由原compact引理合法处理，未偷偷添加nonempty。

实际 radialUForm=d(cosmicTime) 的whole-neighborhood germ在求导前证明，故 Hessian 为实际二阶fderiv；actual Γ/Hessian/dt 在parent annulus连续有界，最终公开 `annulus_cosmicAcceleration_bound` 从实际metric推出 |t''|≤C(t')²。常数由compactness证明存在，不是待证控制字段；实际Γ使用原连接，符号 γ''=−Γ(γ',γ')。

`RadialWarpCosmicCoverage` 的9声明先在任意原始域D上证明实际一、二阶clock导数；通过开域germ证明一阶deriv与clockSpeed一致后才再次求导。`complete_parent_geodesic_clock_cover` 只假设实际parent geodesic γ/univ与每s的真实future causal（非零、g≤0、g(T,v)<0），消费已证annular估计得严格单调和覆盖ℝ，适用于ALL这类曲线而非canonical样例/p-family。

同真实restricted metric/载体的 `restricted_complete_geodesic_clock_cover` 逐项证明rawcurve、vel和Γ字典。genericV接口显式保留V开、V⊆Good及该载体Nonempty；具体Gate已有真实anchor实例，未把generic接口当无条件存在。`restricted_maximal_clock_cover_of_complete` 保留实际最大G/D，**仅在显示的因果完备性反设下**由既有complete定义推出D=univ再消费覆盖。不是无条件声称所有maxD=ℝ；最终G2的ALLN测试曲线本来就是实际完整线，不需额外假定全局完备。

公开实际type/全部hyp/公理/source/根/日志逐条在 `logs/tidal_stage40_public_declarations_20261125.json`，SHA `b32ce1ad6e473fd5ff6c45aa299f614980b105545ccc23bdb59e21fba3f23970`。旧1802条type/axiom和164旧source SHA逐字未变。新增5个only-root消费者验证实际annulus compact、实际加速度界、原D二阶导数、任意actualcomplete parent causal覆盖和同restricted实际覆盖；新47个type/axiom输出完整登记。

## 验证及历史失败

| run | 实际命令 | 真实rc |
|---|---|---:|
| tidal_stage40_root_r2 | lake build SingularityLab | 0 |
| tidal_stage40_consumer_r2 | lake env lean -DautoImplicit=false audit/CosmicCoverageCheck.lean | 0 |
| tidal_stage40_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/CosmicCoverageCheck.lean | 0 |

三run实际FINISHED、8字段manifest真rc0、external integrity PASS；1031项统一pre/post manifest SHA `fabbd34dbd56ab92ac6e195813836954cb27df6eb017f55a028940a2ecb83ea2`。root9462jobs，1849types只用propext/Classical.choice/Quot.sound或子集；扫描757files/0findings（以实际scan日志为准）。这些是本阶段有界检查，**不是新finalV的隔离clean/fullrootfresh回执**。

`tidal_cosmic_coverage_r1`～r5实际FAIL不可改保留：实分析的real/module导数表达式、有限积分测度推断和反射负号转换，annulus的C² g_smul字典/范数不等式；r2 annulus已Built、r3 real已Built，仍未冒整体PASS。r4/r5最后只剩HasDerivAt后clockSpeed函数等式，补显式rfl得到r6整体PASS/9192jobs。未增新hyp、未提高heartbeat。root_r1已PASS；consumer_r1在新增example重复open Minkowski引起E4名称歧义，修为全限定名后为保持统一源码清单重跑root_r2与consumer_r2。无Lean数学源码为此改变。旧回执不覆写、不借用。

## 剩余链

本阶段关闭ALL完整因果线的cosmic覆盖。仍需实际normalized初态的O4延拓、同inner collar的actual geodesic uniqueness与两个真实gate交点识别、compact endpoint fiber rigidity、actual16维augmented ODE共同窗referencejoint/uniform负sixM开放性、真实二屏到原unit timelike full3/null fullframe补全及正affine矩阵回送，才能证明冻结N的ALL线量词。smooth H桥必须用实际C∞ sphere graphs，不能从任意C² patch升级。

所有sealed notes候选（initialExtensionr3、ALLendpoint identification、referenceflow、screeninitial、framecompletion、smoothHbridge等）目前NOTCOMPILED，不是本阶段proved；新ALLassembly亦未验。N FROZEN不可修改去适配候选；Borde原文访问仍PRIMARY_ACCESS_OPEN，未声称超越其具体条件。数学全闭后才最终同源码commit隔离cleanbuild/全依赖fresh/审计与G2实际端点消费者。

## 独立FINAL有界验收

SUPPORTED_BOUNDED_STAGE40_ACTUAL_COMPLETE_CAUSAL_COSMIC_CLOCK_COVERAGE。review `logs/tidal_g2_stage40_cosmic_independent_review_20261125.md` SHA `7379d5dc5887dfc57a199b5629a022a226a8b4b1471de0c09aa5b1cbfb92726f`；snapshot `dbbd4c663357033c16a4207ad5f39df9d02816fc912a32f3b66dd216194fd554`；readback `49d5ec4a729a302fb5294af975dc33063c668952e986f77fc38430e3bf7437dd`。绑定本追加前报告 `f63d286afdc75a102593b1e4f981f949cedf8a4ff287b1df4510d708609b9c42`、当前1031实际源码、1849实际类型/公理、旧1802声明和164旧source exact、旧消费者整前缀及267examples。无bounded40数学block；ALLN/严格G2/smoothHbridge/newfinalV保持OPEN。
