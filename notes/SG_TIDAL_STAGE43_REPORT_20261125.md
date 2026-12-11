# Stage43：实际增广共同流与参考固定六维二次型的负值邻域

2026-11-25 +08，testedHEAD `fb2948172830dc216f0a079dc94880c12a16b89c`，singularity-lab。**四源数学/根/真实类型与公理/消费者/扫描PASS，独立FINAL另登记。总goal ACTIVE；原ABV COMPLETE/G1mathcovered待combinedV/Stage38 N FROZEN与conditional五支总链保持，Stage42 actualALLcrossings/sameS原smoothH桥保持。G2 ALLN/严格实例与新finalV OPEN。**

新增669行43public（15+5+6+17），累计176模块20277行2034已登记声明、286 only-root examples；四源直接根导入。

| 实际模块 | 行 | SHA256 |
|---|---:|---|
| RadialWarpAugmentedField | 129 | `ca4b277e1842a3ca07f11f1ad6ae5f990a57b4ea73779f9ba0ee15f8327a98b6` |
| RadialWarpAugmentedLocalWindow | 127 | `621ce629cd95007414e4c50b8266a9773ce55c29034ee7ba208b5cdc3b55e62f` |
| RadialWarpAugmentedCanonical | 65 | `6879b03d5f2700ea495f6d60f2b07f2737e8e807dbc57bf1b72bdb447a4b7055` |
| RadialWarpReferenceFlowStability | 348 | `365afb61f7b234eddbb71c6854f12b4f6185c8d779db4a01a2849d0c80ae4a2d` |

## 实际field、原域与共同窗口

`RadialWarpAugmentedField` 定义真实16维State=((position,velocity),(e0,e1))，原域为(position∈actual parent metric.U)×其余全空间，实际F=((v,−Γ(v,v)),(−Γ(v,e0),−Γ(v,e1)))。F的∞正则从actualΓ连续微分证明，四分量HasDerivAt从真实连续线性projection导出。投影geodesic时先在实际open J证明velocity derivative的whole-neighborhood germ，再求二阶导；parallel/covD=0同样来自真实ODE。反向 `pack_hasDerivAt` 从actualgeodesic与两个actualparallel方程构造F解。

`project_in_actual_maxG` 由已有actual maxG_spec给J⊆真实maximal domain D及同真实G上的EqOn。未设D=univ、未把局部共同窗当全局延拓。局部中间lemma明确输入真实开放非空连通J、合法state membership与F导数，不含待证不完备/端点/global core。

`RadialWarpAugmentedLocalWindow` 从实际光滑F导出local Lipschitz并证明local及real interval交上的whole-window唯一性。局部joint C¹ flow是既有Analysis.exists_c1_flow应用到实际F的输出，不是输入provider。整个有限窗family来自真实exists_smooth_solution，实际输出包括V开/参考state属于V/V⊆合法域、σq0=q、闭窗内合法与开窗内实际ODE，以及**每个固定t的initial-data C∞**。没有把此项直接当joint(time,data) regularity。

`RadialWarpAugmentedCanonical` 以同实际parent canonical complete nullLine、真实两parallel screen fields构造actual reference trajectory；OpenMetric whole representative/velocity字典先于derivative使用。reference actualODE/domain对整ℝ成立，但附近family只在真实共同窗[−1,L+12]使用，test窗[9,L+11]严格在其内部。

## 真正导出reference轴joint、uniform和有限积分

`RadialWarpReferenceFlowStability.reference_axis_joint_continuous` 只用共同family在参考数据q0处的fixed-time连续性，把每个真实t0的初值映射E(q)=ψ(q,t0)送入独立已证jointlocalflow Φ，再由actualODE唯一性在真实共同开区间上识别ψ(q,t)=Φ(t,E(q))。由真实joint Φ的连续性得(q0,t0)处joint连续，不假定全邻域joint字段。

`compact_reference_uniform` 以真实compact finite-cover/tube定理把reference轴joint提升为对compact时间窗的统一控制。state和actual K分别得到统一邻域估计。矩阵范数通过官方已缓存Mathlib.Analysis.Matrix.Normed的**local scoped Matrix.Norms.Elementwise**固定为逐项sup范数；不是operator norm，没有改E4既有Pi范数/inner-product instance。

实际stateTidal(q)按同parent g与Riem直接收缩stored e0/e1、velocity。Γ及fderivΓ的actual连续性与实际Riem固定slot公式证明它连续；附近每条actualODE轨迹给sectionwise K连续。固定targetTrial/targetTrialPrime的有限指标integrand连续，**先证明每条有限区间IntervalIntegrable，再用integral_sub和积分估计**得到参考处指标数值连续。没有用totalized nonintegrable integral=0，也没有对不合法域外ψ作函数整体相等。

任意stored fields还未证明Gram=Id或法向。因此此时MatrixODE.indexForm是actualRiem形成的**数值指标形式**；不把它冒充任意state的physical index或直接推出共轭。后续必须用actualinitial two-screen和parallel/fullframe桥把它接到真实几何判据。

## 原preset matrix路径与无参数负邻域

实际canonical K通过同S.toC2→smooth→OpenMetric的真实g/Riem/chart/vel字典等于targetK；只在真实test窗里使用参考family EqOn。原preset cutoff=tidalUnitRampCutoff L、frequency=2(L+2)、原rotatingSixCoefficients、原[9,L+11]完全保留，先quadratic identity再targetTrial字典给固定c的真实cᵀMc=indexForm。canonical既有margin<−1/2沿真实有限integral_congr传入，不引用Jacobi解、焦点或期望负邻域。

无输入公共 `exists_canonical_stable_six_family` 内部构造actual共同family，导出reference-axis joint、uniform state/K、真实finiteintegrability、固定cMc连续，再从strict margin得到实际open初态邻域V中cMc<−1/4。**未额外声称全M逐项或operator-norm的独立uniform定理**；已证的是uniform actualstate/K与固定preset二次型连续/负证书，足供下游。

## 实际type/假设、公理、根与消费者

库存 `logs/tidal_stage43_public_declarations_20261125.json` SHA `170bab47e10873abe0354e8e25f015e0471ce78bef048383957ca12f5cc8e043` 登记2034条真实type/全部hyp/公理/source/root/log。只含propext/Classical.choice/Quot.sound或子集。旧1991完整type/axiom和172旧source SHA精确保持；旧audit整byteprefix保持。

4新only-root消费者消费actualF∞、原J到actualmaxG/D inclusion、真实canonical K=targetK，以及同实际family的initial/actualODE/finiteintegrability/strict negative-Q联合输出。43新实际type/公理全部输出，没有只给prospective API充回执。

| run | 实际命令 | 真rc |
|---|---|---:|
| tidal_stage43_root_r2 | lake build SingularityLab | 0 |
| tidal_stage43_consumer_r2 | lake env lean -DautoImplicit=false audit/AugmentedReferenceStabilityCheck.lean | 0 |
| tidal_stage43_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/AugmentedReferenceStabilityCheck.lean | 0 |

三run实际FINISHED/8字段真rc0/external integrityPASS，1043项统一pre/post manifest `3d25eb42d800117bfe2258db862cc818ae9d283b767b801e5d50f7d2718306d5`。root9471jobs，scan766files/0findings。incremental r5实际9191jobs/1042项/rc0/integrityPASS。未升级或重建Mathlib，新增Matrix.Normed已有olean。

r1失败是生产复制sealed稿时模块doc留在import前，Lean解析拒绝；已修位置，非数学反例。r2 Field实际Γ composition需typed实际函数、covD lemma需要explicit metric。r3前三模块Built，Ref actualpoint composition/函数alias、Matrix无默认norm及canonical无界rfl深展开失败；r4以typed comp_of_eq、官方Elementwise scope和actualC²→smooth→OpenMetric字典处理后，仅Fin-if/Pi函数加减展开；r5闭合。未提高heartbeat/recDepth，未增数学hyp。root_r1已PASS；consumer_r1仅targetK/targetTrial缺ControlProfile namespace，补open后为统一清单重跑root_r2/consumer_r2，数学源码未变。全部FAIL原始回执不可改保存。

## 剩余证明链

Stage42的actualALL gate→任意canonical初态开邻域和sameS原smooth H已闭。本阶段的负V还在16维augmented space，须真实ct0二屏GramSchmidt/连续lift导出可消费的初态W，实际parallel-IVP和合法窗唯一性识别原曲线pack与family；原unitTL full3补全或null companion补全保留first2，normalizedTL始终norm−λ²，最后正affine六矩阵公式回原线/原coefficients。只有全部规定unitTL及非零futureNL complete线都这样闭合，才得到冻结WholeLineMix/N和同S/I无参strict实例、实际最大G/D有限未取到端点消费者。

ScreenInitial246/26、FrameCompletion265/14、ActualScreenWindow162/11、WholeLineMix139/2、StrictInstance195/34共1007行87个sealed prospective declarations仍NOTCOMPILED；不计本阶段proved。无外供negative-provider/ALLN/globalcore/endpoint，不用不必要p-family替代ALL量词。Bordeprimary r6 UNKNOWN/PRIMARY_ACCESS_OPEN；全数学闭合后才同源码commit最终隔离clean/full-rootfresh和全依赖/import/公理审计，新finalV保持OPEN。

## 独立FINAL有界验收

SUPPORTED_BOUNDED_STAGE43_ACTUAL_AUGMENTED_FLOW_AND_PRESET_SIX_REFERENCE_STABILITY。review `logs/tidal_g2_stage43_augmented_independent_review_20261125.md` SHA `22d2acb0dbf4cadb4abfdc3526733f36faa430875a24d4a75a5e60736c1ff591`；snapshot `61b4c23b3a570d8f9af6c0085f70b7056bcd182ba3a92ddb10890748b003c84b`；readback `3915de359a98e7774909e6f0cf8fd6b9b34a75cbbc1beb053651dea7fb8d98d4`。绑定本追加前报告 `c13686028933f3a836d5d2c82c83c050ef39fad2dd5faa883aa58cc1a7a762f6`、当前1043实际源码、2034实际类型/公理、旧1991声明和172旧source exact、旧消费者整前缀及286examples。无bounded43数学block；Stage42 same-S原smoothH已闭保持；ALLN/严格G2/newfinalV保持OPEN。
