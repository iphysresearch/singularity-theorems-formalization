# Stage36：实际整线混合曲率判据与紧类空超曲面端点

2026-11-25 +08，测试HEAD `2b5b0c66295be194832cbfa927687a3d22d1d99d`，branch singularity-lab。**四新模块数学/生产根/实际type与axiom消费者/扫描PASS；独立FINAL另登记。原A∧B∧V COMPLETE、G1数学链覆盖待combined finalV保持；G2/G3/新最终V OPEN，总goal ACTIVE。**

新增429行31public；累计152模块15254行1638public，226 only-root examples。四新源直接导入生产根。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| C2WholeLineScalarBridge | 120/9 | `d8dbea3ac596755e6953c427aebb443f1b20ca40d239f2222a687d6c83d4d8f4` |
| C2TimelikeSixCriterion | 90/8 | `ab9d1786c26d9e2439cf1aa6311461e213e06e49c80066718922e8981af8bd95` |
| C2WholeLineMix | 62/7 | `328779e6cb390f90cabe9d386b0c45744baa2c58c4c1672fe0ff9d48cf2570ad` |
| C2WholeLineMixCompact | 157/7 | `f23f7555d75aa5e44d5dfe9f82d150b00513c9e10d865d503c6ab8fde7dabaa5` |

## 新定义、真实假设与消费者

`C2WholeLineScalarBridge` 的 `C2UnitTimelikePlateauAverage` 量化每条实际完整未来单位类时线；`C2NullHalfLinePlateauAverage` 量化每条实际完整未来类光线的所有起点及两个半线方向。实际Ric连续性由实际初始null frame、平行输送及trK=Ric推导，然后才合并两个半线平均。两条scalar→actual conjugate-pair定理使用原ALL-maximal HP反对称一般性；未添加NCC。smooth `OldFixed`、`NewFixed` 通过实际geodesic/causal/velocity字典导入同一S.toC2，非独立几何witness。

`C2TimelikeSixCriterion` 的 `twoIntoThree` 把实际Fin2试探场嵌入Fin3，`principalTwo` 是实际full3 tidalA的前两行列。真实导数、实际index积分逐项相等；负的原sixM调用实际full3 Jacobi系统得到同一G/I的实际共轭点。输入含维数4、真实full3 timelike parallel frame、a<b、Icc a b⊆实际I、χ∞且χ(0)=χ(1)=0、固定ω和实际原sixM负方向。没有假设屏幕平面在Riemann下不变，没有把共轭点或Jacobi解作为provider。

`C2WholeLineMix` 公开实际 `NegSixTimelike`、`NegSixNull`、`WholeLineMix`。同一χ和ω在求Jacobi前固定；对每条实际完整未来单位TL和每条实际完整未来NL，独立选择scalar平均或该条线的实际负sixM。类时矩阵来自full3 frame的真实2×2主块；类光矩阵来自实际full null frame。结构没有all-conjugacy、焦点、exit、global-core、不完备或端点字段。`OldFixed`、`NewFixed` 只用scalar左支便蕴含此whole-line条件。**它尚不是冻结的总N：曲面、光锥边界预算仍独立。**

`C2WholeLineMixCompact.allCausalGeodesicsConjugate_of_complete_mix` 从actual maximal G/D开始，仅在反设实际causal completeness内推导D=univ。实际gA速度范数常数给TL/null二分；TL用μ=sqrt(-g(k,k))>0正仿射单位化，以真实速度/geodesic/causal字典应用逐线Mix，再用已证实际conjugateScaleProps回到原G。genericity只用于scalar分支。两条负矩阵分支直接调用新criterion，不绕开矩阵路径。

`compact_finiteAffineEndpoint_mix` 的全部数学输入为：四维C²时空S，实际嵌入紧类空超曲面surfaceData，χ∞/端点0，WholeLineMix，C2 chronology，原ALL-maximal HP causal genericity。输出实际最大仿射G/D、D内每处非零未来因果速度、实数T及未取到的有限上端IsLUB或下端IsGLB。`compact_finiteAffineEndpoint_mix_primaryCurves` 使用原primary smooth-curve chronology，经已证等价迁移；`newFixed_compact_finiteAffineEndpoint_primaryCurves` 在同smooth S.toC2消费原NewFixed。实际compact矛盾消费者是旧 `surfaceData.contradiction_of_HP` 所导出的trapped/noCompact因果链；未声称源码字面调用 `c2_hp1970_causalCore_primaryCurves`。

没有全局双曲性、非紧Cauchy面、D=ℝ、外置conj/core/exit/incomplete/endpoint假设。generic维数/atlas/finite-dimensional/typeclass要求在逐条真实类型库存完整登记；此条件性compact分支不需要连通性前提，但G2最终实例仍必须另证连通性。

## 控制与分支状态

| 项目 | 状态 |
|---|---|
| smooth Old/New→同S.toC2 scalar输入→WholeLineMix | 已证；无NCC字段 |
| actual negative sixM→actual TL/full3或NL共轭点 | 已证；预定χ/ω，无解依赖试探空间 |
| 完整性反设→ALL实际maximal共轭点→compactHyp实际有限端点 | 已证条件性公共定理；保留原实际最大域 |
| 具体Good时空的全部线WholeLineMix | OPEN；单条canonical NL证书和全部p的实际TL族不能冒充ALL mix |
| 最终gate/component连通same-S witness | OPEN |
| surface实际II/Robin边界预算、cone原ALLgenerators与锥顶、未来/过去双向 | OPEN；新3份NOTCOMPILED草案不计入已证 |
| 旧曲面focal证书的NCC特定时间界 | 不由一般预算推出；需抽无该bound的真实焦后消费者 |
| 原BounceWindow.actual_goalWitness及原ABV | COMPLETE保持，不用新负平均样例替换 |
| 总N、三支/对偶/总定理及新combined final V | OPEN |

## 实际验证及失败留存

| run | 命令 | 真结果 |
|---|---|---|
| tidal_stage36_root_r3 | lake build SingularityLab | rc0/integrityPASS，9447jobs |
| tidal_stage36_consumer_r3 | lake env lean -DautoImplicit=false audit/WholeLineMixCompactCheck.lean | rc0/integrityPASS，1638真实types/axioms及226examples |
| tidal_stage36_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/WholeLineMixCompactCheck.lean | rc0/integrityPASS，742files/0findings |

三run均FINISHED，真实8字段rc0；1012项统一pre/post manifest SHA `72d5d609741a0b2a6762321bd421a8b85d1f24898f3259dd241b367f896ec9f0`。消费者只import SingularityLab，8新example覆盖Old/New⇒Mix、实际TL sixM主块consumer、complete⇒ALL共轭、null半线→整线以及三条实际maximal端点consumer。库存 `logs/tidal_stage36_public_declarations_20261125.json` 逐条绑定真实类型、全部假设、公理、源码和根。旧1607条类型/公理及旧148源必须实配不变，仅允许propext/Classical.choice/Quot.sound或子集。

增量 scalar_timelike_embedding_r1、whole_line_mix_compact_r3、whole_line_mix_primary_r1均PASS。compact r1的partial-function eta、rawgA负性未change、Σ reserved lexer，r2的结构namespace错误均已修；无新数学hyp。root_r1/r2通过但audit尚不最终。consumer_r1签名生成器把(E := E)误作声明结束而syntax FAIL；按实际换行结束分隔修复。consumer_r2唯一scalar-only wrapper的隐式ω不可从前提或结论推断，调用显式(ω := ω)修复，生产4源不变。两次失败目录保留；不拿types部分打印或某个Built冒充整体PASS。

没有执行新final isolated clean/full-root fresh，也不借原ABV fresh冒充新V。G1数学链覆盖状态保持；G2高p实际frame/tidal/归一化clock与负M稳定性/最终门域/ALL N，G3 surface/cone预算到实际exit/compact及对偶/总定理、Borde全文primary UNKNOWN等仍需推进。

## 独立FINAL有界复核

SUPPORTED_BOUNDED_STAGE36_ACTUAL_C2_WHOLE_LINE_MIX_AND_COMPACT_AFFINE_ENDPOINT，无bounded36 blocker。review `logs/tidal_g3_stage36_independent_review_20261125.md` SHA `0e49a62a00f0a282dc10a5eeff0b9e591bffbe9faadef8846135d6ca1aa89149`；snapshot `b1942d7f70ad7e6f1b1353c68331c391096b7f56b4199587bed55f4aeda4fa5e`；readback `5b93463de63f0d5edb142e11be8e966c72e74668c9bef5e0f940eafffcb50a73`。绑定追加前report e6f83a8e2cc2680bd39ae59c20c36911aebe46843a426a747be37a6cf49e9780、三run1012当前源码、1638真实types/公理、152模块、226examples、旧1607/148源实配不变。scope仅actual whole-line mix与条件compact实际端点；G2/G3总N/曲面光锥/新finalV保持OPEN。
