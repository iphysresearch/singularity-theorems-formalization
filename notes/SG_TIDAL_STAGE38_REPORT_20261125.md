# Stage38：原光锥顶点、时间对偶与实际五分支总定理

2026-11-25 +08，测试HEAD `87731f2f066716bc664d4627057dcdf490806dc2`，branch singularity-lab。**四新模块数学/根/types与axioms消费者/扫描PASS，独立FINAL另登记。原ABV COMPLETE/G1数学覆盖待combined finalV保持；G2全局严格性、G3严格逆失败/新finalV OPEN，总goal ACTIVE。**

新增766行55公开声明（50个显式主声明及Initial的5个具名构造器；不把自动recursors混计）。累计161模块16796行1718已登记声明，251 only-root examples；四源直接根导入。

| 模块 | 行/登记公开 | 实际SHA |
|---|---:|---|
| C2ConePlateauSource | 226/11 | `714ea436c2100073f0c835932942f1c606f28bac396bec141b71eba84875f438` |
| C2ConePlateauCompact | 212/13 | `672a5207a5b751462011b0dea687994e589c90f400dc2d6796aa53cde5e17e47` |
| C2ReversePlateauSurface | 155/13 | `e7d03b679628c03ac47eb2cf6393756c34ffa9bf9ce0031394eec04755063cd2` |
| C2TidalHPBranchTotal | 173/18 | `19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f` |

## 新数学链及全部假设

`C2ConePlateauSource` 保留原角向变分/点源Jacobi家族J(a₀)=0、DₛJ(a₀)=e(a₀)，只在后续actual regular t₁求A(t₁)⁻¹，实际右乘列变换保持原顶点零值、Jacobi ODE、Wronskian congruence，且Ahat(t₁)=Id与theta不变。有限窗主证明仍使用原A，不把t₁当新点源。

在任意原G/D与actual fullnull frame上，actualJacobi/源初值给A′=P、P′=−KA，A(a₀)=0/P(a₀)=Id，零Wronskian传播到t₁。actual trK=Ric在测试闭窗逐点证明，真实finite indexCost<−theta与detA(t₁)≠0推出detA(b)=0，然后从同实际源Jacobi重建(a₀,b)实际共轭性及非零初导。假设明确为维数4、真实frame/J/源锚点、a₀<t₁、R>0、窗口⊆原D、regular det及有限真实Ric预算；没有NCC、外焦点或不完备字段。area消费者从原actual angular/Gram/logarea/vertex接口推出所需家族、regular t₁和负theta，再在completeness反设内才把同真实maxG/D送入completeNL budget。

past cone保持**所有原future causal非零null v**，测试同原S.maxGeo p(-v)0及其原maxDom；future cone保持其实际future生成线。原ALL legal physical frames量词不缩减，合法frame存在由既有Lorentz几何证明。actual rev metric-only conjugacy及maximal-domain/IVP字典在合法域点迁移，未把rev选择的maxGeo在域外任意延伸视作同曲线。

`C2ConePlateauCompact` 由到原顶点的actual共轭点，推出任意指定c>b且c∈原D的真正Chron连接及实际因果边界退出。每条原ray的actualexit经已有真实nullsphere紧性、actual-domain jointflow、有限子覆盖、ALL horismos覆盖得到EFut/EPast紧。原primary chronology保证实际singleton闭/非空/achronal，得到真正primary trapped set。两方向独立公共端点定理只保留原H、对应ALLframes area、WholeMixS与相应S/revS有限budget；字面调用primary p538 core。无exit/compact/allconj/core/endpoint输入。

`C2ReversePlateauSurface` 先用实际affine Ricci公式证明γ(−t)的ρ(−t)，metric时间反射仅改真实timeField，实际负速度保持future对应。原half-average积分反射覆盖每个起点并交换两个方向，所以原S的scalar半线平均蕴含revS的半线平均及futurebudget；同smoothS.NewFixed提供两方向budget，不假设NewFixed(rev S)。过去曲面只使用原S WholeMix+HPgeneric在complete反设内得到allconjS/SC_S，再真SC.reverse与同carrier的rev预算compactness推出actualrev innerfuturetrap，转回原S pasttrap，字面调用原S primaryCore；没有Mix(rev S)或allconjrev额外前提。proper域及actual上下端OR均保留。

`C2TidalHPBranchTotal` 的typedInitial五case全是真同S的几何（future/past面、past/future ALLframes锥、compacthyp），past面只是同度规/同载体时间定向反射。透明N=WholeMixS∧该I的预算；按五case为S/revS/revS/S/True，没有结论字段。χ∞及χ0=χ1=0在endpoint消费者公开；N本身不偷偷给入regularity。`NewFixed⇒N`、`OldFixed⇒N`保留**同一个实际I、同S.toC2与χ/ω**。原三分支AreaInitial到typedI显式提取真正Nonempty中的D，未把Nonempty证据当actualD。

总notcomplete定理case分析五个真实消费者。compact新增消费者也由Mix undercomplete给allconj/SC，用同actualD的faithfulinnertrap，再字面primaryCore，因此五支总路径均实际调用已证原core。`c2_tidalHP_finiteAffineEndpoint` 与existsInitial包装输出真实最大G/D、D内非零未来因果速度及有限T的未取到IsLUB或IsGLB；最终没有D=ℝ、焦点、退出、全局因果核心、不完备或端点预设，没有GH或非紧Cauchy面。smoothNew/Old总消费者及原p544三分支area消费者分别公开。

N完整量词和branch表见 `notes/SG_TIDAL_N_FROZEN_C2_20261125.md`（本阶段FINAL前为待冻结）；实际每条公开type/全部hyp在库存中，未用简写掩盖假设。

## 状态矩阵

| 项目 | 状态 |
|---|---|
| actual source-0 cone budget/focal/Chron/compact/primary endpoint，两时间方向 | 已证条件性分支 |
| actual reversed half averages/budget及past surface same-S endpoint | 已证，未增加NewFixedrev/Mixrev |
| typed五支N/同I OldNew⇒N/主三支及两对偶/conditional总实际端点 | 已证，待本阶段独立FINAL/源码checkpoint冻结验收 |
| actual regularity、compact init、jointflow、ALLcoverage、faithfultrap | 由实际定理逐项证明，不作为final新provider |
| 矩阵路径 | 原WholeMix右支仍真实调用actual finite sixM criterion；总N保留此路径 |
| G2同connected时空全部线N及共同H/同I的严格逆失败实例 | OPEN，纯notes gate/TL/stability不计已证 |
| G3严格弱化完成 | OPEN，依赖上述G2实例；不把New⇒N单向称已证严格性 |
| 原ABV/BounceWindow正向goalWitness | COMPLETE保持 |
| G1数学链 | covered，待新combined finalV |
| 新最终isolated clean/full-root fresh/import全依赖审计 | OPEN，未复用旧ABV fresh |

## 真实验证与失败记录

| run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage38_root_r2 | lake build SingularityLab | rc0/integrityPASS，9456jobs |
| tidal_stage38_consumer_r2 | lake env lean -DautoImplicit=false audit/TidalHPBranchTotalCheck.lean | rc0/integrityPASS，1718types/axioms、251examples |
| tidal_stage38_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/TidalHPBranchTotalCheck.lean | rc0/integrityPASS，751files/0findings |

三run FINISHED/真实8字段rc0，1023项统一pre/post manifest SHA `eebee11c9c8629c8caa956b9f6272f6c2c6404674946f2d88e036bf6724f6f36`。库存 `logs/tidal_stage38_public_declarations_20261125.json` SHA `58cfbed2142bccef85adf9182f4884fbed2ee1651154d231d41353a9f481f60f`，每项实际完整type、公理、source/root/audit/log绑定。仅propext/Classical.choice/Quot.sound或子集；旧1663 types/公理及157旧source SHA逐字不变。251消费者只import SingularityLab；14新example覆盖actual normalization/source-0 budget/area、两cone端点、reverse allstarts半平均/两向New budgets、pastSurface、同I OldNew⇒N、compactN恰为WholeMix、typed总端点/existsI及原area同S smooth消费者。五constructor逐项#print类型与公理。

增量cone_source_compact_r2 PASS9144jobs/1020source（r1仅coneRebasedJacobi partialfunction在covDA/IsJacobiAlong未展开，先真wholefunction Eq/rw修复；Matrix.add_zero在首轮前已预改通用add_zero）；reverse_r2 PASS9149jobs/1021source（r1仅S与revS同度规Ric目标需actualchange）；typed_total_r2 PASS9152jobs/1022source（r1仅原AreaInitial嵌套Or/Nonempty拆解不到实际D，已显式提取，不新增hyp）。consumer_r1仅compactN example的and_true给Prop等式而目标Iff，改直接双向构造；四生产源不变。旧FAIL完整保留；消费者仍有一个复制声明导致的重复Fact实例linter warning，无kernel/type失败，无新数学假设，未为消warning重跑。最终root_r2/consumer_r2/scan_r1统一源码全PASS。

余链集中G2：实际gate/component/wholeS3与NL/真实TL门距和两族非空、actualfull3frame/tidal/qclock/高p负M、ALL-complete cosmic覆盖/两门初值紧控制/有限flow+parallelfield负M稳定性→所有规定线N，之后构造共同H/同I的全局严格反例与端点消费者。上述后续仅NOTCOMPILED notes，不能替代Lean回执。Borde原始全文仍UNKNOWN，不声称超出未经核对的一手定理；全部数学闭合后才执行同提交的新最终隔离clean/fullfresh。

## 独立FINAL与正式N冻结

SUPPORTED_BOUNDED_STAGE38_ORIGINAL_VERTEX_CONE_DUALS_AND_BRANCH_N_TOTAL，无bounded38 blocker，支持冻结当前C2TidalHPN版本。review SHA `b61643769ca7ed259819410bda7347782f501884894a940d81f17229966c7485`；snapshot `836636fe8b04cb8d99ca87f626a3bf823738e9b7b814b60e5bce79dc9b754561`；readback `ad006361fa499f099e88bbfcb8da6e845df0fbe251e8252cfc4a9cdda0e67487`。绑定追加前report 584e2d80e64c799d16b18ab0beb496618a7b1827501254912ab122ef5d801d4f与N页08ff4c07f0adfe7995d6b2a3fa9834aafd5f060a5fd64baf0f3362030349b038、三run/1023当前源、1718实际type/公理（含5构造器）、旧1663/157source exact、161modules/251only-rootexamples。五支原primaryCore实际路径及sameI OldNew⇒N支持；严格逆失败/全局G2/newfinalV仍OPEN，原ABV COMPLETE/G1mathcovered待combinedV保持。
