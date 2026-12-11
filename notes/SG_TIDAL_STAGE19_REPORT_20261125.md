# Stage19：实际全域tube截断、零邻域拼接与新度规曲率

2026-11-25 +08。**本有界阶段根构建、实际类型/公理消费者及源码扫描全部通过；最终独立复核另登记。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保留，不用作新最终V。测试HEAD `19bcffb6010a3cff3de1547ebb7f4c7d80ee6e48`，checkpoint及实际post回读另外绑定。

新6模块575行70公开声明、1个private abs辅助；累计76模块8218行944公开声明全部入根。真实完整类型、全部假设和逐项公理见 `logs/tidal_stage19_public_declarations_20261125.json`，SHA `3c08379ab07a9df3d2ab17250b31a6a3447d5a5fbba5ce1085f83c9864e4d5b4`。

| 新模块 | 行 / public | 源码SHA256 |
|---|---:|---|
| MetricDomainRestriction | 46 / 9 | `9585b15ea875b98b036aa927438d2c1b16ec638b2512dbaf1f30e58f2e028685` |
| RadialWarpTubeScalar | 147 / 25 | `cb4d902e24e8ed919bd4e0cbcb2df8e544a31ad3c5a39ae87659f393872c153a` |
| RadialWarpTubeBound | 136 / 13 | `5ab876b36ec7d8573276745bfdefb633dd73123cd88cd41551354909b1c4b5d3` |
| RadialWarpTubeGlue | 98 / 9 | `2f1357510ae5c5c7cd4a0678d88e9f8a4c956c8f0af653b3da67ba88117b5d5f` |
| RadialWarpTubeMetric | 101 / 10 | `9ff5bc4cf607268833ac0f0c46efce840089f08b8fdaa8aebc538a0ecb77185c` |
| RadialWarpTubeCurvature | 47 / 4 | `a20e6a6d68b1c2b4210bd9cfe575315bd8b64a0c4130a966a385e7952f947a7b` |

## 1. 实际标量截断及全部输入

在同一原坐标空间中定义真实 q²=(z₂²+z₃²)/R、Σ=Σij(Qij²+Lij²)、ρ²=1/[100(1+a(t)²)(1+Σ)]，χ=已验tidalBoundedStep(2−2q²/ρ²)，t=实际cosmicTime。Q/L是实际2×2矩阵函数；没有外供范数界或虚构紧性。

对**任意**a/Q/L，无正值/光滑性要求，证明Σ≥0、0<ρ²≤1/100、0≤χ≤1、χ≠0⇒q²<ρ²；若同时真实R>0，则χ≠0⇒W=circleSquare>0。**R>0必须保留**，全函数在原点χ=1，不能声称整个E4支撑都在W内。a与Q/L每分量全线C∞时，证明ρ/χ在真实punctured domain上C∞，实际P(t,φ)处χ=1的整邻域germ。

逐个真实横向坐标乘积证明|ZiZj|≤z₂²+z₃²，逐项用|c|≤1+c²给实际8项absEnergy≤8+Σ；于是对所有真实R>0点，不需a正/光滑/Q或L对称/外供系数界，得到

**`|χ(A+B)|≤2/25≤1/10<2`**，

其中A/B就是实际quadraticAmplitude a Q/L。ρ的分母由实际a与Σ构成；界不是新结构字段或控制假设。

## 2. W=0补集上的真实零邻域与全域光滑性

在R>0且W=0处，实际radius decomposition给q²=1。只用q²的实际连续性和普适ρ²≤1/100，证明整个邻域q²>1/2>ρ²，因此**χ在整个邻域恒为0**；这条germ不要求a/Q/L光滑。定义实际

**`Tube.metricField=g0+χ • doubleCoframePerturbation(A,B,θ+,θ−)`**。

W内改写为真实g0+χ(quadraticMetricField−g0)，用已验各项C∞；W补集用真实χ0邻域给field=g0邻域，再调用ContDiffAt.congr_of_eventuallyEq。由此对a/Q/L的明确全线C∞数据证明field在**整个R>0**的实际C∞，并未声称原angular共向量在W=0处本身光滑。

同样从真实χ1邻域证明每个实际P(t,φ)处新field与未截断quadraticMetricField的**整邻域相等**，不只是点值相等。

术语校正：在R=1紧坐标切片内，W=0为z₀=z₁=0、z₂²+z₃²=1的**一整条S¹**。旧文“极点”仅指角向图失效集合，不能理解为两个点；本阶段真实零邻域证明覆盖其全部。

## 3. 由定量界构造实际全punctured LorentzMetric

W内实际metricField等于DoubleNullUpdate.updated，实际振幅为χA、χB；上述已证界给−2<χA+χB<2，原实际T/S unit与正交数据来自已验径向度规。真正调用已验Lorentz/时间方向定理，证明新field为Lorentz、T=X实际timelike，以及对每个非零新causal V，**g_new(T,V)<0 iff radialU(V)>0**。W补集以真实零germ得到g_new=g0，再由真实g0计算证明同样结论。这些逐点代数结论仅要求a>0，无Q/L光滑或对称输入。

`Tube.metric` 的实际5字段为：U=**整个原punctured domain**、其真实开性、真实field、前节C∞、本节真实Lorentz证明。完整构造数据仅为a/Q/L各分量C∞与∀t a(t)>0。实际P(0,0)证明其U非空；T=X在同一U的真实连续性另外给出。没有外供接收N、连接、Ricci、因果core或完整性字段。

与前阶段局部quadraticDomain不同，这个实际U包含**完整unitSliceCoords**，包括全部W=0圆；root-only消费者实际检查该集合包含。这里尚未构造新LorentzSpacetime/其own atlas、紧嵌入超曲面图或全部几何入口，不把坐标集合包含偷换成这些结论。

## 4. 消费真实germ计算新度规曲率

`RadialWarpTubeCurvature` 对这个同一构造M，用已证χ1真邻域给实际定义germ，实际P∈M.U来自原domain成员。公开actual 0/1metricjet接触、actual tidal矩阵、actual null Ricci及**每个轴点上任意v**的Ricci差：

**K(P)=C(t)Id+[Q(t)+Q(t)ᵀ]/[2a(t)²]**，
**Ric_new(k,k)=2C(t)+traceQ(t)/a(t)²**，
**Ric_new(v,v)−Ric_0(v,v)=traceQ(t)θ+(v)²+traceL(t)θ−(v)²**。

这里v任意，不要求causal或Q/L对称；P是全部P(t,φ)，**不是时空任意x的曲率公式**。通用接口中的外供N/germ/hN均由此实际构造消去，不输入curvature provider。未把点上公式称为新时空沿线fullparallel或实际完整测试族的证明。

## 5. 保留实际参数集的域限制

`LorentzMetric.restrictDomain M V hV hVM` 对明确定义的开V⊆M.U保留**完全相同的实际全函数g**，只把U改成V，smooth/lorentz由真实限制得到。实际g/Γ/riem/ricci/covD的函数字典均证明。

对任意原I证明：限制后的实际IsGeodesic G I iff 原M.IsGeodesic G I且∀s∈I,G(s)∈V。对原M实际maximal G/I，**另要求整个原I的真实像属于V**，才证明限制后同G/I仍maximal；任一限制域内的扩张也是原M扩张。没有预设I=R，也没有反向宣称任一限制后maximal仍是原域maximal。该结果仅为坐标metric层，新的spacetime carrier与properD转移仍需独立处理。

## 6. 真实验证命令、公理与消费者

所有命令由root通过唯一互斥 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行运行。最终3run FINISHED、八字段STEP_MANIFEST真实rc0、外部integrity PASS，统一919项source pre/post/current一致，manifest SHA **`c9d6c7df4bd84c3fb72437a54f18748ba9ab14eb5f228dce553fe449d86809b9`**。

| 最终run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage19_root_r1 | lake build SingularityLab | rc0，9371jobs，integrity PASS |
| tidal_stage19_consumer_r1 | lake env lean -DautoImplicit=false audit/TubeGlobalMetricCheck.lean | rc0，944实际types/axioms、73 examples，integrity PASS |
| tidal_stage19_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/TubeGlobalMetricCheck.lean | rc0，666files、0 findings，integrity PASS |

仅import SingularityLab的消费者保留60旧examples并新增13个，实际消费振幅界、support的R>0、W0真germ、全U光滑、axis真germ、新Lorentz/future、全unitSliceCoords包含、实际∃M且U/domain/nonempty/field/全axis null Ric、实际K/任意v轴点Ric，以及保留任意I与真实hmem的restriction/maximality。全部944公开声明实际公理并集恰为 `{propext,Classical.choice,Quot.sound}`。旧60中包含Stage18局部新S的负6矩阵→实际共轭点消费者；**不把它算成新Tube.metric上的物理消费者**。

增量PASS：tidal_tube_scalar_restriction_r2(8872jobs)、tidal_tube_bound_r2(8872)、tidal_tube_metric_r1(8880，实际同时编译Glue/Metric)、tidal_tube_curvature_r1(8882)。失败历史原样保留：scalar/restriction r1的finite sum括号语法；bound r1的Fin constructor归一/abs_add_le API/0分支算术；glue r1的preimage Ioi包装、glue r2的零scalar CLM simp匹配。通过明确change到真实坐标/标量后修复，以新tag验证。没有sorry/admit/new axiom或未导入文件冒充闭合。历史txt始终NOT COMPILED，不回写已验字样。

## 7. 接续与明确开放项

接下来以此实际global metric的own carrier构造LorentzSpacetime、实际非空/connected、同一实际完整null/真实fullparallel与C²矩阵消费者，证明新carrier的实际完整紧切片及嵌入图/类空切空间。固定最终Q/L profile与控制函数的正则性、全axis allcausal Ric<0、Good开性/同分量/gates、ALL complete族N/双族实际非空、同null负L1+已证负矩阵及¬NewFixed依旧OPEN。此参数化构造不是最终固定G2见证。

G1 quotient/任意parallelframe/affine±与G3新N冻结/旧条件蕴含/TL全称和三原量词入口到primaryCore/有限端点仍OPEN。Borde原文全文UNKNOWN/PRIMARY_ACCESS_OPEN不变。新最终隔离干净/fresh全部依赖V待G1/G2/G3数学闭合后才执行；原ABV验收不替新V，new goal ACTIVE。

最终独立复核 **SUPPORTED**：`logs/tidal_g2_stage19_independent_review_20261125.md` SHA `d3eab612ecaa3e768fec8ff419c4c1d4b0c6671701013bbdb1c13872c1dbb7e1`，snapshot `040a23afb5965271f744439f9315022e402ae6740e4424faad1e3054b4320769`，readback `eb7d6ca474bf4adc7483cf43d6bb21cafd3170c74e62d6c519c16ffef9933ddd`。其独立封存覆盖919项源码/真实回执、944实际type/axiom、73消费者；不绑定封存后root报告，报告实际SHA由阶段receipt单独绑定，不回写独立历史。
