# Stage17：真实双null扰动Lorentz性、局部接收度规与实际完整null

2026-11-25 +08。**本有界阶段根构建、实际类型/公理消费者、源码扫描全部通过；独立复核另附。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保留，不作为新最终V。测试基线HEAD `f1f192101978b06fb10311b01ba2ae44c4bc4bc4`；checkpoint另以实际post回读绑定。

新5模块585行60公开声明、1个private sqrt辅助；累计65模块7039行805公开声明全部入根。完整真实类型/全部假设/公理在 `logs/tidal_stage17_public_declarations_20261125.json`，SHA `2ff23d89c5278bd7f050b8533105f2163a3f60d03bb024a3630b8d4f77f56084`。

| 新模块 | 行 / 公开声明 | 实际源SHA256 |
|---|---:|---|
| DoubleNullMetric | 206 / 25 | `48e1cff7b2fa57f61f2863398c6b15c6c8428ba7a478392c4c75bb204de25318` |
| RadialWarpAngularVector | 115 / 14 | `244c8536122646ba60873862fae8975b9600b75fa32d4fcf4bb85c826bf15ac1` |
| RadialWarpQuadraticRicci | 75 / 3 | `b27689eae88008c724a88b8891ca3b6440efbbbd46985193d4620230a05fe62d` |
| RadialWarpLocalQuadraticMetric | 121 / 12 | `89bfbb68c51b62cbab6805f4e88a893809dce3d54b045c98fadc40d10210b167` |
| RadialWarpLocalQuadraticNull | 68 / 6 | `ce29d1e407008d7f1f463a23aa6a6315b939b2ef5d3879b6b3a5227427f4a583` |

## 1. 从实际残量证明Lorentz和时间方向

`DoubleNullMetric` 使用实际CLM形式b0与实际T/S，给定原b0 Lorentz、b0(T,T)=−1、b0(S,S)=1、b0(T,S)=0。定义真实θ±=(−b0(T,·)±b0(S,·))/sqrt2、真实updated=b0−Aθ+²−Bθ−²；没有输入新metric/Ric/curvature结论。

令u=−b0(T,V)、e=b0(S,V)、W=V−uT−eS、c=1+(A+B)/2、d=1−(A+B)/2。实际展开并证明W⊥T/S和实际恒等

**`updated(V,V)=P+2u·updated(T,V)`**，`P=b0(W,W)+c u²+d e²`。

只需 **−2<A+B<2**，真实c/d>0；原Lorentz形式的`pos_of_perp_timelike`给W平方非负，分u/e零与否从实际V≠0推出P>0。P正性不是结构输入。updated(T,T)=−c，updated(T,V)=0时updated(V,V)=P>0，真正构造原定义要求的Lorentz witness T。没有增加A−B界或FiniteDimensional假设。

对实际非零updated-causal V，由该恒等式推出u·updated(T,V)<0，故

**`updated(T,V)<0 ↔ −b0(T,V)>0`**。

这些是完整代数证明，非假设性的稳定性字段。

## 2. 实际径向角向量与真实Ricci

在真实W={circleSquare>0}定义实际S=sqrtR/(a(t)sqrtcircle)·(−X1,X0,0,0)。`RadialWarpAngularVector` 对该点a(t)≠0证明真实g0(S,S)=1、g0(T,S)=0和**η=g0(S,·)**；对a全线C∞且全线正，S在W实际C∞。辅助向量/系数/edot/circleForm逐项展开，不使用另一个内积范数、虚构R×S³图或未定义regularity。

`RadialWarpQuadraticRicci` 在Stage16实际接收N/定义germ/真实P∈N.U前提下，用真实零阶g接触搬运实际k/l/e六组point Gram。k-null实际从原规范k和真实g0计算；dim4用真实Minkowski.finrank_E4。真正调用 `N.ricci_null`，得 **actualRic_N(k,k)=trace(actualquadraticPointTidal_N)**，再由Stage16实际矩阵追踪，证明

**`Ric_N(k,k)=2C(t)+trace Q(t)/a(t)²`**。

不要求Q对称，不输入Ric/trace provider，不从此point公式自动声称N上的沿线parallel或完整性。

## 3. 构造接收度规，消去外供N/germ/域成员

定义真实

**`quadraticDomain = W ∩ {z | −2<A(z)+B(z)<2}`**，

A/B为Stage16实际quadraticAmplitude a Q/L。实际a/Q/L各分量全线C∞时，在W的真实continuousAt给该集合开性；没有偷用全E连续。所有实际P(t,φ)都在此域，因为两个真实振幅在该点为0，所以明确有实际非空成员P(0,0)。

在该域以真实quadraticMetricField为g、其实际C∞限制为smooth、第一节实际Lorentz定理为lorentz，**真正定义 `quadraticLocalMetric`**。它的参数只有实际a/Q/L与明确C∞/a正证明；没有外供接收N、曲率、端点或全局因果结构。

公开 `quadraticLocalMetric_tidal` 和 `quadraticLocalMetric_ricci_null` 以这个真实构造N调用前阶段消费者；全函数g的定义germ为rfl，P∈N.U由实际point成员定理证明。输出真实

**`K=C Id+(2a²)⁻¹(Q+Qᵀ)`**，**`Ric(k,k)=2C+traceQ/a²`**。

真实field的Lorentz性和future iff actualradialU>0也逐点用于该域。a/Q/L的C∞及a>0仍是透明函数数据假设；**最终特定Q/L控制系数与global cutoff的正则性尚未证明**，不将参数化metric family说成最终固定G2实例。

## 4. 同一构造度规中的真实完整曲线

`RadialWarpLocalQuadraticNull` 另外输入实际∀t,1≤a(t)，以既有actual积分时钟/逆和actualnullCircleCoords为同一坐标函数γ。其真实像P(τ(s),φ(s))对所有s都属于新接收度规实际U；整条真实0/1jet接触给实际Γ相同，再调用已验 `IsGeodesic.of_firstJet`/univ特例，证明actualN.IsMaximalGeodesic γ univ。

同时证明actualN.g(γ′,γ′)=0、真实γ′≠0、**actualN.g(T,γ′)<0**和同一实际曲线上的actualRic公式。这里future是明确时间场T=X的真实标量判据；尚未包装成新的LorentzSpacetime.IsFutureVec或P07Plus完整test。

**此曲线的实际最大参数域univ由真实clock和forall s的新域成员构造证明**。没有将任意maximalD预设R，也未把properI的最大性从旧度规直接转移。两套metric作用于同一实际坐标γ；新度规的真实affine方程已独立由firstJet消费确认，不以旧bare-model geodesic witness替代。

## 5. 精确边界与假设状态

| 内容 | 实际状态 |
|---|---|
| 原Lorentz b0、unit正交T/S、实际A+B界 | 通用代数输入；径向实例的unit/正交已证，界由实际定义域保证 |
| P正性、新Lorentz性、future iff u>0 | 已证明，不在输入字段 |
| 实际a/Q/L C∞、a正 | 明确参数；对最终控制Q/L的专门验证OPEN |
| 新actualLorentzMetric N、定义germ、point/whole-line成员 | 已由明确构造证明，无外供N |
| 此实际坐标γ的affine、null、非零、future标量、maxuniv及实际Ric | 已证明 |
| 新LorentzSpacetime/同载体atlas/C²桥、实际fullparallel、P07Plus test包装 | OPEN，未仅靠LorentzMetric冒充 |
| 全S³紧嵌入/Good/component/gates/全generic/全complete族N/双族非空/负L1+负矩阵/¬NewFixed | OPEN |

局部quadraticDomain⊆W，**W=0的S³点被排除**，因此不能声称完整紧S³已保留；该度规也没有本阶段已证的连接或全部H/N。这里Nloc指接收metric，不是尚未冻结的G3曲率谓词N。不能把这个局部构造当最终G2/HP定理。

## 6. 运行命令、真实退出码、消费者

所有检查由root经 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行运行。最终三run FINISHED、真实八字段STEP_MANIFEST的rc0、外部integrity PASS均核对；906项source pre/post一致且当前字节零差异，统一manifest SHA `a5564632385f49f44041670dcd48453190f9e851286c2cb808664850fb10a1c8`。

| 最终run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage17_root_r1 | `lake build SingularityLab` | rc0，9360jobs，integrity PASS |
| tidal_stage17_consumer_r1 | `lake env lean -DautoImplicit=false audit/LocalQuadraticMetricCheck.lean` | rc0，805实际类型/公理、47 examples，integrity PASS |
| tidal_stage17_scan_r1 | `python3 -I scripts/sg_abv_source_scan.py audit/LocalQuadraticMetricCheck.lean` | rc0，655 files、0 findings，integrity PASS |

root-only audit保留35个已验消费者，新增12个：通用actualLorentz/future、实际S unit/dual、实际P域成员、**构造∃实际N且U.nonempty/g为真实field/实际Ric**、新N实际tidal，以及实际max/null/nonzero/future/Ric曲线消费。公理并集恰为 `{propext,Classical.choice,Quot.sound}`；五新模块均真实入生产根。scope-only检查不称isolated/full-fresh/finalV。

增量实际通过：tidal_double_null_metric_r2(8870jobs，含两目标DoubleNullMetric与AngularVector)、tidal_radial_quadratic_ricci_r1(8873)、tidal_radial_local_quadratic_metric_r1(8876)、tidal_radial_local_quadratic_null_r1(8878)。失败历史原样保留：tidal_radial_angular_vector_r1的Fin tuple函数正则性，显式change到四个真实分量后修复；tidal_double_null_metric_r1仅plus标量分配，simp后ring修复。后续全部所述生产内容已由最终root/type/scan覆盖；历史NOT COMPILED txt不回写为已验。

## 7. 下一步

先按 `SG_TIDAL_OPEN_SUBTYPE_SPACETIME_API_20261125.md` 实现任意实际openU/nonempty/timefield的真实subtype spacetime工厂与同I/metric/velocity/covDA字典，不能自动复用旧Carrier或properD最大性。再真实globalχ tube支撑和W补集邻域零拼接，保全整个紧S³并构造固定Q/L系数的实际globalmetric；对实际完整中心线证明同一fullparallel、目标K/Ric、L1负总Ric及负6证书。Good开性/同component、嵌入、gates、全generic和全complete族N仍逐项证明。

G1 quotient/任意parallelframe/affine±，G3 N冻结/NewFixed⇒N/TL与各分支原量词到primaryCore和有限端点、Borde原文全文、新最终isolated clean/full-fresh V仍OPEN。原ABV验收不替新V；只有G1∧G2∧G3∧V全闭合才完成新goal。
