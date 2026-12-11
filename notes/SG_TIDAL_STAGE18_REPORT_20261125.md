# Stage18：实际开域时空、任意向量Ricci差与同线平行标架/六维消费者

2026-11-25 +08。**本有界阶段根构建、真实类型/公理消费者、源码扫描均通过。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保留；此阶段增量回执不替代新最终隔离干净/fresh验证。实际测试HEAD `041cf68bf4a6a2b63a11f99b6522d28e61e0e73c`，checkpoint及提交后状态另外绑定。

新5模块604行69公开声明（包含命名instances），累计70模块7643行874公开声明全部入根；本阶段另有1个private C²辅助，不计公开。实际完整类型/全部参数与假设/每项公理见 `logs/tidal_stage18_public_declarations_20261125.json`，SHA `1801fa412c8287c161eacd36d735829fa56e454ab90a5fda22b08d8722373e8a`。

| 新模块 | 行 | 实际源码SHA256 |
|---|---:|---|
| OpenMetricSpacetime | 82 | `0b1a247cb662d3f377dbee7a981eb3fac5ad79e16296b6e09b7ae7c27fee0928` |
| OpenMetricCoordinates | 72 | `fdcec89c511a8d06088ea5d04ff1a6956675242b24fabcfc8614f68ba9411718` |
| RadialWarpQuadraticRicciAll | 180 | `24e047cf10552c7ffa6dd60c95079c5e15a0d13fe13e3d5ab5b05a4d456b0f9e` |
| RadialWarpLocalQuadraticSpacetime | 130 | `600b6929fbdc1463dd5b26084de5caf85ce4f4aae456ab1aa40d3d43088f6276` |
| RadialWarpLocalQuadraticFrame | 140 | `e10538a2eca9af97f35db52367ea3ddf152dcfc64318d6d6839e780e19b7e06c` |

## 1. 同一非空开域的实际时空

`OpenMetricSpacetime` 取实际 `M : LorentzMetric E4`，载体**正是** `{z // z∈M.U}`；E4只表示既有四维坐标空间，不把M变成Minkowski平直度规。拓扑/T2/第二可数从实际subtype取得。明确保留 `[Nonempty (Carrier M)]`，因为所用open embedding到partial homeomorphism API需要非空。唯一图为真实包含映射，source=univ，**target=M.U**；atlas只有此图，实际换图在M.U邻域等于id，先证邻域相等再求真实fderiv=id。

实际时空工厂另需 `T:E4→E4`、`ContinuousOn T M.U` 及逐点**实际M.g(T,T)<0**。metric、timeField、metric兼容、timelike、连续性和时间方向兼容均在同一对象构造。没有连接性、完整性、共轭点或任何全局因果结论字段。

`OpenMetricCoordinates` 给真实met/g/timeAt/IsFutureVec/ricci/gA/vel/ricA字典；项目没有虚构的S.g或S.ricci方法，真实表达使用 `(S.met x).g (chartAt E4 x x)` 及相应ricci。**对任意原参数集I**证明S.IsSpacetimeGeodesic G I当且仅当M.IsGeodesic (val∘G) I；未把I设成R，未转移properI最大性。整函数rep(chart) G V=V后才求导，真实covDA=derivV+实际M.Γ(valG)(deriv(valG))V，ParallelAt的真实可微与协变导数零两部分均保留。

## 2. 从实际Riemann到任意v的Ricci差

`RadialWarpQuadraticRicciAll` 使用Stage16实际quadraticAmplitude的**真实二阶Frechet导数**定义H，不输入Hessian/curvature provider。其k、l两侧导数槽消失及screen Hessian=Qij+Qji由真实横向坐标与已有实际二阶导数公式证明。

在同一实际P(t,φ)，假设实际a全线C∞、a>0、Q/L每分量全线C∞，**实际接收LorentzMetric N、真实定义germ `N.g =ᶠ[𝓝 P] quadraticMetricField a Q L`、真实P∈N.U**。实际0/1jet、实际D²g差、已验actual Rm_sub_of_firstJet给Rm(U,v,v,Z)变化。k/l交叉项实际为0；screen对角变化为Qii·θ+(v)²+Lii·θ−(v)²。

用真实g0的null-dual基与实际dim4，对真实线性算子 `N.riemOp−M.riemOp` 调用dual_trace；两个null交叉项各带**负号**且都为0。真实0阶metric接触识别外层配对，得到

**`Ric_N(v,v)−Ric_0(v,v)=traceQ·θ+(v)²+traceL·θ−(v)²`**。

**v任意**，不要求v causal/null，也不要求Q/L对称。额外a⁻²只在特化规范k、θ+(k)=1/a时产生。真实N/germ/hN在通用定理输入中未删除。

## 3. 构造局部时空与实际完整null测试族

`RadialWarpLocalQuadraticSpacetime` 实际载体为前阶段已构造 `quadraticLocalMetric` 的自己开域；与旧裸径向Carrier不同。实际P(0,0)证明nonempty instance；实际振幅和界由定义域保证，`updated_time_self`给时间场T=X的真实g_N(T,T)<0，实际连续性也证明后传入工厂。

`quadraticLocalMetric_ricci_all` 用这个构造N直接消费通用Ricci差，**消去外供N/germ/域成员**：germ为真实定义rfl，所有P实际成员已证。a/Q/L的明确C∞与a正仍是函数数据假设。

额外∀t,1≤a(t)时，实际积分时钟和其逆给 `completeQuadraticNull`，值为既有实际nullCircleCoords，但每个值都以**新metric的真实域成员证明**提升到新载体。原实际affine方程经同I字典证明新S.IsSpacetimeGeodesic γ univ；因实际整条γ已构造在域内，才推出其maximal univ。不是给任意最大域D预置R。实际非零/future/null条件给新S.CCone和原冻结 `P07PlusSpec.IsCompleteNullLine`，因此明确证明此**局部新时空**完整null测试族非空。新同线实际ricA公式及sameS.toC2公式均给出。

## 4. 实际平行标架、潮汐矩阵与一般矩阵消费者

`RadialWarpLocalQuadraticFrame` 先对任意真实沿线V/W证明新旧gA相等，对任意V证明新旧covDA相等。后者仅使用真实零阶/一阶metric接触推出实际Γ相等；没有对单点Γ相等式求导。两个载体的坐标函数及实际速度相等均显式处理。whole rep=id及covDA字典证明ParallelAt当且仅当；因此转移原已显式计算的l/e全平行性。真实九字段 `IsNullFrameAlong` 包含同一新γ的actualgeo与全部实际Gram关系。

实际二阶曲率公式随后给

**`S.tidalA γ e(s)=C(τ(s)) Id+[Q(τ(s))+Q(τ(s))ᵀ]/[2a(τ(s))²]`**，

并真正调用actual tidalA_trace_null得到 **trace(actualK)=actualRicA**。sameS.toC2 fullframe/tidal字典也已证明。

公共 `completeQuadraticNull_conjugate_of_prescribed_matrix_neg` 直接调用一般 `c2_null_pair_of_prescribedTidalSixMatrix_neg`。其全部额外假设为实际u<v、事先给定δ/ω、0<δ<1/2、**上述实际K形成的预定6×6矩阵存在负方向**。输出同一真实新S.toC2/γ/univ上u到某t∈Ioc u v的实际IsConjugateAlong。hneg是透明有限维控制条件，本阶段**未证明最终特定Q/L满足它**；未把焦点/共轭点/端点结论藏进结构，也未用此conditional消费者宣布G2完成。

## 5. 命令与真实回执

root经唯一互斥 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行验证。以下最终3run FINISHED、八字段STEP_MANIFEST真实rc0、外部integrity PASS；同一912项pre/post/current字节一致，manifest SHA **`89677145c321450a2e53de3a2656ef2ed2eb2e5a10d057406bae9ff8130d4d56`**。

| 最终run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage18_root_r2 | lake build SingularityLab | rc0，9365jobs，integrity PASS |
| tidal_stage18_consumer_r2 | lake env lean -DautoImplicit=false audit/OpenQuadraticSpacetimeCheck.lean | rc0，874 actual types/axioms、60 examples，integrity PASS |
| tidal_stage18_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/OpenQuadraticSpacetimeCheck.lean | rc0，660 production/audit files，0 findings，integrity PASS |

只import SingularityLab的audit保留47旧examples并新增13个，实际消费任意I geodesic、实际Γ/covDA、带真实N/germ/hN的任意v Ricci及构造N版本、实际max/null/nonempty/Ric、fullframe/C²/tidal和**新矩阵⇒实际共轭点路径**。全874公开声明公理并集恰为 `{propext,Classical.choice,Quot.sound}`。不是隔离干净构建或fresh全依赖验证。

增量PASS包括open_metric_spacetime_r2(8729jobs)、open_metric_coordinates_r2(8876jobs，含RicciAll)、local_quadratic_spacetime_r1(8882jobs)、local_quadratic_frame_r2(8883jobs)、local_quadratic_matrix_consumer_r2(8957jobs)。历史失败全部原样保留：open工厂r1的parameterized Coe/API、coordinates r1与combined r1错误方法名、frame r1时间场proof透明度/字段名、matrix consumer r1缺Matrix notation、stage18 consumer r1缺audit namespace。实际修复后以新tag重跑；root_r1本身PASS，audit字节修复后另用root_r2冻结同最终manifest。

三模块独立复核已通过，报告 `logs/tidal_g2_stage18_three_module_independent_review_20261125.md` SHA `aa1f3758b9ef1a4cc6efb9ed10ce38d08dbef8b66f02860620281a48b6e6f8d1`；它仅覆盖前三模块/909项增量，不能冒作后两模块及最终912项的独立回执。最终独立复核另登记。

## 6. 明确未闭合项

局部U仍排除S³的circleSquare=0点；没有声称保留全紧切片、connected或最终固定G2实例。全局tubeχ与极点补集的真实零邻域gluing、固定Q/L的正则/allcausal Ric、Good开性及同component、全S³实际嵌入、gates、ALL complete族N和双族实际非空、同一null负L1/负矩阵及¬NewFixed均OPEN。G1 quotient/任意parallelframe/affine±与G3新N冻结/旧条件蕴含/TL及各原量词几何分支到primaryCore/有限端点仍OPEN。Borde原文全文UNKNOWN/PRIMARY_ACCESS_OPEN不变，不用二手内容补量词。只有G1∧G2∧G3∧V全闭合才完成新goal。

最终独立复核 **SUPPORTED**：`logs/tidal_g2_stage18_independent_review_20261125.md` SHA `fdecc7521d01b13d11958b5efe3f074772786c48c5d8f877f82143aa61fd065e`；snapshot `5471bef1f574e75e2ae4764325598c064d1afa84fafc48a72fd81afaa7d7d148`，真实readback `aa7173af45336c141d51bd11a74f64a487d01d240594891339e11d064f2d800c`。该复核逐条匹配874实际type/axiom与60消费者，核对完整912项及3最终run，支持本有界阶段；不把透明hneg控制条件、局部angular域或Stage19未编译txt算成最终G2/H/N。
