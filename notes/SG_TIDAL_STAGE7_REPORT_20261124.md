# G1 第七阶段：同一实际完整光线上的物理分离与共轭点

2026-11-24。**新 goal ACTIVE；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。** 验证基线 `singularity-lab@0fcdd0ebef721b72ed3ec1a5472d7a4d7e2c6cd9`。五个新生产模块556行/58源码公共声明，累计24模块2924行/295声明全部进入生产根。全部实际类型/假设/公理在 `logs/tidal_stage7_public_declarations_20261124.json`；本阶段已闭合实际平面波例的主要证明链，未闭合一般frame/quotient/affine/reflection或全局G2/G3。

## 1. 实际曲线、最大域、法向标架

`Geometry/BrinkmannWaveAxis` 的通用构造只要求实际2×2 profile K的每个分量为C∞。同一 `anisotropicSpacetime K hK`、同一真实metric和实际preferred chart的桥接，给出实际gA、covDA、ricA和atlas metric读取；它们没有新建独立控制时空。曲线明确定义为 `axisCurve(t)=t∂u` 和 `vLine(p,t)=p+t∂v`。

`isGeodesic_axisCurve` 由真实Γ_axis=0和真实两阶导数证明中心线为affine geodesic；`isMaximal_axisCurve` 证明其真实最大域为univ。`isGeodesic_vLine`、`isMaximal_vLine` 以真实Γ(a,∂v)=0证明每个p的全线结果。这里D=ℝ是**这些显式例的已证结果**，不是任意时空或G3最终定理的外加完备性假设。`axis_future_null`、`vLine_future_null` 分别给每点非零未来CCone和真实metric null等式；未来性来自同一τ，中心g(τ,∂u)=−1/2、v方向为−1。

`axis_parallel_const` 从真实covDA/Γ_axis证明每个常值向量场沿中心线平行。由此 `axis_nullFrame` 构造真实 `l=∂v,e₀=∂x,e₁=∂y` 的完整parallel null frame，逐项证明null/cross−1/perp/orthonormal。`axis_tidalA` 只额外要求K对称，将真实Riemann收缩识别为同一K(t)；`axis_ricA` 不要求对称，真实Ricci收缩等于trK(t)。未把frame、tidal、Jacobi或共轭作为输入字段。

## 2. 真正一般性失败，不可当G2

`Geometry/BrinkmannWaveNonGeneric` 只保留K分量C∞假设。由已验实际R(a,b)∂v=0推出真实 `tidalForm_ev_one=0`、`genTensor_ev_one=0`，然后证明 `not_isGenericAt_ev_one`、`vLine_not_generic`。公共 `not_causalGeneric` 消费同一S的实际最大vLine和未来非零null速度，反驳冻结的**全体最大因果线** genericity量词。

闭声明 `rotatingPulse_not_causalGeneric : ¬ rotatingPulseSpacetime.CausalGeneric` 证明该具体各向异性finite-pulse spacetime确实失败于这个H谓词。不是只断言一个平行坐标方向，也不是缩小domain或仅验证complete子族。它是G1控制例，不能充当要求H的G2全局严格性实例。

## 3. 同S、同γ的负L¹ Ricci、负矩阵与实际Jacobi共轭

`Geometry/BrinkmannWavePulseConjugate` 使用已证 `LorentzSpacetime.toC2_nullFrame_iff` 等桥，保留同一光滑S、同一carrier/metric/γ/domain，仅降低正则性。`c2_axis_nullFrame`、`c2_axis_tidalA` 是这些实际桥的消费者。

闭结果 `rotatingPulse_axis_ricA`、`rotatingPulse_axis_ricci_integrable`、`rotatingPulse_axis_ricci_total_neg` 证明**同一完整中心γ** 的真实C² Ricci密度等于同一Ktilde迹，真正Integrable且全实线总积分<0。`rotatingPulse_axis_negativeMatrix` 将同一实际tidalA送入预定χ、无量纲ω和原明确非零c的真实6×6积分矩阵，得cMc<0。χ/ω/c依旧在任何Jacobi解前固定。

**`rotatingPulse_axis_conjugate`** 直接调用一般公共 `LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg`，在同一实际S.toC2/γ/univ上输出 `∃t∈(-1,200π+1], IsConjugateAlong γ univ (-1) t`。一般定理内部构造point-source真实Jacobi场并用负指标强迫共轭；此例未预求Jacobi解、焦点或输入其存在性。`rotatingPulse_actual_negative_index` 另由一般physical cMc=indexForm恒等式得到同一预定六维物理场的真实indexForm<0。

`rotatingPulse_axis_fixed_density/fullLine` 首先给每个实screen unit e与每个C∞compact f的真实物理density/index非负和可积。下一模块将量词扩大到所有actual full-parallel unit normal fields。

## 4. 全部实际parallel单位法向场，允许任意切向分量

`Geometry/BrinkmannWaveParallelIndex.axis_parallel_eq_const` 用真实parallel ODE唯一性证明每个沿中心线全实平行场V都等于V(0)，没有假设场先验constant。`axis_indexDensity_const` 只要求Vᵛ=0、f为C∞，允许任意Vᵘ；使用真实covDA及Riemann坐标、g_riem_tangent证明物理density正好等于K(t)在真实transverse V上的指标。该quadratic收缩甚至不要求K对称，anti部分真实相消。

闭公共 **`rotatingPulse_axis_all_parallel_fixed_nonneg`** 的全部输入为：V是真实S.toC2沿γ/univ的parallel场；∀t g(k,V)=0；∀t g(V,V)=1；真实f:C∞且HasCompactSupport。证明先由perp得到V(0)ᵛ=0，由unit得到transverse V(0)实单位，再使用上项真实density恒等式和已验全称矩阵下界。结论同时为真实physical indexDensity Integrable及其全实线积分≥0。既覆盖所有单位screen方向，也覆盖任意constant null-tangent component；没有只测试两轴或样例f。

`rotatingPulse_parallel_unit_normal_nonempty` 明确以实际e₀场给上述全称normal family的真实非空见证。这里“parallel”是**实际完整切丛的full parallel**；V+ρ(t)k在ρ时变时通常不full-parallel。该任意时变lift的physical gauge/index不变性仍需一般证明，不将当前结果扩称已完整构造quotient connection。

## 5. 未截断旋转度规和主要公共消费者

`Geometry/BrinkmannWaveTidalControls` 从实际分量C∞证明定义 `rotatingProfileSpacetime`，其真实中心潮汐为rotatingK，真实Ricci为−2/5。`rotatingProfile_axis_conjugate` 也使用先定finite cutoff/负六矩阵，调用同一一般共轭点定理。`rotatingProfile_physical_whole_periods`、`rotatingProfile_physical_period_average` 把原矩阵平均真正提升为该实际γ上、预定未截断物理场的平均 **−3/80**（平均定理需n>0）。该原V的周期端点非0，未由其负均值直接作端点0共轭推论；实际共轭仍通过已证明的finite cutoff。未截断profile的常数负Ricci不作为L¹例。

主要闭公共声明 **`SingularityLab.Geometry.BrinkmannWave.rotatingPulse_actual_null_control`** 无外部参数，合取同一具体pulse S/γ的：actual maximal domain univ、处处未来非零null、真实Ricci L¹/负总积分、对所有actual parallel unit normal V及所有C∞compact f的真实index可积/非负、原c的actual六矩阵负、真实Jacobi共轭点、以及该S的¬CausalGeneric。此为实际控制定理，不是P07PlusGoalWitness、H∧N实例或全局不完备定理。

## 6. 生产根、真实类型/公理、命令与退出码

最终r2三个run全部FINISHED/真实rc0/结构完整性PASS，pre/post逐字同一855项，统一SHA256 `1dba17eb7502cf8070c4921d1e61f8b1cac5d137c6881e48ac4043a0626618eb`：

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage7_root_r2 | lake build SingularityLab | 9319jobs，rc0 |
| tidal_stage7_consumer_r2 | lake env lean -DautoImplicit=false audit/C2BrinkmannPulseControlCheck.lean | 295真实类型/公理及8消费者，rc0 |
| tidal_stage7_scan_r2 | python3 -I scripts/sg_abv_source_scan.py audit/C2BrinkmannPulseControlCheck.lean | 614文件、0 finding、rc0 |

根消费者只import SingularityLab，从实际control theorem提取maximal、真实L¹/负Ricci、全称normal Q、实际conjugacy和¬generic；另外消费normal family非空及真实physical −3/80平均。不是仅打印新名称。295条公理闭包均为 `{propext,Classical.choice,Quot.sound}` 的子集。完整实际类型清单SHA `15faf7cf8909ec2ee23f23151040ec6c198e5453c9a8a5468d81e80a48f51940`。

增量成功包括axis_r4、nongeneric_r1、pulse_conjugate_r2、parallel_index_r3、controls_r3；所有早期失败原样保留。Axis曾有one_smul/父实例、隐藏gA/covDA时间求值、constant-fieldΓ点推断、tidal metric alias等问题，已用显式HasDerivAt/convert修复；Control root_r1在非空族orthonormal simpa失败，改为convert后完整r2重验；没有覆写旧run。保留真实style warnings；单一项目flock串行检查，未升级工具链或重建Mathlib。

最终独立范围/阶段receipt另见 `logs/tidal_stage7_checkpoint/receipt.json`；本阶段不是最终隔离干净build或whole-root fresh。原ABV完成回执不替代新V。

## 7. 明确余项和直接接续

G1：补一般C² actual quotient屏幕及physical index对任意时变ρk的gauge不变性、任意parallel frames的O(2)常矩阵/代表关系、真实域D上affine平移正负缩放/时间反射、固定χ的三谐波反射与矩阵congruence。书面计划 `notes/SG_TIDAL_COMPATIBILITY_PLAN_20261124.md` 已给 `Khat=α²K∘ϕ`、升序interval指标因子|α|、反射Rω及`Mhat=|α|FᵀMF`，但是**没有新增这些兼容性Lean声明**。仍须将实际六函数物理提升的injectivity/维数与这些一般接口逐项消费；不把当前具体例改称完整G1。

G2：`notes/SG_TIDAL_G2_MODEL_20261124.md` 的穿孔R⁴/S³、actual Good同component/compact carrier/双门模型仍为解析计划；同一真实度规/曲率/affine clocks、所有最大causal generic、全部complete TL/null族N、两类非空、负L¹-null+negativeM/¬NewFixed均待Lean。当前Brinkmann例的已证失败谓词为¬CausalGeneric，不能代此全局实例。

G3：N按同一actual initial carrier分支的书面量词候选保留，生产定义仍未冻结。必须证明TL六测试在真实三维normal中的消费者、旧NewFixed⇒N、shape/Robin边界与全部cone generators预算、compact支核心、三支和时间对偶、实际最大G/D有限未取到端点；不可附加GH/非紧Cauchy或把结论藏入N。

V：待G1/G2/G3全部数学闭合后，才同一提交做isolated clean root build/full fresh/import+类型与值依赖/placeholder/axiom最终审计。文献比较继续区分单线分离与global applicability，Borde原文、KR piecewise bridge等原OPEN边界不删。

当前无liveLean或未修编译失败。下一步一般gauge/frame/affine/reflection。固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474，root独占validator，只本项目；未知未跟踪内容保留。自动三份交接和提交后真实HEAD/dirty另存。
