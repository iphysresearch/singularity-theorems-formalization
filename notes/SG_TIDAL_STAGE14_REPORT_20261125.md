# G2 第十四阶段：真实平行 null frame 与实际屏幕潮汐

2026-11-25 +08。**新goal ACTIVE；G1 PARTIAL；G2/G3/最终V OPEN。** 验证基线singularity-lab@a5693486d807c55b39d59e2c78af88aa2a630513。三个新生产模块368行39公开声明；累计49模块5430行637声明全入根。全部真实类型、全部假设和实际公理见 `logs/tidal_stage14_public_declarations_20261125.json`，SHA256 **ed7b5ff2756369fc7fd7bd000c5f3a49e7a601f50f4db6825dcadcb618886cec**。

## 新定义、定理及实际假设

仍使用阶段9–13同一实际径向g0、同一实际Carrier及actual完整null affine线γ=completeNullCircle。一般沿线定理的输入只有真实a:C∞及∀t,1≤a(t)；具体collarWarp的全部输入已由定义证明。没有输入frame、tidal、Γ、Ricci、Jacobi、genericity、全局核心或端点提供者。

记t=τ(s)、φ=angle(s)、A=a(t)、P=γ(s)、F=exp(t)m(φ)，实际k=γ′=αP+βF，α=1/(sqrt2 A)、β=α/A。`RadialWarpNullScreenPoint`定义actual横向坐标轴ev2/ev3、实际

`e_i=exp(t)/A·ev(i+2)`，`l=(A P−F)/sqrt2`。

用原actualg和真实u/q计算证明g(e_i,e_j)=δij、g(e_i,k)=g(e_i,l)=0、g(l,l)=0及g(k,l)=−1。点上纯双线性恒等式不要求a光滑；screen单位及cross=−1要求该点A≠0。actualRiemann定理使用实际C∞ a、∀t a(t)>0及由exp(t)>0证明的真实域成员。

公开nullPointScreen_riem从阶段11**actual constructed Riemann**逐项计算

`R(e_i,k)k=C(t)e_i，C(t)=(1+a′(t)²−a(t)a″(t))/(2a(t)⁴)`。

nullPointTidal是真实g(e_i,R(e_j,k)k)矩阵，公开nullPointTidal_eq证明它为C(t)·Id；没有自由输入的K字段。

`RadialWarpNullScreenParallel`先证明 **rep_chart_id: rep chart γ V=V** 对整个真实函数成立。它使用实际singleton atlas和trD_self，并非只用点上的rep_chartAt就对代表求导。covDA_coordinate随之把同一S的actual covDA精确读到实际deriv+actualΓ。

具体e/l均独立给真实HasDerivAt：

`e_i′=(1−H)α e_i`，`l′=[a′α+Aα+β]P/sqrt2，H=a′(t)/a(t)`。

l′的F分量用真实Aβ=α消去，未将l′错写为0。actualΓ计算给Γ(k,e_i)=(H−1)αe_i、Γ(k,l)=−l′。由真实可微性和actual covDA=0分别构造nullScreenField_parallel与nullCompanionField_parallel，得到**full parallel**，不是仅mod k平行。两条性质均证明在该真实完整曲线的univ上；不预设任意最大曲线D=ℝ。

`RadialWarpNullFrame`把已证actualgeodesic、两类fullparallel、null/null_l/cross/perp_k/perp_l/Gram九项组装为公开 **completeNullCircle_nullFrame**。字段全由上述定理供给，没有一个frame作为外部假设。

随后公开 **completeNullCircle_tidalA** 把pointwise actualRiem矩阵读到同一S.tidalA，得到

**`actual K(s)=C(τ(s))·Id`**。

公开 **completeNullCircle_ricA_trace** 真正调用既有actual tidalA_trace_null，以新构造的actualframe及真实rank4为输入，得到 **actual Ricγ=tr(actualK)**。这与阶段13实际仿射Ricci=(1+a′²−aa″)/a⁴相容，factor2来自actual二维screen，而不是外加迹条件。

c2_completeNullCircle_nullFrame及c2_completeNullCircle_tidalA消费实际smooth→C²字典，保留同一S、同一Carrier、同一γ、同一e/l和实际仿射尺度。没有另造C²控制对象或换时空witness。

## 入口、消费者与真实验证

三模块全import SingularityLab。最终三个互斥run：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage14_root_r1 | lake build SingularityLab | 9344jobs，rc0 |
| tidal_stage14_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpNullFrameCheck.lean | 637实际types/axioms、10消费者，rc0 |
| tidal_stage14_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpNullFrameCheck.lean | 639files、0findings，rc0 |

全部真实FINISHED/rc、八字段STEP_MANIFEST/pre-post清单与完整性由阶段receipt绑定，统一清单SHA从实际文件计算。637声明的实际axioms为标准 `{propext,Classical.choice,Quot.sound}` 子集。

只import根的10个actual消费者调用：整函数rep equality、actual covDA坐标字典、actualscreen parallel、actuall parallel、真实9字段frame、actualtidalA、actualRic-trace、sameS.toC2 frame、sameS.toC2 tidalA、具体collarSpacetime上的actualC²frame。不是只check名称或消费未导入文件。

增量point_r2、parallel_r2、frame_r2均真实通过。point_r1仅需0²化简/timeVector显式change/αα与α²的congrArg；parallel_r1修复tactic换行语法与过早unfold导致收缩式不匹配，改先证明真实u(k)/u(e或l)/q收缩再代actualGam；frame_r1需把actualmetric.g与其定义g的透明度等式以rfl收口。所有旧失败原样保留，历史三份*.lean.txt仍标NOT COMPILED，不因生产copy通过改写旧文档。style/unused warnings保留，无最终fresh/isolated V声称。

## 范围与后续

本阶段所有normalization/fullparallel/tidal/trace条件都由实际g0/γ证明；具体collar的a正则性/正下界也已证。但是它们仅属于**bare背景**，不转移任何结论给尚未构造的Q/L扰动/Good/gated时空。阶段13指定(S,G)的非L¹失败保留，不能用背景frame冒充最终G2实例。

下一步需要actual metric 0/1jet接触保持actualΓ、actual2jet差计算lowerRiem/screen修正的通用定理，再把真实coframe扰动和实际Q/L系数、cutoffs实现为光滑Lorentz度规。候选引理图 `notes/SG_TIDAL_METRIC_TWO_JET_INTERFACE_20261125.md` 尚非生产实现；同点Γ相等不能直接对等式求导，必须保留真实开域上的Koszul/metriccompat求导。

此后actualGood开域/同component、整个S³的actual嵌入载体、双门、全部最大因果线genericity、所有complete TL/null的N与各自非空、同一完整null的真实L¹负Ric/负矩阵及¬NewFixed仍OPEN。G1 quotient/任意frame常O2/actualD affine±反射与矩阵congruence，G3 N冻结/NewFixed⇒N/TL3normal/shape Robin/allcone/三支对偶/actual有限端点和新最终isolated clean/full fresh V保持OPEN。原ABV仍已验收、不代新V。固定Lean4.33.1/原Mathlib，root唯一串行validator，只本项目，未知untracked与旧失败保留。独立有界review/receipt/自动三note回读和checkpoint后绑定另存。
