# G1 第三阶段：所有固定单位方向的严格指标下界

2026-11-24。**新 goal ACTIVE；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。** 数学基线 `singularity-lab@e040ee45ba2694df4cb0bbbdb9f8da9bc038c553`；原ABV已完成记录保留。本阶段新增 `MatrixODE/ScalarPicone`（75行）和 `MatrixODE/RotatingFixedIndex`（197行），累计八生产模块1013行。全部90条源码公共声明均由同一生产根导出，并已实际打印完整类型/公理；下面有声明统计勘误。

## 新定义、定理和全部假设

`SingularityLab.MatrixODE.scalarPiconeFlux` 是实际 `(p/u)f²`，`scalarPiconeFluxPrime` 为其显式导数。`scalarPiconeFlux_hasDerivAt` 从真实 `u′=p,p′=q,f′=v` 及 u≠0 推导导数；`scalarPicone_identity` 给出真实平方/残差恒等式。

`scalar_index_coercive` 的全部输入为：六个真实实函数 u,p,q,k,f,v；∀t 的三个 HasDerivAt；∀t u>0；q、k、v全局连续；a≤b；f(a)=f(b)=0；区间每点 `κ≤(-q−ku)/u`。由真正FTC和积分单调性得

`κ∫_a^b f² ≤ ∫_a^b(v²−kf²)`。

残差是显式曲率/函数不等式，没有输入指标正性、Jacobi解、共轭点或不完备结论。其首轮证明的自动匹配未正确指定k，已改成显式 `(k t)`，真实失败r1与成功r2均保留。

`RotatingFixedIndex` 的所有新声明仍位于 `SingularityLab.MatrixODE`：

- `rotatingFixedPotential φ t=cos(2(t−φ))−1/5`，`rotatingUnitVector φ=(cosφ,sinφ)`。
- `rotatingUnitVector_exhausts` 从真实 e·e=1，经实际Complex.norm/arg证明每个实单位e均等于某个该方向；不只量化两个坐标轴。
- `rotatingFixedPotential_eq` 将同一 `rotatingK=D−Id/5` 的实际 e·Ke 收缩等同于上述相移标量。
- `rotatingFixedPhase_coercive`、`rotatingFixedUnit_coercive` 从上阶段真实正超解/导数/残差界推出：对每个实单位e、每个C∞实f及任何端点为0的闭段，`Q_K(fe)≥(2/161)∫f²`。
- `rotatingFixedUnit_fullLine_coercive`、`rotatingFixedUnit_fullLine_nonneg` 覆盖每个实单位e和每个C∞紧支撑f的**全实线**。证明由实际compact tsupport选有限端点；真实deriv f在该support之外也为0，指标密度的support真实包含于选段，使用实际interval/full integral等式，不把L¹前提暗藏。
- `rotatingFixedUnit_integrable` 独立证明上述真实指标密度 Integrable；没有利用非可积Bochner积分默认0。
- `rotatingFixedUnit_fullLine_pos` 加 f≠0，利用连续性/紧支撑和真实非零点证明 `∫ℝf²>0`，得到 **Q_K(fe)>0**。f=0只声称非负。

已证的是矩阵层未截断旋转profile；实际光滑各向异性平面波尚未构造。其 trK=−2/5 周期全线不L¹，不能将该profile本身称作所要求的有限负Ricci积分例。上阶段原始可变方向V的平均为−3/80，但V周期端点不为0；还没有负有限cutoff矩阵证书。

几何已验部分仍为同一实际C² S/γ/I、真实parallel null frame上 cMc=真实S.indexForm、同域非切向Jacobi共轭点，以及e+ργ′的pointwise潮汐/M不变。一般物理indexForm等式本身没有单独声明Integrable（任意w′可不连续），而实际六函数路径由C² tidal连续性和C∞χ/χ′确有真实可积性。任意parallel frame/O(2)、完整quotient connection、仿射及时间反射相容仍OPEN；没有假设D=ℝ、最终完备性、焦点/边界退出/core或非紧Cauchy/GH。

## 实际类型、声明清单勘误和验证

最终90条真实类型及每条公理为 `logs/tidal_fixed_public_declarations_20261124.json`。本次实际枚举先剥离属性再读公开声明，覆盖 `@[simp] theorem`。先前正则漏掉 `tidalEndpointCutoff_zero`、`tidalEndpointCutoff_one`：首阶段为**36个打印目标/实际38个公共声明**，第二阶段**71个打印目标/实际73个公共声明**，本阶段首消费者为88/实际90。它们的证明已被生产消费者间接使用，问题是清单统计，不是未获证命题。旧run/旧封存报告保留真实原文；本阶段r2明确补齐两条，不把旧88回执改成90。

统一835项清单SHA256：`58701b20c18f6580a5f9ea193912b574ced7e248cb33d7753734e74c42f027a3`。最终三个run全真实rc0、pre/post逐字同源、八字段manifest/FINISHED齐全、run外结构完整性PASS：

| run | 真实命令 | 结果 |
|---|---|---|
| tidal_fixed_root_r2 | lake build SingularityLab | 9303 jobs，rc0 |
| tidal_fixed_consumer_r2 | lake env lean -DautoImplicit=false audit/C2TidalFixedIndexCheck.lean | 90条全部类型/公理，闭包仅标准三公理 |
| tidal_fixed_scan_r2 | python3 -I scripts/sg_abv_source_scan.py audit/C2TidalFixedIndexCheck.lean | 598 production/audit文件、0 finding |

所有编译串行经项目单一flock，旧失败日志不改。阶段汇总 `logs/tidal_fixed_stage3_checkpoint/receipt.json`。独立有界语义复核 `logs/tidal_g1_coercivity_independent_review_20261124.md`，SHA `eb6e51a5316da79b9c534d3f6691a15843de57e17d7d5970884c797a3dbfccd6`；实际源/回执快照 `logs/tidal_g1_coercivity_independent_snapshot_20261124.json`，SHA `c633e2fd615909f15d86871c66d4cc3833d5ab6a1ba1994b3d6db58cf8ccc2ff`。其SUPPORTED只覆盖所审局部阶段，不是完整G1或新最终V。原ABV的隔离fresh不能作为新源码的fresh回执。

## 文献与G2/G3当前状态

一手比较矩阵 `notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md` 及 `logs/tidal_literature_source_provenance_20261124.json` 已保存Tipler/CE/KR/GS/FG/FK的实际读取证据和五份新原始PDF。该矩阵读取时ScalarPicone仍在开发；现在其C∞紧支撑下界已获上述Lean回执，但**piecewise-C¹/H¹、pulse及实际wave仍OPEN**，所以KR比较仍UNKNOWN。KR Prop3.3阈值含等号、端邻域各自不变号并选择内部ramp端点，不能仅凭固定最外坡道估计排除。Borde原文访问OPEN；CE通维下界字形待像素核对（四维适用无歧义）；Tipler/CE现有真实浏览器原文读取没有本地原PDF SHA。

FG/FK需区分双端complete测试与未来complete normal，保留实际初始θ、指数/多项式权重及符号；目标null负总Ricci本身不构成它们的统一失败证书。负L双潮汐/紧FLRWcollar/Good开域和双门G2仍是解析候选：未有同一实际S全部H/N、两测试族非空、负L¹完整null+负有限M及¬NewFixed；N尚未冻结，NewFixed⇒N/逆向反例和G3三支/对偶/有限最大端点均OPEN。不称新数学优先，不以plane wave代替G2。

## 直接接续的数学义务

1. 预定光滑cutoff与显式导数≤2：可取ρ=tidalEndpointCutoff(1/4)，由plateau证明 `J=∫₀¹ρ≥1/2`，定义 `F(t)=J⁻¹∫₀ᵗρ`。证明F∞、F=0/1在外部、0≤F≤1、0≤F′≤2。再取χ_L(t)=F(t+1)F(L+1−t)，L=200π；其plateau[0,L]、支撑[-1,L+1]、|χ′|≤2完全先定，不依赖Jacobi解。
2. 推导χV真实导数/指标密度和transition上界≤87/8；core均值给 `Q(χV)≤−(3/80)200π+87/4<0`，展示χ×1/cos/sin中的明确6系数。证明所选频率/scale的实际六函数线性无关，不能包含ω=0退化。
3. 完成a²+b²=1的finite pulse真实IMS、trace负L¹、全部固定测试非负、同一负trial，以及实际smooth anisotropic plane wave、完整中心null和真实parallel-v nongeneric线。
4. 相容性与G2/G3/V的原全部义务保持；不把局部聚焦或矩阵控制改称全局不完备。

本阶段无运行中的Lean进程或最小未修编译失败；下一步新模块建议 `MatrixODE/TidalBoundedCutoff.lean`（尚未创建）。固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474；只本项目。实际提交后HEAD/dirty/source回读见 `logs/tidal_stage3_post_checkpoint_readback_20261124.json`。
