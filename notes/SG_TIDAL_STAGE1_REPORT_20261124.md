# G1 第一阶段：实际有限潮汐矩阵与 C² 共轭点桥

2026-11-24。新 G1/G2/G3/V goal **ACTIVE**。G1 为 PARTIAL_PROVED，G2、G3、最终 V 均 OPEN。原 A∧B∧V 的验收保留为历史基线；其旧 fresh 回执不充作本 goal 的验证。

本阶段从分支 `singularity-lab`、HEAD `77340992a35d132fc48a3f59d4cb5e61de48df9c` 的实际无跟踪差异树开始。四个新生产模块共 431 行，36 条新公共声明，均已进入 `SingularityLab.lean`。源码模块为 `MatrixODE/FiniteTidalMatrix`、`MatrixODE/TidalHarmonicTests`、`Geometry/C2FiniteTidalConjugate`、`Geometry/C2TidalSixCriterion`。

## 已证明的接口和实际假设

1. `SingularityLab.MatrixODE.finiteTidalMatrix` 逐项定义真实有限积分。`finiteTidalMatrix_symm` 从 K 的实际对称性证明 M 对称；`finiteTidalMatrix_quadratic` 证明 c·(Mc) 等于实际 ∫(|V′|²−⟨KV,V⟩)，其中 V=Σcᵢφᵢ，V′=Σcᵢφ′ᵢ。假设仅为 K、φ、φ′ 在受测闭区间上的连续性；`finiteTestField_deriv` 独立证明它们的真实导数关系。
2. `tidalSixMatrix` 使用系数指标 `TidalSix=Fin 3×Fin 2`，`tidalSix_card` 证明矩阵阶数为6。三个标量函数为 1、cos(ωs)、sin(ωs)，s=(t−a)/(b−a)；两个屏幕坐标方向各取三者。矩阵内部使用 cutoff 的实际 `deriv χ`，没有独立任意导数输入。`tidalSixBasis_hasDerivAt` 给出含 1/(b−a) 的真正链式导数，`tidalSixMatrix_quadratic` 给出实际积分恒等式。
3. `tidalEndpointCutoff δ s=smoothTransition(s/δ)·smoothTransition((1−s)/δ)` 为明确 C∞ cutoff；已证明 0≤χ≤1、两端为0，以及 δ>0、δ≤1/2 时 χ(1/2)=1。δ<1/2 时有非空 plateau。试探函数/频率/区间参数不读取 Jacobi 解或焦点。当前只证明六个系数及6×6矩阵，未把 ω=0 的退化函数族称为线性无关；ω≠0 下的六函数线性无关证明仍待补。
4. `SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_conjugate_of_finiteTidalMatrix_neg` 从实际 K=`S.tidalA γ e` 的负矩阵证书，构造同一 γ/I 内的 Jacobi 场，a<t≤b、J(a)=J(t)=0、D J(a)≠0，且某个屏幕分量非零、D J(a)不在 span(γ′(a))。点源 Jacobi 列由既有真实 C² ODE 初值定理在证明内部构造；不是前提或结构字段。
5. `c2_null_pair_of_finiteTidalMatrix_neg` 给标准实际 `S.IsConjugateAlong γ I a t`。`c2_null_pair_of_tidalSixMatrix_neg` 与 `c2_null_pair_of_prescribedTidalSixMatrix_neg` 将该定理直接消费于上述六个固定谐波函数和明确 cutoff。

几何对象共有假设：E 有限维实赋范线性空间，X Hausdorff、第二可数、具有相容无边界光滑图册；S 是真实 `LorentzSpacetimeC2 E X`，finrank E=4；γ/I 为实际仿射类光测地线，l/e 是实际平行 null frame；a<b，Icc a b⊆I。一般有限族版本要求逐项真实导数、导数在闭段各点连续及两端为0；六谐波版本由明确 C∞ cutoff 证明这些条件。额外唯一负性输入为 ∃c,c·Mc<0，这是所要检查的曲率积分条件。没有最终完备性、D=ℝ、Ricci正号、genericity、共轭点/焦点、global-core、边界退出、非紧Cauchy或GH前提。

已有 `tidalA_symm`、`tidalA_trace_null`、`hasMDerivAt_jacobiMatA'_null` 直接复用同一真实 Riemann/连接：Kᵀ=K、trK=Ric(γ′,γ′)、A′=P、P′=−KA。消费者实际打印这些类型。尚须为本新矩阵路径明确补齐物理屏幕提升 V 的 indexDensity 等式及下面的全部相容性，不能据此提前称 G1 全闭合。

## 实际验收

统一829项工作树源码清单 SHA256：`8c300750d15aebbf80fd8aca7cbcfd32315826acb81c6a225830a53ab36631a0`。三个最终 scoped run 的 pre/post 清单逐字相同，全部真实 rc0 且独立结构报告 PASS：

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_six_root_r2 | lake build SingularityLab | rc0，9299 jobs |
| tidal_six_consumer_r2 | lake env lean -DautoImplicit=false audit/C2TidalSixCheck.lean | rc0，36条实际类型/公理闭包，仅标准三公理 |
| tidal_six_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/C2TidalSixCheck.lean | rc0，594 production/audit files、0 findings |

所有命令经项目唯一 flock 的 `sg_scoped_verify.sh` 串行执行。消费者只 import SingularityLab。实际 Lean 类型、每条公理、源码SHA：`logs/tidal_six_public_declarations_20261124.json`；阶段汇总回执：`logs/tidal_six_stage1_checkpoint/receipt.json`。早期有限求和/积分接口、harmonic partial unfolding、一个 indexForm 名称消歧、一个 fin_cases 语法及消费者 pp.width 选项错误均修复；每次旧失败 run 原文保留，不回填 PASS。新模块有两条无关 proof-style linter warning，未声称零warning。

## 当前明确余项

- G1：物理屏幕lift的协变指标恒等式；屏幕代表/平行frame/O(2)、仿射平移/缩放/反射相容；ω≠0 的六函数线性无关；旋转D−Id/5的平均−3/80、fixed-direction全体紧支撑测试非负、有限截断显式负裕量、IMS脉冲恒等式、真实各向异性平面波的度规/连接/Ricci/仿射线及genericity失败。研究草稿中的这些算式尚无本 goal 的 Lean 回执。
- G2：原平面波违反generic，不能作全局见证。对角 Bianchi I 主轴有正 Jacobi 标量、排除负证书的解析筛选仍待 Lean。双潮汐/紧环面/双门候选有具体轴公式，但同一实际全局模型、全体最大因果generic、所有complete线N、完整测试非空、负L1 null同线M证书、¬NewFixed、同carrier smooth/C²桥均 OPEN。详见 `notes/SG_TIDAL_G2_SCREEN_20261124.md`；该独立解析报告不等于形式化证明。
- G3：N尚未冻结，不声称 NewFixed⇒N 或严格性。仍需逐线旧标量/新有限矩阵触发、全部共轭点及曲面真实shape边界项/光锥全部生成线和锥顶/紧超曲面覆盖传递、三支及时间对偶和实际有限最大端点。
- V：所列六组一手文献逐式比较、明确失败谓词、新矩阵路径及G2实例的真实传递依赖消费者、新源码同提交隔离冷build与整根fresh均 OPEN。旧A∧B∧V回执不替代本次V，不宣称超过既有文献。

本阶段只完成首个可复用局部判据，绝不缩小 G1/G2/G3/V 的原验收口径。冻结 Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474，不修改其他工程，原控制与旧结果均保留。
