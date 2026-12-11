# Restricted-null：同一新 S 的实际标架、潮汐与负矩阵消费者候选

2026-11-25 +08。**NOT COMPILED / NOTES ONLY**。唯一草稿 `notes/SG_TIDAL_RESTRICTED_NULL_FRAME_20261125.lean.txt`（140行），拟生产名 `Geometry/RadialWarpRestrictedNullFrame.lean`，SHA `443681140db827d1e350c188c20f9f8c106b9282d04620dc17353691ab1e8c75`。本代理未运行 Lean/lake/validator，未修改 production/root/audit/scripts/HEAD 或旧回执，未开启代理。旧Stage31回执不覆盖此稿；若root复制生产，须由新实际run检验。

输入固定为现有 ControlledTube 实际函数/metric；可变域 V 的公开前提为 V open、V⊆good、[Nonempty(actual restrictedCarrier)]、真实整像 `hmem : ∀ s, nullCircleCoords ... s ∈ V`。前者建立newS，后者使这条实际完整曲线成为newS的全函数。没有假设任意最大曲线D=ℝ；这里只消费已构造曲线的真实全域geodesic。

## 实际 API 与最短证明路径

| 现有实际声明/定义 | 精确使用方式 |
|---|---|
| `LorentzMetric.restrictDomain_g/Γ/riem/ricci/covD` | 全函数定义保留原实际张量/连接/曲率，均rfl；保留真实域成员条件的geodesic接口是独立定理，不能从tensor同值自动搬曲线。 |
| `OpenMetric.chartAt_eq/chartAt_apply` | 实际单包含图，不构造不存在的R×S³全局坐标图。 |
| `OpenMetric.rep_chart_id` | 真实整函数代表恒等式，先应用后求导；不是从单点rep值相同推出导数相同。 |
| `OpenMetric.spacetime_vel/gA/covDA/parallelAt_iff` | 真实新/旧载体曲线同一E4坐标整函数，因此任意场的velocity、gA和covDA可比较；covDA显式为deriv Z+Γ(coords)(coords′)Z。 |
| `ControlledTube.restrictedNullLine_geodesic` | 新载体/newS上真实geodesic；公开hmem保留。 |
| `Tube.completeNull_nullFrame` | 取得原Smooth frame后逐项证明newSmooth frame的geodesic、parallel_l、parallel e_i、null/cross/perp/orthonormal；不把旧carrier frame直接当作新frame。 |
| `LorentzSpacetime.toC2_nullFrame_iff` | 已构造newSmooth frame后在同一新S上转C²；这是真结构桥，不跨carrier。 |
| `ControlledTube.nullLine_sixMatrix_eq_target` | 新实际tidal=原实际tidal后，原真实有限intervalIntegral矩阵相等可复用；并未重新定义M为targetM。 |
| `ControlProfile.targetSixMatrix_negative` | 固定旧χ/ω/window/同rotatingSixCoefficients的真实负方向，无外供hneg。 |
| `LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg` | 在newS/newcurve/newframe上重新调用一般实际C²判据；不引用旧nullLine_conjugate_target_window或搬旧Jacobi解。 |

草稿前5个dictionary声明涵盖任意Z/W/Y的gA、vel、covDA、parallelAt和riemA。gA/vel/riemA及C²tidal的rfl是实际OpenMetric单包含图与restrictDomain保留张量的定义计算；covDA含rep的真实fderiv，故明确消费已验OpenMetric字典，而非凭点值声称导数相同。若生产遇到alias/半透明elaboration，可显式展开restrictedSpacetime/ControlledTube.spacetime/Tube.spacetime及actual metric别名，并保留这些相同数学输入；本NOT COMPILED文本不预言Lean是否接受原simp/rw顺序。

## 新公开候选与量词

- `restrictedNullLine_gA/vel/covDA/parallelAt_iff/riemA`：真实新曲线与原曲线的ambient coordinate字典，场任意，s任意。
- `restrictedNullLine_nullFrame`：逐项构造同actual newS Smooth fullnullframe；`restrictedNullLine_c2_nullFrame`：同S C²版本。没有frame/provider输入。
- `restrictedNullLine_c2_tidalA`：任意两屏幕场e的真实C²tidal与parent相等；不把actualcurvature作为hyp。
- `restrictedNullLine_sixMatrix_eq_target/negative`：同真实χ=tidalUnitRampCutoff pulseLength、window[9,pulseLength+11]、ω=2(pulseLength+2)、同六系数，证明新S上原定义积分矩阵的等式及负性。
- `restrictedNullLine_conjugate_target_window`：新S/newcurve上 ∃t∈Ioc 9 (pulseLength+11), IsConjugateAlong newcurve univ 9 t；proof直接消费newframe+newnegative，一般χ判据，没有Jacobi结论hyp。
- `negativeRegionNullLine_c2_nullFrame/conjugate_target_window`：用真实 `nullCircleCoords_mem_good` 消去whole-image hmem；实际Nonempty实例来自已构造Good载体。不在good之内重新要求一个外部frame/negative/curve provider。

## 边界

这是未来最小same-newS null控制桥，不是G2实例。它只涉及这条已构造完整类光线；没有继承另一完整TL族、连通分量、gates或全部双向完整线的N。good负Ric的ALLmaxGeneric和wholeΣ0/chronology等现有定理可分别引用，但不能由本稿拼出尚未证明的最终H/N。有限窗口共轭点不等于有限未取到仿射端点。不涉及null screen bundle全局联络或尚未闭合的affine/reflection积分链。

读时HEAD与每份真实参考源码SHA、草稿/API/回读SHA保存在独占snapshot/readback。父root唯一编译，未来Stage32/后续阶段新回执才可判production通过；历史txt始终NOT COMPILED。
