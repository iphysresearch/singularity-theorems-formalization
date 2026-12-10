# actual null 圆线：分段未编译草稿及接续边界

2026-11-25 +08。仅新notes/logs；未运行Lean/lake/validator，未改生产/root/audit/scripts/HEAD。**以下三份*.lean.txt均保持UNCOMPILED / NOT IMPORTED历史研究状态，不能借当前生产增量回执补验收。** G1 PARTIAL；G2/G3/最终V OPEN。

## 最小实施段

1. `SG_TIDAL_RADIAL_NULL_COORDS_20261125.lean.txt`（94行，SHA ce17ed8c170a8b129eb404dbedbe9f234128c0da2e26bc9df0530829325108e8）：n=(cosθ,sinθ,0,0)、m=(-sinθ,cosθ,0,0)，P=e^t n、F=e^t m、V=αP+βF。目标是actualR(P)=exp(t)²>0、actualcosmicTime(P)=t、dot(P,F)=0、q(F,F)=1、u(V)=α、q(V,V)=β²与actualg(V,V)=a(t)²β²−α²。使用实际坐标和，不偷换既有E4 Pi范数。主侧已从此段另建production并修实际失败，本历史草稿不覆盖。
2. `SG_TIDAL_RADIAL_NULL_KINEMATICS_20261125.lean.txt`（117行，SHA 9cd22c270da3649a15fb432526dd64ec939c19a33a226412ef873a7591ac942c）：消费actualNullClocks，把τ=nullTime、φ=nullAngle、α=nullTimeSpeed、β=nullAngleSpeed代入P/F，给γ′=αγ+βF、F′=αF−βγ、actual二阶velocity导数以及nullnorm。**已知候选代码API修复点**：外函数n/m是vector-valued，复合应使用`HasDerivAt.scomp s hφ`，不是草稿中scalar `.comp s hφ`；Pi负值/常0转换也可能需先convert再simp。父代理正在生产新run修复，不能把旧草稿或失败r1当通过。
3. `SG_TIDAL_RADIAL_NULL_GEODESIC_20261125.lean.txt`（132行，SHA 58e64e93f677ba146d222759fce65e3061249f22a3627dfa2d89ddf114f63110）：一般α/β的actualΓ计算、实际affine方程、actualCarrier subtype、maximaluniv、非零futureCCone、冻结IsCompleteNullLine和P07PlusNonemptyNull，另给collarSpacetime特例。尚未编译，rewrite/透明度/convert的细节仍必须由主侧逐项真实编译验收。

## 明确数学接口

当前读到`RadialWarpNullClocks.lean`源SHA为 **a37f44b7d0b145e7ff4a323289b121b0c397564cd51250d3383c810d8feb90f0**。它只需真实a:C∞和∀t,1≤a(t)，给actualglobalℝ≃ₜℝ时钟及actualinverse导数，并给

`τ′=α=1/(sqrt2*a(τ))`，`φ′=β=α/a(τ)`，

`α′=−Hα²`，`β′=−2Hαβ`，H=a′(τ)/a(τ)。

主侧已报告该独占incremental r3通过；这不等于下述三段的完整root/consumer/scan验收。草稿没有额外假定clock、Jacobi/ODE证书、完备性或新regularity字段。

以真实τ/φ定义γ=e^τn(φ)、F=e^τm(φ)，actualPicoordinate HasDerivAt与实数exp/sin/cos、smul求导给

`γ″=[(1−H)α²−β²]γ+2(1−H)αβF`。

对actualconstructed metric，由已验Γ_eq和actualu/q恒等式，一般（尚未假定null）得到

**`Γ(V,V)=[(1+aa′)β²−α²]P+2(H−1)αβF`**。

径向α²的系数是−1，不能漏掉第一项2(H−1)αV后误写成(1−2H)或(2H−1)。实际β=α/a和a≠0给nullrelationα²=a²β²，代入即Γ(γ′,γ′)=−γ″。第三段只把这个actualmetric计算用于仿射方程，未供应外部connection/geodesic证书。

`IsGeodesic`所需两层HasDerivAt在整个s∈ℝ成立，且Rγ>0，才包装actualsameCarrier曲线；`spacetime_geodesic_iff`、`spacetime_vel`复用真实singleton包含图册。univ是显式构造后证明的域，actualmaximal性用univ不可真扩张，不对任意最大D预设ℝ。

actualgA=0来自已算norm；actualfuture由u(γ′)=α>0和`spacetime_isFutureVec_iff`。若velocity=0，则u(velocity)=0，与α>0矛盾。因此CCone按其真实字段顺序（非零、g≤0、future）构造；最后用冻结P07PlusSpec.IsCompleteNullLine的原三字段打包，不另定义较弱测试族。

## 精确消费范围

全部profile假设只有a真实C∞、∀t a(t)≥1；正性由该下界证明，upper bound不用于全域inverse。collarWarp已有真实C∞和1≤a，故它可实例化上述曲线。Proof irrelevance应使派生hpos与原collarWarp_pos得到同一实际collarSpacetime；若Lean的rewrite需要显式unfold，该项仍须生产验收。

这些最多给bare radial g0的实际完整null成员。它们不证明同一后续Q/L perturb/Good/gated时空也保留该曲线，更不证明全部最大因果线genericity、全部complete TL/null逐线N、目标完整null的L¹负Ric/负矩阵、compact嵌入图、同component或P07PlusGoalWitness。不得用某条构造例的univ抹去其他实际最大域D。原ABV不替新最终V，所有新goal保持OPEN。
