# G2 同实际canonical线的固定方向判据转移：后续解析路线

2026-11-25 +08，读时HEAD1d33054d11a6213e8c5ef9af8afcd286d0f5e8b3。**NOT PROVED / NOT COMPILED。** 这是root在Stage31生产984项冻结独立审查期间写的后续数学路线，不属于Stage31新定理或回执。原ABV保持COMPLETE，G1 PARTIAL，G2/G3/新finalV OPEN。

目标是把G1 pulse的固定方向Q(fe)≥0与负sixM分离，进一步放在同一个实际ControlledTube canonical nullLine及其whole-image限制的新carrier中；不能用plane-wave充作G2，也不能由该单线分离推出全部H/N。

记P(s)=rotatingPulseK pulseLength (s−10)，τ(s)=实际affineClock.symm s，ζ(s)=实际blend(τ(s))，C(s)=nullPointTidalScalar collarWarp τ(s)。现有actualK计算拟改写为

K_actual(s)=(1−ζ) C Id+ζ(P(s)−r0(s) Id).

## 待证明的精确解析命题

1. 若ζ≠1，则blend_one及实际bounds给τ²<9/256。由nullPointTidalScalar_eq_cTrace及已验inner-cTrace实际公式证明C<0；不猜测展开后分母，保持已验C=cTrace/(2a²)。
2. 同条件给s<9：若τ<0，用实际clock StrictMono与clock(0)=0；若τ≥0，用实际clock≤2τ及τ²<9/256。无需先补clock odd定理。
3. 真实rotatingPulseK在左support之外为0，因此s<9给P(s)=0。由ζ=1或P=0两情形，证明ζ P=P。
4. 定义实际r_eff(s)=ζ r0(s)−(1−ζ) C(s)。ζ=1时由r0>0；ζ≠1时ζ∈[0,1)、C<0，证明r_eff>0。
5. 逐项得到同actualS/nullLine/fullparallelframe的全球实际恒等式K_actual=P−r_eff Id。该r_eff是显式实际函数，非自由控制字段；actualRic trace恒等与已有L1可另推出其积分性质。
6. 对每个预先给定unit v:Fin2→R和smooth compactly supported f，actual index密度=profile密度+r_eff f²|v|²。由原profile fixed-direction定理和实际compact support/integrability证明Q_actual(fv)≥0。各个函数和试探方向均不依赖Jacobi解/焦点。
7. actual fullparallel unit screen direction可用真实frame坐标常数（Stage31）识别为该v；有可微切向gauge的代表复用已有physical index gauge theorem，不把代表误称fullparallel。
8. 同线负sixM/实际conjugate窗口此前已证；与上述固定方向不负组合，得到同一真实时空同线的新解析分离。对最终restricted carrier必须通过actual whole-image/frame/metric dictionary明确转移。

这些命题尚无新Lean源码/成功回执。尤其当前仅已验actualK于预定[9,L+11]等于target、actualRic全线L1负；**尚未证明本页的全球r_eff恒等或固定方向结论**。

## 与主目标及文献的边界

该路线只处理一条真实完整null测试线，不证明最终domain连通、完整TL族非空、全部完整causal线的N或未取到端点。Good/gates/component及高速TL邻近、全部complete线门控/ODE连续性仍需独立证明。单线固定方向分离与Tipler/CE/KR等全球适用状态分别登记，不能把Q(fe)≥0误当作这些文献的全部失败谓词。Borde原文仍PRIMARY_ACCESS_OPEN/UNKNOWN，不用二手量词。

## 2026-11-25 Stage33 审查冻结期间的解析修正（仍 NOT PROVED）

实际 `rotatingPulseA_zero_outside` 的左界是 **−3**，不是 −1；因此旧条目“s<9⇒P(s−10)=0”过弱，不得照用。可用更强的真实 clock 估计：ζ(s)≠1⇒τ(s)²<9/256⇒τ(s)<1/2。由实际 affineClock StrictMono、apply_symm_apply 和 affineClock(1/2)≤1，得到 s<1，因而 s−10<−9<−3。先在整个 Iio (−3) 上证明 A=0 的真实 germ，再用 deriv_const 的局部等式证明 A′=0；B′=A·angle′由已证公式为0，才从原 pulse 定义得到 P=0。不要从 A 的单点值0直接推出导数0。

r_eff 正性的短路线可避免额外 inner-C 分母展开：ζ=1时 r_eff=r0>0；ζ≠1时真实 P=0、actual K=−r_eff I，由已证实际 full null frame 的 trK=RicA 与同线处处 RicA<0 得 −2r_eff<0。该路线仍须先证明 actual global K=P−r_eff I，不能将它作为输入字段。

这是后续 Lean 实现路线修正，未增加已验公开定理，不属于 Stage33 的13个声明或V回执。
