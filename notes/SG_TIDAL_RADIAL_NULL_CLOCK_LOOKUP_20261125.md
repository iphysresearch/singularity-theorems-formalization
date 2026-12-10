# 径向背景 actual complete null：最小复用路径（只读 lookup）

2026-11-25 +08。研究路径，未编译、未写生产。G1 PARTIAL；G2/G3/最终V OPEN。仅适用于同一 bare 径向背景，不能自动移给后续 perturb/Good/gated 模型。

## 直接复用已有通用时钟

`BounceWindowCircleClocks.lean:22–58` 已经给出任意连续密度ρ的实际原函数、真实全局homeomorphism及逆导数。这些声明虽处于BounceWindow命名空间，**类型没有BounceWindow度规或门条件**：

- `integralClock ρ t := ∫u in 0..t,ρ u`；
- `integralClock_hasDerivAt (hρ:Continuous ρ) t : HasDerivAt (integralClock ρ) (ρ t) t`；
- `integralClock_surjective hρ (hC:0<C) (hbound:∀t,1≤C*ρt)`；
- `integralClockHomeo ρ hρ (hpos:∀t,0<ρt) C hC hbound : ℝ≃ₜℝ`；
- `integralClockHomeo_symm_hasDerivAt ... s : HasDerivAt H.symm (ρ(H.symm s))⁻¹ s`。

取ρ(t)=sqrt2*a(t)、C=1。具体collarWarp已有C∞/1≤a≤sqrt2，所以ρ连续、正且ρ≥1。得到actual全局s(t)=sqrt2∫0..t a及其actual inverse τ，不需Function.invFun/选择逆的额外局部性证明。上界a≤sqrt2不是满射所需条件；仅其正下界已足够。

内部证明可直接复用，无需重新搭：`BounceWindow.clock_surjective_of_deriv_ge_one`（Analytic:230）从真实导数下界经IVT证明onto；`StrictMono.orderIsoOfSurjective(...).toHomeomorph` 构造双向逆；`HasDerivAt.of_local_left_inverse`用实际H.apply_symm_apply证明τ导数。

另取θ(t)=integralClock (fun t=>a(t)⁻¹)，a>0给连续密度。其actual导数由同一个integralClock_hasDerivAt提供。θ无需作为全局homeomorphism才能完成此曲线；若后续需要相角onto，可用a≤sqrt2另证密度正下界。

## 实际曲线的有限代数目标

φ(s)=θ(τ(s))；n(φ)=(cosφ,sinφ,0,0)，m(φ)=(-sinφ,cosφ,0,0)。定义actual坐标γ(s)=exp(τ(s))*n(φ(s))，F(s)=exp(τ(s))*m(φ(s))。由sin²+cos²=1，Rγ=exp(2τ)>0、cosmicTimeγ=τ；不会越出穿孔carrier。

记A=a(τ)、H=a′(τ)/A、α=τ′=1/(sqrt2*A)、β=φ′=α/A，则

`γ′=αγ+βF`，`F′=αF−βγ`，`α′=−Hα²`，`β′=−2Hαβ`；

`γ″=[(1−H)α²−β²]γ+2(1−H)αβF`。

实际uγ(γ)=1、uγ(F)=0、qγ(F,F)=1给u(γ′)=α、q(γ′,γ′)=β²。α²=A²β²，因此actualg(γ′,γ′)=0。α>0经已证`spacetime_isFutureVec_iff`给未来；α>0还给γ′≠0。直接代actualΓ式得到Γ(γ′,γ′)=−γ″，完成实际仿射方程。

只需要逐层HasDerivAt和真实链式法则证明上述一、二阶导数；不必先构造τ的C∞ inverse函数包。参考`BounceWindowCircleKinematics`的circleTime_hasDerivAt / circleAngle_hasDerivAt / velocity_hasDerivAt，以及`BounceWindowCompleteCircles.circleCoord_isGeodesic`的实际构造顺序；那些具体旧度规Γ结论不能搬到本模型。

实际subtype曲线和spacetime字典复用当前`RadialWarp.spacetime_geodesic_iff`、`spacetime_vel`。全域γ是在s∈ℝ构造出来且逐点落在U；其maximal univ和冻结P07PlusSpec.IsCompleteNullLine/非空可参照radialCurve的包装。不得据此假设任意最大域D=ℝ。所得仍仅是bare背景null成员，不提供最终gated G2的任何全称H/N或非空证明。
