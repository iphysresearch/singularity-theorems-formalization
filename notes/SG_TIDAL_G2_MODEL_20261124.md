# G2 确定模型草案：穿孔 R⁴、紧 S³ collar 与双门

2026-11-24，Asia/Shanghai；clock 实读 `2026-11-24 14:36:19 UTC`，未预填次日。**G2/G3/最终V OPEN；本文件是解析定义和书面推导，不是 Lean 验收。** 本轮只读生产及既有回执，仅写新的 notes/logs，不运行 Lean/lake/validator，不改 HEAD、生产、audit、scripts 或旧记录。读取时数学 HEAD 为 `fdea47ec39e858eb1d931f7953b4d2867490185f`。新目标以 [已登记文本](SG_TIDAL_HP_GOAL_20261124.txt) 为准；[旧初筛报告](SG_TIDAL_G2_SCREEN_20261124.md) 保留失败候选，不覆盖其状态。

本轮选择 **R⁴\{0} 上的实际开域**，以径向时间承载紧 S³。下面所有参数由先写出的光滑函数、有限维紧集上的实际最大/最小值确定，不使用 Generic、N、焦点、Jacobi 解、不完备或端点作为结构字段。Good 只用**实际度规的 Ricci** 定义，随后独立证明非空、开、保留整轴和同一紧载体。所有“证明”在本文件中均指普通解析推导；对应 Lean 声明尚未建立。

## 1. 明确的函数和背景

令 `H=Real.smoothTransition`，可由 `expNegInvGlue(x)=0 (x≤0), exp(−1/x) (x>0)` 构造；其 C∞、0/1 区间、0≤H≤1 已在锁定 Mathlib 源码中。固定

`ρ₀(u)=H(4u)H(4(1−u)), J=∫₀¹ρ₀(u)du, F(u)=J⁻¹∫₀ᵘρ₀(v)dv`。

`1/2≤J≤1`；F 为 C∞，u≤0 时0、u≥1时1，`0≤F≤1, 0≤F′≤2`。这与主程序正在形式化的 normalized step 是同一明确构造，本报告不给尚未运行的源码补回执。

固定 `h=1/32, s*=10, ℓ=200π`，并设

`ψ(t)=F((1/4−t²)/(3/16)), a(t)=sqrt(1+4t²ψ(t))`。

于是 `1≤a≤sqrt 2`；`a=sqrt(1+4t²)` 于 |t|≤1/4；a=1 于 |t|≥1/2。所有函数全线 C∞。使用 A₀、B₀、c、η₀、c_sp 表示实际 warp 系数：

`Hₐ=a′/a, A₀=a″/a, B₀=Hₐ²+a⁻², c=B₀−A₀, η₀=−2A₀−B₀, c_sp=A₀+2B₀`。

这里 B₀ 的 **+a⁻² 来自 round S³ 的实际空间曲率**，不能沿用平坦 T³ 公式。另固定

`ζ(t)=F((256t²−4)/5)`，

所以 ζ=0 于 |t|≤1/8，ζ=1 于 |t|≥3/16。

取 M₀=R⁴\{0}。对 X∈M₀，使用明确的辅助欧氏内积、`r=|X|, t=log r, y=X/r∈S³`；在向量 V 上

`dt_X(V)=⟨X,V⟩/r², dy_X(V)=(V−dt_X(V)X)/r`。

背景度规为

`g₀(V,W)=−dt(V)dt(W)+a(t)²⟨dy(V),dy(W)⟩`。

这已经是在一个实际欧氏开域上的双线性度规，不需要把 `R×S³` 当作未经构造的全局坐标图。形式化可继续使用 `Minkowski.E4`，以 `sqrt(∑Xᵢ²)` 定义上述辅助半径；Banach 范数与该辅助欧氏范数的有限维等价须明写。

## 2. 固定目标脉冲和实际仿射尺度

令 `τ=s−s*`，`D(τ)=[[cos2τ,sin2τ],[sin2τ,−cos2τ]], K_rot=D−Id/5`。定义

`χ(τ)=F(τ+1)F(ℓ+1−τ), b₀(τ)=F(τ+3)F(ℓ+3−τ), β(τ)=π(1−b₀(τ))/2`，

`a_p=cosβ, b_p=sinβ, K_p(s)=a_p(τ)²K_rot(τ)−β′(τ)²Id`，

`r₀(s)=1/[100(1+s²)²], K_target(s)=K_p(s)−r₀(s)Id`。

`a_p²+b_p²=1`，`a_p′²+b_p′²=β′²`；K_p 为 C∞ 紧支撑，`tr K_target=−(2/5)a_p²−2β′²−2r₀<0`，其迹 L¹。χ 的支撑为 [−1,ℓ+1]，χ=1 于 [0,ℓ]，|χ′|≤2；整个 χ 支撑邻域有 a_p=1、β′=0。没有从 Jacobi 解或焦点反选 χ、ω 或系数。

全局轴上的目标 null **仿射** clock 固定为

`s(t)=sqrt 2∫₀ᵗa(u)du, θ_null(t)=∫₀ᵗa(u)⁻¹du`。

s(t) 严增且双端满射，逆记 t(s)。目标线为

`Γ₀(s)=e^{t(s)}(cosθ_null(t(s)),sinθ_null(t(s)),0,0)`。

因此 `t′=1/(sqrt2 a), θ′=1/(sqrt2 a²)`；这不是 `t=s` 或 `θ=s`。在轴局部坐标 (t,θ,q₁,q₂) 中采用

`θ₊=(dt+a dθ)/sqrt2, θ₋=(dt−a dθ)/sqrt2`，

其对偶 null frame 为 `U=(∂t+a⁻¹∂θ)/sqrt2, V=(∂t−a⁻¹∂θ)/sqrt2`，`g(U,V)=−1`。下文 **α=θ₊(k)、β_c=θ₋(k)**，不把 θ± 当作固定 `dt±dθ`，也不把 β_c 与脉冲角 β 混用。中心仿射速度 `k=U/a`，故 **α=1/a，β_c=0**。

## 3. 确定的 Q/L、全局平滑波项和 Lorentz 界

令 `P(t)=−a(t)² tr K_target(s(t))>0`，并取

`D₀(t)=η₀(t)+c_sp(t)²+1`，

`Q*(t)=a(t)²K_target(s(t))−c(t)Id/2`，

`L*(t)=−[c(t)²+c(t)+2+2D₀(t)²/P(t)]Id/2`，

`Q=ζ Q*, L=ζ L*`。

L* 处处负定；这些矩阵是**对 unit-U/unit-V 的 screen 曲率增量**。波幅将含 a²，而不是把 Q 本身当作中心仿射 K。D₀ 的平方修复了一个实际符号风险：a 的过渡段没有证明 `c_sp≥0`，不能在那里用 `c_sp|w|²≤2c_spαβ_c`。现在 `c_sp²+1≥max(c_sp,0)`，以下 Ric 界无须该符号假设。

圆球尾部 c=1、η₀=−1、c_sp=2，P→0；L* 通常增长如 |s|⁴。**常数负 L 在这个 round-S³ 表示中不够**：若尾部 |tr L|≤B，而 P→0，则取 `α=1, β_c=1/[2(B+1)], |w|²=2β_c` 的 null 向量，实际 Ric≥`−P−Bβ_c²+2β_c>0` 于充分远处。因此它不能使下面的 Good 包含整轴。该失败只否定此强 RicGood 路线，不等于否定该旧度规的所有 genericity 可能性。

为控制增长的波幅，令

`M(t)=1+ΣᵢⱼQᵢⱼ(t)²+ΣᵢⱼLᵢⱼ(t)², ρ(t)=1/[100(1+M(t))]`。

在球面上令 `q=(y₃,y₄), z=|q|², ω₀=y₁dy₂−y₂dy₁`，并定义全局光滑一形式

`σ(z)=F(4z−1), d(z)=1−z+σ(z), η=ω₀/d(z)`。

d>0：z≤1/2 时1−z≥1/2；z≥1/2 时 σ=1、d=2−z≥1。z≤1/4 时 η 正好是实际 dθ。没有在 y₁=y₂=0 的圆上使用未定义角坐标。

令 `ξ(t,q)=F(2−z/ρ(t)²)`，并在整个 M₀ 上定义

`𝒜=a² ξ qᵀQq, 𝓑=a² ξ qᵀLq, Θ±=(dt±aη)/sqrt2`，

`g=g₀−𝒜 Θ₊⊗Θ₊−𝓑 Θ₋⊗Θ₋`。

这是完整的全局张量公式。ρ 依 t 收缩但始终严格正；ξ=1 于 z≤ρ²、ξ=0 于 z≥2ρ²，所有函数 C∞。在波项支撑上 z≤2ρ²≤1/20000，η=dθ。逐项有 `|qᵀQq|,|qᵀLq|≤2M z`，a²≤2，`M/(1+M)²≤1/4`，所以

`|𝒜|,|𝓑|≤1/5000=:m`。

故对全部实际向量 W，

`−(1+m)dt(W)²+(1−2m)a²|dy(W)|² ≤ g(W,W)`，

`g(W,W) ≤ −(1−m)dt(W)²+(1+2m)a²|dy(W)|²`。

`ker dt` 上正定，径向 `T_X=X` 满足 dt(T)=1、dy(T)=0、`g(T,T)≤−(1−m)<0`；空间块正定和负 Schur complement 给全域非退化 Lorentz 签名。dt 为实际 temporal covector。非零 causal W 满足 dt(W)≠0、`a|dy(W)|≤2|dt(W)|`，从而也有 `|dy(W)|≤2|dt(W)|`。又

`|g(T,W)+dt(W)|≤4m|dt(W)|`，

所以采用实际光滑 time field **T(X)=X** 时，future causal 等价于 dt(W)>0；不需要把常坐标 e₁ 当成全局 time field。

## 4. 轴上 Γ、平行 frame、真实 K/Ric

轴是 `q=0` 的整个 `R_t×S¹_θ`。波项及其一阶导数在轴恒零，故实际 Γ 与 g₀ 一致。为避免把局部球坐标误作 preferred chart，全背景在原欧氏开图的式子可直接写成

`g₀_X(V,W)=a²r⁻²⟨V,W⟩−(1+a²)r⁻⁴⟨X,V⟩⟨X,W⟩`。

令 u=dt(V)、v=dt(W)，实际 Koszul/逆 metric 展开给

`Γ₀,X(V,W)=(Hₐ−1)(uW+vV)+[(1−2Hₐ)uv+(1+aa′)⟨dy(V),dy(W)⟩]X`，

`Ric₀,X(V,W)=−3A₀uv+a²(A₀+2B₀)⟨dy(V),dy(W)⟩`。

这两个是需要实际正式证明的 preferred-chart 比较公式，不是新 metric 的字段。曲率比较可消费现有 `ChartChange.riem_pullback/ricci_pullback` 或其 C² 版本；也可直接微分展示的 Γ₀。波项在轴 zero-1-jet，二阶 normal jet 对 Q、L 线性，ζ′/ζ″ 乘 q² 在轴不贡献，因此实际 Γ_axis=Γ₀,axis，Ric 的波增量仅为 `trQ α²+trL β_c²`。

局部球坐标的 h 为

`(1−|q|²)dθ²+|dq|²+(q·dq)²/(1−|q|²)`。

轴上非零 Christoffel 为 `Γᵗ_θθ=aa′, Γᵗ_qᵢqⱼ=aa′δᵢⱼ, Γ^θ_tθ=Hₐ, Γ^qᵢ_tqⱼ=Hₐδᵢⱼ` 及下标对称项；空间 Christoffel 在该轴坐标中为0。故轴方程是

`t″+aa′θ′²=0, θ″+2Hₐt′θ′=0`。

第2节的 Γ₀ 真正满足此方程。`Eᵢ=a⁻¹∂qᵢ` 为实际平行单位 screen；在原欧氏开图中是 `(e^t/a)e₃,(e^t/a)e₄`。`l=aV` 也沿 Γ₀ 平行，null 且 g(k,l)=−1。

二阶 metric jet 给

`R(E,U)U = (c Id/2+Q)E, R(E,V)V=(c Id/2+L)E`。

所以实际中心 **仿射** screen tidal 为

`K_Γ(s)= c(t(s))Id/[2a(t(s))²]+Q(t(s))/a(t(s))²`

`         =(1−ζ)c Id/(2a²)+ζ K_target(s)`。

这核对了 Q* 的尺度：`Q*=a²K_target−cId/2`，而非 Q*=K_target−cId/2。轴上任意 `k=αU+β_cV+ΣwᵢEᵢ` 的实际 Ric 为

`Ric(k,k)=(c+trQ)α²+(c+trL)β_c²+2η₀αβ_c+c_sp|w|²`。

对 causal 非零向量，`|w|²≤2αβ_c`、α²+β_c²>0。在 Q*,L* 情形，利用 c_sp 的安全上界及完成平方，

`Ric*(k,k)≤−Pα²−(c²+2+2D₀²/P)β_c²+2D₀αβ_c`

`          ≤−(P/2)α²−(c²+2)β_c²<0`。

实际轴 Ric 是 `(1−ζ)Ric₀+ζRic*`。当 ζ<1 时 |t|<3/16，处于 a=sqrt(1+4t²) 的严格负背景段；因此凸组合也严格负。这里凸组合的是**同一轴点、同一 causal cone 上实际 Ric 的矩阵**；未声称任意度规插值保持 Ric 符号。

整个 |t|≤1/8 collar 上 Q=L=0，且

`c=(−3+20t²)/(1+4t²)²≤−688/289`，

`Ric₀(W,W)≤2c dt(W)²≤−4 dt(W)²<0`

对全部非零 causal W 成立。于是严格负 Ric 不仅保留一条轴，还保留同一**整个紧初始 S³**。

## 5. 目标线的 L¹、负总 Ricci 和预定负有限场

当 |t|≥3/16，K_Γ=K_target；两者只差一个 compact-s 支撑项。内段 s(t) 的 |s|<3/8，远离脉冲支撑 s≥7，因此 K_target=−r₀Id。该内段 `c/(2a²)≤−1/2<−r₀`，所以 K_Γ−K_target 是负半定标量 compact 项。特别地 `tr K_Γ<0` 全线、`tr K_Γ(0)=−3`，并且 L¹，故

`∫ℝ Ric(Γ₀′,Γ₀′)=∫ℝtr K_Γ<0`。

取事先固定的 `W(s)=χ(s−10)[1+cos(2(s−10))/4, sin(2(s−10))/4]`。其支撑 `[9,11+ℓ]` 全在 a=1、ζ=1 的外段，故 Q 用 K_target。平台周期积分为 `−(3/80)ℓ=−15π/2`；两段长度1的过渡各密度≤87/8；尾增量≤`(25/16)∫r₀=π/128`。因此

`Q(W)≤−15π/2+87/4+π/128=(2784−959π)/128<−93/128<−1/2`。

W 确实零端点；此处用的是完整截断估计，不是只引用周期平均。它属于端点区间 `[A,B]=[9,11+ℓ]` 的预定六函数空间，`ω=2(B−A)`；相位−2由 sin/cos 两项线性组合吸收，系数明确为

`c_(1,e1)=1, c_(cos,e1)=cos2/4, c_(sin,e1)=sin2/4, c_(cos,e2)=−sin2/4, c_(sin,e2)=cos2/4, c_(1,e2)=0`。

单位区间 cutoff 为 `F((B−A)u)F((B−A)(1−u))`。全部参数在计算任何 Jacobi 解前确定。

固定平行方向的非负性亦有解析保留路线：真实 IMS 给 `Q_Kp(fe)=Q_Krot(a_pf e)+Q₀(b_pf e)`，加正 r₀ 项和内 collar 的额外负 K 只增加 Q。该路线仍须 pulse、相移及试探类的实际 Lean 回执；本文件不更新文献矩阵的 KR 最终 UNKNOWN。

## 6. Good、同一分量、compact carrier、chronology

以刚才明确全域 g 计算真实 Ric，定义

`Good={X∈M₀ | ∀W≠0, g_X(W,W)≤0 → Ric_X(W,W)<0}`。

Good 开：若 Xₙ→X∈Good 而 Xₙ∉Good，取单位辅助欧氏因果反例 Wₙ；球面紧性给子列 Wₙ→W、|W|=1，g/Ric 连续性给 g_X(W,W)≤0、Ric_X(W,W)≥0，矛盾。这不是把 generic 当成 Good 字段。第4节实际计算证明整轴和 |t|≤1/8 的整个 collar 都在 Good。

在第8节确定门帽半径 δ 后，令 q± 为 Γ₀ 的 t=±h 球面位置，

`Gate={X | (t≠−h ∨ |y−q−|<δ) ∧ (t≠h ∨ |y−q+|<δ)}`。

Gate 开。令 Ω 是 **Good∩Gate 中包含 p₀=(1,0,0,0) 的路径连通分量**，等价于从 p₀ 出发的实际路径可达集。开欧氏集局部路径连通，故 Ω 开且路径连通；也可直接在每个可达点补小球路径证明开性。模型 S 取 Ω 的实际 subtype、单个 inclusion chart、g 的限制与 time field T=X。

Σ₀={|X|=1} 是同一 Ω 中非空紧光滑类空超曲面：t=0 时全 S³ 在 Good∩Gate，并由球面实际路径连到 p₀；诱导 metric 是正定 round h。可用两个实际立体投影参数化

`φ_σ(z)=(σ(1−|z|²)/(1+|z|²),2z/(1+|z|²)), σ=±1, z∈R³`，

逆为 `z=(y₂,y₃,y₄)/(1+σy₁)`，两图覆盖，诱导内积 `4|dz|²/(1+|z|²)²` 正定，给实际嵌入和 rank3 证据。|t|<h 保留整个 collar，任何局部从负 t 到正 t 的因果曲线由 IVT 经过同一完整 Σ₀，所以其 edge 为空。未来 causal 曲线 t 严增，Σ₀ achronal，且整个时空 chronological；不需要 Cauchy、GH 或非紧条件。所有限制后的 Γ、Ric、geodesic、parallel 和 smooth→C² 读取必须逐项证明是同一实际 g 的限制，不能从一个独立控制模型导入 H。

`LorentzMetric.generic_of_causal_ricci_ne_zero` 已有实际四维 trace 证明（`BounceWindowGenericity.lean`）；在 Ω 的每个点，strict Ric 直接给每个非零 causal 方向 generic。故它独立覆盖**所有最大域，包括短有限域**，不是只验证 complete 测试族。新的 Ω/metric 适配尚未写 Lean。

## 7. 完整因果线必双端穿过门：没有有界 cosmic-time 漏洞

在任意有限 t-slab，M₀ 中的闭 annulus 紧，**全背景 g** 的 Γ、dt、d²t 有界，逆 metric 保持非退化。causal cone 界给 `|dX/ds|≤3e^T t′`，真实仿射方程给

`|t″|≤C_T t′², |d(log t′)/dt|≤C_T`。

未来非零 causal 线有 t′>0。若 s→+∞ 而 t↑b<∞，在 [t(s₀),b] slab 上

`t′(s)≥t′(s₀)exp(−C_T(b−t(s₀)))>0`，

与 t 有界矛盾；过去同理。因此任何双向 affine-complete 非零 causal 线的 t 严增满射 ℝ，必经过 t=0、−h、h。证明用的是已经定义在整个 annulus 的背景 Γ；没有假设 Ω 边界可 ODE 延拓，没有漏掉“仿射完整但 t 有界”的线。

每条测试线可唯一平移/正比例重参数，使 t=0 对应 s=0、`t′(0)=c₀:=1/sqrt2`。这保留全部初始数据，不删去原单位 TL 族。若 `γ_new(s)=γ_old(λs+s₀)`，相应场 W_new(s)=W_old(λs+s₀) 满足 `Q_new=λ Q_old`；因此负号可传回原 affine 尺度。该仿射适配仍需新的 Lean 引理。

## 8. 确定的帽半径：纯 FLRW 端点映射及非循环参数

归一化初值的紧集是

`C={(y,w)∈R⁴×R⁴ | |y|=1, y·w=0, |w|≤c₀}`，

初始实际速度为 `c₀y+w`；目标 `c*=(e₁,c₀e₂)`。在 |t|≤h，度规完全是 g₀；令 v=|w|/c₀∈[0,1]，

`J_v(t)=∫₀ᵗ [a(u)sqrt(v²+(1−v²)a(u)²)]⁻¹du`，

`Y_v(t)=cos(vJ_v(t))y+sinc(vJ_v(t))J_v(t)w/c₀`。

这里 sinc(0)=1，该公式在 w=0 连续，无除零方向。实际 FLRW 连接及守恒空间动量证明 Y_v 是所有这些 geodesic 的 cosmic-time 球面位置。令 `E(c)=(Y_v(−h),Y_v(h))`；它在整个紧 C 上连续。

令 `d₀=∫₀ʰa⁻¹`、`d_v=vJ_v(h)`。`0≤d_v≤d₀<h<π/2`，且 v<1 时严格小于。若 `E(c)=(q−,q+)`，端点和的**辅助欧氏范数**给 `2cos d_v=2cos d₀`，cos 在该区间严格递减，故 d_v=d₀、v=1；端点和/差分别再强迫 y=e₁、w=c₀e₂。因此 **E 的该点纤维恰为 {c*}**。此证法甚至不需要正式定义球面 Riemannian distance，无需外供凸 normal neighborhood，也不凭单条样例线替代全称初始数据。

以下给出确定而非“足够小”的 near-null 半径 η 和 δ。使用第5节固定 W 的同一标量系数，实际 geodesic/parallel 一阶状态 z=(X,V,E₁,E₂)∈R¹⁶ 满足

`𝔉(z)=(V,−Γ_X(V,V),−Γ_X(V,E₁),−Γ_X(V,E₂))`。

参考状态 z₀(s) 由 Γ₀ 及第4节实际 screen 显式给出，s∈[0,B]。设 K 是其像的闭1/2邻域；参考 |X|≥1，所以 K 是 X≠0 内的实际紧集。令 `L_F=1+max_K||D𝔉||`。对初始数据 near c*，明确设

`Y=y/|y|, W=w−⟨w,Y⟩Y, n=W/|W|`，

`P_i=e_i−⟨e_i,Y⟩Y−⟨e_i,n⟩n (i=3,4), E₁=P₃/|P₃|`，

`P₄*=P₄−⟨P₄,E₁⟩E₁, E₂=P₄*/|P₄*|, Z_init(y,w)=(Y,c₀Y+W,E₁,E₂)`。

在实际 C 上 Y=y、W=w，故两场是 t=0 的实际 metric 单位场，垂直 `span{T,k}`。该公式在 `r_init=1/1000` 的整个辅助欧氏闭球有光滑延伸，所有分母离零；粗界 `|Y−e₁|≤4r_init, |n−e₂|≤32r_init`、P₃/P₄ 距 e₃/e₄ 各≤36r_init、P₄* 距 e₄≤144r_init 保证非零。这里不是外供“存在连续 near-null frame”。

令 `M_init=1+max||D Z_init||`（该实际闭球）。对第5节**同一预定系数** w₁(s),w₂(s)，明确令

`q(z,s)=g_X(Σwᵢ′Eᵢ,Σwᵢ′Eᵢ)−g_X(R_X(ΣwᵢEᵢ,V)V,ΣwᵢEᵢ)`，

`C_q=1+max_(K×[A,B])||D_z q||`。沿实际状态 ODE，两场平行，故这个显式代数密度才等于实际物理 index density。所有极值都是已定义光滑张量及固定函数在给定紧集上的有限极值，不涉及 Jacobi 解、generic、N 或结论字段。固定

`ε=min(1/8,1/[16(1+(B−A)C_q)])`，

`η=min(r_init/4, ε exp(−L_F B)/(4M_init))>0`。

实际 smooth ODE 的局部存在、紧集 continuation 与 Grönwall 给：|c−c*|<η 时 [0,B] 上实际状态存在，始终在参考状态 ε/4 内；故

`|Q(c)−Q(c*)|≤(B−A)C_q ε/4≤1/64`，

于是 Q(c)<−1/2。这里不是仅说“负指标开”，而是给出了确定半径所依赖的实际函数、紧集及界；Lean 仍须证明这些 ODE/极值接口。

最后定义非空紧集 `C_out={c∈C | |c−c*|≥η}`（例如 antipodal comoving 数据属于它）和实际数

`m_gate=min_(c∈C_out)(|E₋(c)−q−|²+|E₊(c)−q+|²)>0`，

`δ=min(1/1000,sqrt(m_gate)/4)>0`。

正性来自已证 singleton fiber 及 compact minimum。δ 是由展示函数的有限维紧极值定义的**确定实数**，尚未计算十进制/有理数下界，不能把此解析定义称为已实现的数值算法或 Lean 证书。此定义没有循环：背景 metric→参考状态/固定试探→实际导数极值→η→显式 FLRW 端点映射→m_gate→δ→Gate/Ω。metric 本身不依赖 δ 或 N。两门均命中严格 δ 帽时误差和<2δ²≤m_gate/8，故 c∉C_out、|c−c*|<η。

结合第7节，**所有双向完整非零 causal 线**在同一归一化初值集内都被迫落入上述负指标邻域。null 使用真实二维平行 screen；TL 使用其真实三维正定 k⊥ 中的二维平行子空间，绝不把 TL 法空间改成二维，也不要求第三条单位法向在 null 极限连续。TL 的几何 negative-index→共轭点消费者及 affine 传回须另行正式化。

这不是未来法向半线的全称筛选。若 N 按所选 compact-hypersurface 入口组织，此全线证书可作为候选输入；若 N 无条件合取其他载体的全部 future-normal focal 要求，本报告没有证明那些条件。本模型可能还有其他几何入口，不能因选用了 compact Σ₀ 就把其所需的新量词自动视为成立。

## 9. 两个真实完整成员与同一分量

Γ₀ 全实仿射，轴上 strict Ric 且命中两帽中心；整条连续像在 Good∩Gate 并经过 p₀，故属于同一 Ω。

令 `p=1+2/sqrtδ`，并定义

`τ_p(t)=∫₀ᵗ a(u)/sqrt(a(u)²+p²)du, θ_p(t)=∫₀ᵗ p/[a(u)sqrt(a(u)²+p²)]du`。

τ_p 严增双端满射，记逆 t_p(τ)。实际轴线

`Γ_p(τ)=e^{t_p(τ)}(cosθ_p(t_p(τ)),sinθ_p(t_p(τ)),0,0)`

满足 `t_p′=sqrt(1+p²/a²), θ′=p/a²`，真实 g 范数−1、仿射、未来、非零，全实参数。对 |t|≤h，

`0≤1/a−p/[a sqrt(a²+p²)]≤a/(2p²)`，

所以两门角度误差≤h/p²<δ，实际欧氏帽误差更小。Γ_p 同样全在 Good∩Gate、经过 p₀，故是同一 Ω 的完整 TL 成员。既未用空测试族，也未把其他 carrier 的线借来。

这些 unit-TL 线在负 L* 尾部可有负且不 L¹ 的 Ric 密度；本例不要求其满足旧标量平均。对全部 complete TL 的新充分条件来自第8节真实有限负场。没有使用不存在的一致 L¹ 尾控制，故不触发旧近-null 非负积分极限判退。

一个独立 sanity check：θ=π 的轴 comoving 线 t=τ、q=0 只在 (−h,h) 穿过 Ω，t=±h 的两点被帽删除；连续性/测地线唯一性阻止越过该缺点延拓，给实际有限最大域。它说明几何开窗确实允许不完备，并非全背景完备性矛盾。此观察不作为定义字段，也不替代本轮 N 或将来调用 G3 消费者的证明；模型的窗口仍可光滑延拓，不是 EFE/MGHD/曲率爆破声明。

## 10. 表示选择、正式化边界和下一步

| 表示 | 实际优点 | 必须支付的数学义务 | 本轮选择 |
|---|---|---|---|
| `R×T³` | 空间平坦、全局闭角一形式；负 L 常量即可控制轴尾 | 真正的商流形/多图 atlas、转图实际切映射、sameS metric/clock/frame/嵌入载体相容；当前没有可直接复用的完整项目实现 | 保留旧候选，不冒称失败，但不优先 |
| `R⁴\{0}`、径向 S³ | 单个 inclusion chart；紧 S³ 是实际欧氏球面；可复用 BounceWindow 的 open-subtype singleton-atlas 模式；门端点映射可显式写出 | round curvature +a⁻²、增长 L* 与收缩 tube、真实极坐标 jet/pullback、radial time field、实际 compact-S³ embedding | **优先**；本文件给出这些修正的确定公式 |

现有可直接复用的工具是**通用定理**：`generic_of_causal_ricci_ne_zero` 的四维 trace 证明；`AverageIntegralLimit.twoSidedHalfPlateauAverage_iff` 的实际 L¹ 分类；已验 C² actual physical-index 等式和 null 负矩阵消费者。不能复用 BounceWindow 的具体 NCC、Ricci、H 或 witness 当作此模型的结论。

| 义务 | 本轮解析状态 | Lean 状态 |
|---|---|---|
| 明确 global g、全部 cutoff/ramp/数值/极值参数 | 已写完整定义，无自由 witness/provider 参数 | OPEN：没有新增生产模块 |
| 轴 Γ、真实 null/TL clocks、screen K/Ric、尺度 | 已逐式推导；保留正空间曲率和安全 D₀ | OPEN：需实际坐标 jet/连接/曲率证明 |
| Good 开、含整轴和 compact Σ₀；同分量、chronology、全部 max generic | 有独立实际几何/拓扑证明链；不从 complete N 推 generic | OPEN：需 restriction/atlas/smooth→C²/same-carrier 适配 |
| complete⇒cosmic t 覆盖 ℝ | 已给 annulus Γ 界与 log-speed 反证 | OPEN：需全称实际测地线估计 |
| 两门全初值筛选 | 显式纯 FLRW E、singleton fiber、实际 m_gate/δ 定义与证明 | OPEN：需 finite-dimensional compact/flow 等价的 Lean 实现 |
| 全部 complete TL/null 有同一预设形状的负有限场 | 实际 parallel ODE、量化 Grönwall 半径与 density 极值界路线已写明 | OPEN：需参数依赖、TL 三维法空间中的二维嵌入、affine 不变和消费者 |
| 两 complete 测试族非空、same Ω | 两条真实全实仿射轴线及帽/分量含入估计已给 | OPEN：需 inverse integral clock 与 subtype 曲线证明 |
| 一条完整 null 的 L¹/负总 Ricci/负矩阵/¬NewFixed | 本轮同一模型的解析证明链齐备；旧 L¹ 分类可消费负半线 | OPEN：须同一实际 S 的密度识别与 frozen 谓词适配 |
| 新 N、NewFixed⇒N、三支及最终端点 | 未冻结 N；本例仅处理 compact-hypersurface 实例入口 | OPEN；不可据本例代替 G3 其余法向边界量词 |

最省投入的正式化次序：先做 open R⁴\{0} 的 explicit radial forms/metric 与轴 jet；再做独立純 FLRW S³ 的全部 collar geodesic endpoint map/singleton fiber；最后接 compact ODE dependence、Good restriction 和双门。若任何一步实际 Lean 证明失败，保留最小失败命题及日志，不把本解析报告或旧 ABV/新 G1 局部回执当作 G2 验收。
