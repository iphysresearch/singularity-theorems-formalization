# G2 解析初筛：判退条件与双潮汐开窗候选

2026-11-24。**G2 OPEN；下文为独立解析推导及待证候选，不是 Lean 回执。** 只读基线 HEAD `77340992a35d132fc48a3f59d4cb5e61de48df9c`、分支 `singularity-lab`。未运行 Lean/lake/leanchecker/验证器，未改生产、锁、旧回执或 HEAD。主代理负责生产 G1。旧 A∧B∧V 的通过不验证本轮新候选。

## 已有对象的精确排除

1. 原 BounceWindow 不能充作 G2：实际公共 `spacetime_nullRicciConvergence` 和 `ricci_null_nonneg` 已证全部非零类光向量 Ricci≥0，因此任何 L¹ 完整类光线的实际总积分不可能严格负。不能仅改测试族名称或复用 actual_goalWitness 来绕过此谓词。
2. 原平面波仍仅为 G1 控制。实际 `PlaneWave.not_causalGeneric`（`PlaneWaveControls.lean`）沿真实最大平行 ∂v 线给出反证。截短其域并不自动修复：即使该方向的最大域有限，沿其每个点的 generic tensor 仍恒零；H 量化全部实际最大因果线，非只完整测试线。
3. 单靠空间平坦 Bianchi I 的负类光全线 Ricci 不足以建立新负矩阵；下节给出直接 factorization 判退。

## 一个可独立形式化的 Bianchi I 判退

取 `g=-dt²+a₁(t)²dx₁²+a₂(t)²dx₂²+a₃(t)²dx₃²`，各 aᵢ 光滑严格正。空间可用 R³ 或 T³；以下局部计算相同。沿 x₁ 主轴类光线，守恒量 `p=a₁² x₁′>0`、类光方程给 `t′=p/a₁`。两条实际平行屏幕标架为 `E₂=a₂⁻¹∂x₂,E₃=a₃⁻¹∂x₃`。空间平移 Jacobi 场 `J₂=∂x₂,J₃=∂x₃` 的系数分别 `A₂(s)=a₂(t(s)),A₃(s)=a₃(t(s))`，均处处严格正。它们互相正交、垂直速度；直接连接计算给 `DₛEᵢ=0`。

Jacobi 约定 `J″+KJ=0` 因而强制

`K=diag(-A₂″/A₂,-A₃″/A₃)`。

对每个光滑紧支撑向量 `W=w₂E₂+w₃E₃`，逐分量分部积分给真实 index form

`Q(W)=Σᵢ ∫ [wᵢ′²+(Aᵢ″/Aᵢ)wᵢ²]=Σᵢ∫ Aᵢ²((wᵢ/Aᵢ)′)²≥0`。

这覆盖整个向量试探空间，不只是固定平行方向，故排除了任意 χ·{1,cos,sin} 六维负矩阵证书。具体可选 `a₁=1,a₂=a₃=exp(δh(t))`，其中 δ≠0，h 为预先固定的非恒定光滑紧支撑 bump。此时 t=s、`K=-(δh″+δ²h′²)Id`，并有

`∫ℝ Ric(γ′,γ′)=-2δ²∫ℝh′²<0`。

该负积分和上面的 Q≥0 在同一完整主轴光线上同时成立。因此该候选的最小失败谓词是 **“存在预定试探空间系数 c，使 cᵀMc<0”**，而不是曲线非空或负 Ricci。

若各 aᵢ 在正数 m,M 之间且在紧时段外恒定，守恒空间动量及 `t′²=ε+Σpᵢ²/aᵢ²` 给非零因果测地线的 t′ 正上下界及所有空间速度上界，实际光滑 ODE 可双端延拓，所以全背景因果完备。空间 T³ 时有紧类空 t=0 载体，但不能通过上述 principal-null N。genericity 仍是单独谓词，此处未冒称全部最大线已经核验。

## 近类光极限必须保留的条件

令 rₙ、r 是同一仿射尺度的真实沿线 Ricci 密度。若各积分存在、所有 `∫rₙ≥0` 且 `∫rₙ→∫r`，则 `∫r≥0`。一个足够且可拆开的条件是：每个紧段上 rₙ→r 的 L¹ 收敛，加两端绝对积分尾部一致趋零。这由分割 `[-R,R]` 和两个尾部、三角不等式直接得到全 L¹ 收敛，再由 `|∫rₙ-∫r|≤∫|rₙ-r|` 得到。若 `∫r<0`，必有某 n 的总积分严格负。

建议最小 Lean 接口先证明实数极限版本（下列只是待编译类型，不是已有声明）：

```lean
{I : ℕ → ℝ} {L : ℝ}
(hI : ∀ n, 0 ≤ I n) (hlim : Tendsto I atTop (𝓝 L)) : 0 ≤ L
```

随后把 I 和 L 实例化为已证可积的同线密度积分。不能删除逼近目标 null 的完整 timelike 测试线。NewFixed 原定义无 L¹ 前提，也不能把非可积函数的 Lean 实 Bochner 积分当成扩展实 +∞。

## 局部双 Brinkmann 候选：轴上计算

取 λ>0，x=(x₁,x₂)，K(s) 是 G1 的转动有限脉冲（或其下述小尾修正）。令

`A(u,x)=xᵀK(u)x, B(x)=λ|x|²,`

`g=-2du dv+|dx|²-A du²-B dv²`。

在明确的小横管 `|x|<ρ` 上选择 `|A|,B<1/2`，uv block determinant 为 `AB-1<0`，故真实 Lorentz 签名；`∂u+∂v` 严格类时，du+dv 是严格 temporal covector。轴 x=0 上全部一阶 metric derivatives 为零，故 Γ=0，实际轴线

`Gαβ(s)=(αs+u₀,βs+v₀,0,0)`

是全实数仿射测地线，`g(G′,G′)=-2αβ`，时间方向 α+β>0。屏幕 Eᵢ=∂xᵢ 实际平行；由二阶 metric derivatives 直接得到

`R(Eᵢ,k)k=(α²K(u)+λβ²Id)Eᵢ,`

`Ric(k,k)=α² trK(u)+2λβ²`。

1. 目标轴 null α=1,β=0 保留 G1 的 K、负 L¹ 总 Ricci 和同一负六维证书。
2. 任一轴 unit timelike `2αβ=1`、α,β>0 在脉冲外有实际 Ricci 常正 `2λβ²`。因此真实有限段及大 plateau 积分受正尾支配，β→0 时该尾不一致可积。这避免前节的“非负 TL 全线 L¹ 极限迫使 null 非负”障碍。**这些 TL 密度非 L¹；不能写其 Lean 实 Bochner 全线积分为 +∞。**
3. 轴 parallel-v null α=0,β>0 具有正屏幕 λβ²Id，原平面波的自动 generic 反证已不适用；但这不证明所有非轴最大线 generic。

该小管模型的坐标投影沿全局类时 ∂u+∂v 到 R³，限制在任意类空三维子流形上的微分是局部同构。若该子流形非空紧，则其像同时是 R³ 中非空开集和紧集，不可能。因此它**不能采用紧类空超曲面入口**；需改紧空间或另证实际陷俘面。未证明全部完整非轴曲线的 N，不是 G2。

## 更有希望的紧空间开窗版本（仍未冻结、未证明）

用 `R_t×S¹_z×T²_(x,y)`，角坐标一形式 dz、dx、dy 是全局闭一形式；令 `du=(dt+dz)/√2,dv=(dt-dz)/√2`（不把 u,v 假设成全局实值函数）。给定小 ε>0，定义

`A(t,x,y)=2ε²[K₁₁(√2t)(1-cos x)+K₂₂(√2t)(1-cos y)+K₁₂(√2t)sin x sin y],`

`B(x,y)=2λε²[(1-cos x)+(1-cos y)],`

`g=-2du dv+ε²(dx²+dy²)-A du²-B dv²`。

若 ε 按预先算出的 sup|K| 与 λ 选得使 `|A|+B<1`，g 为真实光滑 Lorentz，t 为 temporal，完整 t=0 的 T³ 是实际紧嵌入类空超曲面。轴 x=y=0 仍全部 Γ=0，E₁=ε⁻¹∂x、E₂=ε⁻¹∂y 真平行；二阶导数恢复恰好 K(√2t) 与 λId。目标 null 是 `t=z=s/√2`（z 取圆周类），轴 TL 是 `t=s/√(1-v²),z=vs/√(1-v²)`、0<v<1，二者全实 affine、非零并指向未来。目标 null 的 K 恰等于 K(s)。

全背景在有界正尺度及静态尾条件下可能因果完备，故不能同时把所需全部 N 直接当作已证。引入与 BounceWindow 同类的两道真正开窗：取很小 h>0，在 t=±h 只保留严格小帽 C±，中心为目标 null 在该时刻的空间点；其余时刻不删除空间点。开域

`U={ (t,p) | (t≠-h ∨ p∈C₋) ∧ (t≠h ∨ p∈C₊) }`。

这保留 t=0 整个紧 T³。目标 null 穿两个帽中心；固定足够接近 1 的 v<1，轴 TL 的两门端点也留在帽内，从而保留实际完整 TL 与 null 各一条。所有未被证明的量词如下，任何一项未闭合都不能提交 G2 witness：

| 义务 | 可推进的实际证明办法 | 当前状态 |
|---|---|---|
| 完整非零 causal 线必穿两门 | temporal t、紧空间有限时段系数界给 `|d(log t′)/dt|≤C`；若 t 有限上/下界则 t′ 有正界，与全实 affine 参数矛盾 | OPEN；不能仅引用 intent |
| 两门强迫初始数据接近目标 null | 小门区放在同一实际凸 normal neighborhood；dt=1 的因果初始向量紧。帽缩向两个 null-related 端点时，任何反例子列极限必须是唯一真实 null geodesic；故全数据进指定开邻域 | OPEN；必须证明所有 complete 线而非样例 |
| 预定负试探证书在邻域稳定 | 同一个预设 χ/频率，实际有限流与平行二框的连续依赖使各 M 项连续；负 cᵀMc 为开条件。两横向正交场可在近 null 的 TL 中保留，作为真实三维正定 normal space 的二维子空间 | OPEN；TL 不能伪装成二维 quotient，需嵌入真实 index |
| H 的所有最大线 generic | 不能由只对 complete 的 N 推出，也不能由门截短而忽略。原 K 紧脉冲外轴 null 被门挡在单侧会造成 nongeneric 最大线，故原紧脉冲直接开窗版本在此失败 | **明确未通过** |
| 去除上述轴尾退化 | 可取 `K_tail=K_pulse-r(s)Id`，如 `r=1/(100(1+s²)²)>0`。目标 trace 更负且 L¹；Q 固定方向增加正项；trial 的增量≤`(25/16)∫r=π/128`，远小于已得负裕量 `(15π/2)-87/4>1`，所以同一负证书保留。r 在任何开区间不恒定，轴各斜率不会恒久 tidal 全零 | 轴解析修复；全部非轴 generic 仍 OPEN |
| 显式参数和同载体形式化 | 固定 ε、h、帽半径和 v 的明确公式/不等式，构造 T³ atlas 与门域 restriction，完整线与同一紧 t=0 carrier 的 C∞→C² 适配 | OPEN；不能用“存在合适小量”当最终明确模型 |
| 全称 N 与 NewFixed⇒N | 冻结逐线旧 scalar 或真实有限矩阵的析取，并把实际 normal 初始数据的边界条件逐支加入；只在紧 hypersurface 分支不需曲面 boundary term | OPEN；此报告不冻结主 N |

尾修正负裕量的数字由研究草稿界：`Q≤-(3/80)200π+87/4=-(15π/2)+87/4`；r 的积分为 π/200，乘 |V|²≤25/16 得 π/128。截断 χ≤1，因此同一试探系数仍负。所有这些还是待 Lean 验出的解析推导。

## 交付范围与下一步

本报告新增的是：两个可精确定义的失败谓词（Bianchi I 的全向量 Q≥0；紧脉冲直接开窗后的轴单侧 nongeneric），一个可独立形式化的 L¹ 极限否定引理，以及一套有实际度规/轴 Ricci/仿射线的紧空间开窗候选。没有证明 G2 的全称 N 或全称 generic，没有无参数实例定理，没有冒用 G1 平面波。最先应形式化 Bianchi I factorization 或总积分闭性失败判定，再决定是否投入 T³ 开窗模型；主代理可以同时推进 G1 真实负 index→共轭点。

没有新增文献优先权或超出指定文献的适用性主张。单线 fixed-direction 分离不等于 G2 全局适用范围扩大。G2/G3/V 均保持 OPEN。


## 后续精化：先把 all-maximal generic 变成实际 Ricci 的严格开域计算

上一节的正 λ、整 T³ 候选仍保留 OPEN/轴尾失败记录。一个更容易隔离 H 的变体把另一方向屏幕取 `L=-λId`，λ>0。轴上现在

`Ric(k,k)=α²trK-2λβ²<0`

对任意非零因果 k（允许横向分量 w，`2αβ≥|w|²`）成立，只要 trK<0；因为 α=β=0 会强迫 w=0。这给轴的**全部**因果方向的 pointwise generic，非只几条轴 geodesic。单位辅助范数的实际因果方向集合紧，严格负有实际裕量，metric/Ric 连续遂给轴附近 open tube 的同性质。尾取 `K_pulse-rId`、`r=1/[100(1+s²)²]>0` 保证轴 trK 全时严格负，且沿目标 null 仍 L¹/负总积分/负六维证书。正 λ 版本的 TL 正尾论证不再适用：新版本 TL 可以违反旧平均条件，必须在所有 complete TL 上实际使用新负 index。不可暗中保留“所有TL仍符合旧条件”。

这里允许把 `Good={p | ∀非零因果v, Ric_p(v,v)<0}` 作为**由实际度规计算得到的**开域筛选，然后证明其开性、轴和整个 compact collar 的含入，以及最终同一连通分量。不能把 Generic、N、焦点、全局核心或端点当 Good 的字段。最终明确模型仍须给出实际函数和下列含入证明；“挑一个合适 open component”本身不构成 G2 回执。

### 真正的 collar 仿射 clock 与 screen 额外项

取全局 `R_t×T³_(z,x,y)`，a(t)>0 光滑、有界且离零有界；在 |t|<1/2 为 `sqrt(1+t²)`，在 |t|>2 为 1，中间用事先固定 smooth transition。未给出具体全局 a 和全部导数界前仍是候选。用

`g₀=-dt²+a(t)²[dz²+ε²(dx²+dy²)]`,

`θ₊=(dt+a dz)/√2, θ₋=(dt-a dz)/√2`。

波项使用实际平行屏幕尺度：近 x=y=0，`A=a²ε² xᵀQ(t)x`、`B=a²ε² xᵀL(t)x`，加到 `g=g₀-Aθ₊²-Bθ₋²`；周期化仍用前面的 (1-cos,sin sin) 精确二阶 jet。波项及其所有一阶导数在轴消失，所以轴的二维基底 metric 始终是 `-dt²+a²dz²`，不再是 flat 的 (s,s) 公式。

真实未来 null 的 affine clock 定为

`s(t)=√2∫₀ᵗa(τ)dτ,  t′=1/(√2a), z′=1/(√2a²)`。

s(t) 是全实数严格增双射，实际曲线由逆 clock 给出。两条平行屏幕 `Eᵢ=(aε)⁻¹∂xᵢ`。其 baseline tidal 为

`κ(t)Id, κ=(a′²-aa″)/(2a⁴)`。

波项贡献 `a⁻²Q`，所以实际目标

`K_actual(s)=κ(t(s))Id+a(t(s))⁻²Q(t(s))`。

若要指定 `K_target(s)`，须逐项选

`Q(t)=a(t)²K_target(s(t))-(H²-a″/a)Id/2,  H=a′/a`。

这项 κ 不可省。内 collar 的 Q=L=0 时 κ<0，已经是实际 Ricci 严格负的 generic collar。负 trial 的支撑安排在 a=1 的外段，那里 s=√2t+常数，可用已证仿射平移/尺度字典保持原预设试探空间。目标全 null Ricci 是这些 compact collar/transition 项与 L¹ 负尾之和，需要实际积分证明，不能直接沿用原 plane wave 的 Ricci 公式。

轴 unit timelike 的真实 clock 由守恒 p>0 得

`t′=sqrt(1+p²/a²), z′=p/a²`,

`σ_p(t)=∫₀ᵗ a/√(a²+p²)`,

并以 σ_p 的逆给 t(s)，再积分 `dz/dt=p/[a√(a²+p²)]`。a 及其倒数有界使 σ_p 双端满射，从而这是真正完整非零 affine TL。null 的 `dz/dt=1/a`，且

`0≤1/a-p/[a√(a²+p²)]≤a/(2p²)`。

故门宽 δ、门时 h 一旦冻结，可选明确 p²>h sup_[−h,h]a/δ 来保 TL 两门端点；不能继续写 v 恒定时的 flat-affine 公式。

### 一个明确的轴 Ricci buffer 不等式

记 `A₀=a″/a, η=-2A₀-H², c=A₀+2H², κ_N=H²-A₀`。在实际轴 null 正交基 U,V 及两个屏幕中，background Ric 为

`Ric₀(k,k)=κ_N(α²+β²)+2ηαβ+c|w|²`。

新增波项仅改 `Ric_UU` 和 `Ric_VV`，增量为 `trQ·α²+trL·β²`。因为 causal 给 `|w|²≤2αβ≤α²+β²`，有

`Ric₀(k,k)≤C(t)(α²+β²)`,

其中可选真实光滑上界 `C=κ_N²+η²+c²+3`，利用每个 |x|≤x²+1。在任意过渡紧段直接取

`Q=L=-(C+1)Id`

就给 `Ric(k,k)≤-(C+2)(α²+β²)<0`。这不是“足够大”的未定参数。内 collar 保持 Q=L=0、Ric₀ strict negative；在仍有 strict negative 的重叠段，用预定 smooth convex ramp 加入这些负半定轴 Ric。a 已恒为 1 后，Q 可 convex ramp 到原 pulse 加负 L¹ 尾（只需 trQ<0），L ramp 到 -λId；轴 Ric strict negative 始终保留。所有 ramp 必须放在固定负 trial 支撑之外。**尚未写出实际 a、ramp 的完整公式、C² 导数界和全周期 metric Lorentz 界，也未形式化上述 Ric。**

### 可执行的全称开窗路线

1. **complete ⇒ t 双端覆盖。** 在任意有限 t slab，紧 T³、实际 Lorentz cone 和 temporal dt 给 `|空间速度|≤C₁t′`，连接系数有界给 `|t″|≤C₂(1+C₁)²t′²`。故 `|d(log t′)/dt|≤C`。若完整 affine 曲线的 t 有限上界，t′≥t′(s₀)exp(-CΔt)>0，与 s→∞ 矛盾；过去同理。必须证明并用于所有 complete TL/null，不能漏掉 affine 完整而 cosmic time 假定有界的线。metric 需先扩展到完整 slab，域边界不能当未证 ODE 延拓接口。
2. **紧归一化初值和真实门选择。** 用 t=0、dt(k)=1 的全部非零 future causal 初始数据 C，有限空间及 cone bound 使 C 紧。预先取足够短 ±h，使端点和因果曲线均在同一实际 causally convex normal chart；时间参数化 geodesic flow 给连续端点映射 `E:C→T³×T³`。目标两个 null-related 端点的 fiber 必须由实际唯一性证明仅有目标初值 c₀。对于负 index 连续性产生的开邻域 O⊂C，`E(C\O)` 紧且不含目标端点对；其正距离 m 给门帽半径 δ<m/4。这样全部 complete 曲线的实际两门端点强迫初值属于 O。δ 必须由这个实际已构造的 flow/compact minimum 定义并证明正，或给更强明确 Gronwall 数值；不能留作外供“gate provider”。
3. **真实 TL/null 的统一二维负场。** 初值靠近目标 null 时，`span(T,k)` 的 Gram determinant 不为零。用实际投影和 Gram–Schmidt 在其正交补内选连续两正交单位向量，沿真实 geodesic 平行移动。TL 时这仅是三维正定 k⊥ 中的二维子平面；不声称完整三 frame 在 null 极限连续。原固定 χ/频率/系数 c 不变。有限 affine 区间真实 flow、parallel ODE、Riemann 连续依赖给实际 index 连续且保持<0；null 和 TL 分别调用真实共轭点定理。尚无此 all-complete Lean 证明。
4. **all-maximal generic 与 same-spacetime。** 先从实际 Ric 算出 Good 开、含整个轴圆柱与内 collar。取含同一 compact t=0 T³ 的开连通分量，并与两门开域相交后再取同一分量。两条显式完整轴线都在 t=0 与该载体相交，以整条连续路径含入同一分量；compact载体连通故全含。每点所有非零 causal 的 strict Ric⇒generic，独立覆盖所有最大域 D（包括有限短域），不依赖 complete⇒N 的测试族。还须证明分量开、限制 atlas/度规及真实 geodesic/parallel/curvature 的相容。这一步若仅把 Good 当结构假设而未证明实际含入，仍是未完成。
5. **冻结 N 和严格性仍独立。** 只有上述全称全部过 Lean 后才有真实 G2。N 必须把 complete 测试线、旧 scalar 或新有限矩阵的触发及各 normal boundary 条件明文定义；本候选选择 compact hypersurface 分支只减轻实例的 normal 量词，不免除 G3 其余两支的实际证明。负 L¹ null 只给 ¬NewFixed，不能替代 N 的证明或直接给全局端点。

因此此 refined 方案目前**没有核实的非轴 nongeneric 反例**，但也没有已证的 all-maximal generic；它把阻断精确缩到实际 Ric 计算和 strict-negative open-domain/同分量含入。原正 λ 整 T³ 版本的非轴分析仍 OPEN；不以“generic 微扰存在”作替代。
