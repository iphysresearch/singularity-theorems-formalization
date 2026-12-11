# G2 高速实际类时族与 gate 准备：解析路线（NOT PROVED）

2026-11-25 +08；root在Stage34生产999项独立审查冻结期间记录。非已验公开声明，未运行Lean。原ABV COMPLETE，G2/G3/新最终V OPEN。

## 实际族

固定p>0，cosmic密度 ν_p(t)=a(t)/sqrt(a(t)^2+p^2)。由已验1≤a≤sqrt2，ν_p≥1/sqrt(p^2+2)>0。复用已有 BounceWindow.integralClockHomeo 的纯积分-clock定理（不带其metric或witness），构造实际全R时钟 Ψ_p=∫0^tν_p、τ_p=Ψ_p.symm；角 primitive B_p(t)=∫0^t p/[a sqrt(a²+p²)]，φ_p=B_p∘τ_p。

τ′=sqrt(1+p²/a²)，φ′=p/a²，τ″=−p²a′/a³，φ″=−2(a′/a)τ′φ′。实际raw γ_p=expτ(cosφ,sinφ,0,0)。必须从真实whole函数/derivative和实际Γ证明geodesic、norm−1/future/非零/maxuniv/测试，不能停在ODE控制输入。Tube轴上一阶jet与bare相同，可消费现有Γ_nullCircleVector的任意α/β版本。

注意真实RadialWarpConnection.Gam中的 angularQ 是**投影到角向的双线性形式**，不是 edot(V,W)/R！它等于后者减radialU(V)radialU(W)。实际Γ_nullCircleVector的radial系数为−(τ′)²+(1+aa′)(φ′)²、角系数2(H−1)τ′φ′；与raw二阶导合并正好为τ″+aa′φ′²和φ″+2Hτ′φ′。勿误读旧概要里的q记号。

## 同最终载体

先从已验metric_axis_ricci_neg证明任意actual nullCirclePoint(t,θ)∈Good（不仅既定canonical null轨迹），则全部γ_p实际落Good。最后gate在cosmic t=±h，h=1/32，仅保留canonical null的两点附近。族都经过同anchor e0：积分clock与角primitive在0为0，这需真实lemma。

高速p的cosmic角斜率趋于1/a；可用显式差
1/a−p/[a sqrt(p²+a²)] = a/[(sqrt(p²+a²)+p)sqrt(p²+a²)] ≤ sqrt2/(2p²)
得到两gate端点角误差≤h sqrt2/(2p²)，再用sin/cos Lipschitz给实际点距离控制。p充分大通过任意已证正半径caps；全线连续且含anchor，故在同connectedComponentIn。不能把parent或不同restricted carrier的完整族无证明视作最终族。

## 新充分判据，避开旧TL平均条件

实际canonical finite negativeM已证。正仿射缩放归一化高速unitTL初速度后，趋于canonical null初速度；选定两条正屏幕parallel场的真实有限窗ODE连续依赖，将给同实际TL的负finiteM。完整3维Jacobi criterion已在Stage34通过；可将2维试探场嵌入3维但不假定2维Riemann不变。

候选Good轴上所有非零causal实际Ric<0，类时旧平均不能默认为成立；其尾部可能负发散。应对邻近类时线记录真实失败谓词，并由新有限矩阵判据覆盖。本页没有证明任何whole-family N或极限积分。

## ALL complete causal路线仍待证明

真实complete线cosmic clock必须覆盖R：在parent compact cosmic annulus上，实际futurecone/单位方向compact给||v||≤C dt(v)，真实Γ/Hess clock界给|t″|≤C t′²，倒数速度积分/对数下界排除有界cosmic未来，过去对偶。仅在complete guard下用D=R，任意actual maxD需保留。

在t=0正尺度固定τ′=1/sqrt2，初态x∈S3、w=sqrt2V−x满足x·w=0、|w|≤1，形成真实紧集。内collar Q=L=0（整邻域，不止点jet），用同actual初值和geodesic唯一性辨认两gate处裸warp端点。v=|w|，E_v(t)=∫0^t 1/[a sqrt(v²+(1−v²)a²)]，端点方向cos(vE_v)x+E_v sinc(vE_v)w，v=0用连续延拓。两canonical精确端点同时命中强迫v=1及canonical(x,w)，其他紧初态与参考两端点分离；足够小caps使所有complete线初态进入负M开邻域。负M开性必须证明实际geodesic+所选两屏幕parallel ODE的有限窗连续依赖，不能作为field。

全局选中ε或最小自然数cap可从上述已证存在性定义，不能外供negativeM neighborhood。最后实际open gate域的含anchor分量可用ambient局部pathconnected证明open/connected；wholeS3、canonical NL和高速TL的whole-image进同分量，再调用已有restricted surface/null/chronology/genericity字典。以上全部仍NOT PROVED。
