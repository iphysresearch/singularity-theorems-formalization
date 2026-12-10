# 实际径向 angular/null coframe 草稿

2026-11-25 +08。状态：**解析核对；两份 Lean 文本 NOT COMPILED、NOT IMPORTED**。只写本项目新 notes/logs，未运行 Lean/lake/validator，未修改生产、根、audit、HEAD 或旧回执。root 已从第一份历史草稿复制生产 RadialWarpNullCoframes 并独立修编；此事实不将历史草稿改为已验。

## 最小接口与真实假设

`SG_TIDAL_RADIAL_ANGULAR_COFRAME_20261125.lean.txt` 定义实际 E4 上全函数 `circleSquare`、`circleForm`、`angularEtaCoefficient`、`angularEta`、`doubleNullPlus/Minus`。E4 保留工程现有 Pi 范数和真实 CLM，没有引入另一内积范数或不存在的全局 R×S³ 图。

令 R=∑zᵢ²，W=z₀²+z₁²，t=log(R)/2，u=radialUForm。对任意 a，η=a(t)/(√R√W)·(z₀ dz₁−z₁ dz₀)，θ±=(u±η)/√2。全函数利用 Lean 实数除法和 sqrt 的总定义；**光滑结论只在实际开域 W>0**。W>0⇒R>0，所以可限制已有 cosmicTime_contDiffOn。η/θ± 的 C∞ 仅需 a:C∞；无需把 positivity、genericity、曲率或端点结论设为字段。u 在 R>0 上是实际 fderiv cosmicTime，CLM 等式由已有逐向量导数引理 ext 得到。

第一草稿已封存，不回写 root 发现的 elaboration 修复：inverse 可直接用 `.inv`，常数 smul 的函数/标量类型需明确。这些是草稿风险，不是新的数学假设。mathlib 的实际 API 为 `ContDiffOn.sqrt`（输入值非零）、`.div`、`.smul`、`ContDiff.fun_comp_contDiffOn`、`ContinuousLinearMap.contDiff`；中心平方根用 `Real.sqrt_sq (Real.exp_pos t).le`。

## 已验实际 P/F/e/k/l 的点值消费草稿

`SG_TIDAL_RADIAL_NULL_COFRAME_VALUES_20261125.lean.txt` import root 的 `RadialWarpNullCoframes`，只提出新的点值引理，不重算 connection/frame/curvature，不重复 quadraticAmplitude。

P=eᵗ(cosφ,sinφ,0,0)，F=eᵗ(−sinφ,cosφ,0,0)，已有实际 eᵢ=eᵗ/a·ev(i+2)，k=αP+βF，其中 α=1/(√2a)、β=α/a；l=(aP−F)/√2。任意 t、φ 下：

| 向量 | u | η | θ+ | θ− |
|---|---:|---:|---:|---:|
| P | 1 | 0 | 1/√2 | 1/√2 |
| F | 0 | a | a/√2 | −a/√2 |
| eᵢ | 0 | 0 | 0 | 0 |
| k | 1/(√2a) | 1/(√2a) | 1/a | 0 |
| l | a/√2 | −a/√2 | 0 | a |

k 行使用 a(t)≠0；已有实际模型的 a≥1 给出它。其余各点值允许任意 a（除法仍为实际总函数），不需额外光滑性。先证 W(P)=R(P)=exp(t)²，再将两根各化为 exp(t)，得到 η 系数 a/exp²；circleForm(P,F)=exp²。一般向量的 θ±(αP+βF)=(α±aβ)/√2 使固定仿射尺度可见，最后消费已构造 actualVelocity。草稿包含 l 的点值，但没有声称由点值推出 full-parallel；后者已有 Stage14 独立证明。

已有准确 API 位置：RadialWarpDerivatives:69 `fderiv_cosmicTime`；RadialWarpCurvature:12/15 `radialUForm/radialUForm_apply`；RadialWarpNullCoordinates:21/31/60 `nullCirclePoint_radiusSquare/cosmicTime/nullCircleVector_radialU`；RadialWarpNullScreenPoint:20 `nullPointScreen_u`；RadialWarpNullScreenParallel:91 `nullPointL_u`；RadialWarpNullFrame:12 `nullCircleVelocity_eq_pointK`。读时各 SHA 在配对 snapshot，源码可能由 root 继续正式修编，故这些读时 SHA 不借未来回执。

## 与历史 raw a dφ 的区别及实际 jet

在 W>0 上 raw=a/W·(z₀dz₁−z₁dz₀)，新 η=√(W/R)·raw。中心 W=R，所以共向量**点值**相同；offaxis 不同，导数不宣称相等。实际负二次 coframe metric perturbation 的幅度 A=B=DA=DB=0 时，Stage15 真实 product 2-jet 只消费 coframe 点值，所以两者产生相同中心 metric 0/1/2jet，前提是分别实际光滑并实际构造了 metric germ。这不把拟议 Hessian、Γ、Riem 结论当输入字段。结合 root 的实际 HessScreen=Q+Qᵀ，θ+(k)=1/a 给 ΔK=Sym(Q)/a²；仅在另证 Q 对称时可写 Q/a²。

## 双 null Lorentz 路线只读核对

所读 `SG_TIDAL_DOUBLE_NULL_LORENTZ_ROUTE_20261125.md` 未发现明显解析错误。对实际 b0-正交单位 T/S、u=−b0(T,·)、η=b0(S,·)，令 c=1+(A+B)/2、d=1−(A+B)/2，−2<A+B<2，则 c,d>0。V=UT+ES+W 的 P=b0(W,W)+cU²+dE² 对非零 V 严格正，直接展开确为 b(V,V)=P+2U b(T,V)。因此真实 T 的 b-正交补正定，且非零 b-causal 时 U*b(T,V)<0。这是可形式化点态 Lorentz/时间定向路线，不是已经构造全局 LorentzMetric/chronology 的回执。

路线的 tube/cutoff 粗界也一致：ρ²=1/[100(1+a²)(1+Σ)]，Σ 为 Q/L 八个系数平方之和；Σ|Cij|≤4+Σ/2，|qᵢqⱼ|≤q²，cutoff 非零处 q²<ρ²，得 |A+B|≤4/100<2。ρ²≤1/100<1/4 使支持位于 W/R>3/4。需要逐条正式证明实际 cutoff 范围、support/plateau 及补集附近恒零的光滑拼接。

紧 S³ 载体包含 W=0 点，**不能把全时空缩到 W>0 后仍宣称保留整个该载体**。正确待证接口是波幅 tensor 的实际 cutoff 在 W 补集邻域恒零，允许全 punctured domain 光滑延拓。笔记的 a(log√R) 与实现 a(cosmicTime) 在 R>0 上相等，准确 mathlib 引理 `Real.log_sqrt`。

## 验证和剩余边界

本次运行：仅 sed/rg/git read-only、Python 新文件写入和 SHA256 回读；**零 Lean/lake/validator 命令**。两份文本未入主入口、未编译，不能借 Stage15 的 895 项回执。root 的新生产运行使用独立 tag。

仍 OPEN：全域实际截断双 null LorentzMetric/Spacetime、Good 开域和同分量、实际嵌入紧 S³、双门及所有 complete causal 初值控制、所有 maximal causal generic、全部完整 TL/null 的 N 与族非空、同一指定 null 的真实负 L1 Ricci 与有限负矩阵、同 S 的 ¬NewFixed；G1 通用 frame/quotient/affine/reflection、G3 N 冻结及三入口端点链、新 final V。本草稿不扩大 G2 声明。
