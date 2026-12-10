# D2 NormalShape / FutureNormal / S-ray 独立数学复核

2026-11-26。审查者 `/root/d3_homothety_family`，不是所审三稿作者。本审查不评价审查者自己编写的 Cauchy 稿，也不是外部人类同行评审。仅只读作者稿、实际生产定义及本地 FG 原 PDF；未运行 Lean/lake/scanner/validator，未修改作者稿、production/root/audit/scripts/HEAD。

**结论：普通数学链得到支持，未找到实质反例；新增稿仍 NOT COMPILED，不能据此标记 Lean 验收。** 有一项明确的 tactic 修复建议，以及 literal 文献 S-ray/长度接口和初始均曲率字典的后续义务。它们与“数学命题错误”分开记录。

## 1. 输入、模型与量词冻结

审查全文/分段读取：

- `SG_TIDAL_D2_NORMAL_SHAPE_20261126.lean.txt`；
- `SG_TIDAL_D2_FUTURE_NORMAL_20261126.lean.txt`；
- `SG_TIDAL_D2_NORMAL_SRAY_20261126.lean.txt`；
- 对应 `NORMAL_SRAY_README` 与 `FUTURE_NORMAL_DRAFT`。

实际源码核对 `RadialWarpControlProfile/ControlTraces/Collar/NullRicciTail/TubeScalar/TubeBound/TubeMetric/ControlledSpacetime/ControlledSliceRicci`，以及 `DoubleNullMetric`、实际 Gate 构造、`C2EmbeddedCarrierChart`、`maxGeo_spec` 和 `IsMaximalSpacetimeGeodesic.extend`。

对象始终是同一个实际受控 metric，同一个 `GateCarrier ε`（ε>0），以及同一个完整 `radiusSquare=1` 嵌入 S³。最终 wrapper 固定 ε=`G2Strict.radius`，没有再选半径、曲面或时空。全域 metric inequality 实际比 Gate 更强：对所有 `z∈RadialWarp.domain` 和所有 V 成立。

future normal 的合法域是 `I=(-1/64,∞)`；其总存储函数在域外 clamp。新实际最大仿射 G/D 只要求 I⊆D 及 EqOn，不预设 I 最大或 D=ℝ。S-ray maximizing 量化同一个 Gate 中**全部**原有 finite piecewise C¹、非零 future causal 竞争曲线，起点可为完整 S³ 上任何点，未缩为选定 basepoint 或 D(S) 内曲线。

## 2. 全域控制条件：逐步独立验算

令 actual null affine clock 为 k(t)。生产 warp 满足 `1≤a(t)≤sqrt 2`，故 `k′=sqrt 2 a≤2`，k 严格递增且 k(0)=0。因此 t≤1/2 时 k(t)≤1，目标 pulse 的自变量 k−10≤−9，确实位于其左侧实际零 germ 中；不是把 cosmic time 和 affine pulse time 混为一个变量。

早期 pulse=0 时，给定同一实际

\[
 R=a(t)^2r_0(k(t))\ge0,\quad c=cTrace,\quad d=youngD^2/P\ge0,\quad P>0,
\]

有 `q=−R−c/2`、`l=−(c²+c+2+2d)/2`。独立平方分解给

\[
 -l\ge\frac78+d>0,\qquad
 \frac35(-l)-q
 =R+\frac35d+\frac{(3c+4)^2+2}{30}>0.
\]

所以 c 在 collar transition 中为任意实数也不会破坏 dominance；没有需要额外控制 cTrace 的隐藏假设。

t>1/2 时，生产 `collarWarp_tail_jets` 确实给 a=1、a′=a″=0，所以 c=1、youngD=4，`l=−2−16/P≤−2`。实际 rotatingD 的顶特征值是 1（另一个是 −1），故 rotatingK≤(4/5)Id。pulse 的 `A²+B²=1` 与非正导数平方项保留该上界；targetK 另减正 r₀Id。因此 qStar≤(3/10)Id。这个界足够推出所用 dominance。乘同一个非负 actual blend 保持两个二次型不等式，包含 blend=0 情况。

这里需要的是二次型全称，而作者 `rayQuad` 展开了全部四个矩阵项，没有漏掉 off-diagonal 或替代为 trace 不等式。

## 3. separate abs bound 与 double-null metric

旧 `|A+B|` 确实不足以单独证明所需 metric lower bound；作者没有错误地直接使用它。新稿将两个已存在的 individual amplitude absolute bounds 相加，再使用同一个 actual cutoff 的 `ratio<rhoSquare`、`absEnergy≤8+energy`、`rho_weight_bound`，实际推出

\[
 |A|+|B|\le2/25.
\]

cutoff=0 单独处理；cutoff>0 时用其真实非负性和 ≤1。没有把 `|A+B|` 误替为 `|A|+|B|`。

对实际 double-null coordinates u、v 和 residual r≥0，metric 是

\[
 -u^2+v^2+r-\frac A2(u+v)^2-\frac B2(u-v)^2.
\]

若 A≤0、B≤0，perturbation 两项非负。若 A>0，所用恒等估计

\[
 \tfrac32(u-v)^2+12v^2-(u+v)^2=\tfrac12(u-5v)^2
\]

给出 metric 加 u²的下界

\[
 (1-6A)v^2+\left(-\tfrac B2-\tfrac{3A}{4}\right)(u-v)^2+r\ge0.
\]

因为 A≤2/25，第一系数至少 13/25；A≤(3/5)(−B) 给第二系数至少 A/12。actual background residual positivity 的已有签名只需 unit timelike T 与 T⊥S，不额外漏掉未知 regularity；另一个 residual_norm 身份已使用 S unit。nonangular 点的 perturbation 真正为零，background clock bound 单独证明。因此全域 `g(V,V)≥−(dCT(V))²` 得到支持。

## 4. 针对性反例尝试

| 尝试 | 独立检查结果 |
|---|---|
| V=actual radial T，Q 的正方向让 g(T,T)<−1 | dominance 给 A+B≤(2/5)B≤0，所以 `g(T,T)+1=−(A+B)/2≥0`；反例失败。 |
| u/v 极大或接近类光，mixed term 放大 | 上述两个非负平方系数同时控制所有实 u,v；不是只查 bounded normalized sample。 |
| collar transition cTrace 很负导致 q>0 | 早期 exact SOS 在所有 c∈ℝ 成立，l 的更强负控制补偿。 |
| pulse 在 t≤1/2 已开启 | actual k(t)≤1，将其自变量严格放在 pulse 左零 germ；未发生。 |
| ε 很小，新 normal 起点不等于 anchor | s=height 处精确是 pointPlus，负 gate 被合法域避开；range∪完整 S³ 的 preconnected 论证把它放入同一 anchor component。仅 ε>0 足够。 |
| clamp 的角点破坏测地线 | 角点在 −eta，不属于开域 I。所有导数先使用 I 内的实际 germ；没有在 clamp 域外声称 geodesic。 |
| 从 S³ 另一点绕离轴的竞争曲线更长 | 全域 metric bound 对任意速度成立，所有原 PW 竞争曲线的端点 CT 差都是 s；长度不能超过 s。 |
| II 只 trace 为零，仍有剪切 | 稿中证明了全部 bilinear II=0 和 tangent covariant derivative of actual N 为零；不只是一个 trace。 |

没有构造数值程序抽样来替代这些全称解析判定。

## 5. 未来方向、长度与实际 S-ray

未来 clock 正向并不是从新 lower bound 猜出来的。生产 `Tube.metricField_future_iff` 已在 actual full domain、actual nonzero causal vector 上证明 future pairing 与 `radialU>0` 等价；作者在每个实际 causal piece 上完整传入了 nonzero、causal 和 future 三项。

每段的 raw chart C¹ 性来自原 `IsPiece.c1` 和实际 OpenMetric inclusion chart；`d(CT∘c)/dt=radialU(c,c′)` 是 actual chain rule。metric lower bound 和 U>0 给 `sqrt(−g(c′,c′))≤U`。U 在每段连续，因此 interval integral/FTC 合法；随后 PW properTime additivity 覆盖有限所有片。竞争者起点整个 S³ 上 CT=0，终点 normal(s) 的 CT=s，得到 length≤s。

实际 normal 自身 unit、CT=s，故 properTime[0,s]=s。`CausLen` supremum 稿包括 reflexive zero case，并使用一条真实 causal segment 证明上界被取得，故其 set 非空且有界；没有空 sup 或 `sSup` 不可用的问题。

实际 maximal development 的证明正确使用生产 maxGeo/maxDom 和 geodesic uniqueness/extension。I 中 germ equality 给 velocity equality，故未来所有 s≥0 的 unit norm、长度与 maximizing 性传到同一个 G/D；D 的左端没有被确定，全部 D 中 future nonzero cone 由初值传播。没有把未来完整 halfline 误标成双侧完整测试线，也没有把它与 HP 总定理输出的不完备线强行相同。

## 6. actual normal 与 II=0

生产 `metric_unitSlice_germ` 是 ambient neighborhood germ，足以先识别 Dg/Γ；它不是仅在球面上的 metric value equality。a′(0)=0 后的实际 connection 身份给 `V+Γ(V,z)=0`，对所有 edot(z,V)=0 成立。actual graph 的 sphere germ 证明其真实 tangent map 落在该 kernel，因此 normality 与 full bilinear II=0 是同一嵌入载体上的结论。

只需作者写出的 metric smooth / parameter chart C²；没有要求 C² geodesic flow，也没有把 timelike normal 输入 null-normal predicate。`SG32Spec.nullSecondFF/chiForm/nullExpansion` 在这里只用其明确展开的 algebraic expressions；命名中的 null 不是额外几何断言。因为 tensor 全零，任何后续一致的 mean-curvature/expansion sign convention 都取零，但仍须提供与指定论文所用 actual unit normal/三维 tangent frame 的身份桥。

## 7. 具体意见与验收边界

**R1 — 非实质数学错误；建议修正 tactic 证书。** `normalDraft_nonPulse_dominance` 的结论真。当前 `nlinarith [sq_nonneg (c+1/2)]` 未必足够生成 dominance 所需证书；直接加入 `sq_nonneg (3*c+4)` 与上面的 exact SOS 最清楚。此意见不是声称实际编译失败；审查者未运行 Lean，root 的真实报错才决定是否需要该修复。

**R2 — actual future inextendibility 的 typed adapter。** 当前公共候选用 actual maximal G/D、∀s≥0∈D、unit norm及全程长度来描述 S-ray。若指定文献消费者使用“作为连续因果曲线没有 future endpoint”的谓词，应补一个显式定理，而不要只依 S-ray 命名。普通数学没有障碍：normal 上 CT=s，若 s→∞ 有 X 中极限，连续 CT 会给有限极限，与 identity atTop 矛盾。对 G 的未来尾，用 EqOn I 传递。这是很小的独立 adapter，未发现反例。

**R3 — 曲线类别/长度字典的准确范围。** 候选已覆盖项目原有限 PW C¹ 类的**全部**竞争者，包括 whole S³ 任意起点。这一点可以验收为该精确类的 S-distance equality。若 literal FG distance 采用更广的 continuous 或 locally-Lipschitz causal curve 长度定义，则只比较 endpoint causal relations 不足以推出 supremum equality。需要固定论文采用的约定，或给保长度字典；另一条直接路线是在 actual locally-AC causal curves 上用 a.e. chain rule、metric lower bound 与 FTC 重证同一长度估计。作者已明确标注该边界，因此不构成其当前精确声明的错误；在该 adapter 完成前不能悄悄扩大声称的曲线量词。

本地 FG PDF 印刷 pp.12–13 的 S-ray 描述确实是 ambient M 中的 future-inextendible unit timelike geodesic实现从 S 的 Lorentzian distance；其后明确讨论 D⁺(S)/D(S) 的放宽。候选没有把 M 换成任意更小域，也没有由未判定 GH 推断不适用。上述 curve-length convention 在相关段落没有独立展开，不能仅凭词语 “S-ray” 自动证明与新 Lean conjunction 同型。

**R4 — 文献消费者仍独立。** II=0、同未来完整 actual normal、实际 Ricci<0（且初值 −12）得到支持，但 GS/FG/FK 的具体 projected curvature、归一化、初始 θ/K 与 integral/liminf 条件仍须各自 literal consumer。不能把这一条 timelike normal 当成 null-normal 分支，或由它自动处理所有全局几何/物理前提。本审查不标记 D2 全部比较完成。

一个可直接继续的正向几何输入：每个原非零 PW causal piece 都有 continuous `dCT/dt>0`，所以 FTC 给严格正的端点 CT 差；有限片相加仍严格正。完整 S³ 上 CT=0，故原 PW 类意义下它实际 acausal，不需先假设它 Cauchy。这可补 FG p.13 Remark2 所用 compact acausal 几何输入的相应字典，但没有证明原 Thm5.1 的 GH/Cauchy 假设；更广 causal 类仍遵守 R3 的长度/类别边界。

**R5 — 内核状态。** 所有源码阅读和普通数学支持均不代替 root 的独占编译、实际类型/公理/root/VALUE 审计。作者三稿的 imports 有 intended promotion names，不能因文件形式完整计为 root 已导入。审查期间 root 的 `tidal_normal_shape_r1` 是唯一编译；本代理没有启动或干预它。

## 8. 处置建议

在 root serial promotion 后可接受：actual same-gate future unit normal、同 actual S³ 的 full II=0，以及原 PW 类的 complete-future actual S-ray/实际最大 D。R1 按真实报错处理；R2 给显式小 adapter；R3/R4 在指定文献消费者中逐项保留准确状态。没有需要换模型、附加控制条件或缩小原 PW 量词的实质数学修补。
