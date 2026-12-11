# HE 闭段 intrinsic C¹ approximant 适配稿

2026-11-26。**NOT_COMPILED 完整 proof attempts；root solecompiler。**
只新增本说明、两个 `.lean.txt` 候选及新 logs seal；未改生产、根入口、audit、脚本、
旧 sealed 或冻结表，未运行 Lean/lake/scanner/validator。本稿不自称独立复核，不将
FG51-R.C0HE 或总 goal 标完成。d3 的原页端点约定检查与独立审查是另外的证据。

## 新类及其实际数学意义

`HEWithinC1TimelikePiece ε σ a b` 只有三项输入：a<b；原始 E⁴ 坐标
`t↦(σt:E4)` 在 **Icc a b 上**的 `ContDiffOn ℝ 1`；对每个 **Ioo a b 内部**
参数，实际 preferred-chart velocity 落在同 Gate 的 future `TCone`。
σ 的 codomain 已是实际 `GateCarrier ε`，故 whole-image carrier membership 是真实的。

端点只具有 within-C¹ 正则性；未要求实际 total representative 在 a、b 两侧可 C¹
延拓，未要求 endpoint 的全域 `deriv` 存在或 timelike。任意闭段曲线的域外存储不参与
这个条件。候选 `HEWithinC1TimelikePiece.congr` 证明同一闭段 pointwise 数据下该类
不变，`heWithinC1_properTime_storage_invariant` 证明实际 properTime 不变。
它们使用的是开内部的真实函数 germ 和既有实际积分 congruence，不是忽略端点条件的
口头约定。

`interiorC1At` 明证每个内部参数具有实际 manifold C¹ germ：闭段在内部是一个邻域，
所以 within-C¹ 变成普通 `ContDiffAt`；实际 Gate 的 inclusion chart 再给 `C1At`。
这不将端点升成双侧 C¹。

实际分析链为：

1. `ContDiffOn ℝ 1 raw (Icc a b)` 转写成 `uIcc a b` 上相同命题。
2. 使用锁定 Mathlib 的 `ContDiffOn.absolutelyContinuousOnInterval`，导出真正 AC。
   此 API 在 `Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean:312`，原声明
   仅要求 `ContDiffOn ℝ 1` 于 uIcc，未要求端点外侧 extension。
3. `volume.ae_ne a` 和 `volume.ae_ne b` 去掉两个 null singleton。每个剩余闭段参数
   都在 Ioo 内，实际 `TCone.cCone` 给所需 `CCone`。这是全体积 a.e. 的条件命题，
   恰好匹配既有 `gate_AC_causalOrZero_length_bound`。
4. 调用该已验收的 same-metric AC 定理，得到实际
   `properTime σ a b ≤ CT(σb)−CT(σa)`。输入中没有额外的长度、上界或 S-ray 字段。

`heTimelikePiece_to_withinC1` 把生产旧 `IsPiece TCone` 的闭段双侧 C¹/全段 TCone
条件降为新条件，证明它确为子类。反向包含不声明。未来仅要求内部 timelike 的新类更大，
因此原 HE intrinsic C¹ approximant 的这项端点约定不会造成遗漏。

## 固定端点、whole-image ambient neighborhoods 与 ENNReal 长度

第一模块定义 `HEWithinC1TimelikeLengthSet`。它量化实际 σ、a<b、上述 within-C¹
timelike 条件、**两个固定端点**、whole closed image包含于给定 U，并将 l 定义为实际
Gate `properTime` 的 `ENNReal.ofReal`。U 不是曲线空间的模糊邻域，仍复用实际
`HEOpenImageNeighborhood ε K`：实际 ambient open region 包含目标的整个 image K。

新 image-envelope 仍为

`inf_{U ambient open, K⊆U} sup(insert 0 actualWithinC1TimelikeLengths(U,x,y))`。

零 baseline 保留空 approximant 约定；全载体 U 存在。每个 actual approximant 的实际
AC 时钟界先独立证明，再以全载体这个合法 U 得 **所有目标迹**的 envelope 上界。
此步甚至不要求目标迹连续，更不对其坏参数求导。新空集零定理及 whole-image/端点
相同的 trace-invariance 也明确给出。

旧实际 approximation set 逐个 U 包含于新集合，故旧 envelope≤新 envelope。
不声称任意迹上两种 envelope 恒等。对于实际 smooth unit normal，原 `IsPiece` 证明
给它在每个 U 中的真实 self-approximant。其 actual properTime=s，故新 envelope≥s；
时钟上界又给≤s，从而两种端点约定在这条实际法向上都取 s。

任何采用原 HE C¹ approximants 的 length，只要其原 approximants满足这里的 closed
within-C¹/内部futureTCone，便由新更大集合的上界覆盖；而同一实际 smooth normal
本身是原 C¹ approximant，提供原 length 的下界。无需证明任意 continuous causal trace
可 AC 重参数化，也不将其原参数的导数积分冒充 envelope length。官方 HE 的具体端点
与曲线定义核对仍由 d3/root 记录，本候选只补其数学端点鲁棒性。

## whole-S³ 距离与同一实际最大域

第二模块定义包含所有 continuous maps 的比较 length superclass，外加显式 reflexive
zero case。它不是“所有 continuous maps都是causal”的断言；只是每个 literal HE
continuous causal trace 因连续性属于这个更大的 length 比较类。对它们的上界来自
第一模块的实际 approximant AC 界，没有附带目标曲线的 provider。

同一 whole embedded S³ 的每个点 cosmicTime=0，normal(s) 的 cosmicTime=s。
故从任意该初始点到 normal(s) 的所有目标迹 envelope length≤s。smooth normal
自身有同样 length=s，因而新 ENNReal ambient S-distance=s。s=0 单独用零距离约定，
不声称非平凡 constant pause 满足 HE strict local-order causal 定义。

最终 `positiveNormalHalf_same_extension_heWithinC1_SRay` 消费已选择的 actual G/D、
actual maximality、合法 half-domain⊆D、同域 EqOn，并返回 **原 same maximal G/D**，
future无 carrier endpoint、每个 s≥0∈D、actual properTime=s、新 envelope=s、所有
continuous competitors的上界，以及 whole-S³ 新 distance=s。既不重新选延拓，也不
设 D=ℝ；没有额外 GH、Cauchy、domain-of-dependence 或 physical assumption。

## 文件、依赖与后续验收边界

* `SG_TIDAL_D2_HE_WITHIN_C1_APPROXIMANTS_20261126.lean.txt`，拟生产模块
  `SingularityLab.Geometry.HEWithinC1Approximants`。实际依赖已build的
  `RadialWarpHEEnvelopeLength`、已验 AC Gate 长度和 PW chart 字典，以及 Mathlib AC。
* `SG_TIDAL_D2_HE_WITHIN_C1_SRAY_20261126.lean.txt`，拟生产模块
  `SingularityLab.Geometry.HEWithinC1SRay`。依赖第一模块和已验 normal无未来端点。

两个文件均为显式 proof attempts；没有 axiom/sorry/admit、结论字段、假定 bound、假定
S-ray 或期望 reparameterization provider。没有提高 heartbeat/recursion depth。
本轮未编译，因此 API/elaboration 仍须 root 串行核对，尤其新结构 method 的隐式 ε、
`IsEmbedding.continuousOn_iff` 的函数合成和 inf/sup 定义展开。数学链无需新增几何条件。
kernel/public type/root import/实际proof VALUE边/axiom/fresh回执应由 root 另行产生；
本稿的字节 seal 只支持复核和promotion，不替代这些验收。
