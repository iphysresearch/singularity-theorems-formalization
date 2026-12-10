# D2 同 G2 标准 Cauchy 紧性：三桥完整草稿

2026-11-26。状态：**完整普通证明 + 全部关键 Lean proof attempts 已交付；NOT COMPILED，未构成新生产数学回执。** 本代理未运行 Lean、lake、scanner、validator；未修改 production/root/audit/scripts/HEAD。第一批六稿的 OPEN 是当时尚未写出的三桥，原 sealed 文件保留。本稿补齐全部三桥的完整 proof attempts，不以重复 OPEN 清单代替工作。

真实 G2 的时空、time field、实际全 S³ 初始载体不变；原 ABV/G1/G2/G3 与 D3 工作不重写。没有把旧 `C2Q3Spec.C2CauchySurface`（仅 maximal causal geodesics）冒称标准 Cauchy，也没有使用旧 inconsistent double-meet provider。

## 1. 第三批新稿与完整证明内容

| 新稿后缀均 20261126 | 完整 proof attempts |
|---|---|
| `CAUCHY_SPLICE_ACHRONAL_DRAFT.lean.txt` | 实际 open 拼接域；其 OrdConnected；每个有限闭片的同一 PW 曲线；两端 raw 尾部 cosmicTime/no-end；标准 all-inextendible-TL Cauchy → 同一 Sigma 的 actual achronality。 |
| `CAUCHY_HIT_CONTINUITY_DRAFT.lean.txt` | 实际 fixed-time map 连续；同 Sigma 的 Chron-open strict bracket；所有 ε 的 hitTime 连续；实际 choose projection 连续；从已证 retraction 推出的满射与 Sigma 连通。 |
| `CAUCHY_OPEN_PROJECTION_DRAFT.lean.txt` | partialSource 的实际 raw scalar homeomorphism 是 open map；同投影点确实由同一 actual component 的 partial flow 相连；饱和集恒等式；quotient/retraction → projection open；joint actual partial domain open。 |
| `CAUCHY_COMPACT_MAIN_DRAFT.lean.txt` | 全 S³ actual normalization；用 `−cosmicTime(x)∈Dₓ` 的 open 条件构造实际 ambient tube；projection 限制 I 的 open embedding/local homeomorphism；compact/open/closed/connected → Sigma compact；same-G2 标准 timelike/causal Cauchy + noncompact 的无参否定。 |
| `CAUCHY_COMPACT_ROOT_CONSUMER_DRAFT.lean.txt` | 只 import SingularityLab 的真实类型/任意 Sigma 消费者/axioms 清单。 |

没有把 achronality、projection continuity、projection surjectivity、local homeomorphism 或 compactness 填进任何新结构字段。唯一全局输入是准确数学定义的标准 all-inextendible-TL Cauchy 条件；投影由它作用于已构造的 actual raw maximal orbit 后 choose 得到。

## 2. 拼接域为何可用

对实际 finite PW timelike `γ:[a,b]`，x=γ(a)、y=γ(b)，选

\[
 D=((a,\infty)\cup(a+D_x))\cap(({-\infty},b)\cup(b+D_y)).
\]

该式直接是两个 open union 的交，含 `[a,b]`；其 OrdConnected 由原 `Dₓ,Dᵧ` 的实际 interval 性逐项证明。拼接函数在 t<a 用 raw x-orbit，在 t>b 用 raw y-orbit，中间用 γ。两接缝值是原实际端点，不假装导数连续。任意有限片按 a、b 分段，同一拼接函数上的 PW.trans 完成。

若拼接线过去端在 X 中收敛，尾部 cosmicTime 恒等式使参数趋于有限 r；IsGLB 给 r<a，再由 raw continuity 与原 component 的 `closure∩times⊂dom` 把 r 接回拼接域，与其开放性矛盾。未来端对偶。故该曲线适用于标准 Cauchy 定义，两个 Sigma 端点会违反唯一参数交点，得到 achronality。

## 3. 连续性与开放性没有预加载

hitTime 的连续性逐 ε 使用实际两侧 raw orbit 点和 `chron_open`。近邻轨道的唯一 Sigma 交点若在括点之外，拼接实际类时段得到两个 Sigma 点间的 Chron，正好违反刚证明的同一 Sigma achronality。这里既没有平滑 Sigma 的输入，也没有预供 projection regularity。

projection open 的证明先构造固定 t 的 partial-flow open map：actual Carrier 和 partialSource 都通过 open embedding 进入 E4，乘 `exp(t)` 是真实 `Homeomorph.smulOfNeZero`。再由 actual component shift 证明同一 projection 纤维恰好是该 partial-flow orbit，得到饱和集等式；已证 projection retraction 的 quotient 性把饱和集开放性传给 Sigma。

在 I 上用实际 normalize(x)=exp(−cosmicTime x)x。对 I 的任意相对 open W，定义实际 ambient open

\[
 O=n^{-1}(W)\cap\{x:(-\tau(x),x)\text{ 位于 actual partial domain}\}.
\]

I 上 cosmicTime=0，故 W⊂O；O 中每点沿同一实际 component 到达 n(x)∈W，故 π(O)=π(W)。于是 π|I open；normalize∘π|I=id 给 injectivity，获得所要求的 actual local homeomorphism。此路无需另写一般 flow-box/IFT。

## 4. 建议 production promotion DAG

以下 module 名均有对应已交 draft 内容，不依赖未知 theorem/provider：

1. `StandardCauchyCurves` ← `SG_TIDAL_D2_STANDARD_CAUCHY_DEFS_DRAFT_20261126.lean.txt`
2. `RadialWarpGateCauchyPolar` ← `...CAUCHY_RADIAL_POLAR_DRAFT...`
3. `RadialWarpGateRadialOrbit` ← `...CAUCHY_RAW_ORBIT_DRAFT...`
4. `RadialWarpGateCauchyProjection` ← `...CAUCHY_PARTIAL_PROJECTION_DRAFT...`
5. `RadialWarpGateCauchyAchronal` ← `...CAUCHY_SPLICE_ACHRONAL_DRAFT...`
6. `RadialWarpGateCauchyContinuity` ← `...CAUCHY_HIT_CONTINUITY_DRAFT...`
7. `RadialWarpGateCauchyOpenProjection` ← `...CAUCHY_OPEN_PROJECTION_DRAFT...`
8. `RadialWarpGateCauchyCompact` ← `...CAUCHY_COMPACT_MAIN_DRAFT...`

`CAUCHY_COMPACT_TOPOLOGY_DRAFT` 是独立纯 topology leaf，最终实际 main 稿已直接给出同一论证，可选择独立 promotion 或仅保留研究辅助稿。

## 5. 可主张范围与真实余项

完成 root promotion/check 后拟主张：**同一实际 G2 不能存在非紧标准 Cauchy 集。** 因而指定文献包含非紧 Cauchy 前提的分支在该同一实例上有必要输入失败。GH 仅出现在被否定合取的公共包装中，不进入 HP 主 theorem 假设。没有证明 GH 的真假、没有声称不存在任何紧 Cauchy 面、没有顺带判定各篇文献的紧 Cauchy/物理输入分支。

当前余项是对完整草稿进行实际 Lean 检查和必要的语法/API修复、生产根导出、actual types/axioms/VALUE 路径消费者、独立复核和后续统一新 V。任何草稿未通过前，不能把上述拟公共定理标为 kernel-proved；旧回执不验证这些新文件。
