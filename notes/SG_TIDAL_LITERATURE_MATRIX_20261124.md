> 2026-11-25 更新：当前实际 G2 为同一连通 gate 时空内的完整嵌入 S³；旧 T³ 候选叙述仅作历史。最新一手量词、适用状态与 G1/全球实例边界见 [Stage44 文献更新](SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md)。新增 NCC、类时 Ricci 与独立双端点必要条件的 Lean 验收见 [Stage45 报告](SG_TIDAL_STAGE45_REPORT_20261125.md)。Borde 全文仍 UNKNOWN，不据此声称超越其定理。

# 转动潮汐研究的一手文献矩阵

2026-11-24，Asia/Shanghai。本报告只增添文献与解析比较，不修改生产声明、冻结谓词或旧回执，不运行 Lean/lake/validator。读取工作树时 HEAD 为 `e040ee45ba2694df4cb0bbbdb9f8da9bc038c553`；主程序同时开发，故这不是固定源码验证。新 G1/G2/G3/V **均未由本报告标记完成**。来源逐项见 [provenance JSON](../logs/tidal_literature_source_provenance_20261124.json)。旧 [BounceWindow 报告](P07PLUS_BOUNCE_GOAL_REPORT_20261124.md) 只作导航和项目基线，不代替原文。

## 比较口径

项目符号为 `J″+KJ=0`、`r=tr K=Ric(k,k)`、`Q_K(W)=∫(|W′|²−⟨KW,W⟩)`。下文 HP 三入口指：紧无边 achronal 集；闭陷俘面；某点发出的**每条过去**或**每条未来**类光生成线最终再会聚。它不表示可混合选择每条生成线的时间方向。

`APPLIES` 只对指定命题、指定数据和已列出的假设使用；`FAILS(P)` 表示给出了失败谓词 P 的证据；`UNKNOWN` 表示至少一项量词、几何或实现义务尚未验证。`ANALYTIC` 和 `LEAN` 分开登记。特别是 G1 的一条光线不是 G2 的同一时空全称见证，未来完整法向半线也不是双向完整测试线。

G1 比较对象分为未截断 `K=D−Id/5` 与研究脉冲 `K̃=a²K−(a′²+b′²)Id`，`a²+b²=1`。其转动负试探场、脉冲和实际各向异性 wave 的完整证明尚未全部验收。当前阶段2已验的实际物理指标恒等式、代表相容、周期均值及正超解逐点界，见 [阶段2回执范围](SG_TIDAL_STAGE2_REPORT_20261124.md)。`ScalarPicone.lean` 在本次读取时仍为开发文件，本报告不给它补验收。

G2 专指 [独立初筛报告](SG_TIDAL_G2_SCREEN_20261124.md) 的负 `L=−λ Id` 双潮汐管、紧 `T³` FLRW collar 和双门开域候选。旧 Bianchi I 主轴候选和具有平行类光方向的单 Brinkmann wave 均已登记判退，不能取代这个候选。G2 尚无实际 Lean 度规/`H∧N`/全称测试线证书。

## 实际读取的原文与命题

### Tipler 1978，Theorem 4，印刷 pp.2526–2527

原文条件：全部类光向量 NCC；**每条双向完整仿射类时测地线**的全线 Ricci 积分非负，等号仅当该线密度恒零；genericity；chronology；HP 三入口之一。结论为因果不完备，未指定未来或类光类别。该定理没有非紧 Cauchy 面/GH 条件；不能拿同文其他定理的 covering 条件替换它。[原始论文扫描](https://electronicsandbooks.com/edt/manual/Magazine/P/Physical%20Review%20D/PhysRevD%201970-1981/root/data/PhysRevD%201970-1981/pdf/PRD/v17/i10/PRD_v17_i10_p2521_1.pdf)，[出版 DOI](https://doi.org/10.1103/PhysRevD.17.2521)。

本轮读到了原始 PDF 的浏览器抽取全文和定理段，未取得本地 PDF 字节；APS 返回401，镜像直接下载 TLS EOF。故不虚填源 PDF SHA。原文 generic 张量的 OCR 有损，本报告只保留其命名条件，不照录损坏公式。原文全线积分不应被悄悄改写成项目未假设的 L¹ 条件。

### Chicone–Ehrlich 1980，Theorem 2.5，印刷 pp.312–313

原文 Eq.(15) 为

`∀ inextendible affine causal γ:(a,b)→M, liminf_(u→a+,v→b−) ∫_u^v Ric(γ′,γ′)>0`。

两端独立趋向**实际最大域端点**，不预设 `(a,b)=ℝ`。再加 chronology 和 HP 三入口之一，得到因果不完备；无额外独立 generic 条件。Theorem 2.3 的单线版本才从完整 `γ:ℝ→M` 的双端严格正下极限推出共轭点对。[原论文作者名下托管副本/OCR](https://www.academia.edu/114303766/Line_integration_of_Ricci_curvature_and_conjugate_points_in_Lorentzian_and_Riemannian_manifolds)，[出版 DOI](https://doi.org/10.1007/BF01303279)。

该副本含原文页码297–316，确实读到了 Eq.(15) 和定理段；不是根据综述补写。原维数下界字形在 OCR 中有歧义，通维版本保留像素核对义务；**四维适用性无该歧义**。直接下载403、Springer PDF 地址返回 HTML，无原 PDF SHA。

### Borde 1987

[出版 DOI](https://doi.org/10.1088/0264-9381/4/2/015) 与书目身份已定位。出版社 PDF 地址返回 HTML，ADS 返回405，作者站直接访问证书验证失败，浏览器读取作者站超时。未关闭证书验证、未绕过登录。**未读到原始全文**，故区间积分的精确量词、重复区间条件、genericity、全局入口及结论方向全部 `UNKNOWN / PRIMARY_ACCESS_OPEN`。二手所述的 Borde 条件不充作本轮反证依据。

### Kánnár–Rácz 1992，Proposition 3.3，印刷 p.2844

对一条因果仿射段 `γ:[a,b]→M`，选**一条平行单位类空、垂直 γ′ 的场 E**，令 `k_E=⟨KE,E⟩`。要求 `t₁,t₂∈(a,b)`、`0<δ≤(t₂−t₁)/2`、`[t₁−δ,t₂+δ]⊆[a,b]`，且 `k_E` 分别在两个端点邻域 `[tᵢ−δ,tᵢ+δ]` 不变号，满足

`∫_(t₁)^(t₂) k_E ≥ 2/δ`。

则扩大的段上存在共轭点对。它不要求线完整或长度极大，不自行给出时空不完备。试探空间为 `X=fE`；不是随参数转向的 E。**两个阈值均包含等号。** [作者提供的原出版 PDF](https://www.kfki.hu/~iracz/sgimp/Kannar%20Janos%20tudomanyos%20dolgozatai/Kannar-Racz-10.1063%401.529967.pdf)，[本地原 PDF](../sources/KannarRacz1992_tidal_20261124.pdf)。

已逐像素读取 [正确 p.2844 渲染](../logs/KannarRacz1992_p2844_primary_v4_20261124.png)；[tile/页对象/SHA记录](../logs/KannarRacz1992_p2844_primary_v4_20261124.json)。较早误标页码/反色的解码文件仅为失败中间件，不是定理依据。

### Galloway–Senovilla 2010

沿余维 m 的类空载体 ζ 的法向生成线，令 `P` 投影到平行运输的 `Tζ`，`r_P=R(N,·,N,·):P`。Proposition 2：未来完整法向线若 `∫₀^∞r_P>θ(n)`，则有 ζ 焦点；无需 θ 为负。余维二 null 情形才有 `r_P=Ric(N,N)`。[原文 v2](https://arxiv.org/pdf/1005.1249v2)，[本地 PDF](../sources/GallowaySenovilla2010_tidal_20261124.pdf)。

Theorem 2：非紧 Cauchy 面、闭类空 ζ，并对**每条未来不可延拓法向 null 线** `γ:[0,a)` 要求 `∫₀^a r_P>θ(n)`，得到**未来 null 不完备**。Theorem 3 的 HP 型版本仍要求 chronology、genericity、全局 strong energy condition，以及全部法向线的投影潮汐条件和闭 future-trapped ζ；不能把 Proposition 2 的弱积分条件直接替换掉其全局 SEC。原文 Eq.(3.2) 含实际第二基本形式边界项。

### Fewster–Galloway 2011，Theorems 5.1、5.2

对每条指定载体发出的**未来完整**法向线，存在可依线选择的 `c≥0`，满足

`liminf_(T→∞)∫₀^T exp(−2ct/d) r(t)dt > θ(p)+c/2`。

Theorem 5.1：`d=n−1`，单位类时，光滑紧类空 Cauchy 面，GH，结论**未来类时不完备**。Theorem 5.2：`d=n−2`，仿射 null，紧 acausal 余维二面及其两支已定尺度未来法向，**非紧 Cauchy 面**，结论**未来 null 不完备**。没有另外的 HP generic 假设。[原文 v3](https://arxiv.org/pdf/1012.6038v3)，[本地 PDF](../sources/FewsterGalloway2011_tidal_20261124.pdf)。

5.1 后的注释允许只用紧 acausal 类空面及其 `D(S)`，亦指出只检验 S-rays 已足够；因此“尚未证明候选 GH”本身不构成排除该系列的理由。

### Fewster–Kontou 2020，出版版

其符号为 `(+---)`、会聚 `ρ_FK=Ric_FK(k,k)≤0`；相容转换后 `ρ_FK=−r_project`。Theorems 3.1/3.2 用每条未来完整法向线的条件

`∃c≥0, c/2+liminf_(T→∞)∫₀^T(1−t/T)² exp(−2ct/d)ρ_FK(t)dt < −θ₀`。

TL：`d=n−1, θ₀=K`；null：`d=n−2, θ₀=(n−2)H`、`g(Ĥ,k)=1`。全局分别用紧 Cauchy 面，或紧 achronal 余维二面加非紧 Cauchy 面，输出相应**未来**不完备。[出版原文](https://eprints.whiterose.ac.uk/id/eprint/155342/8/Fewster_2020_Class._Quantum_Grav._37_065010.pdf)，[本地 PDF](../sources/FewsterKontou2020_tidal_20261124.pdf)。

§4 改用所有实 `f∈C∞₀(int I)` 的标量 QEI 型上界 `∫ρ_FK f²≤Q_m||f^(m)||²+Q₀||f||²`，`m≥1,Q_m>0,Q₀≥0`；常数对所有长度 `τ` 的单位 TL 法向段或 Ĥ-长度 `ℓ` 的 null 法向段统一。4.2/4.6 加初段 `ρ_FK≤ρ₀≤0` 与 `−θ₀≥min(d/τ₀,ν*)`（null 以 `ℓ₀` 替换）；4.4/4.8 改用每条法向段的实际过去延长、统一有限过去下界及 `−θ₀≥L₁+L₂`。null 条件使用 Ĥ 归一化长度和原文密度，4.6/4.8 得 `<ℓ` 的未来不可延拓 null 线。`ν*`、`Lᵢ` 是原文规定的函数，不是可任意选择的参数；不删除初始边界项。

### Fewster–Kontou，2021 预印本 / 2022 相关出版

此次读取固定 `arXiv:2108.12668v1`。Theorem 5.1 要求实际 `(M,g,ω)` 为 Definition 3.2 的 `φmax` 半经典 Einstein 解、Hadamard 态与 Wick 平方界；光滑类空 Cauchy 面 S；统一 `τ,T₀` 使每条长度 τ 的单位法向 TL 线按 Definition 3.1 为 `T_t=T₀(1−t/τ)` regular；统一初段 `ρ_FK≤ρ₀≤0` 和规定初始收缩。结论为从 S 出发的未来 TL 曲线长度不超过 τ、**未来 TL 不完备**。定理本身未要求 S 紧。[实际读取 v1](https://arxiv.org/pdf/2108.12668v1)，[arXiv 版本/相关出版 DOI记录](https://arxiv.org/abs/2108.12668)。未以未读取的出版版替换该 v1。

## 逐项适用性矩阵

以下失败推断是**本项目的解析计算**，不是论文声称覆盖/排除本候选。G2 一栏的“条件解析”以实际度规、Good 开域和相关完整线尚待构造为前提，不能升级为存在时空的 Lean 结果。

| 原命题 | G1 单线/控制实现 | G2 负 L 双门候选 | 当前证据层级 |
|---|---|---|---|
| Tipler Thm4 | `FAILS(NCC)`：未截断 trK=−2/5；研究脉冲 trK̃≤0 且确有负点。整个 wave 另 `FAILS(all-max generic)`：平行 ∂v | 若目标完整 null 的 L¹ 总 r<0，必有负点，故 `FAILS(NCC)`；**候选存在仍 UNKNOWN** | G1 trK 的逐点等式 LEAN；脉冲/实际 wave与G2为 ANALYTIC/OPEN |
| CE Thm2.3/2.5 | 目标完整 null 的全线总 r<0，故双端下极限 `>0` 失败；未截断为趋向−∞ | 同一目标 null 一旦实际实现，其负 L¹ 总积分足以否定 Eq.(15) 的全称式 | G1 未截断迹已 LEAN；脉冲 L¹、实际仿射线与G2仍 ANALYTIC/OPEN |
| Borde 1987 | `UNKNOWN` | `UNKNOWN` | 原文访问 OPEN；不据综述判定 |
| KR Prop3.3 | `UNKNOWN`：严格固定方向下界还须覆盖原文实际分段线性试探，才可登记 trigger 失败 | 同一目标线的严格下界及原文试探类桥都待证；其他线 UNKNOWN | 阶段2逐点残差界 LEAN；全部单位方向/脉冲/分段 C¹ 或 H¹ 延伸须有独立回执，不提前记 FAIL |
| GS Prop2/Thm2 | `UNKNOWN`：负总 Ricci 不决定带初始 θ 的半线投影不等式，未指定实际载体 | 对紧超曲面分支不能改用余维二 null 结论；其他载体/θ/normal-family UNKNOWN | 初始几何、全称法向条件和 Cauchy 假设未证 |
| GS Thm3 | 控制 wave `FAILS(SEC)`，并有 generic 失败 | 严格负因果 RicGood 若实际成立则 `FAILS(SEC)`；候选仍 OPEN | G1/G2实际模型比较为 ANALYTIC |
| FG Thm5.1 | `UNKNOWN`：一条完整 null 不检验 TL normals；无指定紧 S 数据 | 对下文指定 Σ₀，候选未来完整 normal 若按计划实现，`FAILS(weighted condition on every future-complete normal)`；其他 S/其他方法 UNKNOWN | 条件 ANALYTIC，非 Lean 时空判退 |
| FG Thm5.2 | `UNKNOWN`：缺实际余维二载体、两法向分支、非紧 Cauchy 与全部半线估计 | `UNKNOWN`；T³ collar 不等于已证 Cauchy，也不自动排除其他域/cover 的定理 | 未证明该原定理假设，也未全面反证 |
| FK2020 §2 向量指标方法 | **方法层 APPLIES**：任意正交向量场的指标变分早已包含转动场；六阶矩阵是可计算证书的选择。具体 wave/边界数据仍 UNKNOWN | `UNKNOWN`：不能从目标线的负指标推出每条 complete 线或 surface focal 输入 | 项目实际 lift/index 等式已阶段2 LEAN；不作变分原理优先性声明 |
| FK2020 Thm3.1 | `UNKNOWN`：单 null 不检验 TL 条件 | 对指定 Σ₀ 的同一 normal，符号转换后条件失败；其他初始 S UNKNOWN | 条件 ANALYTIC，详见下文 |
| FK2020 Thm3.2/4.6/4.8 | `UNKNOWN`：负 ANEC 不否定 θ 阈值、加权平均或 QEI | `UNKNOWN`：全部初始面、normal affine normalization、QEI 和全局条件未闭合 | 不宣称排除所有 Fewster null 结果 |
| FK2020 Thm4.2 | 未指定 TL 初始数据，UNKNOWN | 对指定 Σ₀ 的 normal 若 r<0，则 `ρ_FK>0`，初段 `ρ_FK≤ρ₀≤0` 失败；其他 S/4.4 UNKNOWN | 条件 ANALYTIC；QEI 全称估计没有证明 |
| FK2021v1 Thm5.1 | `UNKNOWN(SEE/state/T-regularity)` | 同左；若沿用 Σ₀ 亦有初段符号失败，但尚无同一实际量子解 | 没有 SEE、Hadamard 态、Wick 界证书，不能自称量子定理反例 |

## 两个需要保留的解析推断

**KR 等号的排除需要严格下界及其试探类延伸。** 对平行单位 `e=(cosφ,sinφ)`，把正超解 u 作相移。项目已证的 `95/128≤u≤161/128`、`Hu≥1/64` 给 `Hu/u≥2/161`。分部积分的解析路线为

`Q_K(fe)=∫u²((f/u)′)²+∫(Hu/u)f²≥(2/161)∫f²>0`，`f≠0`。

这里还须把完整单位方向穷尽、相移及积分证明验收入 Lean。对研究脉冲拟使用实际 IMS 恒等式

`Q_K̃(fe)=Q_K(afe)+Q₀(bfe)`。

若 af 非零则第一项严格正；否则 bf 非零且紧支撑，`∫((bf)′)²>0`。但是原文使用连续分段 C¹ 的线性坡道，不能仅凭 C∞ 紧支撑版本就登记 KR 失败。还须逐段证明积分恒等式，利用 f 连续使内部边界项 `[(u′/u)f²]` 相消，或以严格的 H¹ 密度延伸接上坡道类；再处理脉冲乘积。此桥未验收，表中保持 UNKNOWN。**只有非严格 `Q≥0` 也不足以排除原含等号阈值。**

另须保留原文选择端点的机制：两个端邻域分别允许 `k_E≥0` 或 `k_E≤0`。Lemma 3.1 对给定 g,h 选择 `ã∈[t₁−δ,t₁]`、`b̃∈[t₂,t₂+δ]`，使 `∫_ã^b̃ fδ² k_E=∫_(t₁)^(t₂) k_E`。取 `g=h=t/δ` 后，选端坡道才满足 `Q(fδE)=2/δ−∫_(t₁)^(t₂)k_E≤0`。不能固定使用最外两端坡道并忽略负 k 的边缘贡献。完成试探类桥后，这才与严格下界矛盾；它仅比较原 Proposition 3.3 的充分条件，不否认实际转动向量的共轭点。

**双门筛选不能替代 Fewster 的未来法向量词。** G2 初筛的全线控制同时使用过去门和未来门；只未来完整的曲线可避开过去门限制。在 Σ₀=`{t=0}≅T³` collar 上，`a=√(1+t²)` 给 `θ₀=3a′(0)/a(0)=0`。取 `z₀` 为未来门目标 null 中心，轴上 comoving 线

`γ(s)=(t=s,z=z₀,x=y=0), s≥0`

在所写实际度规的轴上满足单位仿射 TL 方程：`g_tt=−1, Γ(∂t,∂t)=0`。若 Good 分量、门帽和未来轴覆盖按候选计划证明，该线未来完整而可能过去不完整，沿线 `r_project<0`。于是对所有 `c≥0`，FG5.1 的加权左端非正，而阈值 `θ₀+c/2≥0`，严格大于不成立；FK3.1 的 `ρ_FK>0` 使左端非负，不能严格小于 `−K₀=0`。这给出**同一指定初始面**的精确失败谓词，不给出其他初始面或 S-ray 弱化版本的失败。

FK 的符号转换尤其要保留 `liminf(−I_T)=−limsup(I_T)`，不能把负号移过 liminf 后仍写 liminf。FK2020 的 `(1−t/T)²` 也不能删除成 FG2011 的权重。全线负积分本身既不排除初始 θ 很负时的 focal 判据，也不否定高阶 QEI 的全部测试函数条件。

## 仍须完成的 V 与数学义务

1. Borde 1987 原文访问；CE 通维下界的原版像素核对。Tipler/CE 现有读取证据没有可复现的本地原 PDF 字节，后续若公开可取，应另存新来源文件并哈希，不把现有失败记录覆盖成成功。
2. G1 的固定方向严格积分下界、预定截断负余量、有限脉冲、实际各向异性 plane wave 及 complete/generic 失败线取得实际 Lean 类型/公理回执；不拿这一控制 wave 声称 G2。
3. G2 的实际 Lorentz 开域、同一连通分量/紧嵌入载体、所有最大因果线 generic、两类 complete 非空、全部 complete 线新条件和目标负 L¹ null 同时完成。当前没有任何论文比较可替代这些全称证明。
4. 先冻结 G3 的真实曲线量词和 surface/point-source 边界项，再逐篇重新判断 APPLIES/FAILS；任何 future 或 past 不完备结论都应按相应方向验证，不能从 HP 的方向不定结论自行加强。
5. 新 G1/G2/G3 同一源码完成后，才由主程序进行新 V 的隔离 clean/fresh/公理验证。本报告不运行验证、不变更 HEAD、不标记 goal 完成，也不作“历史首次”或“超出全部现有论文”的声明。
