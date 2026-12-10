# 来源、逐页读回与证据边界

更新日期：2026-10-31（SG-10；最新段“2026-10-31 SG-10”在文件末尾；SG-07、SG-06、SG-05 及更早各段保留）。以下“用户材料”起各段原写于 2026-10-28（Asia/Shanghai），后续轮次的段落按日期附后。

## 2026-10-30 SG-07

- 任务包（只读）：`/home/disk/lean-work/SingularityLab-SG06-Review-and-SG07-20261030/`；读 `SG_07_CC.md`、`SG07_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`、`AUTO_HANDOFF.md`、`HANDOFF.md`、
  `CROSS_PROJECT_NOTE.md`、`SOURCE_MAP_SG07.md`、`README.md`；`CHECKS.json` 只看首段；`SOURCE_REVIEW.html`、`evidence/`（含 `plane_wave_design_check.py`）未读未运行。
- 新源码：`SingularityLab/Geometry/PlaneWaveMetric.lean`（度规、签名、C∞、τ、逆矩阵、`LorentzMetric.globalSpacetime`、`PlaneWave.spacetime`）、`PlaneWaveCurvature.lean`
  （实际 Γ/∂Γ/Riemann/Ricci）、`PlaneWaveGeodesic.lean`（单图桥、`u_affine`）、`PlaneWaveAverage.lean`（两平均条件）、`PlaneWaveControls.lean`（曲线、负 Ricci、非 generic、
  q≡−1 负对照、`planeWave_curvature_pair_strictness`）；审计 `audit/SG07Audit.lean`、`SG07ImportControl.lean`、`SG07ImportNegative.lean`。行号映射见 `notes/SG_07_REVIEW_PACKET.md` §2。
- 文献（只读公开 arXiv，curl 至 `/tmp/sg07lit/`，未入库）：Harte–Drivas arXiv:1202.0540 HTML（SHA256 `233ec454…dbef`）§II.1 (5)–(8)、§II.2 (9)–(15)、§III.2 开头至 (42)；
  PDF（`e1252133…4eba`）已下载未解析。符号字典：`H_lit = −H_q`，`H_ij = −(q/2)δ_ij`，`R_uu = −Tr H = q`。FG2011 本轮未重读。

## 2026-10-30 SG-06

读取方式：`curl` 获取公开页面到本机临时目录（`/tmp/sg06_lit_fg/`、`/tmp/sg06_lit_tip/`，未入库、未入包），`python3 -I` 自写去标签脚本（`/tmp/sg06_tools/`，与数据目录分离）读取。

| 来源 | 本轮实际读取 | 文件指纹 | 本轮可支持 / 不能推出 |
|---|---|---|---|
| Fewster–Galloway, CQG 28 (2011) 125009，arXiv:1012.6038v3 HTML | Thm 5.1 陈述与 Remarks 1–3（含 **Remark 2**：全局双曲可放松为光滑紧 acausal 类空超曲面 S，经 `D⁺(S)` 中的 S-ray 与 `D(S)` 的 Cauchy 性）、Thm 5.2 陈述及其后 Remarks | HTML SHA256 `307febb6886523ffb36ee17593a8996c11aad3ba4c616af2fe2e03dc08eb13d4` | 支持：半线、依赖初始 expansion 的严格下界、指数阻尼权重的类光 Penrose 型结论与因果假设放松方式。不能推出：与本合同（光滑平台权重、所有起点、两方向、下界 0、HP 三分支 + genericity、仅 chronology）的蕴含或等价。 |
| Tipler, PRD 17 (1978) 2521 | cc 本轮再试 APS 摘要页：JS/cookie 拦截，**未读**；任务包审阅方记录已读官方摘要与元数据（其记录） | — | 仅定位；不声称 cc 读过，不声称等价。 |
| Fewster–Kontou (2020)、Chicone–Ehrlich (1980)、HP1970 | 本轮未重读（FK 沿用 SG-05 记录；Chicone–Ehrlich 未读；HP1970 沿用 SG-04/05 字典） | — | 同 SG-05 段。 |

SG-06 新模块来源对应：`MatrixODE/HalfLineAverage`（合同 §1–§2；Picone 路线 = 本库 `index_eq_picone` 保留 a 端边界项，方法谱系同 FK2020 指标形式 + 半线试验函数）；
`MatrixODE/HalfLineControls`（合同 §1 末与 §5，本库自造控制）；`Geometry/NullHalfAverage`（合同 §3；类时分支逐字沿用 SG-05 `allCausalGeodesicsConjugate_of_avg`）；
`Geometry/HalfLineHP`（合同 §4；退出证明由 SG-05 `exit_of_trapped_normal_ncc`/`exit_of_reconverging_ncc` 只替换聚焦步得到，HP1970 §3 Corollary 三分支）；
`Geometry/HalfLineHPControls`（Minkowski 可满足性）。逐项对照与符号字典见 `notes/SG_06_REVIEW_PACKET.md` §2、§6。

## 2026-10-30 SG-05

读取方式：`curl` 获取公开 arXiv 页面/文件到本机临时目录（`/tmp/sg05_lit/`，未入库、未入包），以 `python3 -I` 自写的 HTML/PDF 文本提取脚本读取（数据目录与脚本目录分离）。

| 来源 | 实际读取 | 文件指纹 | 本轮可支持 / 不能推出 |
|---|---|---|---|
| Fewster–Galloway, CQG 28 (2011) 125009，DOI 10.1088/0264-9381/28/12/125009，arXiv:1012.6038v3 | 摘要页；v3 HTML 文本 §1、Thm 5.1/5.2 陈述与 remarks 逐段；§2–§4 只关键词检索 | PDF v3 SHA256 `4fa86a3b3c22a8298896a547b0834d8cbbbd407ddbe83650ed4e9fe3672e5e01` | §1：ANEC 类平均条件多用有限区域积分的 liminf，或插入 mollifier `f(λ/λ₀)²` 后取 `λ₀→∞` 的 liminf（归于 Wald–Yurtsever [13]）；Thm 5.1：全局双曲 + 紧 Cauchy 面，沿正交单位速度类时半线 `liminf ∫_0^T e^{−2ct/(n−1)} Ric > θ(p) + c/2` ⇒ 未来类时不完备；Thm 5.2：Penrose 型，类光、`n−2`、θ±。不含 genericity，不是 HP 三分支。 |
| Fewster–Kontou, arXiv:1907.13604（arXiv 所列 related DOI 10.1088/1361-6382/ab685b） | 摘要页；arXiv v1 PDF 文本（§1、条件 (35)、Thm 4.2/4.4/4.6/4.8 陈述片段）；出版版本未比对 | PDF v1 SHA256 `7559ccfe8c2096ffa9f6415b2d0a48aa53ea3d2d0bbc46c23361c158a2f1b9ac` | index-form 方法替代 Riccati；Sobolev 型 `∫ f² Ric ≥ −|||f|||²`；全局双曲、有限段、初始 expansion 条件；§1 记 Chicone–Ehrlich [7] 以 index form + ANEC/可比 SEC 条件在完整测地线上证共轭点，Tipler [42,43] 以平均条件代替点态条件。 |
| Tipler, PRD 17, 2521 (1978) | **未读**（APS 摘要页返回 JS/cookie 拦截页） | — | 只能据 FG2011/FK2020 的二手引述定位；量词、权重、全线/半线、genericity 均未核对。 |
| Chicone–Ehrlich, Manuscripta Math. 31 (1980) 297–316 | **未读** | — | 据 FK2020 二手描述，是“完整测地线 + 平均 Ricci + index form ⇒ 共轭点”的最直接前驱；须取得原文比较。 |

SG-05 本合同对象（全线、固定 C∞ 平台权重、所有中心 t₀、`liminf_{R→∞} Q ≥ 0`、点态 NCC、HP genericity、HP 三分支触发、仅 chronology）与上述任一条件之间的
蕴含/等价**未证**；不把半线/全线、无权/加权、指数阻尼/平台 mollifier、严格/非严格下界互换。逐项比较见 `notes/SG_05_REVIEW_PACKET.md` §6。
HP1970 (3.23)(iii) 勘误：印刷页 544 原文即 “a compact spacelike hypersurface”（`research/HP1970_EXTRACT.txt` 第 801 行附近与页面一致），见下文 SG-04 段已更正的表行。


## 用户材料

- `sources/HawkingPenrose1970.pdf`：用户上传 `rspa.1970.0021(1).pdf` 的逐字节副本。S. W. Hawking & R. Penrose, The singularities of gravitational collapse and cosmology, Proc. R. Soc. Lond. A 314, 529–548 (1970), DOI 10.1098/rspa.1970.0021。
- `sources/LiLi_excerpt.png`：用户上传中文图片的逐字节副本。图片没有给出所在书/文章的题名、作者、页码和参考文献[22]/[64]全文；不猜测其元数据。

本轮对PDF做全文布局文本提取，按1300像素长边渲染20页并逐页查看。关键公式依据页面图像复核，未只依赖OCR。
`research/HP1970_EXTRACT.txt` 是带OCR误差的检索辅助文本，不是权威公式转录。

|PDF页|印刷页|内容与本项目用途|
|---|---|---|
|1|529|标题、摘要；无需全局Cauchy超曲面；结论为因果测地线不完备|
|2|530|早期I–IV定理条件比较：非紧Cauchy/闭宇宙/无视界等|
|3|531|V定理及新定理的代价：chronology与较强能量条件；Λ讨论|
|4|532|不能判定曲率爆炸、可观测性或统一的过去/未来方向|
|5|533|时空定义、(+---)、时间可定向、C²足够；曲线与achronal|
|6|534|I/J/E、D/H、edge；(2.5)/(2.6)生成线引理|
|7|535|强因果、局部因果邻域、(2.7)紧性、(2.8)共轭点破坏极大性|
|8|536|(2.9)边界生成线无共轭；(2.10)chronology到强因果；(2.11)极大曲线|
|9|537|trapped set定义及脚注；(2.12)与图1|
|10|538|(2.12)证明后半；核心定理(3.1)–(3.3)|
|11|539|完备性定义；原文Ricci≤0(3.4)、Einstein号(3.5)、能量条件(3.6)|
|12|540|ρ+p与ρ+Σp；类光汇聚(3.9)；曲率一般性(3.10)/(3.11)|
|13|541|真实congruence；Riccati(3.15)、θ(3.16)、Raychaudhuri不等式(3.17)、W(3.18)|
|14|542|W凹性(3.19)、共轭点论证、类光Sachs对应；不是仅算Ricci迹|
|15|543|捕获面、边缘汇聚、再汇聚点如何给出紧horismos|
|16|544|紧类空超曲面/覆盖空间说明；物理推论(3.20)–(3.23)；结论范围|
|17|545|核心全局证明：从S构造T、两向trapped结构、极大曲线序列|
|18|546|极限与共轭点矛盾；参考文献|
|19|547|附录(A1)积分充分条件；光学深度与当年背景辐射假设|
|20|548|附录历史数值/散射估计；不作为当代观测证据|

## 中文图片的逐项处理

1. “Generic Energy Condition”对应式(19)，这里应分成曲率一般性与能量条件，不把它当作一个能量不等式。
2. (a)是类时Ricci汇聚；类光极限需要连续性/逼近。
3. (b)是chronology，不等于causality或全局双曲。
4. (c)沿每条最大/不可延拓因果测地线某点成立，不是处处成立。
5. (d)(i)不能把closed只理解为拓扑闭；紧、无edge的achronal集是标准几何版本。
6. (d)(ii)捕获面须明确两族类光法向、同一时间方向、严格收缩。
7. (d)(iii)选定未来/过去方向并逐射线存在再汇聚点；不等价于单条光线的一个零点。
8. 最后一行结论不包含曲率无穷、黑洞、不可延拓度规或大爆炸的单独证明。

## 本轮公开文献核对（非穷尽新颖性调查）

### FG2011

C. J. Fewster & G. J. Galloway, Singularity theorems from weakened energy conditions, CQG 28 (2011) 125009。
https://arxiv.org/abs/1012.6038
https://arxiv.org/pdf/1012.6038

本轮读取PDF解析文本，重点核对Lemma2.3及Theorem5.1/5.2与相关remarks；未宣称逐页图像校勘现代全文。
Lemma2.3为z'=z²/s+r的指数加权积分爆破判据。
Theorem5.2保留非紧Cauchy面等Penrose型结构；不能直接说成1970年三分支/chronology版本已经由同一条件替换。
Theorem5.1为Hawking型，remarks讨论较弱全局条件及仅需S-rays上的条件。

### C11-2018

M. Graf, J. D. E. Grant, M. Kunzinger & R. Steinbauer, The Hawking–Penrose singularity theorem for C^{1,1}-Lorentzian metrics, CMP 360 (2018)。
https://arxiv.org/abs/1706.08426

本轮核对作者摘要与版本记录：弱能量/一般性及C⁰ trapped submanifold，借正则化与矩阵Riccati证明失去极大性。
未对全文全部技术证明做图像校勘。

### C1-2022

M. Kunzinger, A. Ohanyan, B. Schinnerl & R. Steinbauer, The Hawking–Penrose singularity theorem for C¹-Lorentzian metrics, CMP 391, 1143–1179 (2022)。
https://arxiv.org/abs/2110.09176
https://arxiv.org/pdf/2110.09176
https://doi.org/10.1007/s00220-022-04335-8

本轮核对PDF解析文本§6，尤其Theorem6.2/6.3，及摘要。
Theorem6.3含causal（比chronological强）、分布能量与一般性、maximal causal non-branching。
不能概括成不附加条件地将原定理的C²直接改成C¹。
Theorem6.2采用无极大因果线的因果结构版本；本包不宣称原创该重述。

### GS2010

G. J. Galloway & J. M. M. Senovilla, Singularity theorems based on trapped submanifolds of arbitrary co-dimension。
https://arxiv.org/abs/1005.1249

本轮核对作者摘要：推广余维时汇聚条件需换成相应截面曲率/潮汐条件；不是只扩大trapped对象同时原样保留全部曲率条件。

### 其他线索

A. Borde, Geodesic focusing, energy conditions and singularities, CQG4 (1987),343–356，DOI10.1088/0264-9381/4/2/015。
本轮作者主页/作者课程笔记确认此既有路线，未取得并逐式审阅该论文全文。
https://arvind-borde.org/
https://arvind-borde.org/courses/phy19/PHY19Notes5.pdf

## Lean可用性与外部项目

当前Mathlib官方文档显示存在真实ODE与流形积分曲线工具：
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.html

这不是用户锁定revision的源码审计。SG-00必须本机重新核对，不能据此宣称完整Lorentz/因果/奇异性库已有或绝对不存在。

检索到公共项目NetRxn/SK_EFT_Hawking。本轮只读获取公共Git tree与5份相关源码，锁定快照：
`ce194cdc4bf939b108c17edc9530a7f0a14565f9`。
没有构建这个第三方仓库，也没有核验其全部依赖。

重要语义发现：

`lean/SKEFTHawking/PenroseSingularity.lean` 第220–221行把
`IsNullGeodesicallyIncomplete (lam_max : ℝ)` 定义为 `0 < lam_max`。
这个谓词不含实际时空、测地线或不可延拓性，因此相关曲线组合定理不能充当本项目完整几何不完备性的证据。
原样短摘录只用于说明定义边界，不作为本项目源码或依赖。

源码永久链接：
https://github.com/NetRxn/SK_EFT_Hawking/blob/ce194cdc4bf939b108c17edc9530a7f0a14565f9/lean/SKEFTHawking/PenroseSingularity.lean#L220

同时，`RiccatiComparison.lean` 有真实导数比较代码，可能有分析技巧可借鉴；须单独审阅与版本适配。
不能由一个弱定义否定其所有标量引理，也不能由标量引理有效反推完整奇异性定理已证。

## 本包自身证据

- 附件原件身份、页面数与渲染数：`CHECKS.json`。
- 首轮多项式例的有理数系数已作Python精确核对。
- SG-01一般比较引理：本包给出数学论证与待Lean证明契约；没有Lean编译证据。
- 闭FLRW反例：本包给出非形式化计算和完备性论证草图；尚未Lean验证。

## 2026-10-29 SG-02 收束：新增模块的来源对应

| Lean 模块/结论 | 数学来源 | 证据状态 |
|---|---|---|
| `NonMaximal`、`ConjugateNonMax`、`NullNonMax`（内部共轭对 ⇒ 非极大 / 端点类时相关） | HP1970 印刷页 535 的 (2.8)（上表第 7 行）所用的局部事实 | 用户 PDF 页面已于启动包逐页查看；本轮未重新逐字核对 (2.8) 原文措辞 |
| `NullSurface`、`NullFocal`、`NullNormalPair`（余维2类空子流形、两支未来类光法向、焦点） | HP1970 印刷页 537 trapped set 定义（上表第 9 行）的语境；Galloway–Senovilla 余维推广（上节） | 只作语境来源；Lean 定义以本仓库源码为准 |
| Jacobi 场、共轭/焦点、变分公式、指数映射（`AlongFrame`、`LengthVariation`、`EnergyVariation`、`GeodesicFamily`、`HyperFocal`） | O'Neill, *Semi-Riemannian Geometry* (1983) 第 3、8、10 章（焦点按既有记录 10.29–10.31）；Hawking–Ellis (1973) §4.5–4.6 | **书本原页未取得、未独立校勘**；编号只是来源待核记录，不声称已逐字核对 |
| 初值光滑依赖（`Nemytskii`、`FlowSmooth`） | 标准 ODE 理论：Banach 空间 `C([a,b],F)` 上的隐函数定理 | 证明在 Lean 中自足完成，未依赖特定书页 |

本轮没有新增外部文献检索。

## 2026-10-29 SG-03

| 来源 | 读取方式 | 本项目用途 |
|---|---|---|
| HP 1970（`sources/HawkingPenrose1970.pdf`）印刷页 533–538、545–546 | 既有提取文本 + 任务目录 `SOURCE_MAP_SG03.md` 页表 | D⁺ 用过去不可延拓**类时**曲线（`DPlusT`）；trapped set 跨页定义（非空、achronal、闭、`E^±` 紧，`IsFutureTrapped`）；(2.10)–(2.12)、主定理 |
| Graf–Grant–Kunzinger–Steinbauer（作者表不含 Vickers，2026-10-29 更正）, arXiv:1706.08426（LaTeX 源，`main.tex` SHA-256 `cd9c7cead3bcc16065ec16276a98e399078fce547ec718e331d6e5a18dc55f77`） | 只读第 7 节与附录 | 核对 HP 链（prop:25/28、主定理）、lem:19（(2.10) 路线）、lem:12/15、cor:22 |
| Minguzzi, arXiv:1709.06494（`procaurmp.tex` SHA-256 `ec7a6b7b3a3a4c9224244a6cf06544b6b327f1d08ca1f3bfcd121c218701e3d6`） | 只读奇异性定理一节（公开 v4 编号：Lemma 2.247 [标签 bqx]、其后推论 [标签 vkj，编号未核对]、Theorem 2.259 [bae]、Theorem 2.257 [hws]） | Lemma 2.247 → `HPlus_eq_empty_of_isCompact`；Theorem 2.259 → `causallyDisconnected_of_trapped`；Theorem 2.257 → `no_causal_disconnection`（极限曲线定理改为拟极限） |
| Senovilla, arXiv:1801.04912（PDF SHA-256 `3fe18ee4795d3bd716ac3b9a5951dd2a413eb2eee9e2a69118cc447bc1e8bdef`） | 文本抽取只读 Lemma 2.6–2.7 | 仅参考（`H⁺(E⁺)` 非紧或空的经典证明） |

书本（Hawking–Ellis、O'Neill、Kriele、Beem–Ehrlich–Easley）原页未取得；不宣称逐字校勘。下载件只放在 `/tmp` 的独立目录，未入包。

## 2026-10-30 SG-04：新增模块的来源对应

| 模块 | 来源（印刷页/条目） | 备注 |
|---|---|---|
| `MatrixODE/TidalVanish`、`Geometry/ClassicalFocusing` | HP 1970 p. 539 (3.4)–(3.5)、p. 540 (3.10)–(3.11)、pp. 541–543 | 全线指标型路线（合同 §2 建议路线）；genericity 为 (3.10) 张量本身 |
| `Geometry/Completeness` | HP 1970 p. 533（不可延拓与最大仿射域的区别） | 完备 = 最大域为 ℝ；见证为有限一侧端点 |
| `Geometry/TrappedReduce` | Senovilla 1998 Prop. 4.3；Minguzzi 2019 (arXiv:1709.06494v4) Prop. 2.253（参考） | 实际光滑时空版本，本库证明；未导入其一般锥结构结论 |
| `Geometry/NullGenerator`、`GeodesicFamilyP`、`HorismosCompact` | HP 1970 pp. 543–544（紧性论证） | 复用 SG-03 (2.11) 链机制 |
| `Geometry/ChartVariation`、`SurfaceFocal`、`FocalExit`、`SpacelikePatch`、`SpacelikeLocal`、`TrappedSurface` | HP 1970 p. 543、p. 544 (3.23)(i) | 初端严格在曲面上的变分（合同 §3.1 关键新桥） |
| `Geometry/ReconvergingCone` | HP 1970 p. 544 (3.23)(ii)（过去方向） | 未声称与原文文字的等价桥 |
| `Geometry/CompactHypersurface` | HP 1970 p. 544 (3.23)(iii)：原文即 “a compact spacelike hypersurface”（光滑版） | 不用覆盖空间、不要求 achronal；一般无 edge 紧 achronal 集只是可选推广，不是原文缺口（2026-10-30 勘误） |
| `Geometry/ClassicalHP`、`ClassicalHPControls` | HP 1970 §3 Corollary (3.20)–(3.23)（p. 544；2026-10-30 勘误：原写 “Theorem 2” 不是原文编号）；SG-03 `hawking_penrose`（pp. 545–546 的替代因果路线） | 几何 Ricci 版；Einstein/物质版未证 |

文献元信息：Minguzzi 2019 Lemma 2.247 / Thm 2.257 / Thm 2.259（SG-03 文档已更正）；Graf–Grant–Kunzinger–Steinbauer 2018（arXiv:1706.08426，作者无 Vickers）
仅核对元信息与摘要，不声称重审其低正则性证明；Fewster–Galloway、arXiv:2110.09176、arXiv:1005.1249 留作 SG05 比较候选，未重新核查。

## 2026-10-31 SG-10：Einstein—物质条件—有限预算桥的来源对应（最新）

- 任务包（只读）：`/home/disk/lean-work/SingularityLab-SG09R-Review-and-SG10-20261031/`；完整读取 `SG_10_CC.md`、`SG10_MATH_CONTRACT.md`（各一次），其余材料按需 `grep -n` 定位。
- 新源码（本轮新增，旧 110 个数学模块冻结，root 只增加 6 行 import）：
  `Geometry/EinsteinTrace.lean`（实际 `g.inverse` 的 `traceG`、一般可逆 pullback 不变性、`ricciForm` 逐槽等于既有 `M.ricci`、`scalarCurvature`、`einsteinForm`）、
  `Geometry/StressTensor.lean`（独立 `StressTensorField` 与图变换律、`EinsteinEquation` 谓词、取迹与 trace reversal）、
  `Geometry/MatterConvergence.lean`（`fluxT`、`traceTA`、两个物质平均谓词及其与 SG-05/06 平均的等价）、
  `Geometry/MatterBudgetHP.lean`（`matterIndexCost`、窗口桥、物质点源引理、预算 iff、三分支触发、主根/对偶根/见证）、
  `Geometry/MatterControls.lean`（四个独立 T 控制、kinetic 代数桥）、
  `Geometry/MatterKinetic.lean`（图兼容协变向量场与 kinetic 方程及其收敛推论）。
  审计 `audit/SG10Audit.lean`、导入正负控制 `audit/SG10ImportControl.lean` / `SG10ImportNegative.lean`。
- 数学来源：全部结论在 Lean 内部推导，未引用外部新结果。所用的既有内部来源只有 SG-00…SG-09 已验收的根与判据（`hawking_penrose_finiteBudget(_dual)`、`exists_incomplete_end`、`conjugate_of_finiteWindow_null_along`、`TimelikePlateauAverage`、`NullPlateauAverage`），调用点见 `notes/SG_10_REVIEW_PACKET.md` 第 4 节。
- 本轮未新读公开文献：10A–10D 是既有 SG-05/06/09 形式化的直接延伸（度规迹、Einstein 张量、物质平均、点源预算），不需要新的外部陈述；`SOURCE_MAP` 前段 SG-05/SG-07 的 Fewster–Galloway、Fewster–Kontou、Tipler 记录仍是本项目唯一的文献依据，本轮不扩展也不重述。
- 证据边界：`logs/sg10_run2/`（V=`6c5c9ca`，PASS）是本轮唯一有效验证；`logs/sg10_run1/`（V=`18d0fb54`）FAIL 原文保留；提交方自审，未经外部静态复核或独立内核复验。
