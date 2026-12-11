# Stage44 一手文献比较更新：G1 与实际 G2 分列

2026-11-25，Asia/Shanghai。本件仅更新文献比较，不覆盖 [2026-11-24 旧矩阵](SG_TIDAL_LITERATURE_MATRIX_20261124.md)。只读源码时观察到 HEAD 为 `7a9a5318949e43109c1896bb8bb952a656035ffd`，主程序随后通知 Stage44 root / actual2121types / 299consumer / scan 已通过，真实三 run 为 `tidal_stage44_root_r1`、`tidal_stage44_consumer_r1`、`tidal_stage44_scan_r1`（rc0、integrityPASS）；冻结 manifest SHA `de18a9eade7be2fd45283549dc758888109c199e1249747b9be1a6c3beb2fd86`，inventory SHA `534ef5bae3eae2f9006965184a704c14185e615adf263a58e2cc0ccf0cfe42b5`。这些为 root 提供的实测状态，此 HEAD **不是**本件的隔离验证回执。本文未执行 Lean、lake、validator、源码扫描、Git 写入或 goal 更新。来源、原字节 SHA、提取命令与实际读回见 [新增 provenance](../logs/tidal_literature_stage44_provenance_20261125.json)、[提取 manifest](../logs/tidal_literature_stage44_primary_extract_20261125/manifest.json)、[读回回执](../logs/tidal_literature_stage44_readback_20261125.json)。

## 数据与判定口径

项目采用 `J″+KJ=0`、`r=tr K=Ric(k,k)`、`Q_K(W)=∫(|W′|²−⟨KW,W⟩)`。HP 三入口的点源分支要求每条**未来**生成线，或每条**过去**生成线最终再会聚；不允许逐线混选方向。HP 结论的未来或过去二择一不得强化为未来不完备。

G1 现有生产对象为 `BrinkmannWave.rotatingPulse_actual_null_control`：实际 smooth wave、实际双向完整类光线、L¹ 负全线 Ricci、所有固定平行单位屏幕方向与所有光滑紧支撑标量试探的 `Q≥0`，同时具有负六阶矩阵及实际共轭点。该 wave 另有 `rotatingPulse_not_causalGeneric`。这是单线固定方向分离与控制模型，**不是**满足全局 H 的 G2。

G2 现在是 `RadialWarp.G2Strict.spacetime`，不再是旧表的 T³ 初筛计划。`radius` 从已证明的存在定理选择一次，在曲线量词之前固定；`Carrier` 是同一实际连通门域；`initial` 是同一完整嵌入 S³。当前公共生产声明提供 `original_H`、`curvature_N`、两类实际完整测试族非空、同一实际完整 null 的 L¹ 负全线 Ricci、`not_NewFixed`、`not_OldFixed`、同一 H 下 New⇒N 的逆向失败，以及实际最大 `G/D` 的有限未取到上端点**或**下端点。见 [严格实例生产文件](../SingularityLab/Geometry/RadialWarpG2StrictInstance.lean)。本文按主程序通知登记 **mathPASS / finalVPENDING**，不自行补最终内核验收。

`FAILS(P)—解析` 必须指定原文 P 及实际生产事实；不等于已有专名 P 的 Lean 否定包装。`FORMAL` 只给出源码中实际可见的公共声明，最终证书仍归主程序 V。`UNKNOWN` 是尚未对齐指定条件，不等于 false。以下文献判定既不从 G1 单线 Q 分离推出全局不适用，也不以尚未提供 Cauchy、QEI 或量子态证书当反证。

## 原文冻结量词与结论

| 原命题与一手定位 | 冻结的曲线、平均或曲率条件 | 全局入口及结论 |
|---|---|---|
| Tipler 1978 Thm4，印刷2526–2527；[DOI](https://doi.org/10.1103/PhysRevD.17.2521) | 全部 null 向量 NCC；每条双向完整仿射 TL 全线 Ricci 积分非负，等号只许密度恒零。不能把原积分悄改成全称 L¹ 前提。 | chronology、genericity、HP 三入口之一；因果不完备，方向与 TL/NL 类别未指定。无非紧 Cauchy 假设。 |
| Chicone–Ehrlich 1980 Thm2.5 / Eq15，印刷312–313；[原文作者副本](https://www.academia.edu/114303766/Line_integration_of_Ricci_curvature_and_conjugate_points_in_Lorentzian_and_Riemannian_manifolds)、[DOI](https://doi.org/10.1007/BF01303279) | 每条不可延拓仿射 causal `γ:(a,b)`，两截点独立趋向实际两端，`liminf ∫ Ric(γ′,γ′)>0`。Thm2.3 才是完整单线到共轭点对。 | chronology、HP 三入口之一；无额外独立 generic 条件，结论因果不完备。原维数下界 OCR 有损，四维适用性明确，未据 OCR 修复通维字形。 |
| Kánnár–Rácz 1992 Prop3.3，印刷2844；[原PDF](../sources/KannarRacz1992_tidal_20261124.pdf)、[已审原页](../logs/KannarRacz1992_p2844_primary_v4_20261124.png) | 一条实际因果仿射段 `[a,b]`、一条固定平行单位类空 `E⊥γ′`。`t₁,t₂` 内点，`0<δ≤(t₂−t₁)/2`，扩大段仍在域内；`k_E` 在两个端邻域各自不变号，且 `∫[t₁,t₂]k_E≥2/δ`，含等号。 | 仅推出扩大段的共轭点对；无完整、最大化或全局入口前提，不自行推出不完备。 |
| Galloway–Senovilla 2010 v2 Prop2、Thm2，印刷5、7；[原PDF](../sources/GallowaySenovilla2010_tidal_20261124.pdf) | `P` 为平行运输的切空间投影，`r_P=R(N,·,N,·):P`。Prop2：未来完整法向线 `∫₀∞r_P>θ(n)` 给 focal。Thm2：每条未来不可延拓法向 NL `[0,a)` 积分到其实际端点 a，满足 `∫₀ᵃr_P>θ(n)`。仅余维二 null 可直接置 `r_P=Ric`。 | Thm2：非紧 Cauchy 面与闭类空载体，未来 NL 不完备。Prop2 是带实际边界膨胀量的局部焦点判据，θ 不必负。 |
| 同文 Thm3，印刷8 | 全局 SEC，以及沿每条 future null normal 的投影潮汐非负 Eq3.1；不能以 Prop2 弱积分替换。 | chronology、genericity、闭 future-trapped 任意余维载体；因果不完备。余维一的 E⁺ 紧性是独立的平凡几何分支。 |
| Fewster–Galloway 2011 v3 Thm5.1、5.2，印刷11–12；[原PDF](../sources/FewsterGalloway2011_tidal_20261124.pdf) | 每条指定载体发出的未来完整法向线，存在可依线选取的 `c≥0`，使 `liminf_T ∫₀ᵀexp(−2ct/d)r(t)dt>θ(p)+c/2`。TL 单位速 `d=n−1`；NL 仿射且两支起始法向已有指定尺度，`d=n−2`。 | 5.1：GH、光滑紧类空 Cauchy 面，未来 TL 不完备；注释准许紧 acausal 面及 D(S)，且只查 S-rays 足够。5.2：紧 acausal 光滑余维二面、非紧 Cauchy 面，未来 NL 不完备。 |
| Fewster–Kontou 2020 Thm3.1、3.2，印刷11–12；[出版原PDF](../sources/FewsterKontou2020_tidal_20261124.pdf) | 符号为 `ρ_FK=−r_project`。每条相关未来完整法向线有 `c≥0` 使 `c/2+liminf_T∫₀ᵀ(1−t/T)²exp(−2ct/d)ρ_FK<−θ₀`。TL：单位速、`θ₀=K`；NL：`g(Ĥ,k)=1`、`θ₀=(n−2)H`。 | 单线结论 focal；全称版本分别用紧 Cauchy 面，或紧 achronal future-converging 余维二面与非紧 Cauchy 面，给相应未来 TL/NL 不完备。不可删除 `(1−t/T)²` 或 θ₀。 |
| 同文 Thm4.2、4.4、4.6、4.8，印刷14–16、20–21 | 全部实光滑紧支撑试探的高阶 QEI 上界，`m≥1,Q_m>0,Q₀≥0`；常数在全部指定长度法向段上统一。4.2/4.6：统一非正初段上界及规定收缩阈值；4.4/4.8：每条段的实际过去延长、统一有限过去下界与规定 `L₁+L₂` 阈值。NL Eq73 用密度、Ĥ-归一化长度，非任意重标仿射参数。 | GH；TL 用紧 Cauchy 面，NL 用非紧 Cauchy 面及紧 achronal future-converging 余维二面。相应未来不完备；4.6/4.8 还有某条实际未来不可延拓 null 的 Ĥ-长度 `<ℓ`。阈值函数是原文规定量，不是自由参数。 |
| Fewster–Kontou arXiv2108.12668v1 Thm5.1、Defs3.1/3.2，印刷6、11；[实际读取v1](../sources/FewsterKontou2022_arxiv2021_tidal_20261124.pdf) | 实际 `(M,g,ω)` 为 φmax-SEE 解，Hadamard 态与 Wick 平方界。统一 `τ,T₀`，每条单位 TL 法向段是 `T_t=T₀(1−t/τ)` regular：含真实过去延拓及全部 Hadamard 态局部 QEI。另有统一非正初段上界及规定收缩。 | 光滑类空 Cauchy 面，定理自身不要求紧；从面出发未来 TL 曲线长度 `≤τ`，未来 TL 不完备。未以未读出版版替换此 v1。 |
| Borde 1987；[DOI](https://doi.org/10.1088/0264-9381/4/2/015) | 精确平均、重复区间、曲线类别、genericity、全局入口及定理编号均 `UNKNOWN / PRIMARY_ACCESS_OPEN`。 | 六次有界一手访问记录仍无原文；本轮不重试 robots/ADS/认证路线，不用二手补量词，不作超越 Borde 声明。 |

## G1 / G2 分开的适用状态

| 原命题 | G1 固定方向分离 | G2 同一实际 S³ 门域 | 失效证据与严格界限 |
|---|---|---|---|
| Tipler Thm4 | `FAILS(all-max generic)—FORMAL`，实际 wave 已有 `rotatingPulse_not_causalGeneric`；其 Ricci 负性亦与 NCC 冲突。 | `FAILS(NCC)—解析`：实际完整非零 null 上 L¹ 全线 Ricci 负，故至少一点 Ricci 负。 | G2 `negativeNullLine_test`、`negativeNullLine_ricci_integrable`、`negativeNullLine_totalRicci_negative`。已有 `not_OldFixed` 是全因果 Ricci 条件失败，**不单凭它**推出原文 NCC 失败；需下表 NCC 专名 wrapper 才记形式比较闭合。 |
| CE Thm2.3 / 2.5 Eq15 | 目标实际完整 null 的 L¹ 负积分使双端严格正下极限失败；全局排除只用该实际最大线。 | `FAILS(Eq15)—解析`，同一 `negativeNullLine_maximal` 的 D=ℝ 与 L¹ 负积分给双独立端点积分极限为负。 | 不从 `not_NewFixed` 代替 Eq15。双端滤子与实际不可延拓字典的公共 Lean 包装未见，见 L2。G2 其他 chronology/HP 入口已有 `original_H`，不抹去它们。 |
| KR Prop3.3 | `UNKNOWN(trigger)`；已证固定平行方向对光滑紧支撑 f 的 `Q≥0` 不排除原文允许的 `Q=0`。 | `UNKNOWN(trigger)`；不能由目标线矩阵负性自动验证/反证固定方向阈值，更不能推广到所有线。 | 若要 FAIL，须严格正下界及原分段 C¹/H¹ 试探类桥，含选端机制。六阶矩阵成功不是该 proposition 的失败谓词。 |
| GS Prop2 / Thm2 | `UNKNOWN(normal family / θ / projected curvature)`。 | `UNKNOWN`；实际 S³ 紧超曲面分支不等于余维二 null 载体；未来不可延拓 normals 不等于 ALL 双向完整线。 | L¹ 全线 Ricci 负不否定 `∫₀ᵃr_P>θ`；没有证明非紧 Cauchy 也不等于已反证该假设。 |
| GS Thm3 | `FAILS(generic)—FORMAL`，不必偷换 SEC 与 NCC；wave 实际负 Ricci 还可另作 SEC 解析证据。 | `FAILS(global SEC)—解析`：实际 Gate 载体位于 Good，其中每个非零 causal 向量 Ricci 严格负；同一 Gate 有实际完整 TL 测试线。 | 使用 `carrierSet_subset_good`、实际 TL 非空及 smooth Ricci 字典，而非由 `not_OldFixed` 随意推 TL-SEC 失败。L3 专名 TL wrapper 待闭。 |
| FG5.1 / FK3.1 | `UNKNOWN`；单 NL 不检验未来完整 TL normals 或 S-rays。 | `UNKNOWN`；必须针对当前实际 S³ 的法向、θ、未来完整性逐一计算。 | 旧 T³ collar 的 θ=0/comoving 解析不能搬到当前 S³；两侧完整测试线结果不限制可能仅未来完整的 normals。 |
| FG5.2 / FK3.2、4.6、4.8 | `UNKNOWN`。 | `UNKNOWN`。 | 缺指定余维二载体、两支统一尺度、全部未来 normals、原文密度/QEI/初始阈值与相应全局条件；不把任何“缺证”记 FALSE。 |
| FK4.2 / 4.4 / 2021v1 Thm5.1 | `UNKNOWN`；G1 未给相应 TL 载体。 | `UNKNOWN`。 | ρ_FK、初始第二基本形式、完整未来 normal、量子解/state/T-regularity 均须按原文核对。Ricci 负性不自动反证高阶 QEI 或 SEE。 |
| FK §2 向量指标方法 | **方法层 APPLIES**：一般向量场指数变分已容许转动；项目六阶矩阵是实际可计算证书。 | 同一方法由新总定理消费，但不据此声称文献所有全局前提成立。 | 不宣称变分原理首次、超越全部 averaged/QEI 定理。 |
| Borde 1987 | `UNKNOWN / PRIMARY_ACCESS_OPEN`。 | 同左。 | [r6 原访问证据](../logs/tidal_borde_primary_access_bounded_r6_20261125.json)，不重试被拒路线。 |

## 只在需要相应 FAIL 宣称时才新增的形式比较义务

这些不改变已冻结 N，也不替代主程序 G1/G2/G3 验收；保留 UNKNOWN 行即可诚实交付本轮保守比较。

| ID | 精确待证谓词 / 适配 | 当前可复用事实 | 本件状态 |
|---|---|---|---|
| L1 NCC | `¬ (∀ x : G2Strict.Carrier, G2Strict.spacetime.NullRicciConvergenceAt x)`；实际原 chart/velocity 的非零 causal-null 向量与负 Ricci。 | `negativeNullLine_test` 与 L¹ 负总积分；更短路线用 `restrictedNullLine_ricA_neg` + Gate/Strict 的 defeq/字典。 | 解析失败确定；专名公共 Lean wrapper 待 root。 |
| L2 CE | 对同一实际最大 `negativeNullLine`，`liminf_(u→−∞,v→+∞)∫[u,v]ricA` 不大于0（实为负总积分）；再否定“每条实际不可延拓 causal 线 Eq15”。须独立两端，不能只证对称截断。 | `negativeNullLine_maximal`、`negativeNullLine_test`、`negativeNullLine_ricci_integrable`、`negativeNullLine_totalRicci_negative`。 | L¹ 收敛解析充分；公共 exact-filter lemma / 全称适配待 root。 |
| L3 GS SEC | `¬∀ x v, spacetime.TCone x v → 0≤Ric_x(v,v)`，使用同一实际非零 TL 向量；然后对齐论文 SEC 符号。 | Gate Good 对全部非零 causal Ricci `<0`；同一 Gate 实际 TL 完整族非空、类时⇒非零。 | 解析失败确定；专名公共 TL-SEC Lean wrapper 待 root。不能从 ¬Old 直接逻辑推出。 |
| L4 KR | 严格 `Q(fE)>0` 覆盖原文连续分段 C¹/选端坡道，或 H¹₀ 延伸；其原阈值产生 `Q≤0`，含等号。 | 当前仅 all fixed-direction smooth compact `Q≥0`，及正超解残差的可用解析路线。 | UNKNOWN；不要求为了项目 G1 主结论额外闭合，不提前记 FAIL。 |
| L5 FG/FK normals | 若要对某一指定 S/Σ 记 FAIL，须当前同一实际载体上的 normal、未来完整性、初始 θ/尺度、所有 c 的加权估计或原初段符号失败。 | G2 双完整线的 WholeLineMix、S³ 实际嵌入、Good；**不自动给** future-normal/S-ray 证明。 | UNKNOWN；未反证其他初始面或 D(S) 弱化。 |
| L6 quantum | 按实际 SEE、Hadamard、Wick 界、全部指定 normal 的 T-regularity 量词判断；不能以未实现量子场作否定。 | 当前只有实际几何，未提供这些结构。 | UNKNOWN；不新增凭空 state/QEI/SEE false 公理。 |
| L7 source | Borde 原文及 CE 通维下界像素；Tipler/CE 无本地原 PDF bytes。 | 旧一手访问记录、CE 本次作者副本原文 OCR；Tipler 本次镜像 Timeout。 | 明确访问限制，不伪填原 PDF SHA，不补二手量词。 |

### L1–L3 的最小数学合同（供 root 独占编译适配）

令 `S=G2Strict.spacetime`、`γ=G2Strict.negativeNullLine`、`r=S.ricA γ`、`I=∫ t:ℝ,r(t)`。L1 的精确目标为 `¬∀x,S.NullRicciConvergenceAt x`，即存在同一实际点 x 和同一实际 null causal 向量 v，使 `Ric_x(v,v)<0`。优先沿 γ 的公共逐点负性适配；仅有 `¬OldFixed` 不够。

L2 先证明真正的独立双端 L¹ 合同：定义 `F(u,v)=∫[u,v]r(t)dt` 为定向 interval integral，并证明

`Tendsto (fun p:ℝ×ℝ => F(p.1,p.2)) ((atBot:Filter ℝ).prod (atTop:Filter ℝ)) (nhds I)`。

这是每个 u 独立向负无穷、每个 v 独立向正无穷的乘积滤子，绝不是 `u=−v` 子网。再证明同一乘积滤子的实 liminf 等于 I，或直接证明其不是严格正值。这里已知 I<0，函数最终有界，须显式满足所选 Lean liminf API 的有界性条件，不可用空默认值。由 γ 的实际 maximal/univ 与 null causal 测试条件，否定原文 Eq15 在全部实际不可延拓因果线上的全称式；四维版本已够，不必猜原 OCR 的一般维数。若只导出该完整线反例，须写清此定理正是全称 Eq15 的一个反例。

L3 的精确目标为 `¬∀x v,S.TCone x v → 0≤(S.met x).ricci (chartAt E4 x) v v`。从同一实际 complete TL 族取一条线及合法参数，类时速度非零且 causal；将 Gate Good 的严格负 Ricci 用原 smooth metric/chart 字典转到此向量。这样反证原文全局 timelike SEC，不能用 NCC 失败或全因果 Old 失败代替。全部新增包装须实际进入 root 再由主程序检查类型与公理；本件不把合同伪报成编译过的声明。

## 最小可交付 V 状态

本件完成的是“有来源、有原字节 SHA 或明确无字节、有实际读回、分清解析与形式、分清 G1/G2 及未来半线/双完整线”的文献比较回执。GS/FG/FK2020/FK2021v1 从既有本地原 PDF 按指定页重新提取；KR 使用既有正确原页证据；CE 本次重新读取作者托管原文 Eq15 与 Thm2.5；Tipler 本次访问超时，引用旧已读原文证据而不声称本次读到 PDF。Borde 全部量词继续开放。

源码生产事实维持主程序 **Stage44 mathPASS / finalVPENDING**：新全局 G2 确实比 NewFixed 严格弱化的同一实例，不是独立 witness；其终点是实际最大域有限未取到的上端点或下端点，未预设 D=ℝ，未引入非紧 Cauchy 面。本文未运行任一内核命令，不能代替同一源码提交的隔离干净构建、全依赖 fresh 或公理审计。L1–L3 仅是把已有生产数学转为“文献原谓词 FAIL”的最小 Lean 包装清单；主程序若不增加这些声明，比较表相应格保持解析层即可。L4–L7 按上述 UNKNOWN 与来源边界交付，不作全部文献排除或超越 Borde 的结论。
