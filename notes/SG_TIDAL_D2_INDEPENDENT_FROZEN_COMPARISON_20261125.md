# D2 独立冻结比较范围、原文谓词与待实现判据

2026-11-25。**冻结范围在新增计算/实现之前固定为原合同的 G2Strict.spacetime / G2Strict.initial：同一四维连通时间定向 smooth Gate S、同一 whole embedded S³ I。** 指定文献/编号沿用原 V，不能为了得出失败改换 S、起点、曲线域、初始载体或弱化原条件。旧 NewFixed 的严格弱化已另证；对其它文献仅判定指定充分条件在此实例的适用及共同数学内容，未证明正向蕴含和匹配结论时不称严格推广。

本件是冻结问题表和数学实现建议，**KR hat、future-normal TL、II=0、noncompact-Cauchy 排除等新接口尚未实现/验证，不记完成**。未算出的直接比较保留 OPEN 并阻止相应更强宣传；对象或物理数据不同必须逐项指出，而非用 blanket UNKNOWN 代替检验。

Borde 完整原谓词另见 `SG_TIDAL_D2_INDEPENDENT_BORDE_PRIMARY_20261125.md`。其余本地 GS/FG/KR/FK 原页已重新渲染目视；Tipler/CE 使用旧一手读取 provenance（原 PDF 本地 bytes 不存在，不编造新 SHA/本轮像素核对）。

## 逐篇冻结表（保持真实积分、等号、参数域）

| ID / 原页 | 原对象、量词与触发 | 原全局输入 / 结论 | 同一 S/I 上的 SG 主张与实际判据 | 目前证据 / 最小未闭项 |
|---|---|---|---|---|
| B-F1 p345–346 / PDF4–5 | 一条 t≥t₀ 完备仿射 causal；∀ε∃b∀远阈值∃长≥b闭区间，区间内所有 ∫t₀^u r≥−ε；θ(t₀)≤0 | 单 congruence 恒零或未来有限 focal；不是共轭对/全局奇性 | 逐起点、α≠0 的 actual negativeNullLine density<0，前缀积分单调且一段严格负→条件失败 | pointwise_Ricci_neg 已形式化；新原谓词/逐起点取向包装 OPEN |
| B-F2 p347 / PDF6 | 完整 affine causal ℝ；∀ε∃b∀t₁<t₂∃左右闭区间长≥b，∀u,v 截断积分≥−ε；同线 generic | 实际共轭点对 | L¹ 总负→独立端点统一严格负→原条件失败；同线已有 negativeM/conj/generic | root 实现新 generic lemma / actual consumer；OPEN 至回执 |
| B-F3a p351–352 / PDF10–11 | γ:[0,∞)，∃t₀≥t₁>0；∀t∈[0,t₁]∫t^t₀r≥0；尾部重复前缀下界 n/t₁−ε | 该半线共轭对 | 每个 actual 起点/取向 r<0，在 t=0 破坏初段必要条件 | 新 predicate/consumer OPEN；不用整线总负代推 |
| B-F3b 同页 | ∃t₀>t₁>0；初段积分≥n/t₁；∀q>t₁ 尾部重复下界−ε | 该半线共轭对 | 逐点 r<0、n/t₁>0，t=0 反例 | 新 predicate/consumer OPEN |
| B-Sing p353 / PDF12 | 全局 NCC；一点过去 cone 再会聚 | 单连通、stable causal、无紧 achronal edgeless 3-slice；过去 NL 不完备 | same S 的 actual notNCC 就足以破坏前提合取；其它前提不猜 | existing not_nullRicciConvergence；新增绑定原表/consumer 待 root |
| T4 Tipler1978 pp2526–2527 | ALL null NCC；ALL complete affine TL 全线 Ric 积分≥0，等号仅 density≡0；不能加原文没有的全称 L¹ | chronology、generic、HP 三入口之一；因果不完备，方向/类别未指定 | same actual null point/velocity Ric<0→NCC失败；不借 ¬Old 或只借负总积分 | existing not_nullRicciConvergence；一手旧 provenance 的原陈述/页码复用 |
| CE25 CE1980 Eq15 pp312–313 | ALL inextendible affine causal γ:(a,b)，两截点**独立**趋向真实两端，EReal liminf ∫Ric>0；含+∞ | chronology、HP之一；无独立 generic 假设；因果不完备 | actual complete/maximal negativeNullLine 是该全称式的一个合法反例；独立-end L¹ limit=负总 | existing CE complete-maximal necessary subclass failure；不冒完整 proper-D CE 形式化 |
| KR33 pp2843–2844 / PDF3–4 | 任一 affine causal finite [a,b]；parallel unit spacelike E⊥T；t₁,t₂内点，0<δ≤(t₂−t₁)/2；[t₁−δ,t₂+δ]⊆[a,b]；k_E 在 [t₁−δ,t₁+δ]、[t₂−δ,t₂+δ] **各自**不变号；∫t₁^t₂ k_E≥2/δ，含等号 | 局部共轭点对；无 completeness/global 入口 | 在 same G2 canonical complete NL 上，证明任意该固定 E 的合法 shifted 3-piece hat Q>0；KR 触发→原选端 hat Q≤0，故触发不存在 | ordinary proof plan见下；piecewise FTC/原选端/δ等号/actual Gate及任意E字典全部 OPEN；C∞ Q≥0 不够 |
| GS-P2 p5 / PDF5 | spacelike ζ 任意余维 m，future-complete normal γ，r_P=R(N,·,N,·):parallel tangent projection；∫₀∞r_P>θ(n)，θ不必负 | 单 normal focal，不给定位 | I=S³ 属 m=1，可比较 r_P=Ric 的 TL normal；拟证 II=θ=0，构造 same Gate future-complete normal，r<0排除积分触发 | II/normal 实际桥 OPEN；不能用旧 complete fastTL 冒充 normal |
| GS-T2 p7 / PDF7 | ALL future-inextendible normal **null** γ:[0,a)，积分至实际端点 a；∫₀^a r_P>θ(n) | closed ζ、非紧 Cauchy / Penrose分支；未来 NL 不完备；同时保留 Prop3 compact-E-or-incomplete 的局部全局分层 | 同一 I 是 hypersurface、无 null normals，因此不是同一载体问题；对同一 S 的全局适用需实际排除非紧 Cauchy 或给指定ζ，不靠缺证书 | 拟用 compact spacelike I→任何 Cauchy紧的投影证明；新形式桥 OPEN。Prop3 不带非紧 Cauchy的共同紧性结论另列，不偷排除 |
| GS-T3 p8 / PDF8 | chronology/generic/SEC；closed f-trapped arbitrary-codim ζ；ALL null normals Eq3.1 projected tidal≥0。m=1无nullnormal额外条件/均曲率条件 | 因果不完备 | same actual unit-TL Ric<0 明确破坏全局 SEC 必要条件 | existing not_timelikeRicciConvergenceNecessary；不把 Prop2 积分替换进原 Thm3 |
| FG51 p11 / PDF11 | ALL future-complete **unit-TL normals** γ:[0,∞) from S；逐线∃c≥0，liminfT∫₀ᵀe^(−2ct/3)r>θ+c/2 | smooth compact spacelike Cauchy S、GH；未来 TL 不完备 | 拟用 same I 的 θ=0 与 actual future-complete radial normal、r<0，逐所有 c 排除 strict >；量词先固定，不能只检验c=0 | actual halfline normal/II bridges OPEN；普通数学符号计算已明确 |
| FG51-R p13 / PDF13 remarks2/3 | 放宽为 compact acausal S 的 D(S)，且只检查 S-rays 已足 | 相应未来 TL / D(S)结论 | normal 反例不自动是 S-ray；需证其 ray 性或独立检查 ray/域传递。原 I未先验global acausal | 该更强比较 OPEN；不能借 normal branch失败排除原备注所有版本 |
| FG52 p13 / PDF13 | compact acausal codim2 Σ；两指定 future null fields ℓ± 固定初始尺度；ALL future-complete affine null normals，逐线∃c≥0，liminf weighted r>θ±+c/2，d=2 | 非紧 Cauchy；未来 NL 不完备 | I³不是Σ²；same S 全局非紧Cauchy待证明排除；共同部分是 actual normal expansion/weighted scalar focal test，不能拿负整线Ric代半线θ判据 | global projection桥 OPEN；若另选Σ必须先冻结新比较子问题，不能称原I替代成功 |
| FK31 p12 / PDF14 | unit future-TL normal γ:[0,∞)；ρ_FK=−r_SG，∃c≥0，c/2+liminfτ∫₀^τ(1−t/τ)² e^(−2ct/3)ρ_FK<−K | 局部 focal；若ALL normals、compact Cauchy则未来 TL 不完备 | same I拟证K=0，actual future-complete normal有ρ_FK>0，逐τ积分≥0，故所有c触发失败 | normal/II桥 OPEN；不错误交换 liminf(−F) 与 −liminf F |
| FK32 p12 / PDF14 | future-converging achronal codim2 P，Hhat·γ′(0)=1；null ramp²/damping d=2；阈值 −2H | 局部 focal；compact P+非紧 Cauchy+ALL normals→未来 NL 不完备 | I³无这种Hhat/两nullnormal输入；共同有限index/actualII/affine归一化要明确；same S全局非紧Cauchy用投影路线 | object差异明确；未排除另一P局部criterion。global必要输入排除 OPEN |
| FK42 p15 / PDF17 | ALL unitTL normal segments长度τ；ALL real smooth compact tests QEI38，统一m≥1,Qm>0,Q0≥0；初段ρ≤ρ0≤0、τ0∈(0,τ)；−K≥min{3/τ0,ν*}，含≥ | GH、compact Cauchy；从S任意future TL长度≤τ，未来TL不完备 | same future-complete normalρ>0在t=0反证初段必要条件；不能据此说QEI本身失败 | normal段任意τ存在/II字典 OPEN；actual TL Ric<0已有 |
| FK44 p18 / PDF20 | ALL normal lengthτ 有真实过去延拓[−τ0,τ]；统一QEI38、有限统一ρmin下界；−K≥L1(τ)+L2(τ0)，含等号/真实原阈值 | GH、compact Cauchy；未来TL长度≤τ | same I K=0、ρ>0使所有非零scalar boundary tests J=∫(3f′²+ρf²)>0；原lemma4.3构造QEI+阈值⇒某J≤0，故联合触发不能成立 | 需 root 实接 original lemma/阈值，不只口称threshold正；QEI可由大常数成立，不能单独记FAIL。OPEN |
| FK46 p20 / PDF22 | null QEI73为(−1/2)-density及Hhat-normalized lengthℓ；ALL normals、统一常数、初段ρ≤ρ0≤0、−2H≥min{2/ℓ0,ν*} | GH+非紧Cauchy、compact achronal future-converging codim2 P；某实际future null Hhat-length<ℓ / NL不完备 | I³不是P²；全局非紧Cauchy必要输入路线如上；finite scalartrace与vector-M共同内容另比较 | 不从普通 affine 重标偷换Hhat-length；global桥 OPEN |
| FK48 p22 / PDF24 | ALL同类null段有过去Hhat-lengthℓ0延拓；统一density QEI73及有限ρmin；−2H≥L1(ℓ)+L2(ℓ0) | 同上非紧Cauchy等；某future inextendible NL长度<ℓ | 与FK46分开记录真实过去/密度/阈值；同 S 全局必要输入待投影排除 | OPEN，不把无Hhat/物理数据说false |
| FK21v1 Thm5.1 p13 / PDF13；Defs3.1/3.2 p9 / PDF9 | actual φmax-SEE triple(M,g,ω)，Hadamard/Wick²界；ALL unitTL normal [0,τ]均T_t=T0(1−t/τ)-regular（含真实past extension与全部Hadamard态局部QEI）；初段ρ≤ρ0≤0，0<τ0<τT0/(T0+2τ)；−K≥min{3/τ0,ν*} | smooth spacelike Cauchy S，不要求紧；future TL曲线长度≤τ及futureTL不完备 | bare SG metric不是带ω的SEE对象，不能由无ω证书否定∃ω。共同几何初段必要条件可由same实际normalρ>0检验；如果normal桥闭合则该固定I的触发失败，与量子态是否存在无关 | 额外物理输入是另一问题；共同几何比较仍有具体任务，不能blanket UNKNOWN。normal桥 OPEN |
| QEI-TL FK20 Eq38 p14 / PDF16 | ∀f∈C∞c(0,τ), ∫ρf²≤Qm||f^(m)||²+Q0||f||²；uniform across全部指定 normals | 仅能量估计本身不自动奇性，必须真实initialthreshold | Ric_SG<0给ρ>0，**不**自动否定这样的上界；局部有界ρ甚至可选大Q0。检查常数/全normal/阈值合取 | 不作allQEI排除；若宣称定理trigger失败，指出具体初段/收缩而不是QEI无证 |
| QEI-NL FK20 Eq73 pp19–20 / PDF21–22 | 几何密度形式、Hhat归一化和所有指定有限null段的统一常数 | 同above；由特定codim2初始几何和阈值给future方向结论 | scalar trace/isotropic test与SG实际有限6维向量index共有变分原理；向量变分不是项目首次发现 | 对共同method登记重叠；不以notNew或G1 fixedQ排除QEI |

## KR 的可行实现路线及两个真实边界

原 p2843 定义 E 为 fixed parallel **unit spacelike** 且⊥T，k_E 是实际 Riemann 截面/潮汐分量。fδ 是连续分段C²，三段为 g(t−a)、1、h(b−t)，g,h∈Gδ：C²、−1≤g≤1、g(0)=0、g(δ)=1。原证明允许 g=h=t/δ；不是 C∞紧支撑测试。

Lemma3.1 选 â∈[t₁−δ,t₁]、b̂∈[t₂,t₂+δ] 使 ∫â^b̂ fδ²k=∫t₁^t₂ k；对线性坡道导数能量恰为2/δ。由 Prop3.3触发得Q≤0。**不能固定外端点 â=t₁−δ,b̂=t₂+δ**：端邻域若为负，朴素帽子的额外曲率贡献符号相反。Lemma3.1 本身写 δ<(t₂−t₁)/2，而最终Prop写≤；形式化须补覆盖最终等号（零长度plateau仍有非零三角hat），不把最终目标缩成strict δ。

same G2 的实际正项更强：`ControlledTube.nullLine_tidalA_global` 是

`K_actual(s)=rotatingPulseK(L,s−10)−canonicalEffectiveR(s) Id`, `canonicalEffectiveR(s)>0`。

既有 `ScalarPicone`/`RotatingFixedIndex` 的有限残差κ=2/161、partition identity均可逐三段用FTC；在分界点flux因连续性抵消，把pulse固定向Q≥0扩到原hat。然后

`Q_actual(h e)≥∫ canonicalEffectiveR·h²>0`。

strict positivity 只需hat非零和有限支撑上R连续>0，不需要捏造全线统一正下界。再经 actual restricted/gate Riem dictionary 和 parallel-frame常O2/切向gauge，覆盖同γ任意 fixed parallel unit E。如此才真正排除原含等号trigger。上述新扩展/字典目前是任务，不是已有Lean结果。

## 半线 TL normal / II / 标量共同部分

原已证双侧 fastTL 一般非 S³ 法向，不能拿来消费FG/FK法向量词。最短候选是 p=0、圆上角 φ 固定为 **正 cap 中心方向** 的径向 unit-TL：初态与S³正交；未来在+height穿正确cap；通常过不了−height cap，因此在Gate上只构造开放域I=(−η,∞)的actual geodesic，t≥0 future complete，不能伪造D=ℝ。负端−η取整inner collar内，域外任意总函数延拓不参与几何结论。需用 actual Γ/Good/all-circle 与同连通分支证明其合法。

II=0 的预期计算来自 collarWarp 偶、a′(0)=0、metric perturbation在**整个**inner collar恒零；先从实际metric推出II/mean，再对齐GS θ、FG expansion、FK K符号。II=0消除符号争议，但未证前不把它作为现有字段引用。

若这两桥闭合，actual causal Ric<0 给ρ_FK>0，则各c≥0的FG积分≤0、FK ramp²积分≥0，与零初始mean的各原strict阈值矛盾。FK44等scenario2不应只“猜L1+L2>0”，而应把其原trial估计接到所有非零boundarytest J>0。SG的vector-M仍可能负，trace/isotropic scalar tests正与它并不冲突。

## 非紧 Cauchy 的具体排除路线（尚待实现）

不能以未证明GH/非紧Cauchy当反例。可证普通数学命题：连通GH时空若含非空紧无边类空超曲面I，则每个Cauchy面Σ紧。沿完整timelike flow向Σ投影，限制在I上是局部微分同胚，像既开又紧闭；Σ连通，故像=Σ，从而Σ紧。不需I本身achronal/Cauchy，不宣称G2当前已GH。

因此 same G2 的实际wholeS³若接到此lemma，可反证 GS/FG/FK null global版本所需“非紧Cauchy”的存在，对任意另选codim2载体亦有效。这个global必要条件失败与其局部focal方法可适用是两回事。新形式桥、正确Cauchy定义和消费者未到前不能把它写成已经完成。

## 三个模型的证据隔离

- **BounceWindow**：`actual_goalWitness` / `spacetime_goalPackage` 是旧同S H∧New∧¬Old、两完整family非空和同线补偿；`spacetime_incomplete_endpoint` 调用旧总消费者。它不是 G2 negative-total null 的来源；未把其时间补偿计算移到G2。
- **G1 wave**：same finite-pulse axis 的 L¹负全线Ric、ALL固定parallel方向C∞ compact scalar Q≥0、负M/conj；另一parallel null vLine违反generic使整wave不满足G2全局H。periodic背景Ric=−2/5非L¹。固定方向严格hat/半线必须按本模型另算，不能使用G2的R(s)>0作为G1余量。
- **G2 Gate**：同S/I原H、frozenN、ALL complete unitTL/nonzeroNL和actual完整negativeNullLine；本D2所有global失败和新增halfline/hat比较都须只引用此S的actualmetric/curvature/normal数据。

## 交付边界

本件冻结的是23个原文条目和对应SG主张、计算对象及未证命题。Borde原页读取已完成；D2整体仍OPEN，直到root实现核心比较、实际类型/consumer和新V回执。既有形式源V和历史31PASS只按hash复用。没有Lean/lake/扫描/validator运行，没有生产/root/audit/scripts/HEAD或旧回执修改。本件不是外部同行评审，也不替代后续对D1作者稿的独立复核。
