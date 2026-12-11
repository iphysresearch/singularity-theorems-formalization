# SG18 验收条目索引（→ 文件:行号；此后只用 grep -n / sed -n 取片段）

包根 `P=/home/disk/lean-work/SingularityLab-SG17-Review-and-SG18-20261102`（`sha256sum -c SHA256SUMS` rc=0，2026-11-02 启动时核）。
各文件已全文读一次（2026-11-02）：CORRECTION、START_CC_PROMPT、SG18_CONTRACT、SG18_PREP_REVIEW、REVIEW、RESEARCH_STATUS、LITERATURE_AND_CROSS、AUTO_HANDOFF、WORKFLOW、README。
SG18_CONTRACT.md SHA256 `b6b43cbce5a790df93c517fba23d59fab9247eee2508d537329b29cdcc2432b0`；CORRECTION `a952d29e…46ae`；START `739e6212…f855`。

## 唯一科学目标（语义核对锚点）
一般 C² Lorentz 坐标度量（任意 `M : LorentzMetricC2 E`，有限维 E，dim≥2 不锁 4 维）在 C³ 局部坐标映射下的构造性协变：
实际 pullback g′=g∘φ(Dφ·,Dφ·) 装成 `LorentzMetricC2`；真实 Koszul Γ′ 满足 DφΓ′=D²φ+Γ(Dφ·,Dφ·)（及 L⁻¹ 式）；
covD 变换；测地线 forward（任意实际 g′ 测地线）；C² 曲线共同域 iff（I 非空/开/连通、c(I)⊆V、ContDiffOn 2 c I）；
实际 Riemann/Ricci 张量变换（D³φ 对称抵消在 Lean 内证，φ 仅 C³）；旧 smooth 单向降阶一致桥。
控制：h=t|t|³、Φ=(t,x+h,y,z) C³ 非 C⁴、DΦ 可逆；flat 拉回 g′₀₁=4|t|³ 严格 C² 非 C³、Γ′=12y₀|y₀|u₀v₀e₁、R=Ric=0、c=(s,−h(s),0,0)；
SG17 StrictC2.metric 拉回 g′(e₁,e₁)=(1+|t|³)²、同 c 测地线、Ric′(c′,c′)=−6|s|/(1+|s|³) 连续、0 不可微。两控制必须调用一般桥。
不在本轮：全图册/时空拼接、最大域、流参数依赖、Jacobi/指标/因果三触发、新 HP 包装；P-03 OPEN、P-07=CLOSED/VACUOUS_STRICTNESS、P-07+ OPEN；H/Old/New 不改；不称新颖。

## SG18_CONTRACT.md（236 行）
- §1 唯一目标/非目标：7-11
- §2 输入冻结表、SG17 交接更正前置、sorry 过程违例保留：13-33（冻结 158 模块/157 非 root/3846 名/旧 audit/脚本/CLAUDE/三锁：31；可复用纯代数如 pullForm：33）
- §3 输入字段 V/open/φ/ContDiffOn 3/maps/invertible；不得字段化结论；不要求全局逆、C⁴φ、C³g、旧 LorentzMetric：35-51
- §4.1 pullback g′ C² Lorentz（不得把 C² 当前提）：55-63
- §4.2 Γ 变换两式；Γ′ 必须是真实 Koszul，候选经无挠/相容/唯一认证：65-81
- §4.3 covD 变换、forward、C² 共同域 iff、不得对任意 c 反向：83-105
- §4.4 R/Ric 张量律；Ric 由 R 共轭+trace；D³φ 对称抵消：107-123
- §4.5 旧 smooth 桥（同域同 g、Γ/R/Ric/covD 一致、测地线谓词等价）：125-133
- §5.1 h 导数、h/Φ C³ 非 C⁴、DΦ 可逆及作用/逆、可给全局逆 Ψ：144-161
- §5.2 flat：完整 g′ 公式、g′(te₀)(e₀,e₁)=4|t|³ 非 C³、Γ′ 全向量公式与 Γ′(e₀,e₀)=12e₁、R=Ric=0、c 在 Ioo(-1,1) 单位类时仿射测地线、速度 e₀−4|s|³e₁：163-178
- §5.3 StrictC2 目标：g′(te₀)(e₁,e₁)=(1+|t|³)²非 C³、c 测地线（经 iff/forward）、Ric′(c′,c′)=−6|s|/(1+|s|³)、连续 0 不可微：180-195
- §6 C1 checkpoint 七组、修订记录规则、依赖审查五条、流程/交付：197-227
- §7 允许表述/P 状态/后续：229-235

## SG18_PREP_REVIEW.md（116 行）
- 源码直接路径表（C2Defs/C2Metric/C2Curvature/C2Geodesic/ChartChange/Spacetime 行号）：15-27
- 旧 ChartChange `isGeodesic_comp` 文案写 iff 实为 forward：29
- 正则性预算表：39-50；反向等价精确域：52-58；shear 手算：60-105；风险：107-113

## 其它（已读一次，不重读）
- CORRECTION：外层 SG17 FINAL_HANDOFF 带 SG16 语义（ANEC/q₃/controlQ/37→42/R1）不接受；sg17_outer.py:103–109/126/132–137 硬编码；SG17 真实内容（47 期待类型 C1 d7c2e1c 无 R1；15 预期非零控制=13 导入+autoImplicit+generic，非 14；46/52/1 依赖边界）；t2 sorry 违例保留；不改冻结 sg17_outer.py；不重跑 SG17。
- REVIEW：SG17 数学 ACCEPT_STATIC_WITH_SUBMITTED_RUN；字节/重放 PASS；外层语义 FAIL_CARRYOVER_SG16_TEMPLATE；开发稿无洞 VIOLATED_ONCE_DISCLOSED；未独立内核复跑。
- AUTO_HANDOFF：新增语义核对（目标/结果完整名/控制/C1 类型数/提交/修订/未闭项逐段对照合同/digest），字节回读不替代。
- START：流程 V→独占 run→N→BASE tar+source/docs 重放→review-only D→core→outer handoff 语义审查/原字节回读→receipt→outer；只回传 `/home/disk/lean-work/SingularityLab_SG18_review.zip`。
