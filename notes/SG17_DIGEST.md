# SG17 验收条目索引（→ 文件:行号；此后只用 grep -n / sed -n 取片段）

包根 `P=/home/disk/lean-work/SingularityLab-SG16-Review-and-SG17-20261102`。各文件已全文读一次（2026-11-02）。

## SG17_CONTRACT.md（212 行）
- C-1 唯一目标（局部存在唯一+范数守恒；C¹Γ/C⁰曲率是必要输出，不是第二目标）：7-13
- C-2 输入冻结/重点模块表（Lorentz/LeviCivita/Curvature/Curve/FlowSmooth）：15-29
- C-3 新 C² 类型字段仅 U/open/g/ContDiffOn 2/Lorentz；dim≥2 一般；禁 Γ/曲率/解字段：31-45
- C-4.1 Koszul Γ 四项：对称、相容、唯一、C¹（来自 C² g）；公式：49-64
- C-4.2 曲率：riem/ricci 坐标公式与 trace、nabla 交换子桥、C⁰ 联合连续：66-87
- C-4.3 喷流 (v,−Γ x v v) C¹ → PL 局部解；任意 x₀/v₀/t₀（含 v₀=0）；共同区间唯一；g(γ′,γ′) 守恒：89-112
- C-4.4 旧 smooth→新 C² 单向桥（U/g/Γ/Riem/Ricci/喷流/谓词同一；禁止 C²→C∞ 回造）：114-126
- C-4.5 正则性预算表（逐步正则性）：128-139
- C-5 严格 C² 四维实例 g=−dt²+a²dx²+dy²+dz², a=1+|t|³；六项：152-176（1 签名/C²@152，2 非 C³@153，3 Γ 全公式@154-162，4 γ(s)=se₀ 跨 0@163，5 Ric₀₀=−6|t|/(1+|t|³)@164-171，6 连续非 C¹@172）
- C-6 明确不在本轮范围（图册/最大域/流/指数/Jacobi/因果/新 HP 根/改 H/Old/New；P-03 只记进展；P-07+ OPEN）：178-186
- C-7 验收与交付（第4节一般+第5节实例+两负控全做；独占验证；V/N/D；正则性输入审计；PARTIAL 如实）：188-198
- C-8 允许/禁止表述：200-204
- C-9 后续（坐标协变/流与 Jacobi/因果三触发）：206-211

## SG17_PREP_REVIEW.md（142 行）
- 不用 full-line+budget 作主目标（现有 SG13-16 分支表）：15-28
- 3.1 阻断点=旧 LorentzMetric 的 smooth 字段；C²→Dg C¹→Γ C¹ 可行：32-42
- 3.2 Curve.lean 复用点（contDiffAt_geodesicField=C¹、eventuallyEq、eqOn、exists_geodesic、g_velocity_const）：44-54
- 3.3 曲率 C⁰ 是输出：56-62；3.4 绕开 FlowSmooth/Nemytskii C∞：64-68
- 4 实例手算（a′=3t|t|、a″=6|t|、g₁₁=1+2|t|³+t⁶ 非 C³ 论证、Γ 分量、R(e₁,e₀)e₀=−(a″/a)e₁、Ric₀₀、左右导数 ±6）：70-121
- 5 防误报八条：123-134
- 6 实施顺序（Γ C¹→曲率 C⁰→桥→喷流/存在唯一/范数→实例）：136-142

## 其它（已读一次，不重读）
- REVIEW.md：SG16 验收通过；D=c5e2a8d/V=0b87671/N=e75d939；bounds（增量 build 非干净重编、Git 对象未随包）。
- RESEARCH_STATUS.md：P-03 部分修复；SG17 只补局部基础；P-07 CLOSED/VACUOUS_STRICTNESS、P-07+ OPEN。
- LITERATURE_AND_CROSS.md：HP1970 C²；GGKS 2018 C¹,¹、KOSS 2022 C¹ —— 本轮不称首次低正则 HP。
- AUTO_HANDOFF.md：每子块/阻塞/长回复/compact/验证前后自动更新并逐文件原字节回读，不硬写项数。
- START_CC_PROMPT.txt：基线 D=c5e2a8da…；不 reset；只一写 cc、无子代理、不 push；最终只回传 `SingularityLab_SG17_review.zip`+真实 SHA256/bytes。
- WORKFLOW.md：回传校验块（shasum -a 256 / wc -c / unzip -tq）。
