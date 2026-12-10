# SG15 合同索引（合同 = /home/disk/lean-work/SingularityLab-SG14-Review-and-SG15-20261102/SG15_CONTRACT.md；`L#` = 合同行号）
首读 2026-11-02；之后只按本索引 `sed -n 'L,Lp'` 取片段，不通读合同。

## 基线与范围
- L2–3 基线 D=33ed267…/V=6fbb1ca…/N=cd1b22c…/run sg14_run2；保留合法后继（实际起点 HEAD 33070d3），不 reset/clean/stash。
- L6–9 唯一目标：任意 C∞ 4D 实际 S、独立 T，HP1970 p539–540 (3.4)–(3.9) 能量/主压力/Λ 字典接 Old=RicciConvergence；核心=任意真实 type-I 本征标架中必要充分主压力判据（metric trace、全因果方向、Λ门槛）；不只重封旧收缩公式。
- L8 一般 SEC/NEC 桥不输入 type-I；type-I 只是逐点标架，不称所有对称张量可对角化。

## 输入与独立定义（§1，L12–16）
- L12 完整 EFE：Ein=Ric−Scal/2·g，Ein+Λg=κT，κ>0，Λ任意实数；T 独立结构，真实 chart/metric/traceT。
- L13 物质 NEC：每点每非零 future null k，T(k,k)≥0。
- L14 物质 SEC：每 future timelike v，T(v,v)−(tr_gT/2)g(v,v)≥0；单位版 T(u,u)+tr_gT/2≥0 须证与任意 timelike 版等价。
- L15 带 Λ 门槛：每单位 future timelike u，Λ≤κ[T(u,u)+tr_gT/2]。
- L16 定义不得含 RicciConvergence/所求等价/压力判据/trace 等式作字段。

## type-I 点态数据（§2，L19–25）
- L19–21 任意 chart 点 Basis(Fin4) ℝ E：g(b₀,b₀)=−1、b₀ future、g(b₀,b_i)=0、g(b_i,b_j)=δij；T(b₀,b₀)=ρ、T(b₀,b_i)=0、T(b_i,b_j)=p_iδij。
- L22 逐点选择，无全局光滑 frame。
- L23 真实 g 逆 + LinearMap.trace：tr_gT=−ρ+Σp_i（不得设为字段、不得 Euclidean trace）。
- L24 v=αb₀+Σβ_ib_i：g(v,v)=−α²+Σβ_i²，T(v,v)=ρα²+Σp_iβ_i²。
- L25 E4 代数须经可逆基变换/pullback 搬到任意 E、实际 S；不能停在固定坐标对角矩阵。

## 双向主目标（§3，L28–45）
- L28–31 D=κ/2(ρ+Σp)−Λ；EFE+旧 trace reversal ⇒ Ric(v,v)=D(α²−Σβ²)+Σκ(ρ+p_i)β_i²；必要+充分，全因果/类时向量。
- L34 点态 物质NEC ↔ ∀i ρ+p_i≥0。
- L35 点态 物质SEC ↔ ρ+Σp≥0 ∧ ∀i ρ+p_i≥0。
- L36 点态 因果 Ricci 收敛 ↔ D≥0 ∧ ∀i ρ+p_i≥0（κ>0，EFE）。
- L37 点态 null Ricci 收敛 ↔ ∀i ρ+p_i≥0，任意 Λ。
- L38 必要性用真实 future unit b₀、future null b₀+b_i；仅 timelike 量词取压力符号须真实逼近/boost。
- L41 一般 S：任意 T 的 NEC ↔ S.NullRicciConvergence（κ>0、EFE），不依 Λ/type-I。
- L42 一般 S：任意 T 带 Λ 单位门槛 ↔ S.RicciConvergence；Λ=0：SEC ↔ Old。
- L43 SEC∧Λ≤0 ⇒ Old（不得写成任意 Λ 的 iff，不得称 Λ≤0 必要）。
- L44 每点存在真实 type-I frame ⇒ Old ↔ 每点[D≥0∧∀i ρ+p_i≥0]；NCC 同类全局 iff；逐点存在。
- L45 一条一般物质桥 + 已有 classical HP（可复用面积三触发）闭合应用/最大仿射有限端点见证；H 共同项显式；结论一般 S。

## 实例与负控制（§4，L48–52）
- L48 A：旧 Minkowski minkowskiT，κ=Λ=1，全 EFE；type-I 读数 ρ=−1,p_i=1，trace=4，D=0，判据与 Old 成立；不称 H。
- L49 B：CosmicFlrw.exp，独立零 T，κ=1,Λ=3；实际 Ric=3g、Scal=12、所有 chart 完整 EFE；SEC/NEC 真；完整单位 G₀ Ric=−3 ⇒ Old 假；否定"忽略Λ SEC⇒Old"。不称完整 de Sitter。
- L50 C：eta 向量空间独立对角 form：ρ=1,p_i=−1（ρ+p_i=0、ρ+Σp=−2，b₀破SEC）；ρ=0,p=(−1,1,1)（ρ+Σp=1，null b₀+b₁破NEC；unit √2b₀+b₁破SEC）；真实 trace/因果性；不称 EFE/H。
- L51 D：复用旧 κ=0 Minkowski/negDtT/EFE：Ric=0 但 null flux<0。
- L52 控制须接主类型，真实张量读数。

## 约定翻译（§5，L55–59）
- L55–57 g_HP=−g、Ric_HP=−Ric（曲率约定，非仅由度规反号）、T_HP=T、tr_HP T=−tr_gT、Scal_HP=Scal；λ=Λ，T_eff=T−(Λ/κ)g；机械核对方程/收敛/SEC 符号；不构造反号 LorentzSpacetime。
- L58 原(3.9)"weak energy" = NCC（κ>0 EFE 后 NEC），不混现代 WEC。
- L59 文献 HP p539–540、Maeda–Martínez 1810.02487v5 §3.1 Prop1/3；已知数学，非新颖。

## 验收/停点（§6，L62–64）
- L62 PASS 全项：独立NEC/SEC定义、单位/任意 timelike 等价、任意 E metric trace 与 frame 读数、type-I 点态+全局必要充分判据、任意 T 一般桥、exp 完整 EFE 负控、A/C/D、约定翻译、一条一般 HP 应用、固定期待类型与审计。
- L63 否则 PARTIAL + 首次未闭桥；P-07+ OPEN。L64 不改 H/Old/New，不加 NV，不称放松/C²。

## 开发与证据（§7，L67–76）
- L67 冻结 139 模块/3449 旧公开名/旧 audit/scripts/CLAUDE/三锁；root 只加 imports；新工具 sg15_* 与 gen_types_appendix_sg15.py。
- L68 SG14 勘误追加（138→139、226 快照两项补充、run1 abortnote/console 未随包）。
- L69–70 环境锁/禁 sorry 等/单写者。L71 先定义+期待类型 checkpoint；工具齐备再冻结 V。
- L72 V=RUN_INFO 完整 HEAD；types/定义/依赖正负对照（trace、boost/null、exp EFE、HP 根）。
- L73 保留回归 SG14…SG06；运行实际读到输入随包或标归档 hash。L74 BASE tar→patch 重放→V→验证→N→D→core→outer。
- L75 自动保存原字节回读；L76 只回传 /home/disk/lean-work/SingularityLab_SG15_review.zip。
