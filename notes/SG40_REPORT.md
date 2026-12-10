# SG40 报告（2026-11-14；P-03 主线 Q2 续：实际修正 SG35 族 + 弱于联合 C² 的一致桥；有界）

<!-- SG40-VERDICT:BEGIN -->
**SG40 提交方结论（草稿，正式验证未运行）：在一般实际 C² 时空中，SG39 的真实几何缺口（G35(a) 修正子句无实例、无弱于联合 C² 的一致类时判据）按如下有界形式补上——G36a：SG35 实际族在开段每点、任一含基点 atlas 图卡中固定 `t` 读数与 `t` 速度读数 `C²`（径向段经图卡 Jacobi 场 `C²`，不假定 `exp` 为 `C²`）；G36/G36b：显式修正族 `corrSurfFam`（头图卡 `c₀` 在 `t ≤ t₁`、atlas 图卡 `e₂` 在 `t > t₁` 的 `s²νL` 修正）起点在 `σ(u₀+sw)`、末端固定 `γ(b)`、切片在 `[0,b]` 连续（`t₁` 处精确拼接由“过渡沿 `L` 仿射”这一 atlas 前提**证明**）、中央曲线 `γ`、变分场 `V₁/V₂`、开段每点 `IsChartCorrectionAt`，并非空地实例化 G35(a) 修正子句（`famSecond c′ ≡ 2·surfaceIndex/b`）；G37：修正密度的一致二阶展开（余项一致控制由固定 `t` Taylor 界 + 度规严格导数 + 紧性**证明**，前提只要求盒上读数 `t` 可微、读数/`t` 速度读数连续与未修正密度 `s` 二阶导数联合连续，不要求任何 `s` 导数的 `t` 正则；前提由联合 C² 蕴含——非形式，Lean 未证此蕴含，亦无分离例）⇒ 单一 `δ` 的实际 `C¹` 未来类时段；G38：屏场、`ℓ(u₀)` 未来、上述图卡数据与 `surfaceIndex < 0` ⇒ 存在 G35(a) 剖面 `ν`，其修正子句成立，且单一 `δ` 使每条 `0<|s|<δ` 切片是从 `σ(u₀+sw)` 到 `γ(b)` 的实际分段 `C¹` 未来类时曲线（`IsPWFutureTimelikeC2`）。同一 `TwoChart.S` 中：修正族在两 atlas 图卡中均为归一修正（重叠开段 `(1/4,9/4)`）、系数 `≡ avgB < 0`、跨两图卡的分段未来类时切片（对 `revC2` 非未来）；负控覆盖朴素拼接不连续、缺一致余项、反向 timeField、`s=0` 类光、负能量但局部类空。如实限定：拼接前提为过渡沿修正方向仿射（迫使 `L₂(t₁) = D(transition)L₁(t₁)`；控制中 `lB` 时间分量 0，`lB` 类空）；只两图卡、切换在 `t₁`；`TwoChart.S` 中曲率只散焦，混合向负性来自平直 `z` 扇区与 `χ`，**非曲率驱动**。P-03 仍 OPEN（一般非线性过渡拼接、Q3–Q5 等）；P-07+ `OPEN_WITH_CONTROLS`。**
- 机器（开发级，非正式验收）：8 个新模块 `lake build` 0 warning；绑定检查 `SG40-BIND PASS`（58 依赖边全真、75 独立性全假、声明表 spec 39 / other 190、非标准公理 0、spec 定理 0、未登记用户定义 0、16 条 `#print axioms` 三公理）；4 负控按因失败；词法扫描 0 发现。**A1′ 隔离尝试 `sg40iso_run1` 已启动：clean build 371/371、8 个 elaboration 和 SG40-BIND 通过；在逐模块 `leanchecker` 启动时因外部并行写盘触发 watchdog 余量阈值而终止，fresh 全闭包、olean 对照和负控收尾未完成**（详见 `notes/SG40_ISO_RUN1_FAILURE.md`）。
- 复核：独立只读语义复核 **ACCEPT_WITH_MINOR_ISSUES**（`review/sg40/SEMANTIC_REVIEW.md`；F1–F7 low 以措辞处置、F8/F9 info 登记；Lean 不改）。门禁负控检验的是门禁逻辑副本（`reachN`、公理过滤），非 `#sg40_bind` 本身；`SG40NegCurvatureB` 为 tactic 层 smoke test。逐模块 `leanchecker`（开发级，in-place）8/8 rc 0、零输出（`logs/sg40_dev/leanchecker_dev1.log`）。
<!-- SG40-VERDICT:END -->

## 1. 提交链（C1 先于证明）

C1 `c81c8eed`（Spec + 合同，无证明）→ Ctl `01693d26`（全部直接控制；不 import SG40 一般证明模块）→ WIP `SG40Main`（G36a）→ `SG40Corr`（G36/G36b）→ `SG40Bridge`（G37）→ `SG40Conn`/`SG40Q2`（G38、根）→ Consumer `38e2dedc` → V（本提交：审计、负控、报告草稿、方案）。

## 2. 精确结果（一般 `C²` 时空 `S`）

| 目标 | 定理（模块） | 内容 |
|---|---|---|
| G36a | `surfFamChartRegular`（`SG40Main`） | 开段每点、任一含基点 atlas 图卡：`∀ᶠ` 在源中、`t` 可微、`s ↦ e(c s t)` 与 `s ↦ ∂ₜe(c s t)` 在 0 处 `C²`。头段经光滑过渡 `transfer_regular`；径向段：位置 = 图卡测地线（`joinCorr_props`），`t` 速度 = SG23 Jacobi 场在图卡中的代表（`jacobi_c2`：`J′ = covD J − Γ(x′,J)`、`(covD J)′ = −R − Γ` 连续 ⇒ `C²`） |
| G36 | `correctedSurfaceFamily`（`SG40Corr`） | 对任意可容许 `ν`：起点/末端/切片连续（`surfFam_base` 在接缝 `τ,t₁` 处拼接联合连续 + `uniform_box` 紧性 + 仿射拼接）/中央曲线/变分场（`vel_corr`）/开段 `IsChartCorrectionAt`（`corr_in`）/`famSecond c′ = famSecond c − 4ν′`（SG39 G33） |
| G36b | `correctionClauseInstance` | G35(a) 剖面 + G36 ⇒ 修正子句实例化，`famSecond c′ ≡ 2SI/b` |
| G37 | `correctedPieceCriterion`（`SG40Bridge`） | (a) `|D′(s,t) − s²/2(D₂(0,t) − 4ν′(t))| ≤ ε s²` 一致于 `[a,b]`（`taylor2_bound`、`unif_taylor`、`corr_expand`（严格导数）、`unif_corr`、`correction_algebra`）；(b) 系数负 + 基点未来 ⇒ 单一 `δ`、`TLPiece`（`c1CurveAt_of_chart`、起点配对连续、SG37 G18 平移传播 `ftl_shift`） |
| G38 | `surfaceFamilyConnection`（`SG40Q2`） | 显式 `ν = ¼∫₀ᵗ(famSecond − 2SI/b)`（G34 积分恒等给 `ν(b)=0`）；三段 `C¹` 延拓 `nu_piece`；头段 `head_box`（图卡密度 `s` 二阶导联合连续）+ `head_piece_tl`；径向 `radial_box`（SG23 盒）+ `radial_piece_tl`；`γ′` 沿 `[0,b]` 未来（`causal_future_const`：归一 `L` ⇒ `γ′ ≠ 0`，`pos_of_perp_timelike` 局部常值，连通性）；`PWC2` 三段拼接 |
| 根 | `sg40MainRoot`（`SG40Q2`） | G36a ∧ G36 ∧ G36b ∧ G37 ∧ G38 |

## 3. 控制（同一实际对象 `TwoChart.S`）

- 直接控制（`SG40Ctl`，只用冻结 SG23/SG35/SG38/SG39 一般定理）：Ctl-1 `tcCorrectionData`；N-splice `tcNaiveSplice`（对任意 `v`，过渡沿 `lVec` 非仿射；中央曲线（常值族）在 `t=2` 的两图卡修正对 `s≠0`、`ν(2)≠0` 不等——显式差 `−(s²ν(2))²/4·e₁` 为手算）；N-unif `tcNoUniformRemainder`（`famNU`，`t∈[0,1]` 每点系数 `(0,−2)`，但 `t=s` 处密度 `s²>0`；“`D₂` 在 `(0,0)` 非联合连续”为非形式说明，可由 G37 反证得出）；N-rev `tcReversedPast`；N-null `tcZeroSliceNull`；N-energy `tcNegEnergySpacelike`（未修正族 `SI = (5/4)avgB < 0`、小 `s` 能量负，但 `t₀ = 9/4` 处 `famSecond = 2q_{V_B} > 0`（手算 `≥ 72/25`）、小 `s≠0` 密度 `> 0`）。
- 消费者（`SG40CtlConsumer`，经 G36a/G36b/G38）：`tcCorrectedInstance`（G35(a) 子句、系数 `≡ avgB`、`(1/4, 9/4)` 内开段两图卡 `IsChartCorrectionIn`——因 `lB` 时间分量 0，`corrB = chartCorr eMinus … = chartCorr ePlus …` 全局成立）；`tcCorrectedConnection`（`IsPWFutureTimelikeC2` 且对 `revC2` 非，`pw_not_rev`）。
- 如实：`q_{V_B} = (a f′ + a′ f)² + a a″ f² + 36/25` 含可见曲率项，但负性来自 `χ(w_B,w_B) = c₀ − 9` 与平直 `z` 扇区；`TwoChart.S` 中曲率只散焦，曲率决定性正控制不可得。`lB` 类空（`g(lB,lB)=1`），只用 `g(L,γ′) = −1`。“跨图卡”是形式化图卡无关性（两图卡差多项式剪切）。

## 4. 剩余缺口（P-03 仍 OPEN）

一般非线性过渡下的图卡切换拼接（需 `s²` 光滑除法/Hadamard 型引理）；多于两图卡、切换点不在 `t₁`；屏场之外的 `V`；Q3（全局因果）→ Q4 → Q5；完整 C² HP；pre-focal 锐性；曲率决定性正控制。P-07+ 见 `notes/SG40_P07PLUS_SEARCH.md`（未找到见证）。不称弱化或创新。

## 7. 2026-11-22 resource follow-up

The first fresh source recheck confirmed that the resource hotspot is structural: `SG40Conn` expands `head_box` (8,000,000 heartbeats; large `fderiv`/`ContinuousOn`/chart-regularity blocks) and then `head_piece_tl` (4,000,000 heartbeats). That attempt reached about 7 GiB RSS after more than ten minutes and was terminated before producing `SG40Conn.olean`. A later retry completed the same source emission after approximately 683 seconds. A future isolated retry may still split these helper proofs into separately compiled modules or opaque helper theorems; merely increasing the heartbeat limit is not a validation strategy.

## 8. 2026-11-22 in-place retry receipts

A later in-place retry completed the previously resource-bound source path: all eight SG40 modules emitted with `lake env lean -DautoImplicit=false -R .`, all eight module `leanchecker` runs returned rc 0, `audit/SG40Check.lean` returned `SG40-BIND PASS` with `nonstandard=0` and rc 0, and `lake build SingularityLab` returned rc 0 with 9111 jobs. `SG40Conn` required approximately 683 seconds during the root build. These receipts justify the bounded/conditional SG40 theorem inventory and root import. The A1′ isolated run remains incomplete as recorded above.

## 9. 2026-11-22 in-place fresh root replay

`lake env leanchecker --fresh SingularityLab` completed in-place with zero output and `rc=0` after approximately 1 hour 36 minutes (`logs/sg40_recheck/root_leanchecker_fresh_retry.log`). This closes the current in-place full-root kernel replay. It does not repair the earlier A1′ isolation failure: isolated olean identity, isolated negative controls, and the formal isolated closeout remain open.
