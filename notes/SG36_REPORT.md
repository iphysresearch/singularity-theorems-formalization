# SG36 报告（2026-11-13；P-03 主线 Q2b：逐点未来类时连接，有界目标）

<!-- SG36-VERDICT:BEGIN -->
**SG36 提交方结论（P-03 主线 Q2b，有界）：机制不可能性（已形式化为定理）+ 具体见证 + 正则前提（机器验证见 §4）；一般（非 Minkowski）逐点类时判据仍 OPEN。**
- 机器：**唯一被采信的正式运行 `sg36_run4`（V `146ba673`）`FINAL VERDICT: PASS (steps + structure)`**（38/38 步；隔离 clean build 347 模块 0 warning；绑定检查 34 依赖边/32 独立性/7 登记辅助定义/13 条 `#print axioms` 全为三公理；8 个新模块逐模块 leanchecker；**新根 `leanchecker --fresh SingularityLab` 全闭包 rc 0（40m25s）**；olean 338/338 不变 + 8 新；6 负控按因失败）。`sg36_run1`–`run3` 为基础设施/记账/检查器期望失败，原样保留（§4）。
- 数学：(a) **SG35 变分不能经冻结 SG-25 纵向修正成为逐点类时（定理）**——`correctionImpossibility`（常密度 + 对小 `s≠0` 逐点类时 ⇒ `c ≤ 0`，经冻结 `CorrEnergyUniform`）+ `correctionRouteIndexNonpos`（+ G21′ ⇒ `I₁+I₂ ≤ 0`），在 SG35 场的 `I₁+I₂ = 79/121 > 0` 处矛盾（G21′ 给出加权恒等式 ⇔ 固定末端 `h₂(b)=0`）；(b) **SG35 变分确实非逐点类时**——内向球 `E″(0)=−42/121<0` 但其 `t=3/2` 切片速度 `ℓ−(3s/11)e₁` 的 `η=9s²/121>0`（G19）；(c) **同一实际 C² 时空中的具体见证**——Minkowski 内向球 `b=2` 的弦连接 `σ(u₀+sw)→γ(2)` 对一切 `0<|s|<1` 是实际 `C¹` 未来类时曲线、末端固定、能量 `(√(1−s²)−1)/2<0`（G20）；(d) 正则前提显式化（G16′/G18′，C1b）。
- 状态不变：P-03 = OPEN（一般情形、Q3–Q5、全局不完备、完整 C² HP 未做）；P-07+ = `OPEN_WITH_CONTROLS`；不称弱化或创新。
<!-- SG36-VERDICT:END -->

## 1. 提交链与 C1/C1b

| 点 | 提交 | 内容 |
|---|---|---|
| BASE | `14315c9a` | SG35 N（Q2a 完成，`sg35_run1` PASS） |
| C1 | `58d623bf` | `SG36Spec.lean`：构造 + G16–G21 + 控制（**无证明**）；合同 |
| Ctl | `4c8a90e9` | `SG36Ctl.lean` 直接控制（先于一般证明）：`chordClosedForm`、`surfaceStartObstruction` |
| WIP | `3b0d5b4e` | G17（`futureSignPersists`）、G20（`chordConnectionWitness`） |
| C1b | `e9e0a264` | `SG36SpecB.lean`：G16′/G18′/G21′ 的修正与实际理由（**先于其证明**） |
| V(C1b) | `628881c2` | G21′/G16′/G18′ 证明、根、控制合取、审计 PASS、5 负控 |
| Tools | `5433f9ae` | `scripts/sg36_*` 派生、kernel 负控 |
| Notes | `b9e05f5f` / `067d59e4` | 合同 §4–5、GAP_LEDGER、P03_MAINLINE；控制 linter 修正（语义不变） |
| 复核 | `0c9b76d1` 被审 | 独立只读语义复核 ACCEPT_WITH_MINOR_ISSUES（§5） |
| C1c | `29aea161` | `SG36SpecC.lean`：纵向修正不可能性登记为定理（**先于其证明**；复核 H1） |
| V(C1c) | `71dd6b54` | `SG36MainC.lean` 证明 |
| V2 | `e5757c49` | 复核处置（合并根、负控改写、措辞修正） |
| C1b′ | `9ae4964d` | 冻结修正后的 C1b 文件（复核 M1 措辞）；C1b 初稿 `e9e0a264` 早于其假设修正，故以 C1b′ 为验证对象 |
| Tools/V3 | `61735090`/`da171255`/`1479471c`/`146ba673` | 可执行位、scratch 取消跟踪、负控 pin、结构检查器期望 |
| **V（正式运行对象）** | **`146ba673`** | `sg36_run4` PASS |
| N | 本记录提交 | 运行记录、报告、GAP_LEDGER、P03_MAINLINE、HANDOFF/PROGRESS/CROSS_PROJECT_LOG 与回读 |

## 2. 精确结果

| 目标 | 定理 | 内容 |
|---|---|---|
| G17 | `SG36Main.futureSignPersists` | 连通闭区间上连续非零实函数保持左端符号（中间值定理） |
| G19 | `SG36Ctl.surfaceStartObstruction` | 内向球 SG35 族：`E″(0)=−42/121`；(ii) `t=3/2` 切片 `η=9s²/121>0`；(iii) `ΣI=79/121` |
| G21′ | `SG36MainB.correctionWeightedAverageC` | 加权恒等式 ⇔ 固定末端 `h₂(b)=0`（冻结 `corrPrim`/`integral_c_sub`） |
| G16′ | `SG36MainB.chordRegularC` | 弦切片起点/末端/`C¹`/chart 导数（含显式 chart 包含前提） |
| G18′ | `SG36MainB.chordTimelikeOfDensityC` | 逐点类时 + 起点未来 + 时间配对连续 ⇒ `IsFutureTimelikeC1On` |
| G20 | `SG36CtlConsumer.chordConnectionWitness` | Minkowski 内向球 `b=2` 弦连接：`0<\|s\|<1` 时点态未来类时、末端 `γ(2)`、能量 `(√(1−s²)−1)/2<0` |
| 根 | `SG36MainB.sg36MainRoot` | G21′ ∧ G16′ ∧ G18′ |
| C1c-1 | `SG36MainC.correctionImpossibility` | 常密度 + 对小 `s≠0` 逐点类时（`corrEnergy < 0`）⇒ `c ≤ 0`（冻结 `corrEnergyUniform`：`corrEnergy ≥ s²(c−ε)` 与 `corrEnergy < 0` 对每个 `ε>0` 矛盾） |
| C1c-2 | `SG36MainC.correctionRouteIndexNonpos` | 两片 + 固定末端 `h₂(b)=0` ⇒ `I₁+I₂ = c₁(m−a)+c₂(b−m) ≤ 0` |
| C1c-3 | `SG36MainC.surfaceStartObstruction_impossibility` | Minkowski 内向球 SG35 断场：**不存在**两片常密度、`C¹` 修正域、固定末端 `γ(2)` 且两片逐点类时的修正族（因 `ΣI = 79/121 > 0`） |
| 合并根 | `SG36MainC.sg36MainRootC` | `SG36MainRoot` ∧ G21′类不可能性 |
| 控制 | `SG36CtlConsumer.sg36Controls` | G19 ∧ `chordClosedForm` |

关键数值：弦速度 `(1, −s/2, 0, −(1+√(1−s²))/2)`，`η = (√(1−s²)−1)/2 < 0`（`|s|<1`），
`η(e₀, v) = −1 < 0`（未来指向），能量 `= (√(1−s²)−1)/2`。

## 3. C1b 修正（如实登记）

- G21 原样不可证：恒等式即固定末端条件，非密度条件的推论 → 显式前提。
- G16 原样不可证：需 `σ(u₀+s•w) ∈ c.source`（`IsNullNormalSurfaceAt` 只给附近最终成立）；C1b 初稿的包含性前提写在
  `chordPoint ∈ c.source` 会引起循环，改为写在 chart 读数 `chordRead ∈ c.target`，由 `right_inv` 得等式。
- G18 原样不可证：随时间变化的优先 chart 的时间配对连续性不是 `C1CurveAt` 的推论 → 显式正则前提；从 `C1CurveAt`
  导出它仍 OPEN。

## 4. 机器验证（A 类）

正式运行记录（原始目录全部保留，不修改、不删除；每次修正后使用新 tag，不在同目录重来）：

| tag | V | 结果 | 原因 / 修正 |
|---|---|---|---|
| `sg36_run1` | `2362b95d` | FAIL（steps rc=1, structure rc=1） | 基础设施：`scripts/sg36_steps.sh` 由 python 写出时丢失可执行位，所有步骤 `exit=126 Permission denied`；未构建/未检查任何 Lean 内容。修正 `61735090` |
| `sg36_run2` | `61735090` | FAIL（steps rc=1, structure rc=1） | 记账：`lean_scope`（开发 scratch `.lean` 被误提交，修正 `da171255`）、`neg_weighted`（诊断位置 pin 过时 12:69，负控实际按预期失败于 24:64；修正 `1479471c`）、`head_end`（运行期间提交使 HEAD 移动）。其余步骤全 PASS，含新根 fresh 全闭包重放 rc 0 |
| `sg36_run3` | `2b0552dd` | steps PASS（38/38），structure FAIL | 结构检查器期望过时（`helper_defs=6`、12 条 `#print axioms`；加入合并根 `sg36MainRootC` 后应为 7/13，先前编辑静默未命中）。修正 `146ba673`（只改 `scripts/sg36_integrity.py`；对 run3 关闭目录的只读干跑只报告该文件自身校验和差异） |
| **`sg36_run4`** | **`146ba6732d5a37e4f5b5256225706230d7ecf0e0`** | **`FINAL VERDICT: PASS (steps + structure)`** | 唯一被采信 |

`sg36_run4`（run_id `20261112T211148Z-3996988-sg36_run4`，05:11:48 → 06:07:26 +08；`setsid` 脱离、worktree 内运行、运行期间不提交）：

- 项目侧：HEAD == V 且已跟踪树干净（始末两次）；`c1_unchanged`（C1 `58d623bf` 与 C1b′ `9ae4964d` 均为 V 的祖先，`SG36Spec.lean` blob C1 = V，`SG36SpecB.lean` blob C1b′ = V，证明文件在 C1 不存在）；`lean_scope`（BASE→V 只新增 SG36 Lean 文件、审计、负控与根追加 import）；源码绑定；`lean_source_scan` 10 文件 0 发现；原始扫描 CLEAN。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG36-isolated-sg36_run4/`；`git clone --no-hardlinks` 于 V、detach、去 remote、起始无 `.lake`；依赖缓存 `cp -a`（包 rev = manifest：PASS；Mathlib olean 不重建）。
- **clean build**：`lake build SingularityLab` rc 0（05:12:29 → 05:24:19），`Built SingularityLab` 347 行、`Built Mathlib` 0、warning 0；8 个 SG36 模块单独 elaboration 输出为空。
- **绑定检查** `audit/SG36Check.lean`：`SG36-BIND PASS`；34 条依赖边全真（含 `correctionImpossibility → corrEnergyUniform`、`correctionRouteIndexNonpos → correctionImpossibility/correctionWeightedAverageC`、`surfaceStartObstruction_impossibility → correctionRouteIndexNonpos`、`chordTimelikeOfDensityC → futureSignPersists/pos_of_perp_timelike`）；32 行独立性全假（直接控制与 Minkowski 见证不触及一般 C1b/C1c 定理；`SG36Ctl` 不 import 任何 SG36 证明模块）；声明表 100（spec 34 / 其他 66），非标准公理 0、spec 中定理 0、未登记用户定义 0、登记辅助定义 7；13 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **内核**：8 个新模块逐模块 `leanchecker` rc 0、输出为空；**新根 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0、输出为空（05:27:00 → 06:07:25，40m25s）**。
- **olean 同一性**：`OLEAN-IDENTITY PASS unchanged=338/338 new=8`（对照 `logs/sg35_run1/oleans.sha256`）。
- **负控**（失败须带指定诊断且非基础设施失败）：`SG36NegNullChord.lean:12:87` unsolved goals（`s=0` 弦为类光）、`SG36NegWeighted.lean:24:64` unsolved goals（C1 形式 G21 的真实反例，结论被迫成 `2=0`）、`SG36-NEGDEP false edge not reached`（真边先被确认可达）、`SG36-NEGAX nonstandard axiom: [sorryAx]`、`skipKernelTC` 注入的 `SG36Neg.bad`：`#print axioms` 显示无公理而 `leanchecker` 报 `(kernel) declaration type mismatch`。
- 结论文件：`logs/sg36_run4/FINAL_VERDICT.txt` SHA256 `f452e65bf7f2ab63c1bf8bbf63f2c7f75f9ae897e41104e9d597dd8bcc5fa510`；`logs/sg36_run4.integrity.json` SHA256 `6291039e9f73d17c2b5b6767dee64c5b985cae20ea04993e26e3a9811a8d87f1`（PASS，failures 空，38 行，364 源码路径）。

## 5. 独立语义复核（B 类）

`review/sg36/SEMANTIC_REVIEW.md` = **ACCEPT_WITH_MINOR_ISSUES**（无 soundness 问题；1 high、3 medium、
1 medium-low、2 low、2 info）。处置：

- **H1（high）**：本轮头条“纵向修正不可能”原先只是散文（三个数 + 代数恒等式，`piece_timelike` 未被触达）。
  已**形式化为定理**：C1c 先登记（`SG36SpecC.lean`）后证明（`SG36MainC.lean`），见 §3 的 C1c-1..3。
- M1：把“时间配对连续性不是 `C1CurveAt` 的推论”改为“本轮未证、也不声称不可导出”。
- M2：`SG36NegWeighted` 改写为 C1 形式的**真实反例**（实际测地线 `lineE (-1)`、screen 场 `V=0`、
  `c₁=c₂=1`，恒等式会被迫成 `2=0`）；删除与之重复且 docstring 不实的 `SG36NegWeighted2`。
- M3：弦能量条款是 `(b/2)×点态质量`，docstring 已如实说明它不是独立事实。
- L1/L2/L3：`chordRegularC` 的未用前提、G21′ 证明的实际强度、G16 修正的正确性，均在报告与合同登记。
- I1/I2：审计文件头的残句与 `SG36Main` 的错指向已清理。

## 6. 剩余缺口（P-03 仍 OPEN）

- **一般（非 Minkowski）时空的弦切片逐点类时性**：需要二阶符号判据（`g(ℓ,U₁)=0` 之外），本轮未证。
- 从 `C1CurveAt` 导出时间配对连续性：OPEN。
- Q3（全局因果）、Q4（紧性）、Q5（Cauchy 面矛盾）、完整 C² HP。
- 内向球 pre-focal（`b ≤ t₁`）all-field 锐性仍 OPEN。
- P-07+ = OPEN_WITH_CONTROLS；不声称弱化/创新。

## 7. 环境与边界

Lean v4.33.1、Mathlib `0df444a`；worktree `.lake` 非共享；验证互斥锁在 worktree 内；未 push/上传/删除/改依赖/改他工程。
