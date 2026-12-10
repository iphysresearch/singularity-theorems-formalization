# SG39 P-07+ 独立有界推进记录（2026-11-14；独立轨，与 P-03 分离；本轮无 Lean 目标）

依据：任务书 `SG39-Q2-GEOMETRY-20261113`——在同一实际时空中独立推进 `H ∧ New ∧ ¬Old`、测试族非空、负 Ricci 被平均补偿的见证；找不到保留 `OPEN_WITH_CONTROLS`；不把形式化进展称条件弱化、创新或新物理；与既有文献逐项比对量词、权重、正则性与结论。冻结定义见 `notes/P07PLUS_CONTRACT.md` §1（`HFixed`/`NewFixed`/`OldFixed`，光滑层 `LorentzSpacetime`，`finrank = 4`）。

## 1. 结论

**未找到见证。P-07+ = `OPEN_WITH_CONTROLS`（不变）。** 本轮无新 Lean 记录（`SG39Check` 不含 P-07+ 模块）；以下全部为解析筛选与文献核对，**不作结论依据**，不声称弱化或创新。

## 2. 冻结定义（只读复核，源码点）

- `New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`：
  - `TimelikePlateauAverage`（`SingularityLab/Geometry/AverageConvergence.lean:74`）：对**每条**定义在整个 `ℝ` 上的未来类时仿射时空测地线 `G`，`PlateauAverageNonneg (ricA G)`；
  - `PlateauAverageNonneg r`（`MatrixODE/PlateauAverage.lean:56`）：`∀ t₀, ∀ ε>0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, −ε ≤ ∫_{t₀−2R}^{t₀+2R} bumpAt t₀ R (t)² r(t) dt`（平方平台权、中心任意、尺度 `R→∞`，下界 0，无初值项）；
  - `NullHalfLinePlateauAverage`（`NullHalfAverage.lean:57`）：对**每条**完整类光测地线，`TwoSidedHalfPlateauAverage (ricA G)`（每个起点 `a`、两个方向的半线平台平均 `≥ −ε`，`MatrixODE/HalfLineAverage.lean:52–63`）。
- `Old = RicciConvergence`（`ClassicalFocusing.lean:285`）：对一切因果 `v`，`Ric(v,v) ≥ 0`（本工程符号：聚焦为 `Ric ≥ 0`）。
- `H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`（`ClassicalHP.lean:63`：闭陷获面 ∨ 过去再汇聚光锥 ∨ 紧类空超曲面）——Hawking–Penrose 1970 型，**不要求整体双曲**。
- 冻结结构约束（SG-06 `hawking_penrose_halfline`）：`H ∧ New ⇒ ¬IsCausallyComplete`；故见证须因果不完备且同时含完整类时与完整类光测试线。

## 3. 本轮解析筛选（手算；未形式化）

| 候选 | 结果 | 理由（本工程符号 `Ric(v,v) ≥ 0` 为聚焦） |
|---|---|---|
| de Sitter 型 `Ric = Λg`，`Λ>0` | 排除 | 类时 `v`：`Ric(v,v) = Λ g(v,v) < 0` 处处 ⇒ 完整类时测地线上平台积分 `→ −∞`，`TimelikePlateauAverage` 失败 ⇒ `¬New` |
| anti-de Sitter 型 `Ric = Λg`，`Λ<0` | 排除 | 类时 `Ric(v,v) > 0`、类光 `= 0` ⇒ `Old` 成立 ⇒ `¬Old` 失败 |
| Reissner–Nordström / 一般电真空 | 排除 | `T` 无迹 ⇒ `Ric(v,v) = 8πT(v,v) ≥ 0`（Maxwell WEC）⇒ `Old` 成立 |
| SG-39 P-03 控制对象 `TwoChart.S` | 不在候选域 | 非光滑（SG38 记录 P07-S2）；另：沿 `t–y` 类光线 `Ric(γ′,γ′) = −6|τ|/(1+|τ|³) ≤ 0` 处处、积分收敛到负值，半线平台平均下界 `≥ −ε` 失败（手算），无补偿 |
| 带最小耦合有势标量场的黑洞（SEC 违反，FG 2011 应用类） | OPEN（未构造） | 需整体光滑解、`CausalGeneric`、完整类时/类光测试线上的平台平均；无毛定理限制静态解；本轮不作候选声称 |
| Schwarzschild + 非球对称局域 NEC 违反壳 | OPEN（未构造） | 原则上可兼有完整（散射/稳定轨道）与不完备测地线、局部负 Ricci；须验证 `CausalGeneric`（球对称时主类光方向上可能失败）与**所有**完整测地线上的平均——超出本轮 |

## 4. 文献逐项比对（一手来源只读获取：arXiv API 元数据 + e-print TeX 定理原文，2026-11-14）

来源：Fewster–Galloway, *Singularity theorems from weakened energy conditions*, arXiv:1012.6038, Class. Quantum Grav. 28 (2011) 125009（TeX：`Thm sing1`、`Thm sing2`）；Fewster–Kontou, *A new derivation of singularity theorems with weakened energy hypotheses*, arXiv:1907.13604（TeX：`prop:timelike`、`prop:null`、指数阻尼定理两条）；Fewster–Kontou, *A semiclassical singularity theorem*, arXiv:2108.12668（仅摘要核对）。下载件只在 job 临时目录、以 `python3 -I` 读取，未执行。

| 项 | 本工程冻结 `New`（HP 型） | FG 2011 Thm sing1/sing2 | FK 2019/20（指数阻尼定理；index-form 命题） |
|---|---|---|---|
| 量词（哪些测地线） | **一切**完整（定义在 `ℝ` 上）类时测地线；**一切**完整类光测地线、**每个**起点、两方向 | 从紧 Cauchy 面 `S`（类时）/ 紧非因果余维 2 面 `Σ`（类光）**正交出发的每条未来完整**测地线；每条可取不同 `c ≥ 0` | 同 FG（正交出发的未来完整测地线）；index-form 命题针对单条测地线与单个试验函数 `f` |
| 权重 | 平方平台 bump、中心/起点任意、尺度 `R → ∞`，要求 `≥ −ε`（∀R≥R₀） | 指数阻尼 `e^{−2ct/(n−1)}`（类光 `n−2`），`liminf_{T→∞} ∫₀^T` | `(1−t/τ)² e^{−2ct/(n−1)}`；或任意 `f`，`f(0)=1`、`f(τ)=0`，`∫((n−1)ḟ² + f² Ric)` |
| 阈值 / 初值项 | `≥ 0`，**无**曲面项 | `> θ(p) + c/2`（初始面平均曲率/膨胀） | `< −K|_{γ(0)}`（初始外曲率）；类光 `≤ −(n−2) g(f²dγ, H)|_p` |
| 正则性 / 维数 | 光滑层 `LorentzSpacetime`，`dim = 4` | 光滑，`n ≥ 2`（类时）/ `n ≥ 3`（类光） | 光滑 |
| 因果前提 | 时序 + causal generic + HP 陷获（无整体双曲） | 整体双曲 + 紧 Cauchy 面（类时）/ 非紧 Cauchy 面 + 紧非因果 `Σ`（类光） | 同 FG（Hawking/Penrose 型） |
| 结论 | `¬IsCausallyComplete`（冻结 SG-06） | 未来类时 / 类光测地不完备 | 焦点存在；整体前提下测地不完备 |

比对结论（手核，不作形式结论）：两类条件**不可直接互推**——FG/FK 只约束从初始面正交出发的测地线并含曲面初值项，本工程 `New` 约束全部完整测地线、无初值项、权重为平台型；FG/FK 需要整体双曲，本工程 HP 型不需要。故 FG/FK 的定理不能替代冻结 `New`（与 `P07PLUS_CONTRACT.md` §4 一致），本工程亦不声称对其有改进。

P-03 侧旁注（非 P-07+ 结论）：FK 的 index-form 类光命题（`prop:null`：存在 `f` 使 `∫((n−2)(∇f)² + f² Ric) ≤ −(n−2)g(f²dγ₊,H)|_p` ⇒ 焦点）与本工程 SG34/SG39 的 `surfaceIndex = I(V) + χ` 同属经典指标形式路线（光滑度规）；SG39 的新增在于 `C²` 实际族层面的密度系数恒等（G34）与修正系数恒等（G33），不声称新数学。

## 5. 下一步（若授权）

在光滑层构造具体候选（如带补偿性局部负能量壳的非球对称黑洞），按合同 §3 顺序先解析筛选再登记 C1；或尝试更强不可能性（`IMPOSSIBILITY_CLOSED` 方向）。本轮不开新轮次。
