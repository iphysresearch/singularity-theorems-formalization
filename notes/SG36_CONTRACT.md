# SG36 合同与 C1 登记（2026-11-13；P-03 主线 Q2b，先于任何 SG36 证明）

## 0. 范围与起点

- 起点：SG35 N `14315c9adb30081953fe20cb314aa48135057255`（`sg35_run1` PASS，独立复核 ACCEPT_WITH_MINOR_ISSUES）。分支 `worktree-sg35-q2a`（worktree `.claude/worktrees/sg35-q2a`）；main 检出 `singularity-lab` 仍旧，不 merge/push。
- 依据：用户 2026-11-13 SG36-Q2b 任务书（"C1 = 每轮事前登记，不是 C¹ 正则"；纵向前提须证明、不得装成新假设）+ `notes/NEXT_ROUND_ROUTE.md` §5 第 1 条第 (b)(c) 项。
- 本轮唯一目标 = **Q2b：把 SG35 的曲面起点负能量变分接到逐点未来类时曲线**。合同口径下的诚实目标（见 §1）不是"SG35 变分本身逐点类时"（该命题为假，见 G19），而是：
  (a) 严格证明 SG35 变分**不能**经纵向修正变成逐点类时（G19、G21 加权平均恒等式）；
  (b) 在同一实际 C² 时空、同一 σ/ℓ/u₀/t₁/固定末端 γ(b) 上构造**弦连接族**，证明其切片逐点未来类时、起点在 σ、末端 γ(b)、C¹、负能量（G16–G18、G20）；
  (c) 未来性相对 `timeField` 显式作前提并证明保持（G17/G18 把"无零点"化为符号保持）。
- 不做（登记为后续）：Q3–Q5；一般 trapped surface 的阈值 `κ<0`（Minkowski 见证之外）；内向 pre-focal all-field 锐性；完整 C² HP。P-03 OPEN；P-07+ OPEN_WITH_CONTROLS；不声称弱化/创新。
- 冻结：SG35 与此前全部产物（根文件只追加 import；不改既有 Lean 文件、旧运行目录、旧隔离目录、旧 ZIP）。

## 1. 为什么目标不是"SG35 变分本身逐点类时"（SG35 审核 I3 与本轮数学核算）

- SG35 的能量二阶导 `E″(0) = surfaceIndex < 0` 是**积分**陈述（`½∫g(ẋ,ẋ)` 的符号）。逐点类时要求每个 `t` 的 `g(ẋ,ẋ)<0`，二者不等价。
- 关键核算（Minkowski 内向球，`τ=1/2`、`t₁=1`、`b=2`，SG35 闭式 `E(s)=79/242 s² + k + k²`，`k=√(1−s²)−1`）：在 `t=3/2`（第二径向片）切片速度为 `ℓ − (3s/11)e₁`，`η = 9s²/121 > 0`，**严格类空**；`E″(0)=−42/121<0` 的负性全部来自边界项 `χ=−II_ℓ`（`k` 项）。
- 纵向修正的极限：径向片 `exp_{γt}(s(V+(s/2)Z)(t))` 的密度系数为 `q_V + g(D_tZ,γ′) = q_V + h′`（`Z=−hL`，`g(γ′,L)=−1`，冻结 `C2NullCorr.gA_covDA_corrField`）。取 `h′ = c − q_V` 使系数为常数 `c`；但冻结 SG-25 的端点条件 `Z(a)=Z(b)=0` 与拼接 `h₁(m)=h₂(m)` 强制
  `c₁(m−a) + c₂(b−m) = I(V₁;a,m) + I(V₂;m,b)`（G21）。
  故两片同时逐点类时（`c₁,c₂<0`）必须 `ΣI<0`。SG35 断场的 `ΣI = 79/121 > 0`（负性在 `χ` 上），故**纵向修正机制必然失败**——这是本轮要证明的负结果，不是绕过。
- 可选路线（本轮实际采取）：弦连接（chart-affine chord）从 `σ(u₀+sw)` 到 `γ(b)`。切片速度常量，点态密度即一个 chart 二次型；起点/末端精确；`γ`（类光）不作为任何子弧出现（类时曲线不能含类光子弧）。

## 2. C1 登记（`SingularityLab/Geometry/SG36Spec.lean`；只 import `SG35Spec`；只含定义）

根文件追加 `import SingularityLab.Geometry.SG36Spec`。dev：`logs/sg36_dev/spec_dev1..5.log`、`module_build1.log`、`root_dev1.log`。

构造（透明）：`chordEnd`、`chordVel`、`chordRead`、`chordPoint`、`chordSlice`、`chordEnergy`；谓词 `IsPointwiseTimelikeOn`（逐点类时，不断言定向）、`IsChordSurfaceConnection`（起点 σ、末端 γ(b)、连续、C¹、逐点未来类时、负能量）。

目标（任意实际 S）：G16 `ChordRegular`、G17 `FutureSignPersists`、G18 `ChordTimelikeOfDensity`、G21 `CorrectionWeightedAverage`。控制（`Smink` 内向球）：G19 `SurfaceStartObstruction`（(i) `E″(0)=−42/121`；(ii) `t=3/2` 切片类空；(iii) `ΣI=79/121`）、G20 `ChordConnectionWitness`（`∃δ, IsChordSurfaceConnection … 2 δ`）、`ChordClosedForm`；合取 `SG36Controls`。

## 3. 规则与验证

同 SG35：C1 后不改 `SG36Spec.lean`；三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC；显式路径提交；单次正式运行 `sg36_run1` 含工程外新隔离 clean build、绑定/依赖/公理审计、负控、逐模块 leanchecker、新根 `leanchecker --fresh`、olean 同一性对照 `sg35_run1`；独立只读语义复核；不 push/上传/删除/改依赖/改他工程。若 G20 的逐点类时在所有 `s` 上不能闭合，如实登记具体缺口（哪一步、哪条引理），不冒充 Q2b 完成，不改 C1 目标以迁就证明（必要修正登记为 C1b）。

## 4. C1b 登记（2026-11-13；先于 C1b 证明；`SingularityLab/Geometry/SG36SpecB.lean`）

C1 的三个目标在证明过程中发现**按原样不可证**（不是证明困难，而是陈述缺前提或为空）：

1. **G21 `CorrectionWeightedAverage`** → `CorrectionWeightedAverageC`：由冻结 `corrPrim` 计算，
   `h₁ = corrPrim γ V₁ c₁ 0 a`、`h₂ = corrPrim γ V₂ c₂ h₁(m) m`，得
   `h₁(m) = c₁(m−a) − I₁`、`h₂(b) = c₁(m−a) − I₁ + c₂(b−m) − I₂`。故 C1 声称的恒等式**等价于**
   固定末端条件 `h₂(b) = 0`（即 `Z₂(b) = 0`），它不是两个常密度条件的推论。C1b 把它明确列为前提。
   （对 G19 的无影响：负性结论需要的正是该条件可满足。）
2. **G16 `ChordRegular`** → `ChordRegularC`：`chordRead s 0 = c σ(u₀+sw)`，而 `surfRead` 在
   `c.source` 外是垃圾值，故 `c⁻¹(c σ(u₀+sw)) = σ(u₀+sw)` 需要 `σ(u₀+s•w) ∈ c.source`
   （`IsNullNormalSurfaceAt` 只给 `u₀` 附近的最终成立）。C1b 显式加入该前提；对小 `s` 它自动成立，
   Q2b 的用途不受影响。
   另：C1b 初稿把包含性前提写在 `chordPoint ∈ c.source`，证明其前即发现 `c(chordPoint) = chordRead`
   会循环（`chordPoint = c.symm ∘ chordRead`）；改为写在 chart 读数 `chordRead ∈ c.target`，由
   `right_inv` 得所需等式。该内部修正在 `SG36SpecB` 模块注释中如实登记。
3. **G18 `ChordTimelikeOfDensity`** → `ChordTimelikeOfDensityC`：`t ↦ gA c (fun r => timeVecC2 (c r)) (vel c) t`
   在**随 `t` 变化的优先图卡**中读出；其连续性**本轮未从冻结 `C1CurveAt` 证出**（与 SG35 复核 I3 同类缺口），
   也不声称它不可导出——chart transition 的链式法则可能给出，但该论证未形式化。
   C1b 把它作为显式正则性前提；逐点非零由类时性经 `pos_of_perp_timelike` 得到，符号保持由 G17 给出。
   从 `C1CurveAt` 推出该连续性**仍 OPEN**（状态是“本轮未证”，不是“不可证”）。

C1 的 `SG36Spec.lean` 未改动（C1 记录保持原样）。C1b 提交 `e9e0a264`，证明提交 `628881c2`。

## 5. 本轮实际闭合与未闭合（截至 2026-11-13 03:xx +08，正式运行前）

- 已证：G17（`futureSignPersists`）、G19（`surfaceStartObstruction`：(i) SG35 族 `E″(0)=−42/121<0`；
  (ii) 其 `t=3/2` 切片速度 `ℓ − (3s/11)e₁`、`η = 9s²/121 > 0` 严格类空；(iii) 片指标和 `79/121`）、
  `chordClosedForm`、G16′/G18′/G21′（C1b 修正后）、G20（`chordConnectionWitness`：Smink 内向球、
  `b=2`、对一切 `0<|s|<1` 弦切片为实际 `C¹` 未来类时曲线、起点 `σ(s)`、末端 `γ(2)`、能量 `(√(1−s²)−1)/2<0`）。
- **未闭合（如实登记）**：一般（非 Minkowski）时空中弦切片的逐点类时性未证——需要 `g(ℓ, U₁) = 0`
  之外的二阶符号控制，本轮无一般判据；从 `C1CurveAt` 推出时间配对连续性 OPEN；SG35 变分本身
  （含 `χ` 负性）不可经 SG-25 纵向修正成为逐点类时（G21 是机制上的不可能性，非仅未做）。
  Q3–Q5、全局不完备、完整 C² HP 均 OPEN。
