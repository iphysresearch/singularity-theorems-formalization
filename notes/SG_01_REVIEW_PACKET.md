# SG-01 审阅包（SG-00 / SG-01）

日期：2026-10-28。分支 `singularity-lab`（本地，无 remote）。命名空间 `SingularityLab.Scalar`。
环境细节与能力表：`notes/SG_00_ENV.md`。完整类型附录（由最终审计日志自动生成）：`notes/SG_01_TYPES.md`。

## 0. 状态总表

| 冻结目标 | 状态 | 主要声明 | 源文件 |
|---|---|---|---|
| SG-00 环境/锁定/能力表 | 完成 | — | `notes/SG_00_ENV.md`，`lakefile.toml`，`lake-manifest.json`，`lean-toolchain` |
| §2 预算聚焦引理 | 完成（已证） | `SingularityLab.Scalar.budget_focusing`（及 `_contract`、`_contDiff`、`_first_zero`） | `SingularityLab/Scalar/BudgetFocusing.lean` |
| §2 下降 bootstrap | 完成（已证） | `SingularityLab.Scalar.deriv_neg_of_pos`、`le_one_of_pos` | 同上 |
| §2.1 经典极限 | 完成（已证） | `SingularityLab.Scalar.classical_focusing`（`_of_le`、`_contDiff`）、`concave_implies_budget_comparison` | `SingularityLab/Scalar/ClassicalLimit.lean` |
| §2.2 显式非凹实例 | 完成（已证，且调用主定理） | `SingularityLab.Scalar.Example.focusing`、`Example.new_and_not_old` 等 | `SingularityLab/Scalar/Example.lean` |
| §2.3 θ/W 桥 | **标量恒等式已证；几何桥待建** | `SingularityLab.Scalar.expansion_riccati`、`scalar_raychaudhuri_iff`、`scalar_raychaudhuri_budget_focusing`、`budget_focusing_theta_blowup` | `SingularityLab/Scalar/ThetaBridge.lean` |

本轮成功状态名：**SG-00 / SG-01 完成**。完整奇异性定理、几何实现、科学新意均**未**完成，分别记账见 §6。

## 1. 主定理（§2）

```lean
theorem SingularityLab.Scalar.budget_focusing
    {W W' W'' a : ℝ → ℝ} {T κ : ℝ}
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t ∈ Ioc 0 T, W t = 0
```

与契约逐项对照：

- **C²**：`W'`、`W''` 是 `HasDerivAt` 意义下的真实导数（全实轴），`W''` 连续。契约允许“全实轴 C² 作为首轮实现”。不使用 `deriv` 在不可微点的值。
- **`ContDiff ℝ 2` 形式**：`budget_focusing_contDiff` 用 `ContDiff ℝ 2 W`、`deriv W`、`deriv (deriv W)` 原样陈述；`hasDerivAt_of_contDiff_two` 先由 `contDiff_succ_iff_deriv` 证明二者是处处真实导数且二阶导连续，再调用主定理。
- **`a`**：仅要求在 `[0,T]` 连续、非负。
- **比较不等式**：仅在 `t ∈ [0,T]` 且 `W t > 0` 时要求 `W'' ≤ a W`（与契约一致，未加强为处处）。
- **`T > 0`、`κ > 0`**：主定理不假设，因可由其余前提推出（`A ≥ 0` 由 `a ≥ 0` 得，故 `κ > A ≥ 0`；`(κ-A)T ≥ 1` 且 `κ-A > 0` 推出 `T > 0`，证明内显式推导 `hT`）。前提更少即结论更强。`budget_focusing_contract` 逐字含 `0 < T`、`0 < κ`（以 `_hT`、`_hκ` 命名，因不需使用）。
- **结论**：`∃ t ∈ Ioc 0 T, W t = 0`，即 `t_* ∈ (0,T]`，未偷换。
- **未追加“W 单调下降”或“W ≤ 1”假设**。

证明结构（全部为本文件中已证引理）：

1. `integral_le_budget`：`a ≥ 0` 时 `∫₀ᵗ a ≤ ∫₀ᵀ a`（区间可加 + 非负积分）。
2. `deriv_le_of_pos_of_le_one`：在 `[0,t]` 上若 `0 < W ≤ 1`，则 `W'' ≤ aW ≤ a`，FTC（`intervalIntegral.integral_eq_sub_of_hasDerivAt`）+ 积分单调得 `W' t ≤ W' 0 + ∫₀ᵗ a`。
3. `le_initial_of_deriv_nonpos`：`W' ≤ 0` 于 `(0,τ)` ⇒ `W ≤ W 0` 于 `[0,τ]`（`antitoneOn_of_deriv_nonpos`）。
4. **bootstrap** `deriv_neg_of_pos`：若 `W > 0` 于 `[0,τ] ⊆ [0,T]`，则 `W' < 0` 于 `[0,τ]`。反设，取首次时刻 `t₁ = sInf {t ∈ [0,τ] | 0 ≤ W' t}`（闭集、非空、下有界，`IsClosed.csInf_mem`）；`t₁` 之前 `W' < 0`（`notMem_of_lt_csInf`），由 3 得 `W ≤ 1` 于 `[0,t₁]`；由 2、1 得 `W' t₁ ≤ -κ + A < 0`，与 `0 ≤ W' t₁` 矛盾。
5. `le_one_of_pos`、`deriv_le_budget`：`W > 0` 于 `[0,τ]` ⇒ `W ≤ 1` 且 `W' ≤ -(κ - A)` 于 `[0,τ]`。
6. `le_of_pos`：再积分，`W τ ≤ 1 - (κ - A) τ`。
7. 主定理：反设 `(0,T]` 无零点；介值定理（`intermediate_value_Icc'`）+ `W 0 = 1` ⇒ `W > 0` 于 `[0,T]`；由 6 得 `W T ≤ 1 - (κ-A)T ≤ 0`，矛盾。

加强版 `budget_focusing_first_zero`：存在首个零点 `t₀ ∈ (0,T]`，`W > 0` 于 `[0,t₀)`，且 `W' t₀ ≤ -(κ - A) < 0`（横截穿越；由 `[0,s]`, `s < t₀` 上的一致界取左极限）。

## 2. 经典极限（§2.1）

- `classical_focusing_of_le`：`a = 0` 的实例。`W 0 = 1`、`W' 0 = -κ`、`κ > 0`、`1 ≤ κT`、`W'' ≤ 0`（仅在 `W > 0` 处）⇒ `(0,T]` 有零点。证明直接调用 `budget_focusing (a := fun _ => 0)`。
- `classical_focusing`：标准形式，零点在 `(0, κ⁻¹]`。`classical_focusing_contDiff`：`ContDiff ℝ 2` / `deriv` 形式。
- `concave_implies_budget_comparison`（Old ⇒ New 的逐点部分）：对任意 `a ≥ 0`，`W'' ≤ 0` ⇒ `W'' ≤ aW`（于 `W > 0`）。

**放松范围的准确表述**：新判据仅放松了一维比较问题中的“逐点凹性” `W'' ≤ 0`，代价是有限区间预算 `∫₀ᵀ a < κ`、`1 ≤ (κ - ∫₀ᵀ a) T`；该预算同时依赖指定的初始收缩 `κ` 与区间长度 `T`。它**不**放松 Hawking–Penrose 定理的任何其他假设（chronology、一般性条件、捕获集、全局因果结构），也未说明该预算判据如何接入全局几何（SG-02/03/05 的任务）。

## 3. 显式非凹实例（§2.2）

定义（`#print` 输出见审计日志）：`W t = ((1-t)^3 + 24(1-t))/25`，`W' t = (-3(1-t)^2 - 24)/25`，`W'' t = 6(1-t)/25`，`a = 1/4`，`T = 2`，`κ = 27/25`。

| 契约要求 | 定理 | 内容 |
|---|---|---|
| W 为 C∞ | `Example.contDiff_W`、`Example.contDiff_W_infty` | 对所有 `n : WithTop ℕ∞` 有 `ContDiff ℝ n W`；`(⊤ : ℕ∞)` 即 C∞ |
| W′, W″ 为真实导数 | `Example.hasDerivAt_W`、`Example.hasDerivAt_W'`、`Example.deriv_W`、`Example.deriv_deriv_W` | `HasDerivAt` 逐点证明；`deriv W = W'`、`deriv (deriv W) = W''` |
| a 连续非负 | `Example.continuousOn_a`、`Example.a_nonneg` | |
| W(0)=1，W′(0)=−27/25 | `Example.W_zero`、`Example.W'_zero`、`Example.deriv_W_zero` | |
| A=1/2，A<κ，(κ−A)T=29/25≥1 | `Example.budget_eq`、`Example.budget_lt`、`Example.budget_product`、`Example.budget_len` | 积分经 `intervalIntegral.integral_const` 真实计算 |
| W>0 ⇒ t<1 | `Example.W_pos_iff` | 实为 `0 < W t ↔ t < 1` |
| aW−W″=(1−t)³/100≥0 | `Example.defect_eq`、`Example.comparison` | 后者即主定理比较前提 |
| W″(0)=6/25>0，经典凹性失败 | `Example.W''_zero`、`Example.deriv_deriv_W_zero`、`Example.not_concave` | 对每个 `T₀ ≥ 0`，`¬ ∀ t ∈ [0,T₀], 0 < W t → W'' t ≤ 0` |
| W(1)=0 | `Example.W_one` | |
| 实际调用主定理 | `Example.focusing`（调用 `budget_focusing`）、`Example.focusing_contDiff`（调用 `budget_focusing_contDiff`） | 零点由主定理得到，未用 `t = 1` 作见证 |
| New ∧ ¬Old | `Example.new_and_not_old` | 预算判据全部前提（`ContDiff`/`deriv` 形式）成立，且经典逐点凹性前提不成立 |

这是**标量比较方程**的实例；未实现为 Einstein–matter 时空模型。

## 4. θ/W 桥（§2.3）——标量恒等式已证；几何桥待建

`expansion d W W' t := d * W' t / W t`（定义，即 θ = dW′/W，无隐藏内容）。

- `hasDerivAt_expansion`：`W t ≠ 0`、`d ≠ 0` 时 θ 在 t 处真实可导，`θ' = dW''/W - θ²/d`。
- `expansion_riccati`：`θ' + θ²/d = d W''/W`（契约式，`deriv` 由上条 `HasDerivAt` 确定）。前提用 `W t ≠ 0`、`d ≠ 0`，比契约的 `W>0`、`d>0` 更弱。
- `scalar_raychaudhuri_iff`：在 t 处，`θ' = -θ²/d - σsq - R` ⇔ `W'' = -((R + σsq)/d) W`。`σsq`、`R` 是任意实数（‖σ‖²、ℛ 的标量占位）。
- `comparison_of_raychaudhuri`：`d > 0`、`W > 0`、`σsq ≥ 0`、`R ≥ -d a` ⇒ `W'' ≤ aW`。
- `scalar_raychaudhuri_budget_focusing`：把标量 Raychaudhuri 方程（**作为显式假设** `hray`，仅在 `W > 0` 处）、`σsq ≥ 0`、`R ≥ -d a`、`θ(0) = -dκ` 与预算接入主定理。
- `expansion_tendsto_atBot`、`budget_focusing_theta_blowup`：首个零点 `t₀` 处标量 `θ → -∞`（`t → t₀⁻`）。这只是标量函数的爆破；只有建立 `W` 与某 congruence 的几何 Jacobi/体积振幅及相应边界条件的桥之后，才可解释为焦散/焦点；即便如此也**不是**测地线不完备。（审阅后由 `budget_focusing_caustic` 更名并收紧措辞，见 §7。）

几何桥状态：本项目尚无联络、测地 congruence、曲率张量（Mathlib 锁定版本亦无，见能力表）。Raychaudhuri 方程未从几何推出，没有被放进任何结构字段；它只以标量假设出现在 `scalar_raychaudhuri_budget_focusing` 中。`d = n-1`（类时）/ `d = n-2`（类光）只是文档解释。

## 5. 证据

**最终证据（审阅后）**：`logs/run3/`，提交 `9ccaf4bfbc5fb2d7003c9b91eec702837b964f33` 上的干净构建，`RUN VERDICT: PASS`：
`lake build --no-build Mathlib` 0；`lake build SingularityLab` 0（6 个模块重新编译，0 warning / 0 error）；审计 0（`SG-AUDIT PASS: 78 constants…`、`SG-AUDIT-LOCAL PASS`、18 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`）；autoImplicit 负对照 1（期望 1）；注释感知禁项扫描 0（7 文件 0 发现）；运行前后源码哈希一致（`sources_pre/post.sha256`）；olean 哈希 `oleans.sha256`；调用/HEAD/脚本哈希 `RUN_INFO.txt`。
完整类型附录 `notes/SG_01_TYPES.md` 由 `logs/run3/audit.log` 自动生成。

历史运行（审阅前，保留不改）：

- 构建/审计脚本：`scripts/sg01_verify.sh`（审阅后版本：期望退出码判定、拒绝复用运行目录、记录调用与 Git HEAD）。
- `logs/run1/`：**干净构建**（先删除本项目自身 `.lake/build`，依赖缓存不动）。`lake build SingularityLab` exit 0，0 warning / 0 error；审计 exit 0；`SG-AUDIT PASS: 78 constants checked (63 public listed)`；负对照 exit 1（预期失败）；禁项扫描 exit 0；源码运行前后哈希一致。
- `logs/run2/`：审计文件追加 `#print` 定义体后的重跑（`CLEAN=0`，构建为 up-to-date 检查，无模块重编）。
- 审计源：`audit/SingularityLabAudit.lean`。`#sg_audit` 遍历所有 `SingularityLab*` 模块的全部常量（含内部辅助常量）计算 `Lean.collectAxioms`，任何 `{propext, Classical.choice, Quot.sound}` 之外的公理（含 `sorryAx`）或 `axiom` 声明即 `throwError`；末条 `#sg_audit_local` 对审计文件自身声明作同样检查；另有 18 条 `#print axioms` 与 7 条定义体 `#print`。
- 禁项扫描：`scripts/lean_source_scan.py`（剔除注释/字符串后按记号检查），自检 `logs/SG01_scanner_selftest.log`。
- SG-00 原始证据：`logs/SG00_*`、`env/*`（见 `notes/SG_00_ENV.md`）。
- 类型附录生成器：`scripts/gen_types_appendix.py`。

## 6. 明确不宣称

- 未建立共轭点、焦点的几何定义；未建立捕获面到紧 horismos；未证明任何测地线不完备。
- `W` 过零 / `θ → -∞` 是标量事实；几何上至多解释为某 congruence 的焦散（桥待建），而单条测地线可以延拓穿过焦散。
- 未定义任何 `Incomplete` 谓词；未把有限参数段称为不完备。
- SG-01 不是 Hawking–Penrose 定理，也不是其任何几何推广；“严格扩大适用范围”仅指一维标量比较问题（§3 的 `new_and_not_old`）。
- 科学新意：未评估。预算型聚焦判据与既有文献（如 FG2011 Lemma 2.3、Borde 1987）的关系见 `notes/SOURCE_MAP.md`，本轮未作新颖性判定。

## 7. 集中只读审阅

一次新增范围的 Codex 只读审阅（`codex exec -s read-only`，全部材料内联，未附 cc 结论），审阅点为检查点 `64732c1`。
原始输出 `review/CODEX_SG01_REVIEW.md`；输入、brief 与逐条处置 `review/CODEX_SG01_REVIEW_RECORD.md`。

- **Blocking：None found**；主定理、经典极限、显式实例、θ/W 标量分析通过静态语义审阅。
- Should-fix 5 项、Note 3 项全部已处置（验证脚本退出码、审计文件自身/注释绕过、运行记录可追溯性、能力表负面结论措辞与证据、焦散措辞越级；SHA 缩写、Lake 版本措辞、负对照路径）。
- 审阅后的源码改动仅为文档注释与一处定理更名（`git diff 64732c1 9ccaf4b -- SingularityLab` 可核），证明体未改；随后重跑受影响检查，即 `logs/run3/` 全部通过。
- 审阅后补充的 SG-00 原始记录（Atlas 只读核对、启动包校验、全局 elan）未再送审。

## 8. 交付清单

- 源码：`SingularityLab.lean`、`SingularityLab/Env/AutoImplicitOff.lean`、`SingularityLab/Scalar/{BudgetFocusing,ClassicalLimit,Example,ThetaBridge}.lean`；导入闭包：仅 `Mathlib`（锁定版）与 `Lean`。
- 锁定配置：`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`；环境：`env/`、`notes/SG_00_ENV.md`。
- 审计：`audit/SingularityLabAudit.lean`、`audit/scan_fixtures/`；脚本：`scripts/`。
- 日志：`logs/`（`run1` 干净构建、`run2` 审计扩充、`run3` 审阅后最终；`SG00_*`；Codex 运行日志）。
- 审阅：`review/`；类型附录：`notes/SG_01_TYPES.md`；进度/交接：`notes/SG_PROGRESS.md`、`notes/SG_HANDOFF.md`；跨项目：`notes/CROSS_PROJECT_LOG.md`。
- diff：`review/SG01_DIFF_STAT.txt`、`review/SG01_SOURCE_DIFF.patch`（基线 `b3f0a0c` 至最终笔记提交）；清单：`SHA256SUMS`（全部受版本控制文件，清单自身除外）。
- Git：`b3f0a0c` 基线 → `64732c1` 数学块检查点 → `9ccaf4b` 审阅后修正 → 之后的笔记/清单提交（见 `git log`）。
