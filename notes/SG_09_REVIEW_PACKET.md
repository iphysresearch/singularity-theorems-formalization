# SG-09 审阅包：点源有限预算与三分支 HP 统一

更新日期：2026-10-30（Asia/Shanghai）。基线：SG-08R 交付 `df124d210db1024f82228390d380dba67ebe9c3e`
（有效验证 `beeda175463af4cf7398354eaa8be915a49c583d`，run `sg08r_run2`）。本轮**新增**四个模块，旧 106 个数学模块的定义/声明类型/证明逐字未改（身份检查强制）。

## 1. 合同映射

| 合同节 | 实现位置 | 结果 |
|---|---|---|
| §0 五项首修 | `notes/SG_08R_REVIEW.md` §10、`scripts/sg09_outer.py`、`scripts/sg09_package.py` | 已闭，见 §6 |
| §1 09A 点源有限窗口共轭 | `Geometry/PointSourceBudgetAlong` | `conjugate_of_finiteWindow_null_along`、`exists_conjugate_of_pointBudget_along` |
| §2 09B 谓词与真实退出 | `Geometry/PointPlateauBudget` | `ReconvergingFiniteBudget`、`exit_of_reconverging_pointBudget`、两根与见证、比较 |
| §3 09C 统一根/对偶/比较 | `Geometry/FiniteBudgetHP` | `HPFiniteBudgetTrappingCondition(_Dual)`、`hawking_penrose_finiteBudget(_dual)(_witness)`、两个比较 |
| §4 09D 实际控制与负对照 | `Geometry/PointBudgetControls` | `exists_conjugate_qTwo`、`not_causalGeneric_qTwo`、`not_plateauFocusingBudget_zeroK` |
| §5 审计/验证/冻结 | `audit/SG09Audit.lean`、`scripts/sg09_*` | 全常量审计、SG-DEP 双层、身份、结构、互斥、重放 |

## 2. 09A：点源有限窗口共轭判据

`conjugate_of_finiteWindow_null_along`：设 `hF : IsNullFrameAlong γ l e I`、`hJ` 为 `I` 上 Jacobi 族、
`a ∈ I`、`a < t₁`、`R > 0`、`Icc t₁ (t₁+2R) ⊆ I`、`J_j(a) = 0`、`D J_j(a) = e_j(a)`、
`det A(t₁) ≠ 0` 且 `indexCost 2 (S.ricA γ) t₁ R < −θ(A t₁,P t₁)`，则存在 `b` 满足
`t₁ < b`、`b ≤ t₁+2R`、`S.IsConjugateAlong γ I a b`。

证明链（全部复用既有真实接口）：点源初值给出 `A(a)=0`、`P(a)=I`（`point_source_matricesA`）与
`a` 处的 Jacobi 正交性（`hF.perp_k`）；正交性传播到 `t₁`（`IsJacobiAlong.perp`）；`A/P` 的矩阵 ODE
来自 `null_matrix_data_along`，Wronskian 在开预连通域上守恒（`wronskian_const`）故 `t₁` 处为零；
SG-08 有限判据 `exists_det_zero_null_budget_along` 给出某个 `t₁ < b ≤ t₁+2R` 的 `det A(b)=0`；
原桥 `conjugate_of_det_zero_null_along` 把它变成 `(a,b)` 共轭。

**严格性说明**：`A(a)=0` 处从不求逆；不使用 `exists_det_zero_of_halfAvg`、
`conjugate_of_halfavg_null_along`、`exit_of_reconverging_*halfavg`，也不使用点态 NCC/TCC/Ricci
收敛；`a` 与窗口之间的域关系只来自 `hF.geod` 的域预连通性。审计 tier A 对此逐常量强制。

## 3. 09B：点源预算谓词与真实退出

`ReconvergingFiniteBudget p`（定义正文见 `notes/SG_09_TYPES.md`）：对每个真实未来非零 null 初始
`k`（`CCone p k` 且 `g(k,k)=0`）、每个沿 `geodAt p k` 的点源 null 标架与 Jacobi 族（`J 0 = 0`、
`covDA J 0 = f 0`）、每个满足 `0 < t₁`、`det A(t₁) ≠ 0`、`θ(t₁) < 0` 的 `t₁`，**若测地线在全 ℝ 上是
时空测地线**，则 `PlateauFocusingBudget 2 (ricA G) t₁ θ(t₁)`。谓词只含实际曲率积分与点源初值数据，
不含焦点/共轭/Chron/IFut/不完备字段。

- `nullHalfLinePlateauAverage.reconvergingFiniteBudget`：**比较**，由 SG-06 半线条件与 `θ<0` 经
  `plateauFocusingBudget_of_halfAvg` 得到。新根不使用它（tier B 单列）。
- `exit_of_reconverging_pointBudget`：完整性 + 原 `IsReconvergingDir p k` + 预算 ⟹
  `∃ t ≥ 0, G t ∈ IFut {p}`。已共轭分支原样复用（不消费预算）；负膨胀分支由预算取窗口、09A 给
  `(0,b)` 共轭、`chron_of_conjugate_null` 在 `b+1` 退出。
- 紧性链：`isCompact_EFut_point_of_exit` → `isCompact_EFut_point_budget` → `isFutureTrapped_point_budget`。
- 两根：`incomplete_of_futureReconvergingCone_budget`、`incomplete_of_pastReconvergingCone_budget`
  （过去版经 `S.rev`，预算写 `S.rev.ReconvergingFiniteBudget`）与两个见证。

不增加全局双曲/Cauchy 前提，不假设退出时间连续或统一有界。

## 4. 09C：统一主根、对偶与旧条件比较

`HPFiniteBudgetTrappingCondition` 三选一：闭陷获曲面 **且** `TrappedSurfaceFiniteBudget`；
过去重汇聚光锥 **且** `S.rev.ReconvergingFiniteBudget`；紧类空超曲面（**不附加预算版本**）。

主根 `hawking_penrose_finiteBudget`：
`IsChronological + TimelikePlateauAverage + NullPlateauAverage + CausalGeneric + HPFiniteBudgetTrappingCondition ⟹ ¬IsCausallyComplete`。
第三分支直接复用 `incomplete_of_compactHypersurface_fullavg`；第一分支用 SG-08 的
`incomplete_of_trappedSurface_budget`；第二分支用 09B 的 `incomplete_of_pastReconvergingCone_budget`。

对偶 `HPFiniteBudgetTrappingConditionDual` 保持原两选一结构（闭过去陷获曲面 + `S.rev` 曲面预算；
未来重汇聚光锥 + 本时空点源预算），根与见证同上。

两者都给出 `exists_incomplete_end` 的精确见证：实际最大 `G,D`、`D` 上逐步 future causal、
有限 `T` 为不达到的 `IsLUB` **或** `IsGLB`，不承诺是哪一端。

**比较**：`hpTrappingCondition_of_halfavg : NullHalfLinePlateauAverage → HPTrappingCondition →
HPFiniteBudgetTrappingCondition`（第一分支用 SG-08 的曲面预算比较，第二分支用 09B 的比较，第三分支不变），
对偶同理；由此 `hawking_penrose_halfline_via_finiteBudget` / `_dual_via_finiteBudget` 重导 SG-06 根，
**旧证明体冻结不改**。

**如实说明**：新触发是几何与曲率预算的**联合**条件，**不**与旧 `HPTrappingCondition` 字面相同，
也不能描述为“只删掉 null 半线而完全不加别的条件”。SG-08 常负矩阵控制不满足全线平均，**不**用于关闭层 2b/3。

## 5. 09D：实际 `q ≡ 2` 点源控制与 `K = 0` 负对照

在已实现的 `PlaneWave` 族取 `qTwo ≡ 2`，`pw = spacetime qTwo contDiff_qTwo`，无新度规/曲率字段。
沿 `γN(s) = (s,0,0,0)` 取常值 `k = ∂_u`、`l = ∂_v`、`e₀ = ∂_x`、`e₁ = ∂_y`：

- `nullFrame_pw`：轴线上 `Γ = 0`（`Γ_axis`），常值场平行，故构成全 ℝ 平行 null 标架。
- `isJacobi_sin`：`J_j(s) = sin s • e_j` 满足真实的 Jacobi 方程——`D_t²J = −sin s • e_j` 由
  `covDA_sinJ`/`covDA_cosJ` 算得，`R(J,γ')γ' = sin s • e_j` 由**实际** `riem_eq` 与 `q ≡ 2` 算得。
- `jacobiMatA_sin`/`jacobiMatP_sin`：`A(t) = sin t • I`、`P(t) = cos t • I`，且 `J_j(0)=0`、
  `D J_j(0)=e_j`（真正的点源初值）。
- `theta_sin`：`θ(t) = 2 cos t / sin t`。`t₁ = 3π/4` 处 `sin t₁ > 0 > cos t₁`（用
  `sin_pos_of_pos_of_lt_pi` 与 `cos_neg_of_pi_div_two_lt_of_lt`），故 `det A(t₁) ≠ 0`、`θ(t₁) < 0`。
- `indexCost_ricA_gamN_le`：`J₂(Ric,t₁,R) ≤ 2E(0,1)/R − 2R`（精确能量标度 + `Q⁺₂ ≥ 2R`）；
  `R = cR = E(0,1)+3` 时 `< 0 < −θ(t₁)`（`indexCost_lt_neg_theta`、`has_pointBudget`）。
- `exists_conjugate_qTwo`：调用 09A 得到真实共轭点 `0 < b`、`b ≤ t₁ + 2cR`。
- `not_causalGeneric_qTwo`、`gamN_remains_null`：该时空**非**因果 generic，`γN` 仍全 ℝ 最大未来 null。
  故这不证明整个时空因果完备，也不宣称整个未来光锥重汇聚（平行方向不能漏）；该例**不**关闭层 2b/3。

负对照 `PointBudgetZero`：`zeroK ≡ 0`、`linA t = t • I`、`constP ≡ I`，真实满足
`A' = P`（`hasMDerivAt_linA`）、`P' = −K A`（`hasMDerivAt_constP`）、`A(0)=0`、`P(0)=I`；
对 `a > 0` 有 `det A(a) = a² ≠ 0`、`θ(a) = 2/a > 0`，且 `¬PlateauFocusingBudget 2 (fun _=>0) a (2/a)`
（成本 `2E ≥ 0` 对负右端）。这是 Lean 结论，不是编译失败。

## 6. 五项 SG-08R 首修（不重跑旧数学）

见 `notes/SG_08R_REVIEW.md` §10 与 receipt 的 `record_basis`：

1. **辅助 manifest 哈希取原始字节**：`sg09_outer.py` 对 core 内 `SHA256SUMS` 的实际字节取 SHA（旧包记的是去末尾换行的文本 digest）。
2. **FINAL_HANDOFF 不自嵌 hash**：正文只写 core hash 与 receipt 文件名；handoff 定稿后由 receipt 记录其真实 SHA256 与字节数。
3. **run1 文案历史化**：`notes/SG_08R_REVIEW.md` §9 现记为 run1=历史、run2=`beeda175`=当前有效。
4. **执行所需脚本全部随包**：`sg09_package.py` 有显式 `REQUIRED` 清单（含 `scripts/sg08_identity.py`），缺一即拒绝打包。
5. **记录截点**：派生记录显式写父提交与生成时刻，不追求自引用不动点；残差见 `review/SG09_DIFF_STAT.txt`。

## 7. 审计、身份与证据边界

- `audit/SG09Audit.lean`：全库常量审计（110 模块、3385 常量，仅 `{propext, Classical.choice, Quot.sound}`）；
  `SG-DEP` tier A 86 个常量避开 31 个禁用常量（点态 NCC/TCC/Ricci 收敛、点态⇒平均捷径、null 半线条件及其
  聚焦/退出/HP 后代、以及 09B 的比较引理本身），tier B 5 个比较常量避开 10 个点态/捷径常量；24 条正对照覆盖
  09A→SG-08 判据与原共轭桥、09B 退出→09A 与原变分退出、09C 根→新点源根与原 compact fullavg 根、
  `q≡2` 控制→实际 `Γ`/`riem_eq`/`riem_sinJ`/09A、`K=0` 控制→真实指标成本；私有常量正对照保留。
- 身份：以干净 `sg08r_run2` 审计为基线，2505 个旧公开名类型逐一不变、0 缺失、单模块可见性 0 违例；
  新增 85 个公开常量。
- **有效验证**：`logs/sg09_run3/`（V=`72076f3`），`FINAL VERDICT: PASS (steps + structure)`；129 条命令行、
  110 个唯一 elab（0 条带诊断）、110 个闭包模块、145 个源快照路径；结构检查 0 失败。审计数字同上，
  SG-08/SG-07/SG-06 审计回归与全部正负控制按预期。
- 差分：BASE=`df124d2`→V 源码补丁 14 路径，重放 `RESULT: IDENTICAL (182 files, 0 differing paths)`；V→D 0 违规。
- 历史 PASS：`logs/sg09_run2`（V=`8f9bdb3`）同样 PASS，但 V 因打包器 `PATHS` 修复而移动，仅作历史。
- 历史失败：`logs/sg09_run1`（V=`d0439fbe`）FAIL——`riem_sinJ` 的死 `ring` 与含撇号常量名
  `jacobiMatA'_sin` 使 axiom 请求/输出配对为 40:39；已改名 `jacobiMatP_sin` 并删死 tactic，用新 tag `sg09_run2` 重跑。
  该目录原文保留，不标 PASS。
- 证据边界：本轮为提交方自审；**未经外部静态复核，未经独立内核复验或隔离重建**（增量构建，未清缓存）。
  审阅端若重现，需在锁定工具链与 Mathlib 缓存下运行 `scripts/sg09_verify.sh <新标签>`。

## 8. 记录截点（不追求自引用不动点）

`review/SG09_GIT_LOG.txt`、`review/SG09_DIFF_STAT.txt`、`review/SG09_DIFF_REPLAY_CHECK.txt` 是在交付 D 的
**父提交**上生成的记录，随 D 封存。把记录提交进 D 会改变 D 本身，因此它们不可能与“最终 D 的重新生成结果”
逐字相等：`GIT_LOG` 缺少恰好一行（D 自身），`DIFF_STAT` 中 V→D 段里三个记录文件的行是父提交时的大小（路径集合不变），
`DIFF_REPLAY_CHECK` 只有运行时刻不同。两份**实质补丁**（源 `review/SG09_SOURCE_DIFF.patch`、文档
`review/SG09_DOCS_DIFF.patch`）在 D 上逐字复算成立，不受此影响。

## 9. 未闭事项（如实登记）

- 层 2b（一般实际时空同时满足平均条件与 genericity）与完整奇异性前提包层 3：**仍开放**，本轮不尝试；
  `q≡2` 控制非 generic，不能充当关闭它们的例子。
- C² 光滑性、Einstein/物质桥、原光锥文字等价：仍开放。
- 点源预算不是最弱条件；新触发与旧 `HPTrappingCondition` **不**字面相同。
- 更宽半线下界、Tipler/Chicone–Ehrlich/FG2011/FK2020 桥、完整文献比较：沿用旧清单。

## 10. SG-09R（2026-10-31）：文档 patch 与差分记录修复

本轮不动数学、审计、工具脚本与工具链锁。复核指出的两类缺陷均由**派生记录**产生，不是文档正文：

1. `review/SG09_DOCS_DIFF.patch` 原是 `BASE -> V`（V=`72076f3`）的产物，后像停在 run2 文案，
   与交付文档在四个文件上不符（`SG_09_TYPES.md`、`SG_09_REVIEW_PACKET.md`、`SG_HANDOFF.md`、`SG_PROGRESS.md`）。
2. `review/SG09_DIFF_STAT.txt` 相应把文档目标写成 V 而非交付 head。

根因：`scripts/sg09_review_diffs.sh` 以 `<V> <V>` 调用，第二个参数（文档目标）被误传为 V。
修复：文档冻结为 N 后以 `<V> <N>` 重新生成，并把文档 patch 对 N 真实重放；明细见 `notes/SG_09R_REVIEW.md`。
本节之前的 §1–§9 为 SG-09 交付时的正文，未改动。
