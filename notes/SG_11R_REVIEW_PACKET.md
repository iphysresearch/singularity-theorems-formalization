# SG-11R 复核包：SG-11 原合同三处缺口与光滑势接口的补齐

日期：2026-10-31。这是 **SG-11 的收尾（SG-11R），不是 SG-12**。基线 D=`645c47099fc1f00499a57807195f83313fa24ba6`
（SG-11 交付，有效 V=`9c4708d` / run `sg11_run6` 原样保留、不重跑）。验证源码点 V 与运行结论见本文 §5（验证后填写）。

本轮工具修正（`scripts/sg08r_integrity.py` 的审计源解析、`scripts/sg11r_verify.sh` 的重复 SRC 项）来自
第一次完整运行 `sg11r_run1` 的结构检查失败；该 run 原样保留为 FAIL 历史，修正后在新的 V 上用新 tag 重跑。

## 0. 对 SG-11 “全部已闭”措辞的更正

SG-11 交付的外层交接曾把 11B/11C/11D 列为“已闭”。按原合同（`SG11_MATH_CONTRACT`）实际仍缺三项：§2 第二路线的预算须由
NCC/半线/旧比较**导出**而非作为输入；§3 须给“系统 ⇒ 11B 结论”的包装；§4.1 须经 SG-10 物质点源路径得到**实际 scalarStress**
的真实共轭点。SG-11 的 `hawking_penrose_scalar_matter` 仍以带预算的物质触发为输入，**作为条件 helper 保持有效且不改**，
但它不等于原触发第二路线已闭。本轮补齐这三项与光滑势接口。SG-11 已实现的其余数学（dφ、应力、完整 EFE 与收缩、最小根、
Hess/box/KG、两正一负控制）不变。

## 1. 名称 → 合同对照

| 合同 | 公开名称（模块） | 输入强度 / 实际证明路径 |
|---|---|---|
| A1 转换 | `LorentzSpacetime.originalTrigger_implies_matterBudget`、`originalTriggerDual_implies_matterBudget`（ScalarMatterTrigger） | 只要 `0<κ`、完整 `ScalarEinsteinEquation`、原触发；**不输入** chronology/平均/genericity/complete。证明：`scalar_nullRicciConvergence hκ.le hefe` → `nullHalfLinePlateauAverage` → 曲面分支 `trappedSurfaceFiniteBudget_of_halfavg` 再经 `trappedSurfaceMatterBudget_iff` 反向；过去光锥分支在 `S.rev` 上用 `hhalf.rev` 与 `reconvergingFiniteBudget` 再经 `reconvergingMatterBudget_iff`；紧超曲面分支原样。`S.rev` 共用度规、T、κ、Λ，不改符号 |
| A1 根 | `hawking_penrose_scalar_via_matter`、`_dual`、`_witness`、`_dual_witness` | 前提与 SG-11 最小根相同（κ 改为严格正）；触发是**原** `HPTrappingCondition(_Dual)`。证明实际调用 SG-10 `hawking_penrose_matterBudget(_dual)`，两条物质平均由 `TimelikeMatterPlateauAverage_scalarStress` 与 `nullMatterPlateauAverage_scalarStress` 证明，触发由上面的转换供给。见证经 `exists_incomplete_end` 给最大 G、D 与有限不达到 LUB/GLB 端点 |
| A2 光滑势 | `SmoothPotential`（`toFun` + `ContDiff ℝ ⊤`）、`.differentiable`、`.differentiableAt`、`.hasDerivAt`（ScalarPotential） | 光滑字段**实际用于**导出可微性与 `HasDerivAt U (deriv U u) u` |
| A2 物理系统 | `LorentzSpacetime.SmoothEinsteinKGSystem`、`smoothEinsteinKGSystem_iff`（`Iff.rfl`）、`.scalarEinstein`、`.kleinGordon`、`.box_eq_deriv` | 透明等于旧 `EinsteinKGSystem φ U.toFun κ Λ`；不加 Ricci/NCC/平均/genericity/budget 字段 |
| A2 常势 | `smoothUZero`、`smoothUMinusOne`、`smoothUPlusOne` 及 `_toFun`、`_deriv`；`phiU_smoothSystem`、`phiZero_smoothSystem`、`phiZero_smoothUPlusOne_EFE_fails` | 三个常势真实 `contDiff_const`；两正控制给光滑系统；`U≡+1` 的光滑性不使 EFE 成立 |
| A2 系统 ⇒ HP | `hawking_penrose_scalarKG`、`_dual`、`_witness`、`_dual_witness`（ScalarKGHP）；κ>0 的 `hawking_penrose_scalarKG_via_matter` | 输入 `0≤κ`、光滑系统、chronology、标量类时平均、`CausalGeneric`、原触发；证明只投影系统的 EFE 半边后调用已接受最小根。**HP 论证不需要 KG 半边**；不声称 EFE 推出 KG |
| A3 预算 | `phiU_scalarStress_matterBudget`、`phiU_scalarStress_indexCost_eq`、`phiU_scalarStress_flux_gamN`（ScalarPointControls） | 类型含实际 `pw.scalarStress phiU UZero`；窗口成本等式由 `phiU_scalarEFE` 给出，再接 `has_pointBudget` |
| A3 共轭 | `phiU_scalarStress_conjugate`、`phiU_scalarStress_conjugate_scope` | **直接调用** SG-10 `exists_conjugate_of_matterPointBudget_along`，输入 `phiU_scalarEFE`、上面的预算、`nullFrame_pw`、`isJacobi_sin`、`sinJ_zero`、`covDA_sinJ_zero`、`det_sin_at`；`a=0`、`t₁=3π/4`、`b ≤ 3π/4+2R`。不复用无 T 的 `qTwo_matter_conjugate` |

## 2. 固定期待类型（A4）

`audit/SG11RExpected.lean` 用 19 条 `example <完整类型> := <定理应用>`：Lean 必须把定理类型与写出的完整类型合一，
因此弱化或增加前提、改变结论、缺参数都会编译失败（不是 `#check` 名字存在检查）。覆盖：A1 两个转换与四个根/见证、
A2 四个系统根/见证与物质路线版本、系统 iff、A3 预算与共轭（完整合同类型）、A4 光滑势的可微性与导数绑定。

## 3. 依赖与审计（`audit/SG11RAudit.lean`）

- 四个目标模块先断言存在且非空；全库 `#sg_audit`（标准三公理、私有/生成/自覆盖、省略号分类）。
- 转换定理不得到达 `IsChronological`、`TimelikePlateauAverage`、`ScalarTimelikePlateauAverage`、`CausalGeneric`、
  `IsCausallyComplete`、两条物质平均；必须到达 `scalar_nullRicciConvergence`、半线桥与预算 iff。
- 正对照落在实际证明路径：原触发根 → SG-10 物质根 + 转换；系统根 → `SmoothEinsteinKGSystem.scalarEinstein` + 旧最小根；
  R3 共轭 → 新标量预算 + `phiU_scalarEFE` + SG-10 点源引理；R4 → `ContDiff.differentiable` / `DifferentiableAt.hasDerivAt`。
- 结构：SG-11 最小根仍不达 KG/系统/box/Hess；标量平均、`dform`、`covector`、`scalarStressT` 仍不含 Ricci；
  审计还**记录**（不要求）系统根是否触及 KG 半边。
- SG11Audit 与 SG10…SG06 审计、旧导入控制、autoImplicit 与 generic 负控制作为回归由 `sg11r_verify.sh` 继续执行。
- 公开声明按**模块归属**计数（`sg11r_identity.py`），外前缀生成项 `ContinuousLinearMap.proj.eq_1` 单列，不漏审。

## 4. 证据边界（如实）

- 完整标量 EFE、光滑势、标量类时平均、chronology、genericity 与原触发都是显式假设，不是 Lean axiom。
- 不声称新 PDE 解、EFE 推出 KG、一般守恒/Bianchi、在 `dφ=0` 处除梯度；不声称 KG 解空间非空（两个已有真实系统控制足矣）。
- R3 是局部共轭点控制：γN 全 ℝ 最大、future null、¬CausalGeneric，不是不完备例，不作整个光锥触发或层 2b/3 断言。
- 层 2b/3、C²/C³、原光锥文字的完整等价、GG/Atlas 全局度规桥与文献新颖性：仍开放。
- 本轮是提交方自审；未经外部复核、独立内核复验或隔离重建（增量构建，未清缓存）。

## 5. 验证（已完成）

| 项 | 值 |
|---|---|
| 有效 V | `c4517c425c9cf1d722a8abcef1ac5f916a4167e6` |
| 有效 run | `sg11r_run4`（V4 `c4517c4`），`FINAL VERDICT: PASS (steps + structure)`；被取代的 `sg11r_run3`（V3 `e242ab0`）同样 PASS，其后打包时发现第 5 项工具缺陷 |
| 步数 | 155 步，0 个非预期 rc |
| 结构检查 | 126 闭包模块 / 126 唯一 elaboration / 155 命令行 / **0 失败** |
| 引理序列 | `audit` 37/37、`audit_sg07_regression` 73/73、`audit_sg06_regression` 90/90，请求与输出严格一一对应 |
| 审计 | `SG-AUDIT PASS: 126 modules, 3947 constants (3022 public)`；`SG-DEP PASS`（4 个 SG-11R 模块、59 常量）；`SG-DEP-PRIVATE PASS`；`SG-AUDIT-LOCAL PASS: 23` |
| 身份 | PASS：SG-11 公开名 2965 全部保留（含外前缀生成项 `ContinuousLinearMap.proj.eq_1`），0 类型改动、0 声明模块迁移、0 可见性违例；新增 53；root 只加 import |
| 时间 | 2026-11-01T11:14:43+08:00 → 11:46:23+08:00；源文件在运行期间未改动 |

**被取代的运行与四项工具缺陷（如实）**——数学源与审计源在 `9f24859..e242ab0` 零改动，全部日志原样随包：

1. `sg11r_run1`（V `9f24859`）：步骤全部 PASS，结构检查 FAIL。(i) `scripts/sg08r_integrity.py` 的审计源正则
   `audit/(SG\d+Audit\.lean)` 解析不到 `SG11RAudit.lean`，新审计的 `#print axioms` 请求序列因此未被核对；改为允许可选阶段 R
   后缀，对 `logs/` 下全部 25 个历史 run 逐个核验解析结果不变、控制名仍不解析。(ii) `scripts/sg11r_verify.sh` 的 SRC 重复列出
   `scripts/sg11_identity.py`，任何 run 都会记下重复源校验路径；已去重。
2. `sg11r_run2`（V `bd68c70`）：PASS。随后对 N1 跑身份检查得 FAIL：(iii) `scripts/sg11r_identity.py` 把本轮**新增**的
   `audit/SG11RExpected.lean` 列入“须与 BASE 逐字相同”名单，差异必然非空；改为只列 BASE 已存在的审计，另断言四个 SG-11R
   审计在 BASE 不存在、在目标存在，并加两个命名控制。(iv) 该工具被运行调用、其输出随包，却不在 SRC 中；已加入。
   失败报告与修正前的 review 记录：`logs/sg11r_dev/identity_pre_fix_fail.txt`、`logs/sg11r_dev/review_pre_fix/`。
3. **第五项缺陷（打包器，V4 `c4517c4`）**：`scripts/sg11r_package.py` 的 notes 打包清单逐文件列举且未更新，
   `notes/CROSS_PROJECT_PROTOCOL.md`、`notes/CONCEPT_INDEX.csv`、`notes/GAP_LEDGER.md` 只以自动保存快照出现在
   `history/autosave/` 下，不符合 `CROSS_PROJECT_NOTE.md` L0 对 notes 交付物的要求。三份路径已加入 PATHS 并在 /tmp fixture
   冒烟（正例 PASS；删掉 notes 文件时 N-vs-D 检查仍 fail-closed）。首份 core 与外层 ZIP 以 `superseded_v1_*` 保留，不是交付物。
