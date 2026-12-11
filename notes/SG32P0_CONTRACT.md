# SG32-P0 合同与 C1-P0 登记（2026-11-11，先于任何 P0 证明）

## 0. 范围（只做有界 P0 修补；不做 SG32 主线 trapped-surface 桥）

- 起点：HEAD `8acae19a49915030307544ce854389d554b4b00e`（SG31-R 独立验收记录提交，结论 PARTIAL）。
- 目的：关闭 SG31-R 报告（`notes/SG31R_REVIEW_REPORT.md` §7）语义发现中 P0 可机器修补的部分：
  - **S2(a)**：合同 `notes/SG31_CONTRACT.md` 第 16 行（§2.6）指定的消费者控制实例——`SG23Spec.Spw`（`q ≡ 2`）类光轴 `gamN` 在 `t₁ = 3π/4` 的实际数据 `θ = −2`——在 SG-31 中缺失且未披露；
  - **S2(b)**：M1/M2/M4/消费者前提没有机器证明的同时可满足见证（唯一 genericity 控制 `ctlNonGenericK` 是反向的）；
  - **S3**（只在新 notes 中更正，不改封存史）：见 §4。
- 不做：trapped surface `B₀` 识别桥、全局因果、三触发、完整 C² HP、P-07+ 推进；不开 SG32 主线或下一轮。
- 状态保持：P-07+ = `OPEN_WITH_CONTROLS`；P-03 = OPEN；不称完成 C² HP。

## 1. C1-P0 登记（本提交；任何 P0 证明之前）

文件 `SingularityLab/Geometry/SG32P0Spec.lean`（只 import `SG31CtlSpec`；独立 typecheck `logs/sg32p0_dev/p0spec_c1.20261111T051127Z.1938886.*` exit 0、0 输出；`lean_source_scan` 0 发现）。根文件 `SingularityLab.lean` 追加一行 `import SingularityLab.Geometry.SG32P0Spec`。

透明构造（不存结论）：`lPW = ∂_v`、`ePW = (∂_x, ∂_y)`（沿 `gamN` 常值）；`jPS j t = sin t • ePW j t`（点源 screen Jacobi 场 `sin t e_j`）；`wT = (1, −1/2, 0, 0)`、`eTPW = (wT, ∂_x, ∂_y)`（沿 `gamT` 常值）；前提/结论包 `M1Premises`/`M1Conclusion`、`M2Premises`/`M2Conclusion`、`M4Premises`/`M4Conclusion`、`ConsumerPremises`/`ConsumerFirstAlt`——逐 binder、同顺序复写冻结 SG-31 根 `C2ActualTimelikeFocusing`、`C2ActualNullFocusing`、`CompleteFocusNoMax`、`C2ActualFocusingConsumer` 在一个实例上的前提与结论（是否逐字吻合由绑定文件以“前提包 + 冻结根 ⇒ 结论包”的机器应用检查，见 §3）。

登记的 12 个控制目标（透明 `Prop`）：

| 编号 | 名称 | 内容 |
|---|---|---|
| P0-1 | `P0NullFrame` | `(gamN, lPW, ePW)` 是 `ℝ` 上实际平行 null 标架 |
| P0-2 | `P0PointSource` | `jPS` 为实际 C² Jacobi 场，`J(0)=0`，`D_tJ_j(0)=e_j(0)`，`A(t)=sin t•1`，`P(t)=cos t•1` |
| P0-3 | `P0ReconvergingAt` | 此显式标架下 `det A(3π/4) ≠ 0`、`θ(3π/4) = −2`；且 `C2ReconvergingAt Spw 2 gamN univ (3π/4) (−2)` |
| P0-4 | `P0ConsumerPremises` | 消费者全部前提于 `(d,G,D,t₁,θ₁) = (2, gamN, univ, 3π/4, −2)` 成立 |
| P0-5 | `P0ConsumerOutcome` | 未来不完备分支在 `D = univ` 上不成立；第一分支以消费者界 `t₁ + d/(−θ₁) = 3π/4 + 1` 成立：存在 `b ∈ (3π/4, 3π/4+1]` 共轭且超过 `b` 的段不是任一开集内长度最大者。**不声称 `b = π`** |
| P0-6 | `P0PiWitness` | 独立见证：`π ∈ (3π/4, 3π/4+1]`，`(0,π)` 实际共轭，`det A(π)=0`，`det A ≠ 0` 于 `(0,π)`，超过 `π` 的段不是开集内长度最大者 |
| P0-7 | `P0GenericNull` | 沿 `gamN` screen 潮汐矩阵 `= 1`，每个参数 `IsGenericAtC2` |
| P0-8 | `P0TimelikeFrame` | `(gamT, eTPW)` 是 `ℝ` 上实际平行类时正交标架 |
| P0-9 | `P0GenericTimelike` | 沿 `gamT` 潮汐矩阵 `= diag(0,1,1)`，每个参数 `IsGenericAtC2` |
| P0-10 | `P0JointPremises` | 同一实际时空 `Spw` 内：M1 前提于 `gamT`（d=3）、M2 前提于 `gamN`（d=2）、M4 前提于 `gamT` 与 `gamN`（d=2）、消费者前提于 `gamN` 同时成立（分开的测地线见证，见 P0-12(c)） |
| P0-11 | `P0RootsFire` | M1 结论于 `gamT`、M2 结论于 `gamN`、M4 结论于 `gamT` 与 `gamN` |
| P0-12 | `P0NegControls` | 负控：(a) 显式张量 `θ(π/4) = +2`；(b) `gamK` 满足 M2 除 genericity 外全部前提，且无一参数 generic；(c) 对任意实际 `S`，没有曲线同时满足 M1 与 M2 前提包 |

预定证明路线（由绑定文件机器检查，不由本文字保证）：P0-3/P0-7/P0-9 经显式标架与冻结 `genericTidalIff`；P0-5 直接应用冻结 `c2ActualFocusingConsumer`；P0-11 直接应用冻结 `c2ActualTimelikeFocusing`、`c2ActualNullFocusing`、`completeFocusNoMax`；P0-6 的“超过 π 不最大”经冻结 SG-30 `maximalCausalNoInteriorConjugate`。

人工核算（登记前）：`gamN` 轴上 `H = 0`，`g = −2 du dv + dx² + dy²`，`Γ = 0`，`R(U,∂_u)∂_u = U_x ∂_x + U_y ∂_y`；故 `A = sin t•1`、`P = cos t•1`、`θ = 2 cot t`、`θ(3π/4) = −2`、`θ(π/4) = 2`、`det A(3π/4) = 1/2`；`π/4 ≤ 1`；`gamT` 上 `R(a,vT)vT = a_x ∂_x + a_y ∂_y`，`K = diag(0,1,1)`；`tr K = 2 = Ric`。

## 2. 规则

- C1-P0 文件在本提交后不改；若需改，新文件 + 披露，不覆盖。
- `autoImplicit=false`；公理仅 `{propext, Classical.choice, Quot.sound}`；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控文件除外，且不进入库）。
- 控制只用既有模型 `Spw`；不改任何既有 Lean 文件（根文件只追加 import）；不改封存包与旧运行目录。
- 显式路径提交（`git add <路径>`，不用 `-A`）；不 push/上传/Proposal/依赖变更/破坏性清理/改其他工程。

## 3. 验证计划（P0 有界；复用已独立验证证据，不重复昂贵全量审计）

1. 证明提交后冻结 V（P0 代码点）。
2. 单次 P0 验证运行 `scripts/sg32p0_verify.sh <tag>`：经 `scripts/sg08r_harness.sh` 取项目锁、原子建 run 目录、逐步独占日志与 manifest；步骤含 HEAD==V/工作区干净、C1-P0 文件自 C1 提交未变、源码绑定（新文件 SHA256 与 Git blob）、禁用词扫描、**工程外隔离克隆**（`git clone --no-hardlinks` + 依赖缓存 `cp -a`，无项目 `.lake/build`）中 `lake build --no-build Mathlib` 与 clean `lake build SingularityLab`、新模块单文件 0 warning、绑定文件（12 项 `example` 类型逐字闭合、每个 P0 声明 `#print axioms`、依赖检查：P0-5/P0-11/P0-7/P0-9 证明项确实引用对应冻结根、前提包对冻结根的机器应用）、负控文件（预期失败）与 `skipKernelTC` 注入负控、新模块逐模块 `leanchecker` 新进程内核重放、既有模块 olean 与 SG31-R 记录逐一对比（复用其 `--fresh` 全闭包证据）、HEAD 运行始末不变。
3. 运行后只读结构检查（P0 派生检查器，报告写 run 目录之外），`FINAL_VERDICT.txt` 合成两者。
4. 一次独立只读语义复核（本地子代理，只给源码与合同，不给结论）。
5. 新 notes 记录结果、残余边界与 S3 更正；HANDOFF/PROGRESS/CROSS_PROJECT_LOG 更新并回读（原文 + SHA256）。

## 4. S3 更正（只在新 notes 中；封存史不改）

SG-31 科学块与 `SG31CtlSpec.lean` 文档串所称“17 项事前登记（13 通用 + 4 控制）”不准确。Git 可验证的事实：C1 提交 `e622c2015f85b0631ccc61b117e2b1a543d1aa39`（2026-11-10 18:15 +08）只含 13 个通用目标（`SG31Spec.lean`）；4 个控制 Prop（`SG31CtlSpec.lean`）与全部证明同一提交 `35d801a8` 首次进入历史，其 dev typecheck 日志时刻 18:57 +08 晚于 C1。正确表述：**13 个通用目标事前登记 + 4 个控制目标于 C1 之后登记**。封存的 SG-31 notes、科学块、core/outer 包与运行目录保持原文，不回写、不重打包；本更正不意味着时序已被修复。本轮 P0 的 12 个控制目标在本 C1-P0 提交中先于任何 P0 证明登记，其时序由本提交与后续证明提交的 Git 顺序证明。
