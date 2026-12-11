# SG32 主线报告（2026-11-11；`B₀ = χ` 初始光学数据识别桥）

<!-- SG32-VERDICT:BEGIN -->
**SG32 主线提交方结论：5/5 一般目标 + 根 + 5/5 控制闭合（机器 PASS）；独立语义复核 ACCEPT_WITH_MINOR_ISSUES（无 high；M1 措辞已处置）；待协调方验收。**
- 机器：正式运行 `sg32_run2`（V2 `080e384423cd23e31ac568e1314bbd5ac5161ee8`，Lean 源码 = V `0fed5092`）`FINAL VERDICT: PASS (steps + structure)`，28/28 步符合预期，结构检查 `failures` 空；含 **新根（含 SG32-P0 与 SG32 模块）的 `leanchecker --fresh SingularityLab` 全闭包重放 rc 0**（不是旧闭包 + 新模块的拼接）。
- 先前 `sg32_run1`（V `0fed5092`）28/28 步 PASS 但结构检查 FAIL（检查器对 `--fresh` 输出的错误期望）；原目录保留，未改写为 PASS（§5）。
- 数学：任意实际 C² 时空中局部类空余维 2 曲面沿类光法测地线（冻结 `maxGeo` 最大域）`B₀ = χ`、`χ` 对称、`θ(A(0),P(0)) = tr χ`、曲面 Jacobi 数据 = 实际法测地线族变分数据；经冻结 `surfaceDataFocalNull` 得“焦点于 `(0, d/(−θ)]` 或沿 ℓ 正向仿射不完备”。Minkowski 内向球焦点时刻被迫为 `1 = d/(−θ)`（锐性）。
- 状态不变：P-07+ = `OPEN_WITH_CONTROLS`；P-03 = OPEN；不称完成 C² HP；不称闭 trapped surface 整体结果。
<!-- SG32-VERDICT:END -->

## 1. 提交链（branch `singularity-lab`，无 remote）

| 点 | 提交 | 时间（+08） | 内容 |
|---|---|---|---|
| BASE | `0958696c09dcc6a4d887508b20f5a47bd9c657c0` | — | SG32-P0 N 记录（P0 证明 V `5a12bfe1`） |
| C1 | `1825724644619962c070aa80e5fcdc4e819247b1` | 14:20:18 | `SG32Spec.lean`（定义 + G1–G5 + 根 + 5 控制，**无证明**）、根 +1 import、`notes/SG32_CONTRACT.md`、Spec dev 日志 |
| V | `0fed50920e4946cabefc5d1df77c77df4cab0759` | 15:07:55 | `SG32Bridge.lean`、`SG32Ctl.lean`、根 +2 import、`audit/SG32Check.lean`、5 负控、`scripts/sg32_*`、dev 日志 |
| V2 | `080e384423cd23e31ac568e1314bbd5ac5161ee8` | 16:03 | 只改 `scripts/sg32_integrity.py`（`--fresh` 步期望空输出）；run1 证据、复核记录、notes；**Lean 源码与 V 相同** |
| N | 本记录提交 | — | run2 记录、本报告、HANDOFF/PROGRESS/CROSS_PROJECT_LOG 与回读 |

`AGENTS.md` 在本工程不存在，项目指令以 `CLAUDE.md` 为准（已读）。

## 2. 精确结果（全部在任意实际 `S : LorentzSpacetimeC2 E X`，`finrank E = d + 2`）

前提 `IsNullNormalSurfaceAt S σ ℓ u₀`：图 `c = chartAt E (σ u₀)` 中 `σ` 邻域留在 `c.source`、`c∘σ` 于 u₀ 为 C²、`ℓ` 于 u₀ 为 C¹、u₀ 处类空浸入、`ℓ` 在 u₀ **邻域**上类光且与曲面正交、`ℓ(u₀) ≠ 0`。`χ(v,w) = g(∂_vσ, ∇_wℓ)`，`∇_wℓ = Dℓ(w) + Γ(∂_wσ, ℓ)`，`θ = tr χ`（正交切基）。测地线 = 冻结 `maxGeo (σ u₀) (ℓ u₀) 0`，域 `D` = 其最大仿射域。

| 目标 | 定理（`SingularityLab/Geometry/SG32Bridge.lean`） | 内容 |
|---|---|---|
| G1 `WeingartenBridge` | `weingartenBridge` | `χ(v,w) = −II_ℓ(w,v)`，`II_ℓ` 与 `χ` 对称，`g(ℓ,∇_wℓ) = 0`（C² Hessian 对称 + 冻结 `compat`/`Γ_symm`） |
| G2 `AdaptedNullFrame` | `adaptedNullFrame` | 法测地线起于 p、初速 ℓ(u₀)、在 D 上最大且类光；正交切基存在；任一正交切基是 **整个 D** 上实际平行类光标架的 screen 初值，伙伴 `l(0)` 与曲面正交；曲面 Jacobi 场存在 |
| G3 `NullNormalVariation` | `nullNormalVariation` | D 内任一紧段 `[0,T]`、任一方向 w：从 `σ(u₀+sw)` 出发、图 c 初速 `ℓ(u₀+sw)` 的实际法测地线族（每条是其最大测地线的限制）的实际变分场是 Jacobi 场，`J(0) = ∂_wσ`、`D_tJ(0) = ∇_wℓ`；同初值 Jacobi 场在 `(L,R) ⊇ [0,T]` 上与之相等（冻结 SG-22 `compact_segment`） |
| G4 `B0EqChi` | `b0EqChi` | 适配标架下 `A(0) = 1`、**`P(0) = χ`**、`χᵀ = χ`、`θ(A(0),P(0)) = tr χ`、`J_a, D_tJ_a ⊥ γ′` 于整个 D、`D_tJ_a(0) = Σ_b χ_ba e_b(0) + ω_a γ′(0)` |
| G5 `TrappedNormalDichotomy` | `trappedNormalDichotomy` | `θ < 0` 且 `Ric(γ′,γ′) ≥ 0` 于 `D ∩ [0,∞)` ⇒ 存在适配标架使：要么 `t₁ ∈ (0, d/(−θ)]`、`[0,t₁] ⊆ D`、冻结 `IsNullFocalForData S γ D e χ 0 t₁` 成立且实际曲面 Jacobi 场有非零组合在 t₁ 落入 `ℝγ′`；要么 `∀ t ∈ D, t < d/(−θ)`。**直接调用冻结 `surfaceDataFocalNull`**（`B₀ = χ`、`α = 0`、`κ = −θ/d`、`t₂ = d/(−θ)`） |
| 根 | `sg32MainRoot` | G1 ∧ … ∧ G5 |

控制（`SingularityLab/Geometry/SG32Ctl.lean`，实际 C² Minkowski `Smink`，d = 2）：

| 控制 | 定理 | 内容 |
|---|---|---|
| Ctl-1 | `ctlSphereIn` | 内向单位球：前提成立、`χ = −1`、`θ = −2`、`D = ℝ`、`γ(t) = (t,0,0,1−t)`、`Ric = 0` |
| Ctl-2 | `ctlSphereSharp` | 曲面 Jacobi 场 `= (1−t)∂_aσ`；`t = 1` 全为零；`(0,1)` 内无焦点（界 `d/(−θ) = 1` **锐性**） |
| Ctl-3 | `ctlSphereConsumer` | G5 全部前提成立（非空真）；不完备分支为假；`(0, d/(−θ)]` 内焦点时刻**被迫为 1**；冻结焦点概念在 `t₁ = 1` 成立——经一般定理 `trappedNormalDichotomy` 得到（依赖边检查） |
| Ctl-4 | `ctlSphereOut` | 外向球反控：`χ = 1`、`θ = 2`、`t > 0` 无焦点；二择一结论为假（形式上平凡，见 §4 L4） |
| Ctl-5 | `ctlNonNormal` | 必要性：`ellP` 只在 u₀ 处类光法向，其余点态前提全成立，邻域前提失败且 `χ` 不对称（`χ₁₀ = 1 ≠ 0 = χ₀₁`） |

## 3. 机器验证（A 类）

唯一被采信的正式运行 **`sg32_run2`**：入口 `scripts/sg32_verify.sh sg32_run2 080e3844…`（setsid 脱离；启动前资源复查 load 2.3/96 核、内存 1.4 TB 可用、磁盘 982 GB，无竞争 lake/leanchecker 任务；重型步骤 clean build 与 `--fresh` 在运行内串行），经 `scripts/sg08r_harness.sh` 取项目锁（run id `20261111T080406Z-2100046-sg32_run2`），16:04:06→16:57:51 +08；console `logs/sg32_run2.console.log`（`verify_rc=0`）；`FINAL_VERDICT.txt` SHA256 `654568b5…ef8a`；结构报告 `logs/sg32_run2.integrity.json`（SHA256 `6ae3d79d…b38b`；28 行、0 failures、源码校验路径 342 个）。

- 项目侧：HEAD == V2 且已跟踪树干净（始末两次）；`c1_unchanged`：C1 是祖先、`SG32Spec.lean` blob C1 = V2、`SG32Bridge/Ctl.lean` 在 C1 不存在；`lean_scope`：BASE→V2 的 `.lean` 变更只有 SG32 新文件与根追加 3 行 import（0 删除）；源码绑定（SHA256 / V2 blob / 工作文件 blob 一致）；`lean_source_scan` 5 文件 0 发现；原始扫描（`skipKernelTC|ofReduceBool|debug.|sorry|…`）对 4 个生产文件为空。
- **隔离**：工程外新建 `/home/disk/lean-work/SingularityLab-SG32-isolated-sg32_run2/`（17 GB，保留）；`git clone --no-hardlinks` 于 V2、detach、去 remote、起始无 `.lake`；依赖缓存 `cp -a`（9 包 rev = manifest；披露：复用固定依赖缓存，Mathlib olean 不重建）；`lake build --no-build Mathlib` rc 0。
- **clean build**：`lake build SingularityLab` rc 0（16:04:43→16:15:41），`Built SingularityLab` 325 行、`Built Mathlib` 0、warning 0。
- **新进程 elaboration**：`SG32Spec/Bridge/Ctl.lean` 各 `lake env lean -DautoImplicit=false` rc 0、输出为空。
- **绑定检查**（新进程，`audit/SG32Check.lean`）：C1 目标全部 `example` 类型闭合（5 一般 + 根 + 5 控制 + 合取）；根 `Iff.rfl` 等于五目标合取；`normalGeo/normalDom = maxGeo/maxDom`、`chiForm` 展开为实际图度规/Γ/fderiv 的 `rfl` 检查；19 条依赖边全 true（G1→`compat`/`Γ_symm`；G2→`maxGeo_spec`/`exists_orthonormal_of_posDef`/`exists_null_frame`/`transport_nullFrame`/`exists_jacobiAlong`；G3→`compact_segment`/`maxGeo_spec`/`IsJacobiAlong.eqOn`；G4→`null_expand`/`IsJacobiAlong.perp`；G5→`surfaceDataFocalNull`/`tangent_jacobi`/`b0EqChi`；Ctl-3→`trappedNormalDichotomy`；Ctl-1/2/4→`maxGeo_spec`/`eqOn`）；声明表 169 条（Spec 53、Bridge 44、Ctl 72），全部公理 ⊆ {propext, Classical.choice, Quot.sound}，Spec 无用户 theorem、Bridge 无用户 def、Ctl 用户 def 恰为辅助 `rr`/`ellE`/`lineE`；12 条 `#print axioms` 请求与输出逐一对应且均为三公理。
- **新进程内核重放**：`lake env leanchecker` 对 `SG32Spec`、`SG32Bridge`、`SG32Ctl` 各 rc 0、输出为空。
- **新根 fresh 全闭包内核重放**：`lake env leanchecker --fresh SingularityLab`（隔离树，根含既有 319 模块 + SG32-P0 2 模块 + SG32 3 模块，Mathlib 一并从头重放）rc 0、输出为空，16:17:13→16:57:51（40m38s）。这直接补上 SG32-P0 报告所述“未对含 P0 的新根做 `--fresh`”的缺口；不再依赖“旧闭包 + 新模块”的组合论证。
- **olean 同一性**：既有 321 个非根模块 olean 与 `sg32p0_run1` 记录逐一相同（321/321），新增恰为 3 个 SG32 olean（`SG32Spec` `9d0da565…81c6`、`SG32Bridge` `128234ed…d0af3`、`SG32Ctl` `bd873609…7f18`）；根因新 import 改变；run1 与 run2 的 olean 表逐字节相同。
- **负控**（核对失败原因、排除基础设施失败，原始输出 `negout_*.txt` 保留）：`SG32NegWrongSign`（声称内向球 `θ = +2` → `unsolved goals ⊢ False`）；`SG32NegEarlyFocal`（声称 `J₀(1/2)` 分量为 0 → `unsolved goals ⊢ False`）；`SG32NegFalseDep`（真边报 true，假边“`b0EqChi` 用到焦点消费者”→ 抛错）；`SG32NegSorryAxiom`（`sorry` → 公理闸报 `[sorryAx]`）；`SG32NegKernel`（`debug.skipKernelTC` 注入 `False := True.intro`：`#print axioms` 显示无公理，`leanchecker` rc 1 `(kernel) declaration type mismatch`）。
- 收尾：隔离树 HEAD == V2 且 `git status` 为空；源码运行前后快照相同（`SOURCES UNCHANGED DURING RUN`）。

## 4. 独立语义复核（B 类，人工；不是机器结论）

记录 `review/sg32/SEMANTIC_REVIEW.md`：一次本地只读子代理（只给合同与源码），**ACCEPT_WITH_MINOR_ISSUES**（无 high；1 medium；7 low），以正式运行通过为条件；V2 后复查结论维持（Spec 自 C1 未变，L6 修正准确，其余代码未变）。处置摘要：

- **M1（措辞）**：Lean 未使用时间定向，ℓ 可过去定向。G5 第二分支准确表述为“**沿 ℓ 的正向仿射参数不完备**”（ℓ 未来定向时即未来不完备）；`θ < 0` 是**单侧（ℓ-）trapped 型**条件，不是双膨胀 trapped surface。C1 文档串与合同中“未来”字样按此读；未来定向推论本轮未做（登记未闭）。
- L1：G3 未再导出 `s ↦ F s t` 的联合 C¹ 与 `F s` 类光（冻结 `VariationProps` 有 C¹ 子句，本轮丢弃）——披露。
- L2：G3 与 G5 未打包为“焦点组合即方向 `Σ c_a u_a` 的变分场”的单一定理（需 G3 + w 线性）——披露。
- L3：合同称“只用 u₀ 处 jet”不准确：G3 还用 u₀ 附近沿直线的 C¹ 与邻近实际测地线——在此更正。
- L4：Ctl-4 的“二择一结论为假”在 `θ = 2` 时形式平凡；实质反控是“t > 0 无焦点”。
- L5：负控 WrongSign/EarlyFocal 只证明该证明尝试失败；陈述为假的反驳来自正控 Ctl-1/Ctl-2。
- L6：`audit/SG32Check.lean` 头注释原称检查了 `IsNullFocalForData`/`theta` 的定义绑定——V 前已更正（只 `rfl` 检查 maxGeo/maxDom/度规/Γ/fderiv 与根 `Iff.rfl`）。
- L7：G5 给“存在适配标架”而非“一切适配标架”；焦点数据只依赖 e(0)，无害。

## 5. 失败与开发证据（全部保留）

- `logs/sg32_dev/`：Bridge dev1–dev9（命名空间、`set` 与 `ring` 原子、`Tendsto` 形式、`ContDiffAt.comp` 合一、`field_simp` 需 `θ ≠ 0` 等逐次修正，dev9 rc 0、0 输出）；Ctl dev1–dev7（`toC2_Γ` 未导入改 `show`+`exact`、`HasFDerivAt.const_smul` 形式、一处 `<;>` linter warning，dev7 rc 0、0 输出）；Check dev1/dev2（dev2 = 改头注释后）；4 个负控 + 内核负控 dev 日志。
- **`sg32_run1` 结构 FAIL**（V `0fed5092`）：28/28 步按预期（含新根 `leanchecker --fresh` rc 0、39m46s），但派生结构检查器错误要求 `--fresh` 步输出 “replaying SingularityLab with --fresh”（该行实为 SG31-R runner 的 echo；leanchecker 成功时无输出）→ `FINAL VERDICT: FAIL (steps rc=0, structure rc=1)`。原目录 `logs/sg32_run1/`、`logs/sg32_run1.integrity.json`、console 保留不改；隔离目录 `/home/disk/lean-work/SingularityLab-SG32-isolated-sg32_run1/` 保留。V2 只修检查器；修正后检查器对 run1 的只读复查 `logs/sg32_run1.recheck_v2checker.integrity.json` 唯一失败为检查器自身文件校验和变化（预期），**不作为 PASS 依据**；正式结论以新 tag `sg32_run2` 为准。

## 6. 精确范围与未闭项

- 已证：任意实际 C² 时空中局部类空余维 2 曲面沿类光法测地线的 `B₀ = χ` 识别（G1–G4），以及经冻结 SG-31 焦点定理的“焦点于 `(0, d/(−θ)]` 或沿 ℓ 正向仿射不完备”二择一（G5），附 Minkowski 圆球锐性/反控/必要性控制。
- 未做（未闭）：ℓ 未来定向推论与“未来不完备”的时间定向表述；闭 trapped surface 作为紧嵌入子流形的整体结构（流形层嵌入子流形未形式化，桥只用局部参数化）；θ 与正交基选择无关性（数学上成立，未形式化）；G3 的联合 C¹ 再导出与 G3/G5 打包（L1/L2）；全局因果、极限曲线、三触发到实际不完备、完整 C² HP（**P-03 OPEN**）；P-07+ 保持 **OPEN_WITH_CONTROLS**。SG31-R 的 PARTIAL 与 S3 登记时序缺陷是历史结论，不回写。
- 本轮未打包、未上传、未 push。

## 7. 复现

- 正式运行（新 tag，HEAD 须为被验提交）：`scripts/sg32_verify.sh <新标签> <40hex>`（新建 `/home/disk/lean-work/SingularityLab-SG32-isolated-<新标签>/`，约 55 分钟，其中 `--fresh` 约 40 分钟、约 17 GB）。
- 单项：`lake env lean -DautoImplicit=false audit/SG32Check.lean`；`lake env leanchecker SingularityLab.Geometry.SG32Bridge`；`lake env leanchecker --fresh SingularityLab`；结构检查 `python3 -I scripts/sg32_integrity.py . logs/<tag> --report <新路径>`。
