# SG-29 审查包

状态：正式运行 `sg29_run3` 已 PASS（steps + structure），core 与 outer 已交付并已回审阅（2026-11-09）：**SCOPED_MATH_ACCEPT；原合同 PENDING_FINITE_CLOSEOUT**。本文档为文档冻结点 N 的审查包，当前段为旧阶段唯一当前状态。

正式验证证据（`sg29_run3`，run_id `20261109T005532Z-4046444-sg29_run3`，V = `808b81b`）：

- `FINAL VERDICT: PASS (steps + structure)`；396 步全部符合预期；结构检查 `verdict: PASS`（elaboration 296 / command 396 / closure 296）。
- `SG-AUDIT PASS`：296 个项目模块、7613 个常量，公理闭包 ⊆ `{propext, Classical.choice, Quot.sound}`。
- `SG-DEP PASS`：SG-29 14 个模块 95 个常量；16 个核心常量不触光滑层；38 条正向调用。
- `SG-REG-INPUT PASS`：3 个一般目标、57 个假设 binder，无光滑层/正则性前提。
- `IDENTITY VERDICT: PASS`：相对 SG-28 交付 D `b673901` 的 281 个非根模块逐字节一致、5668 个公开名、5678 条 (名, 模块) 记录、根 import 仅追加。
- import 正控 `SG-IMPORT PASS`（93 个禁入模块全不在闭包）；SG-29 及历代 import 负控均在其唯一目标处失败。
- `lake build` 成功；闭包逐模块 elab `elab_logs_with_error_or_warning 0`（无 error/warning）。
- 已知披露（三次运行，全部原样保留）：`sg29_run1`（V=`096c104`）步骤 FAIL，唯一原因是两条 elab warning（`SG29CtlNonlin` 未用 simp 参数、`SG29CtlTwo` 未引用 `hl1`）；`sg29_run2`（V=`b93be89`）PASS，但打包阶段发现三处脚本缺陷（自检夹具头条名、合同 SHA、重放 BASE）与随包清单缺 `logs/sg28_run2/audit.log`，相应修正为 `ff66ffb`、`808b81b`；交付以 `sg29_run3` 为准，并同时随包保留 run1、run2 的目录、结构报告与 console。审计日志正文中两处 SG-28 post-C1 措辞为生成器文本残留（不影响判定），为保持已验证源字节一致未在 V 后改动。

- 起点 HEAD `e233885`；branch `singularity-lab`；无 remote。
- 本轮提交：`d84c7ff`（P0 C1）、`3ac85e1`（P0 证明）、`4162cde`（P0 Expected+closeout）、`e6bba03`（主 C1）、`79ac428`（重参工具）、`be38b6c`（§4）、`04de6c2`（§5–§6）、`56c86d4`（主根 + 控制规格）、`8f3b147`（§7.1 TL）、`0400baa`（§7.1 null）、`5a290c2`（§7.1 真 null 角点）、`f19603e`（§7.2/§7.3 + 规格修订）、`be058b2`（控制 Expected）、`621150a`（派生工具）、`0267ebb`（科学块/类型附录/摘要）、`1b3f8ec`（交接段 + 预 V 自动保存）、`9ce4f09`（开发日志）、`096c104`（V1，可执行位）、`b93be89`（V2，warning 清理）。
- 工具：`scripts/sg29_run_logged.sh`、`scripts/sg29_guard.py`；开发日志 `logs/sg29_dev/`（四件套 .log/.out/.err/.exit）。
- 真实失败保留：`p0_typecheck1`（oleans 缺失）、`p0_typecheck2`（namespace）、`p0_typecheck3`（合取/读数边界/join 展开）、`p0_axioms`（名字错误）、`p0expected_typecheck`（root olean 陈旧）、`ctlTwo_dev1..dev4`、`ctlSpec_rev3b`、`audit29_leanc`、`id_dryrun`、`sg29_run1`（两条 warning）；全部原文保留在 `logs/sg29_dev/` 与 `logs/sg29_run1/`。
- 科学层级：P0 已闭合（有限补验，非新科研）；唯一科学目标 + §7 五个控制在 Lean 中证毕并经正式运行 `sg29_run3` PASS 验证（`sg29_run2` 的 PASS 保留，但已被脚本修正后继替代，不作为交付源点）。

<!-- SG29-SCIENCE:BEGIN -->
### 状态

PARTIAL（准确范围）SCOPED_MATH_ACCEPT：SG-29 的唯一主要科学目标与全部 §7 控制在 Lean 中证毕（提交方自审），正式验证 `sg29_run3` PASS、core/outer 已交付并已回审阅；原合同 **PENDING_FINITE_CLOSEOUT**（五项有限缺项见"未闭"），流程不能登记完全合规。

### 唯一科学目标

任意有限维实际 `LorentzSpacetimeC2` 时空 `S`、任意开集 `C`、任意两段实际仿射向未来因果测地线段的拼接：若该拼接在 `C` 内一切同端点**有限分片 C¹** 曲线（有限 PW 比较类，逐片非零 future causal；不是分片 C²，也不是任意 Lipschitz-a.e. 类）中长度最大，则两段在 join 处的 preferred 速度正比例，且两段在显式分片正仿射重参后是同一实际测地线 `Γ` 的限制。Lean 点：`LorentzSpacetimeC2.mainRoot`（`SG29MainRoot`）由 §4 角点手术 `cornerSurgeryProps`、§5 正比例 `maxForcesProportionalProps`、§6 仿射拼接刚性 `geodesicSpliceRigidityProps` 组成。

### 一般结果

- §4 `cornerSurgeryProps`：`radialC` 对双端点与参数的联合连续 + `[0,1]` 紧性给出端点邻域 `W` 内同一 radial 全留任意开 `C`；正仿射重参接回 prefix/suffix；同区间、同外端点、严格更长的实际固有时。
- §5 `maxForcesProportionalProps`：把手术曲线送入 `LengthMaxIn` 量词，得 join 速度正比例 `k > 0`。
- §6 `geodesicSpliceRigidityProps`：`φ(s)=m+(s−m)/k` 使 `γ₁∘φ` 与 `γ₀` 在 `m` 处同位同速度，经 SG-19 最大域唯一性得同一实际最大测地线 `Γ`、`EqOn`、`T = m+k(b−m)`、图关系与真实长度等式。
- 工具 `SG29Reparam`：`gA_comp_affine`、`properTimeC2_comp_affine`、`CCPiece/TLPiece.comp_affine`、`comp_div`、`IsGeodesic/IsSpacetimeGeodesic.comp_affine'`（全部在实际 `C²` 层，不经冻结光滑 `ptInt`）。

### 控制

- §7.1 同向时间轴 `controlSHTLSplice`：`λe₀`/`2λe₀`，拼接长度 `3λ = ρ`，`C = R` 内长度最大由冻结径向上界内部证出，§5 给 `k = 2`，原拼接在 preferred chart 中 join 处非 `C¹`。
- §7.1 null `controlSHNullSplice`：`e₀ ↦ e₀+e₂`，拼接长度 `0 = ρ`，`k = 2`，公共测地线实际范数 `0` 且非 `TLPiece`。
- §7.1 真 null 角点 `controlSHNullCornerSurgery`：`x → λ(e₀+e₂) → 2λe₀` 送入 §4 手术，同区间、同外端点、同 `C` 内严格更长 ⇒ `LengthMaxIn` 被反驳。
- §7.2 非线性参数 `controlSHNonlinearParam`：`τ(t)=t+t²` 在 `[0,δ]` 内长度最大、join 处 `k = 1`（审阅注：`k=1` 由同一函数直接构造读出，**未实际消费 §5**，属有限缺项），而实测二阶时间导数 `2` 否定任何含 `[0,δ]` 的实际仿射测地域 ⇒ 正比例不蕴含逐参数仿射。
- §7.3 strict `C²` 双 chart `controlTwoChartStrict29`：同一物理 `Carrier` 两段在 `eMinus`/`ePlus` 两套 SG-27 数据上；join 处 preferred 为 `ePlus`，真实 preferred 速度为 `λe₀+2λ²e₁` 与 `2λe₀+4λ²e₁`（非裸 `λe₀`/`2λe₀`）；两侧 `ρ` 读回 `3λ`，实际拼接长度 `3λ`，两图 `C = R` 内长度最大，§5 给 `k = 2`，§6 给公共最大测地线 `Γ` 且 `properTimeC2 Γ 0 3 = 3λ`；模型 metric 在 `0` 非 `C³` 的事实保留，未以光滑替代。（审阅注：Rm/Rp 两域真实 max 都成立，但仅 Rm 调用新根，Rp 未独立消费强根，属有限缺项。）

（§4–§6 的 `splice` 块、`log` 向量与 `Gauss` 数据全部来自冻结 SG-27 `LocalComparisonAt`，本轮不改；本轮只新增 §5/§6 对它们的消费。）

P0 补验（SG-28 遗留缺口）由 `shNullRadialChainConsumption`（§6 径向链的实际消费）与 `shNullChainReadings`（同 log 读数）两条具名目标闭合，先于其证明提交。

### C1 链

主 C1 `e6bba03`（`SG29Spec` 六个透明目标）→ 重参工具 `79ac428` → §4 `be38b6c` → §5–§6 `04de6c2` → 主根与 §7 控制规格 `56c86d4` → §7.1 TL `8f3b147` → §7.1 null `0400baa` → §7.1 真 null 角点 `5a290c2` → §7.2/§7.3 与规格末项修订 `f19603e` → 控制 Expected 登记 `be058b2` → 派生工具 `621150a`。P0 C1 `d84c7ff` / 证明 `3ac85e1` / Expected+closeout `4162cde`。

### 未闭

P-03 OPEN（完整 C²HP 主干的**数学桥**缺口，非仅外部 Mathlib 复核）；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN（非空完整前提包严格性）。原合同有限缺项：Γ 实际单片 CCPiece 未导出；Γ 的 `LengthMaxIn` 未转移；θ 未给 Continuous/StrictMono 与同 k 速度比例；SH 非线性 §5 未实际消费；strictC² 双域 Rp 未独立消费强根。合同 SHA256 `f98a163e030f335ac18dc7e04dfe1d31c40c11cd7e80572456d4bf893c288134`（SG29_CONTRACT.md）。期待目标闭合数：`audit/SG29Expected.lean` 共 7 条。
<!-- SG29-SCIENCE:END -->
