# SG13 digest（任务目录六文件各全文读一次后的复用摘要；此后不回读原文）

时间口径 2026-11-01 Asia/Shanghai。任务目录 `/home/disk/lean-work/SingularityLab-SG12-Review-and-SG13-20261101/`。

## 一次性核对（不再重复）
- 分支 `singularity-lab`；HEAD `72425a46bab51a8ff98a87dade751fa678eec012`（SG-12 post-seal record），status clean。
- 基线 D=`32f5395`，SG12 V=`abccc37`，N=`249a20b`，run `sg12_run2`；`logs/sg12_run1` 为失败历史，保留。
- 工程内**无**任何既有 SG13 文件/分支后继（`grep -rIl SG13` 空）→ SG13 从零开始，无已完成子块可复用。
- Lean `leanprover/lean4:v4.33.1`；Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`（manifest 与 .lake 均未变）。

## 合同条款（SG13_CONTRACT.md §0–§8）
- §0 唯一目标：同一实际 S₂ 上 `H ∧ New ∧ ¬Old`。H=`IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`；Old=`RicciConvergence`；
  New=`TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`。冻结旧定义，禁止改量词/往 H 塞结论。主定理保持任意 S；FLRW 仅范围见证。
- §1 模型：`E4`，g=−e^{2τ}dτ²+e^{4τ}d𝐱²，timeField=−e₀，T=−e^τ<0，a(T)=T²；复用 `globalSpacetime`。预期 Γ⁰₀₀=1、Γ⁰ᵢᵢ=2e^{2τ}、
  Γⁱ₀ᵢ=2；Ric=diag(−6,10e^{2τ},…)、R=36e^{−2τ}。脚本核算非 Lean 证明。
- §2 p=0(T=−1)、v=−e₀：Ric(v,v)=−6<0 ⇒ ¬Old；非零 future null 给 Ric(v,v)=4(v⁰)²>0 ⇒ NCC ⇒ 半线平均。
- §3 chronology 由 T 沿 future timelike 分段 C¹ 严格增；genericity 用 `isGenericVec_iff` 横向潮汐型（timelike 与 null 两型，含空间速度为 0）。
- §4 Σ={τ=0,|𝐱|²=1}：非空紧无边 embedded spacelike 2-面 + 每点 SpacelikePatch + IsTrappedPatch（全量词：所有 future null normal、所有正交切向基）。
  负控：同 τ=0、radius=1/4 球外向膨胀 +4λ ⇒ 非 future trapped（真数学负命题）。
- §5 全 ℝ 无未来 timelike/null 仿射测地线（守恒量 ε、Pᵢ ⇒ T′²=ε+|P|²/T⁴）；独立证明，不得从 HP 根反推 ⇒ 标 VACUOUS_STRICTNESS。
  控制：G(s)=(log(−s),0,0,0) 于 s<0 为实际 future unit timelike 仿射测地线，D=Iio 0。
- §6 PASS 清单 = S₂ + chronology + 全称 genericity + 实际陷获单位球 + New + 实际 ¬Old + 空真诊断 + 小球负控 + SG06 一般根/最大域见证。
  缺任一 H ⇒ PARTIAL。全 PASS 也只称“固定全 ℝ 平均定义下含空真机制的完整包严格见证”。
- §7 冻结 130 旧数学模块、3164 公开名/曝光、旧 audit/control、CLAUDE、三锁；root 只加 imports。新文件追加；无 sorry/admit/新 axiom/unsafe/native_decide。
  先透明定义+完整期待类型 checkpoint，再证明；新 V 后一次独占完整增量验证，失败/改动用新 tag 并保留失败。
  流程 V→验证→N→source/docs 真实 patch 重放→review-only D→core→final handoff 字节回读→receipt→outer。
- §8 未闭：非空测试族严格性、C²、一般能量字典、精确文献包含关系；本轮不并行。

## SOURCE_MAP_SG13 模块锚点（实读后补真实名）
`Geometry/PlaneWaveMetric`(globalSpacetime)、`Minkowski`(E4/ev)、`Curvature`(riem/ricci/Rm)、`GeodesicCausal`+`CausalCurve`+`ChronStrong`、
`ClassicalFocusing`(isGenericVec_iff/CausalGeneric/RicciConvergence)、`SpacelikePatch`+`TrappedSurface`+`NullSurface`、`AverageConvergence`、
`NullHalfAverage`、`HalfLineHP`(SG06 根 + witness)、`PointConeTrigger`、`PlaneWaveAverage/Curvature/Controls`(controlP)、`audit/SG12*`、`scripts/sg12_*`。

## 已产出的路径与可信度
- 本机工程：源码在 `/home/disk/lean-work/Prove2Me-SingularityLab`，可写；`.lake` 独享，不共享。
- `AUTO_HANDOFF.md`/`DOWNLOAD_FIX_HANDOFF.md`：只描述流程（三份 notes 自动增量保存 + 原字节回读 + 快照比较 + 真实 time/HEAD/status/hash/bytes），
  以及上一轮 ZIP 曾不可读（3080022 bytes / caf3fd49…），须用新包名。二者无数学内容，可信度=流程说明。
- `REVIEW.md`/`HANDOFF.md`：SG12 验收结论（未独立内核复跑）；`SCIENCE_STATUS.md`：H∧New∧¬Old 仍 OPEN。
- `SOURCE_REVIEW.html`（8.4MB）、`source/`、`evidence/`、`reference/`、`tools/model_calculation.py`：外部审阅材料；设计用，非 Lean 证明。
