# SG31 摘要

## 目标（SG31，WIP：数学完成，正式验证未跑）

在实际 C² 几何中建立聚焦桥：同一 `S : LorentzSpacetimeC2 E X` 上的 Ricci / genericity / 初始收缩数据
⇒ 实际内部共轭点或屏幕焦点。不宣称完整 C² HP。

## 当前实际进度（2026-11-10 19:40 +08）

- 链 1（同一几何）：全部对象来自 `S` 的 `covDA`/`riemA`/`ricA`/frame/`jacobiMatA`，无自由曲率、无第二来源。
- 类时/类光：`SG31Generic`（完整代数 + `isGenericVecC2_iff` 双分支 + `tidalA` 桥）、`SG31Conj`（det=0 ⇒ 实际共轭；
  类光场 `D_tJ(a) ∉ ℝγ'(a)`；切向场不共轭）、`SG31Focus`（M1/M2：完整测地线 + 平均 Ricci + 单点 genericity ⇒ 共轭对）。
- 初始收缩：`SG31Budget`（预算聚焦两分支 + `A(t₀)=1, P(t₀)=B₀` 曲面/超曲面焦点）。
- 实际消费者：`SG31Consumer.（M3）` 最大仿射域上 point-source screen 数据 `θ(t₁)<0` + `Ric≥0` ⇒ 真实共轭点
  `b ≤ t₁ + d/(−θ₁)`、`[0,b] ⊆ D`、任何真包含段在任意开集内非长度最大；否则最大域有上界（真实不完备）。
- 组合：`SG31Main.sg31MainRoot`；`CompleteFocusNoMax`（M4，消费 SG-30，不逆推）。
- 控制：`SG31Ctl`（`Spw` 上 `gamT`/`gamN` 最大、`Ric=2`、共轭对 `(0,π)`；`∂_v` 方向不 generic）；`Spw` 上主根实例化。

## 边界

P-03 OPEN；全局因果/极限曲线、最大测地线实现、trapped surface 的 `B₀` 识别、三触发、完整 C² HP 未做。

## 审计补充与 `sg31_run1` 失败记录（2026-11-10 22:20 +08）

- `sg31_run1`（V `ad41971`）FAIL 保留：门禁要求的 `SG-DEP-PRIVATE PASS`/`SG-REG-INPUT PASS` 当时无审计产出；identity 因误提交 `.pyc` 失败。
- 新增 `#sg31_regularity_inputs`：13 个通用目标的全部 179 个前提 binder 逐条打印；**逐目标披露的合同豁免（10 处）**：`Exists`（HP genericity“某点 generic”与“某处速度非零”，M1/M2/M4 三目标）、`IsMaximalSpacetimeGeodesic`（consumer 的声明最大仿射域，M3）、`ContinuousOn α`（budget/surface 四目标的调用方 Ricci 下界权重剖面）。其余 binder 无平滑层、无 SG-22…SG-27 属性块、无场正则性前提。
- 新增 `#p07plus_regularity_inputs`：P-07+ 两通用目标不拼接 C²/SG-spec 层；模型族只在排除目标中出现并打印；`P07PlusWitness` 在全库无闭合声明（OPEN_WITH_CONTROLS 的机器检查）；package 为单一载体上的合取。
- `continuousOn_tidalA'` → `continuousOn_tidalA_diag`：全部 91 个 SG-31 声明现均有闭包打印。

## V2 运行与 V3（2026-11-11 03:00 +08）

- `sg31_run2`（V2）PASS；`p07plus_run1`（V2）结构 FAIL（`P07PlusAudit.lean` 不符冻结结构检查的审计源命名）。两者保留；V3 只改交付工具与 P-07+ 审计文件名（Lean 证明、C1、Expected 与 SG-31 审计未变）。

## SG31_N（2026-11-11 06:30 +08）

- 有效运行：`sg31_run3`（SG-31）、`p07plus_run2`（P-07+），同一 V4 `26494db`，均 PASS（steps + structure）。被替代/失败记录：`sg31_run1`（V，FAIL）、`sg31_run2`（V2，PASS 被替代）、`p07plus_run1`（V2，结构 FAIL）、V3（无运行）。
- 科学块定稿：见 `notes/SG_31_REVIEW_PACKET.md`、`notes/P07PLUS_REVIEW_PACKET.md`。

## 封存（2026-11-11 06:46 +08）

- V4 `26494db` / N2 `8fe4e9d` / D2 `99e5b58`；core `d0a1940a…`（114641956 B）；outer `5f761992…`（113430127 B）。
