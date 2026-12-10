# SG31 开发前核定（工程内工作副本）

阶段：SG-30 已封存（SG30_D `823bebe`，后继 `4ad6bde`）；SG31 与 P-07+ 同时启动（本任务合同已授权，不执行 SG30 阶段"不自行启动 SG31"的历史限制）。

- SG31 唯一目标：实际 C² 聚焦桥（M1–M4）。不宣称完整 C² HP。
- 透明 Props 先于证明登记：`SG31Spec`（13 目标 + 7 构造）、`SG31CtlSpec`（4 控制）、`P07PlusSpec`（9 目标），C1 提交 `e622c20`。
- 核心模块不得触平滑层（`LorentzSpacetime`/`LorentzMetric`）；控制只用既有 `SG23Spec.Spw`。
- P-07+ 独立轨道：不改 H/Old/New；无 witness 时状态必须写 `OPEN_WITH_CONTROLS`。
- 正式运行期间不改 HEAD/source/scripts/audit/Expected/notes、不 commit、不删锁、不覆盖旧 run。
