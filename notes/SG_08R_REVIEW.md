# SG-08R 审阅记录：冻结数学，修复验证来源与交付闭合

更新日期：2026-10-30（Asia/Shanghai）。状态：**SG-08R 修复实施中**（验证完成后按实际结论更新为“已完成验证、待外部复核”）。
输入：SG-08 交付 `162e6db`、验证源码点 `c4dde2f`、ZIP `54d01a3f…`；外部复核结论“数学源码静态检查无阻断，验证/交付收口待修”。
本轮**不新增 Lean 数学**，不开始 SG-09。

## 1. 外部复核指出的三项（R1/R2/R3）与本轮处置

| 复核项 | 实际现象 | 本轮处置 |
|---|---|---|
| R1 单次验证来源不成立 | `logs/sg08_run1/EXIT_CODES.txt` 250 行、235 条命令、122 个名字、113 个名字各两次；205 条 elab；主审计两个 `SG-AUDIT PASS`/两个 `SG-DEP PASS`、107 个 module header；65 条 `#print axioms` 请求对应 130 条输出 | 查清根因（§2），建立项目级互斥与独占步骤日志（§3），用**新** tag 跑一次干净增量验证；旧目录原文保留 |
| R2 补丁与交付不符 | 源 patch 13 路径中 `sg08_package.py`、`sg08_review_diffs.sh` 在 V 之后仍改动；文档 patch 5 路径缺 §8 与交接更新 | V 前冻结全部工具脚本；BASE→V 源码 patch；BASE→D 文档 patch；V→D 逐路径分类；补丁对 BASE 归档重放（§5） |
| R3 交接与文字 | HANDOFF 首行“实施中”、留旧待办；`SurfaceBudgetHP` 两处注释称 timeField 不变；层 2b 措辞；exp(−t) 控制被称平直时空 | 交接整体收束并回读；两处注释改为“metric/Ricci 不变、timeField 取负、锥翻转”；层 2b 措辞按一般时空；exp(−t) 控制改称无退化控制（§6） |

## 2. R1 根因（本项目范围，未影响其他工程）

`scripts/sg08_verify.sh`（SG-08 版本）没有项目级互斥，且用 `mkdir -p "$L"` 创建 run 目录。SG-08 期间该脚本被启动两次
（先 `nohup`、后 `setsid` 重启），两次进程同时进入同一 `logs/sg08_run1`，对同名文件各自以 `>` 截断后追加：
每步日志出现两套 argv/开始/退出尾，`EXIT_CODES.txt` 被两遍追加，审计日志出现两段总结与两套 `#print axioms` 输出。
这与字节层面观察到的“113 个命令名各出现两次、130 条 axioms 输出”一致。

- 该诊断只依据本项目的脚本、日志字节与进程行为；**未**推断人为造假，也不影响数学结论（数学条目、公理集合与类型在两次写入中一致）。
- 当前无本项目验证进程残留（`ps` 无 `lean`/`lake`/`sg08*` 写者）。
- `logs/sg08_run1/` 与旧 ZIP 按合同**原样保留**，不作删重、筛行或补 PASS；其结构拒收报告记录在
  `review/SG08R_OLD_RUN_INTEGRITY.json`（独立检查器报 39 项，与复核的 34 项同类且更细）。

## 3. R-A：项目级互斥、独占 run 目录、独占步骤日志

- `scripts/sg08r_harness.sh`：`flock`（`.lake/sg08r_verify.lock`，**跨 run tag**）在整个 run 期间持有；
  锁被占时退出码 3 并在 stderr 打印持有者 pid/run id/tag；run 目录用 `mkdir`（非 `-p`）原子独占，已存在返回 4。
- 每步唯一名称（重复即拒绝并置 FAIL）、日志用 `noclobber` 独占创建（已存在即拒绝，不覆盖）：
  修正前的初版在“日志已存在”情形下仍会追加，已改为先独占创建再写表头，并由控制实测覆盖。
- `STEP_MANIFEST.tsv` 每步一行八字段（序号、名称、argv、run id、wrapper PID、步骤 PID、真实 rc、起止时间）；
  `EXIT_CODES.txt` 只写命令行结论；注记与覆盖差异写 `ANNOTATIONS.txt`。
- 非 Lean 控制 `scripts/sg08r_lock_controls.sh`（临时目录、fifo 确定性交接、无长时间 sleep、不占用工程锁）13 项全部按预期，
  结果在 `review/SG08R_LOCK_CONTROLS.txt`：同 tag 拒绝 4、跨 tag 持锁拒绝 3 且点名持有者、持有者退出后锁释放、
  重复步骤名拒绝且不写额外行、既有日志拒绝覆盖且保持 1 行、每步恰一行 EXIT 与一行 manifest、八字段、PID 与 run id 齐全、预期失败如实记为 OK。

## 4. R-B：结构检查与一次干净验证

- `scripts/sg08r_integrity.py`（基于复核包 `evidence/run_integrity_check.py`，保留“失败即拒绝”）新增：
  `STEP_MANIFEST` 与 `RUN_INFO` 的 run id / wrapper PID 绑定、manifest rc 与 EXIT 表逐项一致、manifest 序号 1..n 与顺序、
  `EXIT_CODES.txt` 不得含非命令行行、审计深度按步骤区分（主审计 5 个总结标记，回归 4 个）。
  历史三项检查（重复命令行、重复审计尾、`#print axioms` 请求序列与输出序列逐项相等、闭包与源码集合相等、
  elab 行/日志/摘要三者与闭包一一对应、源 pre/post 相同且与工程字节一致）保持。
- 报告写到 run 目录**之外**（`logs/<tag>.integrity.json`），对已结束的 run 只读；`FINAL_VERDICT.txt` 合成步骤与结构结论；
  打包器要求两者均 PASS。
- 对旧 `sg08_run1` 实测：**FAIL，39 项**（保留为 `review/SG08R_OLD_RUN_INTEGRITY.json`），证明检查器未被放宽。

## 5. R-C：真实可重放交付

- 全部工具脚本在 V 前冻结并提交；V 之后只增加日志、类型附录、文档与审阅记录。
- `scripts/sg08r_review_diffs.sh <V> <D>`：BASE→V 源码 patch、BASE→D 文档 patch、V→D 逐路径分类（非 `logs/notes/review/history`
  路径即 `NON_DOC_PATH_VIOLATION`，且单独列出 V→D 之间代码/脚本/配置路径差异 `VIOLATION`）、补丁对 BASE 归档的重放检查
  （“不同路径为空”、比较文件数、以及随包路径清单 `review/SG08R_REPLAY_PATHS.txt` 供打包器核对）。
- 打包器 `scripts/sg08r_package.py` 强制 `git diff V D -- <code paths>` 为空，否则拒绝封存。

## 6. R-D：交接与文字

- HANDOFF/PROGRESS/CROSS_PROJECT_LOG 顶部改为“SG-08R 验证/交付修复”，旧 SG-08 待办移入历史；首行、最新段与交付 README 一致；
  自动回读并记录文件 SHA256。
- `SurfaceBudgetHP` 两处注释（总注释与 `NullPlateauAverage.rev`）改为：反演中 metric 与 `Ric` 不变、timeField **取负**、
  未来锥翻转、未来方向对到过去方向；证明体未改，该文件被身份脚本分类为 `documentation only (code identical)`。
- 层 2b 的表述改为“一般实际时空同时满足平均条件与 genericity”，不再指 SG-07 同一平面波族加 genericity（该族已证非 generic）。
- `flatA`/`flatP` 控制是同一常数 `K = −I₂` 上的无退化控制，不称实际平直时空；Lean 名称保留兼容。

## 7. 未闭（如实登记）

- 层 2b 与完整奇异性前提包层 3 的实际时空严格性；点源光锥与紧类空超曲面分支的预算版本；C²、物质桥、文献精确蕴含。
- 本包为提交方自审：未经外部静态复核，未经独立内核复验或隔离重建（增量构建，未清缓存，未重建 Mathlib）。

## 8. 审阅记录的三个文件：自引用与已量化残差（如实登记）

`review/SG08R_DIFF_STAT.txt` 含 `git log` 与 `git diff V D` 的路径清单，`review/SG08R_GIT_LOG.txt` 就是
`git log BASE..HEAD`，而 `review/SG08R_DIFF_REPLAY_CHECK.txt` 含运行时刻。把这三份记录提交进 D 会改变 D 本身，
因此它们**不可能**达到“记录内容 == 最终 D 的重新生成结果”的不动点：每提交一次，`GIT_LOG` 就少最后一行。
本轮实测迭代三次后仍各有 3 个文件差异，这不是脚本错误，而是自引用。

冻结约束使“改成不记录自身”不可行：生成脚本在 V（`9556988`）前冻结，D 与 V 的代码/脚本/配置路径必须逐字相同
（`git diff 9556988 D -- <code paths>` 为空，打包器强制检查；本轮曾误在 V 后改过一次
`sg08r_review_diffs.sh`，已还原并留提交记录）。

实际处置：记录在 D 的父提交上生成，随 D 一起封存；残差**精确且可复算**：

- `review/SG08R_GIT_LOG.txt`：缺少**恰好一行**，即最终 D 自身的提交行。
- `review/SG08R_DIFF_STAT.txt`：`V -> D` 段中三个记录文件的行是它们在**父提交**时的大小；路径集合不变。
- `review/SG08R_DIFF_REPLAY_CHECK.txt`：只有运行时刻不同，结论行 `RESULT: IDENTICAL` 不变。

与之相对，两份**实质补丁**在 D 上逐字成立、可只读复核（不受上述自引用影响，因为 V-D 之间没有代码/脚本/配置/notes/history 改动）：

```
git diff --binary 956955478ff6c3e0f3923b139eeb98eea2e9c095 <D> -- \
  lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean SingularityLab audit scripts CLAUDE.md \
  | sha256sum   # == sha256 of review/SG08R_SOURCE_DIFF.patch
git diff --binary 956955478ff6c3e0f3923b139eeb98eea2e9c095 <D> -- notes history \
  | sha256sum   # == sha256 of review/SG08R_DOCS_DIFF.patch
```

这两条在本轮封存前实测相等（见 §9 的数值）。

## 9. 验证与证据（本轮实测数值，全部取自新日志）

| 项目 | 实际结果 |
|---|---|
| 冻结工具点 V（**当前有效**） | `beeda175463af4cf7398354eaa8be915a49c583d`（`logs/sg08r_run2/RUN_INFO.txt` 的 `git_head`） |
| 历史尝试 V | `9556988400c20c36986fca99988b47d0eb377d4d`（`logs/sg08r_run1`，已被 run2 取代；仅作历史，不作为本包有效依据） |
| 运行（**当前有效**） | `scripts/sg08r_verify.sh sg08r_run2`；`STEP_MANIFEST.tsv` 122 行八字段，`EXIT_CODES.txt` **122 行**命令行（每步恰一行，无重复名、无非命令行行） |
| 历史运行 | `sg08r_run1` 为早先一次同样 PASC 的干净运行，其源码点 `9556988` 已被 run2 的 `beeda17` 取代，仅作历史保留 |
| 结论（**当前有效**） | `logs/sg08r_run2/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；结构报告 `logs/sg08r_run2.integrity.json` verdict PASS、0 失败 |
| 历史结论 | `logs/sg08r_run1/FINAL_VERDICT.txt` 同为 PASS（steps + structure），结构报告 0 失败 |
| 结构检查覆盖 | 闭包 **106** 模块；**106** 条唯一 elab 步骤 + 106 个独占 elab 日志 + 106 行摘要；主审计 `#print axioms` **65** 条请求对 **65** 条同序输出（旧混写日志为 130 条） |
| 审计 | `SG-AUDIT PASS`（106 模块、**3294** 常量）、`SG-ELISIONS`（109 个含 `⋯`，103 仅证明参数、6 深层截断）、`SG-DEP PASS`（tier A 109×26、tier B 9×10、19 正对照）、`SG-DEP-PRIVATE`、`SG-AUDIT-LOCAL` |
| 回归 | SG-07 与 SG-06 审计回归各恰一套总结，均 PASS |
| 控制 | 三组 import 正控制 PASS，三个负控制各恰 1 个目标 error；`identity_git_negative_control` PASS（git 128 / wrapper 3）；`chain_noConfusion` 无省略；`autoImplicit` 与 SG-04 genericity 预期失败各恰在目标；禁项扫描 115 个 Lean 文件 0 发现；源 pre/post 相同 |
| 身份 | `review/SG08R_IDENTITY_CHECKS.txt`：`IDENTITY VERDICT: PASS`；SG-07 的 **2416** 个公开名类型不变、0 缺失，新增 **89**；单模块可见性对 SG-07（2416）与 SG-06（2222）均 0 违例；唯一既有模块改动是 `SurfaceBudgetHP`，分类为 `documentation only (code identical)` |
| 互斥控制 | `review/SG08R_LOCK_CONTROLS.txt`：13 项全部按预期，`SG08R-LOCK-CONTROLS VERDICT: PASS` |
| 旧运行 | `review/SG08R_OLD_RUN_INTEGRITY.json`：`logs/sg08_run1` verdict **FAIL**、**39** 项结构失败（旧目录原样保留，未被“修好”） |
| 重放 | `review/SG08R_DIFF_REPLAY_CHECK.txt`：`RESULT: IDENTICAL (patched base tree == target tree, 169 files, 0 differing paths)`；BASE→V 补丁 22 个路径 |
| 补丁 | `review/SG08R_SOURCE_DIFF.patch` sha256 `28c9c435…e9761`；`review/SG08R_DOCS_DIFF.patch` sha256 `08e0eefe…f5cbfe6`；两份在本轮封存前的 D 上逐字复算相等 |
| 交付一致性 | `git diff V D -- <code paths>` 为空（打包器强制）；V→D 逐路径分类 150 项全为 `DOC_OR_EVIDENCE`，0 项 `NON_DOC_PATH_VIOLATION`/`VIOLATION` |

## 10. SG-09 首修：本轮五项非阻塞修正的实际处置（2026-10-30）

外部复核 §3 的五项残差在 SG-09 首修处理，**不重跑 SG-08/SG-08R 数学**，原 sealed core 与原始日志一律保留原文。

| # | 复核项 | 本轮处置 | 落点 |
|---|---|---|---|
| 1 | 辅助 manifest 哈希口径（receipt 的 `core_manifest_sha256` 漏末尾换行） | 新外层打包器对 `core/SHA256SUMS` 的**原始文件字节**取 SHA256，不再重构文本后称文件 hash | `scripts/sg09_outer.py`；本条记录实际值见 §10.1 |
| 2 | `FINAL_HANDOFF` 自引用（嵌入的是前缀 hash） | 最终 handoff 正文**不再写自身 hash**；只写 core hash 与 receipt 文件名。receipt 在 handoff 定稿后回读整份字节，记录其真实 SHA256 与字节数 | `scripts/sg09_outer.py` |
| 3 | 正文旧 run1 残留（“唯一一次”） | §9 已改为 run1=历史尝试、run2=`beeda175`=当前有效；两个 run 都标 PASS 但只有 run2 是有效依据 | 本文件 §9 |
| 4 | 漏打包 helper | SG-09 的 core 打包**强制**包含本轮执行实际调用的全部脚本（含 `scripts/sg08_identity.py`、`scripts/sg09_*.py`），缺一即拒绝打包 | `scripts/sg09_package.py` 的 `PATHS`/必备清单 |
| 5 | 生成截点 | 每份派生记录显式写 `record_basis`（父提交、生成时刻、冻结的 V/D），不再迭代追求自引用不动点 | `scripts/sg09_review_diffs.sh` 与 receipt 的 `record_basis` 字段 |

### 10.1 辅助哈希口径的具体数值

- `core/SHA256SUMS` 的实际文件字节 SHA256：`40a0e033af41fb445f3fca2b9abf95211698f29203b178f75c436d578ca8f7c2`（外部复核实测）。
- 旧 receipt 记的 `9181efc6834f664dfe1973f5858eb2a2c5570ff8cf013befc8d2460483d2f311` 等于**去掉末尾换行后**的文本 SHA256；
  这是口径错误，不是清单内容错误（core 每项清单与外层清单本身都正确）。
- `FINAL_HANDOFF` 实际文件 `e284d003…49a84e`、3179 bytes；正文曾嵌入的 `4cd4ec29…` 是 2950 字节前缀的 hash。SG-09 起不再出现自引用。

这五项都不改变数学、不改变 `sg08r_run2` 的真实输出、不改变 core payload 哈希，因此按要求**不另开一轮 SG-08R 数学验证**。
