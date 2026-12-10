# SG-09R：SG-09 文档 patch 与记录修复

更新日期：2026-10-31（Asia/Shanghai）。本轮为**文档与记录修复 + 真实重放**，不触碰数学、审计、
工具脚本与工具链锁。冻结的验证点为 V=`72076f33d310e2186552ad39e6266b0b7a9f4506`、run `sg09_run3`
（`FINAL VERDICT: PASS (steps + structure)`，129 条命令行、110 个唯一 elab 0 诊断、结构检查 PASS 0 失败）。
旧交付 D=`3cdf8212fcc1db05ef590c5fe76ac4e755600545` 与旧外层包 `SingularityLab_SG09_review.zip`
（SHA256 `79b679191d00cba04624d216cd97eaa7c59ad21eba1465cfad4bc0d38a1d421c`）**原样保留**，
本轮不重写、不重跑 Lean、不重新生成 `notes/SG_09_TYPES.md`、不重跑身份检查。

## 1. 复核指出的问题

SG-09 四新模块的数学静态审阅无阻断；问题集中在**派生的文档 patch 与差分记录**，共两类：

### 1.1 四项文档与 patch 后像不符

把 `review/SG09_DOCS_DIFF.patch` 应用到 BASE（`df124d2`）的 `notes`/`history` 归档后，
后像与交付 head 的实际文档在恰好四个文件上不一致：

| # | 文件 | 不符处（patch 后像 → 实际文档） |
|---|---|---|
| 1 | `notes/SG_09_TYPES.md` | 标题写“自动生成自 `logs/sg09_run2/audit.log`” → 实际为 `logs/sg09_run3/audit.log` |
| 2 | `notes/SG_09_REVIEW_PACKET.md` | §7 把 `logs/sg09_run2`（V=`8f9bdb3`）列为**有效验证**，且无 run2 历史行 → 实际有效验证为 `logs/sg09_run3`（V=`72076f3`），并新增“历史 PASS：`sg09_run2`”一行 |
| 3 | `notes/SG_HANDOFF.md` | 首行写 V=`8f9bdb3`、run `sg09_run2`；缺 run2 历史行、缺“（在 V=`72076f3` 重算）”标注；类型附录一行写从 run2 再生 → 实际全部为 run3，且附录与身份记录在 run3 上重算 |
| 4 | `notes/SG_PROGRESS.md` | 首行写 V=`8f9bdb3`、run `sg09_run2`；有效验证条目写 run2、“附录从 run2 日志再生” → 实际为 run3 条目，并新增 run2 历史 PASS 一行 |

复核给出的计数与本地重算一致：`sg09_run2` 在 patch 后像出现 11 次、`sg09_run3` 仅 1 次；
`git diff df124d2 3cdf821 -- notes` 实际为 run2 ×7、run3 ×8。四个文件的差异行数为 2 / 3 / 9 / 9。

### 1.2 DIFF_STAT 把文档目标误取为 V

`review/SG09_DIFF_STAT.txt` 第 18 行写的是
`## notes/history: df124d2… -> delivery commit 72076f3… (review/SG09_DOCS_DIFF.patch)`，
其中 `72076f3` 是**验证源码点 V**，不是交付 head D=`3cdf821`。

## 2. 根因

`scripts/sg09_review_diffs.sh <verified-commit> <delivery-commit>` 的第二个参数被传成了 V 本身
（即以 `<V> <V>` 调用），于是：

- 文档 patch 被生成为 `git diff BASE V -- notes history`，得到的是 **V 时刻**的文档树——那时
  `notes/` 仍以 run2 为该轮有效验证（run3 的文档收口是在交付提交 D 里完成的），故 patch 后像停在 run2 文案；
- `DIFF_STAT` 的文档段标题与 `V -> D` 分类段因此也指向 V，`git diff V D` 变成空区间。

源码 patch 不受影响：它本就取 `BASE -> V`，与 V 的源码实际一致，重放 `RESULT: IDENTICAL` 仍然成立。

## 3. 修复

1. 文档侧：把 `notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md` 更新到
   SG-09R 状态（新增本节对应记录），并新增本文件 `notes/SG_09R_REVIEW.md`。四个受影响文档的**正文**
   在 SG-09 交付提交里已经是 run3 文案，本轮不改写它们的内容，只追加 SG-09R 记录。
2. 冻结为 N：上述文档改动单独提交（N），在此点之后不再有任何数学、脚本或配置变化。
3. 以正确参数重新生成记录：`scripts/sg09_review_diffs.sh <V> <N>`，文档目标为 N。
4. 真实重放：把重新生成的 `review/SG09_DOCS_DIFF.patch` 应用到 BASE 的 `notes`/`history` 归档，
   与冻结点 N 的实际文档逐字节比较，必须 `RESULT: IDENTICAL`。
5. 以 review-only 提交 D（只含 `review/` 记录），封存。

## 4. 证据与边界

- 本轮**未运行任何** `lake`/`lean` 命令，未重跑 `sg09_verify.sh`，未重新生成类型附录，未重跑身份检查；
  这些的既有 PASS 记录直接引用 `logs/sg09_run3/`。
- 冻结的工具链与锁未变：`lake-manifest.json` d9fd5e80…、`lean-toolchain` 7bc3447c…、`lakefile.toml` c1652b5f…。
- 工程脚本 `scripts/sg09_*`、`scripts/sg08r_*` 未修改；本轮封装用的辅助工具放在仓库之外，不入工程 `scripts/`。
- 旧外层包与旧 core 属不可改历史，原样保留；本轮产物为新的 `SingularityLab_SG09R_review.zip`。
- 证据边界：本轮仍为提交方自审；未经外部静态复核，未经独立内核复验或隔离重建。

## 5. 未闭

- 层 2b（一般实际时空同时满足平均条件与 genericity）与完整奇异性前提包层 3：仍开放。
- C² 光滑性、Einstein/物质桥、原光锥文字等价：仍开放。
- 新触发与旧 `HPTrappingCondition` 不字面相同；点源预算不是最弱条件。
- 本轮只修文档与记录，不改变任何数学结论，也不改变 `sg09_run3` 的验证含义。
