# SG-20 自动保存 / 回读回执表

每行：时间(+08) | 事件 | HEAD | 快照目录 | 文件数 | 原件=快照(cmp/sha256sum/wc -c) | 语义闸 | 科学核对(grep 关键行)

| 时间 | 事件 | HEAD | 快照 | n | 字节一致 | 语义闸 | 科学核对 |
|---|---|---|---|---|---|---|---|
| 2026-11-03 21:34:14 | c1_committed | a3eb00d | history/autosave/20261103_213414 | 6 | 6/6 SAME（cmp rc0、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行=SG-20 C1 a3eb00d；首段=## SG-20；C1 小节行 25 |
| 2026-11-03 21:59:57 | m1_wip | c69c1c7 | history/autosave/20261103_215957 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M1 WIP c69c1c7；首段=## SG-20；M1 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:05:28 | m2_wip | 2b75e63 | history/autosave/20261103_220528 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M2 WIP 2b75e63；首段=## SG-20；M2 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:17:27 | m3_wip | 99c3863 | history/autosave/20261103_221727 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M3 WIP 99c3863；首段=## SG-20；M3 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:27:17 | m4_wip | b2f3113 | history/autosave/20261103_222717 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M4 WIP b2f3113；首段=## SG-20；M4 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:34:40 | m5_wip | 858fa9f | history/autosave/20261103_223440 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M5 WIP 858fa9f；首段=## SG-20；M5 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:39:59 | m6_wip | c21742c | history/autosave/20261103_223959 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M6 WIP c21742c；首段=## SG-20；M6 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:46:46 | m7_wip | c2eaac8 | history/autosave/20261103_224646 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M7 WIP c2eaac8；首段=## SG-20；M7 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:53:26 | m8_wip | d18937a | history/autosave/20261103_225326 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M8 WIP d18937a；首段=## SG-20；M8 小节行 25；PROGRESS 行 10 |
| 2026-11-03 22:55:01 | m9_wip | 53b6f90 | history/autosave/20261103_225501 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行含 M9 WIP 53b6f90；首段=## SG-20；M9 小节行 25；PROGRESS 行 10 |
| 2026-11-03 23:06:57 | math_done | c59435b | history/autosave/20261103_230657 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行=数学完成 M c59435b、SG20Expected 18/18；首段=## SG-20；M10–M12 小节行 25；CROSS 行 3 |
| 2026-11-03 23:25:01 | tools_ready | 524104b | history/autosave/20261103_232501 | 6 | 6/6 SAME（cmp、sha256sum、wc -c） | PASS（6 锚点，0 陈旧） | 状态行=工具就绪→V；首段=## SG-20；子块 T 小节行 25 |

## 勘误（SG-21 会话追加，2026-11-04；不改上表与任何旧快照）
上表只列 SG-20 前 12 次保存。按 `history/autosave/` 实际目录与各自 `receipt.json`（只读）补列遗漏者：

| 目录 | event | receipt HEAD | 文件数 | 快照一致 | 语义闸 | 范围 |
|---|---|---|---|---|---|---|
| history/autosave/20261104_005145 | v2_prefreeze | afa7981 | 7 | 7/7 | PASS | SG-20 core 内 |
| history/autosave/20261104_015820 | N_freeze | c231a2b | 9 | 9/9 | PASS | SG-20 core 内 |
| history/autosave/20261104_020234 | N2_freeze | 4c0391b | 9 | 9/9 | PASS | SG-20 core 内 |
| history/autosave/20261104_020647 | sealed | be98f27 | 9 | 9/9 | PASS | 封存后记录（提交 ed922a9），不在 SG-20 core |

SG-20 core 内合计 15 次保存、97 个快照文件（12×6 + 7 + 9 + 9）；含封存后记录共 16 次、106 个快照文件。
