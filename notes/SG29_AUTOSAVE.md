# SG-29 AUTOSAVE

规则：每个完整子块/阻塞/长响应结束/压缩前/阶段切换时自动保存；快照先 index 后复制，**当前规则为旧阶段 7 件**（`notes/SG_HANDOFF.md`、`SG_PROGRESS.md`、`CROSS_PROJECT_LOG.md`、`SG29_DIGEST.md`、`SG29_AUTOSAVE.md`、`SG_29_TYPES.md`、`SG_29_REVIEW_PACKET.md`；13 件是历史承诺，不是当前规则，未追造）source/snapshot 全原 bytes 读回、cmp/sha256sum/wc 核同、全文 raw readback 再核 byte/hash；receipt 记录真实 HEAD、NUL-safe status、每件 bytes/hash、回读 bytes/hash；语义/身份/CURRENT_SAME 7/7/真实 rc0 分栏。

本轮记录：

- 2026-11-08 10:45 +08：首次建立 13 件（WIP 状态）。P0 已闭合（`d84c7ff`/`3ac85e1`/`4162cde`），主 C1 `e6bba03`，主证明未开始。尚无快照 receipt（下一步随第一次完整子块建立）。
- `20261109_000751` event=`pre-V` semantic_gate=FAIL files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md
- `20261109_000923` event=`pre-V` semantic_gate=PASS files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md
- `20261109_084808` event=`N-freeze` semantic_gate=PASS files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md
- `20261109_134637` event=`N3-freeze` semantic_gate=PASS files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md
- `20261109_141037` event=`final-delivery` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md
- `20261109_170345` event=`final-delivery-sg29` semantic_gate=PASS files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md

核读事实（2026-11-09 收口前，不改旧原件）：`20261109_170345` 自身有效——7 件 source/snapshot 原 bytes 相同（CURRENT_SAME 7/7）、SEMANTIC PASS、IDENTITY PASS、readback `logs/sg29_dev/autosave_readback.20261109_170345.txt` 770492 B `7e0e472b…ceb5` 全文可核。但该次保存后 `notes/SG_HANDOFF.md` 又被追加 491 B（+1 行 142），保存时刻之后当前已不是 7/7 而是 **6/7**；合并日志末行 `rc=0` 只说明该末行命令成功，**不足以独立认证整次调用退出**，不补造旧调用 exit。旧阶段 7 件保存以真实 wrapper 重新捕获 argv/cwd/起止/stdout/stderr/exit 后重做，不追造 14 件。
- `20261109_221446` event=`old-stage-closeout` semantic_gate=PASS files=7: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md, notes/SG_29_TYPES.md, notes/SG_29_REVIEW_PACKET.md
