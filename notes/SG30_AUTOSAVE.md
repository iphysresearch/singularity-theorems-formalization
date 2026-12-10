# SG30 自动保存索引（本轮 14 件之一）

固定 14 件清单见 `SG30_EXECUTION.md` §5。每次保存：独占新目录、先 index 再复制、source/snapshot 原 bytes 回读、cmp/sha256sum/wc 核同、全文 raw_readback 再核、receipt 含 HEAD 与 NUL-safe status、调用 stdout/stderr/log/真实 exit 分栏。

四栏判定：语义 PASS、raw/身份 PASS、CURRENT_SAME 14/14、调用真实 rc0。

当前阶段：R。尚无本轮 autosave 记录（首条在本文件下方追加）。
- `20261110_004056` stage=`R` event=`prerun` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_041901` stage=`R` event=`R_N` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_042739` stage=`SG30` event=`R_sealed_enter_SG30` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_045003` stage=`SG30` event=`general_root_dev_pass` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_052524` stage=`SG30` event=`prerun` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_090409` stage=`SG30` event=`SG30_N` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_091135` stage=`SG30` event=`SG30_sealed_round_end` machine_semantic_gate=FAIL files=14 (fixed 14-item list)
- `20261110_091152` stage=`SG30` event=`SG30_sealed_round_end_fix` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_174151` stage=`SG30` event=`SG30_to_SG31_handoff` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_174304` stage=`SG30` event=`SG30_to_SG31_handoff_timefix` machine_semantic_gate=PASS files=14 (fixed 14-item list)
