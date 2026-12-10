# SG31 自动保存索引

快照目录：`history/autosave/`（`sg31_<UTCstamp>_<hhmmss>/`），每次记录 HEAD、NUL-safe `git status`、
argv/stdout/stderr/exit、每文件 bytes+SHA256、source/snapshot `cmp`、14/14 检查、语义核对与 raw readback。

- （本轮正式 run 开始前的 autosave 在 `sg31_run1` 之前生成；见 `notes/SG_HANDOFF.md` 最新节的记录。）
- `20261110_195828` stage=`SG31` event=`pre_run_checkpoint` machine_semantic_gate=FAIL files=14 (fixed 14-item list)
- `20261110_200033` stage=`SG31` event=`--gate-check-only` machine_semantic_gate=FAIL files=14 (fixed 14-item list)
- `20261110_200126` stage=`SG31` event=`pre_run_checkpoint2` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_221212` stage=`SG31` event=`pre_run2` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261110_221546` stage=`SG31` event=`pre_run2_tools_fixed` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261111_022543` stage=`SG31` event=`pre_run3` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261111_022723` stage=`SG31` event=`pre_run3_v4` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261111_062725` stage=`SG31` event=`SG31_N` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261111_063724` stage=`SG31` event=`SG31_N2` machine_semantic_gate=PASS files=14 (fixed 14-item list)
- `20261111_064627` stage=`SG31` event=`SG31_sealed` machine_semantic_gate=PASS files=14 (fixed 14-item list)
