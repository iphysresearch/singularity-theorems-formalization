# SG-28 自动保存索引

每次自动保存前追加一行（时间、事件、语义门 verdict、计划文件清单），使快照自身包含索引行。
原始字节快照、receipt.json 与完整回读文本在 `history/autosave/<stamp>/` 与
`logs/sg28_dev/autosave_readback.<stamp>.txt`。
- `20261107_111606` event=`SG28 WIP: 8/8 math sub-blocks + 3/4 section-7 controls` semantic_gate=FAIL files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261107_111619` event=`SG28 WIP: 8/8 math sub-blocks + 3/4 section-7 controls (gate fix: R/U anchor)` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261107_142315` event=`sg28_s7_3_ctltwo` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261107_191310` event=`sg28_tools_sblock` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261107_201629` event=`SG28 audit reg-input gate v3: per-target contract IF-clause exemptions; audit10 FAIL kept; audit12 PASS` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261108_002709` event=`SG28 N: sg28_run1 PASS (steps+structure), types appendix, packet sections 4-5` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261108_082741` event=`SG28 N2: sg28_run2 PASS on V2 82c4beb (packager retargeted), types appendix regenerated, packet sections 4-5 rewritten` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
- `20261108_084508` event=`SG28 sealed and delivered: V2/run2 PASS, N2, D2, core 6eff171e, outer 5675b2b7` semantic_gate=PASS files=5: notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md, notes/SG28_DIGEST.md, notes/SG28_AUTOSAVE.md
