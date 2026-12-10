# SG35 V 回读记录（V 提交前，2026-11-12 22:1x +08）

写入后从磁盘重新读取的真实文本片段与 SHA256（本文件自身不含其 SHA）。

## `notes/SG_HANDOFF.md`  SHA256 `08392bd4e4b3da6c7f3a382fc3342580b956ad51d99cc018f7bd9d9dd1591ae8`  501966 bytes
```text
**当前状态（2026-11-12 22:1x +08，SG35（P-03 主线 Q2a）：V 提交（本提交；未正式验证）——C1 `324ca628`（先于证明）；V1 `3b057d40` 直接控制 Ctl-16–21（先于主证明）；`SG35Chart.lean`（纯图卡 C² 二阶变分恒等式 + `head_chart`）、`SG35Head.lean`（G12 `headSecondVariation`）、`SG35Bridge.lean`（G13 `surfaceStartBridge`、G14 `focalSurfaceVariation`、G15 `trappedSurfaceVariationPackage`、根 `sg35MainRoot`）、`SG35CtlConsumer.lean`（Ctl-22/23 + `sg35Controls`）全部证毕；dev 全量 `l
…
- V（2026-11-12 22:1x +08，本提交，未正式验证）：G12–G15 + 根 + Ctl-16–23 全部证毕；源码点 `SG35Chart.lean` `LorentzMetricC2.sg35_second_var_algebra`/`SG35Chart.head_chart`、`SG35Head.lean` `head_aux`/`headSecondVariation`、`SG35Bridge.lean` `surfaceStartBridge`/`focalSurfaceVariation`/`trappedSurfaceVariationPackage`/`sg3
```

## `notes/SG_PROGRESS.md`  SHA256 `cddce3f41c53735d1785053b52a2069f548b1f7efefeaf7baf1a7df261bce67a`  99129 bytes
```text
# SingularityLab 进度（SG_PROGRESS）
**当前（2026-11-12 22:1x +08）：SG35（P-03 主线 Q2a）V 已提交：G12–G15 + 根 + Ctl-16–23 全部有证明（dev 全过、0 warning、绑定检查 dev PASS、7 负控按因失败）；独立复核与正式运行 `sg35_run1` 待做。P-03 OPEN；P-07+ OPEN_WITH_CONTROLS。**
历史首行（原文保留）：**当前（2026-11-12 20:23 +08）：SG35（P-03 主线 Q2a，WIP）：C1 登记 `SG35Spec.lean`（G12–G15 + 根 + Ctl-16–23，先于证明；合同 `notes/SG35_CONTRACT.md`）；worktree `.claude/worktrees/sg35-q2a`（分支 `worktree-sg35-q2a`）；证明/验证/复核未做。SG34 已完成（sg34_run1 PASS）。P-03 OPEN；P-07+ OPEN_WITH_CONTROLS。**
```

## `notes/CROSS_PROJECT_LOG.md`  SHA256 `9ef7086ec71fbfefce9a43e289bb19478baf4e8b67bf81310a2d006f59509eeb`  67757 bytes
```text
# 跨项目连续性记录

## 2026-11-12 22:1x — SG35 V 提交（本工程内部；worktree）
```

## `notes/NEXT_ROUND_ROUTE.md`  SHA256 `28a1f24de757b0e2904db8dc9b550c9318bf35a45a489e8b58c7f5af7f5e4239`  4776 bytes
```text
# 下一轮路线（next-round / handoff 路线文件）

本文件只保存关于“下一轮任务书”的路线记录；不改变当前 SG35（Q2a）的合同、科学范围或验收标准。
```

## `audit/SG35Check.lean`  SHA256 `438b8e566314c6ae55ed6d7940399d45aafbe299e2eb588fb702ae82bb1483fb`  15122 bytes
```text
import SingularityLab.Geometry.SG35CtlConsumer

```

## `scripts/sg35_verify.sh`  SHA256 `d7a26ff966cdeb52602271e6fc35a63d12b6ed59d9e73fd267e6ce1bdeb6f321`  8883 bytes
```text
#!/usr/bin/env bash
# SG-35 verification run (new file, derived from scripts/sg34_verify.sh).  In an isolated clone with
```

## `scripts/sg35_steps.sh`  SHA256 `26ec01479ef0b3ea9f74694af282ab8e16908daf489f7b0a671341fbb58f31f6`  7821 bytes
```text
#!/usr/bin/env bash
# SG-35 verification step helpers (new file, derived from scripts/sg34_steps.sh).
```

## `scripts/sg35_expect_fail.sh`  SHA256 `388bdfd8f07cc2e87ee6dd7ea85ffcd5234747af62683b3b64fb449aa710e9a3`  1290 bytes
```text
#!/usr/bin/env bash
# SG-35 expected-failure wrapper (new file; byte-for-byte scripts/sg34_expect_fail.sh otherwise).
```

## `scripts/sg35_integrity.py`  SHA256 `42592755dd62547c13b0ec66bcf992adc0eee61e23109176749f289a81683bd9`  13700 bytes
```text
#!/usr/bin/env python3
"""SG-35 read-only structure check of one closed sg35_verify run (new file).
```
