# SG40 A1′ 隔离验证回执：`sg40iso_run1`

日期：2026-11-14（Asia/Shanghai）

本轮在用户明确批准 A1′ 后启动，提交为 `9a9c56dfd0138a4b982c28cf7915a842784ad456`。隔离目录为 `/home/disk/lean-work/SingularityLab-SG40-isolated-sg40iso_run1`，日志目录为 `logs/sg40iso_run1/`。

## 已通过

- 资源、祖先链、范围、V2 Lean 同一性、源码绑定、词法/raw 扫描。
- 隔离树、依赖 symlink/manifest 守卫和预清洁隔离负控。
- `lake build SingularityLab`：`Build completed successfully`；371 个 SingularityLab 模块、0 个 Mathlib 模块、0 个 warning 行。
- 8 个 SG40 模块的零输出 elaboration。
- SG40-BIND：58 条依赖边、75 条独立性边、spec=39、other=190、16 条标准公理闭包请求，exit=0。

## 终止原因

在 `iso_leanchecker_spec` 启动后，外部 Atlas 并行写入使 `/home/disk` 的“到 93% 余量”从约 `2,282,922,721` B 降到 `749,597,409` B。A1′ watchdog 的硬停止阈值是 `2,147,483,648` B，因此按计划向 wrapper 进程组发送 SIGTERM。隔离目录当时约 `3,246,652,137` B，低于 `3,972,844,748` B 硬上限。

## 未完成

逐模块 kernel/olean replay、olean 身份对照、四个负控、fresh 全闭包、manifest 收尾、结构检查和最终 PASS 判定均未完成。该回执是资源门失败，不能视为 SG40 正式验收通过或失败于 Lean 证明。

完整逐步日志保存在 `logs/sg40iso_run1/`。日志固化后已清理本次新建的失败隔离目录以回收空间；未删除历史 SG39 目录或迁移证据。清理后仍因外部并发写入使到 93% 余量降至约 `-206,212,382` B，不能据此重启 A1′。


## 后续门禁复测

2026-11-14 22:29（Asia/Shanghai）再次只读运行
`scripts/sg40iso_steps.sh resource_gate 100 64 64 8160437862`：96 核、可用内存约
1463 GiB、load1=13.51、普通可用空间约 478 GiB，但到 93% 余量仅
`6,476,595,937` B，低于 A1′ 启动门 `8,160,437,862` B，exit=1。未启动第二次 clean
build；这是资源门失败，不是 Lean 证明失败。当前分支已有 Q3–Q5/C² HP 后续提交，若要重跑
SG40 原始 A1′，需使用冻结的 `V=9a9c56df` 基线或另行登记新的验证方案。

## 23:18 资源复测

2026-11-14 23:18（Asia/Shanghai）只读门禁复测：`disk_free_GiB=465`、`mem_avail_GiB=1463`、
`load1=11.92`、到 93% 余量 `-8,275,528,990` B，仍低于 A1′ 启动门
`8,160,437,862` B。外部 Atlas `Agree37` 构建进程仍在写盘；未启动 SG40 重型任务，也未删除其构建产物。
