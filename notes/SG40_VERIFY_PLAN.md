# SG40 正式验证方案（待协调核准；未执行任何重型任务）

## 0. 事实账本（只读，2026-11-14 下午 +08）

- `/home/disk`：used/(used+f_bavail) = 92.8857878%，到 93% 余 **7.696 GiB**（开工 11:30 时 7.773 GiB；期间本轮增量构建 +78 MB，其余为他工程同期写入）。
- 本轮已用写入：`.lake/build` 2 772 695 900 → 2 850 866 786 B（**+78.2 MB**，8 个新模块 olean/ilean/C IR + 根）；`logs/sg40_dev/` ≈ 0.2 MB；新源文件/notes < 0.5 MB ⇒ 合计 ≈ 79 MB < 256 MiB 预算。
- 既有工程外目录：SG39 隔离补验目录 `/home/disk/lean-work/SingularityLab-SG39-isolated-sg39iso_run1` 3 168 300 614 B（保留；删除只按协调指令）。
- 资源：96 核、可用内存 ≈ 1463 GiB、负载 ≈ 3；`/dev/null` 字符设备；`.lake/sg08r_verify.lock` 可取；他工程 AtlasVIII cc 进程只观察。
- 开发级证据（非验收）：8 模块 0 warning；`SG40-BIND PASS`（58/75/39+190/16）；4 负控按因失败；词法扫描 0 发现。

## 1. 推荐方案 A1′（沿用 SG39 已核准 A1 的结构；需本轮重新核准）

- 新隔离目录 `/home/disk/lean-work/SingularityLab-SG40-isolated-<tag>`：`git archive` 源码子集（V 提交，约 380 文件、≈5.5 MB）+ 依赖缓存目录符号链接（不复制、不硬链接）+ 每次 Lake/Lean 调用前 `iso_guard`（9 包 HEAD = manifest rev）+ 依赖与 worktree 构建产物元数据清单前后比对（检测式只读不变性；容器无 `CAP_SYS_ADMIN`）。
- 步骤（脚本由 `scripts/sg39iso_*` 经断言计数派生为 `scripts/sg40iso_*`，**核准后**作为新提交 V′ 并先演练，Lean 与 V2 `eab79d19`（= V `a0f677d8`）逐字节相同）：资源门 → 身份/祖先链（C1 `c81c8eed` → Ctl `01693d26` → V）/范围/源码绑定/扫描 → 隔离反控（构建前审计必须因缺 olean 失败）→ **clean `lake build SingularityLab`（期望 `Built` 371 行：362 既有 + 8 新 + 根；Mathlib 0；warning 0）** → 8 模块零输出 elaboration → 绑定检查 `SG40-BIND PASS` → 8 模块逐模块 `leanchecker` → **新根 `leanchecker --fresh SingularityLab` 全闭包（Mathlib 在内；预计 ≈41 min）** → olean 清单对照 `logs/sg39_run1/oleans.sha256`（期望既有 362/362 逐字节相同 + 8 新 + 根变化）→ 4 负控 → 清单比对 → 结构检查（报告在 run 目录外）。
- 启动命令（核准后；V′ 为 40 位 SHA）：`setsid nohup scripts/sg40iso_verify.sh sg40iso_run1 <V′> > $CLAUDE_JOB_DIR/tmp/sg40iso_run1.console.log 2>&1 < /dev/null &`
- 写入预算：隔离目录预计 ≈ 3.26 GB（SG39 实测 3.168 GB + 本轮 8 模块 ≈ 85 MB）；**硬上限 3.7 GiB（3 972 844 748 B）**；日志 < 5 MB。
- 启动门：到 93% 余量 **≥ 7.6 GiB**（当前 7.696 GiB，余量仅 ≈ 0.1 GiB——他工程同期写入可能使其不满足）；watchdog 每 15 s：隔离目录 > 上限或余量 < **2 GiB** ⇒ SIGTERM 本次进程组；运行后预计余量 ≈ 4.4 GiB。
- 并发预留：同工程互斥锁 `.lake/sg08r_verify.lock`（同一时刻只一次验证）；他工程写入按开工以来 ≈ 数十 MB/小时估计，运行 ≈ 1 h 预留 0.2 GiB。
- 预计时长：clean build ≈ 12 min（并行）+ fresh 全闭包 ≈ 41 min + 其余 ≈ 5 min。

## 2. 低写入备选

- B：无 Lake 直接 `lean -o` 编译到隔离目录（不产 C IR），≈ 0.35 GiB；驱动偏离原标准（与 SG39 计划 §3 同一评估），需明确接受该偏离。
- 释放空间：若协调方指示删除/瘦身 SG39 隔离目录（3.17 GB），A1′ 的启动门余量将显著宽松；本方不自行删除。

## 3. 需要的核准

方案（A1′ / B / 其他）、隔离目录硬上限与启动门、是否允许在余量接近启动门时启动、SG39 隔离目录处置。核准前不派生运行脚本以外的任何重型动作，不启动构建或 fresh 重放。
