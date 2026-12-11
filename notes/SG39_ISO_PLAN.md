# SG39 同轮验收修复：工程外隔离 clean build 缺口、事实账本与低写入补验方案（2026-11-14；待协调核准，**未执行**）

## 0. 指令与边界（回执）

- 协调指令（2026-11-14，SG39 同轮验收修复）：不开 SG40、不 clear、不 merge；已核 `sg39_run1` in-place PASS 与 N/readback，但原派发保留完整验收、**无批准取消工程外隔离 clean build**；报告写明 NOT EXECUTED，故不能写“完整原标准已验收”。保留已有证明、run1 事实、fresh 全闭包与失败/历史证据；新增缺口记录并修正当前完整验收措辞，不改旧回执。本步只做低写入方案与事实账本：先核容量/进程/锁与隔离输入、工具链、依赖、输出预算；不得把 in-place 或历史 olean 同一性当本轮 clean build，不得复用待检工程产物冒充 clean；禁止大复制、清理历史、硬链接后可写污染旧证据、改认证/系统设置；正式补验前报回精确命令/最大写入预算/隔离与只读不变性/恢复路径，**等待容量核准，不启动重型任务**；完整原语义、非空反控、kernel 全闭包要求不减；Q2 实际修正 SG35 族与 P-07+ 仍 OPEN。
- 本文件只登记事实与方案；**未创建隔离目录、未运行任何构建、未取锁、未挂载、未建命名空间、未改权限**。

## 1. 验收缺口（如实）

| 项 | 原派发完整验收标准（SG37 及之前沿用） | SG39 实际 | 状态 |
|---|---|---|---|
| 工程外隔离 clean build（`git clone --no-hardlinks` + 依赖缓存副本 + 无工程构建产物的 `lake build SingularityLab`，模块数全量重建、0 warning） | 要求 | **NOT EXECUTED**（磁盘门；无取消批准） | **缺口：未完成** |
| 隔离树中 4 新模块 elaboration / 绑定检查 / 逐模块 leanchecker / 负控 | 要求（在隔离树中） | 只在 in-place 执行 | 缺口（随上项） |
| 隔离树中 `leanchecker --fresh SingularityLab` 全闭包 | 要求（在隔离树 clean 产物上） | 在 in-place 产物上执行（rc 0，40m37s） | 缺口：fresh 全闭包已在 in-place 产物上实际重放；**未在本轮 clean 产物上重放** |
| olean 同一性 | 辅助证据 | 358/358 与 `sg38_run1` 记录相同 + 4 新 | **不能**充当本轮 clean build（历史/in-place 产物比对，非 clean 重建） |

结论：SG39 当前状态为 **in-place 正式运行 PASS（证明、控制、复核均保留有效）；完整原标准验收未完成（隔离 clean build 缺口，资源阻塞，待核准补验）**。

## 2. 事实账本（只读测量）

| 时间 | 项 | 值 |
|---|---|---|
| 01:02 UTC（协调） | `/home/disk` 精确占用 | 92.823679%；到 93% 余 12 758 000 353 B = 11.88 GiB |
| 01:04:58 UTC | `statvfs /home/disk` | used 6 716 425 936 896 B、avail 519 255 654 400 B（`df` 93%，ext4，**无 reflink**） |
| 01:13:43 UTC | 同上 | used 6 716 426 039 296 B；92.823682%；到 93% 余 12 757 840 609 B = **11.882 GiB** |
| 01:04 UTC | 进程 | 本工程无 lean/lake/leanchecker；他工程 AtlasVIII 5DCMetric 正在 `lake build`（未触碰；占用会变化） |
| 01:04 UTC | 锁 `.lake/sg08r_verify.lock` | 可取（`flock -n` 成功；持有记录为已结束的 `sg39_run1`）；工作树干净，HEAD `8767db10` |
| 01:04 UTC | 资源 | 96 核、可用内存 ≈1474 GiB、负载 3.9/3.1/2.8；`/dev/null` 字符设备 |
| — | 依赖缓存 `.lake/packages` | 8 798 669 762 B（mathlib 8 405 934 552，其中 `.lake/build` 7 761 032 241；batteries 168 900 046；aesop 142 122 650；proofwidgets 34 032 489；Qq 21 707 130；plausible 13 712 029；importGraph 6 563 479；LeanSearchClient 5 257 523；Cli 435 768） |
| — | 工程构建产物 `.lake/build`（in-place，待检工程产物，**不得复用**） | 2 772 695 900 B（其中 C IR `ir/` 2 466 896 250 B = 363×`.c`；`lib/lean/SingularityLab*` ≈ 305.7 MB） |
| — | SG37 隔离树实测（`/home/disk/lean-work/SingularityLab-SG37-isolated-sg37_run1`，保留，只读查看） | clean build 产物 2 959 833 485 B（353 模块）；依赖副本 8 798 669 762 B；clean build 11 min、fresh 40 min |
| — | 源码 | `git archive V2` 全树 5 615 226 880 B（`logs/` ≈3.8 GB、`review/` 1.6 GB 为历史证据）；Lean 相关子集（`lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean SingularityLab/ audit/SG39Check.lean review/sg39/negctl/`）**371 文件、5 406 720 B** |
| — | 工具链 | `/root/.elan/toolchains/leanprover--lean4---v4.33.1` 3 040 086 378 B（容器 overlay，只读使用） |
| — | Lake 编译命令（取自 trace） | `LEAN_PATH=<9 包 lib>:<ws lib> lean -DautoImplicit=false <file> -o <olean> -i <ilean> -c <c> --setup <setup.json> --json` |
| — | **Lake 是否写依赖缓存** | SG37 隔离树（`cp -a` 副本）运行后依赖中新于复制完成时刻的条目恰为 9 个包的 `.git/index` 与 `.git/`（18 条，`iso_nobuild_mathlib` 时刻 08:09:28 = git 刷新 stat 缓存，因复制改变 inode）；工程 worktree 依赖 `.git/index` 最后写入 2026-11-12 20:15（worktree `.lake` 复制后首跑），此后（含 `sg38_run1`、`sg39_run1` 两次完整 in-place 运行）**依赖树 0 条目变化** |
| — | 依赖树元数据清单（路径、类型、模式、大小、inode、mtime_ns、ctime_ns） | 147 740 条、约 4 s/次；两次连续生成**逐字节相同**（SHA256 `c6eb9cab0d738100fc9f24286ec07c7ad2f292d4ef874d8d9f5cbde631ce29d7`，20 282 315 B，job 临时目录）⇒ 可作写入检测器 |
| — | 容器能力 | root（uid 0）于 Docker 容器；`CapEff=0xa80425fb`：**无 `CAP_SYS_ADMIN`**、**无 `CAP_DAC_READ_SEARCH`**（有 `DAC_OVERRIDE`/`FOWNER`/`SETUID`）；`/root` 700、依赖 olean 600；`/dev/shm` tmpfs 64 MiB 且 `noexec`；容器根 overlay 943 GB、76%、可用 218 GB（宿主 docker 存储，他容器共享） |

## 3. 不可行或被禁止的方案（逐项）

| 方案 | 结论 | 原因 |
|---|---|---|
| 原样复制（clone + `cp -a .lake/packages` + clean build） | **不可行** | 写入 ≈ 8.80 + 2.96 + 0.005 ≈ 11.8 GB ≥ 到 93% 余量；且属“大复制”（禁止） |
| reflink/CoW 副本 | 不可行 | ext4 不支持 reflink |
| 硬链接副本（`cp -al`、本地 `git clone` 默认硬链接） | **禁止** | 写入会穿透到原文件，污染旧证据 |
| 私有挂载命名空间 + 只读 bind | 不可行 | 无 `CAP_SYS_ADMIN`（不探测、不尝试） |
| 降权到非 root uid 以内核强制只读 | 不可行 | 无 `CAP_DAC_READ_SEARCH`；`/root` 700、olean 600；改权限 = 改系统/证据（禁止） |
| tmpfs（内存）隔离树 | 不可行 | `/dev/shm` 仅 64 MiB 且 `noexec`；无法挂新 tmpfs |
| in-place 产物或历史 olean 同一性充当 clean build | **禁止**（指令） | 非本轮 clean 重建 |

## 4. 可行的低写入方案（均未执行，待核准）

共同设计（三个变体共享）：

- **源码隔离**：`git archive <V3> -- <Lean 相关子集>` 解到新隔离目录（≈5.4 MB，371 文件）；逐文件 `git hash-object` = `git ls-tree` blob；V3 的 Lean blob 与 V2 `4ef047e6`（`sg39_run1` 所验）逐个相同；无 `.git`、无 `.lake`（不使用本地 clone，避免硬链接）。V3 = 仅新增补验脚本的提交（Lean 不变）。
- **工程构建产物零复用**：隔离树 `.lake/build` 从空开始；**新增非空隔离反控**（构建前在隔离树 `lake env lean audit/SG39Check.lean` 必须因 `object file … SG39CtlConsumer.olean … does not exist` 失败），构建后检查每个 `ir/**/*.setup.json` 的 `importArts` 中 SingularityLab 路径全部位于隔离目录内。
- **依赖**：与原标准相同的预构建依赖缓存（原标准复制它；本方案不复制），revs 逐包核对 `lake-manifest.json`；依赖 olean 由隔离树的 `leanchecker --fresh` 全闭包内核重放再检。
- **只读不变性**：运行前/后对 `.lake/packages`、worktree `.lake/build` 生成 §2 元数据清单（含 ctime/inode），以及 HEAD 与 `git status`；任何差异 ⇒ FAIL 并停止。**说明**：本容器无法内核强制只读（§3），不变性为**检测式**（ctime 不可由用户态伪造）；历史证据：两次完整 in-place 运行依赖树 0 写入。
- **步骤（原标准全部保留，不减）**：资源门 → HEAD==V3/树干净 → 源码隔离与身份 → 清单 pre → 依赖接入 + revs → 隔离反控（构建前必失败）→ `lake build --no-build Mathlib` → **clean `lake build SingularityLab`**（期望 `Built SingularityLab` 363 行、Mathlib 0、warning 0）→ 4 新模块 elaboration（零输出）→ 绑定检查（61/71/303/15）→ 4 模块逐模块 leanchecker → 隔离 olean 对 `logs/sg39_run1/oleans.sha256`（**记录数据比对，非产物复用**；期望 363/363 相同）→ 4 负控（同 run1 固定诊断）→ **隔离树 `leanchecker --fresh SingularityLab` 全闭包**（≈40 min）→ 清单 post 比对 → HEAD/树干净 → 结构检查（报告写在 run 目录外）→ FINAL_VERDICT。互斥锁、原子 run 目录、noclobber 步骤日志沿用 `sg08r_harness.sh`；新 tag `sg39iso_run1`。
- **容量守护（watchdog）**：后台每 15 s 测隔离目录大小与 `/home/disk` 到 93% 余量；超硬上限或余量 < 2.0 GiB ⇒ 向本次运行进程组发 SIGTERM，运行 FAIL 并原样保留；守护输出写入本 run 目录。
- **恢复路径**：任一步失败/守护中止 ⇒ 运行 FAIL，run 目录与隔离目录**原样保留**（不清理、不覆盖；新 tag 才重试）；清单差异 ⇒ 停止，报告差异条目，不擅自“修复”依赖（修改需核准）；隔离目录的删除或瘦身只按协调指令执行。
- **CPU/内存**：`nice -n 10`；预计 clean build 11–15 min、fresh 约 40 min、合计约 60–75 min；内存远低于门限。

| 变体 | 隔离目录位置 | 依赖接入 | `/home/disk` 写入预算（期望 / 硬上限） | 启动门（到 93% 余量） | 差异与风险 |
|---|---|---|---|---|---|
| **A1（推荐，与原命令序列逐条相同）** | `/home/disk/lean-work/SingularityLab-SG39-isolated-sg39iso_run1`（新建，原子 `mkdir`） | 目录符号链接 `tree/.lake/packages → <worktree>/.lake/packages`（不复制、不硬链接） | 隔离目录 ≈3.0 GiB（构建 ≈2.96 GB：其中 C IR ≈2.47 GB，与原 `lake build` 相同）/ **3.6 GiB**；run 日志 ≤ 60 MiB（清单 gzip 保存） | ≥ **7.6 GiB**（3.6 上限 + 4.0 预留他工程） | 唯一偏离：依赖经符号链接而非副本；不变性为检测式 |
| A2（同 A1，搬离 `/home/disk`） | 容器根 overlay（如 `/root/sg39iso/sg39iso_run1`；宿主 docker 存储 218 GB 可用） | 同 A1 | 仅 run 日志 ≤ 60 MiB；overlay ≈3.0 GiB / 3.6 GiB | ≥ 2.1 GiB | 隔离产物不随工程持久（容器重建即失）；占用宿主共享 docker 存储（需另行核准） |
| B（最小写入，依赖只读由构造保证） | 同 A1 位置 | 不用 Lake：显式 `LEAN_PATH=<隔离 lib>:<9 包 lib>`，按导入 DAG 逐模块 `lean -DautoImplicit=false <f> -o <olean> -i <ilean>`（不生成 `-c`）；后续 elaboration/绑定/leanchecker/fresh 均直接以该 `LEAN_PATH` 调用 | ≈0.35 GiB / 0.6 GiB | ≥ 4.6 GiB | 构建驱动偏离原 `lake build`（无 Lake 构建事实、无 C 产物）；需新写 DAG 驱动（新增代码风险）；依赖由 `lean`/`leanchecker` 只读打开 |

推荐 A1：除依赖接入方式外与原标准命令逐条一致；写入 ≈3.0 GiB（硬上限 3.6 GiB）低于 11.88 GiB 余量，启动门保证中止时仍至少留 4.0 GiB 给他工程。若协调需保全 `/home/disk` 余量，选 A2；若要求依赖只读由构造保证且接受驱动偏离，选 B。

## 5. 请求核准的事项（核准前不执行）

1. 选定变体（A1 / A2 / B）与写入硬上限、启动门。
2. 核准依赖“符号链接 + 检测式不变性”（A1/A2）作为对原“依赖副本”的替代（原副本方案容量不可行）。
3. 核准 V3（只新增 `scripts/sg39iso_{verify,steps,expect_fail,integrity}` 与清单工具，Lean 不变）提交后的唯一补验运行 `sg39iso_run1`（`setsid` 脱离）；运行前在 job 临时目录对非重型步骤演练（不构建）。
4. 隔离目录运行后的保留策略（默认保留）。

## 6. 不变的 OPEN 项

Q2 实际修正 SG35 族（G35(a) 修正子句未实例化）、最小假设下的分段一致类时判据、Q3–Q5、完整 C² HP、pre-focal 锐性：OPEN；P-07+ `OPEN_WITH_CONTROLS`。补验只补机器验收缺口，不改变任何数学结论。

## 7. 执行记录（2026-11-14；§0–§6 原文不改）

- 协调核准：A1、硬上限 3.6 GiB、启动门 7.6 GiB、先提交 V3 演练。
- V3 `16de189c` → `reh1`（隔离反控模式更正）→ V4 `b2566fc0` → `reh2`（42/42 退出码符合）→ watchdog 中止路径测试 → `sg39iso_run1` **PASS**（09:44:05 → 10:39:00 +08；隔离目录 3 168 300 614 B；watchdog 最低余量 8 406 041 313 B）。详见 `notes/SG39_REPORT.md` §9。
- 与 §4 的差异：隔离反控所需诊断为 `unknown module prefix 'SingularityLab'`（非 `object file … does not exist`）；构建前隔离树对任何 SingularityLab 模块均不可见，强于原设想。
