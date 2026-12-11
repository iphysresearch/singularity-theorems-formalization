# SG-28 进度摘要（已封存交付：V2/run2 PASS，N2/D2，外层已建）

合同：`/home/disk/lean-work/SingularityLab-SG27-Review-and-SG28-20261107/SG28_CONTRACT.md`，
SHA256 `b41765c1f41e9e761253a55aabca9421ca7b3c315038113473d625507418cafa`（已核）。
唯一主要科学目标：一般实际 C² 两片因果曲线的角点严格性。

## 已完成且单文件 typecheck 的子块

- C1 规格 `SingularityLab/Geometry/SG28Spec.lean`（提交 `c4923eb`）：纯定义 `splice`/`shift`
  + 五个透明具名 Prop（`SpliceProps`、`CornerStrictProps`、`CornerEqualityProps`、
  `RadialChainProps`、`CornerShrinkProps`）+ 根 `LocalCornerComparison`。先于主证明。
- M1a `SG28Splice.lean`（`b5b3ef8`）：splice 在两闭片 EqOn、`IsPWFutureCausalC2`、端点、
  实际积分相加（`pw_properTime_add` + `properTime_congr_piece`）。
- M2a `SG28Sat.lean`（`b5b3ef8`）：reverse-Cauchy–Schwarz 等号情形；实际径向方向
  `w ↦ D_v expRead(x,w)w` 连续（同一 `ExpDomainProps` 的 C¹ 族切片 + 导数连续，不用 D²flow）；
  `logQ`/chartSpeed/`discQ` 连续性；`discQ_eq_zero`、`discQ_zero_of_eq`、`parallel_of_discQ`。
- M2b `SG28Corner.lean`（`b5b3ef8`）：`eq_end_parallel`、`eq_start_parallel`（Q<0 区间走
  discriminant 到端点连续；Q=0 走 Q′ 与 null 平行引理）。
- M2c `SG28Strict.lean`（`0b22262`）：`properTime_chartSpeed`、`corner_saturation`、
  §4 两块 `cornerStrictProps`/`cornerEqualityProps`（严格更短 + `RelT` + 实际更长 radial）。
- M3 `SG28Radial.lean`（`d169038`）：`vel_shift`/`gA_shift`/`ccPiece_shift`/`properTime_shift`、
  §6 `radialChainProps`。
- §6a 修订 + M4 `SG28Shrink.lean`（`87be2ae`）：C1 的 `CornerShrinkProps` 先由
  chart 参数形式改为 **S 级存在量词形式**（去掉全部 chart/短片/log 假设，是加强而非削规格），
  `LocalCornerComparison` 同步；随后 `shrinkProps` 证明该 S 级块：角点取 `chartAt E (σ₀ m)`，
  由 SG-27 数据得内球 `U`/外球 `R`，连续性给 m 两侧小窗，单侧常值会迫使 `vel σ m = 0`
  （单侧导数唯一性），故存在 `α < a' < m < b' < β` 两端异于角点，§4 严格结论传递。
  单文件 typecheck PASS（`logs/sg28_dev/check_sg28shrink3.20261107T015746Z.3231898.exit` = 0）。

## 未闭（如实）

- §6a 已闭；C1（§6a）与 C2（§7.3 速度合取式）各有一次签名/陈述修订，均已记录，未声称无修订。

- §7 控制 4/4 已写并单文件 typecheck PASS：C2 `b7d8164`；SH null 角点 `aa73aa7`；SH timelike
  角点 `d25dbff`；SH 正比例等号负控制 `de6c372`；§7.3 双图控制 `c6350fd`
  （`SG28CtlSpec.ControlTwoChartStrict` 修订 r1 + `SG28CtlTwo.lean` 证明，check exit 0、0 B 输出，
  module build 8857 jobs rc0）。
- 主根 `localCornerComparison` 已证（`29038c1`）；root import 已追加（`5853267`，guard append，
  `lake build SingularityLab` 8988 jobs rc0）。
- 工具（`9a31d7d`、`0a76789`）：`audit/SG28Audit.lean`（69 声明/13 模块/53 生产定理；请求 68 = 输出 68；
  `SG-AUDIT PASS` 282 模块/7518 常量/5678 公开）、`audit/SG28Expected.lean`（10 条 exact）、
  `audit/SG28ImportControl.lean`（`SG-IMPORT PASS`）、`audit/SG28ImportNegative.lean`（恰 1 条
  `unknownIdentifier`）、`scripts/sg28_gen_audit.py`、`sg28_identity.py`（BASE `7e1ac7b`，
  268/5596/5606，blob `87be2ae`/`c6350fd`）、`sg28_verify.sh`、`sg28_package.py`（自检 PASS）、
  `sg28_outer.py`、`sg28_omitted_logs.py`、`gen_types_appendix_sg28.py`、`sg28_review_diffs.sh`。
- `notes/SG_28_REVIEW_PACKET.md`（SG28-SCIENCE 块）已写，离线语义闸 dry-run 返回空失败列表。
- V `ae4ee92`（审计逐目标合同 IF 条款豁免 + 生成器措辞）；唯一独占正式运行 `sg28_run1`
  （run_id `20261107T121811Z-3398933-sg28_run1`，2026-11-07 20:18:11 – 2026-11-08 00:22:21 +08）
  `FINAL VERDICT: PASS (steps + structure)`：380 步（354×0 + 26 个预期非零）、结构 PASS 0 失败
  （380/380/380、axioms 68=68、SG-07 73=73、SG-06 90=90、282 闭包/282 elab、源 562）、
  282 模块 0 error/0 warning、`lake build` 8988 jobs、禁洞扫描 379 文件 0、审计/身份/导入控制与
  SG-27…SG-06 回归全 PASS、身份 268/268 + 5596/5606 + 新增 72 + owner 增长 0。
- 打包阶段的两步真实失败（原样保留在 `release/sg28/r1/`）：包装日志使净工作树检查失败；缺
  `review/SG28_MATHLIB_DIRTY_READONLY.txt`。随后发现 `scripts/sg28_package.py` 仍读 SG-27 输入
  （语义闸实测 `science block markers missing or not unique`），旧打包器产不出 SG-28 核；因打包器是运行
  SRC 的哈希输入且 D 的 code 必须等于 V，修正须新 V → **V2 `82c4beb`（只改打包器）**。
- V2 预检：ast OK、selftest PASS、用 D 真实 blob 建草 core 的 `semantic_gate=PASS`（6/16/10/`c4923eb`/562/6468）
  且外层 draft 闸 PASS（存 `release/sg28/r1/preflight/`）。
- **有效运行 `sg28_run2`**（V2 `82c4beb`，run_id `20261107T170715Z-3517941-sg28_run2`，
  2026-11-08 01:07:16 – 08:24:37 +08）`FINAL VERDICT: PASS (steps + structure)`：380 步（354×0 + 26 预期非零）、
  结构 0 失败（380/380/380、axioms 68=68、282/282、源 562）、282 模块 0 error/0 warning、`lake build` 8988 jobs、
  禁洞扫描 381 文件 0、身份 PASS（268/268、5596/5606、新增 72、owner 增长 0）。`sg28_run1` 保留为有效记录。
- N2（本段）：`notes/SG_28_TYPES.md` 由 run2 审计生成（802009 B，`933b9082…a1b8`）；审查包第 4/5 节按两次运行改写。
- review 记录（对 V2/N2 重生成）：源码重放 602 文件、文档重放 1210 文件 `RESULT: IDENTICAL`；V→D 分类无 code/notes 违例；
  锁控制 14/14 PASS；Mathlib 只读记录（`review/SG28_MATHLIB_DIRTY_READONLY.txt`）；omitted 10719 行（958 在 SG-27 core r2，
  9761 Git-only）；selftest 31 项 PASS。D 版 omitted TSV 原字节存 `release/sg28/review_D1/`。
- review-only D2 `b673901` → core `release/sg28/r2/SingularityLab_SG28_core.zip`（`CORE PACKAGE CHECK: PASS`，
  语义闸 6/16/10/`c4923eb`、562 自包含、6891 成员、132664310 B、`6eff171e…a5e6`；解包 `sha256sum -c` 6890/6890 OK，
  解包树冻结结构检查 PASS 0 失败）。
- 外层 `/home/disk/lean-work/SingularityLab_SG28_review.zip`（**130781445 B，SHA256
  `5675b2b7bdc25d414f276f1db4fbeec19fb2015fbf141e5e2643eff9e259fb93`**），`OUTER PACKAGE CHECK: PASS`；独立回读
  CRC、3 项清单、内层 core 字节、receipt V/N/D 与 FINAL_HANDOFF 绑定全部一致。

P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；H/Old/New 不改。
SG28 即使完成也不闭全局因果、极限曲线、聚焦三触发、完整 C² HP。
