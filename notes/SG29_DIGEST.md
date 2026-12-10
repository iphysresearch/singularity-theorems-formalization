# SG-29 DIGEST

2026-11-09。状态：**已交付并已回审阅；SG29 SCOPED_MATH_ACCEPT；原合同 PENDING_FINITE_CLOSEOUT；流程不能登记完全合规**。交付源点仍是第三次运行 `sg29_run3`（V3 `808b81b`）`FINAL VERDICT: PASS (steps + structure)`；本文件此前"run2 / 打包进行中"的旧说已由本段取代（run2 的 PASS 记录保留，但被脚本修正后继替代）。

- 起点：HEAD `e233885`（SG-28 已封存并交付的合法后继；相对 D `b673901` 只多 notes/logs/history）。
- 历史：本轮最初承诺 13 件 notes（本文件为其中之一），未产出项按"未开始/WIP"记录，不伪造。旧阶段实际逐次快照只覆盖 7 件（HANDOFF/PROGRESS/CROSS/SG29_DIGEST/SG29_AUTOSAVE/SG_29_TYPES/SG_29_REVIEW_PACKET），6 件从未进入快照；该 13 件不冒充当前规则。
- §0 P0：C1 `d84c7ff`（具名 SH null §6 消费目标 + 读数目标，先于证明）→ proof `3ac85e1`（单文件 rc0、build rc0、公理仅标准三公理、proof term 含 `radialChainProps`）→ Expected/closeout `4162cde`（`audit/SG29Expected.lean` 两条 example rc0；`notes/SG29_P0_CLOSEOUT.md`）。
- 主目标 C1：`e6bba03`（`SG29Spec.lean`：`LengthMaxIn`、`threeSplice`、`CornerSurgeryProps`、`MaxForcesProportionalProps`、`GeodesicSpliceRigidityProps`、`MainRoot`），单文件 rc0、0 输出。
- 主目标证明：§4/§5/§6 已证（`be38b6c`、`04de6c2`），主根 `56c86d4`。
- §7 控制全部证毕：§7.1 TL `8f3b147`、§7.1 null `0400baa`、§7.1 真 null 角点 `5a290c2`、§7.2 `f19603e`、§7.3 `f19603e`（规格末项 `0 2`→`0 3` 于提交前修订）。
- 控制 Expected 登记 `be058b2`（7 条 example rc0）。
- 派生工具 `621150a`：`sg29_gen_audit.py`/`audit/SG29Audit.lean`（PASS：296 模块、7613 常量、SG-DEP 14 模块/95 常量/38 正向调用、SG-REG-INPUT 3 目标/57 binder）、`SG29ImportControl`（PASS，93 个禁入模块）/`SG29ImportNegative`（单点失败）、`sg29_identity.py`（git 负控 PASS、dry-run PASS）、`sg29_verify.sh`（`bash -n` OK）、`sg29_package.py`（自检 PASS）、`sg29_outer.py`、`sg29_omitted_logs.py`、`gen_types_appendix_sg29.py`、`sg29_review_diffs.sh`、`sg29_autosave.py`。
- 工具：`scripts/sg29_run_logged.sh`、`scripts/sg29_guard.py`（guard 自检正/反控 rc 符合；空内容在 check 模式也拒绝，已披露为对 sg28 的窄修）。
- 正式验证（交付源点）：`sg29_run3`（V=`808b81b`，run_id `20261109T005532Z-4046444-sg29_run3`）`FINAL VERDICT: PASS (steps + structure)`；396 步 0 偏差；结构 PASS（296/396/296）；`elab_logs_with_error_or_warning 0`；`IDENTITY VERDICT: PASS`；`SG-AUDIT PASS` 296 模块/7613 常量；`SG-DEP PASS` 14 模块/95 常量；`SG-REG-INPUT PASS`；`SG-IMPORT PASS`。
- `sg29_run2`（V=`b93be89`）同为 PASS，但打包阶段发现脚本缺陷并修正（`ff66ffb`/`808b81b`），故交付以 run3 为准。
- 失败保留：`sg29_run1`（V=`096c104`）步骤 FAIL，仅两条 elab warning（`SG29CtlNonlin` 未用 simp 参数、`SG29CtlTwo` 未引用 `hl1`），目录与 console 原样保留。
- 已完成：N3 `aca8172` → N4 `c02a8c8`（审查包合同哈希修正）→ review-only D4 `6105cc1`（重放源 631 / 文档 1256 全 IDENTICAL）→ core（8328 成员、155415784 B、`85033d1e…a85b`）→ outer `/home/disk/lean-work/SingularityLab_SG29_review.zip`（153104010 B、`48bf048f…1ed3`）→ 已回审阅。
- 公理：`mainRoot` + 五个控制 + P0 两条（`#print axioms`）全部仅 `{propext, Classical.choice, Quot.sound}`。
- 审阅后的准确范围：SCOPED_MATH_ACCEPT；原合同 PENDING_FINITE_CLOSEOUT。五项有限缺项：Γ 实际单片 CCPiece 未导出；Γ 的 `LengthMaxIn` 未转移；θ 仅 graph/右支算术式，未给 Continuous/StrictMono 与同 k 速度比例；SH 非线性负控 k=1 由相同函数直接构造，未实际消费 §5；strictC² 双图 Rp 未独立消费强根。工程：1811 项中 1807 匹配、四处不匹配（三 run 漏 SG28 import 正/负回归、omitted 表 772 项实际随包），不写 1811/1811 PASS。比较类准确为有限分片 C¹（逐片非零 future causal）。
- P-03 OPEN（完整 C²HP 主干的数学桥缺口，非仅外部 Mathlib 复核）；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN（非空完整前提包严格性）。历史流程偏差保留，不补造旧 exit。H/Old/New 不改。
