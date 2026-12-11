# 新 G1/G2/G3 最终 V：有界工程准备

2026-11-25 +08。**NOT EXECUTED / NOTES CANDIDATES ONLY。** 本工作只读取既有脚本/真实旧回执及当前声明文件，新增本 notes 与候选/字节回读。没有运行 Lean、lake、leanchecker、validator、source scanner、shell候选、Python候选；仅用 Python AST 解析两个候选的文本语法。没有修改生产、root、audit、scripts、HEAD、goal 或三份全局交接。

旧原 ABV 的回执保持原作用域，绝不作为新 V。Stage44 数学/root/type/scan/独立FINAL及源码checkpoint必须由 root 实际完成后，再安装/核对新脚本与新消费者，在同一个最终源码提交运行。

## 最小复用结论

既有 `scripts/sg_abv_final_verify.sh`、`sg_abv_final_support.py`、`sg_abv_final_integrity.py` 已有完整物理隔离与真 rc 链条，不应重新实现包复制、kernel negative-control 或 fresh 机制。新候选以相同流程为基础，仅替换新数学门与固定新消费者，并加显式运行契约。原六项消费者仍保留作原 ABV 回归，**不把它们当新 G1/G2/G3 覆盖**。

候选建议安装位置：

| notes-only 候选 | root 后续可安装位置 |
|---|---|
| SG_TIDAL_FINAL_V_VERIFY_20261125.sh.txt | scripts/sg_tidal_final_verify.sh |
| SG_TIDAL_FINAL_V_SUPPORT_20261125.py.txt | scripts/sg_tidal_final_support.py |
| SG_TIDAL_FINAL_V_INTEGRITY_20261125.py.txt | scripts/sg_tidal_final_integrity.py |

候选已经是完整文本，仍须 root 自己审阅；不是运行过的验证器。SHA清单在 `notes/SG_TIDAL_FINAL_V_CANDIDATES_SHA_20261125.json`。

## 新契约及旧假设的替换

1. 显式 40位 V 为新运行 CLI 参数，必须等于真实 HEAD；**没有固定旧 HEAD、旧 root closure 数、旧常数数或旧对象 SHA**。新计数均从本次实际源码闭包/build/global axiom 输出计算。
2. 新数学门为 `invoking_root_has_accepted_G1_G2_G3_math_and_independent_review`。这是 invoking root 的已完成数学验收声明；脚本不从 prose 猜数学已闭，不借原 ABV readiness 报告。
3. 新 readiness 固定为 `notes/SG_TIDAL_FINAL_READINESS_20261125.md`，在 V 受跟踪且字节等于 V blob。
4. 新 only-root 消费者为 `audit/TidalFinalGoalCheck.lean`，新实际 proof-dependency 审计为 `audit/TidalFinalDependencies.lean`。两个文件都要先由 root 写定并验收；使用现有 comment/string-aware tokenizer 独立检查只有 `import SingularityLab`，之后实际在隔离树中执行。
5. mandatory readiness artifacts 至少包括 Stage44 report、其 actual public inventory、N_FROZEN、G1mathcloseout、现文献矩阵，全部受跟踪并纳入实际 source manifest。root 若另生成最终文献表/数学closeout、Stage44独立审查三件套，可在安装前把这些真实路径加入两 Python 候选一致的 `READINESS_ARTIFACTS`；应先审阅再一次源码提交，不能运行中修改清单。
6. `RUN_CONTRACT.json` 在实际 source_binding_pre 中独占写出，绑定 V、数学门、新消费者、mandatory artifacts 的实际 SHA、作用域。外部只读结构检查从该文件重核，不依赖遗留进程环境。
7. formal frozen N 源 `SingularityLab/Geometry/C2TidalHPBranchTotal.lean` 必须仍为 `19fb471820acd4152e79c5ec107388a525738cd956606df1173806ec2e06996f`。这项固定来自本 goal 的明确冻结合同，**不等于复用旧 proof-object 结果**。
8. 新默认隔离目录为本项目 `.lake/tidal-final-isolated-$TAG`，避免写其他工程；独占创建，拒绝复用。git clone 使用 --no-hardlinks/无 alternates/去 remote；只复制 `.lake/packages` 为真实物理新文件，`cp -a --reflink=never`，检查 inode 不共享与 symlink 不逃逸；不复制项目 `.lake/build`。
9. 锁仍是本项目 `.lake/sg08r_verify.lock`，`sg08r_harness.sh` 持有整次运行；不同时启动其他 scoped/final check。八字段 STEP_MANIFEST 的 PID/真 rc/实际起止时间和唯一 log/header/trailer/exclusive directory 合同保持。
10. 锁定 Lean4.33.1/Mathlib0df444，先 `lake build --no-build Mathlib`；该 gate 失败立即停止，绝不跟一个可触发 Mathlib rebuild 的命令。cold 自身 build 后 source/proof artifacts 前后 SHA 证明依赖未变，实际 build log 必须 MathlibBuilt=0、actual root source closure 每个自有模块都 cold Built。
11. 所有旧 negative fixtures 仍是隔离受跟踪历史反例，保持原逐项 exact reason/真实非零rc/非基础设施失败 gate；负 kernel .olean 在隔离树之外的 negbuild，局部 LEAN_PATH 仅用于该单进程，不污染整根 fresh。
12. 新消费者与 actual dependency check 加两步，原29变成31步。全根命令保持 **`lake env leanchecker --fresh SingularityLab`**，不能换模块捷径、抽样或只新文件。只读 external integrity 报告和 stdout 始终写在封闭 run 目录之外。

## 本次必须实际执行的消费者语义

- TidalFinalGoalCheck 应实际调用 G1 的 actual six matrix 判据、同实际平面波的固定方向分离/负矩阵/真实共轭与平行 null nongeneric；平面波不能替代 G2。
- 实际调用 frozen N 的五 branch（原三支加时间对偶）有限端点与 same-S/I NewFixed⇒N。
- 对唯一 fixed Gate.G2Strict.S/I 同时消费 H/N、实际 TL/NL 两族各非空、实际完整 nonzero null 负L1Ric/负矩阵、¬NewFixed、严格逆失败；重新直接调用新一般总定理提取实际最大 G/D 和有限未取到 upper OR lower，不能只 `#check` 一个未用包装。
- 原 BounceWindow.actual_goalWitness 正向 weakening 仍需实际消费。
- TidalFinalDependencies 应按 declaring module 递归 type+value，包括 private/off-prefix 常数，查实际 target 的传递 proof deps：new matrix、ALLMix、literal primary core、五支/dual、具体 G2 消费者确实可达；不从源码字符串或 import 出现推断 actual proof edge。实际失败必须 Lean command 抛错并给真rc，不能只打印 PASS。

这两份 Lean 文件由 root 编写/检查；本工程准备没有伪造它们，也不认为 mandatory 路径存在就完成数学。

## 31 个真实步骤

```
source_binding_pre
toolchain_pre
lexical_scan
iso_clone
iso_packages
iso_binding_pre
iso_nobuild_mathlib
iso_cold_state
iso_lake_build
iso_build_facts
iso_primary_check
iso_primary_dependencies
iso_a3_repair
iso_goal_witness
iso_bounce_goal
iso_tidal_consumer
iso_tidal_dependencies
iso_global_audit
iso_global_audit_facts
neg_null_chord
neg_weighted
neg_false_dep
neg_sorry_axiom
neg_kernel_build
neg_kernel_check
iso_leanchecker_fresh
iso_tree_clean
source_binding_end
iso_binding_end
dependencies_end
toolchain_end
```

actual global audit 保持遍历整个生产根声明的 type/axiom closure，仅 propext/Classical.choice/Quot.sound。所有计数与 hash 由本次回执重算。失败 prefix 和新隔离树保留，不删旧结果，不同目录补行 PASS；任何重跑必须新 tag + 新 ISO。

## root 后续最小命令

下面仅为方案文本，**未在本工作执行**。只在 Stage44 独立验收完成，三新 script、两新 Lean audit、readiness 与 mandatory artifacts 已一起提交且所有源字节等于该提交后运行：

```bash
TIDAL_SOURCE_COMMIT="$(git rev-parse HEAD)"
bash scripts/sg_tidal_final_verify.sh tidal_final_20261125_r1 "$TIDAL_SOURCE_COMMIT" notes/SG_TIDAL_FINAL_READINESS_20261125.md
```

run 活跃期间冻结 production/root/audit/scripts/readiness/mandatory artifacts/HEAD。普通三notes可依项目规则增量交接，但不提交改变 HEAD；不能改本次绑定的 Stage44 report/库存/最终ready等文件。丢失 observation handle 先查实际 FINISHED/STEP_MANIFEST/锁/进程，不重启。最长 fresh 期间 root 可每≤60秒做只读状态更新；不要第二个 validator 排队。

## 旧回执的实际历史时间，非新估计保证

旧 run `logs/abv_final_20261124_r1` 对原V=`53eac5fa70a546c9e3fce3d862a55fcb0cbbe4e7` 的真实29步全部rc0；其中 cold own build 1031秒、fresh whole root 2495秒、物理依赖复制114秒、旧primary dependency audit91秒、global audit49秒、dependencies_end41秒。旧589模块、12702常数/9722public、1125 source items等仅历史，绝不可放进新 expected counts。

本次新代码更多，新运行时间只能由其实际 manifest 给出；旧日志 body/metadata 均保持不可改。每步 argv与真实rc由新 run 重新记录。

## 尚未关闭的 V

本 notes 和三候选不构成新 V 回执。Borde1987 primary 仍 UNKNOWN/PRIMARY_ACCESS_OPEN，不能借正式kernel验证的PASS把文献量词填成已核对，也不能由单线固定方向分离宣称全局实例超出该原文。只有 root 对全部 G1/G2/G3/V 条件各有真实回执才可标总goal完成。
