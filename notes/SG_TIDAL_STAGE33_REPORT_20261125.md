# Stage33：实际 C² 协变导数、完整 null 标架与仿射时间方向

2026-11-25 +08。测试 HEAD `94b173931c50a7a636bf1b5773cebace9f203234`，branch singularity-lab。**本有界数学块、生产根、只 import SingularityLab 的实际类型/公理消费者及扫描 PASS。独立复核随后登记。原 A∧B∧V COMPLETE 保持；新 G1 PARTIAL，G2/G3/最终 V OPEN，goal ACTIVE。**

三模块200行13公开声明，累计136模块13241行1463公开声明。不是一次新最终隔离构建或全依赖 fresh 回执。

| 实际源码 | 行 | SHA256 |
|---|---:|---|
| C2AffineCovariant | 66 | `490f90b4de156b371d92c41c399de1f551ae950a2823944ee47ec72885b79b12` |
| C2AffineCausal | 44 | `dc0ebca23b3273969b7e4f5f3078b3f93be238f5df3d42c79f79d9600657d43f` |
| C2AffineNullFrame | 90 | `78d0f13ddca5f92cf4998ed02547f85848cb09530b418ecafd1b0e1cb9b08caa` |

## 新定义/定理与全部假设

没有新曲率控制定义或结论字段。公共名称、实际 Lean 类型、每项全部假设与逐项公理以 `logs/tidal_stage33_public_declarations_20261125.json` 为准；三源均已直接进入生产根。

* `rep_comp_affine` 先给同一固定图内整函数复合等式；`AlongDiffAt.comp_affine` 从原点的实际 AlongDiffAt 推出新点的实际可微性。共同环境是有限维实模型空间、Hausdorff/第二可数的实际光滑图册；此处不需 dim=4、Lorentz 定向或 α≠0。
* `covDA_comp_affine` 需原点实际 CurveDiffAt 和实际 AlongDiffAt；先固定原点的真实 chart，分别对坐标曲线和 rep 场用 HasDerivAt.scomp，再用实际联络速度槽线性，得到 D_s(V∘φ)=α D_t V。`covDA_comp_affine_on` 以实际 geodesic G/D、全 D 上 V 可微和 s∈φ⁻¹D 消费它。局部公式可 α=0，不声称退化曲线为测地线。
* `cone_comp_affine_pos/neg_revC2` 需原 D 全部实际非零未来 causal 速度和新点属于原域逆像；正 α 用原 S，负 α 用 revC2 S。两条 `maximalFuture_comp_affine_*` 再需原实际最大 G/D，调用 stage32 的真实最大域迁移。没有 D=ℝ、完备性、端点或全局因果假设。
* `IsParallelAlong.comp_affine'` 需原实际 geodesic 与实际平行场；前向拉回在 literal φ⁻¹D 上逐点可微且实际 covDA=0。此条可 α=0，不宣称新 geodesic。
* `IsNullFrameAlong.comp_affine'` 需真实 full null frame 和 α≠0。新速度由实际 vel 复合律给出，lhat=α⁻¹l∘φ，ehat=e∘φ；geodesic、parallel_l/e、两条 null、cross=-1、两类正交与正交归一逐项证明。允许负 α 的代数标架，未称其在原 S 中仍未来。
* `tidalA_comp_affine` 从同一 S 的实际 Riemann 多线性与实际速度算出 Khat=α²K∘φ；`ricA_comp_affine` 从同一 S 的实际 Ricci 二次型得 RicAhat=α²RicA∘φ。二式没有输入独立 K/Ric 字段或 frame hypothesis，也未推导积分可积性。
* `IsNullFrameAlong.revC2` 将同一实际 metric/connection 的 full frame 按九项字段重构到 revC2 S。改变时间定向与负尺度重参数分别证明；没有把两个 spacetime 参数的 structure Prop 强制转换。

## 控制状态、消费者与精确边界

所有 α/β、G/D、V、null frame 是明确函数/域数据；可微性、geodesic、parallel、cone 和 maximal hypotheses 各按上述声明要求，未额外假设不存在的 regularity/compactness。α≠0、正/负号是明确参数条件；本阶段不声称它们由定理推出。

`audit/AffineCausalFrameCheck.lean` 仅 import SingularityLab：1463 公开实际类型与逐声明公理、200 examples。新增7例消费 actual-D covDA、full-frame affine、actual K/Ric scaling、正负 α 最大未来曲线，以及负 α 后调用公共 revC2 full-frame 引理。原1450声明保持，独立复核做逐字类型/公理比较。

真实有限积分的正/负尺度、一般 χ 反射、Hω⊗I2 的六矩阵全 congruence 与 |α| 因子仍未由本阶段证明；正 α 新 txt 为 NOT COMPILED。actual quotient/bundle 的更多结构亦未新增。

G2 最终连通载体/同 S 实际完整 TL 与 NL/全部规定曲线 N、G3 的 N 冻结与旧蕴含/三支及对偶端点、新最终文献和 isolated clean/fullfresh V 全部保持 OPEN。单线负矩阵/actual conjugacy 不能替代这些。原 BounceWindow 正向 witness 与旧 A 因果核心回执保持。

## 实际验证命令和失败记录

| run | 实际命令 | 真 rc/结构 |
|---|---|---|
| tidal_stage33_root_r3 | lake build SingularityLab | 0 / PASS，9431 jobs |
| tidal_stage33_consumer_r3 | lake env lean -DautoImplicit=false audit/AffineCausalFrameCheck.lean | 0 / PASS，1463 types/axioms，200 examples |
| tidal_stage33_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/AffineCausalFrameCheck.lean | 0 / PASS，726 files，0 findings |

三 run 都 FINISHED、八字段 manifest 真 rc0、外部 integrity PASS，993 项 pre/post 同一源码 manifest SHA `4ecb661a6b36d1b706dcbd44bd194b7fb534e9adb094dd2b3c2f330ce0ea5f8c`。清单存所有真实类型与公理，允许仅 propext、Classical.choice、Quot.sound。

增量：covariant_r1 PASS；causal_r1 未 open SG40Spec 的 revC2 名字失败，causal_null_frame_r2 中 causal 已 Built、null frame 只有 Matrix/root smul_apply 名字歧义，去掉 open Matrix 后 null_frame_r3 PASS。root_r1/r2 均 PASS，但 consumer_r1/r2 的最后一例尝试直接 change fullframe 跨时空参数失败；加入逐字段公共 revC2 引理并重跑同源码 root_r3/consumer_r3 才验收。全部失败原目录不改，未以某个子目标 Built 冒整 run PASS，未增加新数学假设或调高递归/heartbeat。

## 独立最终有界复核

SUPPORTED_BOUNDED_STAGE33_ACTUAL_C2_AFFINE_COVARIANT_FRAME_TIDAL_CAUSAL_BRIDGES，无数学阻断。review `logs/tidal_g1_stage33_independent_review_20261125.md` SHA `c4dc871c5aecb0d48abce70129ab1990b5e7cb303db890f02b33e93dfc02f8bd`；snapshot SHA `210a70b5c752cea36af6148938bbf8e8037a5ce0d87f67921f2e847e1efdd5b2`；readback SHA `d667ede424ac9134c6a50ff9af4a7ddb38ef92b5881045b76860e1d466d29eef`。绑定追加前 report `220d80141b3ce6152f1af388f7ea77e7a79a4636fc62eb323e29ff40a0c8b8f1`、993项真实源码、1463实际type/axiom与200examples。旧1450记录逐字不变、旧133源码SHA未变。三模块200行/13public和全部范围边界受支持；future affine sixM/negative reflection及全球G2/G3计划排除。
