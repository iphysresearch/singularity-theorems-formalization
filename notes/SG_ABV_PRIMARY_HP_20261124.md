**最终状态（2026-11-24）：A/B/V均已实际验收完成。最终源码V `53eac5fa70a546c9e3fce3d862a55fcb0cbbe4e7`；29步/隔离冷build/全根fresh/标准三公理与独立当前字节复核全通过。完整交付 `notes/SG_ABV_FINAL_CLOSEOUT_20261124.md`，实际汇总 `logs/abv_final_receipt_20261124.json`。以下正文为其标注源码阶段的历史快照，其中V未执行/goal ACTIVE不再描述当前状态。**

# 原 HP 曲线类别、曲率字典与几何 Ricci 总定理验收

2026-11-24。数学源码 `5fd9cf1313b80ccc6d4294bece35b267241cf3d5`，分支 `singularity-lab`。

**A = PROVED_PRIMARY_CURVES_GEOMETRIC_RICCI；B = PROVED_GENERAL_GOAL_WITNESS；V = FINAL_OPEN_NOT_PERFORMED。原 A∧B∧V goal 继续 ACTIVE。**

二十个新生产模块、3034 行生产源码、201 条新增展开公共声明全部由同一生产根导出。加 root/audit 共 3114 行。27 项同提交检查全 rc=0、结构完整性 PASS：root 9295 jobs，596 文件源码扫描零发现，原文消费者、旧反证与非空控制、冻结 goal、实际 B 回归、全库 12702 constants/9722 public 的公理闭包仅标准三公理，二十模块 non-fresh kernel 全通过。

回执：`logs/hp_primary_curves_checkpoint/receipt.json`。823 项同源清单 SHA256：`8be11917098aa91f95a3063aecdf4a1f5cfaad523c57e88b5a3387ed5fc77f70`。实际全部命令、真实退出码、HEAD、pre/post SHA 与完整性在该回执和各不可改 run 中。完整源码头、模块 SHA 和实际 Lean 展开的类型/公理：`logs/hp_primary_public_declarations_20261124.json`。消费者：`audit/C2HP1970PrimaryCheck.lean`。

## 公共总定理及全部全局假设

以下公共名称均在 `SingularityLab.Geometry.LorentzSpacetimeC2`。

`c2_hp1970_causalCore_primaryCurves` 消费原曲线类别的 chronology、每条实际最大因果测地线的共轭点对，以及未来或过去 trapped set，推出 False。`c2_hp_noCompactCausalDisconnection` 是相应的原连续曲线类别紧因果隔断不可能定理。

`c2_hp1970_geometric_primaryCurves` 消费原文曲率约定和实际三支几何输入，推出一条真实最大因果仿射测地线，其最大域有有限未取到的上端或下端。冻结的 `c2_hp1970_ricci : S.C2HP1970RicciStatement` 保持原定义，继续无外部 global-core 参数。

共有对象和假设如下；未将完备性保留为最终前提。

1. E 为有限维实赋范线性空间，X 为 Hausdorff、第二可数、以 E 建模的无边界光滑图册；实际 `S : LorentzSpacetimeC2 E X` 提供相容的 C² Lorentz 度规、实际 Levi-Civita 连接、曲率、测地线和时间定向。总定理显式要求 `ConnectedSpace X`、`finrank ℝ E = 4`。
2. `C2HPIsChronological`：任意 x，均无从 x 回 x 的实际 C∞ 严格未来类时连接；包括参数端点的速度也严格类时、指向未来。
3. p538 的 `C2AllCausalGeodesicsConjugate`：对每个实际最大仿射 G/D，若 D 上各处速度非零且未来因果，则 D 内存在有序合法参数及实际共轭点对。D 保持实际非空、开、连通最大域，不预设 D=ℝ。
4. p538 的 trapped set：实际非空、闭、相对于原 smooth chronology 的 achronal 集 Z，且由原连续极限曲线端点关系定义的 E⁺(Z) 或 E⁻(Z) 紧。
5. p544 的 `C2HPUnitTimelikeRicci`：每个点和每个原 (+---) 单位类时向量（无未来方向限制）满足实际 `Ric_HP(v,v)≤0`。`c2_hpUnitTimelikeRicci_iff` 通过实际正尺度归一化、类光极限及过去方向二次齐次性，证明它等价于冻结的全部非零未来因果向量 Ricci convergence。没有额外 NCC 假设。
6. p544 的 `C2HPCausalGenericAntisym`：每条实际最大未来因果 G/D 上存在一个合法参数，使原双重反对称张量非零；量词是 ∀G/D ∃t∈D ∃四个测试向量。不是每点非零、正 Ricci 或选定完整测试族。
7. `C2HP1970AreaInitial` 的三个实际几何分支，详见下一表。

| 分支 | 实际输入 | 原假设公共消费者 |
|---|---|---|
| 闭未来陷俘面 | 同一非空紧嵌入 C² 类空二维载体，其局部图确实参数化该集合；两条不同未来类光法向射线均严格收缩 | `c2_hp1970_closedTrappedSurface_primaryCurves` |
| 再会聚过去光锥 | 同一 p 的全部非零未来类光 v，实际过去生成线是 `maxGeo p (-v) 0`；每个合法初始 null frame 的实际角向 Gram 面积在首 caustic 前由正膨胀变负；真实已共轭情形已证明能恢复该输入 | `c2_hp1970_pastCone_primaryCurves` |
| 紧类空超曲面 | 同一非空紧嵌入三维载体、实际 C² spacelike 图和精确局部像；未增加全局 achronality | `c2_hp1970_compactSpacelikeHypersurface_primaryCurves` |
| 独立时间对偶 | 同一物理载体在 `revC2 S` 为未来陷俘面，或同一 p 的全部未来生成线/全部合法 frame 的实际面积再会聚 | `c2_hp1970_pastTrappedSurface_primaryCurves`、`c2_hp1970_futureCone_primaryCurves` |

后三条原分支消费者使用与总定理相同的连通性/维数/chronology/单位 Ricci/genericity 假设。时间对偶消费者甚至不需要连通性；它们独立导出，不替换或加强原 p544 三选一。`C2HPIsPastTrapped.reverse_c2` 与 `C2HPIsFutureTrapped.of_reverse_c2` 保留实际载体及真实反射曲线。

各有限端点结论均为：∃实际 G、D，`IsMaximalSpacetimeGeodesic G D`，D 上各处速度为非零未来因果，并存在有限实 T，满足 `(IsLUB D T ∧ ∀t∈D,t<T) ∨ (IsGLB D T ∧ ∀t∈D,T<t)`。这不是仅坐标图中止，不是未来端单向结论，也不是曲率爆破。

## 新定义、曲线构造和实际紧隔断证明

`C2SmoothTLPiece` 定义实际 C∞ 曲线及严格未来类时端点。`C2HPTimelikeApproxOn` 直接采用原 p533 脚注：每个紧子区间、任意端点邻域及包含整段像的任意开邻域中，存在真正 smooth timelike 近似曲线。`C2HPCausalCurveOn` 另外要求实际连续性及闭、连通、非空参数部分。没有把 finite-PW 可达性或平滑器当作字段。

原连续极限曲线到 finite-PW 同端点连接，由实际闭局部 log 比较与真正有限严格细分构造。逆向则先证明任意给定开集 G 内的相对端点开放、局部 radial image 控制和真实 push-up，再得到整像留 G 的 PW 类时近似。

C∞ 平滑也由构造完成：连续速度的真实 smooth approximation 加显式小均值修正，积分恢复同端点；紧 phase tube 保持速度严格未来类时；arsinh 两尺度 cutoff 同时控制支撑宽度及 |tχ′|；真实 corner 额外项 χ′(F₁−F₀) 由实际 O(t) 估计控制。强化 smooth arc 把目标端点放在更长真实光滑段内部，保留两外侧开 germ。实际 finite-atlas 和 PW 归纳消费真实拼接定理，未使用零速度重参数化，也未假定 C∞ locus 开。

`c2_hpChronEndpoint_iff`、`c2_hpCausEndpoint_iff`、`c2_hpEFut_eq`、`c2_hpEPast_eq` 和两类 trapped-set iff 给出原关系到冻结关系的实际字典。连续原曲线本人不被宣称等于一条 PW 轨迹。紧隔断转移使用同一 PW 曲线已属于原类，因此保持其本人像上的 hit。只证明 fixed-parameter CompactOpen closure→原脚注；未证明或声称相反方向，而原脚注的端点字典足够这里的原定理。

已验收的双侧链保持同一近极大族、同一超滤、同一实际锚点。实际 positive alignment、测地线唯一性和最大延拓将两侧放入同一 G/D；过去顶点对 D 向下覆盖，未来顶点对 D 向上覆盖。共尾证明仅在给定合法 τ 内用 supremum 和 noLim，不把 D 变成 ℝ。跨锚点实际 properTime 是两侧累计长度之和；任意两顶点间更长类时连接被 mixed no-longer 排除。实际 SG30 共轭变分给严格更长连接，闭合紧隔断矛盾。

## 曲率、Ricci 和 Raychaudhuri 字典

原 PDF SHA：`7ffe5e576b2dd2b6e94772596e000cc45497a5def26518461646dc8edc44b02f`。p533/538/539/540/543/544 均已实际读解码原图；源 image object、JPX 偏移、lossless RGB/PNG 与 decoder SHA 在各 provenance JSON。没有凭损坏 OCR 猜指标。只在 logs 构建独立图像 decoder，固定 Lean/Mathlib 环境未变。

原 p539 为 `2∇_[a∇_b]k_c=k_d R^d_cab`，`R_ab=R^c_acb`。`C2HPConvention` 直接从 −g 的 inverse/Koszul 得到同 Γ 及同实际导数，再从实际 dualCovD 的真实交换子推出 HP(c,a,b)=−projectR(a,b)c；真实 trace 给 `Ric_HP(A,B)=−Ric_project(B,A)`。对角收敛不需要全 Ricci 对称性。

原 p540 的 `k_[a R_b]cd[e k_f] k^c k^d` 从实际 raw product 经通用双重反对称化构造。`hpGenericAntisym_eq_neg_quarter` 证明它等于 −genTensorC2/4；所有四个自由槽及两个中心收缩槽明确。不是把原 genericity 定义成冻结目标的别名。

`c2_raychaudhuri_timelike_hp_four` 和 `c2_raychaudhuri_null_hp_four` 从实际 Jacobi 场、真实 parallel frame、实际矩阵导数与 tidal trace 得到 θ′=−θ²/d−frobSq(shear)+Ric_HP，分别 d=3、2。局部条件显式为真实 frame/Jacobi、沿实际区间 J⊥γ′、合法参数、detA≠0 和实际 optical matrix 对称。没有把矩阵导数、Ricci trace 或 Ray 结论当作假设；这些局部条件没有进入最终 HP 全局定理。

## Witness、控制与独立结果

| 项目 | 状态 |
|---|---|
| A 的曲面/超曲面 carrier nonempty、same-spacetime、精确 chart image | 在实际输入结构显式给出并由后续证明始终保留 |
| compact normalized normal directions、图重叠 trD、C⁰固定尺度、实际连续 expansion/统一 ε、共同 2/ε 界 | 先前已证，继续由根导出；有限 atlas 加 partition-of-unity norm，不把 preferred timeVec 声称为同尺度全局光滑向量场 |
| 光锥所有 v、所有合法 frame 与非空 frame | 实际证明 frame 存在及 frame/chart 不变性；非空非 vacuous |
| 旧 universal-future 与旧 Cauchy/WeakPenrose 反证、Minkowski bowl 控制 | 保留并回归通过；仅控制/反证，不视为真实奇性时空 |
| B 一般目标正向 witness | `SingularityLab.Geometry.BounceWindow.actual_goalWitness : P07PlusGoalWitness`，无参数；同一实际连通四维光滑 Window |
| B 两类完整测试族/同一 TL16 负 Ricci 与补偿 | 两类各非空；实际 ricA(0)=−3 和冻结平均补偿均在同一完整 TL 测试线；类光平均覆盖所有规定测试、起点和两个方向 |
| B Old→New、H∧New→实际有限最大仿射端点 | 原消费者保持；正向 witness 调用 `spacetime_incomplete_endpoint` |
| 旧更强“TL 和 null 都有负 Ricci”证书 | 未在此 NCC 模型上声称；一般 GoalWitness 已足够冻结 B 目标 |
| fixed-parameter CompactOpen 逆向、EFE/曲率爆破/MGHD/SCC/WCCC | 独立未证内容，不作为本 HP 几何 Ricci 主定理输入或结论 |

B 全部 H/Old/New 和 witness 定义未改，范围为已登记光滑 `LorentzSpacetime`。Window 同时落在已有 Tipler 条件的交叠中；贡献是同 H 的 Old→New 严格包含及真实同 S 非空/负 Ricci/补偿 Lean 见证，不宣称产生超出 Tipler 的新适用例或文献优先权。完整 B 数学和对照：`notes/P07PLUS_BOUNCE_GOAL_REPORT_20261124.md`。实际目标常量对旧 provider/control 的传递依赖排除另做审计，不以“未 import”作证据。

## 验证、独立复核与余链

实际运行的主命令是 `lake build SingularityLab`、`lake env lean -DautoImplicit=false audit/C2HP1970PrimaryCheck.lean`、旧 A3/frozenGoal/B/global audit，以及二十次 `lake env leanchecker SingularityLab.Geometry.<new-module>`；全部通过 `scripts/sg_scoped_verify.sh <独占tag> ...` 串行运行。所有源码检查的失败尝试与修正后成功回执保留，未覆写旧 run。当前为 27 项同提交增量验收，不冒充最终 fresh。

独立原完整 goal 审计：`logs/original_goal_fidelity_review_20261124.md`，SHA `0b5a12c5e66f23367b86662574ed217494911edb635c6996e6d6ca3292427dab`；57 文件真实阅读及二十模块 SHA 在 `logs/original_goal_fidelity_source_snapshot_20261124_r2.json`。27 项真实回执独立附录：`logs/original_goal_fidelity_uniform_appendix_20261124.md`，SHA `1b921136ba06f9a5fc0fe826d8554dca22ce339f61b27b6ab094dbda0ab7894c`。旧独立报告及 sign/genericity 原图附录均不改。审计支持 A/B 数学，V 仍未执行。

P-03 的曲面/focal、明确类时连接、全局因果核心和实际最大仿射有限端点，现经忠实 HP 路线闭合。剩余总 goal 工作是同源码 V：传递依赖排除、验证器审查、隔离无项目 cache 干净构建、真实全根 `leanchecker --fresh SingularityLab`、正反控制、最终公理与源码 SHA 回读。仅这些也有真实对应回执后才标总 goal COMPLETE。

这里没有把一般 HP 的“有限上端或下端”称为独立 Penrose 1965 的未来类光结论。该子定理若继续，需要其自己的全局双曲/Cauchy 投影、非紧 Cauchy 假设和未来类光方向证明链。SCC 仍需指定场方程、初值/MGHD、泛性与延拓正则性；WCCC 仍需渐近平坦边界、无穷远和可见性等全局结构。当前无相应完成声明。
