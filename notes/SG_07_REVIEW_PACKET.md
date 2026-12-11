# SG-07 审阅包：实际平面波上的平均曲率条件严格分离（层 2a）

更新日期：2026-10-30（Asia/Shanghai）。状态：**SG-07 已实施，提交方自审，待外部复核**。任务包（只读）：`/home/disk/lean-work/SingularityLab-SG06-Review-and-SG07-20261030/`
（`SG_07_CC.md`、`SG07_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`、`AUTO_HANDOFF.md`、`HANDOFF.md`、`CROSS_PROJECT_NOTE.md`、`SOURCE_MAP_SG07.md`）。
起点：SG-06 交付 head `4aa74b1207f0aeda107d299f0fd869b310f654e8`（验证源码 `219717766f5bdb5227f6c769ba67967ac2f9abac`，交接提交 `089e0d0`），工作区干净，三锁未变。
验证源码点与最终运行见 §8；交付 head 见 ZIP 注释与 `DELIVERY_README_SG07.md`。

## 0. 完成范围（一句话）与未完成范围

在原 `LorentzMetric`/`LorentzSpacetime` 框架内真实构造四维 Brinkmann 平面波 `S = PlaneWave.spacetime controlP contDiff_controlP`
（`g = −2du dv − H du² + dx² + dy²`，`H = controlP(u)(x²+y²)/2`，单全局图，时间定向 `τ = ∂_u + ½(1−H)∂_v`），并证明
`planeWave_curvature_pair_strictness`：`S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage ∧ ¬S.NullRicciConvergence ∧ ¬S.TimelikeRicciConvergence ∧
¬S.RicciConvergence`，外加全 ℝ 真实最大类时线 `γT` 与 null 线 `γN`、`γK`（`ricA γT 0 = ricA γN 0 = −1`），`γK` 各点非 generic，`¬S.CausalGeneric`。
Ricci 由构造所得 Γ/`riem`/`ricci` 计算（`ricci_eq : Ric_z(V,W) = q(u)VᵘWᵘ`，任意 V,W）；所有全线测地线的 `u` 仿射由实际 LC 方程推出（`u_affine`）；
两个平均条件对**全部**真实全线测地线成立（不只手选曲线）。负对照 q≡−1：两个平均条件都失败。

**未完成（如实登记，本轮不尝试）**：含 genericity 的完整曲率包严格性（层 2b）与完整奇异性前提包严格性（层 3）。本例**已证明不 generic**，
也未证明 chronology、`HPTrappingCondition`、因果完备等；不能作为“满足 HP 全部前提”的例子，也不用来否定已证 HP 根。不称新物理、真空或标准正能量物质解
（q 可负，NEC 型条件点态失败）。未证所有初值测地线全局存在（不需要：平均谓词是对已存在完整测地线的全称命题）。

## 1. 约定（核对实际代码）

- 坐标：`Minkowski.E4 = Fin 4 → ℝ`，本轮读作 `(0,1,2,3) = (u,v,x,y)`，**不是** Minkowski 的时间优先读法（只共用类型）。
- 度规：`PlaneWave.g q z = g0 − H q z • cf 0 0`（`PlaneWaveMetric.lean:84`），`g_apply`：`−H VᵘWᵘ − VᵘWᵛ − VᵛWᵘ + VˣWˣ + VʸWʸ`；`cf a b = mul.bilinearComp (proj a) (proj b)` 为真 CLM。
- LC：原 `LorentzMetric.Γ`（Koszul 公式 + 求逆，`LeviCivita.lean`）；曲率原 `riem x u v w = DΓ(u)(v,w) − DΓ(v)(u,w) + Γ(u,Γ(v,w)) − Γ(v,Γ(u,w))`，
  `ricci x v w = trace(u ↦ riem x u v w)`（`Curvature.lean`），即 `R(A,B)C = ∇_A∇_B C − ∇_B∇_A C − ∇_[A,B]C`、`Ric(V,W) = tr(A ↦ R(A,V)W)`。
- 时空：`LorentzMetric.globalSpacetime`（`PlaneWaveMetric.lean:46`）输入仅 `U = univ`、度规、连续类时场；`metric := fun _ _ => M`，`timeField := fun _ _ => T`；
  兼容性由 `chartedSpaceSelf_atlas`（atlas 只有 refl）与 `transition refl refl = id` 证得。不含任何曲率/测地线/平均字段。
- 未来性：`IsFutureVec x v ⟺ g(τ(x), v) < 0`（`isFutureVec_iff`）；`vel G = deriv G`（`vel_eq`）；`ricA G t = q(Gᵘ(t))(Gᵘ′(t))²`（`ricA_eq`）。

## 2. 合同逐项映射（`SG07_MATH_CONTRACT.md`）

| 合同条目 | Lean 实现（`SingularityLab/Geometry/…`） | 说明 |
|---|---|---|
| §1 显式 H 与 g，真 CLM | `PlaneWaveMetric:78 H`、`:81 g0`、`:84 g`、`:71 cf`、`:86 g_apply` | `H = q(z 0)(z 2²+z 3²)/2`；g 为 CLM 组合 |
| §1 对称、C∞ | `:91 g_symm`、`:134 contDiff_H`、`:141 contDiff_g` | `ContDiff ℝ (⊤:ℕ∞)` |
| §1 τ、g(τ,τ)=−1、正交补平方和、IsLorentzian | `:95 tau`、`:102 g_tau_tau`、`:105 g_tau_left`、`:110 g_self_of_perp`、`:117 isLorentzian_g` | `g(τ,w)=0 ⇒ g(w,w)=(wᵘ)²+(wˣ)²+(wʸ)²`，非零 w 严格正；直接匹配 `IsLorentzian` 定义 |
| §1 τ 连续/光滑 | `:144 continuous_tau`、`:148 contDiff_tau` | |
| §1 LorentzMetric / LorentzSpacetime / 单图封装 | `:165 metric`（U=univ）、`:46 LorentzMetric.globalSpacetime`、`:176 spacetime` | 不改 Minkowski；封装无曲率字段 |
| §1 最终 q = controlP | `PlaneWaveAverage:73/78`、`PlaneWaveControls:315` | 直接用 SG-06 `MatrixODE.controlP`，未重实现 |
| §2 逆度规矩阵 | `PlaneWaveMetric:152 gMat`、`:156 ginvMat`、`:159 gMat_mul_ginvMat` | 坐标矩阵乘积 = 1（Γ 识别本身走 Koszul 配对，不依赖该矩阵） |
| §2 H 的真偏导、Dg | `PlaneWaveCurvature:40–55 Hu/Hx/Hy/dH`、`:126 fderiv_H`、`:130 fderiv_g`、`:135 fderiv_g_apply` | `Dg_z(w) = −dH_z(w)·du²`，经 `hasDerivAt_line` 与一维链式法则 |
| §2 实际 Γ 识别（原 Γ 定义，不另填字段） | `:157 g_Γ_eq`（原 `LorentzMetric.g_Γ`）、`:165–196 Γ_apply_zero/one/two/three`、`:198 Γ_eq` | 与基向量配对后求分量：`Γᵘ=0`、`Γᵛ=(H_u aᵘbᵘ + H_x(aᵘbˣ+aˣbᵘ) + H_y(aᵘbʸ+aʸbᵘ))/2`、`Γˣ=H_x aᵘbᵘ/2`、`Γʸ=H_y aᵘbᵘ/2` |
| §2 Γ(A,∂v)=0、轴上 Γ=0 | `:214 Γ_ev_one`、`:218 Γ_axis` | |
| §2 实际曲率与 trace，Ric=q(u)VᵘWᵘ | `:253 fderiv_Γ_apply`（原 Γ 的 fderiv）、`:272 riem_eq`、`:284 ricci_eq` | `riem` 闭式（q′、q″ 与 ΓΓ 项相消）；trace 经 `LinearMap.trace_eq_matrix_trace` 与 `Pi.basisFun` 归约到四个对角项；任意 V,W |
| §2 首选图及任意 atlas 读取 | `PlaneWaveGeodesic:44 spacetime_metric`、`:64 met_ricci`、`:69 spacetime_ricci`、`:59 met_g_apply` | |
| §3 u 仿射（只以真实完整测地线为输入） | `PlaneWaveGeodesic:85 isGeodesic_of_spacetime`（原 `IsSpacetimeGeodesic.chart`）、`:99 hasDerivAt_deriv_u`（`Γᵘ=0`）、`:109 u_affine` | `∀s, G s 0 = c s + b` 且 `∀s, vel G s 0 = c`；两次 `is_const_of_deriv_eq_zero` |
| §3 RicA = c²q(cs+b) | `:127 ricA_affine` | |
| §3 c≠0 / c=0 两支，两条全称平均条件原类型 | `PlaneWaveAverage:42 twoSidedHalf_ricA`（c≠0：`twoSidedHalfPlateauAverage_comp_affine_iff`；c=0：`twoSidedHalfPlateauAverage_of_nonneg` 于恒 0）、`:61 plateauAverage_ricA`（`plateauAverageNonneg_of_continuous`）、`:66/:69`、`:73 controlP_timelikePlateauAverage`、`:78 controlP_nullHalfLinePlateauAverage` | 对任意满足双向半线条件的光滑 q 成立；锥假设未被使用；c=0 平行 null 分支未被排除 |
| §4 三条曲线：导数、geodesic、maximal | `PlaneWaveControls:45–56 vT/vN/vK/gamT/gamN/gamK`、`:75 deriv_line`、`:82 isMaximal_line`、`:89–93 isMaximal_gam*`、`PlaneWaveGeodesic:137 isGeodesic_axisLine` | 参数域 `univ`，经原 `IsMaximalSpacetimeGeodesic` |
| §4 γT g=−1 未来；γN/γK 非零 null 未来；τ 配对 −1、−1/2、−1 | `:154 gamT_timelike`、`:162 gamN_null`、`:170 gamK_null`、`:118/121/124 g_tau_v*` | 未来性来自实际 τ |
| §4 原点负 Ricci、¬NCC/¬TCC/¬RicciConvergence | `:221 controlP_ricci_vN`、`:225 controlP_ricci_vT`、`:229/236/242` | ∂_u 为实际未来非零 null，∂_u+½∂_v 为实际未来 timelike |
| §4 负值由真实完整曲线实现 | `:179 ricA_gamN`、`:182 ricA_gamT`（=q(s)），总定理含 `ricA γ* 0 = −1` | |
| §4 非 generic（实际潮汐/genTensor） | `PlaneWaveCurvature:279 riem_ev_one`（R(a,b)∂v=0）、`PlaneWaveControls:191 covD_ev_one`（∂v 沿任意曲线平行）、`:195 tidalForm_vK`、`:199 genTensor_vK`、`:207 gamK_not_generic`、`:211 not_causalGeneric` | 未用 Ric(∂v,∂v)=0 判断 genericity；对任意光滑 q 成立 |
| §4 总定理 | `:315 planeWave_curvature_pair_strictness`、`:345 exists_spacetime_curvature_pair_strictness` | |
| §4 q≡−1 负对照 | `:265 halfQ_negOne_le`、`:271 not_forwardHalf_negOne`、`:277 not_plateauAverage_negOne`、`:290 negOne_not_nullHalfLinePlateauAverage`、`:301 negOne_not_timelikePlateauAverage` | 真实完整 γN/γT，`ricA ≡ −1` |
| §5 冻结 | `review/SG07_IDENTITY_CHECKS.txt` | 旧 2222 名打印类型不变、旧模块曝光不变；root 只增 import；既有模块仅 `NullHalfAverage` 注释改动 |
| §5 审计 | `audit/SG07Audit.lean`、`audit/SG07ImportControl.lean`、`audit/SG07ImportNegative.lean`、`scripts/sg07_verify.sh` | 见 §8 |

## 3. 首修（`REVIEW_AND_NEXT.md` §4）

1. 文献表“二者一般互不蕴含”→“尚未建立精确蕴含或等价关系”（`notes/SG_06_REVIEW_PACKET.md` 文献表 FG2011 行，带“SG-07 首修”标注）。
2. `Geometry/NullHalfAverage.lean` 中 `NullPlateauAverage` 注释收窄：本路线不能由该全线下界取得任意起点所需半线下界（标量非蕴含 `fullLine_not_forwardHalf`），
   两个退出仍用半线版；该标量控制不否定实际时空更弱的退出/HP 定理。只改注释（身份检查判为 documentation only）。`HalfLineHP` 总注释原已有 “this route / scalar” 限定，未改。

## 4. 改动清单

- 新增 5 模块（1070 行）：`Geometry/PlaneWaveMetric`（183）、`PlaneWaveCurvature`（294）、`PlaneWaveGeodesic`（149）、`PlaneWaveAverage`（84）、`PlaneWaveControls`（360）。
- 既有库模块：`Geometry/NullHalfAverage.lean` 注释；根 `SingularityLab.lean` 只增 5 行 import。旧数学定义与证明未改。
- 审计/脚本：`audit/SG07Audit.lean`、`SG07ImportControl.lean`、`SG07ImportNegative.lean`；`scripts/sg07_verify.sh`、`gen_types_appendix_sg07.py`、`sg07_identity.py`、
  `sg07_package.py`（均由 SG-06 版本复制改参数）、`sg07_review_diffs.sh`（新，生成 diff/重放记录）。旧审计、旧脚本未改。

## 5. 严格性分层（结论）

| 层 | 内容 | 状态 |
|---|---|---|
| 1 | 标量/矩阵：`controlQ`、`controlP`、`controlKP`（SG-05/SG-06） | 已证（历史） |
| **2a** | **实际时空纯曲率条件对**：同一实际 S 上两平均条件成立而点态 NCC/TCC/full Ricci 失败，且有真实完整类时/null 测地线 | **本轮已证**（`planeWave_curvature_pair_strictness`） |
| 2b | 再加 `CausalGeneric` 的完整曲率包 | **未闭**；本例 `¬CausalGeneric`（已证），不能用于 2b |
| 3 | 再加 chronology 与 `HPTrappingCondition` 的完整奇异性前提包 | **未闭**；本轮未尝试 |

## 6. 文献对照（本轮实际读取范围，非穷尽新颖性调查）

| 来源 | 读取范围 | 用途与对照 |
|---|---|---|
| Harte–Drivas, *Caustics and wave propagation in curved spacetimes*, PRD 85 (2012) 124039，arXiv:1202.0540（abs 页列 v3；读取 `https://arxiv.org/html/1202.0540` HTML，SHA256 `233ec45461240b5abb4affcb5fb82127a9ea0fb10eb1bbebf6b8a21f444adbef`；PDF `e1252133567a3ad43ccd74801b6a9c154485a9c19ec5070c0f159ef459954eba` 已下载未解析） | §II.1 式 (5)–(8)（pp-wave 度规、`∂_v` 零且协变常值、`R_uiuj = −½∂_i∂_jH`、`R_uu = −½∇²H`）；§II.2 式 (9)–(15)（Brinkmann 平面波 `H_ij(u)xⁱxʲ`、`R_uu = −Tr H`、共形平直例 `R_uu = 2h²`、NEC 说明）；§III.2 开头至式 (42)（`ℓ_a ż^a` 守恒、`u` 作仿射参数、`z̈ = Hz`） | 文献 `ds² = −2du dv + H_lit du² + |dx|²`；本合同 `H_lit = −H_q = −q(u)(x²+y²)/2`，即 `H_ij = −(q/2)δ_ij`，`R_uu = −Tr H = q`，与 Lean `ricci_eq`（`Ric(∂u,∂u)=q(u)`）一致；本例两种约定（Wald `R_ab = R_acb^c`；本库 `tr(A↦R(A,V)W)`）给出同一 `R_uu = q`。Lean 证明不依赖文献公式；`u` 仿射由本库 LC 方程独立推出 |
| Fewster–Galloway arXiv:1012.6038v3 | 本轮未重读（SG-06 已读 Thm 5.1/5.2 及 Remarks） | 仅首修措辞：与 SG-06 条件的精确蕴含/等价**尚未建立** |
| Tipler 1978、Chicone–Ehrlich 1980 | 未读（APS 页面此前被拦截） | 不以二手介绍补成精确条件桥 |

任务包 `evidence/plane_wave_design_check.py`（精确有理多项式设计检查）cc **未运行、未导入**；Lean 结果全部由本库定义证明。本例与 `controlP` 平均性质的结合是本任务的推导设计，
不声称文献已证明本库平均谓词、genericity 或奇异性结论。

## 7. 未闭项（最新）

- 层 2b（加 genericity）与层 3（完整奇异性前提包）严格性；本例不 generic，不能闭合二者。
- 平面波例的 chronology/因果完备性/陷获面/Einstein–物质解释（本轮合同明确不需要）；所有初值测地线全局存在性未形式化。
- 依赖初始膨胀的更宽半线下界（FG2011 (5.4) 型）、最优性/QEI；与 Tipler、Chicone–Ehrlich、FG2011、FK2020 条件的数学桥；C²；光锥文字与 `IsReconvergingDir` 完整等价；
  单中心/全中心转换；一般无 edge 推广（沿用 SG-06 未闭清单）。

## 8. 验证（最终运行 `logs/sg07_run1/`）

- 验证源码点 `b33b3445db8951cced36c1c6315ab86c84b1d478`（`RUN_INFO.txt`：`git_head` 同此，porcelain 只有当次日志目录未跟踪）；运行 2026-10-30T13:42:22+08:00 – 14:01:37+08:00；
  `scripts/sg07_verify.sh sg07_run1`（由 `sg06_verify.sh` 改参数），**`RUN VERDICT: PASS`**；`EXIT_CODES.txt` 121 行，其中 114 条真实命令退出码全部符合期望，其余为覆盖/诊断判据行。
- 环境：Lean 4.33.1（`819816b2`）、Lake 5.0.0；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，`dirty=1` 为既有已披露草稿；三锁未改（身份检查 configs diff 为空）。
- 构建：`lake build --no-build Mathlib` 0；`lake build SingularityLab` 0，**0 Built**，1 条 `Replayed FlowSmooth` 提示（增量构建，模块已在开发 checkpoint 构建；8808 jobs 非新重建模块数，非隔离重建）。
- 模块覆盖：导入闭包 101 库模块 = 源文件集合；102 次逐模块 `lake env lean -DautoImplicit=false`（含根）全部退出 0，0 个日志含 error/warning。
- 审计 `audit/SG07Audit.lean`：`SG-AUDIT PASS`（102 模块，3176 常量含 private/生成，2420 公开条目；**全部公理闭包 ⊆ {propext, Classical.choice, Quot.sound}，无例外，无 axiom 声明**；日志无 `sorryAx`）；
  `SG-ELISIONS`：107 个公开常量默认打印含 `⋯`，101 为证明参数，6 为深层截断（深层打印已记录），`pp.proofs` 后 0 遗留；
  `SG-DEP PASS`：层 A 219 常量（5 个 SG-07 模块除严格性陈述外全部常量，含生成项）不触及 10 个禁止常量（点态 `RicciConvergence`/`TimelikeRicciConvergence`/`NullRicciConvergence`/
  `ricciConvergence_iff_timelike` 与 6 个点态⇒平均比较捷径）；层 B 严格性陈述不触及 6 个比较捷径；16 个正对照（Minkowski 比较证明确实用捷径、严格性根含 `NullRicciConvergence`、
  平面波结果实际绑定 `g_Γ`/`ricci`/`genTensor`/`u_affine`/SG-06 仿射桥等）通过；`SG-DEP-PRIVATE PASS`；`SG-AUDIT-LOCAL PASS`（审计源 22 常量）。73 条具名 `#print axioms` 全部白名单内。
- 回归：未改的 `audit/SG06Audit.lean` 在 SG-07 库上 `SG-AUDIT PASS`/`SG-DEP PASS`/`SG-DEP-PRIVATE PASS`/`SG-AUDIT-LOCAL PASS`；SG-06 单模块 import 正/负对照通过；
  SG-07 import 正对照（只导入 `PlaneWaveAverage` 即见两平均定理，`PlaneWaveControls` 不在闭包）与负对照（严格性根为 unknown identifier，恰在第 10 行）通过；
  `Chain.noConfusion` 无省略；autoImplicit 负对照恰在两处目标失败；SG-04 预期失败恰停在 genericity 目标；禁项扫描 115 文件 0 发现；源码 pre/post 哈希一致。
- 类型附录 `notes/SG_07_TYPES.md`（`gen_types_appendix_sg07.py` 由 `logs/sg07_run1/audit.log` 生成，退出 0）：5 个新模块 195 条公开条目（169 theorem、26 def；
  其中 `LorentzSpacetime.ricA.eq_1` 为既有名称的方程引理在新模块内实现）。
- 身份 `review/SG07_IDENTITY_CHECKS.txt`（`sg07_identity.py`，**PASS**）：configs 与 SG-01…SG-06 审计/控制文件 diff 为空；既有库模块仅 `NullHalfAverage` 判为 documentation only；
  根只增 import；SG-06 的 2222 个公开名称打印类型全部不变、无缺失，新增 194；相对 SG-06 与 SG-05 审计的单模块可见性 0 违例。
- diff：`review/SG07_SOURCE_DIFF.patch`（4aa74b1 → 验证源码点，代码/审计/脚本/配置/指令）可重放，见 `review/SG07_DIFF_REPLAY_CHECK.txt`；`review/SG07_DOCS_DIFF.patch`（notes/history）。

## 9. 证据边界

- 本地增量构建（不清缓存、不 `lake update`、不重建 Mathlib），**不是**隔离重建；审阅方需在同锁环境自行复验。
- 跨项目：只读任务包 `CROSS_PROJECT_NOTE.md`（GG14、VII07 报告由任务包作者读取）；cc 未读取/运行/写入其他工程，未共享 `.lake`。
- 未 push、未上传、未建 Proposal、未 Submit/Confirm；未读凭据、未访问账户 API。
