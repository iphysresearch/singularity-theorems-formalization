# SG-15 审阅包说明（REVIEW PACKET）

对应 V=`a386722a46ae05402cff55d927ce9548ea57c4d2`（run `sg15_run1` 内 `RUN_INFO.txt` 的 `git_head`；工作区运行前干净）。
任务书：`/home/disk/lean-work/SingularityLab-SG14-Review-and-SG15-20261102/SG15_CONTRACT.md`；合同行号索引 `notes/SG15_CONTRACT_INDEX.md`；摘要 `notes/SG15_DIGEST.md`。
基线 D=`33ed2679057489385a9b4f1ce67ca90dcccf0cf5`（SG-14）；起点 HEAD `33070d3`（post-seal，合法后继，保留未 reset）。

## 1 唯一科学目标与结论

在任意 C∞ 四维实际时空 `S : LorentzSpacetime E X`（Hausdorff、第二可数、时间定向）与独立 `T : StressTensorField`（其结构无 `ricci` 字段，从不由 Ricci 定义）上，
以完整 Einstein 方程 `S.EinsteinEquation T κ Λ`（每个 atlas 图、每点、全部 v w）为前提：

1. **实际 metric trace**（任意 E、任意 chart 点）：type-I 本征标架 `TypeI.IsFrame G B b ρ p` 下
   `LorentzMetric.formTrace G B = −ρ + Σ pᵢ`（`TypeI.IsFrame.formTrace_eq`）。证明经由 `LinearMap.trace_eq_matrix_trace` + 真实逆 `G⁻¹(B bₐ) = cₐ bₐ`，
   不是 Euclid 对角和（对照旧 `trace_neq_diagSum`）。
2. **全方向 Ricci 读数**：`Ric(v,v) = D(α²−Σβ²) + Σ κ(ρ+pᵢ)βᵢ²`，`D = κ/2(ρ+Σp) − Λ`（`TypeIFrame.ricci_quad`），前提仅完整 EFE + 旧 `ricci_eq_traceReversed`。
3. **点态必要充分压力判据**（覆盖任意因果/类时向量，不只 b₀）：
   `NEC ↔ ∀i ρ+pᵢ≥0`；`SEC ↔ ρ+Σp≥0 ∧ ∀i ρ+pᵢ≥0`；`κ>0` 时因果 Ricci 收敛 `↔ D≥0 ∧ ∀i ρ+pᵢ≥0`；null Ricci 收敛 `↔ ∀i ρ+pᵢ≥0`（任意 Λ）。
4. **一般 S、任意 T（不输入 type-I）**：单位 SEC ↔ 任意 timelike SEC；`κ>0` 时物质 NEC ↔ `NullRicciConvergence`（任意 Λ）；
   精确门槛 `Λ ≤ κ(T(u,u)+tr_gT/2)` ↔ `RicciConvergence`（任意 κ、Λ）；Λ=0、κ>0 时 SEC ↔ Old；κ≥0、Λ≤0 时 SEC ⇒ Old（仅充分）。
5. **逐点 type-I frame**（无全局光滑/连续要求）下：Old ↔ `∀x [D≥0 ∧ ∀i ρ+pᵢ≥0]`；NCC ↔ `∀x ∀i ρ+pᵢ≥0`；NEC/SEC 全局 iff。
6. HP1970 p539–540 约定代数字典 + 一条闭合应用 `hawking_penrose_matterSEC`。

## 2 合同逐项映射

| 合同条目（行号见索引） | 声明 | 说明 |
|---|---|---|
| §1 完整 EFE（L12） | `S.EinsteinEquation`（旧）；`einsteinEquationAt_iff_hp` | T 独立结构；κ>0 只在需要处作为假设 |
| §1 物质 NEC（L13） | `MatterNEC`/`MatterNECAt` | 每点每非零 future null k：`T(k,k)≥0` |
| §1 物质 SEC（L14） | `MatterSEC`/`MatterSECAt`；`MatterSECUnit`/`At` | 全 timelike 版；单位版与任意版的等价 `matterSECUnitAt_iff`/`matterSECUnit_iff_matterSEC` |
| §1 Λ 门槛（L15） | `LambdaThreshold`/`At` | 每单位 future timelike u：`Λ ≤ κ(T(u,u)+tr_gT/2)` |
| §1 定义不得偷目标（L16） | 审计 `#sg15_dep_check` (1)(2) | 23 定义 + 8 控制数据不达 `ricci`/`ricciForm`/`scalarCurvature`/`einsteinForm`/EFE/收敛/generic/chronology/trapping/HP/任何 SG-15 定理 |
| §2 真 type-I 基（L19–21） | `TypeI.IsFrame`（g00/g0i/gij/T00/T0i/Tij） | `Module.Basis (Fin 4) ℝ E`；仅基上读数，无 trace/二次型/判据字段 |
| §2 逐点选择（L22） | `TypeIFrame`/`TypeIFrameAt` | 无连续性、无 frameBundle、无可平行化假设 |
| §2 实际 trace（L23） | `IsFrame.formTrace_eq`、`TypeIFrame.traceT_eq` | 真实逆 + 基下矩阵迹 |
| §2 任意 v 读数（L24） | `decomp`、`IsFrame.metric_quad`、`IsFrame.stress_quad` | `v = frameVec b α β`；`G(v,v)=−α²+Σβ²`，`B(v,v)=ρα²+Σpβ²` |
| §2 任意 E / 真实 S（L25） | 所有上述 lemma 为任意 E；chart 级 `TypeIFrame.*` 为任意 `e he y` | 未停在固定 E4 对角矩阵；E4 只用于 §4 控制 |
| §3 Ricci 公式（L28–31） | `IsFrame.ricci_quad`、`TypeIFrame.ricci_quad` | D 定义同合同 |
| §3 点态四条（L34–37） | `nullPos_stress_iff`、`timelikePos_sec_iff`、`causalPos_ricci_iff`、`nullPos_ricci_iff` | 均双向 |
| §3 必要性见证（L38） | `IsFrame.null_witness`（b₀+bᵢ 非零/null/同锥，`cone_same`）、`IsFrame.boost_witness`（l>1，`G=1−l²`） | 压力符号仅由 **timelike** boost 取得，不假设 null 量词；门槛 null 方向经旧 `ricciConvergence_iff_timelike` |
| §3 一般 S 五条（L41–45） | `matterNEC_iff_nullRicciConvergence`、`lambdaThreshold_iff_ricciConvergence`、`matterSEC_iff_ricciConvergence`、`ricciConvergence_of_matterSEC`、`ricciConvergence_iff_typeI` 等 | 一般桥审计排除 type-I（不缩小范围）；`Λ≤0` 仅充分，未被写成 iff 或必要 |
| §3 一条 HP 应用（L45） | `hawking_penrose_matterSEC` | 旧 `hawking_penrose_classical_witness`；H 共同项显式；结论对任意 S |
| §4 A（L48） | `minkowski_typeI_control`、`minkowski_old_via_typeI`、`minkowski_lambda_pos_old`、`minkowski_trace_crosscheck` | κ=Λ=1 全 EFE；ρ=−1、p=1、trace 4、D=0；Λ=1>0 时 SEC 与 Old 同真 |
| §4 B（L49） | `exp_ricci_eq`、`exp_scalar`、`exp_EFE`、`exp_zero_energy`、`exp_line_ricci`、`exp_not_ricciConvergence`、`exp_not_lambdaThreshold`、`matterSEC_not_implies_old` | 实构造 Ric=3g、Scal=12、**所有 chart** 完整 EFE；零应力 SEC/NEC 真；完整单位 comoving 线 Ric=−3 |
| §4 C（L50） | `TypeI.stressA_control`、`TypeI.stressB_control`（+ `stressAT`/`stressBT` 作为实际 Minkowski 常应力场） | diag(1,−1,−1,−1) 与 diag(0,−1,1,1)；真实 trace −4/1；b₀、null b₀+b₁、unit √2b₀+b₁ 真实读数；未称 EFE/H |
| §4 D（L51） | `kappa_zero_NEC_control` | 旧 negDtT、κ=Λ=0、全 EFE、NCC 真、物质 NEC 在实际 null kN 失败 |
| §4 控制接真类型（L52） | 上述全部经 `TypeI.*` / `Matter*` / `RicciConvergence` 真实谓词 | 无“文字数值 + 独立 linarith”式控制 |
| §5 约定翻译（L55–59） | `HPConvention.trace_eq/scalar_eq/einstein_eq/efe_iff/unit_iff/timelike_iff/convergence_iff/sec_iff/effective_efe_iff/effective_sec_iff`、`einsteinEquationAt_iff_hp` | `tr_{−G}=−tr_G`（真实逆）、Scal_HP=Scal、Ein_HP=−Ein、(3.6)↔`T(u,u)+tr_gT/2≥0`、`T_eff=T−(Λ/κ)g` |
| §6 PASS 全项（L62） | 见 §5 下文“验收对照” | 全部具备 |
| §7 冻结与证据（L67–76） | 见 §7 | 138/138 旧模块 blob 不变、root +5 imports |

## 3 Ric_HP = −Ric 的处理（合同 L56 的机械说明）

本库不能构造反号 `LorentzSpacetime`（签名固定），所以字典在**同一切空间**上以代数式给出：
`g_HP = −g`、`Ric_HP = −Ric`、`T_HP = T`（同一 covariant form）、`tr_HP T = −tr_g T`、`Scal_HP = Scal`、`λ = Λ`。
其中 `g(t,t) = −g_HP(t,t)` 与 `tr`、`Scal`、`Ein_HP = −Ein`、以及 (3.4)/(3.6)、(3.9) 的符号翻转都由 Lean 证明（见上）。
`Ric_HP = −Ric` 本身是 HP 的**曲率约定**（Riemann/Ricci 收缩的符号选择），**不是**由 `g ↦ −g` 推出：常数反号度规不改变 Levi-Civita 联络，
因而不改变混合曲率/Ricci 收缩。这条在文件头与本节如实写明，作为约定条目而不是定理。
原文 (3.9) 名“weak energy condition”，按公式是 null Ricci 收敛（NCC）；κ>0 + EFE 后等价物质 NEC——本条经 `matterNEC_iff_nullRicciConvergence` 实际闭合，并与现代 WEC `T(t,t)≥0` 明确区分。

## 4 验收对照（合同 §6）

| 验收项 | 实际 |
|---|---|
| 独立 NEC/SEC 定义 | `EnergyConditions.lean`，只含定义，无 Ricci/EFE/判据/trace 字段（审计 (1)） |
| 单位/任意 timelike 等价 | `matterSECUnitAt_iff`、`matterSECUnit_iff_matterSEC`（真实归一化 `exists_unit_smul`，保持 future） |
| 任意 E 实际 metric trace 与 frame 读数 | `IsFrame.formTrace_eq`、`metric_quad`、`stress_quad`、`sec_quad` |
| type-I 点态与全局必要充分判据 | 4 条点态 iff + 4 条点级 + 4 条全局 |
| 任意 T 一般桥 | 5 条，审计证明不达 type-I |
| 实际 exp 零应力完整 EFE 负控 | `exp_EFE`（`∀ e he y hy v w`） |
| A/C/D 控制 | 均有 |
| 原约定机械翻译 | `HPConvention.*` + `einsteinEquationAt_iff_hp` |
| 一条一般 HP 闭合应用 | `hawking_penrose_matterSEC` |
| 固定期待类型与审计 | `SG15Expected` 60 条精确匹配；`SG15Audit` PASS |

## 5 依赖分层（运行内 `SG15Audit` 的 `#sg15_dep_check`）

- 23 透明定义 + 8 控制数据：不达曲率对象、EFE、收敛/generic/chronology/trapping 概念、HP 定理、任何 SG-15 定理（“定义不偷目标”负对照）。
- 2 个点级几何概念（`RicciConvergenceAt`、`NullRicciConvergenceAt`）：不达 HP 与 type-I 数据。
- 12 条一般桥：不达 type-I、不达 HP 定理（**一般 SEC/NEC 未被 type-I 缩窄**）。
- 36 条 type-I 判据/约定结果：不达 HP 定理。
- HP 应用：不达 type-I 数据、不达面积/半线根（只用 `hawking_penrose_classical_witness`）。
- 控制：不达 HP 定理；exp 直接失败不达一般桥与 type-I iff（独立性）。
- 66 组正对照：基下矩阵迹、真实逆、`cone_same` null/boost 见证、分解、旧 trace reversal、`TCone.smul`、`ricciConvergence_iff_timelike`、经典 HP 根、`(−G)⁻¹=−G⁻¹`、`einsteinForm`、构造 FLRW Ricci、`traceG_self_four`、comoving 线、`minkowski_EFE_gT`、negDt 控制。

## 6 运行与身份

| 项 | 结果 |
|---|---|
| 有效运行 | `sg15_run1`，`FINAL VERDICT: PASS (steps + structure)`；190 步 0 例外；144 闭包模块各 1 条 elaboration、0 error/warning；结构检查 0 失败 |
| 审计 | `SG-AUDIT PASS`（144 模块、4779 常量、3616 公开列出）、`SG-ELISIONS`（156，未解析 0）、`SG-DEP PASS`（226 常量/5 模块）、`SG-DEP-PRIVATE PASS`、`SG-AUDIT-LOCAL PASS`；129 条新声明 `#print axioms` 均标准三公理 |
| 身份 | 138/138 非 root 旧模块 blob 相同；root 仅 +5 imports；三锁/CLAUDE 不变；SG-01…SG-14 audit 不变；旧脚本 0 改动；旧 3449 个不同公开名 0 变化/0 缺失/0 迁移；新增 160；`IDENTITY VERDICT: PASS` |
| 导入控制 | `SG15ImportControl` PASS（仅导 `PrincipalPressure`：type-I trace 与判据可见，`EnergyDictionary`/`ControlData`/`Controls`/`ClassicalHP`/`HalfLineHP` 不在闭包）；负控在 `hawking_penrose_matterSEC` 处失败 |
| 回归 | SG-14…SG-06 审计与期待类型、autoImplicit、generic 期望失败、禁用词扫描均按预期 |

## 7 证据边界（如实）

- 本包为提交方自审，未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。
- 未证明：Hawking–Ellis 全谱型分类；现代 WEC/DEC 百科；高维/双覆盖；C²；与 Tipler/Fewster 等平均条件的精确包含与新颖性。
- type-I 是**压力表达的谱型范围**，不声称所有 Lorentz 对称张量可实正交对角化；一般 SEC/NEC 桥不受其缩窄（审计证明）。
- `a = exp` 控制不称完整/最大 de Sitter，不称全时空因果完备。
- P-07 不变（CLOSED / VACUOUS_STRICTNESS）；**P-07+ OPEN**。

## 8 SG-14 历史记录勘误（合同 L68；不改旧源、不补造日志）

1. SG-14 运行文档个别处写“138 条 elaboration”，实际含 root 为 **139**（见 SG-14 core 内 `src` 与 `notes/SG_14_TYPES.md`）；此处按实际改正，旧 core 文本不改。
2. SG-14 的 226 项 pre/post 快照中 224 项在 core，`logs/sg11r_run4/audit.log`、`logs/sg11_run6/audit.log` 由审查端从原 SG-13 来件精确补足。SG-15 快照口径已改为**只列运行实际读取的输入**（`logs/sg14_run2/audit.log`、`logs/sg13_run1/audit.log`）；SG-14 的这两项历史补充照旧以 SG-13 归档 hash 引用，不并入本包冒充自包含。
3. SG-14 `run1` 被操作者主动中止、无 `FINAL_VERDICT`；其 `ABORTED.txt` 与 console 不在 SG-14 core 内。本次不补造该记录，SG-14 仍以 `sg14_run2` 为唯一有效运行。
