# G2 基础度规草稿：实际穿孔 R⁴ 上的径向 S³ warp

2026-11-24，Asia/Shanghai。首次读取 clock `2026-11-24 15:52:37 UTC`；读取 HEAD `07a95cd582a269e342a62aad1df2ebd6f028d788`，mathlib 锁定 `0df444a360eaa60ab8c11dca51a86af692955474`。本轮只读生产/mathlib，只新增 notes/logs；没有运行 Lean、lake、leanchecker、validator，没有修改生产/root/audit/scripts/HEAD/旧回执。

交付 [唯一 Lean 文本草稿](SG_TIDAL_RADIAL_WARP_20261124.lean.txt) 和 [读时SHA清单](../logs/tidal_radial_warp_draft_readback_20261124.json)。草稿含完整候选 proof blocks，**没有经过 Lean 检查，不进入生产根，不作为闭合回执**。`RadialWarpDraft` 下的名字都是拟议声明；mathlib/项目已有 API 另在下节标明。

## 实际度规和签名

沿用既有 `Minkowski.E4=Fin 4→ℝ`、既有 Pi 范数。显式定义坐标双线性积

`dot(V,W)=Σ_i V_i W_i`，`R(X)=Σ_i X_i²`，`U={X | R(X)>0}=E4\{0}`，`t(X)=log(R(X))/2`。

这不是把现有 E4 的 `‖X‖²` 当成欧氏平方，也没有安装不兼容的 InnerProductSpace 或另换 NormedSpace 实例。实际连续双线性 form 由已有 bounded coordinate product `PlaneWave.cf i j` 的有限和组成：

`E=Σ_i cf i i`，`P_X=Σ_iΣ_j (X_i X_j) • cf i j`。

其实际求值是 `E(V,W)=dot(V,W)` 和 `P_X(V,W)=dot(X,V)dot(X,W)`。于是

`g0_X = (a(t)²/R) • E − ((1+a(t)²)/R²) • P_X`，

完全是 `E4→E4→L E4→Lℝ` 的实际场。没有 Ricci、Γ、geodesic、genericity、N、焦点或端点字段。

取实际时间场 `T(X)=X`。在 X∈U，直接约分得

`g0(T,V)=−dot(X,V)/R`，`g0(T,T)=−1`。

若 `g0(T,V)=0`，则 `dot(X,V)=0`，因此

`g0(V,V)=a(t)²/R · Σ_i V_i²>0`，只用 `a(t)>0`、R>0、V≠0。

对称性从 coordinate dot 对称与标量交换成立。此即项目 `IsLorentzian` 的完整定义要求：对称、一个负向 T、T 正交补正定；无需借助未实现的 R×S³ chart 或先假设逆矩阵存在。gTT 本身不需要 a>0，但 Lorentz 签名需要 a(t)≠0；草稿明确保留正 a 的条件。

几何上记 `d t(V)=dot(X,V)/R`、`P(V)=V−d t(V)X`，则同一实际 form 可代数改写为

`g0(V,W)=−d t(V)d t(W)+(a(t)²/R)dot(P(V),P(W))`。

这说明它对应半径归一化方向的 round-S³ warp 背景；`d t` 等于实际 `fderiv cosmicTime` 以及方向图 `X/sqrt R` 的 actual differential 尚需后续显式 calculus theorem，本轮不把该解释冒充已验收的坐标/导数字典。

## 光滑性仅在实际 U 上证明

R 是坐标二次多项式，故 C∞ 且 U 开。在 U 上 R≠0，锁定 mathlib 的 `ContDiffOn.log` 可用于实际 R，然后除以2。由给定实际 `ha : ContDiff ℝ ⊤ a` 得 a∘t 在 U 上 C∞；两个系数用 `ContDiffOn.div` 及 R/R² 非零证明。P_X 为坐标二次多项式与常值 bounded forms 的有限和，故作为连续双线性 map 值函数 C∞。因此实际 g0 在 U 上 `ContDiffOn`。

草稿的 `metric a ha hpos : LorentzMetric E4` 仅令其 U=穿孔域、g=上述实际 g0，并填入该 ContDiffOn 与签名证明。原点处 Real.log/除法的 total-function 值无几何意义；既未声称原点 Lorentzian，也未声称 g0 在全部 E4 上光滑。

关键锁定声明：

| 现有准确 API | 作用 |
|---|---|
| `ContDiff.sum`，ContDiff/Operations:387 | 有限坐标多项式、map值有限和 |
| `ContDiffOn.log`，Log/Deriv:177 | `hf` 加 `∀X∈U,fX≠0`，仅定义域内 smooth |
| `ContDiff.fun_comp_contDiffOn`，ContDiff/Comp:140附近 | 全线 smooth a 与域内 smooth t 复合 |
| `ContDiffOn.div`，ContDiff/Operations:824 | 域内分母非零 |
| `PlaneWave.cf` / `cf_apply`，PlaneWaveMetric:70/74 | 在原 E4 范数上的真实 bounded coordinate products |
| `LorentzMetric`，LeviCivita:67 | 实际 U、open、g、`ContDiffOn`、pointwise Lorentz 五字段 |

草稿中四维 R=0⇒X=0 用 `Fin.sum_univ_four` 与平方非负完成候选证明，避免引入未核对的欧氏 norm instance。root 正式检查时，较可能要调整的是有限和的 CLM 求值 simp/类型推断；任何 elaboration 修正都需要新实际回执，本报告没有预认通过。

## 实际 open-subtype spacetime 接口

已确认：项目有通用 `LorentzMetric.globalSpacetime`，但它要求 **M.U=univ**；不能拿来包装当前 U。项目目前未查到通用的任意 open-subtype spacetime wrapper。可复制并参数化已通过的 `BounceWindowSpacetime.lean:24–119`，草稿已包含相应实际代码。

构造链为：

1. `Carrier := {X:E4 // X∈U}`，拓扑、T2、SecondCountable 从实际 subtype 继承。
2. `Nonempty Carrier` 用 `ev 0`（坐标基向量，R=1）。**原点不在U**，不能复制 BounceWindow 的 `origin=0`。
3. `isOpen_U.isOpenEmbedding_subtypeVal` →实际 inclusion 的 open embedding。
4. `IsOpenEmbedding.toOpenPartialHomeomorph`（需要 Nonempty）→chart，source=Carrier全体、target=实际U、chart X=Subtype.val X。
5. `OpenPartialHomeomorph.singletonChartedSpace`、`singleton_hasGroupoid` →actual smooth atlas/groupoid，`singletonChartedSpace_mem_atlas_eq` 证明所有 atlas chart 等于此 chart。
6. self transition 仅在 U 上等于 identity；由 U 开取得其在每个域内点的 germ identity，从而 `fderiv=ContinuousLinearMap.id`。不把 self transition 声称为全 E4 的函数等式。
7. `LorentzSpacetime.metric := fun _ _ => metric a ha hpos`，timeField 为实际 `T(X)=X`；metric compatibility 和 time orientation compatibility 通过 self-transition 的实际 identity/fderiv 与 gTT=−1证明。timeField_cont 是 continuous_id 在 U 的限制。

已读到的准确现有接口/位置：

* `IsOpen.isOpenEmbedding_subtypeVal`：Topology/Constructions:389。
* `Topology.IsOpenEmbedding.toOpenPartialHomeomorph`：Topology/OpenPartialHomeomorph/Basic:222。
* `OpenPartialHomeomorph.singletonChartedSpace`、`singletonChartedSpace_mem_atlas_eq`、`singleton_hasGroupoid`：Geometry/Manifold/HasGroupoid:215–237。
* `BounceWindow.self_transition_source/apply/fderiv`：BounceWindowSpacetime:79–94，可逐字更名复制其论证。
* `LorentzSpacetime` 七字段：Spacetime:145；`timeField_compat` 要求变换后两个 timelike 方向的内积严格负，不要求时场向量在任意外部坐标表示下定义相等。
* 已有 `Fact (finrank ℝ E4=4)`：Spacetime:258；smooth→同一 `S.toC2` 用 C2SpacetimeBridgeDefs 的 lowering。

草稿还给 `spacetime_g`、`spacetime_timeAt` 的 same-object 读数形状。后续应补 geodesic/vel/covDA/Ricci 的真实 inclusion-chart 字典，按 BounceWindow 已有 `spacetime_geodesic_iff`、`spacetime_vel`、`spacetime_ricA` 路线，不能直接当成 E4 全域对象。

## 到 G2 具体模型仍缺的义务

本模块只是一项基础背景构造，并非同模型 H/N witness。原 [确定模型方案](SG_TIDAL_G2_MODEL_20261124.md) 的全称义务全部保留：

* 将明确的 a(t)=sqrt(1+4t²ψ(t)) 及 transitions 正式证明 C∞/positive，再实例化本模块；目前草稿是任意实际 smooth positive a 的条件性构造。
* 推导实际 Γ/Riem/Ricci（包括 round-S³ 的 `+a⁻²` 项），实际 radial clock/angular map、目标 null affine clock和 physical screen K。不能从 flat T³/FLRW 或独立 matrix profile 直接指定这些 tensor。
* 实现 Q/L 双潮汐管、各 smooth buffers；证明度规仍 Lorentzian/temporal。Good 只用实际 Ricci 锥负性质定义并证明 open、nonempty、包含整轴及同一 compact S³ collar、same connected component；不把 H/N/generic/端点作为开域字段。
* 在同一实际最终开域保留 Σ₀={R=1} 的 compact embedded spacelike hypersurface。可先用 R 连续、Σ闭、逐坐标有界于[-1,1]、有限乘积 cube compact 证明实际 Pi-topology 下紧性；局部 carrier chart 可用8个 signed-coordinate graph patches。实际 image equality、spacelike tangent、nonempty、最终域同分量保留都须证明，未由 metric 构造自动得到。
* 双门必须覆盖全部双向 complete causal curves，不能漏 cosmic time 有界但 affine complete 的线；完成紧 slab 的实际 connection bound、归一化门端点紧集估计、near-null ODE/physical-index 开性及 TL二维正平面到三维法标架的桥。
* 同一最终 S 的 actual complete TL/null 两族非空、all-maximal causal generic（也包括短最大域）、实际 null Ricci L¹/负总与同线负矩阵；normal-family 非空或plane-wave轴线不替代这些量词。
* 按同一 compact initial carrier 采用 N 的 WholeLineMix；compact 分支不附加不必要的 trapped-surface/cone half-line 预算。未来-only normal 的筛选漏洞依旧保留；不能因两门全线筛选成立就补成全部未来半线条件。
* 最后证明 same-S 的 `¬P07PlusSpec.NewFixed`、G3严格性与各分支消费者，再做最终同提交 clean/fresh V。

新生产 Lean 声明0、生产导入0、运行 Lean命令0。本轮数学交付是实际公式、完整候选代码和精确包装接口，**不更新任何 goal 为 complete**。
