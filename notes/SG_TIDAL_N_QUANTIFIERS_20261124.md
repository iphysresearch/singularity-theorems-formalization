# G3：同一初始数据上的 N 量词候选与证明接口

2026-11-24，Asia/Shanghai。首次本轮 clock 实读为 `2026-11-24 15:05:34 UTC`。读取时 HEAD 为 `3a9e0312e2cda9e3eac3c5b4fb03b7345f3b49e8`；父任务正新增 pulse 子块。本报告绑定 [读取清单](../logs/tidal_n_quantifiers_readback_20261124.json)，不是新 Lean 回执。**G1/G2/G3/最终 V 均保持 OPEN。N 尚未冻结为生产定义。**

本轮只读生产源码、已有报告和回执，仅新增 notes/logs；没有运行 Lean、lake、leanchecker、validator，没有修改生产、audit、scripts、HEAD、锁或旧回执。下列新名称是具体实现建议，均不是已经存在的公开 Lean 声明。

## 1. 推荐的最小结构

把几何入口作为同一实际时空 S 的显式索引 d，而不是把所有入口合取：

```text
InitialData S :=
  compactHypersurface (D : C2EmbeddedCompactSpacelikeHypersurface S)
| futureTrappedSurface (D : C2EmbeddedFutureTrappedSurface S)
| pastReconvergingCone (p : X)
    (hrec : S.C2PastConeAreaReconvergenceAllFrames p)

N S d := WholeLineMix S ∧ BranchBudget S d
```

未来光锥与过去陷俘面由 `revC2 S` 上对应入口导出；无须在 compact 分支上合取它们的预算。几何索引 d 含实际嵌入载体、原锥顶或原全部生成线的几何性质，不含共轭、焦点、退出、因果核心、不完备或端点结论。

共同 H 保留：四维、连通、原 chronology、每条实际最大非零因果测地线的原 genericity，以及这个 d 的实际几何入口。可用已有 `C2HPIsChronological` / `C2HPCausalGenericAntisym` 与其已证字典，或相应 C² 版本。genericity 不放入 N，也不能用 N 的定义取代 H 的全称 genericity。

`BranchBudget S (compactHypersurface D) := True`。这是充分性链条允许的真实最小选择：`C2EmbeddedCompactSpacelikeHypersurface.contradiction_of_HP` 只需同 D、四维、chronology、全部最大因果线共轭；它不消费法向 Ricci、expansion、完整法线或曲面焦点假设。超曲面的未来 horismos 属于同一 carrier、其紧性及 inner trapped set 已经证明。

这不删掉 `WholeLineMix` 对所有完整测试线的量词。p.538 核心仍需要全部最大因果线的共轭结论；只验证初始载体的法线不能替代它。

## 2. 完整全线：逐线保留 scalar OR matrix

令 `L*=200π`，`χ*=tidalUnitRampCutoff L*`，`ω*=2(L*+2)`。这些数和函数在任何 Jacobi 方程求解前固定。一般实现可把固定 `χ,ω` 作为整个新规范的参数，但不能逐线从已求出的 Jacobi 解反选试探空间。

设 `Neg6Null S γ I a b` 为以下实际数据的存在：`a<b`、`Icc a b⊆I`、实际平行 null frame `(γ′,l,e₀,e₁)` 在 I 上，以及

`∃c : TidalSix→ℝ, cᵀ tidalSixMatrix(S.tidalA γ e,χ*,a,b,ω*) c < 0`。

不提供 Jacobi 场或共轭结论。frame 的 geodesic、parallel、null、cross、orthonormal 字段全部是现有实际几何谓词，不能以未定义的 screen provider 代替。有限段连续性由 C² 曲率和实际 parallel fields 保证，积分不是未验证的缺省零值。

类时版本 `Neg6Timelike` 使用实际 unit timelike γ 的**三维**平行正交法标架 e，取其前两方向的真实 `2×2` 主块 `K₂=(S.tidalA γ e)|{0,1}`，对同一六函数矩阵要求负值。物理场嵌入三维法空间为 `(W₀,W₁,0)`。不要求 null 极限附近第三个 unit normal 连续；只需选取的二维正定子平面连续，逐条补成三维 frame。这个选择正好与 G2 的 near-null 开性路线兼容。

具体推荐量词为：

```text
WholeLineMix S :=
 (∀γ, S.IsSpacetimeGeodesic γ univ →
      (∀t, S.C2TimelikeAt (γ t) (vel γ t)) →
      (∀t, S.gA γ (vel γ) (vel γ) t = -1) →
        PlateauAverageNonneg (S.ricA γ)
        ∨ ∃a b, Neg6Timelike S γ univ a b)
 ∧
 (∀γ, S.IsSpacetimeGeodesic γ univ →
      (∀t, S.C2ConeAt (γ t) (vel γ t)) →
      (∀t, S.gA γ (vel γ) (vel γ) t = 0) →
        PlateauAverageNonneg (S.ricA γ)
        ∨ ∃a b, Neg6Null S γ univ a b)
```

unit timelike 限制是明确的仿射规范，不是遗漏非 unit 测地线：在充分性证明中先从实际最大 G/D 的恒定负能量构造 `γ(s)=G(s/μ)`，`μ=sqrt(-g(G′,G′))>0`，然后拉回真实共轭点。`SG31Focus.c2ActualTimelikeFocusing` 已经使用相同规范化及 `conjugateScaleProps`。也可以定义覆盖所有非 unit TL 的版本，但须把 `Neg6Timelike` 定义成显式 rescaled-curve 条件，不能直接声称现有 unit frame 存在。

这里选择 full-line scalar 条件，旧 null half-line 条件经已有 theorem 推出它。新条件**不**要求每条 null 线的 scalar 半线平均继续成立，因此可容纳目标负 L¹ Ricci 光线。全线积分负不能单独替代负矩阵；目标线还须交付同线实际矩阵证书。

## 3. 曲面分支：同一两支法向丛和真实 Robin 边界

对实际 D，量词遍历 **全部** `q : S.c2NormalDirectionSet D.carrier`。这是已构造的紧归一化无序两支法向方向总空间；不是选一支、选有限条样例线或只选靠近目标 null 的法向。

记

`γq=D.fixedScaleNormalGeo q`，`Dq=D.fixedScaleNormalDom q`，
`θq=D.fixedScaleExpansion hdim q<0`。

初速度使用已经构造的 `fixedScaleNormalMap q`。推荐：

```text
SurfaceBudget S D := ∀q,
  S.IsSpacetimeGeodesic γq univ →
    PlateauFocusingBudget 2 (S.ricA γq) 0 θq
    ∨ Neg6SurfaceRobin S D q
```

**univ 是 antecedent，不是最终定理假设，也不是擅自把实际 Dq 设成 ℝ。** 在完备性反证中，由 `fixedScaleNormalGeo_maximal_future_null` 和 `C2IsCausallyComplete` 推出实际 `Dq=univ`，再触发预算。这与旧 `SpacelikePatch.HasNullFiniteBudget` 的 guard 一致。若改成“只要未来半线完整就必须有预算”，则旧 `NewFixed` 不能从其现有全线量词推出它。

`Neg6SurfaceRobin` 可取以下完全显式定义：存在实际局部 carrier chart、实际 C¹ null normal extension ell，ell 在 q 的值等于这个固定尺度初速度；存在实际正交切标架及适配平行 null frame，取它们读出的

`Bq = chiMat S σ ell u₀ u`，`tr Bq=θq`。

在 `[0,B]⊆Dq`（B>0）上用预定的一端 cutoff

`χΣ(u)=1−F(u)`，`h=(1,cos(ω*u),sin(ω*u))`，

`φ_(m,i)(t)=χΣ(t/B) h_m(t/B)e_i`，

其中 F 是已明确构造的 normalized smooth step，不由 Jacobi 解选择。φ 在 B 为零，在 0 可非零。矩阵条目取

`MΣ_ij = ∫₀ᴮ [⟨φ′i,φ′j⟩−⟨Kφi,φj⟩]dt + ⟨Bq φi(0),φj(0)⟩`，

并要求 `∃c,cᵀMΣc<0`。这里 **加 Bq=χ，等价于减 II**；`SG32Bridge.weingarten_secondFF`、`chiForm_eq`、`b0EqChi` 已固定此符号。实际 `SG34Spec.surfaceIndex` 也明确是曲线 index 加 `chiForm`，不可把边界项丢弃或改号。

N 内允许选择实际 chart/frame 的存在，但不允许提供 Jacobi 解、det-zero、焦点或“能构造类时连接”字段。应证明不同真实重叠 chart、同尺度 normal extension 和正交切基下负性相容；矩阵更换基采用实际平行 frame 的常值正交变换。scalar 分支完全不依赖这种选择。

实现顺序可先落地只含 scalar budget 的 `SurfaceBudgetScalar`，以后用 OR 扩充到 Robin 六函数；两者都能与全线新矩阵条件组合成真正的三个入口定理。旧 half-average 通过 scalar 左支即可推出新条件，**不必**强行证明旧平均推出这个特定六维 Robin 矩阵为负。

## 4. 光锥分支：保留原全部生成线和锥顶

原入口是 `S.C2PastConeAreaReconvergenceAllFrames p`：对每个 S-future nonzero null v，读取实际过去射线

`γv=S.maxGeo p (-v) 0`，`Dv=S.maxDom p (-v) 0`，

以及原所有合法初始 null frames。不能改成存在一条再会聚光线。`C2PointConeTrigger.C2PointConeAreaReconvergingWith` 的面积和 theta 是实际角向初值族构造，要求从 0 到 b 的面积正、某 a 处 theta>0、b 处 theta<0；并非未绑定的矩阵场。

最小且可执行的选择有两种，推荐第一种减少不必要全称：

1. 对每个原 v，用实际 null-frame 存在定理固定一个初始合法 frame；用给定 all-frames reconvergence 证明，在这同一 frame 的实际角向面积上选出一对 a,b，令 `t₁(v)=b`、`θ₁(v)=c2PointConeTheta(...,b)<0`。这是从原几何输入选负 expansion 截面，不从未来焦点或 Jacobi 解的零点反选试探空间。选取函数可以非连续；紧性使用实际退出的开性，不需要选取函数连续。
2. 较强、实现更直白的版本：对每个 v、每个合法初始 frame、每个实际域内正面积且 theta<0 的 t₁ 都要求下面预算。旧条件确实推出它，但它不是最小量词。

对第一种选择，定义

```text
ConeBudget S p hrec := ∀v, C2ConeAt p v → g(v,v)=0 →
 S.IsSpacetimeGeodesic γv univ →
   PlateauFocusingBudget 2 (S.ricA γv) (t₁ v) (θ₁ v)
   ∨ ∃B>0, Neg6Null S γv Dv 0 B
```

γv 是 S 中过去向线，在 `revC2 S` 中未来向；curvature 和实际仿射参数不变。`Neg6Null` 本身不要求未来方向。scalar 分支由旧两侧 half-average 的过去方向取得；实际 time-orientation reversal 与 `s↦−s` 的重参数不能混为一谈。若改用 `revC2 S.maxGeo`，须调用已有 `revC2_maxGeo_domain_eqOn` 证明实际域与曲线对应，不能靠选择函数的定义等号。

矩阵右支的左端必须是**锥顶 0**，右端 B>0 且 `[0,B]⊆Dv`。已有 `c2_null_pair_of_tidalSixMatrix_neg` 取 a=0，输出实际 `IsConjugateAlong γv Dv 0 t`，正好能进入原锥顶退出链。任意 `[a,b]` 上的一对点共轭，如果 a>0，不能据此声称锥顶 p 与后端共轭或后端属于 I⁻(p)。

另一条允许的未来扩展是从实际角向截面 A(t₁)、P(t₁) 取 `B₁=P A⁻¹`，构造该截面的 Robin 矩阵，再证明它产生**锥顶**共轭。这需要从实际角向 Jacobi 初值推导完整边界传递，不能把 A、P、B₁ 作为任意独立控制数据；当前推荐的 anchored-0 右支避开这项新增义务。

## 5. 从 N 到端点的充分性链

以下是待形式化的证明顺序，不是已有总定理回执：

1. 最终定理只假设同 S 的 H、d、N。作反设 `hcomplete : S.C2IsCausallyComplete`。
2. 对任意实际最大 G/D 和非零未来因果速度，**此时才**得到 `D=univ`。恒能量将其分成 timelike/null；TL 显式 unit normalize。
3. 按该条线的 scalar OR matrix 选择：scalar 使用 `SG31Focus.c2ActualTimelikeFocusing` / `c2ActualNullFocusing` 及 H 的该条线 generic；null matrix 使用已经证明的 `c2_null_pair_of_tidalSixMatrix_neg`；TL matrix 需新增三维法空间中的二维负场消费者。得到 `C2AllCausalGeodesicsConjugate` **作为定理结论**。generic 不能只检查那些走 scalar 左支的样例线，因为原 H 仍量化全部实际最大因果线。
4. compact 分支：直接 `D.contradiction_of_HP hdim hchr hconj`，或显式构造同 carrier 的 inner future trapped set 再入原 p.538 core。没有法向预算。
5. trapped-surface 分支：guard 被满足，scalar budget 或 Robin negative matrix 推出实际曲面 Jacobi screen 退化与 `C2FocalTimeCertificate`；用 `C2FocalTimeCertificate.chron_after_specified_b` / `.mem_ifut_after_specified_b` 在实际最大域任意指定焦后 b 构造从同曲面出发的真实类时连接。不能用单纯点共轭跳过曲面边界。
6. 每个固定尺度法向退出后，结合 `exists_fixedScaleNormalGeo_to_efut`、实际 C¹ flow 连续依赖、`C2EmbeddedFutureTrappedSurface.exists_finite_regular_normal_cover` 与 `c2_isCompact_EFut_of_exits`，得到紧 horismos / inner trapped set。新预算不保证 R(q) 连续或统一有界；**不必**把统一 R 塞入 N，实际退出的开性和紧有限子覆盖能产生共同包络。
7. past-cone 分支：每个原生成线的 scalar预算或 anchored矩阵产生锥顶共轭；在 revC2 中由实际焦后 timelike constructor 得到该线退出；`c2_isCompact_pointEFut_of_chron_exits` 加真实全部方向覆盖，得到 S 中 past trapped singleton。保留原 all-generators，不换一个有利锥顶。
8. 用 `c2_hp1970_causalCore_primaryCurves`、已证 primary/PW endpoint 与 trapped-set 字典、时间对偶得 False。此处没有外供 global-core 参数。
9. 获得 `¬C2IsCausallyComplete` 后使用已有 `c2_exists_incomplete_end`，输出实际最大 G、实际最大 D、非零未来因果速度及未取到的有限 IsLUB **或** IsGLB。不能把这个上下端二择一改写成纯未来不完备。

既有曲面 `uniform_fixedScale_focal_of_complete` 和 `uniform_fixedScale_exit_of_complete` 仍消费 pointwise `C2RicciConvergence`，不能直接声称接受 N。应复用其实际 normal/Jacobi/post-focal/coverage 构造，新增有限预算消费者。类似地，当前 `c2_chron_exit_of_reconverging` 仍用 pointwise Ricci；不能把它当作已完成新 ConeBudget 入口。

## 6. 旧 NewFixed⇒N：可复用的真实声明

比较应写成同一 smooth S 的 lowering `S.toC2`，并固定同一个适用 d：

```text
P07PlusSpec.NewFixed S → ∀d : InitialData S.toC2, N S.toC2 d
```

这是 curvature 比较；d 已提供同一真实几何载体。若同时要把旧 `HFixed S` 的存在式几何入口转换为新的 faithful embedded d，还须独立建立 carrier adapter，不能把旧局部 patch/存在性自动当成 `C2EmbeddedCarrierChart` 的 image equality。

| 比较环节 | 已存在的实际 Lean 声明 | 复用边界 |
|---|---|---|
| 旧 frozen 基线 | `P07PlusSpec.NewFixed`、`HFixed` | 定义保持原样；New 是 TL plateau ∧ null two-sided half plateau |
| TL 全线 scalar 左支 | `TimelikePlateauAverage`；`toC2_isSpacetimeGeodesic_iff`、`toC2_gA`、`toC2_ricA` | 旧条件测试所有 complete future TL，故涵盖 unit 子族；C² cone/future 字典仍须显式封装 |
| null 全线 scalar 左支 | `NullHalfLinePlateauAverage.nullPlateauAverage` | 证明半线到全线，不要求 L¹；再用同 S 的 lowering |
| 曲面 scalar 左支 | `SpacelikePatch.hasNullFiniteBudget_of_halfavg`、`trappedSurfaceFiniteBudget_of_halfavg`；`plateauFocusingBudget_of_halfAvg` | 旧 smooth patch 版本已闭；对新 C² fixedScale q 可直接用真实 complete null γq、θq<0 和同 ricA，补一个 C² wrapper，不需从 smooth patch 搬载体 |
| 光锥 scalar 左支 | `nullHalfLinePlateauAverage.reconvergingFiniteBudget`；`ForwardHalfPlateauAverage.plateauFocusingBudget` | 旧 theorem 是 smooth、真实 point-source J、univ guard；新 actual-area 版本在所选 t₁ 直接用同 half-average，不能声称既有定义就是新的 C² 定义 |
| past 预算 | `NullHalfLinePlateauAverage.rev`；`twoSidedHalf_ricA_comp_affine_iff`；`forwardHalf_ricA_comp_neg_iff` | 两个方向、每个起点均保留；只用 forward at0 不足 |
| scalar 窗口正仿射尺度 | `indexCost_comp_affine_pos`、`plateauFocusingBudget_comp_pos_iff` | `r_c=c²r(cs+b)`，theta 变为 c theta，R 对应 cR；必须 c>0 |
| 实际沿线与初值一致 | `toC2_covDA`、`toC2_riemA`、`toC2_parallelAt_iff`、`toC2_isParallelAlong_iff`、`toC2_isJacobiAlong_iff`、`toC2_timelikeFrame_iff`、`toC2_nullFrame_iff`、`toC2_matrices` | 仅同一 S.toC2、同 curve/frame/J，既无第二个时空也无任意 C²→smooth 升级 |
| 共轭结论一致 | `conjugateBridge` | smooth ↔ S.toC2；不等于一般 C² 对象可升格 smooth |
| 旧 finite-budget 三支框架 | `HPFiniteBudgetTrappingCondition`、`hpTrappingCondition_of_halfavg`、`hawking_penrose_finiteBudget`、`hawking_penrose_finiteBudget_witness` | 已明确 compact 支无 normal budget；这些 smooth 总 theorem 要 scalar 全线条件，不能直接消费新 matrix OR |

`NewFixed⇒N` 的每个 OR 都走 scalar 左支，不需要旧平均推出某个固定六维负矩阵。严格逆否定则需要 G2 的**同一 S、同一 d** 满足 H、N，并有完整 null 的实际 L¹ 负总 Ricci。单线 abstract K、plane-wave 控制、独立 witness 均不能证明严格弱化。

## 7. 必须新增的公开接口

建议按以下可验收粒度实施，名字为拟议：

1. `c2_timelike_pair_of_finiteTidalMatrix_neg`：unit TL 的实际完整三维法 frame；允许使用其中二维真实正定子平面的有限负矩阵；从 actual normal point-source IVP 与 index Picone 构造真实 Jacobi pair，无外供 J。
2. `c2_surface_focal_of_plateauBudget`：实际 fixedScale q、同 carrier 的初始 shape，scalar budget →实际 surface focal/index certificate。Mathlib 矩阵 `exists_det_zero_of_plateauBudget` 已有，所缺是 C² shape/Jacobi/SG34 包装。
3. `c2_surface_focal_of_robinSixMatrix_neg`：同 q、实际 χ=-II、预定一端 tests →focal certificate；证明 Robin Picone/矩阵恒等式、实际初值 A0=I/P0=χ，保留 longitudinal k 分量的正确 bridge。
4. `c2_vertex_conjugate_of_plateauBudget`：实际 cone angular family、t₁ 正面积与真实 theta、finite budget →锥顶 0 共轭。现有 smooth `conjugate_of_finiteWindow_null_along` / `exists_conjugate_of_pointBudget_along` 提供精确数学模板；新增 C² 包装不能把目标结论当字段。
5. 曲面与锥预算的 post-focal exits/compactness wrappers；均须沿用实际最大域，actual-domain continuity 和全部方向 coverage。无 uniform-window 假设。
6. 同 S 的 future/null/TL、chronology、generic 与 carrier adapters；现有 lowering 的 metric、time field、geodesic、Ricci 字典足以支撑，但此次 `rg` 未找到现成名为 `toC2_*Cone/Chron/Generic` 的公共 wrapper，故不能登记为已闭。
7. finite six 矩阵的正仿射尺度、平行 frame 常值 O(2)、screen quotient representative、time-reflection covariance。正尺度时区间端点随 `t=cs+b` 变，K 变为 c²K，实际 index 乘 c；新的全线负性不应依赖 arbitrary dt-normalization。反射须证明 χ*(1-u)=χ*(u) 和三谐波的系数相位变换，不能只写“显然”。
8. `c2_allCausalGeodesicsConjugate_of_complete_mix`、三支/对偶/总 theorem、`newFixed_toC2_implies_N` 及同 d 的严格性消费者。生产根 root-only 消费者须实际走 matrix 路径。

当前 G1 null 消费者只给 point-point conjugacy；不能用它冒充第2/3项。新 N 定义没有任何 allConj、focal、core、exit 或 endpoint 字段；这些仅出现在待证明消费者的结论中。

## 8. G2 S³ 双门候选对 compact 支的覆盖评估

具体模型见 [同一模型报告](SG_TIDAL_G2_MODEL_20261124.md)。选择同一个穿孔 R⁴ 开域连通分量 Ω、同一实际度规 g、同一 `Σ₀={t=0}` 的 compact S³ carrier。**在该索引上，N 恰好只剩 WholeLineMix。** 因此不应无故要求所有 Σ₀ 法向未来半线、所有别的 trapped surface 或所有别的锥顶也满足预算。

书面可执行路线已给出：

* 紧 cosmic slab 上控制实际 Christoffel，得到 `|t″|≤C(t′)²`，即 `|d(log t′)/dt|≤C`。双向 affine complete causal γ 必须使 t 覆盖 ℝ，排除“完整但 cosmic time 有界”的遗漏。
* 每条这样的 γ 穿过两个真实门；在 `dt/ds=c₀` 的初始规范下，紧因果初值集合的门端点映射有唯一目标 fiber。去掉 near-target 邻域后紧集上的实际正最小值定义窄帽 δ，强制**所有双向完整** causal 初始数据近目标 null。
* 在固定有限试探区间中，对实际 geodesic + parallel-frame ODE 做连续依赖；同一负 index 裕量给 null 及邻近 TL 的二维正定平面负场。TL 逐条补成三维正常标架，不把在 null 极限发散的第三向量当连续数据。
* 仿射规范从 `dt=c₀` 转为 TL unit / 任意 null 测试线时，必须证明上述有限矩阵仿射协变；不能沿用目标轴 α=1 的错误尺度。实际目标 clock 已在模型报告固定为 `t′=1/(sqrt2 a)`、`α=1/a`。

这些目前仍是**解析方案**，没有同模型 Lean 的 metric、Ricci、Good 开域、same component、all-gate estimate、N 或 witness 定理。显式 complete TL/null 轴成员与 RicGood→逐条最大因果 generic 也仍需从同一 g 完整形式化。Good 只能用真实 Ricci 的严格负锥定义并证明开/非空，不能把 generic、N 或端点写入开域定义。

保留一个已识别的量词反例风险：候选有从 Σ₀ 出发、对准未来门的 comoving TL，未来方向完整而过去被另一门截断；Σ₀ 处 shape expansion 为零，沿线实际 Ricci 严格负。它不是双向完整测试线，不能从两门全线筛选推出“全部 future-complete normals 也有补偿/负 index”。这个漏洞不破坏上面的 compact 支 N，因为它没有这种半线量词；却会直接破坏把额外 half-line normal 条件无声合取进 N 的证明。未来若选 trapped/cone 索引，必须重新逐条证明所选同一 carrier 的 BranchBudget，不能复用 compact 支的 True。

## 9. 本轮交付状态

新 Lean 定义/定理：0。新 N 生产入口：无。新 Lean 命令：无（遵照独立书面研究范围）。现有定理的验收沿用其各自原回执，本报告没有借用 pulse/root 回执宣称 N 已编译。新增 artifact 的实际 SHA、读取源码清单和 HEAD 见配套 JSON。

可冻结的数学设计是：**逐线 whole-line scalar OR actual finite matrix；同一初始数据的分支预算；compact 分支不附加法线条件；曲面保留 shape Robin 边界；锥保留原全部生成线与锥顶；normal budgets 用 univ antecedent。** 是否采用它作为最终 N，仍待父任务形式化上述消费者并逐项验收。G2 全称估计与真实模型、G3 蕴含/三支总定理、最后 isolated/fresh V 均 OPEN。
