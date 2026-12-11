# G1 剩余相容性：实际 screen、六系数与仿射反射证明链

2026-11-24，Asia/Shanghai；clock 实读 `2026-11-24 15:35:21 UTC`。初始读取 HEAD 为 `0fcdd0ebef721b72ed3ec1a5472d7a4d7e2c6cd9`。本地 mathlib HEAD/manifest 锁定版本为 `0df444a360eaa60ab8c11dca51a86af692955474`。读时文件 SHA 见 [独占清单](../logs/tidal_compatibility_readback_20261124.json)。

这是可执行的数学/Lean 接口方案，**不是新增 Lean 结果**。本轮只读项目和锁定 mathlib，仅写新的 notes/logs；没有运行 Lean、lake、leanchecker、validator，没有修改 production/root/audit/scripts/HEAD/旧回执。下文拟议新名称均尚未编译。G1/G2/G3/最终 V 继续 OPEN。

## 1. 统一约定与最终变换式

固定实际 C² 时空 S、真实仿射 null geodesic `G : ℝ→X`、实际域 `D : Set ℝ` 和 `S.IsNullFrameAlong G l e D`，`e : Fin 2→ℝ→E`。此结构给出实际 geodesic（D 开、preconnected、nonempty）、实际 parallel fields、null/cross/orthonormal 条件。所有区间都满足 `a<b`、`Icc a b⊆D`。不预设 D=ℝ。

本报告采用**旧基向量在行、新基向量在列**的变换约定：

`e′_j(t)=Σ_i O_ij e_i(t)+ρ_j(t) k(t)`，`k=vel G`。

因此 `K′=Oᵀ K O`。旧 chart-level `LorentzMetric.frameChange` 使用相反索引 `g(e′_i,e_j)`，所以其 O 是这里的 Oᵀ；移植时不可漏一次 transpose。

设 `ϕ(s)=αs+β`，`α≠0`，`D̂=ϕ⁻¹′D`。旧测试区间 `[a,b]` 的新**升序**端点为

`A=min((a−β)/α,(b−β)/α)`，`B=max((a−β)/α,(b−β)/α)`。

令 Rα=Id（α>0）；α<0 时固定

```text
Rω = [[1, 0,      0     ],
      [0, cos ω,  sin ω ],
      [0, sin ω, −cos ω ]].
```

取 `F=Rα⊗O`，其索引为 `TidalSix=Fin 3×Fin 2`，即

`F((m,i),(n,j))=Rα(m,n)*O(i,j)`。

在相同 dimensionless frequency ω、反射对称 cutoff `χ(1−u)=χ(u)` 下，实际几何/基变换的目标统一等式为

`M_new = |α| • (Fᵀ * M_old * F)`。

这里 F 把**新系数**送到旧系数；负性 witness 可取 `c_new=Fᵀ*c_old`。O、Rα、F 都正交，`|α|>0`，因此负六矩阵证书双向等价。若仅换 frame，α=1、β=0、Rα=Id；若仅正仿射，O=Id、F=Id；若仅反射，F=Rω⊗Id。以下各节给出真实几何与积分推导，不能把这个等式作为外供控制字段。

## 2. 任意两个实际平行 null 标架的 O(2) 与切向差

取同 G/D 上两个实际 `IsNullFrameAlong G l e D` 和 `IsNullFrameAlong G l′ e′ D`，dim E=4。由 D 的 nonempty 选 `t₀∈D`，定义常数

`O_ij=S.gA G (e i) (e′ j) t₀`，`ρ_j=−S.gA G l (e′ j) t₀`。

**系数恒定已具备直接原料。** `C2Along.lean:301` 的实际声明是

```text
LorentzSpacetimeC2.IsParallelAlong.gA_const
 (S) (hG : S.IsSpacetimeGeodesic G D)
 (hV : S.IsParallelAlong G V D) (hW : S.IsParallelAlong G W D)
 (hs : s∈D) (ht : t∈D) : S.gA G V W s = S.gA G V W t.
```

分别用 `hF.parallel i/hF′.parallel j`、`hF.parallel_l/hF′.parallel j`。无需重新证明导数零，亦无需延拓到 D 外。

所有 frame 等式只在 D 上成立；物理 test fields/quotient sections 应限制到 D 或所测有限区间比较。由 `EqOn D` 取得 covDA germ 等式时使用 D 开，不能直接改写为全 ℝ 函数相等或宣称 D 外的任意 frame extensions 仍相容。

逐个 t∈D 用现有 `FormAlg.null_expand`：

```text
v = −b(l,v) • k + Σ_i b(e_i,v) • e_i
```

它需要实际对称 b、null k/l、b(k,l)=−1、k/l 与 screen 的正交性、screen orthonormal、`finrank E=2+1+1`，以及 `b(k,v)=0`。在此取 b 为 t 处实际 metric、v=e′j(t)，得到所需展开及常值 O/ρ。

把展开代入 `g(e′i,e′j)=δij`，切向项由 g(k,k)=g(k,e)=0 消失，得到 `OᵀO=Id`。另一侧 `OOᵀ=Id` 可用锁定 mathlib：

`Matrix.mem_orthogonalGroup_iff'.mpr h` 入 `Matrix.orthogonalGroup (Fin 2) ℝ`，再用 `Matrix.mem_orthogonalGroup_iff.mp`。其准确源码在 `LinearAlgebra/UnitaryGroup.lean:297–303`；假设 `[Fintype n] [DecidableEq n] [CommRing R]`。也可用 `Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) ℝ rfl`，**不要假定存在当前未查到的 `Matrix.mul_eq_one_comm` 名字**。

可直接复用的点态 orthogonality 模板是 `C2PointConeFrame.frameMatrix_orth`（`C2PointConeFrameInvariant.lean:47`）；它要求四维 Fact，点态结构 `C2PointConeFrame` 只有实际 null-frame 代数字段。沿 frame 的通用 pointwise 适配声明尚未建立，可构造该结构后调用，或移植该短证明。

旧 smooth chart `LorentzMetric.frameChange_null`、`frameChange_const`（`FrameChange.lean:102/131`）已实现同一数学，不能当成 `LorentzSpacetimeC2` 的已有通用 theorem。新 C² wrapper 可直接使用上面实际沿线 gA_const，省去 chart 拼接。

三标架复合满足

`O13=O12 O23`，`ρ13=O23ᵀρ12+ρ23`。

这由同一展开逐项计算；quotient 上只剩 O 的通常乘法。相应六系数变换 `Id₃⊗O` 也复合，因此换 frame 的负性不依赖中间选择。无需固定 screen orientation，det O=±1 都允许。

## 3. 实际 quotient 及任意代表元的物理 index

现有 `c2_tidalA_add_tangent` 和 `c2_tidalSixMatrix_add_tangent` 已证明：**任意**函数 ρ_i(t) 的切向 shift 都不改变 pointwise tidalA 和六矩阵。它们不要求 ρ 可微，故本身不是 full tangent-bundle parallel theorem，更不是已经构造的 quotient 类型或下降联络。

可先在每个实际点/方向构造真正纤维：

```lean
P : Submodule ℝ E := LinearMap.ker (b k).toLinearMap
L : Submodule ℝ P := (Submodule.span ℝ ({k} : Set E)).submoduleOf P
Q := P ⧸ L
```

null 假设证明 span k≤P；`Submodule.submoduleOf` 是准确现有名字。实际连续 form 限制到 P 后，得到 `B : LinearMap.BilinForm ℝ P`，用 `LinearMap.liftQ₂ L L B hL hLflip` 下降。所需左右 kernel 包含由实际正交性与 null k 证明。`LinearMap.liftQ₂_mk` 给代表元公式。

项目已有 `IsLorentzian.screen_form_well_defined`、`nonneg_of_perp_null`、`eq_smul_of_perp_null`、`pos_of_perp_null_not_mem`（`Lorentz.lean:151–196`）。因此 quotient 非零类的 square 严格正，而不是把“非零且正交于 null”直接当作正长度。可将严格正写成下降 quadratic map 的 `QuadraticMap.PosDef`；准确 form→quadratic API 是 `LinearMap.BilinMap.toQuadraticMap`。

用实际 screen 定义 `C(v)_i=b(e_i,v)`。`null_expand` 证明 `ker C=L`；`Σ_i c_i e_i` 给满射。`LinearMap.quotKerEquivOfSurjective C hsurj` 配合 ker=L 给出 `Q≃ₗFin 2→ℝ`，实际 quotient form 对应欧氏 dot product。`LinearMap.pi` 构造 C。所有这些**尚需新增**；已有 Lorentz 注释中的 quotient 解释不能替代这些类型和证明。

实际 tidal endomorphism 也可下降：`[v]↦[R(v,k)k]`。`g_riem_tangent` 保证像仍在 P，`riem_self` 保证 span k 被消去；这是实际 R 导出的 quotient operator，不是自由输入 K。通过上面的坐标等价证明其矩阵是 actual `tidalA`，再用既有 `tidalA_symm`、`tidalA_trace_null` 得对称与 trace=实际 Ricci。若要把 operator trace 单独列出，可用锁定 `LinearMap.trace_conj'`（Trace.lean:292，假设线性等价 e，结论 `trace(e.conj f)=trace(f)`）；此 quotient 包装也尚未编译。

物理 index 的代表元不变性还需一个独立几何 lemma。设实际 geodesic null k，V 在 D 上 AlongDiffAt、`g(k,V)=0`，f 在 D 上可微。由实际 `hasDerivAt_gA`、`parallel_vel` 和 D 开，先证明 `g(k,DV)=0`，再用 `covDA_fsmul` 得

`D(V+f k)=DV+f′k`。

于是 kinetic 项不变；曲率项由 `riem_self` 和 `g_riem_tangent` 不变。因此 `indexDensity(G,V+fk)=indexDensity(G,V)` 于 D，进而有限区间上 actual indexForm 相等。pointwise lemma 的假设必须包含 V 的实际沿线微分、f 的实际可微性及邻域内正交；不能由一个点的正交性推出 `g(k,DV)=0`。

积分版本可对实际六函数路径直接使用现有 smooth basis/parallel regularity，保证 finite integrability；若写任意场版本，可明确附 `IntervalIntegrable`，或由现有明确定义的 `C1Along` 证明连续 density。不要补一个没有数学定义的“足够正则”。现有 `c1Along_of_parallel` 可供平行 lifts 使用。

若把“parallel screen frame”理解为 quotient 平行，而代表 ê_i 只满足 `Dê_i=σ_i k`，则不能声称 ê_i 本身 full-parallel。取现成实际 full-parallel e/l，计算 `Oij(t)=g(e_i,ê_j)`；`hasDerivAt_gA` 给 Oij′=0，因为 g(e_i,k)=0。故 O 仍常值正交；切向差 `ρ_j(t)=−g(l,ê_j)` 可变，且 `ρ′_j=σ_j`。上面的 physical index gauge lemma 正好消除它。

沿 D 的 quotient connection 可定义为 `[V]↦[DV]`：实际 metric compatibility 保证 DV∈k⊥，上述乘积法则保证代表元相差 fk 时导数差仍在 span k。实际 full null frame 的全域存在由 `null_initial_frame` 和 `transport_nullFrame` 已证。这样无需把任意 quotient representative 误标成 full-parallel，也无需预设全局 D=ℝ。完整 quotient bundle 拓扑/connection wrapper 目前未实现，不能登记为已闭；有限判据可先用实际纤维和这些沿线识别 theorem 验收。

## 4. 真实仿射曲线与实际域

定义 `Ĝ(s)=G(αs+β)`、`D̂=ϕ⁻¹′D`，α≠0。已有精确声明：

| 已有声明 | 实际假设/输出 |
|---|---|
| `LorentzMetricC2.IsGeodesic.comp_affine'`，SG29Reparam:36 | chart geodesic c/K、α≠0、任意β；输出 c∘ϕ 在 ϕ⁻¹K 上的实际 geodesic |
| `LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'`，:90 | 实际 G/D、α≠0；输出实际 Ĝ/D̂，正负斜率都可 |
| `vel_comp_affine_local`，:80 | 任意曲线/α/β/s，preferred-chart vel Ĝ(s)=α•vel G(ϕs)；普通 deriv 的 affine 公式无额外可微前提 |
| `gA_comp_affine`，:115 | 实际速度 norm 变为 α²gA∘ϕ；名字旁注写 positive，但 theorem 本身没有 α>0 假设 |
| `covDA_comp_mul`，SG30Scale:34 | 任意曲线/场、任意 l/s；只覆盖纯乘法，无平移 |
| `riem_smul_smul`，SG30Scale:52 | actual C² metric 的两速度槽同时乘 l，R 项乘 l*l |
| `conjugateScaleProps`，SG30Scale:57；SG30Spec:79 | **只** l>0、纯乘法；保留 preimage 域，含 Jacobi 和实际共轭拉回 |
| `ricA_comp_mul`，SG31Generic:287 | 任意曲线、c/t；Ricci contraction 乘 c²，只覆盖纯乘法 |

最小新增包装应是

`covDA_comp_affine G V α β s`、`AlongDiffAt.comp_affine`、`IsParallelAlong.comp_affine`、`IsNullFrameAlong.comp_affine`、`tidalA_comp_affine`、`ricA_comp_affine` 的 C² 版本。

实际 covDA 新公式为

`S.covDA Ĝ (V∘ϕ) s = α • S.covDA G V (ϕs)`。

可照 SG30Scale 当前 proof 在固定 preferred chart 用 `deriv_comp_mul_left` 与 `deriv_comp_add_const`；后者在锁定 `Analysis/Calculus/Deriv/Shift.lean:71`。或者先独立证明 β 平移，再组合纯乘法；两者都不需要 smooth 升级。曲率和 Ricci 的 affine 公式再由实际 vel 和两槽线性推出。

null frame 的正确 pullback 是

`k̂=α k∘ϕ`，`l̂=α⁻¹ l∘ϕ`，`ê_i=e_i∘ϕ`。

cross=-1 对任意非零正负 α 都成立；不可只 pullback l 而不除以 α。actual parallel 由 covDA affine 和常值缩放得出。随后实际 `K̂(s)=α² K(ϕs)`。这些 frame 谓词本身不含 future；α>0 保未来，α<0 在原 S 中变过去，需切换 `revC2 S` 才重新未来。

实际最大性的一般 affine wrapper 尚未查到。可按 `IsMaximalSpacetimeGeodesic.reverse_c2` 的既有证明模式实现：任一 Ĝ 的延拓 H/J 用 `ψ(t)=(t−β)/α` 拉回为 H∘ψ / ψ⁻¹J；调用原 G/D maximality，再逐点用 ϕ/ψ 互逆转回 J⊆D̂。全过程保留原真实 D，无须计算 D 的端点或设 D=ℝ。

Jacobi affine wrapper 同 SG30Scale：实际 covDA 二次给 α²，实际 R 项给 α²，故真实 Jacobi 方程保持。正 α 的共轭端点为 `(a−β)/α<(b−β)/α`；负 α 需交换端点。新起点对应旧 b，初协变导数非零不能照抄旧 a：已有 `conjugate_orthogonal`（C2ConjAlong:138）明确给 `covDA G J b≠0`，可直接用于负 α 的 endpoint reversal。无需假设或提供另一 Jacobi witness。

## 5. interval 换元：定向 α 与升序 |α|

设 V̂=V∘ϕ。由实际 covDA/R 公式得到

`indexDensity(Ĝ,V̂)(s)=α² indexDensity(G,V)(ϕs)`。

先保留定向端点 `a′=(a−β)/α`、`b′=(b−β)/α`，则

`I_new(a′,b′)=α I_old(a,b)`。

这用锁定 mathlib `intervalIntegral.integral_comp_mul_add`：

```text
(∫s in A..B, f(α*s+β))
 = α⁻¹ • ∫t in α*A+β .. α*B+β, f(t)    (α≠0).
```

在 `MeasureTheory/Integral/IntervalIntegral/Basic.lean:968`；纯反射还有 `integral_comp_neg`（:1058），`integral_comp_sub_left`（:1054）。这些是**定向 interval integral**，因子为 α⁻¹，不是 |α|⁻¹。

若 α<0，a′>b′。交换为升序 A=b′、B=a′，再用 `intervalIntegral.integral_symm` 得

`I_new(A,B)=|α| I_old(a,b)`。

这是用于负证书的正因子。忽略 endpoint 排序，会错误地把负 index 变成正 index。报告首节统一式都采用升序端点。

所有 t∈[A,B] 都有 ϕt∈[a,b]，所以 `[A,B]⊆D̂` 由原 `[a,b]⊆D` 和实数不等式得到；不要通过全域 ℝ shortcut 规避。C² K 连续、六函数及其实际导数连续，有限 integrability 由已有 `tidalPair_continuousOn` 等保证；一般场 equality 的积分 API 即使无显式 integrability 参数成立，也不能因此声称任意场有物理有限 index。

若还要登记全线 L¹ Ricci 的尺度，锁定接口 `MeasureTheory.Measure.integral_comp_mul_left`（Haar/NormedSpace:152）使用 `|α⁻¹|`；配合 additive translation invariance 得 `∫r̂=|α|∫r`。`MeasureTheory.integrable_comp_mul_left_iff`（:196）、`Integrable.comp_mul_left'` 给 L¹ 保持。平移的 `integral_add_left_eq_self`/`integral_add_right_eq_self` 与 `Integrable.comp_add_left/right` 由 Group/Integral 的 `@[to_additive]` 从 mul 版本生成。此全线补充仅用于确实完整且实际 L¹ 的线，不能将有限 D 填成 ℝ。

## 6. 六函数反射与明确系数

现有 `tidalSixBasis` 固定 dimensionless `u=(t−a)/(b−a)`，ω 是无量纲参数。因此正仿射同时搬运端点时 u 不变，**ω 不重调、β 不产生额外相位**。α<0 且新端点升序时

`u_old(ϕs)=1−u_new(s)`。

三谐波列向量 h(u)=(1,cosωu,sinωu)ᵀ 满足

`h(1−u)=Rω h(u)`，`Rωᵀ=Rω`，`Rω²=Id`。

下方2×2块是 reflection，非单纯 diag(1,−1)。例如旧 `ω=2(L+2)` 一般既非整2π相位，也不能删掉 sinω/cosω。证明仅用 `Real.cos_sub`、`Real.sin_sub`、`Real.sin_sq_add_cos_sq`，`fin_cases`/`ring` 足够。

对每个 screen component，系数明确变换为

```text
d0 = c0
d1 = cosω*c1 + sinω*c2
d2 = sinω*c1 − cosω*c2.
```

由于 Rω 对称，pulled old trial 与 transformed coefficient 的关系可双向使用；完整 convention 是首节 F 将 new c 送 old c。若只比较 ω 与 −ω，变换才是 diag(1,1,−1)；那不是有序区间反射的完整公式。

反射封闭需要 `χ(1−u)=χu`。两种当前实际 cutoff 都能直接证明：

* `tidalEndpointCutoff δ u=H(u/δ)H((1−u)/δ)`。
* `tidalUnitRampCutoff L u=F((L+2)u)F((L+2)(1−u))`。

把 u 换1−u后仅交换因子；不需要未经证明的 F 对称性。一般 χ 未反射对称时仍可用 `χrev(u)=χ(1−u)` 得到正确不同-cutoff 等式，但不能声称它是同一个固定六维空间。关于 χ′ 变号，建议不单独手写导数公式，而从已经证明的 basis/finite field 反射等式，用 `tidalSixBasis_hasDerivAt` 和导数唯一性推得实际 `tidalSixBasisPrime` 关系，减少符号错误。

## 7. 矩阵 congruence 的 Lean 分块路线

先写一个通用有限 basis-change theorem：若新 basis ψ_j=Σ_i T_ij φ_i 且实际 derivative 同变，则

`finiteTidalMatrix K ψ ψ′ a b = Tᵀ * finiteTidalMatrix K φ φ′ a b * T`。

需要局部 hK/φ/φ′ 连续，以实际 finite sum integrability 交换积分。现有 `finiteTidalMatrix_quadratic`、`finiteTestField_density` 提供展开模板。可按 bilinear `tidalPair` 逐项证明，避免只证明对角 quadratic identity 后又补 polarization。这个 entrywise congruence 本身不需要 K 对称；实际物理 K 的对称性另已有 `tidalA_symm`。

frame O 的坐标变换用 `T=Id₃⊗O`。先证明实际 `K′=OᵀKO`，并用 O 正交得到 kinetic dot product 不变，再得到六矩阵 congruence。若含任意时变切向代表，用现有 `c2_tidalSixMatrix_add_tangent` 先剥离；对**物理 index** 同时使用第3节待补的 gauge lemma。

affine matrix theorem 先完全在 MatrixODE 中证明：`K̂=α²K∘ϕ`、升序端点、固定χ/ω，得 `M̂=|α|FᵀMF`；再用 C² actual K affine wrapper 实例化。这样不用在大型 geometric proof 内反复展开36个积分。

`Matrix.kroneckerMap` 的索引正好是 `(Fin 3×Fin 2)`；可用 `Matrix.kroneckerMap_transpose`、`Matrix.one_kronecker_one`、`Matrix.mul_kronecker_mul`（`LinearAlgebra/Matrix/Kronecker.lean`）。或先使用显式 `F(m,i)(n,j)=Rmn Oij` 和 `Fintype.sum_prod_type`，避免额外 notation 导致类型推导不清。正交性 FᵀF=FFᵀ=I 从R/O正交直接导出。

拟议实施顺序：

1. abstract harmonic reflection matrix、两 cutoff 的实际 reflection symmetry、explicit coefficient identity/实际 derivative identity。
2. finite basis congruence、O(2) 六矩阵 congruence、正/负 affine 六矩阵等式及负证书 iff。
3. C² full parallel frame 常值 O/ρ、真实 quotient form 与坐标等价、physical index gauge invariance；再覆盖 quotient-parallel representatives。
4. C² affine covDA/parallel/nullFrame/tidalA/Ricci wrappers、实际 maximality/Jacobi/conjugacy，始终保留 preimage D。
5. root-only 消费者同时实例化α正、α负、β非零、det O=−1 及可变切向 lift，打印实际类型与 axioms。消费者必须消费真正 negative certificate 和 actual geometric theorem，不只检查变换矩阵定义。

本轮上述新 theorem 数为0，生产根导入为0，Lean命令为0。它们是可逐块交付、可检查数学假设的证明计划，不是以未编译文件完成 G1。

## 8. 时间定向反转与参数反射必须分开

`revC2 S` 只改变 time field；同一 G/D 的 metric/connection/Ricci/null frame/index 都不变，也不作用于六系数。已有准确接口：

* `revC2_isSpacetimeGeodesic`（C2TimeReverse:147），同 curve/domain 的 geodesic iff。
* `revC2_isMaximalSpacetimeGeodesic`（C2ReconvergingRayExit:24），同 curve/domain 的 maximal iff。
* `revC2_nullFrameAlong`（同文件:31），同 curve/domain/frame 的 iff。
* `IsMaximalSpacetimeGeodesic.reverse_c2`（C2TimeReverse:150）同时取 `G(−s)`、`(−·)⁻¹D` 并切换 revC2 S；这是已有实际最大性证明模板。
* `c2_vel_comp_neg`、`revC2_cone_neg`、`revC2_cone_vel`、`revC2_null_vel` 明确处理实际速度与未来方向。

参数反射 `G↦G(β−s)` 才会触发 Rω 与端点互换。若要保持 future causal，则与 `revC2 S` 组合；不能仅改变 time field 就声称 theta/index 的时间参数已反号。N 的 past-cone/dual 分支仍须按同一实际原射线和最大域使用这些字典，不能借相容性 theorem 引入新全局因果结论。

本报告也未读取或验收正在新增的 Axis 模块。后续实际轴线、parallel frame、negative matrix→actual conjugacy 和 nongeneric 的阶段验证，须等待该阶段的新 source/receipt 通知并独立绑定；旧 stage6 回执不覆盖它。
