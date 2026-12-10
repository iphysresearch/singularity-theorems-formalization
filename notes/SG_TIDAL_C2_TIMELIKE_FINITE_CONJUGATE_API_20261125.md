# G3 最小 actual unit-timelike finiteM→actual conjugacy 候选

2026-11-25 +08。**NOT COMPILED / NOTES ONLY，全部 N/global obligations 仍 OPEN**。草稿 `notes/SG_TIDAL_C2_TIMELIKE_FINITE_CONJUGATE_20261125.lean.txt`（91行），SHA `a7627e034579176cf97428720dc0670ded9784f18ac9dc3513832357e64fc90d`，拟生产 `Geometry/C2FiniteTimelikeTidalConjugate.lean`。本代理只读实际源码，不运行Lean/lake/validator，不修改production/root/audit/scripts/HEAD/旧回执，不开代理。root独占编译；任何旧Stage33或原ABV回执不覆盖本未来候选。

## 两个拟 public 与全部实际输入

- `c2_timelike_conjugate_of_finiteTidalMatrix_neg`：输出∃t∈Ioc a b，∃真实J:ℝ→E，S.IsJacobiAlong γ J I、J(a)=J(t)=0且S.covDA γ J a≠0。
- `c2_timelike_pair_of_finiteTidalMatrix_neg`：同样输入给∃t∈Ioc a b，S.IsConjugateAlong γ I a t。

共同输入为真实C² S、有限维实范数模型E/原X的实际光滑图册与拓扑、finrank E=4、同γ/原I、真实 `hF:S.IsTimelikeFrameAlong γ e I`（e:Fin3→ℝ→E）、a<b及Icc a b⊆I。hF含实际geodesic、3个完整perp parallel正交归一场和实际unit g(γ′,γ′)=−1，固定affine尺度。I由实际geodesic定义保留open/preconnected/nonempty，没有I=ℝ或maximal/completeness输入。

测试族ι任意有限且DecidableEq，φ/φ′真实值域Fin3→ℝ；在真实闭窗Icc a b上逐项HasVDerivAt φ_i (φ′_i)、φ′_i ContinuousAt，左右端φ_i=0。负性输入仅是明确数学不等式∃c，cᵀfiniteTidalMatrix(actual S.tidalA γ e,φ,φ′,a,b)c<0。actualK始终真实g(e_i,R(e_j,γ′)γ′)，不是外供K/curvature字段。

不输入Jacobi/焦点/actualpair/globalcore，亦不输入Ricci符号、genericity或全局因果性质。实际Jacobi列和最终J都是由定理构造/输出。给hF是这里明确要求的实际unit full frame数据，不声称本稿已为任意未归一化causal geodesic构造该frame。

## 精确现有接口与完整证明链

| 真实接口 | 实际类型/用途 |
|---|---|
| `C2AlongMain.lean:248 S.point_source.1` | d及finrank=d+1、实际γ/I/e/hF、a∈I → ∃J列；每列actualJacobi、Ja=0、covDAJa=e_j(a)、actual A(a)=0/P(a)=I、全I真实矩阵ODE、actualK对称/零Wronskian。使用d=3；没有J/provider参数。 |
| `C2AlongFrame.lean:164 S.continuousOn_tidalA` | actualgeodesic及每个e_i AlongDiff → 每个actualK entry在I连续。由hF.parallel的真实正则取得，非假设K连续。Iopen给闭窗每点的ContinuousAt矩阵K。 |
| `finiteTidalMatrix_quadratic` | 实际矩阵是每个双线性密度的原intervalIntegral；由实际K/φ/φ′的有限窗连续性给cMc=原MatrixODE.indexForm组合场。所需连续/可积由真实输入及上条证明，未以total积分值冒可积。 |
| `finiteTestField_deriv` / `finiteTestField_zero` | constant coefficients真实组合的实际导数与端点0；φ′连续性有限和给组合导数连续。 |
| `MatrixODE.det_zero_of_index_neg` | 真实point-source A/P矩阵ODE、A(a)=0/P(a)=I、actualK对称/连续、原Iopen/preconnected、实际测试导数/连续/端点0及负index → ∃t∈Ioc a b，actual jacobiMatA(t).det=0。 |
| `SG31Conj.lean:49 S.conjugate_of_det_zero_along` | 实际timelike hF、finrank=d+1、真实Jacobi列、a/t∈I、a<t、列初值/初D、actualdetzero → **S.IsConjugateAlong γ I a t**。实际所在文件就是SG31Conj；不使用null helper。 |
| `C2ConjDefs.lean:48 IsConjugateAlong` | 含原actualgeodesic/两点域成员/次序及∃真实J，actualJacobi、Ja=0、actual initialD≠0、Jt=0。rich theorem先从上一条得到pair再解包该真实输出；public pair wrapper按同I重装。 |

`conjugate_of_det_zero_along`内部用实际matrix kernel c≠0、真实Jacobi列线性组合、actualframe orthonormal给初D≠0；actualJ在t正交γ′，用完整timelike_expand(finrank3+1)及全部三屏幕投影0推出J(t)=0。因此必须保留3维完整perp系统；本稿没有把timelike场当null-screen，也不需要虚构2维不变Jacobi子系统。

本稿与已验null有限矩阵criterion大部分连续性/index proof相同，但point_source选`.1`、Fin3、dim3+1，detzero消费timelike API。没有null情况下的tangent-Jacobi subtraction问题；最终非零初D由真实timelike完整frame定理保证。负测试c和后续Jacobi kernel的c可不同，未以测试系数伪装已知Jacobi解。

## 可选六测试 / N 的局部候选（未冻结、未 Lean 证明）

可预定两条实际屏幕方向，例如j:Fin2→Fin3为Fin.castSucc（选坐标0、1），对ι=TidalSix=Fin3×Fin2定义真实3向量测试

`φ_(m,q)(t)=χ(u(t))*hω_m(u(t)) • Pi.single (j q) 1`，

`φ′_(m,q)(t)=[χ′(u)hω_m(u)+χ(u)hω′_m(u)]/(b−a) • Pi.single (j q) 1`。

χ/ω/有限窗在解Jacobi之前指定，χ∞且χ0=χ1=0，χ′最终为真实deriv χ。将这6个**三维**测试直接代入本criterion即可；只支撑于两方向不要求actualRiem保留该2平面，因为Jacobi演化/共轭点消费仍用完整3维actualK/A/P。若另用2×2选中子矩阵算证书，必须证明其原积分等于这3维嵌入测试的积分，不直接把2维假Jacobi系统代入timelike几何。负证书本身不需6函数LI；若称空间finrank6须另证embedding injective与旧六函数LI转移。

G3 N可考虑对**同actual S和同actual initial data/carrier参数化**的每条适用完整unit-TL线，允许其原标量平均分支 OR 这样的有限负矩阵分支；这只是一种局部curvature-budget候选，不含actualconj/allconj/focal/globalcore/endpoint字段。此稿仅验证后一个分支的有限窗充分性，**没有证明对全部规定测试线都存在这些窗/χ/ω/负c**，不据此freeze N。

`P07PlusSpec.lean:62 NewFixed S`实际仅为`S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage`，**没有NCC/RicciConvergence字段**；OldFixed才是pointwise RicciConvergence。绝不从NewFixed声称pointwise NCC。若N的scalar branch精确容纳这些已定义逐线平均，逻辑抽取NewFixed→scalar预算须同S、同曲线类别、实际Smooth↔C²/正向归一化桥及全部量词逐项处理；不自动得到每线有限负M。generic和H仍是独立几何假设。

trapped/cone分支还需真实shape边界/半线focal矩阵接口与原全部generators；本point-point TL criterion不代替surface focal结果。compact-hypersurface分支不应无故强合取其他surface/cone所有法向半线。actualframe存在/未unit线的affine归一化、测试space/尺度相容、N全称冻结/NewFixed蕴含、原三支全局核心/有限未取到端点及新最终V均保持OPEN。

## 验证边界

完整91行候选未经Lean，须root新tag复制生产并据实际失败修复；可能的证明层错误以真实run为准，旧txt不回写。此处只读确认了真实API和明确数学链，保存参考SHA/读时HEAD及独占snapshot/readback，没有编译PASS声明，也没有把已有原ABV回执借作新G3/V。
