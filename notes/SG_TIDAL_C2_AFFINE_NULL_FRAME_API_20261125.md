# C² affine null-frame / actual tidal / Ricci：最小候选 API

2026-11-25 +08。**NOT COMPILED / NOTES ONLY**。唯一草稿 `notes/SG_TIDAL_C2_AFFINE_NULL_FRAME_20261125.lean.txt`（84行），SHA `c5ce757835913a3253b2bb82562efe9a31c089e27be651a8bea38e58977424ea`，拟生产 `Geometry/C2AffineNullFrame.lean`。本代理未运行Lean/lake/validator，未修改production/root/audit/scripts/HEAD或旧回执，未开代理。草稿引入未来实际C2AffineCovariant模块，root独占编译；不预认本txt已验。

## 明确定义、假设与缩放

同actual C² S/原γ/D，φ(s)=αs+β，γhat=γ∘φ，Dhat=φ⁻¹D；屏幕ehat_i=e_i∘φ，companion lhat=α⁻¹•(l∘φ)。既有真实velocity定理给velγhat=α•velγ∘φ。old hF真实fullparallel null frame是输入数据；new frame的结论不是字段。全程保留实际D及点hs:Dhat，不预设D=ℝ。

四个拟public：

1. `IsParallelAlong.comp_affine'`：old实际hV parallel与old实际hG geodesic给pullback场在literal Dhat实际parallel。α/β任意局部拉回均可；hG只用于每个合法oldpoint的真实CurveDiffAt。由新实际AlongDiff pullback得regularity，再actual covDA affine及old covDA=0得new covDA=0。没有从单点class或值相同微分。
2. `IsNullFrameAlong.comp_affine'`：α≠0、β任意。geodesic消费已验actual nonzero-affine geodesic定理；e_i/l先实际parallel拉回，lhat的constant smul通过已验AlongDiffAt.smul/covDA_smul证明。全部null/cross/perp/Gram条件在相同oldpoint实际度规中逐项计算。cross项α·α⁻¹·(−1)=−1必须用α≠0；由此伴随向量的逆缩放正确，不能将lhat误写为αl。
3. `tidalA_comp_affine`：actual Khat(s)=α²•K(φs)，此为所有s处实际metric/Riemann和velocity的张量等式，不需外供K或曲率条件。两速度槽各给α，屏幕pullback无额外缩放。可对任意Fin d屏幕场表述；结合上条后才在实际geodesic的Dhat上解释为null tidal。无需额外finrank4。
4. `ricA_comp_affine`：actual RicAhat(s)=α²*RicA(φs)。已有真实C²度规Ricci二次齐次lemma，故β版本很短；它与完整积分换元/负证书迁移是不同结论。

## 现有准确 API

| 来源 | 实际接口及用途 |
|---|---|
| `C2AffineCovariant`（root本轮生产） | `AlongDiffAt.comp_affine`、`LorentzSpacetimeC2.covDA_comp_affine`，输入合法oldpoint的实际CurveDiffAt/AlongDiffAt；尚不凭旧Stage32回执认它最终通过。 |
| `SG29Reparam.lean:80` | `LorentzSpacetimeC2.vel_comp_affine_local γ α β s`，实际preferred-chart velocity缩放；无需新造velocity字段。 |
| `SG29Reparam.lean:90` | `IsSpacetimeGeodesic.comp_affine' hα β`，实际preimageD及非零α，允许负值。 |
| `C2Along.lean:168,177` | 真实`AlongDiffAt.smul`与`covDA_smul`，constant companion缩放及实际正则性；本稿没有把scaled parallelism当外供hyp。 |
| `C2AlongDefs.lean:103` | actual `IsNullFrameAlong`包含真实geodesic/parallel_l/parallel屏幕及null/cross/perp/orthonormal。 |
| `SG30Scale.lean:52` | `LorentzSpacetimeC2.riem_smul_smul`：actualR(u,αv)αw=(α*α)•actualR(u,v)w，非K字段。 |
| `SG31Generic.lean:206` | `LorentzMetricC2.ricci_smul_smul`：actualRic(αv,αv)=α²actualRic(v,v)，实际trace曲率定义导出。 |

λ场的pointwise scalar与Pi scalar在语义上相同，生产elaboration若需显式Pi.smul_apply/change包装，须以root真实失败新run修复；txt不追写。Matrix只做smul并ext i j，不用裸lambda矩阵乘法。四声明依赖有限维E及原atlas/C²数据，没有额外smoothness/compactness/global hypothesis。

## 时间方向和未闭范围

α<0仍满足代数fullnullframe关系，但不自动保留原S的future cone。后续future/过去方向需与revC2及实际速度符号配套；本稿无future、chronology或完整性结论。α=0只允许最前局部parallel拉回与纯tensor公式，不允许fullnullframe迁移。

actual maximal D的affine迁移已有独立生产定理，可与此稿组合；本稿本身不添加端点结论。实际interval积分换元的|α|因子、有限窗排序与一般χ反射、六维coefficient/matrix合同及negative证书迁移、fullbundle/connection、G2/H/N/G3/新最终V均不由此稿闭合。读时HEAD、参考源及草稿/API实际SHA见独占snapshot/readback。
