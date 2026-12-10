# 实际 C² affine 最大域：最小候选与现有API（2026-11-25 +08）

**NOT COMPILED / OPEN。** 配套57行txt仅为生产尝试候选；作者未运行Lean/lake/validator/工程scanner，未改production/root/audit/scripts/HEAD/旧回执，未开子代理。读时HEAD `1d33054d11a6213e8c5ef9af8afcd286d0f5e8b3`。不借Stage30回执，不研究本任务尚未授权的harmonic反射新块。

草稿 `notes/SG_TIDAL_C2_AFFINE_MAXIMAL_DOMAIN_20261125.lean.txt` SHA256 `fd9be91ce1650aca64782e8d03de04736fbf9efbad5fcb51ca905fbc954def54`，拟新增公开名 `LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic.comp_affine'`。检索未发现可直接复用的一般alpha≠0/任意beta最大性public wrapper；已验reverse_c2为负单位斜率特例，复用其逆变换延拓证明模式，不重证geodesic方程。

## 实际type与证明

```lean
-- Proposed type only; the txt supplies an uncompiled proof:
(hG : S.IsMaximalSpacetimeGeodesic G D) (hα : α ≠ 0) (β : ℝ) :
  S.IsMaximalSpacetimeGeodesic
    (fun s => G (α*s+β)) ((fun s => α*s+β) ⁻¹' D)
```

S是实际C²时空与既有C∞atlas/finite dimensional normed实模型。只有actual maximal G/D和非零实斜率/任意平移；没有complete、D=R、固定端点或future假设。新实际域严格保持Dhat=φ⁻¹D，φ(s)=αs+β。

先用已验hG.1.comp_affine' hα β证明新曲线在新域的实际geodesic。给任意new extension H/J，定义真实ψ(t)=α⁻¹t−α⁻¹β，明确证明φψ=id与ψφ=id。对H/J用同已验comp_affine'以斜率α⁻¹和平移−α⁻¹β得到H∘ψ/ψ⁻¹J实际geodesic；D⊆ψ⁻¹J从Dhat⊆J得到，旧G与H∘ψ在D逐点相等由原extension EqOn及φψ=id得到。调用原hG.2得ψ⁻¹J⊆D，再以ψφ=id将每个s∈J送回φs∈D，即J⊆Dhat。

这是实际延拓定义的直接证明，允许α<0；没有用参数顺序、Cauchy面、端点、拓扑bundle或任何新provider字段。潜在Lean修复只涉及field_simp的nonzero参数及preimage/EqOn的defeq，数学无需新hyp或升heartbeat。

## 现有准确API与范围

下表名字在`SingularityLab.Geometry`下；文件标签只是导航，非额外namespace。

| 实际已验声明 | 真正范围 |
|---|---|
| `LorentzMetricC2.IsGeodesic.comp_affine'`，SG29Reparam:36 | chart实际geodesic；任意l≠0、任意平移m，真实preimage域 |
| `LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'`，:90 | actual S/G/D；任意l≠0、任意平移；保留preimage域 |
| `LorentzSpacetimeC2.vel_comp_affine_local`，:80 | 任意curve/l/m/t，实际preferred-chart vel拉回为l•vel；普通deriv恒等式本身无curve可微假设 |
| `LorentzSpacetimeC2.gA_comp_affine`，:115 | 只声明实际velocity norm的l²尺度；实际type允许任意实l/m，虽doc写positive；不是已命名的一般两个field-pairing拉回lemma |
| `LorentzSpacetimeC2.properTimeC2_comp_affine`，:125 | 明确l>0；不能直接消费负斜率或未排序区间 |
| `LorentzSpacetimeC2.CCPiece.comp_affine` / `TLPiece.comp_affine`，:150/:181 | 实际future pieces，仅l>0，实际搬运端点 |
| `LorentzSpacetimeC2.covDA_comp_mul`，SG30Scale:34 | 任意γ/J/l/s，实际covDA拉回乘l；只有纯乘法，无平移 |
| `LorentzSpacetimeC2.conjugateScaleProps`，SG30Scale:57 | 消费SG30Spec.ConjugateScaleProps：仅l>0、纯乘法，含actual geodesic/covDA/Jacobi/conjugacy及preimage域；局部hdiff不是独立公开affine regularity theorem |
| `LorentzSpacetimeC2.riem_smul_smul`，SG30Scale:52 | 实际C² R的两个速度槽缩放l，输出l*l；不含curve/domain/fullframe reparam |
| `LorentzSpacetimeC2.ricA_comp_mul`，SG31Generic:287 | 任意c/t，actual RicA纯乘法c²，无平移 |
| `LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic.reverse_c2`，C2TimeReverse:150 | 实际G(−s)、neg-preimage D，并切到revC2 S，已证明最大性 |
| `LorentzSpacetimeC2.revC2_isMaximalSpacetimeGeodesic`，C2ReconvergingRayExit:24 | 同G、同D，仅time orientation反转的iff；无参数反射 |
| `LorentzSpacetimeC2.revC2_nullFrameAlong`，同文件:31 | 同G/D及全部原frame fields的metric-only iff；不是parameter pullback theorem |

smooth `LorentzSpacetime.ricA_comp_affine`（AverageConvergence:107，NullHalfAverage在该smooth namespace消费）不能冒充任意实际C² S已有的fullaffine theorem。

## 明确 OPEN 与方向边界

除当前最大性txt未编译外，通用actualC² `covDA_comp_affine`（含β）、`AlongDiffAt` affine公开wrapper、`IsParallelAlong.comp_affine`、`IsNullFrameAlong.comp_affine`、`tidalA_comp_affine`、`ricA_comp_affine`及正负affine Jacobi/conjugacy/最大域端点字典仍需补。未把Stage30同γ/D两frame比较误用为不同参数曲线的pullback结果。

正确null frame参数pullback应为khat=α k∘φ、lhat=α⁻¹ l∘φ、ehat=e∘φ；不缩放companion会破坏g(khat,lhat)=−1。需要真实covDA affine/AlongDiffAt链式法则后才能列fullframe定理，不将这些结论存输入字段。

本最大性定理与time direction无关。若原curve future且α>0，正向缩放维持future；α<0在原S中反向，不能仍称future。可结合实际revC2接口让负速度在revC2 S成为future；已有c2_vel_comp_neg/revC2_cone_neg/revC2_cone_vel只直接处理单位参数反射/neg向量，任意负alpha还需正尺度组合的实际cone包装。timeField反转与parameter反射是两个操作，不能混同。

本任务不写harmonic反射矩阵、六函数换元或新端点定理；这些等后续独立任务。G1 quotient-section/connection、affine其余链，G2/HN/G3/新finalV及总goal仍OPEN。
