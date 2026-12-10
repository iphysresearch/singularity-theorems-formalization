# Stage44 文献失败谓词：最小 Lean 候选

2026-11-25 +08。**NOTCOMPILED / NOT ROOTED / NO NEW LEAN RECEIPT**。
只新写 notes。没有运行 Lean/lake/build/validator/source scanner，也未更改生产/root/audit/scripts/HEAD、三份全局交接或 goal。
候选源 `SG_TIDAL_LITERATURE_FAILURE_PREDICATES_20261125.lean.txt` 为169行、25个公开语法声明，SHA `ca593a1e7ef0b3cd8839556d6a4200b299e9785a46f3d8f313735d96e456bb51`。
建议生产文件 `SingularityLab/Geometry/RadialWarpLiteratureFailures.lean`。
主程序仍是唯一 compiler；本文 inventory 是文本 inventory，不是实际 Lean type/axiom 验收。

## 来源和同一对象

数学比较合同来自 `SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md` L1–L3，SHA `04f05f15f4731dcd6cc093d391f96f5b40240701c129b3cd871e73f6fe92827e`。
本稿不重写或扩张其原文量词，不声称独立取得 Tipler/CE PDF，也不改变 Borde UNKNOWN。
固定对象始终为已实现的 `G2Strict.spacetime`、`G2Strict.Carrier`、`G2Strict.negativeNullLine`。
没有引入新的 spacetime/radius/witness、控制字段、曲率模型或目标结论假设。
读回起始实际 HEAD `93c940c4de936569a271d545bbcbad7b4df91dd5`。

## L1 原 NCC

实际目标：

```lean
not_forall_nullRicciConvergenceAt :
  ¬ (∀ x : Carrier, spacetime.NullRicciConvergenceAt x)
not_nullRicciConvergence : ¬ spacetime.NullRicciConvergence
```

`causal_ricci_negative` 通过实际 Gate carrier⊆Good，使用原 preferred chart 的同实际 g/ricci 字典，给每个非零 future causal 向量的 Ricci 严格负。
这不是由 ¬Old 推得 NCC 失败。`negativeNullLine_pointwise_Ricci_neg` 用同一实际完整非零 null 线的实际 cone 条件；再在参数0将其真实 null norm 和负 Ricci 代入原 `NullRicciConvergenceAt`。
原 geometric NCC 若对所有 null 向量成立，当然须对该实际 future null 向量成立，故这是具体失败向量。
没有使用控制平面波或异时空点。

## L2 CE 独立双端条件

`independentEnds=(atBot:Filter ℝ).prod (atTop:Filter ℝ)`；`independentIntegral f (u,v)=∫t in u..v,f t`。
左端和右端真正独立；不是只取 u=−v 的对角子网。
对任意真实 `hf:Integrable f`，直接用本地 Mathlib
`MeasureTheory.intervalIntegral_tendsto_integral`（IntegralEqImproper.lean:609）及 `tendsto_fst/tendsto_snd` 给：

```lean
Tendsto (independentIntegral f) independentEnds (𝓝 (∫t:ℝ,f t))
```

非空滤子 `independentEnds_neBot` 明确证明；`independentIntegral_eventually_bounded` 从这个实际 Tendsto 同时输出 real `IsBoundedUnder (≤)` 和 `(≥)`。
随后 `Tendsto.liminf_eq` 给真实 real liminf=全积分，并经已缓存 EReal 连续嵌入给 EReal liminf=同有限全积分的 coe。
所选 `Tendsto.liminf_eq` API 的显式输入就是 convergence 与 NeBot，内部不需额外有界参数；本稿还单独公开真实 eventual bounds，避免凭 real 默认值下结论。

CE 正性谓词特意使用 **EReal**：

```lean
CE1980PositiveIndependentEnds f :=
  (0:EReal) < liminf (fun p => (independentIntegral f p:EReal)) independentEnds
```

因此在非 L¹ 线上的 `+∞>0` 情形也被保留。不能将原 paper 正下极限无条件编码成 real liminf，因后者在不满足有界条件时有默认值。
在本同一实际 L¹ negativeNullLine 上，两种 liminf 都由真实独立双端 Tendsto 证明严格负，故明确否定该 CE 正性。

全称包装仅命名为 **`CE1980CompleteMaximalNecessary`**：

```lean
∀ G:ℝ→Carrier, spacetime.IsMaximalSpacetimeGeodesic G univ →
  (∀t,spacetime.CCone (G t) (vel G t)) →
  CE1980PositiveIndependentEnds (spacetime.ricA G)
```

它是 paper ALL-inextendible-causal Eq15 必须包含的“实际完整 future causal maximal 线”子类，**不是完整任意 proper D 的 CE 谓词**。
`not_CE1980CompleteMaximalNecessary` 用同一 `negativeNullLine_maximal` 和真实 cone 证据给该子类的一个实际反例，所以足以排除原全称前提。
没有引入 arbitrary-D 端点滤子，也没有对域外任意补值积分，未把 ¬NewFixed 代替 Eq15。

## L3 GS Thm3 全局 timelike Ricci 条件

`TimelikeRicciConvergenceNecessary` 是原几何 SEC 对实际 future timelike 向量的必要限制：

```lean
∀x v,spacetime.TCone x v →
  0 ≤ (spacetime.met x).ricci (chartAt E4 x x) v v
```

从 `actual_complete_timelike_family` 取得同一实际 S 的真实完整 TL 成员 G。
`TCone.cCone` 给实际非零 causal 向量，因此同 Gate Good 的实际负 Ricci 对该完整线每个参数成立；在0处即反证上述全称条件。
不是由 NCC 失败、¬Old、空 TL 族或“尚未给 matter tensor”推得 SEC 失败。
不声称任何 QEI、Hadamard-state、semiclassical Einstein equation 条件已 false。

## imports 与未验证边界

生产依赖：`RadialWarpG2StrictInstance` 与 `EnergyConditions`，均是既有实际源码。
三个 direct Mathlib import 皆只读确认其锁定缓存 olean 已存在：

- `Mathlib.MeasureTheory.Integral.IntegralEqImproper`
- `Mathlib.Topology.Order.LiminfLimsup`
- `Mathlib.Topology.Instances.EReal.Lemmas`

不升级/重建 Mathlib，不写其它项目。
root 若采用本稿，仍须实际检查 factory aliases/point chart dictionaries、implicit instances、independent-product filter instances、EReal coe/liminf API 的 Lean elaboration，再 root-import、类型/公理及消费者验证。
所有结果现在仅是带完整证明体的候选，不能把本页当已证明/已验收。
KR、FG、FK 的其它必要条件及 Borde 原文不在本稿内；原表相应 UNKNOWN 保持。

## 公开候选 inventory

1. `SingularityLab.Analysis.IndependentEndRicci.independentEnds` — source line 19.
2. `SingularityLab.Analysis.IndependentEndRicci.independentEnds_neBot` — source line 22.
3. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral` — source line 24.
4. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_tendsto` — source line 28.
5. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_eventually_bounded` — source line 35.
6. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_real_liminf_eq` — source line 41.
7. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_ereal_tendsto` — source line 46.
8. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_ereal_liminf_eq` — source line 51.
9. `SingularityLab.Analysis.IndependentEndRicci.CE1980PositiveIndependentEnds` — source line 59.
10. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_real_liminf_neg` — source line 62.
11. `SingularityLab.Analysis.IndependentEndRicci.independentIntegral_ereal_liminf_neg` — source line 68.
12. `SingularityLab.Analysis.IndependentEndRicci.not_CE1980PositiveIndependentEnds_of_negative_total` — source line 74.
13. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.causal_ricci_negative` — source line 89.
14. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_pointwise_Ricci_neg` — source line 98.
15. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_forall_nullRicciConvergenceAt` — source line 104.
16. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_nullRicciConvergence` — source line 111.
17. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.TimelikeRicciConvergenceNecessary` — source line 116.
18. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.exists_complete_timelike_negative_Ricci` — source line 121.
19. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_timelikeRicciConvergenceNecessary` — source line 128.
20. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_independentIntegral_tendsto` — source line 134.
21. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_independent_real_liminf_neg` — source line 139.
22. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_independent_ereal_liminf_neg` — source line 144.
23. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_not_CE1980PositiveIndependentEnds` — source line 150.
24. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.CE1980CompleteMaximalNecessary` — source line 157.
25. `SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_CE1980CompleteMaximalNecessary` — source line 164.
