# Restricted carrier 的真实紧嵌入 S³ 桥：API 与草稿（2026-11-25 +08）

**NOT COMPILED / OPEN。** 两份新txt仅为数学/Lean实施候选，未运行Lean/lake/validator/工程scanner，未改production/root/audit/scripts/HEAD/旧回执，未开代理。测试证明须由root新run获得；Stage27或更早回执不能验证这些草稿。读时HEAD `dee87610816ac1788919c1c8d5df7c49b95f9a00`。

- `SG_TIDAL_RESTRICTED_SPHERE_GRAPH_20261125.lean.txt`：148行，SHA8bcd4d9ce3f0e3fdf54c382280906d46c3433675bca8a2826e3f58511092cc43；优先最小graph/read/germ块。
- `SG_TIDAL_RESTRICTED_EMBEDDED_SLICE_20261125.lean.txt`：134行，SHA4e7473659c47adc040fc45eb55fc31c052414a12b0bd5313ec7d5cb6378fb9c9；引用拟生产名`RadialWarpRestrictedSphereGraph`，root可按实际拆分名修改其生产副本，历史txt不回写。

## 精确输入与真实载体

使用已构造固定ControlledTube metric及其真实restrictedMetric/restrictedSpacetime。公开几何数据是：V⊆E4、hV:IsOpen V、hVG:V⊆good，以及**hΣ:unitSliceCoords⊆V**。有atlas的声明明确保留 `[Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]`。第一txt给出由hΣ及真实radiusSquare_ev 0构造的anchor与carrier_nonempty_of_slice；调用端应在elaborate restrictedSpacetime返回类型之前安装该实例。没有把Nonempty隐放在body，或通过空carrier获得结论。

hΣ是明确的同坐标载体包含条件，不是embedding/regularity/曲面witness。具体V=good时由已验unitSliceCoords_subset_good闭合；good的实际Nonempty已有instance。任意其他最终Good component/gated V仍须真正证明wholeΣ0⊆V，不能用存在一个点代替。

## 为什么必须重新定义总图

旧Tube rawGraph全部u满足R≥1，因此全部入domain={R>0}；它不保证全部u入任意V。新坐标全函数为

```text
f_jq(u) = if u∈D then rawGraph j q u else ev0,
D={u:Fin3→ℝ | Σui²<1}, q²=1.
```

D内真实R=1及hΣ保证f入V；D外真实锚点ev0由radiusSquare_ev 0及hΣ入V。于是σ(u)=⟨f(u),memV(u)⟩是**ALLu**落同一newCarrier的实际全函数。草稿不声称f在D边界全局连续；这一不必要声明通常为假。

D open给f=rawGraph于每个u∈D的真实全邻域germ。先取germ，再用ContDiffAt.congr_of_eventuallyEq与EventuallyEq.fderiv_eq，得到实际坐标函数C²、实际DF=DFrawGraph、DF单射与radialU(DFw)=0。radial正交来自已验rawGraph_cosmicTime_germ及真实D cosmicTime；没有单凭时钟点值微分。

## 新carrier的实际reader与正性

新的OpenMetric单包含图直接给surfRead σ u0=val∘σ这个整函数等式，再由定义给surfTan=实际fderiv。gBase等于原fixed metric.g的actual值，因为restrictDomain真实保留g，而非强行把新旧carrier识别。

通用spacelikeAt_of_coordinates只消费同σ的真实C²/实际DFinjective/radialU正交，证明本身调用已验Tube.metricField_pos_of_radialU_zero，域成员由x∈V⊂good⊂domain给出。最终graph_spacelikeAt用上面的具体germ结论全部消去这些reader假设；它们不是最终曲面结构的外供字段。

## 拓扑、精确image与紧性

实际σ restricted to D连续：写成D→newCarrier的rawGraph包含图，实连续由(rawGraph_continuous.comp continuous_subtype_val).subtype_mk得到。`isEmbedding_restrict_of_continuous_retraction`只要求ContinuousOn σ D、连续freeProjection、π(σu)=u于D；不需要总σ连续。该已验lemma内部使用IsEmbedding.of_comp与IsEmbedding.subtypeVal，不需要未经证明全空间retraction。

对每个j/q，用真实hemisphere_inverse得到**新载体**中的精确image：

```text
σ '' D = newUnitSlice ∩ {x:newCarrier | 0<q*(val x)j}.
```

前向只用D内图值，逆向取实际freeProjection(val x)并用Subtype.ext，fallback值不参与image D。ambient hemisphere真实open。由此实际构造C2EmbeddedCarrierChart，所有embedding/image/参数开性均在新carrier重新证明。

新unitSlice定义为{x:newCarrier|R(val x)=1}。val-image恰为原unitSliceCoords：逆向构造⟨z,hΣ hz⟩。OpenMetric.val_isOpenEmbedding.isEmbedding.isCompact_iff与已验unitSliceCoords_isCompact推出新slice真实紧；T2给closed，anchor给nonempty。完整W0圆![0,0,u,v]（u²+v²=1）全部保留。

每个实际slice点R=1都有非零坐标j，按坐标正负选q=±1。hemisphere_inverse给其实际参数；graph_spacelikeAt和精确graph_chart消去local_spacelike所需全部输入。因此第二txt尝试构造**同restrictedSpacetime**的C2EmbeddedCompactSpacelikeHypersurface及HPInitial第三支；Good特例无外hΣ。没有把旧C2EmbeddedCompactSpacelikeHypersurface直接作为跨carrier witness。

## 准确复用位置与编译边界

| 已验API | 用途 |
|---|---|
| SphereRawGraph.rawGraph_hemisphere / hemisphere_inverse / freeProjection_rawGraph | 真实R=1、半球逆、实际左逆 |
| SphereRawDifferential.rawGraph_contDiffAt_two / rawGraph_fderiv_injective / rawGraph_radialU_fderiv_eq_zero | 真实germ之后的实际DF/C²数据 |
| SphereGraphCalculus.isEmbedding_restrict_of_continuous_retraction | 仅D上连续的嵌入；不需总图连续 |
| ContDiffAt.congr_of_eventuallyEq | Mathlib ContDiff/Defs:967；新函数=旧函数的germ方向 |
| continuousOn_iff_continuous_restrict | Mathlib Topology/ContinuousOn:116的实际alias；生产可能需显式change Continuous(funu:D=>σu)后rw，避免domRestrict包装匹配问题 |
| OpenMetric.chartAt_apply / chartAt_eq / chart_source | 新实际单包含图reader，不借旧carrier atlas |
| Tube.metricField_pos_of_radialU_zero | 原全domain真实度规正性，通过restrictDomain g不变消费 |
| Topology.IsEmbedding.isCompact_iff | Mathlib Compactness/Compact:1003，真实val-image紧性 |
| C2EmbeddedCarrierChart / C2EmbeddedCompactSpacelikeHypersurface | C2HP1970Statement:28/56的实际结构，所有字段在草稿由实际函数证明 |

`C2EmbeddedCarrierShrink`只对同一个Z/σ/X缩旧参数域，**不自动转移carrier或atlas**，本方案不把它用于跨carrier。新chart构造后若要缩图才可正常复用。

未编译风险主要是ContinuousOn/D.domRestrict/subtype wrappers、restricted metric透明度及参数自动删省；root应在生产副本按真实错误逐项处理，保留本txt NOT COMPILED历史。草稿无sorry/axiom/provider，数学结论未存输入字段。

本桥即使实际通过，也只给在hΣ成立的新S上紧嵌入spacelike S³与HPInitial。它不自动证明新carrier连通/chrono、complete TL/null族非空、旧完整线全像/同线L1负M继承、allHN/gates或最终G2。G1、G2/G3/新finalV及总goal仍OPEN；阶段28最终独立审查通知到来时优先切回回执复核。
