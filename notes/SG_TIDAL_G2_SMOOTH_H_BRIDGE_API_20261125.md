# G2 same-S smooth HFixed bridge — sealed mathematical draft

**NOTCOMPILED / NOT ROOTED / NO NEW LEAN RECEIPT。** 2026-11-25 +08。290行、23个拟公开声明及1个private anchor Nonempty helper；全稿给出具体证明体，无未证占位。下列是拟交付数学接口，不能当作已经通过的 actual Lean types。候选源码 `notes/SG_TIDAL_G2_SMOOTH_H_BRIDGE_20261125.lean.txt`，SHA `17db6ccdb613bbbd6fd77530c2d33b2a22cc162fa0236e4b7b735b5901e130d3`。

目标严格是原时空、原载体：

```lean
∀ ε : ℝ, P07PlusSpec.HFixed (Gate.gateSpacetime ε)
```

最终 `Gate.gateSpacetime_HFixed ε` 的类型无新增 hypothesis，也不要求 ε>0。ε>0仍是既有实际完整TL/NL族非空所需的附加条件，不用于推出 ALL-line N。原 HFixed 定义不改。

## 同 metric / Riem 的 generic 字典

`LorentzMetric.toC2_tidalFormC2`、`toC2_genTensorC2` 用既有 `toC2_g` / `toC2_riem` 证明逐槽同值。smooth `tidalForm=Rm(a,T,T,b)=g(R(a,T)T,b)` 与 SG31 `tidalFormC2` 的槽顺序一致；四项 generic tensor 完全同值，无符号、尺度或新 curvature provider。由此给 `toC2_isGenericVecC2_iff`。

`LorentzSpacetime.toC2_isGenericAtC2_iff` 保持 preferred chart、原点 x 和原 tangent v。`toC2_ccone_iff` 直接展开同 metric/time orientation；`toC2_causalGeneric_iff` 在两个方向逐条迁移 SAME G、SAME D 的 `IsMaximalSpacetimeGeodesic`、ALL t∈D 的实际非零未来causal速度和原合法generic点。没有complete域、D=univ、重新选择maximal线或Ricci输入。最后 `toC2_hpCausalGenericAntisym_iff_smooth` 真正消费既有 normalized HP antisym↔SG31 actual generic 字典。

这不是一般C²→smooth时空提升：只针对原smooth S的实际 `S.toC2`，最终 generic 用的仍是原 `S.CausalGeneric`。

## 实际 S³ 的原 smooth patch

构造位于 `ControlledTube.RestrictedSlice`，一般输入仍是既有V/hV/hVG、真实whole-slice inclusion hSlice和受限载体非空实例。具体Gate调用由实际component/anchor定理填满所有这些条件，没有外部provider。

| 原 `SpacelikePatch` 字段 | 候选具体值及证明 |
|---|---|
| e / he | `OpenMetric.chart (restrictedMetric V hV hVG)` / 实际 `chart_mem_atlas`；原新载体的inclusion chart，source=univ、target=V |
| parameter V | `smoothParameterDomain=L⁻¹' D`，L=`EuclideanSpace.equiv (Fin 3) ℝ`是真CL equivalence，从L2参数到现有Pi参数；由D开和L连续给开性 |
| φ / smooth | `smoothGraphCoordinates j q=rawGraph j q ∘ L`；实际rawGraph在D上C∞与CL map C∞复合；没有从C²字段推C∞，也没有宣称两种范数相等 |
| mem_target | q²=1、Ly∈D给真实rawGraph radiusSquare=1，经hSlice进入V，恰为实际chart target；不要求域外rawGraph落入V |
| spacelike | 实际 `fderiv φ y=(fderiv rawGraph (Ly)).comp L`；L和rawGraph导数均injective，非零w给非零实际切向量；原rawGraph cosmicTime germ给radialU=0，再由同原Tube metricField的实际正性推出旧smooth metric字段所需严格正性 |
| U / open | 同新载体的实际 `graphHemisphere j q={x | 0<q*xj}`，已证开 |
| image | `unitSlice ∩ U=e.symm '' (φ '' (L⁻¹'D))`；正向用真实hemisphere_inverse和L.symm选唯一free coordinates；反向先证合法target，再用实际chart.right_inv得到真实ambient坐标，再用rawGraph_hemisphere |
| ψ / continuous / left_inv | `L.symm ∘ freeProjection j`；真实连续映射；由freeProjection_rawGraph和L.symm_apply_apply得左逆 |

`unitSlice_smooth_isCompactSpacelikeHypersurface` 复用原同carrier的slice非空和紧性，按每个x的某个非零coordinate选j与q=±1，给整个S³的原smooth patch覆盖，包括整个W=0圆。没有丢失圆或只证明一个hemisphere，也没有把非紧patch本身称紧。

注意一般 `C2EmbeddedCompactSpacelikeHypersurface` 的局部图仅二阶；本稿没有定义它到旧smooth predicate的通用转换。升级来自这个具体rawGraph的独立C∞定理。

## 同 Sε 的实际收口

拟公开五个Gate接口：

- `gateSpacetime_smoothChronological ε`：既有同S `toC2_isChronological_iff` 消费已证 `gateSpacetime_chronological ε`。
- `gateSpacetime_smoothCausalGeneric ε`：新真实张量/ALLmax字典消费已证 `gateSpacetime_HPGeneric ε`。
- `gateSpacetime_smoothCompactHypersurface ε`：上述old-smooth patch构造在实际Vε上实例化，carrier正是原 `RestrictedSlice.unitSlice`。
- `gateSpacetime_smoothHPTrapping ε`：原 HPTrappingCondition 的第三支，明确给同unitSlice及其原smooth compact predicate。
- `gateSpacetime_HFixed ε`：将上述真实smooth三项组成原 `P07PlusSpec.HFixed`，无新增hyp。

private精确factory Nonempty实例与Stage39同样从已证actualanchor给出，未增加public Nonempty假设。原C² compact数据保持原样。

## 接续与边界

数学构造完整候选已seal，但所有新声明仍 **NOTCOMPILED/未根/未审actualtypes与axioms**；不得在HANDOFF中提前称HFixed生产声明已证。root可原样复制为一个新生产模块，以真实elaboration失败逐项修正，不改旧冻结N、H定义、锁环境或提高heartbeat。

主要实现核对点是section变量包含、CL equivalence的fderiv coercion、实际chart inverse与受限factory的Nonempty实例；稿中已显式给真proof和同carrier字典，不以假设或占位掩盖这些义务。目标不是新增数学hyp。

即使此H桥编译通过，ALL规定线WholeLineMix/N、高p实际TL负sixM稳定性、最终strict同S实例、G3严格逆失败和新finalV仍OPEN。原ABV COMPLETE、G1 mathready、Stage38正式冻结N与条件五支总链保持；本稿不实例化总端点链。Borde primary全文UNKNOWN保持。

本worker未运行Lean/lake/build/validator/source scanner，未改production/root/audit/scripts/HEAD/git/goal；只新建本四份notes材料。原FINAL审查任务已经结束，本稿不是新的FINAL验收。
