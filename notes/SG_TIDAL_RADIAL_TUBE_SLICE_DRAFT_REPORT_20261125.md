# Stage20 same-carrier unit slice 与实际正平面草稿

2026-11-25 +08。**NOT COMPILED / NOT IMPORTED**。代码 `notes/SG_TIDAL_RADIAL_TUBE_SLICE_20261125.lean.txt`，102行；SHA `08a9a5651c181ff26f59391526372aa3b8dca1d16079ed4b98489383d1f100a2`。只读生产/mathlib、只写新notes/logs；未运行Lean/lake/validator、未开子代理、未改production/root/audit/scripts/HEAD或旧回执。root正独占验TubeSpacetime/真实null/frame，草稿不借那些未来回执，也不把此前局部时空测试直接视为新global时空测试。

## 实际定义与拓扑义务

草稿import新 `RadialWarpTubeSpacetime` 及旧 `RadialWarpSlices`，在**同一实际** `OpenMetric.Carrier (Tube.metric a ha hp Q L hQ hL)` 上定义

`Tube.unitSlice={x | radiusSquare(val x)=1}`。

a全线C∞、∀t a(t)>0、Q/L各分量全线C∞都是已有真实metric参数；没有另加紧性/连通性/nonempty字段。实际值域M.U=原punctured domain，因此对旧unitSliceCoords的每一点，使用旧已证unitSliceCoords_subset_domain构造新carrier成员，证明

`val '' Tube.unitSlice = RadialWarp.unitSliceCoords`。

新carrier的实际 `OpenMetric.val_isOpenEmbedding M` 给embedding，mathlib `IsEmbedding.isCompact_iff` 把已验unitSliceCoords_isCompact转为**新同载体**的紧性；T2上的compact.isClosed给闭性。非空witness是实际ev0，radiusSquare_ev 0=1。没有用旧carrier上的nonempty或compact witness冒充新carrier。

另给全部u²+v²=1的实际点![0,0,u,v]的新carrier/slice见证，因此保留整条W=0圆，非仅两个“极点”；cosmicTime=0直接由实际R=1证明。这仍只是实际坐标集与其真实subtype包含，不是全嵌入图证明。

准确API：OpenMetricSpacetime.val_isOpenEmbedding；旧Slices.unitSliceCoords_subset_domain/isCompact、radiusSquare_ev；mathlib Topology/Compactness/Compact.lean:1003 `IsEmbedding.isCompact_iff`。

## 全domain的实际radial正平面

独立核心lemma只需实际a>0、实际Q/L函数、z∈domain、V≠0、radialU(z,V)=0，证明 `0<Tube.metricField a Q L z V V`。它不需要Q/L正则性来证明点态代数，也不输入positive remainder或spacelike结论。

W内，已验weighted_amplitude_bounds给实际χA+χB∈(−2,2)；实际S单位/与T正交。通用DoubleNullUpdate.positiveRemainder_pos给P(V)>0；其self_eq_positiveRemainder给actualupdated(V,V)=P+2u updated(T,V)。实际u=−g0(T,V)=radialU=0，所以交叉项实际消失，得到metricField(V,V)=P>0。

W外，实际metricField=g0，g_radial_left与radialU=0给g0(T,V)=0，再用已验g_pos_of_perp_radial得到严格正性。两条分支均是actualmetric计算；没有供给新normal-frame/tangent provider。

## slice消费者与明确边界

最后给同一x∈Tube.unitSlice上的实际M.g正性，分别接radialU=0和edot(x,V)=0；后者由实际radialU=edot/R消去。另给**同一新Tube.spacetime**的真实表达

`0 < ((S.met x).g (chartAt E4 x x) V V)`，

不发明S.g方法。该式通过新factory定义字典消费相同coordinate正性；如真实elaboration需要，可显式展开OpenMetric.spacetime_met/chartAt_apply。slice成员hx只是将全domain正平面结论定位在这份实际compact载体上；核心正性本来对全部domain成立。

**未构造embedded hypersurface的3维图，未证明其实际切映射像恰为radialU kernel。** 不把plane正性等同已经得到spacelike embedded hypersurface，不从compact坐标集自动推出HP几何入口。实际embedded charts、参数rank/载体兼容、全H/N/Good/gates、两测试族/负L1与负矩阵、G2和新finalV仍保持OPEN。历史txt即使被root转生产并修编也不回写成PASS。
