# Stage19 真实零邻域拼接与全punctured Lorentz metric 草稿

2026-11-25 +08。**两份新txt均NOT COMPILED / NOT IMPORTED**。只读生产/mathlib、只写新notes/logs；零Lean/lake/validator、未开额外代理、未改production/root/audit/scripts/HEAD/旧回执。root正独占将既有scalar/bound/glue草稿转生产修编；这些新运行不回写历史txt的未编译状态。

- `SG_TIDAL_RADIAL_TUBE_GLUE_20261125.lean.txt`，94行，SHA `c2f24b23237c9a8bf0e17170f9db66863a50b406046499ab65e9cb939b7d1954`。
- `SG_TIDAL_RADIAL_TUBE_METRIC_20261125.lean.txt`，105行，SHA `8ee5b0bb4c4b85974f8ac7220d0993deb01719f65f37090235dd8850d08af291`。

后段import预期前段生产模块 `RadialWarpTubeGlue`。父模块依赖采用实际TubeScalar/TubeBound命名；本草稿不借尚未封全阶段的验证。

## 真实全函数、域与零邻域

定义实际CLM值总函数

`Tube.metricField a Q L z = g a z + χ(z) • doubleCoframePerturbation(A,B,θ+,θ−) z`，

其中A/B、χ与θ±均为已明确的实际函数。实际域仍是 `domain={R>0}`；不为绕过极点而缩到W={circleSquare>0}。

对任意z∈domain且z∉W，circleSquare≥0与非正性给circleSquare=0；真实R分解给q²(z)=1。q²在domain实际C∞，所以真实邻域q²>1/2；通用ρ²≤1/100使该邻域ρ²≤q²，故已有F零区间引理推出χ在**整个邻域**恒零。这个scalar zero germ不需要a/Q/L正则性，因为ρ的通用上界对任意实际系数成立。

因此metricField在该邻域真实等于g0，而不是声称原angular共向量在W补集光滑。坏集合并非两个点：在unitSlice R=1上，W=0等价z0=z1=0、z2²+z3²=1，是一整条S¹。新证明覆盖整个W=0集合；建议后续统一称“角向图补集/W=0集合”。

## 实际C∞拼接与轴germ

W内χ、g0和原quadraticMetricField均有实际C∞；以真实恒等

`metricField = g0 + χ • (quadraticMetricField − g0)`

直接用actualCLM加/减/smul规则证明W内C∞。在W补集的domain点，用刚才的metricField=ᶠg0和mathlib `ContDiffAt.congr_of_eventuallyEq` 转移真实局部正则，再降为所需ContDiffWithinAt。这是每点local拼接的ContDiffOn domain证明，不需未定义partition/gluing/provider字段。

轴的另一个真实germ来自已有χ=ᶠ1，直接得metricField=ᶠquadraticMetricField于每个P(t,φ)。它允许未来消费actualmetricjet定理保留中心真实jet，但本稿不重新宣称曲率结论。

上述正则性输入仅a全线C∞、Q/L每标量分量全线C∞。光滑证明不需a>0；Lorentz构造下一段才使用实际严格正性。

## 从实际幅度界构造Lorentz metric

第二段从实际 `|χ(A+B)|≤2/25` 推出真实weighted amplitudes χA/χB的和在(−2,2)；不增加外供小幅度条件。在W内，实际metricField被证明等于DoubleNullUpdate.updated(g0,T,S,χA,χB)，实际S的unit/orthogonal、η=g0(S,·)均消费已验径向定理。通用实际双null代数给新Lorentz、Ttimelike和非零新causal向量的future iff radialU>0。

在domain\W点，真实zero germ的点值给metricField=g0，因此直接使用actualbackground Lorentz和g0(T,T)=−1；future方向由真实g_radial_left化为同一个radialU判据。既有fderiv_cosmicTime把radialU识别为实际cosmicTime导数，不是未定义时间函数。

`Tube.metric`草稿给实际LorentzMetric五字段：U=整个domain、isOpen_domain、g=metricField、实际拼接smooth、逐点实际Lorentz证明。输入准确为a:C∞、∀t a(t)>0、Q/L逐分量C∞。没有外供接收N、metricgerm、Hessian、Γ、Riem、端点或global-core字段。另给实际轴metric germ、真实U非空witness P(0,0)及真实T连续性，便于后续OpenMetric factory。

future iff仅在明确z∈domain、V≠0、metricField(V,V)≤0下证明；不是任意向量都被称为causal。域外原点的χ值及angular总函数值不被用于实际Lorentz域。

## 实际API与待编译风险

关键mathlib接口为ContDiffOn.contDiffAt(open mem_nhds)、ContDiffAt.congr_of_eventuallyEq（方向为新函数=ᶠ已光滑函数）、ContDiffAt.contDiffWithinAt，以及ContinuousAt.preimage_mem_nhds。CLM tensor恒等式只需ext U V和实际smul/add/sub代数。root已指出并在production修复glue草稿的Ioi preimage显式change、zero_smul/add_zero包装；历史txt不覆盖。后段仍需实际elaboration/内核验证，常数wrapper和curriedCLM simplification可能需修。

仍未构造本global metric的LorentzSpacetime/完整线/fullparallel/C²/具体Q/L曲率控制；未证明嵌入紧S³、Good/component/gates、allgeneric/allcomplete H/N、同线负L1/负矩阵或最终G2/V。U全domain使旧W=0集合不再被域排除，但不能把这一点当作全嵌入几何或全局因果hyp闭合。新goal保持OPEN。
