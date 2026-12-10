# 同一 actual null 的 concrete screen / full parallel：分段草稿

2026-11-25 +08。**未编译研究交付，未入root；不跑Lean/lake/validator、不改生产/root/audit/scripts/HEAD。** 主侧另行复制、修复和编译生产文件；下述历史txt不因生产incrementalPASS而回写为通过。G1 PARTIAL；G2/G3/最终V OPEN，bareg0仅控制。

- Pointwise：`SG_TIDAL_RADIAL_NULL_SCREEN_POINT_20261125.lean.txt`，144行，SHA **e7861b9f630637730b59d7b80f4c4dd78cf4ca131a78fe2aed597b471a46ed0c**。
- Actual parallel：`SG_TIDAL_RADIAL_NULL_SCREEN_PARALLEL_20261125.lean.txt`，151行，SHA **92d58631bab770ab81b510a343ef4f1a7678d96e813c02059adeacf56eeb690a**。
- Frame/tidal consumers：`SG_TIDAL_RADIAL_NULL_FRAME_CONSUMERS_20261125.lean.txt`，87行，SHA **299813c0598654f8590cbddb5fd58baa9f383ededbb6587ec948d0192f32b4e2**。

共382行候选，所有证明尝试仍需主侧实际编译，尤其CLM/map_smul/zero_smul、rewrite透明度、simp先后和scalar coefficient转换。Point生产copy已由主侧另run修复，历史txt仍NOT COMPILED；余段不借其回执。

## 明确点态向量与尺度

沿阶段12真实γ(s)，记P=γ、F=expτ*m(φ)、A=a(τ)、p=a′(τ)、b=a″(τ)、α=1/(sqrt2*A)、β=α/A、H=p/A。定义

`e_i=expτ/A * ev(i.val+2)`，`l=(A P−F)/sqrt2`，`k=γ′=αP+βF`。

P是actualunit时间场X，g(P,P)=−1；F是未归一化角切向，g(F,F)=A²、g(P,F)=0。有限四坐标计算实际g(e_i,e_j)=δij，g(e_i,k)=g(e_i,l)=0，g(l,l)=0，g(k,l)=−1；k的actualnull已由阶段12给出。l的尺度含A，不能误写成(P−F)/sqrt2。`u(l)=A/sqrt2`，而actualaffine `u(k)=α`。

actualRiemann公式给

`R(e_j,k)k = C e_j`，**`C=(1+p²−A b)/(2A⁴)`**。

故actualpairing构造的pointmatrix为C·Id₂。scalar系数先用inv_pow/mul_pow/sqrt2²=2独立化简，再由congrArg作用到实际e，避免试图让nlinarith自动乘一个未知向量坐标。actualRic=2C与阶段13的actualricA标量式一致；at cosmicTime0是C=−3/2、Ric=−3，静态尾部C=1/2、Ric=1。

## 真full parallel，非仅screen投影

来自真实Clocks/Kinematics：A′=pα、P′=αP+βF、F′=αF−βP及Aβ=α。因此

`e_i′=(1−H)α e_i`，actualΓ(k,e_i)=(H−1)α e_i，直接相消。

`l′=[pα+Aα+β]/sqrt2 * P`：原F系数(Aβ−α)/sqrt2真实为零。实际Γ的u/q收缩给

`u(l)=A/sqrt2`，`q(l,k)=−β/sqrt2`，

再由actualΓ_eq得到 **Γ(k,l)=−[pα+Aα+β]/sqrt2 * P=−l′**。不是只给出∇l沿k的比例或投影为零。

草稿先分别提供actual HasDerivAt、actual Γ等式；fullparallel公开结论不向消费者索要frame/tidal/connection证书。

## sameCarrier的实际rep/covDA桥

原`rep_chartAt`只断言一个点的代表值，不能单独替换deriv中的整个函数。实际singletonatlas可证明

`rep chart γ V = V`（函数等式），

因为对每个s，chartAt(γs)=chart且γs∈chart.source=univ，实际`trD_self`为id。随后由原covDA定义得到

`S.covDA γ V s = deriv V s + actualΓ(γs)(deriv(coe∘γ)s)(V s)`。

它不假定V或γ可微；在证明IsParallelAlong时，另由真实HasDerivAt提供其必要的代表可微性。该两项均被构造，不能只提供covDA=0而漏掉ParallelAt的DifferentiableAt条件。

可复用准确源码：Along.lean:99/128/245（trD_self/rep/covDA）；AlongODE.lean:453/463（ParallelAt及parallelAt_iff_chart）；RadialWarpSpacetime:47/61/62（chart_source/chartAt_eq/chartAt_apply）。不需要虚构全局R×S³图。C² lowering用C2AlongBridge的toC2_covDA/toC2_isParallelAlong_iff，保持sameS.toC2。

## 真实消费者候选及边界

第三段按原IsNullFrameAlong的九字段组装：actualgeodesic、l实际fullparallel、每个e_i实际fullparallel、k/l-null、cross−1、两个perp及orthonormal。所有字段来自前两段实际计算，无外部frame参数。

再把actualS.tidalA（定义是actualgA(e_i,actualriemA(e_j,k,k))）读取为Cτ·Id₂；利用已有`S.tidalA_trace_null`、真实E4 finrank=4与该具体frame证明 **actualRic=trace(actualK)**。C²消费使用`S.toC2_nullFrame_iff`及同度规tidalA lowering，不更换时空、曲线或仿射尺度。

该382行仍是未编译草稿，不能宣称已交付实际fullparallelframe。即使随后生产通过，也只给bareg0控制；不证明最终Q/L扰动保留同一frame/curve，不闭合Good开性/同component/双门/全部maxcausal generic/全部completeTL-null的N或P07PlusGoalWitness。实际一般最大域D不被本控制线已证univ取代。阶段13选定线非L¹结论仍仅属于指定(S,G)，不排除另一个目标null，也不自动¬NewFixed/H/N。
