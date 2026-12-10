# 实际 frame 的 tidal / index / 六系数 covariance：草稿 API（2026-11-25 +08）

**NOT COMPILED / OPEN。** 三份txt只作最小生产尝试候选。未运行Lean/lake/validator/工程scanner，未改production/root/audit/scripts/HEAD/旧回执，未开子代理。前置full-parallel换frame稿同样仍NOT COMPILED；拟import名字C2NullParallelFrameChange、C2TidalFrameCovariance、MatrixODE.ScreenOrthogonalIndex指未来生产副本，不声称已有编译回执。Stage29回执到齐后先暂停此块转独立复核。

## 三稿与边界

- `SG_TIDAL_C2_TIDAL_FRAME_COVARIANCE_20261125.lean.txt`：63行，实际点M的R/g计算及同S/γ/D/t0消费。
- `SG_TIDAL_SCREEN_ORTHOGONAL_INDEX_20261125.lean.txt`：96行，实际密度/interval integral/six field/cMc代数。
- `SG_TIDAL_C2_SIX_FRAME_CONGRUENCE_20261125.lean.txt`：50行，实际sameS两个frames的有限窗口cMc消费。

精确SHA/当前HEAD/引用源SHA见本目录独占snapshot与readback。所有新声明均是草稿，不是已验theorem。

## 真实曲率合同

前置同一实际C² S、γ、实际D、t0∈D、两套full-parallel null frame，以及真实dim4，给显式常数Oij=gA(e_i,f_j)t0、eta_j=−gA(l,f_j)t0和D内真实向量展开。旧frame索引在行、新frame索引在列。

point helper始终使用实际M.riemOp和M.g：R(ΣOij e_i+eta_j k,k)k中R(k,k)k=0杀输入gauge；配对g(ΣOmi e_m+eta_i k,R...)中实际g_riem_tangent杀输出gauge。真实有限sum展开给**Kf=OᵀKe O**，不输入K/R/Γ/congruence字段。point helper本身无需O正交或k为null，只有真实展开和x∈U；actual frame wrapper用前置证明产生这些展开，且结论只在t∈D。

## 真正积分的index / cMc合同

纯dot引理直接证明u·((OᵀKO)v)=(Ou)·K(Ov)，不需K对称；OᵀO=I再给kinetic dot保持。tidalPair/indexIntegrand因此在同一O下变换。indexForm是原定义的真实interval integral，使用integral_congr比较点态密度；此一般表达式等式本身不声称任意W/P实际可积或互为导数。

六函数明确使用实际 `TidalSix=Fin3×Fin2`。T=screenSixChange O，

```text
T_(m,i),(n,j) = if m=n then O_ij else 0.
```

它把**新系数c送到旧系数Tc**，即I3 tensor O，非任意外供6×6控制。实际有限sum恒等式证明F_basis(Tc)=O F_basis(c)，prime同变；prime取真实deriv χ消费。tidalSixMatrix仍为原有限积分条目定义，完全没有改定义为TᵀMT。

cMc定理输入χ真实C∞以及K在实际uIcc(a,b)上ContinuousOn；故现有tidalSixMatrix_quadratic内部真实interval integrability条件闭合。随后actual index变换与真实six field/prime恒等式给

```text
c · M_(OᵀKO) c = (Tc) · M_K (Tc).
```

third wrapper保留sameS、γ、D、t0与两套fullparallel frame、a<b、Icc(a,b)⊆D、χ∞。先对原actual六矩阵条目做intervalIntegral.congr，用每个合法t的actualK covariance；Kold连续性从actualframe的AlongDiffAt和actualC² curvature给出，再消费纯cMc定理。不会用D外的frame扩张相等，也不设D=R。物理index解释可继续消费已验c2_tidalSixMatrix_physical_index；当前third稿只公开actual geometric cMc相等，没有另外伪列一个未证physical-index wrapper。

本最小块交付的是所有c的真实**quadratic-form equality**；尚无独立fullmatrix equality声明，也没有负证书双向迁移定理。对一般非对称K，仅所有c的相等不能单独恢复反对称部分；未来完整Mnew=TᵀMoldT可逐条用bilinear tidalPair积分证明，或在真实K对称下证明polarization。T的双侧正交/显式逆与negative-existence iff也需单独Lean lemma，不能把未写的这些登记闭合。

## 已核实 API 与编译风险

- C2AlongDefs.tidalA真实为gA(e_i,riemA(e_j,k,k))；C2AlongLocal.g_riem_tangent及riem_self都是actualC²声明。
- Matrix.dotProduct_mulVec（Data/Matrix/Mul:761）、vecMul_transpose（:1093）、mulVec_mulVec（:879）给纯dot合同；后者nested product归一化需mul_assoc方向一致。
- Fintype.sum_prod_type（Data/Fintype/BigOperators:271的to_additive生成声明）正确展开Fin3×Fin2的实际sum，不可当Fin6直接重排而漏索引。
- finiteTidalMatrix_quadratic和tidalSixMatrix_quadratic输入真实local continuity；prime是实际deriv χ的chosen tests，非独立字段。
- intervalIntegral.integral_congr按实际uIcc取点；actual wrapper先用a<b转Icc，再hsub入真实D。

未编译风险主要是CLM有限sum的smul/sum_apply化简、矩阵mulVec关联、Finite3×Finite2的simp规模、以及局部ContinuousOn matrix乘法的fun_prop；如有真实失败应root串行按实际error修生产副本，不改历史txt，不升heartbeat掩盖错误。

后续affine/reflection独立：实际γ(alpha*s+beta)、preimage D、速度alpha、companion alpha^-1，K拉回乘alpha²；有序区间换元因子|alpha|。负alpha时同cutoff需chi(1-u)=chi(u)及harmonic反射矩阵[[1,0,0],[0,cosω,sinω],[0,sinω,−cosω]]，再与O取tensor。当前三稿不实现这些API，也不宣称bundle/下降联络/任意quotient-parallel代表完整闭合。G1/G2/HN/G3/finalV/总goal继续OPEN。
