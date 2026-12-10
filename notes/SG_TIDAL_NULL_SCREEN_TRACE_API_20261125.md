# 实际 null screen operator 的自伴、坐标矩阵与 trace：最小草稿（2026-11-25 +08）

**NOT COMPILED / OPEN。** 只读当前生产/锁定 Mathlib，写两份新txt和本API/快照/回读；没有运行Lean/lake/validator/工程scanner，没有修改生产/root/audit/scripts/HEAD/旧回执，没有开子代理。读时HEAD `dee87610816ac1788919c1c8d5df7c49b95f9a00`。基于当前生产候选NullScreenQuotient与C2NullScreenOperator，后者在任务交接时仍为root独占r4运行；本草稿不冒称已获得Stage28整阶段回执。

- 第一txt `SG_TIDAL_NULL_SCREEN_SELFADJOINT_MATRIX_20261125.lean.txt`：76行，SHAddff986086e03fcfa29d8a2b149b939c4f1aace60cd6f0ca54b6d549f082635b。
- 第二txt `SG_TIDAL_NULL_SCREEN_TRACE_20261125.lean.txt`：57行，SHAb9399bb40288645e1808ba40f2113935f6e2a5e2f27a938cd7184560284c5a03。其拟import名C2NullScreenSelfAdjoint指第一txt的生产副本；root可合并第三模块/调整生产import，不回写历史txt。

所有拟新增声明均在实际namespace `SingularityLab.Geometry.NullScreenQuotient`。以下名字若来自两份txt，均为**未编译拟议新名**。

## 实际算子及自伴性

固定实际C² LorentzMetric M、x∈M.U和实际向量k。已有生产候选的Screen是实际ker(g(k,·))/内ambient span(k)，quotientForm来自实际g的liftQ₂，tidalOnScreen来自实际构造riemOp的mapQ；不输入quotient/curvature/provider字段。

`tidalOnScreen_selfAdjoint`尝试证明准确的Mathlib谓词：

```text
B.IsSelfAdjoint A  ↔  ∀q r, B(Aq,r)=B(q,Ar).
```

B=actual quotientForm，A=actual tidalOnScreen。两次真实quotient induction后，目标为g(R(v,k)k,w)=g(v,R(w,k)k)，依实际metric对称及已验M.tidal_form_symm hx w v k。此步本身不需null或k≠0；若要正定screen解释，则另需真正非零null条件，最终spec明确保留。不能将一个任意对称矩阵的属性当作实际曲率自伴性。

## 真实frame的坐标矩阵

先对任意实际point form b的真实null frame e/l写screenEquiv_screenVector和screenEquiv_symm_basisFun。输入仅实际bkk=bll=0、bkl=−1、k/e和l/e正交、screen orthonormal、dim4等真实代数等式；不供embedding、R或matrix字段。

当前生产screenEquiv通过实际coordinateLift的已证明injective/surjective与LinearEquiv.ofBijective构造，screenEquiv_mk是rfl。故实际[e_j]映到Pi.single j 1，再由线性等价injectivity导出Ψ⁻¹(Pi.basisFun j)=[e_j]。没有从某个独立基向量宣称它就是实际screen的代表元。

`tidalOnScreen_coordinate_matrix`的目标精确为

```text
LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
  (Ψ.conj actualA) i j = M.g x (e i) (M.riem x (e j) k k).
```

用toMatrix_apply、basisFun_repr、conj_apply_apply、上面的inverse basis、actual mapQ代表元公式与screenEquiv_mk，逐项直接计算。因此i是配对行、j是输入列；K不是转置、不是−K，且未输入actual K为字段。它正是已有tidalA的实际槽位g(e_i,R(e_j,k)k)。

## Trace与实际Ricci

第二txt先保留中间实际frame，使用**LinearMap.trace_conj'**：trace_Fin2(Ψ.conj A)=trace_Screen A。为从Screen移到Fin2，calc中明确使用该等式.symm。然后实际trace_eq_matrix_trace与刚计算的matrix给Σ_i g(e_i,R(e_i,k)k)，由真实M.ricci_null得到actual M.ricci x k k。

最外层trace_tidalOnScreen的输入只有：实际M、x∈M.U、gkk=0、k≠0、dim E=4。证明通过FormAlg.exists_null_frame (M.lorentz x hx) hk hk0 hdim产生l/e，再消费中间frame定理。不存在外供frame/provider或实际Ricci/trace相等结论字段。实际quotient坐标选择可依赖frame，但最后的scalar trace恒等式无需选择作输入。

actual_screen_operator_spec进一步合取actual quotient positive quadratic form、actual selfadjointness、actual trace=actualRicci，仍仅以上真实输入。正定条件来自实际Lorentz/null，未把非零perp向量都当正长度。该spec不定义任何新时空、曲线、全称N或global core。

## 锁定 Mathlib 精确 API

| 精确名字 | 实际源码及类型要点 |
|---|---|
| `LinearMap.IsSelfAdjoint` | SesquilinearForm/Basic:484；protected B谓词，定义为IsAdjointPair B B f f，实际∀x y,B(fx)y=B x(fy) |
| `LinearMap.IsAdjointPair` | 同文件:373；左右实际form/函数为参数 |
| `LinearEquiv.conj_apply_apply` | Algebra/Module/Equiv/Basic:738；e.conj A x=e(A(e.symm x)) |
| `LinearMap.trace_conj'` | LinearAlgebra/Trace:292；先f后e，trace R N(e.conj f)=trace R M f；草稿从左到右搬trace时取symm |
| `LinearMap.trace_eq_matrix_trace` | Trace:87；输入R、basis、actualendomorphism |
| `LinearMap.toMatrix_apply` | Matrix/ToLin:621；toMatrix b1 b2 f i j=b2.repr(f(b1 j))i |
| `Pi.basisFun_apply` | StdBasis:126；basisFun R η j=Pi.single j 1 |
| `Pi.basisFun_repr` | StdBasis:131；repr x i=x i |
| `NullScreenQuotient.screenEquiv_mk` | 当前实际生产候选:114；来自coordinateLift的ofBijective，actualmk坐标rfl |
| `LorentzMetricC2.tidal_form_symm` / `ricci_null` | LorentzFrameAlg实际C²声明；x∈U必须保留，不转用smooth同名接口 |

生产尝试可把两稿合并一个新C2NullScreenTrace模块，按selfadjoint→actualbasis→actualmatrix→trace→无frame公开消费者顺序检查。潜在Lean风险主要是`IsSelfAdjoint`定义自动展开、Pi.single索引等号方向、toMatrix/let-Ψ wrapper化简及implicit x域证明；数学不需要新增假设或提高heartbeat。

本点上块不构造quotient bundle拓扑或联络，不证明任意平行frame的O(2)关系、gauge/affine/reflection六矩阵相容。沿实际G/D未来逐点消费时必须保留D，不能把点上结论称global transport，也不推端点或G2/H/N。G1/G2/G3/新finalV/总goal仍OPEN；restricted S³两稿保持NOT COMPILED并暂停扩展，Stage28最终回执到齐后优先独立复核。
