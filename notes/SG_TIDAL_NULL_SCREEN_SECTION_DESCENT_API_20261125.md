# Whole-section quotient covDA descent：最小候选（2026-11-25 +08）

**NOT COMPILED / OPEN。** 88行txt仅为新生产候选，未运行Lean/lake/validator/scanner，未改production/root/audit/scripts/HEAD/旧回执，未开子代理。拟import已由root增量通过的C2NullScreenSectionGauge，拟生产C2NullScreenSectionDescent；本代理未替代根方新增模块验证，不将历史txt追认通过。

草稿 `notes/SG_TIDAL_NULL_SCREEN_SECTION_DESCENT_20261125.lean.txt` SHAa701ac917315d582bd58956300798447b599725a25240e22316a3a41048edc04。现有源实际SHA/HEAD见独占snapshot，未来Stage31回执到齐后优先只读复核。

## 精确输入与拟结果

实际C² S/atlas、sameγ和实际D，hF:S.IsNullFrameAlong γ l e D。两真实全函数V/W在每个s∈D满足AlongDiffAt，并有同actual k=velγ的perp条件hpV/hpW。输入的相等是

```text
∀s:D, nullScreenSection(γ,D,V,hpV,s)
        =nullScreenSection(γ,D,W,hpW,s).
```

拟公共 `nullScreenCovDA_congr_of_section_eq` 输出在同一actual fiber逐点

```text
∀s:D, nullScreenCovDA(γ,D,hF.geod,V,hV,hpV,s)
        =nullScreenCovDA(γ,D,hF.geod,W,hW,hpW,s).
```

不是只给某一个点的classEq；没有D=R、完整性、finite端点、extra dim4、Jacobi或covDA结果provider。hF明确含actualgeodesic/Dopen与fullparallel companion l，其正则性为实际AlongDiffAt，不供无定义smoothness字段。

## 实际可微gauge的恢复

显式定义全函数 `f(s)=S.gA γ l V s−S.gA γ l W s`，不用任意点wise选择c(s)。两个actual hasDerivAt_gA经真实hF.geod.curveDiffAt、l.parallel与hV/hW给HasDerivAt；相减立即证明f在每个合法s实际可微。

在固定s:D上展开真实nullScreenSection定义。Submodule.Quotient.eq与mem_ray_iff给actual `c k=V−W`。实际metric对称/cross给g(l,k)=−1，因此配对l后f=−c，向量代数给W=V+fk。只有c被临时取来作点上代数证明，最终gauge f是显式实际函数，正则性已经独立证明，故没有偷偷假设任意选择的c(s)可微。

Dopen把整个D上的W=V+fk提升为每个合法s的真实邻域germ。先用actual S.covDA_congr得到DW=D(V+fk)，Subtype.ext将两个实际Perp协变导数值识别，再用已验nullScreenCovDA_add_tangent给导数商类等式；成员证明的不同仅通过真实子类型等式/证明无关性，不新增几何输入。

## 准确已有API

- `S.nullPerp γ s` / `S.nullScreen γ s`：真实point Perp/Ray/Screen纤维；`nullScreenSection`、`nullScreenCovDA`接受whole实际field及真实domain上的perp/AlongDiff，不是点值endomorphism。
- `Submodule.Quotient.eq (Ray b k)`：`mk v=mk w ↔ v−w∈Ray`，差的方向决定f=−c，不能漏负号。
- `NullScreenQuotient.mem_ray_iff b k (v−w)`：存在c使c k=V−W。
- `S.hasDerivAt_gA`（C2Along:133）、`S.covDA_congr`（:146）、实际frame.cross/parallel_l、geod.curveDiffAt与geod.1.mem_nhds：全部现成actual接口。
- `nullScreenCovDA_add_tangent`（C2NullScreenSectionGauge）：消费实际fullD null/perp/AlongDiff、f在D可微，给同fiber导数类相等。直接复用，不重证物理index。

潜在Lean修复为b/k/v/w本地let与subtype coercion的defeq、quotient.mk unfold、CLM scalar simp和f函数delta展开；不需增数学hyp或升heartbeat。此为whole differentiable normal-section等价关系下的actualcovDA下降候选，不是完整bundle拓扑/截面正则性类别封闭证明。输出DV只是已定义的normal quotient section，未声称仅凭V一阶可微就使DV也一阶可微。

单点类相等不能推出导数类相等（V(r)=(r−s)e(r)在s类为0、导数类可非零）；本稿始终保留整个D相等和真实germ。G1余下connection包装/affine/frame反射链、G2/HN/G3/新finalV及总goal仍OPEN；独立affine57行稿亦保持NOT COMPILED。
