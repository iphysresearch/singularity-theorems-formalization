# 实际 quotient-covDA 的最小桥：准确API/拟type（2026-11-25 +08）

**NOT COMPILED / OPEN，只有notes API，没有新增生产theorem。** 本代理未运行Lean/lake/validator/scanner，未改生产/root/audit/scripts/HEAD/旧回执，未开代理。不重做现有物理index gauge证明，不声称bundle topology/connection已闭。Stage30三回执到齐后立即暂停此任务转只读复核。

## 已有真实 API

- `AlongDiffAt γ V t`（C2AlongDefs:52）是真实preferred chart的代表函数可微，不是无定义regularity。
- `S.hasDerivAt_gA hγpoint hV hW`（C2Along:133）给真实gA乘积法则，导数为gA(DV,W)+gA(V,DW)。
- `hγ.parallel_vel S`（C2Along:323），输入真实S.IsSpacetimeGeodesic γ D，输出实际k=vel γ沿D fullparallel，含AlongDiffAt与covDA k=0。
- `S.covDA_add hV hW`（C2Along:172）与 `S.covDA_fsmul hf hV`（C2ConjIndex:61）。fsmul精确要求DifferentiableAt ℝ f t及AlongDiffAt γ V t，输出D(fV)=f'V+fDV。
- `c2ScreenLift_gauge_covDA`（C2TidalScreenGauge:43）已证明实际screen lift加ρk时DN+ρ'k；`c2ScreenLift_indexDensity_gauge/indexForm_gauge`已证明实际物理index不变。
- `c2ScreenRepresentative_covDA`（C2ScreenRepresentative:18）已证明e_i+η_i k的真实导数是η_i' k，不是fullparallel；representative_indexForm和physical_representative_index已有真实消费者。
- `NullScreenQuotient.Perp/Ray/Screen/mem_ray_iff` 是已验实际商；`Submodule.Quotient.eq`（Quotient/Defs:80）精确mk u=mk v iff u−v∈Ray。

本次未查到对**任意**AlongDiffAt V独立命名、直接返回g(k,DV)=0的现成通用lemma。现有screen lift专例可复用其证明原料；任意V桥只需下述短新引理，不误称已有结果。

## 最小拟type与证明图

以下为type proposals，未编译；E/X/S使用现有C²时空和实际atlas约束。保持真实γ/D，ht:t∈D，hγ:S.IsSpacetimeGeodesic γ D。

```lean
-- Proposed type only:
perp_covDA_of_perp_germ
  (hγ : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
  (hV : AlongDiffAt γ V t)
  (hp : S.gA γ (vel γ) V =ᶠ[𝓝 t] fun _ => (0:ℝ)) :
  S.gA γ (vel γ) (S.covDA γ V) t = 0

perp_covDA_of_perpOn
  (hγ : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
  (hV : AlongDiffAt γ V t)
  (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0) :
  S.gA γ (vel γ) (S.covDA γ V) t = 0
```

第二type用hγ.isOpen/实际D成员建立第一type的真实germ，不可从一个点的正交值微分。第一type用真实pairing乘积法则、parallel_vel的Dk=0，得到HasDerivAt g(k,V) g(k,DV)；germ=0又给HasDerivAt同函数0，导数唯一性给结论。此桥不需要额外假设k为null或C1全局V；只用V在t真实AlongDiffAt和邻域正交。

接着拟议通用actual gauge derivative：

```lean
covDA_add_tangent
  (hγ : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
  (hV : AlongDiffAt γ V t) (hf : DifferentiableAt ℝ f t) :
  S.covDA γ (fun s => V s + f s • vel γ s) t =
    S.covDA γ V t + deriv f t • vel γ t
```

用现有rep_fsmul给fk实际AlongDiffAt，covDA_add/fsmul与Dk=0直接证明；这是现有专例的最小任意V包装，不重证明物理index。

## 真商类型包装与gauge下降

每个合法t固定真实 `b_t=(S.met(γ t)).g(chartAt E(γ t)(γ t))`、`k_t=vel γ t`。给定null沿D（∀s∈D,gA(k,k)s=0）、hp的邻域正交及hV，可真实构造

```text
v_t : Perp b_t k_t := <V(t), hp_at_t>
dv_t : Perp b_t k_t := <covDA γ V t, perp_covDA...>
```

dv_t的membership由上述新lemma证明，**不能作为输入字段**。对任意实r，点上generic helper应由Submodule.Quotient.eq及mem_ray_iff证明

```text
mk(<v+r k, actual_perp>) = mk(v).
```

输入实际bkk=0和v∈Perp；差向量实际等于rk，所以真实Ray membership成立。这个helper无需f可微。

令W(s)=V(s)+f(s)k(s)。实际nullness与hp在D开邻域保证W同样perp；hV/hf保证实际AlongDiffAt。使用真实covDA_add_tangent先得到DW(t)=DV(t)+f'(t)k_t，再用同一实际point quotient helper，得

```text
[W(t)] = [V(t)]       in actual Screen b_t k_t
[DW(t)] = [DV(t)]     in the SAME actual Screen b_t k_t.
```

因此perp/gauge导数商类可在**可微截面germ的gauge等价**下下降。不要定义一个仅由单点q:Screen_t决定的endomorphism q↦[DV(t)]：DV取决于邻域数据。例V(s)=(s−t)e(s)的点类为0，但平行screen e给其导数类[e(t)]非零，故“任意同point quotient class决定同导数”是错误命题。正式bundle连接仍需截面/germ类型、局部识别与代表相容，不在本最小桥自动完成。

实际域始终D；null/perp可由真实full null frame条件给出，或明确列数学假设。若W−V仅于D上等于fk，须先用D open取得实际邻域germ，再消费covDA_congr；不能用单点Eq替代。f只在t可微即可做该点桥，沿D版本要求∀t∈D可微。

现有实际screenLift/representative的物理index gauge消费者继续直接复用，其端点admissibility与density可积边界不因本商包装而改变。不添加结论provider、D=R、globalcomplete或共轭/端点假设。G1 bundle/affine/reflection、G2/HN/G3/新finalV/总goal仍OPEN。
