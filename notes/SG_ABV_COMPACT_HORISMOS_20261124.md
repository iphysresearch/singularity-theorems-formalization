# A：同曲面法向生成线覆盖与紧 EFut（2026-11-24）

数学源码 `174e8f60bd2f64d49929a0607678e42c8d254eab`；基 metadata `7e5c273e`，前一数学验收 `3a1ab362`。A OPEN / B PROVED_GENERAL_GOAL_WITNESS / V FINAL_OPEN；原 A∧B∧V ACTIVE。本阶段不是完整 HP/Penrose 定理。

## 新定义、定理与假设

全部对象位于同一 `S : LorentzSpacetimeC2 E X`。共同环境为有限维实赋范 E、Hausdorff/second-countable 光滑 E-流形 X；不把 S 强制转成光滑 LorentzSpacetime。下面除明确列出的条件外，不要求 chronology、strong causality、GH、Cauchy 面、因果边界闭性或给定全局测地流。

| 生产模块 | 新证数学内容 | 额外假设与控制状态 |
|---|---|---|
| C2HorismosCausalWitness | 原 PW 因果曲线任意有序点的 Caus；非 Chron 首末⇒全像 achronal；EFut⊂frontier(IFut)；同一 source 的 witness 全像保持 EFut/frontier；非 source 点有实际有限 witness | 原实际 PW 曲线，或真实 EFut 成员且不在 source；无全局因果条件；反身 source 点单独处理 |
| C2BoundaryInitialNullArc | 有限 PW 边界曲线的实际单侧初始 null arc | 原曲线全像在同 IFut frontier；局部比较图和径向参数实际构造，无无限过去延伸 |
| C2TangentMaxGeoContinuity | intrinsic tangent 初值的图读出、actual famC/domC 等式、joint maxGeo 连续；紧初值×紧参数的实际流像紧 | 连续性仅 actual maximal domain；紧像须盒内各点在 actual domain；normal development 的 complete 消费者从实际 future-null 最大性证明域全实，不要求流 provider |
| C2InitialNormality | nonnormal future-null 方向由同一真实曲面上的起点立即作实际 Chron 连接；实际 EFut 端点迫使初速度正交全部曲面切向 | 同 `C2EmbeddedCarrierChart`、真实 null-normal surface（提供 C²/spacelike）、被测向量 null/future、T>0 与真实 Icc⊂maxDom；结论 normality 是证明，不是字段 |
| C2FiniteNullDevelopment | compact finite arc cover 的 scalar paste/forward development，全部弧实际接入同一 maxGeo | 仅给定有限闭参数区间上逐点真实局部 arc；正仿射 transport/重叠相容由既有几何证明，不要求全过去 ray cover |
| C2FiniteHorismosGenerator | 有限边界 witness 从其原初点整体发展到同一 actual maxGeo；任意 EFut\source 点在从同 source 出发的未来非零 null maxGeo 上 | 不需 normality、SC、complete；初始 v≠0/future/null、T>0、真实域成员与端点等式均构造 |
| C2NormalRayCoverage | actual maxGeo 非零仿射重参数（含实际域）；任意同 carrier 的 EFut\carrier 点落在某条实际 fixed-scale normal ray | D 为原 `C2EmbeddedFutureTrappedSurface S`；法向性、q、positive global mass m 和 b=mT 全部构造；不要求四维即可得到 bundle 成员 |
| C2CompactHorismos | 每条合法非负 normal ray 点实际属于同 carrier JFut；共同聚焦界和覆盖⇒同 carrier EFut 紧 | D、dim E=4、原 C2RicciConvergence，以及明确放在反证内部的 C2IsCausallyComplete；未用 chronology；K=carrier∪actual normalDev[0,2/ε]，证明 K⊂JFut、EFut⊂K、EFut=K\IFut，用 IFut open |
| C2CompactSourceMinimum | 非空紧 K 在 chronology 下有 inner 点；EFut 非空；inner 非空/闭/achronal | 原 chronology + K compact/nonempty；有限 chronological-future cover 的前驱循环实际产生 Chron loop；没有假设 inner 的 EFut 紧性 |
| C2HorismosInnerRelations | EFut achronal；achronal K⊂EFutK；EFutK⊂EFut(innerK)；achronal 情况 EFut 幂等；冻结 future-trapped source compact | 实际 C2 关系代数；一般只证明上述包含方向，绝不从它把紧性传给较大的集合 |

关键公共消费者（完整 namespace 均为 `SingularityLab.Geometry.LorentzSpacetimeC2`）：

```lean
C2EmbeddedFutureTrappedSurface.exists_fixedScaleNormalGeo_to_efut
C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment_of_complete
C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_complete
c2EFut_nonempty_of_compact_chronological
```

`audit/C2CompactHorismosCheck.lean` 从生产根调用前两条链，实际得到同 `D.carrier` 的 compact/nonempty EFut，并复核 B 的原 `actual_goalWitness`。所有十个模块显式入 `SingularityLab.lean`。几何 D 的原 compact/nonempty/trapping 是该分支的数学初始条件；统一 ε、法丛紧性、初始法向、实际 normalized ray 覆盖和 joint continuity 都是已证明结果。没有用 Minkowski 控制对象替代任意 D，也没有加入 smoothness/compactness provider。

## Lean 验证与证据

17项同源码检查均真实 rc0/结构完整性 PASS：root9214 jobs；513生产/audit文件词法 scan 0 findings；新消费者、旧 future/Cauchy 前提反证、冻结 witness、实际 B 回归；全库11874 constants/9084 public，公理闭包仅标准三项；十新模块逐个 non-fresh kernel PASS。此前26新 A 模块保持原验收。本次不是最终隔离/clean/fresh V。

绑定733项源码清单 SHA `3f87690123c61fdc79ae4dc0ee9a5a5d4b25c141cdc0579e1796a2ed98bc6373`。逐 run 的 pre/post 完全相同，且实际当前文件重算一致。回执 `logs/compact_horismos_checkpoint/receipt.json`。冻结 P07PlusSpec SHA 仍 `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。

所有命令均经 `bash scripts/sg_scoped_verify.sh UNIQUE_TAG ...` 串行执行：

- `ch_committed_b_goal_regression_r1`: `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean` → 0 / PASS。
- `ch_committed_consumer_audit_r1`: `lake env lean -DautoImplicit=false audit/C2CompactHorismosCheck.lean` → 0 / PASS。
- `ch_committed_frozen_goal_audit_r1`: `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean` → 0 / PASS。
- `ch_committed_global_audit_r1`: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean` → 0 / PASS。
- `ch_committed_kernel_c2boundaryinitialnullarc_r1`: `lake env leanchecker SingularityLab.Geometry.C2BoundaryInitialNullArc` → 0 / PASS。
- `ch_committed_kernel_c2compacthorismos_r1`: `lake env leanchecker SingularityLab.Geometry.C2CompactHorismos` → 0 / PASS。
- `ch_committed_kernel_c2compactsourceminimum_r1`: `lake env leanchecker SingularityLab.Geometry.C2CompactSourceMinimum` → 0 / PASS。
- `ch_committed_kernel_c2finitehorismosgenerator_r1`: `lake env leanchecker SingularityLab.Geometry.C2FiniteHorismosGenerator` → 0 / PASS。
- `ch_committed_kernel_c2finitenulldevelopment_r1`: `lake env leanchecker SingularityLab.Geometry.C2FiniteNullDevelopment` → 0 / PASS。
- `ch_committed_kernel_c2horismoscausalwitness_r1`: `lake env leanchecker SingularityLab.Geometry.C2HorismosCausalWitness` → 0 / PASS。
- `ch_committed_kernel_c2horismosinnerrelations_r1`: `lake env leanchecker SingularityLab.Geometry.C2HorismosInnerRelations` → 0 / PASS。
- `ch_committed_kernel_c2initialnormality_r1`: `lake env leanchecker SingularityLab.Geometry.C2InitialNormality` → 0 / PASS。
- `ch_committed_kernel_c2normalraycoverage_r1`: `lake env leanchecker SingularityLab.Geometry.C2NormalRayCoverage` → 0 / PASS。
- `ch_committed_kernel_c2tangentmaxgeocontinuity_r1`: `lake env leanchecker SingularityLab.Geometry.C2TangentMaxGeoContinuity` → 0 / PASS。
- `ch_committed_legacy_regression_r1`: `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean` → 0 / PASS。
- `ch_committed_root_r1`: `lake build SingularityLab` → 0 / PASS。
- `ch_committed_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/C2CompactHorismosCheck.lean audit/C2IntrinsicPostFocalCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean` → 0 / PASS。

开发期失败日志原样保留：generator source_r1 是 `rw ←f(a)=0` 误改参数 membership，source_r2修正为先取 StrictMono 再代入；normal coverage source_r1 是 lambda beta 归约的 rewrite，r2先 change；compact-source minimum source_r1 的 hstep 隐式参数推断，r2显式索引。它们不是新的数学前提。

生产集成/量词复核 `logs/compact_horismos_semantic_review.md`，SHA `5f0f6c9de1750be009dbbf5ccd372606ce20c4342b2d34eb9f1cb0d0b6075be2`。复核者也是草稿作者，披露为作者集成复核，不充作最终 V 独立外审。

## 距离原 P-03 / HP 的准确余链

1. 从原 chronology + every maximal causal geodesic contains conjugate pair 证明实际 C² strong causality。现成 chart balls/compact/exits、JBar 饱和、actual conjugate Chron 可复用；真实 SC failure 返回端点、同一 maxGeo initial 与前/后 JBar propagation 待接。
2. 对同一 embedded spacelike carrier 证明实际局部 achronality（使用已导出的 SC），再由 compact locally achronal inner extraction 取得冻结 `C2IsFutureTrapped`。本次 compact EFut 和 inner 非空/闭/achronal不能独自提供 inner 的 compact EFut；一般 `EFut(inner)=EFut` 未证。也可另证忠实 compact-source 强化核心，但不能改原冻结 HP target。
3. 实际 C² Cauchy horizon/development 到 causal disconnection，和带全部子段 length-maximal 性质的两侧 near-maximal/quasi-limit causal line；单侧过去 null generator 不排除任意别处 conjugate pair。
4. 原 p.538 核心后接 p.544 全三支、实际 time reversal、Ricci/generic completeness⇒conjugacy与最终有限最大仿射端点。重会聚支必须所有指定生成线，紧 hypersurface 必须同一嵌入集合。
5. 非紧 Cauchy 面仅用于独立 Penrose 子定理；HP 原文不加 GH/非紧 Cauchy。A和B同时完成后才执行同一提交最终 isolated clean/fresh V。没有 SCC/WCCC、EFE、曲率爆破或最大物理发展新结论。

B 保持数学 `94884642` 的同一实际连通光滑四维 Window一般 GoalWitness及真实有限最大仿射端点，详见 `notes/P07PLUS_BOUNCE_GOAL_REPORT_20261124.md`。旧强双类负补偿包未宣称；原冻结H/Old/New不变。

## 本次全部生产声明类型（直接从对应源码提取）

### C2HorismosCausalWitness

```lean
theorem IsPWFutureCausalC2.caus_between {c : ℝ → X} {a b s t : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : S.C2Caus (c s) (c t)

theorem IsPWFutureCausalC2.achronal_image_of_not_chron {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hnot : ¬ S.C2Chron (c a) (c b)) :
    S.C2IsAchronal (c '' Icc a b)

theorem c2EFut_subset_frontier_c2IFut (A : Set X) :
    S.C2EFut A ⊆ frontier (S.C2IFut A)

theorem IsPWFutureCausalC2.image_subset_efut {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (haA : c a ∈ A) (hbE : c b ∈ S.C2EFut A) :
    c '' Icc a b ⊆ S.C2EFut A

theorem exists_c2_efut_achronal_curve {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (x : X), x ∈ A ∧ ∃ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
      S.C2IsAchronal (c '' Icc a b) ∧
      (∀ t ∈ Icc a b, c t ∈ S.C2EFut A ∧ c t ∈ frontier (S.C2IFut A))

theorem exists_c2_efut_curve_local_null_arcs {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (x : X), x ∈ A ∧ ∃ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
      S.C2IsAchronal (c '' Icc a b) ∧
      ∀ t ∈ Ioc a b, ∃ u v : ℝ, a ≤ u ∧ u < t ∧ t ≤ v ∧ v ≤ b ∧ (t < b → t < v) ∧
        S.C2BoundaryNullArc A c u v
```

### C2TangentMaxGeoContinuity

```lean
noncomputable def c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E

noncomputable def tangentMaxGeo
    (z : C2TangentVectorTotalSpace (E

def tangentMaxGeoDomain : Set (ℝ × C2TangentVectorTotalSpace (E

theorem famC_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E

theorem domC_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E

theorem continuousAt_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E

theorem locRep_tangentMaxGeo
    (z : C2TangentVectorTotalSpace (E

theorem continuousAt_tangentMaxGeo {t : ℝ}
    {z : C2TangentVectorTotalSpace (E

theorem continuousOn_tangentMaxGeo :
    ContinuousOn (fun q : ℝ × C2TangentVectorTotalSpace (E

theorem isCompact_tangentMaxGeo_image
    {K : Set (C2TangentVectorTotalSpace (E

theorem C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment
    (D : C2EmbeddedFutureTrappedSurface S) {a b : ℝ}
    (hdom : ∀ q : S.c2NormalDirectionSet D.carrier, Icc a b ⊆ D.fixedScaleNormalDom q) :
    IsCompact ((fun q : ℝ × C2TangentVectorTotalSpace (E

theorem C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (a b : ℝ) :
    IsCompact ((fun q : ℝ × C2TangentVectorTotalSpace (E
```

### C2BoundaryInitialNullArc

```lean
theorem c2_boundary_initial_null_arc {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b)
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A)) :
    ∃ v : ℝ, a < v ∧ v ≤ b ∧ S.C2BoundaryNullArc A c a v
```

### C2InitialNormality

```lean
theorem c2_exit_of_nonnormal {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {k : E} (hk : gBase S σ u₀ k k = 0)
    (hkf : S.IsFutureVecC2 (σ u₀) k)
    {w : Fin d → ℝ} (hw : gBase S σ u₀ k (surfTan σ u₀ w) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ C.parameterDomain,
      S.C2Chron (σ u) (S.maxGeo (σ u₀) k 0 t)

theorem c2_initial_normal_of_endpoint_mem_efut {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {k : E} (hk : gBase S σ u₀ k k = 0)
    (hkf : S.IsFutureVecC2 (σ u₀) k) {T : ℝ} (hT : 0 < T)
    (hseg : Icc 0 T ⊆ S.maxDom (σ u₀) k 0)
    (hE : S.maxGeo (σ u₀) k 0 T ∈ S.C2EFut Z) :
    ∀ w : Fin d → ℝ, gBase S σ u₀ k (surfTan σ u₀ w) = 0
```

### C2FiniteNullDevelopment

```lean
theorem c2_boundary_scalar_paste {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hb0 : b ≤ 0)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g (Icc m b))
    (hmf : StrictMonoOn f (Icc a m)) (hmg : StrictMonoOn g (Icc m b))
    (hfg : f =ᶠ[𝓝[Iic (0 : ℝ)] m] g) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc a b) ∧ StrictMonoOn h (Icc a b) ∧
      EqOn h f (Icc a m) ∧ EqOn h g (Icc m b) ∧
      h =ᶠ[𝓝[Iic (0 : ℝ)] a] f ∧ h =ᶠ[𝓝[Iic (0 : ℝ)] b] g

theorem c2_boundary_compact_development_on
    {a b : ℝ} (hcover : ∀ t ∈ Icc a b, ∃ q : C2BoundaryArcChart S A c, t ∈ q.window)
    (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (hbq : b ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧ f =ᶠ[𝓝[Iic (0 : ℝ)] b] R.scalar

theorem c2_boundary_compact_development_forward_on
    {a b : ℝ} (hcover : ∀ t ∈ Icc a b,
      ∃ q : C2BoundaryArcChart S A c, t ∈ q.window)
    (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (haq : a ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qR : C2BoundaryArcChart S A c) (RR : qR.Realization p₀ v₀),
      b ∈ qR.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧
        c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] R.scalar ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] b] RR.scalar
```

### C2FiniteHorismosGenerator

```lean
theorem exists_c2_finite_boundary_development {A : Set X} {c : ℝ → X} {a : ℝ}
    (hc : S.IsPWFutureCausalC2 c a 0)
    (hfront : ∀ s ∈ Icc a 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (v₀ : E) (f : ℝ → ℝ), v₀ ≠ 0 ∧ S.IsFutureVecC2 (c a) v₀ ∧
      (S.met (c a)).g (chartAt E (c a) (c a)) v₀ v₀ = 0 ∧
      ContinuousOn f (Icc a 0) ∧ StrictMonoOn f (Icc a 0) ∧ f a = 0 ∧ 0 < f 0 ∧
      ∀ s ∈ Icc a 0, f s ∈ S.maxDom (c a) v₀ 0 ∧
        c s = S.maxGeo (c a) v₀ 0 (f s)

theorem exists_c2_future_null_maxGeo_to_efut {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (p : X), p ∈ A ∧ ∃ (v₀ : E) (T : ℝ),
      v₀ ≠ 0 ∧ S.IsFutureVecC2 p v₀ ∧
      (S.met p).g (chartAt E p p) v₀ v₀ = 0 ∧
      0 < T ∧ T ∈ S.maxDom p v₀ 0 ∧ y = S.maxGeo p v₀ 0 T
```

### C2NormalRayCoverage

```lean
theorem c2_maxGeo_comp_mul {p : X} {v : E} {a t : ℝ} (ha : a ≠ 0)
    (ht : a * t ∈ S.maxDom p v 0) :
    t ∈ S.maxDom p (a • v) 0 ∧
      S.maxGeo p (a • v) 0 t = S.maxGeo p v 0 (a * t)

theorem C2EmbeddedFutureTrappedSurface.exists_fixedScaleNormalGeo_to_efut
    (D : C2EmbeddedFutureTrappedSurface S) {y : X}
    (hy : y ∈ S.C2EFut D.carrier) (hyA : y ∉ D.carrier) :
    ∃ (q : S.c2NormalDirectionSet D.carrier) (b : ℝ),
      0 < b ∧ b ∈ D.fixedScaleNormalDom q ∧ D.fixedScaleNormalGeo q b = y
```

### C2CompactHorismos

```lean
theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_mem_jfut
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) {t : ℝ} (ht0 : 0 ≤ t)
    (htD : t ∈ D.fixedScaleNormalDom q) :
    D.fixedScaleNormalGeo q t ∈ S.C2JFut D.carrier

theorem C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete) :
    IsCompact (S.C2EFut D.carrier)
```

### C2CompactSourceMinimum

```lean
theorem c2_inner_nonempty_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (K \ S.C2IFut K).Nonempty

theorem c2EFut_nonempty_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (S.C2EFut K).Nonempty

theorem c2_inner_closed_achronal_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (K \ S.C2IFut K).Nonempty ∧ IsClosed (K \ S.C2IFut K) ∧
      S.C2IsAchronal (K \ S.C2IFut K)
```

### C2HorismosInnerRelations

```lean
theorem c2IsAchronal_c2EFut (K : Set X) : S.C2IsAchronal (S.C2EFut K)

theorem C2IsAchronal.subset_c2EFut {K : Set X} (hK : S.C2IsAchronal K) :
    K ⊆ S.C2EFut K

theorem c2EFut_inner_superset (K : Set X) :
    S.C2EFut K ⊆ S.C2EFut (K \ S.C2IFut K)

theorem c2EFut_idempotent_of_achronal {K : Set X} (hK : S.C2IsAchronal K) :
    S.C2EFut (S.C2EFut K) = S.C2EFut K

theorem C2IsFutureTrapped.isCompact {K : Set X} (hK : S.C2IsFutureTrapped K) :
    IsCompact K
```

