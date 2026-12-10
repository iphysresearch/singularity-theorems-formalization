# A：实际 SC 失效初始测地线与忠实 trapped inner（2026-11-24）

数学源码 `23a9959b0fccc4b1435dd283149896dd4ad8dbdb`，基 metadata `092538ab`，前一数学 `174e8f60`。A OPEN / B PROVED_GENERAL_GOAL_WITNESS / V FINAL_OPEN，原 A∧B∧V ACTIVE。七个新模块975行全部入生产根；这不是完整HP定理。

## 新定义、结果与全部额外假设

共同环境是同一实际 `S : LorentzSpacetimeC2 E X`、有限维实赋范 E、Hausdorff/second-countable 光滑 E-流形 X。没有光滑S强制转换、GH、Cauchy面或未定义regularity。

| 模块 | 实际新结果 | 精确额外条件与状态 |
|---|---|---|
| C2StrongCausalBase | 任意actual maximal geodesic 的union-domain extend/uniqueness；actual geod→CCPiece/Caus；cone正缩放、piece/velocity shift、纯拓扑cluster积辅助 | 实际geod、合法Icc、逐点causal cone；extend的交点位置/速度相等是数学条件，结论由实际最大性证明，不是provider |
| C2StrongFailureSphere | ¬actualSC→返回PW曲线；实际球面first/last exits及compact极限给s→p→r和(r,s)∈JBar，s/r≠p | 仅某点原C2StronglyCausalAt失效，未需chronology；实际compact chartball与closed CausIn已证，未假定limit curve/null line |
| C2JBarInitial | 两非反身causal links作ONE PW拼接保留物理中点；finite actual affine development后在中点真实重锚；`c2_jbar_initial` | chronology+该点¬SC⇒actual maximal G/D、whole-domain future/nonzero/null、ts/tr∈D且ts<0<tr、G0=p、(Gtr,Gts)∈JBar；允许物理首末相同，严格scalar不等于物理全局单射 |
| C2TrappedReduce | 新定义actual `C2IsLocallyAchronal`；compact local-achronal无无限下降Chron链；IFut/EFut的inner等式与原冻结future-trapped inner | 明确compact+local-achronal，非空另给；EFut紧性另给。并非chronology或compact EFut单独推出等式 |
| C2SpacelikeLog | generic C¹双点log在正定参数切空间局部严格类空，误差控制相对‖y₂−y₁‖ | 有限维C¹参数φ、continuous bilinear g、C¹ log/真实对角导数snd−fst/Φxx=0及原正定切向；所有在下一模块由actualSG26/metricC²实例化，无smooth几何挪用 |
| C2SurfaceLocalAchronal | same carrier真实embedding restriction+actual log positivity+actualSC排除任意全球Chron；D.carrier local-achronal；原冻结 `C2IsFutureTrapped (D.carrier\IFut D.carrier)` | local theorem仅真实C2EmbeddedCarrierChart、IsNullNormalSurfaceAt（C²/spacelike）和base actualSC；D全局消费者须hsc。最终inner需D+dim4+actualRicci+explicitcomplete反设+hsc；hsc尚未从HP导出，明确保留 |
| C2GeodesicArc | actualG合法[a,b]的标准[0,1] null arc/CCPiece及open-domain延拓；未来非零速度给任意过去界之后的实际不同物理点 | actual geod/whole-domain future/null、actual endpoints与a<b；不同点由实际chart clock非零导数证明，用于closed-null-loop分支 |

关键公共全名的公共前缀为 `SingularityLab.Geometry.LorentzSpacetimeC2`：`c2_jbar_initial`、`c2EFut_inner`、`c2_localAchronal_embedded_surface`、`C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_complete`。纯分析 `c2_spacelike_two_point_log` 位于 `SingularityLab.Geometry`。`audit/C2StrongInitialTrappedInnerCheck.lean` 只从生产根消费，显式保留hsc，并回归B原GoalWitness。

## 验证与控制条件

14项同源码检查真实rc0且完整性PASS：root9221 jobs；520生产/audit文件scan0 findings；新消费者/旧future+Cauchy前提反证/冻结goal/实际B回归；全库11909 constants/9115 public，公理闭包仅propext、Classical.choice、Quot.sound；七新模块逐一non-fresh kernel PASS。741项清单SHA `e3c3c84ee82f30e79015c724799e71c5e542657d94f39a53e1c59ad94b9a9f0b`；每run pre/post以及当前实际重算一致。回执 `logs/strong_initial_trapped_inner_checkpoint/receipt.json`。P07PlusSpec SHA保持 `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。

hsc是忠实已有数学谓词，但在最终HP链中的推导仍OPEN；不能以新结构字段隐藏它。有限边界development、实际SC失效返回曲线与initial G、same-carrier localachronality、inner等式都是已证，未把控制模型当真实任意时空。未增加新axiom/sorry/跳内核。

全部命令经项目唯一验证锁 `bash scripts/sg_scoped_verify.sh UNIQUE_TAG ...`：

- `si_committed_b_goal_regression_r1`: `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean` → 0 / PASS。
- `si_committed_consumer_audit_r1`: `lake env lean -DautoImplicit=false audit/C2StrongInitialTrappedInnerCheck.lean` → 0 / PASS。
- `si_committed_frozen_goal_audit_r1`: `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean` → 0 / PASS。
- `si_committed_global_audit_r1`: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean` → 0 / PASS。
- `si_committed_kernel_c2geodesicarc_r1`: `lake env leanchecker SingularityLab.Geometry.C2GeodesicArc` → 0 / PASS。
- `si_committed_kernel_c2jbarinitial_r1`: `lake env leanchecker SingularityLab.Geometry.C2JBarInitial` → 0 / PASS。
- `si_committed_kernel_c2spacelikelog_r1`: `lake env leanchecker SingularityLab.Geometry.C2SpacelikeLog` → 0 / PASS。
- `si_committed_kernel_c2strongcausalbase_r1`: `lake env leanchecker SingularityLab.Geometry.C2StrongCausalBase` → 0 / PASS。
- `si_committed_kernel_c2strongfailuresphere_r1`: `lake env leanchecker SingularityLab.Geometry.C2StrongFailureSphere` → 0 / PASS。
- `si_committed_kernel_c2surfacelocalachronal_r1`: `lake env leanchecker SingularityLab.Geometry.C2SurfaceLocalAchronal` → 0 / PASS。
- `si_committed_kernel_c2trappedreduce_r1`: `lake env leanchecker SingularityLab.Geometry.C2TrappedReduce` → 0 / PASS。
- `si_committed_legacy_regression_r1`: `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean` → 0 / PASS。
- `si_committed_root_r1`: `lake build SingularityLab` → 0 / PASS。
- `si_committed_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/C2StrongInitialTrappedInnerCheck.lean audit/C2CompactHorismosCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean` → 0 / PASS。

开发失败均保留：Initial r1为H/I局部别名下rewrite，r2加typed change后通过；GeodesicArc r1/r2为tactic缩进/parser和trD_self隐式e推断，r3修复。未修改数学假设。语义复核 `logs/strong_initial_trapped_inner_semantic_review.md` SHA `e0a30bf5da480e71371c7511f9407f149bcd79586562ed71246a910a34785d41`，披露四草稿作者复核及三个root新模块的独立源码阅读，不是最终V。

## 准确剩余义务

1. 验证实际null junction continuation与正向 `c2_jbar_propagate_null`，含闭合null分支；完成actual revC2曲线/测地线/Chron/Caus/JBar接口及同S后向propagation。
2. 实际闭开传播使初始JBar跨越任意conjugate pair，结合actual conjugate Chron与chronology矛盾，导出原HP假设下actualSC。此时才可消去上面inner消费者hsc。
3. p.538因果核心仍需actual Cauchy-horizon causal disconnection以及two-sided near-maximal/全子段length-maximal causal line排除。单侧边界null line与任意共轭点不能擅自冲突。
4. 原p.544全部三支、实际time reversal和真实最大有限仿射端点消费者仍待最终接合；非紧Cauchy仅独立Penrose子定理。A不加GH或coreprovider。
5. B数学 `94884642` 的同一实际连通光滑四维Window一般GoalWitness及finite maximal endpoint保持已证，不复做已验旧前提反证/点纤维。A和B都完成后才做同一提交最终隔离干净构建/fresh全依赖V。本阶段没有SCC/WCCC/EFE/曲率爆破/最大物理发展新结论。

## 全部生产声明类型（直接提取，证明见对应源码）

### C2StrongCausalBase

```lean
theorem IsMaximalSpacetimeGeodesic.extend {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) {ψ : ℝ → X} {J : Set ℝ}
    (hψ : S.IsSpacetimeGeodesic ψ J) {t₂ : ℝ} (ht₂J : t₂ ∈ J) (ht₂ : t₂ ∈ D)
    (hx : ψ t₂ = G t₂) (hvel : vel (E

theorem c2_ccPiece_geodesic {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.C2ConeAt (γ t) (vel γ t)) :
    S.CCPiece γ a b

theorem c2_caus_geodesic {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.C2ConeAt (γ t) (vel γ t)) :
    S.C2Caus (γ a) (γ b)

theorem C2ConeAt.smul {x : X} {v : E} (h : S.C2ConeAt x v) {a : ℝ} (ha : 0 < a) :
    S.C2ConeAt x (a • v)

theorem CCPiece.shift {γ : ℝ → X} {a b : ℝ} (h : S.CCPiece γ a b) (m : ℝ) :
    S.CCPiece (fun t => γ (t + m)) (a - m) (b - m)

theorem TLPiece.shift {γ : ℝ → X} {a b : ℝ} (h : S.TLPiece γ a b) (m : ℝ) :
    S.TLPiece (fun t => γ (t + m)) (a - m) (b - m)

theorem c2_vel_shift (γ : ℝ → X) (m t : ℝ) :
    vel (E

theorem c2_mem_of_mapClusterPt {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) {u : ℕ → Y} {z : Y} (hz : MapClusterPt z atTop u)
    (hu : ∀ n, u n ∈ K) : z ∈ K

theorem c2_mapClusterPt_fst {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.1 atTop (fun n => (u n).1)

theorem c2_mapClusterPt_snd {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.2 atTop (fun n => (u n).2)

theorem c2_mapClusterPt_prod_left {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (p, z) atTop (fun n => (x n, u n))

theorem c2_mapClusterPt_prod_right {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (z, p) atTop (fun n => (u n, x n))
```

### C2StrongFailureSphere

```lean
theorem c2_strongFailure_bad_neighborhood {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ U : Set X, U ∈ 𝓝 p ∧ ∀ V : Set X, V ∈ 𝓝 p → V ⊆ U →
      ∃ (c : ℝ → X) (a b t : ℝ), S.C2CausalCurveOn c a b ∧
        c a ∈ V ∧ c b ∈ V ∧ t ∈ Icc a b ∧ c t ∉ U

theorem c2_strongFailure_sphere_return {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
      (ρ κ ro ri : ℝ) (Φ : E → E → E),
      LocalComparisonAt S e he p ρ κ ro ri Φ ∧ ∃ r : ℝ, 0 < r ∧ r < ri ∧
      ∃ x y : X, x ∈ C2ChartBall.SB e p r ∧ y ∈ C2ChartBall.SB e p r ∧
        S.CausIn (chartBallSet e (e p) ro) p x ∧
        S.CausIn (chartBallSet e (e p) ro) y p ∧
        (x, y) ∈ S.C2JBar ∧ x ≠ p ∧ y ≠ p
```

### C2JBarInitial

```lean
theorem c2_caus_caus_exists_midpoint {x p y : X}
    (hxp : S.C2Caus x p) (hpy : S.C2Caus p y) (hxpne : x ≠ p) (hpyne : p ≠ y) :
    ∃ (q : ℝ → X) (a m b : ℝ), a < m ∧ m < b ∧
      S.IsPWFutureCausalC2 q a b ∧ q a = x ∧ q m = p ∧ q b = y

theorem c2_maximal_null_through_nonchron_midpoint {c : ℝ → X} {a m b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hnot : ¬ S.C2Chron (c a) (c b))
    (ham : a < m) (hmb : m < b) :
    ∃ (k : E) (ts tr : ℝ),
      S.IsMaximalSpacetimeGeodesic (S.maxGeo (c m) k 0) (S.maxDom (c m) k 0) ∧
      (∀ t ∈ S.maxDom (c m) k 0, S.C2ConeAt (S.maxGeo (c m) k 0 t)
        (vel (E

theorem c2_jbar_initial (hchr : S.C2IsChronological) {p : X}
    (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ (G : ℝ → X) (D : Set ℝ) (ts tr : ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      (∀ t ∈ D, S.gA G (vel G) (vel G) t = 0) ∧
      ts ∈ D ∧ tr ∈ D ∧ ts < 0 ∧ 0 < tr ∧ G 0 = p ∧ (G tr, G ts) ∈ S.C2JBar
```

### C2TrappedReduce

```lean
def C2IsLocallyAchronal (S : LorentzSpacetimeC2 E X) (Z : Set X) : Prop

theorem c2_no_descending_chain {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    {p : ℕ → X} (hpZ : ∀ k, p k ∈ Z) (hstep : ∀ k, S.C2Chron (p (k + 1)) (p k)) : False

theorem c2IFut_subset_c2IFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z) :
    S.C2IFut Z ⊆ S.C2IFut (Z \ S.C2IFut Z)

theorem c2_inner_nonempty_of_locallyAchronal {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    (hZn : Z.Nonempty) : (Z \ S.C2IFut Z).Nonempty

theorem c2EFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z) :
    S.C2EFut (Z \ S.C2IFut Z) = S.C2EFut Z

theorem c2_isFutureTrapped_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    (hZn : Z.Nonempty) (hE : IsCompact (S.C2EFut Z)) : S.C2IsFutureTrapped (Z \ S.C2IFut Z)
```

### C2SpacelikeLog

```lean
theorem c2_spacelike_two_point_log {x₀ : E} {R₀ : ℝ} (hR : 0 < R₀)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContinuousAt g x₀) {Φ : E → E → E}
    (hlogc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x₀, x₀))
    (hlogd : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x₀, x₀))
    (hself : ∀ x ∈ Metric.ball x₀ R₀, Φ x x = 0)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {φ : F' → E} {V : Set F'} {y₀ : F'} (hV : IsOpen V)
    (hφ : ContDiffAt ℝ 1 φ y₀) (hy₀ : y₀ ∈ V) (hφ0 : φ y₀ = x₀)
    (hsp : ∀ u, u ≠ 0 → 0 < g x₀ (fderiv ℝ φ y₀ u) (fderiv ℝ φ y₀ u)) :
    ∃ r > 0, Metric.ball y₀ r ⊆ V ∧
      (∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ R₀) ∧
      ∀ y₁ ∈ Metric.ball y₀ r, ∀ y₂ ∈ Metric.ball y₀ r, y₁ ≠ y₂ →
        0 < g (φ y₁) (Φ (φ y₁) (φ y₂)) (Φ (φ y₁) (φ y₂))
```

### C2SurfaceLocalAchronal

```lean
theorem c2_localAchronal_embedded_surface {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hsc : S.C2StronglyCausalAt (σ u₀)) :
    ∃ O ∈ 𝓝 (σ u₀), S.C2IsAchronal (Z ∩ O)

theorem C2EmbeddedFutureTrappedSurface.isLocallyAchronal_of_stronglyCausal
    (D : C2EmbeddedFutureTrappedSurface S) (hsc : S.C2StronglyCausal) :
    S.C2IsLocallyAchronal D.carrier

theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete)
    (hsc : S.C2StronglyCausal) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier)
```

### C2GeodesicArc

```lean
theorem c2_geodesic_normalized_null_arc {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t))
    (hnull : ∀ t ∈ D, S.gA G (vel G) (vel G) t = 0)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) :
    ∃ κ : ℝ, 0 < κ ∧
      S.IsSpacetimeGeodesic (fun r => G ((b - a) * r + a)) (Ioo (-κ) (1 + κ)) ∧
      S.CCPiece (fun r => G ((b - a) * r + a)) 0 1 ∧
      (∀ r ∈ Icc (0 : ℝ) 1, S.gA (fun u => G ((b - a) * u + a))
        (vel (fun u => G ((b - a) * u + a)))
        (vel (fun u => G ((b - a) * u + a))) r = 0) ∧
      (∀ r ∈ Ioo (-κ) (1 + κ), (b - a) * r + a ∈ D)

theorem c2_geodesic_exists_ne_before {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) {s t : ℝ} (ht : t ∈ D) (hst : s < t)
    (hfut : S.IsFutureVecC2 (G t) (vel G t)) :
    ∃ u ∈ Ioo s t, G u ≠ G t
```

