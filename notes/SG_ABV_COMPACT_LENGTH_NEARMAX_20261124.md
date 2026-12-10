# A：实际端点长度竞争者、紧集统一长度界与近极大家族（2026-11-24）

数学源码 `cd7c998cc684a9a4243cbe4f82bbc1c925aedfdf`，基 metadata `2a96ed70`，前一数学 `1621a5ca`。七新模块1045行全部入根，14项同源码检查PASS。A OPEN / B PROVED_GENERAL_GOAL_WITNESS / V FINAL_OPEN，原 A∧B∧V ACTIVE。本次构造真实近极大族，尚未构造最终双侧极限测地线。

## 主要公共定理与假设

共同环境是有限维实赋范E、Hausdorff/second-countable光滑E-流形X、同一actual `S : LorentzSpacetimeC2 E X`（实际C² metric/C0 timeField）；没有加强为smooth metric，没有GH/Cauchy/complete/dim4额外hyp。公共前缀 `SingularityLab.Geometry.LorentzSpacetimeC2`。

```lean
exists_c2_end_nbhd_in
exists_c2_start_nbhd_in
c2_chron_open_len_in
exists_properTimeC2_bound_of_compact
exists_bound_c2CLIn
exists_c2_nearMax_family
```

端点三定理从原actual有限PW future timelike c[a,b]、η>0与端点的实际邻域W出发，构造附近端点之间的actualPW timelike竞争曲线，保持精确端点，长度>原长−η，并控制全部物理像在原曲线紧像∪指定两端邻域。由真实末piece切去长度<η的短尾，再用实际joint coneT开放构造chart line；没有要求piece接点可微，没有把长度连续性当新hyp。

统一界精确为：actual compact K及每x∈K的actual C2StronglyCausalAt x，推出存在ONE B≥0，使所有实a/b、所有原finitePW causal c[a,b]，只要全像在K，就有actual properTimeC2≤B。该B覆盖所有端点和所有有限参数区间，不是假定端点固定。原HP hchr+hconj已证actualSC，可直接消费。

近极大家族：原chronology、actualSC以及所有n的actualChron(pₙ,qₙ)，推出actual compact Cₙ渐含每个紧集，实际非退化PW causal cₙ[aₙ,bₙ]全像在Cₙ、精确首末pₙ/qₙ，且所有原C2CLIn(Cₙ,pₙ,qₙ,ℓ)满足ℓ<length(cₙ)+1/(n+1)。每Cₙ由含真实初始connector的compact exhaustion成员构造，Nn≥n；不声称N单调。所有竞争长度非空且有界后真实取real sSup近点，不是provider字段。

## 新定义、模块与全部条件状态

| 模块 | 内容 | 条件与状态 |
|---|---|---|
| C2CausalLengthBase | 纯PWC2原piece选择/sharedparameter glue；actual properTime非负；C1短尾length→0；actualtime/parameter reversal length；jointactualconeT开放 | 原piece/合法interval、metricC²与timeC0实际Regularity。无长度连续/极大/limit provider |
| C2EndpointLength | 上述真实end/start/twoendpoint长度/像竞争者 | 原actualPW timelike、η>0和真实nhds。非空竞争曲线和精确端点全构造 |
| C2LengthInside | 透明actual C2CLIn/C2TL、exact concat retaining both readings、任意闭点split及add3/restrict；nearmax子段替换排更长TL | `c2_not_TL_of_nearMax`仍明确需actual family/参数有序/端点收敛及每ε的subsegment upperlength。hmax已由本次family构造，累计upperlength尚待actualQL链证明，不能冒称全line最大 |
| C2GreedyCausalCover | 原PW connector在实际finiteSC邻域cover下分成≤Fcard段；端点clV_i、全cell在真实R_i；真实积分有限分解 | 中间finitecover facts是明确math条件，下一模块完整实际构造，不是最终新globalhyp |
| C2FiniteCausalCover | actualC2LocalChart.outerSet/logLength及joint连续；全PW trace内长度≤actual logRho；透明finite actual SC cover及真实existence | 仅actualSC atK+actualcompact K构造全部local chart/SC/neighborhood/closure/cover事实，record无global length字段 |
| C2CompactCausalLength | 各compact clV_i²上真实连续logRho界Bi；M=Σ|Bi|，ONE B=Fcard*M bound全部connector；CLIn bound | 所有局部界和有限分解/SCcover已由定理证明，最终hyp仅actualcompact+SC atK；无endpoint restriction/complete/GH |
| C2NearMaxFamily | 上述actual compact exhaustion+realSup选择真实nearmax family | 原chrono+actualSC+actualChron endpointpairs；排reflexive branch用原chrono，不以空曲线族获得极大性；完整family非空/像/端点/hmax全部证明 |

`C2CLIn C x y ℓ` 的约定是零反身替代(x=y∧ℓ=0)，或一条全像在C的实际PW causal曲线且ℓ等于其actualproperTime。零反身替代本身不要求x∈C；不得从它推出C内真实非零曲线。统一B≥0覆盖该约定，nearmax选择中原Chron+chrono强制pₙ≠qₙ，实际选择的是非反身PW分支。`C2TL` 始终要求一条actualPW timelike竞争曲线及严格长度比较。

## 入口、命令与证据

七模块显式进入 `SingularityLab.lean`，累计B检查点后的64新A模块全部入根。`audit/C2CompactLengthNearMaxCheck.lean` 从生产根用原hchr+hconj实际推出SC并消费compact uniform bound及完整∃family类型，回归B原GoalWitness。

14项同源码真实rc0/结构PASS：root9242 jobs；542生产/audit文件scan0 findings；新消费者、旧future/Cauchy反证、冻结goal、实际B回归；全库12090 constants/9265 public，仅标准三公理；七模块逐一non-fresh kernel PASS。765项清单SHA `bd64675ea41d1fb418de731442a77e9026ea64f8e6d7016235d1dbdbed0683b7`，每pre/post/current重算一致。回执 `logs/compact_length_nearmax_checkpoint/receipt.json`。原C2HPDefs/C2HP1970Statement/P07PlusSpec相对B94884642不变；P07PlusSpec SHA仍 `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。

全部命令经唯一项目锁 `bash scripts/sg_scoped_verify.sh UNIQUE_TAG ...`：

- `nm_committed_b_goal_regression_r1`: `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean` → 0 / PASS。
- `nm_committed_consumer_audit_r1`: `lake env lean -DautoImplicit=false audit/C2CompactLengthNearMaxCheck.lean` → 0 / PASS。
- `nm_committed_frozen_goal_audit_r1`: `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean` → 0 / PASS。
- `nm_committed_global_audit_r1`: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean` → 0 / PASS。
- `nm_committed_kernel_c2causallengthbase_r1`: `lake env leanchecker SingularityLab.Geometry.C2CausalLengthBase` → 0 / PASS。
- `nm_committed_kernel_c2compactcausallength_r1`: `lake env leanchecker SingularityLab.Geometry.C2CompactCausalLength` → 0 / PASS。
- `nm_committed_kernel_c2endpointlength_r1`: `lake env leanchecker SingularityLab.Geometry.C2EndpointLength` → 0 / PASS。
- `nm_committed_kernel_c2finitecausalcover_r1`: `lake env leanchecker SingularityLab.Geometry.C2FiniteCausalCover` → 0 / PASS。
- `nm_committed_kernel_c2greedycausalcover_r1`: `lake env leanchecker SingularityLab.Geometry.C2GreedyCausalCover` → 0 / PASS。
- `nm_committed_kernel_c2lengthinside_r1`: `lake env leanchecker SingularityLab.Geometry.C2LengthInside` → 0 / PASS。
- `nm_committed_kernel_c2nearmaxfamily_r1`: `lake env leanchecker SingularityLab.Geometry.C2NearMaxFamily` → 0 / PASS。
- `nm_committed_legacy_regression_r1`: `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean` → 0 / PASS。
- `nm_committed_root_r1`: `lake build SingularityLab` → 0 / PASS。
- `nm_committed_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/C2CompactLengthNearMaxCheck.lean audit/C2HorizonDisconnectionCheck.lean audit/C2StrongCausalityHPCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean` → 0 / PASS。

开发失败保留：CausalLengthBase r1仅integral_comp_neg的高阶rewrite，r2显式actual integrand using后通过；LengthInside r1仅EqOn参数implicit，r2修复。其余source首轮通过，无hyp加强。语义复核 `logs/causal_length_nearmax_semantic_review.md` SHA `34d0a5c53e4aca578ce929404b2a489e3c9db52d3108c5801b9becf7307606ad`，披露六草稿作者检查及独立阅读rootactualSup选择，不是最终V。

## 准确余链与 A/B/V

1. 真实radial GSeg（实际geodesic/domain/端点/futurecone/长度）及从同一actualfamily、同一ultrafilter、同一紧命中limit x构造past/future两侧链；当前四份stable logs稿未编译，不计已证。
2. 从actual localcomparison+logRho连续逐cell证明近似曲线长度upperbound，有限归纳对所有k≤j证明累计上界，混合past/future顶点排所有更长TL competitor。不能只证prefix或单侧null。
3. actualSG29 corner严格增长竞争者迫使positive affine alignment；实际maximal extension把两侧放到ONE actual maximal G/D。证明vertexparameters在actualD内上下共尾，不能假定D=R/complete或任意chosenmaxGeo全域相等。
4. actualSG30已有任意非零causal affine speed的严格更长timelike竞争者；原allCausalConj给任意pair后，用真实全域line最大性矛盾，得no compact causal disconnection，才闭原p.538 future/past核心。然后完成其余原reconverging/compact embedded hypersurface支及time-duals、p.544/fullfiniteendpoint。
5. A仍OPEN；前段1621a5ca的samecarrieractual finiteupper-or-lowerend或compactcausaldisconnection阶段定理保持已证，不冒称future-only/完整HP。B94884642同一实际连通光滑四维Window一般GoalWitness/finiteendpoint保持PROVED，H/Old/New及所有测试平均量词不改。V FINAL_OPEN；只有A/B都完成才同一提交isolated/fresh。非紧Cauchy仅独立Penrose；SCC/WCCC/EFE/曲率爆破/最大物理发展不作新宣称。

## 全部生产声明类型（直接提取）

### C2CausalLengthBase

```lean
theorem exists_piece_c2 {c : ℝ → Y} {a b : ℝ}
    (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) :
    ∀ t ∈ Icc a b, ∃ σ a' b', Q σ a' b' ∧ EqOn c σ (Icc a' b') ∧
      t ∈ Icc a' b' ∧ Icc a' b' ⊆ Icc a b

theorem glue_c2 {c₁ c₂ : ℝ → Y} {a b d : ℝ}
    (hQ : ∀ σ a b, Q σ a b → a < b)
    (h₁ : PWC2 Q c₁ a b) (h₂ : PWC2 Q c₂ b d) (hb : c₁ b = c₂ b) :
    PWC2 Q (fun t => if t ≤ b then c₁ t else c₂ t) a d

theorem IsPWFutureCausalC2.glue_c2 {c₁ c₂ : ℝ → X} {a b d : ℝ}
    (h₁ : S.IsPWFutureCausalC2 c₁ a b) (h₂ : S.IsPWFutureCausalC2 c₂ b d)
    (hb : c₁ b = c₂ b) :
    S.IsPWFutureCausalC2 (fun t => if t ≤ b then c₁ t else c₂ t) a d

theorem IsPWFutureTimelikeC2.glue_c2 {c₁ c₂ : ℝ → X} {a b d : ℝ}
    (h₁ : S.IsPWFutureTimelikeC2 c₁ a b) (h₂ : S.IsPWFutureTimelikeC2 c₂ b d)
    (hb : c₁ b = c₂ b) :
    S.IsPWFutureTimelikeC2 (fun t => if t ≤ b then c₁ t else c₂ t) a d

theorem properTimeC2_nonneg_of_le (S : LorentzSpacetimeC2 E X) (c : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ S.properTimeC2 c a b

theorem CCPiece.tendsto_properTimeC2_left {σ : ℝ → X} {a b : ℝ}
    (hσ : S.CCPiece σ a b) :
    Tendsto (fun t => S.properTimeC2 σ t b) (𝓝[<] b) (𝓝 0)

theorem properTimeC2_comp_neg (S : LorentzSpacetimeC2 E X) (c : ℝ → X) (a b : ℝ) :
    S.properTimeC2 (fun t => c (-t)) (-b) (-a) = S.properTimeC2 c a b

theorem revC2_properTimeC2 (S : LorentzSpacetimeC2 E X) (c : ℝ → X) (a b : ℝ) :
    (revC2 S).properTimeC2 c a b = S.properTimeC2 c a b

theorem isOpen_c2ChartT {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) :
    IsOpen {q : E × E | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2}
```

### C2EndpointLength

```lean
theorem exists_c2_end_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c b)) :
    ∃ V ∈ 𝓝 (c b), ∀ y ∈ V, ∃ c' : ℝ → X, S.IsPWFutureTimelikeC2 c' a b ∧ c' a = c a ∧ c' b = y ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W

theorem exists_c2_start_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c a)) :
    ∃ U ∈ 𝓝 (c a), ∀ x ∈ U, ∃ c' : ℝ → X, S.IsPWFutureTimelikeC2 c' a b ∧ c' a = x ∧ c' b = c b ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W

theorem c2_chron_open_len_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W₁ W₂ : Set X} (hW₁ : W₁ ∈ 𝓝 (c a)) (hW₂ : W₂ ∈ 𝓝 (c b)) :
    ∃ U ∈ 𝓝 (c a), ∃ V ∈ 𝓝 (c b), ∀ x ∈ U, ∀ y ∈ V, ∃ (c' : ℝ → X) (a' b' : ℝ),
      S.IsPWFutureTimelikeC2 c' a' b' ∧ c' a' = x ∧ c' b' = y ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a' b' ∧
      ∀ t ∈ Icc a' b', c' t ∈ c '' Icc a b ∪ W₁ ∪ W₂
```

### C2LengthInside

```lean
theorem IsPWFutureCausalC2.concat_c2 {c₁ c₂ : ℝ → X} {a b a' b' : ℝ}
    (hc₁ : S.IsPWFutureCausalC2 c₁ a b) (hc₂ : S.IsPWFutureCausalC2 c₂ a' b')
    (hj : c₁ b = c₂ a') :
    ∃ c : ℝ → X, S.IsPWFutureCausalC2 c a (b + (b' - a')) ∧
      c a = c₁ a ∧ c (b + (b' - a')) = c₂ b' ∧
      EqOn c c₁ (Icc a b) ∧
      EqOn c (fun t => c₂ (t + (a' - b))) (Icc b (b + (b' - a')))

theorem properTimeC2_split {c : ℝ → X} {a b s : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) :
    S.properTimeC2 c a b = S.properTimeC2 c a s + S.properTimeC2 c s b

def C2CLIn (C : Set X) (x y : X) (ℓ : ℝ) : Prop

def C2TL (x y : X) (ℓ : ℝ) : Prop

theorem C2CLIn.trans {C : Set X} {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.C2CLIn C x y ℓ₁)
    (h₂ : S.C2CLIn C y z ℓ₂) : S.C2CLIn C x z (ℓ₁ + ℓ₂)

theorem c2_clIn_restrict {C : Set X} {c : ℝ → X} {a b s t : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hC : ∀ u ∈ Icc a b, c u ∈ C) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    S.C2CLIn C (c s) (c t) (S.properTimeC2 c s t)

theorem C2CLIn.nonneg {C : Set X} {x y : X} {ℓ : ℝ} (h : S.C2CLIn C x y ℓ) : 0 ≤ ℓ

theorem properTimeC2_add3 {c : ℝ → X} {a b s t : ℝ} (hc : S.IsPWFutureCausalC2 c a b) (h1 : a ≤ s)
    (h2 : s ≤ t) (h3 : t ≤ b) :
    S.properTimeC2 c a b = S.properTimeC2 c a s + S.properTimeC2 c s t + S.properTimeC2 c t b

theorem c2_not_TL_of_nearMax {C : ℕ → Set X} (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {u v : X} {T₁ T₂ : ℕ → ℝ} {ℓ : ℝ}
    (hT : ∀ᶠ n in 𝒰, a n ≤ T₁ n ∧ T₁ n ≤ T₂ n ∧ T₂ n ≤ b n)
    (hu : Tendsto (fun n => c n (T₁ n)) 𝒰 (𝓝 u)) (hv : Tendsto (fun n => c n (T₂ n)) 𝒰 (𝓝 v))
    (hlen : ∀ ε > 0, ∀ᶠ n in 𝒰, S.properTimeC2 (c n) (T₁ n) (T₂ n) < ℓ + ε) :
    ¬ S.C2TL u v ℓ
```

### C2GreedyCausalCover

```lean
theorem c2_greedy_chain {R V V' : X → Set X} {F : Finset X}
    (hVo : ∀ i ∈ F, IsOpen (V i)) (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i)
    (hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b → c a ∈ V' i → c b ∈ V' i →
      ∀ t ∈ Icc a b, c t ∈ R i)
    (hV'R : ∀ i ∈ F, V' i ⊆ R i)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b) :
    ∀ (n : ℕ) (G : Finset X), G ⊆ F → G.card ≤ n → ∀ a' ∈ Icc a b,
      (∀ t ∈ Icc a' b, c t ∈ ⋃ i ∈ G, V i) →
      ∃ (m : ℕ) (τ : ℕ → ℝ) (ι : ℕ → X), m ≤ G.card ∧ τ 0 = a' ∧ τ m = b ∧
        (∀ j < m, τ j ≤ τ (j + 1)) ∧
        ∀ j < m, ι j ∈ G ∧ c (τ j) ∈ closure (V (ι j)) ∧ c (τ (j + 1)) ∈ closure (V (ι j)) ∧
          ∀ t ∈ Icc (τ j) (τ (j + 1)), c t ∈ R (ι j)

theorem c2_chain_bounds {τ : ℕ → ℝ} {m : ℕ} (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    ∀ j ≤ m, τ 0 ≤ τ j ∧ τ j ≤ τ m

theorem properTimeC2_chain {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b) {τ : ℕ → ℝ} {m : ℕ}
    (hτ0 : τ 0 = a) (hτm : τ m = b) (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    S.properTimeC2 c a b = ∑ j ∈ Finset.range m, S.properTimeC2 c (τ j) (τ (j + 1))
```

### C2FiniteCausalCover

```lean
theorem outerSet_mem_nhds : L.outerSet ∈ 𝓝 p

theorem continuousOn_logLength :
    ContinuousOn (fun q : X × X => L.logLength q.1 q.2)
      (L.outerSet ×ˢ L.outerSet)

theorem properTimeC2_le_logLength {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b)
    (htrace : ∀ t ∈ Icc a b, c t ∈ L.outerSet) :
    S.properTimeC2 c a b ≤ L.logLength (c a) (c b)

theorem exists_c2CausalCover (S : LorentzSpacetimeC2 E X) {K : Set X}
    (hK : IsCompact K) (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x) :
    Nonempty (C2CausalCover S K)
```

### C2CompactCausalLength

```lean
theorem C2CausalCover.exists_properTimeC2_bound {K : Set X} (C : C2CausalCover S K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b → (∀ t ∈ Icc a b, c t ∈ K) →
        S.properTimeC2 c a b ≤ B

theorem exists_properTimeC2_bound_of_compact {K : Set X} (hK : IsCompact K)
    (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b → (∀ t ∈ Icc a b, c t ∈ K) →
        S.properTimeC2 c a b ≤ B

theorem exists_bound_c2CLIn {K : Set X} (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x)
    (hK : IsCompact K) (x y : X) :
    ∃ B : ℝ, ∀ ℓ, S.C2CLIn K x y ℓ → ℓ ≤ B
```

### C2NearMaxFamily

```lean
theorem exists_c2_nearMax_family (hchr : S.C2IsChronological) (hsc : S.C2StronglyCausal)
    {p q : ℕ → X} (hpq : ∀ n, S.C2Chron (p n) (q n)) :
    ∃ C : ℕ → Set X, (∀ n, IsCompact (C n)) ∧
      (∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n) ∧
      ∃ (c : ℕ → ℝ → X) (a b : ℕ → ℝ),
        (∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n)) ∧
        (∀ n, c n (a n) = p n) ∧ (∀ n, c n (b n) = q n) ∧
        (∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n) ∧
        ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
          ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1)
```

