# A：紧陷俘面到有限实际端点或紧因果断连（2026-11-24）

数学源码 `1621a5cadde5696b8b6c556a45ae31356e37de13`；基 metadata `c525b697`，前一数学 `e4e57e73`。九新生产模块全部入根，16项同源码检查PASS。本阶段达到明确的“有限实际最大仿射端点或指定全局因果障碍”定理；原更大 A∧B∧V 目标仍ACTIVE：A OPEN / B PROVED_GENERAL_GOAL_WITNESS / V FINAL_OPEN。不是完整 HP/Penrose 奇性定理，端点不声称future-only。

## 主要公共消费者与完整数学含义

公共前缀 `SingularityLab.Geometry.LorentzSpacetimeC2`：

```lean
theorem C2EmbeddedFutureTrappedSurface.finite_affine_end_or_causal_disconnection
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    (∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t)) ∨
      (IsCompact (S.C2EFut D.carrier) ∧
        S.C2CausalDisconnectionBy (S.C2EFut D.carrier))
```

共同环境：有限维实赋范E、Hausdorff/second-countable光滑E-流形X，同一实际 `S : LorentzSpacetimeC2 E X`。D是原非空紧闭同一真实嵌入future trapped surface，local charts、两支不同future null normals及负expansion均按原冻结类型。chrono/Ricci/generic保持原实际最大因果域量词；未加SC/GH/Cauchy/provider。SC已由前段原HP假设实际证明。

第一分支是原S中的实际最大不可延拓未来因果G，actual affine domain I至少一端有限且不达到。不是坐标图人为截断，可能upper或lower。第二分支的紧障碍是同一原 `D.carrier` 的actual EFut；`C2CausalDisconnectionBy K` 展开为存在两列actual点pₙ、qₙ都逃出每个紧集，逐n有actualChron(pₙ,qₙ)，而每条从pₙ到qₙ的原有限PW-C¹未来causal连接都命中K。Chron还提供真实非空connector，命中量词不靠空曲线族。

该disconnection由真实构造得到：

```lean
C2IsFutureTrapped.causalDisconnection_of_HP hZ hchr hconj
C2EmbeddedFutureTrappedSurface.causalDisconnection_of_HP_complete
  D hdim hchr hRic hgen hcomplete
```

第二个消费者仅在明确complete反设中推出同carrier断连；stage theorem经典分情况：¬complete用既有actual `c2_exists_incomplete_end`，complete用本次全部horizon构造及已验compact EFut。没有把待证断连或不完备藏进新假设。

## 九模块定义、定理与全部额外条件

| 模块 | 新证内容 | 假设与状态 |
|---|---|---|
| C2PastRayAppend | 透明实际append函数、任意平移的NoPastEnd保持、actual past causal shift/append/两点Caus | 原实际有限PW causal suffix、原actual past causal ray及实际junction等式。NoPastEnd是原拓扑atBot无点极限，无affine/chart-end替代 |
| C2CausalHorizonBase | actual PastTimelikeRay/inext timelike/causal、IPast/DPlusT/DPlus/HPlus透明定义与基本包含；actual closure-ray replacement | replacement只需closed source、终点在IFut、ONE实际past-inext causal ray避EFut。last非IFut的sSup与原实际past boundary generator补过去，再append；无SC/GH/limit provider |
| C2PastTimelikeExistence | actual metric chart line；恒定actual timelike coordinate vector到首sphere exit；actual PW infinite concat；每点actual past-inext timelike；非vacuous DPlusT⊂JFut | 无额外global/complete假设。沿线cone由actual LocalComparisonAt证明；locally-uniform exits证明NoPastEnd。测试族非空是定理，不是字段 |
| C2TimelikeRayAlgebra | actual timelike chron/shift/append；inext causal/timelike wrappers；正仿射actual PW reparam | 原实际曲线与合法方向/时序/拼接端点；既有NoPastEnd保持，无新global premise |
| C2FollowingRay | 从past-inext causal c及c0≪d构造past-inext timelike c′，∀s≤0存在t≤0使ct≪c′s | actualSC（已可从原HP导出）、原ray和实际Chron。逐点following完整；NoPastEnd由aux compatible metric、实际vertices和actualSC compact escape证明，非仅vertex assertion |
| C2HorizonRelations | actual DPlus/DPlusT联系与内点；actual good timelike ray完全位于IFut；closureDPlusT⊂closureJFut | 标明各lemma所需actualSC/closed Z/IFut/实际development成员，全部来自原量词；closure包含真实消费每点timelike存在 |
| C2CompactHorizon | actualSC+closed achronal Z下紧HPlus(EFutZ)必空 | 明确实际horizon紧性作中间hyp；有限cover+past escape+pigeonhole与实际保留中点PW connector构造矛盾。未借旧Cauchy double-meet或globalhyperbolicity |
| C2DevelopmentEscaping | closureDPlusT(EFutZ)非紧；构造future escaping yₙ，actual aₙ∈EFutZ与aₙ≪yₙ≪dₙ∈DPlusT | 原chrono/actualSC/非空closed achronal Z；escaping还需实际EFut紧。非紧性是结论，未假设noncompact Cauchy |
| C2HorizonDisconnection | 两列双向escaping endpoints及所有原PW connector命中actualEFut；frozen future-trapped/原HP因果/原几何complete消费者；上述stage theorem | 原chrono/SC与真实future-trapped对象，后两消费者把SC及trapped inner从原假设实际导出。same-carrier EFut等式证明后使用，未偷换inner EFut |

所有actual family/nonempty、same spacetime、same carrier兼容与控制状态：normal方向compact/连续θ/统一ε/固定affine focusing/指定点post-focal Chron/normal coverage/joint flow/compact EFut/SC/faithful inner，均复用前序已验实质定理。没有把Minkowski控制或独立witness当该任意D；原控制结果全部保留。完整新声明类型附下。

## Lean 验证与入口

九模块显式入 `SingularityLab.lean`；`audit/C2HorizonDisconnectionCheck.lean` 从生产根消费实际same-carriercompact+disconnection及原hchr+hconj消费者，并回归B原GoalWitness。累计B检查点后的57新A模块全部入根。

16项同源码真实rc0/结构PASS：root9235 jobs；535生产/audit文件scan0 findings；新消费者/旧future+Cauchy前提反证/冻结goal/实际B回归；全库12015 constants/9206 public，仅标准三公理；九新模块逐一non-fresh kernel PASS。757项清单SHA `e2facef0a8008821ca2c62c0f9582be83b318c3fc99ba7e4857fa6274f955437`，所有pre/post/current实际重算一致。回执 `logs/horizon_disconnection_checkpoint/receipt.json`。C2HPDefs/C2HP1970Statement/P07PlusSpec相对B源码94884642无改动，P07PlusSpec SHA仍 `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。

所有命令通过唯一项目锁 `bash scripts/sg_scoped_verify.sh UNIQUE_TAG ...` 串行执行：

- `hd_committed_b_goal_regression_r1`: `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean` → 0 / PASS。
- `hd_committed_consumer_audit_r1`: `lake env lean -DautoImplicit=false audit/C2HorizonDisconnectionCheck.lean` → 0 / PASS。
- `hd_committed_frozen_goal_audit_r1`: `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean` → 0 / PASS。
- `hd_committed_global_audit_r1`: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean` → 0 / PASS。
- `hd_committed_kernel_c2causalhorizonbase_r1`: `lake env leanchecker SingularityLab.Geometry.C2CausalHorizonBase` → 0 / PASS。
- `hd_committed_kernel_c2compacthorizon_r1`: `lake env leanchecker SingularityLab.Geometry.C2CompactHorizon` → 0 / PASS。
- `hd_committed_kernel_c2developmentescaping_r1`: `lake env leanchecker SingularityLab.Geometry.C2DevelopmentEscaping` → 0 / PASS。
- `hd_committed_kernel_c2followingray_r1`: `lake env leanchecker SingularityLab.Geometry.C2FollowingRay` → 0 / PASS。
- `hd_committed_kernel_c2horizondisconnection_r1`: `lake env leanchecker SingularityLab.Geometry.C2HorizonDisconnection` → 0 / PASS。
- `hd_committed_kernel_c2horizonrelations_r1`: `lake env leanchecker SingularityLab.Geometry.C2HorizonRelations` → 0 / PASS。
- `hd_committed_kernel_c2pastrayappend_r1`: `lake env leanchecker SingularityLab.Geometry.C2PastRayAppend` → 0 / PASS。
- `hd_committed_kernel_c2pasttimelikeexistence_r1`: `lake env leanchecker SingularityLab.Geometry.C2PastTimelikeExistence` → 0 / PASS。
- `hd_committed_kernel_c2timelikerayalgebra_r1`: `lake env leanchecker SingularityLab.Geometry.C2TimelikeRayAlgebra` → 0 / PASS。
- `hd_committed_legacy_regression_r1`: `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean` → 0 / PASS。
- `hd_committed_root_r1`: `lake build SingularityLab` → 0 / PASS。
- `hd_committed_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/C2HorizonDisconnectionCheck.lean audit/C2StrongCausalityHPCheck.lean audit/C2CompactHorismosCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean` → 0 / PASS。

开发失败原样保留：Append r1因NoPastEnd所在namespace与lambda beta，r2修复；TimelikeExistence r1仅实际endpoint sub_eq_add_neg和vertex alias，r2修复。root在CompactHorizon/Disconnection把C2CausalCurveOn的a≤b与PW导出的a<b显式区分，未改变数学hyp。其余源码首轮通过。公理仅propext、Classical.choice、Quot.sound。

语义复核 `logs/horizon_disconnection_semantic_review.md` SHA `43369fa1a68fcd15079bb8c99d06a368b87b9e873e8d905010e9f8265b64d79d`，披露作者整合复核及独立细读root Algebra/Following/三消费者，不冒充最终独立V。未跑final isolated/clean/fresh。

## 距离 HP / SCC / WCCC 的准确余链

1. 实际finite-PW长度发动机：端点length/image competitor、joint chronological-length开放、near-maximal子段替换。当前三份length logs草稿未编译，不计已证。
2. 从actual compact causal disconnection真正构造TWO-SIDED near-maximal/quasi-limit causal line，证明每个所需子段length-maximal及actual geod/maximality；局部properTime upper semicontinuity与actualSC compact causal-length bound仍需证。单侧null boundary generator不能代替。
3. 原allCausalConj排除该真实length-maximal maximal causal line⇒no compact causal disconnection，再消费本次实际horizon engine完成原p.538 future/past核心。当前还没有这条不可能性定理，不能称已证HP奇性。
4. 再会聚原指定全部光锥生成线、compact same-embedded spacelike hypersurface两支的faithful trapped reduction及所需time-duals仍需完成。闭陷俘面支到faithful trapped输入及本阶段specified obstruction已实证；还需全HP p.544及真实finite endpoint最终组装。
5. B仍为数学94884642：同一实际连通光滑四维Window一般GoalWitness及actual finite maximal endpoint，原H/Old/New/全部平均量词/两类nonempty完整测试及同TL线负Ricci补偿不变。不是EFE/曲率爆破/最大物理发展。非紧Cauchy仅独立Penrose子定理；SCC/WCCC额外物理/全局链仍开放。只有A、B都完成后才最终同一提交isolated/fresh全依赖V，总goal保持ACTIVE。

## 全部生产声明类型（直接提取）

### C2PastRayAppend

```lean
noncomputable def c2AppendRay (κ : ℝ → X) (a b : ℝ) (c : ℝ → X) : ℝ → X

theorem c2AppendRay_of_le {κ c : ℝ → X} {a b t : ℝ} (ht : t ≤ a - b) :
    c2AppendRay κ a b c t = c (t - (a - b))

theorem c2AppendRay_of_lt {κ c : ℝ → X} {a b t : ℝ} (ht : a - b < t) :
    c2AppendRay κ a b c t = κ (t + b)

theorem c2AppendRay_zero {κ c : ℝ → X} {a b : ℝ} (hab : a < b) :
    c2AppendRay κ a b c 0 = κ b

theorem C2NoPastEnd.shift {c : ℝ → X} (h : C2NoPastEnd c) (s : ℝ) :
    C2NoPastEnd (fun t => c (t + s))

theorem C2NoPastEnd.append {c : ℝ → X} (hc : C2NoPastEnd c) (κ : ℝ → X) (a b : ℝ) :
    C2NoPastEnd (c2AppendRay κ a b c)

theorem C2PastCausalRay.caus {c : ℝ → X} (hc : S.C2PastCausalRay c)
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) : S.C2Caus (c a) (c b)

theorem C2PastCausalRay.shift {c : ℝ → X} (hc : S.C2PastCausalRay c) {s : ℝ}
    (hs : s ≤ 0) : S.C2PastCausalRay (fun t => c (t + s))

theorem C2PastCausalRay.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureCausalC2 κ a b) (hc : S.C2PastCausalRay c) (hj : κ a = c 0) :
    S.C2PastCausalRay (c2AppendRay κ a b c)
```

### C2CausalHorizonBase

```lean
def C2PastTimelikeRay (c : ℝ → X) : Prop

def C2IsPastInextCausal (c : ℝ → X) : Prop

def C2IsPastInextTimelike (c : ℝ → X) : Prop

def C2IPast (A : Set X) : Set X

def C2DPlusT (B : Set X) : Set X

def C2DPlus (B : Set X) : Set X

def C2HPlus (B : Set X) : Set X

theorem C2PastTimelikeRay.causal {c : ℝ → X} (hc : S.C2PastTimelikeRay c) :
    S.C2PastCausalRay c

theorem C2IsPastInextTimelike.causal {c : ℝ → X} (hc : S.C2IsPastInextTimelike c) :
    S.C2IsPastInextCausal c

theorem isOpen_c2IPast (A : Set X) : IsOpen (S.C2IPast A)

theorem c2DPlus_subset_c2DPlusT (B : Set X) : S.C2DPlus B ⊆ S.C2DPlusT B

theorem subset_c2DPlusT (B : Set X) : B ⊆ S.C2DPlusT B

theorem subset_c2DPlus (B : Set X) : B ⊆ S.C2DPlus B

theorem c2_exists_past_ray_in_closure {Z : Set X} (hZ : IsClosed Z) {y : X}
    (hy : y ∈ S.C2IFut Z) {c : ℝ → X} (hc : S.C2IsPastInextCausal c)
    (hc0 : c 0 = y) (hcE : ∀ t ≤ 0, c t ∉ S.C2EFut Z) :
    ∃ d : ℝ → X, S.C2IsPastInextCausal d ∧ d 0 = y ∧
      ∀ t ≤ 0, d t ∈ closure (S.C2JFut Z)
```

### C2PastTimelikeExistence

```lean
theorem c2TLPiece_chartLine_actual {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p v : E} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, p + t • v ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (p + t • v) v) :
    S.TLPiece (fun t => e.symm (p + t • v)) a b

theorem C2LocalChart.exists_timelike_exit_line {p : X} (L : S.C2LocalChart p)
    {r : ℝ} (hr : 0 < r) (hrri : r < L.ri) {y : X} (hy : y ∈ L.OB r) :
    ∃ y' ∈ L.SB r, ∃ κ : ℝ → X,
      S.IsPWFutureTimelikeC2 κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y ∧
      ∀ t ∈ Icc (-1 : ℝ) 0, κ t ∈ L.CB r

theorem c2PastTimelikeRay_of_pieces (κ : ℕ → ℝ → X)
    (hκ : ∀ n : ℕ, S.IsPWFutureTimelikeC2 (κ n) (-((n : ℝ) + 1)) (-(n : ℝ)))
    (hmatch : ∀ n : ℕ, κ (n + 1) (-((n : ℝ) + 1)) = κ n (-((n : ℝ) + 1))) :
    (∀ n : ℕ,
      EqOn (fun t => κ ⌊-t⌋₊ t) (κ n) (Icc (-((n : ℝ) + 1)) (-(n : ℝ)))) ∧
      S.C2PastTimelikeRay (fun t => κ ⌊-t⌋₊ t)

theorem exists_c2PastInextTimelike (S : LorentzSpacetimeC2 E X) (x : X) :
    ∃ c : ℝ → X, S.C2IsPastInextTimelike c ∧ c 0 = x

theorem c2DPlusT_subset_c2JFut (B : Set X) : S.C2DPlusT B ⊆ S.C2JFut B
```

### C2TimelikeRayAlgebra

```lean
theorem C2PastTimelikeRay.chron {c : ℝ → X} (hc : S.C2PastTimelikeRay c)
    {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0) : S.C2Chron (c a) (c b)

theorem C2PastTimelikeRay.shift {c : ℝ → X} (hc : S.C2PastTimelikeRay c) {s : ℝ}
    (hs : s ≤ 0) : S.C2PastTimelikeRay (fun t => c (t + s))

theorem C2PastTimelikeRay.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureTimelikeC2 κ a b) (hc : S.C2PastTimelikeRay c) (hj : κ a = c 0) :
    S.C2PastTimelikeRay (c2AppendRay κ a b c)

theorem C2IsPastInextTimelike.shift {c : ℝ → X} (hc : S.C2IsPastInextTimelike c)
    {s : ℝ} (hs : s ≤ 0) : S.C2IsPastInextTimelike (fun t => c (t + s))

theorem C2IsPastInextTimelike.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureTimelikeC2 κ a b) (hc : S.C2IsPastInextTimelike c)
    (hj : κ a = c 0) : S.C2IsPastInextTimelike (c2AppendRay κ a b c)

theorem C2IsPastInextCausal.shift {c : ℝ → X} (hc : S.C2IsPastInextCausal c)
    {s : ℝ} (hs : s ≤ 0) : S.C2IsPastInextCausal (fun t => c (t + s))

theorem C2IsPastInextCausal.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureCausalC2 κ a b) (hc : S.C2IsPastInextCausal c)
    (hj : κ a = c 0) : S.C2IsPastInextCausal (c2AppendRay κ a b c)

theorem IsPWFutureTimelikeC2.reparam {c : ℝ → X} {a b A B : ℝ}
    (hc : S.IsPWFutureTimelikeC2 c a b) (hAB : A < B) :
    ∃ κ : ℝ → X, S.IsPWFutureTimelikeC2 κ A B ∧ κ A = c a ∧ κ B = c b
```

### C2FollowingRay

```lean
theorem c2_exists_following (hsc : S.C2StronglyCausal) {c : ℝ → X}
    (hc : S.C2IsPastInextCausal c) {d : X} (hd : S.C2Chron (c 0) d) :
    ∃ c' : ℝ → X, S.C2IsPastInextTimelike c' ∧ c' 0 = d ∧
      ∀ s ≤ 0, ∃ t ≤ 0, S.C2Chron (c t) (c' s)
```

### C2HorizonRelations

```lean
theorem c2_exists_near_right {c : ℝ → X} {a b τ : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hτ : τ ∈ Icc a b) (hτb : τ < b)
    {W : Set X} (hW : W ∈ 𝓝 (c τ)) : ∃ u ∈ Ioo τ b, c u ∈ W

theorem c2_exists_near_left {c : ℝ → X} {a b τ : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hτ : τ ∈ Icc a b) (haτ : a < τ)
    {W : Set X} (hW : W ∈ 𝓝 (c τ)) : ∃ u ∈ Ioo a τ, c u ∈ W

theorem mem_c2DPlus_of_chron (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    {y d : X} (hy : y ∈ S.C2IFut Z) (hd : d ∈ S.C2DPlusT (S.C2EFut Z))
    (hyd : S.C2Chron y d) : y ∈ S.C2DPlus (S.C2EFut Z)

theorem subset_interior_c2DPlus (hsc : S.C2StronglyCausal) (hZc : IsClosed Z) :
    S.C2IFut Z ∩ S.C2IPast (S.C2DPlusT (S.C2EFut Z)) ⊆
      interior (S.C2DPlus (S.C2EFut Z))

theorem mem_c2DPlusT_of_chron {y d : X} (hy : y ∈ S.C2IFut Z)
    (hd : d ∈ S.C2DPlusT (S.C2EFut Z)) (hyd : S.C2Chron y d) :
    y ∈ S.C2DPlusT (S.C2EFut Z)

theorem not_mem_closure_c2DPlusT {γ : ℝ → X}
    (hγ : S.C2IsPastInextTimelike γ) (hγI : ∀ t ≤ 0, γ t ∈ S.C2IFut Z)
    {s : ℝ} (hs : s ≤ 0) : γ s ∉ closure (S.C2DPlusT (S.C2EFut Z))

theorem exists_c2_good_ray (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    {q : X} (hq : q ∈ S.C2IFut Z) (hqD : q ∉ S.C2DPlusT (S.C2EFut Z)) :
    ∃ γ : ℝ → X, S.C2IsPastInextTimelike γ ∧ γ 0 = q ∧
      ∀ t ≤ 0, γ t ∈ S.C2IFut Z

theorem c2JFut_c2EFut_subset (Z : Set X) :
    S.C2JFut (S.C2EFut Z) ⊆ S.C2JFut Z

theorem closure_c2DPlusT_subset (Z : Set X) :
    closure (S.C2DPlusT (S.C2EFut Z)) ⊆ closure (S.C2JFut Z)
```

### C2CompactHorizon

```lean
theorem c2HPlus_eq_empty_of_isCompact (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hH : IsCompact (S.C2HPlus (S.C2EFut Z))) :
    S.C2HPlus (S.C2EFut Z) = ∅
```

### C2DevelopmentEscaping

```lean
theorem not_isCompact_closure_c2DPlusT (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) :
    ¬ IsCompact (closure (S.C2DPlusT (S.C2EFut Z)))

theorem exists_c2_escaping_seq (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hA : IsCompact (S.C2EFut Z)) :
    ∃ a y d : ℕ → X,
      (∀ n, a n ∈ S.C2EFut Z ∧ S.C2Chron (a n) (y n) ∧
        S.C2Chron (y n) (d n) ∧ d n ∈ S.C2DPlusT (S.C2EFut Z)) ∧
      Tendsto y atTop (cocompact X)
```

### C2HorizonDisconnection

```lean
theorem c2_causallyDisconnected_of_trapped (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hA : IsCompact (S.C2EFut Z)) :
    S.C2CausalDisconnectionBy (S.C2EFut Z)

theorem C2IsFutureTrapped.causalDisconnection (hZ : S.C2IsFutureTrapped Z)
    (hchr : S.C2IsChronological) (hsc : S.C2StronglyCausal) :
    S.C2CausalDisconnectionBy (S.C2EFut Z)

theorem C2IsFutureTrapped.causalDisconnection_of_HP (hZ : S.C2IsFutureTrapped Z)
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2CausalDisconnectionBy (S.C2EFut Z)

theorem C2EmbeddedFutureTrappedSurface.causalDisconnection_of_HP_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2CausalDisconnectionBy (S.C2EFut D.carrier)

theorem C2EmbeddedFutureTrappedSurface.finite_affine_end_or_causal_disconnection
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    (∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t)) ∨
      (IsCompact (S.C2EFut D.carrier) ∧
        S.C2CausalDisconnectionBy (S.C2EFut D.carrier))
```

