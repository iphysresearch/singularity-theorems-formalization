# A：原 HP 假设推出实际 C² 强因果性（2026-11-24）

数学源码 `e4e57e73224b98eb0afe5775ad9e4666a24a1275`，基 metadata `82676dc0`，前一数学 `23a9959b`。A OPEN / B PROVED_GENERAL_GOAL_WITNESS / V FINAL_OPEN，原 A∧B∧V ACTIVE。五新模块671行全部入根。已证明HP的strong-causality发动机及闭陷俘面的faithful trapped输入，尚未证明p.538全局矛盾。

## 关键公共定理及展开条件

公共前缀 `SingularityLab.Geometry.LorentzSpacetimeC2`：

```lean
theorem c2_stronglyCausal_of_HP
    (hchr : S.C2IsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate) : S.C2StronglyCausal

theorem c2_stronglyCausal_of_complete_ricci
    (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2StronglyCausal

theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_HP_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier)
```

共同环境为有限维实赋范E、Hausdorff/second-countable光滑E-流形X、同一实际 `LorentzSpacetimeC2 E X`。第一个定理不额外要求dim4/connectedness/complete。其原 `hconj` 展开为：所有真实maximal geodesic G/D，只要整个actual D上velocity是原未来非零causal cone，就存在actual D内t₀<t₁及实际IsConjugateAlong G D t₀ t₁。`C2StronglyCausal` 保持原所有实际有限PW-C¹因果曲线的邻域量词，没有改成geodesic-only。

第三个定理的 D 是原非空紧闭同一嵌入future trapped carrier及其两支原future null normals/负expansion局部图。Ricci、genericity、complete是原实际最大因果域谓词，未变定义。输出是同一carrier的inner：非空、achronal、closed及EFut紧，全部已证。原额外hsc已由第一/二个定理证明，未转移到新字段。所有结论仍明确在completeness反设内；还没有推出False/经典HP总定理。

## 五模块的证明链、全部新增假设与控制状态

| 模块 | 实际新证内容 | 假设与边界 |
|---|---|---|
| C2NullJunctionContinuation | actual PW append保留整prefix；已知actual null G的前段与achronal PW trace在junction真实延拓回同一最大G | actualmaximal/future/null、合法a<t<b、真实PW及全prefix物理相等、实际非Chron首末。跨界actual boundary arc、正仿射overlap、junction scalar0和maximal extend全构造，无alignment/continuation provider |
| C2JBarPropagate | distinct实际JBar点经compact sphere exit得actual Caus到出口和剩余JBar；沿nullG正向传播 | chronology、actual G及whole-domain future/null、actual s<t∈D与原JBar。nullness在最终SC中由Initial证明。closed-null-loop分支用真实不同过去点和真实causal saturation，未假设无null闭环 |
| C2TimeReverse | 原revC2的双反演、actual CC/TL/PW反向、Chron/Caus/JBar两端互换；actual geod与maximal domain反演 | 无新增因果假设。只反转原C0timeField，same metric/chart；metric-free velneg直接由actual affine读出证明；maximality将竞争者双反演，actual domain严格为neg预像。未用smooth LorentzSpacetime几何cast |
| C2JBarPropagateReverse | 同S的第二JBar参数后向传播 | 原chrono/maximal/future/null/actual s<t及JBar，由actual reversed spacetime+上述正向proof实际导出，无reverse provider |
| C2StronglyCausalOfHP | 原chrono+allCausalConj→actualSC；原dim4/Ricci/generic/complete→SC；samecarrier faithful trapped inner消费者 | 原Initial构造同一nullG；闭开传播跨越任意hconj所给pair；actualconjugate causal Chron与反向JBar冲突。未增加GH/非紧Cauchy/bridge/core字段 |

`audit/C2StrongCausalityHPCheck.lean` 从生产根实际调用原hyp→SC及originalgeometric+complete→inner两个消费者；回归原B GoalWitness。累计48个B检查点之后的新A模块全部入根。

## Lean 验证

12项同源码检查真实rc0/结构PASS：root9226 jobs；526生产/audit文件scan0 findings；新消费者/旧future+Cauchy反证/冻结goal/实际B回归；11946 constants/9148 public，公理闭包仅propext、Classical.choice、Quot.sound；五新模块逐一non-fresh kernel PASS。747项清单SHA `d9c84431431e63931aaa91d12460d4082ae5fdd077c929ef41f8604b5df8115f`，各pre/post/current重算相同。回执 `logs/strong_causality_hp_checkpoint/receipt.json`。原C2HPDefs/C2HP1970Statement/P07PlusSpec相对B源码94884642无改动；冻结P07PlusSpec SHA保持 `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。

全部命令经唯一项目验证锁 `bash scripts/sg_scoped_verify.sh UNIQUE_TAG ...`：

- `sc_committed_b_goal_regression_r1`: `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean` → 0 / PASS。
- `sc_committed_consumer_audit_r1`: `lake env lean -DautoImplicit=false audit/C2StrongCausalityHPCheck.lean` → 0 / PASS。
- `sc_committed_frozen_goal_audit_r1`: `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean` → 0 / PASS。
- `sc_committed_global_audit_r1`: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean` → 0 / PASS。
- `sc_committed_kernel_c2jbarpropagate_r1`: `lake env leanchecker SingularityLab.Geometry.C2JBarPropagate` → 0 / PASS。
- `sc_committed_kernel_c2jbarpropagatereverse_r1`: `lake env leanchecker SingularityLab.Geometry.C2JBarPropagateReverse` → 0 / PASS。
- `sc_committed_kernel_c2nulljunctioncontinuation_r1`: `lake env leanchecker SingularityLab.Geometry.C2NullJunctionContinuation` → 0 / PASS。
- `sc_committed_kernel_c2stronglycausalofhp_r1`: `lake env leanchecker SingularityLab.Geometry.C2StronglyCausalOfHP` → 0 / PASS。
- `sc_committed_kernel_c2timereverse_r1`: `lake env leanchecker SingularityLab.Geometry.C2TimeReverse` → 0 / PASS。
- `sc_committed_legacy_regression_r1`: `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean` → 0 / PASS。
- `sc_committed_root_r1`: `lake build SingularityLab` → 0 / PASS。
- `sc_committed_scan_r1`: `python3 -I scripts/sg_abv_source_scan.py audit/C2StrongCausalityHPCheck.lean audit/C2StrongInitialTrappedInnerCheck.lean audit/C2CompactHorismosCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean` → 0 / PASS。

开发失败日志保留：junction r1/r2为lambda beta/预像/StrictMonoOn显式参数展开，r3通过；timeReverse r1/r2为当前环境缺少的scalar helper名称、prodComm读出和双负双线性simp，r3实际自证后通过；最终SC r1/r2为set-predicate beta与Ricci消费者显式S参数，r3通过。所有更改均未加强原数学假设。

局部语义复核 `logs/propagation_strong_causality_semantic_review.md`，SHA `aeb8c2be853e2109fe31344f8feb0729c503fa6c6f3d9de94eb638ca4c731bad`，披露草稿作者整合复核/对root反演模块的独立源码阅读，非完整HP或最终V。没有最终isolated/clean/fresh V。

## 距离 P-03 / HP p.538 的精确余链

1. 实际 C² horizon/development 层：先构造每点actual past-inextendible timelike ray和following，证明全称测试族非空；actualfinite suffix append/NoPastEnd保持及closure-ray replacement可复用既有past boundary generator，稳定logs草稿未编译。
2. 从原faithful trapped set+现在已证SC构造actual Cauchy-horizon causal disconnection，不能用旧无条件Cauchy double-meet反证前提、GH或noncompactCauchy。
3. 构造两个方向逃逸端点的actual near-maximal/quasi-limit causal line，证明所有相关子段length-maximal，再以实际共轭点变分排除。单侧null boundary line不够。由此才完成p.538核心的future/past两向。
4. 闭陷俘面支的faithful trapped输入已由本次完全实际消费；原reconverging全部指定光锥生成线和compact same-embedded hypersurface支仍需各自faithful trapped输入（及所需time dual），然后p.544不完备/真实有限最大仿射端点。
5. B数学94884642的同一实际连通光滑四维Window一般GoalWitness及finite maximal endpoint保持PROVED，原H/Old/New与两类非空完整测试/同线负Ricci补偿不变；不是EFE/曲率爆破/最大物理发展。非紧Cauchy只在独立Penrose子定理。只有A和B全部完成后才做同一提交最终isolated/fresh全依赖V；SCC/WCCC余链未闭。

## 全部生产声明类型（实际提取）

### C2NullJunctionContinuation

```lean
theorem c2_pw_append_caus {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    {y : X} (hby : S.C2Caus (c b) y) (hne : c b ≠ y) :
    ∃ (q : ℝ → X) (B : ℝ), b < B ∧ S.IsPWFutureCausalC2 q a B ∧
      EqOn q c (Icc a b) ∧ q B = y

theorem c2_null_geodesic_continues_achronal_trace {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {a t b : ℝ} (ha : a ∈ D) (ht : t ∈ D) (hat : a < t) (htb : t < b)
    {c : ℝ → X} (hc : S.IsPWFutureCausalC2 c a b) (heq : EqOn c G (Icc a t))
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∃ δ > 0, t + δ ∈ D ∧ S.C2Caus (G (t + δ)) (c b)
```

### C2JBarPropagate

```lean
theorem c2_mem_of_mapClusterPt_eventually {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) {u : ℕ → Y} {z : Y} (hz : MapClusterPt z atTop u)
    (hu : ∀ᶠ n in atTop, u n ∈ K) : z ∈ K

theorem c2_jbar_exit_of_ne {x y : X} (hJ : (x, y) ∈ S.C2JBar) (hne : x ≠ y) :
    ∃ u : X, x ≠ u ∧ S.C2Caus x u ∧ (u, y) ∈ S.C2JBar

theorem c2_jbar_propagate_null_of_ne (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) (hne : G t ≠ G s) :
    ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Icc t (t + δ), (G t', G s) ∈ S.C2JBar

theorem c2_jbar_propagate_null (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) :
    ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Icc t (t + δ), (G t', G s) ∈ S.C2JBar
```

### C2TimeReverse

```lean
theorem PWC2.reverse_c2 {Q Q' : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ {σ s t}, Q σ s t → Q' (fun u => σ (-u)) (-t) (-s))
    (h : PWC2 Q c a b) : PWC2 Q' (fun u => c (-u)) (-b) (-a)

theorem c2_vel_comp_neg (γ : ℝ → X) (t : ℝ) :
    vel (E

theorem revC2_revC2 (S : LorentzSpacetimeC2 E X) : revC2 (revC2 S) = S

theorem revC2_isFutureVecC2 {x : X} {v : E} :
    (revC2 S).IsFutureVecC2 x (-v) ↔ S.IsFutureVecC2 x v

theorem revC2_cone_neg {x : X} {v : E} (h : S.C2ConeAt x v) :
    (revC2 S).C2ConeAt x (-v)

theorem CCPiece.reverse_c2 {γ : ℝ → X} {a b : ℝ} (h : S.CCPiece γ a b) :
    (revC2 S).CCPiece (fun u => γ (-u)) (-b) (-a)

theorem TLPiece.reverse_c2 {γ : ℝ → X} {a b : ℝ} (h : S.TLPiece γ a b) :
    (revC2 S).TLPiece (fun u => γ (-u)) (-b) (-a)

theorem IsPWFutureCausalC2.reverse_c2 {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) :
    (revC2 S).IsPWFutureCausalC2 (fun u => c (-u)) (-b) (-a)

theorem IsPWFutureTimelikeC2.reverse_c2 {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) :
    (revC2 S).IsPWFutureTimelikeC2 (fun u => c (-u)) (-b) (-a)

theorem c2ChronIn_reverse {R : Set X} {x y : X} (h : S.ChronIn R x y) :
    (revC2 S).ChronIn R y x

theorem c2CausIn_reverse {R : Set X} {x y : X} (h : S.CausIn R x y) :
    (revC2 S).CausIn R y x

theorem revC2_chronIn {R : Set X} {x y : X} :
    (revC2 S).ChronIn R x y ↔ S.ChronIn R y x

theorem revC2_causIn {R : Set X} {x y : X} :
    (revC2 S).CausIn R x y ↔ S.CausIn R y x

theorem revC2_chron {x y : X} :
    (revC2 S).C2Chron x y ↔ S.C2Chron y x

theorem revC2_caus {x y : X} :
    (revC2 S).C2Caus x y ↔ S.C2Caus y x

theorem revC2_isChronological : (revC2 S).C2IsChronological ↔ S.C2IsChronological

theorem revC2_jbar {x y : X} : (x, y) ∈ (revC2 S).C2JBar ↔ (y, x) ∈ S.C2JBar

theorem revC2_isSpacetimeGeodesic {γ : ℝ → X} {I : Set ℝ} :
    (revC2 S).IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I

theorem IsMaximalSpacetimeGeodesic.reverse_c2 {G : ℝ → X} {D : Set ℝ}
    (h : S.IsMaximalSpacetimeGeodesic G D) :
    (revC2 S).IsMaximalSpacetimeGeodesic (fun u => G (-u)) ((fun u => -u) ⁻¹' D)

theorem revC2_cone_vel {G : ℝ → X} {t : ℝ}
    (h : S.C2ConeAt (G (-t)) (vel G (-t))) :
    (revC2 S).C2ConeAt ((fun u => G (-u)) t) (vel (fun u => G (-u)) t)

theorem revC2_null_vel {G : ℝ → X} {t : ℝ}
    (h : S.gA G (vel G) (vel G) (-t) = 0) :
    (revC2 S).gA (fun u => G (-u)) (vel (fun u => G (-u))) (vel (fun u => G (-u))) t = 0
```

### C2JBarPropagateReverse

```lean
theorem c2_jbar_propagate_null_back (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) :
    ∃ δ > 0, s - δ ∈ D ∧ ∀ s' ∈ Icc (s - δ) s, (G t, G s') ∈ S.C2JBar
```

### C2StronglyCausalOfHP

```lean
theorem c2_stronglyCausal_of_HP (hchr : S.C2IsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate) : S.C2StronglyCausal

theorem c2_stronglyCausal_of_complete_ricci (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2StronglyCausal

theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_HP_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier)
```

