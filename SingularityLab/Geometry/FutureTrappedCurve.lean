import SingularityLab.Geometry.CauchyHorizon

/-!
# SG-03 C4: HP 1970 (2.12) — a future-inextendible timelike curve in `int D⁺(E⁺(Z))`

* `IsFutureInextTimelike γ`: `γ` is timelike on every `[0, b]` and has **no future end point**.
* `exists_futureInext_interior_DPlus` (**HP (2.12)**, with strong causality assumed on the whole
  space-time, which is stronger than HP's hypothesis "on `closure J⁺[S]`"): if strong causality
  holds and `Z` is a
  future trapped set (non-empty, achronal, closed, `E⁺(Z)` compact), there is a
  future-inextendible timelike curve contained in the interior of the causal development
  `DPlus (E⁺(Z))`, hence (`hp_2_12`) in the interior of HP's development `DPlusT (E⁺(Z))`.
* `hp_2_12_past`: the past version (`D⁻ = ` the development of the time-reversed space-time).

Proof: the escaping points `y n ∈ I⁺(Z) ∩ I⁻(DPlusT (E⁺(Z)))` (`exists_escaping_seq`) are reached
by timelike curves from `E⁺(Z)`; their quasi-limit is an infinite chain from a point of `E⁺(Z)`
whose vertices lie in `closure I⁻(DPlusT (E⁺(Z)))`; it leaves the compact set `E⁺(Z)`
(non-imprisonment) at a vertex in `I⁺(Z)`; the time-reversed following curve of the chain from a
point of `I⁺(Z)` just below that vertex stays in the open set `I⁺(Z) ∩ I⁻(DPlusT (E⁺(Z)))`, which
lies in `interior (DPlus (E⁺(Z)))` (`subset_interior_DPlus`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- Future-inextendible timelike curve starting at `γ 0`. -/
def IsFutureInextTimelike (γ : ℝ → X) : Prop :=
  (∀ b > 0, S.IsTimelikeCurve γ 0 b) ∧ ¬ ∃ p : X, Tendsto γ atTop (𝓝 p)

/-- HP's past Cauchy development: the future development of the time-reversed space-time
(every future-inextendible timelike curve starting at `x` meets `B`). -/
def DMinusT (B : Set X) : Set X := S.rev.DPlusT B

variable {S}

theorem isFutureInextTimelike_of_rev {c : ℝ → X} (h : S.rev.IsPastInextTimelike c) :
    S.IsFutureInextTimelike (fun t => c (-t)) := by
  refine ⟨fun b hb => ?_, ?_⟩
  · have := (h.curve (show -b < 0 by linarith)).of_rev
    simpa using this
  · rintro ⟨p, hp⟩
    refine h.2 ⟨p, ?_⟩
    have := hp.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this

theorem isPastInextTimelike_of_rev_future {γ : ℝ → X} (h : S.rev.IsFutureInextTimelike γ) :
    S.IsPastInextTimelike (fun t => γ (-t)) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · have := (h.1 (-a) (by linarith)).of_rev
    simp only [neg_neg, neg_zero] at this
    exact this
  · rintro ⟨p, hp⟩
    refine h.2 ⟨p, ?_⟩
    have := hp.comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def] using this

theorem chron_mem_IPast_of_closure {B : Set X} {w u : X} (hw : w ∈ closure (S.IPast B))
    (h : S.Chron u w) : u ∈ S.IPast B := by
  obtain ⟨w', hw'U, b, hb, hw'b⟩ := mem_closure_iff_nhds.1 hw _
    ((S.isOpen_chronFuture u).mem_nhds h)
  exact ⟨b, hb, hw'U.trans hw'b⟩

/-- The time-reversed past ray through the vertices of a quasi-limit chain. -/
theorem revRay_of_chain {y q : ℕ → X} {L : ∀ j, S.LCChart (q j)} {ρ : ℕ → ℝ}
    (hρ : ∀ j, ρ j < (L j).D.r)
    (hrel : ∀ j, y j ∈ (L j).CB (ρ j) ∧ y (j + 1) ∈ (L j).CB (ρ j) ∧
      (L j).Rel (y j) (y (j + 1)) ∧ y j ≠ y (j + 1))
    (hend : ¬ ∃ p, Tendsto y atTop (𝓝 p)) :
    ∃ β : ℝ → X, S.rev.IsPastInextCausal β ∧ (∀ j : ℕ, β (-(j : ℝ)) = y j) ∧
      ∀ u ≤ 0, ∃ j : ℕ, S.Caus (β u) (y j) := by
  classical
  have hpiece : ∀ j : ℕ, ∃ σ : ℝ → X, S.rev.IsCausalCurve σ (-((j : ℝ) + 1)) (-(j : ℝ)) ∧
      σ (-((j : ℝ) + 1)) = y (j + 1) ∧ σ (-(j : ℝ)) = y j := by
    intro j
    obtain ⟨hyC, hy'C, hr, hne⟩ := hrel j
    rcases (L j).causLen_of_rel ((L j).CB_sub_R (hρ j) hyC) ((L j).CB_sub_R (hρ j) hy'C) hr with
      ⟨h, -⟩ | ⟨κ', a', b', hκ', h1, h2, -⟩
    · exact absurd h hne
    obtain ⟨σ, hσ, hσ1, hσ2, -, -⟩ := hκ'.reverse.reparam
      (show -((j : ℝ) + 1) < -(j : ℝ) by linarith)
    refine ⟨σ, hσ, ?_, ?_⟩
    · rw [hσ1]; simp [h2]
    · rw [hσ2]; simp [h1]
  choose σ hσ hσa hσb using hpiece
  have hmatch : ∀ j : ℕ, σ (j + 1) (-((j : ℝ) + 1)) = σ j (-((j : ℝ) + 1)) := fun j => by
    have := hσb (j + 1); push_cast at this; rw [this, hσa]
  obtain ⟨heq, hray⟩ := pastRay_of_pieces σ hσ hmatch
  have hβk : ∀ k : ℕ, (fun t => σ ⌊-t⌋₊ t) (-(k : ℝ)) = y k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩, hσb]
  refine ⟨_, ⟨hray, ?_⟩, hβk, fun u hu => ?_⟩
  · rintro ⟨p, hp⟩
    refine hend ⟨p, ?_⟩
    have := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact this.congr fun k => by simp only [Function.comp_def]; exact hβk k
  · set k := ⌊-u⌋₊
    have hk1 : (k : ℝ) ≤ -u := Nat.floor_le (by linarith)
    have hk2 : -u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have huI : u ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
    refine ⟨k + 1, ?_⟩
    show S.Caus (σ ⌊-u⌋₊ u) (y (k + 1))
    rw [← hσa k]
    exact (S.rev_caus).1 ((hσ k).caus_of_mem le_rfl huI.1 huI.2)

theorem StronglyCausalAt.rev {p : X} (h : S.StronglyCausalAt p) : S.rev.StronglyCausalAt p := by
  intro U hU
  obtain ⟨V, hV, hVU, hVc⟩ := h U hU
  refine ⟨V, hV, hVU, fun c a b hc hca hcb t ht => ?_⟩
  have := hVc (fun s => c (-s)) (-b) (-a) hc.of_rev (by simpa using hcb) (by simpa using hca)
    (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using this

variable {Z : Set X}

/-- **HP 1970 (2.12)** (causal development): a future trapped set in a strongly causal
space-time yields a future-inextendible timelike curve inside `interior (DPlus (E⁺(Z)))`. -/
theorem exists_futureInext_interior_DPlus (hsc : ∀ p, S.StronglyCausalAt p)
    (hZn : Z.Nonempty) (hZc : IsClosed Z) (hZa : S.IsAchronal Z) (hA : IsCompact (S.EFut Z)) :
    ∃ γ : ℝ → X, S.IsFutureInextTimelike γ ∧
      ∀ t ≥ 0, γ t ∈ interior (S.DPlus (S.EFut Z)) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  set A := S.EFut Z
  set D := S.DPlusT A
  obtain ⟨a, y, d, hprop, hyesc⟩ := exists_escaping_seq hsc hZn hZc hZa hA
  have hcurve : ∀ n, ∃ (κ : ℝ → X) (α β : ℝ), S.IsTimelikeCurve κ α β ∧ κ α = a n ∧
      κ β = y n := fun n => (hprop n).2.1
  choose κ α β hκ hκα hκβ using hcurve
  set 𝒰 := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨a₀, ha₀A, ha₀⟩ := exists_tendsto_of_eventually_mem 𝒰 hA
    (Filter.Eventually.of_forall fun n => (hprop n).1)
  rcases quasiLimit 𝒰 κ α β (Filter.Eventually.of_forall fun n => (hκ n).causal) (x := a₀)
      (by simpa [hκα] using ha₀) with
    ⟨z, hz, -⟩ | ⟨yv, t, q, L, ρ, -, -, hρ, hlim, hbd, hrel, hcaus, hend⟩
  · exfalso
    obtain ⟨Q, hQc, hQ⟩ := exists_compact_mem_nhds z
    obtain ⟨n, h1n, h2n⟩ := ((hz.eventually_mem hQ).and
      ((hyesc.eventually hQc.compl_mem_cocompact).filter_mono h𝒰)).exists
    exact h2n (by rw [← hκβ n]; exact h1n)
  have hvert : ∀ j, yv j ∈ closure (S.IPast D) := by
    intro j
    refine mem_closure_of_tendsto (hlim j) ?_
    filter_upwards [hbd j] with n hn
    have h1 : S.Caus (κ n (t j n)) (y n) := by
      rw [← hκβ n]
      exact (hκ n).causal.caus_of_mem hn.1 (hn.2.1.le.trans hn.2.2.1) le_rfl
    exact ⟨d n, (hprop n).2.2.2, h1.trans_chron (hprop n).2.2.1⟩
  obtain ⟨β', hβ', hβ'v, hβ'c⟩ := revRay_of_chain hρ hrel hend
  have hscR : ∀ p, S.rev.StronglyCausalAt p := fun p => (hsc p).rev
  obtain ⟨k, hk⟩ : ∃ k : ℕ, yv k ∉ A := by
    have h1 := hβ'.eventually_not_mem hscR hA
    have h2 : Tendsto (fun j : ℕ => -(j : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    obtain ⟨k, hk⟩ := (h2.eventually h1).exists
    exact ⟨k, by rw [← hβ'v]; exact hk⟩
  have hkJ : yv k ∈ S.JFut Z := JFut_EFut_subset Z ⟨a₀, ha₀A, hcaus k⟩
  have hkI : yv k ∈ S.IFut Z := by
    by_contra h; exact hk ⟨hkJ, h⟩
  obtain ⟨w₀, hw₀I, hw₀⟩ := S.exists_chron_near_past (yv k) _ ((S.isOpen_IFut Z).mem_nhds hkI)
  set β'' : ℝ → X := fun u => β' (u + -(k : ℝ))
  have hβ'' : S.rev.IsPastInextCausal β'' :=
    ⟨hβ'.1.shift (S.rev.coneScale_cCone) (by simp), hβ'.2.shift _⟩
  have hβ''0 : β'' 0 = yv k := by simp only [β'', zero_add]; exact hβ'v k
  obtain ⟨c', hc', hc'0, hfol⟩ := S.rev.exists_following hscR hβ''
    (by rw [hβ''0]; exact (S.rev_chron).2 hw₀)
  refine ⟨fun t => c' (-t), isFutureInextTimelike_of_rev hc', fun t ht => ?_⟩
  apply subset_interior_DPlus hsc hZc
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; show c' (-0) ∈ S.IFut Z; rw [neg_zero, hc'0]; exact hw₀I
    · obtain ⟨z, hz, hzw⟩ := hw₀I
      have h1 : S.rev.Chron (c' (-t)) (c' 0) := hc'.1.chron (show -t < 0 by linarith) le_rfl
      rw [hc'0] at h1
      exact ⟨z, hz, hzw.trans ((S.rev_chron).1 h1)⟩
  · obtain ⟨u, hu, hcu⟩ := hfol (-t) (by linarith)
    have h1 : S.Chron (c' (-t)) (β'' u) := (S.rev_chron).1 hcu
    obtain ⟨j, hj⟩ := hβ'c (u + -(k : ℝ)) (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    exact chron_mem_IPast_of_closure (hvert j) (h1.trans_caus hj)

/-- **HP 1970 (2.12)** with HP's (timelike) future Cauchy development. -/
theorem hp_2_12 (hsc : ∀ p, S.StronglyCausalAt p) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.IsAchronal Z) (hA : IsCompact (S.EFut Z)) :
    ∃ γ : ℝ → X, S.IsFutureInextTimelike γ ∧
      ∀ t ≥ 0, γ t ∈ interior (S.DPlusT (S.EFut Z)) := by
  obtain ⟨γ, hγ, hin⟩ := exists_futureInext_interior_DPlus hsc hZn hZc hZa hA
  exact ⟨γ, hγ, fun t ht => interior_mono (DPlus_subset_DPlusT _) (hin t ht)⟩

/-- **HP 1970 (2.12), past version**: a past trapped set in a strongly causal space-time
yields a past-inextendible timelike curve inside the interior of HP's past development
`DMinusT (E⁻(Z))`. -/
theorem hp_2_12_past (hsc : ∀ p, S.StronglyCausalAt p) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.IsAchronal Z) (hA : IsCompact (S.EPast Z)) :
    ∃ c : ℝ → X, S.IsPastInextTimelike c ∧
      ∀ t ≤ 0, c t ∈ interior (S.DMinusT (S.EPast Z)) := by
  have hZa' : S.rev.IsAchronal Z := (S.rev_isAchronal).2 hZa
  have hA' : IsCompact (S.rev.EFut Z) := by rw [rev_EFut]; exact hA
  obtain ⟨γ, hγ, hin⟩ := hp_2_12 (fun p => (hsc p).rev) hZn hZc hZa' hA'
  refine ⟨fun t => γ (-t), isPastInextTimelike_of_rev_future hγ, fun t ht => ?_⟩
  have := hin (-t) (by linarith)
  rw [rev_EFut] at this
  exact this

end LorentzSpacetime

end SingularityLab.Geometry
