import SingularityLab.Geometry.QuasiLimit

/-!
# SG-03 C3: Cauchy developments, horizons, trapped sets and causal disconnection

For a set `B`:

* `DPlusT B` — **HP 1970's future Cauchy development**: every past-inextendible *timelike*
  curve ending at `x` meets `B`;
* `DPlus B` — the causal version (every past-inextendible *causal* curve ending at `x` meets
  `B`); `DPlus B ⊆ DPlusT B`, and the converse needed here is `mem_DPlus_of_chron` below;
* `HPlus B := closure (DPlusT B) \ I⁻(DPlusT B)` — HP's future Cauchy horizon.

In the main results `Z` is closed and achronal and `A := E⁺(Z)` (compact where stated; a future
trapped set minus non-emptiness where that is not needed); strong causality is assumed where
stated.

* `mem_DPlus_of_chron` (**correspondence**): `y ∈ I⁺(Z)`, `y ≪ d ∈ DPlusT A` ⇒ `y ∈ DPlus A`
  (via the past-inextendible causal curves of `exists_generator` and following curves).
* `HPlus_eq_empty_of_isCompact`: a compact horizon `H⁺(E⁺(Z))` is empty (Minguzzi 2019,
  arXiv:1709.06494v4, Lemma 2.247: a finite cover by strong-causality neighbourhoods and a finite
  chain of re-entries contradict strong causality).
* `not_isCompact_closure_DPlusT`: `closure (DPlusT (E⁺(Z)))` is not compact for non-empty `Z`.
* `causallyDisconnected_of_trapped`: the compact set `E⁺(Z)` causally disconnects the
  space-time: there are sequences `p n ≪ q n` leaving every compact set such that every causal
  curve from `p n` to `q n` meets `E⁺(Z)`.

This replaces HP's (2.12) + past-trapped set + compact-diamond chain by an equivalent, fully
proved causal chain (cf. Minguzzi, *Causality theory for closed cone structures with
applications*, Rev. Math. Phys. 31 (2019), proof of Thm. 2.259); HP's (2.12) itself is proved
in `FutureTrappedCurve` from `exists_escaping_seq`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- A point to the right of `τ` on a continuous curve inside a neighbourhood of `c τ`. -/
theorem exists_near_right {c : ℝ → X} {a b τ : ℝ} (hc : ContinuousOn c (Icc a b))
    (hτ : τ ∈ Icc a b) (hτb : τ < b) {W : Set X} (hW : W ∈ 𝓝 (c τ)) :
    ∃ u ∈ Ioo τ b, c u ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc τ hτ).preimage_mem_nhdsWithin hW)
  set u := min (τ + δ / 2) ((τ + b) / 2)
  have hu1 : τ < u := lt_min (by linarith) (by linarith)
  have hu2 : u ≤ τ + δ / 2 := min_le_left _ _
  have hu3 : u ≤ (τ + b) / 2 := min_le_right _ _
  refine ⟨u, ⟨hu1, by linarith⟩, hball ⟨?_, ⟨by linarith [hτ.1], by linarith⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

theorem exists_near_left {c : ℝ → X} {a b τ : ℝ} (hc : ContinuousOn c (Icc a b))
    (hτ : τ ∈ Icc a b) (haτ : a < τ) {W : Set X} (hW : W ∈ 𝓝 (c τ)) :
    ∃ u ∈ Ioo a τ, c u ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc τ hτ).preimage_mem_nhdsWithin hW)
  set u := max (τ - δ / 2) ((τ + a) / 2)
  have hu1 : u < τ := max_lt (by linarith) (by linarith)
  have hu2 : τ - δ / 2 ≤ u := le_max_left _ _
  have hu3 : (τ + a) / 2 ≤ u := le_max_right _ _
  refine ⟨u, ⟨by linarith, hu1⟩, hball ⟨?_, ⟨by linarith, by linarith [hτ.2]⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **HP's future Cauchy development**: every past-inextendible timelike curve ending at `x`
meets `B`. -/
def DPlusT (B : Set X) : Set X :=
  {x | ∀ c : ℝ → X, S.IsPastInextTimelike c → c 0 = x → ∃ t ≤ 0, c t ∈ B}

/-- Future Cauchy development with causal curves. -/
def DPlus (B : Set X) : Set X :=
  {x | ∀ c : ℝ → X, S.IsPastInextCausal c → c 0 = x → ∃ t ≤ 0, c t ∈ B}

/-- **HP's future Cauchy horizon** `closure D⁺(B) \ I⁻(D⁺(B))`. -/
def HPlus (B : Set X) : Set X := closure (S.DPlusT B) \ S.IPast (S.DPlusT B)

variable {S}

theorem DPlus_subset_DPlusT (B : Set X) : S.DPlus B ⊆ S.DPlusT B := fun _ hx c hc hc0 =>
  hx c hc.causal hc0

theorem subset_DPlusT (B : Set X) : B ⊆ S.DPlusT B := fun _ hx _ _ hc0 => ⟨0, le_rfl, hc0 ▸ hx⟩

/-- Chronological future of the closure of a causal future. -/
theorem chron_mem_IFut_of_closure {Z : Set X} {w u : X} (hw : w ∈ closure (S.JFut Z))
    (h : S.Chron w u) : u ∈ S.IFut Z := by
  obtain ⟨w', hw'U, z, hz, hzw'⟩ := mem_closure_iff_nhds.1 hw _
    ((S.isOpen_chronPast u).mem_nhds h)
  exact ⟨z, hz, hzw'.trans_chron hw'U⟩

theorem DPlusT_subset_JFut {B : Set X} : S.DPlusT B ⊆ S.JFut B := by
  intro x hx
  obtain ⟨c, hc, hc0⟩ := S.exists_pastInextTimelike x
  obtain ⟨t, ht, htB⟩ := hx c hc hc0
  exact ⟨c t, htB, hc0 ▸ hc.causal.1.caus ht le_rfl⟩

section Trapped

variable {Z : Set X}

theorem EFut_inter_IFut (Z : Set X) : S.EFut Z ∩ S.IFut Z = ∅ := by
  ext x; simp [EFut]

theorem not_mem_EFut_of_mem_IFut {x : X} (h : x ∈ S.IFut Z) : x ∉ S.EFut Z := fun h' =>
  h'.2 h

theorem isAchronal_EFut (Z : Set X) : S.IsAchronal (S.EFut Z) := by
  intro x hx y hy hxy
  obtain ⟨z, hz, hzx⟩ := hx.1
  exact hy.2 ⟨z, hz, hzx.trans_chron hxy⟩

/-- A past-inextendible causal curve from `y ∈ I⁺(Z)` avoiding `E⁺(Z)` can be replaced by one
inside `closure J⁺(Z)`. -/
theorem exists_ray_in_closure (hZc : IsClosed Z) {y : X} (hy : y ∈ S.IFut Z) {c : ℝ → X}
    (hc : S.IsPastInextCausal c) (hc0 : c 0 = y) (hcA : ∀ t ≤ 0, c t ∉ S.EFut Z) :
    ∃ ĉ : ℝ → X, S.IsPastInextCausal ĉ ∧ ĉ 0 = y ∧ ∀ t ≤ 0, ĉ t ∈ closure (S.JFut Z) := by
  classical
  by_cases hall : ∀ t ≤ 0, c t ∈ S.IFut Z
  · exact ⟨c, hc, hc0, fun t ht => subset_closure (S.IFut_subset_JFut Z (hall t ht))⟩
  push Not at hall
  obtain ⟨t₀, ht₀, ht₀I⟩ := hall
  have ht₀' : t₀ < 0 := lt_of_le_of_ne ht₀ fun h => ht₀I (h ▸ hc0 ▸ hy)
  have hcc : ContinuousOn c (Icc t₀ 0) := (hc.curve ht₀').continuousOn
  set B := {t | t ∈ Icc t₀ 0 ∧ c t ∉ S.IFut Z}
  have hBc : IsClosed B := by
    have := hcc.preimage_isClosed_of_isClosed isClosed_Icc (S.isOpen_IFut Z).isClosed_compl
    have hB : B = Icc t₀ 0 ∩ c ⁻¹' (S.IFut Z)ᶜ := by ext t; simp [B]
    rw [hB]; exact this
  have hBne : B.Nonempty := ⟨t₀, ⟨le_rfl, ht₀⟩, ht₀I⟩
  have hBb : BddAbove B := ⟨0, fun t ht => ht.1.2⟩
  set τ := sSup B
  have hτB : τ ∈ B := hBc.csSup_mem hBne hBb
  have hτ0 : τ < 0 := lt_of_le_of_ne hτB.1.2 fun h => hτB.2 (by rw [h, hc0]; exact hy)
  have hafter : ∀ s ∈ Ioc τ 0, c s ∈ S.IFut Z := fun s hs => by
    by_contra hn
    exact absurd (le_csSup hBb ⟨⟨hτB.1.1.trans hs.1.le, hs.2⟩, hn⟩) (not_le.2 hs.1)
  have hτcl : c τ ∈ closure (S.JFut Z) := by
    have hcw : ContinuousWithinAt c (Ioc τ 0) τ :=
      (hcc τ hτB.1).mono fun s hs => ⟨hτB.1.1.trans hs.1.le, hs.2⟩
    have hmem : τ ∈ closure (Ioc τ 0) := by rw [closure_Ioc hτ0.ne]; exact ⟨le_rfl, hτ0.le⟩
    have hsub : c '' Ioc τ 0 ⊆ S.JFut Z := by
      rintro _ ⟨s, hs, rfl⟩; exact S.IFut_subset_JFut Z (hafter s hs)
    exact closure_mono hsub (hcw.mem_closure_image hmem)
  have hτJ : c τ ∉ S.JFut Z := fun h => hcA τ hτ0.le ⟨h, hτB.2⟩
  obtain ⟨β, hβ, hβ0, hβcl⟩ := exists_generator hZc hτcl hτJ
  have hκ : S.IsCausalCurve c τ 0 := (hc.curve (show τ - 1 < 0 by linarith)).restrict
    (by linarith) hτ0 le_rfl
  refine ⟨appendRay c τ 0 β, ⟨PastRay.append (S.coneScale_cCone) hκ hβ.1 hβ0.symm,
    hβ.2.append c τ 0⟩, by rw [appendRay_zero hτ0, hc0], fun t ht => ?_⟩
  rcases le_or_gt t (τ - 0) with h | h
  · rw [appendRay_of_le h]; exact hβcl _ (by linarith)
  · rw [appendRay_of_lt h, add_zero]
    exact subset_closure (S.IFut_subset_JFut Z (hafter t ⟨by linarith, ht⟩))

/-- **Correspondence of the two developments.**  For `y ∈ I⁺(Z)` with `y ≪ d ∈ DPlusT (E⁺(Z))`,
every past-inextendible causal curve ending at `y` meets `E⁺(Z)`. -/
theorem mem_DPlus_of_chron (hsc : ∀ p, S.StronglyCausalAt p) (hZc : IsClosed Z) {y d : X}
    (hy : y ∈ S.IFut Z) (hd : d ∈ S.DPlusT (S.EFut Z)) (hyd : S.Chron y d) :
    y ∈ S.DPlus (S.EFut Z) := by
  intro c hc hc0
  by_contra hno
  push Not at hno
  obtain ⟨ĉ, hĉ, hĉ0, hĉcl⟩ := exists_ray_in_closure hZc hy hc hc0 hno
  obtain ⟨c', hc', hc'0, hfol⟩ := exists_following hsc hĉ (hĉ0 ▸ hyd)
  obtain ⟨s, hs, hsA⟩ := hd c' hc' hc'0
  obtain ⟨t, ht, htc⟩ := hfol s hs
  exact hsA.2 (chron_mem_IFut_of_closure (hĉcl t ht) htc)

/-- `I⁺(Z) ∩ I⁻(DPlusT (E⁺(Z)))` is open and contained in `DPlus (E⁺(Z))`, hence in its
interior. -/
theorem subset_interior_DPlus (hsc : ∀ p, S.StronglyCausalAt p) (hZc : IsClosed Z) :
    S.IFut Z ∩ S.IPast (S.DPlusT (S.EFut Z)) ⊆ interior (S.DPlus (S.EFut Z)) :=
  interior_maximal (fun _ ⟨hy, _, hd, hyd⟩ => mem_DPlus_of_chron hsc hZc hy hd hyd)
    ((S.isOpen_IFut Z).inter (S.isOpen_IPast _))

/-- `I⁻(DPlusT (E⁺(Z))) ∩ I⁺(Z) ⊆ DPlusT (E⁺(Z))`. -/
theorem mem_DPlusT_of_chron {y d : X} (hy : y ∈ S.IFut Z) (hd : d ∈ S.DPlusT (S.EFut Z))
    (hyd : S.Chron y d) : y ∈ S.DPlusT (S.EFut Z) := by
  intro c hc hc0
  obtain ⟨κ, a, b, hκ, hκa, hκb⟩ := hyd
  have hab := hκ.lt
  obtain ⟨t, ht, htA⟩ := hd (appendRay κ a b c)
    ⟨PastRay.append (S.coneScale_tCone) hκ hc.1 (hκa.trans hc0.symm), hc.2.append κ a b⟩
    (by rw [appendRay_zero hab, hκb])
  rcases le_or_gt t (a - b) with h | h
  · rw [appendRay_of_le h] at htA; exact ⟨_, by linarith, htA⟩
  · rw [appendRay_of_lt h] at htA
    exfalso
    obtain ⟨z, hz, hzy⟩ := hy
    have : S.Chron y (κ (t + b)) := hκa ▸ ⟨κ, a, t + b, hκ.restrict le_rfl (by linarith)
      (by linarith), rfl, rfl⟩
    exact htA.2 ⟨z, hz, hzy.trans this⟩

/-- Points of a past-inextendible timelike curve inside `I⁺(Z)` are outside
`closure (DPlusT (E⁺(Z)))`. -/
theorem not_mem_closure_DPlusT {γ : ℝ → X} (hγ : S.IsPastInextTimelike γ)
    (hγI : ∀ t ≤ 0, γ t ∈ S.IFut Z) {s : ℝ} (hs : s ≤ 0) :
    γ s ∉ closure (S.DPlusT (S.EFut Z)) := by
  intro hcl
  have hw' : S.Chron (γ (s - 1)) (γ s) := hγ.1.chron (by linarith) hs
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff_nhds.1 hcl _ ((S.isOpen_chronFuture _).mem_nhds hw')
  obtain ⟨κ, a, b, hκ, hκa, hκb⟩ := hdU
  have hab := hκ.lt
  have hray : S.IsPastInextTimelike (fun t => γ (t + (s - 1))) :=
    ⟨hγ.1.shift (S.coneScale_tCone) (by linarith), hγ.2.shift _⟩
  obtain ⟨t, ht, htA⟩ := hdD (appendRay κ a b (fun t => γ (t + (s - 1))))
    ⟨PastRay.append (S.coneScale_tCone) hκ hray.1 (by rw [hκa]; simp), hray.2.append κ a b⟩
    (by rw [appendRay_zero hab, hκb])
  rcases le_or_gt t (a - b) with h | h
  · rw [appendRay_of_le h] at htA
    exact htA.2 (hγI _ (by linarith))
  · rw [appendRay_of_lt h] at htA
    obtain ⟨z, hz, hzw⟩ := hγI (s - 1) (by linarith)
    have : S.Chron (γ (s - 1)) (κ (t + b)) := hκa ▸ ⟨κ, a, t + b, hκ.restrict le_rfl (by linarith)
      (by linarith), rfl, rfl⟩
    exact htA.2 ⟨z, hz, hzw.trans this⟩

/-- **Exit step** of the horizon argument. -/
theorem exists_good_ray (hsc : ∀ p, S.StronglyCausalAt p) (hZc : IsClosed Z) {q : X}
    (hq : q ∈ S.IFut Z) (hqD : q ∉ S.DPlusT (S.EFut Z)) :
    ∃ γ : ℝ → X, S.IsPastInextTimelike γ ∧ γ 0 = q ∧ ∀ t ≤ 0, γ t ∈ S.IFut Z := by
  classical
  simp only [DPlusT, mem_ofPred_eq, not_forall, not_exists, not_and] at hqD
  obtain ⟨σ, hσ, hσ0, hσA⟩ := hqD
  have hσc : ContinuousOn σ (Icc (-1) 0) := (hσ.curve (by norm_num : (-1 : ℝ) < 0)).continuousOn
  obtain ⟨u, hu, huI⟩ := exists_near_left hσc ⟨by norm_num, le_rfl⟩ (by norm_num)
    ((S.isOpen_IFut Z).mem_nhds (hσ0 ▸ hq))
  have hray : S.IsPastInextCausal (fun t => σ (t + u)) :=
    ⟨hσ.causal.1.shift (S.coneScale_cCone) hu.2.le, hσ.2.shift u⟩
  obtain ⟨ĉ, hĉ, hĉ0, hĉcl⟩ := exists_ray_in_closure hZc huI hray (by simp)
    (fun t ht h => hσA (t + u) (by linarith [hu.2]) h)
  have hchr : S.Chron (ĉ 0) q := by rw [hĉ0, ← hσ0]; exact hσ.1.chron hu.2 le_rfl
  obtain ⟨γ, hγ, hγ0, hfol⟩ := exists_following hsc hĉ hchr
  exact ⟨γ, hγ, hγ0, fun s hs => by
    obtain ⟨t, ht, h⟩ := hfol s hs
    exact chron_mem_IFut_of_closure (hĉcl t ht) h⟩

/-- `J⁺(E⁺(Z)) ⊆ J⁺(Z)`. -/
theorem JFut_EFut_subset (Z : Set X) : S.JFut (S.EFut Z) ⊆ S.JFut Z := by
  rintro x ⟨a, ha, hax⟩
  obtain ⟨z, hz, hza⟩ := ha.1
  exact ⟨z, hz, hza.trans hax⟩

theorem closure_DPlusT_subset (Z : Set X) :
    closure (S.DPlusT (S.EFut Z)) ⊆ closure (S.JFut Z) :=
  closure_mono fun _ hx => JFut_EFut_subset Z (DPlusT_subset_JFut hx)

/-- **A compact horizon `H⁺(E⁺(Z))` is empty** (strong causality). -/
theorem HPlus_eq_empty_of_isCompact (hsc : ∀ p, S.StronglyCausalAt p) (hZc : IsClosed Z)
    (hZa : S.IsAchronal Z) (hH : IsCompact (S.HPlus (S.EFut Z))) :
    S.HPlus (S.EFut Z) = ∅ := by
  classical
  set A := S.EFut Z
  set D := S.DPlusT A
  set H := S.HPlus A
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := nonempty_iff_ne_empty.2 hne
  -- strong-causality neighbourhoods
  have hU : ∀ x : X, ∃ U V : Set X, IsOpen U ∧ IsCompact (closure U) ∧ x ∈ U ∧ V ∈ 𝓝 x ∧
      V ⊆ U ∧ ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V → c b ∈ V →
        ∀ t ∈ Icc a b, c t ∈ U := by
    intro x
    obtain ⟨L⟩ := S.exists_lcChart x
    have hρ : 0 < L.D.r / 2 := half_pos L.D.r_pos
    have hρr : L.D.r / 2 < L.D.r := half_lt_self L.D.r_pos
    obtain ⟨V, hV, hVU, hVc⟩ := hsc x _ (L.OB_mem_nhds hρ)
    exact ⟨L.OB (L.D.r / 2), V, L.isOpen_OB _,
      (L.isCompact_CB hρr).of_isClosed_subset isClosed_closure
        (closure_minimal (L.OB_sub_CB _) (L.isCompact_CB hρr).isClosed),
      mem_of_mem_nhds (L.OB_mem_nhds hρ), hV, hVU, hVc⟩
  choose U V hUo hUc hxU hV hVU hVc using hU
  obtain ⟨F, hFH, hcov⟩ := hH.elim_nhds_subcover (fun x => interior (V x))
    (fun x _ => interior_mem_nhds.2 (hV x))
  let Good : X → X → Prop := fun q i => i ∈ F ∧ q ∈ interior (V i) ∧ q ∈ S.IFut Z ∧ q ∉ D
  have hstep : ∀ q i, ∃ q' qn inx : X, Good q i → S.Chron q' q ∧ q' ∉ U i ∧ S.Chron qn q' ∧
      Good qn inx := by
    intro q i
    by_cases hG : Good q i
    swap
    · exact ⟨q, q, i, fun h => absurd h hG⟩
    obtain ⟨hiF, hqV, hqI, hqD⟩ := hG
    obtain ⟨γ, hγ, hγ0, hγI⟩ := exists_good_ray hsc hZc hqI hqD
    obtain ⟨t, ht, htU⟩ := hγ.causal.exists_not_mem hsc (hUc i) 0
    have htU' : γ t ∉ U i := fun h => htU (subset_closure h)
    have ht0 : t < 0 := lt_of_le_of_ne ht fun h => htU' (by
      rw [h, hγ0]; exact hVU i (interior_subset hqV))
    have hq'D := not_mem_closure_DPlusT hγ hγI ht
    obtain ⟨z₀, hz₀, μ, α, β, hμ, hμα, hμβ⟩ := hγI t ht
    have hαβ := hμ.lt
    have hμc := hμ.continuousOn
    set P := {u | u ∈ Icc α β ∧ μ u ∈ closure D}
    have hPc : IsClosed P := by
      have := hμc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closure (s := D))
      have hP : P = Icc α β ∩ μ ⁻¹' closure D := by ext u; simp [P]
      rw [hP]; exact this
    have hαP : α ∈ P := ⟨⟨le_rfl, hαβ.le⟩, subset_closure (subset_DPlusT _
      (by rw [hμα]; exact hZa.subset_EFut S hz₀))⟩
    have hPb : BddAbove P := ⟨β, fun u hu => hu.1.2⟩
    set τ := sSup P
    have hτP : τ ∈ P := hPc.csSup_mem ⟨α, hαP⟩ hPb
    have hτβ : τ < β := lt_of_le_of_ne hτP.1.2 fun h => hq'D (by rw [← hμβ, ← h]; exact hτP.2)
    have hafter : ∀ u ∈ Ioc τ β, μ u ∉ closure D := fun u hu hmem =>
      absurd (le_csSup hPb ⟨⟨hτP.1.1.trans hu.1.le, hu.2⟩, hmem⟩) (not_le.2 hu.1)
    have hμI : ∀ u ∈ Ioc α β, μ u ∈ S.IFut Z := fun u hu =>
      ⟨z₀, hz₀, hμα ▸ ⟨μ, α, u, hμ.restrict le_rfl hu.1 hu.2, rfl, rfl⟩⟩
    have hτH : μ τ ∈ H := by
      refine ⟨hτP.2, ?_⟩
      rintro ⟨d, hdD, hτd⟩
      obtain ⟨u, hu, huW⟩ := exists_near_right hμc hτP.1 hτβ
        ((S.isOpen_chronPast d).mem_nhds hτd)
      exact hafter u ⟨hu.1, hu.2.le⟩ (subset_closure (mem_DPlusT_of_chron
        (hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩) hdD huW))
    obtain ⟨i', hi'F, hi'⟩ : ∃ i' ∈ F, μ τ ∈ interior (V i') := by
      have := hcov hτH
      simp only [mem_iUnion] at this
      obtain ⟨i', hi', h⟩ := this
      exact ⟨i', hi', h⟩
    obtain ⟨u, hu, huV⟩ := exists_near_right hμc hτP.1 hτβ (isOpen_interior.mem_nhds hi')
    refine ⟨γ t, μ u, i', fun _ => ⟨?_, htU', ⟨μ, u, β, hμ.restrict
      (hτP.1.1.trans hu.1.le) hu.2 le_rfl, rfl, hμβ⟩, hi'F, huV,
      hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩,
      fun h => hafter u ⟨hu.1, hu.2.le⟩ (subset_closure h)⟩⟩
    rw [← hγ0]; exact hγ.1.chron ht0 le_rfl
  choose nq' nq ni hnq using hstep
  -- the start
  obtain ⟨i₀, hi₀F, hi₀⟩ : ∃ i ∈ F, h₀ ∈ interior (V i) := by
    have := hcov hh₀
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, h⟩
  obtain ⟨q₁, hq₁V, hq₁⟩ := S.exists_chron_near h₀ _ (isOpen_interior.mem_nhds hi₀)
  have hG₁ : Good q₁ i₀ := ⟨hi₀F, hq₁V,
    chron_mem_IFut_of_closure (closure_DPlusT_subset Z hh₀.1) hq₁,
    fun hD => hh₀.2 ⟨q₁, hD, hq₁⟩⟩
  let sq : ℕ → X × X := fun k => Nat.rec (motive := fun _ => X × X) (q₁, i₀)
    (fun _ st => (nq st.1 st.2, ni st.1 st.2)) k
  have hgood : ∀ k, Good (sq k).1 (sq k).2 := by
    intro k
    induction k with
    | zero => exact hG₁
    | succ k ih => exact (hnq _ _ ih).2.2.2
  have hR : ∀ k, S.Chron (nq' (sq k).1 (sq k).2) (sq k).1 ∧ nq' (sq k).1 (sq k).2 ∉ U (sq k).2 ∧
      S.Chron (sq (k + 1)).1 (nq' (sq k).1 (sq k).2) := fun k =>
    ⟨(hnq _ _ (hgood k)).1, (hnq _ _ (hgood k)).2.1, (hnq _ _ (hgood k)).2.2.1⟩
  have hchain : ∀ j d, S.Chron (sq (j + d + 1)).1 (nq' (sq j).1 (sq j).2) := by
    intro j d
    induction d with
    | zero => exact (hR j).2.2
    | succ d ih =>
      have h1 : S.Chron (sq (j + d + 1 + 1)).1 (sq (j + d + 1)).1 :=
        (hR (j + d + 1)).2.2.trans (hR (j + d + 1)).1
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by ring]
      exact h1.trans ih
  obtain ⟨j, hj, k, hk, hjk, hijk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (F.card + 1)) (t := F) (f := fun k => (sq k).2)
    (by simp) (fun k _ => (hgood k).1)
  -- a causal curve from `q k` to `q j` leaving `U (i j)`
  have key : ∀ j k, j < k → (sq j).2 = (sq k).2 → False := by
    intro j k hjk hijk
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    obtain ⟨κ₁, a₁, b₁, hκ₁, hκ₁a, hκ₁b⟩ := hchain j d
    obtain ⟨κ₂, a₂, b₂, hκ₂, hκ₂a, hκ₂b⟩ := (hR j).1
    obtain ⟨c, hc, hca, hcb, heq1, -⟩ := hκ₁.causal.concat hκ₂.causal (hκ₁b.trans hκ₂a.symm)
    have hb : b₁ ∈ Icc a₁ (b₁ + (b₂ - a₂)) := ⟨hκ₁.lt.le, by linarith [hκ₂.lt]⟩
    have hVj := (hgood j).2.1
    have hVk := (hgood (j + d + 1)).2.1
    rw [← hijk] at hVk
    have := hVc (sq j).2 c a₁ (b₁ + (b₂ - a₂)) hc (by rw [hca, hκ₁a]; exact interior_subset hVk)
      (by rw [hcb, hκ₂b]; exact interior_subset hVj) b₁ hb
    rw [heq1 ⟨hκ₁.lt.le, le_rfl⟩, hκ₁b] at this
    exact (hR j).2.1 this
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h hijk
  · exact key k j h hijk.symm

/-- **`closure D⁺(E⁺(Z))` is not compact** (strong causality, `Z` non-empty). -/
theorem not_isCompact_closure_DPlusT (hsc : ∀ p, S.StronglyCausalAt p) (hZn : Z.Nonempty)
    (hZc : IsClosed Z) (hZa : S.IsAchronal Z) :
    ¬ IsCompact (closure (S.DPlusT (S.EFut Z))) := by
  classical
  intro hK
  set D := S.DPlusT (S.EFut Z)
  have hHc : IsCompact (S.HPlus (S.EFut Z)) :=
    hK.of_isClosed_subset (isClosed_closure.sdiff (S.isOpen_IPast D)) sdiff_subset
  have hH := HPlus_eq_empty_of_isCompact hsc hZc hZa hHc
  have hsub : closure D ⊆ ⋃ d : D, {u | S.Chron u d} := by
    intro x hx
    have hx' : x ∈ S.IPast D := by
      by_contra h
      have : x ∈ S.HPlus (S.EFut Z) := ⟨hx, h⟩
      rw [hH] at this; exact this
    obtain ⟨d, hd, hxd⟩ := hx'
    exact mem_iUnion.2 ⟨⟨d, hd⟩, hxd⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun d => S.isOpen_chronPast _) hsub
  have hg : ∀ x : X, ∃ d : D, x ∈ closure D → d ∈ t ∧ S.Chron x d := by
    intro x
    by_cases hx : x ∈ closure D
    · have := ht hx
      simp only [mem_iUnion] at this
      obtain ⟨d, hd, h⟩ := this
      exact ⟨d, fun _ => ⟨hd, h⟩⟩
    · obtain ⟨z, hz⟩ := hZn
      exact ⟨⟨z, subset_DPlusT _ (hZa.subset_EFut S hz)⟩, fun h => absurd h hx⟩
  choose g hg using hg
  obtain ⟨z, hz⟩ := hZn
  let x : ℕ → X := fun k => Nat.rec (motive := fun _ => X) z (fun _ y => (g y : X)) k
  have hxD : ∀ k, x k ∈ closure D := by
    intro k
    cases k with
    | zero => exact subset_closure (subset_DPlusT _ (hZa.subset_EFut S hz))
    | succ k => exact subset_closure (g (x k)).2
  have hstep : ∀ k, S.Chron (x k) (x (k + 1)) := fun k => (hg (x k) (hxD k)).2
  have hchain : ∀ k d, S.Chron (x k) (x (k + d + 1)) := by
    intro k d
    induction d with
    | zero => exact hstep k
    | succ d ih =>
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by ring]
      exact ih.trans (hstep (k + d + 1))
  obtain ⟨j, hj, k, hk, hjk, hijk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (t.card + 1)) (t := t) (f := fun k => g (x k))
    (by simp) (fun k _ => (hg (x k) (hxD k)).1)
  have key : ∀ j k, j < k → g (x j) = g (x k) → False := by
    intro j k hjk hijk
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have h1 : x (j + 1) = x (j + d + 1 + 1) := by
      show (g (x j) : X) = (g (x (j + d + 1)) : X); rw [hijk]
    have h2 : S.Chron (x (j + 1)) (x (j + 1 + d + 1)) := hchain (j + 1) d
    rw [show j + 1 + d + 1 = j + d + 1 + 1 by ring, ← h1] at h2
    exact (hsc _).not_chron_self h2
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h hijk
  · exact key k j h hijk.symm

/-- Points of `I⁺(Z) ∩ I⁻(DPlusT (E⁺(Z)))` leaving every compact set, each in the chronological
future of a point of `E⁺(Z)` (strong causality, `Z` non-empty). -/
theorem exists_escaping_seq (hsc : ∀ p, S.StronglyCausalAt p) (hZn : Z.Nonempty)
    (hZc : IsClosed Z) (hZa : S.IsAchronal Z) (hA : IsCompact (S.EFut Z)) :
    ∃ a y d : ℕ → X, (∀ n, a n ∈ S.EFut Z ∧ S.Chron (a n) (y n) ∧ S.Chron (y n) (d n) ∧
      d n ∈ S.DPlusT (S.EFut Z)) ∧ Tendsto y atTop (cocompact X) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  set A := S.EFut Z
  set D := S.DPlusT A
  set Ex := CompactExhaustion.choice X
  obtain ⟨m, hm⟩ := Ex.exists_superset_of_isCompact hA
  -- far points of `D`
  have hfar : ∀ n : ℕ, ∃ d ∈ D, d ∉ Ex (n + m) := by
    intro n
    by_contra h
    push Not at h
    exact not_isCompact_closure_DPlusT hsc hZn hZc hZa
      ((Ex.isCompact (n + m)).of_isClosed_subset isClosed_closure
        (closure_minimal h (Ex.isCompact (n + m)).isClosed))
  choose d hdD hdEx using hfar
  have hdA : ∀ n, d n ∉ A := fun n h => hdEx n (Ex.subset (by omega) (hm h))
  -- points just before `d n` on past-inextendible timelike curves
  have hy : ∀ n : ℕ, ∃ a y : X, a ∈ A ∧ S.Chron a y ∧ S.Chron y (d n) ∧ y ∉ Ex (n + m) := by
    intro n
    obtain ⟨c, hc, hc0⟩ := S.exists_pastInextTimelike (d n)
    obtain ⟨t, ht, htA⟩ := hdD n c hc hc0
    have ht0 : t < 0 := lt_of_le_of_ne ht fun h => hdA n (by rw [← hc0, ← h]; exact htA)
    obtain ⟨u, hu, huW⟩ := exists_near_left (hc.curve ht0).continuousOn ⟨ht0.le, le_rfl⟩ ht0
      ((Ex.isCompact (n + m)).isClosed.isOpen_compl.mem_nhds (by rw [hc0]; exact hdEx n))
    exact ⟨c t, c u, htA, hc.1.chron hu.1 hu.2.le, hc0 ▸ hc.1.chron hu.2 le_rfl, huW⟩
  choose a y haA hay hyd hyEx using hy
  refine ⟨a, y, d, fun n => ⟨haA n, hay n, hyd n, hdD n⟩, ?_⟩
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
  obtain ⟨N, hN⟩ := Ex.exists_superset_of_isCompact hQ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hQs fun hyQ => hyEx n (Ex.subset (by omega) (hN hyQ))

/-- **A future trapped set causally disconnects the space-time** (strong causality). -/
theorem causallyDisconnected_of_trapped (hsc : ∀ p, S.StronglyCausalAt p) (hZn : Z.Nonempty)
    (hZc : IsClosed Z) (hZa : S.IsAchronal Z) (hA : IsCompact (S.EFut Z)) :
    ∃ p q : ℕ → X, Tendsto p atTop (cocompact X) ∧ Tendsto q atTop (cocompact X) ∧
      (∀ n, S.Chron (p n) (q n)) ∧
      ∀ n (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p n → c b = q n →
        ∃ t ∈ Icc a b, c t ∈ S.EFut Z := by
  classical
  set A := S.EFut Z
  obtain ⟨a, y, d, hprop, hyesc⟩ := exists_escaping_seq hsc hZn hZc hZa hA
  have haA : ∀ n, a n ∈ A := fun n => (hprop n).1
  have hay : ∀ n, S.Chron (a n) (y n) := fun n => (hprop n).2.1
  have hyd : ∀ n, S.Chron (y n) (d n) := fun n => (hprop n).2.2.1
  have hdD : ∀ n, d n ∈ S.DPlusT A := fun n => (hprop n).2.2.2
  have hyI : ∀ n, y n ∈ S.IFut Z := fun n => by
    obtain ⟨z, hz, hza⟩ := (haA n).1
    exact ⟨z, hz, hza.trans_chron (hay n)⟩
  have hyDP : ∀ n, y n ∈ S.DPlus A := fun n =>
    mem_DPlus_of_chron hsc hZc (hyI n) (hdD n) (hyd n)
  -- finitely many past-inextendible timelike curves below `A`
  have hpre : ∀ x : X, ∃ x' : X, S.Chron x' x := fun x => by
    obtain ⟨x', -, h⟩ := S.exists_chron_near_past x univ univ_mem; exact ⟨x', h⟩
  choose pre hpre using hpre
  obtain ⟨G, hGA, hGcov⟩ := hA.elim_nhds_subcover (fun x => {u | S.Chron (pre x) u})
    (fun x _ => (S.isOpen_chronFuture _).mem_nhds (hpre x))
  have hray : ∀ x : X, ∃ lam : ℝ → X, S.IsPastInextTimelike lam ∧ lam 0 = pre x := fun x =>
    S.exists_pastInextTimelike (pre x)
  choose lam hlam hlam0 using hray
  have hsel : ∀ n, ∃ g ∈ G, S.Chron (pre g) (a n) := fun n => by
    have := hGcov (haA n)
    simp only [mem_iUnion] at this
    obtain ⟨g, hg, h⟩ := this
    exact ⟨g, hg, h⟩
  choose g hgG hga using hsel
  refine ⟨fun n => lam (g n) (-(n : ℝ)), y, ?_, ?_, fun n => ?_, fun n c a' b' hc hca hcb => ?_⟩
  · -- escaping past points
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
    have hall : ∀ᶠ n : ℕ in atTop, ∀ x ∈ G, lam x (-(n : ℝ)) ∉ Q := by
      rw [eventually_all_finset]
      intro x _
      exact (hlam x).causal.tendsto_cocompact hsc (hQ.compl_mem_cocompact)
    filter_upwards [hall] with n hn
    exact hQs (hn (g n) (hgG n))
  · exact hyesc
  · have h1 : S.Caus (lam (g n) (-(n : ℝ))) (pre (g n)) := by
      rw [← hlam0]; exact (hlam (g n)).causal.1.caus (by simp) le_rfl
    exact h1.trans_chron ((hga n).trans (hay n))
  · -- every causal curve from `p n` to `q n` meets `A`
    have hab := hc.lt
    set lam' : ℝ → X := fun t => lam (g n) (t + -(n : ℝ))
    have hlam' : S.IsPastInextCausal lam' :=
      ⟨(hlam (g n)).causal.1.shift (S.coneScale_cCone) (by simp), (hlam (g n)).2.shift _⟩
    obtain ⟨t, ht, htA⟩ := hyDP n (appendRay c a' b' lam')
      ⟨PastRay.append (S.coneScale_cCone) hc hlam'.1 (by rw [hca]; simp [lam']),
        hlam'.2.append c a' b'⟩ (by rw [appendRay_zero hab, hcb])
    rcases le_or_gt t (a' - b') with h | h
    · rw [appendRay_of_le h] at htA
      exfalso
      have h1 : S.Caus (lam' (t - (a' - b'))) (lam' 0) := hlam'.1.caus (by linarith) le_rfl
      have h2 : S.Caus (lam' 0) (pre (g n)) := by
        simp only [lam', zero_add]; rw [← hlam0]; exact (hlam (g n)).causal.1.caus (by simp) le_rfl
      exact isAchronal_EFut Z _ htA _ (haA n) ((h1.trans h2).trans_chron (hga n))
    · rw [appendRay_of_lt h] at htA
      exact ⟨t + b', ⟨by linarith, by linarith⟩, htA⟩

end Trapped

end LorentzSpacetime

end SingularityLab.Geometry
