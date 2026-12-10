import SingularityLab.Scalar.BudgetFocusing

/-!
# SG-02 D2: interval-local budget focusing (route 1 of the SG-02 contract)

The frozen SG-01 theorem `budget_focusing` assumes `W ∈ C²(ℝ)`.  A geometric volume amplitude
`W = (det A / det A(t₀))^{1/d}` is in general **not** `C²` across a focal point, so it cannot be fed
to that theorem.  This new module proves the comparison argument using only data on the closed
interval `[t₀, t₁]`:

* one-sided/within derivatives `HasDerivWithinAt W (W' t) (Icc t₀ t₁) t`,
  `HasDerivWithinAt W' (W'' t) (Icc t₀ t₁) t` for `t ∈ [t₀, t₁]`, `W''` continuous on `[t₀, t₁]`;
* `W > 0` on `[t₀, t₁]` (the hypothesis to be refuted).

`budget_no_positive` derives `False`; this is used by contradiction ("assume no focal point on
`[t₀,t₁]`"), so all regularity is only required *before* a focal point.  `budget_focusing_local`
is the zero-existence corollary.  The SG-01 modules are imported unchanged; only
`integral_le_budget` (a statement about `a` on a closed interval) is reused.
-/

namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section LocalBudget

variable {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ}

/-- FTC on a subinterval from within-derivatives on `[t₀,t₁]`. -/
theorem ftc_within {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f (f' t) (Icc t₀ t₁) t)
    (hf'c : ContinuousOn f' (Icc t₀ t₁)) {u v : ℝ} (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ t₁) :
    ∫ s in u..v, f' s = f v - f u := by
  have hsub : Icc u v ⊆ Icc t₀ t₁ := Icc_subset_Icc hu hv
  have hfc : ContinuousOn f (Icc u v) := fun t ht =>
    ((hf t (hsub ht)).continuousWithinAt).mono hsub
  refine integral_eq_sub_of_hasDeriv_right_of_le huv hfc (fun t ht => ?_)
    ((hf'c.mono hsub).intervalIntegrable_of_Icc huv)
  have ht' : t ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
  exact ((hf t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt

/-- `W` is antitone on `[t₀, τ] ⊆ [t₀,t₁]` if `W' ≤ 0` on the open interval `(t₀, τ)`. -/
theorem antitoneOn_of_within {τ : ℝ} (hτ : τ ≤ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hneg : ∀ t ∈ Ioo t₀ τ, W' t ≤ 0) : AntitoneOn W (Icc t₀ τ) := by
  have hsub : Icc t₀ τ ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl hτ
  have hint : ∀ t ∈ Ioo t₀ τ, HasDerivAt W (W' t) t := fun t ht =>
    (hW t ⟨ht.1.le, ht.2.le.trans hτ⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hτ))
  refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ)
    (fun t ht => ((hW t (hsub ht)).continuousWithinAt).mono hsub) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hint t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hint t ht).deriv]
    exact hneg t ht

/-- **Interval-local budget comparison.**  Under the budget conditions, `W` cannot stay positive on
the whole closed interval `[t₀,t₁]`. -/
theorem budget_no_positive
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hW' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Icc t₀ t₁) t)
    (hW''c : ContinuousOn W'' (Icc t₀ t₁))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hW0 : W t₀ = 1) (hW'0 : W' t₀ = -κ)
    (hcmp : ∀ t ∈ Icc t₀ t₁, W'' t ≤ a t * W t)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀))
    (hpos : ∀ t ∈ Icc t₀ t₁, 0 < W t) : False := by
  set A := ∫ t in t₀..t₁, a t with hA
  have hT : t₀ < t₁ := by
    by_contra h
    push Not at h
    have : (κ - A) * (t₁ - t₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hW'c : ContinuousOn W' (Icc t₀ t₁) := fun t ht => (hW' t ht).continuousWithinAt
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hT.le⟩
  -- partial budgets (translate SG-01's `integral_le_budget` to `[t₀,t₁]`)
  have hpart : ∀ t ∈ Icc t₀ t₁, ∫ s in t₀..t, a s ≤ A := by
    intro t ht
    have h1 : IntervalIntegrable a volume t₀ t :=
      (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have h2 : IntervalIntegrable a volume t t₁ :=
      (ha_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have h3 : 0 ≤ ∫ s in t..t₁, a s :=
      intervalIntegral.integral_nonneg ht.2 fun u hu => ha_nonneg u ⟨ht.1.trans hu.1, hu.2⟩
    rw [hA, ← integral_add_adjacent_intervals h1 h2]
    linarith
  have hA0 : 0 ≤ A := by
    have := hpart t₀ ht₀
    simpa using this
  -- derivative bound on any `[t₀,τ]` where `W ≤ 1`
  have hbound : ∀ τ ∈ Icc t₀ t₁, (∀ s ∈ Icc t₀ τ, W s ≤ 1) → W' τ ≤ -κ + A := by
    intro τ hτ hle
    have hftc := ftc_within hW' hW''c le_rfl hτ.1 hτ.2
    have hmono : ∫ s in t₀..τ, W'' s ≤ ∫ s in t₀..τ, a s := by
      refine integral_mono_on hτ.1
        ((hW''c.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1)
        ((ha_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1)
        fun s hs => ?_
      have hsT : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans hτ.2⟩
      calc W'' s ≤ a s * W s := hcmp s hsT
        _ ≤ a s * 1 := mul_le_mul_of_nonneg_left (hle s hs) (ha_nonneg s hsT)
        _ = a s := mul_one _
    have := hpart τ hτ
    linarith
  -- bootstrap: `W' < 0` on `[t₀,t₁]`
  have hneg : ∀ t ∈ Icc t₀ t₁, W' t < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hWt⟩ := hcon
    set S : Set ℝ := Icc t₀ t₁ ∩ W' ⁻¹' Ici 0
    have hSc : IsClosed S := hW'c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨t, ht, hWt⟩
    have hSb : BddBelow S := ⟨t₀, fun s hs => hs.1.1⟩
    set τ := sInf S
    have hτS : τ ∈ S := hSc.csInf_mem hSne hSb
    have hbefore : ∀ s ∈ Ico t₀ τ, W' s < 0 := by
      intro s hs
      by_contra h
      push Not at h
      have : τ ≤ s := csInf_le hSb ⟨⟨hs.1, hs.2.le.trans hτS.1.2⟩, h⟩
      linarith [hs.2]
    have hanti := antitoneOn_of_within hτS.1.2 hW fun s hs => (hbefore s ⟨hs.1.le, hs.2⟩).le
    have hle : ∀ s ∈ Icc t₀ τ, W s ≤ 1 := fun s hs => by
      rw [← hW0]; exact hanti ⟨le_rfl, hτS.1.1⟩ hs hs.1
    have := hbound τ hτS.1 hle
    have hτ0 : 0 ≤ W' τ := hτS.2
    linarith
  -- `W` decreasing, hence `≤ 1`, on `[t₀,t₁]`
  have hanti := antitoneOn_of_within le_rfl hW fun s hs => (hneg s (Ioo_subset_Icc_self hs)).le
  have hle1 : ∀ s ∈ Icc t₀ t₁, W s ≤ 1 := fun s hs => by
    rw [← hW0]; exact hanti ht₀ hs hs.1
  have hd : ∀ s ∈ Icc t₀ t₁, W' s ≤ -(κ - A) := fun s hs => by
    have := hbound s hs fun r hr => hle1 r ⟨hr.1, hr.2.trans hs.2⟩
    linarith
  have hftc := ftc_within hW hW'c le_rfl hT.le le_rfl
  have hmono : ∫ s in t₀..t₁, W' s ≤ ∫ _ in t₀..t₁, -(κ - A) :=
    integral_mono_on hT.le (hW'c.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const hd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hWT := hpos t₁ ⟨hT.le, le_rfl⟩
  nlinarith

/-- **Interval-local budget focusing**: `W` vanishes somewhere in `(t₀, t₁]`. -/
theorem budget_focusing_local
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hW' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Icc t₀ t₁) t)
    (hW''c : ContinuousOn W'' (Icc t₀ t₁))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hW0 : W t₀ = 1) (hW'0 : W' t₀ = -κ)
    (hcmp : ∀ t ∈ Icc t₀ t₁, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, W t = 0 := by
  by_contra hno
  push Not at hno
  have hT : t₀ ≤ t₁ := by
    by_contra h
    push Not at h
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hWc : ContinuousOn W (Icc t₀ t₁) := fun t ht => (hW t ht).continuousWithinAt
  have hpos : ∀ t ∈ Icc t₀ t₁, 0 < W t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨c, hc, hWc0⟩ : (0 : ℝ) ∈ W '' Icc t₀ t :=
      intermediate_value_Icc' ht.1 (hWc.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hle, by rw [hW0]; norm_num⟩
    have hc0 : c ≠ t₀ := by
      rintro rfl
      rw [hW0] at hWc0
      norm_num at hWc0
    exact hno c ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0), hc.2.trans ht.2⟩ hWc0
  exact budget_no_positive hW hW' hW''c ha_cont ha_nonneg hW0 hW'0
    (fun t ht => hcmp t ht (hpos t ht)) hbudget hlen hpos

end LocalBudget

end SingularityLab.Scalar
