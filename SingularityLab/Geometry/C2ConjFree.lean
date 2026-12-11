import SingularityLab.Geometry.C2ConjIndex

/-!
# SG-24 §5: proper-time second variation of one radial piece **without** zero endpoints, and the
two-piece splice

The SG-23 `ProperTimeProps` (and hence `TimelikeSecondVariation`) carries the clause "both
endpoints of this one piece are `0`", which a broken field violates at its interior junction.  The
SG-23 argument itself only uses `V a = V b = 0` for the endpoint clauses: `L₁(0) = 0` comes from
orthogonality on the closed segment (`gPU_zero_eq_zero`: interior derivative + continuity) and
`L₁'(0) = −I(V)` from the actual `s`-direction integral derivative.  `properTimeFreeProps` is that
argument with the endpoint clauses removed (each piece's endpoints may move with `s`).

The splice takes one common `δ` for two adjacent pieces; the outer endpoints are strictly fixed for
every finite `s` by zero-velocity uniqueness, and the junction points coincide for every finite `s`
because the two radial geodesics have literally the same initial point and velocity there.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

/-- **§5 `ProperTimeFreeProps`** on a common box: the SG-23 proper-time argument with the
endpoint clauses removed (no `V a = 0`, `V b = 0` hypothesis is consumed). -/
theorem properTimeFreeProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t))
    (horth : ∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) :
    SG24Spec.ProperTimeFreeProps S γ V a b η := by
  obtain ⟨δ₀, hδ₀, hδ₀η, hgood⟩ :=
    S.future_tube hγ hV hη hLR hbox hLa hbR hab hunit hfut
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  set δ' : ℝ := 3 * δ₀ / 4 with hδ'_def
  have hK : Icc (-δ') δ' ×ˢ Icc a b ⊆ Ioo (-η) η ×ˢ Ioo L R := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hab_sub hp.2⟩
  have hneg : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, S.energyDensity γ V p.1 p.2 < 0 := fun p hp =>
    (hgood p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2 hp.2).1
  have hpos : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, 0 < 2 * √(-(S.energyDensity γ V p.1 p.2)) :=
    fun p hp => mul_pos two_pos (Real.sqrt_pos.2 (neg_pos.2 (hneg p hp)))
  have hcE := hE.2.2.1.mono hK
  have hcP := hE.2.2.2.1.mono hK
  have hcS := hE.2.2.2.2.1.mono hK
  have hcsq : ContinuousOn (fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := hcE.neg.sqrt
  have hcden : ContinuousOn (fun p : ℝ × ℝ => 2 * √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := continuousOn_const.mul hcsq
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
      (2 * √(-(S.energyDensity γ V p.1 p.2)))) (Icc (-δ') δ' ×ˢ Icc a b) :=
    hcP.neg.div hcden fun p hp => (hpos p hp).ne'
  have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
      ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
        (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
          (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) (Icc (-δ') δ' ×ˢ Icc a b) :=
    ((hcS.neg.mul hcden).sub (hcP.neg.mul (continuousOn_const.mul hc1))).div (hcden.pow 2)
      fun p hp => pow_ne_zero 2 (hpos p hp).ne'
  have hsη : ∀ s ∈ Ioo (-δ') δ', s ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => √(-(S.energyDensity γ V σ t)))
        ((-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t)))) s :=
    fun s hs t ht => (S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)).1.neg.sqrt
      (neg_ne_zero.2 (hneg (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne)
  have hq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => (-(2 * SG23Spec.gPU S γ V σ t)) / (2 * √(-(S.energyDensity γ V σ t))))
        (((-(2 * SG23Spec.gSecond S γ V s t)) * (2 * √(-(S.energyDensity γ V s t))) -
          (-(2 * SG23Spec.gPU S γ V s t)) * (2 * ((-(2 * SG23Spec.gPU S γ V s t)) /
            (2 * √(-(S.energyDensity γ V s t)))))) /
          (2 * √(-(S.energyDensity γ V s t))) ^ 2) s := fun s hs t ht => by
    have hd := S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)
    exact ((hd.2.const_mul 2).neg).div ((hsq s hs t ht).const_mul 2)
      (hpos (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne'
  set L₁ : ℝ → ℝ := fun s => ∫ t in a..b,
    (-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t))) with hL₁_def
  have hLd : ∀ s ∈ Ioo (-δ') δ', HasDerivAt
      (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b) (L₁ s) s := fun s hs =>
    Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (f₁ := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2)))) hab.le hcsq hc1 hsq hs
  have h0vals : ∀ t ∈ Icc a b, √(-(S.energyDensity γ V 0 t)) = 1 ∧
      SG23Spec.gPU S γ V 0 t = 0 ∧ SG23Spec.gSecond S γ V 0 t = S.indexDensity γ V t := by
    intro t ht
    have hz := S.energy_zero hγ hV hη hLR hbox (hab_sub ht)
    refine ⟨?_, S.gPU_zero_eq_zero hγ hV hη hLR hbox hLa hbR hab horth t ht, hz.2.2⟩
    rw [hz.1, hunit t ht, neg_neg, Real.sqrt_one]
  have hL₁0 : L₁ 0 = 0 := by
    simp only [hL₁_def]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      have h := h0vals t (by rwa [huIcc] at ht)
      simp only
      rw [h.2.1]; simp]
    simp
  have hL₁d : HasDerivAt L₁ (-S.indexForm γ V a b) 0 := by
    have h := Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))))
      (f₁ := fun p : ℝ × ℝ =>
        ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
          (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
            (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
          (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) hab.le hc1 hc2 hq
      (s₀ := 0) ⟨by linarith, by linarith⟩
    have hval : (∫ t in a..b,
        ((-(2 * SG23Spec.gSecond S γ V 0 t)) * (2 * √(-(S.energyDensity γ V 0 t))) -
          (-(2 * SG23Spec.gPU S γ V 0 t)) * (2 * ((-(2 * SG23Spec.gPU S γ V 0 t)) /
            (2 * √(-(S.energyDensity γ V 0 t)))))) /
          (2 * √(-(S.energyDensity γ V 0 t))) ^ 2) = -S.indexForm γ V a b := by
      show _ = -(∫ t in a..b, S.indexDensity γ V t)
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h := h0vals t (by rwa [huIcc] at ht)
      show _ = -(S.indexDensity γ V t)
      rw [h.1, h.2.1, h.2.2]
      ring
    rw [hval] at h

    exact h
  have hδ : 0 < δ₀ / 2 := by positivity
  refine ⟨δ₀ / 2, hδ, by linarith, fun s hs => ?_, ?_, L₁,
    fun s hs => hLd s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hL₁0, hL₁d⟩
  · have hsI : s ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsη' : s ∈ Ioo (-η) η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    intro t ht
    obtain ⟨h1, h2⟩ := hF.2.2.2.1 s hsη' t (hab_sub ht)
    exact ⟨h1, h2, (hgood s hsI t ht).1, (hgood s hsI t ht).2⟩
  · show (∫ t in a..b, √(-(S.gA (S.radialSlice γ V 0) (vel (S.radialSlice γ V 0))
      (vel (S.radialSlice γ V 0)) t))) = b - a
    rw [radialSlice_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
      simp only
      rw [hunit t (by rwa [huIcc] at ht), neg_neg, Real.sqrt_one]]
    simp

end LorentzSpacetimeC2

/-- **SG-24 §5 single-piece target** (no zero endpoints). -/
theorem timelikeFreeVariation : SG24Spec.TimelikeFreeVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV hunit hfut horth
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  exact ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox,
    S.energyProps hγ hV hη hLR hbox hLa hbR hab,
    S.properTimeFreeProps hγ hV hη hLR hbox hLa hbR hab hunit hfut horth⟩

/-- **SG-24 §5 two-piece splice target.** -/
theorem timelikeSplice : SG24Spec.TimelikeSplice (E := E) (X := X) := by
  intro S γ I V₁ V₂ a m b hγ ham hmb habI hV₁ hV₂ hunit hfut horth₁ horth₂ hV₁a hm hV₂b
  have hsub₁ : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hmb.le
  have hsub₂ : Icc m b ⊆ Icc a b := Icc_subset_Icc_left ham.le
  have hpts : ∀ s : ℝ, S.radialVar γ V₁ s a = γ a ∧ S.radialVar γ V₁ s m = S.radialVar γ V₂ s m ∧
      S.radialVar γ V₂ s b = γ b := fun s =>
    ⟨(S.radialVar_of_zero hV₁a s).1, by simp only [LorentzSpacetimeC2.radialVar, hm],
      (S.radialVar_of_zero hV₂b s).1⟩
  obtain ⟨η₁, -, -, -, -, -, -, -, -, -, δ₁, hδ₁, -, hT₁, hL0₁, L₁, hLd₁, hL₁0, hL₁d⟩ :=
    timelikeFreeVariation S γ I V₁ a m hγ ham (hsub₁.trans habI) hV₁
      (fun t ht => hunit t (hsub₁ ht)) (fun t ht => hfut t (hsub₁ ht)) horth₁
  obtain ⟨η₂, -, -, -, -, -, -, -, -, -, δ₂, hδ₂, -, hT₂, hL0₂, L₂, hLd₂, hL₂0, hL₂d⟩ :=
    timelikeFreeVariation S γ I V₂ m b hγ hmb (hsub₂.trans habI) hV₂
      (fun t ht => hunit t (hsub₂ ht)) (fun t ht => hfut t (hsub₂ ht)) horth₂
  set δ := min δ₁ δ₂ with hδ_def
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hIcc₁ : ∀ s ∈ Icc (-δ) δ, s ∈ Icc (-δ₁) δ₁ := fun s hs =>
    ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith [hs.2, min_le_left δ₁ δ₂]⟩
  have hIcc₂ : ∀ s ∈ Icc (-δ) δ, s ∈ Icc (-δ₂) δ₂ := fun s hs =>
    ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩
  have hd : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V₁ σ) a m +
      S.properTimeC2 (S.radialSlice γ V₂ σ) m b) (L₁ s + L₂ s) s := fun s hs =>
    (hLd₁ s ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith [hs.2, min_le_left δ₁ δ₂]⟩).fun_add
      (hLd₂ s ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩)
  have h0 : (fun s => L₁ s + L₂ s) 0 = 0 := by simp [hL₁0, hL₂0]
  have hdd : HasDerivAt (fun s => L₁ s + L₂ s)
      (-(S.indexForm γ V₁ a m + S.indexForm γ V₂ m b)) 0 :=
    (hL₁d.fun_add hL₂d).congr_deriv (by ring)
  have hval : S.properTimeC2 (S.radialSlice γ V₁ 0) a m +
      S.properTimeC2 (S.radialSlice γ V₂ 0) m b = b - a := by
    rw [hL0₁, hL0₂]; ring
  refine ⟨hpts, δ, ⟨hδ, fun s hs => ⟨hT₁ s (hIcc₁ s hs), hT₂ s (hIcc₂ s hs)⟩, hval,
    fun s => L₁ s + L₂ s, hd, h0, hdd⟩, fun hneg => ?_⟩
  obtain ⟨ε, hε, hlt⟩ := Analysis.lt_of_deriv2_pos hδ hd h0 (neg_pos.2 hneg) hdd
  refine ⟨min ε δ, lt_min hε hδ, fun s hs0 hsε => ?_⟩
  have hsδ : s ∈ Icc (-δ) δ := by
    have h := lt_of_lt_of_le hsε (min_le_right ε δ)
    rw [abs_lt] at h
    exact ⟨h.1.le, h.2.le⟩
  refine ⟨hT₁ s (hIcc₁ s hsδ), hT₂ s (hIcc₂ s hsδ), ?_⟩
  have h := hlt s hs0 (lt_of_lt_of_le hsε (min_le_left ε δ))
  rw [hval] at h
  exact h

end SingularityLab.Geometry
