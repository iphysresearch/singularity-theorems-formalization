import SingularityLab.Geometry.SG28Corner
import SingularityLab.Geometry.SG28Splice

/-!
# SG-28 M2c: the strict corner comparison for two actual pieces (contract §4, §5)

From the frozen SG-27 comparison data at one chart:

* `properTime_chartSpeed`: the actual proper time of a `C¹` piece equals the chart integral of
  `√(-g(η′,η′))`.
* `corner_saturation`: if the spliced two-piece curve attains the radial bound `rho_x(y)`, then the
  two actual velocities at the common join are positively proportional (`eq_end_parallel` on the
  left piece, `eq_start_parallel` on the right piece; the join is the same `X` point, so both give
  positive multiples of the same radial direction).
* `cornerStrictProps`: the §4 block — splice length is the sum of the piece lengths and is
  strictly smaller than `rho_x(y)` for non-proportional join velocities, `RelT(x,y)` holds, and the
  same actual radial curve is a strictly longer future timelike competitor of actual length
  `rho_x(y)`.
* `cornerEqualityProps`: the §4 necessary equality condition (attainment ⇒ positive
  proportionality), stated without any non-proportionality hypothesis.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E} {p : X} {ro ri : ℝ}


/-- The actual proper time of a `C¹` piece is the chart integral of `√(-g(η′,η′))`. -/
theorem properTime_chartSpeed {σ : ℝ → X} {a b : ℝ} (hc : S.CCPiece σ a b)
    (hae : e ∈ atlas E X) (hsrc : ∀ t ∈ Icc a b, σ t ∈ e.source) :
    S.properTimeC2 σ a b = ∫ t in a..b, S.chartSpeedC2 e he (fun s => e (σ s)) t := by
  unfold properTimeC2
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hc.1.le] at ht
  obtain ⟨hcont, hcd, hv0, hgA, hF⟩ := hc.2 t ht
  have hcone := piece_chart_cone (e := e) hae (hsrc t ht) hcont hcd hv0 hgA hF
  simp only [chartSpeedC2]
  rw [hcone.2.2]

/-- **Saturation**: attainment of the radial bound by a spliced two-piece curve forces the two
actual join velocities to be positively proportional. -/
theorem corner_saturation (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    (hPWC : PWCausalCompareProps S e he x₀ r Φ)
    {σ₀ σ₁ : ℝ → X} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hσ₀ : S.CCPiece σ₀ a m) (hσ₁ : S.CCPiece σ₁ m b) (hjoin : σ₀ m = σ₁ m)
    (hR₀ : ∀ t ∈ Icc a m, σ₀ t ∈ chartBallSet e x₀ r)
    (hR₁ : ∀ t ∈ Icc m b, σ₁ t ∈ chartBallSet e x₀ r)
    (hxz : σ₀ a ≠ σ₀ m)
    (heq : S.properTimeC2 (splice σ₀ σ₁ m) a b = S.logRho e he Φ (σ₀ a) (σ₁ b)) :
    ∃ c : ℝ, 0 < c ∧ vel (E := E) σ₁ m = c • vel (E := E) σ₀ m := by
  obtain ⟨-, -, hPWsplice, hend0, hend1, htimeS⟩ :=
    spliceProps S σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin
  have hxR : σ₀ a ∈ chartBallSet e x₀ r := hR₀ a ⟨le_rfl, ham.le⟩
  have hlog_x : S.coneC0 e he (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a))) := by
    rw [show Φ (e (σ₀ a)) (e (σ₀ a)) = 0 from log_self hL hxR.2]
    exact coneC0_zero _
  have hRsplice : ∀ t ∈ Icc a b, splice σ₀ σ₁ m t ∈ chartBallSet e x₀ r := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [splice_of_le htm]; exact hR₀ t ⟨ht.1, htm⟩
    · rw [splice_of_gt (not_le.1 htm)]; exact hR₁ t ⟨(not_le.1 htm).le, ht.2⟩
  have hlog_x' : S.logRel0 e he Φ (σ₀ a) (splice σ₀ σ₁ m a) := by
    rw [hend0]; exact hlog_x
  have hrel0S : ∀ t ∈ Icc a b, S.logRel0 e he Φ (σ₀ a) (splice σ₀ σ₁ m t) :=
    (hPWC (σ₀ a) hxR (splice σ₀ σ₁ m) a b hPWsplice hRsplice hlog_x').1

  have hlen0 : S.properTimeC2 σ₀ a m ≤ S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    have hpw0 : S.IsPWFutureCausalC2 σ₀ a m := PWC2.piece σ₀ hσ₀ (fun _ _ => rfl)
    have := (hPWC (σ₀ a) hxR σ₀ a m hpw0 (fun t ht => hR₀ t ht) hlog_x).2.2.1
    rwa [logRho_self hL hxR, sub_zero] at this

  have hrel0z : S.logRel0 e he Φ (σ₀ a) (σ₁ m) := by
    have h := hrel0S m ⟨ham.le, hmb.le⟩
    rw [splice_of_le le_rfl, hjoin] at h
    exact h
  have hlen1 : S.properTimeC2 σ₁ m b ≤
      S.logRho e he Φ (σ₀ a) (σ₁ b) - S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    have hpw1 : S.IsPWFutureCausalC2 σ₁ m b := PWC2.piece σ₁ hσ₁ (fun _ _ => rfl)
    have := (hPWC (σ₀ a) hxR σ₁ m b hpw1 (fun t ht => hR₁ t ht) hrel0z).2.2.1
    rw [← hjoin] at this
    exact this

  have hL0 : S.properTimeC2 σ₀ a m = S.logRho e he Φ (σ₀ a) (σ₀ m) := by
    linarith [heq, htimeS, hlen0, hlen1]
  have hL1 : S.properTimeC2 σ₁ m b =
      S.logRho e he Φ (σ₀ a) (σ₁ b) - S.logRho e he Φ (σ₀ a) (σ₀ m) := by

    linarith [heq, htimeS, hlen0, hlen1]
  have hsrc0 : ∀ t ∈ Icc a m, σ₀ t ∈ e.source := fun t ht => (hR₀ t ht).1
  have hsrc1 : ∀ t ∈ Icc m b, σ₁ t ∈ e.source := fun t ht => (hR₁ t ht).1
  have hQx : Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a)))
      (Φ (e (σ₀ a)) (e (σ₀ a))))) = 0 := by
    have h := logRho_self (S := S) (e := e) (he := he) (Φ := Φ) hL hxR
    simpa [logRho, logQ, logVec] using h

  have heq0' : ∫ t in a..m, S.chartSpeedC2 e he (fun s => e (σ₀ s)) t =
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ m)))
        (Φ (e (σ₀ a)) (e (σ₀ m))))) -
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a)))
        (Φ (e (σ₀ a)) (e (σ₀ a))))) := by
    rw [← properTime_chartSpeed hσ₀ he hsrc0, hL0]
    simp only [logRho, logQ, logVec]
    rw [hQx, sub_zero]
  have hη0 : ∀ t ∈ Icc a m, ContDiffAt ℝ 1 (fun s => e (σ₀ s)) t := fun t ht =>
    contDiffAt_chart_of_pref (hσ₀.2 t ht).1 (hσ₀.2 t ht).2.1 he (hR₀ t ht).1
  have hcone0 : ∀ t ∈ Icc a m, S.coneC0 e he (e (σ₀ t)) (deriv (fun s => e (σ₀ s)) t) :=
    fun t ht =>
      (piece_chart_cone (e := e) he (hR₀ t ht).1 (hσ₀.2 t ht).1 (hσ₀.2 t ht).2.1
        (hσ₀.2 t ht).2.2.1 (hσ₀.2 t ht).2.2.2.1 (hσ₀.2 t ht).2.2.2.2).1.2
  have hwb0 : Φ (e (σ₀ a)) (e (σ₀ m)) ≠ 0 := by
    intro h0
    have h1 := log_exp hL hxR.2 (hR₀ m ⟨ham.le, le_rfl⟩).2
    rw [show Φ (e (σ₀ a)) (e (σ₀ m)) = 0 from h0,
      expRead_zero hZ (ball_r_sub hL hxR.2)] at h1
    exact hxz (e.injOn hxR.1 (hR₀ m ⟨ham.le, le_rfl⟩).1 h1)
  have hcd0 : CurveDiffAt (E := E) σ₀ m :=
    ⟨(hσ₀.2 m ⟨ham.le, le_rfl⟩).1, (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.1.differentiableAt (by norm_num)⟩
  have hv0m : deriv (fun s => e (σ₀ s)) m ≠ 0 := by
    have hrep := deriv_chart hcd0 he (hR₀ m ⟨ham.le, le_rfl⟩).1
    rw [hrep]
    exact fun h0 => (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.2.1
      (trD_injective (chart_mem_atlas E (σ₀ m)) he (mem_chart_source E (σ₀ m))
        (hR₀ m ⟨ham.le, le_rfl⟩).1 (h0.trans (map_zero _).symm))
  obtain ⟨c₀, hc₀, heq₀⟩ := eq_end_parallel hD hκ hZ hL hR hG hT₀ hxR.2 ham hη0
    (fun t ht => (hR₀ t ht).2) hcone0 hlog_x heq0' hwb0 hv0m
  have hQy : ∫ t in m..b, S.chartSpeedC2 e he (fun s => e (σ₁ s)) t =
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ b)))
        (Φ (e (σ₀ a)) (e (σ₁ b))))) -
      Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ m)))
        (Φ (e (σ₀ a)) (e (σ₁ m))))) := by
    rw [← properTime_chartSpeed hσ₁ he hsrc1, hL1]
    simp only [logRho, logQ, logVec]
    rw [← hjoin]
  have hη1 : ∀ t ∈ Icc m b, ContDiffAt ℝ 1 (fun s => e (σ₁ s)) t := fun t ht =>

    contDiffAt_chart_of_pref (hσ₁.2 t ht).1 (hσ₁.2 t ht).2.1 he (hR₁ t ht).1
  have hcone1 : ∀ t ∈ Icc m b, S.coneC0 e he (e (σ₁ t)) (deriv (fun s => e (σ₁ s)) t) :=
    fun t ht =>
      (piece_chart_cone (e := e) he (hR₁ t ht).1 (hσ₁.2 t ht).1 (hσ₁.2 t ht).2.1
        (hσ₁.2 t ht).2.2.1 (hσ₁.2 t ht).2.2.2.1 (hσ₁.2 t ht).2.2.2.2).1.2
  have hwa1 : Φ (e (σ₀ a)) (e (σ₁ m)) ≠ 0 := by
    have h := hwb0
    rwa [hjoin] at h
  have hmb' : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
  have hcd1 : CurveDiffAt (E := E) σ₁ m :=
    ⟨(hσ₁.2 m hmb').1, (hσ₁.2 m hmb').2.1.differentiableAt (by norm_num)⟩
  have hv1m : deriv (fun s => e (σ₁ s)) m ≠ 0 := by

    have hrep := deriv_chart hcd1 he (hR₁ m hmb').1
    rw [hrep]
    exact fun h0 => (hσ₁.2 m hmb').2.2.1
      (trD_injective (chart_mem_atlas E (σ₁ m)) he (mem_chart_source E (σ₁ m))
        (hR₁ m hmb').1 (h0.trans (map_zero _).symm))

  obtain ⟨c₁, hc₁, heq₁⟩ := eq_start_parallel hD hκ hZ hL hR hG hT₀ hxR.2 hmb hη1
    (fun t ht => (hR₁ t ht).2) hcone1 hrel0z hQy hwa1 hv1m
  have hP'P : fderiv ℝ (S.expRead e (e (σ₀ a))) (Φ (e (σ₀ a)) (e (σ₁ m)))
        (Φ (e (σ₀ a)) (e (σ₁ m))) =
      fderiv ℝ (S.expRead e (e (σ₀ a))) (Φ (e (σ₀ a)) (e (σ₀ m)))
        (Φ (e (σ₀ a)) (e (σ₀ m))) := by
    rw [hjoin]

  have hvec : deriv (fun t => e (σ₁ t)) m = (c₁ / c₀) • deriv (fun t => e (σ₀ t)) m := by
    rw [heq₁, heq₀, hP'P, smul_smul, div_mul_cancel₀ c₁ hc₀.ne']


  have hk : 0 < c₁ / c₀ := div_pos hc₁ hc₀
  have hvel : vel (E := E) σ₁ m = (c₁ / c₀) • vel (E := E) σ₀ m := by
    have hrep1 : deriv (fun t => e (σ₁ t)) m =
        trD (chartAt E (σ₁ m)) e (σ₁ m) (vel (E := E) σ₁ m) :=
      deriv_chart (γ := σ₁) (t := m) hcd1 he (hR₁ m hmb').1

    have hrep0 : deriv (fun t => e (σ₀ t)) m =
        trD (chartAt E (σ₀ m)) e (σ₀ m) (vel (E := E) σ₀ m) :=
      deriv_chart (γ := σ₀) (t := m) hcd0 he (hR₀ m ⟨ham.le, le_rfl⟩).1
    rw [hrep1, hrep0] at hvec
    rw [← hjoin, ← map_smul] at hvec


    exact trD_injective (chart_mem_atlas E (σ₀ m)) he (mem_chart_source E (σ₀ m))
      (hR₀ m ⟨ham.le, le_rfl⟩).1 hvec
  exact ⟨c₁ / c₀, hk, hvel⟩

/-- §4 block `CornerStrictProps` from the frozen SG-27 comparison data. -/
theorem cornerStrictProps (hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : PWCausalCompareProps S e he (e p) ro Φ)
    (hRM : RadialMaxProps S e he (e p) ro ri Φ) : CornerStrictProps S e he (e p) ro ri Φ := by
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, hT₀, -⟩ := hdata
  intro σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hR₀ hR₁ hxU hyU hxz hzy hnot
  have hxR : σ₀ a ∈ chartBallSet e (e p) ro := hUR hxU
  have hyR : σ₁ b ∈ chartBallSet e (e p) ro := hUR hyU
  obtain ⟨-, -, hPWsplice, hend0, hend1, htimeS⟩ :=
    spliceProps S σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin
  have hlogx : S.logRel0 e he Φ (σ₀ a) (σ₀ a) := by
    show S.coneC0 e he (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₀ a)))
    rw [show Φ (e (σ₀ a)) (e (σ₀ a)) = 0 from log_self hL hxR.2]
    exact coneC0_zero _
  have hRsplice : ∀ t ∈ Icc a b, splice σ₀ σ₁ m t ∈ chartBallSet e (e p) ro := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [splice_of_le htm]; exact hR₀ t ⟨ht.1, htm⟩
    · rw [splice_of_gt (not_le.1 htm)]; exact hR₁ t ⟨(not_le.1 htm).le, ht.2⟩
  have hS : ∀ t ∈ Icc a b, S.logRel0 e he Φ (σ₀ a) (splice σ₀ σ₁ m t) :=
    (hPWC (σ₀ a) hxR (splice σ₀ σ₁ m) a b hPWsplice hRsplice (by rw [hend0]; exact hlogx)).1
  have hle : S.properTimeC2 (splice σ₀ σ₁ m) a b ≤ S.logRho e he Φ (σ₀ a) (σ₁ b) := by
    have h := (hPWC (σ₀ a) hxR (splice σ₀ σ₁ m) a b hPWsplice hRsplice
      (by rw [hend0]; exact hlogx)).2.2.1
    rw [hend1, hend0, logRho_self (S := S) (e := e) (he := he) (Φ := Φ) hL hxR, sub_zero] at h
    exact h
  have hrel0y : S.logRel0 e he Φ (σ₀ a) (σ₁ b) := by
    have h := hS b ⟨ham.le.trans hmb.le, le_rfl⟩
    rwa [hend1] at h
  have hlt : S.properTimeC2 (splice σ₀ σ₁ m) a b < S.logRho e he Φ (σ₀ a) (σ₁ b) := by
    rcases lt_or_ge (S.properTimeC2 (splice σ₀ σ₁ m) a b)
      (S.logRho e he Φ (σ₀ a) (σ₁ b)) with h | h
    · exact h
    · exfalso
      have heq := le_antisymm hle h
      have hsat : ∃ c : ℝ, 0 < c ∧ vel (E := E) σ₁ m = c • vel (E := E) σ₀ m :=
        corner_saturation hD hκ hZ hL hR hG (x₀ := e p) (r := ro) hT₀ hPWC ham hmb hσ₀ hσ₁
          hjoin hR₀ hR₁ hxz heq

      obtain ⟨c, hc, hcv⟩ := hsat
      exact hnot c hc hcv
  have hLnn : 0 ≤ S.properTimeC2 (splice σ₀ σ₁ m) a b := by
    have hab : a ≤ b := ham.le.trans hmb.le
    unfold properTimeC2
    exact intervalIntegral.integral_nonneg hab fun t _ => Real.sqrt_nonneg _

  have hrho : 0 < S.logRho e he Φ (σ₀ a) (σ₁ b) := lt_of_le_of_lt hLnn hlt
  have hQy : (S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ b)))
      (Φ (e (σ₀ a)) (e (σ₁ b))) < 0 := by
    have h1 : Real.sqrt (-((S.metric e he).g (e (σ₀ a)) (Φ (e (σ₀ a)) (e (σ₁ b)))
        (Φ (e (σ₀ a)) (e (σ₁ b))))) > 0 := by simpa [logRho, logQ, logVec] using hrho
    exact neg_pos.1 (Real.sqrt_pos.1 h1)
  have hrelT : S.logRelT e he Φ (σ₀ a) (σ₁ b) :=
    coneT_of_c0 (hD.1 (ball_r_sub hL hxR.2)) hrel0y hQy
  obtain ⟨hr0, hr1, hrR, hrL, -, hrT, -, -⟩ :=
    hRM (σ₀ a) hxU (σ₁ b) hyU hrel0y
  exact ⟨hPWsplice, htimeS, hlt, hrelT, hrT hrelT, hrL, hrR⟩

/-- §4 block `CornerEqualityProps` from the frozen SG-27 comparison data. -/
theorem cornerEqualityProps (hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : PWCausalCompareProps S e he (e p) ro Φ) :
    CornerEqualityProps S e he (e p) ro ri Φ := by
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, hT₀, -⟩ := hdata
  intro σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hR₀ hR₁ hxU hyU hxz hzy heq
  exact corner_saturation hD hκ hZ hL hR hG (x₀ := e p) (r := ro) hT₀ hPWC ham hmb hσ₀ hσ₁
    hjoin hR₀ hR₁ hxz heq


end LorentzSpacetimeC2

end SingularityLab.Geometry

