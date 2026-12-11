import SingularityLab.Geometry.SG28CtlSpec
import SingularityLab.Geometry.C2CausalCtlTwo

/-!
# SG-28 §7.3: the strict `C²` two-chart corner control, consuming the §4 root in both charts

The same physical `Carrier` two-piece curve of SG-27 is fed to the §4 root `cornerStrictProps`
twice: once on the data of `eMinus`, once on the data of `ePlus`.  The join point has `H`-time
`λ/2 > 0`, so the preferred chart `chartAt` at the join is `ePlus`; the actual preferred-chart
velocities are `e₀ + (1/4 + λ)e₁` and `e₀ + (λ − 1/4)e₁`, while the `eMinus` readings of the same
physical speed are `e₀ + (1/4)e₁` and `e₀ − (1/4)e₁`.  Both facts are proved, the second is
transported to the first by the actual differential of the chart transition `eMinus → ePlus`
(which is `P`), and the positive non-proportionality is stated for the actual preferred-chart
velocities.

Everything else is read off the §4 root in the respective chart: strict shortening of the actual
splice below `rho = λ`, `RelT` of the same log, and the actual radial `x → y` as a future timelike
piece of actual length `λ`.  The scalar bound `√15·λ/4 < λ` of SG-27 is only a legality check, not
a replacement for the strict root call.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec LorentzSpacetimeC2

/-! ### The `H`- and chart readings of the two pieces -/

theorem H_sigT0_zero (t : ℝ) : (H (sigT0 t)) 0 = t := by
  show (H (H.symm (t • StrictC2.ev 0 + (t / 4) • StrictC2.ev 1))) 0 = t
  rw [H.apply_symm_apply, comb01_zero]

theorem H_sigT1_zero (lam t : ℝ) : (H (sigT1 lam t)) 0 = t := by
  show (H (H.symm (t • StrictC2.ev 0 + ((lam - t) / 4) • StrictC2.ev 1))) 0 = t
  rw [H.apply_symm_apply, comb01_zero]

/-- The `ePlus` reading of the first piece. -/
theorem ePlus_sigT0 (s : ℝ) :
    ePlus (sigT0 s) = s • StrictC2.ev 0 + (s / 4 + s ^ 2) • StrictC2.ev 1 := by
  show P (H (H.symm (s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1))) = _
  rw [H.apply_symm_apply, P_comb]

/-- The `ePlus` reading of the second piece. -/
theorem ePlus_sigT1 (lam s : ℝ) :
    ePlus (sigT1 lam s) = s • StrictC2.ev 0 + ((lam - s) / 4 + s ^ 2) • StrictC2.ev 1 := by
  show P (H (H.symm (s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1))) = _
  rw [H.apply_symm_apply, P_comb]

/-- The `eMinus` reading of the first piece. -/
theorem eMinus_sigT0 (s : ℝ) :
    eMinus (sigT0 s) = s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1 := by
  show H (H.symm (s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1)) = _
  rw [H.apply_symm_apply]

/-- The `eMinus` reading of the second piece. -/
theorem eMinus_sigT1 (lam s : ℝ) :
    eMinus (sigT1 lam s) = s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1 := by
  show H (H.symm (s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1)) = _
  rw [H.apply_symm_apply]

/-! ### The preferred chart at the join -/

theorem chartAt_sigT0_half {lam : ℝ} (hlam : 0 < lam) :
    chartAt E4 (sigT0 (lam / 2)) = ePlus := by
  rw [chartAt_eq, H_sigT0_zero]
  exact if_neg (by linarith)

theorem chartAt_sigT1_half {lam : ℝ} (hlam : 0 < lam) :
    chartAt E4 (sigT1 lam (lam / 2)) = ePlus := by
  rw [chartAt_eq, H_sigT1_zero]
  exact if_neg (by linarith)

/-! ### The actual preferred-chart velocities at the join -/

theorem ePlus_sigT0_split (s : ℝ) :
    ePlus (sigT0 s) = s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1 + (s ^ 2) • StrictC2.ev 1 := by
  rw [ePlus_sigT0, add_smul]
  abel

theorem ePlus_sigT1_split (lam s : ℝ) :
    ePlus (sigT1 lam s)
      = s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1 + (s ^ 2) • StrictC2.ev 1 := by
  rw [ePlus_sigT1, add_smul]
  abel

/-- The actual preferred-chart velocity of the first piece at the join. -/
theorem vel_sigT0_half {lam : ℝ} (hlam : 0 < lam) :
    vel (E := E4) sigT0 (lam / 2)
      = StrictC2.ev 0 + (1 / 4 + lam) • StrictC2.ev 1 := by
  have hcongr : (fun s : ℝ => chartAt E4 (sigT0 (lam / 2)) (sigT0 s))
      = fun s : ℝ => ePlus (sigT0 s) := by
    funext s; rw [chartAt_sigT0_half hlam]
  have hval : (fun s : ℝ => ePlus (sigT0 s))
      = fun s : ℝ => s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1 + (s ^ 2) • StrictC2.ev 1 :=
    funext ePlus_sigT0_split
  rw [vel, hcongr, hval]
  have h1 : HasDerivAt (fun s : ℝ => s • (StrictC2.ev 0 : E4)) (StrictC2.ev 0) (lam / 2) := by
    simpa using (hasDerivAt_id (lam / 2)).smul_const (StrictC2.ev 0)
  have hq : HasDerivAt (fun s : ℝ => (s / 4) • (StrictC2.ev 1 : E4))
      ((1 / 4 : ℝ) • StrictC2.ev 1) (lam / 2) := by
    simpa using ((hasDerivAt_id (lam / 2)).div_const 4).smul_const (StrictC2.ev 1 : E4)
  have hk : HasDerivAt (fun s : ℝ => (s ^ 2) • (StrictC2.ev 1 : E4))
      (lam • StrictC2.ev 1) (lam / 2) := by
    refine ((hasDerivAt_pow 2 (lam / 2)).smul_const (StrictC2.ev 1 : E4)).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    module
  have hder : HasDerivAt
      (fun s : ℝ => s • (StrictC2.ev 0 : E4) + (s / 4) • (StrictC2.ev 1 : E4)

        + (s ^ 2) • (StrictC2.ev 1 : E4))
      (StrictC2.ev 0 + (1 / 4 + lam) • StrictC2.ev 1) (lam / 2) := by
    refine ((h1.add hq).add hk).congr_deriv ?_
    rw [add_assoc, ← add_smul]
  exact hder.deriv

/-- The actual preferred-chart velocity of the second piece at the join. -/
theorem vel_sigT1_half {lam : ℝ} (hlam : 0 < lam) :
    vel (E := E4) (sigT1 lam) (lam / 2)
      = StrictC2.ev 0 + (lam - 1 / 4) • StrictC2.ev 1 := by
  have hcongr : (fun s : ℝ => chartAt E4 (sigT1 lam (lam / 2)) (sigT1 lam s))
      = fun s : ℝ => ePlus (sigT1 lam s) := by
    funext s; rw [chartAt_sigT1_half hlam]
  have hval : (fun s : ℝ => ePlus (sigT1 lam s))
      = fun s : ℝ => s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1
        + (s ^ 2) • StrictC2.ev 1 :=
    funext (ePlus_sigT1_split lam)
  rw [vel, hcongr, hval]
  have h1 : HasDerivAt (fun s : ℝ => s • (StrictC2.ev 0 : E4)) (StrictC2.ev 0) (lam / 2) := by
    simpa using (hasDerivAt_id (lam / 2)).smul_const (StrictC2.ev 0)
  have hq : HasDerivAt (fun s : ℝ => ((lam - s) / 4) • (StrictC2.ev 1 : E4))
      (((-1) / 4 : ℝ) • StrictC2.ev 1) (lam / 2) := by
    simpa using (((hasDerivAt_id (lam / 2)).const_sub lam).div_const 4).smul_const
      (StrictC2.ev 1 : E4)
  have hk : HasDerivAt (fun s : ℝ => (s ^ 2) • (StrictC2.ev 1 : E4))
      (lam • StrictC2.ev 1) (lam / 2) := by
    refine ((hasDerivAt_pow 2 (lam / 2)).smul_const (StrictC2.ev 1 : E4)).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    module
  have hder : HasDerivAt
      (fun s : ℝ => s • (StrictC2.ev 0 : E4) + ((lam - s) / 4) • (StrictC2.ev 1 : E4)

        + (s ^ 2) • (StrictC2.ev 1 : E4))
      (StrictC2.ev 0 + (lam - 1 / 4) • StrictC2.ev 1) (lam / 2) := by
    refine ((h1.add hq).add hk).congr_deriv ?_
    rw [add_assoc, ← add_smul]
    module

  exact hder.deriv

/-- The `eMinus` reading of the first piece's speed at the join. -/
theorem deriv_eMinus_sigT0 (lam : ℝ) :
    deriv (fun s : ℝ => eMinus (sigT0 s)) (lam / 2)
      = StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1 := by
  have hval : (fun s : ℝ => eMinus (sigT0 s))
      = fun s : ℝ => s • StrictC2.ev 0 + (s / 4) • StrictC2.ev 1 := funext eMinus_sigT0
  rw [hval]
  have h1 : HasDerivAt (fun s : ℝ => s • (StrictC2.ev 0 : E4)) (StrictC2.ev 0) (lam / 2) := by
    simpa using (hasDerivAt_id (lam / 2)).smul_const (StrictC2.ev 0)
  have hq : HasDerivAt (fun s : ℝ => (s / 4) • (StrictC2.ev 1 : E4))
      ((1 / 4 : ℝ) • StrictC2.ev 1) (lam / 2) := by
    simpa using ((hasDerivAt_id (lam / 2)).div_const 4).smul_const (StrictC2.ev 1 : E4)
  exact (h1.add hq).deriv

/-- The `eMinus` reading of the second piece's speed at the join. -/
theorem deriv_eMinus_sigT1 (lam : ℝ) :
    deriv (fun s : ℝ => eMinus (sigT1 lam s)) (lam / 2)
      = StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1 := by
  have hval : (fun s : ℝ => eMinus (sigT1 lam s))
      = fun s : ℝ => s • StrictC2.ev 0 + ((lam - s) / 4) • StrictC2.ev 1 :=
    funext (eMinus_sigT1 lam)
  rw [hval]
  have h1 : HasDerivAt (fun s : ℝ => s • (StrictC2.ev 0 : E4)) (StrictC2.ev 0) (lam / 2) := by
    simpa using (hasDerivAt_id (lam / 2)).smul_const (StrictC2.ev 0)
  have hq : HasDerivAt (fun s : ℝ => ((lam - s) / 4) • (StrictC2.ev 1 : E4))
      (((-1) / 4 : ℝ) • StrictC2.ev 1) (lam / 2) := by
    simpa using (((hasDerivAt_id (lam / 2)).const_sub lam).div_const 4).smul_const
      (StrictC2.ev 1 : E4)
  have hfin : (StrictC2.ev 0 + (((-1) / 4 : ℝ)) • StrictC2.ev 1 : E4)
      = StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1 := by
    rw [sub_eq_add_neg, ← neg_smul, show ((-1) / 4 : ℝ) = -(1 / 4) by ring]
  exact ((h1.add hq).deriv).trans hfin

/-! ### The control -/

theorem controlTwoChartStrict : SG28Spec.ControlTwoChartStrict := by
  obtain ⟨hC3, -, -, -, -, -, ρm', κm', rm', ρp', κp', rp', ε', Φm', Φp', -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hε', hS⟩ := controlTwoChartExp
  obtain ⟨ρm, κm, rom, rim, Φm, hAm⟩ := localComparisonAt_exists S eMinus eMinus_mem
    (p := H.symm 0) (by show (H (H.symm 0)) 0 < 1; rw [H.apply_symm_apply]; simp)
  obtain ⟨ρp, κp, rop, rip, Φp, hAp⟩ := localComparisonAt_exists S ePlus ePlus_mem
    (p := H.symm 0) (by show -1 < (H (H.symm 0)) 0; rw [H.apply_symm_apply]; simp)
  have hrim : 0 < rim := hAm.1.2.2.1
  have hrip : 0 < rip := hAp.1.2.2.1
  have hrimo : rim ≤ rom := hAm.1.2.2.2.1
  have hripo : rip ≤ rop := hAp.1.2.2.2.1
  set ε := min (min rim rip) (min ε' (1 / 2)) with hε_def
  have hε : 0 < ε := lt_min (lt_min hrim hrip) (lt_min hε' (by norm_num))
  refine ⟨hC3, ρm, κm, rom, rim, Φm, ρp, κp, rop, rip, Φp, ε, hAm, hAp, hε, ?_⟩
  intro lam hlam hlamε
  dsimp only
  have hlm : lam < rim := lt_of_lt_of_le hlamε ((min_le_left _ _).trans (min_le_left _ _))
  have hlp : lam < rip := lt_of_lt_of_le hlamε ((min_le_left _ _).trans (min_le_right _ _))
  have hle' : lam < ε' := lt_of_lt_of_le hlamε ((min_le_right _ _).trans (min_le_left _ _))
  have hl2 : lam < 1 / 2 := lt_of_lt_of_le hlamε ((min_le_right _ _).trans (min_le_right _ _))
  -- the SG-27 root data in both charts
  obtain ⟨hgU_m, -, hTm, hrhoM⟩ := rootM (ε' := ε') hAm
    (fun c hc => (hS c hc).2.2.2.2.2.2.1) hlam hlm hle' (by linarith)
  obtain ⟨hgU_p, -, -, hTp, hrhoP⟩ := rootP (ε' := ε') hAp
    (fun c hc => (hS c hc).2.2.2.2.2.2.2.1) hlam hlp hle' (by linarith)
  -- the pieces
  obtain ⟨hP0, hP1, hjunc, heq0, heq1, -, -, -⟩ := cornerT_pieces (lam := lam) hlam hl2
  -- endpoints
  have hend0 : sigT0 0 = H.symm 0 := by
    show H.symm (0 • StrictC2.ev 0 + (0 / 4) • StrictC2.ev 1) = H.symm 0
    simp
  have hend1 : sigT1 lam lam = gamma lam := by
    show H.symm (lam • StrictC2.ev 0 + ((lam - lam) / 4) • StrictC2.ev 1)
      = H.symm (lam • StrictC2.ev 0)
    simp
  -- inner-ball membership
  have hpU_m : H.symm 0 ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    have := mem_ballM (a := 0) (b := 0) (r := rim) (by norm_num) (by simpa using hrim)
    simpa using this
  have hpU_p : H.symm 0 ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    have := mem_ballP (a := 0) (b := 0) (r := rip) (by norm_num) (by simpa using hrip)
    simpa using this
  have hxU_m : sigT0 0 ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    rw [hend0]; exact hpU_m
  have hyU_m : sigT1 lam lam ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    rw [hend1]; exact hgU_m
  have hxU_p : sigT0 0 ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    rw [hend0]; exact hpU_p
  have hyU_p : sigT1 lam lam ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    rw [hend1]; exact hgU_p
  -- outer-ball membership of the two pieces
  have hR0m : ∀ t ∈ Icc 0 (lam / 2), sigT0 t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    rw [← heq0 ht]
    exact (cornerT_in hlam hl2 ⟨ht.1, ht.2.trans (by linarith)⟩
      (lt_of_lt_of_le hlm hrimo) (lt_of_lt_of_le hlp hripo)).1
  have hR1m : ∀ t ∈ Icc (lam / 2) lam,
      sigT1 lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    rw [← heq1 ht]
    exact (cornerT_in hlam hl2 ⟨by linarith [ht.1, hlam], ht.2⟩
      (lt_of_lt_of_le hlm hrimo) (lt_of_lt_of_le hlp hripo)).1
  have hR0p : ∀ t ∈ Icc 0 (lam / 2), sigT0 t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    rw [← heq0 ht]
    exact (cornerT_in hlam hl2 ⟨ht.1, ht.2.trans (by linarith)⟩
      (lt_of_lt_of_le hlm hrimo) (lt_of_lt_of_le hlp hripo)).2
  have hR1p : ∀ t ∈ Icc (lam / 2) lam,
      sigT1 lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    rw [← heq1 ht]
    exact (cornerT_in hlam hl2 ⟨by linarith [ht.1, hlam], ht.2⟩
      (lt_of_lt_of_le hlm hrimo) (lt_of_lt_of_le hlp hripo)).2
  -- distinctness
  have hxz : sigT0 0 ≠ sigT0 (lam / 2) := by
    intro h
    have h' : (H (sigT0 0)) 0 = (H (sigT0 (lam / 2))) 0 := by rw [h]
    rw [H_sigT0_zero, H_sigT0_zero] at h'
    linarith
  have hzy : sigT1 lam (lam / 2) ≠ sigT1 lam lam := by
    intro h
    have h' : (H (sigT1 lam (lam / 2))) 0 = (H (sigT1 lam lam)) 0 := by rw [h]
    rw [H_sigT1_zero, H_sigT1_zero] at h'
    linarith
  -- the velocities and their non-proportionality
  have hvel0 : vel (E := E4) sigT0 (lam / 2)
      = StrictC2.ev 0 + (1 / 4 + lam) • StrictC2.ev 1 := vel_sigT0_half hlam
  have hvel1 : vel (E := E4) (sigT1 lam) (lam / 2)
      = StrictC2.ev 0 + (lam - 1 / 4) • StrictC2.ev 1 := vel_sigT1_half hlam
  have hnotprop : ∀ c : ℝ, 0 < c →
      vel (E := E4) (sigT1 lam) (lam / 2) ≠ c • vel (E := E4) sigT0 (lam / 2) := by
    intro c hc h
    rw [hvel1, hvel0] at h
    have h0 := congrFun h 0
    have h1c := congrFun h 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1c
    simp [StrictC2.ev] at h0 h1c
    rw [show c = 1 from h0.symm, one_mul] at h1c
    linarith
  -- the §4 root, called in both charts
  have hstrict_m := cornerStrictProps (S := S) (e := eMinus) (he := eMinus_mem) (p := H.symm 0)
    (ρ := ρm) (κ := κm) (ro := rom) (ri := rim) (Φ := Φm) hAm.1 hAm.2.2.2.2.2.1
    hAm.2.2.2.2.2.2.2.2 sigT0 (sigT1 lam) 0 (lam / 2) lam (by linarith) (by linarith)
    hP0.cc hP1.cc hjunc hR0m hR1m hxU_m hyU_m hxz hzy hnotprop
  have hstrict_p := cornerStrictProps (S := S) (e := ePlus) (he := ePlus_mem) (p := H.symm 0)
    (ρ := ρp) (κ := κp) (ro := rop) (ri := rip) (Φ := Φp) hAp.1 hAp.2.2.2.2.2.1
    hAp.2.2.2.2.2.2.2.2 sigT0 (sigT1 lam) 0 (lam / 2) lam (by linarith) (by linarith)
    hP0.cc hP1.cc hjunc hR0p hR1p hxU_p hyU_p hxz hzy hnotprop
  have hcorner_eq : splice sigT0 (sigT1 lam) (lam / 2) = cornerT lam := rfl
  rw [hcorner_eq, hend0, hend1] at hstrict_m hstrict_p
  -- the transition link
  have hDP0 : fderiv ℝ (transition eMinus ePlus) (eMinus (sigT0 (lam / 2)))
      (StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1) = vel (E := E4) sigT0 (lam / 2) := by
    rw [fderiv_transition_mp, DP_apply, hvel0]
    have hy0 : (eMinus (sigT0 (lam / 2))) 0 = lam / 2 := by
      rw [eMinus_sigT0]; simp [StrictC2.ev]
    have hu0 : (StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1 : E4) 0 = 1 := by
      simp [StrictC2.ev]
    rw [hy0, hu0, show (2 * (lam / 2) * 1 : ℝ) = lam by ring]
    module
  have hDP1 : fderiv ℝ (transition eMinus ePlus) (eMinus (sigT1 lam (lam / 2)))
      (StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1) = vel (E := E4) (sigT1 lam) (lam / 2) := by
    rw [fderiv_transition_mp, DP_apply, hvel1]
    have hy0 : (eMinus (sigT1 lam (lam / 2))) 0 = lam / 2 := by
      rw [eMinus_sigT1]; simp [StrictC2.ev]
    have hu0 : (StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1 : E4) 0 = 1 := by
      simp [StrictC2.ev]
    rw [hy0, hu0, show (2 * (lam / 2) * 1 : ℝ) = lam by ring]
    module
  -- radial actual lengths
  have hptM : S.properTimeC2 (S.radialC eMinus Φm (H.symm 0) (gamma lam)) 0 1 = lam := by
    rw [hstrict_m.2.2.2.2.2.1, hrhoM]
  have hptP : S.properTimeC2 (S.radialC ePlus Φp (H.symm 0) (gamma lam)) 0 1 = lam := by
    rw [hstrict_p.2.2.2.2.2.1, hrhoP]
  exact ⟨hpU_m, hgU_m, hpU_p, hgU_p, hP0.cc, hP1.cc, hjunc, hrhoM, hrhoP,
    chartAt_sigT0_half hlam, deriv_eMinus_sigT0 lam, deriv_eMinus_sigT1 lam,
    hDP0, hDP1, hvel0, hvel1, hnotprop,
    hstrict_m.1, hstrict_m.2.1, hstrict_m.2.2.1, hstrict_p.2.2.1,
    hstrict_m.2.2.2.1, hstrict_p.2.2.2.1,
    hstrict_m.2.2.2.2.1, hstrict_p.2.2.2.2.1, hptM, hptP⟩

end TwoChart

end SingularityLab.Geometry
