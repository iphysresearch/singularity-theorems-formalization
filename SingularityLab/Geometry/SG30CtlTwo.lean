import SingularityLab.Geometry.SG30Main
import SingularityLab.Geometry.SG30CtlSpec
import SingularityLab.Geometry.SG29RCtl

/-!
# SG-30 §8.4: the strict-`C²` two-chart control in `Rm` and in `Rp`

The frozen two-chart construction (actual carrier geodesic pieces, actual preferred velocities through
the transition derivative, internally proved `LengthMaxIn` in each chart's ball) is replayed; the
same-`Γ` root `spliceNoInteriorConjugate` is called **once with `C = Rm` and once with `C = Rp`**;
each returned `k` is read back as `2` from the actual preferred join velocities, so `T = 3`, and each
call gives its own `Γ`'s `[0,3] ⊆ J`, `CCPiece`, `LengthMaxIn` in that ball, length `3λ` and no strict
interior conjugacy.  The metric stays non-`C³` at `0`.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec SG29RSpec

section TwoCtl30P

open TwoChart
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- §8.4 **strict-`C²` two-chart splice, `Rm` and `Rp` separately**. -/
theorem controlTwoChartNoConj30 : ControlTwoChartNoConj30 := by
  have hC3 : ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 := controlTwoChartExp.1
  obtain ⟨ρm', κm', rm', ρp', κp', rp', ε', Φm', Φp', -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hε', hS⟩ := controlTwoChartExp.2.2.2.2.2.2
  obtain ⟨ρm, κm, rom, rim, Φm, hAm⟩ := localComparisonAt_exists S eMinus eMinus_mem
    (p := H.symm 0) (by show (H (H.symm 0)) 0 < 1; rw [H.apply_symm_apply]; simp)
  obtain ⟨ρp, κp, rop, rip, Φp, hAp⟩ := localComparisonAt_exists S ePlus ePlus_mem
    (p := H.symm 0) (by show -1 < (H (H.symm 0)) 0; rw [H.apply_symm_apply]; simp)
  have hrim : 0 < rim := hAm.1.2.2.1
  have hrip : 0 < rip := hAp.1.2.2.1
  have hrimo : rim ≤ rom := hAm.1.2.2.2.1
  have hripo : rip ≤ rop := hAp.1.2.2.2.1
  set ε := min (min (min (rim / 4) (rip / 4)) (min (rom / 4) (rop / 8)))
    (min (ε' / 4) (1 / 8)) with hε_def
  have hε : 0 < ε := by
    refine lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by norm_num))
  refine ⟨hC3, ρm, κm, rom, rim, Φm, ρp, κp, rop, rip, Φp, ε, hAm, hAp, hε, ?_⟩
  intro lam hlam hlamε
  dsimp only
  -- the smallness consequences, one step at a time
  have hA : lam < min (min (rim / 4) (rip / 4)) (min (rom / 4) (rop / 8)) :=
    lt_of_lt_of_le hlamε (min_le_left _ _)
  have hB : lam < min (ε' / 4) (1 / 8) := lt_of_lt_of_le hlamε (min_le_right _ _)
  have hA1 : lam < min (rim / 4) (rip / 4) := lt_of_lt_of_le hA (min_le_left _ _)
  have hA2 : lam < min (rom / 4) (rop / 8) := lt_of_lt_of_le hA (min_le_right _ _)
  have hlrim : lam < rim / 4 := lt_of_lt_of_le hA1 (min_le_left _ _)
  have hlrip : lam < rip / 4 := lt_of_lt_of_le hA1 (min_le_right _ _)
  have hlrom : lam < rom / 4 := lt_of_lt_of_le hA2 (min_le_left _ _)
  have hlrop : lam < rop / 8 := lt_of_lt_of_le hA2 (min_le_right _ _)
  have hlε' : lam < ε' / 4 := lt_of_lt_of_le hB (min_le_left _ _)
  have hl8 : lam < 1 / 8 := lt_of_lt_of_le hB (min_le_right _ _)
  have hb1 : 3 * lam < rim := by linarith
  have hb2 : 3 * lam < rip := by linarith
  have hb3 : 3 * lam < rom := by linarith
  have hb4 : lam < rop / 8 := hlrop
  have hb5 : 3 * lam < ε' := by linarith
  have hb6 : 3 * lam < 1 := by linarith
  -- the frozen radial readings at the far endpoint `γ(3λ)`
  obtain ⟨hyU_m, -, hrelT_m, hrhoM⟩ := rootM (ε' := ε') hAm
    (fun c hc => (hS c hc).2.2.2.2.2.2.1) (by linarith) hb1 hb5 (by linarith)
  obtain ⟨hyU_p, -, -, hrelT_p, hrhoP⟩ := rootP (ε' := ε') hAp
    (fun c hc => (hS c hc).2.2.2.2.2.2.2.1) (by linarith) hb2 hb5 (by linarith)
  have hrel_m : S.logRel0 eMinus eMinus_mem Φm (H.symm 0) (gamma (3 * lam)) := hrelT_m.c0
  have hrel_p : S.logRel0 ePlus ePlus_mem Φp (H.symm 0) (gamma (3 * lam)) := hrelT_p.c0
  -- the two affine pieces as actual `CCPiece`s
  have hTL0 : S.TLPiece gamma 0 lam :=
    tc_gamma_tlPiece (lam := lam) (a := 0) (b := lam) hb6 hlam
      (by intro s hs; exact ⟨hs.1, by linarith [hs.2]⟩)
  have hTL1 : S.TLPiece gamma lam (3 * lam) :=
    tc_gamma_tlPiece (lam := lam) (a := lam) (b := 3 * lam) hb6 (by linarith)
      (fun s hs => ⟨le_trans hlam.le hs.1, hs.2⟩)
  have hccA : S.CCPiece (tcA lam) 0 1 := by
    have h := hTL0.cc.comp_affine (S := S) (l := lam) (m := 0) hlam
    have e1 : ((0 : ℝ) - 0) / lam = 0 := by simp
    have e2 : (lam - 0) / lam = 1 := by rw [sub_zero, div_self hlam.ne']
    rw [e1, e2] at h
    have hfun : (fun s : ℝ => gamma (lam * s + 0)) = tcA lam := by
      funext s; rw [add_zero]; rfl
    rwa [hfun] at h
  have hccB : S.CCPiece (tcB lam) 1 2 := by
    have h := hTL1.cc.comp_affine (S := S) (l := 2 * lam) (m := -lam) (by linarith)
    have e1 : ((lam : ℝ) - -lam) / (2 * lam) = 1 := by field_simp; ring
    have e2 : (3 * lam - -lam) / (2 * lam) = 2 := by field_simp; ring
    rw [e1, e2] at h
    have hfun : (fun s : ℝ => gamma (2 * lam * s + -lam)) = tcB lam := by
      funext s
      show gamma (2 * lam * s + -lam) = gamma (lam + 2 * lam * (s - 1))
      congr 1
      ring
    rwa [hfun] at h
  have hjoin : tcA lam 1 = tcB lam 1 := by
    show gamma (lam * 1) = gamma (lam + 2 * lam * (1 - 1))
    rw [show lam * 1 = lam by ring, show lam + 2 * lam * (1 - 1) = lam by ring]
  -- the spliced actual length
  obtain ⟨-, -, hPW, -, -, hsum⟩ :=
    spliceProps S (tcA lam) (tcB lam) 0 1 2 (by norm_num) (by norm_num) hccA hccB hjoin
  have hPTA : S.properTimeC2 (tcA lam) 0 1 = lam := by
    have hfun : tcA lam = fun s => gamma (lam * s + 0) := by
      funext s; rw [add_zero]; rfl
    rw [hfun]
    have h := properTimeC2_comp_affine (S := S) gamma hlam 0 0 lam
    have e1 : ((0 : ℝ) - 0) / lam = 0 := by simp
    have e2 : (lam - 0) / lam = 1 := by rw [sub_zero, div_self hlam.ne']
    rw [e1, e2] at h
    rw [h, properTimeC2_geodesic (S := S) (γ := gamma) (a := 0) (b := lam) hlam.le
      (fun t _ => gA_gamma t)]
    ring
  have hPTB : S.properTimeC2 (tcB lam) 1 2 = 2 * lam := by
    have hfun : tcB lam = fun s => gamma (2 * lam * s + -lam) := by
      funext s
      show gamma (lam + 2 * lam * (s - 1)) = gamma (2 * lam * s + -lam)
      congr 1; ring
    rw [hfun]
    have h := properTimeC2_comp_affine (S := S) gamma (by linarith : (0:ℝ) < 2 * lam) (-lam)
      lam (3 * lam)
    have e1 : ((lam : ℝ) - -lam) / (2 * lam) = 1 := by field_simp; ring
    have e2 : (3 * lam - -lam) / (2 * lam) = 2 := by field_simp; ring
    rw [e1, e2] at h
    rw [h, properTimeC2_geodesic (S := S) (γ := gamma) (a := lam) (b := 3 * lam) (by linarith)
      (fun t _ => gA_gamma t)]
    ring
  have hPT : S.properTimeC2 (tcChain lam) 0 2 = 3 * lam := by
    show S.properTimeC2 (splice (tcA lam) (tcB lam) 1) 0 2 = 3 * lam
    rw [hsum, hPTA, hPTB]; ring
  -- the preferred chart at the join and the actual preferred velocities
  have hchart : chartAt E4 (tcA lam 1) = ePlus := by
    rw [chartAt_eq]
    show (if (H (gamma (lam * 1))) 0 < 0 then eMinus else ePlus) = ePlus
    rw [H_gamma_zero]
    exact if_neg (by linarith)
  have hvelA := tc_vel_A hlam
  have hvelB := tc_vel_B hlam
  have hvelne : vel (E := StrictC2.E4) (tcA lam) 1 ≠ lam • StrictC2.ev 0 := by
    intro h
    rw [hvelA] at h
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1
    simp [StrictC2.ev] at h1
    nlinarith [h1, hlam, sq_pos_of_pos hlam]
  -- the endpoints
  have hpU_m : H.symm 0 ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim := by
    have h := mem_ballM (a := 0) (b := 0) (r := rim) (by norm_num) (by simpa using hrim)
    simpa using h
  have hpU_p : H.symm 0 ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip := by
    have h := mem_ballP (a := 0) (b := 0) (r := rip) (by norm_num) (by simpa using hrip)
    simpa using h
  -- containment of the geodesic segment in the two outer balls
  have hseg_m : ∀ s ∈ Icc (0 : ℝ) (3 * lam),
      gamma s ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro s hs
    have hs1 : s < 1 := by linarith [hs.2]
    have hnorm : ‖(s • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1 : E4)‖ < rom := by
      have hs0 : 0 ≤ s := hs.1
      have hsmall : s < rom := by linarith [hs.2]
      have hle : ‖s • StrictC2.ev 0 + (0 : ℝ) • StrictC2.ev 1‖ ≤ s :=
        norm_comb01_le hs0 (by rw [abs_of_nonneg hs0]) (by simp [hs0])
      linarith
    have hp := mem_ballM (a := s) (b := 0) (r := rom) hs1 hnorm
    simpa [gamma] using hp
  have hseg_p : ∀ s ∈ Icc (0 : ℝ) (3 * lam),
      gamma s ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro s hs
    have hs1 : -1 < s := by linarith [hs.1]
    have hs0 : 0 ≤ s := hs.1
    have hsle1 : s ≤ 1 := by linarith [hs.2]
    have hsq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hsle1), sq_nonneg s]
    have hnorm : ‖(s • StrictC2.ev 0 + (0 + s ^ 2) • StrictC2.ev 1 : E4)‖ < rop := by
      have hzero : (0 : ℝ) + s ^ 2 = s ^ 2 := by ring
      rw [hzero]
      have hBnonneg : (0 : ℝ) ≤ s + s ^ 2 := by nlinarith [hs0, sq_nonneg s]
      have ha : |s| ≤ s + s ^ 2 := by rw [abs_of_nonneg hs0]; nlinarith [sq_nonneg s]
      have hb : |s ^ 2| ≤ s + s ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [hs0]
      have hle : ‖s • StrictC2.ev 0 + s ^ 2 • StrictC2.ev 1‖ ≤ s + s ^ 2 :=
        norm_comb01_le hBnonneg ha hb
      have hup : s + s ^ 2 < rop := by nlinarith [hsq, hs.2, hlrop]
      linarith
    have hp := mem_ballP (a := s) (b := 0) (r := rop) hs1 hnorm
    simpa [gamma] using hp
  have hAimR : ∀ t ∈ Icc (0 : ℝ) 1,
      tcA lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    exact hseg_m (lam * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2, hlam]⟩
  have hBimR : ∀ t ∈ Icc (1 : ℝ) 2,
      tcB lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom := by
    intro t ht
    exact hseg_m (lam + 2 * lam * (t - 1))
      ⟨by nlinarith [ht.1, hlam], by nlinarith [ht.2, hlam]⟩
  have hAimP : ∀ t ∈ Icc (0 : ℝ) 1,
      tcA lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    exact hseg_p (lam * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2, hlam]⟩
  have hBimP : ∀ t ∈ Icc (1 : ℝ) 2,
      tcB lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop := by
    intro t ht
    exact hseg_p (lam + 2 * lam * (t - 1))
      ⟨by nlinarith [ht.1, hlam], by nlinarith [ht.2, hlam]⟩
  -- the endpoints of the chain
  have hchainStart : tcChain lam 0 = H.symm 0 := by
    show splice (tcA lam) (tcB lam) 1 0 = H.symm 0
    rw [splice_of_le (by norm_num)]
    show gamma (lam * 0) = H.symm 0
    rw [show lam * 0 = 0 by ring]
    simp [gamma]
  have hchainEnd : tcChain lam 2 = gamma (3 * lam) := by
    show splice (tcA lam) (tcB lam) 1 2 = gamma (3 * lam)
    rw [splice_of_gt (by norm_num)]
    show gamma (lam + 2 * lam * (2 - 1)) = gamma (3 * lam)
    rw [show lam + 2 * lam * (2 - 1) = 3 * lam by ring]
  -- length maximality in each chart, from the frozen radial upper bound
  have hLMm : LengthMaxIn S (chartBallSet eMinus (eMinus (H.symm 0)) rom) (tcChain lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show S.IsPWFutureCausalC2 (splice (tcA lam) (tcB lam) 1) 0 2
      exact hPW
    · intro t ht
      show splice (tcA lam) (tcB lam) 1 t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimR t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimR t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hAm.2.2.2.2.2.2.2.2 (H.symm 0) hpU_m (gamma (3 * lam)) hyU_m hrel_m)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hrhoM] at hbound
      rw [hPT]
      exact hbound
  have hLMp : LengthMaxIn S (chartBallSet ePlus (ePlus (H.symm 0)) rop) (tcChain lam) 0 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show S.IsPWFutureCausalC2 (splice (tcA lam) (tcB lam) 1) 0 2
      exact hPW
    · intro t ht
      show splice (tcA lam) (tcB lam) 1 t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop
      by_cases htm : t ≤ 1
      · rw [splice_of_le htm]; exact hAimP t ⟨ht.1, htm⟩
      · rw [splice_of_gt (not_le.1 htm)]; exact hBimP t ⟨(not_le.1 htm).le, ht.2⟩
    · intro d u v hd hdR hdu hdv
      have hbound := (hAp.2.2.2.2.2.2.2.2 (H.symm 0) hpU_p (gamma (3 * lam)) hyU_p hrel_p)
        |>.2.2.2.2.2.2.2 d u v hd hdR (by rw [hdu, hchainStart]) (by rw [hdv, hchainEnd])
      rw [hrhoP] at hbound
      rw [hPT]
      exact hbound
  -- §5: proportionality with `k = 2`
  have hprop : ∃ k : ℝ, 0 < k ∧
      vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1 := by
    refine ⟨2, by norm_num, ?_⟩
    rw [hvelA, hvelB, smul_add, smul_smul, smul_smul]
    congr 1
    ring
  -- §6: the common actual maximal geodesic
  have hgeoA : S.IsSpacetimeGeodesic (tcA lam) univ := by
    have hfun : tcA lam = fun s : ℝ => gamma (lam * s + 0) := by
      funext s; rw [add_zero]; rfl
    rw [hfun]
    have h := gamma_isSpacetimeGeodesic.comp_affine' (l := lam) hlam.ne' 0
    simpa using h
  have hgeoB : S.IsSpacetimeGeodesic (tcB lam) univ := by
    have hfun : tcB lam = fun s : ℝ => gamma (2 * lam * s + -lam) := by
      funext s
      show gamma (lam + 2 * lam * (s - 1)) = gamma (2 * lam * s + -lam)
      congr 1; ring
    rw [hfun]
    have h := gamma_isSpacetimeGeodesic.comp_affine' (l := 2 * lam) (by linarith) (-lam)
    simpa using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRopen_m, -, -, -, -, -⟩ := hAm.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRopen_p, -, -, -, -, -⟩ := hAp.1
  -- the returned `k` read back as `2` from the actual preferred join velocities
  have hk2of : ∀ k : ℝ, vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1 →
      k = 2 := by
    intro k hvelk
    have h : (2 * lam) • StrictC2.ev 0 + (4 * lam ^ 2) • StrictC2.ev 1
        = k • (lam • StrictC2.ev 0 + (2 * lam ^ 2) • StrictC2.ev 1) := by
      rw [← hvelB, ← hvelA]
      exact hvelk
    rw [smul_add, smul_smul, smul_smul] at h
    have h0 : 2 * lam = k * lam := by
      simpa [StrictC2.ev] using congrFun h 0
    nlinarith [h0, hlam]
  -- the same-`Γ` root in `Rm`
  obtain ⟨k, Γm, Jm, -, hΓmax, -, hvelk, hATJ, -, -, hccΓ, hLMΓ, hPTΓ, -, hnoc⟩ :=
    spliceNoInteriorConjugate S (chartBallSet eMinus (eMinus (H.symm 0)) rom) hRopen_m
      (tcA lam) univ (tcB lam) univ hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num)
      (subset_univ _) (subset_univ _) hccA hccB hjoin hAimR hBimR hLMm
  have hk2 := hk2of k hvelk
  have hT3 : (1 : ℝ) + k * (2 - 1) = 3 := by rw [hk2]; norm_num
  rw [hT3] at hATJ hccΓ hLMΓ hPTΓ hnoc
  -- the same-`Γ` root in `Rp` (a separate call)
  obtain ⟨k', Γp, Jp, -, hΓmax', -, hvelk', hATJ', -, -, hccΓ', hLMΓ', hPTΓ', -, hnoc'⟩ :=
    spliceNoInteriorConjugate S (chartBallSet ePlus (ePlus (H.symm 0)) rop) hRopen_p
      (tcA lam) univ (tcB lam) univ hgeoA hgeoB 0 1 2 (by norm_num) (by norm_num)
      (subset_univ _) (subset_univ _) hccA hccB hjoin hAimP hBimP hLMp
  have hk2' := hk2of k' hvelk'
  have hT3' : (1 : ℝ) + k' * (2 - 1) = 3 := by rw [hk2']; norm_num
  rw [hT3'] at hATJ' hccΓ' hLMΓ' hPTΓ' hnoc'
  refine ⟨hLMm, hLMp, ⟨k, Γm, Jm, hk2, hΓmax, hATJ, hccΓ, hLMΓ, ?_, hnoc⟩,
    ⟨k', Γp, Jp, hk2', hΓmax', hATJ', hccΓ', hLMΓ', ?_, hnoc'⟩⟩
  · rw [hPTΓ]; exact hPT
  · rw [hPTΓ']; exact hPT

end TwoCtl30P

end SG30Spec

end SingularityLab.Geometry
