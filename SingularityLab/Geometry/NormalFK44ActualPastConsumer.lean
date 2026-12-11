-- Promoted same-normal comparison candidate; verification is recorded separately.
import SingularityLab.Geometry.G2NormalLiteratureConsumer
import SingularityLab.Geometry.RadialWarpACNormalSray
import SingularityLab.Geometry.FK20SmoothQEIBridge
import SingularityLab.Geometry.C2StrongCausalBase

/-!
Production proof layer. Intended imports refer to new candidate modules.
This consumer has NO arbitrary rhoExt parameter: both future and past
density are exactly minus actual Ricci on the same maximal G/D.
The legal closed past+future segment must lie in actual D.
The stored half-normal's outside-domain clamp is never used as a past.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
open Set Filter Topology MeasureTheory
open Minkowski (E4)
open ControlledTube Gate
attribute [local instance] gateCarrier_nonempty G2Strict.carrier_nonempty
open SingularityLab.FK20Beta
open SingularityLab.FK20Beta.Smooth

/-- Any genuine anchored affine extension embeds into the SAME maximal D.
Thus an original past-extension witness gives actual legal past membership,
not merely a separately constructed scalar function. -/
theorem genuine_past_extension_into_same_maximal_domain
    {G psi : ℝ → G2Strict.Carrier} {D J : Set ℝ}
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (hpsi : G2Strict.spacetime.toC2.IsSpacetimeGeodesic psi J)
    (h0J : (0 : ℝ) ∈ J) (h0D : (0 : ℝ) ∈ D)
    (hx : psi 0 = G 0) (hv : vel (E := E4) psi 0 = vel G 0)
    {tau tau0 : ℝ} (hspan : Icc (-tau0) tau ⊆ J) :
    Icc (-tau0) tau ⊆ D ∧ EqOn psi G J := by
  obtain ⟨hJD, heq⟩ := hmax.extend hpsi h0J h0D hx hv
  exact ⟨hspan.trans hJD, heq⟩

theorem actual_Ricci_agrees_on_open_extension
    {G psi : ℝ → G2Strict.Carrier} {J : Set ℝ}
    (hJ : IsOpen J) (heq : EqOn psi G J) :
    EqOn (G2Strict.spacetime.ricA psi) (G2Strict.spacetime.ricA G) J := by
  intro t ht
  have hev : psi =ᶠ[𝓝 t] G := Filter.mem_of_superset (hJ.mem_nhds ht) heq
  have hv := vel_congr (E := E4) hev
  change (G2Strict.spacetime.met (psi t)).ricci (chartAt E4 (psi t) (psi t))
    (vel psi t) (vel psi t) =
    (G2Strict.spacetime.met (G t)).ricci (chartAt E4 (G t) (G t)) (vel G t) (vel G t)
  rw [hev.self_of_nhds, hv]

/-- Actual Ricci continuity on the entire real maximal domain, including
any legal past segment. It is derived using an actual transported full
timelike frame and continuity of C2 tidal entries. -/
theorem actual_maximal_Ricci_continuousOn
    {G : ℝ → G2Strict.Carrier} {D : Set ℝ}
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D)
    (hunit : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1) :
    ContinuousOn (G2Strict.spacetime.ricA G) D := by
  obtain ⟨e, hF, htrace⟩ := GS_fullScreen_exists_on_actual_maximal hmax h0 hunit
  have hentry : ∀ i j : Fin 3,
      ContinuousOn (fun t => G2Strict.spacetime.toC2.tidalA G e t i j) D :=
    fun i j => G2Strict.spacetime.toC2.continuousOn_tidalA hF.geod
      (fun i t ht => (hF.parallel i t ht).1) i j
  have hcont : ContinuousOn
      (fun t => (G2Strict.spacetime.toC2.tidalA G e t).trace) D := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_finsetSum _ fun i _ => hentry i i
  exact hcont.congr (fun t ht => (htrace t ht).symm)

/-- Final concrete original FK44 analytic-trigger consumer. The same
actual G/D supplies every Ricci value, unit affine scale, actual mean
trace, and legal past. No future sign or regularity is externally supplied.
This is conditional only on the original QEI/pastlower/threshold inputs
and a true past segment in actual D; it does not demand arbitrary past
completeness and does not identify D with R. -/
theorem same_maximal_actual_past_FK44_trigger_impossible
    (G : ℝ → G2Strict.Carrier) (D : Set ℝ)
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (hunit0 : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1)
    (e : Fin 3 → E4) (he : ∀ i, edot (G 0 : E4) (e i) = 0)
    (hon : ∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0)
    (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hQm : 0 < Qm) (hQ0 : 0 ≤ Q0)
    (hPastLegal : Icc (-tau0) tau ⊆ D)
    (hSmoothQEI : ∀ F : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      tsupport F ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, (-G2Strict.spacetime.ricA G t) * F t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        Q0 * (∫ t in -tau0..tau, F t ^ 2))
    (hPastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ -G2Strict.spacetime.ricA G t)
    (hthreshold : sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -actualRadialMean (G 0) e) :
    False := by
  have h0D : (0 : ℝ) ∈ D := hPastLegal ⟨by linarith, htau.le⟩
  have hCont := actual_maximal_Ricci_continuousOn hmax h0D hunit0
  have hFutureSubset : Icc (0 : ℝ) tau ⊆ D := by
    intro t ht
    exact hPastLegal ⟨by linarith [ht.1], ht.2⟩
  have hFutureRho : ContinuousOn (fun t => -G2Strict.spacetime.ricA G t) (Icc 0 tau) :=
    hCont.neg.mono hFutureSubset
  have hPastFutureRho : ContinuousOn (fun t => -G2Strict.spacetime.ricA G t)
      (Icc (-tau0) tau) := hCont.neg.mono hPastLegal
  have hPositive : ∀ t ∈ Icc 0 tau, 0 ≤ -G2Strict.spacetime.ricA G t :=
    fun t ht => (neg_pos.mpr (actualRicci_negative_future G heq t ht.1)).le
  exact original_smooth_qei_no_zero_mean_trigger
    (fun t => -G2Strict.spacetime.ricA G t)
    (fun t => -G2Strict.spacetime.ricA G t)
    m hm tau tau0 Qm Q0 rhoMin (actualRadialMean (G 0) e)
    htau htau0 hQm hQ0 (actualRadialMean_zero hmem e he)
    hFutureRho hPositive hPastFutureRho (fun _ _ => rfl)
    hPastLower hSmoothQEI hthreshold

/-- The original line-dependent positive Qm(gamma) and its uniform upper
bound imply positive uniform Qm. This consumer derives that fact and the
uniform QEI, rather than adding either as a new geometric hypothesis. -/
theorem same_actual_past_FK44_with_original_line_constants
    (G : ℝ → G2Strict.Carrier) (D : Set ℝ)
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (hunit0 : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1)
    (e : Fin 3 → E4) (he : ∀ i, edot (G 0 : E4) (e i) = 0)
    (hon : ∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0)
    (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 qm q0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hqm : 0 < qm) (hq0 : 0 ≤ q0) (hqmQm : qm ≤ Qm) (hq0Q0 : q0 ≤ Q0)
    (hPastLegal : Icc (-tau0) tau ⊆ D)
    (hLineQEI : ∀ F : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      tsupport F ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, (-G2Strict.spacetime.ricA G t) * F t ^ 2) ≤
        qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        q0 * (∫ t in -tau0..tau, F t ^ 2))
    (hPastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ -G2Strict.spacetime.ricA G t)
    (hthreshold : sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -actualRadialMean (G 0) e) :
    False := by
  have hQm : 0 < Qm := lt_of_lt_of_le hqm hqmQm
  have hQ0 : 0 ≤ Q0 := hq0.trans hq0Q0
  apply same_maximal_actual_past_FK44_trigger_impossible G D hmax heq hmem hunit0 e he hon
    m hm tau tau0 Qm Q0 rhoMin htau htau0 hQm hQ0 hPastLegal _ hPastLower hthreshold
  intro F hF hcompact hsupport
  exact SingularityLab.FK20Scalar.qei_mono_constants
    (fun t => -G2Strict.spacetime.ricA G t) F m
    (by linarith : -tau0 ≤ tau) hqmQm hq0Q0
    (hLineQEI F hF hcompact hsupport)

/-- Original genuine extension witnesses may use another total curve
representative psi. Maximality and uniqueness identify its real past with
the SAME G/D and transfer the actual Ricci/QEI inputs, rather than
postulating an independent rhoExt agreement field. -/
theorem original_past_extension_FK44_trigger_impossible
    (G : ℝ → G2Strict.Carrier) (D : Set ℝ)
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (hSub : positiveNormalDomain ⊆ D)
    (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (hunit0 : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1)
    (e : Fin 3 → E4) (he : ∀ i, edot (G 0 : E4) (e i) = 0)
    (hon : ∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0)
    (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 qm q0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hqm : 0 < qm) (hq0 : 0 ≤ q0) (hqmQm : qm ≤ Qm) (hq0Q0 : q0 ≤ Q0)
    (psi : ℝ → G2Strict.Carrier) (J : Set ℝ)
    (hpsi : G2Strict.spacetime.toC2.IsSpacetimeGeodesic psi J)
    (hspanJ : Icc (-tau0) tau ⊆ J)
    (hx : psi 0 = G 0) (hv : vel (E := E4) psi 0 = vel G 0)
    (hLineQEI : ∀ F : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      tsupport F ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, (-G2Strict.spacetime.ricA psi t) * F t ^ 2) ≤
        qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        q0 * (∫ t in -tau0..tau, F t ^ 2))
    (hPastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ -G2Strict.spacetime.ricA psi t)
    (hthreshold : sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -actualRadialMean (G 0) e) :
    False := by
  have h0J : (0 : ℝ) ∈ J := hspanJ ⟨by linarith, htau.le⟩
  have h0D : (0 : ℝ) ∈ D := hSub positiveNormalDomain_zero
  obtain ⟨hspanD, hAgree⟩ := genuine_past_extension_into_same_maximal_domain
    hmax hpsi h0J h0D hx hv hspanJ
  have hRic := actual_Ricci_agrees_on_open_extension hpsi.1 hAgree
  apply same_actual_past_FK44_with_original_line_constants G D hmax heq hmem hunit0 e he hon
    m hm tau tau0 qm q0 Qm Q0 rhoMin htau htau0 hqm hq0 hqmQm hq0Q0 hspanD _ _ hthreshold
  · intro F hF hcompact hsupport
    have hi :
        (∫ t in -tau0..tau, (-G2Strict.spacetime.ricA G t) * F t ^ 2) =
          ∫ t in -tau0..tau, (-G2Strict.spacetime.ricA psi t) * F t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (show -tau0 ≤ tau by linarith)] at ht
      dsimp only
      rw [hRic (hspanJ ht)]
    rw [hi]
    exact hLineQEI F hF hcompact hsupport
  · intro t ht
    have htJ : t ∈ J := hspanJ ⟨ht.1, ht.2.trans htau.le⟩
    rw [← hRic htJ]
    exact hPastLower t ht

/-- Precisely the analytic conjunction being excluded, on a legal
closed segment of the SAME actual maximal domain. It contains the
original QEI, true past lower bound and contraction threshold, but no
focal, incompleteness, trial-integral-limit or conclusion field. -/
def FK44ActualPastTrigger (G : ℝ → G2Strict.Carrier) (D : Set ℝ)
    (e : Fin 3 → E4) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧
  ∃ tau tau0 qm q0 Qm Q0 rhoMin : ℝ,
    0 < tau ∧ 0 < tau0 ∧ 0 < qm ∧ 0 ≤ q0 ∧ qm ≤ Qm ∧ q0 ≤ Q0 ∧
    Icc (-tau0) tau ⊆ D ∧
    (∀ F : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      tsupport F ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, (-G2Strict.spacetime.ricA G t) * F t ^ 2) ≤
        qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        q0 * (∫ t in -tau0..tau, F t ^ 2)) ∧
    (∀ t ∈ Icc (-tau0) 0, rhoMin ≤ -G2Strict.spacetime.ricA G t) ∧
    sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -actualRadialMean (G 0) e

theorem not_FK44ActualPastTrigger
    (G : ℝ → G2Strict.Carrier) (D : Set ℝ)
    (hmax : G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D)
    (heq : EqOn halfNormal G positiveNormalDomain)
    (hmem : G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier)
    (hunit0 : G2Strict.spacetime.gA G (vel G) (vel G) 0 = -1)
    (e : Fin 3 → E4) (he : ∀ i, edot (G 0 : E4) (e i) = 0)
    (hon : ∀ i j, (G2Strict.spacetime.met (G 0)).g
      (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) :
    ¬ FK44ActualPastTrigger G D e := by
  rintro ⟨m, hm, tau, tau0, qm, q0, Qm, Q0, rhoMin, htau, htau0,
    hqm, hq0, hqmQm, hq0Q0, hspan, hQEI, hPast, hthreshold⟩
  exact same_actual_past_FK44_with_original_line_constants G D hmax heq hmem hunit0
    e he hon m hm tau tau0 qm q0 Qm Q0 rhoMin htau htau0 hqm hq0 hqmQm hq0Q0
    hspan hQEI hPast hthreshold

/-- Legal actual past segments form a NONEMPTY family on every actual
extension of the same normal domain. No completeness of the past is needed. -/
theorem normalDomain_has_legal_past_segment (D : Set ℝ)
    (hSub : positiveNormalDomain⊆D) :
    ∃ tau tau0 : ℝ,0<tau ∧ 0<tau0 ∧ Icc (-tau0) tau⊆D := by
  refine ⟨1,normalEta/2,by norm_num,by linarith [normalEta_pos],?_⟩
  intro t ht
  apply hSub
  change -normalEta<t
  linarith [ht.1,normalEta_pos]

/-- Final comparison package: ONE choice of actual maximal G/D is
reused for GS, FG, FK31, the initial-density obstruction, and all legal
past-segment FK44 analytic triggers. Every density is its actual Ricci.
The original all-normal conditions fail already on this one genuine
normal, also an ambient finite-PW S-ray. -/
theorem same_actual_maximal_normal_all_comparisons :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧ EqOn halfNormal G positiveNormalDomain ∧
      ActualFutureUnitNormal G D ∧ AmbientPWSRayMaximizing G ∧
      (¬ ∃ p : G2Strict.Carrier,Tendsto (fun t : D => G (t:ℝ)) atTop (𝓝 p)) ∧
      (∀ s ≥ 0,G2Strict.spacetime.properTime G 0 s=s ∧
        sSup {l : ℝ | ∃ x∈(gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawACCausLen G2Strict.radius x (G s) l}=s ∧
        sSup {l : ℝ | ∃ x∈(gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawLocLipCausLen G2Strict.radius x (G s) l}=s) ∧
      ∃ e : Fin 3 → E4,
        (∀ i, edot (G 0 : E4) (e i) = 0) ∧
        (∀ i j, (G2Strict.spacetime.met (G 0)).g
          (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) ∧
        actualRadialMean (G 0) e = 0 ∧
        G2Strict.spacetime.ricA G 0 = -12 ∧
        (∀ s ≥ 0, G2Strict.spacetime.ricA G s < 0) ∧
        ¬ SingularityLab.LiteratureNormalScalar.GSProp2ImproperAbove
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FG51LineCriterion
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FK31LineCriterion
          (fun s => -G2Strict.spacetime.ricA G s) 0 ∧
        (¬ ∃ rho0 : ℝ, rho0 ≤ 0 ∧ ∃ tau0 : ℝ, 0 < tau0 ∧
          ∀ t ∈ Icc 0 tau0, -G2Strict.spacetime.ricA G t ≤ rho0) ∧
        ¬ FK44ActualPastTrigger G D e := by
  obtain ⟨G, D, hmax, hSub, heq, hmem, hunit, hRay, hC, hNormal, hFrame,
    hRic0, hRic, hGS, _, hFG, hFK31, hInitial⟩ :=
    same_actual_maximal_normal_literature_failures
  obtain ⟨e, ht, hon, htheta⟩ := hFrame
  have hData : ActualFutureUnitNormal G D :=
    ⟨hmax, hmem, fun t ht => ⟨(hunit t ht).1, (hunit t ht).2.1,
      hC t (hunit t ht).1⟩, hNormal⟩
  have hBroad := positiveNormalHalf_same_extension_AC_locLip_distance
    G2Strict.radius G2Strict.radius_pos G D hSub heq
  exact ⟨G, D, hmax, hSub, heq, hData, hRay, hBroad.1,
    (fun s hs => ⟨(hunit s hs).2.2,(hBroad.2 s hs).2.1,(hBroad.2 s hs).2.2⟩),
    e, ht, hon, htheta, hRic0, hRic, hGS, hFG, hFK31, hInitial,
    not_FK44ActualPastTrigger G D hmax heq hmem (hunit 0 (by norm_num)).2.1 e ht hon⟩

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
