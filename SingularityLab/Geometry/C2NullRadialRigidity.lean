import SingularityLab.Geometry.C2CausalRelations
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Pointwise null radial rigidity for actual C² causal pieces

An actual local causal segment with nonchronological endpoints has identically
null logarithm. At a non-base interior point of an actual C¹ piece, its chart
velocity and its log derivative are the same positive multiple of the actual
radial velocity and log. The local data are internally available for every C²
space-time. Integration, corner removal, and affine geodesic gluing are not
asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The actual log is null at every point of a local causal segment whose endpoints
are not chronologically related. The original segment may have finitely many corners. -/
theorem logQ_eq_zero_of_c2_nonchron
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∀ t ∈ Icc a b, S.logQ e he Φ (c a) (c t) = 0 := by
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨hcone, hanti, hlength, hstrict⟩ := hpwc (c a) (hUR haU) c a b hc hcR
    (logRel0_self hL (hUR haU))
  have hqb : S.logQ e he Φ (c a) (c b) = 0 := by
    apply le_antisymm (hcone b hb).1
    apply le_of_not_gt
    intro hneg
    have htimelike : S.logRelT e he Φ (c a) (c b) :=
      coneT_of_c0 (hD.1 (ball_r_sub hL (hUR haU).2)) (hcone b hb) hneg
    obtain ⟨d, u, v, hd, hdu, hdv, hdR⟩ := ((hconn (c a) haU (c b) hbU).1).1 htimelike
    exact hnot ⟨d, u, v, hd, hdu, hdv, fun _ _ => mem_univ _⟩
  have hqa : S.logQ e he Φ (c a) (c a) = 0 := by
    simp [logQ, logVec_apply, log_self hL (hUR haU).2]
  intro t ht
  apply le_antisymm
  · simpa only [hqa] using hanti ha ht ht.1
  · simpa only [hqb] using hanti ht hb ht.2

/-- The original actual C¹ causal tangent at each interior point is null and positively
radial; the log derivative is the same positive multiple of the log. A return to the
base point is excluded internally by the local extremum test on the log's time component. -/
theorem c2_piece_null_radial_rigidity
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    S.gA c (vel c) (vel c) t = 0 ∧
      ∃ k : ℝ, 0 < k ∧
        HasDerivAt (fun s => logVec e Φ (c a) (c s))
          (k • logVec e Φ (c a) (c t)) t ∧
        deriv (fun s => e (c s)) t =
          k • fderiv ℝ (S.expRead e (e (c a))) (logVec e Φ (c a) (c t))
            (logVec e Φ (c a) (c t)) := by
  have hpw : S.IsPWFutureCausalC2 c a b := PWC2.piece c hc (fun _ _ => rfl)
  have hzero := logQ_eq_zero_of_c2_nonchron hcmp hpw hcR haU hbU hnot
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hx := hUR haU
  have hyt := hcR t htI
  let η : ℝ → E := fun s => e (c s)
  let w : E := Φ (e (c a)) (η t)
  let P : E := fderiv ℝ (S.expRead e (e (c a))) w w
  have hct := hc.2 t htI
  have hd : DifferentiableAt ℝ η t :=
    (contDiffAt_chart_of_pref hct.1 hct.2.1 he hyt.1).differentiableAt (by norm_num)
  have hdict := piece_chart_cone he hyt.1 hct.1 hct.2.1 hct.2.2.1
    hct.2.2.2.1 hct.2.2.2.2
  obtain ⟨hrelall, -, -, -⟩ := hpwc (c a) hx c a b hpw hcR (logRel0_self hL hx)
  have hrel : S.coneC0 e he (e (c a)) w := hrelall t htI
  have hw0 : w ≠ 0 := by
    intro hw
    have hread := log_exp hL hx.2 hyt.2
    change S.expRead e (e (c a)) w = η t at hread
    rw [hw, expRead_zero hZ (ball_r_sub hL hx.2)] at hread
    obtain ⟨v, hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
    have hDzero := fderiv_expRead_zero hZ (ball_r_sub hL hx.2)
    have hv : v = deriv η t := by
      change deriv η t = fderiv ℝ (S.expRead e (e (c a))) w v at hchain
      rw [hw, hDzero] at hchain
      exact hchain.symm
    let L : E →L[ℝ] ℝ := (S.metric e he).g (e (c a)) (S.timeField e he (e (c a)))
    have hlin : HasDerivAt (fun s => L (Φ (e (c a)) (η s))) (L v) t :=
      L.hasFDerivAt.comp_hasDerivAt t hlogder
    have hmax : IsLocalMax (fun s => L (Φ (e (c a)) (η s))) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change L (Φ (e (c a)) (η s)) ≤ L w
      rw [hw, map_zero]
      exact (hrelall s (Ioo_subset_Icc_self hs)).2
    have hz := hmax.hasDerivAt_eq_zero hlin
    have hneg : L v < 0 := by
      change (S.metric e he).g (e (c a)) (S.timeField e he (e (c a))) v < 0
      rw [hread, hv]
      exact hdict.2.1
    linarith
  obtain ⟨hP, hPnorm⟩ := log_radial hD hκ hL hR hG hx.2 hyt.2
    (coneC_of_c0 hrel hw0)
  have hqd := hasDerivAt_logQ hD hL hG hx.2 hyt.2 hd
  have heq : (fun s => (S.metric e he).g (e (c a))
      (Φ (e (c a)) (η s)) (Φ (e (c a)) (η s))) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hzero s (Ioo_subset_Icc_self hs)
  have hder0 := hqd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
  have horth : (S.metric e he).g (η t) P (deriv η t) = 0 := by
    rw [(isLorentzian_target (e.map_source hyt.1)).symm]
    change 2 * (S.metric e he).g (η t) (deriv η t) P = 0 at hder0
    linarith
  obtain ⟨hPnull, hvnull, k, hk, hparallel⟩ := SG27Cone.parallel_of_inner_zero
    (isLorentzian_target (e.map_source hyt.1))
    (timeField_neg_target (e.map_source hyt.1)) hP.2.1 hP.1
    (coneC_time_neg (e.map_source hyt.1) hP) hdict.1.2.1 hdict.1.1 hdict.2.1 horth
  obtain ⟨w', hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
  have hw' : w' = k • w := by
    apply fderiv_expRead_injective hL (ball_r_sub hL hx.2) (log_mem hL hx.2 hyt.2)
    rw [← hchain, map_smul]
    exact hparallel
  refine ⟨?_, k, hk, ?_, hparallel⟩
  · rw [hdict.2.2]; exact hvnull
  · simpa only [logVec_apply, hw'] using hlogder

/-- The comparison data and the pointwise rigidity property are internally constructed
for every actual C² space-time and every atlas point. -/
theorem exists_c2_null_radial_rigidity (S : LorentzSpacetimeC2 E X)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source) :
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.CCPiece c a b →
        (∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro) →
        c a ∈ chartBallSet e (e p) ri → c b ∈ chartBallSet e (e p) ri →
        ¬ S.C2Chron (c a) (c b) →
        ∀ t ∈ Ioo a b,
          S.gA c (vel c) (vel c) t = 0 ∧
            ∃ k : ℝ, 0 < k ∧
              HasDerivAt (fun s => logVec e Φ (c a) (c s))
                (k • logVec e Φ (c a) (c t)) t ∧
              deriv (fun s => e (c s)) t = k •
                fderiv ℝ (S.expRead e (e (c a))) (logVec e Φ (c a) (c t))
                  (logVec e Φ (c a) (c t)) := by
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hp
  exact ⟨ρ, κ, ro, ri, Φ, hcmp, fun _ _ _ hc hcR haU hbU hnot _ ht =>
    c2_piece_null_radial_rigidity hcmp hc hcR haU hbU hnot ht⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
