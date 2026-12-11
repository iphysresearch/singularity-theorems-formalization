import SingularityLab.Geometry.RadialWarpAugmentedCanonical
import SingularityLab.Geometry.RadialWarpControlledNullConjugate
import SingularityLab.Geometry.Jacobi
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Matrix.Normed

/-! Reference-axis joint continuity from the actual local C1 flow and uniqueness, compact uniform control, genuine finite integrability and strict negativity in the preset original six-dimensional test space. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
open Set Filter Topology Matrix MatrixODE ControlProfile MeasureTheory
open scoped Matrix.Norms.Elementwise
open Minkowski (E4)

private theorem referenceParentNonempty : Nonempty (OpenMetric.Carrier metric) :=
  ⟨nullLine 0⟩
attribute [local instance] referenceParentNonempty

/-- Intermediate lemma: its data are precisely outputs of the actual common-window
API, with only its fixed-time continuity used. The local joint flow is constructed. -/
theorem reference_axis_joint_continuous
    {a b : ℝ} {V : Set State} {q₀ : State} {ψ : State → ℝ → State}
    (hVo : IsOpen V) (hq₀ : q₀ ∈ V)
    (hmem : ∀ q ∈ V, ∀ t ∈ Icc a b, ψ q t ∈ stateDomain)
    (hode : ∀ q ∈ V, ∀ t ∈ Ioo a b,
      HasDerivAt (ψ q) (field (ψ q t)) t)
    (hdata : ∀ t ∈ Icc a b, ContinuousAt (fun q => ψ q t) q₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ContinuousAt (fun p : State × ℝ => ψ p.1 p.2) (q₀,t₀) := by
  let E : State → State := fun q => ψ q t₀
  have hE : ContinuousAt E q₀ := hdata t₀ (Ioo_subset_Icc_self ht₀)
  obtain ⟨ε, hε, W, hWo, hEW, hWdom, Φ, hi, hd, hc, hu⟩ :=
    exists_local_joint_flow (hmem q₀ hq₀ t₀ (Ioo_subset_Icc_self ht₀)) t₀
  have htloc : t₀ ∈ Ioo (t₀-ε) (t₀+ε) := ⟨by linarith, by linarith⟩
  have hΦ : ContinuousAt Φ (t₀,E q₀) :=
    (hc.continuousOn (t₀,E q₀) ⟨htloc,hEW⟩).continuousAt
      ((isOpen_Ioo.prod hWo).mem_nhds ⟨htloc,hEW⟩)
  have hEp : ContinuousAt (fun p : State × ℝ => E p.1) (q₀,t₀) := by
    simpa only [Function.comp_def] using hE.comp_of_eq continuousAt_fst rfl
  have hpair : ContinuousAt (fun p : State × ℝ => (p.2,E p.1)) (q₀,t₀) :=
    continuousAt_snd.prodMk hEp
  have hcomp : ContinuousAt (fun p : State × ℝ => Φ (p.2,E p.1)) (q₀,t₀) := by
    simpa only [Function.comp_def] using hΦ.comp_of_eq hpair rfl
  have hqV : ∀ᶠ p : State × ℝ in 𝓝 (q₀,t₀), p.1 ∈ V :=
    continuousAt_fst.preimage_mem_nhds (hVo.mem_nhds hq₀)
  have hqW : ∀ᶠ p : State × ℝ in 𝓝 (q₀,t₀), E p.1 ∈ W :=
    hEp.preimage_mem_nhds (hWo.mem_nhds hEW)
  have htI : ∀ᶠ p : State × ℝ in 𝓝 (q₀,t₀), p.2 ∈ Ioo a b :=
    continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht₀)
  have htL : ∀ᶠ p : State × ℝ in 𝓝 (q₀,t₀),
      p.2 ∈ Ioo (t₀-ε) (t₀+ε) :=
    continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds htloc)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hqV,hqW,htI,htL] with p hpV hpW hpI hpL
  -- Re-anchor at the actual time t0, on the actual common open interval.
  exact hu (E p.1) hpW (ψ p.1) (Ioo a b) isOpen_Ioo isPreconnected_Ioo
    ht₀ rfl (hode p.1 hpV) ⟨hpI,hpL⟩

/-- Finite-subcover/tube argument, implemented by the actual compactness theorem.
Only joint continuity AT the reference axis is required. -/
theorem compact_reference_uniform {F : Type*} [NormedAddCommGroup F]
    {f : State × ℝ → F} {q₀ : State} {K : Set ℝ} (hK : IsCompact K)
    (haxis : ∀ t ∈ K, ContinuousAt f (q₀,t)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 q₀, ∀ t ∈ K, ‖f (q,t)-f (q₀,t)‖ < δ := by
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  have hr : ContinuousAt (fun p : State × ℝ => f (q₀,p.2)) (q₀,t) :=
    by simpa only [Function.comp_def] using
      (haxis t ht).comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl
  have hc := ((haxis t ht).sub hr).norm
  have hsmall : Iio δ ∈ 𝓝 (‖f (q₀,t)-f (q₀,t)‖) := by
    simpa using (Iio_mem_nhds hδ : Iio δ ∈ 𝓝 (0 : ℝ))
  exact hc.preimage_mem_nhds hsmall

/-- Integrability is an explicit, prior input here. It is proved from each actual
trajectory below, before integral_sub is used. No totalized-zero integral argument. -/
theorem reference_integral_continuousAt
    {a b : ℝ} {V : Set State} {q₀ : State} {ρ : State → ℝ → ℝ}
    (hVo : IsOpen V) (hq₀ : q₀ ∈ V)
    (hInt : ∀ q ∈ V, IntervalIntegrable (ρ q) volume a b)
    (haxis : ∀ t ∈ uIcc a b,
      ContinuousAt (fun p : State × ℝ => ρ p.1 p.2) (q₀,t)) :
    ContinuousAt (fun q => ∫ t in a..b, ρ q t) q₀ := by
  change Tendsto _ (𝓝 q₀) (𝓝 _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (|b-a|+1)
  have hden : 0 < |b-a|+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδε : δ*(|b-a|+1) = ε := by
    dsimp [δ]
    exact div_mul_cancel₀ ε (ne_of_gt hden)
  have hu := compact_reference_uniform isCompact_uIcc haxis hδ
  filter_upwards [hVo.mem_nhds hq₀,hu] with q hq hbound
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hInt q hq) (hInt q₀ hq₀),
    ← Real.norm_eq_abs]
  have hb : ‖∫ t in a..b, ρ q t-ρ q₀ t‖ ≤ δ*|b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      (hbound t (uIoc_subset_uIcc ht)).le
  nlinarith

/-- The two stored actual fields. No orthonormality/unit condition is built in. -/
def stateScreen (q : State) (i : Fin 2) : E4 := if i = 0 then q.2.1 else q.2.2

/-- ACTUAL parent Riemann contraction of the actual position/velocity/fields. -/
noncomputable def stateTidal (q : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => metric.g q.1.1 (stateScreen q i)
    (metric.riem q.1.1 (stateScreen q j) q.1.2 q.1.2)

theorem stateTidal_continuousAt {q : State} (hq : q ∈ stateDomain) :
    ContinuousAt stateTidal q := by
  have hz : ContinuousAt (fun q : State => q.1.1) q :=
    continuousAt_fst.comp continuousAt_fst
  have hv : ContinuousAt (fun q : State => q.1.2) q :=
    continuousAt_snd.comp continuousAt_fst
  have he (i : Fin 2) : ContinuousAt (fun q : State => stateScreen q i) q := by
    fin_cases i
    · simpa [stateScreen, Function.comp_def] using
        (continuousAt_fst.comp continuousAt_snd :
          ContinuousAt (fun q : State => q.2.1) q)
    · simpa [stateScreen, Function.comp_def] using
        (continuousAt_snd.comp continuousAt_snd :
          ContinuousAt (fun q : State => q.2.2) q)
  have hΓ0 : ContinuousAt metric.Γ q.1.1 := (metric.differentiableAt_Γ hq.1.1).continuousAt
  have hD0 : ContinuousAt (fderiv ℝ metric.Γ) q.1.1 := metric.continuousAt_fderiv_Γ hq.1.1
  have hg0 : ContinuousAt metric.g q.1.1 := (metric.contDiffAt_g hq.1.1).continuousAt
  have hΓ : ContinuousAt (fun r : State => metric.Γ r.1.1) q := by
    simpa only [Function.comp_def] using hΓ0.comp_of_eq hz rfl
  have hD : ContinuousAt (fun r : State => fderiv ℝ metric.Γ r.1.1) q := by
    simpa only [Function.comp_def] using hD0.comp_of_eq hz rfl
  have hg : ContinuousAt (fun r : State => metric.g r.1.1) q := by
    simpa only [Function.comp_def] using hg0.comp_of_eq hz rfl
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hR := ((((hD.clm_apply (he j)).clm_apply hv).clm_apply hv).sub
    (((hD.clm_apply hv).clm_apply (he j)).clm_apply hv)).add
      ((hΓ.clm_apply (he j)).clm_apply ((hΓ.clm_apply hv).clm_apply hv)) |>.sub
      ((hΓ.clm_apply hv).clm_apply ((hΓ.clm_apply (he j)).clm_apply hv))
  simpa only [stateTidal,LorentzMetric.riem,Function.comp_def,Pi.sub_apply,Pi.add_apply] using (hg.clm_apply (he i)).clm_apply hR

noncomputable def actualK (ψ : State → ℝ → State) (q : State) (t : ℝ) :=
  stateTidal (ψ q t)

/-- This is derived sectionwise from the actual ODE and actual domain membership. -/
theorem actualK_continuousOn {a b A B : ℝ} {V : Set State}
    {ψ : State → ℝ → State}
    (hmem : ∀ q ∈ V, ∀ t ∈ Icc a b, ψ q t ∈ stateDomain)
    (hode : ∀ q ∈ V, ∀ t ∈ Ioo a b,
      HasDerivAt (ψ q) (field (ψ q t)) t)
    (hwindow : uIcc A B ⊆ Ioo a b) {q : State} (hq : q ∈ V) :
    ContinuousOn (actualK ψ q) (uIcc A B) := by
  intro t ht
  exact ((stateTidal_continuousAt
    (hmem q hq t (Ioo_subset_Icc_self (hwindow ht)))).comp
      (hode q hq t (hwindow ht)).continuousAt).continuousWithinAt

theorem indexIntegrand_continuous :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ ×
      ((Fin 2 → ℝ) × (Fin 2 → ℝ)) => indexIntegrand p.1 p.2.1 p.2.2) := by
  unfold indexIntegrand Matrix.mulVec dotProduct
  fun_prop

theorem actual_index_integrable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {w w' : ℝ → Fin 2 → ℝ} {A B : ℝ}
    (hK : ContinuousOn K (uIcc A B)) (hw : Continuous w) (hp : Continuous w') :
    IntervalIntegrable (fun t => indexIntegrand (K t) (w t) (w' t)) volume A B :=
  (indexIntegrand_continuous.comp_continuousOn
    (hK.prodMk (hw.continuousOn.prodMk hp.continuousOn))).intervalIntegrable

theorem indexForm_continuousAt_of_reference_axis
    {V : Set State} {q₀ : State} {K : State → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {w w' : ℝ → Fin 2 → ℝ} {A B : ℝ}
    (hVo : IsOpen V) (hq₀ : q₀ ∈ V)
    (hsection : ∀ q ∈ V, ContinuousOn (K q) (uIcc A B))
    (haxis : ∀ t ∈ uIcc A B,
      ContinuousAt (fun p : State × ℝ => K p.1 p.2) (q₀,t))
    (hw : Continuous w) (hp : Continuous w') :
    ContinuousAt (fun q => indexForm (K q) w w' A B) q₀ := by
  apply reference_integral_continuousAt hVo hq₀
  · exact fun q hq => actual_index_integrable (hsection q hq) hw hp
  · intro t ht
    exact indexIntegrand_continuous.continuousAt.comp ((haxis t ht).prodMk
      ((hw.continuousAt.comp continuousAt_snd).prodMk
        (hp.continuousAt.comp continuousAt_snd)))

/-- The ORIGINAL prescribed cutoff/frequency/coefficients and window. -/
noncomputable def presetSixQ (ψ : State → ℝ → State) (q : State) : ℝ :=
  rotatingSixCoefficients ⬝ᵥ
    (tidalSixMatrix (actualK ψ q) (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ rotatingSixCoefficients)

theorem presetSixQ_eq_actual_index {ψ : State → ℝ → State} {q : State}
    (hK : ContinuousOn (actualK ψ q) (uIcc 9 (pulseLength+11))) :
    presetSixQ ψ q = indexForm (actualK ψ q) targetTrial targetTrialPrime
      9 (pulseLength+11) := by
  unfold presetSixQ
  rw [tidalSixMatrix_quadratic (tidalUnitRampCutoff_contDiff pulseLength)
    hK (2*(pulseLength+2)) rotatingSixCoefficients]
  rw [show finiteTestField (tidalSixBasis (tidalUnitRampCutoff pulseLength)
      9 (pulseLength+11) (2*(pulseLength+2))) rotatingSixCoefficients = targetTrial
        from funext targetSixTrial_eq,
    show finiteTestField (tidalSixBasisPrime (tidalUnitRampCutoff pulseLength)
      (deriv (tidalUnitRampCutoff pulseLength)) 9 (pulseLength+11)
        (2*(pulseLength+2))) rotatingSixCoefficients = targetTrialPrime
        from funext targetSixTrialPrime_eq]

/-- Exact actual-parent/OpenMetric/C2 dictionary; no curvature-model surrogate. -/
theorem canonical_stateTidal (s : ℝ) :
    stateTidal (canonical s) = spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) s := by
  change stateTidal (canonical s) = spacetime.tidalA nullLine
    (nullScreenField collarWarp collarWarp_contDiff warpLower) s
  ext i j
  simp only [LorentzSpacetime.tidalA, LorentzSpacetime.gA, LorentzSpacetime.riemA,
    spacetime, Tube.spacetime, OpenMetric.spacetime_met, OpenMetric.chartAt_apply,
    OpenMetric.spacetime_vel, stateTidal, stateScreen, canonical, pack]
  fin_cases i <;> fin_cases j <;> rfl

theorem canonical_stateTidal_eq_target {s : ℝ} (hs : 9 ≤ s) :
    stateTidal (canonical s) = targetK s := by
  rw [canonical_stateTidal]
  exact nullLine_tidalA_eq_target hs

/-- Only equality on the tested compact interval is used. ψ(q0,·) is NOT
silently identified with the canonical curve outside its actual legal window. -/
theorem canonical_family_reference_margin {ψ : State → ℝ → State}
    (href : ∀ t ∈ Icc (-1 : ℝ) (pulseLength+12),
      ψ (canonical 0) t = canonical t)
    (hK : ContinuousOn (actualK ψ (canonical 0)) (uIcc 9 (pulseLength+11))) :
    presetSixQ ψ (canonical 0) < -1/2 := by
  have hab : (9 : ℝ) ≤ pulseLength+11 := by
    unfold pulseLength
    nlinarith [Real.pi_pos]
  rw [presetSixQ_eq_actual_index hK]
  have hEq : indexForm (actualK ψ (canonical 0)) targetTrial targetTrialPrime
      9 (pulseLength+11) = indexForm targetK targetTrial targetTrialPrime
        9 (pulseLength+11) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 9 (pulseLength+11) := by rwa [uIcc_of_le hab] at ht
    have hlegal : t ∈ Icc (-1 : ℝ) (pulseLength+12) := by
      constructor <;> linarith [ht'.1,ht'.2]
    have hk : actualK ψ (canonical 0) t = targetK t := by
      change stateTidal (ψ (canonical 0) t) = targetK t
      rw [href t hlegal]
      exact canonical_stateTidal_eq_target ht'.1
    exact congrArg (fun M => indexIntegrand M (targetTrial t) (targetTrialPrime t)) hk
  rw [hEq]
  exact targetTrial_index_margin

/-- Entire reference stability construction from the actual previously produced
family. No family/joint/uniform/negative provider is an input of this theorem. -/
theorem exists_canonical_stable_six_family :
    ∃ V : Set State, IsOpen V ∧ canonical 0 ∈ V ∧ V ⊆ stateDomain ∧
      ∃ ψ : State → ℝ → State,
        (∀ q ∈ V, ψ q 0 = q ∧
          (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), ψ q t ∈ stateDomain) ∧
          ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12),
            HasDerivAt (ψ q) (field (ψ q t)) t) ∧
        (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12),
          ContDiffAt ℝ (⊤ : ℕ∞) (fun q => ψ q t) (canonical 0)) ∧
        (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), ψ (canonical 0) t = canonical t) ∧
        (∀ t ∈ Icc (0 : ℝ) (pulseLength+11),
          ContinuousAt (fun p : State × ℝ => ψ p.1 p.2) (canonical 0,t)) ∧
        (∀ δ > (0 : ℝ), ∀ᶠ q in 𝓝 (canonical 0),
          ∀ t ∈ Icc 9 (pulseLength+11), ‖ψ q t-canonical t‖ < δ) ∧
        (∀ δ > (0 : ℝ), ∀ᶠ q in 𝓝 (canonical 0),
          ∀ t ∈ Icc 9 (pulseLength+11),
            ‖actualK ψ q t-stateTidal (canonical t)‖ < δ) ∧
        (∀ q ∈ V, IntervalIntegrable
          (fun t => indexIntegrand (actualK ψ q t) (targetTrial t) (targetTrialPrime t))
          volume 9 (pulseLength+11)) ∧
        ContinuousAt (presetSixQ ψ) (canonical 0) ∧
        ∀ q ∈ V, presetSixQ ψ q < -1/4 := by
  obtain ⟨V₀,hV₀o,hq₀,hV₀dom,ψ,hsol,hdata,href⟩ := canonical_common_window_family
  have hmem := fun q hq => (hsol q hq).2.1
  have hode := fun q hq => (hsol q hq).2.2
  have haxis : ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12),
      ContinuousAt (fun p : State × ℝ => ψ p.1 p.2) (canonical 0,t) := by
    intro t ht
    exact reference_axis_joint_continuous hV₀o hq₀ hmem hode
      (fun s hs => (hdata s hs).continuousAt) ht
  have hab : (9 : ℝ) ≤ pulseLength+11 := by
    unfold pulseLength
    nlinarith [Real.pi_pos]
  have htest : uIcc 9 (pulseLength+11) ⊆ Ioo (-1 : ℝ) (pulseLength+12) := by
    rw [uIcc_of_le hab]
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hKsection : ∀ q ∈ V₀,
      ContinuousOn (actualK ψ q) (uIcc 9 (pulseLength+11)) :=
    fun q hq => actualK_continuousOn hmem hode htest hq
  have hKaxis : ∀ t ∈ uIcc 9 (pulseLength+11),
      ContinuousAt (fun p : State × ℝ => actualK ψ p.1 p.2) (canonical 0,t) := by
    intro t ht
    simpa only [actualK,Function.comp_def] using
      (stateTidal_continuousAt
        (hmem _ hq₀ t (Ioo_subset_Icc_self (htest ht)))).comp_of_eq (haxis t (htest ht)) rfl
  have hInt : ∀ q ∈ V₀, IntervalIntegrable
      (fun t => indexIntegrand (actualK ψ q t) (targetTrial t) (targetTrialPrime t))
      volume 9 (pulseLength+11) := fun q hq => actual_index_integrable
        (hKsection q hq) targetTrial_continuous targetTrialPrime_continuous
  have hI : ContinuousAt (fun q => indexForm (actualK ψ q) targetTrial targetTrialPrime
      9 (pulseLength+11)) (canonical 0) :=
    indexForm_continuousAt_of_reference_axis hV₀o hq₀ hKsection hKaxis
      targetTrial_continuous targetTrialPrime_continuous
  have hQ : ContinuousAt (presetSixQ ψ) (canonical 0) := by
    apply hI.congr_of_eventuallyEq
    filter_upwards [hV₀o.mem_nhds hq₀] with q hq
    exact presetSixQ_eq_actual_index (hKsection q hq)
  have hmargin := canonical_family_reference_margin href (hKsection _ hq₀)
  have hneg : {q | presetSixQ ψ q < -1/4} ∈ 𝓝 (canonical 0) :=
    hQ.preimage_mem_nhds (Iio_mem_nhds (by linarith : presetSixQ ψ (canonical 0) < -1/4))
  obtain ⟨N,hNsub,hNo,hqN⟩ := mem_nhds_iff.mp hneg
  refine ⟨V₀ ∩ N,hV₀o.inter hNo,⟨hq₀,hqN⟩,
    fun q hq => hV₀dom hq.1,ψ,fun q hq => hsol q hq.1,hdata,href,?_,?_,?_,
    fun q hq => hInt q hq.1,hQ,fun q hq => hNsub hq.2⟩
  · intro t ht
    exact haxis t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro δ hδ
    have hu := compact_reference_uniform isCompact_Icc
      (fun t ht => haxis t (htest (by rwa [uIcc_of_le hab]))) hδ
    filter_upwards [hu] with q hq
    intro t ht
    simpa only [href t ⟨by linarith [ht.1],by linarith [ht.2]⟩] using hq t ht
  · intro δ hδ
    have hu := compact_reference_uniform isCompact_Icc
      (fun t ht => hKaxis t (by rwa [uIcc_of_le hab])) hδ
    filter_upwards [hu] with q hq
    intro t ht
    simpa only [actualK,href t ⟨by linarith [ht.1],by linarith [ht.2]⟩] using hq t ht

/-!
The consumer must still construct actual normalized initial screen fields, then
identify the prescribed actual parallel fields with this family on its legal window.
An arbitrary augmented state is not automatically a geometric frame. A normalized
unit timelike curve has norm -λ², so the third normal is completed on the original
unit curve after positive affine transfer, without an invariant-plane assumption.
The actual inner-collar gate endpoint and same-spacetime smooth H bridges are
separate proved interfaces; ALL N and the strict instance require this stability
result to be connected to those interfaces through the actual initial-screen lift.
-/

end SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
