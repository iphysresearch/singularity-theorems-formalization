import SingularityLab.Geometry.C2CompactFamily
import SingularityLab.Geometry.C2PhaseVariation

/-!
# SG-22 D: whole-`J` actual variations, realization of any Jacobi field, endpoint derivatives

For the compact-segment family `famC` of `C2CompactFamily`:

* `LocRep.variation`: at any `LocRep` time and any output chart, the actual variation field of
  `s ↦ C (zc s)` is an SG-20 Jacobi field there, and its chart reading / the reading of its actual
  covariant derivative are the actual initial-value derivative `(W,Z)` of the phase reading of the
  same family and `Z + Γ(x,v)W` (fresh SG-21 output-chart flow + `variationJacobi_of_flow` +
  chain rule; germ identifications).
* `variationProps_of`, `realizationProps_of` (exact affine path + SG-20 `IsJacobiAlong.eqOn₂`),
  `endpointProps_of` (direction path `z₀ + s h` + `eqOn₂`).
* `compact_segment`: the SG-22 main target `SG22Spec.CompactSegment S` for every `S`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}

theorem rep_congr_point {e : OpenPartialHomeomorph X E} {γ γ' : ℝ → X} {V : ℝ → E} {t : ℝ}
    (h : γ t = γ' t) : rep e γ V t = rep e γ' V t := by
  simp only [rep, h]

/-- **Actual variation at one time in one output chart.** -/
theorem LocRep.variation {t₁ : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ t₁ z₁)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hs : S.famC e₀ t₀ z₁ t₁ ∈ e.source)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ))
    (hzc0 : zc 0 = z₁) :
    S.JacobiAt (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ ∧
    HasDerivAt (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁)
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)) 0 ∧
    rep e (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ =
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).1 ∧
    rep e (S.famC e₀ t₀ z₁)
        (S.covDA (S.famC e₀ t₀ z₁) (varField fun s => S.famC e₀ t₀ (zc s))) t₁ =
      (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).2 +
        (S.metric e he).Γ (phaseRead e (S.famC e₀ t₀) z₁ t₁).1
          (phaseRead e (S.famC e₀ t₀) z₁ t₁).2
          (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ (deriv zc 0)).1 := by
  subst hzc0
  obtain ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, hκε, hU', hz₁U', hwC, hrep⟩ :=
    hL.outFlow he hs
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hzcc : ContinuousAt zc 0 := hzc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0δ)
  obtain ⟨δ', hδ', hle, hδ'U⟩ : ∃ δ' > (0 : ℝ), δ' ≤ δ ∧ ∀ s ∈ Ioo (-δ') δ', zc s ∈ U' := by
    have hN : zc ⁻¹' U' ∈ 𝓝 (0 : ℝ) := hzcc.preimage_mem_nhds (hU'.mem_nhds hz₁U')
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨min r δ, lt_min hr hδ, min_le_right _ _, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left r δ]
  have hzc'W : ∀ s ∈ Ioo (-δ') δ', phaseRead e (S.famC e₀ t₀) (zc s) t₁ ∈ W' :=
    fun s hs => (hrep (zc s) (hδ'U s hs)).1
  have hzc'C : ContDiffOn ℝ 1 (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁) (Ioo (-δ') δ') :=
    hwC.comp (hzc.mono (Ioo_subset_Ioo (by linarith) hle)) fun s hs => hδ'U s hs
  obtain ⟨-, hjac, -, hrep0, hcov0, -⟩ :=
    variationJacobi_of_flow (S := S) hΦ' hY hY0 hYd hδ' hzc'W hzc'C
  have ht₁K : t₁ ∈ Ioo (t₁ - κ) (t₁ + κ) := ⟨by linarith, by linarith⟩
  have hKsub : Ioo (t₁ - κ) (t₁ + κ) ⊆ Ioo (t₁ - ε') (t₁ + ε') :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have h0δ' : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith, hδ'⟩
  have hFG : ∀ s ∈ Ioo (-δ') δ', ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ),
      S.famC e₀ t₀ (zc s) τ = phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁) τ :=
    fun s hs τ hτ => ((hrep (zc s) (hδ'U s hs)).2 τ hτ).2.2.2
  have hvar : ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ),
      varField (E := E) (fun s => S.famC e₀ t₀ (zc s)) τ =
        varField (fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁)) τ := by
    intro τ hτ
    show vel (E := E) (fun s => S.famC e₀ t₀ (zc s) τ) 0 =
      vel (fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁) τ) 0
    exact vel_congr_curve
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0δ') fun s hs => hFG s hs τ hτ)
  have hcur : EqOn (phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁))
      (S.famC e₀ t₀ (zc 0)) (Ioo (t₁ - κ) (t₁ + κ)) := fun τ hτ =>
    (hFG 0 h0δ' τ hτ).symm
  have hcurev : phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁) =ᶠ[𝓝 t₁]
      S.famC e₀ t₀ (zc 0) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₁K) hcur
  have hvarev : (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁))
      =ᶠ[𝓝 t₁] (varField fun s => S.famC e₀ t₀ (zc s)) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₁K) fun τ hτ => (hvar τ hτ).symm
  have hjacK : S.IsJacobiAlong (S.famC e₀ t₀ (zc 0))
      (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁))
      (Ioo (t₁ - κ) (t₁ + κ)) :=
    isJacobiAlong_congr_curve isOpen_Ioo hcur fun τ hτ => hjac τ (hKsub hτ)
  have hz1d : HasFDerivAt (fun z => phaseRead e (S.famC e₀ t₀) z t₁)
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0)) (zc 0) :=
    ((hwC.contDiffAt (hU'.mem_nhds hz₁U')).differentiableAt (by norm_num)).hasFDerivAt
  have hzcd : HasDerivAt zc (deriv zc 0) 0 :=
    ((hzc.contDiffAt (isOpen_Ioo.mem_nhds h0δ)).differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasDerivAt (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁)
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0) (deriv zc 0)) 0 :=
    hz1d.comp_hasDerivAt 0 hzcd
  have hd' : deriv (fun s => phaseRead e (S.famC e₀ t₀) (zc s) t₁) 0 =
      fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) (zc 0) (deriv zc 0) := hcomp.deriv
  have hpt : phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁) t₁ =
      S.famC e₀ t₀ (zc 0) t₁ := hcur ht₁K
  refine ⟨JacobiAt.congr S hvarev (hjacK t₁ ht₁K), hcomp, ?_, ?_⟩
  · have h := hrep0
    rw [hd'] at h
    simp only [rep] at h ⊢
    rw [hvar t₁ ht₁K, ← hpt]
    exact h

  · have hcov : S.covDA (S.famC e₀ t₀ (zc 0)) (varField fun s => S.famC e₀ t₀ (zc s)) t₁ =
        S.covDA (phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc 0) t₁))
          (varField fun s => phaseCurve e Φ' (phaseRead e (S.famC e₀ t₀) (zc s) t₁)) t₁ := by
      rw [covDA_congr_curve hcurev.symm, S.covDA_congr hvarev.symm]
    have h := hcov0
    rw [hd'] at h
    simp only [rep] at h ⊢
    rw [hcov, ← hpt]
    exact h

theorem fderiv_eq_id_of_eqOn {V : Set (E × E)} (hV : IsOpen V) {f : E × E → E × E}
    (hf : ∀ z ∈ V, f z = z) {z₀ : E × E} (hz₀ : z₀ ∈ V) :
    fderiv ℝ f z₀ = ContinuousLinearMap.id ℝ (E × E) := by
  have hev : f =ᶠ[𝓝 z₀] id := Filter.mem_of_superset (hV.mem_nhds hz₀) fun z hz => hf z hz
  rw [hev.fderiv_eq, fderiv_id]

theorem variationProps_of {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)}
    (hloc : ∀ t ∈ Ioo L R, ∀ z ∈ V, S.LocRep (chartAt E (γ t₀)) t₀ t z)
    (hF : SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)) :
    SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  obtain ⟨-, -, -, hVo, -, hz₀V, hslice, ⟨η, hη, hηJ, -⟩, hcent, -, hread, -, -⟩ := hF
  intro zc δ hδ hzcV hzc hzc0
  have ht₀J : t₀ ∈ Ioo L R := hηJ ⟨by linarith, by linarith⟩
  have hcev : ∀ t ∈ Ioo L R,
      S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 γ t₀) =ᶠ[𝓝 t] γ := fun t ht =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => (hcent s hs).1
  have hvar := fun (t : ℝ) (ht : t ∈ Ioo L R) (e : OpenPartialHomeomorph X E)
      (he : e ∈ atlas E X) (hte : γ t ∈ e.source) =>
    LocRep.variation (hloc t ht _ hz₀V) he (by rw [(hcent t ht).1]; exact hte) hδ hzc hzc0
  have hjacC : S.IsJacobiAlong (S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 γ t₀))
      (varField fun s => S.famC (chartAt E (γ t₀)) t₀ (zc s)) (Ioo L R) := fun t ht =>
    (hvar t ht (chartAt E (γ t)) (chart_mem_atlas E (γ t)) (mem_chart_source E (γ t))).1
  have hid : fderiv ℝ (fun q => phaseRead (chartAt E (γ t₀)) (S.famC (chartAt E (γ t₀)) t₀) q t₀)
      (SG22Spec.z0 γ t₀) = ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_eq_id_of_eqOn hVo (fun z hz => (hslice z hz).2.2.1) hz₀V
  have hγ₀ : γ t₀ ∈ (chartAt E (γ t₀)).source := mem_chart_source E (γ t₀)
  have hpt₀ : S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 γ t₀) t₀ = γ t₀ := (hcent t₀ ht₀J).1
  obtain ⟨-, -, hW₀, hZ₀⟩ := hvar t₀ ht₀J (chartAt E (γ t₀)) (chart_mem_atlas E (γ t₀)) hγ₀
  rw [hid, ContinuousLinearMap.id_apply] at hW₀ hZ₀
  rw [(hslice _ hz₀V).2.2.1] at hZ₀
  have hrep_self : ∀ W : ℝ → E,
      rep (chartAt E (γ t₀)) (S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 γ t₀)) W t₀ = W t₀ := by
    intro W
    simp only [rep, hpt₀, trD_self hγ₀]
    rfl
  rw [hrep_self] at hW₀ hZ₀
  refine ⟨fun s hs => (hslice (zc s) (hzcV s hs)).1, fun t ht => by rw [hzc0]; exact (hcent t ht).1,
    ?_, isJacobiAlong_congr_curve isOpen_Ioo (fun t ht => (hcent t ht).1) hjacC, hW₀, ?_, ?_⟩
  · intro e he s hs t ht hst
    have h1 := hread e he (t, zc s) ⟨ht, hzcV s hs⟩ hst
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.2, zc q.1)) (s, t) :=
      contDiffAt_snd.prodMk ((hzc.contDiffAt (isOpen_Ioo.mem_nhds hs)).comp _ contDiffAt_fst)
    exact contDiffAt_comp_of_eq h1 h2 rfl
  · rw [← covDA_congr_curve (hcev t₀ ht₀J)]
    exact hZ₀
  · intro e he t ht hte
    obtain ⟨-, hd, hW, hZ⟩ := hvar t ht e he hte
    have hpt : S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 γ t₀) t = γ t := (hcent t ht).1
    have hpr : phaseRead e (S.famC (chartAt E (γ t₀)) t₀) (SG22Spec.z0 γ t₀) t =
        (e (γ t), deriv (fun τ => e (γ τ)) t) :=
      phaseRead_congr_nhds (C' := fun (_ : Unit) => γ) (q' := ()) e (hcev t ht)
    refine ⟨hd, by rw [← rep_congr_point hpt]; exact hW, ?_⟩
    rw [hpr] at hZ
    simp only [rep] at hZ ⊢
    rw [hpt] at hZ
    rw [← covDA_congr_curve (hcev t ht)]
    exact hZ



theorem realizationProps_of {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)}
    (hγ : S.IsSpacetimeGeodesic γ I)
    (hF : SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀))
    (hVP : SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)) :
    SG22Spec.RealizationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  obtain ⟨-, -, hJI, hVo, -, hz₀V, hslice, ⟨η, hη, hηJ, -⟩, hcent, -, -, -, -⟩ := hF
  intro J₀ hJ₀
  have ht₀J : t₀ ∈ Ioo L R := hηJ ⟨by linarith, by linarith⟩
  set zc := SG22Spec.jacPath S γ t₀ J₀ with hzc_def
  have hzcd : ∀ s, HasDerivAt zc (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ
      (SG22Spec.z0 (E := E) γ t₀).1 (SG22Spec.z0 (E := E) γ t₀).2 (J₀ t₀)) s := fun s =>
    (((hasDerivAt_id s).smul_const (J₀ t₀)).const_add _).prodMk
      (((hasDerivAt_id s).smul_const _).const_add _) |>.congr_deriv (by simp)
  have hzcc : Continuous zc := continuous_iff_continuousAt.2 fun s => (hzcd s).continuousAt
  have hzc0 : zc 0 = SG22Spec.z0 γ t₀ := by simp [hzc_def, SG22Spec.jacPath]
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
    have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hzcc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hzc0]; exact hz₀V))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := by
    have : ContDiff ℝ 1 zc :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact this.contDiffOn
  obtain ⟨hgeo, hcentF, -, hjac, hv0, hc0, -⟩ := hVP zc δ hδ hδV hzcC hzc0
  rw [(hzcd 0).deriv] at hv0 hc0
  simp only [sub_add_cancel] at hc0
  have hJ₀J : S.IsJacobiAlong γ J₀ (Ioo L R) := fun t ht => hJ₀ t (hJI ht)
  have heq := IsJacobiAlong.eqOn₂ S hγ isOpen_Ioo isPreconnected_Ioo hJI hjac hJ₀J ht₀J hv0 hc0
  exact ⟨δ, hδ, hδV, hgeo, fun s hs => (hslice (zc s) (hδV s hs)).2.2.1, hcentF, hjac,
    fun t ht => heq ht⟩

theorem endpointProps_of {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀I : t₀ ∈ I) (hab : a ≤ b)
    (hF : SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀))
    (hVP : SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)) :
    SG22Spec.EndpointProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  obtain ⟨hLa, hbR, hJI, hVo, -, hz₀V, -, ⟨η, hη, hηJ, -⟩, hcent, hcont, hread, -, -⟩ := hF
  refine ⟨fun h => S.exists_jacobiAlong hγ ht₀I h.1 _, fun ea hea eb heb ha hb => ?_⟩
  set C := S.famC (chartAt E (γ t₀)) t₀ with hC_def
  set z₀ := SG22Spec.z0 (E := E) γ t₀ with hz₀_def
  have ht₀J : t₀ ∈ Ioo L R := hηJ ⟨by linarith, by linarith⟩
  have haJ : a ∈ Ioo L R := ⟨hLa, by linarith⟩
  have hbJ : b ∈ Ioo L R := ⟨by linarith, hbR⟩
  have hslc : ∀ r ∈ Ioo L R, ContinuousOn (fun z => C z r) V := fun r hr =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hr, hz⟩
  set V₁ := V ∩ (fun z => C z a) ⁻¹' ea.source with hV₁_def
  have hV₁ : IsOpen V₁ := (hslc a haJ).isOpen_inter_preimage hVo ea.open_source
  set V' := V₁ ∩ (fun z => C z b) ⁻¹' eb.source with hV'_def
  have hV' : IsOpen V' :=
    ((hslc b hbJ).mono inter_subset_left).isOpen_inter_preimage hV₁ eb.open_source
  have hz₀V' : z₀ ∈ V' := ⟨⟨hz₀V, by show C z₀ a ∈ ea.source; rw [(hcent a haJ).1]; exact ha⟩,
    by show C z₀ b ∈ eb.source; rw [(hcent b hbJ).1]; exact hb⟩
  have hra : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => phaseRead ea C z a) z := fun z hz =>
    contDiffAt_comp_of_eq (hread ea hea (a, z) ⟨haJ, hz.1.1⟩ hz.1.2)
      (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hrb : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => phaseRead eb C z b) z := fun z hz =>
    contDiffAt_comp_of_eq (hread eb heb (b, z) ⟨hbJ, hz.1.1⟩ hz.2)
      (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hEP : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => (phaseRead ea C z a, phaseRead eb C z b)) z :=
    fun z hz => (hra z hz).prodMk (hrb z hz)
  have hEn : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => (ea (C z a), eb (C z b))) z :=
    fun z hz => (hra z hz).fst.prodMk (hrb z hz).fst
  have hda : HasFDerivAt (fun z => phaseRead ea C z a) (fderiv ℝ (fun z => phaseRead ea C z a) z₀)
      z₀ := ((hra z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt
  have hdb : HasFDerivAt (fun z => phaseRead eb C z b) (fderiv ℝ (fun z => phaseRead eb C z b) z₀)
      z₀ := ((hrb z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt
  have hdEP := hda.prodMk hdb
  have hdEn : HasFDerivAt (fun z => (ea (C z a), eb (C z b)))
      (((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (fun z => phaseRead ea C z a) z₀)).prod
        ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (fun z => phaseRead eb C z b) z₀))) z₀ :=
    hda.fst.prodMk hdb.fst

  -- the derivative formulas through the actual variation of `s ↦ z₀ + s h`
  have key : ∀ (h : E × E) (Jh : ℝ → E), S.IsJacobiAlong γ Jh (Ioo L R) → Jh t₀ = h.1 →
      S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ z₀.1 z₀.2 h.1 →
      fderiv ℝ (fun z => phaseRead ea C z a) z₀ h = (rep ea γ Jh a, rep ea γ (S.covDA γ Jh) a -
          (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ Jh a)) ∧
      fderiv ℝ (fun z => phaseRead eb C z b) z₀ h = (rep eb γ Jh b, rep eb γ (S.covDA γ Jh) b -
          (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ Jh b)) := by
    intro h Jh hJh hJh0 hJhc
    set zc : ℝ → E × E := fun s => z₀ + s • h with hzc_def
    have hzcd : ∀ s, HasDerivAt zc h s := fun s =>
      ((hasDerivAt_id s).smul_const h).const_add z₀ |>.congr_deriv (by simp)
    have hzc0 : zc 0 = z₀ := by simp [hzc_def]
    obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
      have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        (hzcd 0).continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hzc0]; exact hz₀V))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨δ, hδ, fun s hs => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hs
    have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    obtain ⟨-, -, -, hjac, hv0, hc0, hout⟩ := hVP zc δ hδ hδV hzcC hzc0
    rw [(hzcd 0).deriv] at hv0 hc0 hout
    have heq := IsJacobiAlong.eqOn₂ S hγ isOpen_Ioo isPreconnected_Ioo hJI hjac hJh ht₀J
      (hv0.trans hJh0.symm) (hc0.trans hJhc.symm)
    have side : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (r : ℝ), r ∈ Ioo L R →
        γ r ∈ e.source → fderiv ℝ (fun z => phaseRead e C z r) z₀ h =
          (rep e γ Jh r, rep e γ (S.covDA γ Jh) r -
            (S.metric e he).Γ (e (γ r)) (deriv (fun τ => e (γ τ)) r) (rep e γ Jh r)) := by
      intro e he r hr hre
      obtain ⟨-, hW, hZ⟩ := hout e he r hr hre
      have hJr : rep e γ Jh r = rep e γ (varField fun s => C (zc s)) r := by
        simp only [rep, (heq hr).1]
      have hPr : rep e γ (S.covDA γ Jh) r =
          rep e γ (S.covDA γ (varField fun s => C (zc s))) r := by
        simp only [rep, (heq hr).2]
      rw [hJr, hPr, hW, hZ]
      exact Prod.ext rfl (add_sub_cancel_right _ _).symm

    exact ⟨side ea hea a haJ ha, side eb heb b hbJ hb⟩
  refine ⟨V', hV', hz₀V', inter_subset_left.trans inter_subset_left,
    fun z hz => ⟨hz.1.2, hz.2⟩, fun z hz => (hEn z hz).contDiffWithinAt,
    fun z hz => (hEP z hz).contDiffWithinAt,
    ((hEn z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt,
    ((hEP z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt, ?_, ?_⟩
  · intro h Jh hJh hJh0 hJhc
    obtain ⟨ka, kb⟩ := key h Jh hJh hJh0 hJhc
    rw [hdEn.fderiv, hdEP.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ka, kb, and_self]
  · intro J₀ hJ₀
    obtain ⟨ka, kb⟩ := key (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ z₀.1 z₀.2 (J₀ t₀)) J₀
      (fun t ht => hJ₀ t (hJI ht)) rfl (by simp only [sub_add_cancel])
    rw [hdEn.fderiv, hdEP.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ka, kb, and_self]

/-- **SG-22 main theorem**: the common family on any compact segment with whole-`J` Jacobi
realization and actual endpoint derivatives, for every actual `C²` space-time. -/
theorem compact_segment (S : LorentzSpacetimeC2 E X) : SG22Spec.CompactSegment S := by
  intro γ I a b t₀ hγ hab habI ht₀
  obtain ⟨L, R, V, -, hloc, -, hF⟩ := exists_compact (S := S) hγ hab habI ht₀
  have hVP := variationProps_of hloc hF
  exact ⟨L, R, V, S.famC (chartAt E (γ t₀)) t₀, hF, hVP, realizationProps_of hγ hF hVP,
    endpointProps_of hγ (habI ht₀) hab hF hVP⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
