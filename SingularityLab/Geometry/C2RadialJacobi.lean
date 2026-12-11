import SingularityLab.Geometry.C2RadialFamily

/-!
# SG-23 radial family: `RadialJacobiProps` (contract §3 items 4–5)

* `radialSlice_zero`: `F_0 = γ` (SG-19 maximal geodesic initial point).
* `radialP_zero`: `D_sU(0) = D_tV` from the actual `t`-derivative of the chart phase reading at
  `s = 0` (which is the initial phase `radialZeta`) and the symmetry of the actual `Γ`.
* `radial_readings_continuousAt`: the readings of `U`, `D_sU`, `W` are jointly continuous, being
  the partial `t`-derivative and the value of the jointly `C¹` chart phase reading.
* `radialJacobiProps`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1

theorem radialCurve_zero (t : ℝ) : S.radialCurve γ V t 0 = γ t :=
  (S.maxGeo_spec (γ t) (V t) 0).2.1

/-- At `s = 0` the chart phase reading of the radial family is the initial phase. -/
theorem phaseRead_radial_zero {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (hte : γ t ∈ e.source) :
    phaseRead e (S.radialCurve γ V) t 0 = radialZeta e γ V t := by
  obtain ⟨hdom, hγ0, hv0, hmax, -⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hsrc : S.radialVar γ V 0 t ∈ e.source := by rw [show S.radialVar γ V 0 t = γ t from hγ0]; exact hte
  have hW := rep_radialW (S := S) (γ := γ) (V := V) (t := t) (s := 0) hmax.1 hdom he hsrc
  simp only [phaseRead, radialZeta]
  refine Prod.ext ?_ ?_
  · show e (S.radialVar γ V 0 t) = e (γ t)
    rw [show S.radialVar γ V 0 t = γ t from hγ0]
  · show deriv (fun τ => e (S.radialCurve γ V t τ)) 0 = rep e γ V t
    rw [← hW]
    simp only [rep, radialW]
    rw [show S.radialCurve γ V t 0 = γ t from hγ0]
    rw [show vel (E := E) (S.radialCurve γ V t) 0 = V t from hv0]

variable (S)

/-- **`D_sU(0) = D_tV`**. -/
theorem radialP_zero (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hLR : Icc L R ⊆ I)
    (hbox : S.RadialBox γ V η L R) (hη : 0 < η) {t : ℝ} (ht : t ∈ Ioo L R) :
    S.radialP γ V t 0 = S.covDA γ V t := by
  set c := chartAt E (γ t) with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  have htI := hLR (Ioo_subset_Icc_self ht)
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have h0t : S.radialVar γ V 0 t = γ t := radialCurve_zero t
  have hsrc : S.radialVar γ V 0 t ∈ c.source := by rw [h0t]; exact htc
  have hD := (S.radial_variation_at hγ hV hLR hbox h0 ht hc hsrc).2
  -- the same derivative computed from the initial phase
  have hζ := (S.contDiffAt_radialZeta hγ hV hc htI htc).differentiableAt (by norm_num)
  have hev : (fun t' => phaseRead c (S.radialCurve γ V) t' 0) =ᶠ[𝓝 t] radialZeta c γ V := by
    filter_upwards [eventually_mem_source (hγ.continuousAt S htI) htc] with t' ht'
    exact phaseRead_radial_zero hc ht'
  have hD2 := hD.congr_of_eventuallyEq hev.symm
  have huniq := hD2.unique hζ.hasDerivAt
  -- components
  have hcomp := congrArg Prod.snd huniq
  have hcomp1 := congrArg Prod.fst huniq
  simp only at hcomp hcomp1
  have hderiv : deriv (radialZeta c γ V) t = (deriv (fun s => c (γ s)) t, deriv (rep c γ V) t) := by
    have hd1 : DifferentiableAt ℝ (fun s => c (γ s)) t := by
      have := hζ.fst; simpa [radialZeta] using this
    have hd2 : DifferentiableAt ℝ (rep c γ V) t := by
      have := hζ.snd; simpa [radialZeta] using this
    exact (hd1.hasDerivAt.prodMk hd2.hasDerivAt).deriv
  rw [hderiv] at hcomp hcomp1
  simp only at hcomp hcomp1
  have hx : (phaseRead c (S.radialCurve γ V) t 0) = radialZeta c γ V t := phaseRead_radial_zero hc htc
  rw [hx] at hcomp
  simp only [radialZeta] at hcomp
  -- `rep c α P 0 = P 0` and `covDA` in the preferred chart
  have hrepP : rep c (S.radialCurve γ V t) (S.radialP γ V t) 0 = S.radialP γ V t 0 := by
    simp only [rep]
    rw [show S.radialCurve γ V t 0 = γ t from radialCurve_zero t, trD_self htc]
    rfl
  have hmem : c (γ t) ∈ (S.metric c hc).U := S.metric_mem_U hc htc
  rw [← hrepP]
  have hP : rep c (S.radialCurve γ V t) (S.radialP γ V t) 0 =
      deriv (rep c γ V) t + (S.metric c hc).Γ (c (γ t)) (rep c γ V t) (deriv (fun s => c (γ s)) t) := by
    rw [← hcomp, ← hcomp1]; abel
  rw [hP, (S.metric c hc).Γ_symm hmem]
  rfl

/-- Joint continuity of the chart readings of `U`, `D_sU`, `W`. -/
theorem radial_readings_continuousAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hη : 0 < η) (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ Ioo L R) (hsrc : S.radialVar γ V p.1 p.2 ∈ e'.source) :
    ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialP γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1) p := by
  set Θ : ℝ × ℝ → E × E := fun q => phaseRead e' (S.radialCurve γ V) q.2 q.1 with hΘ_def
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hΘ : ContDiffAt ℝ 1 Θ p := hF.2.2.1 e' he' p hp hsrc
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  have hFc : ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) p :=
    (hF.2.1 p hp).continuousAt (hbo.mem_nhds hp)
  have hb1 : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ Ioo L R := hbo.mem_nhds hp
  have hb2 : ∀ᶠ q in 𝓝 p, S.radialVar γ V q.1 q.2 ∈ e'.source :=
    hFc.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  have hN : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ Ioo L R ∧ S.radialVar γ V q.1 q.2 ∈ e'.source ∧
      ContDiffAt ℝ 1 Θ q :=
    hb1.and (hb2.and (hΘ.eventually (by simp)))
  have hid : ∀ᶠ q in 𝓝 p,
      ((rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1,
        rep e' (S.radialCurve γ V q.2) (S.radialP γ V q.2) q.1 -
          (S.metric e' he').Γ (Θ q).1 (Θ q).2
            (rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1)) : E × E) =
        fderiv ℝ Θ q (0, 1) := by
    filter_upwards [hN] with q hq
    obtain ⟨hqb, hqs, hqd⟩ := hq
    have h1 := (S.radial_variation_at hγ hV hLR hbox hqb.1 hqb.2 he' hqs).2
    have h2 : HasDerivAt (fun t' => Θ (q.1, t')) (fderiv ℝ Θ q (0, 1)) q.2 := by
      have hl : HasDerivAt (fun t' : ℝ => ((q.1, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have := (hqd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 hl
      exact this
    exact h1.unique h2
  have hfd : ContinuousAt (fun q => fderiv ℝ Θ q (0, 1)) p :=
    ((hΘ.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hΘc : ContinuousAt Θ p := hΘ.continuousAt
  have hmem : (Θ p).1 ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hΓc : ContinuousAt (fun q => (S.metric e' he').Γ (Θ q).1) p :=
    ContinuousAt.comp (g := (S.metric e' he').Γ) (f := fun q => (Θ q).1)
      ((S.metric e' he').continuousAt_Γ hmem) hΘc.fst

  have hU : ContinuousAt
      (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1) p :=
    hfd.fst.congr (hid.mono fun q hq => (congrArg Prod.fst hq).symm)
  refine ⟨hU, ?_, ?_⟩
  · have hc : ContinuousAt (fun q => (fderiv ℝ Θ q (0, 1)).2 +
        (S.metric e' he').Γ (Θ q).1 (Θ q).2 (fderiv ℝ Θ q (0, 1)).1) p :=
      hfd.snd.add ((hΓc.clm_apply hΘc.snd).clm_apply hfd.fst)
    refine hc.congr (hid.mono fun q hq => ?_)
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only at h1 h2
    dsimp only
    rw [← h2, ← h1]; abel
  · have hc : ContinuousAt (fun q => (Θ q).2) p := hΘc.snd
    refine hc.congr ?_
    filter_upwards [hN] with q hq
    obtain ⟨hqb, hqs, -⟩ := hq
    have h1 := hF.1 q.2 hqb.2
    exact (rep_radialW h1.2.1 (h1.1 hqb.1) he' hqs).symm

/-- **§3 items 4–5** on a common `LocRep` box. -/
theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

end LorentzSpacetimeC2

end SingularityLab.Geometry
