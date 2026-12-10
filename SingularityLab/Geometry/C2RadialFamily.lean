import SingularityLab.Geometry.C2RadialBase

/-!
# SG-23 radial family: family properties and the actual `U`-Jacobi field

On a common box `(−η,η) × [L,R]` where every point carries SG-22 `LocRep` in some chart:
* `radialFamilyProps`: contract §3 items 1–3 (`SG23Spec.RadialFamilyProps`).
* `radial_variation_at`: SG-22 `LocRep.variation` with the `C¹` initial-phase curve
  `r ↦ radialZeta e γ V (t + r)`: `U_t = ∂ₜF` is Jacobi at `s` along `α_t`, and its chart reading
  and that of `D_sU` are the actual `t`-derivative of the same family's chart phase reading.
* `radialJacobiProps`: contract §3 items 4–5 (`SG23Spec.RadialJacobiProps`), including
  `U(0) = γ'`, `D_sU(0) = D_tV` (Γ symmetry) and joint continuity of the readings.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation of the parameter does not change the derivative. -/
theorem hasDerivAt_of_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {D : F} {t : ℝ} (h : HasDerivAt (fun r => g (t + r)) D 0) : HasDerivAt g D t := by
  have h' : HasDerivAt (fun r => g (t + r)) D (-t + t) := by rwa [neg_add_cancel]
  have h2 := h'.comp_const_add (-t) t
  convert h2 using 1
  funext x
  simp

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Velocity is invariant under parameter translation. -/
theorem vel_comp_const_add (c : ℝ → X) (t : ℝ) :
    vel (E := E) (fun r => c (t + r)) 0 = vel c t := by
  have h := deriv_comp_const_add (f := fun s => chartAt E (c t) (c s)) (a := t) (x := (0 : ℝ))
  simp only [add_zero] at h
  simp only [vel, add_zero]
  exact h

/-- Phase readings depend only on the curve. -/
theorem phaseRead_congr_fun {P P' : Type*} (e' : OpenPartialHomeomorph X E) {C : P → ℝ → X}
    {C' : P' → ℝ → X} {q : P} {q' : P'} (h : C q = C' q') (t : ℝ) :
    phaseRead e' C q t = phaseRead e' C' q' t := by
  simp only [phaseRead, h]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- On a common `LocRep` box: the representation used everywhere below. -/
def RadialBox (γ : ℝ → X) (V : ℝ → E) (η L R : ℝ) : Prop :=
  ∀ s ∈ Ioo (-η) η, ∀ t ∈ Icc L R, ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    γ t ∈ e.source ∧ S.LocRep e 0 s (radialZeta e γ V t)

variable {S}

/-- The chart reading of the `s`-velocity of a radial curve is its chart derivative. -/
theorem rep_radialW {γ : ℝ → X} {V : ℝ → E} {t s : ℝ}
    (hg : S.IsSpacetimeGeodesic (S.radialCurve γ V t) (S.radialDom γ V t))
    (hs : s ∈ S.radialDom γ V t) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hse : S.radialVar γ V s t ∈ e.source) :
    rep e (S.radialCurve γ V t) (S.radialW γ V t) s =
      deriv (fun τ => e (S.radialCurve γ V t τ)) s := by
  have h := S.vel_eq_trD_deriv hg hs he hse
  simp only [rep, radialW]
  rw [h]
  exact trD_inv he (chart_mem_atlas E _) hse (mem_chart_source E _) _

section Box

variable {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

theorem eventually_famC_eq (hγ : S.IsSpacetimeGeodesic γ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {t : ℝ} (htI : t ∈ I) (hte : γ t ∈ e.source) :
    ∀ᶠ t' in 𝓝 t, γ t' ∈ e.source ∧
      S.famC e 0 (radialZeta e γ V t') = S.radialCurve γ V t' := by
  filter_upwards [eventually_mem_source (hγ.continuousAt S htI) hte] with t' ht'
  exact ⟨ht', (S.famC_radialZeta (V := V) he ht').1⟩

/-- **§3 items 1–3** on a common `LocRep` box. -/
theorem radialFamilyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialFamilyProps S γ V η L R := by
  have hIoo : Ioo L R ⊆ Icc L R := Ioo_subset_Icc_self
  -- continuity at every box point, joint `C¹` readings
  have hcont : ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
      ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) p := by
    intro p hp
    obtain ⟨e, he, hte, hL⟩ := hbox p.1 hp.1 p.2 (hIoo hp.2)
    have htI := hLR (hIoo hp.2)
    have hζ : ContinuousAt (radialZeta e γ V) p.2 :=
      (S.contDiffAt_radialZeta hγ hV he htI hte).continuousAt
    have hc1 := hL.continuousAt
    have hcomp : ContinuousAt (fun q : ℝ × ℝ => S.famC e 0 (radialZeta e γ V q.2) q.1) p :=
      hc1.comp (f := fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2))
        (continuousAt_fst.prodMk (hζ.comp continuousAt_snd))
    refine hcomp.congr ?_
    have hev := (continuousAt_snd (p := p)).tendsto.eventually
      (eventually_famC_eq (V := V) hγ he htI hte)
    filter_upwards [hev] with q hq
    rw [hq.2]; rfl
  have hread : ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
      ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R, S.radialVar γ V p.1 p.2 ∈ e'.source →
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e' (S.radialCurve γ V) q.2 q.1) p := by
    intro e' he' p hp hsrc
    obtain ⟨e, he, hte, hL⟩ := hbox p.1 hp.1 p.2 (hIoo hp.2)
    have htI := hLR (hIoo hp.2)
    have hs' : S.famC e 0 (radialZeta e γ V p.2) p.1 ∈ e'.source := by
      rw [(S.famC_radialZeta (V := V) he hte).1]; exact hsrc
    have h1 := hL.read he' hs'
    have hf : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2)) p :=
      contDiffAt_fst.prodMk ((S.contDiffAt_radialZeta hγ hV he htI hte).comp p contDiffAt_snd)
    have h2 := h1.comp (f := fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2)) p hf
    refine h2.congr_of_eventuallyEq ?_
    have hev := (continuousAt_snd (p := p)).tendsto.eventually
      (eventually_famC_eq (V := V) hγ he htI hte)
    filter_upwards [hev] with q hq
    exact (phaseRead_congr_fun e' hq.2.symm q.1)
  refine ⟨fun t ht => ?_, fun p hp => (hcont p hp).continuousWithinAt, hread,
    fun s hs t ht => ?_, fun e he t₁ ht₁ hte => ?_, fun s hs t ht => ?_⟩
  · obtain ⟨-, hγ0, hv0, hmax, -⟩ := S.maxGeo_spec (γ t) (V t) 0
    have hsub : Ioo (-η) η ⊆ S.radialDom γ V t := fun s hs => by
      obtain ⟨e, he, hte, hL⟩ := hbox s hs t (hIoo ht)
      have := hL.mem_dom
      rwa [(S.famC_radialZeta (V := V) he hte).2] at this
    exact ⟨hsub, hmax.1, hmax.1.congr_mono S isOpen_Ioo isPreconnected_Ioo
      ⟨0, by constructor <;> linarith⟩ hsub (fun _ _ => rfl), hγ0, hv0⟩
  · have hp : ((s, t) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨hs, ht⟩
    refine ⟨(hcont (s, t) hp).comp (f := fun r : ℝ => ((s, r) : ℝ × ℝ))
      (continuousAt_const.prodMk continuousAt_id), ?_⟩
    have h3 := hread (chartAt E (S.radialVar γ V s t)) (chart_mem_atlas E _) (s, t) hp
      (mem_chart_source E _)
    have h4 := (contDiffAt_fst.comp _ h3).comp (f := fun r : ℝ => ((s, r) : ℝ × ℝ)) t
      (contDiffAt_const.prodMk contDiffAt_id)
    exact h4
  · have htI := hLR (hIoo ht₁)
    refine ⟨S.contDiffAt_radialZeta hγ hV he htI hte, ?_⟩
    obtain ⟨ε, ρ, W, Φ, hΦ, hρ, hloc⟩ := S.radial_local hγ hV he htI hte
    exact ⟨ε, ρ, W, Φ, hΦ, hρ, fun t ht => ⟨(hloc t ht).1, (hloc t ht).2.1,
      fun s hs => ((hloc t ht).2.2 s hs).1⟩⟩
  · obtain ⟨e, he, hte, hL⟩ := hbox s hs t (hIoo ht)
    exact ⟨e, he, hte, hL, fun t' ht' => (S.famC_radialZeta (V := V) he ht').1⟩

/-- **The actual `U`-variation at a box point**: `U_t = ∂ₜF` is Jacobi at `s` along `α_t`, and the
chart readings of `U` and `D_sU` are the actual `t`-derivative of the chart phase reading. -/
theorem radial_variation_at (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {s t : ℝ} (hs : s ∈ Ioo (-η) η)
    (ht : t ∈ Ioo L R) {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hsrc : S.radialVar γ V s t ∈ e'.source) :
    S.JacobiAt (S.radialCurve γ V t) (S.radialU γ V t) s ∧
    HasDerivAt (fun t' => phaseRead e' (S.radialCurve γ V) t' s)
      (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s,
        rep e' (S.radialCurve γ V t) (S.radialP γ V t) s -
          (S.metric e' he').Γ (phaseRead e' (S.radialCurve γ V) t s).1
            (phaseRead e' (S.radialCurve γ V) t s).2
            (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s)) t := by
  obtain ⟨e, he, hte, hL⟩ := hbox s hs t (Ioo_subset_Icc_self ht)
  have htI := hLR (Ioo_subset_Icc_self ht)
  have hζ := S.contDiffAt_radialZeta hγ hV he htI hte
  have hev_cd : ∀ᶠ t' in 𝓝 t, ContDiffAt ℝ 1 (radialZeta e γ V) t' :=
    hζ.eventually (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_famC_eq (V := V) hγ he htI hte).and hev_cd)
  set zc : ℝ → E × E := fun r => radialZeta e γ V (t + r) with hzc_def
  have hdist : ∀ r ∈ Ioo (-δ) δ, dist (t + r) t < δ := fun r hr => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt]; exact ⟨hr.1, hr.2⟩
  have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := fun r hr =>
    ((hball (hdist r hr)).2.comp r (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hzc0 : zc 0 = radialZeta e γ V t := by simp [zc]
  have hcurve := (S.famC_radialZeta (V := V) he hte).1
  have hsrc' : S.famC e 0 (radialZeta e γ V t) s ∈ e'.source := by rw [hcurve]; exact hsrc
  obtain ⟨hJ, hD, hrepU, hrepP⟩ := hL.variation he' hsrc' hδ hzcC hzc0
  have hev0 : ∀ᶠ r in 𝓝 (0 : ℝ), γ (t + r) ∈ e.source ∧
      S.famC e 0 (radialZeta e γ V (t + r)) = S.radialCurve γ V (t + r) := by
    have hlim : Filter.Tendsto (fun r : ℝ => t + r) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun r : ℝ => t + r)
    exact hlim.eventually (eventually_famC_eq (V := V) hγ he htI hte)
  have hvar : (varField fun r => S.famC e 0 (zc r)) = S.radialU γ V t := by
    funext s'
    simp only [varField, radialU]
    rw [← vel_comp_const_add (S.radialSlice γ V s') t]
    apply vel_congr_curve
    filter_upwards [hev0] with r hr
    show S.famC e 0 (radialZeta e γ V (t + r)) s' = S.radialSlice γ V s' (t + r)
    rw [hr.2]; rfl
  rw [hcurve, hvar] at hJ hrepU
  rw [hvar] at hrepP
  rw [phaseRead_congr_fun e' hcurve s] at hrepP
  rw [hcurve] at hrepP
  refine ⟨hJ, ?_⟩
  have hD' : HasDerivAt (fun r => phaseRead e' (S.radialCurve γ V) (t + r) s)
      (fderiv ℝ (fun q => phaseRead e' (S.famC e 0) q s) (radialZeta e γ V t) (deriv zc 0)) 0 := by
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hev0] with r hr
    exact phaseRead_congr_fun e' hr.2.symm s
  have hD'' := hasDerivAt_of_shift (g := fun t' => phaseRead e' (S.radialCurve γ V) t' s) (t := t) hD'

  have hval : ((rep e' (S.radialCurve γ V t) (S.radialU γ V t) s,
      rep e' (S.radialCurve γ V t) (S.radialP γ V t) s -
        (S.metric e' he').Γ (phaseRead e' (S.radialCurve γ V) t s).1
          (phaseRead e' (S.radialCurve γ V) t s).2
          (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s)) : E × E) =
      fderiv ℝ (fun q => phaseRead e' (S.famC e 0) q s) (radialZeta e γ V t) (deriv zc 0) := by
    refine Prod.ext hrepU ?_
    simp only [radialP]
    rw [hrepP, hrepU, add_sub_cancel_right]
  rw [hval]
  exact hD''



end Box

end LorentzSpacetimeC2

end SingularityLab.Geometry
