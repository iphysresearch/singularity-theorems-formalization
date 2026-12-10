import SingularityLab.Geometry.C2RadialJacobi
import SingularityLab.Analysis.ParamIntegralS

/-!
# SG-23 §4: the actual `s`-direction second energy variation

* `energy_hasDerivAt`: `∂ₛ e = 2 g(P,U)`, `∂ₛ g(P,U) = g(P,P) − g(R(U,W)W,U)` from metric
  compatibility along `α_t` (`hasDerivAt_gA`) and the actual Jacobi equation of `U = ∂ₜF`; no
  `DR`, `D²Γ`, joint `C²` of `F` or `t`-derivatives of `e`.
* `continuousAt_gA_box`: pairings of jointly continuous chart readings are jointly continuous.
* `energyProps`: `SG23Spec.EnergyProps` via the new `s`-only integral derivative tool and
  `E₁(0) = [g(V,γ')]_a^b` (FTC along the geodesic, `D_tγ' = 0`).
* `radialSecondVariation : SG23Spec.RadialSecondVariation`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

theorem gA_comm (σ : ℝ → X) (A B : ℝ → E) (s : ℝ) : S.gA σ A B s = S.gA σ B A s :=
  (S.met (σ s)).symm (S.met_mem_U (σ s)) (A s) (B s)

variable (S)

/-- **Actual `s`-derivatives of the energy density** (contract §4). -/
theorem energy_hasDerivAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {s t : ℝ} (hs : s ∈ Ioo (-η) η)
    (ht : t ∈ Ioo L R) :
    HasDerivAt (fun σ => S.energyDensity γ V σ t) (2 * SG23Spec.gPU S γ V s t) s ∧
    HasDerivAt (fun σ => SG23Spec.gPU S γ V σ t) (SG23Spec.gSecond S γ V s t) s := by
  obtain ⟨⟨hU, hP⟩, hjac⟩ := (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
    (mem_chart_source E _)).1
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hcd : CurveDiffAt (E := E) (S.radialCurve γ V t) s :=
    (hF.1 t ht).2.2.1.curveDiffAt S hs
  have h1 := S.hasDerivAt_gA hcd hU hU
  have h2 := S.hasDerivAt_gA hcd hP hU
  refine ⟨?_, ?_⟩
  · have hval : S.gA (S.radialCurve γ V t) (S.covDA (S.radialCurve γ V t) (S.radialU γ V t))
          (S.radialU γ V t) s +
        S.gA (S.radialCurve γ V t) (S.radialU γ V t)
          (S.covDA (S.radialCurve γ V t) (S.radialU γ V t)) s = 2 * SG23Spec.gPU S γ V s t := by
      rw [gA_comm (S := S) _ (S.radialU γ V t)]
      simp only [SG23Spec.gPU, radialP]
      ring
    rw [← hval]
    exact h1
  · have hjac' : S.covDA (S.radialCurve γ V t) (S.covDA (S.radialCurve γ V t) (S.radialU γ V t)) s =
        -(S.riemA (S.radialCurve γ V t) (S.radialU γ V t) (vel (S.radialCurve γ V t))
          (vel (S.radialCurve γ V t)) s) := eq_neg_of_add_eq_zero_left hjac
    have hval : S.gA (S.radialCurve γ V t)
          (S.covDA (S.radialCurve γ V t) (S.covDA (S.radialCurve γ V t) (S.radialU γ V t)))
          (S.radialU γ V t) s +
        S.gA (S.radialCurve γ V t) (S.covDA (S.radialCurve γ V t) (S.radialU γ V t))
          (S.covDA (S.radialCurve γ V t) (S.radialU γ V t)) s = SG23Spec.gSecond S γ V s t := by
      simp only [SG23Spec.gSecond, radialP, radialW, gA]
      rw [hjac', map_neg, neg_apply]
      ring
    rw [← hval]
    exact h2

/-- Pairings of jointly continuous chart readings along the radial family are jointly
continuous. -/
theorem continuousAt_gA_box (hF : SG23Spec.RadialFamilyProps S γ V η L R) {A B : ℝ → ℝ → E}
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ Ioo L R) (hsrc : S.radialVar γ V p.1 p.2 ∈ e'.source)
    (hA : ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (A q.2) q.1) p)
    (hB : ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (B q.2) q.1) p) :
    ContinuousAt (fun q : ℝ × ℝ => S.gA (S.radialCurve γ V q.2) (A q.2) (B q.2) q.1) p := by
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  have hFc : ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) p :=
    (hF.2.1 p hp).continuousAt (hbo.mem_nhds hp)
  have hx : ContinuousAt (fun q : ℝ × ℝ => e' (S.radialVar γ V q.1 q.2)) p :=
    ContinuousAt.comp (g := e') (f := fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2)
      (e'.continuousAt hsrc) hFc
  have hmem : e' (S.radialVar γ V p.1 p.2) ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hg : ContinuousAt (fun q : ℝ × ℝ => (S.metric e' he').g (e' (S.radialVar γ V q.1 q.2))) p :=
    ContinuousAt.comp (g := (S.metric e' he').g) (f := fun q : ℝ × ℝ => e' (S.radialVar γ V q.1 q.2))
      ((S.metric e' he').contDiffAt_g hmem).continuousAt hx
  have hc := (hg.clm_apply hA).clm_apply hB
  refine hc.congr ?_
  have hb2 : ∀ᶠ q in 𝓝 p, S.radialVar γ V q.1 q.2 ∈ e'.source :=
    hFc.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  filter_upwards [hb2] with q hq
  exact (S.gA_chart (γ := S.radialCurve γ V q.2) he' hq).symm

/-- Joint continuity of the reading of `R(U,W)W`. -/
theorem continuousAt_rep_riem (hF : SG23Spec.RadialFamilyProps S γ V η L R)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ Ioo L R) (hsrc : S.radialVar γ V p.1 p.2 ∈ e'.source)
    (hU : ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1) p)
    (hW : ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1) p) :
    ContinuousAt (fun q : ℝ × ℝ => rep e' (S.radialCurve γ V q.2)
      (S.riemA (S.radialCurve γ V q.2) (S.radialU γ V q.2) (S.radialW γ V q.2)
        (S.radialW γ V q.2)) q.1) p := by
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  have hFc : ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) p :=
    (hF.2.1 p hp).continuousAt (hbo.mem_nhds hp)
  have hx : ContinuousAt (fun q : ℝ × ℝ => e' (S.radialVar γ V q.1 q.2)) p :=
    ContinuousAt.comp (g := e') (f := fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2)
      (e'.continuousAt hsrc) hFc
  have hmem : e' (S.radialVar γ V p.1 p.2) ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hR : ContinuousAt (fun r : E × E × E × E =>
      (S.metric e' he').riem r.1 r.2.1 r.2.2.1 r.2.2.2)
      (e' (S.radialVar γ V p.1 p.2), rep e' (S.radialCurve γ V p.2) (S.radialU γ V p.2) p.1,
        rep e' (S.radialCurve γ V p.2) (S.radialW γ V p.2) p.1,
        rep e' (S.radialCurve γ V p.2) (S.radialW γ V p.2) p.1) :=
    ((S.metric e' he').continuousOn_riem).continuousAt
      (prod_mem_nhds ((S.metric e' he').isOpen_U.mem_nhds hmem) univ_mem)

  have hc := ContinuousAt.comp (g := fun r : E × E × E × E =>
      (S.metric e' he').riem r.1 r.2.1 r.2.2.1 r.2.2.2)
    (f := fun q : ℝ × ℝ => (e' (S.radialVar γ V q.1 q.2),
      rep e' (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1,
      rep e' (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1,
      rep e' (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1)) hR
    (hx.prodMk (hU.prodMk (hW.prodMk hW)))
  refine hc.congr ?_
  have hb2 : ∀ᶠ q in 𝓝 p, S.radialVar γ V q.1 q.2 ∈ e'.source :=
    hFc.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  filter_upwards [hb2] with q hq
  exact (S.riemA_chart (γ := S.radialCurve γ V q.2) he' hq).symm

end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] in
/-- Slices of jointly continuous functions (abstract `f`, no unfolding). -/
theorem continuousOn_slice {f : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)} (hf : ContinuousOn f A) {s : ℝ}
    {K : Set ℝ} (hK : ∀ t ∈ K, (s, t) ∈ A) : ContinuousOn (fun t => f (s, t)) K :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) hK

/-- Values of `e`, `e_s/2`, `e_ss/2` at `s = 0` (pair symmetry of the actual curvature). -/
theorem energy_zero (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {t : ℝ} (ht : t ∈ Ioo L R) :
    S.energyDensity γ V 0 t = S.gA γ (vel γ) (vel γ) t ∧
    SG23Spec.gPU S γ V 0 t = S.gA γ (S.covDA γ V) (vel γ) t ∧
    SG23Spec.gSecond S γ V 0 t = S.indexDensity γ V t := by
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hJ := S.radialJacobiProps hγ hV hη hLR hbox
  have hα0 : S.radialCurve γ V t 0 = γ t := radialCurve_zero t
  have hU0 : S.radialU γ V t 0 = vel γ t := (hJ.2.1 t ht).1
  have hP0 : S.radialP γ V t 0 = S.covDA γ V t := (hJ.2.1 t ht).2
  have hW0 : S.radialW γ V t 0 = V t := (hF.1 t ht).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [energyDensity]
    rw [radialSlice_zero]
  · simp only [SG23Spec.gPU, gA]
    rw [hα0, hP0, hU0]
  · simp only [SG23Spec.gSecond, indexDensity, gA, riemA]
    rw [hα0, hP0, hU0, hW0]
    rw [(S.met (γ t)).riem_pair (S.met_mem_U (γ t)) (vel γ t) (V t) (V t) (vel γ t)]

/-- `E₁(0) = [g(V,γ')]_a^b` (FTC along the geodesic, `D_tγ' = 0`). -/
theorem integral_gPU_zero (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b)
    (hcP : ContinuousOn (fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R)) :
    ∫ t in a..b, SG23Spec.gPU S γ V 0 t = S.gA γ V (vel γ) b - S.gA γ V (vel γ) a := by
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hEq : EqOn (fun t => SG23Spec.gPU S γ V 0 t) (fun t => S.gA γ (S.covDA γ V) (vel γ) t)
      (uIcc a b) := fun t ht =>
    (S.energy_zero hγ hV hη hLR hbox (hab_sub (show t ∈ Icc a b by rw [← huIcc]; exact ht))).2.1
  rw [intervalIntegral.integral_congr hEq]
  have hc0 := continuousOn_slice (f := fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2) hcP
    (s := 0) (K := Icc a b) fun t ht => ⟨⟨by linarith, hη⟩, hab_sub ht⟩
  simp only at hc0
  refine integral_eq_sub_of_hasDerivAt (f := S.gA γ V (vel γ))
    (f' := fun t => S.gA γ (S.covDA γ V) (vel γ) t) (fun t ht => ?_)
    ((hc0.congr fun t ht => (hEq (show t ∈ uIcc a b by rw [huIcc]; exact ht)).symm).intervalIntegrable_of_Icc hab.le)
  have htI : t ∈ I := hLR (Ioo_subset_Icc_self (hab_sub (show t ∈ Icc a b by rw [← huIcc]; exact ht)))
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) ((hV t htI).differentiableAt (by norm_num))
    ((hγ.parallel_vel S t htI).1)
  have hz := hγ.covDA_vel S htI
  have h0 : S.gA γ V (S.covDA γ (vel γ)) t = 0 := by
    show (S.met (γ t)).g _ (V t) (S.covDA γ (vel γ) t) = 0
    rw [hz, map_zero]
  rw [h0, add_zero] at h
  exact h

/-- **§4 `EnergyProps`** on a common box. -/
theorem energyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) : SG23Spec.EnergyProps S γ V a b η L R := by
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hJ := S.radialJacobiProps hγ hV hη hLR hbox
  have hcE : ContinuousOn (fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, -, -⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    exact (S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hU
      hU).continuousWithinAt
  have hcP : ContinuousOn (fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, hP, -⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    exact (S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hP
      hU).continuousWithinAt
  have hcS : ContinuousOn (fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, hP, hW⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    have h1 := S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hP hP
    have hRr := S.continuousAt_rep_riem hF (chart_mem_atlas E _) hp (mem_chart_source E _) hU hW
    have h2 := S.continuousAt_gA_box hF (A := fun t => S.riemA (S.radialCurve γ V t)
      (S.radialU γ V t) (S.radialW γ V t) (S.radialW γ V t)) (B := S.radialU γ V)
      (chart_mem_atlas E _) hp (mem_chart_source E _) hRr hU
    exact (h1.sub h2).continuousWithinAt
  have hd := fun s (hs : s ∈ Ioo (-η) η) t (ht : t ∈ Ioo L R) =>
    S.energy_hasDerivAt hγ hV hη hLR hbox hs ht
  have h0 := fun t (ht : t ∈ Ioo L R) => S.energy_zero hγ hV hη hLR hbox ht
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hII : IntervalIntegrable (S.indexDensity γ V) volume a b := by
    have hc := continuousOn_slice (f := fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2) hcS
      (s := 0) (K := Icc a b) fun t ht => ⟨⟨by linarith, hη⟩, hab_sub ht⟩
    simp only at hc
    exact (hc.congr fun t ht => ((h0 t (hab_sub ht)).2.2).symm).intervalIntegrable_of_Icc hab.le
  have hIE : ∀ s ∈ Ioo (-η) η, IntervalIntegrable (fun t => S.energyDensity γ V s t) volume a b :=
    fun s hs => (continuousOn_slice (f := fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2) hcE
      (s := s) (K := Icc a b) fun t ht => ⟨hs, hab_sub ht⟩).intervalIntegrable_of_Icc hab.le
  set δ' : ℝ := 3 * η / 4 with hδ'_def
  have hIccsub : Icc (-δ') δ' ×ˢ Icc a b ⊆ Ioo (-η) η ×ˢ Ioo L R := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hab_sub hp.2⟩
  have hsη : ∀ s ∈ Ioo (-δ') δ', s ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderE : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => S.energyDensity γ V σ t) (2 * SG23Spec.gPU S γ V s t) s :=
    fun s hs t ht => (hd s (hsη s hs) t (hab_sub ht)).1
  have hderP : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => SG23Spec.gPU S γ V σ t) (SG23Spec.gSecond S γ V s t) s :=
    fun s hs t ht => (hd s (hsη s hs) t (hab_sub ht)).2
  have hintE : ∀ s ∈ Ioo (-δ') δ', HasDerivAt (fun σ => ∫ t in a..b, S.energyDensity γ V σ t)
      (∫ t in a..b, 2 * SG23Spec.gPU S γ V s t) s := fun s hs =>
    Analysis.hasDerivAt_integral_of_sDeriv (f := fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2)
      (f₁ := fun p : ℝ × ℝ => 2 * SG23Spec.gPU S γ V p.1 p.2) hab.le (hcE.mono hIccsub)
      ((continuousOn_const.mul hcP).mono hIccsub) hderE hs
  have hintP : HasDerivAt (fun σ => ∫ t in a..b, SG23Spec.gPU S γ V σ t)
      (∫ t in a..b, SG23Spec.gSecond S γ V 0 t) 0 :=
    Analysis.hasDerivAt_integral_of_sDeriv (f := fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2)
      (f₁ := fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2) hab.le (hcP.mono hIccsub)
      (hcS.mono hIccsub) hderP ⟨by linarith, by linarith⟩
  have hIform : (∫ t in a..b, SG23Spec.gSecond S γ V 0 t) = S.indexForm γ V a b :=
    intervalIntegral.integral_congr fun t ht =>
      (h0 t (hab_sub (show t ∈ Icc a b by rw [← huIcc]; exact ht))).2.2
  rw [hIform] at hintP
  refine ⟨fun t ht s hs => ⟨(hd s hs t ht).1, ((hd s hs t ht).2).const_mul 2⟩,
    fun t ht => ⟨(h0 t ht).1, by rw [(h0 t ht).2.1], by rw [(h0 t ht).2.2]⟩, hcE,
    continuousOn_const.mul hcP, continuousOn_const.mul hcS, hII, hIE, η / 2, by positivity,
    by linarith, fun s hs => ?_, S.integral_gPU_zero hγ hV hη hLR hbox hLa hbR hab hcP, hintP,
    fun s hs => ?_, hintP.const_mul 2⟩
  · have hs' : s ∈ Ioo (-δ') δ' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := (hintE s hs').const_mul (1 / 2)
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : (1 / 2 : ℝ) * (2 * ∫ t in a..b, SG23Spec.gPU S γ V s t) =
        ∫ t in a..b, SG23Spec.gPU S γ V s t := by ring
    rw [h3] at h2
    exact h2

  · have hs' : s ∈ Ioo (-δ') δ' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hintE s hs'
    rw [intervalIntegral.integral_const_mul] at h2
    exact h2

end LorentzSpacetimeC2

/-- **SG-23 §3–§4 main theorem.** -/
theorem radialSecondVariation : SG23Spec.RadialSecondVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  refine ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox, hE,
    fun hVa hVb => ⟨fun s => ⟨(S.radialVar_of_zero hVa s).1, (S.radialVar_of_zero hVb s).1⟩, ?_⟩⟩
  obtain ⟨δ, -, -, -, hftc, -⟩ := hE.2.2.2.2.2.2.2
  rw [hftc]
  simp [LorentzSpacetimeC2.gA, hVa, hVb]

end SingularityLab.Geometry
