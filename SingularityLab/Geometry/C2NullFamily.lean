import SingularityLab.Geometry.C2NullDefs
import SingularityLab.Geometry.SG25Spec
import SingularityLab.Geometry.C2ConjIndex

/-!
# SG-25 §3: the auxiliary family `G(r,u,t)` and the corrected family on one common box

* `aux_uniform`: one width `η` and one closed `[L,R] ⊆ I` around `[a,b]` (any `a ≤ b`, including
  `a = b`) such that for **every** `u ∈ (−η,η)` the SG-23 `LocRep` box of the field `V + uZ` holds
  (tube lemma on `{(0,0)} × [L,R]` in `(r,u)`-space; the initial phase `(u,t) ↦ radialZeta` is
  jointly `C¹`).
* joint continuity / joint `C¹` phase readings of `G` in `(r,u,t)` (SG-22 `LocRep.read` composed
  with the jointly `C¹` initial phase), and joint continuity of the `U`, `P = D_rU`, `W` readings
  (the `U`, `P` readings are the `t`-partial derivative of the `C¹` phase reading).
* generic continuity of `gA` and of the curvature reading along parametrized families.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Generic

variable {Q : Type*} [TopologicalSpace Q]

/-- Continuity of `gA` along a parametrized family of curves and fields. -/
theorem continuousAt_gA_family {σ : Q → ℝ → X} {τ : Q → ℝ} {A B : Q → ℝ → E} {p : Q}
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hx : ContinuousAt (fun q => σ q (τ q)) p) (hsrc : σ p (τ p) ∈ e'.source)
    (hA : ContinuousAt (fun q => rep e' (σ q) (A q) (τ q)) p)
    (hB : ContinuousAt (fun q => rep e' (σ q) (B q) (τ q)) p) :
    ContinuousAt (fun q => S.gA (σ q) (A q) (B q) (τ q)) p := by
  have hx' : ContinuousAt (fun q => e' (σ q (τ q))) p :=
    ContinuousAt.comp (g := e') (f := fun q => σ q (τ q)) (e'.continuousAt hsrc) hx
  have hmem : e' (σ p (τ p)) ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hg : ContinuousAt (fun q => (S.metric e' he').g (e' (σ q (τ q)))) p :=
    ContinuousAt.comp (g := (S.metric e' he').g) (f := fun q => e' (σ q (τ q)))
      ((S.metric e' he').contDiffAt_g hmem).continuousAt hx'
  have hc := (hg.clm_apply hA).clm_apply hB
  refine hc.congr ?_
  have hb2 : ∀ᶠ q in 𝓝 p, σ q (τ q) ∈ e'.source :=
    hx.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  filter_upwards [hb2] with q hq
  exact (S.gA_chart (γ := σ q) he' hq).symm

/-- Continuity of the curvature reading `R(U,W)W` along a parametrized family. -/
theorem continuousAt_rep_riem_family {σ : Q → ℝ → X} {τ : Q → ℝ} {U W : Q → ℝ → E} {p : Q}
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hx : ContinuousAt (fun q => σ q (τ q)) p) (hsrc : σ p (τ p) ∈ e'.source)
    (hU : ContinuousAt (fun q => rep e' (σ q) (U q) (τ q)) p)
    (hW : ContinuousAt (fun q => rep e' (σ q) (W q) (τ q)) p) :
    ContinuousAt (fun q => rep e' (σ q) (S.riemA (σ q) (U q) (W q) (W q)) (τ q)) p := by
  have hx' : ContinuousAt (fun q => e' (σ q (τ q))) p :=
    ContinuousAt.comp (g := e') (f := fun q => σ q (τ q)) (e'.continuousAt hsrc) hx
  have hmem : e' (σ p (τ p)) ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hR : ContinuousAt (fun r : E × E × E × E =>
      (S.metric e' he').riem r.1 r.2.1 r.2.2.1 r.2.2.2)
      (e' (σ p (τ p)), rep e' (σ p) (U p) (τ p), rep e' (σ p) (W p) (τ p),
        rep e' (σ p) (W p) (τ p)) :=
    ((S.metric e' he').continuousOn_riem).continuousAt
      (prod_mem_nhds ((S.metric e' he').isOpen_U.mem_nhds hmem) univ_mem)
  have hc := ContinuousAt.comp (g := fun r : E × E × E × E =>
      (S.metric e' he').riem r.1 r.2.1 r.2.2.1 r.2.2.2)
    (f := fun q => (e' (σ q (τ q)), rep e' (σ q) (U q) (τ q), rep e' (σ q) (W q) (τ q),
      rep e' (σ q) (W q) (τ q))) hR (hx'.prodMk (hU.prodMk (hW.prodMk hW)))
  refine hc.congr ?_
  have hb2 : ∀ᶠ q in 𝓝 p, σ q (τ q) ∈ e'.source :=
    hx.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  filter_upwards [hb2] with q hq
  exact (S.riemA_chart (γ := σ q) he' hq).symm

end Generic

section Aux

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}

theorem radialZeta_auxField
 (e : OpenPartialHomeomorph X E) (u t : ℝ) :
    radialZeta e γ (auxField V Z u) t =
      ((radialZeta e γ V t).1, (radialZeta e γ V t).2 + u • (radialZeta e γ Z t).2) := by
  show (e (γ t), rep e γ (fun r => V r + u • Z r) t) = _
  rw [rep_add_smul]
  rfl



theorem c1Along_auxField (hV : C1Along γ V I) (hZ : C1Along γ Z I) (u : ℝ) :
    C1Along γ (auxField V Z u) I :=
  c1Along_add_smul hV hZ u

theorem contDiffAt_auxZeta (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (ht : t ∈ I) (hte : γ t ∈ e.source) (u : ℝ) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ => radialZeta e γ (auxField V Z w.1) w.2) (u, t) := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => radialZeta e γ V w.2) (u, t) :=
    (S.contDiffAt_radialZeta hγ hV he ht hte).comp (u, t) contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => radialZeta e γ Z w.2) (u, t) :=
    (S.contDiffAt_radialZeta hγ hZ he ht hte).comp (u, t) contDiffAt_snd
  have h3 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => ((radialZeta e γ V w.2).1,
      (radialZeta e γ V w.2).2 + w.1 • (radialZeta e γ Z w.2).2)) (u, t) :=
    h1.fst.prodMk (h1.snd.add (contDiffAt_fst.smul h2.snd))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  exact radialZeta_auxField e w.1 w.2

/-- **Uniform width in `(r,u)`** on a closed `[L,R] ⊆ I` around `[a,b]` (`a ≤ b`). -/
theorem aux_uniform (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) {a b : ℝ} (hab : a ≤ b) (habI : Icc a b ⊆ I) :
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Icc L R ⊆ I ∧
      ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R := by
  obtain ⟨εa, hεa, hba⟩ := Metric.isOpen_iff.1 hγ.1 a (habI ⟨le_refl a, hab⟩)
  obtain ⟨εb, hεb, hbb⟩ := Metric.isOpen_iff.1 hγ.1 b (habI ⟨hab, le_refl b⟩)
  set L := a - εa / 2 with hL_def
  set R := b + εb / 2 with hR_def
  have hLa : L < a := by linarith
  have hbR : b < R := by linarith
  have hLI : L ∈ I := hba (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hRI : R ∈ I := hbb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hLR : Icc L R ⊆ I := hγ.2.1.Icc_subset hLI hRI
  set G : Set ((ℝ × ℝ) × ℝ) := {p | ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    γ p.2 ∈ e.source ∧ S.LocRep e 0 p.1.1 (radialZeta e γ (auxField V Z p.1.2) p.2)}
    with hG_def
  have hsub : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc L R ⊆ interior G := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    rw [mem_singleton_iff] at hw
    subst hw
    have he : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
    have hte : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
    have htI := hLR ht
    obtain ⟨ε, W, Φ, hΦ, hzW, hbase⟩ := S.locRep_base (t₀ := 0) he
      (z₀ := radialZeta (chartAt E (γ t)) γ (auxField V Z 0) t)
      ((chartAt E (γ t)).map_source hte)
    have hζ : ContinuousAt
        (fun q : (ℝ × ℝ) × ℝ => radialZeta (chartAt E (γ t)) γ (auxField V Z q.1.2) q.2)
        (((0 : ℝ), (0 : ℝ)), t) :=
      ContinuousAt.comp
        (g := fun w : ℝ × ℝ => radialZeta (chartAt E (γ t)) γ (auxField V Z w.1) w.2)
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2))
        (S.contDiffAt_auxZeta hγ hV hZ he htI hte 0).continuousAt
        (continuous_fst.snd.prodMk continuous_snd).continuousAt
    have hI0 : Ioo (0 - ε) (0 + ε) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [hΦ.pos]) (by linarith [hΦ.pos])
    have hev1 : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : ℝ)), t), q.1.1 ∈ Ioo (0 - ε) (0 + ε) :=
      (continuous_fst.fst.continuousAt (x := (((0 : ℝ), (0 : ℝ)), t))).preimage_mem_nhds hI0
    have hev2 : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : ℝ)), t), γ q.2 ∈ (chartAt E (γ t)).source :=
      (continuousAt_snd (p := (((0 : ℝ), (0 : ℝ)), t))).tendsto.eventually
        (eventually_mem_source (hγ.continuousAt S htI) hte)
    have hev3 : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : ℝ)), t),
        radialZeta (chartAt E (γ t)) γ (auxField V Z q.1.2) q.2 ∈ W :=
      hζ.preimage_mem_nhds (hΦ.isOpen.mem_nhds hzW)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hev1, hev2, hev3] with q hq1 hq2 hq3
    exact ⟨_, he, hq2, (hbase _ hq3 q.1.1 hq1).1⟩
  obtain ⟨U₁, V₁, hU₁, -, h0U, hLRV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsub
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU₁ _ (h0U (mem_singleton _))
  refine ⟨η, L, R, hη, hLa, hbR, hLR, fun w hw s hs t ht => ?_⟩
  have hs0 : ((s, w) : ℝ × ℝ) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨hs.1, hs.2⟩, ⟨hw.1, hw.2⟩⟩
  have hmem : ((s, w), t) ∈ G := interior_subset (hUV ⟨hηU hs0, hLRV ht⟩)
  exact hmem


end Aux

end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Box3

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E} {η L R : ℝ}

/-- Joint continuity of `G(r,u,t)` at a common-box point. -/
theorem aux_continuousAt (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => S.auxVar γ V Z q.1 q.2.1 q.2.2) p := by
  obtain ⟨e, he, hte, hL⟩ := hbox p.2.1 hp.2.1 p.1 hp.1 p.2.2 (Ioo_subset_Icc_self hp.2.2)
  have htI := hLR (Ioo_subset_Icc_self hp.2.2)
  have hζ : ContinuousAt (fun w : ℝ × ℝ => radialZeta e γ (auxField V Z w.1) w.2) p.2 :=
    (S.contDiffAt_auxZeta hγ hV hZ he htI hte p.2.1).continuousAt
  have hcomp : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      S.famC e 0 (radialZeta e γ (auxField V Z q.2.1) q.2.2) q.1) p :=
    hL.continuousAt.comp
      (f := fun q : ℝ × ℝ × ℝ => (q.1, radialZeta e γ (auxField V Z q.2.1) q.2.2))
      (continuousAt_fst.prodMk (hζ.comp continuousAt_snd))
  refine hcomp.congr ?_
  have hev : ∀ᶠ q in 𝓝 p, γ q.2.2 ∈ e.source :=
    (continuous_snd.snd.continuousAt (x := p)).tendsto.eventually
      (eventually_mem_source (hγ.continuousAt S htI) hte)
  filter_upwards [hev] with q hq
  rw [(S.famC_radialZeta (V := auxField V Z q.2.1) he hq).1]
  rfl

/-- Joint `C¹` chart phase reading of `G` in `(r,u,t)`. -/
theorem aux_read (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hZ : C1Along γ Z I)
    (hLR : Icc L R ⊆ I) (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R))
    (hsrc : S.auxVar γ V Z p.1 p.2.1 p.2.2 ∈ e'.source) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ =>
      phaseRead e' (fun w : ℝ × ℝ => S.radialCurve γ (auxField V Z w.1) w.2) q.2 q.1) p := by
  obtain ⟨e, he, hte, hL⟩ := hbox p.2.1 hp.2.1 p.1 hp.1 p.2.2 (Ioo_subset_Icc_self hp.2.2)
  have htI := hLR (Ioo_subset_Icc_self hp.2.2)
  have hs' : S.famC e 0 (radialZeta e γ (auxField V Z p.2.1) p.2.2) p.1 ∈ e'.source := by
    rw [(S.famC_radialZeta (V := auxField V Z p.2.1) he hte).1]; exact hsrc
  have h1 := hL.read he' hs'
  have hf : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ × ℝ => (q.1, radialZeta e γ (auxField V Z q.2.1) q.2.2)) p :=
    contDiffAt_fst.prodMk ((S.contDiffAt_auxZeta hγ hV hZ he htI hte p.2.1).comp p
      contDiffAt_snd)
  have h2 := h1.comp
    (f := fun q : ℝ × ℝ × ℝ => (q.1, radialZeta e γ (auxField V Z q.2.1) q.2.2)) p hf
  refine h2.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 p, γ q.2.2 ∈ e.source :=
    (continuous_snd.snd.continuousAt (x := p)).tendsto.eventually
      (eventually_mem_source (hγ.continuousAt S htI) hte)
  filter_upwards [hev] with q hq
  exact phaseRead_congr_fun e' (S.famC_radialZeta (V := auxField V Z q.2.1) he hq).1.symm q.1

/-- Joint continuity of the `U`, `P = D_rU`, `W` readings of `G` in `(r,u,t)`. -/
theorem aux_readings (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R))
    (hsrc : S.auxVar γ V Z p.1 p.2.1 p.2.2 ∈ e'.source) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialP γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialW γ (auxField V Z q.2.1) q.2.2) q.1) p := by
  set Θ : ℝ × ℝ × ℝ → E × E := fun q =>
    phaseRead e' (fun w : ℝ × ℝ => S.radialCurve γ (auxField V Z w.1) w.2) q.2 q.1 with hΘ_def
  have hΘ : ContDiffAt ℝ 1 Θ p := S.aux_read hγ hV hZ hLR hbox he' hp hsrc
  have hbo : IsOpen (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hFc := S.aux_continuousAt hγ hV hZ hLR hbox hp
  have hb1 : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) := hbo.mem_nhds hp
  have hb2 : ∀ᶠ q in 𝓝 p, S.auxVar γ V Z q.1 q.2.1 q.2.2 ∈ e'.source :=
    hFc.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  have hN : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) ∧
      S.auxVar γ V Z q.1 q.2.1 q.2.2 ∈ e'.source ∧ ContDiffAt ℝ 1 Θ q :=
    hb1.and (hb2.and (hΘ.eventually (by simp)))
  have hid : ∀ᶠ q in 𝓝 p,
      ((rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
          (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1,
        rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
            (S.radialP γ (auxField V Z q.2.1) q.2.2) q.1 -
          (S.metric e' he').Γ (Θ q).1 (Θ q).2
            (rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
              (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1)) : E × E) =
        fderiv ℝ Θ q (0, (0, 1)) := by
    filter_upwards [hN] with q hq
    obtain ⟨hqb, hqs, hqd⟩ := hq
    have h1 := (S.radial_variation_at hγ (c1Along_auxField hV hZ q.2.1) hLR
      (hbox q.2.1 hqb.2.1) hqb.1 hqb.2.2 he' hqs).2
    have h2 : HasDerivAt (fun t' => Θ (q.1, (q.2.1, t'))) (fderiv ℝ Θ q (0, (0, 1))) q.2.2 := by
      have hl : HasDerivAt (fun t' : ℝ => ((q.1, (q.2.1, t')) : ℝ × ℝ × ℝ))
          ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) q.2.2 :=
        (hasDerivAt_const q.2.2 q.1).prodMk
          ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact (hqd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2.2 hl
    exact h1.unique h2
  have hfd : ContinuousAt (fun q => fderiv ℝ Θ q (0, (0, 1))) p :=
    ((hΘ.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hΘc : ContinuousAt Θ p := hΘ.continuousAt
  have hmem : (Θ p).1 ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hΓc : ContinuousAt (fun q => (S.metric e' he').Γ (Θ q).1) p :=
    ContinuousAt.comp (g := (S.metric e' he').Γ) (f := fun q => (Θ q).1)
      ((S.metric e' he').continuousAt_Γ hmem) hΘc.fst
  have hU : ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e'
      (S.radialCurve γ (auxField V Z q.2.1) q.2.2) (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1)
      p :=
    hfd.fst.congr (hid.mono fun q hq => (congrArg Prod.fst hq).symm)
  refine ⟨hU, ?_, ?_⟩
  · have hc : ContinuousAt (fun q => (fderiv ℝ Θ q (0, (0, 1))).2 +
        (S.metric e' he').Γ (Θ q).1 (Θ q).2 (fderiv ℝ Θ q (0, (0, 1))).1) p :=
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
    have h1 := (S.radialFamilyProps hγ (c1Along_auxField hV hZ q.2.1) hη hLR
      (hbox q.2.1 hqb.2.1)).1 q.2.2 hqb.2.2
    exact (rep_radialW h1.2.1 (h1.1 hqb.1) he' hqs).symm

/-- §3 the auxiliary family block on the common box. -/
theorem auxFamilyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) :
    SG25Spec.AuxFamilyProps S γ V Z η L R :=
  ⟨fun u hu => ⟨S.radialFamilyProps hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu),
    S.radialJacobiProps hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu)⟩,
    fun _ hp => (S.aux_continuousAt hγ hV hZ hLR hbox hp).continuousWithinAt,

    fun _ he' _ hp hsrc => ⟨S.aux_read hγ hV hZ hLR hbox he' hp hsrc,
      S.aux_readings hγ hV hZ hη hLR hbox he' hp hsrc⟩⟩

/-- §3 the actual `r`-derivatives of the auxiliary energy, `r = 0` values, joint continuity. -/
theorem auxEnergyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) :
    SG25Spec.AuxEnergyProps S γ V Z η L R := by
  have hIoo : Ioo L R ⊆ I := fun t ht => hLR (Ioo_subset_Icc_self ht)
  refine ⟨fun u hu t ht r hr => ?_, fun u hu t ht => ?_, fun t ht => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := S.energy_hasDerivAt hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu) hr ht
    exact ⟨h1, h2.const_mul 2⟩
  · obtain ⟨h1, h2, h3⟩ := S.energy_zero hγ (c1Along_auxField hV hZ u) hη hLR (hbox u hu) ht
    refine ⟨h1, ?_, by rw [h3]⟩
    rw [h2]
    have hVd := hV.alongDiffAt (hIoo ht)
    have hZd := hZ.alongDiffAt (hIoo ht)
    have hZd' : AlongDiffAt γ (u • Z) t := (c1Along_smul hZ u).alongDiffAt (hIoo ht)
    have hcov : S.covDA γ (auxField V Z u) t = S.covDA γ V t + u • S.covDA γ Z t := by
      show S.covDA γ (V + u • Z) t = _
      rw [S.covDA_add hVd hZd', S.covDA_smul u hZd]
    simp only [gA, hcov, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · have h3 := (S.energy_zero hγ (c1Along_auxField hV hZ 0) hη hLR
      (hbox 0 ⟨by linarith, hη⟩) ht).2.2
    have hV0 : auxField V Z 0 = V := funext fun r => by simp [auxField]
    rw [h3, hV0]
  · obtain ⟨hU, -, -⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    exact (S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) (S.aux_continuousAt hγ hV hZ hLR hbox hp) (mem_chart_source E _)
      hU hU).continuousWithinAt
  · obtain ⟨hU, hP, -⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    exact (continuousAt_const.mul (S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) (S.aux_continuousAt hγ hV hZ hLR hbox hp) (mem_chart_source E _)
      hP hU)).continuousWithinAt
  · obtain ⟨hU, hP, hW⟩ := S.aux_readings hγ hV hZ hη hLR hbox
      (chart_mem_atlas E (S.auxVar γ V Z p.1 p.2.1 p.2.2)) hp (mem_chart_source E _)
    have hx := S.aux_continuousAt hγ hV hZ hLR hbox hp
    have h1 := S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (B := fun q => S.radialP γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hP hP
    have hRr := S.continuousAt_rep_riem_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (U := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (W := fun q => S.radialW γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hU hW
    have h2 := S.continuousAt_gA_family
      (σ := fun q : ℝ × ℝ × ℝ => S.radialCurve γ (auxField V Z q.2.1) q.2.2) (τ := fun q => q.1)
      (A := fun q => S.riemA (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
        (S.radialU γ (auxField V Z q.2.1) q.2.2) (S.radialW γ (auxField V Z q.2.1) q.2.2)
        (S.radialW γ (auxField V Z q.2.1) q.2.2))
      (B := fun q => S.radialU γ (auxField V Z q.2.1) q.2.2)
      (chart_mem_atlas E _) hx (mem_chart_source E _) hRr hU
    exact (continuousAt_const.mul (h1.sub h2)).continuousWithinAt

/-- §3 the corrected family block on the common box (`u = s/2` diagonal). -/
theorem corrFamilyProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R) :
    SG25Spec.CorrFamilyProps S γ V Z η L R := by
  have hhalf : ∀ s ∈ Ioo (-η) η, s / 2 ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap : ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
      ((p.1, (p.1 / 2, p.2)) : ℝ × ℝ × ℝ) ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) :=
    fun p hp => ⟨hp.1, hhalf p.1 hp.1, hp.2⟩
  have hlinC : ContDiff ℝ 1 (fun q : ℝ × ℝ => ((q.1, (q.1 / 2, q.2)) : ℝ × ℝ × ℝ)) :=
    contDiff_fst.prodMk ((contDiff_fst.div_const 2).prodMk contDiff_snd)
  refine ⟨fun s hs t ht => ?_, fun t _ => ?_, fun p hp => ?_, fun e he p hp hsrc => ⟨?_, ?_⟩,
    fun s hs t ht => ?_⟩
  · exact ((S.radialFamilyProps hγ (c1Along_auxField hV hZ (s / 2)) hη hLR
      (hbox _ (hhalf s hs))).1 t ht).1 hs
  · exact (S.maxGeo_spec (γ t) _ 0).2.1
  · exact ((S.aux_continuousAt hγ hV hZ hLR hbox (hmap p hp)).comp
      (f := fun q : ℝ × ℝ => ((q.1, (q.1 / 2, q.2)) : ℝ × ℝ × ℝ))
      hlinC.continuous.continuousAt).continuousWithinAt
  · have h3 := S.aux_read hγ hV hZ hLR hbox he (hmap p hp) hsrc
    have h4 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e
        (fun w : ℝ × ℝ => S.radialCurve γ (auxField V Z w.1) w.2) (q.1 / 2, q.2) q.1) p :=
      h3.comp (f := fun q : ℝ × ℝ => ((q.1, (q.1 / 2, q.2)) : ℝ × ℝ × ℝ)) p hlinC.contDiffAt
    exact h4.fst


  · have h3 := (S.aux_readings hγ hV hZ hη hLR hbox he (hmap p hp) hsrc).1
    exact h3.comp (f := fun q : ℝ × ℝ => ((q.1, (q.1 / 2, q.2)) : ℝ × ℝ × ℝ))
      hlinC.continuous.continuousAt
  · exact (S.radialFamilyProps hγ (c1Along_auxField hV hZ (s / 2)) hη hLR
      (hbox _ (hhalf s hs))).2.2.2.1 s hs t ht

end Box3

/-- **§3 common domain and regularity** (`CorrCommonFamily`). -/
theorem corrCommonFamily : SG25Spec.CorrCommonFamily (E := E) (X := X) := by
  intro S γ I V Z a b hγ hab habI hV hZ
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.aux_uniform hγ hV hZ hab habI
  exact ⟨η, L, R, hη, hLa, hbR, hLR, S.auxFamilyProps hγ hV hZ hη hLR hbox,
    S.auxEnergyProps hγ hV hZ hη hLR hbox, S.corrFamilyProps hγ hV hZ hη hLR hbox⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

