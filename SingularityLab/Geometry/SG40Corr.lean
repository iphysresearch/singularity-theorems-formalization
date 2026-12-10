import SingularityLab.Geometry.SG40Main

/-!
# SG-40 general proofs, part 2: G36 / G36b (the corrected actual SG-35 family)

Joint continuity of the glued SG-35 family at every base point of `[0,b]` (pasting at the
junctions `τ`, `t₁`), the uniform chart box by compactness, the variation field of a chart
correction, and the construction properties of `corrSurfFam`; G36b instantiates the G35(a)
correction clause.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Pasting along a horizontal line -/

theorem continuousAt_paste {Y : Type*} [TopologicalSpace Y] {F f g : ℝ × ℝ → Y} {x₀ : ℝ × ℝ}
    {a : ℝ} (hx : x₀.2 = a) (hf : ∀ᶠ p in 𝓝 x₀, p.2 ≤ a → F p = f p)
    (hg : ∀ᶠ p in 𝓝 x₀, a < p.2 → F p = g p) (hj : ∀ᶠ p in 𝓝 x₀, p.2 = a → f p = g p)
    (hfc : ContinuousAt f x₀) (hgc : ContinuousAt g x₀) : ContinuousAt F x₀ := by
  have hF0 : F x₀ = f x₀ := hf.self_of_nhds hx.le
  have h1 : ContinuousWithinAt F {p : ℝ × ℝ | p.2 ≤ a} x₀ := by
    refine hfc.continuousWithinAt.congr_of_eventuallyEq ?_ hF0
    filter_upwards [nhdsWithin_le_nhds hf, self_mem_nhdsWithin] with p hp hpa
    exact hp hpa
  have h2 : ContinuousWithinAt F {p : ℝ × ℝ | a ≤ p.2} x₀ := by
    have hG0 : F x₀ = g x₀ := hF0.trans (hj.self_of_nhds hx)
    refine hgc.continuousWithinAt.congr_of_eventuallyEq ?_ hG0
    filter_upwards [nhdsWithin_le_nhds hf, nhdsWithin_le_nhds hg, nhdsWithin_le_nhds hj,
      self_mem_nhdsWithin] with p hpf hpg hpj hpa
    rcases (show a ≤ p.2 from hpa).lt_or_eq with h | h
    · exact hpg h
    · rw [hpf h.symm.le, hpj h.symm]
  have h := h1.union h2
  have hu : {p : ℝ × ℝ | p.2 ≤ a} ∪ {p : ℝ × ℝ | a ≤ p.2} = univ := by
    ext p; simp [le_total]
  rw [hu, continuousWithinAt_univ] at h
  exact h

/-! ### Joint continuity of the pieces -/

set_option maxHeartbeats 1000000 in
theorem head_cont (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀)) (hτ : 0 < τ)
    (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ η > 0, ∀ r ∈ Ioo (-η) (τ + η),
      ContinuousAt (fun p : ℝ × ℝ => headVar S σ ℓ u₀ w V τ p.1 p.2) (0, r) ∧
      headVar S σ ℓ u₀ w V τ 0 r = normalGeo S σ ℓ u₀ r ∧
      ∀ e : OpenPartialHomeomorph X E, e ∈ atlas E X → normalGeo S σ ℓ u₀ r ∈ e.source →
        DifferentiableAt ℝ (fun s => e (headVar S σ ℓ u₀ w V τ s r)) 0 := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIccD : Icc 0 τ ⊆ normalDom S σ ℓ u₀ := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ (normalDom S σ ℓ u₀) := fun t ht =>
    (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η, hη, hηA⟩ := SG35Spec.exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source)
    hτ.le (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  have hIA : ∀ t ∈ Ioo (-η) (τ + η), t ∈ normalDom S σ ℓ u₀ ∧ γ t ∈ c.source := fun t ht =>
    hηA (Ioo_subset_Icc_self ht)
  have hGgeo : (S.metric c hc).IsGeodesic (fun t => c (γ t)) (Ioo (-η) (τ + η)) :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  obtain ⟨ρ₀, hρ₀, hK0, -, hK00, -⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, -, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  have hK₀d : HasDerivAt (startCorr (E := E) σ u₀ w)
      (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + (0 : ℝ) • w) w - surfTan σ u₀ w) 0 :=
    (hK0 0 ⟨by linarith, hρ₀⟩).2.1
  have hK₁eq : joinCorr S σ ℓ u₀ V τ = fun s => c (S.radialVar γ V s τ) - c (γ τ) - s • rep c γ V τ :=
    rfl
  have hK₁d : DifferentiableAt ℝ (joinCorr S σ ℓ u₀ V τ) 0 := by
    rw [hK₁eq]
    exact (((hK1 0 ⟨by linarith, hε₁⟩).2.2.1.differentiableAt).sub (differentiableAt_const _)).sub
      (differentiableAt_id.smul (differentiableAt_const _))
  have hK₁0 : joinCorr S σ ℓ u₀ V τ 0 = 0 := by
    rw [hK₁eq]; simp only [zero_smul, sub_zero]; rw [hq0, sub_self]
  refine ⟨η, hη, fun r hr => ?_⟩
  have hGr : ContinuousAt (fun t => c (γ t)) r := (hGgeo.hasDerivAt r hr).continuousAt
  have hVr : ContinuousAt (rep c γ V) r :=
    ((S.contDiffAt_radialZeta hγ hV hc (hIA r hr).1 (hIA r hr).2).snd).continuousAt
  have hs : ContinuousAt (fun p : ℝ × ℝ => p.2) ((0 : ℝ), r) := continuousAt_snd
  have hf : ContinuousAt (fun p : ℝ × ℝ => p.1) ((0 : ℝ), r) := continuousAt_fst
  have hK0p : ContinuousAt (fun p : ℝ × ℝ => startCorr (E := E) σ u₀ w p.1) ((0 : ℝ), r) :=
    ContinuousAt.comp (g := startCorr (E := E) σ u₀ w) (f := fun p : ℝ × ℝ => p.1)
      (x := ((0 : ℝ), r)) hK₀d.continuousAt hf
  have hK1p : ContinuousAt (fun p : ℝ × ℝ => joinCorr S σ ℓ u₀ V τ p.1) ((0 : ℝ), r) :=
    ContinuousAt.comp (g := joinCorr S σ ℓ u₀ V τ) (f := fun p : ℝ × ℝ => p.1)
      (x := ((0 : ℝ), r)) hK₁d.continuousAt hf
  have hGp : ContinuousAt (fun p : ℝ × ℝ => c (γ p.2)) ((0 : ℝ), r) :=
    ContinuousAt.comp (g := fun t => c (γ t)) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), r)) hGr hs
  have hVp : ContinuousAt (fun p : ℝ × ℝ => rep c γ V p.2) ((0 : ℝ), r) :=
    ContinuousAt.comp (g := rep c γ V) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), r)) hVr hs
  have hR : ContinuousAt (fun p : ℝ × ℝ => headRead S σ ℓ u₀ w V τ p.1 p.2) ((0 : ℝ), r) :=
    ((hGp.add (hf.smul hVp)).add ((continuousAt_const.sub (hs.div_const τ)).smul hK0p)).add
      ((hs.div_const τ).smul hK1p)
  have hR0 : headRead S σ ℓ u₀ w V τ 0 r = c (γ r) := by
    show c (γ r) + (0 : ℝ) • rep c γ V r + (1 - r / τ) • startCorr (E := E) σ u₀ w 0 +
      (r / τ) • joinCorr S σ ℓ u₀ V τ 0 = c (γ r)
    rw [hK00, hK₁0]; simp
  have hT : headRead S σ ℓ u₀ w V τ 0 r ∈ c.target := by rw [hR0]; exact c.map_source (hIA r hr).2
  refine ⟨ContinuousAt.comp (g := c.symm) (f := fun p : ℝ × ℝ => headRead S σ ℓ u₀ w V τ p.1 p.2)
    (x := ((0 : ℝ), r)) (c.continuousAt_symm hT) hR, ?_, fun e he hre => ?_⟩
  · show c.symm (headRead S σ ℓ u₀ w V τ 0 r) = γ r
    rw [hR0, c.left_inv (hIA r hr).2]
  · -- `s ↦ e(c⁻¹(headRead s r))` through the smooth transition
    set ψ := transition c e with hψdef
    have hψc : ContDiffOn ℝ (⊤ : ℕ∞) ψ ψ.source := (transition_contDiffOn hc he).1
    have hy : headRead S σ ℓ u₀ w V τ 0 r ∈ ψ.source := by
      simp only [hψdef, transition, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
      refine ⟨hT, ?_⟩
      show c.symm (headRead S σ ℓ u₀ w V τ 0 r) ∈ e.source
      rw [hR0, c.left_inv (hIA r hr).2]; exact hre
    have hψd : DifferentiableAt ℝ ψ (headRead S σ ℓ u₀ w V τ 0 r) :=
      (hψc.contDiffAt (ψ.open_source.mem_nhds hy)).differentiableAt (by simp)
    have hRs : DifferentiableAt ℝ (fun s => headRead S σ ℓ u₀ w V τ s r) 0 := by
      show DifferentiableAt ℝ (fun s => c (γ r) + s • rep c γ V r +
        (1 - r / τ) • startCorr (E := E) σ u₀ w s + (r / τ) • joinCorr S σ ℓ u₀ V τ s) 0
      exact ((differentiableAt_const _).add (differentiableAt_id.smul (differentiableAt_const _))).add
        ((differentiableAt_const _).smul hK₀d.differentiableAt) |>.add
          ((differentiableAt_const _).smul hK₁d)
    exact hψd.comp (f := fun s => headRead S σ ℓ u₀ w V τ s r) 0 hRs

theorem rad_cont (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (fun p : ℝ × ℝ => S.radialVar γ V p.1 p.2) (0, t) ∧ S.radialVar γ V 0 t = γ t ∧
      ∀ e : OpenPartialHomeomorph X E, e ∈ atlas E X → γ t ∈ e.source →
        DifferentiableAt ℝ (fun s => e (S.radialVar γ V s t)) 0 := by
  obtain ⟨ε, hε, hsub⟩ := exists_Icc_nhds hγ.1 ht
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFam, -, -, -⟩ :=
    radialSecondVariation S γ I V (t - ε) (t + ε) hγ (by linarith) hsub hV
  have htLR : t ∈ Ioo L R := ⟨by linarith, by linarith⟩
  refine ⟨hFam.2.1.continuousAt (prod_mem_nhds (Ioo_mem_nhds (by linarith) hη)
    (Ioo_mem_nhds htLR.1 htLR.2)), (hFam.1 t htLR).2.2.2.1, fun e he hte => ?_⟩
  obtain ⟨ε₁, hε₁, hK1, -, -⟩ := joinCorr_props S (γ := γ) (τ := t) he hte V
  exact (hK1 0 ⟨by linarith, hε₁⟩).2.2.1.differentiableAt

/-! ### The glued family at the base -/

/-- Common hypotheses of the glued family (as in G34/G35). -/
structure GluedData (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ) : Prop where
  hσ : IsNullNormalSurfaceAt S σ ℓ u₀
  hV₁ : C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀)
  hV₂ : C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀)
  hτ : 0 < τ
  hτt : τ < t₁
  hbt : t₁ < b
  hbD : b ∈ normalDom S σ ℓ u₀
  hV₁₂ : V₁ t₁ = V₂ t₁
  hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source

theorem GluedData.icc (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X}
    {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ} {V₁ V₂ : ℝ → E} {τ t₁ b : ℝ}
    (h : GluedData S σ ℓ u₀ V₁ V₂ τ t₁ b) : Icc 0 b ⊆ normalDom S σ ℓ u₀ := by
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  exact hmax.1.2.1.Icc_subset h0D h.hbD

set_option maxHeartbeats 1000000 in
/-- **Joint continuity and `s`-differentiability of the glued SG-35 family** at every base point of
`[0,b]`, and its base slice. -/
theorem surfFam_base (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X}
    {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ} (w : Fin d → ℝ) {V₁ V₂ : ℝ → E} {τ t₁ b : ℝ}
    (h : GluedData S σ ℓ u₀ V₁ V₂ τ t₁ b) {r : ℝ} (hr : r ∈ Icc 0 b) :
    ContinuousAt (fun p : ℝ × ℝ => surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ p.1 p.2) (0, r) ∧
    surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ 0 r = normalGeo S σ ℓ u₀ r ∧
    ∀ e : OpenPartialHomeomorph X E, e ∈ atlas E X → normalGeo S σ ℓ u₀ r ∈ e.source →
      DifferentiableAt ℝ (fun s => e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r)) 0 := by
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hIcc := h.icc S
  set γ := normalGeo S σ ℓ u₀ with hγdef
  obtain ⟨η, hη, hH⟩ := head_cont S σ ℓ u₀ w h.hσ V₁ τ h.hV₁ h.hτ (hIcc ⟨h.hτ.le, by
    linarith [h.hτt, h.hbt]⟩) h.hsrc
  have hsnd : ∀ {a : ℝ} {x₀ : ℝ × ℝ}, x₀.2 < a → ∀ᶠ p in 𝓝 x₀, p.2 < a := fun hx =>
    continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hx)
  have hsnd' : ∀ {a : ℝ} {x₀ : ℝ × ℝ}, a < x₀.2 → ∀ᶠ p in 𝓝 x₀, a < p.2 := fun hx =>
    continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds hx)
  have hF := fun s r' => surfFam_eq_head S σ ℓ u₀ w V₁ V₂ (τ := τ) (t₁ := t₁) (r := r') (s := s)
  rcases lt_trichotomy r τ with hrτ | hrτ | hrτ
  · -- head
    obtain ⟨hc, h0, hd⟩ := hH r ⟨by linarith [hr.1], by linarith⟩
    refine ⟨hc.congr_of_eventuallyEq ?_, by rw [hF 0 r hrτ.le]; exact h0, fun e he hre => ?_⟩
    · filter_upwards [hsnd (x₀ := ((0 : ℝ), r)) hrτ] with p hp
      exact hF p.1 p.2 hp.le
    · refine (hd e he hre).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r) = e (headVar S σ ℓ u₀ w V₁ τ s r)
      rw [hF s r hrτ.le]
  · -- the junction `τ`
    subst hrτ
    obtain ⟨hc, h0, hd⟩ := hH r ⟨by linarith [h.hτ], by linarith⟩
    obtain ⟨hrc, hr0, -⟩ := rad_cont S hγ h.hV₁ (hIcc hr)
    obtain ⟨ε₁, hε₁, hK1, -, -⟩ := joinCorr_props S (γ := γ) (τ := r) (chart_mem_atlas E (σ u₀))
      (h.hsrc r ⟨h.hτ.le, le_rfl⟩) V₁
    refine ⟨continuousAt_paste (a := r) rfl (Eventually.of_forall fun p hp => hF p.1 p.2 hp)
      ?_ ?_ hc hrc, by rw [hF 0 r le_rfl]; exact h0, fun e he hre => ?_⟩
    · filter_upwards [hsnd (x₀ := ((0 : ℝ), r)) (by linarith [h.hτt] : r < t₁)] with p hp hp'
      exact surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hp' hp.le p.1
    · have hl : ∀ᶠ p in 𝓝 ((0 : ℝ), r), p.1 ∈ Ioo (-ε₁) ε₁ :=
        continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds (by linarith) hε₁)
      filter_upwards [hl] with p hp hpr
      rw [hpr]
      show (chartAt E (σ u₀)).symm (chartAt E (σ u₀) (γ r) + p.1 • rep (chartAt E (σ u₀)) γ V₁ r +
        (1 - r / r) • startCorr (E := E) σ u₀ w p.1 + (r / r) • joinCorr S σ ℓ u₀ V₁ r p.1) =
        S.radialVar γ V₁ p.1 r
      rw [div_self h.hτ.ne', sub_self, zero_smul, add_zero, one_smul]
      simp only [joinCorr]
      rw [show chartAt E (σ u₀) (γ r) + p.1 • rep (chartAt E (σ u₀)) γ V₁ r +
          (chartAt E (σ u₀) (S.radialVar γ V₁ p.1 r) - chartAt E (σ u₀) (γ r) -
            p.1 • rep (chartAt E (σ u₀)) γ V₁ r) =
          chartAt E (σ u₀) (S.radialVar γ V₁ p.1 r) by abel]
      exact (chartAt E (σ u₀)).left_inv (hK1 p.1 hp).1
    · refine (hd e he hre).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show e (surfFam S σ ℓ u₀ w V₁ V₂ r t₁ s r) = e (headVar S σ ℓ u₀ w V₁ r s r)
      rw [hF s r le_rfl]
  · rcases lt_trichotomy r t₁ with hrt | hrt | hrt
    · obtain ⟨hrc, hr0, hd⟩ := rad_cont S hγ h.hV₁ (hIcc hr)
      have hE := fun s r' (h1 : τ < r') (h2 : r' ≤ t₁) => surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ h1 h2 s
      refine ⟨hrc.congr_of_eventuallyEq ?_, by rw [hE 0 r hrτ hrt.le]; exact hr0,
        fun e he hre => (hd e he hre).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
      · filter_upwards [hsnd' (x₀ := ((0 : ℝ), r)) hrτ, hsnd (x₀ := ((0 : ℝ), r)) hrt] with p h1 h2
        exact hE p.1 p.2 h1 h2.le
      · show e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r) = e (S.radialVar γ V₁ s r)
        rw [hE s r hrτ hrt.le]
    · subst hrt
      obtain ⟨hrc, hr0, hd⟩ := rad_cont S hγ h.hV₁ (hIcc hr)
      obtain ⟨hrc₂, -, -⟩ := rad_cont S hγ h.hV₂ (hIcc hr)
      refine ⟨continuousAt_paste (a := r) rfl ?_ ?_ ?_ hrc hrc₂,
        by rw [surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hrτ le_rfl]; exact hr0, fun e he hre =>
          (hd e he hre).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
      · filter_upwards [hsnd' (x₀ := ((0 : ℝ), r)) hrτ] with p h1 h2
        exact surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ h1 h2 p.1
      · exact Eventually.of_forall fun p hp => surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ hrτ hp p.1
      · refine Eventually.of_forall fun p hp => ?_
        show S.maxGeo (γ p.2) (V₁ p.2) 0 p.1 = S.maxGeo (γ p.2) (V₂ p.2) 0 p.1
        rw [hp, h.hV₁₂]
      · show e (surfFam S σ ℓ u₀ w V₁ V₂ τ r s r) = e (S.radialVar γ V₁ s r)
        rw [surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hrτ le_rfl]
    · obtain ⟨hrc, hr0, hd⟩ := rad_cont S hγ h.hV₂ (hIcc hr)
      have hE := fun s r' (h2 : t₁ < r') => surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ h.hτt h2 s
      refine ⟨hrc.congr_of_eventuallyEq ?_, by rw [hE 0 r hrt]; exact hr0,
        fun e he hre => (hd e he hre).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
      · filter_upwards [hsnd' (x₀ := ((0 : ℝ), r)) hrt] with p h2
        exact hE p.1 p.2 h2
      · show e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r) = e (S.radialVar γ V₂ s r)
        rw [hE s r hrt]

/-! ### Uniform chart box by compactness -/

theorem box_Icc {O : Set (ℝ × ℝ)} (hO : IsOpen O) {a c : ℝ} (hK : ∀ r ∈ Icc a c, ((0 : ℝ), r) ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ r ∈ Icc a c, (s, r) ∈ O := by
  have hc : IsCompact ({(0 : ℝ)} ×ˢ Icc a c) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hO (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact hK y hy)
  refine ⟨δ, hδ, fun s hs r hr => hsub ?_⟩
  refine Metric.mem_cthickening_of_dist_le (s, r) (0, r) δ _ ⟨rfl, hr⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero]
  exact max_le (abs_le.2 hs) hδ.le

theorem uniform_box {F : ℝ → ℝ → X} {e : OpenPartialHomeomorph X E} {a c : ℝ}
    (hF : ∀ r ∈ Icc a c, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (0, r) ∧ F 0 r ∈ e.source)
    {ν : ℝ → ℝ} (hν : Continuous ν) {L : ℝ → E} (hL : Continuous L) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ r ∈ Icc a c,
      F s r ∈ e.source ∧ e (F s r) + (s ^ 2 * ν r) • L r ∈ e.target := by
  set O := {p : ℝ × ℝ | F p.1 p.2 ∈ e.source ∧ e (F p.1 p.2) + (p.1 ^ 2 * ν p.2) • L p.2 ∈ e.target}
  have hO : ∀ r ∈ Icc a c, O ∈ 𝓝 ((0 : ℝ), r) := fun r hr => by
    obtain ⟨hc, hs⟩ := hF r hr
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), r), F p.1 p.2 ∈ e.source :=
      hc.preimage_mem_nhds (e.open_source.mem_nhds hs)
    have hG : ContinuousAt (fun p : ℝ × ℝ => e (F p.1 p.2) + (p.1 ^ 2 * ν p.2) • L p.2) (0, r) :=
      (ContinuousAt.comp (g := e) (f := fun p : ℝ × ℝ => F p.1 p.2) (x := ((0 : ℝ), r))
        (e.continuousAt hs) hc).add (by fun_prop)
    have hG0 : e (F 0 r) + ((0 : ℝ) ^ 2 * ν r) • L r ∈ e.target := by
      simpa using e.map_source hs
    have h2 := hG.preimage_mem_nhds (e.open_target.mem_nhds hG0)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  obtain ⟨δ, hδ, hbox⟩ := box_Icc isOpen_interior fun r hr => mem_interior_iff_mem_nhds.2 (hO r hr)
  exact ⟨δ, hδ, fun s hs r hr => interior_subset (s := O) (hbox s hs r hr)⟩

/-! ### The variation field of a chart correction -/

theorem hasDerivAt_sq_smul_zero {N : ℝ → E} (hN : ContinuousAt N 0) :
    HasDerivAt (fun s : ℝ => s ^ 2 • N s) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto (fun s : ℝ => s • N s) (𝓝 0) (𝓝 ((0 : ℝ) • N 0)) :=
    (continuous_id.tendsto 0).smul hN
  rw [zero_smul] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
    smul_smul]
  congr 1
  field_simp

theorem vel_corr {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {f g : ℝ → X} {N : ℝ → E}
    (h0 : g 0 = f 0)
    (hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), f s ∈ e.source ∧ g s ∈ e.source ∧ e (g s) = e (f s) + s ^ 2 • N s)
    (hf : ContinuousAt f 0) (hd : DifferentiableAt ℝ (fun s => e (f s)) 0) (hN : ContinuousAt N 0) :
    vel (E := E) g 0 = vel (E := E) f 0 := by
  have hx : f 0 ∈ e.source := hsrc.self_of_nhds.1
  have hgx : g 0 ∈ e.source := hsrc.self_of_nhds.2.1
  have hgd : HasDerivAt (fun s => e (g s)) (deriv (fun s => e (f s)) 0) 0 := by
    have h := hd.hasDerivAt.add (hasDerivAt_sq_smul_zero hN)
    rw [add_zero] at h
    exact h.congr_of_eventuallyEq (hsrc.mono fun s hs => hs.2.2)
  have hgc : ContinuousAt g 0 := by
    have hsymm : ContinuousAt (fun s => e.symm (e (g s))) 0 :=
      ContinuousAt.comp (g := e.symm) (f := fun s => e (g s)) (x := 0)
        (e.continuousAt_symm (e.map_source hgx)) hgd.continuousAt
    exact hsymm.congr_of_eventuallyEq (hsrc.mono fun s hs => (e.left_inv hs.2.1).symm)
  have hcf : CurveDiffAt (E := E) f 0 := curveDiffAt_of_chart hf he hx hd
  have hcg : CurveDiffAt (E := E) g 0 := curveDiffAt_of_chart hgc he hgx hgd.differentiableAt
  have h1 := deriv_chart hcf he hx
  have h2 := deriv_chart hcg he hgx
  rw [hgd.deriv, h1] at h2
  simp only [rep, h0] at h2
  exact trD_injective (chart_mem_atlas E (f 0)) he (mem_chart_source E (f 0)) hx h2.symm

/-! ### G36 -/

theorem pieceSet_sub {τ t₁ b t : ℝ} (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b)
    (ht : t ∈ pieceSet τ t₁ b) : t ∈ Ioo 0 b := by
  rcases ht with (ht | ht) | ht
  · exact ⟨ht.1, by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], ht.2⟩

theorem chartCorr_zero (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (ν : ℝ → ℝ) (L : ℝ → E)
    (t : ℝ) (h : c 0 t ∈ e.source) : chartCorr e c ν L 0 t = c 0 t := by
  simp only [chartCorr]
  rw [show ((0 : ℝ) ^ 2 * ν t) = 0 by ring, zero_smul, add_zero, e.left_inv h]

/-- The chart-correction body at one `t` in a fixed chart (shared by G36 and the consumers). -/
theorem corr_in (S : LorentzSpacetimeC2 E X) {F c' : ℝ → ℝ → X} {γ : ℝ → X}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {ν : ℝ → ℝ} {L : ℝ → E} {t a c : ℝ}
    (ht : t ∈ Ioo a c) (hc' : ∀ s, ∀ r ∈ Ioo a c, c' s r = chartCorr e F ν L s r)
    (hFc : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (0, t)) (hF0 : ∀ r ∈ Ioo a c, F 0 r = γ r)
    (hte : γ t ∈ e.source)
    (r1 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), F p.1 p.2 ∈ e.source)
    (r2 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (F s r)) t)
    (r3 : ContDiffAt ℝ 2 (fun s => e (F s t)) 0)
    (r4 : ContDiffAt ℝ 2 (fun s => famVelRead e F (s, t)) 0)
    (hν : DifferentiableAt ℝ ν t) (hL : ContDiff ℝ 1 L)
    (hn : ∀ r ∈ Ioo a c, (S.metric e he).g (e (γ r)) (L r) (deriv (fun r' => e (γ r')) r) = -1) :
    IsChartCorrectionIn S e F c' t ν := by
  have hnb : Ioo a c ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hLd : DifferentiableAt ℝ L t := (hL.differentiable one_ne_zero) t
  have hF00 : F 0 t ∈ e.source := by rw [hF0 t ht]; exact hte
  have harg : ∀ᶠ p in 𝓝 ((0 : ℝ), t), e (F p.1 p.2) + (p.1 ^ 2 * ν p.2) • L p.2 ∈ e.target := by
    have hνc : ContinuousAt (fun p : ℝ × ℝ => ν p.2) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := ν) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), t))
        hν.continuousAt continuousAt_snd
    have hLc : ContinuousAt (fun p : ℝ × ℝ => L p.2) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := L) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), t))
        hL.continuous.continuousAt continuousAt_snd
    have hG : ContinuousAt (fun p : ℝ × ℝ => e (F p.1 p.2) + (p.1 ^ 2 * ν p.2) • L p.2) (0, t) :=
      (ContinuousAt.comp (g := e) (f := fun p : ℝ × ℝ => F p.1 p.2) (x := ((0 : ℝ), t))
        (e.continuousAt hF00) hFc).add (((continuousAt_fst.pow 2).mul hνc).smul hLc)
    have hG0 : e (F 0 t) + ((0 : ℝ) ^ 2 * ν t) • L t ∈ e.target := by simpa using e.map_source hF00
    exact hG.preimage_mem_nhds (e.open_target.mem_nhds hG0)
  have hsnd : ∀ᶠ p in 𝓝 ((0 : ℝ), t), p.2 ∈ Ioo a c := continuousAt_snd.preimage_mem_nhds hnb
  refine ⟨he, fun _ r => ν r • L r, L, ?_, ?_, r3, r4, contDiffAt_const, contDiffAt_const,
    Eventually.of_forall fun r => rfl, hν, hLd, ?_⟩
  · filter_upwards [r1, harg, hsnd] with p hp ha hl
    refine ⟨hp, ?_, ?_⟩
    · rw [hc' p.1 p.2 hl]; exact e.map_target ha
    · rw [hc' p.1 p.2 hl]; simp only [chartCorr]; rw [e.right_inv ha, smul_smul]
  · filter_upwards [r2] with s hs
    exact ⟨hs, hν.smul hLd⟩
  · filter_upwards [hnb] with r hr
    have hev : (fun r' => e (F 0 r')) =ᶠ[𝓝 r] fun r' => e (γ r') :=
      Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun r' hr' => by simp [hF0 r' hr']
    rw [hev.deriv_eq, hF0 r hr]
    exact hn r hr

set_option maxHeartbeats 4000000 in
theorem correctedSurfaceFamily (S : LorentzSpacetimeC2 E X) : CorrectedSurfaceFamily S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b e₂ he₂ L₁ L₂ ν hsrc1
    hsrc2 hL₁ hL₂ hn1 hn2 haff hνc hνd hν0 hνb
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ with hFdef
  set c' := corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ with hc'def
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hsrc0 : ∀ t ∈ Icc 0 τ, γ t ∈ c.source := fun t ht => hsrc1 t ⟨ht.1, ht.2.trans hτt.le⟩
  have hGD : GluedData S σ ℓ u₀ V₁ V₂ τ t₁ b := ⟨hσ, hV₁, hV₂, hτ, hτt, hbt, hbD, hV12, hsrc0⟩
  have hIcc := hGD.icc S
  have hbase : ∀ r ∈ Icc 0 b, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (0, r) ∧ F 0 r = γ r ∧
      ∀ e : OpenPartialHomeomorph X E, e ∈ atlas E X → γ r ∈ e.source →
        DifferentiableAt ℝ (fun s => e (F s r)) 0 := fun r hr => surfFam_base S w hGD hr
  have hc'1 : ∀ s r, r ≤ t₁ → c' s r = chartCorr c F ν L₁ s r := fun s r hr => by
    simp only [hc'def, corrSurfFam, if_pos hr]; rfl
  have hc'2 : ∀ s r, t₁ < r → c' s r = chartCorr e₂ F ν L₂ s r := fun s r hr => by
    simp only [hc'def, corrSurfFam, if_neg (not_le.2 hr)]; rfl
  -- the SG-35 surface-start variation
  obtain ⟨-, hbr⟩ := surfaceStartBridge S d σ ℓ u₀ w hσ V₁ V₂ t₁ b hV₁ hV₂ (hτ.trans hτt) hbt hbD
    hV0 hV12 hV2b
  obtain ⟨δ₀, hvar⟩ := hbr τ hτ hτt hsrc0
  obtain ⟨-, -, -, hδ₀, hsl, -, hvf1, hvf2, -⟩ := hvar
  -- central curve
  have hcen : ∀ t ∈ Icc 0 b, c' 0 t = γ t := by
    intro t ht
    obtain ⟨-, h0, -⟩ := hbase t ht
    rcases le_or_gt t t₁ with h | h
    · rw [hc'1 0 t h, chartCorr_zero c F ν L₁ t (by rw [h0]; exact hsrc1 t ⟨ht.1, h⟩), h0]
    · rw [hc'2 0 t h, chartCorr_zero e₂ F ν L₂ t (by rw [h0]; exact hsrc2 t ⟨h.le, ht.2⟩), h0]
  -- the variation field
  have hvf : ∀ t ∈ Icc 0 b, ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ L : ℝ → E,
      Continuous L → γ t ∈ e.source → (∀ s, c' s t = chartCorr e F ν L s t) →
      varField (E := E) c' t = varField (E := E) F t := by
    intro t ht e he L hLc hte hcs
    obtain ⟨hFc, h0, hd⟩ := hbase t ht
    have hline : ContinuousAt (fun s => F s t) 0 :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) (f := fun s : ℝ => ((s, t) : ℝ × ℝ))
        (x := 0) hFc (Continuous.prodMk continuous_id continuous_const).continuousAt
    have hd' := hd e he hte
    have hF0 : F 0 t ∈ e.source := by rw [h0]; exact hte
    have hsrcF : ∀ᶠ s in 𝓝 (0 : ℝ), F s t ∈ e.source :=
      hline.preimage_mem_nhds (e.open_source.mem_nhds hF0)
    have harg : ∀ᶠ s in 𝓝 (0 : ℝ), e (F s t) + (s ^ 2 * ν t) • L t ∈ e.target := by
      have hcont : ContinuousAt (fun s : ℝ => e (F s t) + (s ^ 2 * ν t) • L t) 0 :=
        hd'.continuousAt.add (by fun_prop)
      have hv : e (F 0 t) + ((0 : ℝ) ^ 2 * ν t) • L t ∈ e.target := by simpa using e.map_source hF0
      exact hcont.preimage_mem_nhds (e.open_target.mem_nhds hv)
    refine vel_corr he (N := fun _ => ν t • L t) ?_ ?_ hline hd' continuousAt_const
    · show c' 0 t = F 0 t
      rw [hcs, chartCorr_zero e F ν L t hF0]
    · filter_upwards [hsrcF, harg] with s hs ha
      refine ⟨hs, ?_, ?_⟩
      · show c' s t ∈ e.source
        rw [hcs]; exact e.map_target ha
      · show e (c' s t) = e (F s t) + s ^ 2 • (ν t • L t)
        rw [hcs]; simp only [chartCorr]; rw [e.right_inv ha, smul_smul]
  -- the correction clause on the pieces
  have hcorr : ∀ t ∈ pieceSet τ t₁ b, IsChartCorrectionAt S F c' t ν := by
    intro t ht
    have htb := pieceSet_sub hτ hτt hbt ht
    have hreg := surfFamChartRegular S d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hsrc0 t ht
    have hF0 : ∀ r ∈ Ioo 0 b, F 0 r = γ r := fun r hr => (hbase r ⟨hr.1.le, hr.2.le⟩).2.1
    by_cases hlt : t < t₁
    · obtain ⟨r1, r2, r3, r4⟩ := hreg c hc (hsrc1 t ⟨htb.1.le, hlt.le⟩)
      exact ⟨_, corr_in S hc (a := 0) (c := t₁) ⟨htb.1, hlt⟩ (fun s r hr => hc'1 s r hr.2.le)
        (hbase t ⟨htb.1.le, htb.2.le⟩).1 (fun r hr => hF0 r ⟨hr.1, hr.2.trans hbt⟩)
        (hsrc1 t ⟨htb.1.le, hlt.le⟩) r1 r2 r3 r4 (hνd t ht) hL₁
        (fun r hr => hn1 r ⟨hr.1.le, hr.2.le⟩)⟩
    · have hgt : t₁ < t := by
        rcases ht with (ht | ht) | ht
        · exact absurd (ht.2.trans hτt) hlt
        · exact absurd ht.2 hlt
        · exact ht.1
      obtain ⟨r1, r2, r3, r4⟩ := hreg e₂ he₂ (hsrc2 t ⟨hgt.le, htb.2.le⟩)
      exact ⟨_, corr_in S he₂ (a := t₁) (c := b) ⟨hgt, htb.2⟩ (fun s r hr => hc'2 s r hr.1)
        (hbase t ⟨htb.1.le, htb.2.le⟩).1 (fun r hr => hF0 r ⟨by linarith [hr.1, hτ, hτt], hr.2⟩)
        (hsrc2 t ⟨hgt.le, htb.2.le⟩) r1 r2 r3 r4 (hνd t ht) hL₂
        (fun r hr => hn2 r ⟨hr.1.le, hr.2.le⟩)⟩
  -- the second coefficient (G33)
  have hsec : ∀ t ∈ pieceSet τ t₁ b,
      famSecond S c' t = famSecond S F t - 4 * deriv ν t := by
    intro t ht
    have htb := pieceSet_sub hτ hτt hbt ht
    have hbase' : ∀ᶠ r in 𝓝 t, F 0 r = γ r :=
      Filter.mem_of_superset (Ioo_mem_nhds htb.1 htb.2) fun r hr =>
        (hbase r ⟨hr.1.le, hr.2.le⟩).2.1
    obtain ⟨-, -, -, -, h⟩ := (correctionCoefficient S).2 F c' γ (normalDom S σ ℓ u₀) t ν hγ
      (hIcc ⟨htb.1.le, htb.2.le⟩) hbase' (hcorr t ht)
    exact h
  -- the uniform `δ`
  set νc : ℝ → ℝ := fun r => ν (max 0 (min r b)) with hνcdef
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hνcc : Continuous νc :=
    hνc.comp_continuous (by fun_prop) fun r => ⟨le_max_left _ _, max_le hb0 (min_le_right _ _)⟩
  have hνeq : ∀ r ∈ Icc 0 b, νc r = ν r := fun r hr => by
    simp only [hνcdef, min_eq_left hr.2, max_eq_right hr.1]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := uniform_box (F := F) (e := c) (a := 0) (c := t₁)
    (fun r hr => ⟨(hbase r ⟨hr.1, hr.2.trans hbt.le⟩).1, by
      rw [(hbase r ⟨hr.1, hr.2.trans hbt.le⟩).2.1]; exact hsrc1 r hr⟩) hνcc hL₁.continuous
  obtain ⟨δ₂, hδ₂, hb₂⟩ := uniform_box (F := F) (e := e₂) (a := t₁) (c := b)
    (fun r hr => ⟨(hbase r ⟨by linarith [hr.1], hr.2⟩).1, by
      rw [(hbase r ⟨by linarith [hr.1], hr.2⟩).2.1]; exact hsrc2 r hr⟩) hνcc hL₂.continuous
  obtain ⟨U, hU, hUt, hUaff⟩ := haff
  have ht₁b : t₁ ∈ Icc 0 b := ⟨by linarith, hbt.le⟩
  obtain ⟨hFc₁, hF0₁, -⟩ := hbase t₁ ht₁b
  have hF1src : F 0 t₁ ∈ c.source := by rw [hF0₁]; exact hsrc1 t₁ ⟨by linarith, le_rfl⟩
  have hl1 : ContinuousAt (fun s => c (F s t₁)) 0 :=
    ContinuousAt.comp (g := c) (f := fun s => F s t₁) (x := 0) (c.continuousAt hF1src)
      (ContinuousAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) (f := fun s : ℝ => ((s, t₁) : ℝ × ℝ))
        (x := 0) hFc₁ (Continuous.prodMk continuous_id continuous_const).continuousAt)
  have hU0 : c (F 0 t₁) ∈ U := by rw [hF0₁]; exact mem_of_mem_nhds hU
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), c (F s t₁) ∈ U ∧ c (F s t₁) + (s ^ 2 * ν t₁) • L₁ t₁ ∈ U := by
    have h2 : ContinuousAt (fun s : ℝ => c (F s t₁) + (s ^ 2 * ν t₁) • L₁ t₁) 0 :=
      hl1.add (by fun_prop)
    have e1 : (fun s => c (F s t₁)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := hl1.preimage_mem_nhds (by rw [hF0₁]; exact hU)
    have e2 : (fun s : ℝ => c (F s t₁) + (s ^ 2 * ν t₁) • L₁ t₁) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      h2.preimage_mem_nhds (by simpa [hF0₁] using hU)
    filter_upwards [e1, e2] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.eventually_nhds_iff.1 hev1
  set δ := min (min δ₀ δ₁) (min δ₂ δ₃) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃)
  refine ⟨⟨δ, hδ, fun s hs => ?_⟩, hcen, fun t ht => ?_, fun t ht => ?_, hcorr, hsec⟩
  · have hsabs : |s| < δ := abs_lt.2 ⟨hs.1, hs.2⟩
    have hs0 : s ∈ Ioo (-δ₀) δ₀ := abs_lt.1 (lt_of_lt_of_le hsabs
      ((min_le_left _ _).trans (min_le_left _ _)))
    have hs1 : s ∈ Icc (-δ₁) δ₁ := abs_le.1 (le_of_lt (lt_of_lt_of_le hsabs
      ((min_le_left _ _).trans (min_le_right _ _))))
    have hs2 : s ∈ Icc (-δ₂) δ₂ := abs_le.1 (le_of_lt (lt_of_lt_of_le hsabs
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hs3 : dist s 0 < δ₃ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hsabs ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hst, hen, -, -, hcont, -⟩ := hsl s hs0
    have h0t₁ : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, by linarith⟩
    have hbI : b ∈ Icc t₁ b := ⟨hbt.le, le_rfl⟩
    -- the splice at `t₁`
    have hsplice : chartCorr c F ν L₁ s t₁ = chartCorr e₂ F ν L₂ s t₁ := by
      obtain ⟨hy, hya⟩ := hb₃ hs3
      obtain ⟨-, h2, h3⟩ := hUaff _ hy (s ^ 2 * ν t₁) hya
      have hl : c.symm (c (F s t₁)) = F s t₁ := c.left_inv (hb₁ s hs1 t₁ ⟨by linarith, le_rfl⟩).1
      rw [hl] at h3
      simp only [chartCorr]
      rw [← h3, e₂.left_inv h2]
    have hcont1 : ContinuousOn (chartCorr c F ν L₁ s) (Icc 0 t₁) := by
      have hA : ContinuousOn (fun r => c (F s r)) (Icc 0 t₁) :=
        c.continuousOn.comp (hcont.mono (Icc_subset_Icc le_rfl hbt.le))
          fun r hr => (hb₁ s hs1 r hr).1
      have hB : ContinuousOn (fun r => (s ^ 2 * ν r) • L₁ r) (Icc 0 t₁) :=
        (continuousOn_const.mul (hνc.mono (Icc_subset_Icc le_rfl hbt.le))).smul
          hL₁.continuous.continuousOn
      exact c.continuousOn_symm.comp (hA.add hB) fun r hr => by
        have := (hb₁ s hs1 r hr).2
        rwa [hνeq r ⟨hr.1, hr.2.trans hbt.le⟩] at this
    have hcont2 : ContinuousOn (chartCorr e₂ F ν L₂ s) (Icc t₁ b) := by
      have hA : ContinuousOn (fun r => e₂ (F s r)) (Icc t₁ b) :=
        e₂.continuousOn.comp (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
          fun r hr => (hb₂ s hs2 r hr).1
      have hB : ContinuousOn (fun r => (s ^ 2 * ν r) • L₂ r) (Icc t₁ b) :=
        (continuousOn_const.mul (hνc.mono (Icc_subset_Icc (by linarith) le_rfl))).smul
          hL₂.continuous.continuousOn
      exact e₂.continuousOn_symm.comp (hA.add hB) fun r hr => by
        have := (hb₂ s hs2 r hr).2
        rwa [hνeq r ⟨by linarith [hr.1], hr.2⟩] at this
    refine ⟨?_, ?_, ?_⟩
    · rw [hc'1 s 0 (by linarith)]
      simp only [chartCorr]
      rw [hν0, mul_zero, zero_smul, add_zero, c.left_inv (hb₁ s hs1 0 h0t₁).1]
      exact hst
    · rw [hc'2 s b hbt]
      simp only [chartCorr]
      rw [hνb, mul_zero, zero_smul, add_zero, e₂.left_inv (hb₂ s hs2 b hbI).1]
      exact hen
    · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ t₁ by linarith) hbt.le]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact hcont1.congr fun r hr => hc'1 s r hr.2
      · refine hcont2.congr fun r hr => ?_
        rcases hr.1.lt_or_eq with h | h
        · exact hc'2 s r h
        · rw [← h, hc'1 s t₁ le_rfl, hsplice]
  · rw [hvf t ⟨ht.1, ht.2.trans hbt.le⟩ c hc L₁ hL₁.continuous (hsrc1 t ht)
      (fun s => hc'1 s t ht.2)]
    exact hvf1 t ht
  · by_cases h : t₁ < t
    · rw [hvf t ⟨by linarith [ht.1], ht.2⟩ e₂ he₂ L₂ hL₂.continuous (hsrc2 t ht)
        (fun s => hc'2 s t h)]
      exact hvf2 t ht
    · have ht1 : t = t₁ := le_antisymm (not_lt.1 h) ht.1
      rw [hvf t ⟨by linarith [ht.1], ht.2⟩ c hc L₁ hL₁.continuous
        (by rw [ht1]; exact hsrc1 t₁ ⟨by linarith, le_rfl⟩) (fun s => hc'1 s t (by rw [ht1]))]
      exact hvf2 t ht

/-! ### G36b -/

theorem correctionClauseInstance (S : LorentzSpacetimeC2 E X) : CorrectionClauseInstance S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b e₂ he₂ L₁ L₂ hsrc1 hsrc2
    hL₁ hL₂ hn1 hn2 haff
  have hsrc0 : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source := fun t ht =>
    hsrc1 t ⟨ht.1, ht.2.trans hτt.le⟩
  obtain ⟨⟨ν, hν0, hνb, hνc, hνd, hcl⟩, -⟩ := surfaceCorrectionDichotomy S d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b
    hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc0
  obtain ⟨-, -, -, -, hcorr, -⟩ := correctedSurfaceFamily S d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ
    hτt hbt hbD hV0 hV12 hV2b e₂ he₂ L₁ L₂ ν hsrc1 hsrc2 hL₁ hL₂ hn1 hn2 haff hνc
    (fun t ht => (hνd t ht).differentiableAt) hν0 hνb
  exact ⟨ν, hν0, hνb, hνc, hνd, hcorr, hcl _ hcorr⟩

end SG40Spec

end SingularityLab.Geometry
