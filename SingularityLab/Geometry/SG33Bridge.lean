import SingularityLab.Geometry.SG33Spec
import SingularityLab.Geometry.SG32Bridge

/-!
# SG-33 main line: the actual null normal geodesic variation (general `S`)

Closes the three general C1 targets of `SG33Spec` for every actual `C²` space-time
`S : LorentzSpacetimeC2 E X`:

* `normalVarIdentity` (G6): `trD_self` gives `normalVel … 0 = ℓ u₀`, hence the central slice and
  its maximal domain are literally `normalGeo`/`normalDom`; for any family with the SG-32 G3 slice
  data, frozen `vel_eq_trD_deriv` identifies the preferred-chart velocity with `normalVel`, and the
  uniqueness clause of frozen `maxGeo_spec` identifies the slice with `normalVar`; the variation
  fields agree because they only depend on the germ at `s = 0`.  Every frozen SG-32 G3 witness
  (`IsG3Witness`) is such a family for small `|s|` (premise (i): `σ` stays in `c.source`).
* `normalVarRegular` (G7): the same construction as the frozen SG-32 G3 proof (frozen SG-22
  `compact_segment` on the data curve `s ↦ (c σ(u₀+sw), ℓ(u₀+sw))`); every slice `C (zc s)` is
  identified with `normalVar … s` on `(L,R)` through the `FamilyProps` initial-phase clause
  (`C (zc s) 0 = σ(u₀+sw)`, chart-`c` velocity `ℓ(u₀+sw)`) and frozen `vel_eq_trD_deriv` +
  `maxGeo_spec` (`slice_eq_normalVar`); the `VariationProps` joint-`C¹` clause that SG-32 discarded
  is now kept and transferred to `normalVar` on the open box; nullness of every slice on its whole
  maximal domain from frozen
  `gA_vel_chart` (chart `c`) and `gA_vel_const`; Jacobi data via `JacobiAt.congr`/`covDA_congr`.
* `focalVariationPackage` (G8): the frozen SG-32 `trappedNormalDichotomy` (same frame, same
  maximal domain) and G7 with `T = t₁`, `w = Σ c_a u_a`; Jacobi uniqueness identifies
  `Σ c_a J_a` with the variation field of `normalVar … w` on the box.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}

/-! ### G6: same object -/

theorem normalVel_zero (w : Fin d → ℝ) : normalVel σ ℓ u₀ w 0 = ℓ u₀ := by
  simp only [normalVel, zero_smul, add_zero]
  rw [trD_self (mem_chart_source E (σ u₀))]
  rfl

theorem normalVar_zero (w : Fin d → ℝ) : normalVar S σ ℓ u₀ w 0 = normalGeo S σ ℓ u₀ := by
  show S.maxGeo (σ (u₀ + (0 : ℝ) • w)) (normalVel σ ℓ u₀ w 0) 0 = S.maxGeo (σ u₀) (ℓ u₀) 0
  rw [normalVel_zero, zero_smul, add_zero]

theorem normalVarDom_zero (w : Fin d → ℝ) : normalVarDom S σ ℓ u₀ w 0 = normalDom S σ ℓ u₀ := by
  show S.maxDom (σ (u₀ + (0 : ℝ) • w)) (normalVel σ ℓ u₀ w 0) 0 = S.maxDom (σ u₀) (ℓ u₀) 0
  rw [normalVel_zero, zero_smul, add_zero]

/-- The actual variation field only depends on the germ of the family at `s = 0`. -/
theorem varField_congr {F G : ℝ → ℝ → X} {t : ℝ} (h : ∀ᶠ s in 𝓝 (0 : ℝ), F s t = G s t) :
    varField (E := E) F t = varField G t := by
  have h0 : F 0 t = G 0 t := h.self_of_nhds
  show deriv (fun s => chartAt E (F 0 t) (F s t)) 0 = deriv (fun s => chartAt E (G 0 t) (G s t)) 0
  rw [h0]
  exact Filter.EventuallyEq.deriv_eq (h.mono fun s hs => by simp only [hs])

/-- A slice with the G3 data is the slice of `normalVar`. -/
theorem slice_eq_normalVar {w : Fin d → ℝ} {L R s : ℝ} {F : ℝ → X} (h0 : (0 : ℝ) ∈ Ioo L R)
    (hsrc : σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source) (hg : S.IsSpacetimeGeodesic F (Ioo L R))
    (hF0 : F 0 = σ (u₀ + s • w))
    (hd : deriv (fun t => chartAt E (σ u₀) (F t)) 0 = ℓ (u₀ + s • w)) :
    Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧ EqOn F (normalVar S σ ℓ u₀ w s) (Ioo L R) := by
  have hsrc' : F 0 ∈ (chartAt E (σ u₀)).source := by rw [hF0]; exact hsrc
  have hv : vel (E := E) F 0 = normalVel σ ℓ u₀ w s := by
    rw [S.vel_eq_trD_deriv hg h0 (chart_mem_atlas E (σ u₀)) hsrc', hd, hF0]
    rfl
  exact (S.maxGeo_spec (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0).2.2.2.2 F (Ioo L R) hg h0 hF0 hv

theorem family_eq_normalVar {w : Fin d → ℝ} {L R δ : ℝ} {F : ℝ → ℝ → X}
    (h0 : (0 : ℝ) ∈ Ioo L R) (hδ : 0 < δ)
    (hF : ∀ s ∈ Ioo (-δ) δ, σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      S.IsSpacetimeGeodesic (F s) (Ioo L R) ∧ F s 0 = σ (u₀ + s • w) ∧
      deriv (fun t => chartAt E (σ u₀) (F s t)) 0 = ℓ (u₀ + s • w)) :
    (∀ s ∈ Ioo (-δ) δ, Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R)) ∧
    ∀ t ∈ Ioo L R, varField (E := E) F t = varField (normalVar S σ ℓ u₀ w) t := by
  have hs : ∀ s ∈ Ioo (-δ) δ, Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R) := fun s hs =>
    slice_eq_normalVar S h0 (hF s hs).1 (hF s hs).2.1 (hF s hs).2.2.1 (hF s hs).2.2.2
  refine ⟨hs, fun t ht => varField_congr ?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs'
  exact (hs s hs').2 ht

theorem g3Witness_eq_normalVar (h : IsNullNormalSurfaceAt S σ ℓ u₀) {T : ℝ} {w : Fin d → ℝ}
    {L R δ : ℝ} {F : ℝ → ℝ → X} (hT : 0 ≤ T) (hW : IsG3Witness S σ ℓ u₀ T w L R δ F) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      (∀ s ∈ Ioo (-δ') δ', Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
        EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R)) ∧
      ∀ t ∈ Ioo L R, varField (E := E) F t = varField (normalVar S σ ℓ u₀ w) t := by
  obtain ⟨hL, hR, -, hδ, hsl, -⟩ := hW
  have h0 : (0 : ℝ) ∈ Ioo L R := ⟨hL, lt_of_le_of_lt hT hR⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_line h.1 w)
  have hm : 0 < min δ δ₁ := lt_min hδ hδ₁
  refine ⟨min δ δ₁, hm, min_le_left _ _, family_eq_normalVar S h0 hm fun s hs => ?_⟩
  have hs' : s ∈ Ioo (-δ) δ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  refine ⟨hball ?_, (hsl s hs').1, (hsl s hs').2.1, (hsl s hs').2.2.1⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩

/-- **G6.** -/
theorem normalVarIdentity : NormalVarIdentity S :=
  ⟨fun _ _ _ _ w => ⟨normalVel_zero w, normalVar_zero S w, normalVarDom_zero S w⟩,
    fun _ _ _ _ _ _ _ _ _ h0 hδ hF => family_eq_normalVar S h0 hδ hF,
    fun _ _ _ _ h _ _ _ _ _ _ hT hW => g3Witness_eq_normalVar S h hT hW⟩

/-! ### G7: joint `C¹` regularity, nullness and Jacobi data of the actual variation -/

/-- **G7.** -/
theorem normalVarRegular : NormalVarRegular S := by
  intro d σ ℓ u₀ h T hT hsub w
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨L, R, V, C, hFam, hVar, -, -⟩ := S.compact_segment (normalGeo S σ ℓ u₀)
    (normalDom S σ ℓ u₀) 0 T 0 hγ hT hsub (left_mem_Icc.2 hT)
  obtain ⟨hL, hR, hLR, hVo, -, hz0V, hzV, -⟩ := hFam
  have h0R : (0 : ℝ) < R := lt_of_le_of_lt hT hR
  have h0LR : (0 : ℝ) ∈ Ioo L R := ⟨hL, h0R⟩
  let zc : ℝ → E × E := fun s => (surfRead σ u₀ (u₀ + s • w), ℓ (u₀ + s • w))
  have hz0 : SG22Spec.z0 (normalGeo S σ ℓ u₀) 0 = zc 0 := by
    show (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0),
      vel (E := E) (normalGeo S σ ℓ u₀) 0) = _
    rw [hv0, hγ0]
    simp [zc, surfRead]
  have hφd := diff_surfRead S h
  have hℓd := diff_ell S h
  have hderiv : HasDerivAt zc (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) 0 :=
    (hasDerivAt_line hφd w).prodMk (hasDerivAt_line hℓd w)
  have hφ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) u :=
    (h.2.1.of_le (by norm_num)).eventually (by simp)
  have hℓ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 ℓ u := h.2.2.1.eventually (by simp)
  have hzVev : ∀ᶠ s in 𝓝 (0 : ℝ), zc s ∈ V :=
    hderiv.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hz0 ▸ hz0V))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_line hφ1 w).and ((eventually_line hℓ1 w).and
      ((eventually_line h.1 w).and (hzVev.and (eventually_line h.2.2.2.2.1 w)))))
  have hIoo : ∀ s ∈ Ioo (-δ) δ, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) (u₀ + s • w) ∧
      ContDiffAt ℝ 1 ℓ (u₀ + s • w) ∧ σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧ zc s ∈ V ∧
      ((S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w)) (ℓ (u₀ + s • w)) (ℓ (u₀ + s • w)) = 0 ∧
        ∀ v : Fin d → ℝ, (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w)) (ℓ (u₀ + s • w))
          (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) v) = 0) :=
    fun s hs => hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩)
  have hline : ∀ s : ℝ, ContDiffAt ℝ 1 (fun r : ℝ => u₀ + r • w) s := fun s =>
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hcd : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := fun s hs => by
    have h1 : ContDiffAt ℝ 1 (surfRead (E := E) σ u₀ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := surfRead (E := E) σ u₀) s (hIoo s hs).1 (hline s)
    have h2 : ContDiffAt ℝ 1 (ℓ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := ℓ) s (hIoo s hs).2.1 (hline s)
    exact (h1.prodMk h2).contDiffWithinAt
  obtain ⟨hgeo, -, hC1, hJac, hvar0, hcov0, -⟩ :=
    hVar zc δ hδ (fun s hs => (hIoo s hs).2.2.2.1) hcd hz0.symm
  have hdz : deriv zc 0 = (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) := hderiv.deriv
  -- the slices of the compact-segment family are the slices of `normalVar`
  have hslice : ∀ s ∈ Ioo (-δ) δ, C (zc s) 0 = σ (u₀ + s • w) ∧
      deriv (fun t => chartAt E (σ u₀) (C (zc s) t)) 0 = ℓ (u₀ + s • w) := by
    intro s hs
    obtain ⟨-, hC0, hph, -⟩ := hzV (zc s) (hIoo s hs).2.2.2.1
    have hsrc := (hIoo s hs).2.2.1
    have hF0 : C (zc s) 0 = σ (u₀ + s • w) := by
      rw [hC0, hγ0]
      exact (chartAt E (σ u₀)).left_inv hsrc
    refine ⟨hF0, ?_⟩
    have := congrArg Prod.snd hph
    simp only [phaseRead, hγ0] at this
    exact this
  have hid : ∀ s ∈ Ioo (-δ) δ, Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      EqOn (C (zc s)) (normalVar S σ ℓ u₀ w s) (Ioo L R) := fun s hs =>
    slice_eq_normalVar S h0LR (hIoo s hs).2.2.1 (hgeo s hs) (hslice s hs).1 (hslice s hs).2
  have hnhd0 : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ
  have hvf : ∀ t ∈ Ioo L R,
      varField (E := E) (fun s => C (zc s)) t = varField (normalVar S σ ℓ u₀ w) t := fun t ht =>
    varField_congr (F := fun s => C (zc s)) (G := normalVar S σ ℓ u₀ w)
      (Filter.mem_of_superset hnhd0 fun s hs => (hid s hs).2 ht)
  have hvfev : ∀ t ∈ Ioo L R, varField (E := E) (fun s => C (zc s)) =ᶠ[𝓝 t]
      varField (normalVar S σ ℓ u₀ w) := fun t ht =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => hvf τ hτ
  have hJac' : S.IsJacobiAlong (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) (Ioo L R) :=
    fun t ht => JacobiAt.congr S (hvfev t ht) (hJac t ht)
  have hvar0' : varField (E := E) (normalVar S σ ℓ u₀ w) 0 = surfTan σ u₀ w := by
    rw [← hvf 0 h0LR, hvar0, hdz]; rfl
  have hcov0' : S.covDA (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) 0 =
      nullWeingarten S σ ℓ u₀ w := by
    rw [← covDA_congr S (γ := normalGeo S σ ℓ u₀) (hvfev 0 h0LR), hcov0, hdz, hz0]
    simp only [zc, zero_smul, add_zero, hγ0]
    rw [(S.met (σ u₀)).Γ_symm (base_mem_U S)]
    rfl
  have huniq : ∀ J : ℝ → E, S.IsJacobiAlong (normalGeo S σ ℓ u₀) J (normalDom S σ ℓ u₀) →
      J 0 = surfTan σ u₀ w → S.covDA (normalGeo S σ ℓ u₀) J 0 = nullWeingarten S σ ℓ u₀ w →
      EqOn J (varField (normalVar S σ ℓ u₀ w)) (Ioo L R) := fun J hJ hJ0 hDJ0 =>
    IsJacobiAlong.eqOn S hγ isOpen_Ioo isPreconnected_Ioo hLR
      (fun t ht => hJ t (hLR ht)) hJac' h0LR (by rw [hJ0, hvar0']) (by rw [hDJ0, hcov0'])
  -- joint `C¹` in every atlas chart, transferred from the frozen `VariationProps` clause
  have hC1' : ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
      ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, normalVar S σ ℓ u₀ w s t ∈ e.source →
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (normalVar S σ ℓ u₀ w) q.1 q.2) (s, t) := by
    intro e he s hs t ht hst
    have hst' : C (zc s) t ∈ e.source := by rw [(hid s hs).2 ht]; exact hst
    refine (hC1 e he s hs t ht hst').congr_of_eventuallyEq ?_
    have hbox : Ioo (-δ) δ ×ˢ Ioo L R ∈ 𝓝 (s, t) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hbox] with q hq
    have hEq := (hid q.1 hq.1).2
    refine Prod.ext ?_ ?_
    · show e (normalVar S σ ℓ u₀ w q.1 q.2) = e (C (zc q.1) q.2)
      rw [hEq hq.2]
    · show deriv (fun τ => e (normalVar S σ ℓ u₀ w q.1 τ)) q.2 =
        deriv (fun τ => e (C (zc q.1) τ)) q.2
      exact Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hq.2) fun τ hτ => congrArg (⇑e) (hEq hτ).symm)
  -- each slice: maximal, initial data, null on its whole maximal domain
  have hslices : ∀ s ∈ Ioo (-δ) δ,
      Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      S.IsMaximalSpacetimeGeodesic (normalVar S σ ℓ u₀ w s) (normalVarDom S σ ℓ u₀ w s) ∧
      normalVar S σ ℓ u₀ w s 0 = σ (u₀ + s • w) ∧
      σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      deriv (fun t => chartAt E (σ u₀) (normalVar S σ ℓ u₀ w s t)) 0 = ℓ (u₀ + s • w) ∧
      ∀ t ∈ normalVarDom S σ ℓ u₀ w s,
        S.gA (normalVar S σ ℓ u₀ w s) (vel (normalVar S σ ℓ u₀ w s))
          (vel (normalVar S σ ℓ u₀ w s)) t = 0 := by
    intro s hs
    have hspec : (0 : ℝ) ∈ normalVarDom S σ ℓ u₀ w s ∧
        normalVar S σ ℓ u₀ w s 0 = σ (u₀ + s • w) ∧
        S.IsMaximalSpacetimeGeodesic (normalVar S σ ℓ u₀ w s) (normalVarDom S σ ℓ u₀ w s) := by
      obtain ⟨a, b, -, c, -⟩ := S.maxGeo_spec (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0
      exact ⟨a, b, c⟩
    have hsrc := (hIoo s hs).2.2.1
    have hEq := (hid s hs).2
    have hder : deriv (fun t => chartAt E (σ u₀) (normalVar S σ ℓ u₀ w s t)) 0 =
        ℓ (u₀ + s • w) := by
      rw [← (hslice s hs).2]
      exact Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0LR) fun τ hτ =>
          congrArg (⇑(chartAt E (σ u₀))) (hEq hτ).symm)
    refine ⟨(hid s hs).1, hspec.2.2, hspec.2.1, hsrc, hder, fun t ht => ?_⟩
    have hsrc0 : normalVar S σ ℓ u₀ w s 0 ∈ (chartAt E (σ u₀)).source := by
      rw [hspec.2.1]; exact hsrc
    rw [hspec.2.2.1.gA_vel_const S ht hspec.1,
      S.gA_vel_chart (hspec.2.2.1.curveDiffAt S hspec.1) (chart_mem_atlas E (σ u₀)) hsrc0, hder,
      hspec.2.1]
    exact (hIoo s hs).2.2.2.2.1
  exact ⟨L, R, δ, hR, hL, h0R, hLR, hδ, hslices, hC1', hJac', hvar0', hcov0', huniq⟩

/-! ### G8: the package -/

theorem nullWeingarten_sum (c : Fin d → ℝ) (u : Fin d → Fin d → ℝ) :
    nullWeingarten S σ ℓ u₀ (∑ a, c a • u a) = ∑ a, c a • nullWeingarten S σ ℓ u₀ (u a) := by
  simp only [nullWeingarten, surfTan_sum, map_sum, map_smul, smul_add, Finset.sum_add_distrib,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

theorem surfTan_comb_ne {u : Fin d → Fin d → ℝ} (hu : IsOrthonormalTangent S σ u₀ u)
    {c : Fin d → ℝ} (hc : c ≠ 0) : surfTan (E := E) σ u₀ (∑ a, c a • u a) ≠ 0 := by
  intro h0
  apply hc
  funext b
  have h1 := congrArg (fun x => gBase S σ u₀ x (surfTan σ u₀ (u b))) h0
  simp only [surfTan_sum, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
    _root_.zero_apply] at h1
  have h2 : ∀ j, gBase S σ u₀ (surfTan σ u₀ (u j)) (surfTan σ u₀ (u b)) =
      if j = b then 1 else 0 := fun j => hu j b
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simpa using h1

/-- **G8.** -/
theorem focalVariationPackage : FocalVariationPackage S := by
  intro d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  obtain ⟨h0, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨n, e, hF, he0, hdich⟩ := trappedNormalDichotomy S d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  refine ⟨n, e, hF, he0, ?_⟩
  rcases hdich with ⟨t₁, ht₁D, ht₁pos, ht₁le, hIcc, hfoc, c, hc, β, hβ⟩ | hinc
  · left
    obtain ⟨L, R, δ, hR, hbox⟩ :=
      normalVarRegular S d σ ℓ u₀ h t₁ ht₁pos.le hIcc (∑ a, c a • u a)
    obtain ⟨hJc, hDJc⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun a _ => hJ.1 a
    have hJc0 : (fun τ => ∑ a, c a • J a τ) 0 = surfTan σ u₀ (∑ a, c a • u a) := by
      simp only [surfTan_sum, hJ.2.1]
    have hDJc0 : S.covDA (normalGeo S σ ℓ u₀) (fun τ => ∑ a, c a • J a τ) 0 =
        nullWeingarten S σ ℓ u₀ (∑ a, c a • u a) := by
      rw [hDJc 0 h0, nullWeingarten_sum]
      simp only [hJ.2.2]
    have heq := hbox.2.2.2.2.2.2.2.2.2 (fun τ => ∑ a, c a • J a τ) hJc hJc0 hDJc0
    have ht₁LR : t₁ ∈ Ioo L R := ⟨lt_trans hbox.1 ht₁pos, hR⟩
    refine ⟨t₁, ht₁D, ht₁pos, ht₁le, hIcc, hfoc, c, hc, β, hβ, surfTan_comb_ne S hu hc, L, R, δ,
      hR, hbox, fun t ht => (heq ht).symm, ?_⟩
    have h1 := heq ht₁LR
    simp only at h1
    rw [← h1]
    exact hβ
  · right
    exact ⟨hinc, fun w => ⟨normalVar_zero S w, normalVarDom_zero S w⟩⟩

/-- **SG-33 main root.** -/
theorem sg33MainRoot : SG33MainRoot S :=
  ⟨normalVarIdentity S, normalVarRegular S, focalVariationPackage S⟩

end SG33Spec

end SingularityLab.Geometry
