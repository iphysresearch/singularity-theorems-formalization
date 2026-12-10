import SingularityLab.Geometry.NullNormalPair

/-!
# SG-02 closeout 7e: variation realisation of hypersurface focal points (across charts)

The chart-local `LorentzMetric.IsFocal` of `Focal` (Jacobi boundary data `J(0) = Dφ w`,
`D_tJ(0) = S w`, `J(b) = 0`) is kept unchanged.  Here, for a smooth spacelike hypersurface patch
in an atlas chart `e`:

* `surfFam`: the real family of space-time geodesics leaving the surface,
  `c_w(s,t) = geodAt(φ(y₀ + s w), N(y₀ + s w))(t)`, along the whole maximal normal geodesic
  (across charts); its variation field is a Jacobi field with `J(0) = Dφ w`,
  `D_tJ(0) = Dφ-derivative of N` (`surfJac_spec`, generic surface data);
* `IsFocalAlong`: the Jacobi-boundary definition of a focal point, along the space-time normal
  geodesic (no chart condition on `[0,b]`);
* **variation realisation** `isFocalAlong_iff_variation`: focal points are exactly the parameters
  where the variation field of the real normal family in some direction `w` (`Dφ w ≠ 0`)
  vanishes;
* **bridge to the old definition** `isFocalAlong_of_isFocal`: a chart-local `IsFocal` (with
  `t₀ = 0`) gives a focal point along the space-time normal geodesic.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {Fs : Type*} [NormedAddCommGroup Fs] [NormedSpace ℝ Fs]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

section surf

variable {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)

/-- Initial data `s ↦ (φ(y₀ + s v), N(y₀ + s v))` of geodesics leaving a surface. -/
noncomputable def surfData (φ N : Fs → E) (y₀ v : Fs) (s : ℝ) : E × E :=
  (φ (y₀ + s • v), N (y₀ + s • v))

/-- The family of space-time geodesics leaving the surface in direction `v`. -/
noncomputable def surfFam (e : OpenPartialHomeomorph X E) (φ N : Fs → E) (y₀ v : Fs) :
    ℝ × ℝ → X := fun q =>
  S.geodAt (dataP e (surfData φ N y₀ v) q.1) (dataV e (surfData φ N y₀ v) q.1) q.2

/-- The geodesic from `φ(y₀)` with initial velocity `N(y₀)` (read in the chart `e`). -/
noncomputable def surfGeod (e : OpenPartialHomeomorph X E) (φ N : Fs → E) (y₀ : Fs) : ℝ → X :=
  S.geodAt (e.symm (φ y₀)) (trD e (chartAt E (e.symm (φ y₀))) (e.symm (φ y₀)) (N y₀))

/-- Its maximal parameter interval. -/
noncomputable def surfDom (e : OpenPartialHomeomorph X E) (φ N : Fs → E) (y₀ : Fs) : Set ℝ :=
  S.geodDom (e.symm (φ y₀)) (trD e (chartAt E (e.symm (φ y₀))) (e.symm (φ y₀)) (N y₀))

variable {φ N : Fs → E} {V : Set Fs}

theorem dataP_surf (y₀ v : Fs) : dataP e (surfData φ N y₀ v) 0 = e.symm (φ y₀) := by
  simp [dataP, surfData]

theorem dataV_surf (y₀ v : Fs) :
    dataV e (surfData φ N y₀ v) 0 = trD e (chartAt E (e.symm (φ y₀))) (e.symm (φ y₀)) (N y₀) := by
  simp [dataV, dataP_surf, surfData]

theorem surfGeod_isGeodesic (y₀ : Fs) :
    S.IsSpacetimeGeodesic (S.surfGeod e φ N y₀) (S.surfDom e φ N y₀) :=
  S.geodAt_isGeodesic _ _

include he in
theorem surfGeod_zero {y₀ : Fs} (ht : φ y₀ ∈ e.target) :
    (0 : ℝ) ∈ S.surfDom e φ N y₀ ∧ S.surfGeod e φ N y₀ 0 ∈ e.source ∧
      e (S.surfGeod e φ N y₀ 0) = φ y₀ ∧
      rep e (S.surfGeod e φ N y₀) (vel (S.surfGeod e φ N y₀)) 0 = N y₀ := by
  have h := S.data_spec he (z := surfData φ N y₀ 0) (s := 0) (by simpa [surfData] using ht)
  simp only [dataP_surf, dataV_surf] at h
  obtain ⟨h0, hsrc, hpos, hvel⟩ := h
  refine ⟨h0, hsrc, by simpa [surfData, surfGeod] using hpos, ?_⟩
  rw [← deriv_chart ((S.surfGeod_isGeodesic y₀).curveDiffAt S h0) he hsrc]
  simpa [surfData, surfGeod] using hvel

/-- **Variation fields of the real surface family**: Jacobi along the whole maximal geodesic, with
`J(0) = Dφ v` and `D_tJ(0) = DN(v) + Γ(Dφ v, N)` in the chart `e`. -/
theorem surfJac_spec (hV : IsOpen V) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V)
    (hN : ContDiffOn ℝ (⊤ : ℕ∞) N V) (ht : ∀ y ∈ V, φ y ∈ e.target) {y₀ : Fs} (hy₀ : y₀ ∈ V)
    (v : Fs) :
    S.IsJacobiAlong (S.surfGeod e φ N y₀) (varField (S.surfFam e φ N y₀ v)) (S.surfDom e φ N y₀) ∧
      rep e (S.surfGeod e φ N y₀) (varField (S.surfFam e φ N y₀ v)) 0 = fderiv ℝ φ y₀ v ∧
      rep e (S.surfGeod e φ N y₀) (S.covDA (S.surfGeod e φ N y₀) (varField (S.surfFam e φ N y₀ v))) 0 =
        fderiv ℝ N y₀ v + (S.metric e he).Γ (φ y₀) (fderiv ℝ φ y₀ v) (N y₀) := by
  set U₀ : Set ℝ := {s | y₀ + s • v ∈ V}
  have hline : Continuous fun s : ℝ => y₀ + s • v := by fun_prop
  have hU₀ : IsOpen U₀ := hV.preimage hline
  have h0U : (0 : ℝ) ∈ U₀ := by simp [U₀, hy₀]
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) (surfData φ N y₀ v) U₀ := by
    have hl : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => y₀ + s • v) U₀ := by fun_prop
    exact (hφ.comp hl fun s hs => hs).prodMk (hN.comp hl fun s hs => hs)
  have hzt : ∀ s ∈ U₀, (surfData φ N y₀ v s).1 ∈ e.target := fun s hs => ht _ hs
  obtain ⟨hJ, h1, h2⟩ := S.geodFamily_jacobi he hU₀ h0U hz hzt
  simp only [dataP_surf, dataV_surf] at hJ h1 h2
  have hφy : ContDiffAt ℝ (⊤ : ℕ∞) φ y₀ := hφ.contDiffAt (hV.mem_nhds hy₀)
  have hNy : ContDiffAt ℝ (⊤ : ℕ∞) N y₀ := hN.contDiffAt (hV.mem_nhds hy₀)
  have hφd : HasDerivAt (fun s : ℝ => φ (y₀ + s • v)) (fderiv ℝ φ y₀ v) 0 := by
    have := (hφy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀) (by simp)
    simp only [id, one_smul] at this
    exact this
  have hNd : HasDerivAt (fun s : ℝ => N (y₀ + s • v)) (fderiv ℝ N y₀ v) 0 := by
    have := (hNy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀) (by simp)
    simp only [id, one_smul] at this
    exact this
  refine ⟨hJ, ?_, ?_⟩
  · exact h1.trans (by simpa [surfData] using hφd.deriv)
  · refine h2.trans ?_
    simp only [LorentzMetric.covD, surfData]
    rw [hNd.deriv, hφd.deriv]
    simp

end surf

section hypersurface

variable {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (Hs : (S.metric e he).HypersurfacePatch Fs)

/-- **Focal point of a spacelike hypersurface along its space-time normal geodesic** (the
Jacobi-boundary definition of `IsFocal`, without any chart condition on `[0,b]`). -/
def IsFocalAlong (y₀ : Fs) (b : ℝ) : Prop :=
  y₀ ∈ Hs.V ∧ 0 < b ∧ b ∈ S.surfDom e Hs.φ Hs.N y₀ ∧
    ∃ (Jf : ℝ → E) (w : Fs),
      S.IsJacobiAlong (S.surfGeod e Hs.φ Hs.N y₀) Jf (S.surfDom e Hs.φ Hs.N y₀) ∧
      rep e (S.surfGeod e Hs.φ Hs.N y₀) Jf 0 = fderiv ℝ Hs.φ y₀ w ∧
      rep e (S.surfGeod e Hs.φ Hs.N y₀) (S.covDA (S.surfGeod e Hs.φ Hs.N y₀) Jf) 0 =
        Hs.weingarten y₀ w ∧ Jf 0 ≠ 0 ∧ Jf b = 0

theorem HypersurfacePatch.mem_target {y : Fs} (hy : y ∈ Hs.V) : Hs.φ y ∈ e.target := by
  have := Hs.mem_U y hy; rwa [S.domain] at this

/-- **Variation realisation of hypersurface focal points**: `b` is focal iff the variation field of
the real normal geodesic family in some direction `w` with `Dφ w ≠ 0` vanishes at `b`. -/
theorem isFocalAlong_iff_variation (hφs : ContDiffOn ℝ (⊤ : ℕ∞) Hs.φ Hs.V)
    (hNs : ContDiffOn ℝ (⊤ : ℕ∞) Hs.N Hs.V) {y₀ : Fs} {b : ℝ} :
    S.IsFocalAlong he Hs y₀ b ↔ y₀ ∈ Hs.V ∧ 0 < b ∧ b ∈ S.surfDom e Hs.φ Hs.N y₀ ∧
      ∃ w : Fs, fderiv ℝ Hs.φ y₀ w ≠ 0 ∧ varField (E := E) (S.surfFam e Hs.φ Hs.N y₀ w) b = 0 := by
  have ht : ∀ y ∈ Hs.V, Hs.φ y ∈ e.target := fun y hy => HypersurfacePatch.mem_target S he Hs hy
  constructor
  · rintro ⟨hy₀, hb, hbD, Jf, w, hJ, h0, h1, hne, hJb⟩
    obtain ⟨h0D, hsrc, -, -⟩ := S.surfGeod_zero he (N := Hs.N) (ht y₀ hy₀)
    obtain ⟨hJ', h0', h1'⟩ := S.surfJac_spec he Hs.isOpen_V hφs hNs ht hy₀ w
    set γ := S.surfGeod e Hs.φ Hs.N y₀
    have hγ := S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀
    have hinj := trD_injective (chart_mem_atlas E (γ 0)) he (mem_chart_source E _) hsrc
    have heq := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJ hJ' h0D
      (hinj (h0.trans h0'.symm)) (hinj (h1.trans h1'.symm))
    refine ⟨hy₀, hb, hbD, w, fun hw => hne (hinj ?_), (heq hbD).symm.trans hJb⟩
    change rep e γ Jf 0 = trD _ e (γ 0) 0
    rw [h0, hw, map_zero]
  · rintro ⟨hy₀, hb, hbD, w, hw, hJb⟩
    obtain ⟨hJ', h0', h1'⟩ := S.surfJac_spec he Hs.isOpen_V hφs hNs ht hy₀ w
    refine ⟨hy₀, hb, hbD, _, w, hJ', h0', h1', fun h => hw ?_, hJb⟩
    rw [← h0']
    simp only [rep, h, map_zero]

/-- **Bridge from the chart-local definition**: a chart-local focal point `IsFocal` (normal
geodesic starting at `t₀ = 0`) is a focal point along the space-time normal geodesic. -/
theorem isFocalAlong_of_isFocal {γc : ℝ → E} {I : Set ℝ} {y₀ : Fs} {b : ℝ}
    (h : (S.metric e he).IsFocal Hs γc I 0 y₀ b) : S.IsFocalAlong he Hs y₀ b := by
  obtain ⟨hg, h0I, hbI, hb0, hy₀, hpos, hvel, Jf, w, hJf, hJ0, hDJ0, hne, hJb⟩ := h
  have htgt : ∀ t ∈ I, γc t ∈ e.target := fun t ht => by
    have := hg.mem_U t ht; rwa [S.domain] at this
  set σ : ℝ → X := fun t => e.symm (γc t)
  have hσs : ∀ t ∈ I, σ t ∈ e.source := fun t ht => e.map_target (htgt t ht)
  have hσe : EqOn γc (fun t => e (σ t)) I := fun t ht => by simp only [σ, e.right_inv (htgt t ht)]
  have hσ : S.IsSpacetimeGeodesic σ I :=
    ⟨hg.isOpen, hg.isPreconnected, hg.nonempty, fun t ht =>
      ⟨e, he, I, ht, subset_rfl, hσs, hg.congr hσe⟩⟩
  have hσ0 : σ 0 = e.symm (Hs.φ y₀) := by simp only [σ, hpos]
  set w₀ := trD e (chartAt E (e.symm (Hs.φ y₀))) (e.symm (Hs.φ y₀)) (Hs.N y₀)
  have hsrc0 : e.symm (Hs.φ y₀) ∈ e.source := by rw [← hσ0]; exact hσs 0 h0I
  have hev : (fun t => e (σ t)) =ᶠ[𝓝 0] γc :=
    Filter.mem_of_superset (hg.isOpen.mem_nhds h0I) fun t ht => (hσe ht).symm
  have hd := hσ.curveDiffAt S h0I
  have hrepv : rep e σ (vel σ) 0 = Hs.N y₀ := by
    rw [← deriv_chart hd he (hσs 0 h0I), hev.deriv_eq, hvel]
  have hvσ : vel (E := E) σ 0 = w₀ := by
    apply trD_injective (chart_mem_atlas E (σ 0)) he (mem_chart_source E _) (hσs 0 h0I)
    change rep e σ (vel σ) 0 = _
    rw [hrepv, hσ0, trD_inv he (chart_mem_atlas E _) hsrc0 (mem_chart_source E _)]
  obtain ⟨hsubD, heqD⟩ := (S.geodAt_spec (e.symm (Hs.φ y₀)) w₀).2.2.2.2 σ I hσ h0I hσ0 hvσ
  set γ := S.surfGeod e Hs.φ Hs.N y₀
  have hγ := S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀
  have hloc : ∀ t ∈ I, σ =ᶠ[𝓝 t] γ := fun t ht =>
    Filter.mem_of_superset (hg.isOpen.mem_nhds ht) fun s hs => heqD hs
  -- the chart Jacobi field as a field along the space-time curve
  set Jt : ℝ → E := fun t => trD e (chartAt E (σ t)) (σ t) (Jf t)
  have hrepJ : EqOn (rep e σ Jt) Jf I := fun t ht => by
    simp only [rep, Jt]
    exact trD_inv he (chart_mem_atlas E _) (hσs t ht) (mem_chart_source E _) _
  have hJf' : (S.metric e he).IsJacobiField (fun s => e (σ s)) Jf I := fun t ht => by
    have hev' : γc =ᶠ[𝓝 t] fun s => e (σ s) := Filter.mem_of_superset (hg.isOpen.mem_nhds ht) hσe
    have hc : (S.metric e he).covD γc Jf =ᶠ[𝓝 t] (S.metric e he).covD (fun s => e (σ s)) Jf :=
      hev'.eventuallyEq_nhds.mono fun s hs => LorentzMetric.covD_congr hs Filter.EventuallyEq.rfl
    obtain ⟨h1, h2, h3⟩ := hJf t ht
    refine ⟨h1, h2.congr_of_eventuallyEq hc.symm, ?_⟩
    have e0 : γc t = e (σ t) := hσe ht
    rw [← LorentzMetric.covD_congr hev' hc, ← hev'.deriv_eq]
    beta_reduce
    rw [← e0]
    exact h3
  have hJt : S.IsJacobiAlong σ Jt I := by
    rw [S.isJacobiAlong_iff_chart hσ hg.isOpen subset_rfl he hσs]
    exact hJf'.congr hg.isOpen fun t ht => (hrepJ ht).symm
  -- extension to the whole maximal normal geodesic
  obtain ⟨h0D, -, -, -⟩ := S.surfGeod_zero he (N := Hs.N) (HypersurfacePatch.mem_target S he Hs hy₀)
  have hσγ0 : σ 0 = S.surfGeod e Hs.φ Hs.N y₀ 0 := heqD h0I
  obtain ⟨Jh, hJh, hJh0, hJh1⟩ := S.exists_jacobiAlong hγ h0D (Jt 0) (S.covDA σ Jt 0)
  have hJtγ : S.IsJacobiAlong γ Jt I := fun t ht => JacobiAt.congr_curve S (hloc t ht) (hJt t ht)
  have hcov0 : S.covDA γ Jt 0 = S.covDA σ Jt 0 := (S.covDA_congr_curve (hloc 0 h0I)).symm
  have heqI : EqOn Jh Jt I := IsJacobiAlong.eqOn S hγ hg.isOpen hg.isPreconnected hsubD
    (fun t ht => hJh t (hsubD ht)) hJtγ h0I hJh0 (hJh1.trans hcov0.symm)
  have hrepJev : rep e σ Jt =ᶠ[𝓝 0] Jf := Filter.mem_of_superset (hg.isOpen.mem_nhds h0I) hrepJ
  refine ⟨hy₀, hb0, hsubD hbI, Jh, w, hJh, ?_, ?_, ?_, ?_⟩
  · simp only [rep]
    rw [hJh0, ← hσγ0]
    exact (hrepJ h0I).trans hJ0
  · simp only [rep]
    rw [hJh1, ← hσγ0]
    change rep e σ (S.covDA σ Jt) 0 = _
    rw [S.rep_covDA hd (hJt 0 h0I).1 he (hσs 0 h0I), LorentzMetric.covD_congr hev hrepJev]
    exact hDJ0
  · rw [hJh0]
    intro h
    apply hne
    rw [← hrepJ h0I]
    simp only [rep, h, map_zero]
  · rw [heqI hbI]
    simp only [Jt, hJb, map_zero]

end hypersurface

end LorentzSpacetime

end SingularityLab.Geometry
