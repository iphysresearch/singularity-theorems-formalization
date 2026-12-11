import SingularityLab.Geometry.C2HP1970GeometricInitial

/-!
Time-dual geometric branches in the ORIGINAL physical spacetime S.
Past trapped surfaces are actual future trapped surfaces for revC2 S with the
same metric and embedded carrier. Future cones use actual maxGeo p v 0,
not a chosen reversed maximal curve. Original S genericity supplies S's core;
no unproved genericity reversal, GH, or noncompact Cauchy assumption is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Same carrier and actual time-reflected endpoint relations. -/
theorem C2IsFutureTrapped.of_reverse_c2 {Z : Set X}
    (hZ : (revC2 S).C2IsFutureTrapped Z) : S.C2IsPastTrapped Z := by
  refine ⟨hZ.1, ?_, hZ.2.2.1, ?_⟩
  · intro x hx y hy hxy
    exact hZ.2.1 hy hx (revC2_chron.mpr hxy)
  · rw [← revC2_c2EFut]
    exact hZ.2.2.2

/-- The past trapped surface uses the actual reversed time field only.
Its nonempty faithful inner carrier is proved under the explicit completeness
reductio; genericity is used on original S rather than assumed for revC2 S. -/
theorem c2_pastTrappedSurface_hp_not_causallyComplete
    (D : C2EmbeddedFutureTrappedSurface (revC2 S))
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomplete hRic hgen
  have hsc := c2_stronglyCausal_of_HP hchr hconj
  have hinner := D.isFutureTrapped_inner_of_complete hdim hRic.reverse_c2
    hcomplete.reverse_c2 hsc.reverse_c2
  exact hinner.of_reverse_c2.contradiction_of_HP hchr hconj

/-- Finite unattained upper OR lower end on original S's genuine maximal
future-causal affine geodesic. The real maximal domain is retained. -/
theorem c2_pastTrappedSurface_hp_finite_affine_endpoint
    (D : C2EmbeddedFutureTrappedSurface (revC2 S))
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end (c2_pastTrappedSurface_hp_not_causallyComplete
    D hdim hchr hRic hgen)

variable (S)
/-- Every original future null direction and every legal initial screen frame.
The actual angular geodesic family is based at p with initial v. -/
def C2FutureConeAreaReconvergenceAllFrames (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∀ (l : E) (f : Fin 2 → E), S.C2PointConeFrame p v l f →
      S.C2PointConeAreaReconvergingWith p v l f
variable {S}

/-- Actual area, actual angular Jacobi variation, and actual focusing give a
Chron exit on each original future ray. No uniform angular expansion is assumed. -/
theorem C2FutureConeAreaReconvergenceAllFrames.chron_exit
    {p : X} (hrec : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence)
    {v : E} (hv : S.C2ConeAt p v) (hn : (S.met p).g (chartAt E p p) v v = 0) :
    ∃ t : ℝ, 0 < t ∧ t ∈ S.maxDom p v 0 ∧ S.C2Chron p (S.maxGeo p v 0 t) := by
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have harea : S.C2PointConeAreaReconvergingDir p v :=
    (c2PointConeAreaReconvergingDir_iff_forall (S := S) hn hv.1).mpr (hrec v hv hn)
  obtain ⟨t₁, θ₁, hR⟩ :=
    (c2PointConeAreaReconvergingDir_iff_reconvergingAt (S := S) hv.1 hn).mp harea
  obtain ⟨h0, hp, hvel, hm, _⟩ := S.maxGeo_spec p v 0
  have hc : S.C2ConeAt (S.maxGeo p v 0 0) (vel (E := E) (S.maxGeo p v 0) 0) := by
    rw [hp, hvel]
    exact hv
  obtain ⟨t, ht, htD, hchron⟩ := c2_chron_exit_of_reconverging hdim hcomplete hRic hm h0 hc hR
  exact ⟨t, ht, htD, by simpa only [hp] using hchron⟩

/-- Actual compact horismos of the same vertex, using proved compact null
initial directions and real finite generator coverage. -/
theorem C2FutureConeAreaReconvergenceAllFrames.isCompact_c2EFut
    {p : X} (hrec : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence) :
    IsCompact (S.C2EFut {p}) :=
  c2_isCompact_pointEFut_of_chron_exits hcomplete (fun _ hv hn => by
    obtain ⟨t, ht, _, hc⟩ := hrec.chron_exit hdim hcomplete hRic hv hn
    exact ⟨t, ht.le, hc⟩)

/-- Time-dual cone branch, with completeness discharged using original S's
causal core and the actual nonempty future-trapped singleton. -/
theorem C2FutureConeAreaReconvergenceAllFrames.hp_not_causallyComplete
    {p : X} (hrec : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomplete hRic hgen
  have htrap : S.C2IsFutureTrapped {p} := by
    refine ⟨singleton_nonempty p, ?_, isClosed_singleton,
      hrec.isCompact_c2EFut hdim hcomplete hRic⟩
    intro x hx y hy
    have hx' : x = p := hx
    have hy' : y = p := hy
    subst x
    subst y
    exact hchr p
  exact htrap.contradiction_of_HP hchr hconj

/-- Future-cone finite endpoint theorem in original S, with actual all-ray and
all-frame geometric premises and no future-only endpoint assertion. -/
theorem C2FutureConeAreaReconvergenceAllFrames.hp_finite_affine_endpoint
    {p : X} (hrec : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end (hrec.hp_not_causallyComplete hdim hchr hRic hgen)

end LorentzSpacetimeC2
end SingularityLab.Geometry
