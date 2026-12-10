import SingularityLab.Geometry.C2NormalDirectionCompactCover

/-!
# Continuous actual expansion in the constructed global affine scale

All chart readings glue by proved actual parameter and ambient covariance. Continuity is
obtained by descent from a finite compact chart cover of actual normal directions. Strict
negativity and compactness give a uniform quantitative negative margin. No continuous local
frame choice or differentiable arbitrary norm is assumed.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG32Spec Matrix ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Actual induced spacelikeness on any regular exact chart of this trapped carrier. -/
theorem C2RegularCarrierPatch.spacelike_of_trapped
    {D : C2EmbeddedFutureTrappedSurface S} (Q : C2RegularCarrierPatch (E := E) D.carrier)
    {u : Fin 2 → ℝ} (hu : u ∈ Metric.closedBall Q.u₀ Q.r)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    0 < (S.metric Q.e Q.atlas_mem).g (Q.e (Q.σ u))
      (fderiv ℝ (fun a => Q.e (Q.σ a)) u w) (fderiv ℝ (fun a => Q.e (Q.σ a)) u w) := by
  have hC := Q.carrierChart.recenter (Q.parameter_sub hu)
  have hxZ : Q.σ u ∈ D.carrier := by
    have h : Q.σ u ∈ D.carrier ∩ Q.carrierChart.ambientDomain := by
      rw [← Q.carrierChart.image_eq]
      exact ⟨u, Q.parameter_sub hu, rfl⟩
    exact h.1
  obtain ⟨P, hp, ⟨CP⟩⟩ := D.local_trapped (Q.σ u) hxZ
  let ep := chartAt E (P.σ P.u₀)
  have he : ep ∈ atlas E X := chart_mem_atlas E _
  have hxe : Q.σ u ∈ ep.source := by rw [← hp]; exact mem_chart_source E _
  obtain ⟨hQ, hDQ⟩ := c2_contDiffAt_chart_read_change hC.continuousAt_base
    Q.atlas_mem he (Q.source u hu) hxe (Q.regular u hu)
  have hinjQ : Function.Injective (fderiv ℝ (fun a => ep (Q.σ a)) u) := by
    rw [hDQ]
    exact (trD_injective Q.atlas_mem he (Q.source u hu) hxe).comp (Q.immersion u hu)
  have hP : ContDiffAt ℝ 2 (fun a => ep (P.σ a)) P.u₀ := P.plus_normal.2.1
  obtain ⟨v, hv⟩ := CP.tangent_range_subset hC ep hP hQ
    (surfTan_injective S P.plus_normal) hp w
  have hv0 : v ≠ 0 := by
    intro h
    have hz : fderiv ℝ (fun a => ep (Q.σ a)) u w = 0 := by simpa only [h, map_zero] using hv
    apply hw
    exact hinjQ (by simpa only [map_zero] using hz)
  have hpos := P.plus_normal.2.2.2.1 v hv0
  change 0 < (S.metric ep he).g (ep (P.σ P.u₀))
    (fderiv ℝ (fun a => ep (P.σ a)) P.u₀ v)
    (fderiv ℝ (fun a => ep (P.σ a)) P.u₀ v) at hpos
  rw [hp, ← hv] at hpos
  rw [hDQ] at hpos
  change 0 < (S.metric ep he).g (ep (Q.σ u))
    (trD Q.e ep (Q.σ u) (fderiv ℝ (fun a => Q.e (Q.σ a)) u w))
    (trD Q.e ep (Q.σ u) (fderiv ℝ (fun a => Q.e (Q.σ a)) u w)) at hpos
  rwa [← S.g_trD Q.atlas_mem he (Q.source u hu) hxe] at hpos

/-- A selected point from the already proved actual fixed-scale extension theorem. -/
noncomputable def C2EmbeddedFutureTrappedSurface.fixedScaleExpansionPoint
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) : C2SelectedFutureTrappedPoint S :=
  Classical.choose (D.fixedScale_normal_extension hdim q)

theorem C2EmbeddedFutureTrappedSurface.fixedScaleExpansionPoint_spec
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) :
    let P := D.fixedScaleExpansionPoint hdim q;
    P.σ P.u₀ = q.1.proj ∧ Nonempty (C2EmbeddedCarrierChart D.carrier P.σ P.u₀) ∧
      ∃ ell : (Fin 2 → ℝ) → E, IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) ∧ nullExpansion S P.σ ell P.u₀ P.frame < 0 :=
  Classical.choose_spec (D.fixedScale_normal_extension hdim q)

/-- Actual geometric expansion evaluated at the globally fixed normal scale. -/
noncomputable def C2EmbeddedFutureTrappedSurface.fixedScaleExpansion
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) : ℝ :=
  let P := D.fixedScaleExpansionPoint hdim q;
  (S.met (P.σ P.u₀)).surfaceExpansionRead (surfRead (E := E) P.σ P.u₀)
    c2StandardFrame P.u₀ ((D.fixedScaleNormalMap q).2 : E)

theorem C2EmbeddedFutureTrappedSurface.fixedScaleExpansion_neg
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) : D.fixedScaleExpansion hdim q < 0 := by
  obtain ⟨hp, hC, ell, hell, hval, hf, hneg⟩ := D.fixedScaleExpansionPoint_spec hdim q
  change (S.met _).surfaceExpansionRead _ c2StandardFrame _ _ < 0
  rw [← hval, surfaceExpansionRead_standard_eq_nullExpansion S hell
    (D.fixedScaleExpansionPoint hdim q).orthonormal]
  exact hneg

/-- Inclusion of an actual compact normal chart in the actual intrinsic normal space. -/
noncomputable def C2RegularCarrierPatch.normalInclusion
    {D : C2EmbeddedFutureTrappedSurface S} (Q : C2RegularCarrierPatch (E := E) D.carrier)
    (n : Q.normals S) : S.c2NormalDirectionSet D.carrier :=
  ⟨Q.normalMap S n, Q.range_normalMap_subset (Set.mem_range_self n)⟩

theorem C2RegularCarrierPatch.continuous_normalInclusion
    {D : C2EmbeddedFutureTrappedSurface S} (Q : C2RegularCarrierPatch (E := E) D.carrier) :
    Continuous (Q.normalInclusion (D := D)) :=
  (Q.continuous_normalMap S).subtype_mk _

/-- Each local expansion is the same actual global expansion, with the actual tangent-bundle
reading of the fixed normal vector; no chartwise renormalization remains. -/
theorem C2EmbeddedFutureTrappedSurface.fixedScaleExpansion_patch
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (Q : C2RegularCarrierPatch (E := E) D.carrier) (n : Q.normals S) :
    D.fixedScaleExpansion hdim (Q.normalInclusion (D := D) n) =
      (S.metric Q.e Q.atlas_mem).surfaceExpansionRead (fun a => Q.e (Q.σ a))
        c2StandardFrame n.1.1
        ((c2TangentVectorLocalTriv ⟨Q.e, Q.atlas_mem⟩)
          (D.fixedScaleNormalMap (Q.normalInclusion (D := D) n))).2 := by
  let q := Q.normalInclusion (D := D) n
  let P := D.fixedScaleExpansionPoint hdim q
  obtain ⟨hp, ⟨CP⟩, ell, hell, hval, hf, hneg⟩ := D.fixedScaleExpansionPoint_spec hdim q
  have hu : n.1.1 ∈ Metric.closedBall Q.u₀ Q.r := n.2.1.1
  have hpoint : P.σ P.u₀ = Q.σ n.1.1 := hp
  have hnormal : ∀ w, (S.met (P.σ P.u₀)).g
      (chartAt E (P.σ P.u₀) (P.σ P.u₀)) ((D.fixedScaleNormalMap q).2 : E)
      (fderiv ℝ (surfRead (E := E) P.σ P.u₀) P.u₀ w) = 0 := by
    rw [← hval]
    exact hell.2.2.2.2.1.self_of_nhds.2
  have hread : ((c2TangentVectorLocalTriv ⟨Q.e, Q.atlas_mem⟩)
      (D.fixedScaleNormalMap q)).2 =
      trD (chartAt E (P.σ P.u₀)) Q.e (P.σ P.u₀) ((D.fixedScaleNormalMap q).2 : E) := by
    change trD (chartAt E q.1.proj) Q.e q.1.proj ((D.fixedScaleNormalMap q).2 : E) = _
    rw [hp]
  rw [hread]
  exact (S.surfaceExpansionRead_transport_same_carrier CP
    (Q.carrierChart.recenter (Q.parameter_sub hu)) (chart_mem_atlas E _) Q.atlas_mem
    (mem_chart_source E _) (by rw [hpoint]; exact Q.source _ hu)
    hell.2.1 (Q.regular _ hu) (surfTan_injective S hell) (Q.immersion _ hu)
    hpoint _ hnormal).symm

/-- Actual expansion is continuous on every compact regular normal patch. -/
theorem C2EmbeddedFutureTrappedSurface.continuous_fixedScaleExpansion_patch
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (Q : C2RegularCarrierPatch (E := E) D.carrier) :
    Continuous (fun n : Q.normals S => D.fixedScaleExpansion hdim (Q.normalInclusion (D := D) n)) := by
  apply continuous_iff_continuousAt.mpr
  intro n
  have hu : n.1.1 ∈ Metric.closedBall Q.u₀ Q.r := n.2.1.1
  have harg : ContinuousAt (fun m : Q.normals S => m.1.1) n :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hvec := D.continuous_fixedScaleNormalMap.comp (Q.continuous_normalInclusion (D := D))
  have hlocal := ((c2TangentVectorLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.continuousAt
    (show D.fixedScaleNormalMap (Q.normalInclusion (D := D) n) ∈
      (c2TangentVectorLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).source from Q.source _ hu)).comp_of_eq
        hvec.continuousAt rfl
  have hnormal := continuous_snd.continuousAt.comp_of_eq hlocal rfl
  have hx : Q.e (Q.σ n.1.1) ∈ (S.metric Q.e Q.atlas_mem).U := by
    rw [S.domain]
    exact Q.e.map_source (Q.source _ hu)
  have hdet := (S.metric Q.e Q.atlas_mem).surfaceGramRead_standard_nondegenerate_of_positive
    (fun a => Q.e (Q.σ a)) n.1.1 (fun w hw => Q.spacelike_of_trapped (D := D) hu hw)
  have hc := ((S.metric Q.e Q.atlas_mem).continuousAt_surfaceExpansionRead
    c2StandardFrame (Q.regular _ hu) hx hdet
    ((c2TangentVectorLocalTriv ⟨Q.e, Q.atlas_mem⟩) (D.fixedScaleNormalMap (Q.normalInclusion (D := D) n))).2).comp_of_eq
      (harg.prodMk hnormal) rfl
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun m => D.fixedScaleExpansion_patch hdim Q m

/-- Actual global C⁰ expansion. A finite compact family of actual normal charts is a
quotient cover of the Hausdorff intrinsic normal-direction space. -/
theorem C2EmbeddedFutureTrappedSurface.continuous_fixedScaleExpansion
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4) :
    Continuous (D.fixedScaleExpansion hdim) := by
  classical
  obtain ⟨F, Q, hcover⟩ := D.exists_finite_regular_normal_cover
  have : ∀ i : F, CompactSpace ((Q i).normals S) :=
    fun i => isCompact_iff_compactSpace.mp ((Q i).isCompact_normals S)
  let f : (Σ i : F, (Q i).normals S) → S.c2NormalDirectionSet D.carrier :=
    fun n => (Q n.1).normalInclusion (D := D) n.2
  have hc : Continuous f := continuous_sigma fun i => (Q i).continuous_normalInclusion (D := D)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨i, hi, n, hn⟩ := hcover q.1 q.2
    refine ⟨⟨⟨i, hi⟩, n⟩, ?_⟩
    exact Subtype.ext hn
  apply (IsQuotientMap.of_surjective_continuous hs hc).continuous_iff.mpr
  exact continuous_sigma fun i => D.continuous_fixedScaleExpansion_patch hdim (Q i)

/-- Strictly negative actual expansion on the proved compact nonempty normal-direction total
space has a single positive quantitative margin in the fixed global affine scale. -/
theorem C2EmbeddedFutureTrappedSurface.exists_uniform_fixedScaleExpansion_margin
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      D.fixedScaleExpansion hdim q ≤ -ε := by
  have : CompactSpace (S.c2NormalDirectionSet D.carrier) :=
    isCompact_iff_compactSpace.mp D.isCompact_normalDirections
  obtain ⟨q, hq⟩ := D.normalDirections_nonempty
  have hnonempty : (Set.univ : Set (S.c2NormalDirectionSet D.carrier)).Nonempty :=
    ⟨⟨q, hq⟩, Set.mem_univ _⟩
  obtain ⟨qmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn hnonempty
    (D.continuous_fixedScaleExpansion hdim).continuousOn
  refine ⟨-(D.fixedScaleExpansion hdim qmax), neg_pos.mpr (D.fixedScaleExpansion_neg hdim qmax), ?_⟩
  intro q
  simpa only [neg_neg, Set.mem_ofPred_eq] using hmax (Set.mem_univ q)

end LorentzSpacetimeC2
end SingularityLab.Geometry
