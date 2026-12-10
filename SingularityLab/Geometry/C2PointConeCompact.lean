import SingularityLab.Geometry.C2ReconvergingRayExit
import SingularityLab.Geometry.C2HorismosCompactExits
import SingularityLab.Geometry.C2PointNullDirections
import SingularityLab.Geometry.C2FixedVertexFlow
import SingularityLab.Geometry.C2ClosedTrappedHP

/-!
Actual all-ray past-cone compactness and faithful
frozen Jacobi-expansion branch. Each ray first gives its own actual Chron exit;
a compact direction cover, not continuity of theta or chosen Jacobi frames,
produces the common cutoff. Literal cone-area equivalence is separate.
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

/-- Curvature-free intermediate theorem: all actual future-null rays from the
same vertex have proved Chron exits. Actual compact direction data, true finite
EFut coverage and actual flow continuity discharge every compact-exits input.
No SC or extra endpoint/coverage provider is required. -/
theorem c2_isCompact_pointEFut_of_chron_exits
    (hcomplete : S.C2IsCausallyComplete) {p : X}
    (hexit : ∀ k : E, S.C2ConeAt p k →
      (S.met p).g (chartAt E p p) k k = 0 →
      ∃ t : ℝ, 0 ≤ t ∧ S.C2Chron p (S.maxGeo p k 0 t)) :
    IsCompact (S.C2EFut {p}) := by
  classical
  have hfull : ∀ k ∈ S.c2PointUnitNull p, S.maxDom p k 0 = univ := by
    intro k hk
    obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
    have hc : S.C2ConeAt (S.maxGeo p k 0 0) (vel (E := E) (S.maxGeo p k 0) 0) := by
      rw [hp, hv]
      exact c2PointUnitNull_cone hk
    exact hcomplete _ _ hm (hm.1.future_causal_of_initial h0 hc.1 hc.2.1 hc.2.2)
  refine c2_isCompact_EFut_of_exits (S := S) (isCompact_singleton (x := p))
    (ι := Unit) (N := fun _ => S.c2PointUnitNull p)
    (fun _ => S.isCompact_c2PointUnitNull p)
    (fun _ k t => S.maxGeo p k 0 t) ?_ ?_ ?_ ?_ ?_
  · intro _ k hk t ht0
    have htD : t ∈ S.maxDom p k 0 := by rw [hfull k hk]; exact mem_univ _
    change ContinuousAt (fun q : E × ℝ => S.maxGeo p q.1 0 q.2) (k, t)
    exact (continuousAt_pointMaxGeo (S := S) (p := p) (k := k) htD).comp_of_eq
      (continuousAt_snd.prodMk continuousAt_fst) rfl
  · intro _ k hk s t hs hst
    obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
    have hc : S.C2ConeAt (S.maxGeo p k 0 0) (vel (E := E) (S.maxGeo p k 0) 0) := by
      rw [hp, hv]
      exact c2PointUnitNull_cone hk
    rcases hst.eq_or_lt with rfl | hst'
    · exact C2Caus.refl _
    · have hsub : Icc s t ⊆ S.maxDom p k 0 := by
        intro r hr
        rw [hfull k hk]
        exact mem_univ _
      have hcc := hm.1.ccPiece_of_initial h0 hc.1 hc.2.1 hc.2.2 hst' hsub
      exact Or.inr ⟨S.maxGeo p k 0, s, t,
        PWC2.piece _ hcc (fun _ _ => rfl), rfl, rfl, fun _ _ => mem_univ _⟩
  · intro _ k hk
    exact (S.maxGeo_spec p k 0).2.1
  · intro _ k hk
    obtain ⟨t, ht, hc⟩ := hexit k (c2PointUnitNull_cone hk) hk.2.1
    exact ⟨t, ht, p, mem_singleton p, hc⟩
  · intro y hy
    by_cases hyp : y = p
    · exact Or.inl hyp
    · obtain ⟨k, hk, t, ht, htD, hgeo⟩ := exists_c2_pointUnitNull_maxGeo_to_efut hy hyp
      exact Or.inr ⟨(), k, hk, t, ht.le, hgeo⟩

/-- Every ray in the frozen original past-cone quantifier is consumed. The
reversed actual EFut is the original actual EPast, whose compactness is proved. -/
theorem C2PastConeReconvergence.isCompact_c2EPast
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence) :
    IsCompact (S.C2EPast {p}) := by
  have hE : IsCompact ((revC2 S).C2EFut {p}) :=
    c2_isCompact_pointEFut_of_chron_exits (S := revC2 S) hcomplete.reverse_c2
      (fun k hk hn => by
        obtain ⟨t, ht, htD, hc⟩ := hrec.rev_chron_exit hdim hcomplete hRic hk hn
        exact ⟨t, ht.le, hc⟩)
  rwa [revC2_c2EFut] at hE

/-- The original vertex, not an open witness, gives the actual nonempty closed
achronal source. Chronology is the exact singleton achronality assumption. -/
theorem C2PastConeReconvergence.isPastTrapped
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence) :
    S.C2IsPastTrapped {p} := by
  refine ⟨singleton_nonempty p, ?_, isClosed_singleton,
    hrec.isCompact_c2EPast hdim hcomplete hRic⟩
  intro x hx y hy
  have hx' : x = p := hx
  have hy' : y = p := hy
  subst x
  subst y
  exact hchr p

/-- The frozen ALL-ray Jacobi-expansion cone branch with the original HP
chronology/Ricci/genericity assumptions. Completeness is only the reductio. -/
theorem C2PastConeReconvergence.hp_not_causallyComplete
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hconj := S.c2_allCausalGeodesicsConjugate_of_complete hcomplete hRic hgen
  exact (hrec.isPastTrapped hdim hchr hcomplete hRic).contradiction_of_HP hchr hconj

/-- Actual finite unattained upper OR lower endpoint on a genuine maximal
nonzero future-causal affine geodesic; no future-only endpoint is asserted. -/
theorem C2PastConeReconvergence.hp_finite_affine_endpoint
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end (hrec.hp_not_causallyComplete hdim hchr hRic hgen)

end LorentzSpacetimeC2
end SingularityLab.Geometry
