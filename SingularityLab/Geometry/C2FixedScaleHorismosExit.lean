import SingularityLab.Geometry.C2IntrinsicPostFocal
import SingularityLab.Geometry.C2UniformFixedScaleFocusing

/-!
Actual same-carrier fixed-scale focal exit.
The SAME globally scaled normal initial vector, SAME actual ray/domain and SAME embedded
carrier chart are used. A pointwise focal certificate is now consumed by the actual intrinsic
post-focal theorem. Generator coverage, compact horismos and the global HP core remain OPEN.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- One common actual affine bound: each globally scaled normal ray either has a finite
unachieved maximal-domain LUB by that bound, or EVERY actual-domain point beyond that bound
lies in the chronological future of this SAME carrier, hence outside its future horismos.
No completeness, global hyperbolicity or Cauchy projection hypothesis is used. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_exit_or_finite_end
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      (∃ T : ℝ, IsLUB (D.fixedScaleNormalDom q) T ∧
        (∀ t ∈ D.fixedScaleNormalDom q, t < T) ∧ T ≤ 2 / ε) ∨
      (∀ b ∈ D.fixedScaleNormalDom q, 2 / ε < b →
        D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier ∧
        D.fixedScaleNormalGeo q b ∉ S.C2EFut D.carrier) := by
  obtain ⟨ε, hε, hfocus⟩ := D.uniform_fixedScale_focal_or_finite_end hdim hRic
  refine ⟨ε, hε, fun q => ?_⟩
  let P := D.fixedScaleExpansionPoint hdim q
  obtain ⟨ell, J, hell, hval, hJ, hgeo, hdom, hbranch⟩ := hfocus q
  rcases hbranch with ⟨F, hFB⟩ | hfinite
  · right
    -- Recover the carrier chart from THIS fixed expansion point, not another chosen point.
    obtain ⟨-, ⟨CP⟩, ell₀, -, hval₀, hf₀, -⟩ := D.fixedScaleExpansionPoint_spec hdim q
    have hvalue : ell P.u₀ = ell₀ P.u₀ := hval.trans hval₀.symm
    have hf : S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) := by
      rw [hvalue]
      exact hf₀
    intro b hb hBb
    have hbnormal : b ∈ normalDom S P.σ ell P.u₀ := hdom.symm ▸ hb
    have hI : normalGeo S P.σ ell P.u₀ b ∈ S.C2IFut D.carrier :=
      F.mem_ifut_after_specified_b hell hf hbnormal (hFB.trans_lt hBb) CP
    have hIfixed : D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier := by
      rw [← hgeo]
      exact hI
    exact ⟨hIfixed, fun hE => hE.2 hIfixed⟩
  · exact Or.inl hfinite

/-- Actual future-horismos points on ANY constructed fixed-scale normal ray occur by one
common parameter bound. This is a NORMAL-RAY bound; it does not yet prove that every
horismos point lies on such a ray or that the horismos set is compact. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_horismos_parameter_bound
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b ∈ D.fixedScaleNormalDom q,
        D.fixedScaleNormalGeo q b ∈ S.C2EFut D.carrier → b ≤ 2 / ε := by
  obtain ⟨ε, hε, hbound⟩ := D.uniform_fixedScale_exit_or_finite_end hdim hRic
  refine ⟨ε, hε, fun q b hb hE => ?_⟩
  rcases hbound q with ⟨T, _, hstrict, hTB⟩ | hexit
  · exact (hstrict b hb).le.trans hTB
  · by_contra h
    exact (hexit b hb (lt_of_not_ge h)).2 hE

/-- The same normal-ray parameter bound holds for the ACTUAL topological frontier of the
causal future. Actual IFut openness and causal inclusion give the frontier exclusion. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_frontier_parameter_bound
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b ∈ D.fixedScaleNormalDom q,
        D.fixedScaleNormalGeo q b ∈ frontier (S.C2JFut D.carrier) → b ≤ 2 / ε := by
  obtain ⟨ε, hε, hbound⟩ := D.uniform_fixedScale_exit_or_finite_end hdim hRic
  refine ⟨ε, hε, fun q b hb hfront => ?_⟩
  rcases hbound q with ⟨T, _, hstrict, hTB⟩ | hexit
  · exact (hstrict b hb).le.trans hTB
  · by_contra h
    have hI := (hexit b hb (lt_of_not_ge h)).1
    have hJ := S.c2IFut_subset_c2JFut D.carrier hI
    have hInt : D.fixedScaleNormalGeo q b ∈ interior (S.C2JFut D.carrier) := by
      apply interior_mono (S.c2IFut_subset_c2JFut D.carrier)
      rwa [(S.isOpen_c2IFut D.carrier).interior_eq]
    exact ((mem_interior_iff_notMem_frontier hJ).mp hInt) hfront

/-- Under the explicit actual causal-completeness reductio, every real b beyond one common
bound is in its ray's actual maximal domain and outside the SAME carrier's future horismos.
Completeness is used through the actual maximal future-null geodesic theorem only. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_exit_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b : ℝ, 2 / ε < b →
        b ∈ D.fixedScaleNormalDom q ∧
        D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier ∧
        D.fixedScaleNormalGeo q b ∉ S.C2EFut D.carrier := by
  obtain ⟨ε, hε, hfocus⟩ := D.uniform_fixedScale_focal_of_complete hdim hRic hcomplete
  refine ⟨ε, hε, fun q b hBb => ?_⟩
  let P := D.fixedScaleExpansionPoint hdim q
  obtain ⟨ell, J, hell, hval, hJ, hgeo, hdom, F, hFB⟩ := hfocus q
  obtain ⟨-, ⟨CP⟩, ell₀, -, hval₀, hf₀, -⟩ := D.fixedScaleExpansionPoint_spec hdim q
  have hvalue : ell P.u₀ = ell₀ P.u₀ := hval.trans hval₀.symm
  have hf : S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) := by
    rw [hvalue]
    exact hf₀
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  have hDU : D.fixedScaleNormalDom q = univ :=
    hcomplete _ _ hmax.1 (fun t ht => (hmax.2 t ht).1)
  have hb : b ∈ D.fixedScaleNormalDom q := by rw [hDU]; exact mem_univ _
  have hbnormal : b ∈ normalDom S P.σ ell P.u₀ := hdom.symm ▸ hb
  have hI : normalGeo S P.σ ell P.u₀ b ∈ S.C2IFut D.carrier :=
    F.mem_ifut_after_specified_b hell hf hbnormal (hFB.trans_lt hBb) CP
  have hIfixed : D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier := by
    rw [← hgeo]
    exact hI
  exact ⟨hb, hIfixed, fun hE => hE.2 hIfixed⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
