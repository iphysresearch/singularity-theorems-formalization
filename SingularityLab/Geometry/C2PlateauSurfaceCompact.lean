import SingularityLab.Geometry.C2NormalPlateauFocal
import SingularityLab.Geometry.C2FutureNullPlateauBudget
import SingularityLab.Geometry.C2UnboundedPostFocal
import SingularityLab.Geometry.C2HorismosCompactExits
import SingularityLab.Geometry.C2CompactHorismos
import SingularityLab.Geometry.C2WholeLineMixCompact
import SingularityLab.Geometry.C2HP1970CausalCoreProof

/-! Actual closed future trapped surface: finite curvature budgets imply pointwise exits, compact horismos by actual flow and finite subcover, and the original primary p538 core yields an actual maximal finite affine endpoint. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology SG32Spec SG34Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- EACH actual fixed-scale normal obtains an actual IFut exit from the finite native
curvature budget. The true maximal domain is proved univ ONLY inside the completeness
reductio. Actual J is constructed by IVP with the SAME surface/normal II data. -/
theorem C2EmbeddedFutureTrappedSurface.pointwise_fixedScale_ifut_exit_of_plateauBudget_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hbudget : S.C2FutureNullPlateauBudget)
    (hcomplete : S.C2IsCausallyComplete) (q : S.c2NormalDirectionSet D.carrier) :
    ∃ b : ℝ, 0 < b ∧ b ∈ D.fixedScaleNormalDom q ∧
      D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier := by
  have hdim : Module.finrank ℝ E = 4 := Fact.out
  obtain ⟨P, hp, ⟨CP⟩, ell, hell, hval, hfut, hneg⟩ :=
    D.fixedScale_normal_extension hdim q
  have hgeo : normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q := by
    simp only [normalGeo, fixedScaleNormalGeo, hp, hval]
  have hdom : normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q := by
    simp only [normalDom, fixedScaleNormalDom, hp, hval]
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  have hDU : D.fixedScaleNormalDom q = univ :=
    hcomplete _ _ hmax.1 (fun t ht => (hmax.2 t ht).1)
  have hIU : normalDom S P.σ ell P.u₀ = univ := hdom.trans hDU
  have hG : S.IsSpacetimeGeodesic (normalGeo S P.σ ell P.u₀) univ := by
    rw [← hIU]
    exact (normalGeo_spec S (σ := P.σ) (ℓ := ell) (u₀ := P.u₀)).2.2.2.1
  have hC : ∀ t, S.C2ConeAt (normalGeo S P.σ ell P.u₀ t)
      (vel (E := E) (normalGeo S P.σ ell P.u₀) t) := by
    intro t
    rw [hgeo]
    exact (hmax.2 t (by rw [hDU]; exact mem_univ _)).1
  have hnull : ∀ t, S.gA (normalGeo S P.σ ell P.u₀)
      (vel (normalGeo S P.σ ell P.u₀)) (vel (normalGeo S P.σ ell P.u₀)) t = 0 := by
    intro t
    rw [hgeo]
    exact (hmax.2 t (by rw [hDU]; exact mem_univ _)).2
  have hbud := hbudget (normalGeo S P.σ ell P.u₀) hG hC hnull
    0 (nullExpansion S P.σ ell P.u₀ P.frame) hneg
  have hfuture : Ici (0 : ℝ) ⊆ normalDom S P.σ ell P.u₀ := by
    rw [hIU]
    exact subset_univ _
  obtain ⟨J, hJ, R, hR, t₁, ht₁, ht₁D, c, hc, β, hfoc⟩ :=
    normal_focal_of_plateauBudget S hdim hell P.orthonormal hfuture hbud
  change focalComb J c t₁ = β • vel (normalGeo S P.σ ell P.u₀) t₁ at hfoc
  have hbD : t₁ + 1 ∈ normalDom S P.σ ell P.u₀ := by
    rw [hIU]
    exact mem_univ _
  have hI : normalGeo S P.σ ell P.u₀ (t₁ + 1) ∈ S.C2IFut D.carrier :=
    c2_surfaceFocal_mem_ifut_after_b (by omega : Module.finrank ℝ E = 2+1+1)
      hell P.orthonormal hJ hfut hc ht₁D ht₁.1 hfoc hbD (by linarith) CP
  refine ⟨t₁ + 1, by linarith [ht₁.1], hdom ▸ hbD, ?_⟩
  rw [← hgeo]
  exact hI

/-- Actual compact EFut from pointwise exits, true jointly continuous maximal flow,
compact constructed normalized initial data and proved ALL horismos normal-ray coverage.
The existing finite-subcover theorem constructs a common finite envelope internally;
no uniform R, common focal time or continuous choice of J is a premise. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_plateauBudget_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hbudget : S.C2FutureNullPlateauBudget)
    (hcomplete : S.C2IsCausallyComplete) : IsCompact (S.C2EFut D.carrier) := by
  classical
  have hdim : Module.finrank ℝ E = 4 := Fact.out
  have hfull : ∀ q : S.c2NormalDirectionSet D.carrier, D.fixedScaleNormalDom q = univ := by
    intro q
    have hm := D.fixedScaleNormalGeo_maximal_future_null hdim q
    exact hcomplete _ _ hm.1 (fun t ht => (hm.2 t ht).1)
  refine c2_isCompact_EFut_of_exits (S := S) D.compact
    (ι := Unit) (P := C2TangentVectorTotalSpace (E := E) (X := X))
    (N := fun _ => range D.fixedScaleNormalMap)
    (fun _ => D.isCompact_fixedScaleNormalData)
    (fun _ z t => S.tangentMaxGeo z t) ?_ ?_ ?_ ?_ ?_
  · intro _ z hz t ht0
    obtain ⟨q, rfl⟩ := hz
    have htD : t ∈ S.maxDom (D.fixedScaleNormalMap q).proj
        ((D.fixedScaleNormalMap q).2 : E) 0 := by
      change t ∈ D.fixedScaleNormalDom q
      rw [hfull q]
      exact mem_univ _
    change ContinuousAt
      (fun w : C2TangentVectorTotalSpace (E := E) (X := X) × ℝ =>
        S.tangentMaxGeo w.1 w.2) (D.fixedScaleNormalMap q, t)
    exact (S.continuousAt_tangentMaxGeo htD).comp_of_eq
      (continuousAt_snd.prodMk continuousAt_fst) rfl
  · intro _ z hz s t hs hst
    obtain ⟨q, rfl⟩ := hz
    change S.C2Caus (D.fixedScaleNormalGeo q s) (D.fixedScaleNormalGeo q t)
    have hm := D.fixedScaleNormalGeo_maximal_future_null hdim q
    obtain ⟨h0, hp, hv, _, _⟩ :=
      S.maxGeo_spec q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0
    have hc : S.C2ConeAt (D.fixedScaleNormalGeo q 0)
        (vel (E := E) (D.fixedScaleNormalGeo q) 0) := (hm.2 0 h0).1
    rcases hst.eq_or_lt with rfl | hst'
    · exact C2Caus.refl _
    · have hsub : Icc s t ⊆ D.fixedScaleNormalDom q := by
        intro r hr
        rw [hfull q]
        exact mem_univ _
      have hcc := hm.1.1.ccPiece_of_initial h0 hc.1 hc.2.1 hc.2.2 hst' hsub
      exact Or.inr ⟨D.fixedScaleNormalGeo q, s, t,
        PWC2.piece _ hcc (fun _ _ => rfl), rfl, rfl, fun _ _ => mem_univ _⟩
  · intro _ z hz
    obtain ⟨q, rfl⟩ := hz
    change S.maxGeo q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0 0 ∈ D.carrier
    rw [(S.maxGeo_spec q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0).2.1]
    exact q.2.1
  · intro _ z hz
    obtain ⟨q, rfl⟩ := hz
    obtain ⟨b, hb, hbD, hI⟩ :=
      D.pointwise_fixedScale_ifut_exit_of_plateauBudget_complete hbudget hcomplete q
    exact ⟨b, hb.le, hI⟩
  · intro y hy
    by_cases hyA : y ∈ D.carrier
    · exact Or.inl hyA
    · obtain ⟨q, t, ht0, htD, hgeo⟩ := D.exists_fixedScaleNormalGeo_to_efut hy hyA
      exact Or.inr ⟨(), D.fixedScaleNormalMap q, ⟨q, rfl⟩, t, ht0.le, hgeo⟩

/-- The SAME compact carrier yields an actual nonempty closed achronal future-trapped
inner source. Strong causality is DERIVED from whole-line curvature tests under completeness,
not passed as a new hypothesis or inferred from compact EFut alone. -/
theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_mix_budget_complete
    (D : C2EmbeddedFutureTrappedSurface S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : G3WholeLine.WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget)
    (hchr : S.C2IsChronological) (hgen : S.C2HPCausalGenericAntisym)
    (hcomplete : S.C2IsCausallyComplete) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) := by
  have hconj := G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix
    S hχ hχ0 hχ1 hmix hcomplete hgen
  have hsc : S.C2StronglyCausal := c2_stronglyCausal_of_HP hchr hconj
  exact c2_isFutureTrapped_inner D.compact (D.isLocallyAchronal_of_stronglyCausal hsc)
    D.nonempty (D.isCompact_c2EFut_of_plateauBudget_complete hbudget hcomplete)

/-- The same actual inner source satisfies the original primary curve-class trapped-set
predicate via the already proved endpoint dictionaries, with primary smooth chronology. -/
theorem C2EmbeddedFutureTrappedSurface.isHPFutureTrapped_inner_of_mix_budget_complete
    (D : C2EmbeddedFutureTrappedSurface S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : G3WholeLine.WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    (hcomplete : S.C2IsCausallyComplete) :
    S.C2HPIsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  (c2_hpIsFutureTrapped_iff _).mpr
    (D.isFutureTrapped_inner_of_mix_budget_complete hχ hχ0 hχ1 hmix hbudget
      (c2_hpIsChronological_iff.mp hchr) hgen hcomplete)

/-- The public original PRIMARY p538 core is LITERALLY consumed. Connectedness is
exactly the original global HP hypothesis, not a supplied core/exit/endpoint provider. -/
theorem C2EmbeddedFutureTrappedSurface.notCausallyComplete_of_mix_budget_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface S) (hconn : ConnectedSpace X)
    {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : G3WholeLine.WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  have hconj := G3WholeLine.allCausalGeodesicsConjugate_of_complete_mix
    S hχ hχ0 hχ1 hmix hcomplete hgen
  have htrap := D.isHPFutureTrapped_inner_of_mix_budget_complete
    hχ hχ0 hχ1 hmix hbudget hchr hgen hcomplete
  exact c2_hp1970_causalCore_primaryCurves (S := S) hconn
    (Fact.out : Module.finrank ℝ E = 4) hchr hconj
    (Or.inl ⟨D.carrier \ S.C2IFut D.carrier, htrap⟩)

/-- A genuine actual maximal G/D and finite UNATTAINED upper OR lower affine end.
All geometric/global conclusions are derived, not fields of the finite curvature budget. -/
theorem C2EmbeddedFutureTrappedSurface.finiteAffineEndpoint_of_mix_budget_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface S) (hconn : ConnectedSpace X)
    {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : G3WholeLine.WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  c2_exists_incomplete_end
    (D.notCausallyComplete_of_mix_budget_primaryCurves hconn hχ hχ0 hχ1 hmix hbudget hchr hgen)

/-- SAME smooth spacetime's frozen average baseline supplies BOTH actual C² curvature
inputs and is consumed by the new actual surface/p538/endpoint path. χ/ω are explicit,
chosen before Jacobi; no hidden unused implicit frequency argument is required. -/
theorem newFixed_futureSurface_finiteAffineEndpoint_primaryCurves
    (S : LorentzSpacetime E X)
    (D : C2EmbeddedFutureTrappedSurface S.toC2) (hconn : ConnectedSpace X)
    (hnew : P07PlusSpec.NewFixed S) (χ : ℝ → ℝ) (ω : ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.toC2.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  D.finiteAffineEndpoint_of_mix_budget_primaryCurves hconn hχ hχ0 hχ1
    (G3WholeLine.newFixed_toC2_wholeLineMix S hnew χ ω)
    (S.newFixed_toC2_futureNullPlateauBudget hnew) hchr hgen

end LorentzSpacetimeC2
end SingularityLab.Geometry
