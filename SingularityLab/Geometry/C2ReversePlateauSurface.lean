import SingularityLab.Geometry.C2AffineNullFrame
import SingularityLab.Geometry.C2FutureNullPlateauBudget
import SingularityLab.Geometry.C2PlateauSurfaceCompact
import SingularityLab.Geometry.C2HP1970PrimaryCurves
import SingularityLab.Geometry.C2DisconnectionTimeReverse

/-! Actual time-reflected scalar budgets and past closed trapped surface finite affine endpoints on the same spacetime. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec MatrixODE G3WholeLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Actual quadratic Ricci along the same parameter-reflected curve; physical orientation is separate. -/
theorem c2_ricA_parameter_reflect (G : ℝ→X) :
    S.ricA (fun s => G (-s)) = fun s => (revC2 S).ricA G (-s) := by
  funext s
  change S.ricA (fun t => G (-t)) s = S.ricA G (-s)
  have h := S.ricA_comp_affine G (-1) 0 s
  simpa only [neg_one_mul, zero_add, add_zero, neg_one_sq, one_mul] using h

/-- ALL starts and BOTH half directions survive, using the actual future test curve G(-t). -/
theorem C2NullHalfLinePlateauAverage.reverse_c2 (h : S.C2NullHalfLinePlateauAverage) :
    (revC2 S).C2NullHalfLinePlateauAverage := by
  intro G hG hC hnull
  let Γ : ℝ→X := fun t => G (-t)
  have hgeo : S.IsSpacetimeGeodesic G univ := revC2_isSpacetimeGeodesic.mp hG
  have hΓ : S.IsSpacetimeGeodesic Γ univ := by
    have hh := hgeo.comp_affine' (show (-1:ℝ)≠0 by norm_num) 0
    simpa only [Γ,neg_one_mul,add_zero,preimage_univ] using hh
  have hCΓ : ∀ t, S.C2ConeAt (Γ t) (vel (E:=E) Γ t) := by
    intro t
    simpa only [Γ,revC2_revC2] using (revC2_cone_vel (S:=revC2 S) (hC (-t)))
  have hnΓ : ∀ t, S.gA Γ (vel Γ) (vel Γ) t=0 := by
    intro t
    simpa only [Γ,revC2_revC2] using (revC2_null_vel (S:=revC2 S) (hnull (-t)))
  have hhalf := h Γ hΓ hCΓ hnΓ
  have hρ : S.ricA Γ = fun t => (revC2 S).ricA G (-t) :=
    c2_ricA_parameter_reflect (S:=S) G
  rw [hρ] at hhalf
  exact (twoSidedHalfPlateauAverage_neg_iff ((revC2 S).ricA G)).mp hhalf

theorem c2_nullHalfLinePlateauAverage_reverse_iff :
    (revC2 S).C2NullHalfLinePlateauAverage ↔ S.C2NullHalfLinePlateauAverage := by
  constructor
  · intro h
    simpa only [revC2_revC2] using h.reverse_c2
  · exact fun h => h.reverse_c2

/-- Reverse-time budget is PROVED from the original all-starts two-half average, not an extra baseline field. -/
theorem c2_reverse_futureNullPlateauBudget_of_halfAverage (h : S.C2NullHalfLinePlateauAverage) :
    (revC2 S).C2FutureNullPlateauBudget :=
  (revC2 S).c2_futureNullPlateauBudget_of_halfAverage h.reverse_c2

/-- Geometric intermediate lemma: actual SC supplies local achronality of the SAME surface.
Final consumers below derive SC from original S Mix; they do not take it as an input. -/
theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_plateauBudget_complete_sc
    (D : C2EmbeddedFutureTrappedSurface S) (hbudget : S.C2FutureNullPlateauBudget)
    (hcomplete : S.C2IsCausallyComplete) (hsc : S.C2StronglyCausal) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  c2_isFutureTrapped_inner D.compact (D.isLocallyAchronal_of_stronglyCausal hsc)
    D.nonempty (D.isCompact_c2EFut_of_plateauBudget_complete hbudget hcomplete)

/-- Actual reversed embedded carrier becomes an original-S past-trapped inner set.
Only original S's all-conjugacy is used to derive SC; no Mix for revC2 S is requested. -/
theorem c2_pastSurface_isHPPastTrapped_inner_of_mix_budget_complete
    (D : C2EmbeddedFutureTrappedSurface (revC2 S))
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    (hcomplete : S.C2IsCausallyComplete) :
    S.C2HPIsPastTrapped (D.carrier \ (revC2 S).C2IFut D.carrier) := by
  have hcj := allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen
  have hsc : S.C2StronglyCausal := c2_stronglyCausal_of_HP (c2_hpIsChronological_iff.mp hchr) hcj
  have hinner : (revC2 S).C2IsFutureTrapped (D.carrier \ (revC2 S).C2IFut D.carrier) :=
    D.isFutureTrapped_inner_of_plateauBudget_complete_sc hbudget hcomplete.reverse_c2 hsc.reverse_c2
  exact (c2_hpIsPastTrapped_iff _).mpr hinner.of_reverse_c2

/-- The ORIGINAL primary p538 core is called in S, with the proved actual past-trapped source. -/
theorem c2_pastSurface_notComplete_of_mix_budget_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface (revC2 S)) (hconn : ConnectedSpace X)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  have hcj := allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen
  have htrap := c2_pastSurface_isHPPastTrapped_inner_of_mix_budget_complete D
    hχ hχ0 hχ1 hmix hbudget hchr hgen hcomplete
  exact c2_hp1970_causalCore_primaryCurves (S:=S) hconn
    (Fact.out : Module.finrank ℝ E=4) hchr hcj
    (Or.inr ⟨D.carrier \ (revC2 S).C2IFut D.carrier,htrap⟩)

/-- An actual maximal affine G on its ACTUAL D, with a finite UNATTAINED upper OR lower endpoint. -/
theorem c2_pastSurface_finiteAffineEndpoint_of_mix_budget_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface (revC2 S)) (hconn : ConnectedSpace X)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ→X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t∈I,S.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB I T ∧ ∀ t∈I,t<T) ∨ (IsGLB I T ∧ ∀ t∈I,T<t) :=
  c2_exists_incomplete_end
    (c2_pastSurface_notComplete_of_mix_budget_primaryCurves D hconn
      hχ hχ0 hχ1 hmix hbudget hchr hgen)

end LorentzSpacetimeC2

namespace LorentzSpacetime
open P07PlusSpec
variable (S : LorentzSpacetime E X)

/-- Same smooth S; no assumption NewFixed(rev S) is introduced. -/
theorem newFixed_toC2_reverseNullHalfAverage (hnew : NewFixed S) :
    (revC2 S.toC2).C2NullHalfLinePlateauAverage :=
  (S.newFixed_toC2_scalarAverageInputs hnew).2.reverse_c2

theorem newFixed_toC2_reverseFutureNullPlateauBudget (hnew : NewFixed S) :
    (revC2 S.toC2).C2FutureNullPlateauBudget :=
  LorentzSpacetimeC2.c2_reverse_futureNullPlateauBudget_of_halfAverage (S:=S.toC2)
    (S.newFixed_toC2_scalarAverageInputs hnew).2

theorem newFixed_toC2_bothFutureNullPlateauBudgets (hnew : NewFixed S) :
    S.toC2.C2FutureNullPlateauBudget ∧ (revC2 S.toC2).C2FutureNullPlateauBudget :=
  ⟨S.newFixed_toC2_futureNullPlateauBudget hnew,S.newFixed_toC2_reverseFutureNullPlateauBudget hnew⟩

theorem oldFixed_toC2_reverseFutureNullPlateauBudget (hold : OldFixed S) :
    (revC2 S.toC2).C2FutureNullPlateauBudget :=
  S.newFixed_toC2_reverseFutureNullPlateauBudget (p07Plus_old_to_new S hold)

end LorentzSpacetime

namespace LorentzSpacetimeC2
/-- The original smooth frozen NewFixed supplies the actual past-surface curvature inputs on SAME S.toC2. -/
theorem newFixed_pastSurface_finiteAffineEndpoint_primaryCurves
    (S : LorentzSpacetime E X) (D : C2EmbeddedFutureTrappedSurface (revC2 S.toC2))
    (hconn : ConnectedSpace X) (hnew : P07PlusSpec.NewFixed S) (χ : ℝ→ℝ) (ω : ℝ)
    (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ→X) (I : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t∈I,S.toC2.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB I T ∧ ∀ t∈I,t<T) ∨ (IsGLB I T ∧ ∀ t∈I,T<t) :=
  c2_pastSurface_finiteAffineEndpoint_of_mix_budget_primaryCurves D hconn hχ hχ0 hχ1
    (newFixed_toC2_wholeLineMix S hnew χ ω)
    (S.newFixed_toC2_reverseFutureNullPlateauBudget hnew) hchr hgen
end LorentzSpacetimeC2
end SingularityLab.Geometry
