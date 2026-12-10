import SingularityLab.Geometry.C2ConePlateauCompact
import SingularityLab.Geometry.C2ReversePlateauSurface
import SingularityLab.Geometry.C2WholeLineMixCompact
import SingularityLab.Geometry.C2FaithfulCompactHypersurface

/-! Typed actual initial geometry and transparent branch curvature budgets. The frozen scalar baseline implies the same initial data condition, which yields the actual maximal finite affine endpoint through the primary causal core. -/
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

/-- Actual same-spacetime geometric input, not an open or independent witness. -/
inductive C2TidalHPInitial (S : LorentzSpacetimeC2 E X) : Type _ where
  | futureSurface (D : C2EmbeddedFutureTrappedSurface S)
  | pastSurface (D : C2EmbeddedFutureTrappedSurface (revC2 S))
  | pastCone (p : X) (harea : S.C2PastConeAreaReconvergenceAllFrames p)
  | futureCone (p : X) (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
  | compactHypersurface (D : C2EmbeddedCompactSpacelikeHypersurface S)

variable {S : LorentzSpacetimeC2 E X}

/-- Only the finite boundary budget needed by THIS actual geometric alternative. -/
def C2TidalHPInitial.boundaryBudget (I : C2TidalHPInitial S) : Prop :=
  match I with
  | .futureSurface _ => S.C2FutureNullPlateauBudget
  | .pastSurface _ => (revC2 S).C2FutureNullPlateauBudget
  | .pastCone _ _ => (revC2 S).C2FutureNullPlateauBudget
  | .futureCone _ _ => S.C2FutureNullPlateauBudget
  | .compactHypersurface _ => True

/-- Whole-line curvature plus the branch's actual boundary curvature budget.
The cutoff/frequency are explicit and fixed before Jacobi solutions. -/
def C2TidalHPN (S : LorentzSpacetimeC2 E X) (I : C2TidalHPInitial S)
    (χ : ℝ→ℝ) (ω : ℝ) : Prop := WholeLineMix S χ ω ∧ I.boundaryBudget

/-- Every original p544 geometric witness constructs actual typed data on the SAME S. -/
theorem c2_tidalHPInitial_nonempty_of_areaInitial (hinit : S.C2HP1970AreaInitial) :
    Nonempty (C2TidalHPInitial S) := by
  rcases hinit with hsurface | hrest
  · obtain ⟨D⟩ := hsurface
    exact ⟨.futureSurface D⟩
  · rcases hrest with hcone | hhypersurface
    · obtain ⟨p, harea⟩ := hcone
      exact ⟨.pastCone p harea⟩
    · obtain ⟨D⟩ := hhypersurface
      exact ⟨.compactHypersurface D⟩

/-- Compact branch also literally consumes the original primary p538 core.
Its compactness and actual faithful inner carrier need NO null boundary budget. -/
theorem c2_compactHyp_notComplete_mix_primaryCore
    (D : C2EmbeddedCompactSpacelikeHypersurface S) (hconn : ConnectedSpace X)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) : ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  have hcj := allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen
  have hsc : S.C2StronglyCausal := c2_stronglyCausal_of_HP (c2_hpIsChronological_iff.mp hchr) hcj
  have htrap : S.C2HPIsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
    (c2_hpIsFutureTrapped_iff _).mpr
      (D.isFutureTrapped_inner (Fact.out : Module.finrank ℝ E=4) hsc)
  exact c2_hp1970_causalCore_primaryCurves (S:=S) hconn
    (Fact.out : Module.finrank ℝ E=4) hchr hcj
    (Or.inl ⟨D.carrier \ S.C2IFut D.carrier,htrap⟩)

/-- All original three branches and their separate surface/cone time duals.
Only chronology/connectedness/HP genericity belong to the global H hypotheses. -/
theorem c2_tidalHP_notComplete
    (I : C2TidalHPInitial S) (hconn : ConnectedSpace X)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hN : C2TidalHPN S I χ ω) : ¬ S.C2IsCausallyComplete := by
  obtain ⟨hmix,hbudget⟩ := hN
  cases I with
  | futureSurface D =>
      exact D.notCausallyComplete_of_mix_budget_primaryCurves hconn
        hχ hχ0 hχ1 hmix hbudget hchr hgen
  | pastSurface D =>
      exact c2_pastSurface_notComplete_of_mix_budget_primaryCurves D hconn
        hχ hχ0 hχ1 hmix hbudget hchr hgen
  | pastCone p harea =>
      exact harea.notComplete_mix_plateau hconn hchr hgen hχ hχ0 hχ1 hmix hbudget
  | futureCone p harea =>
      exact harea.notComplete_mix_plateau hconn hchr hgen hχ hχ0 hχ1 hmix hbudget
  | compactHypersurface D =>
      exact c2_compactHyp_notComplete_mix_primaryCore D hconn hchr hgen hχ hχ0 hχ1 hmix

/-- CONDITIONAL actual total theorem: maximal G/D and a finite UNATTAINED upper OR lower end.
No D=univ, focal point, global core, exit, incompleteness or endpoint occurs in its inputs. -/
theorem c2_tidalHP_finiteAffineEndpoint
    (I : C2TidalHPInitial S) (hconn : ConnectedSpace X)
    (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hN : C2TidalHPN S I χ ω) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  c2_exists_incomplete_end (c2_tidalHP_notComplete I hconn hchr hgen hχ hχ0 hχ1 hN)

/-- Existential packaging retains the SAME actual initial witness and its own budget. -/
theorem c2_tidalHP_existsInitial_finiteAffineEndpoint
    (hconn : ConnectedSpace X) (hchr : S.C2HPIsChronological) (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hN : ∃ I : C2TidalHPInitial S, C2TidalHPN S I χ ω) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) := by
  obtain ⟨I,hI⟩ := hN
  exact c2_tidalHP_finiteAffineEndpoint I hconn hchr hgen hχ hχ0 hχ1 hI

end LorentzSpacetimeC2

namespace LorentzSpacetime
open P07PlusSpec LorentzSpacetimeC2
variable (S : LorentzSpacetime E X)

/-- The SAME actual I is retained; NewFixed proves every branch's needed curvature budget. -/
theorem newFixed_toC2_tidalHPN (hnew : NewFixed S) (I : C2TidalHPInitial S.toC2)
    (χ : ℝ→ℝ) (ω : ℝ) : C2TidalHPN S.toC2 I χ ω := by
  refine ⟨newFixed_toC2_wholeLineMix S hnew χ ω,?_⟩
  obtain ⟨hfuture,hpast⟩ := S.newFixed_toC2_bothFutureNullPlateauBudgets hnew
  cases I with
  | futureSurface _ => exact hfuture
  | pastSurface _ => exact hpast
  | pastCone _ _ => exact hpast
  | futureCone _ _ => exact hfuture
  | compactHypersurface _ => trivial

theorem oldFixed_toC2_tidalHPN (hold : OldFixed S) (I : C2TidalHPInitial S.toC2)
    (χ : ℝ→ℝ) (ω : ℝ) : C2TidalHPN S.toC2 I χ ω :=
  S.newFixed_toC2_tidalHPN (p07Plus_old_to_new S hold) I χ ω

/-- A consumer of the PROPOSED N implication; this does not claim a strict reverse counterexample. -/
theorem newFixed_tidalHP_finiteAffineEndpoint_primaryCurves
    (hnew : NewFixed S) (I : C2TidalHPInitial S.toC2) (hconn : ConnectedSpace X)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym)
    (χ : ℝ→ℝ) (ω : ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.toC2.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  c2_tidalHP_finiteAffineEndpoint I hconn hchr hgen hχ hχ0 hχ1
    (S.newFixed_toC2_tidalHPN hnew I χ ω)

theorem oldFixed_tidalHP_finiteAffineEndpoint_primaryCurves
    (hold : OldFixed S) (I : C2TidalHPInitial S.toC2) (hconn : ConnectedSpace X)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym)
    (χ : ℝ→ℝ) (ω : ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.toC2.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  S.newFixed_tidalHP_finiteAffineEndpoint_primaryCurves (p07Plus_old_to_new S hold)
    I hconn hchr hgen χ ω hχ hχ0 hχ1

/-- Original p544 three-way area input, without requiring the caller to select a frame or an initial witness. -/
theorem newFixed_originalArea_tidalHP_finiteAffineEndpoint_primaryCurves
    (hnew : NewFixed S) (hinit : S.toC2.C2HP1970AreaInitial) (hconn : ConnectedSpace X)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym)
    (χ : ℝ→ℝ) (ω : ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.toC2.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) := by
  obtain ⟨I⟩ := c2_tidalHPInitial_nonempty_of_areaInitial hinit
  exact S.newFixed_tidalHP_finiteAffineEndpoint_primaryCurves hnew I hconn hchr hgen χ ω hχ hχ0 hχ1

end LorentzSpacetime
end SingularityLab.Geometry
