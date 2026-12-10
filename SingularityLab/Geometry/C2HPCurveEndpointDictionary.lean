import SingularityLab.Geometry.C2FiniteSmoothTimelike
import SingularityLab.Geometry.C2PWCausalTimelikeApprox
import SingularityLab.Geometry.C2HPFiniteCausalEndpoint

/-!
Actual primary-HP p533 curve endpoint dictionary.
All original PW causal curves satisfy the primary smooth neighborhood/image
criterion after the REAL finite smoothing theorem is applied. The converse
endpoint connector is already constructed by actual closed local comparison.
No curve-class equivalence or smoothing bridge is an assumed field.

The genuine continuous HP curve is not declared identical to a finite-PW
trajectory. The endpoint equivalence is explicit. This does NOT claim the
unproved converse into a FIXED-PARAMETER CompactOpen function-space closure.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Every original compact PW causal curve satisfies the PRIMARY p533 criterion
using GENUINE C-infinity timelike approximants in each arbitrary whole-image G. -/
theorem IsPWFutureCausalC2.hpCausalCurveOn {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) : S.C2HPCausalCurveOn c (Icc a b) := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  refine ⟨isClosed_Icc, isPreconnected_Icc, ⟨a, le_rfl, hab.le⟩,
    hc.continuousOn, ?_⟩
  intro u v huv hsub A B G hA hB hG him
  have hau : a ≤ u := (hsub ⟨le_rfl, huv.le⟩).1
  have hvb : v ≤ b := (hsub ⟨huv.le, le_rfl⟩).2
  obtain ⟨σ, r, s, hσ, hσA, hσB, himσ⟩ :=
    hc.subsegment_pwTimelike_approx hau huv hvb hA hB hG him
  obtain ⟨τ, l, m, hτ, hτl, hτm, himτ⟩ := hσ.smoothChronIn hG himσ
  refine ⟨τ, l, m, hτ, ?_, ?_, himτ⟩
  · rw [hτl]
    exact hσA
  · rw [hτm]
    exact hσB

/-- Any compact subinterval of an actual HP continuous limiting curve retains
that PRIMARY curve class. No derivative or piecewise identity is asserted. -/
theorem C2HPCausalCurveOn.restrictIcc {c : ℝ → X} {I : Set ℝ}
    (h : S.C2HPCausalCurveOn c I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    S.C2HPCausalCurveOn c (Icc a b) := by
  obtain ⟨hclosed, hconn, hne, hc, happ⟩ := h
  exact ⟨isClosed_Icc, isPreconnected_Icc, ⟨a, le_rfl, hab⟩, hc.mono hsub,
    fun u v huv hUV => happ u v huv (hUV.trans hsub)⟩

variable (S)

/-- Original smooth timelike endpoint chronology, with actual nonzero future
velocity INCLUDING both endpoints. No finite-PW conclusion appears here. -/
def C2HPChronEndpoint (x y : X) : Prop :=
  ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧ σ a = x ∧ σ b = y

/-- PRIMARY HP continuous limiting causal curve endpoint relation. The actual
curve lives on a closed connected compact interval; a=b genuinely allows the
singleton reflexive case. No finite-PW endpoint assertion is a field. -/
def C2HPCausEndpoint (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), a ≤ b ∧ S.C2HPCausalCurveOn c (Icc a b) ∧
    c a = x ∧ c b = y

def C2HPIsChronological : Prop := ∀ x : X, ¬ S.C2HPChronEndpoint x x

def C2HPIsAchronal (Z : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ¬ S.C2HPChronEndpoint x y

def C2HPIFut (Z : Set X) : Set X := {y | ∃ x ∈ Z, S.C2HPChronEndpoint x y}
def C2HPJFut (Z : Set X) : Set X := {y | ∃ x ∈ Z, S.C2HPCausEndpoint x y}

def C2HPEFut (Z : Set X) : Set X :=
  {y | (∃ x ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ x ∈ Z, S.C2HPChronEndpoint x y}

def C2HPEPast (Z : Set X) : Set X :=
  {x | (∃ y ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ y ∈ Z, S.C2HPChronEndpoint x y}

def C2HPIsFutureTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEFut Z)

def C2HPIsPastTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEPast Z)

variable {S}

theorem c2_hpChronEndpoint_iff (x y : X) : S.C2HPChronEndpoint x y ↔ S.C2Chron x y := by
  constructor
  · rintro ⟨σ, a, b, hσ, hx, hy⟩
    exact ⟨σ, a, b, hσ.pwTimelike, hx, hy, fun _ _ => mem_univ _⟩
  · intro h
    obtain ⟨σ, a, b, hσ, hx, hy, him⟩ := ChronIn.smoothChronIn (S := S) isOpen_univ h
    exact ⟨σ, a, b, hσ, hx, hy⟩

/-- A genuine continuous curve on a singleton closed interval is reflexive;
there is no positive subinterval to approximate. This matches HP's p=q case. -/
theorem C2HPCausEndpoint.refl (x : X) : S.C2HPCausEndpoint x x := by
  refine ⟨fun _ => x, 0, 0, le_rfl, ?_, rfl, rfl⟩
  refine ⟨isClosed_Icc, isPreconnected_Icc, ⟨0, le_rfl, le_rfl⟩,
    continuousOn_const, ?_⟩
  intro u v huv hsub A B G hA hB hG him
  have hu : u ∈ Icc (0 : ℝ) 0 := hsub ⟨le_rfl, huv.le⟩
  have hv : v ∈ Icc (0 : ℝ) 0 := hsub ⟨huv.le, le_rfl⟩
  exact False.elim (by linarith [hu.1, hu.2, hv.1, hv.2])

/-- Both directions are REAL constructions, not aliases of endpoint relations. -/
theorem c2_hpCausEndpoint_iff (x y : X) : S.C2HPCausEndpoint x y ↔ S.C2Caus x y := by
  constructor
  · rintro ⟨c, a, b, hab, hc, hx, hy⟩
    have h := hc.caus hab subset_rfl
    rwa [hx, hy] at h
  · intro h
    rcases h with rfl | ⟨c, a, b, hc, hx, hy, him⟩
    · exact C2HPCausEndpoint.refl _
    · exact ⟨c, a, b, (hc.lt (fun _ _ _ h => h.1)).le, hc.hpCausalCurveOn, hx, hy⟩

theorem c2_hpIsChronological_iff : S.C2HPIsChronological ↔ S.C2IsChronological := by
  constructor
  · intro h x hxx
    exact h x ((c2_hpChronEndpoint_iff x x).mpr hxx)
  · intro h x hxx
    exact h x ((c2_hpChronEndpoint_iff x x).mp hxx)

theorem c2_hpIsAchronal_iff (Z : Set X) : S.C2HPIsAchronal Z ↔ S.C2IsAchronal Z := by
  constructor
  · intro h x hx y hy hxy
    exact h hx hy ((c2_hpChronEndpoint_iff x y).mpr hxy)
  · intro h x hx y hy hxy
    exact h hx hy ((c2_hpChronEndpoint_iff x y).mp hxy)

theorem c2_hpIFut_eq (Z : Set X) : S.C2HPIFut Z = S.C2IFut Z := by
  ext y
  simp only [C2HPIFut, C2IFut, c2_hpChronEndpoint_iff]

theorem c2_hpJFut_eq (Z : Set X) : S.C2HPJFut Z = S.C2JFut Z := by
  ext y
  simp only [C2HPJFut, C2JFut, c2_hpCausEndpoint_iff]

theorem c2_hpEFut_eq (Z : Set X) : S.C2HPEFut Z = S.C2EFut Z := by
  ext y
  simp only [C2HPEFut, C2EFut, c2_hpCausEndpoint_iff, c2_hpChronEndpoint_iff]

theorem c2_hpEPast_eq (Z : Set X) : S.C2HPEPast Z = S.C2EPast Z := by
  ext x
  simp only [C2HPEPast, C2EPast, c2_hpCausEndpoint_iff, c2_hpChronEndpoint_iff]

theorem c2_hpIsFutureTrapped_iff (Z : Set X) :
    S.C2HPIsFutureTrapped Z ↔ S.C2IsFutureTrapped Z := by
  simp only [C2HPIsFutureTrapped, C2IsFutureTrapped, c2_hpIsAchronal_iff, c2_hpEFut_eq]

theorem c2_hpIsPastTrapped_iff (Z : Set X) :
    S.C2HPIsPastTrapped Z ↔ S.C2IsPastTrapped Z := by
  simp only [C2HPIsPastTrapped, C2IsPastTrapped, c2_hpIsAchronal_iff, c2_hpEPast_eq]

end LorentzSpacetimeC2
end SingularityLab.Geometry
