import SingularityLab.Geometry.C2PointConeChartInvariant
import SingularityLab.Geometry.C2HP1970RicciProof
import SingularityLab.Geometry.C2FaithfulCompactHypersurface

/-!
The three actual geometric HP initial alternatives, with the light-cone premise
written as frame-independent area reconvergence of the real angular geodesic
family before its first caustic. The proved dictionary identifies this with
the frozen Jacobi-expansion input without adding a global causal provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- All light-cone directions and all legal physical null frames are tested.
The other two alternatives retain the same actual embedded compact carriers. -/
def C2HP1970AreaInitial : Prop :=
  Nonempty (C2EmbeddedFutureTrappedSurface S) ∨
    (∃ p : X, S.C2PastConeAreaReconvergenceAllFrames p) ∨
    Nonempty (C2EmbeddedCompactSpacelikeHypersurface S)

variable {S}

theorem c2HP1970AreaInitial_iff (hdim : Module.finrank ℝ E = 4) :
    S.C2HP1970AreaInitial ↔ S.C2HP1970Initial := by
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  unfold C2HP1970AreaInitial C2HP1970Initial
  exact or_congr Iff.rfl (or_congr
    (exists_congr fun p => c2PastConeAreaReconvergenceAllFrames_iff_reconverging p) Iff.rfl)

/-- Actual geometric C² HP conclusion, with no Jacobi-data or global-core
provider in the premises. The finite end belongs to a genuine maximal
nonzero future causal affine geodesic and may be upper or lower. -/
theorem c2_hp1970_geometric_ricci (hconn : ConnectedSpace X)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2IsChronological)
    (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric)
    (hinit : S.C2HP1970AreaInitial) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_ricci hconn hdim hchr hRic hgen ((c2HP1970AreaInitial_iff hdim).mp hinit)

end LorentzSpacetimeC2
end SingularityLab.Geometry
