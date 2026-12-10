import SingularityLab.Geometry.C2OrientedTrappedFocal
import SingularityLab.Geometry.C2HPComplete

/-!
# HP 1970 target types and faithful same-carrier geometric input

The final two statements below are registered propositions, not proved theorems and not inputs
to a purported HP proof.  In particular there is no global-core or Cauchy double-meet argument.
The geometric adapters retain exact local images in one embedded carrier.  Proving the classical
geometric hypotheses imply these Jacobi/expansion predicates remains a separate obligation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- An actual local topological parameterization of exactly the given embedded carrier.
The open parameter domain imposes no boundary; differentiability and the metric are supplied
separately by the surface/hypersurface predicates. -/
structure C2EmbeddedCarrierChart {d : ℕ} (Z : Set X)
    (σ : (Fin d → ℝ) → X) (u₀ : Fin d → ℝ) where
  parameterDomain : Set (Fin d → ℝ)
  parameterOpen : IsOpen parameterDomain
  base_mem : u₀ ∈ parameterDomain
  ambientDomain : Set X
  ambientOpen : IsOpen ambientDomain
  point_mem : σ u₀ ∈ ambientDomain
  embedding : IsEmbedding (fun u : parameterDomain => σ u)
  image_eq : σ '' parameterDomain = Z ∩ ambientDomain

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- One compact embedded surface with two different future null normal rays and negative
expansions in every selected local chart.  All charts parameterize the displayed carrier. -/
structure C2EmbeddedFutureTrappedSurface where
  carrier : Set X
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  closed : IsClosed carrier
  local_trapped : ∀ x ∈ carrier, ∃ P : C2SelectedFutureTrappedPoint S,
    P.σ P.u₀ = x ∧ Nonempty (C2EmbeddedCarrierChart carrier P.σ P.u₀)

/-- One compact embedded spacelike hypersurface, with local charts on this very carrier.
No achronality is added here: the HP hypersurface branch also needs its covering-space argument.
-/
structure C2EmbeddedCompactSpacelikeHypersurface where
  carrier : Set X
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  closed : IsClosed carrier
  local_spacelike : ∀ x ∈ carrier, ∃ (σ : (Fin 3 → ℝ) → X) (u₀ : Fin 3 → ℝ),
    σ u₀ = x ∧ S.C2SpacelikeHypersurfaceAt σ u₀ ∧
      Nonempty (C2EmbeddedCarrierChart carrier σ u₀)

/-- All past null generators through the same vertex reconverge.  Every nonzero future null
initial vector is tested; negating it gives the past generator with increasing affine parameter.
This is a Jacobi-expansion formulation; equivalence to the original geometric wording is open.
-/
def C2PastConeReconvergence (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∃ t₁ θ₁ : ℝ, SG31Spec.C2ReconvergingAt S 2
      (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) t₁ θ₁

/-- The three geometrically typed HP 1970 initial alternatives; no trapped-set or global
contradiction conclusion is stored as a field. -/
def C2HP1970Initial : Prop :=
  Nonempty (C2EmbeddedFutureTrappedSurface S) ∨
    (∃ p : X, S.C2PastConeReconvergence p) ∨
    Nonempty (C2EmbeddedCompactSpacelikeHypersurface S)

/-- OPEN target: HP 1970 p.538, equations (3.1)--(3.3).  This proposition is not a theorem. -/
def C2HP1970CausalCoreStatement : Prop :=
  ConnectedSpace X → Module.finrank ℝ E = 4 →
    S.C2IsChronological → S.C2AllCausalGeodesicsConjugate →
      ((∃ Z : Set X, S.C2IsFutureTrapped Z) ∨ (∃ Z : Set X, S.C2IsPastTrapped Z)) → False

/-- OPEN target: geometric Ricci version of HP 1970 p.544, with a finite actual maximal affine
endpoint.  No global hyperbolicity, noncompact Cauchy surface, or unproved core is a premise. -/
def C2HP1970RicciStatement : Prop :=
  ConnectedSpace X → Module.finrank ℝ E = 4 →
    S.C2IsChronological → S.C2RicciConvergence → S.C2CausalGeneric → S.C2HP1970Initial →
      ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
        (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
          (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t)

/-- The new embedded surface implies the old local-input package, not conversely. -/
def C2EmbeddedFutureTrappedSurface.toLocalData (D : C2EmbeddedFutureTrappedSurface S) :
    C2TrappedSurfaceData S where
  carrier := D.carrier
  nonempty := D.nonempty
  closed := D.closed
  compact := D.compact
  local_trapped := by
    intro x hx
    obtain ⟨P, hp, _⟩ := D.local_trapped x hx
    exact ⟨P.σ, P.ellPlus, P.ellMinus, P.u₀, P.frame, hp, P.plus_normal,
      P.minus_normal, P.orthonormal, P.plus_contracting, P.minus_contracting⟩

/-- The faithful hypersurface charts supply the old local predicate on the same carrier. -/
theorem C2EmbeddedCompactSpacelikeHypersurface.toLocal
    (D : C2EmbeddedCompactSpacelikeHypersurface S) :
    S.C2CompactSpacelikeHypersurfaceLocal D.carrier := by
  refine ⟨D.nonempty, D.closed, D.compact, ?_⟩
  intro x hx
  obtain ⟨σ, u₀, hp, hσ, _⟩ := D.local_spacelike x hx
  exact ⟨σ, u₀, hp, hσ⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
