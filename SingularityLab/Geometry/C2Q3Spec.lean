import SingularityLab.Geometry.C2HPGlobalCore

/-!
# Q3 C1 registration: actual C² global causality vocabulary

The predicates below are built from the actual finite piecewise C¹ C² causal curves and actual
maximal C² causal geodesics.  They register the strong-causality, causal-compactness and Cauchy
surface obligations of Q3 without importing the smooth causal theory or claiming any global result.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A local actual C² causal curve with an explicitly recorded closed parameter segment. -/
def C2CausalCurveOn (c : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ S.IsPWFutureCausalC2 c a b

/-- Strong causality at `p`, stated directly for actual C² piecewise causal curves. -/
def C2StronglyCausalAt (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
      c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U

/-- Strong causality everywhere for the actual C² curve class. -/
def C2StronglyCausal : Prop := ∀ p : X, S.C2StronglyCausalAt p

/-- The actual causal diamond `J⁺(K) ∩ J⁻(L)` formed from finite C² causal curves. -/
def C2CausalDiamond (K L : Set X) : Set X :=
  {x | ∃ k ∈ K, ∃ l ∈ L, S.C2Caus k x ∧ S.C2Caus x l}

/-- Compact-diamond causality for actual C² causal reachability. -/
def C2CausallyCompact : Prop :=
  ∀ K L : Set X, IsCompact K → IsCompact L → IsCompact (S.C2CausalDiamond K L)

/-- The global-hyperbolicity interface used by Q3. -/
def C2GlobalHyperbolic : Prop := S.C2StronglyCausal ∧ S.C2CausallyCompact

/-- A C² Cauchy surface: every inextendible maximal causal geodesic meets it exactly once. -/
def C2CauchySurface (SigmaSet : Set X) : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) →
    ∃! t : ℝ, t ∈ D ∧ G t ∈ SigmaSet

/-- Q3's explicit global-causality package. -/
def C2Q3GlobalCausality : Prop :=
  S.C2GlobalHyperbolic ∧ ∃ SigmaSet : Set X, S.C2CauchySurface SigmaSet

/-- The registered Q3 package exposes its actual strong-causality component. -/
theorem c2Q3GlobalCausality_stronglyCausal
    (hQ3 : S.C2Q3GlobalCausality) : S.C2StronglyCausal :=
  hQ3.1.1

/-- The registered Q3 package exposes an actual C² Cauchy surface. -/
theorem c2Q3GlobalCausality_cauchySurface
    (hQ3 : S.C2Q3GlobalCausality) : ∃ SigmaSet : Set X, S.C2CauchySurface SigmaSet :=
  hQ3.2

end LorentzSpacetimeC2

end SingularityLab.Geometry
