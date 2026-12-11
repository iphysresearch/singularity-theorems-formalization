import SingularityLab.Geometry.C2GeodesicFuture
import SingularityLab.Geometry.C2Q5Bridge

/-!
# Q3 future-null geodesic to Q5 witness bridge

The Q3 boundary-generator theorem supplies an actual maximal future-null geodesic.  If a concrete
same-spacetime Cauchy set is supplied together with two distinct parameter values on that one
geodesic, the data can be packaged as the Q5 double-meet witness.  The two intersection parameters
remain explicit inputs: this file does not derive them from trappedness, compactness, or causal
completeness.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A future-null maximal geodesic with two explicit Cauchy-set intersections yields a Q5 witness. -/
noncomputable def c2_future_null_geodesic_to_doubleMeetWitness
    {Sigma : Set X} {z : X} {v₀ : E}
    (hgen : v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0))
    {a b : ℝ} (ha : a ∈ S.maxDom z v₀ 0) (hb : b ∈ S.maxDom z v₀ 0)
    (hab : a ≠ b) (haSigma : S.maxGeo z v₀ 0 a ∈ Sigma)
    (hbSigma : S.maxGeo z v₀ 0 b ∈ Sigma) :
    C2CauchyDoubleMeetWitness (S := S) Sigma := by
  refine ⟨S.maxGeo z v₀ 0, S.maxDom z v₀ 0, hgen.2.2.1, ?_, ⟨a, b, ha, hb, haSigma, hbSigma, hab⟩⟩
  intro t ht
  have h := hgen.2.2.2 t ht
  change vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
    S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
      (vel (E := E) (S.maxGeo z v₀ 0)) t ≤ 0 ∧
      S.IsFutureVecC2 (S.maxGeo z v₀ 0 t)
        (vel (E := E) (S.maxGeo z v₀ 0) t)
  exact ⟨h.1, h.2.2.le, h.2.1⟩

/-- With an actual Cauchy surface, the explicit two-meet data already contradict causal
completeness.  The Cauchy intersections remain hypotheses of this theorem. -/
theorem c2_future_null_geodesic_not_complete_of_doubleMeet
    {Sigma : Set X} {z : X} {v₀ : E}
    (hSigma : S.C2CauchySurface Sigma)
    (hgen : v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0))
    {a b : ℝ} (ha : a ∈ S.maxDom z v₀ 0) (hb : b ∈ S.maxDom z v₀ 0)
    (hab : a ≠ b) (haSigma : S.maxGeo z v₀ 0 a ∈ Sigma)
    (hbSigma : S.maxGeo z v₀ 0 b ∈ Sigma) :
    ¬ S.C2IsCausallyComplete :=
  C2CauchyDoubleMeetWitness.not_complete hSigma
    (c2_future_null_geodesic_to_doubleMeetWitness hgen ha hb hab haSigma hbSigma)

/-- Closed-source boundary generation plus an explicit two-intersection provider gives the Q5
incompleteness conclusion.  The provider is the unresolved global projection input. -/
theorem c2_closed_boundary_to_not_complete_of_doubleMeet
    {A Sigma : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A)
    (hSigma : S.C2CauchySurface Sigma)
    (hmeet : ∀ (v₀ : E), v₀ ≠ 0 → S.IsFutureVecC2 z v₀ →
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) →
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0) →
      ∃ a b : ℝ, a ∈ S.maxDom z v₀ 0 ∧ b ∈ S.maxDom z v₀ 0 ∧ a ≠ b ∧
        S.maxGeo z v₀ 0 a ∈ Sigma ∧ S.maxGeo z v₀ 0 b ∈ Sigma) :
    ¬ S.C2IsCausallyComplete := by
  obtain ⟨v₀, hv₀, hf₀, hm₀, hprop₀, _hfront₀⟩ :=
    S.exists_c2PastNullBoundaryGenerator_of_closed hA hz hzJ
  obtain ⟨a, b, ha, hb, hab, haSigma, hbSigma⟩ := hmeet v₀ hv₀ hf₀ hm₀ hprop₀
  exact c2_future_null_geodesic_not_complete_of_doubleMeet hSigma
    ⟨hv₀, hf₀, hm₀, hprop₀⟩ ha hb hab haSigma hbSigma

/-- Under causal completeness, the maximal domain of the Q3 future-null generator is all of the
affine line.  This is only the completeness-to-domain bridge; it gives no Cauchy intersection. -/
theorem c2_future_null_generator_domain_univ_of_complete
    {z : X} {v₀ : E} (hcomp : S.C2IsCausallyComplete)
    (hgen : v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0)) :
    S.maxDom z v₀ 0 = univ := by
  apply hcomp (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) hgen.2.2.1
  intro t ht
  have h := hgen.2.2.2 t ht
  change vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
    S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
      (vel (E := E) (S.maxGeo z v₀ 0)) t ≤ 0 ∧
      S.IsFutureVecC2 (S.maxGeo z v₀ 0 t)
        (vel (E := E) (S.maxGeo z v₀ 0) t)
  exact ⟨h.1, h.2.2.le, h.2.1⟩

/-- A supplied finite affine upper bound on the same future-null maximal generator contradicts
causal completeness.  The bound is an explicit endpoint obstruction; it is not inferred from the
closed boundary or from trappedness. -/
theorem c2_future_null_geodesic_not_complete_of_finite_upper_bound
    {z : X} {v₀ : E}
    (hgen : v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0))
    (hbound : ∃ B : ℝ, ∀ t ∈ S.maxDom z v₀ 0, t < B) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomp
  rcases hbound with ⟨B, hB⟩
  have hdom := c2_future_null_generator_domain_univ_of_complete hcomp hgen
  have hnext : B + 1 ∈ S.maxDom z v₀ 0 := by
    rw [hdom]
    exact Set.mem_univ _
  have hlt := hB (B + 1) hnext
  linarith

/- A closed-boundary generator plus an explicit bound provider gives the same obstruction. -/
theorem c2_closed_boundary_to_not_complete_of_finite_upper_bound
    {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A)
    (hbound : ∀ (v₀ : E), v₀ ≠ 0 → S.IsFutureVecC2 z v₀ →
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) →
      ∃ B : ℝ, ∀ t ∈ S.maxDom z v₀ 0, t < B) :
    ¬ S.C2IsCausallyComplete := by
  obtain ⟨v₀, hv₀, hf₀, hm₀, hprop₀, _hfront₀⟩ :=
    S.exists_c2PastNullBoundaryGenerator_of_closed hA hz hzJ
  obtain ⟨B, hB⟩ := hbound v₀ hv₀ hf₀ hm₀
  exact c2_future_null_geodesic_not_complete_of_finite_upper_bound
    ⟨hv₀, hf₀, hm₀, hprop₀⟩ ⟨B, hB⟩

/-- Closed-source boundary generation and causal completeness combine to make the selected
maximal future-null generator affine-complete.  The boundary trace and all future/null data remain
explicit; no Cauchy intersection is manufactured by this theorem. -/
theorem c2_closed_boundary_generator_domain_univ_of_complete
    {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A)
    (hcomp : S.C2IsCausallyComplete) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      S.maxDom z v₀ 0 = univ ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t)
            (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0, t ≤ 0 →
        S.maxGeo z v₀ 0 t ∈ frontier (S.C2IFut A)) := by
  obtain ⟨v₀, hv₀, hf₀, hm₀, hprop₀, hfront₀⟩ :=
    S.exists_c2PastNullBoundaryGenerator_of_closed hA hz hzJ
  have hdom := c2_future_null_generator_domain_univ_of_complete hcomp
    ⟨hv₀, hf₀, hm₀, hprop₀⟩
  exact ⟨v₀, hv₀, hf₀, hm₀, hdom, hprop₀, hfront₀⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
