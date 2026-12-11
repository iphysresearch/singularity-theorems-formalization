import SingularityLab.Geometry.CausalLine
import SingularityLab.Geometry.FutureTrappedCurve
import SingularityLab.Geometry.GeodesicInext

/-!
# SG-03: the abstract Hawking–Penrose theorem (HP 1970 §3, the Theorem (3.1)–(3.3), p. 538)

For the actual space-time `S : LorentzSpacetime E X` (four-dimensional, Hausdorff, second
countable, time oriented, smooth, with its Levi-Civita connection):

> **Theorem** (`hawking_penrose`).  The following three conditions cannot all hold:
> 1. `S` is chronological (no closed timelike curve);
> 2. every maximally extended non-trivial causal geodesic — a maximal space-time geodesic
>    (`IsMaximalSpacetimeGeodesic`) whose velocity is a non-zero future causal vector — contains
>    a pair of conjugate points (`IsConjugateAlong`, SG-02);
> 3. there is a future or past trapped set: a non-empty, achronal, closed set `Z` whose future
>    (past) horismos `E^±(Z)` is compact.

No global hyperbolicity, Cauchy surface, compactness of diamonds or causal geodesic
completeness is assumed.

`hawking_penrose_inext` states condition 2 literally as in HP 1970 p. 533 ("inextendible" = no
end point as a curve): every causal geodesic without future and past end points has a pair of
conjugate points.  It follows from `hawking_penrose` because maximal geodesics with non-zero
velocity have no end points (`IsMaximalSpacetimeGeodesic.no_future_end`/`no_past_end`).

Proof (fully formalised):
* (1) + (2) ⇒ strong causality everywhere (HP (2.10), `stronglyCausal_of_null_conj`);
* strong causality + future trapped set ⇒ the compact set `E⁺(Z)` causally disconnects the
  space-time (`causallyDisconnected_of_trapped`; via the Cauchy development/horizon of `E⁺(Z)`);
* strong causality + (2) ⇒ no compact set causally disconnects (`no_causal_disconnection`; via
  nearly maximal curves, quasi-limits, upper semicontinuity of length and the limit maximal
  geodesic, on which a conjugate pair would give a longer timelike curve);
* the past case is the future case for the time-reversed space-time `S.rev`.

This is the causal route of Minguzzi (*Causality theory for closed cone structures with
applications*, Rev. Math. Phys. 31 (2019), arXiv:1709.06494v4, Thms. 2.259 and 2.257), replacing
HP's chain (2.7) + past trapped set `T = E⁺(S) ∩ closure J⁻(γ)` + compact diamonds; all its
ingredients are proved here.  HP's (2.12) is proved separately (`hp_2_12`, `hp_2_12_past`,
`Geometry/FutureTrappedCurve.lean`) but is not needed for the contradiction.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Future trapped set**: non-empty, achronal, closed, with compact future horismos
`E⁺(Z) = J⁺(Z) \ I⁺(Z)`. -/
def IsFutureTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.IsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.EFut Z)

/-- **Past trapped set**: non-empty, achronal, closed, with compact past horismos
`E⁻(Z) = J⁻(Z) \ I⁻(Z)`. -/
def IsPastTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.IsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.EPast Z)

/-- **HP condition (2)**: every inextendible non-trivial causal geodesic (maximal space-time
geodesic with non-zero future causal velocity) contains a pair of conjugate points. -/
def AllCausalGeodesicsConjugate : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.CCone (G t) (vel G t)) →
    ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁

/-- `G` has no future end point: no limit as the parameter tends to `sup D` within `D`. -/
def NoFutureEndIn (G : ℝ → X) (D : Set ℝ) : Prop :=
  ∀ p : X, ¬ ∀ U ∈ 𝓝 p, ∃ T ∈ D, ∀ t ∈ D, T ≤ t → G t ∈ U

/-- `G` has no past end point: no limit as the parameter tends to `inf D` within `D`. -/
def NoPastEndIn (G : ℝ → X) (D : Set ℝ) : Prop :=
  ∀ p : X, ¬ ∀ U ∈ 𝓝 p, ∃ T ∈ D, ∀ t ∈ D, t ≤ T → G t ∈ U

/-- **HP condition (2), literal form**: every non-trivial causal geodesic that is inextendible as
a curve (no future and no past end point) contains a pair of conjugate points. -/
def AllInextCausalGeodesicsConjugate : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsSpacetimeGeodesic G D →
    (∀ t ∈ D, S.CCone (G t) (vel G t)) → NoFutureEndIn G D → NoPastEndIn G D →
    ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁

variable {S}

/-- The literal form implies the maximal-geodesic form (maximal geodesics with non-zero velocity
have no end points). -/
theorem AllInextCausalGeodesicsConjugate.allCausal (h : S.AllInextCausalGeodesicsConjugate) :
    S.AllCausalGeodesicsConjugate := by
  intro G D hG hC
  obtain ⟨t₀, ht₀⟩ := hG.1.2.2.1
  exact h G D hG.1 hC (fun p => hG.no_future_end ht₀ (hC t₀ ht₀).1 p)
    (fun p => hG.no_past_end ht₀ (hC t₀ ht₀).1 p)

theorem isPastTrapped_iff_rev {Z : Set X} : S.IsPastTrapped Z ↔ S.rev.IsFutureTrapped Z := by
  simp only [IsPastTrapped, IsFutureTrapped, rev_isAchronal, rev_EFut]

/-- Strong causality from HP (2.10). -/
theorem stronglyCausal_of_HP (hchr : S.IsChronological) (hconj : S.AllCausalGeodesicsConjugate)
    (p : X) : S.StronglyCausalAt p :=
  S.stronglyCausal_of_null_conj hchr (fun G D hG hC _ => hconj G D hG hC) p

/-- **The abstract Hawking–Penrose theorem** (HP 1970 §3, (3.1)–(3.3); Hawking–Ellis Thm 2 of
§8.2): chronology, conjugate
points on every inextendible non-trivial causal geodesic, and a future or past trapped set are
incompatible. -/
theorem hawking_penrose (hchr : S.IsChronological) (hconj : S.AllCausalGeodesicsConjugate)
    {Z : Set X} (hZ : S.IsFutureTrapped Z ∨ S.IsPastTrapped Z) : False := by
  have hsc := stronglyCausal_of_HP hchr hconj
  rcases hZ with ⟨hZn, hZa, hZc, hA⟩ | hZ
  · obtain ⟨p, q, hp, hq, hpq, hmeet⟩ := causallyDisconnected_of_trapped hsc hZn hZc hZa hA
    exact no_causal_disconnection hsc hconj hA hp hq hpq hmeet
  · obtain ⟨hZn, hZa, hZc, hA⟩ := isPastTrapped_iff_rev.1 hZ
    obtain ⟨p, q, hp, hq, hpq, hmeet⟩ :=
      causallyDisconnected_of_trapped (fun x => (hsc x).rev) hZn hZc hZa hA
    refine no_causal_disconnection hsc hconj hA hq hp (fun n => (S.rev_chron).1 (hpq n))
      fun n c a b hc hca hcb => ?_
    obtain ⟨t, ht, htK⟩ := hmeet n (fun s => c (-s)) (-b) (-a) hc.reverse (by simpa using hcb)
      (by simpa using hca)
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, htK⟩

/-- **The abstract Hawking–Penrose theorem with HP's literal condition (2)**: chronology,
conjugate points on every causal geodesic without end points, and a future or past trapped set
are incompatible. -/
theorem hawking_penrose_inext (hchr : S.IsChronological)
    (hconj : S.AllInextCausalGeodesicsConjugate) {Z : Set X}
    (hZ : S.IsFutureTrapped Z ∨ S.IsPastTrapped Z) : False :=
  hawking_penrose hchr hconj.allCausal hZ

end LorentzSpacetime

end SingularityLab.Geometry
