import SingularityLab.Geometry.MetricJetComparison
import SingularityLab.Geometry.Curve

/-! Transfer on the same coordinate curve and the same actual parameter interval.
First-jet contact is required at every point of that curve. Domain membership
in the receiving metric is proved separately; maximality is not transferred
merely from contact along the curve. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.LorentzMetric
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M N : LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}

/-- Covariant derivatives agree on the very same vector-field function, without changing charts. -/
theorem covD_eq_of_firstJet (s : ℝ) (V : ℝ → E)
    (h0 : N.g (γ s) = M.g (γ s))
    (h1 : fderiv ℝ N.g (γ s) = fderiv ℝ M.g (γ s)) :
    N.covD γ V s = M.covD γ V s := by
  simp only [covD, Γ_eq_of_firstJet h0 h1]

/-- Transfer of the actual affine equation preserves the actual open interval I. -/
theorem IsGeodesic.of_firstJet (hγ : M.IsGeodesic γ I)
    (hmem : ∀ s ∈ I, γ s ∈ N.U)
    (h0 : ∀ s ∈ I, N.g (γ s) = M.g (γ s))
    (h1 : ∀ s ∈ I, fderiv ℝ N.g (γ s) = fderiv ℝ M.g (γ s)) :
    N.IsGeodesic γ I := by
  refine ⟨hγ.isOpen, hγ.isPreconnected, hγ.nonempty, hmem, hγ.hasDerivAt, ?_⟩
  intro s hs
  rw [Γ_eq_of_firstJet (h0 s hs) (h1 s hs)]
  exact hγ.hasDerivAt_deriv s hs

/-- A genuinely global receiving curve is maximal because its actual parameter interval is all R.
This special corollary makes no assertion about transfer of maximality on a proper interval. -/
theorem isMaximalGeodesic_univ_of_firstJet (hγ : M.IsGeodesic γ univ)
    (hmem : ∀ s, γ s ∈ N.U)
    (h0 : ∀ s, N.g (γ s) = M.g (γ s))
    (h1 : ∀ s, fderiv ℝ N.g (γ s) = fderiv ℝ M.g (γ s)) :
    N.IsMaximalGeodesic γ univ :=
  ⟨hγ.of_firstJet (fun s _ => hmem s) (fun s _ => h0 s) (fun s _ => h1 s),
    fun _ _ _ _ _ => subset_univ _⟩

end SingularityLab.Geometry.LorentzMetric
