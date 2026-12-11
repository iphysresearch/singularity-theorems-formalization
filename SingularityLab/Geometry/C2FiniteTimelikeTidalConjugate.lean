import SingularityLab.MatrixODE.FiniteTidalMatrix
import SingularityLab.Geometry.C2AlongMain
import SingularityLab.Geometry.SG31Conj

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The actual Jacobi field is an OUTPUT, with actual nonzero initial derivative. -/
theorem c2_timelike_conjugate_of_finiteTidalMatrix_neg
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {e : Fin 3 → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) {φ φ' : ι → ℝ → Fin 3 → ℝ}
    (hφ : ∀ i, ∀ t ∈ Icc a b, HasVDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i, ∀ t ∈ Icc a b, ContinuousAt (φ' i) t)
    (hleft : ∀ i, φ i a = 0) (hright : ∀ i, φ i b = 0)
    (hneg : ∃ c : ι → ℝ,
      c ⬝ᵥ (finiteTidalMatrix (S.tidalA γ e) φ φ' a b *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧
      J a = 0 ∧ J t = 0 ∧ S.covDA γ J a ≠ 0 := by
  have hdim' : Module.finrank ℝ E = 3 + 1 := by omega
  have ha : a ∈ I := hsub ⟨le_rfl, hab.le⟩
  obtain ⟨J, hJ, hJa, hDJa, hAa, hPa, hA, hP, hK, _⟩ :=
    S.point_source.1 3 hdim' γ I e hF a ha
  have hKI : ContinuousOn (S.tidalA γ e) I :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      S.continuousOn_tidalA hF.geod (fun k t ht => (hF.parallel k t ht).1) i j
  have hKc : ∀ t ∈ Icc a b, ContinuousAt (S.tidalA γ e) t :=
    fun t ht => hKI.continuousAt (hF.geod.1.mem_nhds (hsub ht))
  have hKu : ContinuousOn (S.tidalA γ e) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hKI.mono hsub
  have hφc : ∀ i, ContinuousOn (φ i) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun i t ht => (hφ i t ht).continuousAt.continuousWithinAt
  have hφ'c : ∀ i, ContinuousOn (φ' i) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun i t ht => (hφ' i t ht).continuousWithinAt
  obtain ⟨c, hc⟩ := hneg
  have hidx : MatrixODE.indexForm (S.tidalA γ e) (finiteTestField φ c)
      (finiteTestField φ' c) a b < 0 := by
    rw [← finiteTidalMatrix_quadratic hKu hφc hφ'c c]
    exact hc
  have hdc : ∀ t ∈ Icc a b, ContinuousAt (finiteTestField φ' c) t := by
    intro t ht
    have hh : ∀ i, ContinuousAt (φ' i) t := fun i => hφ' i t ht
    unfold finiteTestField
    fun_prop
  obtain ⟨t, ht, hdet⟩ := det_zero_of_index_neg hF.geod.1 hF.geod.2.1 hab.le hsub
    hA hP hK hKc hAa hPa (fun t ht => finiteTestField_deriv (fun i => hφ i t ht) c)
    hdc (finiteTestField_zero hleft c) (finiteTestField_zero hright c) hidx
  have hconj := S.conjugate_of_det_zero_along hF hdim' hJ ha
    (hsub (Ioc_subset_Icc_self ht)) ht.1 hJa hDJa hdet
  obtain ⟨_, _, _, _, J', hJ', hJ'a, hDJ', hJ't⟩ := hconj
  exact ⟨t, ht, J', hJ', hJ'a, hJ't, hDJ'⟩

/-- Public pair predicate, preserving γ and the actual original affine domain I. -/
theorem c2_timelike_pair_of_finiteTidalMatrix_neg
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {e : Fin 3 → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) {φ φ' : ι → ℝ → Fin 3 → ℝ}
    (hφ : ∀ i, ∀ t ∈ Icc a b, HasVDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i, ∀ t ∈ Icc a b, ContinuousAt (φ' i) t)
    (hleft : ∀ i, φ i a = 0) (hright : ∀ i, φ i b = 0)
    (hneg : ∃ c : ι → ℝ,
      c ⬝ᵥ (finiteTidalMatrix (S.tidalA γ e) φ φ' a b *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t := by
  obtain ⟨t, ht, J, hJ, hJa, hJt, hDJ⟩ :=
    c2_timelike_conjugate_of_finiteTidalMatrix_neg hdim hF hab hsub hφ hφ' hleft hright hneg
  exact ⟨t, ht, hF.geod, hsub ⟨le_rfl, hab.le⟩,
    hsub (Ioc_subset_Icc_self ht), ht.1, J, hJ, hJa, hDJ, hJt⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
