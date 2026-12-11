import SingularityLab.Geometry.Curve

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.LorentzMetric
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def restrictDomain (M : LorentzMetric E) (V : Set E) (hV : IsOpen V)
    (hVM : V ⊆ M.U) : LorentzMetric E where
  U := V
  isOpen_U := hV
  g := M.g
  smooth := M.smooth.mono hVM
  lorentz := fun x hx => M.lorentz x (hVM hx)

variable (M : LorentzMetric E) (V : Set E) (hV : IsOpen V) (hVM : V ⊆ M.U)

theorem restrictDomain_U : (M.restrictDomain V hV hVM).U = V := rfl
theorem restrictDomain_g : (M.restrictDomain V hV hVM).g = M.g := rfl
theorem restrictDomain_Γ : (M.restrictDomain V hV hVM).Γ = M.Γ := rfl
theorem restrictDomain_riem : (M.restrictDomain V hV hVM).riem = M.riem := rfl
theorem restrictDomain_ricci : (M.restrictDomain V hV hVM).ricci = M.ricci := rfl
theorem restrictDomain_covD (G W : ℝ → E) :
    (M.restrictDomain V hV hVM).covD G W = M.covD G W := rfl

include M V hV hVM in
theorem restrictDomain_isGeodesic_iff {G : ℝ → E} {I : Set ℝ} :
    (M.restrictDomain V hV hVM).IsGeodesic G I ↔
      M.IsGeodesic G I ∧ (∀ s ∈ I, G s ∈ V) := by
  constructor
  · intro h
    exact ⟨⟨h.isOpen, h.isPreconnected, h.nonempty,
      fun s hs => hVM (h.mem_U s hs), h.hasDerivAt, h.hasDerivAt_deriv⟩, h.mem_U⟩
  · rintro ⟨h, hmem⟩
    exact ⟨h.isOpen, h.isPreconnected, h.nonempty, hmem, h.hasDerivAt, h.hasDerivAt_deriv⟩

include M V hV hVM in
theorem restrictDomain_isMaximal_of_image {G : ℝ → E} {I : Set ℝ}
    (hG : M.IsMaximalGeodesic G I) (hmem : ∀ s ∈ I, G s ∈ V) :
    (M.restrictDomain V hV hVM).IsMaximalGeodesic G I := by
  refine ⟨(restrictDomain_isGeodesic_iff M V hV hVM).mpr ⟨hG.1, hmem⟩, ?_⟩
  intro G' J hG' hIJ heq
  exact hG.2 G' J ((restrictDomain_isGeodesic_iff M V hV hVM).mp hG').1 hIJ heq

end SingularityLab.Geometry.LorentzMetric
