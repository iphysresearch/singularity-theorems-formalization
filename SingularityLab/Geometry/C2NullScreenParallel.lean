import SingularityLab.Geometry.C2NullScreenSectionGauge

/-! A real parallel null frame identifies the actual quotient derivative with
ordinary coordinate derivatives on the original open connected domain. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {l : ℝ → E} {e : Fin 2 → ℝ → E}

def nullScreenFrameEquiv (hF : S.IsNullFrameAlong γ l e D)
    (hdim : Module.finrank ℝ E = 4) (s : D) : S.nullScreen γ s ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  NullScreenQuotient.screenEquiv ((S.met (γ s)).g (chartAt E (γ s) (γ s)))
    (vel γ s) (fun i => e i s) (l s) ((S.met (γ s)).isSymmForm_g (S.met_mem_U (γ s)))
    (hF.null s s.property) (hF.null_l s s.property) (hF.cross s s.property)
    (hF.perp_k s s.property) (hF.perp_l s s.property) (hF.orthonormal s s.property) hdim

theorem nullScreenFrameEquiv_section (hF : S.IsNullFrameAlong γ l e D)
    (hdim : Module.finrank ℝ E = 4) (V : ℝ → E)
    (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0) (s : D) (i : Fin 2) :
    nullScreenFrameEquiv hF hdim s (S.nullScreenSection γ D V hp s) i = S.gA γ (e i) V s := rfl

theorem nullScreenFrameEquiv_covDA (hF : S.IsNullFrameAlong γ l e D)
    (hdim : Module.finrank ℝ E = 4) (V : ℝ → E)
    (hV : ∀ r ∈ D, AlongDiffAt γ V r) (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0)
    (s : D) (i : Fin 2) :
    nullScreenFrameEquiv hF hdim s (S.nullScreenCovDA γ D hF.geod V hV hp s) i =
      deriv (S.gA γ (e i) V) s := by
  change S.gA γ (e i) (S.covDA γ V) s = deriv (S.gA γ (e i) V) s
  exact (hasDerivAt_screen_coordinate hF s.property (hV s s.property) i).deriv.symm

theorem nullScreenCovDA_eq_zero_iff (hF : S.IsNullFrameAlong γ l e D)
    (hdim : Module.finrank ℝ E = 4) (V : ℝ → E)
    (hV : ∀ r ∈ D, AlongDiffAt γ V r) (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0) (s : D) :
    S.nullScreenCovDA γ D hF.geod V hV hp s = 0 ↔
      ∀ i : Fin 2, deriv (S.gA γ (e i) V) s = 0 := by
  constructor
  · intro hq i
    have hc := nullScreenFrameEquiv_covDA hF hdim V hV hp s i
    rw [hq, map_zero] at hc
    exact hc.symm
  · intro hc
    apply (nullScreenFrameEquiv hF hdim s).injective
    ext i
    rw [nullScreenFrameEquiv_covDA, map_zero]
    exact hc i

/-- Quotient parallelism is constancy of the actual parallel-frame coordinates on D. -/
theorem nullScreenCovDA_zero_iff_coordinates_const (hF : S.IsNullFrameAlong γ l e D)
    (hdim : Module.finrank ℝ E = 4) (V : ℝ → E)
    (hV : ∀ r ∈ D, AlongDiffAt γ V r) (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) :
    (∀ s : D, S.nullScreenCovDA γ D hF.geod V hV hp s = 0) ↔
      ∀ t ∈ D, ∀ i : Fin 2, S.gA γ (e i) V t = S.gA γ (e i) V t₀ := by
  constructor
  · intro hq t ht i
    have hd : ∀ r ∈ D, deriv (S.gA γ (e i) V) r = 0 :=
      fun r hr => (nullScreenCovDA_eq_zero_iff hF hdim V hV hp ⟨r,hr⟩).mp (hq ⟨r,hr⟩) i
    exact hF.geod.1.is_const_of_deriv_eq_zero hF.geod.2.1
      (fun r hr => (hasDerivAt_screen_coordinate hF hr (hV r hr) i).differentiableAt.differentiableWithinAt)
      hd ht ht₀
  · intro hc s
    apply (nullScreenCovDA_eq_zero_iff hF hdim V hV hp s).mpr
    intro i
    have he : S.gA γ (e i) V =ᶠ[𝓝 (s:ℝ)] fun _ => S.gA γ (e i) V t₀ := by
      filter_upwards [hF.geod.1.mem_nhds s.property] with r hr
      exact hc r hr i
    exact ((hasDerivAt_const (s:ℝ) (S.gA γ (e i) V t₀)).congr_of_eventuallyEq he).deriv

end LorentzSpacetimeC2
end SingularityLab.Geometry
