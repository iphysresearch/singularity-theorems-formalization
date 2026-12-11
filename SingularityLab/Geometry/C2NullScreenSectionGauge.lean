import SingularityLab.Geometry.C2NullScreenDerivative

/-! The quotient derivative consumes a whole differentiable perpendicular field.
It descends under differentiable tangent gauge on the actual domain D; it is
not an operator on the value of a single point quotient. -/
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
section Definitions
variable (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (D : Set ℝ)
abbrev nullPerp (t : ℝ) := NullScreenQuotient.Perp
  ((S.met (γ t)).g (chartAt E (γ t) (γ t))) (vel γ t)
abbrev nullScreen (t : ℝ) := NullScreenQuotient.Screen
  ((S.met (γ t)).g (chartAt E (γ t) (γ t))) (vel γ t)
def perpSectionValue (V : ℝ → E) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (s : D) : S.nullPerp γ s := ⟨V s, hp s s.property⟩
def nullScreenSection (V : ℝ → E) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (s : D) : S.nullScreen γ s := Submodule.Quotient.mk (S.perpSectionValue γ D V hp s)
def perpCovDAValue (hG : S.IsSpacetimeGeodesic γ D) (V : ℝ → E)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (s : D) : S.nullPerp γ s :=
  ⟨S.covDA γ V s, perp_covDA_of_perpOn hG s.property (hV s s.property) hp⟩
def nullScreenCovDA (hG : S.IsSpacetimeGeodesic γ D) (V : ℝ → E)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (s : D) : S.nullScreen γ s := Submodule.Quotient.mk (S.perpCovDAValue γ D hG V hV hp s)
end Definitions
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {V : ℝ → E}

theorem add_tangent_perpOn
    (hk : ∀ s ∈ D, S.gA γ (vel γ) (vel γ) s = 0)
    (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0) (f : ℝ → ℝ) :
    ∀ s ∈ D, S.gA γ (vel γ) (fun r => V r + f r • vel γ r) s = 0 := by
  intro s hs
  have hks := hk s hs
  have hps := hp s hs
  simp only [gA] at hks hps ⊢
  simp [map_add, map_smul, hks, hps]

theorem add_tangent_alongDiffOn (hG : S.IsSpacetimeGeodesic γ D)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) {f : ℝ → ℝ}
    (hf : ∀ s ∈ D, DifferentiableAt ℝ f s) :
    ∀ s ∈ D, AlongDiffAt γ (fun r => V r + f r • vel γ r) s := by
  intro s hs
  have hk := hG.parallel_vel S s hs
  have hfk : AlongDiffAt γ (fun r => f r • vel (E := E) γ r) s := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact (hf s hs).smul hk.1
  exact AlongDiffAt.add (hV s hs) hfk

theorem nullScreenSection_add_tangent
    (hk : ∀ s ∈ D, S.gA γ (vel γ) (vel γ) s = 0)
    (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0) (f : ℝ → ℝ) (s : D) :
    S.nullScreenSection γ D (fun r => V r + f r • vel γ r)
      (add_tangent_perpOn hk hp f) s = S.nullScreenSection γ D V hp s :=
  NullScreenQuotient.mk_addTangent _ _ (hk s s.property)
    (S.perpSectionValue γ D V hp s) (f s)

/-- Both sides are derivatives of actual whole fields, in the same actual fiber. -/
theorem nullScreenCovDA_add_tangent (hG : S.IsSpacetimeGeodesic γ D)
    (hk : ∀ s ∈ D, S.gA γ (vel γ) (vel γ) s = 0)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    {f : ℝ → ℝ} (hf : ∀ s ∈ D, DifferentiableAt ℝ f s) (s : D) :
    S.nullScreenCovDA γ D hG (fun r => V r + f r • vel γ r)
      (add_tangent_alongDiffOn hG hV hf) (add_tangent_perpOn hk hp f) s =
      S.nullScreenCovDA γ D hG V hV hp s := by
  let v := S.perpCovDAValue γ D hG V hV hp s
  let b := (S.met (γ s)).g (chartAt E (γ s) (γ s))
  let k := vel (E := E) γ s
  have hpoint : S.perpCovDAValue γ D hG (fun r => V r + f r • vel γ r)
      (add_tangent_alongDiffOn hG hV hf) (add_tangent_perpOn hk hp f) s =
      NullScreenQuotient.addTangent b k (hk s s.property) v (deriv f s) := by
    apply Subtype.ext
    exact covDA_add_tangent hG s.property (hV s s.property) (hf s s.property)
  change (Submodule.Quotient.mk (S.perpCovDAValue γ D hG _ _ _ s) : S.nullScreen γ s) =
    Submodule.Quotient.mk v
  rw [hpoint]
  exact NullScreenQuotient.mk_addTangent b k (hk s s.property) v (deriv f s)

/-- Actual coordinate projection of the value of the quotient section. -/
theorem nullScreenSection_coordinate {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e D) (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0)
    (s : D) (i : Fin 2) :
    NullScreenQuotient.coordinateLift ((S.met (γ s)).g (chartAt E (γ s) (γ s)))
      (vel γ s) (fun j => e j s) ((S.met (γ s)).isSymmForm_g (S.met_mem_U (γ s)))
      (hF.perp_k s s.property) (S.nullScreenSection γ D V hp s) i = S.gA γ (e i) V s := rfl

/-- The genuine projected covariant derivative is the derivative of actual frame coordinates. -/
theorem nullScreenCovDA_coordinate {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e D) (hV : ∀ r ∈ D, AlongDiffAt γ V r)
    (hp : ∀ r ∈ D, S.gA γ (vel γ) V r = 0) (s : D) (i : Fin 2) :
    NullScreenQuotient.coordinateLift ((S.met (γ s)).g (chartAt E (γ s) (γ s)))
      (vel γ s) (fun j => e j s) ((S.met (γ s)).isSymmForm_g (S.met_mem_U (γ s)))
      (hF.perp_k s s.property) (S.nullScreenCovDA γ D hF.geod V hV hp s) i =
      deriv (S.gA γ (e i) V) s := by
  change S.gA γ (e i) (S.covDA γ V) s = deriv (S.gA γ (e i) V) s
  exact (hasDerivAt_screen_coordinate hF s.property (hV s s.property) i).deriv.symm

end LorentzSpacetimeC2
end SingularityLab.Geometry
