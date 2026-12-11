import SingularityLab.Geometry.C2NullScreenSectionGauge

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {l : ℝ → E} {e : Fin 2 → ℝ → E} {V W : ℝ → E}

/-- Recover a differentiable gauge explicitly, instead of choosing pointwise scalars. -/
def nullSectionGaugeCoefficient (S : LorentzSpacetimeC2 E X) (γ : ℝ → X)
    (l V W : ℝ → E) (s : ℝ) : ℝ := S.gA γ l V s - S.gA γ l W s

theorem nullSectionGaugeCoefficient_differentiable
    (hF : S.IsNullFrameAlong γ l e D)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) (hW : ∀ s ∈ D, AlongDiffAt γ W s)
    {s : ℝ} (hs : s ∈ D) :
    DifferentiableAt ℝ (S.nullSectionGaugeCoefficient γ l V W) s := by
  have hv := S.hasDerivAt_gA (hF.geod.curveDiffAt S hs) (hF.parallel_l s hs).1 (hV s hs)
  have hw := S.hasDerivAt_gA (hF.geod.curveDiffAt S hs) (hF.parallel_l s hs).1 (hW s hs)
  exact (hv.sub hw).differentiableAt

theorem nullSectionGaugeCoefficient_represents
    (hF : S.IsNullFrameAlong γ l e D)
    (hpV : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (hpW : ∀ s ∈ D, S.gA γ (vel γ) W s = 0)
    (heq : ∀ s : D, S.nullScreenSection γ D V hpV s = S.nullScreenSection γ D W hpW s)
    {s : ℝ} (hs : s ∈ D) :
    W s = V s + S.nullSectionGaugeCoefficient γ l V W s • vel γ s := by
  let b := (S.met (γ s)).g (chartAt E (γ s) (γ s))
  let k := vel (E := E) γ s
  let v : NullScreenQuotient.Perp b k := S.perpSectionValue γ D V hpV ⟨s, hs⟩
  let w : NullScreenQuotient.Perp b k := S.perpSectionValue γ D W hpW ⟨s, hs⟩
  have hmk : (Submodule.Quotient.mk v : NullScreenQuotient.Screen b k) =
      Submodule.Quotient.mk w := heq ⟨s, hs⟩
  have hRay := (Submodule.Quotient.eq (NullScreenQuotient.Ray b k)).mp hmk
  obtain ⟨c, hc⟩ := (NullScreenQuotient.mem_ray_iff b k (v-w)).mp hRay
  have hcE : c • vel γ s = V s - W s := hc
  have hlk : b (l s) (vel γ s) = -1 := by
    change (S.met (γ s)).g (chartAt E (γ s) (γ s)) (l s) (vel γ s) = -1
    rw [(S.met (γ s)).symm (S.met_mem_U (γ s))]
    exact hF.cross s hs
  have hf : S.nullSectionGaugeCoefficient γ l V W s = -c := by
    have hh := congrArg (b (l s)) hcE
    simp only [map_smul, map_sub, smul_eq_mul, hlk] at hh
    change b (l s) (V s) - b (l s) (W s) = -c
    linarith
  rw [hf, neg_smul, hcE]
  abel

/-- Actual whole-section quotient equality implies equality of actual quotient derivatives. -/
theorem nullScreenCovDA_congr_of_section_eq
    (hF : S.IsNullFrameAlong γ l e D)
    (hV : ∀ s ∈ D, AlongDiffAt γ V s) (hW : ∀ s ∈ D, AlongDiffAt γ W s)
    (hpV : ∀ s ∈ D, S.gA γ (vel γ) V s = 0)
    (hpW : ∀ s ∈ D, S.gA γ (vel γ) W s = 0)
    (heq : ∀ s : D, S.nullScreenSection γ D V hpV s = S.nullScreenSection γ D W hpW s) :
    ∀ s : D, S.nullScreenCovDA γ D hF.geod V hV hpV s =
      S.nullScreenCovDA γ D hF.geod W hW hpW s := by
  let f := S.nullSectionGaugeCoefficient γ l V W
  have hf : ∀ s ∈ D, DifferentiableAt ℝ f s :=
    fun s hs => nullSectionGaugeCoefficient_differentiable hF hV hW hs
  have hrep : ∀ s ∈ D, W s = V s + f s • vel γ s :=
    fun s hs => nullSectionGaugeCoefficient_represents hF hpV hpW heq hs
  intro s
  have hWgerm : W =ᶠ[𝓝 (s:ℝ)] (fun r => V r + f r • vel γ r) := by
    filter_upwards [hF.geod.1.mem_nhds s.property] with r hr
    exact hrep r hr
  have hWgauge : S.nullScreenCovDA γ D hF.geod W hW hpW s =
      S.nullScreenCovDA γ D hF.geod (fun r => V r + f r • vel γ r)
        (add_tangent_alongDiffOn hF.geod hV hf) (add_tangent_perpOn hF.null hpV f) s := by
    unfold nullScreenCovDA
    congr 1
    apply Subtype.ext
    change S.covDA γ W s = S.covDA γ (fun r => V r + f r • vel γ r) s
    exact S.covDA_congr hWgerm
  exact (hWgauge.trans (nullScreenCovDA_add_tangent hF.geod hF.null hV hpV hf s)).symm

end SingularityLab.Geometry.LorentzSpacetimeC2
