import SingularityLab.Geometry.C2NullCorr
import SingularityLab.Geometry.C2ConjMain


/-!
# SG-25 §5.1–5.3: null screen and the null broken-Jacobi index

* `tangent_jacobi`: `(μ(t − t₁)) γ′` is an actual `C²` Jacobi field with `D_t = μ γ′`.
* `nullConjugateScreen`: along a null geodesic (non-zero null at one point), a conjugate witness
  `J` has `D_tJ(t₁) ≠ 0` **and** `D_tJ(t₁) ∉ span γ′(t₁)` (subtract the tangential Jacobi field
  and use double-initial-value uniqueness with `J(t₀) = 0`, `γ′ ≠ 0`), hence the null screen
  positivity `α = g(D_tJ, D_tJ)(t₁) > 0` (pointwise Lorentz algebra `pos_of_perp_null_not_mem`).
  "Non-zero and orthogonal to a null vector" alone is not used as positivity.
* `nullBrokenIndex`: the SG-24 broken-field algebra/IBP with `α > 0` supplied by the null screen
  (no timelike hypothesis); the proof text after the `α` step is the SG-24 one (extracted from the
  frozen `C2ConjIndex`, which is unchanged).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

/-- The tangential field `(μ(t − t₁)) γ′` is an actual Jacobi field with `D_t = μ γ′`. -/
theorem tangent_jacobi (hγ : S.IsSpacetimeGeodesic γ I) (μ t₁ : ℝ) :
    S.IsJacobiAlong γ (fun t => (μ * (t - t₁)) • vel γ t) I ∧
      ∀ t ∈ I, S.covDA γ (fun t => (μ * (t - t₁)) • vel γ t) t = μ • vel γ t := by
  have hvpar : S.IsParallelAlong γ (vel γ) I := fun t ht => hγ.parallel_vel S t ht
  have hf : ∀ t, HasDerivAt (fun r => μ * (r - t₁)) μ t := fun t => by
    simpa using ((hasDerivAt_id' t).sub_const t₁).const_mul μ
  have hcov : ∀ t ∈ I, S.covDA γ (fun t => (μ * (t - t₁)) • vel γ t) t = μ • vel γ t := by
    intro t ht
    rw [S.covDA_fsmul (f := fun r => μ * (r - t₁)) (hf t).differentiableAt (hvpar t ht).1,
      (hf t).deriv, (hvpar t ht).2, smul_zero, add_zero]
  have hcovev : ∀ t ∈ I, S.covDA γ (fun t => (μ * (t - t₁)) • vel γ t) =ᶠ[𝓝 t]
      fun r => μ • vel γ r := fun t ht => by
    filter_upwards [hγ.1.mem_nhds ht] with r hr using hcov r hr
  refine ⟨fun t ht => ⟨⟨?_, ?_⟩, ?_⟩, hcov⟩
  · show DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun r => (μ * (r - t₁)) • vel γ r)) t
    rw [rep_fsmul]
    exact (hf t).differentiableAt.smul (hvpar t ht).1
  · show DifferentiableAt ℝ
      (rep (chartAt E (γ t)) γ (S.covDA γ fun r => (μ * (r - t₁)) • vel γ r)) t
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (rep_congr (hcovev t ht))
    rw [rep_fsmul (f := fun _ => μ)]
    exact (differentiableAt_const μ).smul (hvpar t ht).1
  · rw [S.covDA_congr (hcovev t ht)]
    have h1 : S.covDA γ (fun r => μ • vel γ r) t = 0 := by
      show S.covDA γ (μ • vel γ) t = 0
      rw [S.covDA_smul μ (hvpar t ht).1, (hvpar t ht).2, smul_zero]
    have h2 : S.riemA γ (fun t => (μ * (t - t₁)) • vel γ t) (vel γ) (vel γ) t = 0 := by
      show S.riemA γ (fun r => (μ * (t - t₁)) • vel γ r) (vel γ) (vel γ) t = 0
      rw [S.riemA_smul]
      have h3 : S.riemA γ (vel γ) (vel γ) (vel γ) t = 0 :=
        (S.met (γ t)).riem_self (vel γ t) (vel γ t)
      rw [h3, smul_zero]
    rw [h1, h2, add_zero]

/-- **§5.1–5.2 null screen** (`NullConjugateScreen`). -/
theorem nullConjugateScreen : SG25Spec.NullConjugateScreen (E := E) (X := X) := by
  intro S γ I t₀ t₁ J hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1 hv0 hnull0
  have hvpar : S.IsParallelAlong γ (vel γ) I := fun t ht => hγ.parallel_vel S t ht
  have hnullI : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0 := fun t ht => by
    rw [S.gA_vel_parallel_eq hγ hvpar ht₀ ht, hnull0]
  have hz : S.IsParallelAlong γ (fun _ => (0 : E)) I := fun r hr =>
    ⟨(c1Along_zero_field (γ := γ) (I := I)).alongDiffAt hr, S.covDA_zero_field⟩
  have hneI : ∀ t ∈ I, vel (E := E) γ t ≠ 0 := by
    intro t ht h0
    exact hv0 (IsParallelAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hvpar hz ht h0 ht₀)
  obtain ⟨horth, hne, -⟩ := S.conjugate_orthogonal hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1
  have hspan : ∀ μ : ℝ, S.covDA γ J t₁ ≠ μ • vel γ t₁ := by
    intro μ hμ
    obtain ⟨hJt, hcovt⟩ := S.tangent_jacobi hγ μ t₁
    have hsub := IsJacobiAlong.eqOn₂ S hγ hγ.1 hγ.2.1 subset_rfl hJ hJt ht₁
      (by rw [hJ1, sub_self, mul_zero, zero_smul]) (by rw [hμ, hcovt t₁ ht₁])
    have h0 := (hsub ht₀).1
    rw [hJ0] at h0
    rcases smul_eq_zero.1 h0.symm with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact hne (by rw [hμ, h', zero_smul])
      · exact absurd h' (by linarith)
    · exact hneI t₀ ht₀ h
  refine ⟨fun t ht => ⟨hnullI t ht, hneI t ht⟩, horth, hne, hspan, ?_⟩
  exact ((S.met (γ t₁)).lorentz _ (S.met_mem_U (γ t₁))).pos_of_perp_null_not_mem
    (hnullI t₁ ht₁) (hneI t₁ ht₁) (horth t₁ ht₁).2 hspan

end LorentzSpacetimeC2

open LorentzSpacetimeC2 in
/-- **§5.3 null broken-Jacobi index** (`NullBrokenIndex`). -/
theorem nullBrokenIndex : SG25Spec.NullBrokenIndex (E := E) (X := X) := by
  intro S γ I t₀ t₁ b J P hγ ht₀ hb h01 h1b hJ hJ0 hP0 hJ1 hv0 hnull0 hP hPt
  have hIcc : Icc t₀ b ⊆ I := hγ.2.1.Icc_subset ht₀ hb
  have ht₁ : t₁ ∈ I := hIcc ⟨h01.le, h1b.le⟩
  obtain ⟨-, horth, hne, -, hα⟩ :=
    nullConjugateScreen S γ I t₀ t₁ J hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1 hv0 hnull0
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ with hα_def
  set W := conjCorrector P t₀ t₁ b with hW_def
  have hJC := S.c1Along_of_jacobi hγ hJ
  have hPC := S.c1Along_of_parallel hγ hP
  have hWC : C1Along γ W I := c1Along_fsmul (contDiff_conjBump t₀ t₁ b) hPC
  have hv := hγ.parallel_vel S
  -- `g(P, γ') = 0` on `I` (constant along the geodesic, zero at `t₁`)
  have hPv : ∀ t ∈ I, S.gA γ P (vel γ) t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ hP hv ht ht₁]
    show (S.met (γ t₁)).g _ (P t₁) (vel γ t₁) = 0
    rw [hPt, map_neg, _root_.neg_apply, (S.met (γ t₁)).symm (S.met_mem_U (γ t₁))]
    have := (horth t₁ ht₁).2
    simp only [gA] at this
    rw [this, neg_zero]
  have horthJ : ∀ t ∈ I, S.gA γ J (vel γ) t = 0 := fun t ht => by
    show (S.met (γ t)).g _ (J t) (vel γ t) = 0
    rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
    exact (horth t ht).1
  have horthW : ∀ t ∈ I, S.gA γ W (vel γ) t = 0 := fun t ht => by
    show (S.met (γ t)).g _ (conjBump t₀ t₁ b t • P t) (vel γ t) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    have := hPv t ht
    simp only [gA] at this
    rw [this, mul_zero]
  have hden : (t₁ - t₀) * (b - t₁) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hW0 : W t₀ = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hWb : W b = 0 := by simp [hW_def, conjCorrector, conjBump]
  have hW1 : W t₁ = P t₁ := by
    simp only [hW_def, conjCorrector, conjBump, div_self hden, one_smul]
  have hsub1 : Icc t₀ t₁ ⊆ I := fun t ht => hIcc ⟨ht.1, ht.2.trans h1b.le⟩
  have hsub2 : Icc t₁ b ⊆ I := fun t ht => hIcc ⟨h01.le.trans ht.1, ht.2⟩
  have hu1 : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le h01.le
  -- `I(J) = 0` on `[t₀, t₁]`
  have hIJ : S.indexForm γ J t₀ t₁ = 0 := by
    have hd : ∀ x ∈ uIcc t₀ t₁, HasDerivAt (S.gA γ (S.covDA γ J) J) (S.indexDensity γ J x) x :=
      fun x hx => by
        have hxI := hsub1 (by rwa [hu1] at hx)
        have := S.hasDerivAt_gA_covDA_jacobi hγ hxI (hJ x hxI) (hJC.alongDiffAt hxI)
        exact this
    show (∫ t in t₀..t₁, S.indexDensity γ J t) = 0
    rw [integral_eq_sub_of_hasDerivAt hd (S.indexDensity_intervalIntegrable hγ hJC h01 hsub1)]
    simp [gA, hJ0, hJ1]
  -- `B(J, W) = −α` on `[t₀, t₁]`
  have hB : S.indexBilin γ J W t₀ t₁ = -α := by
    have hd : ∀ x ∈ uIcc t₀ t₁, HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W x) x :=
      fun x hx => by
        have hxI := hsub1 (by rwa [hu1] at hx)
        exact S.hasDerivAt_gA_covDA_jacobi hγ hxI (hJ x hxI) (hWC.alongDiffAt hxI)
    show (∫ t in t₀..t₁, S.bilinDensity γ J W t) = -α
    rw [integral_eq_sub_of_hasDerivAt hd (S.bilinDensity_intervalIntegrable hγ hJC hWC h01 hsub1)]
    simp only [gA, hW0, hW1, hPt, map_zero, sub_zero, map_neg, hα_def]
  have hqJ := S.indexDensity_intervalIntegrable hγ hJC h01 hsub1
  have hqW := S.indexDensity_intervalIntegrable hγ hWC h01 hsub1
  have hbJW := S.bilinDensity_intervalIntegrable hγ hJC hWC h01 hsub1
  have hquad : ∀ ε : ℝ,
      S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ + S.indexForm γ (fun t => ε • W t) t₁ b =
        -2 * ε * α + ε ^ 2 * (S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b) := by
    intro ε
    have e1 : S.indexForm γ (fun t => J t + ε • W t) t₀ t₁ =
        S.indexForm γ J t₀ t₁ + 2 * ε * S.indexBilin γ J W t₀ t₁ +
          ε ^ 2 * S.indexForm γ W t₀ t₁ := by
      show (∫ t in t₀..t₁, S.indexDensity γ (fun t => J t + ε • W t) t) =
        (∫ t in t₀..t₁, S.indexDensity γ J t) + 2 * ε * (∫ t in t₀..t₁, S.bilinDensity γ J W t) +
          ε ^ 2 * (∫ t in t₀..t₁, S.indexDensity γ W t)
      rw [integral_congr (g := fun t => S.indexDensity γ J t + 2 * ε * S.bilinDensity γ J W t +
        ε ^ 2 * S.indexDensity γ W t) fun t ht => by
          have htI := hsub1 (by rwa [hu1] at ht)
          exact S.indexDensity_add_smul (hJC.alongDiffAt htI) (hWC.alongDiffAt htI) ε]
      rw [integral_add (hqJ.add (hbJW.const_mul (2 * ε))) (hqW.const_mul (ε ^ 2)),
        integral_add hqJ (hbJW.const_mul (2 * ε)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e2 : S.indexForm γ (fun t => ε • W t) t₁ b = ε ^ 2 * S.indexForm γ W t₁ b := by
      show (∫ t in t₁..b, S.indexDensity γ (fun t => ε • W t) t) =
        ε ^ 2 * (∫ t in t₁..b, S.indexDensity γ W t)
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t ht => ?_
      have htI := hsub2 (by rwa [uIcc_of_le h1b.le] at ht)
      exact S.indexDensity_smul (hWC.alongDiffAt htI) ε
    rw [e1, e2, hIJ, hB]
    ring
  set β := S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b with hβ_def
  have hεpos : 0 < conjEps α β := div_pos hα (by positivity)
  refine ⟨hα, hεpos, hJC, hPC, hWC, fun t ht => ⟨horthJ t ht, horthW t ht⟩, hW0, hWb, hW1, hIJ, hB,
    fun ε => ⟨hquad ε, fun hε => ?_⟩⟩
  rw [hε]
  have hden' : 0 < |β| + 1 := by positivity
  have hkey : conjEps α β * (|β| + 1) = α := div_mul_cancel₀ α hden'.ne'
  have hb' : β ≤ |β| := le_abs_self β
  have h1 : conjEps α β * |β| < α := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg (conjEps α β))]

end SingularityLab.Geometry
