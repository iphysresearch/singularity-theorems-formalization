import SingularityLab.Geometry.C2ConjAlong
import SingularityLab.Geometry.LorentzFrameAlg

/-!
# SG-24 §4.4: the broken-Jacobi negative index (actual `gA`/`covDA`/`riemA` integrals)

`W = φ P` with the explicit bump `φ` and the actual parallel field `P`, `P(t₁) = −D_tJ(t₁)`.
Pointwise algebra of the same actual index density (linearity of `covDA`, of the curvature in
its first slot, metric symmetry and the `C²` tidal symmetry `g(u, R(v,T)T) = g(v, R(u,T)T)`),
and two fundamental-theorem integrations of `t ↦ g(D_tJ, J)` and `t ↦ g(D_tJ, W)` whose
derivatives come from the SG-20 product rule and the actual Jacobi equation.  Integrability of
every index density is read off the SG-23 general root `radialSecondVariation` (the bilinear
density by polarization), not assumed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem rep_fsmul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (f : ℝ → ℝ) (V : ℝ → E) :
    rep e γ (fun t => f t • V t) = fun t => f t • rep e γ V t :=
  funext fun s => by simp only [rep, map_smul]

theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]

theorem c1Along_fsmul {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hV : C1Along γ V I) : C1Along γ (fun t => f t • V t) I := fun t ht => by
  rw [rep_fsmul]
  exact hf.contDiffAt.smul (hV t ht)

theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)

theorem c1Along_smul {γ : ℝ → X} {I : Set ℝ} {W : ℝ → E} (hW : C1Along γ W I) (ε : ℝ) :
    C1Along γ (fun t => ε • W t) I := c1Along_fsmul contDiff_const hW

theorem C1Along.alongDiffAt {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (hV : C1Along γ V I) {t : ℝ}
    (ht : t ∈ I) : AlongDiffAt γ V t :=
  (hV t ht).differentiableAt (by norm_num)

theorem contDiff_conjBump (t₀ t₁ b : ℝ) : ContDiff ℝ 1 (conjBump t₀ t₁ b) := by
  unfold conjBump
  fun_prop

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

/-- Product rule for the actual covariant derivative with a scalar function. -/
theorem covDA_fsmul {f : ℝ → ℝ} {V : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hV : AlongDiffAt γ V t) :
    S.covDA γ (fun r => f r • V r) t = deriv f t • V t + f t • S.covDA γ V t := by
  simp only [covDA, LorentzMetricC2.covD, rep_fsmul]
  rw [(hf.hasDerivAt.fun_smul (show DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t from hV).hasDerivAt).deriv,
    rep_chartAt, map_smul, smul_add]
  abel

theorem riemA_add_smul {V W : ℝ → E} {t : ℝ} (ε : ℝ) :
    S.riemA γ (fun r => V r + ε • W r) (vel γ) (vel γ) t =
      S.riemA γ V (vel γ) (vel γ) t + ε • S.riemA γ W (vel γ) (vel γ) t := by
  show (S.met (γ t)).riemOp _ _ _ (V t + ε • W t) =
    (S.met (γ t)).riemOp _ _ _ (V t) + ε • (S.met (γ t)).riemOp _ _ _ (W t)
  rw [map_add, map_smul]

theorem riemA_smul {W : ℝ → E} {t : ℝ} (ε : ℝ) :
    S.riemA γ (fun r => ε • W r) (vel γ) (vel γ) t = ε • S.riemA γ W (vel γ) (vel γ) t := by
  show (S.met (γ t)).riemOp _ _ _ (ε • W t) = ε • (S.met (γ t)).riemOp _ _ _ (W t)
  rw [map_smul]

/-- The bilinear index density `g(D_tV, D_tW) − g(R(V,γ')γ', W)`. -/
noncomputable def bilinDensity (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : ℝ :=
  S.gA γ (S.covDA γ V) (S.covDA γ W) t - S.gA γ (S.riemA γ V (vel γ) (vel γ)) W t

/-- **Quadratic expansion of the actual index density.** -/
theorem indexDensity_add_smul {V W : ℝ → E} {t : ℝ} (hV : AlongDiffAt γ V t)
    (hW : AlongDiffAt γ W t) (ε : ℝ) :
    S.indexDensity γ (fun r => V r + ε • W r) t =
      S.indexDensity γ V t + 2 * ε * S.bilinDensity γ V W t + ε ^ 2 * S.indexDensity γ W t := by
  have hfun : (fun r => V r + ε • W r) = V + ε • W := rfl
  have hD : S.covDA γ (fun r => V r + ε • W r) t = S.covDA γ V t + ε • S.covDA γ W t := by
    rw [hfun, S.covDA_add hV (AlongDiffAt.smul ε hW), S.covDA_smul ε hW]
  have hx := S.met_mem_U (γ t)
  have s1 := (S.met (γ t)).symm hx (S.covDA γ W t) (S.covDA γ V t)
  have s2 : (S.met (γ t)).g (chartAt E (γ t) (γ t)) (S.riemA γ W (vel γ) (vel γ) t) (V t) =
      (S.met (γ t)).g (chartAt E (γ t) (γ t)) (S.riemA γ V (vel γ) (vel γ) t) (W t) := by
    rw [(S.met (γ t)).symm hx, (S.met (γ t)).symm hx _ (W t)]
    exact ((S.met (γ t)).tidal_form_symm hx (V t) (W t) _).trans rfl
  simp only [indexDensity, bilinDensity, gA, hD, S.riemA_add_smul ε, map_add, map_smul,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination ε * s1 - ε * s2

theorem indexDensity_smul {W : ℝ → E} {t : ℝ} (hW : AlongDiffAt γ W t) (ε : ℝ) :
    S.indexDensity γ (fun r => ε • W r) t = ε ^ 2 * S.indexDensity γ W t := by
  have hfun : (fun r => ε • W r) = ε • W := rfl
  have hD : S.covDA γ (fun r => ε • W r) t = ε • S.covDA γ W t := by
    rw [hfun, S.covDA_smul ε hW]
  simp only [indexDensity, gA, hD, S.riemA_smul ε, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Integrability of the actual index density (read off the SG-23 general root). -/
theorem indexDensity_intervalIntegrable (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : C1Along γ V I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    IntervalIntegrable (S.indexDensity γ V) volume a b := by
  obtain ⟨η, L, R, -, -, -, -, -, -, hE, -⟩ := radialSecondVariation S γ I V a b hγ hab habI hV
  exact hE.2.2.2.2.2.1

/-- Integrability of the bilinear density by polarization. -/
theorem bilinDensity_intervalIntegrable (hγ : S.IsSpacetimeGeodesic γ I) {V W : ℝ → E}
    (hV : C1Along γ V I) (hW : C1Along γ W I) {a b : ℝ} (hab : a < b) (habI : Icc a b ⊆ I) :
    IntervalIntegrable (S.bilinDensity γ V W) volume a b := by
  have h1 := S.indexDensity_intervalIntegrable hγ (c1Along_add_smul hV hW 1) hab habI
  have h2 := S.indexDensity_intervalIntegrable hγ hV hab habI
  have h3 := S.indexDensity_intervalIntegrable hγ hW hab habI
  have h := ((h1.sub h2).sub h3).const_mul (1 / 2)
  refine (intervalIntegrable_congr fun t ht => ?_).1 h
  have htI : t ∈ I := habI (by rw [uIoc_of_le hab.le] at ht; exact Ioc_subset_Icc_self ht)
  have := S.indexDensity_add_smul (hV.alongDiffAt htI) (hW.alongDiffAt htI) 1
  simp only [this]
  ring

/-- `t ↦ g(D_tJ, W)` has derivative the bilinear density (actual Jacobi equation). -/
theorem hasDerivAt_gA_covDA_jacobi (hγ : S.IsSpacetimeGeodesic γ I) {J W : ℝ → E} {t : ℝ}
    (htI : t ∈ I) (hJ : S.JacobiAt γ J t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S htI) hJ.1.2 hW
  have heq := eq_neg_of_add_eq_zero_left hJ.2
  refine h.congr_deriv ?_
  simp only [bilinDensity, gA, heq, map_neg, _root_.neg_apply]
  ring

end LorentzSpacetimeC2

open LorentzSpacetimeC2 in
/-- **SG-24 §4.4 target**: the explicit broken-Jacobi construction has total index
`−2εα + ε²β`, negative for `ε = α/(|β|+1)`. -/
theorem brokenJacobiIndex : SG24Spec.BrokenJacobiIndex (E := E) (X := X) := by
  intro S γ I t₀ t₁ b J P hγ ht₀ hb h01 h1b hJ hJ0 hP0 hJ1 hT hP hPt
  have hIcc : Icc t₀ b ⊆ I := hγ.2.1.Icc_subset ht₀ hb
  have ht₁ : t₁ ∈ I := hIcc ⟨h01.le, h1b.le⟩
  obtain ⟨horth, hne, hαf⟩ := S.conjugate_orthogonal hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1
  have hα := hαf hT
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
