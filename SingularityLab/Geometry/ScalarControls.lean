import SingularityLab.Geometry.ScalarHessian
import SingularityLab.Geometry.MatterControls
import SingularityLab.Geometry.ScalarHP

/-!
# SG-11 D: two real systems and one negative control

1. **`q = 2` plane wave, `φ(u,v,x,y) = u`, `U ≡ 0`, `κ = 2`, `Λ = 0`.**  The scalar `φ` is a real
   smooth function with `dφ = du`, so `n_g(dφ) = du(g⁻¹du) = 0` and the potential stress is
   `du ⊗ du = qTwoT`; this is a *non-trivial* gradient, verified through the real `fderiv`.  The full
   scalar EFE transports from `qTwo_EFE`, and the Klein–Gordon equation holds with the **real**
   `Γ` (`Γᵘ = 0`, so no second derivative survives).  Along `γN` we get `(φ∘γN)′ = 1`, flux `1` and
   `Ric = 2`.  `γN` stays complete and the space-time is not causally generic: nothing is claimed
   about the whole light cone, incompleteness, or layers 2b/3.
2. **Minkowski, `φ ≡ 0`, `U ≡ −1`, `κ = Λ = 1`.**  `dφ = 0`, `n = 0`, `T = g`; the full EFE holds,
   and KG holds (`U′ = 0` and `box 0 = 0`).  The unit-timelike kernel is `κ(0 − (−1)) − 1 = 0`,
   which checks the **signs of both the potential and `Λ`**.  It is an algebraic model: no matter
   energy condition is claimed.
3. **Negative control**: the same Minkowski data with `U ≡ +1` does **not** satisfy the full scalar
   EFE.  The residual is computed on the real vector `e₀` (`g(e₀,e₀) = −1`, so the equation would
   read `−1 = +1`), not merely `1 ≠ −1` numerically.

Neither correct control is set up by reading `T` off the target equation: both use the independent
construction `potentialStressOf` and the independently given forms `qTwoT`/`minkowskiT`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Minkowski PlaneWave

/-! ### The two scalar fields on `E4` -/

/-- **`φ(u,v,x,y) = u`**: the coordinate function, a genuine smooth scalar with `dφ = du`. -/
noncomputable def phiU : ScalarField (E := E4) (X := E4) where
  toFun := fun z => z 0
  smooth := fun e he => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    simpa [ContinuousLinearMap.proj] using
      (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffOn

/-- **`φ ≡ 0`**: the constant zero scalar. -/
noncomputable def phiZero : ScalarField (E := E4) (X := E4) where
  toFun := fun _ => 0
  smooth := fun e he => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    simpa using contDiffOn_const (c := (0 : ℝ)) (s := (univ : Set E4))

/-- The zero potential. -/
def UZero : ℝ → ℝ := fun _ => 0
/-- The potential `U ≡ −1`. -/
def UMinusOne : ℝ → ℝ := fun _ => -1
/-- The potential `U ≡ +1` (negative control). -/
def UPlusOne : ℝ → ℝ := fun _ => 1

@[simp] theorem UZero_apply (u : ℝ) : UZero u = 0 := rfl
@[simp] theorem UMinusOne_apply (u : ℝ) : UMinusOne u = -1 := rfl
@[simp] theorem UPlusOne_apply (u : ℝ) : UPlusOne u = 1 := rfl

theorem deriv_UZero (u : ℝ) : deriv UZero u = 0 := deriv_const u 0
theorem deriv_UMinusOne (u : ℝ) : deriv UMinusOne u = 0 := deriv_const u (-1)
theorem deriv_UPlusOne (u : ℝ) : deriv UPlusOne u = 0 := deriv_const u 1

/-! ### Derivatives of the two scalars -/

/-- The differential of `φ(u,v,x,y) = u` is `du`. -/
theorem phiU_dform (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    phiU.dform e y = (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) := by
  obtain rfl := chartedSpaceSelf_atlas.1 he
  have h : phiU.chartRep (OpenPartialHomeomorph.refl E4) = fun z : E4 => z 0 := rfl
  have hclm : (fun z : E4 => z 0) = (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) := rfl
  rw [ScalarField.dform, h, hclm, ContinuousLinearMap.fderiv]

/-- The differential of `φ ≡ 0` is zero. -/
theorem phiZero_dform (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    phiZero.dform e y = 0 := by
  obtain rfl := chartedSpaceSelf_atlas.1 he
  have h : phiZero.chartRep (OpenPartialHomeomorph.refl E4) = fun _ : E4 => (0 : ℝ) := rfl
  rw [ScalarField.dform, h]
  have : (fun _ : E4 => (0 : ℝ)) = Function.const E4 0 := rfl
  rw [this, fderiv_const]
  rfl

/-! ### Control 1: `q = 2` plane wave, `φ = u`, `U ≡ 0`, `κ = 2`, `Λ = 0` -/

/-- `n_g(du) = du(g⁻¹ du) = 0` for the actual plane-wave metric. -/
theorem covectNorm_proj0_qTwo (y : E4) :
    LorentzMetric.covectNorm ((metric qTwo contDiff_qTwo).g y)
      (ContinuousLinearMap.proj (0 : Fin 4)) = 0 := by
  have h : LorentzMetric.rankOne (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) = cf 0 0 := rfl
  rw [LorentzMetric.covectNorm, h]
  exact qTwo_traceG_du y

/-- The potential stress of `φ = u`, `U ≡ 0` is exactly `du ⊗ du = qTwoT`. -/
theorem phiU_scalarStress_chart (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4)
    (y : E4) :
    pw.scalarStressChart phiU UZero e he y = cf 0 0 := by
  have hmetric : pw.metric e he = metric qTwo contDiff_qTwo := rfl
  have hcf : cf (0 : Fin 4) 0 = LorentzMetric.rankOne
      (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) := rfl
  simp only [LorentzSpacetime.scalarStressChart, hmetric, phiU_dform e he y, UZero_apply,
    LorentzMetric.potentialStressOf, covectNorm_proj0_qTwo, hcf]
  ext v w
  simp

/-- Pointwise equality of the scalar stress with `qTwoT` in every chart. -/
theorem phiU_scalarStress_eq_qTwoT (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4)
    (y : E4) : (pw.scalarStress phiU UZero).T e he y = qTwoT.T e he y := by
  have hy : y ∈ (pw.metric e he).U := Set.mem_univ y
  rw [LorentzSpacetime.scalarStress_chart_eq phiU UZero e he hy,
    phiU_scalarStress_chart e he y]
  rfl

/-- **Full scalar EFE** for `φ = u`, `U ≡ 0`, `κ = 2`, `Λ = 0` on the actual plane wave. -/
theorem phiU_scalarEFE : pw.ScalarEinsteinEquation phiU UZero 2 0 := by
  intro e he y hy v w
  rw [phiU_scalarStress_eq_qTwoT e he y]
  exact qTwo_EFE e he y hy v w

/-- The chart Hessian of `φ = u` vanishes: `Γᵘ = 0` kills the connection term. -/
theorem phiU_hessChart_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4)
    (y : E4) : pw.hessChart phiU e he y = 0 := by
  have hmetric : pw.metric e he = metric qTwo contDiff_qTwo := rfl
  ext v w
  rw [LorentzSpacetime.hessChart_apply]
  have hrep : phiU.chartRep e = (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) := by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    rfl
  have hD2 : fderiv ℝ (fderiv ℝ (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ)) y = 0 := by
    have h1 : fderiv ℝ (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) =
        Function.const E4 (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) := by
      funext x
      exact ContinuousLinearMap.fderiv _
    rw [h1, fderiv_const]
    simp
  rw [hrep, hD2, phiU_dform e he y, hmetric]
  simp only [zero_apply, ContinuousLinearMap.proj_apply]
  rw [Γ_apply_zero contDiff_qTwo y v w]
  ring

/-- The wave operator of `φ = u` vanishes along the plane wave. -/
theorem phiU_box_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    pw.boxChart phiU e he y = 0 := by
  simp only [LorentzSpacetime.boxChart, phiU_hessChart_zero e he y, LorentzMetric.traceG_zero]

/-- **Klein–Gordon holds for the `q = 2` control** with the real `Γ` and `U′ = 0`. -/
theorem phiU_KG : pw.KleinGordon phiU UZero := by
  intro e he y hy
  rw [phiU_box_zero e he y, deriv_UZero]

/-- The complete Einstein–Klein–Gordon system for the `q = 2` control. -/
theorem phiU_EinsteinKG : pw.EinsteinKGSystem phiU UZero 2 0 :=
  ⟨phiU_scalarEFE, phiU_KG⟩

/-- Along `γN`, `(φ ∘ γN)′ = 1`: a non-trivial gradient. -/
theorem phiU_deriv_gamN (t : ℝ) : deriv (fun s => phiU.toFun (gamN s)) t = 1 := by
  have h := pw.scalarDeriv_geodesic phiU (isMaximal_gamN contDiff_qTwo).1 t
  rw [vel_gamN, phiU_dform (chartAt E4 (gamN t)) (chart_mem_atlas E4 (gamN t))] at h
  rw [h]
  simp [vN]

/-- The scalar flux along `γN` is `1`, and `κ · flux = 2 = Ric`. -/
theorem phiU_flux_eq_one (t : ℝ) :
    LorentzSpacetime.fluxT (pw.scalarStress phiU UZero) gamN t = 1 := by
  rw [LorentzSpacetime.fluxT_scalarStress_null (S := pw) phiU UZero
    (fun t => (gamN_null contDiff_qTwo t).2.1) t]
  have hφ : (phiU.dform (chartAt E4 (gamN t)) (chartAt E4 (gamN t) (gamN t)))
      (vel gamN t) = 1 := by
    rw [phiU_dform (chartAt E4 (gamN t)) (chart_mem_atlas E4 (gamN t)), vel_gamN]
    simp [vN]
  rw [hφ]
  norm_num

/-- `Ric(γN', γN') = 2` and the scalar contraction identity is consistent. -/
theorem phiU_ricA_eq_two (t : ℝ) : pw.ricA gamN t = 2 := ricA_gamN_two t

/-- Scope: `γN` is a complete maximal future null geodesic and the space-time is not causally
generic.  Nothing is claimed about the whole light cone, incompleteness, or layers 2b/3. -/
theorem phiU_control_scope :
    pw.IsMaximalSpacetimeGeodesic gamN univ ∧ (∀ t, pw.CCone (gamN t) (vel gamN t)) ∧
      ¬ pw.CausalGeneric :=
  ⟨isMaximal_gamN contDiff_qTwo, fun t => (gamN_null contDiff_qTwo t).1,
    not_causalGeneric contDiff_qTwo⟩

/-! ### Control 2: Minkowski, `φ ≡ 0`, `U ≡ −1`, `κ = Λ = 1` -/

/-- The metric norm of the zero covector vanishes. -/
theorem covectNorm_zero (G : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    LorentzMetric.covectNorm G (0 : E4 →L[ℝ] ℝ) = 0 := by
  simp [LorentzMetric.covectNorm, LorentzMetric.rankOne, LorentzMetric.formTrace]

/-- The Minkowski chart metric is `eta`. -/
theorem mink_chart_metric (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    (minkowskiSpacetime.metric e he).g y = eta := rfl

/-- The second derivative of the zero scalar vanishes. -/
theorem phiZero_fderiv_fderiv (e : OpenPartialHomeomorph E4 E4) (y : E4) :
    fderiv ℝ (fderiv ℝ (phiZero.chartRep e)) y = 0 := by
  have hrep : phiZero.chartRep e = Function.const E4 (0 : ℝ) := rfl
  rw [hrep, fderiv_const]
  simp

/-- The chart Hessian of the zero scalar vanishes. -/
theorem phiZero_hessChart_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    minkowskiSpacetime.hessChart phiZero e he y = 0 := by
  ext v w
  rw [LorentzSpacetime.hessChart_apply, phiZero_fderiv_fderiv e y, phiZero_dform e he y]
  simp

/-- The potential stress of `φ ≡ 0`, `U ≡ −1` is `η = minkowskiT`. -/
theorem phiZero_scalarStress_chart (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4)
    (y : E4) : (minkowskiSpacetime.scalarStressChart phiZero UMinusOne e he y) = eta := by
  have hcf : eta = LorentzMetric.potentialStressOf eta (0 : E4 →L[ℝ] ℝ) (-1) := by
    ext v w
    simp [LorentzMetric.potentialStressOf_apply, covectNorm_zero]
  simp only [LorentzSpacetime.scalarStressChart, mink_chart_metric, phiZero_dform e he y,
    UMinusOne_apply]
  exact hcf.symm

/-- Pointwise equality of the Minkowski control stress with `minkowskiT`. -/
theorem phiZero_scalarStress_eq_minkowskiT (e : OpenPartialHomeomorph E4 E4)
    (he : e ∈ atlas E4 E4) (y : E4) :
    (minkowskiSpacetime.scalarStress phiZero UMinusOne).T e he y = minkowskiT.T e he y := by
  have hy : y ∈ (minkowskiSpacetime.metric e he).U := Set.mem_univ y
  rw [LorentzSpacetime.scalarStress_chart_eq phiZero UMinusOne e he hy,
    phiZero_scalarStress_chart e he y]
  rfl

/-- **Full scalar EFE** for Minkowski, `φ ≡ 0`, `U ≡ −1`, `κ = Λ = 1`. -/
theorem phiZero_scalarEFE :
    minkowskiSpacetime.ScalarEinsteinEquation phiZero UMinusOne 1 1 := by
  intro e he y hy v w
  rw [phiZero_scalarStress_eq_minkowskiT e he y]
  exact minkowski_EFE_gT e he y hy v w

/-- The wave operator of `φ ≡ 0` vanishes. -/
theorem phiZero_box_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    minkowskiSpacetime.boxChart phiZero e he y = 0 := by
  simp only [LorentzSpacetime.boxChart, phiZero_hessChart_zero e he y, LorentzMetric.traceG_zero]

/-- **Klein–Gordon holds** for the Minkowski control (`U′ = 0`, `box 0 = 0`). -/
theorem phiZero_KG : minkowskiSpacetime.KleinGordon phiZero UMinusOne := by
  intro e he y hy
  rw [phiZero_box_zero e he y, deriv_UMinusOne]

/-- The complete Einstein–Klein–Gordon system for the Minkowski control. -/
theorem phiZero_EinsteinKG :
    minkowskiSpacetime.EinsteinKGSystem phiZero UMinusOne 1 1 :=
  ⟨phiZero_scalarEFE, phiZero_KG⟩

/-- The unit-timelike kernel `κ((dφ u)² − U(φ)) − Λ = 1·(0 − (−1)) − 1 = 0`: the signs of the
potential and of `Λ` are checked. -/
theorem phiZero_timelike_kernel (u : E4) :
    (1 : ℝ) * (((phiZero.dform (chartAt E4 (0 : E4)) (chartAt E4 (0 : E4) 0)) u) ^ 2 -
      UMinusOne (phiZero.toFun 0)) - 1 = 0 := by
  rw [phiZero_dform (chartAt E4 (0 : E4)) (chart_mem_atlas E4 0)]
  simp [UMinusOne_apply, phiZero]

/-! ### Control 3: the sign/dropped-term negative control -/

/-- With `U ≡ +1` the potential stress is `−η`, **not** `minkowskiT`. -/
theorem phiZero_scalarStress_chart_UPlusOne (e : OpenPartialHomeomorph E4 E4)
    (he : e ∈ atlas E4 E4) (y : E4) :
    minkowskiSpacetime.scalarStressChart phiZero UPlusOne e he y = -eta := by
  have hcf : (-eta) = LorentzMetric.potentialStressOf eta (0 : E4 →L[ℝ] ℝ) 1 := by
    ext v w
    simp [LorentzMetric.potentialStressOf_apply, covectNorm_zero]
  simp only [LorentzSpacetime.scalarStressChart, mink_chart_metric, phiZero_dform e he y,
    UPlusOne_apply]
  exact hcf.symm

/-- **The negative control**: with `U ≡ +1` the full scalar EFE fails on the actual vector `e₀`,
where `g(e₀,e₀) = −1`, so the equation would force `−1 = +1`.  The residual is computed with the
real metric, the real Ricci tensor and the real `T`; it is not a bare `1 ≠ −1`. -/
theorem phiZero_UPlusOne_EFE_fails :
    ¬ minkowskiSpacetime.ScalarEinsteinEquation phiZero UPlusOne 1 1 := by
  intro h
  have hmem : (OpenPartialHomeomorph.refl E4) ∈ atlas E4 E4 := chartedSpaceSelf_atlas.2 rfl
  have hy : (0 : E4) ∈ (minkowskiSpacetime.metric (OpenPartialHomeomorph.refl E4) hmem).U :=
    Set.mem_univ 0
  have hval := h (OpenPartialHomeomorph.refl E4) hmem (0 : E4) hy
    (Minkowski.ev 0) (Minkowski.ev 0)
  rw [LorentzSpacetime.scalarStress_chart_eq phiZero UPlusOne _ _ hy,
    phiZero_scalarStress_chart_UPlusOne] at hval
  have hric : (minkowskiSpacetime.metric (OpenPartialHomeomorph.refl E4) hmem).ricci 0
      (Minkowski.ev 0) (Minkowski.ev 0) = 0 := minkowski_ricci 0 _ _
  have hscal : minkowskiSpacetime.chartScal (OpenPartialHomeomorph.refl E4) hmem 0 = 0 :=
    minkowski_chartScal_zero _ _ 0
  have hg : (minkowskiSpacetime.metric (OpenPartialHomeomorph.refl E4) hmem).g 0
      (Minkowski.ev 0) (Minkowski.ev 0) = -1 := by
    show eta (Minkowski.ev 0) (Minkowski.ev 0) = -1
    rw [Minkowski.eta_ev]
    norm_num [Minkowski.sgn]
  have hEta : eta (Minkowski.ev 0) (Minkowski.ev 0) = -1 := by
    rw [Minkowski.eta_ev]
    norm_num [Minkowski.sgn]
  rw [hric, hscal, hg] at hval
  simp only [neg_apply, hEta] at hval
  norm_num at hval

/-- The residual `0 − 0 + (−1)·(−1) ≠ 1·(−1)` of the negative control, stated explicitly. -/
theorem phiZero_UPlusOne_residual :
    (0 : ℝ) - (0 : ℝ) / 2 * (-1) + 1 * (-1) ≠ 1 * ((1 : ℝ) * (1 : ℝ)) := by norm_num

end SingularityLab.Geometry