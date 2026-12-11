import SingularityLab.Geometry.MatterBudgetHP
import SingularityLab.Geometry.PointBudgetControls

/-!
# SG-10 D: kinetic one-form bridge and four algebraic controls
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE Minkowski PlaneWave

/-! ### Kinetic one-form algebra -/

namespace LorentzMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : LorentzMetric E) {x : E}

/-- Trace of the rank-one form `ω ⊗ ω` against an invertible `G`: `ω (G⁻¹ ω)`. -/
theorem formTrace_rankOne (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) :
    formTrace G ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω) = ω (G.inverse ω) := by
  have h : (ContinuousLinearMap.toLinearMap
      (G.inverse ∘L (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω)) =
      (ω.toLinearMap).smulRight (G.inverse ω) := by
    ext v
    have hB : ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω) v = ω v • ω := by
      ext w; simp
    show G.inverse (((ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω) v) = ω v • G.inverse ω
    rw [hB, map_smul]
  unfold formTrace
  rw [h]
  exact LinearMap.trace_smulRight ω.toLinearMap (G.inverse ω)

/-- `n_gω = ω(g⁻¹ω)`: the metric norm-square of a covector. -/
noncomputable def nGCovect (x : E) (ω : E →L[ℝ] ℝ) : ℝ := ω ((M.g x).inverse ω)

/-- **Kinetic stress form** `T_ω = ω ⊗ ω − (n_gω / 2) g`. -/
noncomputable def kineticStress (x : E) (ω : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω - (M.nGCovect x ω / 2) • M.g x

@[simp] theorem kineticStress_apply (x : E) (ω : E →L[ℝ] ℝ) (v w : E) :
    M.kineticStress x ω v w = ω v * ω w - M.nGCovect x ω / 2 * M.g x v w := by
  simp [kineticStress, nGCovect, mul_comm]

theorem kineticStress_symm (hx : x ∈ M.U) (ω : E →L[ℝ] ℝ) (v w : E) :
    M.kineticStress x ω v w = M.kineticStress x ω w v := by
  simp [mul_comm (ω v) (ω w), M.symm hx w v]

/-- **Metric trace of the kinetic stress** in dimension four: `tr_g T_ω = −n_gω`. -/
theorem traceG_kineticStress (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4) (ω : E →L[ℝ] ℝ) :
    M.traceG x (M.kineticStress x ω) = -M.nGCovect x ω := by
  have h1 : M.traceG x ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω) = M.nGCovect x ω :=
    formTrace_rankOne (M.g x) ω
  unfold kineticStress
  rw [M.traceG_sub, M.traceG_smul, M.traceG_self_four hx h4, h1]
  ring

/-- **Trace reversal of the kinetic stress**: `T_ω − (tr T_ω / 2) g = ω ⊗ ω`. -/
theorem traceReversed_kineticStress (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4)
    (ω : E →L[ℝ] ℝ) (v w : E) :
    M.kineticStress x ω v w - (M.traceG x (M.kineticStress x ω) / 2) * M.g x v w =
      ω v * ω w := by
  rw [M.traceG_kineticStress hx h4, M.kineticStress_apply]
  ring

/-- **Kinetic one-form algebraic bridge**: the full Einstein equation with `Λ = 0` and `T = κ T_ω`
gives `Ric(v,v) = κ (ω v)²` for every vector.  No `dφ` and no Klein-Gordon equation is used. -/
theorem ricci_eq_kineticSquare {κ : ℝ} (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4)
    (ω : E →L[ℝ] ℝ)
    (hefe : ∀ v w : E, M.ricci x v w - (M.scalarCurvature x / 2) * M.g x v w +
        (0 : ℝ) * M.g x v w = κ * M.kineticStress x ω v w)
    (v : E) : M.ricci x v v = κ * (ω v) ^ 2 := by
  have hform : M.ricciForm x - (M.scalarCurvature x / 2) • M.g x =
      κ • M.kineticStress x ω := by
    ext a b
    have := hefe a b
    simp only [sub_apply, smul_apply, smul_eq_mul, M.ricciForm_apply]
    linarith
  have hg := M.traceG_self_four hx h4
  have h1 := M.traceG_kineticStress hx h4 ω
  have htr := congrArg (M.traceG x) hform
  simp only [M.traceG_sub, M.traceG_smul, hg, h1] at htr
  have hS : M.scalarCurvature x = M.traceG x (M.ricciForm x) := rfl
  have hscal : M.scalarCurvature x = κ * M.nGCovect x ω := by linarith
  have h := hefe v v
  rw [kineticStress_apply, hscal] at h
  linear_combination h

theorem ricci_nonneg_of_kineticEFE {κ : ℝ} (hκ : 0 ≤ κ) (hx : x ∈ M.U)
    (h4 : Module.finrank ℝ E = 4) (ω : E →L[ℝ] ℝ)
    (hefe : ∀ v w : E, M.ricci x v w - (M.scalarCurvature x / 2) * M.g x v w +
        (0 : ℝ) * M.g x v w = κ * M.kineticStress x ω v w)
    (v : E) : 0 ≤ M.ricci x v v := by
  rw [M.ricci_eq_kineticSquare hx h4 ω hefe v]
  exact mul_nonneg hκ (sq_nonneg _)

end LorentzMetric

/-! ### Control 1: Minkowski, Ric = 0, κ = Λ = 1, T = g -/

/-- The Minkowski Ricci form vanishes: it is the actual `ricci`, which is `0`. -/
theorem mink_ricciForm_zero (x : E4) : minkowski.ricciForm x = 0 := by
  ext v w
  simp [LorentzMetric.ricciForm_apply, minkowski_ricci]

/-- Minkowski scalar curvature is 0. -/
theorem minkowski_scal_zero : minkowski.traceG 0 (minkowski.ricciForm 0) = 0 := by
  rw [mink_ricciForm_zero]
  exact minkowski.traceG_zero 0

/-- EFE check (Ric = 0, Scal = 0, κ = Λ = 1, T = g): `0 − 0/2 g + g = g`. ✓ -/
theorem minkowski_EFE_one (v w : E4) :
    minkowski.ricci 0 v w - (minkowski.traceG 0 (minkowski.ricciForm 0) / 2) * eta v w +
        (1 : ℝ) * eta v w = (1 : ℝ) * eta v w := by
  simp only [minkowski_ricci, minkowski_scal_zero]; ring

/-- Without Λ (Λ = 0): the equation becomes `0 = g(v,v)` at e₀, which is `0 = −1`. ≠ -/
theorem minkowski_without_lambda_wrong :
    minkowski.ricci 0 (ev 0) (ev 0) -
      (minkowski.traceG 0 (minkowski.ricciForm 0) / 2) * eta (ev 0) (ev 0) +
      (0 : ℝ) * eta (ev 0) (ev 0) ≠ (1 : ℝ) * eta (ev 0) (ev 0) := by
  simp only [minkowski_ricci, minkowski_scal_zero, eta_ev, sgn]; ring_nf; norm_num

/-! ### Control 2: q = 2 plane wave, κ = 2, Λ = 0, T = du⊗du -/

/-- `Ric(v,v) = 2(v 0)²` in q = 2 plane wave: `ricci_eq contDiff_qTwo`. -/
theorem pw_ricci_check (z v w : E4) :
    (metric qTwo contDiff_qTwo).ricci z v w = 2 * v 0 * w 0 := by
  rw [ricci_eq contDiff_qTwo z v w, qTwo_apply]

/-- T = du⊗du at velocity vN = (1,0,0,0) gives T(vN,vN) = 1. -/
theorem pw_T_vel : cf (0 : Fin 4) 0 vN vN = 1 := by
  simp [cf_apply, vN]

/-- Ric(vN,vN) = 2 in q=2 plane wave: `κ T(vN,vN) = 2 * 1 = 2`. ✓ -/
theorem pw_ricA_eq_kappa_T (z : E4) :
    (metric qTwo contDiff_qTwo).ricci z vN vN = (2 : ℝ) * cf 0 0 vN vN := by
  have : vN 0 = (1 : ℝ) := by simp [vN]
  simp only [pw_ricci_check, pw_T_vel]; simp [this]

/-! ### Control 3: metric trace sign distinguishes Lorentz from Euclidean -/

/-- The Lorentz inverse of the covector `du^0` is `-e0`. -/
theorem eta_inverse_proj0 :
    eta.inverse (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) = -ev 0 := by
  have hinv : eta.IsInvertible := eta_isLorentzian.isInvertible
  rw [hinv.inverse_apply_eq]
  ext w
  simp [eta_apply, ev]

theorem formTrace_eta_cf00 : LorentzMetric.formTrace eta (cf 0 0) = -1 := by
  have e : cf 0 0 = (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) := rfl
  rw [e, LorentzMetric.formTrace_rankOne, eta_inverse_proj0]
  simp [ev]

/-- `tr_eta (dt⊗dt) = -1` (real Lorentz inverse), not the coordinate sum `+1`. -/
theorem minkowski_traceG_dtdt :
    minkowski.traceG (0 : E4) (cf 0 0) = -1 :=
  formTrace_eta_cf00

/-- Coordinate diagonal sum of dt⊗dt is +1, not −1. -/
theorem coord_diagSum_dtdt :
    (∑ i : Fin 4, cf (0 : Fin 4) 0 (ev i) (ev i)) = 1 := by
  norm_num [Fin.sum_univ_four, cf_apply, ev, Pi.single_apply]

/-- The two are unequal — metric trace ≠ coordinate diagonal sum in Lorentz signature. -/
theorem trace_neq_diagSum :
    minkowski.traceG (0 : E4) (cf 0 0) ≠
      ∑ i : Fin 4, cf (0 : Fin 4) 0 (ev i) (ev i) := by
  rw [minkowski_traceG_dtdt, coord_diagSum_dtdt]; norm_num

/-! ### Control 4: κ > 0 range -/

/-- Minkowski EFE with κ = Λ = 0, T = −dt⊗dt (Ric = 0 trivially). -/
theorem minkowski_ricci_zero (v w : E4) : minkowski.ricci 0 v w = 0 := by
  simp only [minkowski_ricci]

/-- kN = e₀ + e₁ satisfies T(kN,kN) = −1 < 0 for T = −dt⊗dt. -/
theorem negT_kN_negative : (-(cf (0 : Fin 4) 0) : E4 →L[ℝ] E4 →L[ℝ] ℝ) kN kN < 0 := by
  norm_num [cf_apply, kN, ev, Pi.add_apply, Pi.single_apply]

/-- Ric(kN,kN) = 0 and T(kN,kN) < 0 in Minkowski: κ > 0 cannot be dropped. -/
theorem kappa_range_counterexample :
    minkowski.ricci 0 kN kN = 0 ∧
      (-(cf (0 : Fin 4) 0) : E4 →L[ℝ] E4 →L[ℝ] ℝ) kN kN < 0 :=
  ⟨minkowski_ricci_zero kN kN, negT_kN_negative⟩


/-! ### Control 1: independent stress tensor T = eta on Minkowski, kappa = Lambda = 1 -/

/-- The independently given stress form on Minkowski: `T = η` in the single global chart.  It is
specified directly; no Ricci quantity enters its definition. -/
noncomputable def minkowskiT : StressTensorField (E := E4) (X := E4) where
  T := fun _ _ _ => eta
  symm := fun _ _ _ u v => by
    simp only [eta_apply]
    ring
  compat := fun e e' he he' y _ => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    obtain rfl := chartedSpaceSelf_atlas.1 he'
    have h : (transition (OpenPartialHomeomorph.refl E4) (OpenPartialHomeomorph.refl E4) :
        E4 → E4) = id := by
      ext z; simp [transition]
    rw [h, fderiv_id]
    ext u v
    simp [LorentzMetric.ChartMap.pullForm_apply]

/-- `tr_η η = 4` at every point (real inverse of `η`, dimension four). -/
theorem minkowski_traceG_eta (y : E4) : minkowski.traceG y eta = 4 := by
  have h : minkowski.traceG y (minkowski.g y) = 4 :=
    minkowski.traceG_self_four (Set.mem_univ y) finrank_E4
  exact h

/-- The matter trace of `T = η` is `4`. -/
theorem minkowski_traceT (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    minkowskiSpacetime.traceT minkowskiT e he y = 4 := by
  show minkowski.traceG y eta = 4
  exact minkowski_traceG_eta y

/-- The scalar curvature of Minkowski space is `0`: it is the metric trace of the real Ricci form. -/
theorem minkowski_chartScal_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4)
    (y : E4) : minkowskiSpacetime.chartScal e he y = 0 := by
  show minkowski.traceG y (minkowski.ricciForm y) = 0
  rw [mink_ricciForm_zero]
  exact minkowski.traceG_zero y

/-- **Full Einstein equation** for the independent `T = η` with `κ = Λ = 1` on actual Minkowski
space: `Ric - (Scal/2) g + g = T`, with `Ric = 0` and `Scal = 0`. -/
theorem minkowski_EFE_gT : minkowskiSpacetime.EinsteinEquation minkowskiT 1 1 := by
  intro e he y _ v w
  show minkowski.ricci y v w - (minkowskiSpacetime.chartScal e he y / 2) * minkowski.g y v w +
    1 * minkowski.g y v w = 1 * eta v w
  rw [minkowski_chartScal_zero e he y, minkowski_ricci]
  have h : minkowski.g y v w = eta v w := rfl
  rw [h]
  ring

/-- For a unit timelike `u`, `T(u,u) = -1`. -/
theorem minkowskiT_unit (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y u : E4)
    (hu : eta u u = -1) : minkowskiT.T e he y u u = -1 := hu

/-- The Ricci contraction on a unit timelike `u` from the Einstein equation:
`Ric(u,u) = κ (T(u,u) + tr T / 2) - Λ`, here `1 * (-1 + 4/2) - 1 = 0`. -/
theorem minkowski_ricci_timelike_contraction (e : OpenPartialHomeomorph E4 E4)
    (he : e ∈ atlas E4 E4) (y u : E4) (hu : eta u u = -1) :
    minkowski.ricci y u u =
      1 * (minkowskiT.T e he y u u + minkowskiSpacetime.traceT minkowskiT e he y / 2) - 1 := by
  have hy : y ∈ (minkowskiSpacetime.metric e he).U := Set.mem_univ y
  have hu' : (minkowskiSpacetime.metric e he).g y u u = -1 := hu
  exact minkowskiSpacetime.ricA_eq_matterTimelike hy (minkowski_EFE_gT e he y hy) u hu'

/-- The numerical check `-1 + 2 - 1 = 0` with the Lambda term kept. -/
theorem minkowski_withLambda_contraction (y u : E4) (hu : eta u u = -1) :
    (1 : ℝ) * (eta u u + minkowski.traceG y eta / 2) - 1 = minkowski.ricci y u u := by
  rw [minkowski_traceG_eta, hu, minkowski_ricci]
  norm_num

/-- **Dropping the Lambda term is wrong**: without it the contraction is `1`, while the real
`Ric(u,u)` is `0`. -/
theorem minkowski_dropLambda_contraction (y u : E4) (hu : eta u u = -1) :
    (1 : ℝ) * (eta u u + minkowski.traceG y eta / 2) = 1 ∧ minkowski.ricci y u u = 0 ∧
      (1 : ℝ) * (eta u u + minkowski.traceG y eta / 2) ≠ minkowski.ricci y u u := by
  have h1 : (1 : ℝ) * (eta u u + minkowski.traceG y eta / 2) = 1 := by
    rw [minkowski_traceG_eta, hu]
    norm_num
  refine ⟨h1, minkowski_ricci y u u, ?_⟩
  rw [h1, minkowski_ricci]
  norm_num


/-! ### Control 2: q = 2 plane wave, kappa = 2, Lambda = 0, T = du (x) du -/

/-- The independently given stress form `T = du ⊗ du`, written from the coordinate one-form.  No Ricci quantity enters its definition. -/
noncomputable def qTwoT : StressTensorField (E := E4) (X := E4) where
  T := fun _ _ _ => cf 0 0
  symm := fun _ _ _ u v => by
    simp only [cf_apply]
    ring
  compat := fun e e' he he' y _ => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    obtain rfl := chartedSpaceSelf_atlas.1 he'
    have h : (transition (OpenPartialHomeomorph.refl E4) (OpenPartialHomeomorph.refl E4) : E4 → E4) = id := by
      ext z
      simp [transition]
    rw [h, fderiv_id]
    ext u v
    simp [LorentzMetric.ChartMap.pullForm_apply]

/-- The chart metric of the plane-wave space-time is the plane-wave metric. -/
theorem qTwo_metric_eq (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) :
    pw.metric e he = metric qTwo contDiff_qTwo := by
  rfl

/-- The Lorentz inverse of the covector `du` is `-∂_v`. -/
theorem qTwo_inverse_proj0 (z : E4) :
    (g qTwo z).inverse (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) = -ev 1 := by
  have hinv : (g qTwo z).IsInvertible :=
    (metric qTwo contDiff_qTwo).isInvertible (Set.mem_univ z)
  rw [hinv.inverse_apply_eq]
  ext w
  simp [g_apply, ev, H]

/-- `tr_g (du ⊗ du) = du(g⁻¹ du) = 0` for the actual plane-wave metric. -/
theorem qTwo_traceG_du (z : E4) :
    (metric qTwo contDiff_qTwo).traceG z (cf 0 0) = 0 := by
  have e : cf (0 : Fin 4) 0 = (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ) := rfl
  show LorentzMetric.formTrace (g qTwo z) (cf 0 0) = 0
  rw [e, LorentzMetric.formTrace_rankOne, qTwo_inverse_proj0]
  simp [ev]

/-- The actual Ricci form of the `q = 2` plane wave is `2 du ⊗ du`. -/
theorem qTwo_ricciForm (z : E4) :
    (metric qTwo contDiff_qTwo).ricciForm z = (2 : ℝ) • cf 0 0 := by
  ext v w
  rw [LorentzMetric.ricciForm_apply, ricci_eq contDiff_qTwo z v w]
  simp only [smul_apply, smul_eq_mul, cf_apply, qTwo_apply]
  ring

/-- The matter trace of `T = du ⊗ du` is `0`. -/
theorem qTwo_traceT (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    pw.traceT qTwoT e he y = 0 := by
  show (pw.metric e he).traceG y (cf 0 0) = 0
  rw [qTwo_metric_eq e he]
  exact qTwo_traceG_du y

/-- The actual scalar curvature of the `q = 2` plane wave is `0`: the metric trace of `2 du ⊗ du`. -/
theorem qTwo_chartScal_zero (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    pw.chartScal e he y = 0 := by
  show (pw.metric e he).traceG y ((pw.metric e he).ricciForm y) = 0
  rw [qTwo_metric_eq e he, qTwo_ricciForm y, LorentzMetric.traceG_smul, qTwo_traceG_du, mul_zero]

/-- **Full Einstein equation** `Ric - (Scal/2) g + 0 g = 2 T` for the independent `T = du ⊗ du`. -/
theorem qTwo_EFE : pw.EinsteinEquation qTwoT 2 0 := by
  intro e he y _ v w
  show (pw.metric e he).ricci y v w - (pw.chartScal e he y / 2) * (pw.metric e he).g y v w +
    0 * (pw.metric e he).g y v w = 2 * cf 0 0 v w
  rw [qTwo_chartScal_zero e he y, qTwo_metric_eq e he, ricci_eq contDiff_qTwo, qTwo_apply]
  simp only [cf_apply]
  ring

/-- Along the actual null geodesic `γN` the unscaled flux is `F_T = 1`. -/
theorem qTwo_fluxT_gamN (t : ℝ) : LorentzSpacetime.fluxT qTwoT gamN t = 1 := by
  show cf (0 : Fin 4) 0 (vel (E := E4) gamN t) (vel (E := E4) gamN t) = 1
  rw [vel_gamN]
  simp [cf_apply, vN]

/-- The coefficient check: `κ F_T = 2 * 1 = 2 = RicA` along `γN`. -/
theorem qTwo_kappa_flux_eq_ricA (t : ℝ) :
    (2 : ℝ) * LorentzSpacetime.fluxT qTwoT gamN t = pw.ricA gamN t := by
  rw [qTwo_fluxT_gamN, ricA_gamN_two]
  norm_num

/-- The matter finite budget along `γN`: the real Ricci budget, transported by the window equality. -/
theorem qTwo_matterBudget :
    LorentzSpacetime.matterPlateauFocusingBudget 2 qTwoT 2 gamN (3 * Real.pi / 4)
      (theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
        (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4))) := by
  obtain ⟨R, hR, hlt⟩ := has_pointBudget
  refine ⟨R, hR, ?_⟩
  rw [pw.matterIndexCost_eq_indexCost_window qTwo_EFE
    (fun t _ => (gamN_null contDiff_qTwo t).2.1) hR.le (subset_univ _)
    (a := 3 * Real.pi / 4) (R := R)]
  exact hlt

/-- **A real conjugate point from the matter point-source lemma** (10C), along the actual `γN`. -/
theorem qTwo_matter_conjugate :
    ∃ R, 0 < R ∧ ∃ b, 3 * Real.pi / 4 < b ∧ b ≤ 3 * Real.pi / 4 + 2 * R ∧
      pw.IsConjugateAlong gamN univ 0 b :=
  pw.exists_conjugate_of_matterPointBudget_along qTwo_EFE nullFrame_pw
    (fun j => isJacobi_sin j) (mem_univ 0) (by linarith [Real.pi_pos])
    (subset_univ _) (fun j => sinJ_zero j) (fun j => covDA_sinJ_zero j) det_sin_at
    qTwo_matterBudget

/-- Scope: `γN` stays a maximal complete future null geodesic and the space-time is not causally generic.  Nothing is claimed about the whole light cone, incompleteness or layer 2b. -/
theorem qTwo_control_scope :
    pw.IsMaximalSpacetimeGeodesic gamN univ ∧ (∀ t, pw.CCone (gamN t) (vel gamN t)) ∧
      ¬ pw.CausalGeneric :=
  ⟨gamN_remains_null.1, gamN_remains_null.2, not_causalGeneric_qTwo⟩


/-! ### Control 3b: an invertible, non-orthogonal L instantiates the pullback invariance -/

/-- The shear `L v = v + v⁰ e₁`: invertible, and not an isometry of `η`. -/
noncomputable def shearL : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 + (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ).smulRight (ev 1)

/-- Its inverse `v ↦ v - v⁰ e₁`. -/
noncomputable def shearLinv : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 - (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ).smulRight (ev 1)

theorem shearL_apply (v : E4) : shearL v = v + v 0 • ev 1 := by
  simp [shearL]

theorem shearL_isInvertible : shearL.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := shearLinv) ?_ ?_
  · ext v i
    simp [shearL, shearLinv, ev, Pi.single_apply]
  · ext v i
    simp [shearL, shearLinv, ev]

/-- The pulled-back Minkowski form is not diagonal. -/
theorem shearL_pull_eta (u v : E4) :
    LorentzMetric.ChartMap.pullForm eta shearL u v =
      -(u 0 * v 0) + (u 1 + u 0) * (v 1 + v 0) + u 2 * v 2 + u 3 * v 3 := by
  simp [LorentzMetric.ChartMap.pullForm_apply, shearL_apply, eta_apply, ev] ; ring

/-- The shear preserves the coordinate `u⁰`, so `dt ⊗ dt` pulls back to itself. -/
theorem shearL_pull_dtdt : LorentzMetric.ChartMap.pullForm (cf 0 0) shearL = cf 0 0 := by
  ext u v
  simp [LorentzMetric.ChartMap.pullForm_apply, shearL_apply, cf_apply, ev]

theorem ev_zero_zero : (ev 0 : E4) 0 = 1 := by
  unfold ev
  exact Pi.single_eq_same _ _

theorem ev_one_zero : (ev 1 : E4) 0 = 0 := by
  unfold ev
  exact Pi.single_eq_of_ne (by decide) _

theorem shearL_ev0 : shearL (ev 0) = ev 0 + ev 1 := by
  rw [shearL_apply, ev_zero_zero, one_smul]

theorem shearL_ev1 : shearL (ev 1) = ev 1 := by
  rw [shearL_apply, ev_one_zero, zero_smul, add_zero]

theorem eta_ev_zero_one : eta (ev 0) (ev 1) = 0 := by
  rw [eta_ev]
  exact if_neg (by decide)

theorem eta_ev_one_one : eta (ev 1) (ev 1) = 1 := by
  rw [eta_ev]
  simp [sgn]

theorem shearL_not_orthogonal :
    LorentzMetric.ChartMap.pullForm eta shearL (ev 0) (ev 1) = 1 ∧ eta (ev 0) (ev 1) = 0 := by
  refine ⟨?_, eta_ev_zero_one⟩
  rw [LorentzMetric.ChartMap.pullForm_apply, shearL_ev0, shearL_ev1]
  simp only [map_add, add_apply, eta_ev_zero_one, eta_ev_one_one]
  norm_num

theorem shearL_pull_eta_ne : LorentzMetric.ChartMap.pullForm eta shearL ≠ eta := by
  intro h
  have h1 : LorentzMetric.ChartMap.pullForm eta shearL (ev 0) (ev 1) = eta (ev 0) (ev 1) := by
    rw [h]
  obtain ⟨ha, hb⟩ := shearL_not_orthogonal
  rw [ha, hb] at h1
  norm_num at h1

/-- Direct instance of the 10A invariance: with the non-orthogonal `L`, the metric trace of the pulled-back pair is still `-1`. -/
theorem shear_traceG_invariant :
    LorentzMetric.formTrace (LorentzMetric.ChartMap.pullForm eta shearL)
      (LorentzMetric.ChartMap.pullForm (cf 0 0) shearL) = -1 := by
  have hG : eta.IsInvertible := eta_isLorentzian.isInvertible
  rw [LorentzMetric.formTrace_pullForm eta (cf 0 0) hG shearL_isInvertible]
  exact formTrace_eta_cf00

theorem shear_trace_eq_minkowski :
    LorentzMetric.formTrace (LorentzMetric.ChartMap.pullForm eta shearL)
      (LorentzMetric.ChartMap.pullForm (cf 0 0) shearL) = minkowski.traceG (0 : E4) (cf 0 0) := by
  rw [shear_traceG_invariant, minkowski_traceG_dtdt]

/-- The plain coordinate diagonal sum of the pulled-back `dt ⊗ dt` is `+1`, not the metric trace `-1`. -/
theorem shear_trace_ne_diagSum :
    LorentzMetric.formTrace (LorentzMetric.ChartMap.pullForm eta shearL)
        (LorentzMetric.ChartMap.pullForm (cf 0 0) shearL) ≠
      ∑ i : Fin 4, LorentzMetric.ChartMap.pullForm (cf 0 0) shearL (ev i) (ev i) := by
  rw [shear_traceG_invariant, shearL_pull_dtdt, coord_diagSum_dtdt]
  norm_num


/-! ### Control 4: kappa = Lambda = 0 range control with an independent T = -dt (x) dt -/

/-- The independently given stress form `T = -dt ⊗ dt` on Minkowski.  No Ricci quantity enters its definition. -/
noncomputable def negDtT : StressTensorField (E := E4) (X := E4) where
  T := fun _ _ _ => -(cf 0 0)
  symm := fun _ _ _ u v => by
    simp only [neg_apply, cf_apply]; ring
  compat := fun e e' he he' y _ => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    obtain rfl := chartedSpaceSelf_atlas.1 he'
    have h : (transition (OpenPartialHomeomorph.refl E4) (OpenPartialHomeomorph.refl E4) : E4 → E4) = id := by
      ext z
      simp [transition]
    rw [h, fderiv_id]
    ext u v
    simp [LorentzMetric.ChartMap.pullForm_apply]

theorem negDt_eta_ev00 : eta (ev 0) (ev 0) = -1 := by
  rw [eta_ev]
  simp [sgn]

theorem negDt_eta_ev_one_zero : eta (ev 1) (ev 0) = 0 := by
  rw [eta_ev]
  exact if_neg (by decide)

theorem negDt_kN_zero : (kN : E4) 0 = 1 := by
  show (ev 0 + ev 1 : E4) 0 = 1
  simp only [Pi.add_apply, ev_zero_zero, ev_one_zero]
  try norm_num

theorem negDt_kN_null : eta kN kN = 0 := by
  show eta (ev 0 + ev 1) (ev 0 + ev 1) = 0
  simp only [map_add, add_apply, negDt_eta_ev00, eta_ev_zero_one, negDt_eta_ev_one_zero, eta_ev_one_one]
  try norm_num

theorem negDt_eta_ev0_kN : eta (ev 0) kN = -1 := by
  show eta (ev 0) (ev 0 + ev 1) = -1
  simp only [map_add, negDt_eta_ev00, eta_ev_zero_one]
  try norm_num

/-- `k = e₀ + e₁` is a genuine non-zero future null vector of the actual Minkowski space-time. -/
theorem negDt_kN_cCone (y : E4) : minkowskiSpacetime.CCone y kN := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [negDt_kN_zero] at h0
    simp at h0
  · show eta kN kN ≤ 0
    exact negDt_kN_null.le
  · show eta (ev 0) kN < 0
    rw [negDt_eta_ev0_kN]
    norm_num

/-- The full Einstein equation with `κ = Λ = 0` and `T = -dt ⊗ dt`: it holds because `Ric = 0`, `Scal = 0`. -/
theorem negDt_EFE : minkowskiSpacetime.EinsteinEquation negDtT 0 0 := by
  intro e he y _ v w
  show minkowski.ricci y v w - (minkowskiSpacetime.chartScal e he y / 2) * minkowski.g y v w +
    0 * minkowski.g y v w = 0 * negDtT.T e he y v w
  rw [minkowski_chartScal_zero e he y, minkowski_ricci]
  ring

/-- **κ range control**: with `κ = 0` the equation holds, yet for the actual future null `k` we have
`Ric(k,k) = 0` while `T(k,k) < 0`.  So `κ > 0` cannot be dropped when passing between the null
convergence condition and the unscaled matter condition.  Pointwise algebra only; `κ = 0` is not a
gravitational coupling model. -/
theorem negDt_kappaZero_control (y : E4) :
    minkowskiSpacetime.EinsteinEquation negDtT 0 0 ∧ minkowskiSpacetime.CCone y kN ∧
      (minkowskiSpacetime.met y).g (chartAt E4 y y) kN kN = 0 ∧
      (minkowskiSpacetime.met y).ricci (chartAt E4 y y) kN kN = 0 ∧
      negDtT.T (chartAt E4 y) (chart_mem_atlas E4 y) (chartAt E4 y y) kN kN < 0 := by
  refine ⟨negDt_EFE, negDt_kN_cCone y, ?_, ?_, ?_⟩
  · show eta kN kN = 0
    exact negDt_kN_null
  · show minkowski.ricci (chartAt E4 y y) kN kN = 0
    exact minkowski_ricci _ _ _
  · exact negT_kN_negative

end SingularityLab.Geometry
