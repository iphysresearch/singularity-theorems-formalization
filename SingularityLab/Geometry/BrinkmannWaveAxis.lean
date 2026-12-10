import SingularityLab.Geometry.BrinkmannWaveCurvature
import SingularityLab.Geometry.PlaneWaveGeodesic
import SingularityLab.Geometry.C2AlongBridge

/-!
Actual complete affine curves and null frames in the SAME constructed
anisotropic Brinkmann spacetime. Completeness is proved for these explicit
curves; it is not supplied as a hypothesis about arbitrary maximal curves.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open Set
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

theorem spacetime_metric
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) :
    (anisotropicSpacetime K hK).metric e he = anisotropicMetric K hK := rfl
theorem spacetime_met
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z : E4) :
    (anisotropicSpacetime K hK).met z = anisotropicMetric K hK := rfl
theorem timeAt_eq
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z : E4) :
    (anisotropicSpacetime K hK).timeAt z = tau (height K) z := by
  change tau (height K) (chartAt E4 z z) = _
  rw [PlaneWave.chartAt_apply]
theorem met_g_apply
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z V W : E4) :
    ((anisotropicSpacetime K hK).met z).g (chartAt E4 z z) V W = g (height K) z V W := by
  rw [PlaneWave.chartAt_apply]
  rfl
theorem gA_eq
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (γ V W : ℝ → E4) (t : ℝ) :
    (anisotropicSpacetime K hK).gA γ V W t = g (height K) (γ t) (V t) (W t) :=
  met_g_apply hK _ _ _
theorem ricA_eq
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (γ : ℝ → E4) (t : ℝ) :
    (anisotropicSpacetime K hK).ricA γ t = (K (γ t 0)).trace * deriv γ t 0 ^ 2 := by
  unfold LorentzSpacetime.ricA
  rw [PlaneWave.chartAt_apply, spacetime_met, ricci_eq hK, PlaneWave.vel_eq]
  ring

theorem rep_refl (γ V : ℝ → E4) : rep (OpenPartialHomeomorph.refl E4) γ V = V := by
  funext t
  unfold rep
  rw [PlaneWave.chartAt_eq, trD_self (by trivial)]
  rfl
theorem covDA_eq
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (γ V : ℝ → E4) (t : ℝ) :
    (anisotropicSpacetime K hK).covDA γ V t = (anisotropicMetric K hK).covD γ V t := by
  unfold LorentzSpacetime.covDA
  rw [PlaneWave.chartAt_eq, rep_refl]
  rfl
theorem isSpacetimeGeodesic_of_isGeodesic
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) {γ : ℝ → E4} {I : Set ℝ}
    (h : (anisotropicMetric K hK).IsGeodesic γ I) :
    (anisotropicSpacetime K hK).IsSpacetimeGeodesic γ I :=
  ⟨h.isOpen, h.isPreconnected, h.nonempty, fun _ ht =>
    ⟨OpenPartialHomeomorph.refl E4, PlaneWave.refl_mem_atlas, I, ht, subset_rfl,
      fun _ _ => mem_univ _, h⟩⟩

noncomputable def axisCurve (t : ℝ) : E4 := t • ev 0
noncomputable def vLine (p : E4) (t : ℝ) : E4 := p + t • ev 1
def axisScreen (i : Fin 2) (_t : ℝ) : E4 := screenVector i

theorem axisCurve_hasDerivAt (t : ℝ) : HasDerivAt axisCurve (ev 0) t := by
  unfold axisCurve
  convert (hasDerivAt_id t).smul_const (ev 0 : E4) using 1 <;> first | rfl | simp
theorem axisCurve_deriv (t : ℝ) : deriv axisCurve t = ev 0 :=
  (axisCurve_hasDerivAt t).deriv
theorem axisCurve_vel (t : ℝ) : vel (E := E4) axisCurve t = ev 0 := by
  rw [PlaneWave.vel_eq, axisCurve_deriv]
theorem vLine_hasDerivAt (p : E4) (t : ℝ) : HasDerivAt (vLine p) (ev 1) t := by
  unfold vLine
  convert ((hasDerivAt_id t).smul_const (ev 1 : E4)).const_add p using 1 <;> first | rfl | simp
theorem vLine_deriv (p : E4) (t : ℝ) : deriv (vLine p) t = ev 1 :=
  (vLine_hasDerivAt p t).deriv
theorem vLine_vel (p : E4) (t : ℝ) : vel (E := E4) (vLine p) t = ev 1 := by
  rw [PlaneWave.vel_eq, vLine_deriv]

theorem isGeodesic_axisCurve
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    (anisotropicMetric K hK).IsGeodesic axisCurve univ := by
  have hd : ∀ t, HasDerivAt axisCurve (ev 0) t := axisCurve_hasDerivAt
  have he : deriv axisCurve = fun _ => ev 0 := funext axisCurve_deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _,
    fun t _ => by rw [he]; exact hd t, fun t _ => ?_⟩
  rw [he, Γ_axis hK (by simp [axisCurve, ev]) (by simp [axisCurve, ev])]
  simpa using hasDerivAt_const t (ev 0 : E4)
theorem isMaximal_axisCurve
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    (anisotropicSpacetime K hK).IsMaximalSpacetimeGeodesic axisCurve univ :=
  ⟨isSpacetimeGeodesic_of_isGeodesic hK (isGeodesic_axisCurve hK),
    fun _ _ _ _ _ => subset_univ _⟩
theorem isGeodesic_vLine
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (p : E4) :
    (anisotropicMetric K hK).IsGeodesic (vLine p) univ := by
  have hd : ∀ t, HasDerivAt (vLine p) (ev 1) t := vLine_hasDerivAt p
  have he : deriv (vLine p) = fun _ => ev 1 := funext (vLine_deriv p)
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _,
    fun t _ => by rw [he]; exact hd t, fun t _ => ?_⟩
  rw [he, Γ_ev_one hK]
  simpa using hasDerivAt_const t (ev 1 : E4)
theorem isMaximal_vLine
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (p : E4) :
    (anisotropicSpacetime K hK).IsMaximalSpacetimeGeodesic (vLine p) univ :=
  ⟨isSpacetimeGeodesic_of_isGeodesic hK (isGeodesic_vLine hK p),
    fun _ _ _ _ _ => subset_univ _⟩

theorem height_axis (t : ℝ) : height K (axisCurve t) = 0 := by simp [height, axisCurve, ev]
theorem axis_future_null
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (t : ℝ) :
    (anisotropicSpacetime K hK).CCone (axisCurve t) (vel axisCurve t) ∧
      (anisotropicSpacetime K hK).gA axisCurve (vel axisCurve) (vel axisCurve) t = 0 := by
  rw [axisCurve_vel, gA_eq hK]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have hh := congrFun h 0
    simpa [ev] using hh
  · rw [met_g_apply]
    simp [g_apply, height_axis, ev]
  · change ((anisotropicSpacetime K hK).met (axisCurve t)).g _
      ((anisotropicSpacetime K hK).timeAt (axisCurve t)) (ev 0) < 0
    rw [met_g_apply, timeAt_eq]
    simp [g_apply, tau, height_axis, ev]
  · simp [g_apply, axisCurve_vel, height_axis, ev]
theorem vLine_future_null
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (p : E4) (t : ℝ) :
    (anisotropicSpacetime K hK).CCone (vLine p t) (vel (vLine p) t) ∧
      (anisotropicSpacetime K hK).gA (vLine p) (vel (vLine p)) (vel (vLine p)) t = 0 := by
  rw [vLine_vel, gA_eq hK]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have hh := congrFun h 1
    simpa [ev] using hh
  · rw [met_g_apply]
    simp [g_apply, ev]
  · change ((anisotropicSpacetime K hK).met (vLine p t)).g _
      ((anisotropicSpacetime K hK).timeAt (vLine p t)) (ev 1) < 0
    rw [met_g_apply, timeAt_eq]
    simp [g_apply, tau, ev]
  · simp [g_apply, vLine_vel, ev]

theorem axis_parallel_const
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (V : E4) :
    (anisotropicSpacetime K hK).IsParallelAlong axisCurve (fun _ => V) univ := by
  intro t _
  refine ⟨?_, ?_⟩
  · rw [PlaneWave.chartAt_eq, rep_refl]
    exact differentiableAt_const _
  · rw [covDA_eq hK]
    have hz := Γ_axis hK (z := axisCurve t) (by simp [axisCurve, ev]) (by simp [axisCurve, ev])
    simp [LorentzMetric.covD, hz]

theorem axis_nullFrame
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    (anisotropicSpacetime K hK).IsNullFrameAlong axisCurve (fun _ => ev 1) axisScreen univ := by
  refine ⟨(isMaximal_axisCurve hK).1, axis_parallel_const hK _,
    fun i => axis_parallel_const hK _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact (axis_future_null hK t).2
  · intro t _
    simp [gA_eq hK, g_apply, ev]
  · intro t _
    simp [gA_eq hK, axisCurve_vel, g_apply, ev]
  · intro t _ i
    fin_cases i <;> simp [gA_eq hK, axisCurve_vel, axisScreen, screenVector, g_apply, ev]
  · intro t _ i
    fin_cases i <;> simp [gA_eq hK, axisScreen, screenVector, g_apply, ev]
  · intro t _ i j
    fin_cases i <;> fin_cases j <;> simp [gA_eq hK, axisScreen, screenVector, g_apply, ev]

theorem axis_tidalA
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (hS : ∀ t, (K t).transpose = K t) (t : ℝ) :
    (anisotropicSpacetime K hK).tidalA axisCurve axisScreen t = K t := by
  have hs := screenCurvature_eq_of_symm hK hS (axisCurve t)
  have he : axisCurve t 0 = t := by simp [axisCurve, ev]
  rw [he] at hs
  convert hs using 1
  ext i j
  simp only [LorentzSpacetime.tidalA, LorentzSpacetime.gA, LorentzSpacetime.riemA,
    PlaneWave.chartAt_apply, spacetime_met, axisCurve_vel, axisScreen, screenCurvature]
  rfl
theorem axis_ricA
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (t : ℝ) :
    (anisotropicSpacetime K hK).ricA axisCurve t = (K t).trace := by
  rw [ricA_eq hK, axisCurve_deriv]
  simp [axisCurve, ev]

end SingularityLab.Geometry.BrinkmannWave
