import SingularityLab.Geometry.PointConeTrigger
import SingularityLab.Geometry.PointBudgetControls

/-!
# SG-12 D: controls of the point-cone area bridge

## Positive control: the q = 2 plane wave (one direction only)

`p = γN(0)`, `k = γN'(0)` on `pw = spacetime (fun _ => 2)`, legal frame `(∂_v, (∂_x, ∂_y))`:

* `pw_coneJ`: the **actual** angular derivatives of the point-cone family are `sin t • e_j` —
  proved from `coneJ_jacobi` (which comes from `geodFamily_jacobi`) and Jacobi uniqueness against
  the real Jacobi family `sinJ`, not by assumption;
* `pw_coneArea`: `a(t) = sin² t`; `pw_coneTheta`: `Θ(t) = 2 cos t / sin t` at regular points;
* `Θ(π/4) > 0`, `Θ(3π/4) < 0`, `a > 0` on `(0, 3π/4]`; `a(π) = 0` and `π` is conjugate to the
  vertex (through the general `coneArea_eq_zero_iff`), so `π` is a caustic, not a regular point;
* `pw_areaReconvergingDir` and, **through the general bridge** `areaReconvergingDir_iff`,
  `pw_isReconvergingDir_via_area`.

Scope (`pw_cone_scope`): `γN` is a complete maximal null geodesic and `pw` is **not** causally
generic.  This control checks one direction of one light cone; it is not an HP premise package,
not an incompleteness result and not a strictness witness.

## Negative control: Minkowski space

`p = 0`, `k = kN = e₀ + e₁`, legal frame `(lN, (e₂, e₃))`:

* `mink_coneJ`: actual angular derivatives `t • e_{j+2}` (Jacobi uniqueness, flat connection);
* `mink_coneArea`: `a(t) = t²`; `mink_coneTheta`: `Θ(t) = 2/t` for `t > 0`;
* `mink_not_areaReconvergingDir` (for **every** legal frame, by frame independence) and, through
  the general bridge, `mink_not_isReconvergingDir` — Lean conclusions, not compile failures;
* `mink_vertex_not_conjugate`: `a(0) = 0` at the vertex, yet no `b > 0` is conjugate.

## Gauge/parameter instances

* `mink_coneArea_two`, `mink_coneTheta_two`: the general rescaling theorems at `c = 2`;
* `mink_coneArea_reflect`: the reflected screen `(e₃, e₂)` (an O(2) reflection) is legal and gives
  the same area, through the general frame-independence theorem.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE LorentzSpacetime

namespace PlaneWave

open Minkowski (E4 ev)

theorem pw_geodAt_spec :
    pw.geodDom (gamN 0) (vel gamN 0) = univ ∧ pw.geodAt (gamN 0) (vel gamN 0) = gamN := by
  obtain ⟨-, -, -, -, huniq⟩ := pw.geodAt_spec (gamN 0) (vel gamN 0)
  obtain ⟨hsub, heq⟩ := huniq gamN univ (isMaximal_gamN contDiff_qTwo).1 (mem_univ 0) rfl rfl
  exact ⟨eq_univ_of_univ_subset hsub, funext fun t => (heq (mem_univ t)).symm⟩

theorem pw_geodDom : pw.geodDom (gamN 0) (vel gamN 0) = univ := pw_geodAt_spec.1

theorem pw_geodAt : pw.geodAt (gamN 0) (vel gamN 0) = gamN := pw_geodAt_spec.2

theorem pw_mem (t : ℝ) : t ∈ pw.geodDom (gamN 0) (vel gamN 0) := by
  rw [pw_geodDom]; exact mem_univ t

theorem pw_frameAlong : pw.IsNullFrameAlong (pw.geodAt (gamN 0) (vel gamN 0)) nL nE
    (pw.geodDom (gamN 0) (vel gamN 0)) := by
  rw [pw_geodAt, pw_geodDom]; exact nullFrame_pw

theorem pw_isConeFrame : pw.IsConeFrame (gamN 0) (vel gamN 0) (ev 1) scr :=
  isConeFrame_of_frameAlong pw_frameAlong

/-- **The actual angular derivatives are `sin t • e_j`.** -/
theorem pw_coneJ (j : Fin 2) : pw.coneJ (gamN 0) (vel gamN 0) (ev 1) scr j = sinJ j := by
  have hJ := pw.coneJ_jacobi (gamN 0) (vel gamN 0) (ev 1) scr j
  rw [pw_geodAt, pw_geodDom] at hJ
  funext t
  exact IsJacobiAlong.eqOn pw (isMaximal_gamN contDiff_qTwo).1 isOpen_univ isPreconnected_univ
    subset_rfl hJ.1 (isJacobi_sin j) (mem_univ 0) (by rw [hJ.2.1, sinJ_zero])
    (by rw [hJ.2.2, covDA_sinJ_zero]; rfl) (mem_univ t)

theorem pw_coneJ_eq : pw.coneJ (gamN 0) (vel gamN 0) (ev 1) scr = sinJ := funext pw_coneJ

/-- **`a(t) = sin² t`.** -/
theorem pw_coneArea (t : ℝ) :
    pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr t = Real.sin t ^ 2 := by
  rw [pw_isConeFrame.coneArea_eq_abs_det pw_frameAlong (pw_mem t), pw_geodAt, pw_coneJ_eq,
    jacobiMatA_sin, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    abs_of_nonneg (sq_nonneg _)]

/-- **`Θ(t) = 2 cos t / sin t`** at regular points. -/
theorem pw_coneTheta {t : ℝ} (ht : Real.sin t ≠ 0) :
    pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr t = 2 * Real.cos t / Real.sin t := by
  have hpos : 0 < pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr t := by
    rw [pw_coneArea]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ht))
  rw [pw_isConeFrame.coneTheta_eq_theta pw_frameAlong (pw_mem t) hpos, pw_geodAt, pw_coneJ_eq,
    theta_sin ht, mul_div_assoc]

theorem pw_coneTheta_pi_div_four :
    0 < pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr (Real.pi / 4) := by
  have hs : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [pw_coneTheta hs.ne']
  positivity

theorem pw_coneTheta_three_pi_div_four :
    pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr (3 * Real.pi / 4) < 0 := by
  rw [pw_coneTheta sin_t₁_pos.ne']
  exact div_neg_of_neg_of_pos (by linarith [cos_t₁_neg]) sin_t₁_pos

theorem pw_coneArea_pos {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3 * Real.pi / 4) :
    0 < pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr s := by
  rw [pw_coneArea]
  have := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  positivity

/-- **`π` is a caustic**: the area vanishes and `π` is conjugate to the vertex (general bridge). -/
theorem pw_caustic_pi : pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr Real.pi = 0 ∧
    pw.IsConjugateAlong (pw.geodAt (gamN 0) (vel gamN 0)) (pw.geodDom (gamN 0) (vel gamN 0))
      0 Real.pi := by
  have h : pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr Real.pi = 0 := by
    rw [pw_coneArea, Real.sin_pi]; norm_num
  exact ⟨h, (pw_isConeFrame.coneArea_eq_zero_iff (pw_mem _) Real.pi_pos).1 h⟩

theorem pw_areaReconvergingDir : pw.AreaReconvergingDir (gamN 0) (vel gamN 0) :=
  ⟨ev 1, scr, pw_isConeFrame, Real.pi / 4, 3 * Real.pi / 4, by positivity,
    by linarith [Real.pi_pos], pw_mem _, fun s hs hsb => ⟨pw_mem s, pw_coneArea_pos hs hsb⟩,
    pw_coneTheta_pi_div_four, pw_coneTheta_three_pi_div_four⟩

/-- **The old trigger for this direction, through the general bridge.** -/
theorem pw_isReconvergingDir_via_area : pw.IsReconvergingDir (gamN 0) (vel gamN 0) :=
  (pw.areaReconvergingDir_iff (gamN_null contDiff_qTwo 0).1 pw_isConeFrame.null_k).1
    pw_areaReconvergingDir

/-- Scope: complete maximal null axis, and the plane wave is **not** causally generic. -/
theorem pw_cone_scope : pw.IsMaximalSpacetimeGeodesic (pw.geodAt (gamN 0) (vel gamN 0)) univ ∧
    pw.geodDom (gamN 0) (vel gamN 0) = univ ∧ ¬ pw.CausalGeneric := by
  rw [pw_geodAt]
  exact ⟨isMaximal_gamN contDiff_qTwo, pw_geodDom, not_causalGeneric_qTwo⟩

end PlaneWave

namespace Minkowski

theorem mink_g (x y V W : E4) : (minkowskiSpacetime.met x).g y V W = eta V W := rfl

theorem mink_rep (x : E4) (γ V : ℝ → E4) (s : ℝ) : rep (chartAt E4 x) γ V s = V s := by
  simp only [rep, PlaneWave.chartAt_eq]
  rw [trD_self (e := OpenPartialHomeomorph.refl E4) (x := γ s) (by simp)]
  rfl

theorem mink_covDA (γ V : ℝ → E4) (t : ℝ) : minkowskiSpacetime.covDA γ V t = deriv V t := by
  have h : rep (chartAt E4 (γ t)) γ V = V := funext (mink_rep _ γ V)
  simp only [covDA, h]
  exact minkowski_covD _ _ _

theorem mink_riemA (γ U V W : ℝ → E4) (t : ℝ) : minkowskiSpacetime.riemA γ U V W t = 0 :=
  minkowski_riem _ _ _ _

/-- `t ↦ t • w` is a Jacobi field along any curve of flat Minkowski space. -/
theorem mink_isJacobi_lin (γ : ℝ → E4) (w : E4) (I : Set ℝ) :
    minkowskiSpacetime.IsJacobiAlong γ (fun t => t • w) I := by
  intro t _
  have hd : ∀ s, deriv (fun t : ℝ => t • w) s = w := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).deriv
  have hcov : minkowskiSpacetime.covDA γ (fun t => t • w) = fun _ => w :=
    funext fun s => by rw [mink_covDA, hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [show rep (chartAt E4 (γ t)) γ (fun t => t • w) = fun t => t • w from
      funext (mink_rep _ γ _)]
    exact differentiableAt_id.smul_const w
  · rw [hcov, show rep (chartAt E4 (γ t)) γ (fun _ => w) = fun _ => w from
      funext (mink_rep _ γ _)]
    exact differentiableAt_const w
  · rw [hcov, mink_covDA, mink_riemA]; simp

theorem mink_isGeodesic_nullline : minkowskiSpacetime.IsSpacetimeGeodesic nullline univ :=
  ⟨geodesic_nullline.isOpen, geodesic_nullline.isPreconnected, geodesic_nullline.nonempty,
    fun _ ht => ⟨OpenPartialHomeomorph.refl E4, PlaneWave.refl_mem_atlas, univ, ht, subset_rfl,
      fun _ _ => mem_univ _, geodesic_nullline⟩⟩

theorem mink_vel (t : ℝ) : vel (E := E4) nullline t = kN := by
  rw [PlaneWave.vel_eq, deriv_nullline]

theorem mink_geodAt_spec :
    minkowskiSpacetime.geodDom 0 kN = univ ∧ minkowskiSpacetime.geodAt 0 kN = nullline := by
  obtain ⟨-, -, -, -, huniq⟩ := minkowskiSpacetime.geodAt_spec 0 kN
  obtain ⟨hsub, heq⟩ := huniq nullline univ mink_isGeodesic_nullline (mem_univ 0)
    (by simp [nullline]) (mink_vel 0)
  exact ⟨eq_univ_of_univ_subset hsub, funext fun t => (heq (mem_univ t)).symm⟩

theorem mink_mem (t : ℝ) : t ∈ minkowskiSpacetime.geodDom 0 kN := by
  rw [mink_geodAt_spec.1]; exact mem_univ t

theorem mink_isConeFrame :
    minkowskiSpacetime.IsConeFrame 0 kN (lN 0) (fun i => frameN i 0) := by
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun i j => ?_⟩
  · simp [mink_g, kN, eta_ev, sgn]
  · simp [mink_g, lN, eta_ev, sgn]
  · simp [mink_g, kN, lN, eta_ev, sgn]; norm_num
  · fin_cases j <;> simp [mink_g, kN, frameN, eta_ev]
  · fin_cases j <;> simp [mink_g, lN, frameN, eta_ev]
  · fin_cases i <;> fin_cases j <;> simp [mink_g, frameN, eta_ev, sgn]

/-- **The actual angular derivatives are `t • e_{j+2}`.** -/
theorem mink_coneJ (j : Fin 2) (t : ℝ) :
    minkowskiSpacetime.coneJ 0 kN (lN 0) (fun i => frameN i 0) j t = t • frameN j 0 := by
  have hJ := minkowskiSpacetime.coneJ_jacobi 0 kN (lN 0) (fun i => frameN i 0) j
  obtain ⟨hD, hG⟩ := mink_geodAt_spec
  rw [hG, hD] at hJ
  refine IsJacobiAlong.eqOn minkowskiSpacetime mink_isGeodesic_nullline isOpen_univ
    isPreconnected_univ subset_rfl hJ.1 (mink_isJacobi_lin nullline (frameN j 0) univ)
    (mem_univ 0) ?_ ?_ (mem_univ t)
  · rw [hJ.2.1]; simp
  · rw [hJ.2.2, mink_covDA]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (frameN j 0)).deriv.trans (one_smul ℝ _)).symm

theorem mink_coneGram (t : ℝ) :
    minkowskiSpacetime.coneGram 0 kN (lN 0) (fun i => frameN i 0) t =
      (t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [coneGram, gA, mink_coneJ, mink_g, map_smul, _root_.smul_apply,
    smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [frameN, eta_ev, sgn] <;> ring

/-- **`a(t) = t²`.** -/
theorem mink_coneArea (t : ℝ) :
    minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) t = t ^ 2 := by
  rw [coneArea, mink_coneGram, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    Real.sqrt_sq (sq_nonneg t)]

/-- **`Θ(t) = 2/t`** for `t > 0`. -/
theorem mink_coneTheta {t : ℝ} (ht : 0 < t) :
    minkowskiSpacetime.coneTheta 0 kN (lN 0) (fun i => frameN i 0) t = 2 / t := by
  have hf : (fun s => Real.log (minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) s))
      = fun s => Real.log (s ^ 2) := funext fun s => by rw [mink_coneArea]
  have hd := (hasDerivAt_pow 2 t).log (pow_ne_zero 2 ht.ne')
  rw [coneTheta, hf, hd.deriv]
  field_simp
  ring

theorem mink_cCone : minkowskiSpacetime.CCone 0 kN := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := congrFun h 0; simp [kN, ev] at this
  · simp [mink_g, kN, eta_ev, sgn]
  · show eta (ev 0) (ev 0 + ev 1) < 0
    simp [eta_ev, sgn]

/-- **Negative control**: no legal frame shows area reconvergence (frame independence). -/
theorem mink_not_areaReconvergingDir : ¬ minkowskiSpacetime.AreaReconvergingDir 0 kN := by
  rintro ⟨l₀, f₀, hF, a, b, ha, hab, hb, -, -, hθb⟩
  rw [← hF.coneTheta_frame_indep mink_isConeFrame hb, mink_coneTheta (ha.trans hab)] at hθb
  exact absurd hθb (not_lt.2 (div_nonneg two_pos.le (ha.trans hab).le))

/-- **The old trigger fails, through the general bridge.** -/
theorem mink_not_isReconvergingDir : ¬ minkowskiSpacetime.IsReconvergingDir 0 kN := fun h =>
  mink_not_areaReconvergingDir
    ((minkowskiSpacetime.areaReconvergingDir_iff mink_cCone mink_isConeFrame.null_k).2 h)

/-- The vertex has zero area but is not a conjugate point; no `b > 0` is conjugate. -/
theorem mink_vertex_not_conjugate :
    minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) 0 = 0 ∧
      ∀ b, 0 < b → ¬ minkowskiSpacetime.IsConjugateAlong (minkowskiSpacetime.geodAt 0 kN)
        (minkowskiSpacetime.geodDom 0 kN) 0 b := by
  refine ⟨by rw [mink_coneArea]; ring, fun b hb hconj => ?_⟩
  have h := (mink_isConeFrame.coneArea_eq_zero_iff (mink_mem b) hb).2 hconj
  rw [mink_coneArea] at h
  exact pow_ne_zero 2 hb.ne' h

theorem mink_mem_two (t : ℝ) : t ∈ minkowskiSpacetime.geodDom 0 ((2 : ℝ) • kN) := by
  rw [minkowskiSpacetime.mem_geodDom_smul 0 kN two_ne_zero t]; exact mink_mem _

/-- **Rescaling at `c = 2`** (general theorem instantiated). -/
theorem mink_coneArea_two (t : ℝ) :
    minkowskiSpacetime.coneArea 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        ((2 : ℝ) ^ 2)⁻¹ * minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) (2 * t) ∧
      minkowskiSpacetime.coneArea 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        t ^ 2 := by
  have h := minkowskiSpacetime.coneArea_smul (p := 0) (k := kN) (l₀ := lN 0)
    (f₀ := fun i => frameN i 0) two_pos (mink_mem_two t)
  refine ⟨h, ?_⟩
  rw [h, mink_coneArea]
  ring

theorem mink_coneTheta_two {t : ℝ} (ht : 0 < t) :
    minkowskiSpacetime.coneTheta 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        2 * minkowskiSpacetime.coneTheta 0 kN (lN 0) (fun i => frameN i 0) (2 * t) ∧
      minkowskiSpacetime.coneTheta 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        2 / t := by
  have h := mink_isConeFrame.coneTheta_smul two_pos (mink_mem_two t)
    (by rw [mink_coneArea]; positivity)
  refine ⟨h, ?_⟩
  rw [h, mink_coneTheta (by positivity)]
  field_simp

/-- **Screen reflection** `(e₂, e₃) ↦ (e₃, e₂)` is legal and leaves the area unchanged (general
frame independence instantiated). -/
theorem mink_coneArea_reflect :
    minkowskiSpacetime.IsConeFrame 0 kN (lN 0) ![frameN 1 0, frameN 0 0] ∧
      ∀ t, minkowskiSpacetime.coneArea 0 kN (lN 0) ![frameN 1 0, frameN 0 0] t = t ^ 2 := by
  have hF : minkowskiSpacetime.IsConeFrame 0 kN (lN 0) ![frameN 1 0, frameN 0 0] := by
    refine ⟨mink_isConeFrame.null_k, mink_isConeFrame.null_l, mink_isConeFrame.cross,
      fun j => ?_, fun j => ?_, fun i j => ?_⟩
    · fin_cases j <;> simp [mink_g, kN, frameN, eta_ev]
    · fin_cases j <;> simp [mink_g, lN, frameN, eta_ev]
    · fin_cases i <;> fin_cases j <;> simp [mink_g, frameN, eta_ev, sgn]
  refine ⟨hF, fun t => ?_⟩
  rw [mink_isConeFrame.coneArea_frame_indep hF (mink_mem t), mink_coneArea]

end Minkowski

end SingularityLab.Geometry
