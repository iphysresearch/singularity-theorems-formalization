import SingularityLab.Geometry.SG32Bridge

/-!
# SG-32 main line: controls on the actual `C²` Minkowski space-time `Smink`

Closes the five C1 control targets of `SG32Spec` (`d = 2`, `E4`, single global chart).

* Calculus on `Smink`: every chart is the identity, `g = η`, `Γ = 0`, `R = 0`, so `D_t` is the
  ordinary derivative and straight lines are actual space-time geodesics on `ℝ`.
* The unit sphere `sphS u = (0, u₀, u₁, √(1 − u₀² − u₁²))`: `ellIn = ∂_t − sphS`,
  `ellOut = ∂_t + sphS`; normality on the open disc from `|x(u)|² ≡ 1` (its line derivative is
  `2⟨x, ∂_w x⟩ = 0`); at `u = 0`: `∂_wσ = (0, w₀, w₁, 0)`, `∇_wℓ = ∓∂_wσ`, so `χ = ∓1`, `θ = ∓2`.
* The maximal null normal geodesics are the lines `(t, 0, 0, 1 ∓ t)` on `ℝ` (frozen
  `maxGeo_spec`), the surface Jacobi fields are `(1 ∓ t)∂_aσ` (Jacobi uniqueness).
* `CtlSphereConsumer` applies the general `trappedNormalDichotomy` (G5) and forces `t₁ = 1`.
* `CtlNonNormal`: the plane with `ellP = (1, 0, u₀, 1)`: `χ₁₀ = 1 ≠ 0 = χ₀₁`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-! ### Calculus on `Smink` -/

theorem chartAt_E4 (x : E4) : chartAt E4 x = OpenPartialHomeomorph.refl E4 := chartAt_self_eq

theorem chartAt_E4_apply (x y : E4) : chartAt E4 x y = y := by rw [chartAt_E4]; rfl

theorem smink_met (x : E4) : Smink.met x = Minkowski.minkowski.toC2 := rfl

theorem smink_g (x y : E4) : (Smink.met x).g y = Minkowski.eta := rfl

theorem smink_Γ (x y : E4) : (Smink.met x).Γ y = 0 := by
  show Minkowski.minkowski.toC2.Γ y = 0
  exact Minkowski.minkowski_Γ y

theorem smink_gA (G : ℝ → E4) (V W : ℝ → E4) (t : ℝ) :
    Smink.gA G V W t = Minkowski.eta (V t) (W t) := rfl

theorem rep_E4 (G V : ℝ → E4) (t : ℝ) : rep (chartAt E4 (G t)) G V = V := by
  funext r
  show trD (chartAt E4 (G r)) (chartAt E4 (G t)) (G r) (V r) = V r
  rw [chartAt_E4, chartAt_E4, trD_self (mem_univ _)]
  rfl

theorem vel_E4 (G : ℝ → E4) (t : ℝ) : vel (E := E4) G t = deriv G t := by
  simp only [vel, chartAt_E4_apply]

theorem covDA_smink {G F : ℝ → E4} {F' : E4} {t : ℝ} (hF : HasDerivAt F F' t) :
    Smink.covDA G F t = F' := by
  unfold LorentzSpacetimeC2.covDA
  rw [rep_E4]
  show deriv F t + (Smink.met (G t)).Γ _ _ _ = F'
  rw [smink_Γ, hF.deriv]
  simp

theorem alongDiffAt_E4 {G F : ℝ → E4} {t : ℝ} (hF : DifferentiableAt ℝ F t) :
    AlongDiffAt G F t := by
  unfold AlongDiffAt
  rw [rep_E4]
  exact hF

theorem riemA_smink (G : ℝ → E4) (U V W : ℝ → E4) (t : ℝ) : Smink.riemA G U V W t = 0 := by
  show Minkowski.minkowski.toC2.riem _ _ _ _ = 0
  exact Minkowski.minkowski_riem _ _ _ _

theorem ricA_smink (G : ℝ → E4) (t : ℝ) : Smink.ricA G t = 0 := by
  show Minkowski.minkowski.toC2.ricci _ _ _ = 0
  exact Minkowski.minkowski_ricci _ _ _

/-- Straight lines are actual space-time geodesics of `Smink` on `ℝ`. -/
theorem line_geod (p v : E4) : Smink.IsSpacetimeGeodesic (fun t => p + t • v) univ := by
  have hd : ∀ t, HasDerivAt (fun s : ℝ => p + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hdd : deriv (fun s : ℝ => p + s • v) = fun _ => v := funext fun t => (hd t).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ⟨OpenPartialHomeomorph.refl E4,
    chartedSpaceSelf_atlas.2 rfl, univ, mem_univ _, subset_rfl, fun _ _ => mem_univ _, ?_⟩⟩
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _, fun s _ => ?_,
    fun s _ => ?_⟩
  · show HasDerivAt (fun s : ℝ => p + s • v) (deriv (fun s : ℝ => p + s • v) s) s
    rw [hdd]; exact hd s
  · show HasDerivAt (deriv fun s : ℝ => p + s • v)
      (-(Smink.met (p + s • v)).Γ (p + s • v) (deriv (fun s : ℝ => p + s • v) s)
        (deriv (fun s : ℝ => p + s • v) s)) s
    rw [hdd, smink_Γ]
    simpa using hasDerivAt_const s v

/-! ### The sphere: calculus -/

/-- `1 − u₀² − u₁²`. -/
noncomputable def rr (u : Fin 2 → ℝ) : ℝ := 1 - u 0 ^ 2 - u 1 ^ 2

theorem contDiff_rr : ContDiff ℝ 2 rr :=
  (contDiff_const.sub ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2)).sub
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)

theorem rr_zero : rr 0 = 1 := by simp [rr]

theorem eventually_rr_pos : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℝ), 0 < rr u :=
  contDiff_rr.continuous.continuousAt.eventually (lt_mem_nhds (by rw [rr_zero]; norm_num))

theorem sphS_apply (u : Fin 2 → ℝ) : sphS u = ![0, u 0, u 1, Real.sqrt (rr u)] := rfl

theorem ellIn_eq : ellIn = fun u => ev 0 - sphS u := by
  funext u k
  fin_cases k <;> simp [ellIn, sphS, ev]

theorem ellOut_eq : ellOut = fun u => ev 0 + sphS u := by
  funext u k
  fin_cases k <;> simp [ellOut, sphS, ev]

theorem sphS_contDiffAt {u : Fin 2 → ℝ} (hu : 0 < rr u) : ContDiffAt ℝ 2 sphS u := by
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [sphS] using contDiffAt_const
  · simpa [sphS] using (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
  · simpa [sphS] using (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
  · simpa [sphS, rr] using contDiff_rr.contDiffAt.sqrt hu.ne'

theorem fderiv_apply_of_line {f : (Fin 2 → ℝ) → E4} {u w : Fin 2 → ℝ} {v : E4}
    (hf : DifferentiableAt ℝ f u) (h : HasDerivAt (fun s : ℝ => f (u + s • w)) v 0) :
    fderiv ℝ f u w = v :=
  (hasDerivAt_line hf w).unique h

theorem sphS_fderiv_zero (w : Fin 2 → ℝ) : fderiv ℝ sphS 0 w = ![0, w 0, w 1, 0] := by
  refine fderiv_apply_of_line ((sphS_contDiffAt (by rw [rr_zero]; norm_num)).differentiableAt
    (by norm_num)) ?_
  have h1 : HasDerivAt (fun s : ℝ => rr (0 + s • w)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (w 0 ^ 2 + w 1 ^ 2)).const_sub 1
    have he : (fun s : ℝ => rr (0 + s • w)) = fun s => 1 - (w 0 ^ 2 + w 1 ^ 2) * s ^ 2 := by
      funext s; simp [rr]; ring
    rw [he]; simpa using h
  have h2 := h1.sqrt (by simp [rr])
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun s : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => (0 + s • w) 0) (w 0) 0
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 0)
  · show HasDerivAt (fun s : ℝ => (0 + s • w) 1) (w 1) 0
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 1)
  · show HasDerivAt (fun s : ℝ => Real.sqrt (rr (0 + s • w))) 0 0
    simpa using h2

/-- On the open disc: `∂_w σ` has zero time component and is orthogonal to `x(u)`. -/
theorem sphS_fderiv_perp {u : Fin 2 → ℝ} (hu : 0 < rr u) (w : Fin 2 → ℝ) :
    fderiv ℝ sphS u w 0 = 0 ∧
      sphS u 1 * fderiv ℝ sphS u w 1 + sphS u 2 * fderiv ℝ sphS u w 2 +
        sphS u 3 * fderiv ℝ sphS u w 3 = 0 := by
  have hd := hasDerivAt_line ((sphS_contDiffAt hu).differentiableAt (by norm_num)) w
  have hc := fun k => hasDerivAt_pi.1 hd k
  refine ⟨?_, ?_⟩
  · exact (hc 0).unique (by simpa [sphS] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · have hN := (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
    have hev : (fun s : ℝ => sphS (u + s • w) 1 ^ 2 + sphS (u + s • w) 2 ^ 2 +
        sphS (u + s • w) 3 ^ 2) =ᶠ[𝓝 0] fun _ => 1 := by
      have hcont : ContinuousAt (fun s : ℝ => rr (u + s • w)) 0 :=
        (contDiff_rr.continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds (by simpa using hu))] with s hs
      show (u + s • w) 0 ^ 2 + (u + s • w) 1 ^ 2 + Real.sqrt (rr (u + s • w)) ^ 2 = 1
      rw [Real.sq_sqrt hs.le]
      simp only [rr]
      ring
    have h0 := (hN.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simp only [zero_smul, add_zero] at h0
    norm_num at h0
    linarith

/-! ### Surface quantities on `Smink` -/

theorem surfRead_E4 (σ : (Fin 2 → ℝ) → E4) (u₀ : Fin 2 → ℝ) : surfRead (E := E4) σ u₀ = σ :=
  funext fun _ => chartAt_E4_apply _ _

theorem gBase_E4 (σ : (Fin 2 → ℝ) → E4) (u₀ : Fin 2 → ℝ) : gBase Smink σ u₀ = Minkowski.eta :=
  rfl

theorem surfTan_E4 (σ : (Fin 2 → ℝ) → E4) (u₀ w : Fin 2 → ℝ) :
    surfTan (E := E4) σ u₀ w = fderiv ℝ σ u₀ w := by
  rw [surfTan, surfRead_E4]

theorem nullWeingarten_E4 (σ : (Fin 2 → ℝ) → E4) (ℓ : (Fin 2 → ℝ) → E4) (u₀ w : Fin 2 → ℝ) :
    nullWeingarten Smink σ ℓ u₀ w = fderiv ℝ ℓ u₀ w := by
  simp [nullWeingarten, smink_Γ]

theorem sph_surfTan (w : Fin 2 → ℝ) : surfTan (E := E4) sphS 0 w = ![0, w 0, w 1, 0] := by
  rw [surfTan_E4, sphS_fderiv_zero]

theorem rr_zero_pos : (0 : ℝ) < rr 0 := by rw [rr_zero]; norm_num

/-- The null normals `ellE ε = ∂_t + ε x(u)` (`ε = −1`: ingoing, `ε = 1`: outgoing). -/
noncomputable def ellE (ε : ℝ) (u : Fin 2 → ℝ) : E4 := ev 0 + ε • sphS u

theorem ellIn_eq' : ellIn = ellE (-1) := by
  funext u k
  fin_cases k <;> simp [ellIn, ellE, sphS, ev]

theorem ellOut_eq' : ellOut = ellE 1 := by
  funext u k
  fin_cases k <;> simp [ellOut, ellE, sphS, ev]

theorem ellE_contDiffAt (ε : ℝ) {u : Fin 2 → ℝ} (hu : 0 < rr u) : ContDiffAt ℝ 2 (ellE ε) u :=
  contDiffAt_const.add ((sphS_contDiffAt hu).const_smul ε)

theorem ellE_fderiv_zero (ε : ℝ) (w : Fin 2 → ℝ) :
    fderiv ℝ (ellE ε) 0 w = ε • (![0, w 0, w 1, 0] : E4) := by
  have hd : DifferentiableAt ℝ sphS 0 :=
    (sphS_contDiffAt rr_zero_pos).differentiableAt (by norm_num)
  show fderiv ℝ (fun u => ev 0 + ε • sphS u) 0 w = _
  have h : HasFDerivAt (fun u => ε • sphS u) (ε • fderiv ℝ sphS 0) 0 :=
    hd.hasFDerivAt.const_smul ε
  rw [fderiv_const_add, h.fderiv, _root_.smul_apply, sphS_fderiv_zero]

theorem ellE_zero (ε : ℝ) : ellE ε 0 = ![1, 0, 0, ε] := by
  funext k
  fin_cases k <;> simp [ellE, sphS, ev]

theorem sphS_zero : sphS 0 = ![0, 0, 0, 1] := by
  funext k
  fin_cases k <;> simp [sphS]

theorem weingarten_ellE (ε : ℝ) (w : Fin 2 → ℝ) :
    nullWeingarten Smink sphS (ellE ε) 0 w = ε • surfTan (E := E4) sphS 0 w := by
  rw [nullWeingarten_E4, ellE_fderiv_zero, sph_surfTan]

theorem prem_ellE {ε : ℝ} (hε : ε ^ 2 = 1) : IsNullNormalSurfaceAt Smink sphS (ellE ε) 0 := by
  refine ⟨Filter.Eventually.of_forall fun _ => by rw [chartAt_E4]; exact mem_univ _, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [surfRead_E4]; exact sphS_contDiffAt rr_zero_pos
  · exact (ellE_contDiffAt ε rr_zero_pos).of_le (by norm_num)
  · intro w hw
    rw [gBase_E4, sph_surfTan, Minkowski.eta_apply]
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    show 0 < -(0 * 0) + w 0 * w 0 + w 1 * w 1 + 0 * 0
    rcases hw' with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 1)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 0)]
  · filter_upwards [eventually_rr_pos] with u hu
    rw [surfRead_E4]
    refine ⟨?_, fun w => ?_⟩
    · show Minkowski.eta (ellE ε u) (ellE ε u) = 0
      rw [Minkowski.eta_apply]
      have hs : Real.sqrt (rr u) ^ 2 = rr u := Real.sq_sqrt hu.le
      show -((1 + ε * 0) * (1 + ε * 0)) + (0 + ε * u 0) * (0 + ε * u 0) +
        (0 + ε * u 1) * (0 + ε * u 1) + (0 + ε * Real.sqrt (rr u)) * (0 + ε * Real.sqrt (rr u)) = 0
      have : (0 + ε * Real.sqrt (rr u)) * (0 + ε * Real.sqrt (rr u)) = ε ^ 2 * rr u := by
        rw [show (0 + ε * Real.sqrt (rr u)) * (0 + ε * Real.sqrt (rr u)) =
          ε ^ 2 * Real.sqrt (rr u) ^ 2 by ring, hs]
      rw [this, hε]
      simp only [rr]
      nlinarith [hε]
    · show Minkowski.eta (ellE ε u) (fderiv ℝ sphS u w) = 0
      obtain ⟨h0, h1⟩ := sphS_fderiv_perp hu w
      rw [Minkowski.eta_apply, h0]
      show -((1 + ε * 0) * 0) + (0 + ε * sphS u 1) * _ + (0 + ε * sphS u 2) * _ +
        (0 + ε * sphS u 3) * _ = 0
      linear_combination ε * h1
  · intro h
    have := congrFun h 0
    simp [ellE, sphS, ev] at this

theorem ortho_uStd : IsOrthonormalTangent Smink sphS 0 uStd := by
  intro a b
  rw [gBase_E4, sph_surfTan, sph_surfTan, Minkowski.eta_apply]
  fin_cases a <;> fin_cases b <;> simp [uStd]

theorem chiMat_ellE (ε : ℝ) : chiMat Smink sphS (ellE ε) 0 uStd = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  simp only [chiMat, chiForm, weingarten_ellE, gBase_E4, map_smul, sph_surfTan]
  rw [Minkowski.eta_apply]
  fin_cases a <;> fin_cases b <;> simp [uStd]

theorem nullExpansion_ellE (ε : ℝ) : nullExpansion Smink sphS (ellE ε) 0 uStd = 2 * ε := by
  rw [nullExpansion, chiMat_ellE, Matrix.trace_smul, Matrix.trace_one]
  simp; ring

/-- The line `t ↦ sphS 0 + t • ellE ε 0`. -/
noncomputable def lineE (ε : ℝ) (t : ℝ) : E4 := sphS 0 + t • ellE ε 0

theorem hasDerivAt_lineE (ε t : ℝ) : HasDerivAt (lineE ε) (ellE ε 0) t := by
  show HasDerivAt (fun t : ℝ => sphS 0 + t • ellE ε 0) (ellE ε 0) t
  simpa using ((hasDerivAt_id t).smul_const (ellE ε 0)).const_add (sphS 0)

theorem normal_ellE (ε : ℝ) :
    normalDom Smink sphS (ellE ε) 0 = univ ∧ normalGeo Smink sphS (ellE ε) 0 = lineE ε := by
  have hg := line_geod (sphS 0) (ellE ε 0)
  have hv : vel (E := E4) (lineE ε) 0 = ellE ε 0 := by rw [vel_E4]; exact (hasDerivAt_lineE ε 0).deriv
  obtain ⟨hsub, heq⟩ := (Smink.maxGeo_spec (sphS 0) (ellE ε 0) 0).2.2.2.2 (lineE ε) univ hg
    (mem_univ 0) (by simp [lineE]) hv
  exact ⟨eq_univ_of_univ_subset hsub, (funext fun t => (heq (mem_univ t)).symm)⟩

theorem vel_normal_ellE (ε t : ℝ) :
    vel (E := E4) (normalGeo Smink sphS (ellE ε) 0) t = ellE ε 0 := by
  rw [(normal_ellE ε).2, vel_E4]; exact (hasDerivAt_lineE ε t).deriv

/-- Linear fields `(1 + ε t) V` are Jacobi fields along every curve of `Smink`. -/
theorem jac_lin (G : ℝ → E4) (ε : ℝ) (V : E4) :
    Smink.IsJacobiAlong G (fun t => (1 + ε * t) • V) univ ∧
      ∀ t, Smink.covDA G (fun t => (1 + ε * t) • V) t = ε • V := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => (1 + ε * t) • V) (ε • V) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul ε).const_add 1).smul_const V
  have hcov : Smink.covDA G (fun t => (1 + ε * t) • V) = fun _ => ε • V :=
    funext fun t => covDA_smink (hd t)
  refine ⟨fun t _ => ⟨⟨alongDiffAt_E4 (hd t).differentiableAt, ?_⟩, ?_⟩,
    fun t => covDA_smink (hd t)⟩
  · rw [hcov]; exact alongDiffAt_E4 (differentiableAt_const _)
  · rw [hcov, covDA_smink (hasDerivAt_const t (ε • V)), riemA_smink, add_zero]

theorem surfJac_ellE {ε : ℝ} {J : Fin 2 → ℝ → E4}
    (hJ : IsSurfaceJacobi Smink sphS (ellE ε) 0 uStd J) (a : Fin 2) (t : ℝ) :
    J a t = (1 + ε * t) • surfTan (E := E4) sphS 0 (uStd a) := by
  obtain ⟨hD, hG⟩ := normal_ellE ε
  have hγ := normalGeo_geod Smink (σ := sphS) (ℓ := ellE ε) (u₀ := 0)
  rw [hD] at hγ
  have hJa := hJ.1 a
  rw [hD] at hJa
  obtain ⟨hL, hLc⟩ := jac_lin (normalGeo Smink sphS (ellE ε) 0) ε (surfTan (E := E4) sphS 0 (uStd a))
  refine IsJacobiAlong.eqOn Smink hγ isOpen_univ isPreconnected_univ subset_rfl hJa hL
    (mem_univ 0) ?_ ?_ (mem_univ t)
  · rw [hJ.2.1 a]; simp
  · rw [hJ.2.2 a, hLc, weingarten_ellE]

theorem exists_surfJac_ellE (ε : ℝ) :
    IsSurfaceJacobi Smink sphS (ellE ε) 0 uStd
      (fun a t => (1 + ε * t) • surfTan (E := E4) sphS 0 (uStd a)) := by
  obtain ⟨hD, -⟩ := normal_ellE ε
  refine ⟨fun a => ?_, fun a => by simp, fun a => ?_⟩
  · rw [hD]; exact (jac_lin _ ε _).1
  · rw [(jac_lin _ ε _).2, weingarten_ellE]

theorem no_focal_ellE {ε t : ℝ} (ht : 1 + ε * t ≠ 0) {c : Fin 2 → ℝ} (hc : c ≠ 0) (β : ℝ) :
    ∑ a, c a • ((1 + ε * t) • surfTan (E := E4) sphS 0 (uStd a)) ≠ β • ellE ε 0 := by
  intro h
  have hL : ∑ a, c a • ((1 + ε * t) • surfTan (E := E4) sphS 0 (uStd a)) =
      ![0, (1 + ε * t) * c 0, (1 + ε * t) * c 1, 0] := by
    funext k
    fin_cases k <;> simp [Fin.sum_univ_two, sph_surfTan, uStd] <;> ring
  rw [hL, ellE_zero] at h
  have h1 : (1 + ε * t) * c 0 = 0 := by have := congrFun h 1; simpa using this
  have h2 : (1 + ε * t) * c 1 = 0 := by have := congrFun h 2; simpa using this
  apply hc
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.1 h1).resolve_left ht
  · simpa using (mul_eq_zero.1 h2).resolve_left ht

/-! ### The five controls -/

/-- **Ctl-1.** -/
theorem ctlSphereIn : CtlSphereIn := by
  unfold CtlSphereIn
  rw [ellIn_eq']
  obtain ⟨hD, hG⟩ := normal_ellE (-1)
  refine ⟨prem_ellE (by norm_num), ortho_uStd, ?_, ?_, hD, fun t => ?_, fun t => ricA_smink _ t⟩
  · rw [chiMat_ellE, neg_one_smul]
  · rw [nullExpansion_ellE]; norm_num
  · rw [hG]
    show sphS 0 + t • ellE (-1) 0 = _
    rw [sphS_zero, ellE_zero]
    funext k
    fin_cases k <;> simp
    ring

/-- **Ctl-2.** -/
theorem ctlSphereSharp : CtlSphereSharp := by
  unfold CtlSphereSharp
  rw [ellIn_eq']
  intro J hJ
  refine ⟨fun a t => ?_, fun a => ?_, fun t ht c hc β => ?_⟩
  · rw [surfJac_ellE hJ]; congr 1; ring
  · rw [surfJac_ellE hJ]; norm_num
  · simp only [surfJac_ellE hJ, vel_normal_ellE]
    exact no_focal_ellE (by intro h; linarith [ht.2]) hc β

/-- Sharpness on the ingoing sphere: a focal time in `(0,1]` is `1`. -/
theorem sharp_in {J : Fin 2 → ℝ → E4} (hJ : IsSurfaceJacobi Smink sphS (ellE (-1)) 0 uStd J)
    {t₁ : ℝ} (h1 : t₁ ≤ 1) (hf : ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
      ∑ a, c a • J a t₁ = β • vel (E := E4) (normalGeo Smink sphS (ellE (-1)) 0) t₁) :
    t₁ = 1 := by
  obtain ⟨c, hc, β, hβ⟩ := hf
  by_contra hne
  have hlt : t₁ < 1 := lt_of_le_of_ne h1 hne
  simp only [surfJac_ellE hJ, vel_normal_ellE] at hβ
  exact no_focal_ellE (by intro h; linarith) hc β hβ

/-- **Ctl-3**: the general `trappedNormalDichotomy` applied to the ingoing sphere. -/
theorem ctlSphereConsumer : CtlSphereConsumer := by
  unfold CtlSphereConsumer
  rw [ellIn_eq']
  obtain ⟨hD, -⟩ := normal_ellE (-1)
  have hθ : nullExpansion Smink sphS (ellE (-1)) 0 uStd = -2 := by
    rw [nullExpansion_ellE]; norm_num
  have hb : (2 : ℝ) / -nullExpansion Smink sphS (ellE (-1)) 0 uStd = 1 := by
    rw [hθ]; norm_num
  have hprem := prem_ellE (ε := -1) (by norm_num)
  have hRic : ∀ t ∈ normalDom Smink sphS (ellE (-1)) 0, 0 ≤ t →
      0 ≤ Smink.ricA (normalGeo Smink sphS (ellE (-1)) 0) t := fun t _ _ => by
    rw [ricA_smink]
  refine ⟨Minkowski.finrank_E4, hprem, ortho_uStd, by rw [hθ]; norm_num, hRic,
    ⟨_, exists_surfJac_ellE (-1)⟩, hb, ?_, fun J hJ => ⟨fun t₁ _ h1 hf => sharp_in hJ
      (by rwa [hb] at h1) hf, ?_⟩⟩
  · rw [hb, hD]
    intro h
    exact lt_irrefl _ (h 1 (mem_univ _))
  · obtain ⟨n, e, hF, he0, hor⟩ := trappedNormalDichotomy Smink 2 Minkowski.finrank_E4
      (by norm_num) sphS (ellE (-1)) 0 uStd hprem ortho_uStd (by rw [hθ]; norm_num) hRic J hJ
    refine ⟨n, e, hF, he0, ?_⟩
    rcases hor with ⟨t₁, -, -, h1, -, hfoc, hf⟩ | hinc
    · have h1' : t₁ ≤ 1 := by
        have := h1; rw [hθ] at this; norm_num at this; exact this
      have := sharp_in hJ h1' hf
      subst this
      exact hfoc
    · have := hinc 1 (by rw [hD]; exact mem_univ _)
      rw [hθ] at this
      norm_num at this

/-- **Ctl-4**: outgoing sphere. -/
theorem ctlSphereOut : CtlSphereOut := by
  unfold CtlSphereOut
  rw [ellOut_eq']
  obtain ⟨hD, -⟩ := normal_ellE 1
  have hθ : nullExpansion Smink sphS (ellE 1) 0 uStd = 2 := by
    rw [nullExpansion_ellE]; norm_num
  refine ⟨prem_ellE (by norm_num), ortho_uStd, by rw [chiMat_ellE, one_smul], hθ, hD,
    fun J hJ t ht c hc β => ?_, fun J _ => ?_⟩
  · simp only [surfJac_ellE hJ, vel_normal_ellE]
    exact no_focal_ellE (by intro h; linarith) hc β
  · rw [hθ, hD]
    rintro (⟨t₁, -, h0, h1, -⟩ | h)
    · norm_num at h1; linarith
    · have := h 0 (mem_univ _)
      norm_num at this

/-! ### Ctl-5: the plane with a field null-normal only at `0` -/

theorem planeP_contDiff : ContDiff ℝ 2 planeP := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [planeP] using contDiff_const
  · simpa [planeP] using contDiff_apply ℝ ℝ (0 : Fin 2)
  · simpa [planeP] using contDiff_apply ℝ ℝ (1 : Fin 2)
  · simpa [planeP] using contDiff_const

theorem ellP_contDiff : ContDiff ℝ 2 ellP := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [ellP] using contDiff_const
  · simpa [ellP] using contDiff_const
  · simpa [ellP] using contDiff_apply ℝ ℝ (0 : Fin 2)
  · simpa [ellP] using contDiff_const

theorem planeP_fderiv (w : Fin 2 → ℝ) : fderiv ℝ planeP 0 w = ![0, w 0, w 1, 0] := by
  refine fderiv_apply_of_line (planeP_contDiff.differentiable (by norm_num) 0) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => (0 + s • w) 0) (w 0) 0
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 0)
  · show HasDerivAt (fun s : ℝ => (0 + s • w) 1) (w 1) 0
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 1)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _

theorem ellP_fderiv (w : Fin 2 → ℝ) : fderiv ℝ ellP 0 w = ![0, 0, w 0, 0] := by
  refine fderiv_apply_of_line (ellP_contDiff.differentiable (by norm_num) 0) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => (0 + s • w) 0) (w 0) 0
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 0)
  · show HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0
    exact hasDerivAt_const _ _

/-- **Ctl-5.** -/
theorem ctlNonNormal : CtlNonNormal := by
  have hT : ∀ w, surfTan (E := E4) planeP 0 w = ![0, w 0, w 1, 0] := fun w => by
    rw [surfTan_E4, planeP_fderiv]
  refine ⟨Filter.Eventually.of_forall fun _ => by rw [chartAt_E4]; exact mem_univ _, ?_,
    ellP_contDiff.contDiffAt.of_le (by norm_num), fun w hw => ?_, ?_, fun w => ?_, ?_, ?_, ?_⟩
  · rw [surfRead_E4]; exact planeP_contDiff.contDiffAt
  · rw [gBase_E4, hT, Minkowski.eta_apply]
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    show 0 < -(0 * 0) + w 0 * w 0 + w 1 * w 1 + 0 * 0
    rcases hw' with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 1)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 0)]
  · rw [gBase_E4, Minkowski.eta_apply]; simp [ellP]
  · rw [gBase_E4, hT, Minkowski.eta_apply]; simp [ellP]
  · intro h; have := congrFun h 0; simp [ellP] at this
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h.2.2.2.2.1
    have hy : dist (fun _ : Fin 2 => ε / 2) 0 < ε := by
      rw [dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h0 := (hball hy).1
    rw [surfRead_E4] at h0
    change Minkowski.eta (ellP fun _ => ε / 2) (ellP fun _ => ε / 2) = 0 at h0
    rw [Minkowski.eta_apply] at h0
    simp [ellP] at h0
    exact absurd h0 (by positivity)
  · intro h
    have := congrFun (congrFun h 0) 1
    simp only [Matrix.transpose_apply, chiMat, chiForm, nullWeingarten_E4, ellP_fderiv, hT,
      gBase_E4, Minkowski.eta_apply, uStd] at this
    simp at this

/-- All SG-32 main-line controls. -/
theorem sg32Controls : SG32Controls :=
  ⟨ctlSphereIn, ctlSphereSharp, ctlSphereConsumer, ctlSphereOut, ctlNonNormal⟩

end SG32Spec

end SingularityLab.Geometry
