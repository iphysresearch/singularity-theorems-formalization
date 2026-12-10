import SingularityLab.Geometry.Frame
import SingularityLab.MatrixODE.Amplitude
import SingularityLab.Scalar.ThetaBridge

/-!
# SG-02 C/D: geometric Raychaudhuri equations and geometric budget focusing

Here the matrix layer is fed with **geometric data**: `A = jacobiMat γ e J`, `P = jacobiMat' γ e J`
built from genuine Jacobi fields `J_j` along a geodesic `γ`, a parallel frame `e`, and the actual
tidal matrix `K = tidal γ e` (whose trace is the Ricci curvature).

* `raychaudhuri_timelike`: `θ' = −θ²/d − ‖Σ‖² − Ric(T,T)` (`d = dim − 1`);
  `raychaudhuri_timelike_four`: in dimension 4, coefficient `1/3`.
* `raychaudhuri_null`: `θ' = −θ²/d − ‖Σ‖² − Ric(k,k)` (screen, `d = dim − 2`);
  `raychaudhuri_null_four`: in dimension 4, coefficient `1/2`.
  The two are different theorems with different `d`; no common coefficient is reused.
* `scalar_bridge_timelike`: the SG-01 scalar hypothesis of `Scalar.scalar_raychaudhuri_iff`
  holds for the geometric amplitude with `σsq = ‖Σ‖²_F` and `R = Ric(T,T)`.
* `focusing_timelike` / `focusing_null` (D3): under `Ric ≥ −d a` and the budget conditions, the
  Jacobi matrix degenerates somewhere in `(t₀, t₁]`; `degenerate_timelike` / `degenerate_null`
  turn this into a nontrivial combination of the Jacobi fields vanishing (resp. lying in `span k`).
  This is a statement about the given Jacobi tensor (congruence); its interpretation as a point
  conjugate / focal point is in `Geometry.Conjugate`.  Nothing here is a completeness statement.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

/-- Continuity of the tidal matrix entries along a frame. -/
theorem continuousAt_tidal {γ : ℝ → E} {e : Fin d → ℝ → E} {t : ℝ} (hx : γ t ∈ M.U)
    (hγ : HasDerivAt γ (deriv γ t) t) (hT : ContinuousAt (deriv γ) t)
    (he : ∀ i, ContinuousAt (e i) t) (i j : Fin d) :
    ContinuousAt (fun s => M.tidal γ e s i j) t := by
  have hg : ContinuousAt (fun s => M.g (γ s)) t :=
    (M.differentiableAt_g hx).continuousAt.comp hγ.continuousAt
  exact (hg.clm_apply (he i)).clm_apply
    (M.continuousAt_riem_along hx hγ.continuousAt (he j) hT hT)

section Timelike

variable {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

/-- Matrix data of a timelike congruence, with orthogonality propagated from `t₀`. -/
theorem timelike_matrix_data (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0) :
    (∀ t ∈ S, HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t) ∧
    (∀ t ∈ S, HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t) ∧
    (∀ t ∈ S, (M.tidal γ e t)ᵀ = M.tidal γ e t) := by
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 := fun j t ht =>
    (M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ht₀ (hperp0 j)
      (hperp1 j) t ht).1
  exact ⟨fun t ht => (M.jacobi_matrix_timelike hF hdim hJ hperp ht).1,
    fun t ht => (M.jacobi_matrix_timelike hF hdim hJ hperp ht).2,
    fun t ht => M.tidal_symm (hF.mem_U t ht)⟩

/-- **Raychaudhuri equation for timelike geodesic congruences** (from the geometry). -/
theorem raychaudhuri_timelike (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (hd : d ≠ 0)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    {t : ℝ} (ht : t ∈ S) (hdet : (M.jacobiMat γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
      (-(theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / d) -
        frobSq (shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
        M.ricci (γ t) (deriv γ t) (deriv γ t)) t := by
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ht₀ hperp0 hperp1
  have hWt := wronskian_const hSo hSc hA hP hK ht ht₀
  rw [hW0] at hWt
  have h := raychaudhuri (by exact_mod_cast hd) (hA t ht) (hP t ht) hdet (B_symm hWt hdet)
  rwa [M.tidal_trace_timelike hF hdim ht] at h

/-- Dimension four: `θ' = −θ²/3 − ‖Σ‖² − Ric(T,T)`. -/
theorem raychaudhuri_timelike_four {e J : Fin 3 → ℝ → E} (hSo : IsOpen S)
    (hSc : IsPreconnected S) (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = 4)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    {t : ℝ} (ht : t ∈ S) (hdet : (M.jacobiMat γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
      (-(theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / 3) -
        frobSq (shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
        M.ricci (γ t) (deriv γ t) (deriv γ t)) t := by
  have h := M.raychaudhuri_timelike hSo hSc hF hdim (by norm_num) hJ ht₀ hperp0 hperp1 hW0 ht hdet
  simpa using h

/-- **Instantiation of the SG-01 scalar bridge**: for the geometric amplitude
`W = (det A / det A(t₀))^{1/d}` (on the branch `det A/det A(t₀) > 0`), the hypothesis of
`Scalar.scalar_raychaudhuri_iff` holds with `σsq = ‖Σ‖²_F` and `R = Ric(T,T)`, and
`Scalar.expansion d W W' = θ`. -/
theorem scalar_bridge_timelike (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (hd : d ≠ 0)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    {t : ℝ} (ht : t ∈ S) (hr : 0 < detRatio (M.jacobiMat γ e J) t₀ t) :
    let W := amplitude d (M.jacobiMat γ e J) t₀
    let W' := fun s => W s * theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s) / d
    Scalar.expansion d W W' t = theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ∧
    deriv (Scalar.expansion d W W') t =
      -(Scalar.expansion d W W' t ^ 2 / d) -
        frobSq (shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
        M.ricci (γ t) (deriv γ t) (deriv γ t) := by
  intro W W'
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ht₀ hperp0 hperp1
  have hdet : (M.jacobiMat γ e J t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hr
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hWt := wronskian_const hSo hSc hA hP hK ht ht₀
  rw [hW0] at hWt
  have hW : HasDerivAt W (W' t) t := hasDerivAt_amplitude (hA t ht) h0 hr
  have hW' := hasDerivAt_amplitude_deriv hd (hA t ht) (hP t ht) h0 hr (B_symm hWt hdet)
  have hWpos : W t ≠ 0 := amplitude_pos.ne'
  have hexp : Scalar.expansion d W W' t = theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) := by
    simp only [Scalar.expansion, W']
    field_simp
  refine ⟨hexp, ?_⟩
  rw [Scalar.scalar_raychaudhuri_iff (W'' := fun s =>
      -((M.tidal γ e s).trace + frobSq (shear (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))) *
        amplitude d (M.jacobiMat γ e J) t₀ s / d) hd' hW hW' hWpos,
    M.tidal_trace_timelike hF hdim ht]
  ring

/-- **Geometric budget focusing, timelike (D3).**  For genuine Jacobi fields along a geodesic with
a parallel orthonormal frame, `A(t₀)` invertible, zero initial Wronskian, initial expansion
`θ(t₀) = −dκ`, `Ric(T,T) ≥ −d a` on `[t₀,t₁]` and the budget conditions, the Jacobi matrix
degenerates at some `t ∈ (t₀, t₁]`. -/
theorem focusing_timelike (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ t₁ κ : ℝ} {a : ℝ → ℝ} (hsub : Icc t₀ t₁ ⊆ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    (hθ0 : theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t))
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (M.jacobiMat γ e J t).det = 0 := by
  by_cases hT : t₀ ≤ t₁
  swap
  · exfalso
    push Not at hT
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ S := hsub ⟨le_rfl, hT⟩
  obtain ⟨hA, hP, hK⟩ := M.timelike_matrix_data hSo hSc hF hdim hJ ht₀ hperp0 hperp1
  have hKc : ContinuousOn (fun t => (M.tidal γ e t).trace) (Icc t₀ t₁) := by
    intro t ht
    have htS := hsub ht
    simp only [Matrix.trace, Matrix.diag]
    have hc : ContinuousAt (fun s => ∑ i, M.tidal γ e s i i) t :=
      tendsto_finsetSum _ fun i _ => M.continuousAt_tidal (hF.mem_U t htS) (hF.hasDerivAt_γ t htS)
        (hF.geodesic t htS).continuousAt (fun i => (hF.parallel i t htS).continuousAt) i i
    exact hc.continuousWithinAt
  exact matrix_budget_focusing hSo hSc hd hsub hA hP hK hKc h0 hW0 hθ0 ha_cont ha_nonneg
    (fun t ht => by rw [M.tidal_trace_timelike hF hdim (hsub ht)]; exact hRic t ht)
    hbudget hlen

/-- Degeneration of the Jacobi matrix means a nontrivial combination of the Jacobi fields
vanishes (timelike case): `Σ c_j J_j(t) = 0`, while `Σ c_j J_j(t₀) ≠ 0`. -/
theorem degenerate_timelike (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    {t₀ t : ℝ} (ht : t ∈ S) (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hperp : ∀ j, M.g (γ t) (deriv γ t) (J j t) = 0) (hdet : (M.jacobiMat γ e J t).det = 0) :
    ∃ c : Fin d → ℝ, c ≠ 0 ∧ ∑ j, c j • J j t = 0 ∧ ∑ j, c j • J j t₀ ≠ 0 := by
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hcomp : ∀ i, M.g (γ t) (e i t) (∑ j, c j • J j t) = 0 := by
    intro i
    have := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply] at this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨c, hc, ?_, ?_⟩
  · have hv : M.g (γ t) (deriv γ t) (∑ j, c j • J j t) = 0 := by
      simp [map_sum, map_smul, hperp]
    rw [M.timelike_expand (hF.mem_U t ht) (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht)
      hdim hv]
    simp [hcomp]
  · intro h0'
    have hinj : M.jacobiMat γ e J t₀ *ᵥ c = 0 := by
      ext i
      have := congrArg (M.g (γ t₀) (e i t₀)) h0'
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
      simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hc (Matrix.eq_zero_of_mulVec_eq_zero h0 hinj)

end Timelike

section Null

variable {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}

theorem null_matrix_data (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0) :
    (∀ t ∈ S, HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t) ∧
    (∀ t ∈ S, HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t) ∧
    (∀ t ∈ S, (M.tidal γ e t)ᵀ = M.tidal γ e t) := by
  have hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0 := fun j t ht =>
    (M.jacobi_perp hSo hSc hF.mem_U hF.hasDerivAt_γ hF.geodesic (hJ j) ht₀ (hperp0 j)
      (hperp1 j) t ht).1
  exact ⟨fun t ht => (M.jacobi_matrix_null hF hdim hJ hperp ht).1,
    fun t ht => (M.jacobi_matrix_null hF hdim hJ hperp ht).2,
    fun t ht => M.tidal_symm (hF.mem_U t ht)⟩

/-- **Raychaudhuri (Sachs) equation for null geodesic congruences** on the screen. -/
theorem raychaudhuri_null (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : d ≠ 0)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    {t : ℝ} (ht : t ∈ S) (hdet : (M.jacobiMat γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
      (-(theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / d) -
        frobSq (shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
        M.ricci (γ t) (deriv γ t) (deriv γ t)) t := by
  obtain ⟨hA, hP, hK⟩ := M.null_matrix_data hSo hSc hF hdim hJ ht₀ hperp0 hperp1
  have hWt := wronskian_const hSo hSc hA hP hK ht ht₀
  rw [hW0] at hWt
  have h := raychaudhuri (by exact_mod_cast hd) (hA t ht) (hP t ht) hdet (B_symm hWt hdet)
  rwa [M.tidal_trace_null hF hdim ht] at h

/-- Dimension four: `θ' = −θ²/2 − ‖Σ‖² − Ric(k,k)`. -/
theorem raychaudhuri_null_four {e J : Fin 2 → ℝ → E} (hSo : IsOpen S)
    (hSc : IsPreconnected S) (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = 4)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    {t : ℝ} (ht : t ∈ S) (hdet : (M.jacobiMat γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
      (-(theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / 2) -
        frobSq (shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
        M.ricci (γ t) (deriv γ t) (deriv γ t)) t := by
  have h := M.raychaudhuri_null hSo hSc hF hdim (by norm_num) hJ ht₀ hperp0 hperp1 hW0 ht hdet
  simpa using h

/-- **Geometric budget focusing, null (D3).** -/
theorem focusing_null (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S) {t₀ t₁ κ : ℝ} {a : ℝ → ℝ} (hsub : Icc t₀ t₁ ⊆ S)
    (hperp0 : ∀ j, M.g (γ t₀) (deriv γ t₀) (J j t₀) = 0)
    (hperp1 : ∀ j, M.g (γ t₀) (deriv γ t₀) (M.covD γ (J j) t₀) = 0)
    (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hW0 : wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0)
    (hθ0 : theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t))
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (M.jacobiMat γ e J t).det = 0 := by
  by_cases hT : t₀ ≤ t₁
  swap
  · exfalso
    push Not at hT
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ S := hsub ⟨le_rfl, hT⟩
  obtain ⟨hA, hP, hK⟩ := M.null_matrix_data hSo hSc hF hdim hJ ht₀ hperp0 hperp1
  have hKc : ContinuousOn (fun t => (M.tidal γ e t).trace) (Icc t₀ t₁) := by
    intro t ht
    have htS := hsub ht
    simp only [Matrix.trace, Matrix.diag]
    have hc : ContinuousAt (fun s => ∑ i, M.tidal γ e s i i) t :=
      tendsto_finsetSum _ fun i _ => M.continuousAt_tidal (hF.mem_U t htS) (hF.hasDerivAt_γ t htS)
        (hF.geodesic t htS).continuousAt (fun i => (hF.parallel i t htS).continuousAt) i i
    exact hc.continuousWithinAt
  exact matrix_budget_focusing hSo hSc hd hsub hA hP hK hKc h0 hW0 hθ0 ha_cont ha_nonneg
    (fun t ht => by rw [M.tidal_trace_null hF hdim (hsub ht)]; exact hRic t ht)
    hbudget hlen

/-- Null degeneration: a nontrivial combination of the Jacobi fields lies in `span k` at `t`
(vanishes in the screen quotient `k⊥ / span k`), while it does not at `t₀`. -/
theorem degenerate_null (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) (h0 : (M.jacobiMat γ e J t₀).det ≠ 0)
    (hperp : ∀ j, M.g (γ t) (deriv γ t) (J j t) = 0) (hdet : (M.jacobiMat γ e J t).det = 0) :
    ∃ c : Fin d → ℝ, c ≠ 0 ∧ (∃ α : ℝ, ∑ j, c j • J j t = α • deriv γ t) ∧
      ∀ α : ℝ, ∑ j, c j • J j t₀ ≠ α • deriv γ t₀ := by
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hcomp : ∀ i, M.g (γ t) (e i t) (∑ j, c j • J j t) = 0 := by
    intro i
    have := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply] at this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨c, hc, ?_, ?_⟩
  · set v := ∑ j, c j • J j t with hvdef
    have hv : M.g (γ t) (deriv γ t) v = 0 := by
      simp [hvdef, map_sum, map_smul, hperp]
    have hexp := M.null_expand (hF.mem_U t ht) (hF.null t ht) (hF.null_l t ht)
      (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim hv
    refine ⟨-M.g (γ t) (l t) v, ?_⟩
    calc v = -M.g (γ t) (l t) v • deriv γ t + ∑ i, M.g (γ t) (e i t) v • e i t := hexp
      _ = -M.g (γ t) (l t) v • deriv γ t := by simp [hcomp]
  · intro α h0'
    have hinj : M.jacobiMat γ e J t₀ *ᵥ c = 0 := by
      ext i
      have := congrArg (M.g (γ t₀) (e i t₀)) h0'
      simp only [map_sum, map_smul, smul_eq_mul] at this
      rw [M.symm (hF.mem_U t₀ ht₀) (e i t₀), hF.perp_k t₀ ht₀ i, mul_zero] at this
      simp only [Matrix.mulVec, dotProduct, jacobiMat, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hc (Matrix.eq_zero_of_mulVec_eq_zero h0 hinj)

end Null

end LorentzMetric

end SingularityLab.Geometry
