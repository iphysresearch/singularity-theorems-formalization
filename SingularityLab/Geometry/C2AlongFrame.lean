import SingularityLab.Geometry.C2Along
import SingularityLab.Geometry.LorentzFrameAlg
import SingularityLab.MatrixODE.Riccati

/-!
# SG-20 core: parallel frames and the continuous tidal matrix along actual `C²` geodesics

For an arbitrary `S : LorentzSpacetimeC2 E X` and space-time geodesic `γ` on `I`:

* initial orthonormal frames from the actual Lorentz signature at `γ(t₀)` (timelike: `T⊥` of a
  unit velocity; null: auxiliary null `l` and screen of a **nonzero** null velocity) and their
  parallel transport to frames on the whole `I` (`transport_timelikeFrame`, `transport_nullFrame`;
  the velocity norm is the SG-19 conserved one, pairings are constant by `gA_const`);
* the actual tidal matrix `K_ij = g(e_i, R(e_j,γ')γ')`: symmetry (`tidalA_symm`, pair symmetry of
  the same `C²` curvature), continuity on `I` (`continuousOn_tidalA`; only `R` continuous),
  `tr K = Ric(γ',γ')` in both branches (`tidalA_trace_timelike`, `tidalA_trace_null`);
* `A' = P` (`hasMDerivAt_jacobiMatA`, product rule along `γ`) and `P' = −KA`
  (`hasMDerivAt_jacobiMatA'_timelike/_null`, Jacobi equation + frame expansion of `J ⊥ γ'`; in the
  null branch the tangential component drops out by `R(k,k)k = 0`);
* general matrix initial data and point-source data (`matrixInit_timelike/_null`,
  `pointSource_timelike/_null`, with vanishing Wronskian via the existing matrix-ODE layer).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

/-- Frame expansion of the tidal term for `v ⊥ T` (timelike). -/
theorem tidal_expand_timelike (hx : x ∈ M.U) (hT : M.g x T T = -1)
    (hTe : ∀ i, M.g x T (e i) = 0) (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {v : E} (hv : M.g x T v = 0) (w : E) :
    M.g x w (M.riem x v T T) = ∑ k, M.g x (e k) v * M.g x w (M.riem x (e k) T T) := by
  conv_lhs => rw [FormAlg.timelike_expand (M.isSymmForm_g hx) hT hTe hee hdim hv, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Frame expansion of the tidal term for `v ⊥ k` (null screen; tangential part drops out). -/
theorem tidal_expand_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : M.g x k v = 0) (w : E) :
    M.g x w (M.riem x v k k) = ∑ i, M.g x (e i) v * M.g x w (M.riem x (e i) k k) := by
  conv_lhs => rw [FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hv]
  have hkk : M.riem x k k k = 0 := M.riem_self _ _
  have hadd := (M.riemOp x k k).map_add (-M.g x l v • k) (∑ i, M.g x (e i) v • e i)
  simp only [riemOp_apply, map_smul, hkk, smul_zero, zero_add] at hadd
  rw [hadd, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-! ### Frames -/

/-- Initial timelike frame at `γ t₀` from the actual Lorentz signature. -/
theorem timelike_initial_frame (hdim : Module.finrank ℝ E = d + 1) (γ : ℝ → X) (t₀ : ℝ)
    (hunit : S.gA γ (vel γ) (vel γ) t₀ = -1) :
    ∃ e₀ : Fin d → E,
      (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
      ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) = if i = j then 1 else 0 :=
  FormAlg.exists_orthonormal_perp_timelike ((S.met (γ t₀)).lorentz _ (S.met_mem_U (γ t₀)))
    hunit hdim

/-- **Parallel transport of an initial timelike frame** to the whole interval. -/
theorem transport_timelikeFrame {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hunit : S.gA γ (vel γ) (vel γ) t₀ = -1) (e₀ : Fin d → E)
    (hperp₀ : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0)
    (hon₀ : ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
      if i = j then 1 else 0) :
    ∃ e : Fin d → ℝ → E, S.IsTimelikeFrameAlong γ e I ∧ ∀ i, e i t₀ = e₀ i := by
  choose e he using fun i => S.exists_parallelAlong hγ ht₀ (e₀ i)
  have hv := hγ.parallel_vel S
  refine ⟨e, ⟨hγ, fun i => (he i).1, fun t ht => (hγ.gA_vel_const S ht ht₀).trans hunit,
    fun t ht i => ?_, fun t ht i j => ?_⟩, fun i => (he i).2⟩
  · rw [IsParallelAlong.gA_const S hγ hv (he i).1 ht ht₀]
    simpa [gA, (he i).2] using hperp₀ i
  · rw [IsParallelAlong.gA_const S hγ (he i).1 (he j).1 ht ht₀]
    simpa [gA, (he i).2, (he j).2] using hon₀ i j

/-- Initial null frame at `γ t₀` from the actual Lorentz signature (nonzero null velocity). -/
theorem null_initial_frame (hdim : Module.finrank ℝ E = d + 1 + 1) (γ : ℝ → X) (t₀ : ℝ)
    (hnull : S.gA γ (vel γ) (vel γ) t₀ = 0) (hne : vel (E := E) γ t₀ ≠ 0) :
    ∃ (l₀ : E) (e₀ : Fin d → E),
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0 ∧
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1 ∧
      (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
      (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0) ∧
      ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) = if i = j then 1 else 0 :=
  FormAlg.exists_null_frame ((S.met (γ t₀)).lorentz _ (S.met_mem_U (γ t₀))) hnull hne hdim

/-- **Parallel transport of an initial null frame** to the whole interval; the velocity stays
nonzero. -/
theorem transport_nullFrame {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hnull : S.gA γ (vel γ) (vel γ) t₀ = 0) (l₀ : E) (e₀ : Fin d → E)
    (hll : (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0)
    (hkl : (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1)
    (hke : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0)
    (hle : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0)
    (hee : ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
      if i = j then 1 else 0) :
    ∃ (l : ℝ → E) (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I ∧ l t₀ = l₀ ∧
      (∀ i, e i t₀ = e₀ i) ∧ ∀ t ∈ I, vel (E := E) γ t ≠ 0 := by
  obtain ⟨l, hl⟩ := S.exists_parallelAlong hγ ht₀ l₀
  choose e he using fun i => S.exists_parallelAlong hγ ht₀ (e₀ i)
  have hv := hγ.parallel_vel S
  have hcross : ∀ t ∈ I, S.gA γ (vel γ) l t = -1 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ hv hl.1 ht ht₀]; simpa [gA, hl.2] using hkl
  refine ⟨l, e, ⟨hγ, hl.1, fun i => (he i).1,
    fun t ht => (hγ.gA_vel_const S ht ht₀).trans hnull, fun t ht => ?_, hcross,
    fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩, hl.2, fun i => (he i).2,
    fun t ht h0 => ?_⟩
  · rw [IsParallelAlong.gA_const S hγ hl.1 hl.1 ht ht₀]; simpa [gA, hl.2] using hll
  · rw [IsParallelAlong.gA_const S hγ hv (he i).1 ht ht₀]; simpa [gA, (he i).2] using hke i
  · rw [IsParallelAlong.gA_const S hγ hl.1 (he i).1 ht ht₀]
    simpa [gA, hl.2, (he i).2] using hle i
  · rw [IsParallelAlong.gA_const S hγ (he i).1 (he j).1 ht ht₀]
    simpa [gA, (he i).2, (he j).2] using hee i j
  · have := hcross t ht
    simp [gA, h0] at this

/-! ### The tidal matrix -/

/-- `K` is symmetric (pair symmetry of the same `C²` curvature), at every parameter. -/
theorem tidalA_symm (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    (S.tidalA γ e t).transpose = S.tidalA γ e t := by
  ext i j
  simp only [Matrix.transpose_apply, tidalA, gA, riemA]
  exact (S.met (γ t)).tidal_form_symm (S.met_mem_U (γ t)) _ _ _

/-- `tr K = Ric(γ',γ')` (timelike, `finrank E = d + 1`). -/
theorem tidalA_trace_timelike {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) {t : ℝ}
    (ht : t ∈ I) : (S.tidalA γ e t).trace = S.ricA γ t := by
  have h := (S.met (γ t)).ricci_timelike (S.met_mem_U (γ t)) (hF.unit t ht) (hF.perp t ht)
    (hF.orthonormal t ht) hdim
  simp only [ricA, Matrix.trace, Matrix.diag, tidalA, gA, riemA]
  exact h.symm

/-- `tr K = Ric(k,k)` (null screen, `finrank E = d + 2`). -/
theorem tidalA_trace_null {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ}
    (ht : t ∈ I) : (S.tidalA γ e t).trace = S.ricA γ t := by
  have h := (S.met (γ t)).ricci_null (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
    (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim
  simp only [ricA, Matrix.trace, Matrix.diag, tidalA, gA, riemA]
  exact h.symm

/-- **Continuity of every tidal entry** on the whole interval (fields fixed-chart differentiable;
only continuity of the actual `C²` curvature is used). -/
theorem continuousOn_tidalA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e : Fin d → ℝ → E} (he : ∀ i, ∀ t ∈ I, AlongDiffAt γ (e i) t) (i j : Fin d) :
    ContinuousOn (fun t => S.tidalA γ e t i j) I := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  set c := chartAt E (γ t)
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hev : (fun s => S.tidalA γ e s i j) =ᶠ[𝓝 t] fun s =>
      (S.metric c hc).g (c (γ s)) (rep c γ (e i) s)
        ((S.metric c hc).riem (c (γ s)) (rep c γ (e j) s) (deriv (fun r => c (γ r)) s)
          (deriv (fun r => c (γ r)) s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds htL] with s hs
    simp only [tidalA]
    rw [S.gA_chart hc (hse s hs), S.riemA_chart hc (hse s hs),
      ← deriv_chart (hγ.curveDiffAt S (hsub hs)) hc (hse s hs)]
  refine ContinuousAt.congr ?_ hev.symm
  have hxc : ContinuousAt (fun s => c (γ s)) t := (hg.hasDerivAt t htL).continuousAt
  have hU : c (γ t) ∈ (S.metric c hc).U := hg.mem_U t htL
  have hgc : ContinuousAt (fun s => (S.metric c hc).g (c (γ s))) t :=
    ContinuousAt.comp (g := (S.metric c hc).g) (f := fun s => c (γ s)) (x := t)
      ((S.metric c hc).contDiffAt_g hU).continuousAt hxc
  have hei : ContinuousAt (rep c γ (e i)) t := (he i t ht).continuousAt
  have hej : ContinuousAt (rep c γ (e j)) t := (he j t ht).continuousAt
  have hT : ContinuousAt (deriv fun r => c (γ r)) t := (hg.hasDerivAt_deriv t htL).continuousAt
  exact (hgc.clm_apply hei).clm_apply
    ((S.metric c hc).continuousAt_riem_along hU hxc hej hT hT)

/-! ### Matrix equations -/

/-- **`A' = P`** along a space-time geodesic (product rule; parallel frame). -/
theorem hasMDerivAt_jacobiMatA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, ∀ t ∈ I, AlongDiffAt γ (J j) t) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := by
  intro i j
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht)
  rw [show S.gA γ (S.covDA γ (e i)) (J j) t = 0 by simp [gA, (he i t ht).2], zero_add] at h
  exact h

/-- The derivative of `P_ij` is `−g(e_i, R(J_j,γ')γ')`. -/
theorem hasDerivAt_jacobiMatA'_entry {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t : ℝ} (ht : t ∈ I) (i j : Fin d) :
    HasDerivAt (fun s => S.jacobiMatA' γ e J s i j)
      (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (e i t)
        ((S.met (γ t)).riem (chartAt E (γ t) (γ t)) (J j t) (vel γ t) (vel γ t))) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht).1.2
  rw [show S.gA γ (S.covDA γ (e i)) (S.covDA γ (J j)) t = 0 by simp [gA, (he i t ht).2],
    zero_add] at h
  refine h.congr_deriv ?_
  have heq := eq_neg_of_add_eq_zero_left (hJ j t ht).2
  simp only [gA, heq, map_neg, riemA]

/-- **`P' = −KA`**, timelike branch. -/
theorem hasMDerivAt_jacobiMatA'_timelike {γ : ℝ → X} {I : Set ℝ} {e J : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0)
    {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  intro i j
  refine (S.hasDerivAt_jacobiMatA'_entry hF.geod hF.parallel hJ ht i j).congr_deriv ?_
  rw [(S.met (γ t)).tidal_expand_timelike (S.met_mem_U (γ t)) (hF.unit t ht) (hF.perp t ht)
    (hF.orthonormal t ht) hdim (hperp j t ht)]
  simp only [Matrix.neg_apply, Matrix.mul_apply, tidalA, jacobiMatA, gA, riemA]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **`P' = −KA`**, null screen branch. -/
theorem hasMDerivAt_jacobiMatA'_null {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e J : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0)
    {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  intro i j
  refine (S.hasDerivAt_jacobiMatA'_entry hF.geod hF.parallel hJ ht i j).congr_deriv ?_
  rw [(S.met (γ t)).tidal_expand_null (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
    (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperp j t ht)]
  simp only [Matrix.neg_apply, Matrix.mul_apply, tidalA, jacobiMatA, gA, riemA]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ### Matrix initial data -/

/-- Jacobi columns realising arbitrary `A₀`, `P₀` relative to any frame `e` orthogonal to `γ'` at
`t₀`; orthogonality to `γ'` propagates. -/
theorem matrixInit {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {e : Fin d → ℝ → E}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hperp : ∀ i, S.gA γ (vel γ) (e i) t₀ = 0)
    (hon : ∀ i j, S.gA γ (e i) (e j) t₀ = if i = j then 1 else 0)
    (A₀ P₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
      (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
      (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
      S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀ := by
  choose J hJ using fun j => S.exists_jacobiAlong hγ ht₀ (∑ i, A₀ i j • e i t₀)
    (∑ i, P₀ i j • e i t₀)
  have hlin : ∀ (v : E) (c : Fin d → ℝ),
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) v (∑ i, c i • e i t₀) =
        ∑ i, c i * (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) v (e i t₀) := fun v c => by
    simp only [map_sum, map_smul, smul_eq_mul]
  have h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0 := fun j => by
    simp only [gA, (hJ j).2.1, hlin]
    exact Finset.sum_eq_zero fun i _ => by rw [show (S.met (γ t₀)).g _ (vel γ t₀) (e i t₀) = 0
      from hperp i, mul_zero]
  have h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0 := fun j => by
    simp only [gA, (hJ j).2.2, hlin]
    exact Finset.sum_eq_zero fun i _ => by rw [show (S.met (γ t₀)).g _ (vel γ t₀) (e i t₀) = 0
      from hperp i, mul_zero]
  have hmat : ∀ (c : Fin d → ℝ) (k : Fin d),
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e k t₀) (∑ i, c i • e i t₀) = c k := by
    intro c k
    rw [hlin]
    simp only [show ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e k t₀) (e i t₀) =
      if k = i then 1 else 0 from fun i => hon k i, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨J, fun j => (hJ j).1,
    fun j t ht => IsJacobiAlong.perp S hγ (hJ j).1 ht₀ (h0 j) (h1 j) ht,
    fun j => (hJ j).2.1, fun j => (hJ j).2.2, ?_, ?_⟩
  · ext k j
    simp only [jacobiMatA, gA, (hJ j).2.1, hmat]
  · ext k j
    simp only [jacobiMatA', gA, (hJ j).2.2, hmat]

/-- Point-source normal data `A(t₀) = 0`, `P(t₀) = 1`: actual Jacobi columns with `J_j(t₀) = 0`,
`D_tJ_j(t₀) = e_j(t₀)`. -/
theorem pointSource {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {e : Fin d → ℝ → E}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hperp : ∀ i, S.gA γ (vel γ) (e i) t₀ = 0)
    (hon : ∀ i j, S.gA γ (e i) (e j) t₀ = if i = j then 1 else 0) :
    ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
      (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
      (∀ j, J j t₀ = 0) ∧ (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
      S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 := by
  obtain ⟨J, hJ, hp, hA, hP, hA0, hP0⟩ := S.matrixInit hγ ht₀ hperp hon 0 1
  refine ⟨J, hJ, hp, fun j => by simp [hA j], fun j => ?_, hA0, hP0⟩
  rw [hP j]
  simp [Matrix.one_apply]

/-- Vanishing Wronskian on the whole interval for point-source data. -/
theorem wronskian_zero {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t)
    (hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)
    (hA0 : S.jacobiMatA γ e J t₀ = 0) (hP0 : S.jacobiMatA' γ e J t₀ = 1) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
  rw [MatrixODE.wronskian_const hγ.1 hγ.2.1 hA hP (fun s _ => S.tidalA_symm γ e s) ht ht₀,
    hA0, hP0]
  simp [MatrixODE.wronskian]

end LorentzSpacetimeC2

end SingularityLab.Geometry
