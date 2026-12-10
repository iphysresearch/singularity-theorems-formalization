import SingularityLab.Geometry.PointConeVariation
import SingularityLab.Geometry.NullNormalPair
import SingularityLab.MatrixODE.Amplitude

/-!
# SG-12 B: Gram matrix, area, expansion, vertex divergence, gauge and parameter independence

Throughout, `G = geodAt p k`, `D = geodDom p k` (the actual maximal domain), `J_j = coneJ p k l₀ f₀ j`
the actual angular derivatives of a legal frame `(l₀, f₀)`.  For any parallel null frame
`(G', l, f)` along `G` (`IsNullFrameAlong`), `A_ij = g(f_i, J_j)`, `P_ij = g(f_i, D_tJ_j)` are the
screen matrices (`jacobiMatA`, `jacobiMatA'`).

* `coneJ_perp`: `g(G', J_j) = 0` on `D` (Jacobi perpendicularity from the point-source data);
* `coneJ_decomp`: `J_j = −g(l,J_j) G' + Σ_i A_ij f_i` (the longitudinal `G'`-component is allowed);
* `coneGram_eq`: `B = AᵀA` (the longitudinal component drops out since `G'` is null and `⊥ f`);
* `coneArea_eq_abs_det`: `a = |det A|`;
* `hasDerivAt_log_coneArea`, `coneTheta_eq_theta`, `hasDerivAt_coneArea`: at a **regular point**
  (`t ∈ D`, `a(t) > 0`), `log a` has a genuine derivative, `Θ = a'/a = θ(A,P)`;
* `tendsto_coneMatA_div`, `tendsto_coneArea_div_sq`, `tendsto_mul_coneTheta`: `A/t → I`,
  `a/t² → 1`, `tΘ → 2` as `t → 0⁺`; `exists_vertex_divergence`: the cone is initially diverging;
* `coneJ_frame_change`, `coneArea_frame_indep`, `coneTheta_frame_indep`,
  `areaReconvergingWith_congr`, `areaReconvergingDir_iff_forall`: independence of the null
  partner, of the O(2) screen rotation/reflection and of the screen shift by multiples of `k`;
  `coneGram_chart`: the Gram matrix in any atlas chart;
* `coneJ_smul`, `coneArea_smul`, `coneTheta_smul`, `areaReconvergingWith_smul`,
  `areaReconvergingDir_smul`: positive affine rescaling `k ↦ c k` (`l₀ ↦ l₀/c`, `f₀` fixed):
  `a_{ck}(t) = c⁻² a_k(ct)`, `Θ_{ck}(t) = c Θ_k(ct)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.matrixContinuousAt {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ} (h : HasMDerivAt A A' t) :
    ContinuousAt A t :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => h.continuousAt i j

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

theorem gA_geodAt_zero (V W : ℝ → E) :
    S.gA (S.geodAt p k) V W 0 = (S.met p).g (chartAt E p p) (V 0) (W 0) := by
  simp only [gA, (S.geodAt_spec p k).2.1]

/-! ### Transported frames and perpendicularity -/

/-- **Parallel transport of a legal frame** along the whole maximal domain. -/
theorem IsConeFrame.exists_frameAlong (hF : S.IsConeFrame p k l₀ f₀) :
    ∃ (l : ℝ → E) (f : Fin 2 → ℝ → E), S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) ∧
      l 0 = l₀ ∧ ∀ j, f j 0 = f₀ j := by
  have hγ := S.geodAt_isGeodesic p k
  obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec p k
  obtain ⟨l, hl⟩ := S.exists_parallelAlong hγ h0 l₀
  choose f hf using fun i => S.exists_parallelAlong hγ h0 (f₀ i)
  have hvp := hγ.parallel_vel S
  refine ⟨l, f, ⟨hγ, hl.1, fun i => (hf i).1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩, hl.2, fun j => (hf j).2⟩
  · rw [IsParallelAlong.gA_const S hγ hvp hvp ht h0, gA_geodAt_zero, hv]; exact hF.null_k
  · rw [IsParallelAlong.gA_const S hγ hl.1 hl.1 ht h0, gA_geodAt_zero, hl.2]; exact hF.null_l
  · rw [IsParallelAlong.gA_const S hγ hvp hl.1 ht h0, gA_geodAt_zero, hv, hl.2]; exact hF.cross
  · rw [IsParallelAlong.gA_const S hγ hvp (hf i).1 ht h0, gA_geodAt_zero, hv, (hf i).2]
    exact hF.perp_k i
  · rw [IsParallelAlong.gA_const S hγ hl.1 (hf i).1 ht h0, gA_geodAt_zero, hl.2, (hf i).2]
    exact hF.perp_l i
  · rw [IsParallelAlong.gA_const S hγ (hf i).1 (hf j).1 ht h0, gA_geodAt_zero, (hf i).2,
      (hf j).2]
    exact hF.orthonormal i j

theorem IsConeFrame.coneJ_perp0 (hF : S.IsConeFrame p k l₀ f₀) (j : Fin 2) :
    S.gA (S.geodAt p k) (vel (S.geodAt p k)) (S.coneJ p k l₀ f₀ j) 0 = 0 ∧
      S.gA (S.geodAt p k) (vel (S.geodAt p k))
        (S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j)) 0 = 0 := by
  obtain ⟨-, hJ0, hDJ0⟩ := S.coneJ_jacobi p k l₀ f₀ j
  rw [gA_geodAt_zero, gA_geodAt_zero, (S.geodAt_spec p k).2.2.1, hJ0, hDJ0, map_zero]
  exact ⟨rfl, hF.perp_k j⟩

/-- **`J_j ⊥ G'`** on the whole maximal domain. -/
theorem IsConeFrame.coneJ_perp (hF : S.IsConeFrame p k l₀ f₀) (j : Fin 2) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.gA (S.geodAt p k) (vel (S.geodAt p k)) (S.coneJ p k l₀ f₀ j) t = 0 :=
  (IsJacobiAlong.perp S (S.geodAt_isGeodesic p k) (S.coneJ_jacobi p k l₀ f₀ j).1
    (S.geodAt_spec p k).1 (hF.coneJ_perp0 j).1 (hF.coneJ_perp0 j).2 ht).1

/-- **Longitudinal decomposition** of the actual angular derivative in any parallel null frame. -/
theorem IsConeFrame.coneJ_decomp (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (j : Fin 2) :
    S.coneJ p k l₀ f₀ j t =
      (-S.gA (S.geodAt p k) l (S.coneJ p k l₀ f₀ j) t) • vel (S.geodAt p k) t +
        ∑ i, S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t i j • f i t := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hperp := hF.coneJ_perp j ht
  have hk := hL.null t ht
  have hl := hL.null_l t ht
  have hkl := hL.cross t ht
  have hke := hL.perp_k t ht
  have hle := hL.perp_l t ht
  have hee := hL.orthonormal t ht
  simp only [gA] at hperp hk hl hkl hke hle hee
  exact (S.met (S.geodAt p k t)).null_expand (S.met_mem_U _) hk hl hkl hke hle hee hdim hperp

/-- **`B = AᵀA`**: the Gram matrix of the actual angular derivatives in any parallel null frame. -/
theorem IsConeFrame.coneGram_eq (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneGram p k l₀ f₀ t = (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)ᵀ *
      S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t := by
  ext i j
  have hdec := hF.coneJ_decomp hL ht i
  have hperp := hF.coneJ_perp j ht
  simp only [gA] at hperp
  simp only [coneGram, Matrix.mul_apply, Matrix.transpose_apply, gA]
  rw [hdec]
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, hperp, mul_zero, zero_add]
  rfl

/-- **`a = |det A|`.** -/
theorem IsConeFrame.coneArea_eq_abs_det (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneArea p k l₀ f₀ t = |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t).det| := by
  rw [coneArea, hF.coneGram_eq hL ht, Matrix.det_mul, Matrix.det_transpose,
    Real.sqrt_mul_self_eq_abs]

/-! ### Regular points: the genuine derivative of `log a` -/

theorem IsConeFrame.matrix_data (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) :
    ∀ t ∈ S.geodDom p k, HasMDerivAt (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀))
      (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) t := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  exact (S.null_matrix_data_along hL hdim (fun j => (S.coneJ_jacobi p k l₀ f₀ j).1)
    (S.geodAt_spec p k).1 (fun j => (hF.coneJ_perp0 j).1) (fun j => (hF.coneJ_perp0 j).2)).1

theorem IsConeFrame.coneArea_eventuallyEq (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneArea p k l₀ f₀ =ᶠ[𝓝 t]
      fun s => |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) s).det| :=
  Filter.mem_of_superset ((S.geodAt_isGeodesic p k).1.mem_nhds ht) fun _ hs =>
    hF.coneArea_eq_abs_det hL hs

/-- **Continuity of the area** on the maximal domain. -/
theorem IsConeFrame.continuousAt_coneArea (hF : S.IsConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.geodDom p k) : ContinuousAt (S.coneArea p k l₀ f₀) t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  have hc : ContinuousAt (fun s =>
      |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) s).det|) t :=
    (continuous_abs.comp (continuous_id.matrix_det)).continuousAt.comp
      (hF.matrix_data hL t ht).matrixContinuousAt
  exact hc.congr_of_eventuallyEq (hF.coneArea_eventuallyEq hL ht)

/-- **Genuine derivative of `log a` at a regular point**: `(log a)'(t) = θ(A(t),P(t))`. -/
theorem IsConeFrame.hasDerivAt_log_coneArea (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.coneArea p k l₀ f₀ s))
      (theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
        (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)) t := by
  set A := S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀)
  have hdet : (A t).det ≠ 0 := by
    intro h; rw [hF.coneArea_eq_abs_det hL ht, h, abs_zero] at hpos; exact lt_irrefl _ hpos
  have hd := (hasDerivAt_det_theta (hF.matrix_data hL t ht) hdet).log hdet
  rw [mul_div_cancel_left₀ _ hdet] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hF.coneArea_eventuallyEq hL ht] with s hs
  rw [hs, Real.log_abs]

/-- **`Θ = θ(A,P)`** at a regular point. -/
theorem IsConeFrame.coneTheta_eq_theta (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    S.coneTheta p k l₀ f₀ t = theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
      (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) :=
  (hF.hasDerivAt_log_coneArea hL ht hpos).deriv

theorem IsConeFrame.hasDerivAt_log_coneArea_theta (hF : S.IsConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.coneArea p k l₀ f₀ s)) (S.coneTheta p k l₀ f₀ t) t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  rw [hF.coneTheta_eq_theta hL ht hpos]
  exact hF.hasDerivAt_log_coneArea hL ht hpos

/-- **`a' = aΘ` and `Θ = a'/a`** at a regular point. -/
theorem IsConeFrame.hasDerivAt_coneArea (hF : S.IsConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    HasDerivAt (S.coneArea p k l₀ f₀) (S.coneArea p k l₀ f₀ t * S.coneTheta p k l₀ f₀ t) t ∧
      S.coneTheta p k l₀ f₀ t = deriv (S.coneArea p k l₀ f₀) t / S.coneArea p k l₀ f₀ t := by
  have hlog := hF.hasDerivAt_log_coneArea_theta ht hpos
  have hev : ∀ᶠ s in 𝓝 t, 0 < S.coneArea p k l₀ f₀ s :=
    (hF.continuousAt_coneArea ht).eventually (lt_mem_nhds hpos)
  have hexp := hlog.exp
  rw [Real.exp_log hpos] at hexp
  have hd : HasDerivAt (S.coneArea p k l₀ f₀) (S.coneArea p k l₀ f₀ t * S.coneTheta p k l₀ f₀ t)
      t := hexp.congr_of_eventuallyEq (hev.mono fun s hs => (Real.exp_log hs).symm)
  refine ⟨hd, ?_⟩
  rw [hd.deriv, mul_div_cancel_left₀ _ hpos.ne']

/-! ### The vertex: `A/t → I`, `a/t² → 1`, `tΘ → 2`, initial divergence -/

theorem IsConeFrame.point_source (_hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k))
    (h0 : ∀ j, f j 0 = f₀ j) :
    S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) 0 = 0 ∧
      S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) 0 = 1 :=
  S.point_source_matricesA (hL.orthonormal 0 (S.geodAt_spec p k).1)
    (fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.1)
    (fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.2.trans (h0 j).symm)

/-- **`A(t)/t → I`** as `t → 0⁺`. -/
theorem IsConeFrame.tendsto_coneMatA_div (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k))
    (h0 : ∀ j, f j 0 = f₀ j) :
    Tendsto (fun t => t⁻¹ • S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) (𝓝[>] 0)
      (𝓝 1) := by
  obtain ⟨hA0, hP0⟩ := hF.point_source hL h0
  have hA := hF.matrix_data hL 0 (S.geodAt_spec p k).1
  rw [hP0] at hA
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hA i j)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => ne_of_gt hx)
  refine hs.congr fun t => ?_
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Matrix.smul_apply]
  rw [hA0]
  simp

/-- **`a(t)/t² → 1`** as `t → 0⁺`. -/
theorem IsConeFrame.tendsto_coneArea_div_sq (hF : S.IsConeFrame p k l₀ f₀) :
    Tendsto (fun t => S.coneArea p k l₀ f₀ t / t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  set A := S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀)
  have hlim := ((continuous_abs.comp continuous_id.matrix_det).tendsto (1 : Matrix (Fin 2)
    (Fin 2) ℝ)).comp (hF.tendsto_coneMatA_div hL h0)
  simp only [Function.comp_def, Matrix.det_one, abs_one, id] at hlim
  refine hlim.congr' ?_
  have hD : S.geodDom p k ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((S.geodAt_isGeodesic p k).1.mem_nhds (S.geodAt_spec p k).1)
  filter_upwards [hD, self_mem_nhdsWithin] with t htD (ht : 0 < t)
  rw [hF.coneArea_eq_abs_det hL htD, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]

/-- **`tΘ(t) → 2`** as `t → 0⁺`. -/
theorem IsConeFrame.tendsto_mul_coneTheta (hF : S.IsConeFrame p k l₀ f₀) :
    Tendsto (fun t => t * S.coneTheta p k l₀ f₀ t) (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  set A := S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀)
  obtain ⟨-, hP0⟩ := hF.point_source hL h0
  have hPc : Tendsto P (𝓝[>] 0) (𝓝 1) := by
    have := (hF.matrix_data hL 0 (S.geodAt_spec p k).1)
    have hc : ContinuousAt P 0 :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => by
        have hJ := S.coneJ_jacobi p k l₀ f₀ j
        have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
        have hd := (S.null_matrix_data_along hL hdim (fun j => (S.coneJ_jacobi p k l₀ f₀ j).1)
          (S.geodAt_spec p k).1 (fun j => (hF.coneJ_perp0 j).1)
          (fun j => (hF.coneJ_perp0 j).2)).2.1 0 (S.geodAt_spec p k).1
        exact hd.continuousAt i j
    rw [← hP0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℝ => M⁻¹) 1 :=
    continuousAt_matrix_inv 1 (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)
  have hlim : Tendsto (fun t => (P t * (t⁻¹ • A t)⁻¹).trace) (𝓝[>] 0)
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp
      (hPc.mul (hinv.tendsto.comp (hF.tendsto_coneMatA_div hL h0)))
  simp only [inv_one, mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at hlim
  refine hlim.congr' ?_
  have hD : S.geodDom p k ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((S.geodAt_isGeodesic p k).1.mem_nhds (S.geodAt_spec p k).1)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < S.coneArea p k l₀ f₀ t / t ^ 2 :=
    hF.tendsto_coneArea_div_sq.eventually (lt_mem_nhds one_pos)
  filter_upwards [hD, self_mem_nhdsWithin, hpos] with t htD (ht : 0 < t) hat
  have ha : 0 < S.coneArea p k l₀ f₀ t := by
    have := mul_pos hat (pow_pos ht 2); rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at this
  have hdet : (A t).det ≠ 0 := by
    intro h; rw [hF.coneArea_eq_abs_det hL htD, h, abs_zero] at ha; exact lt_irrefl _ ha
  have hAinv : (t⁻¹ • A t)⁻¹ = t • (A t)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  rw [hF.coneTheta_eq_theta hL htD ha, hAinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    theta, expTensor]

/-- **Initial divergence of the actual point cone**: just after the vertex the parameter lies in
the maximal domain, the area is positive and the expansion is positive. -/
theorem IsConeFrame.exists_vertex_divergence (hF : S.IsConeFrame p k l₀ f₀) :
    ∃ ε > 0, ∀ t, 0 < t → t < ε →
      t ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ t ∧ 0 < S.coneTheta p k l₀ f₀ t := by
  have hD : S.geodDom p k ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((S.geodAt_isGeodesic p k).1.mem_nhds (S.geodAt_spec p k).1)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < S.coneArea p k l₀ f₀ t / t ^ 2 :=
    hF.tendsto_coneArea_div_sq.eventually (lt_mem_nhds one_pos)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t * S.coneTheta p k l₀ f₀ t :=
    hF.tendsto_mul_coneTheta.eventually (lt_mem_nhds two_pos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S.geodDom p k from hD).and (h2.and h3))
  refine ⟨u, hu, fun t ht htu => ?_⟩
  obtain ⟨htD, ha, hθ⟩ := hsub ⟨ht, htu⟩
  refine ⟨htD, ?_, ?_⟩
  · have := mul_pos ha (pow_pos ht 2); rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at this
  · by_contra h
    exact absurd hθ (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 h)))


/-! ### Gauge independence: null partner, O(2) screen change, screen shift; charts -/

/-- Adding a multiple of the tangential Jacobi field `τ γ'`. -/
theorem IsJacobiAlong.add_tangent {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) (c : ℝ) :
    S.IsJacobiAlong γ (fun τ => J τ + (c * τ) • vel γ τ) I ∧
      ∀ t ∈ I, S.covDA γ (fun τ => J τ + (c * τ) • vel γ τ) t = S.covDA γ J t + c • vel γ t := by
  obtain ⟨hT, hDT⟩ := hγ.jacobi_tangent S 0
  simp only [sub_zero] at hT hDT
  obtain ⟨h1, h2⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, c]
    (J := ![J, fun t => t • vel γ t]) (by
      intro m _; fin_cases m
      · exact hJ
      · exact hT)
  have hf : (fun τ => ∑ m ∈ (Finset.univ : Finset (Fin 2)),
      (![1, c] : Fin 2 → ℝ) m • (![J, fun t => t • vel γ t] : Fin 2 → ℝ → E) m τ) =
      fun τ => J τ + (c * τ) • vel γ τ :=
    funext fun τ => by simp [Fin.sum_univ_two, smul_smul]
  rw [hf] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  rw [h2 t ht]
  simp [Fin.sum_univ_two, hDT t ht]

/-- **Change of legal frame**: the actual angular derivatives of two legal frames differ by the
constant screen matrix `R_ij = g(f₀_i, f₀'_j)` and a longitudinal term `t·G'`. -/
theorem IsConeFrame.coneJ_frame_change {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) (j : Fin 2) :
    S.coneJ p k l₀' f₀' j t =
      ∑ i, (S.met p).g (chartAt E p p) (f₀ i) (f₀' j) • S.coneJ p k l₀ f₀ i t +
        (-(S.met p).g (chartAt E p p) l₀ (f₀' j) * t) • vel (S.geodAt p k) t := by
  have hγ := S.geodAt_isGeodesic p k
  have h0D := (S.geodAt_spec p k).1
  set R : Fin 2 → ℝ := fun i => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)
  set c : ℝ := -(S.met p).g (chartAt E p p) l₀ (f₀' j)
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ R fun i _ =>
    (S.coneJ_jacobi p k l₀ f₀ i).1
  obtain ⟨hW, hDW⟩ := IsJacobiAlong.add_tangent hγ hJs c
  refine IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl (S.coneJ_jacobi p k l₀' f₀' j).1 hW h0D
    ?_ ?_ ht
  · simp [(S.coneJ_jacobi p k l₀' f₀' j).2.1, (S.coneJ_jacobi p k l₀ f₀ _).2.1]
  · rw [(S.coneJ_jacobi p k l₀' f₀' j).2.2, hDW 0 h0D, hDs 0 h0D, (S.geodAt_spec p k).2.2.1]
    simp only [fun i => (S.coneJ_jacobi p k l₀ f₀ i).2.2]
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    rw [(S.met p).null_expand (S.met_mem_U p) hF.null_k hF.null_l hF.cross hF.perp_k hF.perp_l
      hF.orthonormal hdim (hF'.perp_k j), add_comm]

/-- The screen matrix of a legal frame change is orthogonal. -/
theorem IsConeFrame.frameMatrix_orth {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') :
    (Matrix.of fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j))ᵀ *
      Matrix.of (fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)) = 1 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  ext i j
  have hexp := (S.met p).null_expand (S.met_mem_U p) hF.null_k hF.null_l hF.cross hF.perp_k
    hF.perp_l hF.orthonormal hdim (hF'.perp_k i)
  have hon := hF'.orthonormal i j
  rw [hexp] at hon
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, hF'.perp_k j, mul_zero, zero_add] at hon
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hon]

/-- **Frame independence of the area** on the maximal domain. -/
theorem IsConeFrame.coneArea_frame_indep {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneArea p k l₀' f₀' t = S.coneArea p k l₀ f₀ t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  set R := Matrix.of fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)
  have hA : S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀' f₀') t =
      S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t * R := by
    ext m j
    have hpk := hL.perp_k t ht m
    simp only [gA] at hpk
    rw [(S.met (S.geodAt p k t)).symm (S.met_mem_U _)] at hpk
    simp only [jacobiMatA, gA, Matrix.mul_apply, Matrix.of_apply, R]
    rw [hF.coneJ_frame_change hF' ht j]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, hpk, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hR : |R.det| = 1 := by
    have h := congrArg Matrix.det (hF.frameMatrix_orth hF')
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have h1 : |R.det| * |R.det| = 1 := by rw [abs_mul_abs_self]; exact h
    nlinarith [abs_nonneg R.det]
  rw [hF'.coneArea_eq_abs_det hL ht, hF.coneArea_eq_abs_det hL ht, hA, Matrix.det_mul, abs_mul,
    hR, mul_one]

/-- **Frame independence of the expansion** on the maximal domain. -/
theorem IsConeFrame.coneTheta_frame_indep {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneTheta p k l₀' f₀' t = S.coneTheta p k l₀ f₀ t := by
  have hev : S.coneArea p k l₀' f₀' =ᶠ[𝓝 t] S.coneArea p k l₀ f₀ :=
    Filter.mem_of_superset ((S.geodAt_isGeodesic p k).1.mem_nhds ht) fun _ hs =>
      hF.coneArea_frame_indep hF' hs
  exact (hev.fun_comp Real.log).deriv_eq

/-- **Frame independence of area reconvergence.** -/
theorem IsConeFrame.areaReconvergingWith_congr {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') :
    S.AreaReconvergingWith p k l₀ f₀ ↔ S.AreaReconvergingWith p k l₀' f₀' := by
  have key : ∀ {l₁ l₂ : E} {f₁ f₂ : Fin 2 → E}, S.IsConeFrame p k l₁ f₁ → S.IsConeFrame p k l₂ f₂ →
      S.AreaReconvergingWith p k l₁ f₁ → S.AreaReconvergingWith p k l₂ f₂ := by
    rintro l₁ l₂ f₁ f₂ h₁ h₂ ⟨a, b, ha, hab, hb, hpos, hθa, hθb⟩
    have haD := (hpos a ha hab.le).1
    refine ⟨a, b, ha, hab, hb, fun s hs hsb => ?_, ?_, ?_⟩
    · obtain ⟨hsD, has⟩ := hpos s hs hsb
      exact ⟨hsD, by rwa [h₁.coneArea_frame_indep h₂ hsD]⟩
    · rwa [h₁.coneTheta_frame_indep h₂ haD]
    · rwa [h₁.coneTheta_frame_indep h₂ hb]
  exact ⟨key hF hF', key hF' hF⟩

/-- **Area reconvergence does not depend on the legal frame** (legal frames exist). -/
theorem areaReconvergingDir_iff_forall (S : LorentzSpacetime E X) {p : X} {k : E}
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (hk0 : k ≠ 0) :
    S.AreaReconvergingDir p k ↔
      ∀ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ → S.AreaReconvergingWith p k l₀ f₀ := by
  constructor
  · rintro ⟨l₁, f₁, h₁, hW⟩ l₀ f₀ hF
    exact (h₁.areaReconvergingWith_congr hF).1 hW
  · intro h
    obtain ⟨l₀, f₀, hF⟩ := S.exists_coneFrame hnull hk0
    exact ⟨l₀, f₀, hF, h l₀ f₀ hF⟩

/-- **The Gram matrix in any atlas chart** around `G(t)`: chart metric of the chart derivatives of
the slices. -/
theorem coneGram_chart (S : LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ} (ht : t ∈ S.geodDom p k)
    (hte : S.geodAt p k t ∈ e.source) (i j : Fin 2) :
    S.coneGram p k l₀ f₀ t i j =
      (S.metric e he).g (e (S.geodAt p k t))
        (deriv (fun s => e (S.coneSlice p k l₀ f₀ i (s, t))) 0)
        (deriv (fun s => e (S.coneSlice p k l₀ f₀ j (s, t))) 0) := by
  rw [coneGram, S.gA_chart he hte, S.rep_coneJ_chart he ht hte i, S.rep_coneJ_chart he ht hte j]

/-! ### Positive affine rescaling `k ↦ c k` -/

/-- The rescaled legal frame `(c k, l₀/c, f₀)`. -/
theorem IsConeFrame.smul (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ} (hc : 0 < c) :
    S.IsConeFrame p (c • k) (c⁻¹ • l₀) f₀ := by
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, hF.orthonormal⟩
  · simp [map_smul, hF.null_k]
  · simp [map_smul, hF.null_l]
  · simp only [map_smul, smul_apply, smul_eq_mul, hF.cross]; field_simp
  · simp [map_smul, hF.perp_k j]
  · simp [map_smul, hF.perp_l j]

theorem mem_geodDom_smul (S : LorentzSpacetime E X) (p : X) (k : E) {c : ℝ} (hc : c ≠ 0)
    (t : ℝ) : t ∈ S.geodDom p (c • k) ↔ c * t ∈ S.geodDom p k := by
  rw [(S.geodAt_smul p k hc).1]
  rfl

theorem coneDir_single_smul (k l₀ : E) (f₀ : Fin 2 → E) {c : ℝ} (hc : c ≠ 0) (j : Fin 2)
    (s : ℝ) : coneDir (c • k) (c⁻¹ • l₀) f₀ (Pi.single j s) =
      c • coneDir k l₀ f₀ (Pi.single j (c⁻¹ * s)) := by
  rw [coneDir_single, coneDir_single]
  simp only [smul_add, smul_smul]
  rw [show c * (c⁻¹ * s) = s by field_simp, show c * ((c⁻¹ * s) ^ 2 / 2) = s ^ 2 / 2 * c⁻¹ by
    field_simp]

/-- **Rescaled angular derivative**: `J^{ck}_j(t) = c⁻¹ J^k_j(ct)`. -/
theorem coneJ_smul (S : LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : t ∈ S.geodDom p (c • k)) (j : Fin 2) :
    S.coneJ p (c • k) (c⁻¹ • l₀) f₀ j t = c⁻¹ • S.coneJ p k l₀ f₀ j (c * t) := by
  set τ : ℝ → X := fun σ => S.coneSlice p k l₀ f₀ j (σ, c * t)
  have hev : (fun s => S.coneSlice p (c • k) (c⁻¹ • l₀) f₀ j (s, t)) =ᶠ[𝓝 0]
      fun s => τ (c⁻¹ * s) := by
    obtain ⟨e, he, W, hW, hqW, hmem, -⟩ :=
      S.coneSlice_goodPt p (c • k) (c⁻¹ • l₀) f₀ j t ht
    have hevW : ∀ᶠ s in 𝓝 (0 : ℝ), ((s, t) : ℝ × ℝ) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hqW)
    filter_upwards [hevW] with s hs
    have hd := (hmem _ hs).1
    simp only at hd
    rw [coneDir_single_smul k l₀ f₀ hc.ne'] at hd
    simp only [τ, coneSlice, coneFamily]
    rw [coneDir_single_smul k l₀ f₀ hc.ne', (S.geodAt_smul p _ hc.ne').2 hd]
  simp only [coneJ, varField]
  rw [vel_congr hev]
  simp only [vel, mul_zero]
  rw [deriv_comp_mul_left (f := fun σ => chartAt E (τ 0) (τ σ)), mul_zero]

/-- **Rescaled area**: `a_{ck}(t) = c⁻² a_k(ct)`. -/
theorem coneArea_smul (S : LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : t ∈ S.geodDom p (c • k)) :
    S.coneArea p (c • k) (c⁻¹ • l₀) f₀ t = (c ^ 2)⁻¹ * S.coneArea p k l₀ f₀ (c * t) := by
  have hG : S.geodAt p (c • k) t = S.geodAt p k (c * t) := (S.geodAt_smul p k hc.ne').2 ht
  have hB : S.coneGram p (c • k) (c⁻¹ • l₀) f₀ t =
      (c⁻¹ * c⁻¹) • S.coneGram p k l₀ f₀ (c * t) := by
    ext i j
    simp only [coneGram, gA, hG, Matrix.smul_apply, smul_eq_mul, S.coneJ_smul hc ht, map_smul,
      smul_apply]
    ring
  rw [coneArea, coneArea, hB, Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- **Rescaled expansion** at a regular point: `Θ_{ck}(t) = c Θ_k(ct)`. -/
theorem IsConeFrame.coneTheta_smul (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ S.geodDom p (c • k)) (hpos : 0 < S.coneArea p k l₀ f₀ (c * t)) :
    S.coneTheta p (c • k) (c⁻¹ • l₀) f₀ t = c * S.coneTheta p k l₀ f₀ (c * t) := by
  have hct : c * t ∈ S.geodDom p k := (S.mem_geodDom_smul p k hc.ne' t).1 ht
  have hcont : ContinuousAt (fun s => S.coneArea p k l₀ f₀ (c * s)) t :=
    (hF.continuousAt_coneArea hct).comp (continuous_const.mul continuous_id).continuousAt
  have hev : (fun s => Real.log (S.coneArea p (c • k) (c⁻¹ • l₀) f₀ s)) =ᶠ[𝓝 t]
      fun s => Real.log ((c ^ 2)⁻¹) + Real.log (S.coneArea p k l₀ f₀ (c * s)) := by
    filter_upwards [(S.geodAt_isGeodesic p (c • k)).1.mem_nhds ht,
      hcont.eventually (lt_mem_nhds hpos)] with s hs hsp
    rw [S.coneArea_smul hc hs, Real.log_mul (by positivity) hsp.ne']
  have hd := ((hF.hasDerivAt_log_coneArea_theta hct hpos).comp t
    ((hasDerivAt_id t).const_mul c)).const_add (Real.log ((c ^ 2)⁻¹))
  simp only [mul_one] at hd
  rw [coneTheta, hev.deriv_eq]
  exact hd.deriv.trans (mul_comm _ _)

/-- **Rescaling invariance of area reconvergence** (with the transported frame). -/
theorem IsConeFrame.areaReconvergingWith_smul (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ}
    (hc : 0 < c) :
    S.AreaReconvergingWith p (c • k) (c⁻¹ • l₀) f₀ ↔ S.AreaReconvergingWith p k l₀ f₀ := by
  have hdom := S.mem_geodDom_smul p k hc.ne'
  constructor
  · rintro ⟨a, b, ha, hab, hb, hpos, hθa, hθb⟩
    have hpos' : ∀ s, 0 < s → s ≤ c * b → s ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ s := by
      intro s hs hsb
      have hs' : 0 < c⁻¹ * s := by positivity
      have hsb' : c⁻¹ * s ≤ b := by
        rw [inv_mul_le_iff₀ hc]; exact hsb
      obtain ⟨hD, hA⟩ := hpos _ hs' hsb'
      have hcs : c * (c⁻¹ * s) = s := by field_simp
      rw [S.coneArea_smul hc hD, hcs] at hA
      refine ⟨by rw [← hcs]; exact (hdom _).1 hD, ?_⟩
      exact pos_of_mul_pos_right hA (by positivity)
    refine ⟨c * a, c * b, by positivity, by nlinarith, (hdom b).1 hb, hpos', ?_, ?_⟩
    · have h := hF.coneTheta_smul hc (hpos a ha hab.le).1 (hpos' _ (by positivity)
        (by nlinarith)).2
      rw [h] at hθa
      exact pos_of_mul_pos_right hθa hc.le
    · have h := hF.coneTheta_smul hc hb (hpos' _ (mul_pos hc (ha.trans hab)) le_rfl).2
      rw [h] at hθb
      exact neg_of_mul_neg_right hθb hc.le
  · rintro ⟨a, b, ha, hab, hb, hpos, hθa, hθb⟩
    have hca : c * (c⁻¹ * a) = a := by field_simp
    have hcb : c * (c⁻¹ * b) = b := by field_simp
    have hpos' : ∀ s, 0 < s → s ≤ c⁻¹ * b →
        s ∈ S.geodDom p (c • k) ∧ 0 < S.coneArea p (c • k) (c⁻¹ • l₀) f₀ s := by
      intro s hs hsb
      have hsb' : c * s ≤ b := by
        rw [le_inv_mul_iff₀ hc] at hsb; exact hsb
      obtain ⟨hD, hA⟩ := hpos (c * s) (by positivity) hsb'
      have hD' : s ∈ S.geodDom p (c • k) := (hdom s).2 hD
      exact ⟨hD', by rw [S.coneArea_smul hc hD']; positivity⟩
    have hab' : c⁻¹ * a < c⁻¹ * b := by
      exact mul_lt_mul_of_pos_left hab (inv_pos.2 hc)
    refine ⟨c⁻¹ * a, c⁻¹ * b, by positivity, hab', (hdom _).2 (by rw [hcb]; exact hb), hpos',
      ?_, ?_⟩
    · rw [hF.coneTheta_smul hc (hpos' _ (by positivity) hab'.le).1 (by
        rw [hca]; exact (hpos a ha hab.le).2), hca]
      positivity
    · rw [hF.coneTheta_smul hc (hpos' _ (mul_pos (inv_pos.2 hc) (ha.trans hab)) le_rfl).1 (by
        rw [hcb]; exact (hpos b (ha.trans hab) le_rfl).2), hcb]
      exact mul_neg_of_pos_of_neg hc hθb

/-- **Rescaling invariance of area reconvergence of a direction.** -/
theorem areaReconvergingDir_smul (S : LorentzSpacetime E X) {p : X} {k : E} {c : ℝ}
    (hc : 0 < c) : S.AreaReconvergingDir p (c • k) ↔ S.AreaReconvergingDir p k := by
  constructor
  · rintro ⟨l', f', hF', hW⟩
    have hFk : S.IsConeFrame p k (c • l') f' := by
      have h := hF'.smul (inv_pos.2 hc)
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, inv_inv] at h
    have hl : c⁻¹ • c • l' = l' := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    refine ⟨c • l', f', hFk, (hFk.areaReconvergingWith_smul hc).1 ?_⟩
    rwa [hl]
  · rintro ⟨l₀, f₀, hF, hW⟩
    exact ⟨c⁻¹ • l₀, f₀, hF.smul hc, (hF.areaReconvergingWith_smul hc).2 hW⟩

end LorentzSpacetime

end SingularityLab.Geometry
