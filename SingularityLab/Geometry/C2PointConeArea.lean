import SingularityLab.Geometry.C2PointConeVariation
import SingularityLab.Geometry.SG31Budget

/-!
Actual angular-cone Gram area, its log derivative,
and genuine vertex asymptotics. All angular fields come from the preceding
actual initial-value variation, and all transported frames are constructed.
No conclusion or theta provider is introduced. No future/past reconvergence
or HP theorem is assumed. This block does NOT yet prove the first-caustic or
already-conjugate-ray trigger equivalence.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable [T2Space X] [SecondCountableTopology X]
variable (S : LorentzSpacetimeC2 E X)

/-- Actual angular cross-sectional Gram matrix. -/
noncomputable def c2PointConeGram (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => S.gA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ i)
    (S.c2PointConeAngularJ p k l₀ f₀ j) t

/-- ACTUAL area density from the angular Gram matrix, not abs(det A) by definition. -/
noncomputable def c2PointConeArea (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  Real.sqrt (S.c2PointConeGram p k l₀ f₀ t).det

/-- Actual log-area derivative. Geometric at regular legal sections. -/
noncomputable def c2PointConeTheta (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s)) t

end LorentzSpacetimeC2

theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.c2MatrixContinuousAt {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ} (h : HasMDerivAt A A' t) :
    ContinuousAt A t :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => h.continuousAt i j

namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

theorem c2_gA_maxGeo_zero (V W : ℝ → E) :
    S.gA (S.maxGeo p k 0) V W 0 = (S.met p).g (chartAt E p p) (V 0) (W 0) := by
  simp only [gA, (S.maxGeo_spec p k 0).2.1]

/-! ### Transported frames and perpendicularity -/

/-- **Parallel transport of a legal frame** along the whole maximal domain. -/
theorem C2PointConeFrame.exists_frameAlong (hF : S.C2PointConeFrame p k l₀ f₀) :
    ∃ (l : ℝ → E) (f : Fin 2 → ℝ → E), S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0) ∧
      l 0 = l₀ ∧ ∀ j, f j 0 = f₀ j := by
  have hγ := (S.maxGeo_spec p k 0).2.2.2.1.1
  obtain ⟨h0, hp, hv, -, -⟩ := S.maxGeo_spec p k 0
  obtain ⟨l, hl⟩ := S.exists_parallelAlong hγ h0 l₀
  choose f hf using fun i => S.exists_parallelAlong hγ h0 (f₀ i)
  have hvp := hγ.parallel_vel S
  refine ⟨l, f, ⟨hγ, hl.1, fun i => (hf i).1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩, hl.2, fun j => (hf j).2⟩
  · rw [IsParallelAlong.gA_const S hγ hvp hvp ht h0, c2_gA_maxGeo_zero, hv]; exact hF.null_k
  · rw [IsParallelAlong.gA_const S hγ hl.1 hl.1 ht h0, c2_gA_maxGeo_zero, hl.2]; exact hF.null_l
  · rw [IsParallelAlong.gA_const S hγ hvp hl.1 ht h0, c2_gA_maxGeo_zero, hv, hl.2]; exact hF.cross
  · rw [IsParallelAlong.gA_const S hγ hvp (hf i).1 ht h0, c2_gA_maxGeo_zero, hv, (hf i).2]
    exact hF.perp_k i
  · rw [IsParallelAlong.gA_const S hγ hl.1 (hf i).1 ht h0, c2_gA_maxGeo_zero, hl.2, (hf i).2]
    exact hF.perp_l i
  · rw [IsParallelAlong.gA_const S hγ (hf i).1 (hf j).1 ht h0, c2_gA_maxGeo_zero, (hf i).2,
      (hf j).2]
    exact hF.orthonormal i j

theorem C2PointConeFrame.coneJ_perp0 (hF : S.C2PointConeFrame p k l₀ f₀) (j : Fin 2) :
    S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0)) (S.c2PointConeAngularJ p k l₀ f₀ j) 0 = 0 ∧
      S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0))
        (S.covDA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ j)) 0 = 0 := by
  obtain ⟨-, hJ0, hDJ0⟩ := c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j
  rw [c2_gA_maxGeo_zero, c2_gA_maxGeo_zero, (S.maxGeo_spec p k 0).2.2.1, hJ0, hDJ0, map_zero]
  exact ⟨rfl, hF.perp_k j⟩

/-- **`J_j ⊥ G'`** on the whole maximal domain. -/
theorem C2PointConeFrame.coneJ_perp (hF : S.C2PointConeFrame p k l₀ f₀) (j : Fin 2) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.gA (S.maxGeo p k 0) (vel (S.maxGeo p k 0)) (S.c2PointConeAngularJ p k l₀ f₀ j) t = 0 :=
  (IsJacobiAlong.perp S ((S.maxGeo_spec p k 0).2.2.2.1.1) (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1
    (S.maxGeo_spec p k 0).1 (hF.coneJ_perp0 j).1 (hF.coneJ_perp0 j).2 ht).1

/-- **Longitudinal decomposition** of the actual angular derivative in any parallel null frame. -/
theorem C2PointConeFrame.coneJ_decomp (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (j : Fin 2) :
    S.c2PointConeAngularJ p k l₀ f₀ j t =
      (-S.gA (S.maxGeo p k 0) l (S.c2PointConeAngularJ p k l₀ f₀ j) t) • vel (S.maxGeo p k 0) t +
        ∑ i, S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t i j • f i t := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hperp := hF.coneJ_perp j ht
  have hk := hL.null t ht
  have hl := hL.null_l t ht
  have hkl := hL.cross t ht
  have hke := hL.perp_k t ht
  have hle := hL.perp_l t ht
  have hee := hL.orthonormal t ht
  simp only [gA] at hperp hk hl hkl hke hle hee
  exact FormAlg.null_expand ((S.met (S.maxGeo p k 0 t)).isSymmForm_g (S.met_mem_U _))
    hk hl hkl hke hle hee hdim hperp

/-- **`B = AᵀA`**: the Gram matrix of the actual angular derivatives in any parallel null frame. -/
theorem C2PointConeFrame.coneGram_eq (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeGram p k l₀ f₀ t = (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)ᵀ *
      S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t := by
  ext i j
  have hdec := hF.coneJ_decomp hL ht i
  have hperp := hF.coneJ_perp j ht
  simp only [gA] at hperp
  simp only [c2PointConeGram, Matrix.mul_apply, Matrix.transpose_apply, gA]
  rw [hdec]
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, hperp, mul_zero, zero_add]
  rfl

/-- **`a = |det A|`.** -/
theorem C2PointConeFrame.coneArea_eq_abs_det (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeArea p k l₀ f₀ t = |(S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t).det| := by
  rw [c2PointConeArea, hF.coneGram_eq hL ht, Matrix.det_mul, Matrix.det_transpose,
    Real.sqrt_mul_self_eq_abs]

/-! ### Regular points: the genuine derivative of `log a` -/

theorem C2PointConeFrame.matrix_data (_hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) :
    ∀ t ∈ S.maxDom p k 0, HasMDerivAt
      (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀))
      (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) t := by
  intro t ht
  exact S.hasMDerivAt_jacobiMatA hL.geod hL.parallel
    (fun j u hu => ((c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1 u hu).1.1) ht

theorem C2PointConeFrame.coneArea_eventuallyEq (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeArea p k l₀ f₀ =ᶠ[𝓝 t]
      fun s => |(S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) s).det| :=
  Filter.mem_of_superset (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds ht) fun _ hs =>
    hF.coneArea_eq_abs_det hL hs

/-- **Continuity of the area** on the maximal domain. -/
theorem C2PointConeFrame.continuousAt_coneArea (hF : S.C2PointConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) : ContinuousAt (S.c2PointConeArea p k l₀ f₀) t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  have hc : ContinuousAt (fun s =>
      |(S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) s).det|) t :=
    (continuous_abs.comp (continuous_id.matrix_det)).continuousAt.comp
      (hF.matrix_data hL t ht).c2MatrixContinuousAt
  exact hc.congr_of_eventuallyEq (hF.coneArea_eventuallyEq hL ht)

/-- **Genuine derivative of `log a` at a regular point**: `(log a)'(t) = θ(A(t),P(t))`. -/
theorem C2PointConeFrame.hasDerivAt_log_coneArea (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s))
      (theta (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)
        (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)) t := by
  set A := S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  have hdet : (A t).det ≠ 0 := by
    intro h; rw [hF.coneArea_eq_abs_det hL ht, h, abs_zero] at hpos; exact lt_irrefl _ hpos
  have hd := (hasDerivAt_det_theta (hF.matrix_data hL t ht) hdet).log hdet
  rw [mul_div_cancel_left₀ _ hdet] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hF.coneArea_eventuallyEq hL ht] with s hs
  rw [hs, Real.log_abs]

/-- **`Θ = θ(A,P)`** at a regular point. -/
theorem C2PointConeFrame.coneTheta_eq_theta (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    S.c2PointConeTheta p k l₀ f₀ t = theta (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t)
      (S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) :=
  (hF.hasDerivAt_log_coneArea hL ht hpos).deriv

theorem C2PointConeFrame.hasDerivAt_log_coneArea_theta (hF : S.C2PointConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s)) (S.c2PointConeTheta p k l₀ f₀ t) t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  rw [hF.coneTheta_eq_theta hL ht hpos]
  exact hF.hasDerivAt_log_coneArea hL ht hpos

/-- **`a' = aΘ` and `Θ = a'/a`** at a regular point. -/
theorem C2PointConeFrame.hasDerivAt_coneArea (hF : S.C2PointConeFrame p k l₀ f₀) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hpos : 0 < S.c2PointConeArea p k l₀ f₀ t) :
    HasDerivAt (S.c2PointConeArea p k l₀ f₀) (S.c2PointConeArea p k l₀ f₀ t * S.c2PointConeTheta p k l₀ f₀ t) t ∧
      S.c2PointConeTheta p k l₀ f₀ t = deriv (S.c2PointConeArea p k l₀ f₀) t / S.c2PointConeArea p k l₀ f₀ t := by
  have hlog := hF.hasDerivAt_log_coneArea_theta ht hpos
  have hev : ∀ᶠ s in 𝓝 t, 0 < S.c2PointConeArea p k l₀ f₀ s :=
    (hF.continuousAt_coneArea ht).eventually (lt_mem_nhds hpos)
  have hexp := hlog.exp
  rw [Real.exp_log hpos] at hexp
  have hd : HasDerivAt (S.c2PointConeArea p k l₀ f₀) (S.c2PointConeArea p k l₀ f₀ t * S.c2PointConeTheta p k l₀ f₀ t)
      t := hexp.congr_of_eventuallyEq (hev.mono fun s hs => (Real.exp_log hs).symm)
  refine ⟨hd, ?_⟩
  rw [hd.deriv, mul_div_cancel_left₀ _ hpos.ne']

/-! ### The vertex: `A/t → I`, `a/t² → 1`, `tΘ → 2`, initial divergence -/

theorem C2PointConeFrame.point_source (_hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0))
    (h0 : ∀ j, f j 0 = f₀ j) :
    S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) 0 = 0 ∧
      S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) 0 = 1 :=
  S.pointSource_mats (hL.orthonormal 0 (S.maxGeo_spec p k 0).1)
    (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.1)
    (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.2.trans (h0 j).symm)

/-- **`A(t)/t → I`** as `t → 0⁺`. -/
theorem C2PointConeFrame.tendsto_coneMatA_div (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0))
    (h0 : ∀ j, f j 0 = f₀ j) :
    Tendsto (fun t => t⁻¹ • S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t) (𝓝[>] 0)
      (𝓝 1) := by
  obtain ⟨hA0, hP0⟩ := hF.point_source hL h0
  have hA := hF.matrix_data hL 0 (S.maxGeo_spec p k 0).1
  rw [hP0] at hA
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hA i j)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => ne_of_gt hx)
  refine hs.congr fun t => ?_
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Matrix.smul_apply]
  rw [hA0]
  simp

/-- **`a(t)/t² → 1`** as `t → 0⁺`. -/
theorem C2PointConeFrame.tendsto_coneArea_div_sq (hF : S.C2PointConeFrame p k l₀ f₀) :
    Tendsto (fun t => S.c2PointConeArea p k l₀ f₀ t / t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  set A := S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  have hlim := ((continuous_abs.comp continuous_id.matrix_det).tendsto (1 : Matrix (Fin 2)
    (Fin 2) ℝ)).comp (hF.tendsto_coneMatA_div hL h0)
  simp only [Function.comp_def, Matrix.det_one, abs_one, id] at hlim
  refine hlim.congr' ?_
  have hD : S.maxDom p k 0 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds (S.maxGeo_spec p k 0).1)
  filter_upwards [hD, self_mem_nhdsWithin] with t htD (ht : 0 < t)
  rw [hF.coneArea_eq_abs_det hL htD, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]

/-- **`tΘ(t) → 2`** as `t → 0⁺`. -/
theorem C2PointConeFrame.tendsto_mul_coneTheta (hF : S.C2PointConeFrame p k l₀ f₀) :
    Tendsto (fun t => t * S.c2PointConeTheta p k l₀ f₀ t) (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  set A := S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  set P := S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀)
  obtain ⟨-, hP0⟩ := hF.point_source hL h0
  have hPc : Tendsto P (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt P 0 :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
        (S.hasDerivAt_jacobiMatA'_entry hL.geod hL.parallel
          (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1)
          (S.maxGeo_spec p k 0).1 i j).continuousAt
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
  have hD : S.maxDom p k 0 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds (S.maxGeo_spec p k 0).1)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < S.c2PointConeArea p k l₀ f₀ t / t ^ 2 :=
    hF.tendsto_coneArea_div_sq.eventually (lt_mem_nhds one_pos)
  filter_upwards [hD, self_mem_nhdsWithin, hpos] with t htD (ht : 0 < t) hat
  have ha : 0 < S.c2PointConeArea p k l₀ f₀ t := by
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
theorem C2PointConeFrame.exists_vertex_divergence (hF : S.C2PointConeFrame p k l₀ f₀) :
    ∃ ε > 0, ∀ t, 0 < t → t < ε →
      t ∈ S.maxDom p k 0 ∧ 0 < S.c2PointConeArea p k l₀ f₀ t ∧ 0 < S.c2PointConeTheta p k l₀ f₀ t := by
  have hD : S.maxDom p k 0 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds (S.maxGeo_spec p k 0).1)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < S.c2PointConeArea p k l₀ f₀ t / t ^ 2 :=
    hF.tendsto_coneArea_div_sq.eventually (lt_mem_nhds one_pos)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t * S.c2PointConeTheta p k l₀ f₀ t :=
    hF.tendsto_mul_coneTheta.eventually (lt_mem_nhds two_pos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S.maxDom p k 0 from hD).and (h2.and h3))
  refine ⟨u, hu, fun t ht htu => ?_⟩
  obtain ⟨htD, ha, hθ⟩ := hsub ⟨ht, htu⟩
  refine ⟨htD, ?_, ?_⟩
  · have := mul_pos ha (pow_pos ht 2); rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at this
  · by_contra h
    exact absurd hθ (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 h)))


end LorentzSpacetimeC2
end SingularityLab.Geometry
