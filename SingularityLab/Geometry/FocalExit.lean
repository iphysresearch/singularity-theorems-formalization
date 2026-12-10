import SingularityLab.Geometry.SurfaceFocal
import SingularityLab.Geometry.NullFocal
import SingularityLab.MatrixODE.TidalVanish

/-!
# SG-04 B: a focal point of a spacelike 2-surface forces exit into its chronological future

Matrix layer (`MatrixODE.focal_index_matrix`): for the screen Jacobi tensor `A` of a surface
(`A(0) = 1`, `A' = P`, `P' = −KA`) degenerating at `b` (`A(b)c = 0`), the broken test field
`x = Ac + ε(t/b)w` on `[0,b]`, `x = ε((T−t)/(T−b))w` on `[b,T]` has
`I(x) = −⟨P(0)c,c⟩ + 2ε⟨P(b)c,w⟩ + ε²Q`; with `w = −P(b)c ≠ 0` and small `ε > 0` the surface
index `I(x) + ⟨P(0)c,c⟩` (the boundary term is `−II(w,w)`) is negative.

Geometric layer (`exit_of_screen_degenerate`): for screen Jacobi data of a spacelike 2-surface
along the null normal geodesic `γ` from `φ(y₀)` (`SurfaceJacobiData`), a degeneration
`det A(b) = 0` (a focal point at `b`), and any `T > b` with `[0,T]` in the domain, some point
`φ(y)` of the surface patch satisfies `φ(y) ≪ γ(T)`.  The comparison
variation starts **exactly on the surface** (`chron_from_curve`, with the surface curve
`s ↦ φ(y₀ + s w)`), the boundary term is the real second fundamental form (`secondFFv`), and
`P(b)c ≠ 0` is proved by Jacobi uniqueness (otherwise the focal Jacobi field would be tangential,
making `Dφ(w)` null).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

theorem indexIntegrand_smul' (K : Matrix (Fin d) (Fin d) ℝ) (x x' : Fin d → ℝ) (a : ℝ) :
    indexIntegrand K (a • x) (a • x') = a ^ 2 * indexIntegrand K x x' := by
  simp only [indexIntegrand, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem hasVDerivAt_const' (c : Fin d → ℝ) (t : ℝ) : HasVDerivAt (fun _ => c) 0 t :=
  fun i => by simpa using hasDerivAt_const t (c i)

theorem continuousAt_indexIntegrand {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {x x' : ℝ → Fin d → ℝ}
    {t : ℝ} (hK : ContinuousAt K t) (hx : ContinuousAt x t) (hx' : ContinuousAt x' t) :
    ContinuousAt (fun s => indexIntegrand (K s) (x s) (x' s)) t := by
  unfold indexIntegrand
  exact (continuousAt_dot hx' hx').sub (continuousAt_dot (continuousAt_mulVec hK hx) hx)

/-- **Index of the broken focal test field.** -/
theorem focal_index_matrix {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {b T : ℝ} (hb0 : 0 < b)
    (hbT : b < T) (hA : ∀ t ∈ Icc 0 b, HasMDerivAt A (P t) t)
    (hP : ∀ t ∈ Icc 0 b, HasMDerivAt P (-(K t * A t)) t) (hK : ∀ t ∈ Icc 0 T, (K t)ᵀ = K t)
    (hKc : ∀ t ∈ Icc 0 T, ContinuousAt K t) (hA0 : A 0 = 1) {c w : Fin d → ℝ}
    (hAb : A b *ᵥ c = 0) (ε : ℝ) :
    indexForm K (fun t => A t *ᵥ c + (ε * (t / b)) • w) (fun t => P t *ᵥ c + (ε / b) • w) 0 b +
      indexForm K (fun t => (ε * ((T - t) / (T - b))) • w) (fun _ => (-(ε / (T - b))) • w) b T =
    -((P 0 *ᵥ c) ⬝ᵥ c) + 2 * ε * ((P b *ᵥ c) ⬝ᵥ w) +
      ε ^ 2 * (indexForm K (fun t => (t / b) • w) (fun _ => (1 / b) • w) 0 b +
        indexForm K (fun t => ((T - t) / (T - b)) • w) (fun _ => (-(1 / (T - b))) • w) b T) := by
  have hTb : 0 < T - b := by linarith
  have hsubK : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hbT.le
  have hsubK' : Icc b T ⊆ Icc 0 T := Icc_subset_Icc hb0.le le_rfl
  set u : ℝ → Fin d → ℝ := fun t => A t *ᵥ c
  set u' : ℝ → Fin d → ℝ := fun t => P t *ᵥ c
  have hu : ∀ t ∈ Icc 0 b, HasVDerivAt u (u' t) t := fun t ht => by
    have := (hA t ht).mulVec (hasVDerivAt_const' c t)
    simpa [u, u'] using this
  have hu' : ∀ t ∈ Icc 0 b, HasVDerivAt u' (-(K t *ᵥ u t)) t := fun t ht => by
    have := (hP t ht).mulVec (hasVDerivAt_const' c t)
    simpa [u, u', Matrix.neg_mulVec, Matrix.mulVec_mulVec] using this
  have huc : ∀ t ∈ Icc 0 b, ContinuousAt u t := fun t ht =>
    continuousAt_pi.2 fun i => (hu t ht i).continuousAt
  have hu'c : ∀ t ∈ Icc 0 b, ContinuousAt u' t := fun t ht =>
    continuousAt_pi.2 fun i => (hu' t ht i).continuousAt
  have hlinc : ∀ (f : ℝ → ℝ), Continuous f → Continuous fun t => f t • w := fun f hf =>
    hf.smul continuous_const
  -- the two primitives
  have hF1 : ∀ t ∈ Icc 0 b, HasDerivAt (fun t => u' t ⬝ᵥ u t)
      (indexIntegrand (K t) (u t) (u' t)) t := fun t ht => by
    have := (hu' t ht).dotProduct (hu t ht)
    refine this.congr_deriv ?_
    simp only [indexIntegrand, neg_dotProduct]
    ring
  have hF2 : ∀ t ∈ Icc 0 b, HasDerivAt (fun t => u' t ⬝ᵥ ((t / b) • w))
      (u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w)) t := fun t ht => by
    have hw : HasVDerivAt (fun t => (t / b) • w) ((1 / b) • w) t := fun i => by
      simpa [Pi.smul_apply, smul_eq_mul] using ((hasDerivAt_id t).div_const b).mul_const (w i)
    have := (hu' t ht).dotProduct hw
    refine this.congr_deriv ?_
    simp only [neg_dotProduct]
    ring
  have hI1c : ∀ t ∈ Icc 0 b, ContinuousAt (fun t => indexIntegrand (K t) (u t) (u' t)) t :=
    fun t ht => continuousAt_indexIntegrand (hKc t (hsubK ht)) (huc t ht) (hu'c t ht)
  have hI2c : ∀ t ∈ Icc 0 b, ContinuousAt
      (fun t => u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w)) t := fun t ht =>
    (continuousAt_dot (hu'c t ht) continuousAt_const).sub
      (continuousAt_dot (continuousAt_mulVec (hKc t (hsubK ht)) (huc t ht))
        (hlinc _ (continuous_id.div_const b)).continuousAt)
  have hI3c : ∀ t ∈ Icc 0 b, ContinuousAt
      (fun t => indexIntegrand (K t) ((t / b) • w) ((1 / b) • w)) t := fun t ht =>
    continuousAt_indexIntegrand (hKc t (hsubK ht))
      (hlinc _ (continuous_id.div_const b)).continuousAt continuousAt_const
  have hI4c : ∀ t ∈ Icc b T, ContinuousAt
      (fun t => indexIntegrand (K t) (((T - t) / (T - b)) • w) ((-(1 / (T - b))) • w)) t :=
    fun t ht => continuousAt_indexIntegrand (hKc t (hsubK' ht))
      (hlinc _ ((continuous_const.sub continuous_id).div_const _)).continuousAt continuousAt_const
  have hii : ∀ {f : ℝ → ℝ} {x y : ℝ}, x ≤ y → (∀ t ∈ Icc x y, ContinuousAt f t) →
      IntervalIntegrable f volume x y := fun hxy hf =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hxy]; exact fun t ht => (hf t ht).continuousWithinAt)
  have hFTC1 : ∫ t in (0 : ℝ)..b, indexIntegrand (K t) (u t) (u' t) = -((P 0 *ᵥ c) ⬝ᵥ c) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF1 t (by
      rwa [uIcc_of_le hb0.le] at ht)) (hii hb0.le hI1c)]
    simp [u, u', hAb, hA0]
  have hFTC2 : ∫ t in (0 : ℝ)..b, (u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w)) =
      (P b *ᵥ c) ⬝ᵥ w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF2 t (by
      rwa [uIcc_of_le hb0.le] at ht)) (hii hb0.le hI2c)]
    simp [u', hb0.ne']
  -- pointwise expansions
  have hpt1 : ∀ t ∈ Icc 0 b, indexIntegrand (K t) (A t *ᵥ c + (ε * (t / b)) • w)
      (P t *ᵥ c + (ε / b) • w) = indexIntegrand (K t) (u t) (u' t) +
        2 * ε * (u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w)) +
        ε ^ 2 * indexIntegrand (K t) ((t / b) • w) ((1 / b) • w) := by
    intro t ht
    have e1 : A t *ᵥ c + (ε * (t / b)) • w = u t + ε • ((t / b) • w) := by
      simp only [u, smul_smul]
    have e2 : P t *ᵥ c + (ε / b) • w = u' t + ε • ((1 / b) • w) := by
      simp only [u', smul_smul, mul_one_div]
    rw [e1, e2, indexIntegrand_add_smul (hK t (hsubK ht))]
  have hpt2 : ∀ t ∈ Icc b T, indexIntegrand (K t) ((ε * ((T - t) / (T - b))) • w)
      ((-(ε / (T - b))) • w) =
      ε ^ 2 * indexIntegrand (K t) (((T - t) / (T - b)) • w) ((-(1 / (T - b))) • w) := by
    intro t _
    have e1 : (ε * ((T - t) / (T - b))) • w = ε • (((T - t) / (T - b)) • w) := by rw [smul_smul]
    have e2 : (-(ε / (T - b))) • w = ε • ((-(1 / (T - b))) • w) := by
      rw [smul_smul]; congr 1; ring
    rw [e1, e2, indexIntegrand_smul']
  have hform1 : indexForm K (fun t => A t *ᵥ c + (ε * (t / b)) • w)
      (fun t => P t *ᵥ c + (ε / b) • w) 0 b =
      -((P 0 *ᵥ c) ⬝ᵥ c) + 2 * ε * ((P b *ᵥ c) ⬝ᵥ w) +
        ε ^ 2 * indexForm K (fun t => (t / b) • w) (fun _ => (1 / b) • w) 0 b := by
    unfold indexForm
    rw [intervalIntegral.integral_congr (g := fun t => indexIntegrand (K t) (u t) (u' t) +
        2 * ε * (u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w)) +
        ε ^ 2 * indexIntegrand (K t) ((t / b) • w) ((1 / b) • w))
      (fun t ht => hpt1 t (by rwa [uIcc_of_le hb0.le] at ht))]
    have i1 := hii hb0.le hI1c
    have i2 : IntervalIntegrable (fun t => 2 * ε *
        (u' t ⬝ᵥ ((1 / b) • w) - (K t *ᵥ u t) ⬝ᵥ ((t / b) • w))) volume 0 b :=
      (hii hb0.le hI2c).const_mul _
    have i3 : IntervalIntegrable (fun t => ε ^ 2 *
        indexIntegrand (K t) ((t / b) • w) ((1 / b) • w)) volume 0 b :=
      (hii hb0.le hI3c).const_mul _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC1, hFTC2]
  have hform2 : indexForm K (fun t => (ε * ((T - t) / (T - b))) • w)
      (fun _ => (-(ε / (T - b))) • w) b T = ε ^ 2 *
        indexForm K (fun t => ((T - t) / (T - b)) • w) (fun _ => (-(1 / (T - b))) • w) b T := by
    unfold indexForm
    rw [intervalIntegral.integral_congr (g := fun t => ε ^ 2 *
        indexIntegrand (K t) (((T - t) / (T - b)) • w) ((-(1 / (T - b))) • w))
      (fun t ht => hpt2 t (by rwa [uIcc_of_le hbT.le] at ht)),
      intervalIntegral.integral_const_mul]
  rw [hform1, hform2]
  ring

end SingularityLab.MatrixODE
namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

/-- Second derivative of a surface line. -/
theorem surface_line_derivs {φ : F₂ → E} {V : Set F₂} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) {y₀ : F₂} (hy₀ : y₀ ∈ V) (w : F₂) :
    ContDiffAt ℝ 3 (fun s : ℝ => φ (y₀ + s • w)) 0 ∧
      deriv (fun s : ℝ => φ (y₀ + s • w)) 0 = fderiv ℝ φ y₀ w ∧
      deriv (deriv (fun s : ℝ => φ (y₀ + s • w))) 0 = fderiv ℝ (fderiv ℝ φ) y₀ w w := by
  have hφa : ∀ y ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) φ y := fun y hy => hφ.contDiffAt (hV.mem_nhds hy)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y₀ + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add y₀
  have hlc : Continuous fun s : ℝ => y₀ + s • w := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), y₀ + s • w ∈ V :=
    hlc.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hy₀)
  have h3 : ContDiffAt ℝ 3 (fun s : ℝ => φ (y₀ + s • w)) 0 := by
    have h1 : ContDiffAt ℝ 3 φ (y₀ + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact (hφa y₀ hy₀).of_le (WithTop.coe_le_coe.2 le_top)
    exact h1.comp (f := fun s : ℝ => y₀ + s • w) 0
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hd1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => φ (y₀ + s • w))
      (fderiv ℝ φ (y₀ + s • w) w) s := by
    filter_upwards [hev] with s hs
    exact ((hφa _ hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) y₀ :=
    ((hφa y₀ hy₀).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by norm_num)
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (y₀ + s • w) w)
      (fderiv ℝ (fderiv ℝ φ) y₀ w w) 0 := by
    have := (hdd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    simpa using this
  refine ⟨h3, by rw [hd1.self_of_nhds.deriv]; simp, ?_⟩
  have hev2 : deriv (fun s : ℝ => φ (y₀ + s • w)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => fderiv ℝ φ (y₀ + s • w) w := hd1.mono fun s hs => hs.deriv
  rw [hev2.deriv_eq, hd2.deriv]

/-- `k`-component of the second fundamental form of a chart surface `φ` at `y₀` (only the vector
`k` at the point is needed). -/
noncomputable def secondFFv (φ : F₂ → E) (y₀ : F₂) (k : E) (u v : F₂) : ℝ :=
  (S.metric e he).g (φ y₀) k (fderiv ℝ (fderiv ℝ φ) y₀ u v +
    (S.metric e he).Γ (φ y₀) (fderiv ℝ φ y₀ u) (fderiv ℝ φ y₀ v))

/-- Covariant acceleration of the surface line `s ↦ φ(y₀ + s w)` at `s = 0`. -/
noncomputable def accelv (φ : F₂ → E) (y₀ w : F₂) : E :=
  fderiv ℝ (fderiv ℝ φ) y₀ w w + (S.metric e he).Γ (φ y₀) (fderiv ℝ φ y₀ w) (fderiv ℝ φ y₀ w)

variable {S}

theorem secondFFv_sum {φ : F₂ → E} {y₀ : F₂} {k : E} (c : Fin 2 → ℝ) (u : Fin 2 → F₂) :
    S.secondFFv (he := he) φ y₀ k (∑ j, c j • u j) (∑ j, c j • u j) =
      ∑ i, ∑ j, c i * c j * S.secondFFv (he := he) φ y₀ k (u i) (u j) := by
  simp only [secondFFv, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum, map_add]
  simp only [Fin.sum_univ_two]
  ring

theorem secondFFv_symm {φ : F₂ → E} {V : Set F₂} (hV : IsOpen V) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V)
    {y₀ : F₂} (hy₀ : y₀ ∈ V) (hU : φ y₀ ∈ (S.metric e he).U) (k : E) (u v : F₂) :
    S.secondFFv (he := he) φ y₀ k u v = S.secondFFv (he := he) φ y₀ k v u := by
  simp only [secondFFv]
  have h2 : fderiv ℝ (fderiv ℝ φ) y₀ u v = fderiv ℝ (fderiv ℝ φ) y₀ v u :=
    ((hφ.contDiffAt (hV.mem_nhds hy₀)).isSymmSndFDerivAt minSmoothness_two_le_top) u v
  rw [h2, (S.metric e he).Γ_symm hU]

/-- **Screen Jacobi data of a spacelike 2-surface along a null normal geodesic** (no normal
vector field is needed: `k₀` is the null normal at the point, the Jacobi fields have the initial
data `J_j(0) = Dφ(u_j)`, `⟨e_i, D_tJ_j(0)⟩ = −II_{k₀}(u_j,u_i)`, `D_tJ_j(0) ⊥ γ'`). -/
structure SurfaceJacobiData (φ : F₂ → E) (V : Set F₂) (y₀ : F₂) (k₀ : E) (γ : ℝ → X)
    (I : Set ℝ) (l : ℝ → E) (f : Fin 2 → ℝ → E) (u : Fin 2 → F₂) (J : Fin 2 → ℝ → E) : Prop where
  isOpen_V : IsOpen V
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  mem : y₀ ∈ V
  geod : S.IsSpacetimeGeodesic γ I
  zero_mem : (0 : ℝ) ∈ I
  src : γ 0 ∈ e.source
  pos : e (γ 0) = φ y₀
  vel0 : rep e γ (vel γ) 0 = k₀
  frame : S.IsNullFrameAlong γ l f I
  init : ∀ j, rep e γ (f j) 0 = fderiv ℝ φ y₀ (u j)
  orth : ∀ i j, (S.metric e he).g (φ y₀) (fderiv ℝ φ y₀ (u i)) (fderiv ℝ φ y₀ (u j)) =
    if i = j then 1 else 0
  jac : ∀ j, S.IsJacobiAlong γ (J j) I
  jac0 : ∀ j, rep e γ (J j) 0 = fderiv ℝ φ y₀ (u j)
  jacD : ∀ i j, S.gA γ (f i) (S.covDA γ (J j)) 0 = -S.secondFFv (he := he) φ y₀ k₀ (u j) (u i)
  jacDk : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) 0 = 0
  normal : ∀ w, (S.metric e he).g (φ y₀) k₀ (fderiv ℝ φ y₀ w) = 0
  null : (S.metric e he).g (φ y₀) k₀ k₀ = 0
  spacelike : ∀ w, w ≠ 0 → 0 < (S.metric e he).g (φ y₀) (fderiv ℝ φ y₀ w) (fderiv ℝ φ y₀ w)

/-- **Degeneration of the surface screen Jacobi tensor ⇒ the null normal geodesic enters the
chronological future of the surface after the degeneration point** (focal-point exit). -/
theorem exit_of_screen_degenerate {φ : F₂ → E} {V : Set F₂} {y₀ : F₂} {k₀ : E} {γ : ℝ → X}
    {I : Set ℝ} {l : ℝ → E} {f : Fin 2 → ℝ → E} {u : Fin 2 → F₂} {J : Fin 2 → ℝ → E}
    (hd : S.SurfaceJacobiData (he := he) φ V y₀ k₀ γ I l f u J) {b T : ℝ} (hb0 : 0 < b)
    (hbT : b < T) (hsub : Icc 0 T ⊆ I) (hdet : (S.jacobiMatA γ f J b).det = 0)
    (hfut0 : S.IsFutureVec (γ 0) (vel γ 0)) :
    ∃ y ∈ V, S.Chron (e.symm (φ y)) (γ T) := by
  classical
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hy₀ := hd.mem
  have hγ := hd.geod
  have hF := hd.frame
  have h0I := hd.zero_mem
  have hsrc := hd.src
  have hpos := hd.pos
  have hvel0 := hd.vel0
  have hbI : b ∈ I := hsub ⟨hb0.le, hbT.le⟩
  have hT0 : 0 < T := hb0.trans hbT
  have hTI : T ∈ I := hsub ⟨hT0.le, le_rfl⟩
  have hU0 : φ y₀ ∈ (S.metric e he).U := by rw [← hpos, S.domain]; exact e.map_source hsrc
  have hJ := hd.jac
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) 0 = 0 := fun j => by
    rw [S.gA_chart he hsrc, hvel0, hd.jac0 j, hpos]; exact hd.normal _
  have hp1 := hd.jacDk
  have hA0 : S.jacobiMatA γ f J 0 = 1 := by
    ext i j
    simp only [jacobiMatA, Matrix.one_apply]
    rw [S.gA_chart he hsrc, hd.init i, hd.jac0 j, hpos, hd.orth]
  have hP0 : S.jacobiMatA' γ f J 0 =
      Matrix.of (fun i j => -S.secondFFv (he := he) φ y₀ k₀ (u j) (u i)) := by
    ext i j
    simp only [jacobiMatA', Matrix.of_apply]
    exact hd.jacD i j
  obtain ⟨hAd, hPd, hKs⟩ := S.null_matrix_data_along hF hdim hJ h0I hp0 hp1
  set Am := S.jacobiMatA γ f J
  set Pm := S.jacobiMatA' γ f J
  set Km := S.tidalA γ f
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  -- the focal Jacobi field
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  set Vt : ℝ → E := fun τ => ∑ j, c j • J j τ
  have hp0' : S.gA γ (vel γ) Vt 0 = 0 := by
    simp only [gA, Vt, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by
      have := hp0 j; simp only [gA] at this; rw [this, mul_zero]
  have hp1' : S.gA γ (vel γ) (S.covDA γ Vt) 0 = 0 := by
    simp only [gA]
    rw [hDs 0 h0I]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by
      have := hp1 j; simp only [gA] at this; rw [this, mul_zero]
  have hperpV : ∀ t ∈ I, S.gA γ (vel γ) Vt t = 0 ∧ S.gA γ (vel γ) (S.covDA γ Vt) t = 0 :=
    fun t ht => IsJacobiAlong.perp S hγ hJs h0I hp0' hp1' ht
  have hcomp : ∀ t, S.compsA γ f Vt t = Am t *ᵥ c := fun t => by
    funext i
    simp only [compsA, gA, Vt, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Am,
      jacobiMatA]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcompD : ∀ t ∈ I, S.compsA γ f (S.covDA γ Vt) t = Pm t *ᵥ c := fun t ht => by
    funext i
    simp only [compsA, gA]
    rw [hDs t ht]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Pm, jacobiMatA', gA]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- the tangent vector `w_v = Σ c_j u_j` and `Dφ(w_v)`
  set wv : F₂ := ∑ j, c j • u j
  have hwv0 : wv ≠ 0 := by
    intro hv0
    apply hc
    funext i
    have := congrArg (fun x => (S.metric e he).g (φ y₀) (fderiv ℝ φ y₀ x)
      (fderiv ℝ φ y₀ (u i))) hv0
    simp only [wv, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hd.orth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero,
      _root_.zero_apply] at this
    exact this
  have hrepV0 : rep e γ Vt 0 = fderiv ℝ φ y₀ wv := by
    simp only [rep, Vt, map_sum, map_smul, wv]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact hd.jac0 j
  -- `D_t` of `Vt` at `b` is not tangential
  have hscreen0 : ∀ t ∈ I, (∀ i, S.gA γ (f i) Vt t = 0) →
      Vt t = (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (l t) (Vt t)) • vel γ t := by
    intro t ht hs
    have hexp := (S.met (γ t)).null_expand (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
      (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperpV t ht).1
    conv_lhs => rw [hexp]
    rw [Finset.sum_eq_zero (fun i _ => by
      have := hs i; simp only [gA] at this; rw [this, zero_smul]), add_zero]
  have hscreenD : ∀ t ∈ I, (∀ i, S.gA γ (f i) (S.covDA γ Vt) t = 0) →
      S.covDA γ Vt t = (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (l t) (S.covDA γ Vt t)) •
        vel γ t := by
    intro t ht hs
    have hexp := (S.met (γ t)).null_expand (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
      (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperpV t ht).2
    conv_lhs => rw [hexp]
    rw [Finset.sum_eq_zero (fun i _ => by
      have := hs i; simp only [gA] at this; rw [this, zero_smul]), add_zero]
  have hAcomp : ∀ i, S.gA γ (f i) Vt b = 0 := fun i => by
    have := congrFun (hcomp b) i
    rw [hAc] at this; exact this
  set μb : ℝ := -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b) (Vt b)
  have hVb : Vt b = μb • vel γ b := hscreen0 b hbI hAcomp
  have hPbc : Pm b *ᵥ c ≠ 0 := by
    intro hPc
    have hDcomp : ∀ i, S.gA γ (f i) (S.covDA γ Vt) b = 0 := fun i => by
      have := congrFun (hcompD b hbI) i
      rw [hPc] at this; exact this
    set ν : ℝ := -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b) (S.covDA γ Vt b)
    have hDVb : S.covDA γ Vt b = ν • vel γ b := hscreenD b hbI hDcomp
    -- the tangential Jacobi field with the same data at `b`
    set Jt : Fin 2 → ℝ → E := fun i => if i = 0 then fun t => (t - (b - 1)) • vel γ t
      else fun t => (t - b) • vel γ t
    have hJt : ∀ i ∈ (Finset.univ : Finset (Fin 2)), S.IsJacobiAlong γ (Jt i) I := fun i _ => by
      by_cases hi : i = 0
      · simp only [Jt, hi, if_true]; exact (hγ.jacobi_tangent S (b - 1)).1
      · simp only [Jt, hi, if_false]; exact (hγ.jacobi_tangent S b).1
    set κ : Fin 2 → ℝ := fun i => if i = 0 then μb else ν - μb
    obtain ⟨hYs, hDYs⟩ := IsJacobiAlong.sum S hγ Finset.univ κ hJt
    have hYb : (fun τ => ∑ i, κ i • Jt i τ) b = Vt b := by
      simp only [Fin.sum_univ_two, κ, Jt, if_true, show (1 : Fin 2) ≠ 0 from by decide, if_false]
      rw [hVb]; simp only [sub_self, zero_smul, smul_zero, add_zero]
      rw [show b - (b - 1) = 1 by ring, one_smul]
    have hDYb : S.covDA γ (fun τ => ∑ i, κ i • Jt i τ) b = S.covDA γ Vt b := by
      rw [hDYs b hbI, hDVb]
      simp only [Fin.sum_univ_two, κ, Jt, if_true, show (1 : Fin 2) ≠ 0 from by decide, if_false,
        (hγ.jacobi_tangent S (b - 1)).2 b hbI, (hγ.jacobi_tangent S b).2 b hbI]
      rw [← add_smul]; congr 1; ring
    have heq := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJs hYs hbI hYb.symm hDYb.symm
    have h0 := heq h0I
    simp only [Fin.sum_univ_two, κ, Jt, if_true, show (1 : Fin 2) ≠ 0 from by decide,
      if_false] at h0
    -- `Dφ(w_v)` would be a multiple of the null normal
    have hrel : rep e γ Vt 0 = (μb * (0 - (b - 1)) + (ν - μb) * (0 - b)) • k₀ := by
      simp only [rep]
      rw [show Vt 0 = (μb * (0 - (b - 1)) + (ν - μb) * (0 - b)) • vel γ 0 by
        rw [h0, smul_smul, smul_smul, ← add_smul]]
      rw [map_smul]
      congr 1
    rw [hrepV0] at hrel
    have hsp := hd.spacelike wv hwv0
    rw [hrel, map_smul, map_smul, _root_.smul_apply, hd.null] at hsp
    simp at hsp
  -- the broken test field
  set w : Fin 2 → ℝ := -(Pm b *ᵥ c)
  obtain ⟨W, hWpar, hW0⟩ := S.exists_parallelAlong hγ h0I (∑ i, w i • f i 0)
  have hWcomp : ∀ t ∈ I, S.compsA γ f W t = w := fun t ht => by
    funext i
    simp only [compsA]
    rw [IsParallelAlong.gA_const S hγ (hF.parallel i) hWpar ht h0I]
    have hon : ∀ j, (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (f i 0) (f j 0) =
        if i = j then 1 else 0 := fun j => hF.orthonormal 0 h0I i j
    simp only [gA, hW0, map_sum, map_smul, smul_eq_mul, hon, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hWperp : ∀ t ∈ I, S.gA γ (vel γ) W t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ (hγ.parallel_vel S) hWpar ht h0I]
    simp only [gA, hW0, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => by
      have := hF.perp_k 0 h0I i; simp only [gA] at this; rw [this, mul_zero]
  have hWs := IsParallelAlong.smoothAlong S hγ hWpar
  have hvs := IsParallelAlong.smoothAlong S hγ (hγ.parallel_vel S)
  have hVts := IsJacobiAlong.smoothAlong S hγ hJs
  set Q : ℝ := indexForm Km (fun t => (t / b) • w) (fun _ => (1 / b) • w) 0 b +
    indexForm Km (fun t => ((T - t) / (T - b)) • w) (fun _ => (-(1 / (T - b))) • w) b T
  set a : ℝ := (Pm b *ᵥ c) ⬝ᵥ (Pm b *ᵥ c)
  have ha : 0 < a := by
    simp only [a, dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hPbc
    have h1 : 0 < (Pm b *ᵥ c) i * (Pm b *ᵥ c) i := by
      exact mul_self_pos.2 hi
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => (Pm b *ᵥ c) j * (Pm b *ᵥ c) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  set ε : ℝ := a / (|Q| + 1)
  have hε : 0 < ε := div_pos ha (by positivity)
  set V₀ : ℝ → E := fun t => Vt t + (ε * (t / b)) • W t
  set V₁ : ℝ → E := fun t => ((T - t) / (T - b)) • (μb • vel γ t + ε • W t)
  have hV₀s : SmoothAlong γ V₀ I := smoothAlong_add hVts (smoothAlong_smul hWs (by fun_prop))
  have hV₁s : SmoothAlong γ V₁ I :=
    smoothAlong_smul (smoothAlong_add (smoothAlong_smul hvs contDiff_const)
      (smoothAlong_smul hWs contDiff_const)) (by fun_prop)
  have hsym : ∀ t, ∀ x y : E, (S.met (γ t)).g (chartAt E (γ t) (γ t)) x y =
      (S.met (γ t)).g (chartAt E (γ t) (γ t)) y x := fun t => (S.met (γ t)).symm (S.met_mem_U (γ t))
  -- covariant derivatives of the test fields
  have hcovV₀ : ∀ t ∈ I, S.covDA γ V₀ t = S.covDA γ Vt t + (ε * (1 / b)) • W t := by
    intro t ht
    have hφ : HasDerivAt (fun t => ε * (t / b)) (ε * (1 / b)) t := by
      simpa using ((hasDerivAt_id t).div_const b).const_mul ε
    have h1 := (hVts t ht).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun s => (ε * (s / b)) • W s)) t :=
      (smoothAlong_smul hWs (by fun_prop) t ht).differentiableAt (by norm_num)
    rw [S.covDA_add h1 h2, S.covDA_smul (φ := fun s => ε * (s / b)) hφ.differentiableAt
      ((hWs t ht).differentiableAt (by norm_num)), (hWpar t ht).2, smul_zero, add_zero, hφ.deriv]
  set U : ℝ → E := fun t => μb • vel γ t + ε • W t
  have hUs : SmoothAlong γ U I :=
    smoothAlong_add (smoothAlong_smul hvs contDiff_const) (smoothAlong_smul hWs contDiff_const)
  have hcovU : ∀ t ∈ I, S.covDA γ U t = 0 := by
    intro t ht
    have h1 : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun s => μb • vel γ s)) t :=
      (smoothAlong_smul hvs contDiff_const t ht).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (fun s => ε • W s)) t :=
      (smoothAlong_smul hWs contDiff_const t ht).differentiableAt (by norm_num)
    rw [S.covDA_add h1 h2,
      S.covDA_smul (φ := fun _ => μb) (differentiableAt_const _) ((hvs t ht).differentiableAt
        (by norm_num)),
      S.covDA_smul (φ := fun _ => ε) (differentiableAt_const _) ((hWs t ht).differentiableAt
        (by norm_num)), hγ.covDA_vel S ht, (hWpar t ht).2]
    simp
  have hcovV₁ : ∀ t ∈ I, S.covDA γ V₁ t = (-(1 / (T - b))) • U t := by
    intro t ht
    have hφ : HasDerivAt (fun t => (T - t) / (T - b)) (-(1 / (T - b))) t := by
      have := ((hasDerivAt_id t).const_sub T).div_const (T - b)
      simpa [neg_div] using this
    rw [S.covDA_smul (φ := fun t => (T - t) / (T - b)) hφ.differentiableAt
      ((hUs t ht).differentiableAt (by norm_num)), hcovU t ht, smul_zero, add_zero, hφ.deriv]
  have hperpV₀ : ∀ t ∈ I, S.gA γ (vel γ) V₀ t = 0 := fun t ht => by
    have h1 := (hperpV t ht).1
    have h2 := hWperp t ht
    simp only [gA, V₀] at h1 h2 ⊢
    rw [map_add, map_smul, h1, h2]; simp
  have hperpDV₀ : ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ V₀) t = 0 := fun t ht => by
    have h1 := (hperpV t ht).2
    have h2 := hWperp t ht
    simp only [gA] at h1 h2 ⊢
    rw [hcovV₀ t ht, map_add, map_smul, h1, h2]; simp
  have hvv : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0 := fun t ht => hF.null t ht
  have hperpU : ∀ t ∈ I, S.gA γ (vel γ) U t = 0 := fun t ht => by
    have h1 := hvv t ht
    have h2 := hWperp t ht
    simp only [gA, U] at h1 h2 ⊢
    rw [map_add, map_smul, map_smul, h1, h2]; simp
  have hperpV₁ : ∀ t ∈ I, S.gA γ (vel γ) V₁ t = 0 := fun t ht => by
    have h1 := hperpU t ht
    simp only [gA, V₁] at h1 ⊢
    rw [map_smul, h1]; simp
  have hperpDV₁ : ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ V₁) t = 0 := fun t ht => by
    have h1 := hperpU t ht
    simp only [gA] at h1 ⊢
    rw [hcovV₁ t ht, map_smul, h1]; simp
  have hp₀ : ∀ t ∈ Icc 0 b, S.gA γ (S.covDA γ V₀) (vel γ) t = 0 := fun t ht => by
    have := hperpDV₀ t (hsub ⟨ht.1, ht.2.trans hbT.le⟩)
    simp only [gA] at this ⊢; rw [hsym]; exact this
  have hp₁ : ∀ t ∈ Icc b T, S.gA γ (S.covDA γ V₁) (vel γ) t = 0 := fun t ht => by
    have := hperpDV₁ t (hsub ⟨hb0.le.trans ht.1, ht.2⟩)
    simp only [gA] at this ⊢; rw [hsym]; exact this
  have hjunc : V₀ b = V₁ b := by
    simp only [V₀, V₁, hVb, div_self hb0.ne', mul_one, div_self (sub_pos.2 hbT).ne', one_smul]
  have hend : V₁ T = 0 := by simp [V₁]
  -- the surface curve and its acceleration
  obtain ⟨hβ, hβ1, hβ2⟩ := surface_line_derivs hd.isOpen_V hd.smooth hy₀ wv
  set β : ℝ → E := fun s => φ (y₀ + s • wv)
  have hβ0 : β 0 = e (γ 0) := by simp only [β, zero_smul, add_zero]; exact hpos.symm
  have hv : rep e γ V₀ 0 = deriv β 0 := by
    rw [hβ1, ← hrepV0]
    simp only [rep, V₀, zero_div, mul_zero, zero_smul, add_zero]
  obtain ⟨Aa, hApar, hAa0⟩ := S.exists_parallelAlong hγ h0I
    (trD e (chartAt E (γ 0)) (γ 0) (S.accelv (he := he) φ y₀ wv))
  have hrepA : rep e γ Aa 0 = S.accelv (he := he) φ y₀ wv := by
    simp only [rep, hAa0]
    exact trD_inv he (chart_mem_atlas E _) hsrc (mem_chart_source E _) _
  have hz : rep e γ Aa 0 = deriv (deriv β) 0 +
      (S.metric e he).Γ (e (γ 0)) (deriv β 0) (deriv β 0) := by
    rw [hrepA, hβ1, hβ2, hpos]; rfl
  have hgA : S.gA γ Aa (vel γ) 0 = S.secondFFv (he := he) φ y₀ k₀ wv wv := by
    rw [S.gA_chart he hsrc, hrepA, hvel0, hpos, (S.metric e he).symm hU0]
    rfl
  -- the index forms in frame components
  have hWc : ∀ t ∈ I, ∀ i, (S.met (γ t)).g (chartAt E (γ t) (γ t)) (f i t) (W t) = w i :=
    fun t ht i => by have := congrFun (hWcomp t ht) i; simpa [compsA, gA] using this
  have hfv : ∀ t ∈ I, ∀ i, (S.met (γ t)).g (chartAt E (γ t) (γ t)) (f i t) (vel γ t) = 0 :=
    fun t ht i => by have := hF.perp_k t ht i; simp only [gA] at this; rw [hsym]; exact this
  have hcompsV₀ : ∀ t ∈ I, S.compsA γ f V₀ t = Am t *ᵥ c + (ε * (t / b)) • w := fun t ht => by
    funext i
    have h1 := congrFun (hcomp t) i
    simp only [compsA, gA, V₀, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 ⊢
    rw [h1, hWc t ht i]
  have hcompsDV₀ : ∀ t ∈ I, S.compsA γ f (S.covDA γ V₀) t = Pm t *ᵥ c + (ε / b) • w :=
    fun t ht => by
      funext i
      have h1 := congrFun (hcompD t ht) i
      simp only [compsA, gA] at h1 ⊢
      rw [hcovV₀ t ht, map_add, map_smul, h1, hWc t ht i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hcompsV₁ : ∀ t ∈ I, S.compsA γ f V₁ t = (ε * ((T - t) / (T - b))) • w := fun t ht => by
    funext i
    simp only [compsA, gA, V₁, map_add, map_smul, smul_eq_mul, Pi.smul_apply, hfv t ht i,
      hWc t ht i]
    ring
  have hcompsDV₁ : ∀ t ∈ I, S.compsA γ f (S.covDA γ V₁) t = (-(ε / (T - b))) • w :=
    fun t ht => by
      funext i
      simp only [compsA, gA]
      rw [hcovV₁ t ht]
      simp only [U, map_add, map_smul, smul_eq_mul, Pi.smul_apply, hfv t ht i, hWc t ht i]
      ring
  have hloc₀ := fun t (ht : t ∈ I) => S.index_frame_null_local hγ hF ht (hperpV₀ t ht)
    (hperpDV₀ t ht) ((hV₀s t ht).differentiableAt (by norm_num))
    (S.continuousAt_rep_covDA hγ hV₀s ht)
  have hloc₁ := fun t (ht : t ∈ I) => S.index_frame_null_local hγ hF ht (hperpV₁ t ht)
    (hperpDV₁ t ht) ((hV₁s t ht).differentiableAt (by norm_num))
    (S.continuousAt_rep_covDA hγ hV₁s ht)
  have hI₀ : S.indexA γ V₀ 0 b = indexForm Km (fun t => Am t *ᵥ c + (ε * (t / b)) • w)
      (fun t => Pm t *ᵥ c + (ε / b) • w) 0 b := by
    unfold indexA indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hb0.le] at ht
    have htI := hsub ⟨ht.1, ht.2.trans hbT.le⟩
    simp only
    rw [(hloc₀ t htI).2.2.2, hcompsV₀ t htI, hcompsDV₀ t htI]
  have hI₁ : S.indexA γ V₁ b T = indexForm Km (fun t => (ε * ((T - t) / (T - b))) • w)
      (fun _ => (-(ε / (T - b))) • w) b T := by
    unfold indexA indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hbT.le] at ht
    have htI := hsub ⟨hb0.le.trans ht.1, ht.2⟩
    simp only
    rw [(hloc₁ t htI).2.2.2, hcompsV₁ t htI, hcompsDV₁ t htI]
  have hsum := focal_index_matrix hb0 hbT (fun t ht => hAd t (hsub ⟨ht.1, ht.2.trans hbT.le⟩))
    (fun t ht => hPd t (hsub ⟨ht.1, ht.2.trans hbT.le⟩)) (fun t ht => hKs t (hsub ht))
    (fun t ht => (hloc₁ t (hsub ht)).1) hA0 (w := w) hAc ε
  have hII : (Pm 0 *ᵥ c) ⬝ᵥ c = -S.secondFFv (he := he) φ y₀ k₀ wv wv := by
    rw [hP0, secondFFv_sum c u]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    rw [secondFFv_symm hd.isOpen_V hd.smooth hy₀ hU0 k₀ (u 1) (u 0)]
    ring
  have hneg : S.indexA γ V₀ 0 b + S.indexA γ V₁ b T - S.gA γ Aa (vel γ) 0 < 0 := by
    rw [hI₀, hI₁, hsum, hII, hgA]
    have hw : (Pm b *ᵥ c) ⬝ᵥ w = -a := dotProduct_neg _ _
    rw [hw]
    have hQ : ε ^ 2 * Q ≤ ε ^ 2 * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) (sq_nonneg ε)
    have hεQ : ε * |Q| < a := by
      have hden : 0 < |Q| + 1 := by positivity
      simp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg Q]
    nlinarith
  -- future orientation and the comparison
  have hne : ∀ t ∈ Icc 0 T, vel (E := E) γ t ≠ 0 := fun t ht h0v => by
    have h1 : S.gA γ (vel γ) l t = -1 := hF.cross t (hsub ht)
    simp only [gA] at h1
    rw [h0v, map_zero, _root_.zero_apply] at h1
    norm_num at h1
  have hfut : ∀ t ∈ Icc 0 T, S.IsFutureVec (γ t) (vel γ t) := fun t ht =>
    hγ.isFutureVec_const S h0I (hvv 0 h0I).le (hne 0 ⟨le_rfl, hT0.le⟩) hfut0 t (hsub ht)
  obtain ⟨δ, hδ, hchr⟩ := chron_from_curve hγ hb0 hbT hsub (fun t ht => hvv t (hsub ht)) hne hfut
    hF.parallel_l hF.cross hApar hV₀s hV₁s hp₀ hp₁ hjunc hend he hsrc hβ hβ0 hv hz hneg
  -- a point of the surface patch on the curve
  have hopen : IsOpen {s : ℝ | y₀ + s • wv ∈ V} :=
    hd.isOpen_V.preimage (by fun_prop)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simp [hy₀])
  set s : ℝ := min (δ / 2) (r / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsr : y₀ + s • wv ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact (min_le_right _ _).trans_lt (by linarith))
  exact ⟨y₀ + s • wv, hsr, hchr s ⟨hs0, hsδ⟩⟩

end LorentzSpacetime

end SingularityLab.Geometry
