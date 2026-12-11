import SingularityLab.Geometry.CompactHypersurface
import SingularityLab.Geometry.ReconvergingCone

/-!
# SG-04 B: a closed trapped surface gives a trapped set (HP 1970 p. 543, (3.23)(i))

A **closed trapped surface** (`IsClosedTrappedSurface`) is a non-empty compact set `Sg ⊆ X`
which is a boundaryless embedded spacelike 2-dimensional submanifold (patches modelled on
`EuclideanSpace ℝ (Fin 2)`, `SpacelikePatch`), covered by patches on which **every future null
normal** `k` (at every point) has negative expansion
`θ_k = −Σ_i II_k(u_i,u_i) < 0` (`IsTrappedPatch`), where `II_k(u,v) = g(k, ∇_u ∂_v φ)` is the
`k`-component of the second fundamental form (`secondFFv`; with `θ = tr(∇k|_{TS})`, the
Weingarten relation `g(∇_u k, ∂_v φ) = −II_k(u,v)` of SG-02) and `u` an orthonormal basis of the
induced metric.  The condition is pointwise in `k` (no normal vector field and no labelling of the
two null normal directions is assumed), invariant under `k ↦ c k` (`c > 0`) since `II_k` is
linear in `k`, and stated for every orthonormal basis (the trace does not depend on it).

Main results (causal completeness, Ricci convergence, strong causality).  Since SG-05 each has an
`_ncc` version assuming only the null convergence condition `NullRicciConvergence` (the Ricci term
is used only along null normal geodesics); the SG-04 statements are corollaries with unchanged
types:
* `exists_surfaceJacobiData`: the screen Jacobi data of the surface along the null normal
  geodesic of any future null normal (frame adapted to the surface, Jacobi fields with
  `J(0) = Dφ(u_j)`, `D_tJ(0)` given by the second fundamental form);
* `exit_of_trapped_normal`: such a geodesic reaches `I⁺(Sg)` (classical focusing from the
  negative initial expansion, then the focal exit with the variation starting on the surface);
* `isCompact_EFut_trapped`: `E⁺(Sg)` is compact (finitely many compact pieces of the bundle of unit
  future null vectors over the surface, exits persisting on neighbourhoods; non-normal null
  directions exit at once by `exit_of_nonnormal`; every point of `E⁺(Sg) \ Sg` lies on a null
  geodesic from `Sg` by the generator lemma);
* `isFutureTrapped_trappedSurface`: `Sg \ I⁺(Sg)` is a future trapped set (local achronality and
  the reduction of `TrappedReduce`; no global achronality of `Sg` is assumed);
  `isPastTrapped_trappedSurface`: the time-reversed version for closed past trapped surfaces.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- The parameter plane of surface patches. -/
abbrev F2 := EuclideanSpace ℝ (Fin 2)

/-- **Trapped patch**: at every point, for every future null normal `k` and every orthonormal
basis `u` of the induced metric, `Σ_i II_k(u_i,u_i) > 0`, i.e. the null expansion
`θ_k = −Σ_i II_k(u_i,u_i)` is negative. -/
def SpacelikePatch.IsTrappedPatch {Sg : Set X} (P : S.SpacelikePatch Sg F2) : Prop :=
  ∀ y ∈ P.V, ∀ k : E, (S.metric P.e P.he).g (P.φ y) k k = 0 →
    (∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
    (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0 →
    ∀ u : Fin 2 → F2, (∀ i j, (S.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) →
    0 < ∑ i, S.secondFFv (he := P.he) P.φ y k (u i) (u i)

/-- **Closed (future) trapped surface** (HP 1970 p. 543): non-empty, compact, boundaryless
embedded spacelike 2-surface, covered by trapped patches. -/
def IsClosedTrappedSurface (Sg : Set X) : Prop :=
  Sg.Nonempty ∧ IsCompact Sg ∧ ∀ x ∈ Sg, ∃ P : S.SpacelikePatch Sg F2, x ∈ P.U ∧ P.IsTrappedPatch

variable {S}

/-- **Screen Jacobi data of a surface along the null normal geodesic of a null normal.** -/
theorem exists_surfaceJacobiData {Sg : Set X} (P : S.SpacelikePatch Sg F2) {y : F2}
    (hy : y ∈ P.V) {k : E} (hk : (S.metric P.e P.he).g (P.φ y) k k = 0) (hk0 : k ≠ 0)
    (hkn : ∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) :
    ∃ (l : ℝ → E) (f : Fin 2 → ℝ → E) (u : Fin 2 → F2) (J : Fin 2 → ℝ → E),
      S.SurfaceJacobiData (he := P.he) P.φ P.V y k
        (S.geodAt (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k))
        (S.geodDom (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k))
        l f u J := by
  classical
  have hx : P.e.symm (P.φ y) ∈ P.e.source := P.mem_source hy
  have hex : P.e (P.e.symm (P.φ y)) = P.φ y := P.e_symm hy
  have hU : P.φ y ∈ (S.metric P.e P.he).U := P.mem_U_metric hy
  have hTinv : ∀ v, trD (chartAt E (P.e.symm (P.φ y))) P.e (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) v) = v := fun v =>
    trD_inv P.he (chart_mem_atlas E _) hx (mem_chart_source E _) v
  have hgT : ∀ v w, (S.met (P.e.symm (P.φ y))).g (chartAt E (P.e.symm (P.φ y))
      (P.e.symm (P.φ y))) (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) v)
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) w) =
      (S.metric P.e P.he).g (P.φ y) v w := fun v w => by
    have := (S.g_trD P.he (chart_mem_atlas E _) hx (mem_chart_source E _) v w).symm
    rwa [hex] at this
  -- an orthonormal basis of the tangent plane
  have hinj : Function.Injective (fderiv ℝ P.φ y) := by
    intro u₁ u₂ h
    by_contra hne
    have := P.spacelike y hy (u₁ - u₂) (sub_ne_zero.2 hne)
    rw [map_sub, h, sub_self, map_zero] at this
    simp at this
  have hW : Module.finrank ℝ (LinearMap.range (fderiv ℝ P.φ y : F2 →ₗ[ℝ] E)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  obtain ⟨ev, hevW, hevON⟩ := (S.metric P.e P.he).exists_orthonormal_of_posDef hU
    (LinearMap.range (fderiv ℝ P.φ y : F2 →ₗ[ℝ] E)) (fun w hw hw0 => by
      obtain ⟨u, rfl⟩ := hw
      exact P.spacelike y hy u (fun h => hw0 (by simp [h]))) hW
  choose u hu using fun j => hevW j
  have hDu : ∀ j, fderiv ℝ P.φ y (u j) = ev j := fun j => hu j
  have horth : ∀ i j, (S.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0 := fun i j => by
    rw [hDu, hDu]; exact hevON i j
  have hke : ∀ i, (S.metric P.e P.he).g (P.φ y) k (ev i) = 0 := fun i => by
    rw [← hDu]; exact hkn _
  have hsym := (S.metric P.e P.he).symm hU
  -- the null partner adapted to the surface
  obtain ⟨l₁, -, hl₁, hkl₁, -, -, -⟩ := (S.metric P.e P.he).exists_null_frame_at hU hk hk0
    (show Module.finrank ℝ E = 2 + 1 + 1 from Fact.out)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → ℝ, a = fun j => (S.metric P.e P.he).g (P.φ y) l₁ (ev j) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (∑ j, a j ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : E, l₀ = l₁ - ∑ j, a j • ev j - c • k := ⟨_, rfl⟩
  have hl₀z : ∀ z, (S.metric P.e P.he).g (P.φ y) l₀ z = (S.metric P.e P.he).g (P.φ y) l₁ z -
      ∑ j, a j * (S.metric P.e P.he).g (P.φ y) (ev j) z - c * (S.metric P.e P.he).g (P.φ y) k z := by
    intro z
    simp only [hl₀, map_sub, map_sum, map_smul, _root_.sub_apply, FunLike.coe_sum,
      Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hl₀e : ∀ i, (S.metric P.e P.he).g (P.φ y) l₀ (ev i) = 0 := fun i => by
    rw [hl₀z, hke, mul_zero, sub_zero]
    simp only [hevON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha]
    ring
  have hkl₀ : (S.metric P.e P.he).g (P.φ y) k l₀ = -1 := by
    simp only [hl₀, map_sub, map_sum, map_smul, smul_eq_mul, hke, hk, hkl₁, mul_zero,
      Finset.sum_const_zero, sub_zero]
  have hl₀l₀ : (S.metric P.e P.he).g (P.φ y) l₀ l₀ = 0 := by
    rw [hl₀z, hkl₀]
    have h1 : ∀ j, (S.metric P.e P.he).g (P.φ y) (ev j) l₀ = 0 := fun j => by
      rw [hsym]; exact hl₀e j
    simp only [h1, mul_zero, Finset.sum_const_zero, sub_zero]
    have h2 : (S.metric P.e P.he).g (P.φ y) l₁ l₀ = -(∑ j, a j ^ 2) + c := by
      simp only [hl₀, map_sub, map_sum, map_smul, smul_eq_mul, hl₁, hsym l₁ k, hkl₁]
      simp only [ha, sq]
      ring
    rw [h2, hc]
    ring
  -- the null geodesic and the adapted frame
  obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec (P.e.symm (P.φ y))
    (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)
  have hγ := S.geodAt_isGeodesic (P.e.symm (P.φ y))
    (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)
  set γ := S.geodAt (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y)))
    (P.e.symm (P.φ y)) k)
  set I := S.geodDom (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y)))
    (P.e.symm (P.φ y)) k)
  have hnull0 : S.gA γ (vel γ) (vel γ) 0 = 0 := by simp only [gA, hp, hv]; rw [hgT]; exact hk
  obtain ⟨l, f, hF, -, hf0⟩ := S.exists_nullFrameAlong_of (d := 2) hγ h0
    (l₀ := trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) l₀)
    (f₀ := fun j => trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) (ev j)) hnull0
    (by rw [hp, hgT]; exact hl₀l₀) (by rw [hp, hv, hgT]; exact hkl₀)
    (fun i => by rw [hp, hv, hgT]; exact hke i) (fun i => by rw [hp, hgT]; exact hl₀e i)
    (fun i j => by rw [hp, hgT]; exact hevON i j)
  -- the Jacobi fields
  obtain ⟨Wj, hWj⟩ : ∃ Wj : Fin 2 → E,
      Wj = fun j => -∑ m, S.secondFFv (he := P.he) P.φ y k (u j) (u m) • ev m := ⟨_, rfl⟩
  choose J hJ using fun j => S.exists_jacobiAlong hγ h0
    (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) (ev j))
    (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) (Wj j))
  have hrep0 : ∀ (V : ℝ → E) (w : E),
      V 0 = trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) w → rep P.e γ V 0 = w := by
    intro V w hV
    simp only [rep, hp, hV]; exact hTinv w
  refine ⟨l, f, u, J, ⟨P.isOpen_V, P.smooth, hy, hγ, h0, by rw [hp]; exact hx,
    by rw [hp]; exact hex, hrep0 _ _ hv, hF, fun j => ?_, horth, fun j => (hJ j).1,
    fun j => ?_, fun i j => ?_, fun j => ?_, hkn, hk, P.spacelike y hy⟩⟩
  · rw [hrep0 _ _ (hf0 j), hDu]
  · rw [hrep0 _ _ (hJ j).2.1, hDu]
  · simp only [gA, hp, hf0, (hJ j).2.2]
    rw [hgT, hWj]
    simp only [map_neg, map_sum, map_smul, smul_eq_mul, hevON, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp only [gA, hp, hv, (hJ j).2.2]
    rw [hgT, hWj]
    simp only [map_neg, map_sum, map_smul, smul_eq_mul, hke, mul_zero, Finset.sum_const_zero,
      neg_zero]

theorem SurfaceJacobiData.matA_zero {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {φ : F2 → E} {V : Set F2} {y₀ : F2} {k₀ : E} {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
    {f : Fin 2 → ℝ → E} {u : Fin 2 → F2} {J : Fin 2 → ℝ → E}
    (hd : S.SurfaceJacobiData (he := he) φ V y₀ k₀ γ I l f u J) :
    S.jacobiMatA γ f J 0 = 1 ∧
      S.jacobiMatA' γ f J 0 = Matrix.of (fun i j => -S.secondFFv (he := he) φ y₀ k₀ (u j) (u i)) ∧
      (∀ j, S.gA γ (vel γ) (J j) 0 = 0) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · ext i j
    simp only [jacobiMatA, Matrix.one_apply]
    rw [S.gA_chart he hd.src, hd.init i, hd.jac0 j, hd.pos, hd.orth]
  · ext i j
    simp only [jacobiMatA', Matrix.of_apply]
    exact hd.jacD i j
  · rw [S.gA_chart he hd.src, hd.vel0, hd.jac0 j, hd.pos]; exact hd.normal _

/-- **A future null normal of a trapped patch reaches `I⁺(Sg)`** (completeness and the **null**
convergence condition only, SG-05): classical focusing from the negative initial expansion gives
a degeneration of the screen Jacobi tensor at some `b ≤ 2/|θ|`, and the focal exit applies at
`b + 1`.  The Ricci term is used only along the null normal geodesic, whose velocity is non-zero
future null at every parameter. -/
theorem exit_of_trapped_normal_ncc (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) {Sg : Set X} (P : S.SpacelikePatch Sg F2) (hP : P.IsTrappedPatch) {y : F2} (hy : y ∈ P.V)
    {k : E} (hk : (S.metric P.e P.he).g (P.φ y) k k = 0)
    (hkn : ∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0) :
    ∃ t, 0 ≤ t ∧ S.geodAt (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) t ∈ S.IFut Sg := by
  classical
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkf
  obtain ⟨l, f, u, J, hd⟩ := exists_surfaceJacobiData P hy hk hk0 hkn
  set x := P.e.symm (P.φ y)
  have hx : x ∈ P.e.source := P.mem_source hy
  have hex : P.e x = P.φ y := P.e_symm hy
  set v := trD P.e (chartAt E x) x k
  have hvv : (S.met x).g (chartAt E x x) v v = 0 := by
    have := S.g_trD P.he (chart_mem_atlas E x) hx (mem_chart_source E x) k k
    rw [hex] at this; exact this.symm.trans hk
  have hv0 : v ≠ 0 := fun h0 => hk0 (by
    have := trD_inv P.he (chart_mem_atlas E x) hx (mem_chart_source E x) k
    rw [← this]; simp [v, h0])
  have hvf : S.IsFutureVec x v := by
    rw [S.isFutureVec_iff_chart hvv.le hv0 P.he hx, hex]
    have := trD_inv P.he (chart_mem_atlas E x) hx (mem_chart_source E x) k
    rw [this]; exact hkf
  have hC : S.CCone x v := ⟨hv0, hvv.le, hvf⟩
  obtain ⟨hD, hCall⟩ := geodDom_eq_univ hcomp hC
  -- the velocity is null at every parameter (geodesic: `g(γ',γ')` is constant)
  have hnullAll : ∀ t, (S.met (S.geodAt x v t)).g (chartAt E (S.geodAt x v t) (S.geodAt x v t))
      (vel (S.geodAt x v) t) (vel (S.geodAt x v) t) = 0 := by
    obtain ⟨-, hp, hv, hmax, -⟩ := S.geodAt_spec x v
    have hγ : S.IsSpacetimeGeodesic (S.geodAt x v) univ := hD ▸ hmax.1
    intro t
    have h0 : S.gA (S.geodAt x v) (vel (S.geodAt x v)) (vel (S.geodAt x v)) 0 = 0 := by
      simp only [gA, hp, hv]; exact hvv
    exact (hγ.gA_vel_const S (mem_univ t) (mem_univ 0)).trans h0
  set γ := S.geodAt x v
  obtain ⟨hA0, hP0, hp0⟩ := hd.matA_zero
  set κ : ℝ := (∑ i, S.secondFFv (he := P.he) P.φ y k (u i) (u i)) / 2
  have hκ : 0 < κ := by
    have := hP y hy k hk hkn hkf u hd.orth
    simp only [κ]; linarith
  have hU : P.φ y ∈ (S.metric P.e P.he).U := P.mem_U_metric hy
  have hsymII : ∀ i j, S.secondFFv (he := P.he) P.φ y k (u i) (u j) =
      S.secondFFv (he := P.he) P.φ y k (u j) (u i) := fun i j =>
    secondFFv_symm P.isOpen_V P.smooth hy hU k _ _
  have hW : wronskian (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0) = 0 := by
    rw [hA0, hP0]
    ext i j
    simp [wronskian, Matrix.sub_apply, hsymII]
  have hθ : theta (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0) = -(2 * κ) := by
    rw [hA0, hP0, theta, expTensor, inv_one, Matrix.mul_one, Matrix.trace]
    simp only [Matrix.diag, Matrix.of_apply, κ, Finset.sum_neg_distrib]
    ring
  rw [hD] at hd
  obtain ⟨b, hb, hdet⟩ := S.focusing_null_along hd.frame hdim (by norm_num) hd.jac
    (t₀ := 0) (t₁ := 1 / κ) (κ := κ) (a := fun _ => 0) (subset_univ _) hp0 hd.jacDk
    (by rw [hA0]; simp) hW hθ continuousOn_const (fun _ _ => le_rfl)
    (fun t _ => by simp only [mul_zero, neg_zero]; exact hncc _ _ (hCall t) (hnullAll t))
    (by simp [hκ]) (by simp only [intervalIntegral.integral_zero, sub_zero]; field_simp; rfl)
  have hfut0 : S.IsFutureVec (γ 0) (vel γ 0) := by
    show S.IsFutureVec (S.geodAt x v 0) (vel (S.geodAt x v) 0)
    rw [(S.geodAt_spec x v).2.1, (S.geodAt_spec x v).2.2.1]; exact hvf
  obtain ⟨y', hy', hchr⟩ := exit_of_screen_degenerate hd hb.1 (show b < b + 1 by linarith)
    (subset_univ _) hdet hfut0
  exact ⟨b + 1, by linarith [hb.1], _, P.mem_Sg hy', hchr⟩

/-- **A future null normal of a trapped patch reaches `I⁺(Sg)`** (completeness, Ricci convergence;
SG-04 form, type unchanged): corollary of `exit_of_trapped_normal_ncc`. -/
theorem exit_of_trapped_normal (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence)
    {Sg : Set X} (P : S.SpacelikePatch Sg F2) (hP : P.IsTrappedPatch) {y : F2} (hy : y ∈ P.V)
    {k : E} (hk : (S.metric P.e P.he).g (P.φ y) k k = 0)
    (hkn : ∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0) :
    ∃ t, 0 ≤ t ∧ S.geodAt (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) t ∈ S.IFut Sg :=
  exit_of_trapped_normal_ncc hcomp hric.nullRicciConvergence P hP hy hk hkn hkf

/-- Unit chart-future null vectors over a closed parameter ball of a patch: the compact
direction set of the null geodesics leaving that piece of the surface. -/
def SpacelikePatch.unitNullBundle {Sg : Set X} (P : S.SpacelikePatch Sg F2) (y₀ : F2) (r : ℝ) :
    Set (F2 × E) :=
  {n | n.1 ∈ Metric.closedBall y₀ r ∧ ‖n.2‖ = 1 ∧ (S.metric P.e P.he).g (P.φ n.1) n.2 n.2 = 0 ∧
    (S.metric P.e P.he).g (P.φ n.1) (S.timeField P.e P.he (P.φ n.1)) n.2 ≤ 0}

theorem SpacelikePatch.isCompact_unitNullBundle {Sg : Set X} (P : S.SpacelikePatch Sg F2)
    {y₀ : F2} {r : ℝ} (hr : Metric.closedBall y₀ r ⊆ P.V) :
    IsCompact (P.unitNullBundle y₀ r) := by
  set K := Metric.closedBall y₀ r ×ˢ Metric.sphere (0 : E) 1
  have hK : IsCompact K := (isCompact_closedBall y₀ r).prod (isCompact_sphere 0 1)
  have hφ : ContinuousOn (fun n : F2 × E => P.φ n.1) K :=
    P.smooth.continuousOn.comp continuousOn_fst fun n hn => hr hn.1
  have hg : ContinuousOn (fun n : F2 × E => (S.metric P.e P.he).g (P.φ n.1)) K :=
    (S.metric P.e P.he).smooth.continuousOn.comp hφ fun n hn => P.mem_U_metric (hr hn.1)
  have hT : ContinuousOn (fun n : F2 × E => S.timeField P.e P.he (P.φ n.1)) K :=
    (S.timeField_cont P.e P.he).comp hφ fun n hn => P.mem_target _ (hr hn.1)
  have hf : ContinuousOn (fun n : F2 × E => ((S.metric P.e P.he).g (P.φ n.1) n.2 n.2,
      (S.metric P.e P.he).g (P.φ n.1) (S.timeField P.e P.he (P.φ n.1)) n.2)) K :=
    ((hg.clm_apply continuousOn_snd).clm_apply continuousOn_snd).prodMk
      ((hg.clm_apply hT).clm_apply continuousOn_snd)
  have hcl := hf.preimage_isClosed_of_isClosed hK.isClosed
    ((isClosed_singleton (x := (0 : ℝ))).prod (isClosed_Iic (a := (0 : ℝ))))
  convert hK.of_isClosed_subset hcl inter_subset_left using 1
  ext n
  simp only [SpacelikePatch.unitNullBundle, K, mem_inter_iff, mem_prod, mem_preimage,
    mem_singleton_iff, mem_Iic, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  tauto

theorem SpacelikePatch.bundle_facts {Sg : Set X} (P : S.SpacelikePatch Sg F2) {y₀ : F2} {r : ℝ}
    (hr : Metric.closedBall y₀ r ⊆ P.V) {n : F2 × E} (hn : n ∈ P.unitNullBundle y₀ r) :
    n.1 ∈ P.V ∧ (S.metric P.e P.he).g (P.φ n.1) n.2 n.2 = 0 ∧
      (S.metric P.e P.he).g (P.φ n.1) (S.timeField P.e P.he (P.φ n.1)) n.2 < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have hy := hr h1
  have hk0 : n.2 ≠ 0 := ne_zero_of_norm_ne_zero (by rw [h2]; exact one_ne_zero)
  refine ⟨hy, h3, lt_of_le_of_ne h4 ?_⟩
  exact ((S.metric P.e P.he).lorentz _ (P.mem_U_metric hy)).T_ne_of_causal
    (timeField_neg (P.mem_target _ hy)) h3.le hk0

/-- A chart-future null vector at a patch point is a future null vector of the spacetime. -/
theorem SpacelikePatch.cCone_trD {Sg : Set X} (P : S.SpacelikePatch Sg F2) {y : F2} (hy : y ∈ P.V)
    {k : E} (hk : (S.metric P.e P.he).g (P.φ y) k k = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0) :
    S.CCone (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkf
  have hx : P.e.symm (P.φ y) ∈ P.e.source := P.mem_source hy
  have hex : P.e (P.e.symm (P.φ y)) = P.φ y := P.e_symm hy
  have hkv := trD_inv P.he (chart_mem_atlas E _) hx (mem_chart_source E _) k
  have hvv := S.g_trD P.he (chart_mem_atlas E _) hx (mem_chart_source E _) k k
  rw [hex] at hvv
  have hvv' := hvv.symm.trans hk
  have hv0 : trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k ≠ 0 := fun h0 =>
    hk0 (by rw [← hkv, h0, map_zero])
  refine ⟨hv0, hvv'.le, ?_⟩
  rw [S.isFutureVec_iff_chart hvv'.le hv0 P.he hx, hex, hkv]; exact hkf

/-- **The future horismos of a closed trapped surface is compact once every future null normal
geodesic of every trapped patch enters `I⁺(Sg)`** (causal completeness, strong causality and the
normal exits; curvature-free, SG-06 split of the SG-05 proof).  The exits are supplied by
`exit_of_trapped_normal_ncc` (SG-05, NCC) or by the half-line version (SG-06); non-normal null
directions exit immediately (`exit_of_nonnormal`) inside the proof. -/
theorem isCompact_EFut_trapped_of_exit (hcomp : S.IsCausallyComplete)
    (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg)
    (hexit : ∀ (P : S.SpacelikePatch Sg F2), P.IsTrappedPatch → ∀ {y : F2}, y ∈ P.V →
      ∀ {k : E}, (S.metric P.e P.he).g (P.φ y) k k = 0 →
      (∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
      (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0 →
      ∃ t, 0 ≤ t ∧ S.geodAt (P.e.symm (P.φ y))
        (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) t ∈ S.IFut Sg) :
    IsCompact (S.EFut Sg) := by
  classical
  -- a trapped patch and a closed parameter ball at every point
  have hloc : ∀ x : Sg, ∃ P : S.SpacelikePatch Sg F2, P.IsTrappedPatch ∧ ∃ r : ℝ, 0 < r ∧
      (x : X) ∈ P.U ∧ Metric.closedBall (P.ψ (P.e x)) r ⊆ P.V := by
    intro x
    obtain ⟨P, hxU, hP⟩ := hSg.2.2 x x.2
    obtain ⟨hy₀, -, -⟩ := P.param x.2 hxU
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (P.isOpen_V.mem_nhds hy₀)
    exact ⟨P, hP, r, hr, hxU, hsub⟩
  choose Pf hPf rf hrf hxUf hsubf using hloc
  have hO : ∀ x : Sg, ∃ O ∈ 𝓝 (x : X), O ⊆ (Pf x).U ∩ (Pf x).e.source ∧ ∀ z ∈ Sg ∩ O,
      (Pf x).ψ ((Pf x).e z) ∈ Metric.ball ((Pf x).ψ ((Pf x).e x)) (rf x) := fun x =>
    (Pf x).exists_nhds_param x.2 (hxUf x) (hrf x)
  choose O hOn hOsub hOball using hO
  obtain ⟨t, hcovt⟩ := hSg.2.1.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩) fun x hx => hOn ⟨x, hx⟩
  -- the finitely many families of null geodesics
  set N : t → Set (F2 × E) := fun i =>
    (Pf i.1).unitNullBundle ((Pf i.1).ψ ((Pf i.1).e i.1)) (rf i.1)
  set Φ : t → F2 × E → ℝ → X := fun i n s =>
    S.geodAt ((Pf i.1).e.symm ((Pf i.1).φ n.1))
      (trD (Pf i.1).e (chartAt E ((Pf i.1).e.symm ((Pf i.1).φ n.1)))
        ((Pf i.1).e.symm ((Pf i.1).φ n.1)) n.2) s
  have hfacts : ∀ i, ∀ n ∈ N i, n.1 ∈ (Pf i.1).V ∧
      (S.metric (Pf i.1).e (Pf i.1).he).g ((Pf i.1).φ n.1) n.2 n.2 = 0 ∧
      (S.metric (Pf i.1).e (Pf i.1).he).g ((Pf i.1).φ n.1)
        (S.timeField (Pf i.1).e (Pf i.1).he ((Pf i.1).φ n.1)) n.2 < 0 := fun i n hn =>
    (Pf i.1).bundle_facts (hsubf i.1) hn
  have hC : ∀ i, ∀ n ∈ N i, S.geodDom ((Pf i.1).e.symm ((Pf i.1).φ n.1))
      (trD (Pf i.1).e (chartAt E ((Pf i.1).e.symm ((Pf i.1).φ n.1)))
        ((Pf i.1).e.symm ((Pf i.1).φ n.1)) n.2) = univ ∧ ∀ s, S.CCone (Φ i n s) (vel (Φ i n) s) :=
    fun i n hn => by
      obtain ⟨hy, hk, hkf⟩ := hfacts i n hn
      exact geodDom_eq_univ hcomp ((Pf i.1).cCone_trD hy hk hkf)
  refine isCompact_EFut_of_exits (S := S) hSg.2.1 (N := N)
    (fun i => (Pf i.1).isCompact_unitNullBundle (hsubf i.1)) Φ ?_ ?_ ?_ ?_ ?_
  · -- continuity of the families
    intro i n hn s _
    set P := Pf i.1
    have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun n : F2 × E => (P.φ n.1, n.2)) (P.V ×ˢ univ) :=
      (P.smooth.comp contDiffOn_fst fun n hn => hn.1).prodMk contDiffOn_snd
    have hdom : s ∈ S.geodDom (dataPP P.e (fun n : F2 × E => (P.φ n.1, n.2)) n)
        (dataVP P.e (fun n : F2 × E => (P.φ n.1, n.2)) n) := by
      show s ∈ S.geodDom (P.e.symm (P.φ n.1))
        (trD P.e (chartAt E (P.e.symm (P.φ n.1))) (P.e.symm (P.φ n.1)) n.2)
      rw [(hC i n hn).1]; exact mem_univ s
    exact (S.continuousAt_geodFamily P.he (P.isOpen_V.prod isOpen_univ)
      (show n ∈ P.V ×ˢ univ from ⟨(hfacts i n hn).1, mem_univ _⟩) hz (fun n hn => P.mem_target _ hn.1) hdom).2
  · -- monotonicity along the null geodesics
    intro i n hn s s' _ hss'
    rcases eq_or_lt_of_le hss' with rfl | hlt
    · exact Caus.refl _
    · have hg := S.geodAt_isGeodesic ((Pf i.1).e.symm ((Pf i.1).φ n.1))
        (trD (Pf i.1).e (chartAt E ((Pf i.1).e.symm ((Pf i.1).φ n.1)))
          ((Pf i.1).e.symm ((Pf i.1).φ n.1)) n.2)
      rw [(hC i n hn).1] at hg
      exact Or.inr ⟨_, s, s', hg.isCausalCurve S hlt (subset_univ _) fun u _ => (hC i n hn).2 u,
        rfl, rfl⟩
  · -- the families start on the surface
    intro i n hn
    show S.geodAt _ _ 0 ∈ Sg
    rw [(S.geodAt_spec _ _).2.1]
    exact (Pf i.1).mem_Sg (hfacts i n hn).1
  · -- every null geodesic of the families reaches `I⁺(Sg)`
    intro i n hn
    obtain ⟨hy, hk, hkf⟩ := hfacts i n hn
    by_cases hnorm : ∀ w, (S.metric (Pf i.1).e (Pf i.1).he).g ((Pf i.1).φ n.1) n.2
        (fderiv ℝ (Pf i.1).φ n.1 w) = 0
    · exact hexit (Pf i.1) (hPf i.1) hy hk hnorm hkf
    · push Not at hnorm
      obtain ⟨w, hw⟩ := hnorm
      obtain ⟨s, ⟨y', hy', hchr⟩, hs⟩ :=
        ((exit_of_nonnormal (Pf i.1) hy hk hkf hw).and self_mem_nhdsWithin).exists
      exact ⟨s, le_of_lt hs, _, (Pf i.1).mem_Sg hy', hchr⟩
  · -- every point of `E⁺(Sg) \ Sg` lies on one of the families
    intro q hq
    by_cases hqS : q ∈ Sg
    · exact Or.inl hqS
    right
    obtain ⟨⟨x, hx, hxq⟩, hqI⟩ := hq
    rcases hxq with h | ⟨c, a, b, hc, hca, hcb⟩
    · exact absurd (h ▸ hx) hqS
    have hne : c a ≠ c b := by rw [hca, hcb]; exact fun h => hqS (h ▸ hx)
    have hnc : ¬ S.Chron (c a) (c b) := by rw [hca, hcb]; exact fun h => hqI ⟨x, hx, h⟩
    obtain ⟨v, T, hT, hTd, hGT, hvC, hvn⟩ := exists_null_geodesic_of_not_chron hsc hc hne hnc
    rw [hca] at hGT hvC hvn hTd
    rw [hcb] at hGT
    obtain ⟨i, hi, hxO⟩ := mem_iUnion₂.1 (hcovt hx)
    set P := Pf i
    have hxU : x ∈ P.U := (hOsub i hxO).1
    obtain ⟨hy, hxeq, hφeq⟩ := P.param hx hxU
    have hyb := hOball i x ⟨hx, hxO⟩
    have hxsrc : x ∈ P.e.source := (hOsub i hxO).2
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = trD (chartAt E x) P.e x v := ⟨_, rfl⟩
    have hg := S.g_trD (chart_mem_atlas E x) P.he (mem_chart_source E x) hxsrc v v
    have hk₁n : (S.metric P.e P.he).g (P.φ (P.ψ (P.e x))) k₁ k₁ = 0 := by
      rw [hφeq, hk₁, ← hg]; exact hvn
    have hk₁f : (S.metric P.e P.he).g (P.φ (P.ψ (P.e x)))
        (S.timeField P.e P.he (P.φ (P.ψ (P.e x)))) k₁ < 0 := by
      rw [hφeq, hk₁]
      exact (S.isFutureVec_iff_chart hvC.2.1 hvC.1 P.he hxsrc).1 hvC.2.2
    have hkv : trD P.e (chartAt E x) x k₁ = v := by
      rw [hk₁]; exact trD_inv (chart_mem_atlas E x) P.he (mem_chart_source E x) hxsrc v
    have hk₁0 : k₁ ≠ 0 := fun h0 => hvC.1 (by rw [← hkv, h0, map_zero])
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = ‖k₁‖ := ⟨_, rfl⟩
    have hc'0 : 0 < c' := by rw [hc']; exact norm_pos_iff.2 hk₁0
    obtain ⟨k, hk⟩ : ∃ k : E, k = c'⁻¹ • k₁ := ⟨_, rfl⟩
    have hkk : k₁ = c' • k := by rw [hk, smul_smul, mul_inv_cancel₀ hc'0.ne', one_smul]
    have hn : (P.ψ (P.e x), k) ∈ N ⟨i, hi⟩ := by
      refine ⟨Metric.ball_subset_closedBall hyb, ?_, ?_, ?_⟩
      · show ‖k‖ = 1
        rw [hk, norm_smul, norm_inv, Real.norm_of_nonneg hc'0.le, hc']
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hk₁0)
      · show (S.metric P.e P.he).g (P.φ (P.ψ (P.e x))) k k = 0
        simp only [hk, map_smul, _root_.smul_apply, smul_eq_mul, hk₁n, mul_zero]
      · show (S.metric P.e P.he).g (P.φ (P.ψ (P.e x)))
          (S.timeField P.e P.he (P.φ (P.ψ (P.e x)))) k ≤ 0
        simp only [hk, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc'0.le) hk₁f.le
    refine ⟨⟨i, hi⟩, _, hn, c' * T, by positivity, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, w = trD P.e (chartAt E x) x k := ⟨_, rfl⟩
    have hvw : v = c' • w := by rw [← hkv, hkk, map_smul, hw]
    have hmem : T ∈ S.geodDom x (c' • w) := hvw ▸ hTd
    show S.geodAt (P.e.symm (P.φ (P.ψ (P.e x))))
      (trD P.e (chartAt E (P.e.symm (P.φ (P.ψ (P.e x))))) (P.e.symm (P.φ (P.ψ (P.e x)))) k)
        (c' * T) = q
    rw [hxeq, ← hw, ← hGT, hvw, (S.geodAt_smul x w hc'0.ne').2 hmem]

/-- **The future horismos of a closed trapped surface is compact** (causal completeness, null
convergence condition, strong causality; SG-05 NCC version, type unchanged):
`isCompact_EFut_trapped_of_exit` with `exit_of_trapped_normal_ncc`. -/
theorem isCompact_EFut_trapped_ncc (hcomp : S.IsCausallyComplete) (hncc : S.NullRicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    IsCompact (S.EFut Sg) :=
  isCompact_EFut_trapped_of_exit hcomp hsc hSg fun P hP _ hy _ hk hkn hkf =>
    exit_of_trapped_normal_ncc hcomp hncc P hP hy hk hkn hkf

/-- **The future horismos of a closed trapped surface is compact** (SG-04 form, type unchanged):
corollary of `isCompact_EFut_trapped_ncc`. -/
theorem isCompact_EFut_trapped (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    IsCompact (S.EFut Sg) :=
  isCompact_EFut_trapped_ncc hcomp hric.nullRicciConvergence hsc hSg

/-- **A closed trapped surface yields the future trapped set `Sg \ I⁺(Sg)`** (HP 1970 (3.23)(i);
causal completeness, null convergence condition, strong causality; no achronality of `Sg`
assumed; SG-05 NCC version). -/
theorem isFutureTrapped_trappedSurface_ncc (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsClosedTrappedSurface Sg) : S.IsFutureTrapped (Sg \ S.IFut Sg) :=
  isFutureTrapped_inner hSg.2.1
    (isLocallyAchronal_of_patches hsc fun x hx => (hSg.2.2 x hx).imp fun _ h => h.1) hSg.1
    (isCompact_EFut_trapped_ncc hcomp hncc hsc hSg)

/-- **A closed trapped surface yields the future trapped set `Sg \ I⁺(Sg)`** (SG-04 form, type
unchanged). -/
theorem isFutureTrapped_trappedSurface (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    S.IsFutureTrapped (Sg \ S.IFut Sg) :=
  isFutureTrapped_trappedSurface_ncc hcomp hric.nullRicciConvergence hsc hSg

variable (S) in
/-- **Closed past trapped surface**: a closed trapped surface of the time-reversed spacetime
(every past null normal has negative expansion toward the past). -/
def IsClosedPastTrappedSurface (Sg : Set X) : Prop := S.rev.IsClosedTrappedSurface Sg

/-- **A closed past trapped surface yields the past trapped set `Sg \ I⁻(Sg)`** (NCC version,
SG-05; the time reversal of NCC is `NullRicciConvergence.rev`). -/
theorem isPastTrapped_trappedSurface_ncc (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsClosedPastTrappedSurface Sg) : S.IsPastTrapped (Sg \ S.IPast Sg) := by
  have h := isFutureTrapped_trappedSurface_ncc (S := S.rev) hcomp.rev hncc.rev
    (fun x => (hsc x).rev) hSg
  rw [rev_IFut] at h
  exact isPastTrapped_iff_rev.2 h

/-- **A closed past trapped surface yields the past trapped set `Sg \ I⁻(Sg)`** (SG-04 form,
type unchanged). -/
theorem isPastTrapped_trappedSurface (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg) :
    S.IsPastTrapped (Sg \ S.IPast Sg) :=
  isPastTrapped_trappedSurface_ncc hcomp hric.nullRicciConvergence hsc hSg

end LorentzSpacetime

end SingularityLab.Geometry
