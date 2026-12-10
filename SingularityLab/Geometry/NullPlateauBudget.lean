import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.Geometry.TrappedSurface
import SingularityLab.MatrixODE.PlateauBudget

/-!
# SG-08 B: finite-window focusing on the actual null screen and the surface normal budget

On the SG-04…SG-07 smooth four-dimensional time-oriented Lorentzian space-time (`Ric ≥ 0` is the
focusing sign; screen tidal trace `= Ric(γ',γ')`; surface initial expansion `θ₀ = −Σ_i II_k(u_i,u_i)`):

* `exists_det_zero_null_budget_along`: along an actual null geodesic with a parallel null frame,
  screen Jacobi fields orthogonal to `γ'` at `t₀`, invertible screen tensor and zero Wronskian at
  `t₀`, **one window** `[t₀,t₀+2R] ⊆ I` with `J₂(Ric(γ',γ'),t₀,R) < −θ(t₀)` gives a degeneration at
  some `t₀ < b ≤ t₀ + 2R` (`MatrixODE.exists_det_zero_of_indexCost` with `K = tidalA`, trace bridge
  `tidalA_trace_null`).  Only the window has to lie in the geodesic domain.
* `SurfaceJacobiData.exists_det_zero_budget`: the surface version from `A(0) = I`, `P(0) = −II`
  (`SurfaceJacobiData.matA_zero`), `θ₀ = −Σ II(u_i,u_i)`; `0 < b ≤ 2R`.
* `SpacelikePatch.HasNullFiniteBudget` (the explicit normal budget of a patch): for every
  `y ∈ P.V`, every chart null normal `k` with `g(τ,k) < 0` for the actual time field `τ`, every
  induced-orthonormal `u` (the `IsTrappedPatch` relation), **if** the actual normal geodesic
  `G = geodAt x v` (`x = P.e.symm (P.φ y)`, `v = trD P.e (chartAt E x) x k`) is a space-time
  geodesic on all of `ℝ`, then some `R > 0` has `2 E(0,R) − Q⁺_{Ric(G',G')}(0,R) < Σ_i II_k(u_i,u_i)`.
  It contains only the actual curvature integral and the actual second fundamental form.
* `TrappedSurfaceFiniteBudget Sg`: every trapped patch of `Sg` has the normal budget.
* `exit_of_trapped_normal_budget`: completeness and the normal budget of a patch send every future
  null normal geodesic into `I⁺(Sg)` (degeneration at `b ≤ 2R`, then `exit_of_screen_degenerate`
  at `b + 1`).  `R` may depend on the normal; no uniform bound is assumed.
* Comparison (`SpacelikePatch.hasNullFiniteBudget_of_halfavg`,
  `trappedSurfaceFiniteBudget_of_halfavg`): the SG-06 null half-line condition and the trapped
  sign `Σ II > 0` imply the normal budget.  Not used by the budget exit or the SG-08 roots.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Null normal finite budget of a spacelike patch** (SG-08 contract §2).  For every parameter
`y`, every chart null normal `k` that is future for the actual time field, every induced
orthonormal pair `u`, and the actual normal geodesic `G = geodAt x v` through `x = P.e.symm (P.φ y)`
with velocity `v = trD P.e (chartAt E x) x k`: **if** `G` is a space-time geodesic on all of `ℝ`,
some window `R > 0` has `2 E(0,R) − Q⁺_{Ric(G',G')}(0,R) < Σ_i II_k(u_i,u_i)`. -/
def SpacelikePatch.HasNullFiniteBudget {Sg : Set X} (P : S.SpacelikePatch Sg F2) : Prop :=
  ∀ y ∈ P.V, ∀ k : E, (S.metric P.e P.he).g (P.φ y) k k = 0 →
    (∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
    (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0 →
    ∀ u : Fin 2 → F2, (∀ i j, (S.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) →
    S.IsSpacetimeGeodesic (S.geodAt (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)) univ →
    ∃ R : ℝ, 0 < R ∧
      2 * plateauEnergy 0 R - halfQ (S.ricA (S.geodAt (P.e.symm (P.φ y))
        (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k))) 0 R <
        ∑ i, S.secondFFv (he := P.he) P.φ y k (u i) (u i)

/-- **Finite budget of a surface**: every trapped patch of `Sg` has the null normal budget. -/
def TrappedSurfaceFiniteBudget (Sg : Set X) : Prop :=
  ∀ P : S.SpacelikePatch Sg F2, P.IsTrappedPatch → P.HasNullFiniteBudget

variable {S}

/-! ### Finite-window focusing on the actual null screen -/

/-- **SG-08 B: finite-window focusing of the screen Jacobi tensor along a null geodesic.**  The
closed window `[t₀,t₀+2R]` lies in the domain `I`; screen fields orthogonal to `γ'` at `t₀`,
invertible screen tensor, zero Wronskian, and `J₂(Ric(γ',γ'),t₀,R) < −θ(t₀)`: some
`t₀ < b ≤ t₀ + 2R` has `det A(b) = 0`.  No sign of `θ(t₀)`, no half-line condition. -/
theorem exists_det_zero_null_budget_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {t₀ R : ℝ} (hR : 0 < R) (hsub : Icc t₀ (t₀ + 2 * R) ⊆ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hdet : (S.jacobiMatA γ e J t₀).det ≠ 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0)
    (hJc : indexCost 2 (S.ricA γ) t₀ R <
      -theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀)) :
    ∃ b, t₀ < b ∧ b ≤ t₀ + 2 * R ∧ (S.jacobiMatA γ e J b).det = 0 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have ht₀ : t₀ ∈ I := hsub ⟨le_rfl, by linarith⟩
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hcov0 : S.covDA γ (fun _ => (0 : E)) = fun _ => 0 := funext fun _ => S.covDA_zero
  have hKc : ∀ t ∈ Icc t₀ (t₀ + 2 * R), ContinuousAt (S.tidalA γ e) t := fun t ht =>
    (S.index_frame_null_local hF.geod hF (V := fun _ => 0) (hsub ht) (by simp [gA])
      (by simp [gA, hcov0]) (by rw [rep_zero_fun]; exact differentiableAt_const _)
      (by rw [hcov0, rep_zero_fun]; exact continuousAt_const)).1
  have htr : indexCost 2 (fun t => (S.tidalA γ e t).trace) t₀ R = indexCost 2 (S.ricA γ) t₀ R :=
    indexCost_congr hR.le fun t ht => S.tidalA_trace_null hF hdim (hsub ht)
  exact exists_det_zero_of_indexCost hF.geod.1 hF.geod.2.1 hR hsub hA hP hK hKc hdet hW
    (by rw [htr]; exact hJc)

/-- **Surface version**: for surface screen Jacobi data (`A(0) = I`, `P(0) = −II`) with the window
`[0,2R]` in the domain and `J₂(Ric(γ',γ'),0,R) < Σ_i II_k(u_i,u_i) = −θ₀`, the screen tensor
degenerates at some `0 < b ≤ 2R`. -/
theorem SurfaceJacobiData.exists_det_zero_budget {e : OpenPartialHomeomorph X E}
    {he : e ∈ atlas E X} {φ : F2 → E} {V : Set F2} {y₀ : F2} {k₀ : E} {γ : ℝ → X} {I : Set ℝ}
    {l : ℝ → E} {f : Fin 2 → ℝ → E} {u : Fin 2 → F2} {J : Fin 2 → ℝ → E}
    (hd : S.SurfaceJacobiData (he := he) φ V y₀ k₀ γ I l f u J) {R : ℝ} (hR : 0 < R)
    (hsub : Icc 0 (2 * R) ⊆ I)
    (hbud : indexCost 2 (S.ricA γ) 0 R < ∑ i, S.secondFFv (he := he) φ y₀ k₀ (u i) (u i)) :
    ∃ b, 0 < b ∧ b ≤ 2 * R ∧ (S.jacobiMatA γ f J b).det = 0 := by
  obtain ⟨hA0, hP0, hp0⟩ := hd.matA_zero
  have hU : φ y₀ ∈ (S.metric e he).U := by
    rw [S.domain, ← hd.pos]; exact e.map_source hd.src
  have hsymII : ∀ i j, S.secondFFv (he := he) φ y₀ k₀ (u i) (u j) =
      S.secondFFv (he := he) φ y₀ k₀ (u j) (u i) := fun i j =>
    secondFFv_symm hd.isOpen_V hd.smooth hd.mem hU k₀ _ _
  have hW : wronskian (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0) = 0 := by
    rw [hA0, hP0]
    ext i j
    simp [wronskian, Matrix.sub_apply, hsymII]
  have hθ : theta (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0) =
      -∑ i, S.secondFFv (he := he) φ y₀ k₀ (u i) (u i) := by
    rw [hA0, hP0, theta, expTensor, inv_one, Matrix.mul_one, Matrix.trace]
    simp only [Matrix.diag, Matrix.of_apply, Finset.sum_neg_distrib]
  have h := S.exists_det_zero_null_budget_along hd.frame hd.jac (t₀ := 0) hR
    (by rw [zero_add]; exact hsub) hp0 hd.jacDk (by rw [hA0]; simp) hW
    (by rw [hθ, neg_neg]; exact hbud)
  simpa only [zero_add] using h

/-! ### The actual normal geodesic -/

/-- A chart null normal that is future for the actual time field gives a future causal (null)
initial velocity `v = trD P.e (chartAt E x) x k` at `x = P.e.symm (P.φ y)`. -/
theorem normal_cCone {Sg : Set X} (P : S.SpacelikePatch Sg F2) {y : F2} (hy : y ∈ P.V) {k : E}
    (hk : (S.metric P.e P.he).g (P.φ y) k k = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0) :
    S.CCone (P.e.symm (P.φ y)) (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) ∧
      (S.met (P.e.symm (P.φ y))).g (chartAt E (P.e.symm (P.φ y)) (P.e.symm (P.φ y)))
        (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)
        (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) = 0 := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkf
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
  exact ⟨⟨hv0, hvv.le, hvf⟩, hvv⟩

/-- If the maximal geodesic with future null initial velocity is a geodesic on all of `ℝ`, its
velocity is future causal and null at every parameter. -/
theorem geodAt_null_of_univ {p : X} {v : E} (hC : S.CCone p v)
    (hvv : (S.met p).g (chartAt E p p) v v = 0)
    (hγ : S.IsSpacetimeGeodesic (S.geodAt p v) univ) :
    (∀ t, S.CCone (S.geodAt p v t) (vel (S.geodAt p v) t)) ∧
      ∀ t, S.gA (S.geodAt p v) (vel (S.geodAt p v)) (vel (S.geodAt p v)) t = 0 := by
  obtain ⟨-, hp, hv, -, -⟩ := S.geodAt_spec p v
  have hC0 : S.CCone (S.geodAt p v 0) (vel (S.geodAt p v) 0) := by rw [hp, hv]; exact hC
  have h0 : S.gA (S.geodAt p v) (vel (S.geodAt p v)) (vel (S.geodAt p v)) 0 = 0 := by
    simp only [gA, hp, hv]; exact hvv
  exact ⟨fun t => hγ.cCone_const S (mem_univ 0) hC0 t (mem_univ t),
    fun t => (hγ.gA_vel_const S (mem_univ t) (mem_univ 0)).trans h0⟩

/-! ### The budget exit of a future null normal -/

/-- **SG-08 B: a future null normal of a patch with the normal budget reaches `I⁺(Sg)`**
(completeness and `HasNullFiniteBudget`; no half-line condition, no NCC, and no sign of the
expansion beyond what the budget inequality itself gives).  Completeness makes the actual normal
geodesic complete, the budget supplies a window `R`, the surface screen tensor degenerates at some
`0 < b ≤ 2R`, and the focal exit applies at `b + 1`. -/
theorem exit_of_trapped_normal_budget (hcomp : S.IsCausallyComplete) {Sg : Set X}
    (P : S.SpacelikePatch Sg F2) (hbud : P.HasNullFiniteBudget) {y : F2} (hy : y ∈ P.V)
    {k : E} (hk : (S.metric P.e P.he).g (P.φ y) k k = 0)
    (hkn : ∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0) :
    ∃ t, 0 ≤ t ∧ S.geodAt (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k) t ∈ S.IFut Sg := by
  classical
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkf
  obtain ⟨l, f, u, J, hd⟩ := exists_surfaceJacobiData P hy hk hk0 hkn
  set x := P.e.symm (P.φ y)
  set v := trD P.e (chartAt E x) x k
  obtain ⟨hC, -⟩ := normal_cCone P hy hk hkf
  obtain ⟨hD, -⟩ := geodDom_eq_univ hcomp hC
  set γ := S.geodAt x v
  have hγ : S.IsSpacetimeGeodesic γ univ := hD ▸ (S.geodAt_spec x v).2.2.2.1.1
  obtain ⟨R, hR, hJ⟩ := hbud y hy k hk hkn hkf u hd.orth hγ
  rw [hD] at hd
  obtain ⟨b, hb0, -, hdet⟩ := hd.exists_det_zero_budget hR (subset_univ _)
    (by rw [indexCost_two]; exact hJ)
  have hfut0 : S.IsFutureVec (γ 0) (vel γ 0) := by
    show S.IsFutureVec (S.geodAt x v 0) (vel (S.geodAt x v) 0)
    rw [(S.geodAt_spec x v).2.1, (S.geodAt_spec x v).2.2.1]; exact hC.2.2
  obtain ⟨y', hy', hchr⟩ := exit_of_screen_degenerate hd hb0 (show b < b + 1 by linarith)
    (subset_univ _) hdet hfut0
  exact ⟨b + 1, by linarith, _, P.mem_Sg hy', hchr⟩

/-! ### Comparison with the SG-06 null half-line condition -/

/-- **Comparison** (not used by the budget exit or the SG-08 roots): the SG-06 null half-line
condition gives the normal budget of every trapped patch.  The complete normal geodesic is future
null (`geodAt_null_of_univ`), the half-line condition at `0` and the trapped sign `Σ II > 0`
(`θ₀ < 0`) feed `MatrixODE.plateauFocusingBudget_of_halfAvg`. -/
theorem SpacelikePatch.hasNullFiniteBudget_of_halfavg (hhalf : S.NullHalfLinePlateauAverage)
    {Sg : Set X} (P : S.SpacelikePatch Sg F2) (hP : P.IsTrappedPatch) : P.HasNullFiniteBudget := by
  intro y hy k hk hkn hkf u hu hγ
  obtain ⟨hC, hvv⟩ := normal_cCone P hy hk hkf
  obtain ⟨hCall, hnull⟩ := geodAt_null_of_univ hC hvv hγ
  have hpos := hP y hy k hk hkn hkf u hu
  obtain ⟨R, hR, hJ⟩ := plateauFocusingBudget_of_halfAvg (d := 2)
    (θ := -∑ i, S.secondFFv (he := P.he) P.φ y k (u i) (u i)) (by linarith)
    ((hhalf _ hγ hCall hnull).1 0)
  refine ⟨R, hR, ?_⟩
  rw [indexCost_two, neg_neg] at hJ
  exact hJ

/-- **Comparison**: the SG-06 null half-line condition gives the finite budget of every surface. -/
theorem trappedSurfaceFiniteBudget_of_halfavg (hhalf : S.NullHalfLinePlateauAverage)
    (Sg : Set X) : S.TrappedSurfaceFiniteBudget Sg := fun P hP =>
  P.hasNullFiniteBudget_of_halfavg hhalf hP

end LorentzSpacetime

end SingularityLab.Geometry
