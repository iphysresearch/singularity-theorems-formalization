import SingularityLab.Geometry.AverageHP
import SingularityLab.Geometry.NullHalfAverage

/-!
# SG-06 C: Hawking–Penrose under the timelike plateau average and the null half-line average

On the same smooth (`C^∞`) four-dimensional time-oriented Lorentzian space-time
(`LorentzSpacetime`, Hausdorff, second countable) as SG-04/SG-05:
**chronology + timelike plateau-average condition + null two-sided half-line plateau-average
condition + causal genericity + `HPTrappingCondition` (the same SG-04 trapping predicate: closed
trapped surface ∨ point with reconverging past light cone ∨ compact spacelike hypersurface)
⟹ causal geodesic incompleteness** (`hawking_penrose_halfline`), with a finite maximal affine
endpoint witness (`hawking_penrose_halfline_witness`), separate branch theorems and the
time-dual version (`HPTrappingConditionDual`).  **No pointwise NCC, TCC or full Ricci convergence**
is assumed or used.

The two uses of the null curvature condition are separated:
* full-line conjugate pairs (and hence strong causality, SG-03 (2.10)) need only the null
  **full-line** condition (`allCausalGeodesicsConjugate_of_fullavg`), which the two-sided
  half-line condition implies; the compact-hypersurface branch needs nothing more
  (`incomplete_of_compactHypersurface_fullavg`);
* the two null **exits** start from a negative expansion at a finite parameter — `0` for the
  null normals of a trapped surface (`A(0) = I`, `P(0) = −II`, `θ(0) = −tr II < 0`), a positive
  `t₁` for a reconverging light cone (`IsReconvergingDir`, negative-expansion branch; the vertex
  is not used as a Riccati start) — and use the **forward half-line** condition from that start
  (`exit_of_trapped_normal_halfavg`, `exit_of_reconverging_halfavg`).  The full-line condition does
  not suffice for this route (`MatrixODE.fullLine_not_forwardHalf`; a scalar non-implication, not a
  space-time counterexample).

The exits feed the curvature-free compactness lemmas `isCompact_EFut_trapped_of_exit`,
`isCompact_EFut_point_of_exit` (finite covers of compact direction sets, per-direction strict
`I⁺` exits; no continuity of exit times), giving the future/past trapped sets of both branches;
the past versions are genuine time reversals (`NullHalfLinePlateauAverage.rev`).

Comparison: NCC implies the null half-line condition
(`NullRicciConvergence.nullHalfLinePlateauAverage`), so the SG-05 theorem
`hawking_penrose_average` is re-derived from the new one (`hawking_penrose_average_via_halfline`),
and the SG-04 theorem as well (`hawking_penrose_classical_via_halfline`).  Strictness is proved
only at the scalar/matrix level (`MatrixODE.halfline_scalar_strictness`,
`MatrixODE.halfline_matrix_strictness`); **strictness of the full space-time curvature package and
of the full singularity hypothesis package is not proved** (both averaged conditions are vacuous on
space-times without complete causal geodesics; this is not used as a witness).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-! ### The two null exits under the half-line condition -/

/-- **A future null normal of a trapped patch reaches `I⁺(Sg)`** (completeness and the null
half-line condition, SG-06): half-line focusing of the surface screen Jacobi tensor from the
negative initial expansion at `0` gives a degeneration at some finite `b > 0` (no bound on `b`),
and the focal exit applies at `b + 1`. -/
theorem exit_of_trapped_normal_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) {Sg : Set X} (P : S.SpacelikePatch Sg F2) (hP : P.IsTrappedPatch) {y : F2} (hy : y ∈ P.V)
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
  -- half-line focusing from the negative initial expansion at `0` (no pointwise NCC)
  have hγ : S.IsSpacetimeGeodesic γ univ := hD ▸ (S.geodAt_spec x v).2.2.2.1.1
  have htwo := hhalf γ hγ hCall hnullAll
  obtain ⟨b, hb, hdet⟩ := S.exists_det_zero_null_halfavg_along hd.frame hd.jac (t₀ := 0)
    (subset_univ _) hp0 hd.jacDk (by rw [hA0]; simp) hW (by rw [hθ]; linarith) (htwo.1 0)
  have hfut0 : S.IsFutureVec (γ 0) (vel γ 0) := by
    show S.IsFutureVec (S.geodAt x v 0) (vel (S.geodAt x v) 0)
    rw [(S.geodAt_spec x v).2.1, (S.geodAt_spec x v).2.2.1]; exact hvf
  obtain ⟨y', hy', hchr⟩ := exit_of_screen_degenerate hd hb (show b < b + 1 by linarith)
    (subset_univ _) hdet hfut0
  exact ⟨b + 1, by linarith, _, P.mem_Sg hy', hchr⟩

/-- **A reconverging null geodesic enters `I⁺(p)`** (completeness and the null half-line
condition, SG-06): the conjugate-point branch of `IsReconvergingDir` exits directly; on the
negative-expansion branch the half-line condition from the positive time `t₁` gives a conjugate
point `b > t₁` of the vertex `0`. -/
theorem exit_of_reconverging_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage)
    {p : X} {k : E} (hk : S.CCone p k) (hnull : (S.met p).g (chartAt E p p) k k = 0)
    (hrec : S.IsReconvergingDir p k) : ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p} := by
  obtain ⟨h0, hp, hv, hmax, -⟩ := S.geodAt_spec p k
  obtain ⟨hD, hCall⟩ := geodDom_eq_univ hcomp hk
  set G := S.geodAt p k
  have hγ : S.IsSpacetimeGeodesic G univ := hD ▸ hmax.1
  have hnull0 : S.gA G (vel G) (vel G) 0 = 0 := by simp only [gA, hp, hv]; exact hnull
  have hne0 : vel (E := E) G 0 ≠ 0 := (hCall 0).1
  have hfut : ∀ t, S.IsFutureVec (G t) (vel G t) := fun t => (hCall t).2.2
  -- the velocity is null at every parameter (geodesic: `g(G',G')` is constant)
  have hnullAll : ∀ t, (S.met (G t)).g (chartAt E (G t) (G t)) (vel G t) (vel G t) = 0 :=
    fun t => (hγ.gA_vel_const S (mem_univ t) (mem_univ 0)).trans hnull0
  -- from a conjugate pair `(0, b)` to an exit
  have hexit : ∀ b, 0 < b → S.IsConjugateAlong G univ 0 b →
      ∃ t, 0 ≤ t ∧ G t ∈ S.IFut {p} := by
    intro b hb hconj
    refine ⟨b + 1, by linarith, p, rfl, ?_⟩
    have := S.chron_of_conjugate_null hγ (subset_univ (Icc 0 (b + 1))) le_rfl
      (show b < b + 1 by linarith) hconj hnull0 hne0 fun t _ => hfut t
    rwa [hp] at this
  rcases hrec with ⟨t, ht, -, hconj⟩ | ⟨l, f, J, hF, hJ, hJ0, hDJ0, t₁, -, ht₁, hdet, hθ⟩
  · rw [hD] at hconj; exact hexit t ht hconj
  · rw [hD] at hF hJ
    -- half-line focusing from the positive time `t₁` with negative expansion (no pointwise NCC)
    have htwo := hhalf G hγ hCall hnullAll
    obtain ⟨b, hb, hconj⟩ := S.conjugate_of_halfavg_null_along hF hJ (mem_univ 0) ht₁
      (subset_univ _) hJ0 hDJ0 hdet hθ (htwo.1 t₁)
    exact hexit b (ht₁.trans hb) hconj

/-! ### Compact horismos and trapped sets -/

/-- **The future horismos of a closed trapped surface is compact** (null half-line condition). -/
theorem isCompact_EFut_trapped_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsClosedTrappedSurface Sg) : IsCompact (S.EFut Sg) :=
  isCompact_EFut_trapped_of_exit hcomp hsc hSg fun P hP _ hy _ hk hkn hkf =>
    exit_of_trapped_normal_halfavg hcomp hhalf P hP hy hk hkn hkf

/-- **A closed trapped surface yields the future trapped set `Sg \ I⁺(Sg)`** (null half-line
condition; no achronality of `Sg` assumed). -/
theorem isFutureTrapped_trappedSurface_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsClosedTrappedSurface Sg) : S.IsFutureTrapped (Sg \ S.IFut Sg) :=
  isFutureTrapped_inner hSg.2.1
    (isLocallyAchronal_of_patches hsc fun x hx => (hSg.2.2 x hx).imp fun _ h => h.1) hSg.1
    (isCompact_EFut_trapped_halfavg hcomp hhalf hsc hSg)

/-- **A closed past trapped surface yields the past trapped set `Sg \ I⁻(Sg)`** (null half-line
condition; time reversal `NullHalfLinePlateauAverage.rev`). -/
theorem isPastTrapped_trappedSurface_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsClosedPastTrappedSurface Sg) : S.IsPastTrapped (Sg \ S.IPast Sg) := by
  have h := isFutureTrapped_trappedSurface_halfavg (S := S.rev) hcomp.rev hhalf.rev
    (fun x => (hsc x).rev) hSg
  rw [rev_IFut] at h
  exact isPastTrapped_iff_rev.2 h

/-- **The future horismos of a point with reconverging future light cone is compact** (null
half-line condition). -/
theorem isCompact_EFut_point_halfavg (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsFutureReconvergingCone p) : IsCompact (S.EFut {p}) :=
  isCompact_EFut_point_of_exit hcomp hsc fun k hC hk =>
    exit_of_reconverging_halfavg hcomp hhalf hC hk (hrec k hC hk)

/-- **A point with reconverging future light cone is a future trapped set** (null half-line
condition). -/
theorem isFutureTrapped_point_halfavg (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsFutureReconvergingCone p) : S.IsFutureTrapped {p} :=
  ⟨singleton_nonempty p, fun x hx y hy hxy => by
    rw [mem_singleton_iff] at hx hy; subst hx hy; exact hchr _ hxy,
    isClosed_singleton, isCompact_EFut_point_halfavg hcomp hhalf hsc hrec⟩

/-- **A point with reconverging past light cone is a past trapped set** (HP 1970 (3.23)(ii); null
half-line condition, time reversal). -/
theorem isPastTrapped_point_halfavg (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hhalf : S.NullHalfLinePlateauAverage) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsPastReconvergingCone p) : S.IsPastTrapped {p} :=
  isPastTrapped_iff_rev.2 (isFutureTrapped_point_halfavg (S := S.rev)
    ((rev_isChronological S).2 hchr) hcomp.rev hhalf.rev (fun x => (hsc x).rev) hrec)

/-! ### The three branches, the dual branches and the main theorem -/

/-- Under the averaged hypotheses, completeness yields conjugate pairs and strong causality. -/
theorem halfline_core (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) : S.AllCausalGeodesicsConjugate ∧ ∀ x, S.StronglyCausalAt x := by
  have hconj := allCausalGeodesicsConjugate_of_halfavg hcomp havg hhalf hgen
  exact ⟨hconj, stronglyCausal_of_HP hchr hconj⟩

/-- **Branch (i): a closed trapped surface** (timelike plateau average + null half-line). -/
theorem incomplete_of_trappedSurface_halfavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := halfline_core hchr hcomp havg hhalf hgen
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_trappedSurface_halfavg hcomp hhalf hsc hSg))

/-- **Branch (ii): a point with reconverging past light cone** (timelike plateau average + null
half-line). -/
theorem incomplete_of_pastReconvergingCone_halfavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {p : X} (hp : S.IsPastReconvergingCone p) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := halfline_core hchr hcomp havg hhalf hgen
  exact hawking_penrose hchr hconj (Or.inr (isPastTrapped_point_halfavg hchr hcomp hhalf hsc hp))

/-- **Branch (iii): a compact spacelike hypersurface**, needing only the null **full-line**
condition (no null exit is used). -/
theorem incomplete_of_compactHypersurface_fullavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsCompactSpacelikeHypersurface Sg) : ¬ S.IsCausallyComplete :=
  fun hcomp => by
  have hconj := allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull hgen
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_hypersurface (stronglyCausal_of_HP hchr hconj) hSg))

/-- **Branch (iii): a compact spacelike hypersurface** (timelike plateau average + null
half-line). -/
theorem incomplete_of_compactHypersurface_halfavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsCompactSpacelikeHypersurface Sg) :
    ¬ S.IsCausallyComplete :=
  incomplete_of_compactHypersurface_fullavg hchr havg hhalf.nullPlateauAverage hgen hSg

/-- **Time-dual branch: a closed past trapped surface** (timelike plateau average + null
half-line). -/
theorem incomplete_of_pastTrappedSurface_halfavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := halfline_core hchr hcomp havg hhalf hgen
  exact hawking_penrose hchr hconj
    (Or.inr (isPastTrapped_trappedSurface_halfavg hcomp hhalf hsc hSg))

/-- **Time-dual branch: a point with reconverging future light cone** (timelike plateau average +
null half-line). -/
theorem incomplete_of_futureReconvergingCone_halfavg (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {p : X} (hp : S.IsFutureReconvergingCone p) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := halfline_core hchr hcomp havg hhalf hgen
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_point_halfavg hchr hcomp hhalf hsc hp))

/-- **SG-06 main theorem (three-branch form)**: chronology, the timelike plateau-average
condition, the null two-sided half-line plateau-average condition, causal genericity and the
SG-04 trapping alternative `HPTrappingCondition` imply causal geodesic incompleteness.  No
pointwise NCC, TCC or full Ricci convergence. -/
theorem hawking_penrose_halfline (hchr : S.IsChronological) (havg : S.TimelikePlateauAverage)
    (hhalf : S.NullHalfLinePlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩ | ⟨Sg, hSg⟩
  · exact incomplete_of_trappedSurface_halfavg hchr havg hhalf hgen hSg
  · exact incomplete_of_pastReconvergingCone_halfavg hchr havg hhalf hgen hp
  · exact incomplete_of_compactHypersurface_halfavg hchr havg hhalf hgen hSg

/-- The SG-06 theorem with the time-dual trapping data. -/
theorem hawking_penrose_halfline_dual (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩
  · exact incomplete_of_pastTrappedSurface_halfavg hchr havg hhalf hgen hSg
  · exact incomplete_of_futureReconvergingCone_halfavg hchr havg hhalf hgen hp

/-- **Finite maximal affine endpoint witness** for the SG-06 theorem: a maximal geodesic with
future causal velocity whose maximal domain `D` has a finite supremum (or infimum) `T`, not
attained. -/
theorem hawking_penrose_halfline_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_halfline hchr havg hhalf hgen htrap)

/-- Finite maximal affine endpoint witness for the time-dual SG-06 theorem. -/
theorem hawking_penrose_halfline_dual_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_halfline_dual hchr havg hhalf hgen htrap)

/-! ### Comparison with SG-05 and SG-04 -/

/-- **Comparison**: the SG-05 theorem `hawking_penrose_average` (pointwise NCC) is re-derived from
the SG-06 theorem through `NullRicciConvergence.nullHalfLinePlateauAverage`. -/
theorem hawking_penrose_average_via_halfline (hchr : S.IsChronological)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_halfline hchr havg hncc.nullHalfLinePlateauAverage hgen htrap

/-- **Comparison**: the SG-04 theorem `hawking_penrose_classical` (full Ricci convergence) is
re-derived from the SG-06 theorem. -/
theorem hawking_penrose_classical_via_halfline (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_halfline hchr hric.null_and_average.2
    hric.null_and_average.1.nullHalfLinePlateauAverage hgen htrap

/-- The SG-04 curvature hypothesis implies both SG-06 averaged conditions. -/
theorem RicciConvergence.average_and_halfline (h : S.RicciConvergence) :
    S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage :=
  ⟨h.null_and_average.2, h.null_and_average.1.nullHalfLinePlateauAverage⟩

end LorentzSpacetime

end SingularityLab.Geometry
