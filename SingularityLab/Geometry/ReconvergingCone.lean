import SingularityLab.Geometry.HorismosCompact
import SingularityLab.Geometry.GeodesicFamilyP
import SingularityLab.Geometry.ClassicalFocusing

/-!
# SG-04 B: a point with reconverging light cone gives a trapped set (HP 1970 (3.23)(ii))

`IsReconvergingDir p k`: along the maximal null geodesic `geodAt p k`, the **point-source** screen
Jacobi tensor (`A(0) = 0`, `A'(0) = I` in a parallel null frame) either already degenerates (a
point conjugate to `p`), or at some `t₁ > 0` it is non-degenerate with negative expansion
`θ(t₁) = tr(A'(t₁)A(t₁)⁻¹) < 0` (the light cone, diverging near its vertex, has started to
reconverge).  `IsFutureReconvergingCone p`: this holds for every future null direction at `p`;
HP's condition (3.23)(ii) is the **past** version `IsPastReconvergingCone p`
(`S.rev.IsFutureReconvergingCone p`, every past null direction).

Under causal completeness and Ricci convergence (and strong causality, derived in SG-04 from the
classical hypotheses) — since SG-05 the Ricci term is only used along null geodesics, and each
statement has an `_ncc` version assuming only the null convergence condition
(`NullRicciConvergence`); the SG-04 statements are corollaries with unchanged types:

* `exit_of_reconverging`: every such null geodesic reaches `I⁺(p)` (budget focusing from `t₁`
  with zero budget = classical focusing, SG-02; then the interior conjugate pair, SG-03);
* `isCompact_EFut_point`: `E⁺({p})` is compact — the directions form the compact set of unit
  null future vectors in the preferred chart at `p`, exits persist on neighbourhoods
  (`continuousAt_geodFamily`), and every point of `E⁺({p}) \ {p}` lies on a null geodesic from `p`
  (generator lemma); `isCompact_EFut_of_exits` concludes.
* `isFutureTrapped_point`, `isPastTrapped_point`: `{p}` is a future / past trapped set.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Reconvergence of the light cone of `p` in the direction `k`.** -/
def IsReconvergingDir (p : X) (k : E) : Prop :=
  (∃ t, 0 < t ∧ t ∈ S.geodDom p k ∧ S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 t) ∨
  ∃ (l : ℝ → E) (f : Fin 2 → ℝ → E) (J : Fin 2 → ℝ → E),
    S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) ∧
    (∀ j, S.IsJacobiAlong (S.geodAt p k) (J j) (S.geodDom p k)) ∧ (∀ j, J j 0 = 0) ∧
    (∀ j, S.covDA (S.geodAt p k) (J j) 0 = f j 0) ∧
    ∃ t₁, t₁ ∈ S.geodDom p k ∧ 0 < t₁ ∧ (S.jacobiMatA (S.geodAt p k) f J t₁).det ≠ 0 ∧
      theta (S.jacobiMatA (S.geodAt p k) f J t₁) (S.jacobiMatA' (S.geodAt p k) f J t₁) < 0

/-- **Future reconverging light cone at `p`**: every future null direction reconverges. -/
def IsFutureReconvergingCone (p : X) : Prop :=
  ∀ k : E, S.CCone p k → (S.met p).g (chartAt E p p) k k = 0 → S.IsReconvergingDir p k

/-- **Past reconverging light cone at `p`** (HP 1970 (3.23)(ii)): every past null direction
reconverges toward the past. -/
def IsPastReconvergingCone (p : X) : Prop := S.rev.IsFutureReconvergingCone p

variable {S}

theorem rev_geodAt : S.rev.geodAt = S.geodAt := rfl
theorem rev_geodDom : S.rev.geodDom = S.geodDom := rfl

/-- The maximal geodesic from `p` with future causal velocity `k` is defined on `ℝ`. -/
theorem geodDom_eq_univ (hcomp : S.IsCausallyComplete) {p : X} {k : E} (hk : S.CCone p k) :
    S.geodDom p k = univ ∧ ∀ t, S.CCone (S.geodAt p k t) (vel (S.geodAt p k) t) := by
  obtain ⟨h0, hp, hv, hmax, -⟩ := S.geodAt_spec p k
  have hC0 : S.CCone (S.geodAt p k 0) (vel (S.geodAt p k) 0) := by rw [hp, hv]; exact hk
  have hCall := hmax.1.cCone_const S h0 hC0
  have hD := hcomp _ _ hmax hCall
  exact ⟨hD, fun t => hCall t (by rw [hD]; exact mem_univ t)⟩

/-- **A reconverging null geodesic enters `I⁺(p)`** (completeness and the **null** convergence
condition only, SG-05): the Ricci term is used only along the null geodesic `geodAt p k`, whose
velocity is non-zero future null at every parameter. -/
theorem exit_of_reconverging_ncc (hcomp : S.IsCausallyComplete) (hncc : S.NullRicciConvergence)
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
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    set κ : ℝ := -theta (S.jacobiMatA G f J t₁) (S.jacobiMatA' G f J t₁) / 2
    have hκ : 0 < κ := by simp only [κ]; linarith
    obtain ⟨b, hb, hconj⟩ := S.conjugate_of_budget_null_along hF hdim (by norm_num) hJ
      (α := fun _ => 0) (t₂ := t₁ + 1 / κ) (κ := κ) (mem_univ 0) ht₁ (subset_univ _) hJ0 hDJ0
      hdet (by simp only [κ]; push_cast; ring) continuousOn_const (fun _ _ => le_rfl)
      (fun t _ => by simp only [mul_zero, neg_zero]; exact hncc _ _ (hCall t) (hnullAll t))
      (by simp [hκ]) (by
        simp only [intervalIntegral.integral_zero, sub_zero]
        rw [show t₁ + 1 / κ - t₁ = 1 / κ by ring, mul_one_div_cancel hκ.ne'])
    exact hexit b (ht₁.trans hb.1) hconj

/-- **A reconverging null geodesic enters `I⁺(p)`** (completeness, Ricci convergence; SG-04 form,
type unchanged): corollary of `exit_of_reconverging_ncc`. -/
theorem exit_of_reconverging (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence) {p : X}
    {k : E} (hk : S.CCone p k) (hnull : (S.met p).g (chartAt E p p) k k = 0)
    (hrec : S.IsReconvergingDir p k) : ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p} :=
  exit_of_reconverging_ncc hcomp hric.nullRicciConvergence hk hnull hrec

/-- Unit future null vectors at `p` (preferred chart): a compact set of directions. -/
def unitNullCone (p : X) : Set E :=
  {k | ‖k‖ = 1 ∧ (S.met p).g (chartAt E p p) k k = 0 ∧
    (S.met p).g (chartAt E p p) (S.timeAt p) k ≤ 0}

theorem isCompact_unitNullCone (p : X) : IsCompact (S.unitNullCone p) := by
  have hcl : IsClosed {k : E | (S.met p).g (chartAt E p p) k k = 0 ∧
      (S.met p).g (chartAt E p p) (S.timeAt p) k ≤ 0} := by
    have h1 : IsClosed {k : E | (S.met p).g (chartAt E p p) k k = 0} :=
      isClosed_eq (((S.met p).g (chartAt E p p)).continuous₂.comp
        (continuous_id.prodMk continuous_id)) continuous_const
    have h2 : IsClosed {k : E | (S.met p).g (chartAt E p p) (S.timeAt p) k ≤ 0} :=
      isClosed_le ((S.met p).g (chartAt E p p) (S.timeAt p)).continuous continuous_const
    exact h1.inter h2
  have heq : S.unitNullCone p = Metric.sphere (0 : E) 1 ∩ {k : E |
      (S.met p).g (chartAt E p p) k k = 0 ∧ (S.met p).g (chartAt E p p) (S.timeAt p) k ≤ 0} := by
    ext k; simp [unitNullCone]
  rw [heq]
  exact (isCompact_sphere (0 : E) 1).inter_right hcl

theorem cCone_of_unitNullCone {p : X} {k : E} (hk : k ∈ S.unitNullCone p) : S.CCone p k := by
  obtain ⟨h1, h2, h3⟩ := hk
  have hk0 : k ≠ 0 := fun h => by simp [h] at h1
  have hτ := tCone_timeAt (S := S) p
  have hne := (S.isLorentzian_chart (chart_mem_atlas E p) (mem_chart_source E p)).T_ne_of_causal
    hτ.1 h2.le hk0
  exact ⟨hk0, h2.le, lt_of_le_of_ne h3 hne⟩

/-- **The future horismos of a point is compact once every future null geodesic from it enters
`I⁺(p)`** (causal completeness, strong causality and the exits; curvature-free, SG-06 split of the
SG-05 proof).  The exits are supplied by `exit_of_reconverging_ncc` (SG-05, NCC) or by the
half-line version (SG-06). -/
theorem isCompact_EFut_point_of_exit (hcomp : S.IsCausallyComplete)
    (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hexit : ∀ k, S.CCone p k → (S.met p).g (chartAt E p p) k k = 0 →
      ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p}) :
    IsCompact (S.EFut {p}) := by
  classical
  set e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  have hpe : p ∈ e.source := mem_chart_source E p
  set z : E → E × E := fun k => (e p, k)
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) z univ := (contDiffOn_const.prodMk contDiffOn_id)
  have hzt : ∀ k ∈ (univ : Set E), (z k).1 ∈ e.target := fun _ _ => e.map_source hpe
  have hdP : ∀ k, dataPP e z k = p := fun k => e.left_inv hpe
  have hdV : ∀ k, dataVP e z k = k := fun k => by
    simp only [dataVP, hdP, z]
    rw [trD_self hpe]; rfl
  have hfam : (fun q : E × ℝ => S.geodAt (dataPP e z q.1) (dataVP e z q.1) q.2) =
      fun q => S.geodAt p q.1 q.2 := funext fun q => by rw [hdP, hdV]
  refine isCompact_EFut_of_exits (S := S) (isCompact_singleton (x := p)) (ι := Unit)
    (N := fun _ => S.unitNullCone p) (fun _ => S.isCompact_unitNullCone p)
    (fun _ k t => S.geodAt p k t) ?_ ?_ ?_ ?_ ?_
  · intro _ k hk t _
    have hdom : t ∈ S.geodDom (dataPP e z k) (dataVP e z k) := by
      rw [hdP, hdV, (geodDom_eq_univ hcomp (S.cCone_of_unitNullCone hk)).1]; exact mem_univ t
    have := (S.continuousAt_geodFamily he isOpen_univ (mem_univ k) hz hzt hdom).2
    rwa [hfam] at this
  · intro _ k hk s t hs hst
    obtain ⟨hD, hC⟩ := geodDom_eq_univ hcomp (S.cCone_of_unitNullCone hk)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact Caus.refl _
    · have hg := S.geodAt_isGeodesic p k
      rw [hD] at hg
      exact Or.inr ⟨_, s, t, hg.isCausalCurve S hlt (subset_univ _) fun u _ => hC u, rfl, rfl⟩
  · intro _ k _
    exact (S.geodAt_spec p k).2.1
  · intro _ k hk
    have hC := S.cCone_of_unitNullCone hk
    exact hexit k hC hk.2.1
  · intro q hq
    by_cases hqp : q = p
    · exact Or.inl hqp
    right
    obtain ⟨⟨x, hx, hxq⟩, hqI⟩ := hq
    rw [mem_singleton_iff] at hx
    subst hx
    rcases hxq with h | ⟨c, a, b, hc, hca, hcb⟩
    · exact absurd h.symm hqp
    have hne : c a ≠ c b := by rw [hca, hcb]; exact fun h => hqp h.symm
    have hnc : ¬ S.Chron (c a) (c b) := by
      rw [hca, hcb]; exact fun h => hqI ⟨x, rfl, h⟩
    obtain ⟨v, T, hT, -, hGT, hvC, hvn⟩ := exists_null_geodesic_of_not_chron hsc hc hne hnc
    rw [hca] at hGT hvC hvn
    rw [hcb] at hGT
    set c' : ℝ := ‖v‖
    have hv0 : v ≠ 0 := hvC.1
    have hc' : 0 < c' := norm_pos_iff.2 hv0
    set k : E := c'⁻¹ • v
    have hkv : v = c' • k := by simp only [k, smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
    have hk : k ∈ S.unitNullCone x := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [k, norm_smul, norm_inv, Real.norm_of_nonneg hc'.le]
        exact inv_mul_cancel₀ hc'.ne'
      · simp only [k, map_smul, _root_.smul_apply, smul_eq_mul, hvn, mul_zero]
      · have := hvC.2.2
        simp only [IsFutureVec] at this
        simp only [k, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc'.le) this.le
    refine ⟨(), k, hk, c' * T, by positivity, ?_⟩
    rw [hkv] at hGT
    have hsm := S.geodAt_smul x k hc'.ne'
    have hmem : T ∈ S.geodDom x (c' • k) := by
      rw [(geodDom_eq_univ hcomp ((S.cCone_of_unitNullCone hk).smul S hc')).1]
      exact mem_univ T
    rw [← hGT, hsm.2 hmem]

/-- **The future horismos of a point with reconverging future light cone is compact** (NCC
version, SG-05; type unchanged): `isCompact_EFut_point_of_exit` with `exit_of_reconverging_ncc`. -/
theorem isCompact_EFut_point_ncc (hcomp : S.IsCausallyComplete) (hncc : S.NullRicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {p : X} (hrec : S.IsFutureReconvergingCone p) :
    IsCompact (S.EFut {p}) :=
  isCompact_EFut_point_of_exit hcomp hsc fun k hC hk =>
    exit_of_reconverging_ncc hcomp hncc hC hk (hrec k hC hk)

/-- **The future horismos of a point with reconverging future light cone is compact**
(SG-04 form, type unchanged): corollary of `isCompact_EFut_point_ncc`. -/
theorem isCompact_EFut_point (hcomp : S.IsCausallyComplete) (hric : S.RicciConvergence)
    (hsc : ∀ x, S.StronglyCausalAt x) {p : X} (hrec : S.IsFutureReconvergingCone p) :
    IsCompact (S.EFut {p}) :=
  isCompact_EFut_point_ncc hcomp hric.nullRicciConvergence hsc hrec

/-- **A point with reconverging future light cone is a future trapped set** (NCC version,
SG-05). -/
theorem isFutureTrapped_point_ncc (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsFutureReconvergingCone p) : S.IsFutureTrapped {p} :=
  ⟨singleton_nonempty p, fun x hx y hy hxy => by
    rw [mem_singleton_iff] at hx hy; subst hx hy; exact hchr _ hxy,
    isClosed_singleton, isCompact_EFut_point_ncc hcomp hncc hsc hrec⟩

/-- **A point with reconverging future light cone is a future trapped set** (SG-04 form, type
unchanged). -/
theorem isFutureTrapped_point (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hric : S.RicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsFutureReconvergingCone p) : S.IsFutureTrapped {p} :=
  isFutureTrapped_point_ncc hchr hcomp hric.nullRicciConvergence hsc hrec

theorem IsCausallyComplete.rev (h : S.IsCausallyComplete) : S.rev.IsCausallyComplete := by
  intro G D hG hC
  refine h.past (rev_isMaximalSpacetimeGeodesic.1 hG) fun t ht => ?_
  exact (S.rev_cCone).1 (hC t ht)

theorem ricci_neg (M : LorentzMetric E) (x v : E) : M.ricci x (-v) (-v) = M.ricci x v v := by
  have h : M.riemOp x (-v) (-v) = M.riemOp x v v := by
    ext u
    simp only [LorentzMetric.riemOp_apply]
    have := M.riem_smul_smul x u v v (-1)
    simpa using this
  simp only [LorentzMetric.ricci, h]

theorem RicciConvergence.rev (h : S.RicciConvergence) : S.rev.RicciConvergence := by
  intro x v hv
  rw [rev_met]
  have := h x (-v) ((S.rev_cCone).1 hv)
  rwa [ricci_neg] at this

/-- **A point with reconverging past light cone is a past trapped set** (HP 1970 (3.23)(ii);
NCC version, SG-05: the time reversal of NCC is `NullRicciConvergence.rev`). -/
theorem isPastTrapped_point_ncc (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsPastReconvergingCone p) : S.IsPastTrapped {p} :=
  isPastTrapped_iff_rev.2 (isFutureTrapped_point_ncc (S := S.rev)
    ((rev_isChronological S).2 hchr) hcomp.rev hncc.rev (fun x => (hsc x).rev) hrec)

/-- **A point with reconverging past light cone is a past trapped set** (HP 1970 (3.23)(ii);
SG-04 form, type unchanged). -/
theorem isPastTrapped_point (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hric : S.RicciConvergence) (hsc : ∀ x, S.StronglyCausalAt x) {p : X}
    (hrec : S.IsPastReconvergingCone p) : S.IsPastTrapped {p} :=
  isPastTrapped_point_ncc hchr hcomp hric.nullRicciConvergence hsc hrec

end LorentzSpacetime

end SingularityLab.Geometry
