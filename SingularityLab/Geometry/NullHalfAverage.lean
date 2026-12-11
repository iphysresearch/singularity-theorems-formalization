import SingularityLab.Geometry.ClassicalFocusing
import SingularityLab.MatrixODE.HalfLineAverage

/-!
# SG-06 B: the null half-line plateau-average condition and full-line focusing without NCC

On the same smooth four-dimensional time-oriented Lorentzian space-time as SG-04/SG-05
(`Ric(v,v) = tr(u ↦ R(u,v)v)`, signature `(−+++)`, focusing sign `Ric ≥ 0`):

* `NullHalfLinePlateauAverage`: along every affinely parametrised space-time geodesic `G`
  defined on **all of `ℝ`** whose velocity is non-zero future null (`CCone` and
  `g(G',G') = 0` read in the actual metric), the actual integrand `t ↦ Ric(G'(t),G'(t))`
  (`ricA`) satisfies the two-sided half-line condition `TwoSidedHalfPlateauAverage`
  (`∀ a ∀ ε > 0 ∃ R₀ ≥ 1 ∀ R ≥ R₀, ∫_a^{a+2R} plateau((t−a)/R)² Ric(G',G') dt ≥ −ε`, and the same
  for the reversed parametrisation).  It is **vacuous** on space-times without complete null
  geodesics; this is not used as a strictness witness.
* `NullRicciConvergence.nullHalfLinePlateauAverage`: pointwise NCC implies the new condition.
* Chart independence (`twoSidedHalf_ricA_iff_chart`), affine reparametrisation
  (`twoSidedHalf_ricA_comp_affine_iff`; `forwardHalf_ricA_comp_pos_iff` keeps the direction,
  `forwardHalf_ricA_comp_neg_iff` exchanges it; `null_comp_affine`) and time reversal
  (`NullHalfLinePlateauAverage.rev`).
* `continuous_ricA_null`: along a complete null geodesic `Ric(G',G') = tr K` of the screen tidal
  matrix (`tidalA_trace_null`), hence continuous (`continuousAt_tidalA_trace`).
* `tidalA_eq_zero_null_avg`: the full-line averaged matrix theorem along a complete null geodesic
  without conjugate points (point-source Jacobi tensor / index-form bridge, screen `d = 2`).
* `NullPlateauAverage` (full-line null condition) and
  `NullHalfLinePlateauAverage.nullPlateauAverage` (two-sided half line ⇒ full line, through
  `TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous`).
* `allCausalGeodesicsConjugate_of_fullavg` (main): causal completeness, the **timelike** plateau
  average (SG-05), the **null full-line** plateau average and genericity give
  `AllCausalGeodesicsConjugate`, hence strong causality (`stronglyCausal_of_fullavg`, SG-03);
  `allCausalGeodesicsConjugate_of_halfavg` / `stronglyCausal_of_halfavg` are the half-line forms.
  No pointwise NCC/TCC/full Ricci convergence is used.
* `exists_det_zero_null_halfavg_along`, `conjugate_of_halfavg_null_along`: half-line focusing of
  the screen Jacobi tensor along an actual null geodesic (from a start with negative expansion;
  point-source version gives a conjugate pair).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Null two-sided half-line plateau-average condition** (SG-06 contract §3): along every
complete affinely parametrised geodesic with non-zero future null velocity, `t ↦ Ric(G',G')`
satisfies `TwoSidedHalfPlateauAverage`.  Vacuous without complete null geodesics. -/
def NullHalfLinePlateauAverage : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → TwoSidedHalfPlateauAverage (S.ricA G)

variable {S}

/-- **Pointwise NCC implies the null half-line condition.** -/
theorem NullRicciConvergence.nullHalfLinePlateauAverage (h : S.NullRicciConvergence) :
    S.NullHalfLinePlateauAverage := fun G _ hC hnull =>
  twoSidedHalfPlateauAverage_of_nonneg fun t => h (G t) (vel G t) (hC t) (hnull t)

/-! ### Chart, parameter and time-orientation bridges -/

/-- The null half-line condition does not depend on the atlas charts used to read `Ric(G',G')`. -/
theorem twoSidedHalf_ricA_iff_chart {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ)
    (c : ℝ → OpenPartialHomeomorph X E) (hc : ∀ t, c t ∈ atlas E X)
    (hcs : ∀ t, G t ∈ (c t).source) :
    TwoSidedHalfPlateauAverage (S.ricA G) ↔ TwoSidedHalfPlateauAverage fun t =>
      (S.metric (c t) (hc t)).ricci (c t (G t)) (deriv (fun s => c t (G s)) t)
        (deriv (fun s => c t (G s)) t) := by
  have : S.ricA G = fun t => (S.metric (c t) (hc t)).ricci (c t (G t))
      (deriv (fun s => c t (G s)) t) (deriv (fun s => c t (G s)) t) :=
    funext fun t => ricA_eq_chart (hG.curveDiffAt S (mem_univ t)) (hc t) (hcs t)
  rw [this]

/-- **Affine reparametrisation** (`c ≠ 0`): the two-sided half-line condition along `G` and along
`s ↦ G(c s + b)` are equivalent. -/
theorem twoSidedHalf_ricA_comp_affine_iff (G : ℝ → X) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    TwoSidedHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
      TwoSidedHalfPlateauAverage (S.ricA G) := by
  have : S.ricA (fun u => G (c * u + b)) = fun s => c ^ 2 * S.ricA G (c * s + b) :=
    funext fun s => ricA_comp_affine G c b s
  rw [this]
  exact twoSidedHalfPlateauAverage_comp_affine_iff _ hc b

/-- A positive affine reparametrisation keeps the forward direction. -/
theorem forwardHalf_ricA_comp_pos_iff (G : ℝ → X) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ForwardHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
      ForwardHalfPlateauAverage (S.ricA G) := by
  have : S.ricA (fun u => G (c * u + b)) = fun s => c ^ 2 * S.ricA G (c * s + b) :=
    funext fun s => ricA_comp_affine G c b s
  rw [this]
  exact forwardHalfPlateauAverage_comp_pos_iff _ hc b

/-- A negative affine reparametrisation exchanges the two directions. -/
theorem forwardHalf_ricA_comp_neg_iff (G : ℝ → X) {c : ℝ} (hc : c < 0) (b : ℝ) :
    ForwardHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
      ForwardHalfPlateauAverage fun t => S.ricA G (-t) := by
  have : S.ricA (fun u => G (c * u + b)) = fun s => c ^ 2 * S.ricA G (c * s + b) :=
    funext fun s => ricA_comp_affine G c b s
  rw [this]
  exact forwardHalfPlateauAverage_comp_neg_iff _ hc b

/-- A complete future null geodesic, reparametrised by `s ↦ G(c s + b)` with `c > 0`, is again a
complete future null geodesic. -/
theorem null_comp_affine {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ)
    (hC : ∀ t, S.CCone (G t) (vel G t)) (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) {c : ℝ}
    (hc : 0 < c) (b : ℝ) :
    S.IsSpacetimeGeodesic (fun s => G (c * s + b)) univ ∧
      (∀ s, S.CCone (G (c * s + b)) (vel (fun u => G (c * u + b)) s)) ∧
      ∀ s, S.gA (fun u => G (c * u + b)) (vel fun u => G (c * u + b))
        (vel fun u => G (c * u + b)) s = 0 := by
  refine ⟨by simpa using hG.comp_affine S hc.ne' b, fun s => ?_, fun s => ?_⟩
  · rw [vel_comp_affine]
    exact (hC _).smul S hc
  · have h := hnull (c * s + b)
    simp only [gA] at h ⊢
    rw [vel_comp_affine, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, h]
    ring

/-- **Time reversal**: the null half-line condition passes to the time-reversed space-time. -/
theorem NullHalfLinePlateauAverage.rev (h : S.NullHalfLinePlateauAverage) :
    S.rev.NullHalfLinePlateauAverage := by
  intro G hG hC hnull
  have hG' : S.IsSpacetimeGeodesic (fun s => G ((-1) * s + 0)) univ := by
    simpa using (show S.IsSpacetimeGeodesic G univ from hG).comp_affine S
      (by norm_num : (-1 : ℝ) ≠ 0) 0
  have hC' : ∀ s, S.CCone (G ((-1) * s + 0)) (vel (fun u => G ((-1) * u + 0)) s) := by
    intro s
    rw [vel_comp_affine, neg_one_smul]
    exact S.rev_cCone.1 (hC _)
  have hnull' : ∀ s, S.gA (fun u => G ((-1) * u + 0)) (vel fun u => G ((-1) * u + 0))
      (vel fun u => G ((-1) * u + 0)) s = 0 := by
    intro s
    have h0 : S.gA G (vel G) (vel G) ((-1) * s + 0) = 0 := hnull _
    simp only [gA] at h0 ⊢
    rw [vel_comp_affine, neg_one_smul]
    simp only [map_neg, _root_.neg_apply, neg_neg]
    exact h0
  have := h _ hG' hC' hnull'
  rw [twoSidedHalf_ricA_comp_affine_iff G (by norm_num : (-1 : ℝ) ≠ 0) 0] at this
  exact this

/-! ### Continuity of the integrand and full-line tidal vanishing -/

/-- Along a complete null geodesic `Ric(G',G')` is continuous (it is the trace of the screen
tidal matrix in a parallel null frame). -/
theorem continuous_ricA_null {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ)
    (hne : vel (E := E) G 0 ≠ 0) (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) :
    Continuous (S.ricA G) := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨l, e, hF⟩ := S.exists_nullFrameAlong hG hdim (mem_univ 0) (hnull 0) hne
  have e' : (fun s => (S.tidalA G e s).trace) = S.ricA G :=
    funext fun s => S.tidalA_trace_null hF hdim (mem_univ s)
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := S.continuousAt_tidalA_trace hF.geod hF.parallel (mem_univ t)
  rwa [e'] at h

variable (S) in
/-- **Null full-line plateau-average condition**: along every complete future null geodesic,
`PlateauAverageNonneg (Ric(G',G'))` (SG-05 full-line form).  Enough for the full-line conjugate
pairs and the compact-hypersurface branch.  This route cannot obtain from it the half-line lower
bound needed at an arbitrary start (scalar non-implication `MatrixODE.fullLine_not_forwardHalf`),
so the two null exits use the half-line version; that scalar control does not refute a weaker
space-time exit or HP theorem.  Vacuous without complete null geodesics. -/
def NullPlateauAverage : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → PlateauAverageNonneg (S.ricA G)

/-- **The null half-line condition implies the null full-line condition** (`ricA` is continuous
along complete null geodesics). -/
theorem NullHalfLinePlateauAverage.nullPlateauAverage (h : S.NullHalfLinePlateauAverage) :
    S.NullPlateauAverage := fun G hG hC hnull =>
  (h G hG hC hnull).plateauAverageNonneg_of_continuous (continuous_ricA_null hG (hC 0).1 hnull)

/-- **Tidal vanishing on a complete null geodesic without conjugate points under the full-line
plateau-average condition** (screen frame, `d = 2`): `Ric(γ',γ')` need not be pointwise
non-negative. -/
theorem tidalA_eq_zero_null_avg {γ : ℝ → X} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e univ) (hav : PlateauAverageNonneg (S.ricA γ))
    (hno : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b) (t : ℝ) : S.tidalA γ e t = 0 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := hF.geod
  have hcov0 : S.covDA γ (fun _ => (0 : E)) = fun _ => 0 := funext fun _ => S.covDA_zero
  have hKc : Continuous (S.tidalA γ e) := continuous_iff_continuousAt.2 fun t =>
    (S.index_frame_null_local hγ hF (V := fun _ => 0) (mem_univ t) (by simp [gA])
      (by simp [gA, hcov0]) (by rw [rep_zero_fun]; exact differentiableAt_const _)
      (by rw [hcov0, rep_zero_fun]; exact continuousAt_const)).1
  have hKs : ∀ t, (S.tidalA γ e t)ᵀ = S.tidalA γ e t := fun t => by
    ext i j
    simp only [Matrix.transpose_apply, tidalA_eq_tidalForm]
    exact (S.met (γ t)).tidalForm_symm (S.met_mem_U (γ t)) _ _ _
  have htr : (fun t => (S.tidalA γ e t).trace) = S.ricA γ := funext fun t =>
    S.tidalA_trace_null hF hdim (mem_univ t)
  refine tidal_eq_zero_of_index_avg hKc hKs (htr ▸ hav)
    (fun a b hab V V' hV hV'c hVa hVb => ?_) t
  choose J hJ using fun j => S.exists_jacobiAlong hγ (mem_univ a) 0 (e j a)
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, (hJ j).2.1]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, (hJ j).2.2]]
    exact hF.perp_k a (mem_univ a) j
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim (fun j => (hJ j).1) (mem_univ a) hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a (mem_univ a))
    (fun j => (hJ j).2.1) (fun j => (hJ j).2.2)
  refine index_nonneg_point_source isOpen_univ isPreconnected_univ hab (subset_univ _) hA hP hK
    (fun t _ => hKc.continuousAt) hAa hPa (fun s hs hdet => ?_) hV hV'c hVa hVb
  exact hno a s hs.1 (S.conjugate_of_det_zero_null_along hF hdim (fun j => (hJ j).1) (mem_univ a)
    (mem_univ s) hs.1 (fun j => (hJ j).2.1) (fun j => (hJ j).2.2) hdet)

/-! ### Full-line focusing without pointwise NCC -/

/-- **SG-06 B: full-line focusing under the timelike and null full-line plateau averages.**
Causal geodesic completeness, `TimelikePlateauAverage`, `NullPlateauAverage` and genericity along
every causal geodesic imply `AllCausalGeodesicsConjugate`.  Timelike branch as in SG-05
(unit-speed reparametrisation and `tidalA_eq_zero_timelike_avg`); null branch:
`tidalA_eq_zero_null_avg` along the actual complete null geodesic.  No NCC, TCC or full Ricci
convergence. -/
theorem allCausalGeodesicsConjugate_of_fullavg (hcomp : S.IsCausallyComplete)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage)
    (hgen : S.CausalGeneric) : S.AllCausalGeodesicsConjugate := by
  intro G D hG hC
  have hD : D = univ := hcomp G D hG hC
  subst hD
  obtain ⟨t₁, -, hgt⟩ := hgen G univ hG hC
  by_contra hno
  push Not at hno
  have hno' : ∀ a b, a < b → ¬ S.IsConjugateAlong G univ a b := fun a b hab h =>
    hno a (mem_univ a) b (mem_univ b) hab h
  have hγ := hG.1
  have hconst : ∀ t, S.gA G (vel G) (vel G) t = S.gA G (vel G) (vel G) t₁ := fun t =>
    hγ.gA_vel_const S (mem_univ t) (mem_univ t₁)
  have hle : S.gA G (vel G) (vel G) t₁ ≤ 0 := (hC t₁ (mem_univ _)).2.1
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- timelike: unit-speed reparametrisation `G' s = G (μ⁻¹ s)`
    have hdim : Module.finrank ℝ E = 3 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    set q := S.gA G (vel G) (vel G) t₁
    set μ := Real.sqrt (-q)
    have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
    have hμ2 : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
    set G' : ℝ → X := fun s => G (μ⁻¹ * s)
    have hG' : S.IsSpacetimeGeodesic G' univ := by
      have := hγ.comp_mul S (inv_ne_zero hμ.ne'); rwa [preimage_univ] at this
    have hvel' : ∀ s, vel (E := E) G' s = μ⁻¹ • vel G (μ⁻¹ * s) := fun s => vel_comp_mul G μ⁻¹ s
    have hunit : S.gA G' (vel G') (vel G') 0 = -1 := by
      have h0 : G' 0 = G 0 := by simp [G']
      have hc0 := hconst 0
      simp only [gA] at hc0 ⊢
      rw [hvel', mul_zero, h0, map_smul, map_smul, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, hc0]
      field_simp
      nlinarith
    obtain ⟨e, hF⟩ := S.exists_timelikeFrameAlong hG' hdim (mem_univ 0) hunit
    have hav' : MatrixODE.PlateauAverageNonneg (S.ricA G') := by
      refine havg G' hG' fun t => ?_
      have hneg : S.gA G (vel G) (vel G) (μ⁻¹ * t) < 0 := by rw [hconst]; exact hlt
      rw [hvel']
      exact TCone.smul S (inv_pos.2 hμ) ⟨hneg, (hC _ (mem_univ _)).2.2⟩
    have hno'' : ∀ a b, a < b → ¬ S.IsConjugateAlong G' univ a b := by
      intro a b hab hconj
      obtain ⟨-, -, -, -, J, hJ, hJa, hDJa, hJb⟩ := hconj
      have hGG : (fun s => G' (μ * s)) = G := funext fun s => by
        simp only [G']; rw [inv_mul_cancel_left₀ hμ.ne']
      have hJ' := IsJacobiAlong.comp_mul S hJ μ
      rw [hGG, preimage_univ] at hJ'
      have hcov := S.covDA_comp_mul G' J μ (μ⁻¹ * a)
      rw [hGG, mul_inv_cancel_left₀ hμ.ne'] at hcov
      refine hno' (μ⁻¹ * a) (μ⁻¹ * b) (mul_lt_mul_of_pos_left hab (inv_pos.2 hμ))
        ⟨hγ, mem_univ _, mem_univ _, mul_lt_mul_of_pos_left hab (inv_pos.2 hμ),
          fun s => J (μ * s), hJ', ?_, ?_, ?_⟩
      · simp only [mul_inv_cancel_left₀ hμ.ne', hJa]
      · rw [hcov]; exact smul_ne_zero hμ.ne' hDJa
      · simp only [mul_inv_cancel_left₀ hμ.ne', hJb]
    have hK := S.tidalA_eq_zero_timelike_avg hF hdim hav' hno'' (μ * t₁)
    have hgen' : S.IsGenericAt (G' (μ * t₁)) (vel G' (μ * t₁)) := by
      have e1 : μ⁻¹ * (μ * t₁) = t₁ := by field_simp
      rw [hvel', e1, isGenericAt_smul (inv_ne_zero hμ.ne')]
      simp only [G', e1]
      exact hgt
    exact S.tidalA_ne_zero_of_generic_timelike hF hdim (mem_univ _) hgen' hK
  · -- null: the full-line condition along the actual complete null geodesic
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    obtain ⟨l, e, hF⟩ := S.exists_nullFrameAlong hγ hdim (mem_univ t₁) heq
      (hC t₁ (mem_univ _)).1
    have hnullAll : ∀ t, S.gA G (vel G) (vel G) t = 0 := fun t => (hconst t).trans heq
    have hK := S.tidalA_eq_zero_null_avg hF (hnull G hγ (fun t => hC t (mem_univ t)) hnullAll)
      hno' t₁
    exact S.tidalA_ne_zero_of_generic_null hF hdim (mem_univ _) hgt hK

/-- **SG-06 B: full-line focusing under the timelike plateau average and the null half-line
plateau average** (no NCC, TCC or full Ricci convergence): via
`NullHalfLinePlateauAverage.nullPlateauAverage`. -/
theorem allCausalGeodesicsConjugate_of_halfavg (hcomp : S.IsCausallyComplete)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) : S.AllCausalGeodesicsConjugate :=
  allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull.nullPlateauAverage hgen

/-- Strong causality under the timelike and null full-line plateau averages (via HP (2.10),
SG-03). -/
theorem stronglyCausal_of_fullavg (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage)
    (hgen : S.CausalGeneric) (p : X) : S.StronglyCausalAt p :=
  stronglyCausal_of_HP hchr (allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull hgen) p

/-- Strong causality under the timelike plateau average and the null half-line plateau average
(via HP (2.10), SG-03); no external strong-causality or global-hyperbolicity hypothesis. -/
theorem stronglyCausal_of_halfavg (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) (p : X) : S.StronglyCausalAt p :=
  stronglyCausal_of_HP hchr (allCausalGeodesicsConjugate_of_halfavg hcomp havg hnull hgen) p

/-! ### Half-line focusing along an actual null geodesic -/

/-- **Half-line focusing of the screen Jacobi tensor along a null geodesic**: from a start `t₀`
with `[t₀,∞)` in the domain, invertible screen tensor, zero Wronskian and negative expansion, the
half-line plateau condition for `Ric(γ',γ')` at `t₀` gives a degeneration at some `b > t₀`. -/
theorem exists_det_zero_null_halfavg_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {t₀ : ℝ} (hsub : Ici t₀ ⊆ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hdet : (S.jacobiMatA γ e J t₀).det ≠ 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0)
    (hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) < 0)
    (hav : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ halfQ (S.ricA γ) t₀ R) :
    ∃ b, t₀ < b ∧ (S.jacobiMatA γ e J b).det = 0 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have ht₀ : t₀ ∈ I := hsub self_mem_Ici
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hcov0 : S.covDA γ (fun _ => (0 : E)) = fun _ => 0 := funext fun _ => S.covDA_zero
  have hKc : ∀ t ∈ Ici t₀, ContinuousAt (S.tidalA γ e) t := fun t ht =>
    (S.index_frame_null_local hF.geod hF (V := fun _ => 0) (hsub ht) (by simp [gA])
      (by simp [gA, hcov0]) (by rw [rep_zero_fun]; exact differentiableAt_const _)
      (by rw [hcov0, rep_zero_fun]; exact continuousAt_const)).1
  refine exists_det_zero_of_halfAvg hF.geod.1 hF.geod.2.1 hsub hA hP hK hKc hdet hW hθ
    fun ε hε => ?_
  obtain ⟨R₀, hR₀1, hR₀⟩ := hav ε hε
  refine ⟨R₀, hR₀1, fun R hR => ?_⟩
  have e' : halfQ (fun t => (S.tidalA γ e t).trace) t₀ R = halfQ (S.ricA γ) t₀ R := by
    unfold halfQ
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [S.tidalA_trace_null hF hdim (hsub ht.1)]
  rw [e']
  exact hR₀ R hR

/-- **Point-source half-line focusing along a null geodesic**: a point-source screen tensor at `a`
that is invertible with negative expansion at some `t₁ > a`, with `[t₁,∞)` in the domain and the
half-line condition at `t₁`, has a conjugate point `b > t₁` of `a`. -/
theorem conjugate_of_halfavg_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {a t₁ : ℝ} (ha : a ∈ I) (hat₁ : a < t₁) (hsub : Ici t₁ ⊆ I) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hθ1 : theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) < 0)
    (hav : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ halfQ (S.ricA γ) t₁ R) :
    ∃ b, t₁ < b ∧ S.IsConjugateAlong γ I a b := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := hF.geod
  have ht₁ : t₁ ∈ I := hsub self_mem_Ici
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp_k a ha j
  have hperp := fun j {t : ℝ} (ht : t ∈ I) => IsJacobiAlong.perp S hγ (hJ j) ha (hp0 j) (hp1 j) ht
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  have hW1 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 := by
    rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht₁ ha, hAa, hPa]; simp [wronskian]
  obtain ⟨b, hb, hdet⟩ := S.exists_det_zero_null_halfavg_along hF hJ hsub
    (fun j => (hperp j ht₁).1) (fun j => (hperp j ht₁).2) h1 hW1 hθ1 hav
  exact ⟨b, hb, S.conjugate_of_det_zero_null_along hF hdim hJ ha (hsub (show b ∈ Ici t₁ from hb.le))
    (hat₁.trans hb) hJa hDJa hdet⟩

end LorentzSpacetime

end SingularityLab.Geometry
