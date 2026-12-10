import SingularityLab.Geometry.Causal

/-!
# SG-03 A1: causal curve classes and the relations `≪`, `≤`

* `C1At σ t`: `σ` is continuous at `t` and its chart expression (preferred chart at `σ t`) is
  `C¹` near `t` (two-sided).  This is a genuine `C¹` condition, not pointwise differentiability.
* `TCone x v` (future timelike) and `CCone x v` (future causal, **nonzero**) at `x`.
* `IsPiece K σ a b`: `a < b`, `σ` is `C¹` at every `t ∈ [a,b]` and `vel σ t ∈ K` there.
* `PW Q c a b`: `c` is a finite concatenation, on consecutive closed intervals covering `[a,b]`,
  of pieces satisfying `Q` (junctions may have corners; each piece is non-degenerate).
* `IsTimelikeCurve c a b`, `IsCausalCurve c a b`: piecewise `C¹` future timelike / causal curves.
* `Chron x y` (`x ≪ y`): some piecewise `C¹` future timelike curve joins `x` to `y`;
  `Caus x y` (`x ≤ y`): `x = y` (reflexive case, stated explicitly) or a piecewise `C¹` future
  causal curve joins them.  Constant curves are **not** causal pieces (velocity must be nonzero).
* `rev`: the time-reversed space-time (same metric, opposite time orientation), with
  `rev.Chron x y ↔ Chron y x` and `rev.Caus x y ↔ Caus y x`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Piecewise curves for an abstract piece predicate -/

/-- `c` is piecewise-`Q` on `[a,b]`: a finite concatenation of `Q`-pieces on consecutive closed
intervals, `c` agreeing with each piece on its closed interval. -/
inductive PW (Q : (ℝ → X) → ℝ → ℝ → Prop) (c : ℝ → X) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : EqOn c σ (Icc a b)) : PW Q c a b
  | trans {a b d : ℝ} : PW Q c a b → PW Q c b d → PW Q c a d

namespace PW

variable {Q Q' : (ℝ → X) → ℝ → ℝ → Prop} {c c' : ℝ → X} {a b d : ℝ}

theorem lt (hQ : ∀ σ a b, Q σ a b → a < b) (h : PW Q c a b) : a < b := by
  induction h with
  | piece σ hσ _ => exact hQ _ _ _ hσ
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem le (hQ : ∀ σ a b, Q σ a b → a < b) (h : PW Q c a b) : a ≤ b := (h.lt hQ).le

theorem mono (hQQ : ∀ σ a b, Q σ a b → Q' σ a b) (h : PW Q c a b) : PW Q' c a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ (hQQ _ _ _ hσ) heq
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem congr (hQ : ∀ σ a b, Q σ a b → a < b) (h : PW Q c a b) (hcc : EqOn c c' (Icc a b)) :
    PW Q c' a b := by
  induction h with
  | piece σ hσ heq => exact .piece σ hσ fun t ht => (hcc ht).symm.trans (heq ht)
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab := h₁.le hQ
    have hbd := h₂.le hQ
    exact .trans (ih₁ fun t ht => hcc ⟨ht.1, ht.2.trans hbd⟩)
      (ih₂ fun t ht => hcc ⟨hab.trans ht.1, ht.2⟩)

theorem restrict
    (hR : ∀ σ a b s t, Q σ a b → a ≤ s → s < t → t ≤ b → Q σ s t) (h : PW Q c a b) :
    ∀ {s t : ℝ}, a ≤ s → s < t → t ≤ b → PW Q c s t := by
  induction h with
  | piece σ hσ heq =>
    intro s t has hst htb
    exact .piece σ (hR _ _ _ _ _ hσ has hst htb) fun u hu => heq ⟨has.trans hu.1, hu.2.trans htb⟩
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro s t has hst htd
    rcases le_or_gt t b with htb | hbt
    · exact ih₁ has hst htb
    · rcases le_or_gt b s with hbs | hsb
      · exact ih₂ hbs hst htd
      · exact .trans (ih₁ has hsb le_rfl) (ih₂ le_rfl hbt htd)

theorem exists_piece (hQ : ∀ σ a b, Q σ a b → a < b) (h : PW Q c a b) :
    ∀ t ∈ Icc a b, ∃ σ a' b', Q σ a' b' ∧ EqOn c σ (Icc a' b') ∧ t ∈ Icc a' b' ∧
      Icc a' b' ⊆ Icc a b := by
  induction h with
  | piece σ hσ heq => exact fun t ht => ⟨σ, _, _, hσ, heq, ht, subset_rfl⟩
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases le_or_gt t b with htb | hbt
    · obtain ⟨σ, a', b', hσ, heq, hm, hsub⟩ := ih₁ t ⟨ht.1, htb⟩
      exact ⟨σ, a', b', hσ, heq, hm, hsub.trans (Icc_subset_Icc le_rfl (h₂.le hQ))⟩
    · obtain ⟨σ, a', b', hσ, heq, hm, hsub⟩ := ih₂ t ⟨hbt.le, ht.2⟩
      exact ⟨σ, a', b', hσ, heq, hm, hsub.trans (Icc_subset_Icc (h₁.le hQ) le_rfl)⟩

theorem continuousOn (hQ : ∀ σ a b, Q σ a b → a < b)
    (hC : ∀ σ a b, Q σ a b → ContinuousOn σ (Icc a b)) (h : PW Q c a b) :
    ContinuousOn c (Icc a b) := by
  induction h with
  | piece σ hσ heq => exact (hC _ _ _ hσ).congr heq
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    have hab := h₁.le hQ
    have hbd := h₂.le hQ
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact ih₁.union_of_isClosed ih₂ isClosed_Icc isClosed_Icc

/-- Gluing two piecewise curves at a common end point. -/
theorem glue (hQ : ∀ σ a b, Q σ a b → a < b) {c₁ c₂ : ℝ → X} (h₁ : PW Q c₁ a b)
    (h₂ : PW Q c₂ b d) (hb : c₁ b = c₂ b) :
    PW Q (fun t => if t ≤ b then c₁ t else c₂ t) a d := by
  refine .trans (h₁.congr hQ fun t ht => by simp [ht.2]) (h₂.congr hQ fun t ht => ?_)
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [hb]
  · simp [not_le.2 h]

/-- Affine reparametrisation `t ↦ λ t + μ`, `λ > 0`. -/
theorem comp_affine {l m : ℝ} (hl : 0 < l)
    (hA : ∀ σ a b, Q σ a b → Q (fun t => σ (l * t + m)) ((a - m) / l) ((b - m) / l))
    (h : PW Q c a b) : PW Q (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l) := by
  induction h with
  | @piece a b σ hσ heq =>
    refine .piece _ (hA _ _ _ hσ) fun t ht => heq ⟨?_, ?_⟩
    · have := ht.1; rw [div_le_iff₀ hl] at this; linarith
    · have := ht.2; rw [le_div_iff₀ hl] at this; linarith
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

end PW

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-! ### `C¹` curves and velocity -/

/-- `σ` is `C¹` at `t`: continuous at `t`, and `C¹` near `t` in the preferred chart at `σ t`. -/
def C1At (σ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t

theorem C1At.curveDiffAt {σ : ℝ → X} {t : ℝ} (h : C1At (E := E) σ t) : CurveDiffAt (E := E) σ t :=
  ⟨h.1, h.2.differentiableAt (by norm_num)⟩

/-- `C¹` near `t` transfers to every atlas chart. -/
theorem C1At.chart {σ : ℝ → X} {t : ℝ} (h : C1At (E := E) σ t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : σ t ∈ e.source) : ContDiffAt ℝ 1 (fun s => e (σ s)) t := by
  set c := chartAt E (σ t)
  have hτ : ContDiffAt ℝ 1 (transition c e) (c (σ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (σ t)) he
      (mem_transition_source (mem_chart_source E (σ t)) ht)).of_le (by norm_num)
  exact (hτ.comp t h.2).congr_of_eventuallyEq (chart_curve_eventuallyEq h.1 (mem_chart_source E _))

/-- Conversely, `C¹` in some atlas chart gives `C1At`. -/
theorem c1At_of_chart {σ : ℝ → X} {t : ℝ} (hσ : ContinuousAt σ t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : σ t ∈ e.source) (h : ContDiffAt ℝ 1 (fun s => e (σ s)) t) :
    C1At (E := E) σ t := by
  refine ⟨hσ, ?_⟩
  have hτ : ContDiffAt ℝ 1 (transition e (chartAt E (σ t))) (e (σ t)) :=
    (transition_contDiffAt he (chart_mem_atlas E (σ t))
      (mem_transition_source ht (mem_chart_source E (σ t)))).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hσ ht)

/-- `C¹` at `t` implies `C¹` (hence curve-differentiable) at all nearby parameters. -/
theorem C1At.eventually {σ : ℝ → X} {t : ℝ} (h : C1At (E := E) σ t) :
    ∀ᶠ s in 𝓝 t, C1At (E := E) σ s := by
  set e := chartAt E (σ t)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ t)
  have hev := eventually_mem_source h.1 (mem_chart_source E (σ t))
  have hcd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 (fun s => e (σ s)) s := h.2.eventually (by simp)
  filter_upwards [hev.eventually_nhds, hcd] with s hs hcs
  have hcont : ContinuousAt σ s := by
    have h1 : ContinuousAt (fun s => e.symm (e (σ s))) s :=
      (e.continuousAt_symm (e.map_source hs.self_of_nhds)).comp (f := fun s => e (σ s)) hcs.continuousAt
    exact h1.congr (hs.mono fun u hu => e.left_inv hu)
  exact c1At_of_chart hcont he hs.self_of_nhds hcs

theorem contDiffAt_one_continuousAt_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)

/-- Chain rule for the velocity under an affine change of parameter (unconditional: both sides
are `deriv`s, and `deriv` of a non-differentiable function is `0` on both sides). -/
theorem vel_comp_affine (σ : ℝ → X) (l m t : ℝ) :
    vel (E := E) (fun s => σ (l * s + m)) t = l • vel σ (l * t + m) := by
  simp only [vel]
  calc deriv (fun s => chartAt E (σ (l * t + m)) (σ (l * s + m))) t
      = l • deriv (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) (l * t) :=
        deriv_comp_mul_left l (fun u => chartAt E (σ (l * t + m)) (σ (u + m))) t
    _ = _ := by
        rw [deriv_comp_add_const (f := fun s => chartAt E (σ (l * t + m)) (σ s)) (a := m)]

theorem vel_comp_neg (σ : ℝ → X) (t : ℝ) :
    vel (E := E) (fun s => σ (-s)) t = -vel σ (-t) := by
  simp only [vel]
  exact deriv_comp_neg (f := fun u => chartAt E (σ (-t)) (σ u)) (x := t)

theorem C1At.comp_affine {σ : ℝ → X} {l m t : ℝ} (h : C1At (E := E) σ (l * t + m)) :
    C1At (E := E) (fun s => σ (l * s + m)) t := by
  have haff : ContDiffAt ℝ 1 (fun s : ℝ => l * s + m) t := by fun_prop
  refine ⟨h.1.comp (f := fun s : ℝ => l * s + m) (by fun_prop), ?_⟩
  exact h.2.comp (g := fun u => chartAt E (σ (l * t + m)) (σ u)) t haff

/-! ### Time cones -/

/-- Future timelike vector at `x` (preferred chart). -/
def TCone (x : X) (v : E) : Prop := (S.met x).g (chartAt E x x) v v < 0 ∧ S.IsFutureVec x v

/-- Future causal **nonzero** vector at `x` (preferred chart). -/
def CCone (x : X) (v : E) : Prop :=
  v ≠ 0 ∧ (S.met x).g (chartAt E x x) v v ≤ 0 ∧ S.IsFutureVec x v

theorem TCone.ne_zero {x : X} {v : E} (h : S.TCone x v) : v ≠ 0 := by
  rintro rfl; simp [TCone] at h

theorem TCone.cCone {x : X} {v : E} (h : S.TCone x v) : S.CCone x v :=
  ⟨h.ne_zero S, h.1.le, h.2⟩

theorem isFutureVec_smul {x : X} {v : E} {l : ℝ} (hl : 0 < l) (h : S.IsFutureVec x v) :
    S.IsFutureVec x (l • v) := by
  simp only [IsFutureVec, map_smul, smul_eq_mul] at h ⊢
  exact mul_neg_of_pos_of_neg hl h

theorem TCone.smul {x : X} {v : E} {l : ℝ} (hl : 0 < l) (h : S.TCone x v) : S.TCone x (l • v) := by
  refine ⟨?_, S.isFutureVec_smul hl h.2⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [h.1, mul_pos hl hl]

theorem CCone.smul {x : X} {v : E} {l : ℝ} (hl : 0 < l) (h : S.CCone x v) : S.CCone x (l • v) := by
  refine ⟨smul_ne_zero hl.ne' h.1, ?_, S.isFutureVec_smul hl h.2.2⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [h.2.1, mul_pos hl hl]

/-! ### Pieces -/

/-- A non-degenerate `C¹` piece on `[a,b]` with velocity in the cone field `K`. -/
structure IsPiece (K : X → E → Prop) (σ : ℝ → X) (a b : ℝ) : Prop where
  lt : a < b
  c1 : ∀ t ∈ Icc a b, C1At (E := E) σ t
  cone : ∀ t ∈ Icc a b, K (σ t) (vel σ t)

variable {S}

theorem IsPiece.mono {K K' : X → E → Prop} (hK : ∀ x v, K x v → K' x v) {σ : ℝ → X} {a b : ℝ}
    (h : IsPiece K σ a b) : IsPiece K' σ a b :=
  ⟨h.lt, h.c1, fun t ht => hK _ _ (h.cone t ht)⟩

theorem IsPiece.restrict {K : X → E → Prop} {σ : ℝ → X} {a b s t : ℝ} (h : IsPiece K σ a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) : IsPiece K σ s t :=
  ⟨hst, fun u hu => h.c1 u ⟨has.trans hu.1, hu.2.trans htb⟩,
    fun u hu => h.cone u ⟨has.trans hu.1, hu.2.trans htb⟩⟩

theorem IsPiece.continuousOn {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ} (h : IsPiece K σ a b) :
    ContinuousOn σ (Icc a b) := fun t ht => (h.c1 t ht).1.continuousWithinAt

theorem IsPiece.comp_affine {K : X → E → Prop} (hK : ∀ x v (l : ℝ), 0 < l → K x v → K x (l • v))
    {σ : ℝ → X} {a b l m : ℝ} (hl : 0 < l) (h : IsPiece K σ a b) :
    IsPiece K (fun t => σ (l * t + m)) ((a - m) / l) ((b - m) / l) := by
  have hmem : ∀ t ∈ Icc ((a - m) / l) ((b - m) / l), l * t + m ∈ Icc a b := by
    intro t ht
    constructor
    · have := ht.1; rw [div_le_iff₀ hl] at this; linarith
    · have := ht.2; rw [le_div_iff₀ hl] at this; linarith
  refine ⟨div_lt_div_of_pos_right (by linarith [h.lt]) hl, fun t ht => ?_, fun t ht => ?_⟩
  · exact (h.c1 _ (hmem t ht)).comp_affine
  · rw [vel_comp_affine]
    exact hK _ _ _ hl (h.cone _ (hmem t ht))

variable (S)

/-- Piecewise `C¹` future timelike curve on `[a,b]`. -/
def IsTimelikeCurve (c : ℝ → X) (a b : ℝ) : Prop := PW (IsPiece S.TCone) c a b

/-- Piecewise `C¹` future causal curve on `[a,b]` (nonzero velocity on every piece). -/
def IsCausalCurve (c : ℝ → X) (a b : ℝ) : Prop := PW (IsPiece S.CCone) c a b

/-- `x ≪ y`. -/
def Chron (x y : X) : Prop := ∃ (c : ℝ → X) (a b : ℝ), S.IsTimelikeCurve c a b ∧ c a = x ∧ c b = y

/-- `x ≤ y` (reflexive: `x = y`, or a causal curve). -/
def Caus (x y : X) : Prop :=
  x = y ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b ∧ c a = x ∧ c b = y

variable {S}

theorem IsPiece.lt' {K : X → E → Prop} : ∀ (σ : ℝ → X) (a b : ℝ), IsPiece K σ a b → a < b :=
  fun _ _ _ h => h.lt

theorem IsPiece.restrict' {K : X → E → Prop} :
    ∀ (σ : ℝ → X) (a b s t : ℝ), IsPiece K σ a b → a ≤ s → s < t → t ≤ b → IsPiece K σ s t :=
  fun _ _ _ _ _ h h1 h2 h3 => h.restrict h1 h2 h3

theorem IsTimelikeCurve.lt {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) : a < b :=
  PW.lt IsPiece.lt' h

theorem IsCausalCurve.lt {c : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b) : a < b :=
  PW.lt IsPiece.lt' h

theorem IsTimelikeCurve.causal {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) :
    S.IsCausalCurve c a b :=
  PW.mono (fun _ _ _ hp => hp.mono fun _ _ hv => hv.cCone S) h

theorem IsTimelikeCurve.restrict {c : ℝ → X} {a b s t : ℝ} (h : S.IsTimelikeCurve c a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) : S.IsTimelikeCurve c s t :=
  PW.restrict IsPiece.restrict' h has hst htb

theorem IsCausalCurve.restrict {c : ℝ → X} {a b s t : ℝ} (h : S.IsCausalCurve c a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) : S.IsCausalCurve c s t :=
  PW.restrict IsPiece.restrict' h has hst htb

theorem IsTimelikeCurve.congr {c c' : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b)
    (hcc : EqOn c c' (Icc a b)) : S.IsTimelikeCurve c' a b := PW.congr IsPiece.lt' h hcc

theorem IsCausalCurve.congr {c c' : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b)
    (hcc : EqOn c c' (Icc a b)) : S.IsCausalCurve c' a b := PW.congr IsPiece.lt' h hcc

theorem IsTimelikeCurve.continuousOn {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) :
    ContinuousOn c (Icc a b) := PW.continuousOn IsPiece.lt' (fun _ _ _ hp => hp.continuousOn) h

theorem IsCausalCurve.continuousOn {c : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b) :
    ContinuousOn c (Icc a b) := PW.continuousOn IsPiece.lt' (fun _ _ _ hp => hp.continuousOn) h

theorem IsTimelikeCurve.comp_affine {c : ℝ → X} {a b l m : ℝ} (hl : 0 < l)
    (h : S.IsTimelikeCurve c a b) :
    S.IsTimelikeCurve (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l) :=
  PW.comp_affine hl
    (fun _ _ _ hp => hp.comp_affine (fun _ _ _ hl hv => hv.smul S hl) hl) h

theorem IsCausalCurve.comp_affine {c : ℝ → X} {a b l m : ℝ} (hl : 0 < l)
    (h : S.IsCausalCurve c a b) :
    S.IsCausalCurve (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l) :=
  PW.comp_affine hl
    (fun _ _ _ hp => hp.comp_affine (fun _ _ _ hl hv => hv.smul S hl) hl) h

/-- Translation of the parameter. -/
theorem IsTimelikeCurve.shift {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) (m : ℝ) :
    S.IsTimelikeCurve (fun t => c (t + m)) (a - m) (b - m) := by
  have := h.comp_affine (l := 1) (m := m) one_pos
  simpa using this

theorem IsCausalCurve.shift {c : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b) (m : ℝ) :
    S.IsCausalCurve (fun t => c (t + m)) (a - m) (b - m) := by
  have := h.comp_affine (l := 1) (m := m) one_pos
  simpa using this

theorem IsTimelikeCurve.glue {c₁ c₂ : ℝ → X} {a b d : ℝ} (h₁ : S.IsTimelikeCurve c₁ a b)
    (h₂ : S.IsTimelikeCurve c₂ b d) (hb : c₁ b = c₂ b) :
    S.IsTimelikeCurve (fun t => if t ≤ b then c₁ t else c₂ t) a d := PW.glue IsPiece.lt' h₁ h₂ hb

theorem IsCausalCurve.glue {c₁ c₂ : ℝ → X} {a b d : ℝ} (h₁ : S.IsCausalCurve c₁ a b)
    (h₂ : S.IsCausalCurve c₂ b d) (hb : c₁ b = c₂ b) :
    S.IsCausalCurve (fun t => if t ≤ b then c₁ t else c₂ t) a d := PW.glue IsPiece.lt' h₁ h₂ hb

/-- Concatenation of curves given on arbitrary parameter intervals. -/
theorem IsTimelikeCurve.concat {c₁ c₂ : ℝ → X} {a b a' b' : ℝ} (h₁ : S.IsTimelikeCurve c₁ a b)
    (h₂ : S.IsTimelikeCurve c₂ a' b') (hb : c₁ b = c₂ a') :
    ∃ c : ℝ → X, S.IsTimelikeCurve c a (b + (b' - a')) ∧ c a = c₁ a ∧ c (b + (b' - a')) = c₂ b' ∧
      EqOn c c₁ (Icc a b) ∧ ∀ t ∈ Icc b (b + (b' - a')), c t = c₂ (t + (a' - b)) := by
  have h₂' := h₂.shift (a' - b)
  have e1 : a' - (a' - b) = b := by ring
  have e2 : b' - (a' - b) = b + (b' - a') := by ring
  rw [e1, e2] at h₂'
  refine ⟨_, h₁.glue h₂' (by simp [hb]), by simp [(h₁.lt).le], ?_, fun t ht => by simp [ht.2],
    fun t ht => ?_⟩
  · have : ¬ (b + (b' - a') ≤ b) := by linarith [h₂.lt]
    simp only [this, if_false]; congr 1; ring
  · rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hb]
    · simp [not_le.2 h]

theorem IsCausalCurve.concat {c₁ c₂ : ℝ → X} {a b a' b' : ℝ} (h₁ : S.IsCausalCurve c₁ a b)
    (h₂ : S.IsCausalCurve c₂ a' b') (hb : c₁ b = c₂ a') :
    ∃ c : ℝ → X, S.IsCausalCurve c a (b + (b' - a')) ∧ c a = c₁ a ∧ c (b + (b' - a')) = c₂ b' ∧
      EqOn c c₁ (Icc a b) ∧ ∀ t ∈ Icc b (b + (b' - a')), c t = c₂ (t + (a' - b)) := by
  have h₂' := h₂.shift (a' - b)
  have e1 : a' - (a' - b) = b := by ring
  have e2 : b' - (a' - b) = b + (b' - a') := by ring
  rw [e1, e2] at h₂'
  refine ⟨_, h₁.glue h₂' (by simp [hb]), by simp [(h₁.lt).le], ?_, fun t ht => by simp [ht.2],
    fun t ht => ?_⟩
  · have : ¬ (b + (b' - a') ≤ b) := by linarith [h₂.lt]
    simp only [this, if_false]; congr 1; ring
  · rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp [hb]
    · simp [not_le.2 h]

/-! ### The relations -/

theorem Chron.trans {x y z : X} (h₁ : S.Chron x y) (h₂ : S.Chron y z) : S.Chron x z := by
  obtain ⟨c₁, a, b, hc₁, rfl, rfl⟩ := h₁
  obtain ⟨c₂, a', b', hc₂, hy, rfl⟩ := h₂
  obtain ⟨c, hc, ha, hb, -⟩ := hc₁.concat hc₂ hy.symm
  exact ⟨c, _, _, hc, ha, hb⟩

theorem Caus.trans {x y z : X} (h₁ : S.Caus x y) (h₂ : S.Caus y z) : S.Caus x z := by
  rcases h₁ with rfl | ⟨c₁, a, b, hc₁, rfl, rfl⟩
  · exact h₂
  rcases h₂ with h | ⟨c₂, a', b', hc₂, hy, rfl⟩
  · exact Or.inr ⟨c₁, a, b, hc₁, rfl, h⟩
  obtain ⟨c, hc, ha, hb, -⟩ := hc₁.concat hc₂ hy.symm
  exact Or.inr ⟨c, _, _, hc, ha, hb⟩

theorem Caus.refl (x : X) : S.Caus x x := Or.inl rfl

theorem Chron.caus {x y : X} (h : S.Chron x y) : S.Caus x y := by
  obtain ⟨c, a, b, hc, rfl, rfl⟩ := h
  exact Or.inr ⟨c, a, b, hc.causal, rfl, rfl⟩

/-! ### Proper time of piecewise curves -/

variable (S)

theorem C1At.continuousAt_gA_vel {σ : ℝ → X} {t : ℝ} (h : C1At (E := E) σ t) :
    ContinuousAt (fun s => S.gA σ (vel σ) (vel σ) s) t := by
  set e := chartAt E (σ t)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ t)
  have hσt : σ t ∈ e.source := mem_chart_source E (σ t)
  have hev : (fun s => S.gA σ (vel σ) (vel σ) s) =ᶠ[𝓝 t] fun s =>
      (S.metric e he).g (e (σ s)) (deriv (fun u => e (σ u)) s) (deriv (fun u => e (σ u)) s) := by
    filter_upwards [h.eventually, eventually_mem_source h.1 hσt] with s hs hse
    rw [S.gA_chart he hse, deriv_chart hs.curveDiffAt he hse]
  refine ContinuousAt.congr ?_ hev.symm
  have hU : e (σ t) ∈ (S.metric e he).U := by rw [S.domain]; exact e.map_source hσt
  have hg : ContinuousAt (S.metric e he).g (e (σ t)) :=
    (S.metric e he).smooth.continuousOn.continuousAt ((S.metric e he).isOpen_U.mem_nhds hU)
  have hc : ContinuousAt (fun s => e (σ s)) t := (h.chart he hσt).continuousAt
  have hd := contDiffAt_one_continuousAt_deriv (h.chart he hσt)
  exact ((hg.comp (f := fun s => e (σ s)) hc).clm_apply hd).clm_apply hd

/-- The proper-time integrand. -/
noncomputable def ptInt (σ : ℝ → X) (t : ℝ) : ℝ := Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))

theorem properTime_eq_ptInt (σ : ℝ → X) (a b : ℝ) :
    S.properTime σ a b = ∫ t in a..b, S.ptInt σ t := rfl

theorem ptInt_nonneg (σ : ℝ → X) (t : ℝ) : 0 ≤ S.ptInt σ t := Real.sqrt_nonneg _

theorem ptInt_comp_affine (σ : ℝ → X) {l : ℝ} (hl : 0 < l) (m t : ℝ) :
    S.ptInt (fun s => σ (l * s + m)) t = l * S.ptInt σ (l * t + m) := by
  simp only [ptInt, gA, vel_comp_affine, map_smul, smul_apply, smul_eq_mul]
  rw [show -(l * (l * (S.met (σ (l * t + m))).g (chartAt E (σ (l * t + m)) (σ (l * t + m)))
      (vel σ (l * t + m)) (vel σ (l * t + m)))) = l ^ 2 * -((S.met (σ (l * t + m))).g
      (chartAt E (σ (l * t + m)) (σ (l * t + m))) (vel σ (l * t + m)) (vel σ (l * t + m))) by ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]

theorem ptInt_comp_neg (σ : ℝ → X) (t : ℝ) : S.ptInt (fun s => σ (-s)) t = S.ptInt σ (-t) := by
  simp only [ptInt, gA, vel_comp_neg, map_neg, neg_apply, neg_neg]

/-- Proper time is invariant under positive affine reparametrisation (any curve). -/
theorem properTime_comp_affine (σ : ℝ → X) {l : ℝ} (hl : 0 < l) (m a b : ℝ) :
    S.properTime (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l) = S.properTime σ a b := by
  simp only [properTime_eq_ptInt, S.ptInt_comp_affine σ hl]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add _ hl.ne']
  have e1 : l * ((a - m) / l) + m = a := by field_simp; ring
  have e2 : l * ((b - m) / l) + m = b := by field_simp; ring
  rw [e1, e2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

theorem properTime_comp_neg (σ : ℝ → X) (a b : ℝ) :
    S.properTime (fun s => σ (-s)) (-b) (-a) = S.properTime σ a b := by
  simp only [properTime_eq_ptInt, S.ptInt_comp_neg σ]
  rw [intervalIntegral.integral_comp_neg]; simp

theorem properTime_shift (σ : ℝ → X) (m a b : ℝ) :
    S.properTime (fun s => σ (s + m)) (a - m) (b - m) = S.properTime σ a b := by
  have := S.properTime_comp_affine σ one_pos m a b
  simpa using this

theorem ptInt_congr {σ τ : ℝ → X} {t : ℝ} (h : σ =ᶠ[𝓝 t] τ) : S.ptInt σ t = S.ptInt τ t := by
  simp only [ptInt, gA, vel_congr h, h.self_of_nhds]

theorem aeEq_restrict_uIoc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h)

theorem IsPiece.continuousOn_ptInt {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ}
    (h : IsPiece K σ a b) : ContinuousOn (S.ptInt σ) (Icc a b) := fun t ht =>
  ((h.c1 t ht).continuousAt_gA_vel S).neg.sqrt.continuousWithinAt

theorem ptInt_eqOn {σ c : ℝ → X} {a b : ℝ}
    (heq : EqOn c σ (Icc a b)) : EqOn (S.ptInt c) (S.ptInt σ) (Ioo a b) := fun _ ht =>
  S.ptInt_congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    fun _ hu => heq (Ioo_subset_Icc_self hu))

theorem pw_intervalIntegrable_ptInt {K : X → E → Prop} {c : ℝ → X} {a b : ℝ}
    (h : PW (IsPiece K) c a b) : IntervalIntegrable (S.ptInt c) volume a b := by
  induction h with
  | @piece a b σ hσ heq =>
    have hi : IntervalIntegrable (S.ptInt σ) volume a b :=
      (hσ.continuousOn_ptInt S).intervalIntegrable_of_Icc hσ.lt.le
    rw [intervalIntegrable_iff] at hi ⊢
    exact hi.congr (aeEq_restrict_uIoc_of_eqOn_Ioo hσ.lt.le (S.ptInt_eqOn heq).symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pw_properTime_add {K : X → E → Prop} {c : ℝ → X} {a b d : ℝ}
    (h₁ : PW (IsPiece K) c a b) (h₂ : PW (IsPiece K) c b d) :
    S.properTime c a d = S.properTime c a b + S.properTime c b d :=
  (intervalIntegral.integral_add_adjacent_intervals (S.pw_intervalIntegrable_ptInt h₁)
    (S.pw_intervalIntegrable_ptInt h₂)).symm

theorem pw_properTime_nonneg {K : X → E → Prop} {c : ℝ → X} {a b : ℝ} (h : PW (IsPiece K) c a b) :
    0 ≤ S.properTime c a b :=
  intervalIntegral.integral_nonneg (h.le IsPiece.lt') fun t _ => S.ptInt_nonneg c t

theorem properTime_congr {c c' : ℝ → X} {a b : ℝ} (hab : a ≤ b) (h : EqOn c c' (Icc a b)) :
    S.properTime c a b = S.properTime c' a b := by
  refine intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ?_)
  exact aeEq_restrict_uIoc_of_eqOn_Ioo hab fun t ht =>
    S.ptInt_congr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
      fun u hu => h (Ioo_subset_Icc_self hu))

/-- Timelike curves have positive proper time. -/
theorem IsTimelikeCurve.properTime_pos {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) :
    0 < S.properTime c a b := by
  unfold IsTimelikeCurve at h
  induction h with
  | @piece a b σ hσ heq =>
    rw [S.properTime_congr hσ.lt.le heq]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hσ.continuousOn_ptInt S).intervalIntegrable_of_Icc hσ.lt.le) (fun t ht => ?_) hσ.lt
    exact Real.sqrt_pos.2 (neg_pos.2 (hσ.cone t (Ioo_subset_Icc_self ht)).1)
  | trans h₁ h₂ ih₁ ih₂ =>
    rw [S.pw_properTime_add h₁ h₂]; linarith

end LorentzSpacetime

end SingularityLab.Geometry
