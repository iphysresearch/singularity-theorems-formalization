import SingularityLab.Geometry.LengthVariation

/-!
# SG-02 closeout 5a: time cones and future-directed vectors (chart independence)

* `cone_same` (pointwise Lorentzian algebra): if `u, w` are timelike with `g(u,w) < 0` and `v` is
  causal, nonzero, with `g(u,v) < 0`, then `g(w,v) < 0` (the cone of `v` is detected by any timelike
  vector of the same cone; proof by the intermediate value theorem and `pos_of_perp_timelike`).
* `IsFutureVec x v`: `v ∈ T_xX` (preferred chart) has `g(T, v) < 0` for the time-orientation field
  `T` of the space-time; `isFutureVec_iff_chart`: for causal nonzero `v`, the same holds in every
  atlas chart (uses `timeField_compat`).
* `IsFutureTimelikeOn σ a b`: `σ` is differentiable with future-directed timelike velocity on
  `[a,b]`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Same time cone.** -/
theorem cone_same {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {u w v : E} (hu : b u u < 0)
    (hw : b w w < 0) (huw : b u w < 0) (hv : b v v ≤ 0) (hv0 : v ≠ 0) (huv : b u v < 0) :
    b w v < 0 := by
  by_contra hcon
  push Not at hcon
  -- `λ ↦ b ((1-λ)u + λw) v` changes sign on `[0,1]`
  set f : ℝ → ℝ := fun l => (1 - l) * b u v + l * b w v
  have hfc : ContinuousOn f (Icc 0 1) := by fun_prop
  have h0 : f 0 ≤ 0 := by simp [f]; linarith
  have h1 : 0 ≤ f 1 := by simp [f]; linarith
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc (zero_le_one) hfc ⟨h0, h1⟩
  set ul : E := (1 - l) • u + l • w
  have hul : b ul ul < 0 := by
    rw [symm_form_comb hb.symm]
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h; simp; exact hu
    · have : 0 < l ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - l), mul_nonneg (sub_nonneg.2 hl.2) hl.1]
  have hperp : b ul v = 0 := by
    simp only [ul, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    simpa [f] using hfl
  have := hb.pos_of_perp_timelike hul hperp hv0
  linarith

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- The time-orientation field at `x`, read in the preferred chart. -/
noncomputable def timeAt (x : X) : E :=
  S.timeField (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

/-- **Future-directed vector** at `x` (preferred chart): `g(T, v) < 0`. -/
def IsFutureVec (x : X) (v : E) : Prop :=
  (S.met x).g (chartAt E x x) (S.timeAt x) v < 0

theorem isLorentzian_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) : IsLorentzian ((S.metric e he).g (e x)) :=
  (S.metric e he).lorentz _ (by rw [S.domain]; exact e.map_source hx)

/-- **Future-directedness is chart independent** for causal nonzero vectors. -/
theorem isFutureVec_iff_chart {x : X} {v : E} (hv : (S.met x).g (chartAt E x x) v v ≤ 0)
    (hv0 : v ≠ 0) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hx : x ∈ e.source) :
    S.IsFutureVec x v ↔ (S.metric e he).g (e x) (S.timeField e he (e x))
      (trD (chartAt E x) e x v) < 0 := by
  set c := chartAt E x
  have hc : c ∈ atlas E X := chart_mem_atlas E x
  have hxc : x ∈ c.source := mem_chart_source E x
  set b := (S.metric e he).g (e x)
  have hb : IsLorentzian b := S.isLorentzian_chart he hx
  set D := trD c e x
  -- the transported time field and the chart time field lie in the same cone
  have hcomp := S.timeField_compat c hc e he (c x) (mem_transition_source hxc hx)
  rw [transition_apply_chart hxc] at hcomp
  have hTc : (S.metric c hc).g (c x) (S.timeField c hc (c x)) (S.timeField c hc (c x)) < 0 :=
    S.timeField_timelike c hc (c x) (c.map_source hxc)
  have hTe : b (S.timeField e he (e x)) (S.timeField e he (e x)) < 0 :=
    S.timeField_timelike e he (e x) (e.map_source hx)
  have hu : b (D (S.timeField c hc (c x))) (D (S.timeField c hc (c x))) < 0 := by
    rw [← S.g_trD hc he hxc hx]; exact hTc
  have hv' : b (D v) (D v) ≤ 0 := by rw [← S.g_trD hc he hxc hx]; exact hv
  have hv0' : D v ≠ 0 := fun h => hv0 (trD_injective hc he hxc hx (h.trans (map_zero D).symm))
  have huw : b (D (S.timeField c hc (c x))) (S.timeField e he (e x)) < 0 := by
    rw [hb.symm]; exact hcomp
  have hfut : S.IsFutureVec x v ↔ b (D (S.timeField c hc (c x))) (D v) < 0 := by
    simp only [IsFutureVec, timeAt, met]
    rw [S.g_trD hc he hxc hx]
  rw [hfut]
  constructor
  · exact fun h => cone_same hb hu hTe huw hv' hv0' h
  · exact fun h => cone_same hb hTe hu (by rw [hb.symm]; exact huw) hv' hv0' h

/-- `σ` is a future-directed timelike curve on `[a,b]` (differentiable in charts at every
parameter, with timelike future velocity). -/
def IsFutureTimelikeOn (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, CurveDiffAt (E := E) σ t ∧ S.gA σ (vel σ) (vel σ) t < 0 ∧
    S.IsFutureVec (σ t) (vel σ t)

end LorentzSpacetime

end SingularityLab.Geometry
