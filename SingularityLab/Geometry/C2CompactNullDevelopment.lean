import SingularityLab.Geometry.C2NullArcMaximalExtend
import Mathlib.Topology.UnitInterval

/-!
# Compact development of actual C² null boundary arcs

The chart data below are actual local geometric conclusions. Realizations
are positive affine realizations of an entire actual arc domain in a fixed
maxGeo. Overlap transport is derived from C² geodesic uniqueness, and a
finite ordered subdivision constructs a scalar function on a compact
original interval. Both endpoint germs are retained relative to Iic 0.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {A : Set X} {c : ℝ → X}

/-- Unbundled actual local arc witnesses, with their actual geometric facts. -/
structure C2BoundaryArcChart (S : LorentzSpacetimeC2 E X) (A : Set X) (c : ℝ → X) where
  u : ℝ
  v : ℝ
  κ : ℝ
  γ : ℝ → X
  θ : ℝ → ℝ
  κ_pos : 0 < κ
  uv : u < v
  v_nonpos : v ≤ 0
  cont : ContinuousOn θ (Icc u v)
  mono : StrictMonoOn θ (Icc u v)
  graph : ∀ s ∈ Icc u v, θ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ (θ s)
  geo : S.IsSpacetimeGeodesic γ (Ioo (-κ) (1 + κ))
  causal : S.CCPiece γ 0 1
  null : ∀ s ∈ Icc (0 : ℝ) 1, S.gA γ (vel γ) (vel γ) s = 0
  boundary : γ '' Icc (0 : ℝ) 1 ⊆ frontier (S.C2IFut A)

namespace C2BoundaryArcChart
variable (q : C2BoundaryArcChart S A c)

/-- An open original-parameter window, including 0 when the arc ends at 0. -/
def window : Set ℝ := Ioo q.u (if q.v = 0 then 1 else q.v)

theorem window_open : IsOpen q.window := isOpen_Ioo

theorem mem_interval {t : ℝ} (ht : t ∈ q.window) (ht0 : t ≤ 0) : t ∈ Icc q.u q.v := by
  refine ⟨ht.1.le, ?_⟩
  by_cases hv : q.v = 0
  · rwa [hv]
  · exact (by simpa only [window, if_neg hv] using ht.2 : t < q.v).le

theorem interval_eventually {t : ℝ} (ht : t ∈ q.window) :
    ∀ᶠ s in 𝓝[Iic (0 : ℝ)] t, s ∈ Icc q.u q.v := by
  have hn : ∀ᶠ s in 𝓝 t, s ∈ q.window := q.window_open.mem_nhds ht
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs0
  exact q.mem_interval hs hs0

/-- Entire actual open arc domain positively realized in one fixed maxGeo. -/
structure Realization (p₀ : X) (v₀ : E) where
  scale : ℝ
  offset : ℝ
  positive : 0 < scale
  into : ∀ r ∈ Ioo (-q.κ) (1 + q.κ),
    scale * r + offset ∈ S.maxDom p₀ v₀ 0 ∧
      q.γ r = S.maxGeo p₀ v₀ 0 (scale * r + offset)

namespace Realization
variable {q} {p₀ : X} {v₀ : E} (R : q.Realization p₀ v₀)

def scalar : ℝ → ℝ := fun s => R.scale * q.θ s + R.offset

theorem continuous : ContinuousOn R.scalar (Icc q.u q.v) :=
  (continuousOn_const.mul q.cont).add continuousOn_const

theorem strictMono : StrictMonoOn R.scalar (Icc q.u q.v) := by
  intro s hs t ht hst
  dsimp only [scalar]
  linarith [mul_lt_mul_of_pos_left (q.mono hs ht hst) R.positive]

theorem trace {s : ℝ} (hs : s ∈ Icc q.u q.v) :
    R.scalar s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (R.scalar s) := by
  have hr := (q.graph s hs).1
  have hrI : q.θ s ∈ Ioo (-q.κ) (1 + q.κ) := by
    constructor <;> linarith [q.κ_pos, hr.1, hr.2]
  exact ⟨(R.into _ hrI).1, (q.graph s hs).2.trans (R.into _ hrI).2⟩
end Realization

/-- Derive overlap transport and an original-parameter germ in the same
fixed maximal geodesic; no compatibility premise is supplied. -/
theorem transport {q₁ q₂ : C2BoundaryArcChart S A c} {p₀ : X} {v₀ : E}
    (R₁ : q₁.Realization p₀ v₀) {t : ℝ} (ht0 : t ≤ 0)
    (ht₁ : t ∈ q₁.window) (ht₂ : t ∈ q₂.window) :
    ∃ R₂ : q₂.Realization p₀ v₀,
      R₁.scalar =ᶠ[𝓝[Iic (0 : ℝ)] t] R₂.scalar := by
  let a := max q₁.u q₂.u
  let b := min q₁.v q₂.v
  have htI₁ := q₁.mem_interval ht₁ ht0
  have htI₂ := q₂.mem_interval ht₂ ht0
  have hab : a < b := (max_lt ht₁.1 ht₂.1).trans_le (le_min htI₁.2 htI₂.2)
  have hsub₁ : Icc a b ⊆ Icc q₁.u q₁.v := fun s hs =>
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hsub₂ : Icc a b ⊆ Icc q₂.u q₂.v := fun s hs =>
    ⟨(le_max_right _ _).trans hs.1, hs.2.trans (min_le_right _ _)⟩
  have hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A) := by
    intro s hs
    rw [(q₁.graph s (hsub₁ hs)).2]
    exact q₁.boundary ⟨q₁.θ s, (q₁.graph s (hsub₁ hs)).1, rfl⟩
  obtain ⟨α, β, hα, hinto, heq⟩ := c2_boundary_null_arc_extend_maxGeo hab q₁.κ_pos q₂.κ_pos
    q₁.geo q₂.geo q₁.causal q₂.causal (q₁.cont.mono hsub₁) (q₁.mono.mono hsub₁)
    (q₂.cont.mono hsub₂) (q₂.mono.mono hsub₂)
    (fun s hs => q₁.graph s (hsub₁ hs)) hfront R₁.positive R₁.into
    (fun s hs => q₂.graph s (hsub₂ hs))
  let R₂ : q₂.Realization p₀ v₀ := ⟨α, β, hα, hinto⟩
  refine ⟨R₂, ?_⟩
  filter_upwards [q₁.interval_eventually ht₁, q₂.interval_eventually ht₂] with s hs₁ hs₂
  exact heq ⟨max_le hs₁.1 hs₂.1, le_min hs₁.2 hs₂.2⟩
end C2BoundaryArcChart

/-- A genuine local chart cover is an actual consequence of the original
past boundary causal ray, including its final parameter 0. -/
theorem c2_boundary_arc_chart_cover
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∀ t ≤ 0, ∃ q : C2BoundaryArcChart S A c, t ∈ q.window := by
  intro t ht
  obtain ⟨u, v, hut, htv, hv0, htv', κ, γ, θ, hκ, huv, hcont, hmono, hθu, hθv,
    hgraph, himage, hgeo, hcc, hnull, hbound⟩ := c2_past_boundary_local_null_arcs hray hfront t ht
  let q : C2BoundaryArcChart S A c :=
    ⟨u, v, κ, γ, θ, hκ, huv, hv0, hcont, hmono, hgraph, hgeo, hcc, hnull, hbound⟩
  refine ⟨q, hut, ?_⟩
  by_cases hv : v = 0
  · change t < if v = 0 then 1 else v
    simpa only [if_pos hv] using (show t < 1 by linarith)
  · change t < if v = 0 then 1 else v
    rw [if_neg hv]
    exact htv' (htv.trans_lt (lt_of_le_of_ne hv0 hv))

/-- Actual scalar pasting, with both endpoint germs. The equality germ at
the join also handles repeated subdivision nodes. -/
private theorem scalar_paste {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hb0 : b ≤ 0)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g (Icc m b))
    (hmf : StrictMonoOn f (Icc a m)) (hmg : StrictMonoOn g (Icc m b))
    (hfg : f =ᶠ[𝓝[Iic (0 : ℝ)] m] g) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc a b) ∧ StrictMonoOn h (Icc a b) ∧
      EqOn h f (Icc a m) ∧ EqOn h g (Icc m b) ∧
      h =ᶠ[𝓝[Iic (0 : ℝ)] a] f ∧ h =ᶠ[𝓝[Iic (0 : ℝ)] b] g := by
  let h : ℝ → ℝ := fun s => if s ≤ m then f s else g s
  have hfm : f m = g m := hfg.eq_of_nhdsWithin (hmb.trans hb0)
  have hleft : EqOn h f (Icc a m) := fun s hs => if_pos hs.2
  have hright : EqOn h g (Icc m b) := by
    intro s hs
    by_cases hsm : s ≤ m
    · have hsm' : s = m := le_antisymm hsm hs.1
      subst s
      exact (if_pos le_rfl).trans hfm
    · exact if_neg hsm
  have hcontL := hf.congr hleft
  have hcontR := hg.congr hright
  have hmonoL : StrictMonoOn h (Icc a m) := by
    intro s hs t ht hst
    rw [hleft hs, hleft ht]
    exact hmf hs ht hst
  have hmonoR : StrictMonoOn h (Icc m b) := by
    intro s hs t ht hst
    rw [hright hs, hright ht]
    exact hmg hs ht hst
  refine ⟨h, ?_, ?_, hleft, hright, ?_, ?_⟩
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hmonoL.union hmonoR (isGreatest_Icc ham) (isLeast_Icc hmb)
  · rcases ham.lt_or_eq with ham' | rfl
    · filter_upwards [(eventually_lt_nhds ham').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_pos hs.le
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · rfl
      · exact hs.symm
  · rcases hmb.lt_or_eq with hmb' | rfl
    · filter_upwards [(eventually_gt_nhds hmb').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_neg (not_le.mpr hs)
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · exact hs
      · rfl

/-- Finite compact development in one fixed actual maxGeo. The right local
realization is prescribed; the output supplies a realized left arc and
both scalar germs. The scalar itself is constructed by finite pasting. -/
theorem c2_boundary_compact_development
    (hcover : ∀ t ≤ 0, ∃ q : C2BoundaryArcChart S A c, t ∈ q.window)
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (hbq : b ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧ f =ᶠ[𝓝[Iic (0 : ℝ)] b] R.scalar := by
  classical
  let U (q : C2BoundaryArcChart S A c) : Set (Icc a b) := Subtype.val ⁻¹' q.window
  have hUopen : ∀ q, IsOpen (U q) := fun q => q.window_open.preimage continuous_subtype_val
  have hUcover : univ ⊆ ⋃ q, U q := by
    intro s hs
    obtain ⟨q, hq⟩ := hcover s (s.property.2.trans hb0)
    exact mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hUopen hUcover
  have hstart : (t 0 : ℝ) = a := ht0
  have hfinish : (t N : ℝ) = b := hN N le_rfl
  have hstep : ∀ n (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀),
      (t n : ℝ) ∈ q.window →
      ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
        a ∈ qL.window ∧ ContinuousOn f (Icc a (t n : ℝ)) ∧
        StrictMonoOn f (Icc a (t n : ℝ)) ∧
        (∀ s ∈ Icc a (t n : ℝ), f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
        f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧
        f =ᶠ[𝓝[Iic (0 : ℝ)] (t n : ℝ)] R.scalar := by
    intro n
    induction n with
    | zero =>
      intro q R hq
      rw [hstart] at hq ⊢
      refine ⟨R.scalar, q, R, hq, ?_, ?_, ?_, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
      · simpa only [Icc_self] using (continuousOn_singleton R.scalar a)
      · intro s hs r hr hsr
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        have hr' : r = a := by simpa only [Icc_self, mem_singleton_iff] using hr
        exact False.elim (by linarith)
      · intro s hs
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        subst s
        exact R.trace (q.mem_interval hq (hab.trans hb0))
    | succ n ih =>
      intro q R hq
      obtain ⟨qC, hC⟩ := hcell n
      have htn : (t n : ℝ) ≤ t (n + 1) := htmono (Nat.le_succ n)
      have hCleft : (t n : ℝ) ∈ qC.window := hC ⟨le_rfl, htmono (Nat.le_succ n)⟩
      have hCright : (t (n + 1) : ℝ) ∈ qC.window := hC ⟨htmono (Nat.le_succ n), le_rfl⟩
      obtain ⟨RC, hRC⟩ := C2BoundaryArcChart.transport R ((t (n + 1)).property.2.trans hb0) hq hCright
      obtain ⟨fL, qL, RL, haL, hfL, hmL, htraceL, hgermL, hgermM⟩ := ih qC RC hCleft
      have hsubC : Icc (t n : ℝ) (t (n + 1) : ℝ) ⊆ Icc qC.u qC.v := by
        intro s hs
        have hsab : s ∈ Icc a b :=
          ⟨(t n).property.1.trans hs.1, hs.2.trans (t (n + 1)).property.2⟩
        exact qC.mem_interval (hC (show (⟨s, hsab⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hs))
          (hsab.2.trans hb0)
      obtain ⟨f, hf, hm, heqL, heqC, hga, hgb⟩ := scalar_paste (t n).property.1 htn
        ((t (n + 1)).property.2.trans hb0) hfL (RC.continuous.mono hsubC)
        hmL (RC.strictMono.mono hsubC) hgermM
      refine ⟨f, qL, RL, haL, hf, hm, ?_, hga.trans hgermL, hgb.trans hRC.symm⟩
      intro s hs
      by_cases hsm : s ≤ (t n : ℝ)
      · rw [heqL ⟨hs.1, hsm⟩]
        exact htraceL s ⟨hs.1, hsm⟩
      · rw [heqC ⟨(not_le.mp hsm).le, hs.2⟩]
        exact RC.trace (hsubC ⟨(not_le.mp hsm).le, hs.2⟩)
  simpa only [hfinish] using hstep N q R (by simpa only [hfinish] using hbq)

/-- Actual-ray consumer: the local cover is proved internally, with no
additional geodesicity or parameter differentiability assumption. -/
theorem c2_past_boundary_compact_development
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (hbq : b ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧ f =ᶠ[𝓝[Iic (0 : ℝ)] b] R.scalar :=
  c2_boundary_compact_development (c2_boundary_arc_chart_cover hray hfront) hab hb0 q R hbq

/-- Initialize the right endpoint from an actual local arc and construct a
compact scalar with endpoint value zero. No realized arc is an input here. -/
theorem exists_c2_past_boundary_compact_development
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) :
    ∃ (v₀ : E) (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c)
      (RL : qL.Realization (c b) v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧ f b = 0 ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom (c b) v₀ 0 ∧ c s = S.maxGeo (c b) v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar := by
  obtain ⟨q, hbq⟩ := c2_boundary_arc_chart_cover hray hfront b hb0
  have hbI := q.mem_interval hbq hb0
  have hr := (q.graph b hbI).1
  have hrI : q.θ b ∈ Ioo (-q.κ) (1 + q.κ) := by
    constructor <;> linarith [q.κ_pos, hr.1, hr.2]
  let v₀ := vel (E := E) q.γ (q.θ b)
  have hinit := c2_geodesic_into_maxGeo q.geo hrI
  rw [← (q.graph b hbI).2] at hinit
  have hinto : ∀ r ∈ Ioo (-q.κ) (1 + q.κ),
      1 * r + -q.θ b ∈ S.maxDom (c b) v₀ 0 ∧
        q.γ r = S.maxGeo (c b) v₀ 0 (1 * r + -q.θ b) := by
    simpa only [one_mul, sub_eq_add_neg] using hinit
  let R : q.Realization (c b) v₀ := ⟨1, -q.θ b, zero_lt_one, hinto⟩
  obtain ⟨f, qL, RL, haL, hf, hm, htrace, hleft, hright⟩ :=
    c2_past_boundary_compact_development hray hfront hab hb0 q R hbq
  refine ⟨v₀, f, qL, RL, haL, hf, hm, ?_, htrace, hleft⟩
  have heq := hright.eq_of_nhdsWithin hb0
  simpa only [C2BoundaryArcChart.Realization.scalar, R, one_mul, add_neg_cancel] using heq

end LorentzSpacetimeC2
end SingularityLab.Geometry
