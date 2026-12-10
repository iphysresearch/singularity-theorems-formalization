import SingularityLab.Geometry.C2CompactNullDevelopment
import Mathlib.Order.Fin.Basic

/-!
# Constructed strict finite subdivision in actual atlas charts
Actual finite STRICT subdivision subordinate to actual atlas source preimages.
The Lebesgue-number grid is constructed and cut off at its first terminal node.
Apply this separately on [0,τ], [τ,t₁], [t₁,b] to retain the original branch interfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open Set Filter Topology

/-- The positive-step clamped grid is strictly increasing before reaching its right endpoint. -/
theorem c2_addNSMul_lt_succ_of_lt_right {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) (n : ℕ)
    (ht : (Set.Icc.addNSMul hab d n : ℝ) < b) :
    (Set.Icc.addNSMul hab d n : ℝ) < (Set.Icc.addNSMul hab d (n + 1) : ℝ) := by
  have hform (m : ℕ) : (Set.Icc.addNSMul hab d m : ℝ) = min b (a + (m : ℝ) * d) := by
    rw [Set.Icc.addNSMul, Set.coe_projIcc]
    simp only [nsmul_eq_mul]
    exact max_eq_right (le_min hab (by nlinarith [mul_nonneg (Nat.cast_nonneg m) hd.le]))
  have hraw : a + (n : ℝ) * d < b := by
    by_contra h
    have hge := le_of_not_gt h
    rw [hform n, min_eq_left hge] at ht
    exact lt_irrefl _ ht
  rw [hform n, hform (n + 1), min_eq_right hraw.le]
  apply lt_min hraw
  push_cast
  linarith

variable {E : Type*} [NormedAddCommGroup E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- No fixed number of charts is assumed. Every closed cell of the constructed strict finite
partition is genuinely contained in one actual atlas chart source along this very curve. -/
theorem c2_exists_strict_atlas_subdivision {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (e : Fin N → OpenPartialHomeomorph X E),
      0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
        ∀ i : Fin N, e i ∈ atlas E X ∧
          ∀ r ∈ Icc (t i.castSucc) (t i.succ), γ r ∈ (e i).source := by
  classical
  let AtlasChart := {e : OpenPartialHomeomorph X E // e ∈ atlas E X}
  let U (e : AtlasChart) : Set (Icc a b) := (fun r => γ r) ⁻¹' e.val.source
  have hc : Continuous (fun r : Icc a b => γ r) :=
    continuousOn_iff_continuous_domRestrict.1 hγ
  have hU : ∀ e : AtlasChart, IsOpen (U e) := fun e => e.val.open_source.preimage hc
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ e : AtlasChart, U e := by
    intro r _
    refine mem_iUnion.2 ⟨⟨chartAt E (γ r), chart_mem_atlas E (γ r)⟩, ?_⟩
    exact mem_chart_source E (γ r)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  let u : ℕ → Icc a b := Set.Icc.addNSMul hab.le d
  have hleft : (u 0 : ℝ) = a := Set.Icc.addNSMul_zero (δ := d) hab.le
  have hexit : ∃ n : ℕ, (u n : ℝ) = b := by
    obtain ⟨m, hm⟩ := Set.Icc.addNSMul_eq_right hab.le hd
    exact ⟨m, hm m le_rfl⟩
  let N := Nat.find hexit
  have hright : (u N : ℝ) = b := Nat.find_spec hexit
  have hN : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    rw [hz, hleft] at hright
    exact hab.ne hright
  have hlt : ∀ n < N, (u n : ℝ) < b := by
    intro n hn
    exact lt_of_le_of_ne (u n).property.2 (Nat.find_min hexit hn)
  have hcell : ∀ n : ℕ, ∃ e : AtlasChart, Icc (u n) (u (n + 1)) ⊆ U e := by
    intro n
    obtain ⟨e, hsub⟩ := hball (u n) trivial
    refine ⟨e, fun r hr => ?_⟩
    exact hsub ((Set.Icc.abs_sub_addNSMul_le hab.le hd.le n hr).trans_lt (half_lt_self hδ))
  choose C hC using hcell
  let t : Fin (N + 1) → ℝ := fun i => (u i.val : ℝ)
  have htmono : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    exact c2_addNSMul_lt_succ_of_lt_right hab.le hd i.val (hlt i.val i.isLt)
  refine ⟨N, t, fun i => (C i.val).val, hN, hleft, hright, htmono, ?_⟩
  intro i
  refine ⟨(C i.val).property, fun r hr => ?_⟩
  let r' : Icc a b := ⟨r, ⟨(u i.val).property.1.trans hr.1,
    hr.2.trans (u (i.val + 1)).property.2⟩⟩
  have hr' : r' ∈ Icc (u i.val) (u (i.val + 1)) := hr
  exact hC i.val hr'

/- For actual γ : S.IsSpacetimeGeodesic γ I and [0,b]⊆I,
   hγ on each closed subinterval is `(fun t ht => (hG.continuousAt S (hsub ht)).continuousWithinAt)`.
   With 0<τ<t₁<b, invoke c2_exists_strict_atlas_subdivision three times on [0,τ], [τ,t₁], [t₁,b].
   Each output has positive finite N and strict cells, so β denominators are positive.
   Finite PW induction first concatenates cells inside each block, then PWC2.trans joins the
   three actual curves at τ and t₁. No global shared C¹ extension at either junction is needed.
-/

end SingularityLab.Geometry
