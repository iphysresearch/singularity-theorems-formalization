import SingularityLab.Geometry.C2HPCurveClassLocal
import SingularityLab.Geometry.C2UniformChartBall
import SingularityLab.Geometry.C2FiniteAtlasSubdivision
import SingularityLab.Geometry.C2CausalRelations

/-!
A continuous primary-HP limiting causal curve has
an ACTUAL finite piecewise-C1 causal connector with the same endpoints.
The connector is constructed through actual closed local log comparison and
a genuine finite subdivision of the compact parameter interval. The continuous
HP curve itself is NOT misidentified with a finite-PW trajectory.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology

/-- Genuine compact-interval subdivision subordinate to an arbitrary open cover
of the ACTUAL continuous curve. This is proved, not an assumed chart provider. -/
theorem c2_exists_strict_openCover_subdivision
    {X : Type*} [TopologicalSpace X] {ι : Type*}
    {γ : ℝ → X} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ t ∈ Icc a b, ∃ i, γ t ∈ U i) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (C : Fin N → ι),
      0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
        ∀ i : Fin N, ∀ r ∈ Icc (t i.castSucc) (t i.succ), γ r ∈ U (C i) := by
  classical
  let V (i : ι) : Set (Icc a b) := (fun r => γ r) ⁻¹' U i
  have hc : Continuous (fun r : Icc a b => γ r) :=
    continuousOn_iff_continuous_domRestrict.1 hγ
  have hV : ∀ i : ι, IsOpen (V i) := fun i => (hU i).preimage hc
  have hcoverV : (univ : Set (Icc a b)) ⊆ ⋃ i : ι, V i := by
    intro r _
    obtain ⟨i, hi⟩ := hcover r r.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV hcoverV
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
  have hcell : ∀ n : ℕ, ∃ i : ι, Icc (u n) (u (n + 1)) ⊆ V i := by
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
  refine ⟨N, t, fun i => C i.val, hN, hleft, hright, htmono, ?_⟩
  intro i r hr
  let r' : Icc a b := ⟨r, ⟨(u i.val).property.1.trans hr.1,
    hr.2.trans (u (i.val + 1)).property.2⟩⟩
  have hr' : r' ∈ Icc (u i.val) (u (i.val + 1)) := hr
  exact hC i.val hr'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Endpoint dictionary, PRIMARY footnote direction. Every compact subcurve of
the full continuous limiting class has an original finite-PW causal connector.
No SC/GH/causal completeness/limit-curve provider is an input. -/
theorem C2HPCausalCurveOn.caus {c : ℝ → X} {I : Set ℝ}
    (h : S.C2HPCausalCurveOn c I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    S.C2Caus (c a) (c b) := by
  classical
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨hclosed, hconn, hne, hc, happ⟩ := h
    let L : ∀ p : X, S.C2LocalChart p := fun p => Classical.choice (S.exists_c2LocalChart p)
    let V : X → Set X := fun p => (L p).OB ((L p).ri / 2)
    have hV : ∀ p : X, IsOpen (V p) := fun p => (L p).isOpen_OB _
    have hcover : ∀ r ∈ Icc a b, ∃ p : X, c r ∈ V p := by
      intro r hr
      refine ⟨c r, ?_⟩
      exact mem_of_mem_nhds ((L (c r)).OB_mem_nhds (half_pos (L (c r)).ri_pos))
    obtain ⟨N, t, C, hN, hta, htb, htmono, hcell⟩ :=
      c2_exists_strict_openCover_subdivision hab (hc.mono hsub) V hV hcover
    have hedge : ∀ i : Fin N, S.C2Caus (c (t i.castSucc)) (c (t i.succ)) := by
      intro i
      let p : X := C i
      let A : S.C2LocalChart p := L p
      let r : ℝ := A.ri / 2
      have hr : r < A.ri := half_lt_self A.ri_pos
      have hIsub : Icc (t i.castSucc) (t i.succ) ⊆ I := by
        intro u hu
        apply hsub
        constructor
        · rw [← hta]
          exact (htmono.monotone (show (0 : Fin (N + 1)) ≤ i.castSucc from bot_le)).trans hu.1
        · rw [← htb]
          exact hu.2.trans (htmono.monotone (Fin.le_last i.succ))
      have hlocal : S.CausIn (chartBallSet A.e (A.e p) A.ro)
          (c (t i.castSucc)) (c (t i.succ)) :=
        c2_local_causIn_of_hp_approx A.hcmp
          (C2ChartBall.isCompact_CB A.hcmp hr).isClosed
          (C2ChartBall.CB_sub_inner A.hcmp hr)
          (A.isOpen_OB r) (C2ChartBall.OB_sub_CB A.e p r)
          happ (htmono i.castSucc_lt_succ) hIsub (hcell i)
      rcases hlocal with hsame | ⟨σ, u, v, hσ, hσu, hσv, him⟩
      · exact Or.inl hsame
      · exact Or.inr ⟨σ, u, v, hσ, hσu, hσv, fun _ _ => mem_univ _⟩
    have hchain : ∀ j : Fin (N + 1), S.C2Caus (c (t 0)) (c (t j)) := by
      intro j
      refine Fin.induction (C2Caus.refl _) (fun i ih => ?_) j
      exact ih.trans (hedge i)
    have hends := hchain (Fin.last N)
    rwa [hta, htb] at hends
  · exact C2Caus.refl _

/-- A true compact-open limit therefore also has an actual finite-PW connector
with the same endpoints, by the PRIMARY neighborhood approximation theorem. -/
theorem C2HPCompactOpenCausalOn.caus {c : ℝ → X} {I : Set ℝ}
    (h : S.C2HPCompactOpenCausalOn c I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    S.C2Caus (c a) (c b) :=
  h.hpCausalCurveOn.caus hab hsub

end LorentzSpacetimeC2
end SingularityLab.Geometry
