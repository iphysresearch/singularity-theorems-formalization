import SingularityLab.Geometry.C2SmoothArcChronology
import SingularityLab.Geometry.C2FiniteAtlasSubdivision

/-!
Real finite-PW smoothing consumer. The imported module proves the actual strong C-infinity arc, one-chart
constructor and nonzero-velocity transitivity; no smoothing/transitivity field
or provider is an input here.

Every actual C1 piece is subdivided along its OWN actual atlas source cover.
Every cell's actual image remains in the original open G, and the one-chart
constructor builds a genuine extended smooth arc. Finitely many such arcs are
composed by the actual smooth-arc transitivity theorem. PWC2 leaf EqOn is used
with the correct endpoint direction; original c is not assumed identical to σ.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- NONEMPTY finite chain of actual smooth arcs. There is deliberately no
fake reflexive timelike base case: induction starts with the first real edge. -/
theorem c2_smoothArcChronIn_of_fin_cells {G : Set X} (hG : IsOpen G) {N : ℕ}
    (x : Fin (N + 2) → X)
    (hedge : ∀ i : Fin (N + 1), S.C2SmoothArcChronIn G (x i.castSucc) (x i.succ)) :
    S.C2SmoothArcChronIn G (x 0) (x (Fin.last (N + 1))) := by
  have hchain : ∀ j : Fin (N + 1), S.C2SmoothArcChronIn G (x 0) (x j.succ) := by
    intro j
    refine Fin.induction ?_ (fun i ih => ?_) j
    · exact hedge 0
    · exact ih.trans (hedge i.succ) hG
  exact hchain (Fin.last N)

/-- For EACH real C1 leaf, construct its genuine finite atlas subdivision and
true extended C-infinity arcs, then consume proved smooth transitivity. -/
theorem TLPiece.smoothArcChronIn {σ : ℝ → X} {a b : ℝ}
    (hσ : S.TLPiece σ a b) {G : Set X} (hG : IsOpen G)
    (him : ∀ t ∈ Icc a b, σ t ∈ G) :
    S.C2SmoothArcChronIn G (σ a) (σ b) := by
  classical
  obtain ⟨N, t, e, hN, ht0, htN, htmono, hcell⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) hσ.1 hσ.continuousOn
  have hsub : ∀ i : Fin N, Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro i r hr
    constructor
    · rw [← ht0]
      exact (htmono.monotone (show (0 : Fin (N + 1)) ≤ i.castSucc from bot_le)).trans hr.1
    · rw [← htN]
      exact hr.2.trans (htmono.monotone (Fin.le_last i.succ))
  have harc : ∀ i : Fin N,
      S.C2SmoothArcChronIn G (σ (t i.castSucc)) (σ (t i.succ)) := by
    intro i
    have hpiece : S.TLPiece σ (t i.castSucc) (t i.succ) :=
      ⟨htmono i.castSucc_lt_succ, fun r hr => hσ.2 r (hsub i hr)⟩
    exact hpiece.smoothArcChronIn_of_chart (hcell i).1 (hcell i).2 hG
      (fun r hr => him r (hsub i hr))
  obtain ⟨M, hNM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  subst N
  have hends := c2_smoothArcChronIn_of_fin_cells (S := S) hG
    (fun j : Fin (M + 2) => σ (t j)) harc
  simpa only [ht0, htN] using hends

/-- All original finite-PW timelike curves, arbitrary whole-image open G,
and exact original endpoints. No assumed C-infinity connector is a premise. -/
theorem IsPWFutureTimelikeC2.smoothArcChronIn {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureTimelikeC2 c a b) {G : Set X} (hG : IsOpen G)
    (him : ∀ t ∈ Icc a b, c t ∈ G) :
    S.C2SmoothArcChronIn G (c a) (c b) := by
  change PWC2 (fun σ s t => S.TLPiece σ s t) c a b at hc
  revert him
  induction hc with
  | @piece a b σ hσ heq =>
      intro him
      have himσ : ∀ t ∈ Icc a b, σ t ∈ G := by
        intro t ht
        rw [← heq ht]
        exact him t ht
      have h := hσ.smoothArcChronIn hG himσ
      rw [← heq ⟨le_rfl, hσ.1.le⟩, ← heq ⟨hσ.1.le, le_rfl⟩] at h
      exact h
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
      intro him
      have hab : a < b := h₁.lt (fun _ _ _ h => h.1)
      have hbd : b < d := h₂.lt (fun _ _ _ h => h.1)
      exact (ih₁ (fun t ht => him t ⟨ht.1, ht.2.trans hbd.le⟩)).trans
        (ih₂ (fun t ht => him t ⟨hab.le.trans ht.1, ht.2⟩)) hG

/-- The actual strong smooth witness can be forgotten to the primary genuine
C-infinity timelike connector. Endpoints and WHOLE G are still exact. -/
theorem IsPWFutureTimelikeC2.smoothChronIn {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureTimelikeC2 c a b) {G : Set X} (hG : IsOpen G)
    (him : ∀ t ∈ Icc a b, c t ∈ G) : S.C2SmoothChronIn G (c a) (c b) :=
  (hc.smoothArcChronIn hG him).smoothChronIn

theorem ChronIn.smoothArcChronIn {G : Set X} (hG : IsOpen G) {x y : X}
    (hxy : S.ChronIn G x y) : S.C2SmoothArcChronIn G x y := by
  obtain ⟨c, a, b, hc, hca, hcb, him⟩ := hxy
  have h := hc.smoothArcChronIn hG him
  rwa [hca, hcb] at h

theorem ChronIn.smoothChronIn {G : Set X} (hG : IsOpen G) {x y : X}
    (hxy : S.ChronIn G x y) : S.C2SmoothChronIn G x y :=
  (hxy.smoothArcChronIn hG).smoothChronIn

/-- Endpoint chronology dictionary after ACTUAL finite smoothing. -/
theorem c2_smoothChronIn_iff_chronIn {G : Set X} (hG : IsOpen G) (x y : X) :
    S.C2SmoothChronIn G x y ↔ S.ChronIn G x y :=
  ⟨C2SmoothChronIn.chronIn, ChronIn.smoothChronIn hG⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
