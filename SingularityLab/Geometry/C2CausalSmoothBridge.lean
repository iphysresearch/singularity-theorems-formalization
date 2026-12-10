import SingularityLab.Geometry.C2SpacetimeBridge
import SingularityLab.Geometry.C2HPDefs
import SingularityLab.Geometry.CausalSets

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- Transfer the two independent finite-piece skeletons by actual constructors. -/
theorem pwc2_iff_pw_of_piece_iff
    {Q R : (ℝ → X) → ℝ → ℝ → Prop}
    (hQR : ∀ σ a b, Q σ a b ↔ R σ a b) (c : ℝ → X) (a b : ℝ) :
    PWC2 Q c a b ↔ PW R c a b := by
  constructor
  · intro h
    induction h with
    | piece σ hσ heq => exact PW.piece σ ((hQR _ _ _).mp hσ) heq
    | trans _ _ ih₁ ih₂ => exact PW.trans ih₁ ih₂
  · intro h
    induction h with
    | piece σ hσ heq => exact PWC2.piece σ ((hQR _ _ _).mpr hσ) heq
    | trans _ _ ih₁ ih₂ => exact PWC2.trans ih₁ ih₂

namespace LorentzSpacetime
variable (S : LorentzSpacetime E X)

/-- Only the actual metric/time-field point dictionary is definitionally equal. -/
theorem toC2_futureVec_iff (x : X) (v : E) :
    S.toC2.IsFutureVecC2 x v ↔ S.IsFutureVec x v := Iff.rfl

theorem toC2_timelikeVelocity_iff (σ : ℝ → X) (t : ℝ) :
    (S.toC2.gA σ (vel σ) (vel σ) t < 0 ∧
      S.toC2.IsFutureVecC2 (σ t) (vel σ t)) ↔ S.TCone (σ t) (vel σ t) := Iff.rfl

theorem toC2_causalVelocity_iff (σ : ℝ → X) (t : ℝ) :
    (vel (E := E) σ t ≠ 0 ∧ S.toC2.gA σ (vel σ) (vel σ) t ≤ 0 ∧
      S.toC2.IsFutureVecC2 (σ t) (vel σ t)) ↔ S.CCone (σ t) (vel σ t) := Iff.rfl

/-- Same closed interval and same two-sided C1 condition; explicit regrouping. -/
theorem toC2_tlPiece_iff (σ : ℝ → X) (a b : ℝ) :
    S.toC2.TLPiece σ a b ↔ IsPiece S.TCone σ a b := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_, ?_⟩
    · intro t ht
      exact ⟨(h t ht).1, (h t ht).2.1⟩
    · intro t ht
      exact (S.toC2_timelikeVelocity_iff σ t).mp ⟨(h t ht).2.2.1, (h t ht).2.2.2⟩
  · intro h
    refine ⟨h.lt, ?_⟩
    intro t ht
    have hv := (S.toC2_timelikeVelocity_iff σ t).mpr (h.cone t ht)
    exact ⟨(h.c1 t ht).1, (h.c1 t ht).2, hv.1, hv.2⟩

theorem toC2_ccPiece_iff (σ : ℝ → X) (a b : ℝ) :
    S.toC2.CCPiece σ a b ↔ IsPiece S.CCone σ a b := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, ?_, ?_⟩
    · intro t ht
      exact ⟨(h t ht).1, (h t ht).2.1⟩
    · intro t ht
      exact (S.toC2_causalVelocity_iff σ t).mp (h t ht).2.2
  · intro h
    refine ⟨h.lt, ?_⟩
    intro t ht
    have hv := (S.toC2_causalVelocity_iff σ t).mpr (h.cone t ht)
    exact ⟨(h.c1 t ht).1, (h.c1 t ht).2, hv⟩

theorem toC2_isPWTimelike_iff (c : ℝ → X) (a b : ℝ) :
    S.toC2.IsPWFutureTimelikeC2 c a b ↔ S.IsTimelikeCurve c a b :=
  pwc2_iff_pw_of_piece_iff (fun σ s t => S.toC2_tlPiece_iff σ s t) c a b

theorem toC2_isPWCausal_iff (c : ℝ → X) (a b : ℝ) :
    S.toC2.IsPWFutureCausalC2 c a b ↔ S.IsCausalCurve c a b :=
  pwc2_iff_pw_of_piece_iff (fun σ s t => S.toC2_ccPiece_iff σ s t) c a b

/-- univ removes only the explicit range condition, not any curve condition. -/
theorem toC2_chronIn_univ_iff (x y : X) :
    S.toC2.ChronIn univ x y ↔ S.Chron x y := by
  constructor
  · rintro ⟨c, a, b, hc, hx, hy, _⟩
    exact ⟨c, a, b, (S.toC2_isPWTimelike_iff c a b).mp hc, hx, hy⟩
  · rintro ⟨c, a, b, hc, hx, hy⟩
    exact ⟨c, a, b, (S.toC2_isPWTimelike_iff c a b).mpr hc, hx, hy,
      fun _ _ => mem_univ _⟩

theorem toC2_c2Chron_iff (x y : X) : S.toC2.C2Chron x y ↔ S.Chron x y :=
  S.toC2_chronIn_univ_iff x y

theorem toC2_isChronological_iff :
    S.toC2.C2IsChronological ↔ S.IsChronological := by
  constructor
  · intro h x hx
    exact h x ((S.toC2_c2Chron_iff x x).mpr hx)
  · intro h x hx
    exact h x ((S.toC2_c2Chron_iff x x).mp hx)

end LorentzSpacetime
end SingularityLab.Geometry
