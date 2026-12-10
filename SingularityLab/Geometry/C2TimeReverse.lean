import SingularityLab.Geometry.SG40Spec
import SingularityLab.Geometry.C2StrongCausalBase

/-! Actual time orientation reversal, actual finite piecewise
causal/timelike reversal, actual geodesic and maximal-domain reversal. No smooth spacetime
cast and no time-reversal provider. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem PWC2.reverse_c2 {Q Q' : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ}
    (hQ : ∀ {σ s t}, Q σ s t → Q' (fun u => σ (-u)) (-t) (-s))
    (h : PWC2 Q c a b) : PWC2 Q' (fun u => c (-u)) (-b) (-a) := by
  induction h with
  | piece σ hσ heq =>
    apply PWC2.piece (fun u => σ (-u)) (hQ hσ)
    intro u hu
    exact heq ⟨by linarith [hu.2], by linarith [hu.1]⟩
  | trans h₁ h₂ ih₁ ih₂ => exact PWC2.trans ih₂ ih₁

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_vel_comp_neg (γ : ℝ → X) (t : ℝ) :
    vel (E := E) (fun u => γ (-u)) t = -vel γ (-t) := by
  simpa only [neg_one_mul, zero_add, add_zero, neg_one_smul] using
    vel_comp_affine_local γ (-1) 0 t

theorem revC2_revC2 (S : LorentzSpacetimeC2 E X) : revC2 (revC2 S) = S := by
  cases S
  simp only [revC2, neg_neg]

theorem revC2_isFutureVecC2 {x : X} {v : E} :
    (revC2 S).IsFutureVecC2 x (-v) ↔ S.IsFutureVecC2 x v := by
  change (S.met x).g (chartAt E x x) (-S.timeVecC2 x) (-v) < 0 ↔
    (S.met x).g (chartAt E x x) (S.timeVecC2 x) v < 0
  simp only [map_neg, _root_.neg_apply, neg_neg]

theorem revC2_cone_neg {x : X} {v : E} (h : S.C2ConeAt x v) :
    (revC2 S).C2ConeAt x (-v) := by
  refine ⟨neg_ne_zero.mpr h.1, ?_, revC2_isFutureVecC2.mpr h.2.2⟩
  change (S.met x).g (chartAt E x x) (-v) (-v) ≤ 0
  simpa only [map_neg, _root_.neg_apply, neg_neg] using h.2.1

theorem CCPiece.reverse_c2 {γ : ℝ → X} {a b : ℝ} (h : S.CCPiece γ a b) :
    (revC2 S).CCPiece (fun u => γ (-u)) (-b) (-a) := by
  refine ⟨by linarith [h.1], ?_⟩
  intro t ht
  have hs : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hh := h.2 (-t) hs
  refine ⟨hh.1.comp (f := fun u : ℝ => -u) continuous_neg.continuousAt,
    hh.2.1.comp t (contDiffAt_id.neg), ?_, ?_, ?_⟩
  · rw [c2_vel_comp_neg]
    exact neg_ne_zero.mpr hh.2.2.1
  · change (S.met (γ (-t))).g (chartAt E (γ (-t)) (γ (-t)))
      (vel (fun u => γ (-u)) t) (vel (fun u => γ (-u)) t) ≤ 0
    simp only [c2_vel_comp_neg, map_neg, _root_.neg_apply, neg_neg]
    exact hh.2.2.2.1
  · rw [c2_vel_comp_neg]
    exact revC2_isFutureVecC2.mpr hh.2.2.2.2

theorem TLPiece.reverse_c2 {γ : ℝ → X} {a b : ℝ} (h : S.TLPiece γ a b) :
    (revC2 S).TLPiece (fun u => γ (-u)) (-b) (-a) := by
  refine ⟨by linarith [h.1], ?_⟩
  intro t ht
  have hs : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hh := h.2 (-t) hs
  refine ⟨hh.1.comp (f := fun u : ℝ => -u) continuous_neg.continuousAt,
    hh.2.1.comp t (contDiffAt_id.neg), ?_, ?_⟩
  · change (S.met (γ (-t))).g (chartAt E (γ (-t)) (γ (-t)))
      (vel (fun u => γ (-u)) t) (vel (fun u => γ (-u)) t) < 0
    simp only [c2_vel_comp_neg, map_neg, _root_.neg_apply, neg_neg]
    exact hh.2.2.1
  · rw [c2_vel_comp_neg]
    exact revC2_isFutureVecC2.mpr hh.2.2.2

theorem IsPWFutureCausalC2.reverse_c2 {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) :
    (revC2 S).IsPWFutureCausalC2 (fun u => c (-u)) (-b) (-a) :=
  PWC2.reverse_c2 (fun hσ => CCPiece.reverse_c2 hσ) h

theorem IsPWFutureTimelikeC2.reverse_c2 {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) :
    (revC2 S).IsPWFutureTimelikeC2 (fun u => c (-u)) (-b) (-a) :=
  PWC2.reverse_c2 (fun hσ => TLPiece.reverse_c2 hσ) h

theorem c2ChronIn_reverse {R : Set X} {x y : X} (h : S.ChronIn R x y) :
    (revC2 S).ChronIn R y x := by
  obtain ⟨c, a, b, hc, hca, hcb, hR⟩ := h
  refine ⟨fun u => c (-u), -b, -a, hc.reverse_c2,
    by simpa only [neg_neg] using hcb, by simpa only [neg_neg] using hca, ?_⟩
  intro t ht
  exact hR (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem c2CausIn_reverse {R : Set X} {x y : X} (h : S.CausIn R x y) :
    (revC2 S).CausIn R y x := by
  rcases h with h | ⟨c, a, b, hc, hca, hcb, hR⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨fun u => c (-u), -b, -a, hc.reverse_c2,
      by simpa only [neg_neg] using hcb, by simpa only [neg_neg] using hca,
      fun t ht => hR (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

theorem revC2_chronIn {R : Set X} {x y : X} :
    (revC2 S).ChronIn R x y ↔ S.ChronIn R y x := by
  constructor
  · intro h
    simpa only [revC2_revC2] using c2ChronIn_reverse h
  · exact c2ChronIn_reverse

theorem revC2_causIn {R : Set X} {x y : X} :
    (revC2 S).CausIn R x y ↔ S.CausIn R y x := by
  constructor
  · intro h
    simpa only [revC2_revC2] using c2CausIn_reverse h
  · exact c2CausIn_reverse

theorem revC2_chron {x y : X} :
    (revC2 S).C2Chron x y ↔ S.C2Chron y x := revC2_chronIn

theorem revC2_caus {x y : X} :
    (revC2 S).C2Caus x y ↔ S.C2Caus y x := revC2_causIn

theorem revC2_isChronological : (revC2 S).C2IsChronological ↔ S.C2IsChronological := by
  constructor
  · intro h x hxx
    exact h x (revC2_chron.mpr hxx)
  · intro h x hxx
    exact h x (revC2_chron.mp hxx)

theorem revC2_jbar {x y : X} : (x, y) ∈ (revC2 S).C2JBar ↔ (y, x) ∈ S.C2JBar := by
  have h1 : (revC2 S).C2JBar = (Homeomorph.prodComm X X) ⁻¹' S.C2JBar := by
    simp only [C2JBar]
    rw [Homeomorph.preimage_closure]
    congr 1
    ext q
    change (revC2 S).C2Caus q.1 q.2 ↔ S.C2Caus q.2 q.1
    exact revC2_caus
  rw [h1]
  rfl

theorem revC2_isSpacetimeGeodesic {γ : ℝ → X} {I : Set ℝ} :
    (revC2 S).IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I := Iff.rfl

theorem IsMaximalSpacetimeGeodesic.reverse_c2 {G : ℝ → X} {D : Set ℝ}
    (h : S.IsMaximalSpacetimeGeodesic G D) :
    (revC2 S).IsMaximalSpacetimeGeodesic (fun u => G (-u)) ((fun u => -u) ⁻¹' D) := by
  have hrev : ∀ {γ : ℝ → X} {I : Set ℝ}, S.IsSpacetimeGeodesic γ I →
      S.IsSpacetimeGeodesic (fun u => γ (-u)) ((fun u => -u) ⁻¹' I) := by
    intro γ I hγ
    simpa only [neg_one_mul] using hγ.comp_mul (by norm_num : (-1 : ℝ) ≠ 0)
  refine ⟨hrev h.1, fun γ' J hγ' hsub heq => ?_⟩
  have h1 := hrev (revC2_isSpacetimeGeodesic.mp hγ')
  have h2 : D ⊆ (fun u => -u) ⁻¹' J := fun u hu => hsub (by simpa only [mem_preimage, neg_neg] using hu)
  have h3 : EqOn G (fun u => γ' (-u)) D := fun u hu => by
    have h' := heq (show -u ∈ (fun u => -u) ⁻¹' D by simpa only [mem_preimage, neg_neg] using hu)
    simpa only [neg_neg] using h'
  have hsub' := h.2 _ _ h1 h2 h3
  intro u hu
  have h' := hsub' (show -u ∈ (fun u => -u) ⁻¹' J by simpa only [mem_preimage, neg_neg] using hu)
  simpa only [mem_preimage, neg_neg] using h'

theorem revC2_cone_vel {G : ℝ → X} {t : ℝ}
    (h : S.C2ConeAt (G (-t)) (vel G (-t))) :
    (revC2 S).C2ConeAt ((fun u => G (-u)) t) (vel (fun u => G (-u)) t) := by
  rw [c2_vel_comp_neg]
  exact revC2_cone_neg h

theorem revC2_null_vel {G : ℝ → X} {t : ℝ}
    (h : S.gA G (vel G) (vel G) (-t) = 0) :
    (revC2 S).gA (fun u => G (-u)) (vel (fun u => G (-u))) (vel (fun u => G (-u))) t = 0 := by
  change (S.met (G (-t))).g (chartAt E (G (-t)) (G (-t)))
    (vel (fun u => G (-u)) t) (vel (fun u => G (-u)) t) = 0
  simp only [c2_vel_comp_neg, map_neg, _root_.neg_apply, neg_neg]
  exact h

end LorentzSpacetimeC2
end SingularityLab.Geometry
