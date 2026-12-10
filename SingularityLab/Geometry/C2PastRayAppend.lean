import SingularityLab.Geometry.C2HorismosCausalWitness
import SingularityLab.Geometry.C2PastCausalRay

/-!
Actual finite PW suffixes appended to actual C² past causal
rays, retaining the original future orientation. NoPastEnd is the existing exact absence
of a topological past limit, not an affine-endpoint or chart-exit surrogate.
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

/-- A transparent actual curve function; its causal class is proved below. -/
noncomputable def c2AppendRay (κ : ℝ → X) (a b : ℝ) (c : ℝ → X) : ℝ → X :=
  fun t => if t ≤ a - b then c (t - (a - b)) else κ (t + b)

theorem c2AppendRay_of_le {κ c : ℝ → X} {a b t : ℝ} (ht : t ≤ a - b) :
    c2AppendRay κ a b c t = c (t - (a - b)) := by simp only [c2AppendRay, if_pos ht]

theorem c2AppendRay_of_lt {κ c : ℝ → X} {a b t : ℝ} (ht : a - b < t) :
    c2AppendRay κ a b c t = κ (t + b) := by simp only [c2AppendRay, if_neg (not_le.mpr ht)]

theorem c2AppendRay_zero {κ c : ℝ → X} {a b : ℝ} (hab : a < b) :
    c2AppendRay κ a b c 0 = κ b := by
  rw [c2AppendRay_of_lt (by linarith), zero_add]

namespace LorentzSpacetimeC2

theorem C2NoPastEnd.shift {c : ℝ → X} (h : C2NoPastEnd c) (s : ℝ) :
    C2NoPastEnd (fun t => c (t + s)) := by
  rintro ⟨p, hp⟩
  apply h
  refine ⟨p, ?_⟩
  have hlim := hp.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)
  simpa [Function.comp_def] using hlim

theorem C2NoPastEnd.append {c : ℝ → X} (hc : C2NoPastEnd c) (κ : ℝ → X) (a b : ℝ) :
    C2NoPastEnd (c2AppendRay κ a b c) := by
  rintro ⟨p, hp⟩
  apply hc
  refine ⟨p, ?_⟩
  have heq : c2AppendRay κ a b c =ᶠ[atBot] fun t => c (t - (a - b)) := by
    filter_upwards [eventually_le_atBot (a - b)] with t ht
    exact c2AppendRay_of_le ht
  have hlim := (hp.congr' heq).comp
    (tendsto_atBot_add_const_right atBot (a - b) tendsto_id)
  simpa [Function.comp_def] using hlim

variable {S : LorentzSpacetimeC2 E X}

theorem C2PastCausalRay.caus {c : ℝ → X} (hc : S.C2PastCausalRay c)
    {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) : S.C2Caus (c a) (c b) := by
  rcases hab.lt_or_eq with hab | rfl
  · have ha0 : a < 0 := hab.trans_le hb0
    exact (hc a ha0).caus_between ⟨le_rfl, ha0.le⟩ ⟨hab.le, hb0⟩ hab.le
  · exact C2Caus.refl _

theorem C2PastCausalRay.shift {c : ℝ → X} (hc : S.C2PastCausalRay c) {s : ℝ}
    (hs : s ≤ 0) : S.C2PastCausalRay (fun t => c (t + s)) := by
  intro a ha
  have hseg := (hc (a + s) (by linarith)).restrict le_rfl (by linarith : a + s < s) hs
  have h := hseg.comp_affine (l := 1) (m := s) one_pos
  simpa only [one_mul, div_one, add_sub_cancel_right, sub_self] using h

theorem C2PastCausalRay.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureCausalC2 κ a b) (hc : S.C2PastCausalRay c) (hj : κ a = c 0) :
    S.C2PastCausalRay (c2AppendRay κ a b c) := by
  have hab := hκ.lt (fun _ _ _ h => h.1)
  intro u hu
  have hκ' : S.IsPWFutureCausalC2 (fun t => κ (t + b)) (a - b) 0 := by
    simpa only [one_mul, div_one, sub_self] using hκ.comp_affine (l := 1) (m := b) one_pos
  have hright : EqOn (fun t => κ (t + b)) (c2AppendRay κ a b c) (Icc (a - b) 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      rw [c2AppendRay_of_le le_rfl, sub_self]
      change κ (a - b + b) = c 0
      rw [show a - b + b = a by ring]
      exact hj
    · rw [c2AppendRay_of_lt h]
  have hκapp : S.IsPWFutureCausalC2 (c2AppendRay κ a b c) (a - b) 0 :=
    PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hκ' hright
  rcases lt_or_ge u (a - b) with h | h
  · have hc' : S.IsPWFutureCausalC2 (fun t => c (t - (a - b))) u (a - b) := by
      have hseg := (hc (u - (a - b)) (by linarith)).comp_affine
        (l := 1) (m := -(a - b)) one_pos
      simp only [one_mul, div_one] at hseg
      rw [show u - (a - b) - -(a - b) = u by ring,
        show (0 : ℝ) - -(a - b) = a - b by ring] at hseg
      simpa only [sub_eq_add_neg] using hseg
    have hleft : EqOn (fun t => c (t - (a - b))) (c2AppendRay κ a b c) (Icc u (a - b)) :=
      fun t ht => (c2AppendRay_of_le ht.2).symm
    exact PWC2.trans
      (PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hc' hleft) hκapp
  · exact hκapp.restrict h hu le_rfl

end LorentzSpacetimeC2
end SingularityLab.Geometry
