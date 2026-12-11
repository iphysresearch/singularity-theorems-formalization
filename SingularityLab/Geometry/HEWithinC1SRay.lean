import SingularityLab.Geometry.HEWithinC1Approximants
import SingularityLab.Geometry.RadialWarpNormalNoFutureEnd

/-!
Endpoint-robust intrinsic C1 S-ray layer.
Intended module: SingularityLab.Geometry.HEWithinC1SRay.
The first import is the intended name of the paired new notes module.
No upper-bound, approximation-density or S-ray field is supplied by a caller.
Actual fixed endpoints and the same whole-image ambient-open inf/sup remain.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

def HEWithinC1ContinuousConnectionLengths (ε : ℝ) (x y : GateCarrier ε) : Set ENNReal :=
  {l | (x = y ∧ l = 0) ∨ ∃ (c : ℝ → GateCarrier ε) (a b : ℝ),
    a < b ∧ ContinuousOn c (Icc a b) ∧ c a = x ∧ c b = y ∧
      l = HEWithinC1EnvelopeLength ε c a b}

def HEWithinC1ContinuousSDistance (ε : ℝ) (S : Set (GateCarrier ε))
    (y : GateCarrier ε) : ENNReal :=
  sSup (insert 0 {l | ∃ x ∈ S, l ∈ HEWithinC1ContinuousConnectionLengths ε x y})

/-- Every literal continuous causal trace is in this superclass simply
by its actual continuity; its possibly bad parameter is not differentiated. -/
theorem heWithinC1ContinuousTrace_is_comparison (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn c (Icc a b)) :
    HEWithinC1EnvelopeLength ε c a b ∈
      HEWithinC1ContinuousConnectionLengths ε (c a) (c b) :=
  Or.inr ⟨c, a, b, hab, hc, rfl, rfl, rfl⟩

theorem heWithinC1Timelike_is_continuous_comparison (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε c a b) :
    HEWithinC1EnvelopeLength ε c a b ∈
      HEWithinC1ContinuousConnectionLengths ε (c a) (c b) :=
  heWithinC1ContinuousTrace_is_comparison ε h.lt h.continuousOn

/-- This upper bound holds for ALL traces, without even assuming their
continuity. Intrinsic-C1 approximant estimates were proved from actual AC. -/
theorem heWithinC1EnvelopeLength_wholeSlice_bound (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hstart : c a ∈ (gateEmbeddedUnitSlice ε).carrier)
    (hend : c b = positiveNormalHalf ε hε s) :
    HEWithinC1EnvelopeLength ε c a b ≤ ENNReal.ofReal s := by
  have hx : cosmicTime (c a : E4) = 0 := by
    change radiusSquare (c a : E4) = 1 at hstart
    simp [cosmicTime, hstart]
  have hsI : s ∈ positiveNormalDomain := by
    change -normalEta < s
    linarith [normalEta_pos]
  have hbnd := heWithinC1EnvelopeLength_le_clock ε c a b
  rw [hend, positiveNormalHalf_clock ε hε hsI, hx, sub_zero] at hbnd
  exact hbnd

theorem heWithinC1ContinuousConnectionLengths_wholeSlice_bound
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s)
    {x : GateCarrier ε} (hx : x ∈ (gateEmbeddedUnitSlice ε).carrier)
    {l : ENNReal}
    (hl : l ∈ HEWithinC1ContinuousConnectionLengths ε x (positiveNormalHalf ε hε s)) :
    l ≤ ENNReal.ofReal s := by
  rcases hl with ⟨_, rfl⟩ | ⟨c, a, b, _, _, ha, hb, rfl⟩
  · exact bot_le
  · have hca : c a ∈ (gateEmbeddedUnitSlice ε).carrier := by rwa [ha]
    exact heWithinC1EnvelopeLength_wholeSlice_bound ε hε hs hca hb

/-- The lower-bound member is the actual smooth future unit normal;
it belongs even to the old IsPiece subclass, hence to the new class. -/
theorem positiveNormalHalf_heWithinC1Continuous_comparison (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ∈ HEWithinC1ContinuousConnectionLengths ε
      (positiveNormalHalf ε hε 0) (positiveNormalHalf ε hε s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact Or.inl ⟨rfl, by simp⟩
  · have hm := heWithinC1Timelike_is_continuous_comparison ε
      (positiveNormalHalf_heWithinC1Piece ε hε hpos)
    rwa [positiveNormalHalf_heWithinC1EnvelopeLength ε hε hpos.le] at hm

theorem positiveNormalHalf_heWithinC1Continuous_S_distance
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    HEWithinC1ContinuousSDistance ε (gateEmbeddedUnitSlice ε).carrier
      (positiveNormalHalf ε hε s) = ENNReal.ofReal s := by
  apply le_antisymm
  · apply sSup_le
    intro l hl
    rcases mem_insert_iff.mp hl with rfl | ⟨x, hx, hl⟩
    · exact bot_le
    · exact heWithinC1ContinuousConnectionLengths_wholeSlice_bound ε hε hs hx hl
  · apply le_sSup
    apply mem_insert_of_mem
    exact ⟨positiveNormalHalf ε hε 0, positiveNormalHalf_initial_mem ε hε,
      positiveNormalHalf_heWithinC1Continuous_comparison ε hε hs⟩

/-- Old two-sided-C1 and larger intrinsic-C1 envelope conventions agree
on the actual maximizing normal. No equality for arbitrary traces is claimed. -/
theorem positiveNormalHalf_old_and_withinC1_envelopes (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) :
    HEEnvelopeLength ε (positiveNormalHalf ε hε) 0 s = ENNReal.ofReal s ∧
      HEWithinC1EnvelopeLength ε (positiveNormalHalf ε hε) 0 s = ENNReal.ofReal s :=
  ⟨positiveNormalHalf_heEnvelopeLength ε hε hs,
    positiveNormalHalf_heWithinC1EnvelopeLength ε hε hs⟩

/-- The SAME actual maximal extension G/D is consumed, without a new
choice and without D=R. All competing traces use fixed actual endpoints
and may start anywhere on the same whole S3. -/
theorem positiveNormalHalf_same_extension_heWithinC1_SRay
    (ε : ℝ) (hε : 0 < ε) (G : ℝ → GateCarrier ε) (D : Set ℝ)
    (hmax : (gateSpacetime ε).toC2.IsMaximalSpacetimeGeodesic G D)
    (hsub : positiveNormalDomain ⊆ D)
    (heq : EqOn (positiveNormalHalf ε hε) G positiveNormalDomain) :
    (gateSpacetime ε).toC2.IsMaximalSpacetimeGeodesic G D ∧
    (¬ ∃ p : GateCarrier ε, Tendsto (fun t : D => G (t : ℝ)) atTop (𝓝 p)) ∧
    (∀ s ≥ 0, s ∈ D ∧
      (gateSpacetime ε).properTime G 0 s = s ∧
      HEWithinC1EnvelopeLength ε G 0 s = ENNReal.ofReal s ∧
      (∀ (c : ℝ → GateCarrier ε) (a b : ℝ), ContinuousOn c (Icc a b) →
        c a ∈ (gateEmbeddedUnitSlice ε).carrier → c b = G s →
        HEWithinC1EnvelopeLength ε c a b ≤ ENNReal.ofReal s) ∧
      HEWithinC1ContinuousSDistance ε (gateEmbeddedUnitSlice ε).carrier (G s) =
        ENNReal.ofReal s) := by
  refine ⟨hmax, positiveNormalHalf_noFutureEnd_of_same_extension ε hε G D hsub heq, ?_⟩
  intro s hs
  have hI : ∀ t : ℝ, 0 ≤ t → t ∈ positiveNormalDomain := by
    intro t ht
    change -normalEta < t
    linarith [normalEta_pos]
  have hGS : G s = positiveNormalHalf ε hε s := (heq (hI s hs)).symm
  have hG0 : G 0 = positiveNormalHalf ε hε 0 :=
    (heq positiveNormalDomain_zero).symm
  have himage : G '' Icc (0 : ℝ) s = positiveNormalHalf ε hε '' Icc 0 s := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, heq (hI t ht.1)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (heq (hI t ht.1)).symm⟩
  refine ⟨hsub (hI s hs), ?_, ?_, ?_, ?_⟩
  · rw [(gateSpacetime ε).properTime_congr hs
      (fun t ht => (heq (hI t ht.1)).symm), positiveNormalHalf_properTime ε hε hs]
  · rw [heWithinC1EnvelopeLength_eq_of_same_trace ε himage hG0 hGS]
    exact positiveNormalHalf_heWithinC1EnvelopeLength ε hε hs
  · intro c a b _ hstart hend
    exact heWithinC1EnvelopeLength_wholeSlice_bound ε hε hs hstart (hend.trans hGS)
  · rw [hGS]
    exact positiveNormalHalf_heWithinC1Continuous_S_distance ε hε hs

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
