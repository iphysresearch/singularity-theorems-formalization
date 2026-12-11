-- Promoted HE literal length candidate; scoped kernel acceptance is separate.
import SingularityLab.Geometry.RadialWarpHEEnvelopeLength
import SingularityLab.Geometry.RadialWarpNormalNoFutureEnd

/-!
Production HE length layer. Notes-only proof attempt, 2026-11-26. Root is sole compiler.
Intended promotion name: SingularityLab.Geometry.RadialWarpHEContinuousSRay.

The first import is the intended promotion name of the separately sealed HE
envelope draft. ALL continuous traces below is deliberately a SUPERCLASS of the
literal H&E continuous local-order causal traces. The upper bound does not
assume even continuity; actual same-carrier smooth timelike normal attainment
is separately proved from an actual C1 piece. Thus the literal subclass is
sandwiched without a reparametrization or a supplied length/S-ray field.

H&E excludes a nontrivial constant pause from its strict local-order definition.
The explicit reflexive zero case below concerns the distance convention at s=0;
it does not assert a constant map belongs to H&E's nondegenerate curve class.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

/-- A deliberately larger class of comparison LENGTHS than literal causal
traces: actual continuous maps with their actual H&E image-envelope length,
plus the explicit reflexive zero convention. No curve-class, distance bound,
or desired reparametrization is a field supplied by a caller. -/
def HEContinuousEnvelopeConnectionLengths (ε : ℝ) (x y : GateCarrier ε) : Set ENNReal :=
  {l | (x = y ∧ l = 0) ∨ ∃ (c : ℝ → GateCarrier ε) (a b : ℝ),
    a < b ∧ ContinuousOn c (Icc a b) ∧ c a = x ∧ c b = y ∧
      l = HEEnvelopeLength ε c a b}

def HEContinuousEnvelopeSDistance (ε : ℝ) (S : Set (GateCarrier ε))
    (y : GateCarrier ε) : ENNReal :=
  sSup (insert 0 {l | ∃ x ∈ S, l ∈ HEContinuousEnvelopeConnectionLengths ε x y})

/-- The required source dictionary's inclusion needs ONLY the original
continuous map property. It is a logical inclusion into a larger admissible
class, not an asserted equality with piecewise C1 trajectories. -/
theorem heContinuousTrace_is_comparison (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn c (Icc a b)) :
    HEEnvelopeLength ε c a b ∈
      HEContinuousEnvelopeConnectionLengths ε (c a) (c b) :=
  Or.inr ⟨c, a, b, hab, hc, rfl, rfl, rfl⟩

/-- The original H&E C1 timelike class has proved membership, using its
actual continuous representative and its ACTUAL envelope, not an imported
S-ray conclusion. In particular this applies to the selected smooth normal. -/
theorem heActualTimelike_is_continuous_comparison (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece (gateSpacetime ε).TCone c a b) :
    HEEnvelopeLength ε c a b ∈
      HEContinuousEnvelopeConnectionLengths ε (c a) (c b) :=
  heContinuousTrace_is_comparison ε h.lt h.continuousOn

/-- ALL traces from any point of the SAME whole S3 obey the clock bound,
without restriction to a domain of dependence or an admissibility provider. -/
theorem heEnvelopeLength_wholeSlice_bound (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0  ≤  s) {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hstart : c a ∈ (gateEmbeddedUnitSlice ε).carrier)
    (hend : c b = positiveNormalHalf ε hε s) :
    HEEnvelopeLength ε c a b  ≤  ENNReal.ofReal s := by
  have hx : cosmicTime (c a : E4) = 0 := by
    change radiusSquare (c a : E4) = 1 at hstart
    simp [cosmicTime, hstart]
  have hsI : s ∈ positiveNormalDomain := by
    change -normalEta < s
    linarith [normalEta_pos]
  have hbound := heEnvelopeLength_le_clock ε c a b
  rw [hend, positiveNormalHalf_clock ε hε hsI, hx, sub_zero] at hbound
  exact hbound

theorem heContinuousEnvelopeConnectionLengths_wholeSlice_bound
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0  ≤  s)
    {x : GateCarrier ε} (hx : x ∈ (gateEmbeddedUnitSlice ε).carrier)
    {l : ENNReal}
    (hl : l ∈ HEContinuousEnvelopeConnectionLengths ε x (positiveNormalHalf ε hε s)) :
    l  ≤  ENNReal.ofReal s := by
  rcases hl with ⟨_, rfl⟩ | ⟨c, a, b, _, _, ha, hb, rfl⟩
  · exact bot_le
  · have hca : c a ∈ (gateEmbeddedUnitSlice ε).carrier := by
      rwa [ha]
    exact heEnvelopeLength_wholeSlice_bound ε hε hs hca hb

/-- Actual normal attainment is a genuine member of the original C1 future
timelike subclass at s>0; s=0 is explicitly reflexive. -/
theorem positiveNormalHalf_heContinuous_comparison (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0  ≤  s) :
    ENNReal.ofReal s ∈ HEContinuousEnvelopeConnectionLengths ε
      (positiveNormalHalf ε hε 0) (positiveNormalHalf ε hε s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact Or.inl ⟨rfl, by simp⟩
  · have hmem := heActualTimelike_is_continuous_comparison ε
      (positiveNormalHalf_heTimelikePiece ε hε hpos)
    rwa [positiveNormalHalf_heEnvelopeLength ε hε hpos.le] at hmem

/-- Ambient S-distance for ALL continuous traces, with the literal H&E
length. Since this class contains every literal continuous causal trace and
the maximizing normal belongs to the original C1 timelike class, the SAME
equality holds for the literal source class, without any missing C0->Lip
reparametrization or length-invariance theorem. -/
theorem positiveNormalHalf_heContinuousEnvelope_S_distance
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0  ≤  s) :
    HEContinuousEnvelopeSDistance ε (gateEmbeddedUnitSlice ε).carrier
      (positiveNormalHalf ε hε s) = ENNReal.ofReal s := by
  apply le_antisymm
  · apply sSup_le
    intro l hl
    rcases mem_insert_iff.mp hl with rfl | ⟨x, hx, hl⟩
    · exact bot_le
    · exact heContinuousEnvelopeConnectionLengths_wholeSlice_bound ε hε hs hx hl
  · apply le_sSup
    apply mem_insert_of_mem
    exact ⟨positiveNormalHalf ε hε 0, positiveNormalHalf_initial_mem ε hε,
      positiveNormalHalf_heContinuous_comparison ε hε hs⟩

/-- Same ACTUAL maximal-domain adapter. The public no-provider statement
quantifies over ALL continuous competitors, retains D, and separately records
the actual proper-time and envelope equalities of G itself. -/
theorem positiveNormalHalf_same_extension_heContinuous_SRay
    (ε : ℝ) (hε : 0 < ε) (G : ℝ → GateCarrier ε) (D : Set ℝ)
    (hsub : positiveNormalDomain ⊆ D)
    (heq : EqOn (positiveNormalHalf ε hε) G positiveNormalDomain) :
    (¬ ∃ p : GateCarrier ε, Tendsto (fun t : D => G (t : ℝ)) atTop (𝓝 p)) ∧
    (∀ s  ≥  0, s ∈ D ∧
      (gateSpacetime ε).properTime G 0 s = s ∧
      HEEnvelopeLength ε G 0 s = ENNReal.ofReal s ∧
      (∀ (c : ℝ → GateCarrier ε) (a b : ℝ), ContinuousOn c (Icc a b) →
        c a ∈ (gateEmbeddedUnitSlice ε).carrier → c b = G s →
        HEEnvelopeLength ε c a b  ≤  ENNReal.ofReal s) ∧
      HEContinuousEnvelopeSDistance ε (gateEmbeddedUnitSlice ε).carrier (G s) =
        ENNReal.ofReal s) := by
  refine ⟨positiveNormalHalf_noFutureEnd_of_same_extension ε hε G D hsub heq, ?_⟩
  intro s hs
  have hI : ∀ t : ℝ, 0  ≤  t → t ∈ positiveNormalDomain := by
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
  · rw [heEnvelopeLength_eq_of_same_trace ε himage hG0 hGS]
    exact positiveNormalHalf_heEnvelopeLength ε hε hs
  · intro c a b _ hstart hend
    exact heEnvelopeLength_wholeSlice_bound ε hε hs hstart (hend.trans hGS)
  · rw [hGS]
    exact positiveNormalHalf_heContinuousEnvelope_S_distance ε hε hs

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
