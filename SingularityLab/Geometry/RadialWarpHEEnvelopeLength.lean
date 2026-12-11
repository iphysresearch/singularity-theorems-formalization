-- Promoted HE literal length candidate; scoped kernel acceptance is separate.
import SingularityLab.Geometry.RadialWarpNormalSRay
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
Production HE length layer. Notes-only proof attempt, 2026-11-26. Root is sole compiler.
Intended promotion name: SingularityLab.Geometry.RadialWarpHEEnvelopeLength.

Hawking--Ellis (1973), official Cambridge Chapter 6, printed pp.213--215:
fixed endpoints, ambient open neighborhoods of the WHOLE image, actual C1
future timelike approximants. No variable endpoint or curve-space-neighborhood
field is substituted. Lengths live in ENNReal, with an explicit zero baseline.
The empty-approximant zero branch is a theorem, not a supplied null witness.

The universal upper bound below applies even to arbitrary functions. It therefore
applies to ALL continuous local-order causal curves without differentiating
their potentially singular original parameters. This is an envelope definition,
not an integral assigned to the arbitrary continuous parametrization.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

/-- ACTUAL open ambient neighborhoods of a specified trace image. These are
only neighborhood data: no approximation, length, or maximizing conclusion. -/
structure HEOpenImageNeighborhood (ε : ℝ) (K : Set (GateCarrier ε)) where
  region : Set (GateCarrier ε)
  isOpen_region : IsOpen region
  image_subset : K ⊆ region

def heWholeCarrierNeighborhood (ε : ℝ) (K : Set (GateCarrier ε)) :
    HEOpenImageNeighborhood ε K :=
  ⟨univ, isOpen_univ, subset_univ K⟩

/-- The ACTUAL C1 timelike curves used on H&E p.213. The nondegenerate interval,
two-sided endpoint C1 regularity, nonzero future timelike velocity, actual fixed
endpoints, whole-image inclusion, and actual metric integral are all exposed.
The source uses C1 timelike approximants, not arbitrary continuous endpoints
with an invented length attached to them. -/
def HEActualTimelikeLengthSet (ε : ℝ) (U : Set (GateCarrier ε))
    (x y : GateCarrier ε) : Set ENNReal :=
  {l | ∃ (σ : ℝ → GateCarrier ε) (a b : ℝ),
    LorentzSpacetime.IsPiece (gateSpacetime ε).TCone σ a b ∧
      σ a = x ∧ σ b = y ∧
      (∀ t ∈ Icc a b, σ t ∈ U) ∧
      l = ENNReal.ofReal ((gateSpacetime ε).properTime σ a b)}

/-- Fixed-endpoint inf--sup length of a trace IMAGE. Adding zero makes the
empty-approximant convention explicit, while preserving every nonempty
nonnegative supremum. The neighborhood index is never empty (univ exists). -/
def HEImageEnvelopeLength (ε : ℝ) (K : Set (GateCarrier ε))
    (x y : GateCarrier ε) : ENNReal :=
  ⨅ U : HEOpenImageNeighborhood ε K,
    sSup (insert 0 (HEActualTimelikeLengthSet ε U.region x y))

def HEEnvelopeLength (ε : ℝ) (c : ℝ → GateCarrier ε) (a b : ℝ) : ENNReal :=
  HEImageEnvelopeLength ε (c '' Icc a b) (c a) (c b)

/-- Nonempty neighborhood indexing, without any assumption that a timelike
approximating curve exists. -/
theorem heOpenImageNeighborhood_nonempty (ε : ℝ) (K : Set (GateCarrier ε)) :
    Nonempty (HEOpenImageNeighborhood ε K) :=
  ⟨heWholeCarrierNeighborhood ε K⟩

/-- Original C1 timelike approximants genuinely belong to the already checked
finite-PW causal competitor class on the SAME Gate. -/
theorem heActualTimelike_isCausal (ε : ℝ)
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece (gateSpacetime ε).TCone σ a b) :
    (gateSpacetime ε).IsCausalCurve σ a b := by
  have hTL : (gateSpacetime ε).IsTimelikeCurve σ a b :=
    PW.piece σ h (fun _ _ => rfl)
  exact hTL.causal

/-- Every actual length in every ambient approximation set obeys the existing
full-Gate metric estimate. No regularity is imposed on the target trace. -/
theorem heActualTimelikeLengthSet_le_clock (ε : ℝ)
    {U : Set (GateCarrier ε)} {x y : GateCarrier ε} {l : ENNReal}
    (hl : l ∈ HEActualTimelikeLengthSet ε U x y) :
    l  ≤  ENNReal.ofReal (cosmicTime (y : E4) - cosmicTime (x : E4)) := by
  obtain ⟨σ, a, b, hσ, ha, hb, _, rfl⟩ := hl
  have hbound := normalRay_gate_causal_length_bound ε (heActualTimelike_isCausal ε hσ)
  rw [ha, hb] at hbound
  exact ENNReal.ofReal_le_ofReal hbound

/-- The REAL H&E envelope upper bound. Selecting the full carrier as ONE
allowed open neighborhood is sufficient; endpoints never move. -/
theorem heImageEnvelopeLength_le_clock (ε : ℝ)
    (K : Set (GateCarrier ε)) (x y : GateCarrier ε) :
    HEImageEnvelopeLength ε K x y  ≤ 
      ENNReal.ofReal (cosmicTime (y : E4) - cosmicTime (x : E4)) := by
  refine (iInf_le _ (heWholeCarrierNeighborhood ε K)).trans ?_
  apply sSup_le
  intro l hl
  rcases mem_insert_iff.mp hl with rfl | hl
  · exact bot_le
  · exact heActualTimelikeLengthSet_le_clock ε hl

theorem heEnvelopeLength_le_clock (ε : ℝ)
    (c : ℝ → GateCarrier ε) (a b : ℝ) :
    HEEnvelopeLength ε c a b  ≤ 
      ENNReal.ofReal (cosmicTime (c b : E4) - cosmicTime (c a : E4)) :=
  heImageEnvelopeLength_le_clock ε _ _ _

/-- p.215 zero completion: if ONE whole-image neighborhood has no C1 timelike
approximant with these fixed endpoints, its supremum is exactly zero and so is
the infimum. This includes the original outside-closure unbroken-null branch.
No predicate declaring that a curve is null is used as a surrogate for proving
the actual empty approximation set. -/
theorem heImageEnvelopeLength_eq_zero_of_empty (ε : ℝ)
    (K : Set (GateCarrier ε)) (x y : GateCarrier ε)
    (U : HEOpenImageNeighborhood ε K)
    (hU : HEActualTimelikeLengthSet ε U.region x y = ∅) :
    HEImageEnvelopeLength ε K x y = 0 := by
  apply le_antisymm _ bot_le
  refine (iInf_le _ U).trans ?_
  simp [hU]

theorem heEnvelopeLength_eq_zero_of_empty (ε : ℝ)
    (c : ℝ → GateCarrier ε) (a b : ℝ)
    (U : HEOpenImageNeighborhood ε (c '' Icc a b))
    (hU : HEActualTimelikeLengthSet ε U.region (c a) (c b) = ∅) :
    HEEnvelopeLength ε c a b = 0 :=
  heImageEnvelopeLength_eq_zero_of_empty ε _ _ _ U hU

/-- Every actual C1 future timelike trace is its OWN legal approximation in
EVERY neighborhood of its image. This is the true lower-bound witness. -/
theorem heProperTime_le_envelope_of_timelikePiece (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece (gateSpacetime ε).TCone c a b) :
    ENNReal.ofReal ((gateSpacetime ε).properTime c a b)  ≤ 
      HEEnvelopeLength ε c a b := by
  apply le_iInf
  intro U
  apply le_sSup
  apply mem_insert_of_mem
  refine ⟨c, a, b, h, rfl, rfl, ?_, rfl⟩
  intro t ht
  exact U.image_subset ⟨t, ht, rfl⟩

/-- Trace invariance is literal substitution of the whole image and fixed
endpoints. It remains valid for singular reparametrizations and inserted
constant pauses whenever those are allowed by a broader admissibility class.
This does NOT claim a singular parameter has an AC derivative integral. -/
theorem heEnvelopeLength_eq_of_same_trace (ε : ℝ)
    {c d : ℝ → GateCarrier ε} {a b r s : ℝ}
    (himage : c '' Icc a b = d '' Icc r s)
    (ha : c a = d r) (hb : c b = d s) :
    HEEnvelopeLength ε c a b = HEEnvelopeLength ε d r s := by
  simp only [HEEnvelopeLength, himage, ha, hb]

theorem positiveNormalHalf_heTimelikePiece (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 < s) :
    LorentzSpacetime.IsPiece (gateSpacetime ε).TCone
      (positiveNormalHalf ε hε) 0 s := by
  have hsub : Icc (0 : ℝ) s ⊆ positiveNormalDomain := by
    intro t ht
    change -normalEta < t
    linarith [normalEta_pos, ht.1]
  exact (positiveNormalHalf_geodesic ε hε).isPiece (gateSpacetime ε)
    hs hsub (fun t ht => positiveNormalHalf_tCone ε hε (hsub ht))

/-- The positive affine normal realizes the H&E length, including the explicit
degenerate segment convention at s=0. A nontrivial constant curve is NOT
asserted to satisfy H&E's strict local-order definition. -/
theorem positiveNormalHalf_heEnvelopeLength (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0  ≤  s) :
    HEEnvelopeLength ε (positiveNormalHalf ε hε) 0 s = ENNReal.ofReal s := by
  have hsI : s ∈ positiveNormalDomain := by
    change -normalEta < s
    linarith [normalEta_pos]
  apply le_antisymm
  · have hbound := heEnvelopeLength_le_clock ε (positiveNormalHalf ε hε) 0 s
    rw [positiveNormalHalf_clock ε hε hsI,
      positiveNormalHalf_clock ε hε positiveNormalDomain_zero, sub_zero] at hbound
    exact hbound
  · rcases eq_or_lt_of_le hs with rfl | hpos
    · simp
    · have hlower := heProperTime_le_envelope_of_timelikePiece ε
        (positiveNormalHalf_heTimelikePiece ε hε hpos)
      rwa [positiveNormalHalf_properTime ε hε hpos.le] at hlower

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
