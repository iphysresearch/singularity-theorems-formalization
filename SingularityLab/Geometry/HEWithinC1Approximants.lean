import SingularityLab.Geometry.RadialWarpHEEnvelopeLength
import SingularityLab.Geometry.RadialWarpACGateLength
import SingularityLab.Geometry.RadialWarpPWLengthDictionary
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
Endpoint-robust intrinsic C1 approximation layer.
Intended module: SingularityLab.Geometry.HEWithinC1Approximants.
The actual approximant is C1 WITHIN its closed parameter interval; its
future timelike velocity is required only on the open interior. There is
no two-sided C1 endpoint extension premise. Actual length remains the
same Gate properTime, not an externally assigned number or length bound.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology MeasureTheory
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

structure HEWithinC1TimelikePiece (ε : ℝ) (σ : ℝ → GateCarrier ε)
    (a b : ℝ) : Prop where
  lt : a < b
  rawC1 : ContDiffOn ℝ 1 (fun t => (σ t : E4)) (Icc a b)
  cone : ∀ t ∈ Ioo a b, (gateSpacetime ε).TCone (σ t) (vel (E := E4) σ t)

theorem HEWithinC1TimelikePiece.interiorC1At {ε : ℝ}
    {σ : ℝ → GateCarrier ε} {a b t : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) (ht : t ∈ Ioo a b) :
    LorentzSpacetime.C1At (E := E4) σ t := by
  apply (coordinate_c1At_iff ε σ t).mpr
  exact (h.rawC1 t (Ioo_subset_Icc_self ht)).contDiffAt (Icc_mem_nhds ht.1 ht.2)

theorem HEWithinC1TimelikePiece.rawAC {ε : ℝ}
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) :
    AbsolutelyContinuousOnInterval (fun t => (σ t : E4)) a b := by
  have hc : ContDiffOn ℝ 1 (fun t => (σ t : E4)) (uIcc a b) := by
    simpa only [uIcc_of_le h.lt.le] using h.rawC1
  exact hc.absolutelyContinuousOnInterval

theorem HEWithinC1TimelikePiece.continuousOn {ε : ℝ}
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) : ContinuousOn σ (Icc a b) := by
  exact (OpenMetric.val_isOpenEmbedding (gateMetric ε)).isEmbedding.continuousOn_iff.mpr
    h.rawC1.continuousOn

/-- This is an actual volume-a.e. cone statement; the only discarded
parameters are the two null singletons a,b. No endpoint velocity existence
or timelikeness is assumed. -/
theorem HEWithinC1TimelikePiece.ae_causalOrZero {ε : ℝ}
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → vel (E := E4) σ t = 0 ∨
      (gateSpacetime ε).CCone (σ t) (vel (E := E4) σ t) := by
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
  have hti : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  exact Or.inr ((h.cone t hti).cCone (gateSpacetime ε))

/-- The existing ACTUAL AC length theorem consumes the derived AC/cone
facts. Whole carrier membership is literal in σ's codomain. -/
theorem HEWithinC1TimelikePiece.properTime_le_clock {ε : ℝ}
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) :
    (gateSpacetime ε).properTime σ a b ≤
      cosmicTime (σ b : E4) - cosmicTime (σ a : E4) :=
  gate_AC_causalOrZero_length_bound ε h.lt.le h.rawAC h.ae_causalOrZero

/-- Existing two-sided C1 pieces form a PROVED subclass. The new class
does not simply rename that old endpoint convention. -/
theorem heTimelikePiece_to_withinC1 (ε : ℝ)
    {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece (gateSpacetime ε).TCone σ a b) :
    HEWithinC1TimelikePiece ε σ a b := by
  refine ⟨h.lt, ?_, fun t ht => h.cone t (Ioo_subset_Icc_self ht)⟩
  intro t ht
  exact ((coordinate_c1At_iff ε σ t).mp (h.c1 t ht)).contDiffWithinAt

/-- Intrinsic closed data are independent of arbitrary outside storage.
At an interior point equality on the closed segment gives a true open
germ, so actual preferred-chart velocities agree there. -/
theorem HEWithinC1TimelikePiece.congr {ε : ℝ}
    {σ τ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) (heq : EqOn σ τ (Icc a b)) :
    HEWithinC1TimelikePiece ε τ a b := by
  refine ⟨h.lt, h.rawC1.congr (fun t ht =>
    congrArg (fun x : GateCarrier ε => (x : E4)) (heq ht).symm), ?_⟩
  intro t ht
  have hgerm : σ =ᶠ[𝓝 t] τ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    (fun u hu => heq (Ioo_subset_Icc_self hu))
  have hvel := vel_congr (E := E4) hgerm
  rw [← heq (Ioo_subset_Icc_self ht), ← hvel]
  exact h.cone t ht

theorem heWithinC1_properTime_storage_invariant (ε : ℝ)
    {σ τ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε σ a b) (heq : EqOn σ τ (Icc a b)) :
    (gateSpacetime ε).properTime σ a b = (gateSpacetime ε).properTime τ a b :=
  (gateSpacetime ε).properTime_congr h.lt.le heq

def HEWithinC1TimelikeLengthSet (ε : ℝ) (U : Set (GateCarrier ε))
    (x y : GateCarrier ε) : Set ENNReal :=
  {l | ∃ (σ : ℝ → GateCarrier ε) (a b : ℝ),
    HEWithinC1TimelikePiece ε σ a b ∧ σ a = x ∧ σ b = y ∧
      (∀ t ∈ Icc a b, σ t ∈ U) ∧
      l = ENNReal.ofReal ((gateSpacetime ε).properTime σ a b)}

def HEWithinC1ImageEnvelopeLength (ε : ℝ) (K : Set (GateCarrier ε))
    (x y : GateCarrier ε) : ENNReal :=
  ⨅ U : HEOpenImageNeighborhood ε K,
    sSup (insert 0 (HEWithinC1TimelikeLengthSet ε U.region x y))

def HEWithinC1EnvelopeLength (ε : ℝ) (c : ℝ → GateCarrier ε) (a b : ℝ) : ENNReal :=
  HEWithinC1ImageEnvelopeLength ε (c '' Icc a b) (c a) (c b)

theorem heActualTimelikeLengthSet_subset_withinC1 (ε : ℝ)
    (U : Set (GateCarrier ε)) (x y : GateCarrier ε) :
    HEActualTimelikeLengthSet ε U x y ⊆ HEWithinC1TimelikeLengthSet ε U x y := by
  rintro l ⟨σ, a, b, hσ, ha, hb, hU, hl⟩
  exact ⟨σ, a, b, heTimelikePiece_to_withinC1 ε hσ, ha, hb, hU, hl⟩

theorem heWithinC1TimelikeLengthSet_le_clock (ε : ℝ)
    {U : Set (GateCarrier ε)} {x y : GateCarrier ε} {l : ENNReal}
    (hl : l ∈ HEWithinC1TimelikeLengthSet ε U x y) :
    l ≤ ENNReal.ofReal (cosmicTime (y : E4) - cosmicTime (x : E4)) := by
  obtain ⟨σ, a, b, hσ, ha, hb, _, rfl⟩ := hl
  have hbnd := hσ.properTime_le_clock
  rw [ha, hb] at hbnd
  exact ENNReal.ofReal_le_ofReal hbnd

theorem heWithinC1ImageEnvelopeLength_le_clock (ε : ℝ)
    (K : Set (GateCarrier ε)) (x y : GateCarrier ε) :
    HEWithinC1ImageEnvelopeLength ε K x y ≤
      ENNReal.ofReal (cosmicTime (y : E4) - cosmicTime (x : E4)) := by
  refine (iInf_le _ (heWholeCarrierNeighborhood ε K)).trans ?_
  apply sSup_le
  intro l hl
  rcases mem_insert_iff.mp hl with rfl | hl
  · exact bot_le
  · exact heWithinC1TimelikeLengthSet_le_clock ε hl

theorem heWithinC1EnvelopeLength_le_clock (ε : ℝ)
    (c : ℝ → GateCarrier ε) (a b : ℝ) :
    HEWithinC1EnvelopeLength ε c a b ≤
      ENNReal.ofReal (cosmicTime (c b : E4) - cosmicTime (c a : E4)) :=
  heWithinC1ImageEnvelopeLength_le_clock ε _ _ _

/-- In each identical fixed-endpoint, whole-image ambient neighborhood
the old approximation set is a subset of the new one. -/
theorem heImageEnvelopeLength_le_withinC1 (ε : ℝ)
    (K : Set (GateCarrier ε)) (x y : GateCarrier ε) :
    HEImageEnvelopeLength ε K x y ≤ HEWithinC1ImageEnvelopeLength ε K x y := by
  apply iInf_mono
  intro U
  apply sSup_le_sSup
  intro l hl
  rcases mem_insert_iff.mp hl with rfl | hl
  · exact mem_insert 0 _
  · exact mem_insert_of_mem 0
      (heActualTimelikeLengthSet_subset_withinC1 ε U.region x y hl)

theorem heWithinC1ProperTime_le_envelope (ε : ℝ)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (h : HEWithinC1TimelikePiece ε c a b) :
    ENNReal.ofReal ((gateSpacetime ε).properTime c a b) ≤
      HEWithinC1EnvelopeLength ε c a b := by
  apply le_iInf
  intro U
  apply le_sSup
  apply mem_insert_of_mem
  exact ⟨c, a, b, h, rfl, rfl, fun t ht => U.image_subset ⟨t, ht, rfl⟩, rfl⟩

theorem heWithinC1ImageEnvelopeLength_eq_zero_of_empty (ε : ℝ)
    (K : Set (GateCarrier ε)) (x y : GateCarrier ε)
    (U : HEOpenImageNeighborhood ε K)
    (hU : HEWithinC1TimelikeLengthSet ε U.region x y = ∅) :
    HEWithinC1ImageEnvelopeLength ε K x y = 0 := by
  apply le_antisymm _ bot_le
  refine (iInf_le _ U).trans ?_
  simp [hU]

theorem heWithinC1EnvelopeLength_eq_of_same_trace (ε : ℝ)
    {c d : ℝ → GateCarrier ε} {a b r s : ℝ}
    (himage : c '' Icc a b = d '' Icc r s) (ha : c a = d r) (hb : c b = d s) :
    HEWithinC1EnvelopeLength ε c a b = HEWithinC1EnvelopeLength ε d r s := by
  simp only [HEWithinC1EnvelopeLength, himage, ha, hb]

theorem positiveNormalHalf_heWithinC1Piece (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 < s) :
    HEWithinC1TimelikePiece ε (positiveNormalHalf ε hε) 0 s :=
  heTimelikePiece_to_withinC1 ε (positiveNormalHalf_heTimelikePiece ε hε hs)

theorem positiveNormalHalf_heWithinC1EnvelopeLength (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) :
    HEWithinC1EnvelopeLength ε (positiveNormalHalf ε hε) 0 s = ENNReal.ofReal s := by
  have hsI : s ∈ positiveNormalDomain := by
    change -normalEta < s
    linarith [normalEta_pos]
  apply le_antisymm
  · have hbnd := heWithinC1EnvelopeLength_le_clock ε (positiveNormalHalf ε hε) 0 s
    rw [positiveNormalHalf_clock ε hε hsI,
      positiveNormalHalf_clock ε hε positiveNormalDomain_zero, sub_zero] at hbnd
    exact hbnd
  · rcases eq_or_lt_of_le hs with rfl | hpos
    · simp
    · have hlo := heWithinC1ProperTime_le_envelope ε
        (positiveNormalHalf_heWithinC1Piece ε hε hpos)
      rwa [positiveNormalHalf_properTime ε hε hpos.le] at hlo

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
