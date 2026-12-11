-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Geometry.StrongCausal
import SingularityLab.Geometry.OpenMetricCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology MeasureTheory
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

/-- Literal regular coordinate C1 causal piece for the ACTUAL Gate metric.
The C1 condition is two-sided at every point of the closed segment, exactly
as in the original project. Corners are introduced only by PW concatenation.
No zero-velocity piece, arbitrary AC curve, or new restricted spacetime is
silently included in this definition. -/
def CoordinateCausalPiece (ε : ℝ) (σ : ℝ → GateCarrier ε) (a b : ℝ) : Prop :=
  a<b ∧ ∀ t∈Icc a b,
    ContDiffAt ℝ 1 (fun s => (σ s:E4)) t ∧
    deriv (fun s => (σ s:E4)) t ≠ 0 ∧
    metric.g (σ t:E4) (deriv (fun s => (σ s:E4)) t)
      (deriv (fun s => (σ s:E4)) t) ≤ 0 ∧
    metric.g (σ t:E4) (timeVector (σ t:E4))
      (deriv (fun s => (σ s:E4)) t) < 0

theorem coordinate_c1At_iff (ε : ℝ) (σ : ℝ → GateCarrier ε) (t : ℝ) :
    LorentzSpacetime.C1At (E:=E4) σ t ↔
      ContDiffAt ℝ 1 (fun s => (σ s:E4)) t := by
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_,h⟩
    exact (OpenMetric.val_isOpenEmbedding (gateMetric ε)).isEmbedding.isInducing.continuousAt_iff.mpr
      h.continuousAt

theorem coordinate_causalPiece_iff (ε : ℝ) (σ : ℝ → GateCarrier ε) (a b : ℝ) :
    CoordinateCausalPiece ε σ a b ↔
      LorentzSpacetime.IsPiece (gateSpacetime ε).CCone σ a b := by
  constructor
  · rintro ⟨hab,h⟩
    refine ⟨hab,fun t ht => (coordinate_c1At_iff ε σ t).mpr (h t ht).1,?_⟩
    intro t ht
    exact (h t ht).2
  · intro h
    refine ⟨h.lt,?_⟩
    intro t ht
    exact ⟨(coordinate_c1At_iff ε σ t).mp (h.c1 t ht),h.cone t ht⟩

/-- Finite regular coordinate piecewise C1 future causal curves. Each piece
has its own actual C1 extension; the SAME c agrees on closed pieces. -/
def CoordinateCausalCurve (ε : ℝ) (c : ℝ → GateCarrier ε) (a b : ℝ) : Prop :=
  PW (CoordinateCausalPiece ε) c a b

theorem coordinate_causalCurve_iff (ε : ℝ) (c : ℝ → GateCarrier ε) (a b : ℝ) :
    CoordinateCausalCurve ε c a b ↔ (gateSpacetime ε).IsCausalCurve c a b := by
  constructor
  · intro h
    exact PW.mono (fun σ u v hσ => (coordinate_causalPiece_iff ε σ u v).mp hσ) h
  · intro h
    exact PW.mono (fun σ u v hσ => (coordinate_causalPiece_iff ε σ u v).mpr hσ) h

/-- The literal chart formula sqrt(-g_ij dx^i/dt dx^j/dt) on the actual
open Gate carrier, before using any C1 or causal hypothesis. -/
noncomputable def coordinateProperTime (ε : ℝ) (c : ℝ → GateCarrier ε) (a b : ℝ) : ℝ :=
  ∫ t in a..b,Real.sqrt (-metric.g (c t:E4)
    (deriv (fun s => (c s:E4)) t) (deriv (fun s => (c s:E4)) t))

theorem gate_properTime_eq_coordinateProperTime (ε : ℝ)
    (c : ℝ → GateCarrier ε) (a b : ℝ) :
    (gateSpacetime ε).properTime c a b=coordinateProperTime ε c a b := rfl

/-- The coordinate integral is the SUM of consecutive piece lengths. The
existing PW integrability theorem handles the finitely many corner points;
we do not assign a fictitious common velocity to different one-sided jets. -/
theorem coordinateProperTime_add (ε : ℝ) {c : ℝ → GateCarrier ε} {a b d : ℝ}
    (hleft : CoordinateCausalCurve ε c a b) (hright : CoordinateCausalCurve ε c b d) :
    coordinateProperTime ε c a d=
      coordinateProperTime ε c a b+coordinateProperTime ε c b d := by
  simpa only [gate_properTime_eq_coordinateProperTime] using
    (gateSpacetime ε).pw_properTime_add
      ((coordinate_causalCurve_iff ε c a b).mp hleft)
      ((coordinate_causalCurve_iff ε c b d).mp hright)

/-- A piece's chosen extension outside its closed segment cannot change its
length. This is the actual almost-everywhere endpoint/junction dictionary. -/
theorem coordinateProperTime_congr (ε : ℝ) {c c' : ℝ → GateCarrier ε} {a b : ℝ}
    (hab : a≤b) (heq : EqOn c c' (Icc a b)) :
    coordinateProperTime ε c a b=coordinateProperTime ε c' a b := by
  simpa only [gate_properTime_eq_coordinateProperTime] using
    (gateSpacetime ε).properTime_congr hab heq

/-- The full actual fixed-length relation in coordinate PW language. -/
def CoordinateCausLen (ε : ℝ) (x y : GateCarrier ε) (l : ℝ) : Prop :=
  (x=y ∧ l=0) ∨ ∃ (c : ℝ → GateCarrier ε) (a b : ℝ),
    CoordinateCausalCurve ε c a b ∧ c a=x ∧ c b=y ∧ coordinateProperTime ε c a b=l

theorem coordinate_causLen_iff (ε : ℝ) (x y : GateCarrier ε) (l : ℝ) :
    CoordinateCausLen ε x y l ↔ (gateSpacetime ε).CausLen x y l := by
  constructor
  · rintro (hzero | ⟨c,a,b,hc,ha,hb,hlen⟩)
    · exact Or.inl hzero
    · exact Or.inr ⟨c,a,b,(coordinate_causalCurve_iff ε c a b).mp hc,ha,hb,
        (gate_properTime_eq_coordinateProperTime ε c a b).trans hlen⟩
  · rintro (hzero | ⟨c,a,b,hc,ha,hb,hlen⟩)
    · exact Or.inl hzero
    · exact Or.inr ⟨c,a,b,(coordinate_causalCurve_iff ε c a b).mpr hc,ha,hb,
        (gate_properTime_eq_coordinateProperTime ε c a b).symm.trans hlen⟩

/-- Equality of ALL admissible lengths from the SAME actual starting set.
Consequently its supremum is identical, not just the causal endpoint set. -/
theorem coordinate_lengthSet_eq (ε : ℝ) (I : Set (GateCarrier ε)) (y : GateCarrier ε) :
    {l : ℝ | ∃ x∈I,CoordinateCausLen ε x y l}=
      {l : ℝ | ∃ x∈I,(gateSpacetime ε).CausLen x y l} := by
  ext l
  simp only [mem_setOf_eq,coordinate_causLen_iff]

theorem coordinate_distance_eq (ε : ℝ) (I : Set (GateCarrier ε)) (y : GateCarrier ε) :
    sSup {l : ℝ | ∃ x∈I,CoordinateCausLen ε x y l}=
      sSup {l : ℝ | ∃ x∈I,(gateSpacetime ε).CausLen x y l} := by
  rw [coordinate_lengthSet_eq]

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
