import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Geometry.EnergyConditions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Independent-endpoint Ricci integrals and actual same-spacetime literature
necessary-condition failures. The CE predicate below denotes only the complete
maximal necessary subclass of its all-inextendible-causal premise. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section

namespace SingularityLab.Analysis.IndependentEndRicci
open Set Filter Topology MeasureTheory

/-- Both truncation endpoints vary independently. This is not the symmetric subnet. -/
abbrev independentEnds : Filter (ℝ × ℝ) :=
  (atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)

theorem independentEnds_neBot : NeBot independentEnds := by infer_instance

noncomputable def independentIntegral (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in p.1..p.2, f t

/-- Genuine L1 convergence along the product of the two endpoint filters. -/
theorem independentIntegral_tendsto {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (independentIntegral f) independentEnds (𝓝 (∫ t : ℝ, f t)) := by
  exact intervalIntegral_tendsto_integral hf
    (tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) independentEnds atBot)
    (tendsto_snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) independentEnds atTop)

/-- Actual eventual bounds, derived from convergence before a real liminf is used. -/
theorem independentIntegral_eventually_bounded {f : ℝ → ℝ} (hf : Integrable f) :
    independentEnds.IsBoundedUnder (· ≤ ·) (independentIntegral f) ∧
      independentEnds.IsBoundedUnder (· ≥ ·) (independentIntegral f) :=
  ⟨(independentIntegral_tendsto hf).isBoundedUnder_le,
    (independentIntegral_tendsto hf).isBoundedUnder_ge⟩

theorem independentIntegral_real_liminf_eq {f : ℝ → ℝ} (hf : Integrable f) :
    Filter.liminf (independentIntegral f) independentEnds = ∫ t : ℝ, f t := by
  letI : NeBot independentEnds := independentEnds_neBot
  exact (independentIntegral_tendsto hf).liminf_eq

theorem independentIntegral_ereal_tendsto {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun p => (independentIntegral f p : EReal)) independentEnds
      (𝓝 ((∫ t : ℝ, f t : ℝ) : EReal)) :=
  EReal.tendsto_coe.mpr (independentIntegral_tendsto hf)

theorem independentIntegral_ereal_liminf_eq {f : ℝ → ℝ} (hf : Integrable f) :
    Filter.liminf (fun p => (independentIntegral f p : EReal)) independentEnds =
      ((∫ t : ℝ, f t : ℝ) : EReal) := by
  letI : NeBot independentEnds := independentEnds_neBot
  exact (independentIntegral_ereal_tendsto hf).liminf_eq

/-- Extended-real liminf preserves the paper's possible positive-infinite case.
Using a real liminf here WITHOUT integrability/bounds would have a default-value trap. -/
def CE1980PositiveIndependentEnds (f : ℝ → ℝ) : Prop :=
  (0 : EReal) < Filter.liminf (fun p => (independentIntegral f p : EReal)) independentEnds

theorem independentIntegral_real_liminf_neg {f : ℝ → ℝ} (hf : Integrable f)
    (hneg : (∫ t : ℝ, f t) < 0) :
    Filter.liminf (independentIntegral f) independentEnds < 0 := by
  rw [independentIntegral_real_liminf_eq hf]
  exact hneg

theorem independentIntegral_ereal_liminf_neg {f : ℝ → ℝ} (hf : Integrable f)
    (hneg : (∫ t : ℝ, f t) < 0) :
    Filter.liminf (fun p => (independentIntegral f p : EReal)) independentEnds < 0 := by
  rw [independentIntegral_ereal_liminf_eq hf]
  exact_mod_cast hneg

theorem not_CE1980PositiveIndependentEnds_of_negative_total {f : ℝ → ℝ}
    (hf : Integrable f) (hneg : (∫ t : ℝ, f t) < 0) :
    ¬ CE1980PositiveIndependentEnds f := by
  exact not_lt_of_ge (independentIntegral_ereal_liminf_neg hf hneg).le

end SingularityLab.Analysis.IndependentEndRicci

namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
open Set Filter Topology MeasureTheory
open Minkowski (E4)
open SingularityLab.Analysis.IndependentEndRicci

attribute [local instance] carrier_nonempty

/-- Same actual metric and preferred chart. This is stronger than needed below. -/
theorem causal_ricci_negative (x : Carrier) (v : E4) (hv : spacetime.CCone x v) :
    (spacetime.met x).ricci (chartAt E4 x x) v v < 0 := by
  have hx : (x : E4) ∈ ControlledTube.good :=
    ControlledTube.Gate.carrierSet_subset_good radius x.property
  have hc := hv.2.1
  change ControlledTube.metric.g (x : E4) v v ≤ 0 at hc
  change ControlledTube.metric.ricci (x : E4) v v < 0
  exact hx.2 v hv.1 hc

theorem negativeNullLine_pointwise_Ricci_neg (s : ℝ) :
    spacetime.ricA negativeNullLine s < 0 :=
  causal_ricci_negative (negativeNullLine s) (vel (E := E4) negativeNullLine s)
    (negativeNullLine_test.2.1 s)

/-- The original pointwise NCC, with the actual same-point null vector. -/
theorem not_forall_nullRicciConvergenceAt :
    ¬ (∀ x : Carrier, spacetime.NullRicciConvergenceAt x) := by
  intro h
  have hp := h (negativeNullLine 0) (vel (E := E4) negativeNullLine 0)
    (negativeNullLine_test.2.1 0) (negativeNullLine_test.2.2 0)
  exact (not_le_of_gt (negativeNullLine_pointwise_Ricci_neg 0)) hp

theorem not_nullRicciConvergence : ¬ spacetime.NullRicciConvergence :=
  not_forall_nullRicciConvergenceAt

/-- Future-timelike geometric Ricci convergence, as a necessary part of global SEC.
No matter tensor, field equation or quantum-state predicate is substituted here. -/
def TimelikeRicciConvergenceNecessary : Prop :=
  ∀ (x : Carrier) (v : E4), spacetime.TCone x v →
    0 ≤ (spacetime.met x).ricci (chartAt E4 x x) v v

/-- A real complete TL member of THIS same S supplies actual strictly negative Ricci. -/
theorem exists_complete_timelike_negative_Ricci :
    ∃ G : ℝ → Carrier, P07PlusSpec.IsCompleteTimelikeLine spacetime G ∧
      ∀ s : ℝ, spacetime.ricA G s < 0 := by
  obtain ⟨G,hG⟩ := actual_complete_timelike_family
  exact ⟨G,hG,fun s => causal_ricci_negative (G s) (vel (E := E4) G s)
    ((hG.2 s).cCone spacetime)⟩

theorem not_timelikeRicciConvergenceNecessary : ¬ TimelikeRicciConvergenceNecessary := by
  intro h
  obtain ⟨G,hG,hneg⟩ := exists_complete_timelike_negative_Ricci
  exact (not_le_of_gt (hneg 0)) (h (G 0) (vel (E := E4) G 0) (hG.2 0))

/-- The ACTUAL maximal complete null line has the independent two-end integral limit. -/
theorem negativeNullLine_independentIntegral_tendsto :
    Tendsto (independentIntegral (spacetime.ricA negativeNullLine)) independentEnds
      (𝓝 (∫ t : ℝ, spacetime.ricA negativeNullLine t)) :=
  independentIntegral_tendsto negativeNullLine_ricci_integrable

theorem negativeNullLine_independent_real_liminf_neg :
    Filter.liminf (independentIntegral (spacetime.ricA negativeNullLine)) independentEnds < 0 :=
  independentIntegral_real_liminf_neg negativeNullLine_ricci_integrable
    negativeNullLine_totalRicci_negative

theorem negativeNullLine_independent_ereal_liminf_neg :
    Filter.liminf (fun p => (independentIntegral (spacetime.ricA negativeNullLine) p : EReal))
      independentEnds < 0 :=
  independentIntegral_ereal_liminf_neg negativeNullLine_ricci_integrable
    negativeNullLine_totalRicci_negative

theorem negativeNullLine_not_CE1980PositiveIndependentEnds :
    ¬ CE1980PositiveIndependentEnds (spacetime.ricA negativeNullLine) :=
  not_CE1980PositiveIndependentEnds_of_negative_total negativeNullLine_ricci_integrable
    negativeNullLine_totalRicci_negative

/-- ONLY a necessary subclass of CE Eq15's all-inextendible-causal premise:
actual complete future-causal maximal lines. No arbitrary proper D is represented here. -/
def CE1980CompleteMaximalNecessary : Prop :=
  ∀ G : ℝ → Carrier, spacetime.IsMaximalSpacetimeGeodesic G univ →
    (∀ t, spacetime.CCone (G t) (vel (E := E4) G t)) →
      CE1980PositiveIndependentEnds (spacetime.ricA G)

/-- One specific ACTUAL maximal null line falsifies that necessary subclass,
and hence is a counterexample to the paper's universal Eq15 premise. -/
theorem not_CE1980CompleteMaximalNecessary : ¬ CE1980CompleteMaximalNecessary := by
  intro h
  exact negativeNullLine_not_CE1980PositiveIndependentEnds
    (h negativeNullLine negativeNullLine_maximal negativeNullLine_test.2.1)

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
