import SingularityLab.Geometry.RadialWarpRestrictedEmbeddedSlice
import SingularityLab.Geometry.RadialWarpRestrictedTimelikeCircle
import SingularityLab.Geometry.RadialWarpRestrictedNullFrame
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.LocallyConnected

/-! Actual open two-gate domain and its connected anchor component, with the same whole sphere and canonical null curve. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Metric Filter Topology
open Minkowski (E4 ev)

def height : ℝ := 1/32

def anchor : E4 := nullCirclePoint 0 0

noncomputable def nullCoords : ℝ → E4 :=
  nullCircleCoords collarWarp collarWarp_contDiff warpLower

/-- Actual point on the canonical null line at the prescribed COSMIC time t. -/
noncomputable def cosmicNullPoint (t : ℝ) : E4 :=
  nullCirclePoint t (angularClock collarWarp t)

noncomputable def pointPlus : E4 := cosmicNullPoint height
noncomputable def pointMinus : E4 := cosmicNullPoint (-height)

/-- Metric.ball is the actual existing E4 norm ball; no Euclidean-norm substitution. -/
def atGate (t : ℝ) (p : E4) (ε : ℝ) : Set E4 :=
  {z | cosmicTime z ≠ t} ∪ ball p ε

def domain (ε : ℝ) : Set E4 :=
  good ∩ (atGate height pointPlus ε ∩ atGate (-height) pointMinus ε)

noncomputable def carrierSet (ε : ℝ) : Set E4 := connectedComponentIn (domain ε) anchor

theorem height_pos : 0 < height := by norm_num [height]

theorem anchor_eq_ev : anchor = ev 0 := by
  ext i
  fin_cases i <;> simp [anchor, nullCirclePoint, nullUnitPoint, Minkowski.ev, Pi.single_apply]

theorem anchor_mem_slice : anchor ∈ unitSliceCoords := by
  rw [anchor_eq_ev]
  exact radiusSquare_ev 0

theorem cosmicNullPoint_time (t : ℝ) : cosmicTime (cosmicNullPoint t) = t :=
  nullCirclePoint_cosmicTime _ _

theorem cosmicNullPoint_good (t : ℝ) : cosmicNullPoint t ∈ good := axis_mem_good _ _

theorem nullCoords_at_affineClock (t : ℝ) : nullCoords (affineClock t) = cosmicNullPoint t := by
  have ht : nullTime collarWarp collarWarp_contDiff warpLower (affineClock t) = t :=
    affineClock.symm_apply_apply t
  simp only [nullCoords, nullCircleCoords, nullAngle, ht, cosmicNullPoint]

theorem nullCoords_eq_cosmic (s : ℝ) :
    nullCoords s = cosmicNullPoint (cosmicTime (nullCoords s)) := by
  change nullCircleCoords collarWarp collarWarp_contDiff warpLower s =
    nullCirclePoint (cosmicTime (nullCircleCoords collarWarp collarWarp_contDiff warpLower s))
      (angularClock collarWarp
        (cosmicTime (nullCircleCoords collarWarp collarWarp_contDiff warpLower s)))
  rw [nullCircleCoords_cosmicTime]
  rfl

theorem nullCoords_zero : nullCoords 0 = anchor := by
  have hclock0 : affineClock 0 = 0 := by
    change BounceWindow.integralClock (nullClockDensity collarWarp) 0 = 0
    simp [BounceWindow.integralClock]
  have ht : nullTime collarWarp collarWarp_contDiff warpLower 0 = 0 := by
    have h := affineClock.symm_apply_apply (0 : ℝ)
    rw [hclock0] at h
    exact h
  simp [nullCoords, nullCircleCoords, nullAngle, ht, angularClock,
    BounceWindow.integralClock, anchor]

theorem continuous_nullCoords : Continuous nullCoords :=
  continuous_iff_continuousAt.mpr fun s =>
    (nullCircleCoords_hasDerivAt collarWarp_contDiff warpLower s).continuousAt

/-- Cosmic time is used only at ACTUAL Good points, where radiusSquare>0.
It is not incorrectly assumed globally continuous at the removed origin. -/
theorem atGate_mem_nhds {t ε : ℝ} {p z : E4} (hz : z ∈ good)
    (hgate : z ∈ atGate t p ε) : atGate t p ε ∈ 𝓝 z := by
  have ht : ContinuousAt cosmicTime z :=
    (cosmicTime_contDiffOn.contDiffAt
      (SingularityLab.Geometry.RadialWarp.isOpen_domain.mem_nhds (good_subset_domain hz))).continuousAt
  rcases hgate with hneq | hball
  · have ho : IsOpen ({t}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hn : cosmicTime ⁻¹' ({t}ᶜ : Set ℝ) ∈ 𝓝 z :=
      ht.preimage_mem_nhds (ho.mem_nhds hneq)
    exact mem_of_superset hn fun _ hx => Or.inl hx
  · exact mem_of_superset (isOpen_ball.mem_nhds hball) fun _ hx => Or.inr hx

theorem isOpen_domain (ε : ℝ) : IsOpen (domain ε) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem (isOpen_good.mem_nhds hz.1)
    (inter_mem (atGate_mem_nhds hz.1 hz.2.1) (atGate_mem_nhds hz.1 hz.2.2))

theorem domain_subset_good (ε : ℝ) : domain ε ⊆ good := fun _ hz => hz.1

theorem slice_subset_domain (ε : ℝ) : unitSliceCoords ⊆ domain ε := by
  intro z hz
  have ht : cosmicTime z = 0 := by
    simp [cosmicTime, show radiusSquare z = 1 from hz]
  refine ⟨unitSliceCoords_subset_good hz, Or.inl ?_, Or.inl ?_⟩
  · change cosmicTime z ≠ height
    rw [ht]
    norm_num [height]
  · change cosmicTime z ≠ -height
    rw [ht]
    norm_num [height]

theorem anchor_mem_domain (ε : ℝ) : anchor ∈ domain ε :=
  slice_subset_domain ε anchor_mem_slice

theorem isOpen_carrierSet (ε : ℝ) : IsOpen (carrierSet ε) :=
  (isOpen_domain ε).connectedComponentIn

theorem carrierSet_subset_domain (ε : ℝ) : carrierSet ε ⊆ domain ε :=
  connectedComponentIn_subset _ _

theorem carrierSet_subset_good (ε : ℝ) : carrierSet ε ⊆ good :=
  (carrierSet_subset_domain ε).trans (domain_subset_good ε)

theorem anchor_mem_carrierSet (ε : ℝ) : anchor ∈ carrierSet ε :=
  mem_connectedComponentIn (anchor_mem_domain ε)

theorem carrierSet_nonempty (ε : ℝ) : (carrierSet ε).Nonempty :=
  ⟨anchor, anchor_mem_carrierSet ε⟩

theorem isConnected_carrierSet (ε : ℝ) : IsConnected (carrierSet ε) :=
  isConnected_connectedComponentIn_iff.mpr (anchor_mem_domain ε)

/-- The actual radiusSquare=1 set is an Euclidean L2 sphere transported to E4.
The existing E4 norm is Pi/sup; this proof does NOT identify its norm sphere with S³. -/
noncomputable def euclideanCoordinates : EuclideanSpace ℝ (Fin 4) ≃ₜ E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph

theorem radiusSquare_euclideanCoordinates (x : EuclideanSpace ℝ (Fin 4)) :
    radiusSquare (euclideanCoordinates x) = ‖x‖^2 := by
  change (∑ i : Fin 4, (x i)^2) = ‖x‖^2
  exact (EuclideanSpace.real_norm_sq_eq x).symm

theorem slice_eq_euclideanSphere_image :
    unitSliceCoords = euclideanCoordinates '' sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  ext z
  constructor
  · intro hz
    let x := euclideanCoordinates.symm z
    have hx2 : ‖x‖^2 = 1 := by
      rw [← radiusSquare_euclideanCoordinates]
      rw [show euclideanCoordinates x = z from euclideanCoordinates.apply_symm_apply z]
      exact hz
    have hx1 : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    exact ⟨x, by simpa only [mem_sphere, dist_zero_right] using hx1,
      euclideanCoordinates.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    change radiusSquare (euclideanCoordinates x) = 1
    rw [radiusSquare_euclideanCoordinates, hx1]
    norm_num

theorem isPreconnected_slice : IsPreconnected unitSliceCoords := by
  rw [slice_eq_euclideanSphere_image]
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  exact (isPreconnected_sphere hdim 0 1).image euclideanCoordinates
    euclideanCoordinates.continuous.continuousOn

theorem slice_subset_carrierSet (ε : ℝ) : unitSliceCoords ⊆ carrierSet ε :=
  isPreconnected_slice.subset_connectedComponentIn anchor_mem_slice (slice_subset_domain ε)

/-- Generic anchored continuous whole-image inclusion. It is applied to ACTUAL curves,
not an assumption that complete curves automatically survive restriction. -/
theorem curve_image_subset_carrierSet (ε : ℝ) {γ : ℝ → E4}
    (hc : Continuous γ) (h0 : γ 0 = anchor) (hγ : ∀ s, γ s ∈ domain ε) :
    ∀ s, γ s ∈ carrierSet ε := by
  have hr : IsPreconnected (range γ) := by
    simpa only [image_univ] using isPreconnected_univ.image γ hc.continuousOn
  have ha : anchor ∈ range γ := ⟨0, h0⟩
  have hsub : range γ ⊆ domain ε := by rintro _ ⟨s, rfl⟩; exact hγ s
  exact fun s => hr.subset_connectedComponentIn ha hsub (mem_range_self s)

/-- ALL hits of the two literal cosmic slices are checked, not merely a chosen segment. -/
theorem curve_image_subset_carrierSet_of_gate_hits (ε : ℝ) {γ : ℝ → E4}
    (hc : Continuous γ) (h0 : γ 0 = anchor) (hGood : ∀ s, γ s ∈ good)
    (hplus : ∀ s, cosmicTime (γ s) = height → dist (γ s) pointPlus < ε)
    (hminus : ∀ s, cosmicTime (γ s) = -height → dist (γ s) pointMinus < ε) :
    ∀ s, γ s ∈ carrierSet ε := by
  apply curve_image_subset_carrierSet ε hc h0
  intro s
  refine ⟨hGood s, ?_, ?_⟩
  · by_cases ht : cosmicTime (γ s) = height
    · exact Or.inr (hplus s ht)
    · exact Or.inl ht
  · by_cases ht : cosmicTime (γ s) = -height
    · exact Or.inr (hminus s ht)
    · exact Or.inl ht

theorem nullCoords_mem_domain {ε : ℝ} (hε : 0 < ε) (s : ℝ) : nullCoords s ∈ domain ε := by
  refine ⟨nullCircleCoords_mem_good s, ?_, ?_⟩
  · by_cases ht : cosmicTime (nullCoords s) = height
    · right
      rw [nullCoords_eq_cosmic s, ht]
      exact mem_ball_self hε
    · exact Or.inl ht
  · by_cases ht : cosmicTime (nullCoords s) = -height
    · right
      rw [nullCoords_eq_cosmic s, ht]
      exact mem_ball_self hε
    · exact Or.inl ht

theorem nullCoords_mem_carrierSet {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    nullCoords s ∈ carrierSet ε :=
  curve_image_subset_carrierSet ε continuous_nullCoords nullCoords_zero
    (nullCoords_mem_domain hε) s

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
