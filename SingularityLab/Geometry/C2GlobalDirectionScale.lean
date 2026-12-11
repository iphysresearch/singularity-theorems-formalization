import SingularityLab.Geometry.C2CompactNormalDirections
import Mathlib.Topology.PartitionOfUnity

/-!
# A constructed global positive scale on actual tangent directions over a compact carrier

A finite subordinate partition of unity is derived from compactness of the carrier. The
weighted actual chart norms define a positive homogeneous scale, invariant under actual trD
transport and jointly continuous in each chart. Its normalization therefore selects one actual
vector in every positive ray. Neither the chart norm nor the time fields are differentiated.
The result is a continuous scale; no C¹ normalization or expansion regularity is claimed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Finite actual atlas cover with a constructed subordinate continuous partition of unity.
The existence theorem below derives this data from carrier compactness alone. -/
structure C2AtlasScaleCover (Z : Set X) where
  centers : Finset Z
  partition : PartitionOfUnity centers Z
  subordinate : partition.IsSubordinate
    (fun i => {x : Z | (x : X) ∈ (chartAt E ((i : Z) : X)).source})

theorem exists_c2AtlasScaleCover {Z : Set X} (hZ : IsCompact Z) :
    Nonempty (C2AtlasScaleCover (E := E) Z) := by
  classical
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  obtain ⟨F, hcover⟩ := hZ.elim_nhds_subcover' (fun x hx => (chartAt E x).source)
    (fun x _ => (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  let U : F → Set Z := fun i => {x : Z | (x : X) ∈ (chartAt E ((i : Z) : X)).source}
  have hUopen : ∀ i, IsOpen (U i) := fun i =>
    (chartAt E ((i : Z) : X)).open_source.preimage continuous_subtype_val
  have hUcover : (univ : Set Z) ⊆ ⋃ i, U i := by
    intro x _
    have h := hcover x.2
    simp only [mem_iUnion] at h
    obtain ⟨i, hi, hxi⟩ := h
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U hUopen (locallyFinite_of_finite _) hUcover
  exact ⟨⟨F, ρ, hρ⟩⟩

/-- Joint continuity of the actual linear chart transport before norm normalization. -/
theorem continuousAt_c2ChartVectorTransport {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (v : E) :
    ContinuousAt (fun p : X × E => trD e e' p.1 p.2) (x, v) := by
  have htrans := transition_contDiffAt he he' (mem_transition_source hx hx')
  have hD : ContinuousAt (fun y : X => trD e e' y) x :=
    (htrans.continuousAt_fderiv (by simp)).comp (e.continuousAt hx)
  have hDp : ContinuousAt (fun p : X × E => trD e e' p.1) (x, v) :=
    hD.comp_of_eq continuousAt_fst rfl
  exact hDp.clm_apply continuousAt_snd

namespace C2AtlasScaleCover

variable {Z : Set X} (C : C2AtlasScaleCover (E := E) Z)

noncomputable def chart (i : C.centers) : atlas E X :=
  ⟨chartAt E ((i : Z) : X), chart_mem_atlas E _⟩

/-- An actual positive homogeneous fiber scale read in e; the finite summands whose charts
are unavailable vanish by subordination. No chart norm is differentiated. -/
noncomputable def mass (e : OpenPartialHomeomorph X E) (x : Z) (v : E) : ℝ :=
  ∑ i : C.centers, C.partition i x * ‖trD e (C.chart i).1 x v‖

theorem source_of_weight_ne_zero {i : C.centers} {x : Z}
    (h : C.partition i x ≠ 0) : (x : X) ∈ (C.chart i).1.source :=
  C.subordinate i (subset_tsupport _ h)

theorem mass_nonneg (e : OpenPartialHomeomorph X E) (x : Z) (v : E) :
    0 ≤ C.mass e x v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (C.partition.nonneg i x) (norm_nonneg _)

theorem mass_pos {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {x : Z} (hx : (x : X) ∈ e.source) {v : E} (hv : v ≠ 0) : 0 < C.mass e x v := by
  classical
  obtain ⟨i, hi⟩ := C.partition.exists_pos (mem_univ x)
  have hxi := C.source_of_weight_ne_zero hi.ne'
  have hne : trD e (C.chart i).1 x v ≠ 0 := by
    intro h
    apply hv
    apply trD_injective he (C.chart i).2 hx hxi
    simpa only [map_zero] using h
  exact (mul_pos hi (norm_pos_iff.mpr hne)).trans_le
    (Finset.single_le_sum (f := fun j : C.centers =>
      C.partition j x * ‖trD e (C.chart j).1 x v‖) (fun j _ =>
      mul_nonneg (C.partition.nonneg j x) (norm_nonneg _)) (Finset.mem_univ i))

theorem mass_pos_smul (e : OpenPartialHomeomorph X E) (x : Z) (v : E)
    {a : ℝ} (ha : 0 ≤ a) : C.mass e x (a • v) = a * C.mass e x v := by
  classical
  simp only [mass, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The weighted norm scale is invariant under the actual tangent coordinate change. -/
theorem mass_transport {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : Z}
    (hx : (x : X) ∈ e.source) (hx' : (x : X) ∈ e'.source) (v : E) :
    C.mass e' x (trD e e' x v) = C.mass e x v := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hρ : C.partition i x = 0
  · simp only [hρ, zero_mul]
  · have hxi := C.source_of_weight_ne_zero hρ
    have h := congrArg (fun L : E →L[ℝ] E => L v)
      (trD_comp he he' (C.chart i).2 hx hx' hxi)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h]

theorem continuousAt_mass {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {x : Z} (hx : (x : X) ∈ e.source) (v : E) :
    ContinuousAt (fun p : Z × E => C.mass e p.1 p.2) (x, v) := by
  classical
  have hterm : ∀ i : C.centers, ContinuousAt (fun p : Z × E =>
      C.partition i p.1 * ‖trD e (C.chart i).1 p.1 p.2‖) (x, v) := by
    intro i
    by_cases hi : x ∈ tsupport (C.partition i)
    · have hxi : (x : X) ∈ (C.chart i).1.source := C.subordinate i hi
      have hp : ContinuousAt (fun p : Z × E => ((p.1 : X), p.2)) (x, v) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk continuousAt_snd
      have ht := (continuousAt_c2ChartVectorTransport he (C.chart i).2 hx hxi v).comp_of_eq hp rfl
      exact ((C.partition i).continuous.continuousAt.comp_of_eq continuousAt_fst rfl).mul ht.norm
    · have hzero : ∀ᶠ p : Z × E in 𝓝 (x, v), C.partition i p.1 = 0 :=
        continuousAt_fst.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hi)
      apply (continuousAt_const : ContinuousAt (fun _ : Z × E => (0 : ℝ))
        (x, v)).congr_of_eventuallyEq
      filter_upwards [hzero] with p hp
      simp only [hp, zero_mul]
  change ContinuousAt (fun p : Z × E =>
    ∑ i : C.centers, C.partition i p.1 * ‖trD e (C.chart i).1 p.1 p.2‖) (x, v)
  have hsum : ∀ F : Finset C.centers, ContinuousAt (fun p : Z × E =>
      ∑ i ∈ F, C.partition i p.1 * ‖trD e (C.chart i).1 p.1 p.2‖) (x, v) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : Z × E => (0 : ℝ)) (x, v))
    | @insert i F hi ih =>
      simpa only [Finset.sum_insert hi] using (hterm i).fun_add ih
  simpa only using hsum Finset.univ

/-- The fixed global scale is imposed by positive constant multiplication in each fiber. -/
noncomputable def normalize (e : OpenPartialHomeomorph X E) (x : Z) (v : E) : E :=
  (C.mass e x v)⁻¹ • v

theorem normalize_ne_zero {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {x : Z} (hx : (x : X) ∈ e.source) {v : E} (hv : v ≠ 0) :
    C.normalize e x v ≠ 0 :=
  smul_ne_zero (inv_ne_zero (C.mass_pos he hx hv).ne') hv

theorem mass_normalize {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {x : Z} (hx : (x : X) ∈ e.source) {v : E} (hv : v ≠ 0) :
    C.mass e x (C.normalize e x v) = 1 := by
  rw [normalize, C.mass_pos_smul _ _ _ (inv_pos.mpr (C.mass_pos he hx hv)).le,
    inv_mul_cancel₀ (C.mass_pos he hx hv).ne']

theorem normalize_pos_smul (e : OpenPartialHomeomorph X E) (x : Z) (v : E)
    {a : ℝ} (ha : 0 < a) : C.normalize e x (a • v) = C.normalize e x v := by
  rw [normalize, C.mass_pos_smul _ _ _ ha.le]
  simp only [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  rfl

theorem normalize_transport {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : Z}
    (hx : (x : X) ∈ e.source) (hx' : (x : X) ∈ e'.source) (v : E) :
    trD e e' x (C.normalize e x v) = C.normalize e' x (trD e e' x v) := by
  simp only [normalize, map_smul, C.mass_transport he he' hx hx']

theorem normalize_unitChartTransport {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : Z}
    (hx : (x : X) ∈ e.source) (hx' : (x : X) ∈ e'.source) {v : E} (hv : v ≠ 0) :
    C.normalize e' x (c2UnitChartTransport e e' x v) =
      trD e e' x (C.normalize e x v) := by
  have hne : trD e e' x v ≠ 0 := by
    intro h
    apply hv
    apply trD_injective he he' hx hx'
    simpa only [map_zero] using h
  rw [c2UnitChartTransport, c2UnitDirection,
    C.normalize_pos_smul _ _ _ (inv_pos.mpr (norm_pos_iff.mpr hne))]
  exact (C.normalize_transport he he' hx hx' v).symm

theorem continuousAt_normalize {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {x : Z} (hx : (x : X) ∈ e.source) {v : E} (hv : v ≠ 0) :
    ContinuousAt (fun p : Z × E => C.normalize e p.1 p.2) (x, v) :=
  ((C.continuousAt_mass he hx v).inv₀ (C.mass_pos he hx hv).ne').smul continuousAt_snd

end C2AtlasScaleCover
end SingularityLab.Geometry
