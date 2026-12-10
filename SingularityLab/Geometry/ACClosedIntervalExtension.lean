-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.ACChartBridge
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Geometry.ACChartBridge
open Set Filter Topology MeasureTheory

/-- Intrinsic local Lipschitz regularity on the actual compact parameter
subtype yields a global Lipschitz constant there. The extension is the
actual clamping construction, not a supplied extension witness. -/
theorem iccExtend_lipschitz_of_locallyLipschitz
    {X : Type*} [PseudoMetricSpace X] {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) (hz : LocallyLipschitz z) :
    ∃ K : NNReal,LipschitzWith K (IccExtend hab z) := by
  letI : CompactSpace (Icc a b) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc a b))
  have hlocal : LocallyLipschitzOn (univ : Set (Icc a b)) z :=
    locallyLipschitzOn_univ.mpr hz
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ : IsCompact (univ : Set (Icc a b))) hlocal
  have hKglobal : LipschitzWith K z := lipschitzOnWith_univ.mp hK
  refine ⟨K,?_⟩
  simpa only [IccExtend,mul_one] using hKglobal.comp (LipschitzWith.projIcc hab)

/-- In particular, a curve genuinely defined only on [a,b] has a PROVED
AC clamped representative on the closed parameter interval. -/
theorem iccExtend_absolutelyContinuous_of_locallyLipschitz
    {X : Type*} [PseudoMetricSpace X] {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) (hz : LocallyLipschitz z) :
    AbsolutelyContinuousOnInterval (IccExtend hab z) a b := by
  obtain ⟨K,hK⟩ := iccExtend_lipschitz_of_locallyLipschitz hab z hz
  exact hK.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Original parameter points are preserved exactly, including endpoints. -/
theorem iccExtend_eq_of_mem {X : Type*} {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) {t : ℝ} (ht : t∈Icc a b) :
    IccExtend hab z t=z ⟨t,ht⟩ := IccExtend_of_mem hab z ht

theorem iccExtend_eq_at_subtype {X : Type*} {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) (t : Icc a b) :
    IccExtend hab z (t:ℝ)=z t := IccExtend_val hab z t

/-- Carrier membership of the intrinsic curve transfers to every point
of the actual clamped representative. No carrier point is invented. -/
theorem iccExtend_mapsTo {X : Type*} {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) (S : Set X) (hS : ∀ t : Icc a b,z t∈S) :
    MapsTo (IccExtend hab z) univ S := by
  intro t _
  exact hS (projIcc a b hab t)

/-- Any other coordinate representative agreeing with the intrinsic curve
on its interval has the SAME germ at every interior parameter. Thus the
intrinsic a.e. derivative can be read using the canonical clamped curve
without any endpoint extension hypothesis. -/
theorem iccExtend_eventuallyEq_of_agree {X : Type*} {a b : ℝ} (hab : a≤b)
    (z : Icc a b → X) (w : ℝ → X)
    (hw : ∀ t (ht : t∈Icc a b),w t=z ⟨t,ht⟩)
    {t : ℝ} (ht : t∈Ioo a b) :
    IccExtend hab z=ᶠ[𝓝 t] w := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (iccExtend_eq_of_mem hab z (Ioo_subset_Icc_self hs)).trans
    (hw s (Ioo_subset_Icc_self hs)).symm

end SingularityLab.Geometry.ACChartBridge
