import SingularityLab.Geometry.C2RadialBase
import SingularityLab.Geometry.C2ConjAlong
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
C¹ chart representatives on actual compact atlas cells.

An actual globally C¹ chart representative on a compact real cell is CONSTRUCTED by a smooth
cutoff. Its topological support lies in the actual open C¹ locus. At points outside that
topological support, an actual zero GERM proves smoothness; a value-zero argument is not used.
The null-frame normalization and overlap vector compatibility are actual chart dictionaries.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Manifold Function LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth cutoff equal to one NEAR the whole compact cell, with compact topological
support inside the ACTUAL open C¹ locus of the given function. -/
theorem c2_exists_cutoff_on_c1_cell {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ᶠ t in 𝓝ˢ (Icc a b), χ t = 1) ∧
      tsupport χ ⊆ {t : ℝ | ContDiffAt ℝ 1 f t} := by
  let O : Set ℝ := {t | ContDiffAt ℝ 1 f t}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun t ht => by
    change ContDiffAt ℝ 1 f t at ht
    exact ht.eventually (by simp)
  let W : Set ℝ := O ∩ Ioo (a - 1) (b + 1)
  have hW : IsOpen W := hO.inter isOpen_Ioo
  have hKW : Icc a b ⊆ W := by
    intro t ht
    exact ⟨hf t ht, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨V, hV, hKV, hclV⟩ := normal_exists_closure_subset isClosed_Icc hW hKW
  obtain ⟨χ, hχ1, hχ0, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, ℝ))
      (n := (⊤ : ℕ∞)) (s := Icc a b) (t := V) isClosed_Icc
      (by simpa only [hV.interior_eq] using hKV)
  have hsupp : support (χ : ℝ → ℝ) ⊆ V := by
    intro t ht
    by_contra htv
    exact ht (hχ0 t htv)
  have htsupp : tsupport (χ : ℝ → ℝ) ⊆ closure V := closure_mono hsupp
  have hcpt : HasCompactSupport (χ : ℝ → ℝ) := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Icc (a - 1) (b + 1)))
      (isClosed_tsupport _)
    intro t ht
    exact ⟨(hclV (htsupp ht)).2.1.le, (hclV (htsupp ht)).2.2.le⟩
  exact ⟨χ, χ.contMDiff.contDiff, hcpt, hχ1,
    fun t ht => (hclV (htsupp ht)).1⟩

/-- Multiplication by the constructed cutoff gives an actual global C¹ extension, agreeing
with the original field on a neighbourhood of every cell point, not just at that point. -/
theorem c2_exists_global_c1_extension_on_cell {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t) :
    ∃ F : ℝ → E, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      EqOn F f (Icc a b) ∧ ∀ t ∈ Icc a b, F =ᶠ[𝓝 t] f := by
  obtain ⟨χ, hχ, hχcpt, hχ1, hχsupp⟩ := c2_exists_cutoff_on_c1_cell hf
  let F : ℝ → E := fun t => χ t • f t
  have hFC1 : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport χ
    · exact (hχ.of_le (by simp)).contDiffAt.smul (hχsupp ht)
    · have hzero : F =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with r hr
        simp only [F, hr, Pi.zero_apply, zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : E)) t).congr_of_eventuallyEq hzero
  have hFcpt : HasCompactSupport F :=
    IsCompact.of_isClosed_subset hχcpt (isClosed_tsupport F) (tsupport_smul_subset_left χ f)
  have hnear : ∀ t ∈ Icc a b, F =ᶠ[𝓝 t] f := by
    intro t ht
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet ht)] with r hr
    simp only [F, hr, one_smul]
  exact ⟨F, hFC1, hFcpt, fun t ht => (hnear t ht).self_of_nhds, hnear⟩

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- A genuine C1Along field on an actual geodesic gives a global C¹ representative for EACH
constructed atlas cell. The source cover and cell inclusion are the finite subdivision's
actual conclusions. No chart-extension provider is required. -/
theorem c2_chart_representative_extension (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L : ℝ → E} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (hL : C1Along γ L I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source) :
    ∃ Le : ℝ → E, ContDiff ℝ 1 Le ∧ HasCompactSupport Le ∧
      EqOn Le (rep e γ L) (Icc a b) ∧
      ∀ t ∈ Icc a b, Le =ᶠ[𝓝 t] rep e γ L := by
  apply c2_exists_global_c1_extension_on_cell
  intro t ht
  exact (S.contDiffAt_radialZeta hγ hL he (hI ht) (hsrc t ht)).snd

/-- The actual null partner normalization becomes the SG40 chart normalization on the cell.
The representative extension agrees with the physical field; γ's velocity is not replaced.
-/
theorem c2_chart_extension_normalization (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L Le : ℝ → E} {a b : ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source)
    (hLe : EqOn Le (rep e γ L) (Icc a b))
    (hn : ∀ t ∈ I, S.gA γ L (vel γ) t = -1) :
    ∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (Le t)
      (deriv (fun r => e (γ r)) t) = -1 := by
  intro t ht
  rw [hLe ht, deriv_chart (hγ.curveDiffAt S (hI ht)) he (hsrc t ht)]
  rw [← S.gA_chart he (hsrc t ht)]
  exact hn t (hI ht)

/-- For a genuine null frame the parallel partner supplies BOTH the C¹ regularity and the
normalization, so no new unproved field inputs remain at this step. -/
theorem c2_nullFrame_chart_partner_extension (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {L : ℝ → E} {d : ℕ} {screen : Fin d → ℝ → E}
    (F : S.IsNullFrameAlong γ L screen I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ}
    (hI : Icc a b ⊆ I) (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source) :
    ∃ Le : ℝ → E, ContDiff ℝ 1 Le ∧ HasCompactSupport Le ∧
      EqOn Le (rep e γ L) (Icc a b) ∧
      (∀ t ∈ Icc a b, Le =ᶠ[𝓝 t] rep e γ L) ∧
      ∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (Le t)
        (deriv (fun r => e (γ r)) t) = -1 := by
  obtain ⟨Le, hC1, hcpt, heq, hnear⟩ := c2_chart_representative_extension S F.geod
    (S.c1Along_of_parallel F.geod F.parallel_l) he hI hsrc
  refine ⟨Le, hC1, hcpt, heq, hnear,
    c2_chart_extension_normalization S F.geod he hI hsrc heq ?_⟩
  intro t ht
  change (S.met (γ t)).g (chartAt E (γ t) (γ t)) (L t) (vel γ t) = -1
  rw [(S.met (γ t)).symm (S.met_mem_U (γ t))]
  exact F.cross t ht

/-- Two independently constructed chart extensions automatically match under the ACTUAL
tangent transition wherever they both agree with one physical field. This is exactly the
vector compatibility needed by the nonlinear mismatch theorem at a junction. -/
theorem c2_chart_extensions_transition
    {γ : ℝ → X} {L LeL LeR : ℝ → E} {t : ℝ}
    {eL eR : OpenPartialHomeomorph X E} (heL : eL ∈ atlas E X) (heR : eR ∈ atlas E X)
    (hsL : γ t ∈ eL.source) (hsR : γ t ∈ eR.source)
    (hL : LeL t = rep eL γ L t) (hR : LeR t = rep eR γ L t) :
    LeR t = trD eL eR (γ t) (LeL t) := by
  rw [hL, hR]
  exact rep_eq_trD_rep heL heR hsL hsR

end SingularityLab.Geometry
