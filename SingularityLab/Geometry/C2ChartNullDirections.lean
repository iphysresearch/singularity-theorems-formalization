import SingularityLab.Geometry.C2EmbeddedCarrierShrink
import SingularityLab.Geometry.C2SelectedNullNormalization

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- All unit future null directions over a compact parameter piece in one fixed actual atlas
chart. This contains normal and nonnormal directions; the latter need first-order causal exits.
Only the norm, never its derivative, is used. -/
def c2ChartUnitNullBundle {d : ℕ} (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (φ : (Fin d → ℝ) → E) (K : Set (Fin d → ℝ)) : Set ((Fin d → ℝ) × E) :=
  {n | n.1 ∈ K ∧ ‖n.2‖ = 1 ∧ (S.metric e he).g (φ n.1) n.2 n.2 = 0 ∧
    (S.metric e he).g (φ n.1) (S.timeField e he (φ n.1)) n.2 ≤ 0}

/-- Compactness is proved from the actual C² metric and continuous time orientation on the
fixed chart; it is not a compactness provider. -/
theorem isCompact_c2ChartUnitNullBundle {d : ℕ} (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {φ : (Fin d → ℝ) → E} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hφ : ContinuousOn φ K) (htarget : MapsTo φ K e.target) :
    IsCompact (S.c2ChartUnitNullBundle e he φ K) := by
  let L := K ×ˢ Metric.sphere (0 : E) 1
  have hL : IsCompact L := hK.prod (isCompact_sphere 0 1)
  have hφ' : ContinuousOn (fun n : (Fin d → ℝ) × E => φ n.1) L :=
    hφ.comp continuousOn_fst fun _ hn => hn.1
  have hg : ContinuousOn (fun n : (Fin d → ℝ) × E => (S.metric e he).g (φ n.1)) L :=
    (S.metric e he).c2.continuousOn.comp hφ' fun n hn => by
      rw [S.domain]
      exact htarget hn.1
  have hT : ContinuousOn (fun n : (Fin d → ℝ) × E => S.timeField e he (φ n.1)) L :=
    (S.timeField_cont e he).comp hφ' fun n hn => htarget hn.1
  have hf : ContinuousOn (fun n : (Fin d → ℝ) × E =>
      ((S.metric e he).g (φ n.1) n.2 n.2,
       (S.metric e he).g (φ n.1) (S.timeField e he (φ n.1)) n.2)) L :=
    ((hg.clm_apply continuousOn_snd).clm_apply continuousOn_snd).prodMk
      ((hg.clm_apply hT).clm_apply continuousOn_snd)
  have hclosed := hf.preimage_isClosed_of_isClosed hL.isClosed
    ((isClosed_singleton (x := (0 : ℝ))).prod (isClosed_Iic (a := (0 : ℝ))))
  convert hL.of_isClosed_subset hclosed inter_subset_left using 1
  ext n
  simp only [c2ChartUnitNullBundle, L, mem_inter_iff, mem_prod, mem_preimage,
    mem_singleton_iff, mem_Iic, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  tauto

theorem c2ChartUnitNullBundle_future {d : ℕ} (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {φ : (Fin d → ℝ) → E} {K : Set (Fin d → ℝ)}
    (htarget : MapsTo φ K e.target) {n : (Fin d → ℝ) × E}
    (hn : n ∈ S.c2ChartUnitNullBundle e he φ K) :
    (S.metric e he).g (φ n.1) (S.timeField e he (φ n.1)) n.2 < 0 := by
  obtain ⟨hy, hnorm, hnull, hfuture⟩ := hn
  have hk0 : n.2 ≠ 0 := ne_zero_of_norm_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have hm : φ n.1 ∈ (S.metric e he).U := by rw [S.domain]; exact htarget hy
  exact lt_of_le_of_ne hfuture
    (((S.metric e he).lorentz _ hm).T_ne_of_causal
      (S.timeField_timelike e he _ (htarget hy)) hnull.le hk0)

variable {S}

/-- A genuine local compact direction piece, constructed from a selected surface and its exact
embedded-carrier chart. Regularity and source coverage are obtained by shrinking, not assumed.
-/
theorem C2SelectedFutureNullPair.exists_compact_chart_directions
    (P : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall P.u₀ r ⊆ C.parameterDomain ∧
      ContDiffOn ℝ 2 (surfRead (E := E) P.σ P.u₀) (Metric.closedBall P.u₀ r) ∧
      MapsTo (surfRead (E := E) P.σ P.u₀) (Metric.closedBall P.u₀ r)
        (chartAt E (P.σ P.u₀)).target ∧
      IsCompact (S.c2ChartUnitNullBundle (chartAt E (P.σ P.u₀))
        (chart_mem_atlas E (P.σ P.u₀)) (surfRead (E := E) P.σ P.u₀)
        (Metric.closedBall P.u₀ r)) ∧
      (S.c2ChartUnitNullBundle (chartAt E (P.σ P.u₀))
        (chart_mem_atlas E (P.σ P.u₀)) (surfRead (E := E) P.σ P.u₀)
        (Metric.closedBall P.u₀ r)).Nonempty ∧
      ∃ O : Set X, IsOpen O ∧ P.σ P.u₀ ∈ O ∧ P.σ '' Metric.ball P.u₀ r = Z ∩ O := by
  let W : Set (Fin 2 → ℝ) := {u |
    ContDiffAt ℝ 2 (surfRead (E := E) P.σ P.u₀) u ∧
      P.σ u ∈ (chartAt E (P.σ P.u₀)).source}
  have hW : W ∈ 𝓝 P.u₀ :=
    inter_mem (P.plus_normal.2.1.eventually (by norm_num)) P.plus_normal.1
  obtain ⟨r, hr, hball, O, hO, hpO, himage⟩ := C.exists_closedBall_restriction hW
  have hφ : ContDiffOn ℝ 2 (surfRead (E := E) P.σ P.u₀) (Metric.closedBall P.u₀ r) :=
    fun u hu => (hball hu).2.1.contDiffWithinAt
  have htarget : MapsTo (surfRead (E := E) P.σ P.u₀) (Metric.closedBall P.u₀ r)
      (chartAt E (P.σ P.u₀)).target :=
    fun u hu => (chartAt E (P.σ P.u₀)).map_source (hball hu).2.2
  refine ⟨r, hr, fun u hu => (hball hu).1, hφ, htarget,
    isCompact_c2ChartUnitNullBundle S _ _ (isCompact_closedBall _ _) hφ.continuousOn htarget,
    ?_, O, hO, hpO, himage⟩
  refine ⟨(P.u₀, P.unitPlus), Metric.mem_closedBall_self hr.le,
    P.unitPlus_mem.1, P.unitPlus_mem.2.1, ?_⟩
  exact P.unitPlus_mem.2.2.2.le

/-- Compactness of the actual embedded carrier supplies finitely many of the constructed
compact direction pieces. This is a finite chart cover, not yet the glued normal-direction
total space; no global normal-bundle compactness is assumed. -/
theorem C2EmbeddedFutureTrappedSurface.exists_finite_compact_chart_directions
    (D : C2EmbeddedFutureTrappedSurface S) :
    ∃ (F : Finset D.carrier) (P : D.carrier → C2SelectedFutureNullPair S)
      (r : D.carrier → ℝ),
      (∀ i ∈ F, 0 < r i ∧
        IsCompact (S.c2ChartUnitNullBundle (chartAt E ((P i).σ (P i).u₀))
          (chart_mem_atlas E ((P i).σ (P i).u₀)) (surfRead (E := E) (P i).σ (P i).u₀)
          (Metric.closedBall (P i).u₀ (r i))) ∧
        (S.c2ChartUnitNullBundle (chartAt E ((P i).σ (P i).u₀))
          (chart_mem_atlas E ((P i).σ (P i).u₀)) (surfRead (E := E) (P i).σ (P i).u₀)
          (Metric.closedBall (P i).u₀ (r i))).Nonempty) ∧
      ∀ x ∈ D.carrier, ∃ i ∈ F, ∃ u ∈ Metric.ball (P i).u₀ (r i), (P i).σ u = x := by
  classical
  have hlocal : ∀ x : D.carrier, ∃ P : C2SelectedFutureTrappedPoint S,
      P.σ P.u₀ = (x : X) ∧ Nonempty (C2EmbeddedCarrierChart D.carrier P.σ P.u₀) :=
    fun x => D.local_trapped x x.2
  choose P₀ hp hC using hlocal
  let P : D.carrier → C2SelectedFutureNullPair S := fun x => (P₀ x).toC2SelectedFutureNullPair
  let C (x : D.carrier) : C2EmbeddedCarrierChart D.carrier (P x).σ (P x).u₀ :=
    Classical.choice (hC x)
  have hpieces := fun x : D.carrier => (P x).exists_compact_chart_directions (C x)
  choose r hr hsub hdiff htarget hcompact hnonempty O hO hpO himage using hpieces
  have hxO : ∀ x : D.carrier, O x ∈ 𝓝 (x : X) := by
    intro x
    apply (hO x).mem_nhds
    rw [← hp x]
    exact hpO x
  obtain ⟨F, hcover⟩ := D.compact.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩)
    (fun x hx => hxO ⟨x, hx⟩)
  refine ⟨F, P, r, fun i _ => ⟨hr i, hcompact i, hnonempty i⟩, ?_⟩
  intro x hx
  have hc := hcover hx
  simp only [mem_iUnion] at hc
  obtain ⟨i, hi, hxi⟩ := hc
  have hm : x ∈ (P i).σ '' Metric.ball (P i).u₀ (r i) := by
    rw [himage i]
    exact ⟨hx, hxi⟩
  obtain ⟨u, hu, hux⟩ := hm
  exact ⟨i, hi, u, hu, hux⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
