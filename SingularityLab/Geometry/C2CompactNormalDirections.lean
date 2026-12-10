import SingularityLab.Geometry.C2DirectionSphereBundle
import SingularityLab.Geometry.C2EmbeddedChartRead
import SingularityLab.Geometry.C2ChartNullDirections

/-!
# Compact actual future null-normal directions of one embedded carrier

Regular closed parameter balls are constructed by shrinking the actual surface charts.
The null/unit/future conditions and normal equations give compact local sets. Their actual
continuous inclusions into the normalized tangent sphere bundle cover the intrinsic normal set.
No ordering of the two normal rays, global affine scale, expansion regularity, or causal exit
is assumed or claimed here.
-/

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

/-- The normal constraint is the zero continuous linear functional on the actual tangent map. -/
def c2ChartUnitNormalBundle (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (φ : (Fin 2 → ℝ) → E) (K : Set (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × E) :=
  {n | n ∈ S.c2ChartUnitNullBundle e he φ K ∧
    (((S.metric e he).g (φ n.1)) n.2).comp (fderiv ℝ φ n.1) = 0}

theorem isCompact_c2ChartUnitNormalBundle (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {φ : (Fin 2 → ℝ) → E} {K : Set (Fin 2 → ℝ)}
    (hK : IsCompact K) (hφ : ∀ u ∈ K, ContDiffAt ℝ 2 φ u)
    (htarget : MapsTo φ K e.target) :
    IsCompact (S.c2ChartUnitNormalBundle e he φ K) := by
  let N := S.c2ChartUnitNullBundle e he φ K
  have hφc : ContinuousOn φ K := fun u hu => (hφ u hu).continuousAt.continuousWithinAt
  have hN : IsCompact N := S.isCompact_c2ChartUnitNullBundle e he hK hφc htarget
  have hφ' : ContinuousOn (fun n : (Fin 2 → ℝ) × E => φ n.1) N :=
    hφc.comp continuousOn_fst fun _ hn => hn.1
  have hg : ContinuousOn (fun n : (Fin 2 → ℝ) × E => (S.metric e he).g (φ n.1)) N :=
    (S.metric e he).c2.continuousOn.comp hφ' fun n hn => by
      rw [S.domain]
      exact htarget hn.1
  have hD : ContinuousOn (fun n : (Fin 2 → ℝ) × E => fderiv ℝ φ n.1) N := by
    intro n hn
    exact ((hφ n.1 hn.1).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
      continuous_fst.continuousWithinAt
  have hf : ContinuousOn (fun n : (Fin 2 → ℝ) × E =>
      (((S.metric e he).g (φ n.1)) n.2).comp (fderiv ℝ φ n.1)) N :=
    (hg.clm_apply continuousOn_snd).clm_comp hD
  exact hN.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hN.isClosed isClosed_singleton) inter_subset_left

/-- A regular closed parameter ball in one actual chart of exactly the given carrier.
Compactness of its normal directions is a theorem, never a field. -/
structure C2RegularCarrierPatch (Z : Set X) where
  σ : (Fin 2 → ℝ) → X
  u₀ : Fin 2 → ℝ
  carrierChart : C2EmbeddedCarrierChart Z σ u₀
  e : OpenPartialHomeomorph X E
  atlas_mem : e ∈ atlas E X
  r : ℝ
  radius_pos : 0 < r
  parameter_sub : Metric.closedBall u₀ r ⊆ carrierChart.parameterDomain
  source : ∀ u ∈ Metric.closedBall u₀ r, σ u ∈ e.source
  regular : ∀ u ∈ Metric.closedBall u₀ r, ContDiffAt ℝ 2 (fun a => e (σ a)) u
  immersion : ∀ u ∈ Metric.closedBall u₀ r,
    Function.Injective (fderiv ℝ (fun a => e (σ a)) u)

variable {S}

theorem C2SelectedFutureNullPair.exists_regular_carrier_patch
    (P : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀) :
    ∃ Q : C2RegularCarrierPatch (E := E) Z, Q.σ = P.σ ∧ Q.u₀ = P.u₀ ∧
      ∃ O : Set X, IsOpen O ∧ P.σ P.u₀ ∈ O ∧
        Q.σ '' Metric.ball Q.u₀ Q.r = Z ∩ O := by
  let φ := surfRead (E := E) P.σ P.u₀
  have hD : ContinuousAt (fderiv ℝ φ) P.u₀ :=
    P.plus_normal.2.1.continuousAt_fderiv (by norm_num)
  have hI : {u | Function.Injective (fderiv ℝ φ u)} ∈ 𝓝 P.u₀ :=
    hD.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds
      (surfTan_injective S P.plus_normal))
  let W : Set (Fin 2 → ℝ) := {u | ContDiffAt ℝ 2 φ u ∧
    P.σ u ∈ (chartAt E (P.σ P.u₀)).source ∧ Function.Injective (fderiv ℝ φ u)}
  have hW : W ∈ 𝓝 P.u₀ := by
    exact inter_mem (P.plus_normal.2.1.eventually (by norm_num))
      (inter_mem P.plus_normal.1 hI)
  obtain ⟨r, hr, hsub, O, hO, hpO, himage⟩ := C.exists_closedBall_restriction hW
  refine ⟨{
    σ := P.σ
    u₀ := P.u₀
    carrierChart := C
    e := chartAt E (P.σ P.u₀)
    atlas_mem := chart_mem_atlas E (P.σ P.u₀)
    r := r
    radius_pos := hr
    parameter_sub := fun u hu => (hsub hu).1
    source := fun u hu => (hsub hu).2.2.1
    regular := fun u hu => (hsub hu).2.1
    immersion := fun u hu => (hsub hu).2.2.2 }, rfl, rfl, O, hO, hpO, himage⟩

variable (S)

/-- Actual normal directions in the continuous normalized tangent sphere bundle. The witness
is a regular exact parameterization of the same carrier, with no compactness provider. -/
def c2NormalDirectionSet (Z : Set X) : Set (C2DirectionSphereTotalSpace (E := E) (X := X)) :=
  {q | q.proj ∈ Z ∧ ∃ (σ : (Fin 2 → ℝ) → X) (u : Fin 2 → ℝ)
    (_C : C2EmbeddedCarrierChart Z σ u) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
    σ u = q.proj ∧ q.proj ∈ e.source ∧
      ContDiffAt ℝ 2 (fun a => e (σ a)) u ∧
      Function.Injective (fderiv ℝ (fun a => e (σ a)) u) ∧
      (((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X)) q).2 : E) ∈
        S.c2ChartNormalFiber e he (σ u) (fderiv ℝ (fun a => e (σ a)) u)}

namespace C2RegularCarrierPatch

variable {Z : Set X} (Q : C2RegularCarrierPatch (E := E) Z)

noncomputable def normals : Set ((Fin 2 → ℝ) × E) :=
  S.c2ChartUnitNormalBundle Q.e Q.atlas_mem (fun u => Q.e (Q.σ u))
    (Metric.closedBall Q.u₀ Q.r)

theorem isCompact_normals : IsCompact (Q.normals S) :=
  S.isCompact_c2ChartUnitNormalBundle Q.e Q.atlas_mem (isCompact_closedBall _ _)
    Q.regular (fun u hu => Q.e.map_source (Q.source u hu))

theorem continuousOn_σ : ContinuousOn Q.σ (Metric.closedBall Q.u₀ Q.r) := by
  have h : ContinuousOn Q.σ Q.carrierChart.parameterDomain :=
    continuousOn_iff_continuous_domRestrict.mpr Q.carrierChart.embedding.continuous
  exact h.mono Q.parameter_sub

/-- Inclusion of one compact piece of actual normal directions into the continuous sphere
bundle, by the inverse of its actual local trivialization. -/
noncomputable def normalMap (n : Q.normals S) :
    C2DirectionSphereTotalSpace (E := E) (X := X) :=
  (c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.symm
    (Q.σ n.1.1, ⟨n.1.2, n.2.1.2.1⟩)

theorem continuous_normalMap : Continuous (Q.normalMap S) := by
  have hσ : Continuous (fun n : Q.normals S => Q.σ n.1.1) := by
    exact Q.continuousOn_σ.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun n => n.2.1.1)
  have hv : Continuous (fun n : Q.normals S =>
      (⟨n.1.2, n.2.1.2.1⟩ : C2DirectionSphere E)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact (c2DirectionSphereLocalTriv
    (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (hσ.prodMk hv) (fun n => ⟨Q.source n.1.1 n.2.1.1, mem_univ _⟩)

theorem isCompact_range_normalMap : IsCompact (Set.range (Q.normalMap S)) := by
  have : CompactSpace (Q.normals S) := isCompact_iff_compactSpace.mp (Q.isCompact_normals S)
  exact isCompact_range (Q.continuous_normalMap S)

end C2RegularCarrierPatch

variable {S}

/-- Every regular exact carrier chart reads the intrinsic subset as its actual normal fiber. -/
theorem c2NormalDirectionSet_iff_in_patch {Z : Set X}
    (Q : C2RegularCarrierPatch (E := E) Z)
    (q : C2DirectionSphereTotalSpace (E := E) (X := X)) {u : Fin 2 → ℝ}
    (hu : u ∈ Metric.closedBall Q.u₀ Q.r) (hpoint : Q.σ u = q.proj) :
    q ∈ S.c2NormalDirectionSet Z ↔
      ((c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber Q.e Q.atlas_mem (Q.σ u)
          (fderiv ℝ (fun a => Q.e (Q.σ a)) u) := by
  constructor
  · rintro ⟨_, σ, v, C, e, he, hp, hx, hσ, hinj, hn⟩
    have hp' : σ v = Q.σ u := hp.trans hpoint.symm
    have htarget : σ v ∈ Q.e.source := hp' ▸ Q.source u hu
    have hsource : σ v ∈ e.source := hp ▸ hx
    have himage := c2ChartNormalFiber_transport_of_same_carrier (S := S) C
      (Q.carrierChart.recenter (Q.parameter_sub hu)) he Q.atlas_mem
      hsource htarget hσ (Q.regular u hu) hinj (Q.immersion u hu) hp'
    have hmem : c2UnitChartTransport e Q.e (σ v)
        ((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber Q.e Q.atlas_mem (Q.σ u)
          (fderiv ℝ (fun a => Q.e (Q.σ a)) u) := by
      rw [← himage]
      exact ⟨_, hn, rfl⟩
    rw [hp, c2DirectionSphereLocalTriv_change (⟨e, he⟩ : atlas E X)
      ⟨Q.e, Q.atlas_mem⟩ q hx (hpoint ▸ Q.source u hu)] at hmem
    exact hmem
  · intro hn
    have hz : q.proj ∈ Z := by
      rw [← hpoint]
      have h : Q.σ u ∈ Z ∩ Q.carrierChart.ambientDomain := by
        rw [← Q.carrierChart.image_eq]
        exact ⟨u, Q.parameter_sub hu, rfl⟩
      exact h.1
    exact ⟨hz, Q.σ, u, Q.carrierChart.recenter (Q.parameter_sub hu), Q.e, Q.atlas_mem,
      hpoint, hpoint ▸ Q.source u hu, Q.regular u hu, Q.immersion u hu, hn⟩

namespace C2RegularCarrierPatch

variable {Z : Set X} (Q : C2RegularCarrierPatch (E := E) Z)

theorem normalMap_proj (n : Q.normals S) : (Q.normalMap S n).proj = Q.σ n.1.1 := rfl

theorem normalMap_read (n : Q.normals S) :
    ((c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) (Q.normalMap S n)).2 : E) =
      n.1.2 := by
  have h := (c2DirectionSphereLocalTriv
    (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.right_inv
      (show (Q.σ n.1.1, (⟨n.1.2, n.2.1.2.1⟩ : C2DirectionSphere E)) ∈
        (c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).target from
        ⟨Q.source n.1.1 n.2.1.1, mem_univ _⟩)
  exact congrArg (fun p : X × C2DirectionSphere E => (p.2 : E)) h

theorem range_normalMap_subset : Set.range (Q.normalMap S) ⊆ S.c2NormalDirectionSet Z := by
  rintro q ⟨n, rfl⟩
  apply (c2NormalDirectionSet_iff_in_patch Q (Q.normalMap S n) n.2.1.1
    (Q.normalMap_proj n).symm).mpr
  rw [Q.normalMap_read]
  refine ⟨n.2.1.2.1, n.2.1.2.2.1, ?_, ?_⟩
  · intro w
    have h := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L w) n.2.2
    exact h
  · exact S.c2ChartUnitNullBundle_future Q.e Q.atlas_mem
      (fun u hu => Q.e.map_source (Q.source u hu)) n.2.1

theorem mem_range_normalMap {q : C2DirectionSphereTotalSpace (E := E) (X := X)}
    (hq : q ∈ S.c2NormalDirectionSet Z) {u : Fin 2 → ℝ}
    (hu : u ∈ Metric.closedBall Q.u₀ Q.r) (hpoint : Q.σ u = q.proj) :
    q ∈ Set.range (Q.normalMap S) := by
  let v : E := ((c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) q).2 : E)
  obtain ⟨hnorm, hnull, hnormal, hfuture⟩ :=
    (c2NormalDirectionSet_iff_in_patch Q q hu hpoint).mp hq
  have hn : (u, v) ∈ Q.normals S := by
    refine ⟨⟨hu, hnorm, hnull, hfuture.le⟩, ?_⟩
    ext w
    exact hnormal w
  refine ⟨⟨(u, v), hn⟩, ?_⟩
  have heq : (Q.σ u, (⟨v, hnorm⟩ : C2DirectionSphere E)) =
      c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X) q := by
    apply Prod.ext
    · exact hpoint
    · apply Subtype.ext
      rfl
  change (c2DirectionSphereLocalTriv
    (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.symm _ = q
  rw [heq]
  exact (c2DirectionSphereLocalTriv
    (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).toOpenPartialHomeomorph.left_inv
      (show q ∈ (c2DirectionSphereLocalTriv (⟨Q.e, Q.atlas_mem⟩ : atlas E X)).source from by
        change q.proj ∈ Q.e.source
        rw [← hpoint]
        exact Q.source u hu)

end C2RegularCarrierPatch

/-- All actual future null-normal directions of the same compact embedded surface form a
compact subset of the continuous sphere bundle. Compactness is not a hypothesis. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_normalDirections
    (D : C2EmbeddedFutureTrappedSurface S) : IsCompact (S.c2NormalDirectionSet D.carrier) := by
  classical
  have hlocal : ∀ x : D.carrier, ∃ Q : C2RegularCarrierPatch (E := E) D.carrier,
      Q.σ Q.u₀ = (x : X) ∧ ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
        Q.σ '' Metric.ball Q.u₀ Q.r = D.carrier ∩ O := by
    intro x
    obtain ⟨P, hp, ⟨C⟩⟩ := D.local_trapped x x.2
    obtain ⟨Q, hσ, hu, O, hO, hpO, himage⟩ :=
      P.toC2SelectedFutureNullPair.exists_regular_carrier_patch C
    refine ⟨Q, ?_, O, hO, hp ▸ hpO, himage⟩
    rw [hσ, hu]
    exact hp
  choose Q hQ O hO hxO himage using hlocal
  obtain ⟨F, hcover⟩ := D.compact.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩)
    (fun x hx => (hO ⟨x, hx⟩).mem_nhds (hxO ⟨x, hx⟩))
  have heq : S.c2NormalDirectionSet D.carrier = ⋃ i ∈ F, Set.range ((Q i).normalMap S) := by
    ext q
    constructor
    · intro hq
      have hc := hcover hq.1
      simp only [mem_iUnion] at hc
      obtain ⟨i, hi, hqi⟩ := hc
      obtain ⟨u, hu, hpoint⟩ : q.proj ∈ (Q i).σ '' Metric.ball (Q i).u₀ (Q i).r := by
        rw [himage i]
        exact ⟨hq.1, hqi⟩
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi,
        (Q i).mem_range_normalMap hq (Metric.ball_subset_closedBall hu) hpoint⟩⟩
    · intro hq
      simp only [mem_iUnion] at hq
      obtain ⟨i, _, hi⟩ := hq
      exact (Q i).range_normalMap_subset hi
  rw [heq]
  exact F.finite_toSet.isCompact_biUnion fun i _ => (Q i).isCompact_range_normalMap S

/-- Nonemptiness belongs to the same actual surface and actual normal direction total space. -/
theorem C2EmbeddedFutureTrappedSurface.normalDirections_nonempty
    (D : C2EmbeddedFutureTrappedSurface S) : (S.c2NormalDirectionSet D.carrier).Nonempty := by
  obtain ⟨x, hx⟩ := D.nonempty
  obtain ⟨P, hp, ⟨C⟩⟩ := D.local_trapped x hx
  let Z := c2DirectionSphereCore (E := E) (X := X)
  let v : C2DirectionSphere E := ⟨P.toC2SelectedFutureNullPair.unitPlus,
    P.toC2SelectedFutureNullPair.unitPlus_mem.1⟩
  let q : C2DirectionSphereTotalSpace (E := E) (X := X) := ⟨P.σ P.u₀, v⟩
  refine ⟨q, ?_, P.σ, P.u₀, C, chartAt E (P.σ P.u₀), chart_mem_atlas E _, rfl,
    mem_chart_source E _, P.plus_normal.2.1, surfTan_injective S P.plus_normal, ?_⟩
  · change P.σ P.u₀ ∈ D.carrier
    rwa [hp]
  · have h := congrArg (fun p : X × C2DirectionSphere E => (p.2 : E))
      (Z.localTrivAt_apply_mk (P.σ P.u₀) v)
    change (((c2DirectionSphereLocalTriv
      (⟨chartAt E (P.σ P.u₀), chart_mem_atlas E _⟩ : atlas E X)) q).2 : E) =
        P.toC2SelectedFutureNullPair.unitPlus at h
    rw [h]
    exact P.toC2SelectedFutureNullPair.unitPlus_mem

/-- A public consumer of the constructed compact total space. A continuous observable on
these actual normal directions has compact image. Actual expansion continuity and a global
choice of affine scale are separate geometric obligations, not hypotheses hidden in the bundle.
-/
theorem C2EmbeddedFutureTrappedSurface.normalDirections_image_isCompact
    (D : C2EmbeddedFutureTrappedSurface S) {Y : Type*} [TopologicalSpace Y]
    (f : (S.c2NormalDirectionSet D.carrier) → Y) (hf : Continuous f) :
    IsCompact (Set.range f) := by
  have : CompactSpace (S.c2NormalDirectionSet D.carrier) :=
    isCompact_iff_compactSpace.mp D.isCompact_normalDirections
  exact isCompact_range hf

/-- At a selected point of this same carrier the global direction fiber is the actual selected
unit normal fiber. The preferred chart is used only to state the vector reading. -/
theorem C2SelectedFutureNullPair.normalDirection_mk_mem_iff
    (P : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀) {v : E} (hv : ‖v‖ = 1) :
    (⟨P.σ P.u₀, (⟨v, hv⟩ : C2DirectionSphere E)⟩ :
      C2DirectionSphereTotalSpace (E := E) (X := X)) ∈ S.c2NormalDirectionSet Z ↔
      v ∈ P.unitFutureNormalFiber := by
  let q : C2DirectionSphereTotalSpace (E := E) (X := X) := ⟨P.σ P.u₀, ⟨v, hv⟩⟩
  let c : atlas E X := ⟨chartAt E (P.σ P.u₀), chart_mem_atlas E _⟩
  let B := c2DirectionSphereCore (E := E) (X := X)
  have hread : ((c2DirectionSphereLocalTriv c q).2 : E) = v :=
    congrArg (fun p : X × C2DirectionSphere E => (p.2 : E))
      (B.localTrivAt_apply_mk (P.σ P.u₀) ⟨v, hv⟩)
  constructor
  · rintro ⟨_, σ, u, C', e, he, hp, hx, hσ, hinj, hn⟩
    have himage := c2ChartNormalFiber_transport_of_same_carrier (S := S) C' C
      he c.2 (hp ▸ hx) (hp ▸ mem_chart_source E (P.σ P.u₀))
      hσ P.plus_normal.2.1 hinj (surfTan_injective S P.plus_normal) hp
    have hmem : c2UnitChartTransport e c.1 (σ u)
        ((c2DirectionSphereLocalTriv (⟨e, he⟩ : atlas E X) q).2 : E) ∈
        S.c2ChartNormalFiber c.1 c.2 (P.σ P.u₀)
          (fderiv ℝ (fun a => c.1 (P.σ a)) P.u₀) := by
      rw [← himage]
      exact ⟨_, hn, rfl⟩
    have hpq : σ u = q.proj := hp
    rw [hpq, c2DirectionSphereLocalTriv_change (⟨e, he⟩ : atlas E X) c q hx
      (mem_chart_source E (P.σ P.u₀)), hread] at hmem
    exact hmem
  · intro hn
    have hz : P.σ P.u₀ ∈ Z := by
      have h : P.σ P.u₀ ∈ Z ∩ C.ambientDomain := by
        rw [← C.image_eq]
        exact ⟨P.u₀, C.base_mem, rfl⟩
      exact h.1
    refine ⟨hz, P.σ, P.u₀, C, c.1, c.2, rfl, mem_chart_source E _,
      P.plus_normal.2.1, surfTan_injective S P.plus_normal, ?_⟩
    rw [hread]
    exact hn

/-- The global fiber over every selected point has precisely the two unordered actual rays. -/
theorem C2SelectedFutureNullPair.normalDirection_mk_mem_iff_pair
    (P : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀) (hdim : Module.finrank ℝ E = 4)
    {v : E} (hv : ‖v‖ = 1) :
    (⟨P.σ P.u₀, (⟨v, hv⟩ : C2DirectionSphere E)⟩ :
      C2DirectionSphereTotalSpace (E := E) (X := X)) ∈ S.c2NormalDirectionSet Z ↔
      v = P.unitPlus ∨ v = P.unitMinus := by
  rw [P.normalDirection_mk_mem_iff C hv, P.unitFutureNormalFiber_eq_pair hdim]
  simp only [mem_insert_iff, mem_singleton_iff]

end LorentzSpacetimeC2
end SingularityLab.Geometry
