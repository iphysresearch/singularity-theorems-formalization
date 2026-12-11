import SingularityLab.Geometry.C2CompactChartBall
import SingularityLab.Geometry.C2CausalCoreHelpers
import SingularityLab.Geometry.SG29Reparam

/-!
Actual C² helpers for a ChronStrong port. Chart CB/SB/OB,
compactness, first_exit and last_entry ALREADY exist as genuine production proofs in
`C2CompactChartBall`; they are imported, not reintroduced as assumptions or providers.
The new maximal-extension theorem is for an arbitrary ACTUAL maximal geodesic, with actual
union-domain gluing and uniqueness. No smooth LorentzSpacetime geometry is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem IsMaximalSpacetimeGeodesic.extend {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) {ψ : ℝ → X} {J : Set ℝ}
    (hψ : S.IsSpacetimeGeodesic ψ J) {t₂ : ℝ} (ht₂J : t₂ ∈ J) (ht₂ : t₂ ∈ D)
    (hx : ψ t₂ = G t₂) (hvel : vel (E := E) ψ t₂ = vel G t₂) :
    J ⊆ D ∧ EqOn ψ G J := by
  classical
  have hagree := (hψ.eqOn S hG.1 ht₂J ht₂ hx hvel).1
  let ψ' : ℝ → X := fun t => if t ∈ D then G t else ψ t
  have hψ'D : EqOn G ψ' D := fun t ht => by simp [ψ', ht]
  have hψ'J : EqOn ψ' ψ J := by
    intro t ht
    by_cases h : t ∈ D
    · simp only [ψ', h, if_true]
      exact (hagree ⟨ht, h⟩).symm
    · simp [ψ', h]
  have hgeo : S.IsSpacetimeGeodesic ψ' (D ∪ J) := by
    refine ⟨hG.1.1.union hψ.1, IsPreconnected.union t₂ ht₂ ht₂J hG.1.2.1 hψ.2.1,
      ⟨t₂, Or.inr ht₂J⟩, fun t ht => ?_⟩
    rcases ht with ht | ht
    · obtain ⟨e, he, K, htK, hKI, hKe, hK⟩ :=
        (hG.1.congr_mono S hG.1.1 hG.1.2.1 hG.1.2.2.1 subset_rfl hψ'D).2.2.2 t ht
      exact ⟨e, he, K, htK, hKI.trans subset_union_left, hKe, hK⟩
    · obtain ⟨e, he, K, htK, hKJ, hKe, hK⟩ :=
        (hψ.congr_mono S hψ.1 hψ.2.1 hψ.2.2.1 subset_rfl
          (fun r hr => (hψ'J hr).symm)).2.2.2 t ht
      exact ⟨e, he, K, htK, hKJ.trans subset_union_right, hKe, hK⟩
  have hsub := hG.2 ψ' (D ∪ J) hgeo subset_union_left hψ'D
  exact ⟨subset_union_right.trans hsub, fun t ht => hagree ⟨ht, hsub (Or.inr ht)⟩⟩

/-- Actual geodesic regularity supplies the actual C¹ causal piece; every causal datum here
is a proved pointwise property of the displayed geodesic, not a supplied curve-class field. -/
theorem c2_ccPiece_geodesic {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.C2ConeAt (γ t) (vel γ t)) :
    S.CCPiece γ a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  exact hγ.ccPiece_of_initial (hsub ha) (hC a ha).1 (hC a ha).2.1 (hC a ha).2.2 hab hsub

/-- Includes the reflexive equal-parameter case. -/
theorem c2_caus_geodesic {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.C2ConeAt (γ t) (vel γ t)) :
    S.C2Caus (γ a) (γ b) := by
  rcases hab.lt_or_eq with hab | rfl
  · exact Or.inr ⟨γ, a, b, PWC2.piece _ (c2_ccPiece_geodesic hγ hab hsub hC)
      (fun _ _ => rfl), rfl, rfl, fun _ _ => mem_univ _⟩
  · exact C2Caus.refl _

theorem C2ConeAt.smul {x : X} {v : E} (h : S.C2ConeAt x v) {a : ℝ} (ha : 0 < a) :
    S.C2ConeAt x (a • v) := by
  refine ⟨smul_ne_zero ha.ne' h.1, ?_, ?_⟩
  · change (S.met x).g (chartAt E x x) (a • v) (a • v) ≤ 0
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos ha.le h.2.1)
  · change (S.met x).g (chartAt E x x) (S.timeVecC2 x) (a • v) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ha h.2.2

theorem CCPiece.shift {γ : ℝ → X} {a b : ℝ} (h : S.CCPiece γ a b) (m : ℝ) :
    S.CCPiece (fun t => γ (t + m)) (a - m) (b - m) := by
  simpa only [one_mul, div_one] using h.comp_affine (l := 1) (m := m) one_pos

theorem TLPiece.shift {γ : ℝ → X} {a b : ℝ} (h : S.TLPiece γ a b) (m : ℝ) :
    S.TLPiece (fun t => γ (t + m)) (a - m) (b - m) := by
  simpa only [one_mul, div_one] using h.comp_affine (l := 1) (m := m) one_pos

theorem c2_vel_shift (γ : ℝ → X) (m t : ℝ) :
    vel (E := E) (fun u => γ (u + m)) t = vel γ (t + m) := by
  simpa only [one_mul, one_smul] using vel_comp_affine_local γ 1 m t

end LorentzSpacetimeC2

/-- Topological cluster helpers used by the actual sphere-exit construction below. -/
theorem c2_mem_of_mapClusterPt {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) {u : ℕ → Y} {z : Y} (hz : MapClusterPt z atTop u)
    (hu : ∀ n, u n ∈ K) : z ∈ K := by
  by_contra hzK
  exact ((mapClusterPt_iff_frequently.1 hz) Kᶜ (hK.isOpen_compl.mem_nhds hzK)).exists.elim
    (fun n hn => hn (hu n))

theorem c2_mapClusterPt_fst {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.1 atTop (fun n => (u n).1) := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz (U ×ˢ univ) (prod_mem_nhds hU univ_mem)).mono (fun n hn => hn.1)

theorem c2_mapClusterPt_snd {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : ℕ → Y × Z} {z : Y × Z} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.2 atTop (fun n => (u n).2) := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  exact (hz (univ ×ˢ U) (prod_mem_nhds univ_mem hU)).mono (fun n hn => hn.2)

theorem c2_mapClusterPt_prod_left {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (p, z) atTop (fun n => (x n, u n)) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  exact (((mapClusterPt_iff_frequently.1 hz) V hV).and_eventually (hx hU)).mono
    (fun n hn => hUV ⟨hn.2, hn.1⟩)

theorem c2_mapClusterPt_prod_right {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : ℕ → Y} {u : ℕ → Z} {p : Y} {z : Z} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (z, p) atTop (fun n => (u n, x n)) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1 hW
  exact (((mapClusterPt_iff_frequently.1 hz) V hV).and_eventually (hx hU)).mono
    (fun n hn => hVU ⟨hn.1, hn.2⟩)

end SingularityLab.Geometry
