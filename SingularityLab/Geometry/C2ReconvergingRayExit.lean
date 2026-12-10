import SingularityLab.Geometry.C2HP1970Statement
import SingularityLab.Geometry.C2CausalCoreHelpers
import SingularityLab.Geometry.C2TimeReverse
import SingularityLab.Geometry.SG31Consumer

/-!
Actual metric-only orientation transfer, actual
completeness/Ricci reversal, and SG31-to-SG30 chronological exit of each actual
reconverging ray. No uniform theta hypothesis and no new provider record.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG31Spec SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- SAME curve/domain; orientation reversal does not reflect its parameter. -/
theorem revC2_isMaximalSpacetimeGeodesic {G : ℝ → X} {D : Set ℝ} :
    (revC2 S).IsMaximalSpacetimeGeodesic G D ↔ S.IsMaximalSpacetimeGeodesic G D :=
  Iff.rfl

/-- All fields in these actual Jacobi data are metric-only. In particular theta
has the SAME sign: only time orientation is reversed in this lemma. -/
theorem revC2_nullFrameAlong {d : ℕ} {G : ℝ → X} {D : Set ℝ}
    {l : ℝ → E} {f : Fin d → ℝ → E} :
    (revC2 S).IsNullFrameAlong G l f D ↔ S.IsNullFrameAlong G l f D := by
  constructor <;> intro h
  · exact ⟨h.geod, h.parallel_l, h.parallel, h.null, h.null_l, h.cross,
      h.perp_k, h.perp_l, h.orthonormal⟩
  · exact ⟨h.geod, h.parallel_l, h.parallel, h.null, h.null_l, h.cross,
      h.perp_k, h.perp_l, h.orthonormal⟩

theorem revC2_reconvergingAt {d : ℕ} {G : ℝ → X} {D : Set ℝ} {t θ : ℝ} :
    C2ReconvergingAt (revC2 S) d G D t θ ↔ C2ReconvergingAt S d G D t θ := by
  constructor
  · rintro ⟨l, f, J, hF, hrest⟩
    exact ⟨l, f, J, revC2_nullFrameAlong.mp hF, hrest⟩
  · rintro ⟨l, f, J, hF, hrest⟩
    exact ⟨l, f, J, revC2_nullFrameAlong.mpr hF, hrest⟩

/-- Actual causal completeness is invariant under physical time reversal. -/
theorem C2IsCausallyComplete.reverse_c2 (h : S.C2IsCausallyComplete) :
    (revC2 S).C2IsCausallyComplete := by
  intro G D hG hCD
  have hG' : S.IsMaximalSpacetimeGeodesic (fun u => G (-u))
      ((fun u => -u) ⁻¹' D) := by
    simpa only [revC2_revC2] using hG.reverse_c2
  have hC' : ∀ t ∈ (fun u : ℝ => -u) ⁻¹' D,
      S.C2ConeAt ((fun u => G (-u)) t) (vel (E := E) (fun u => G (-u)) t) := by
    intro t ht
    simpa only [revC2_revC2] using
      (revC2_cone_vel (S := revC2 S) (hCD (-t) ht))
  have hD : (fun u : ℝ => -u) ⁻¹' D = univ := h _ _ hG' hC'
  apply Set.eq_univ_of_forall
  intro t
  have ht : -t ∈ (fun u : ℝ => -u) ⁻¹' D := by rw [hD]; exact mem_univ _
  simpa only [mem_preimage, neg_neg] using ht

/-- Ricci convergence is quadratic in the causal initial vector. -/
theorem C2RicciConvergence.reverse_c2 (h : S.C2RicciConvergence) :
    (revC2 S).C2RicciConvergence := by
  intro x v hv
  have hv' : S.C2ConeAt x (-v) := by
    simpa only [revC2_revC2] using revC2_cone_neg hv
  have hR := h x (-v) hv'
  change 0 ≤ (S.met x).ricci (chartAt E x x) v v
  simpa only [show -v = (-1 : ℝ) • v by simp,
    LorentzMetricC2.ricci_smul_smul, neg_one_sq, one_mul] using hR

/-- The chosen maximal curves need not be definitionally orientation invariant.
Actual initial-value uniqueness proves equality of their ACTUAL domains and EqOn. -/
theorem revC2_maxGeo_domain_eqOn (p : X) (v : E) (t₀ : ℝ) :
    (revC2 S).maxDom p v t₀ = S.maxDom p v t₀ ∧
      EqOn ((revC2 S).maxGeo p v t₀) (S.maxGeo p v t₀) (S.maxDom p v t₀) := by
  obtain ⟨hS0, hSp, hSv, hSm, hSu⟩ := S.maxGeo_spec p v t₀
  obtain ⟨hR0, hRp, hRv, hRm, hRu⟩ := (revC2 S).maxGeo_spec p v t₀
  have hRgeo : S.IsSpacetimeGeodesic ((revC2 S).maxGeo p v t₀)
      ((revC2 S).maxDom p v t₀) := revC2_isSpacetimeGeodesic.mp hRm.1
  have hSgeo : (revC2 S).IsSpacetimeGeodesic (S.maxGeo p v t₀)
      (S.maxDom p v t₀) := revC2_isSpacetimeGeodesic.mpr hSm.1
  obtain ⟨hRS, hRSeq⟩ := hSu _ _ hRgeo hR0 hRp hRv
  obtain ⟨hSR, hSReq⟩ := hRu _ _ hSgeo hS0 hSp hSv
  refine ⟨Subset.antisymm hRS hSR, ?_⟩
  intro t ht
  exact (hSReq ht).symm

/-- On any actual future causal maximal ray, the exact point-source SG31 data
force one finite actual chronological exit under the completeness reductio. -/
theorem c2_chron_exit_of_reconverging
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence)
    {G : ℝ → X} {D : Set ℝ} {t₁ θ₁ : ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (h0 : (0 : ℝ) ∈ D)
    (hC0 : S.C2ConeAt (G 0) (vel (E := E) G 0))
    (hrec : C2ReconvergingAt S 2 G D t₁ θ₁) :
    ∃ t : ℝ, 0 < t ∧ t ∈ D ∧ S.C2Chron (G 0) (G t) := by
  have hCD : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t) :=
    hG.1.future_causal_of_initial h0 hC0.1 hC0.2.1 hC0.2.2
  have hD : D = univ := hcomplete G D hG hCD
  have hnull0 : S.gA G (vel G) (vel G) 0 = 0 := by
    obtain ⟨l, f, J, hF, _⟩ := hrec
    exact hF.null 0 h0
  have hdim' : Module.finrank ℝ E = 2 + 1 + 1 := by omega
  have hRicA : ∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t :=
    fun t ht _ => hRic _ _ (hCD t ht)
  rcases S.c2ActualFocusingConsumer 2 hdim' (by norm_num) G D t₁ θ₁
      hG h0 hnull0 hrec hRicA with
      ⟨b, hbD, ht₁b, hbB, hsub, hcj, hno⟩ | hshort
  · have ht₁pos : 0 < t₁ := by
      obtain ⟨l, f, J, hF, hJ, hJ0, hDJ0, ht₁D, ht₁pos, _⟩ := hrec
      exact ht₁pos
    have h0b : 0 < b := ht₁pos.trans ht₁b
    let t : ℝ := b + 1
    have htD : t ∈ D := by rw [hD]; exact mem_univ _
    have h0t : 0 < t := by dsimp [t]; linarith
    have hbt : b < t := by dsimp [t]; linarith
    have hsubt : Icc (0 : ℝ) t ⊆ D := hG.1.2.1.Icc_subset h0 htD
    have hcc : S.CCPiece G 0 t := hG.1.ccPiece_of_initial h0 hC0.1
      hC0.2.1 hC0.2.2 h0t hsubt
    exact ⟨t, h0t, htD,
      c2Chron_of_conjugate_causal hG.1 hsubt hcc le_rfl hbt hcj⟩
  · have hB : t₁ + (2 : ℝ) / (-θ₁) ∈ D := by rw [hD]; exact mem_univ _
    exact False.elim (lt_irrefl _ (hshort _ hB))

/-- The exact frozen ALL-ray predicate yields an actual past Chron exit on
EACH tested past ray. No direction is chosen in place of the universal input. -/
theorem C2PastConeReconvergence.chron_exit
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence)
    {v : E} (hv : S.C2ConeAt p v)
    (hnull : (S.met p).g (chartAt E p p) v v = 0) :
    ∃ t : ℝ, 0 < t ∧ t ∈ S.maxDom p (-v) 0 ∧
      S.C2Chron (S.maxGeo p (-v) 0 t) p := by
  obtain ⟨t₁, θ₁, hR⟩ := hrec v hv hnull
  obtain ⟨h0, hp, hvel, hm, _⟩ := S.maxGeo_spec p (-v) 0
  have hmax : (revC2 S).IsMaximalSpacetimeGeodesic
      (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) :=
    revC2_isMaximalSpacetimeGeodesic.mpr hm
  have hinit : (revC2 S).C2ConeAt (S.maxGeo p (-v) 0 0)
      (vel (E := E) (S.maxGeo p (-v) 0) 0) := by
    rw [hp, hvel]
    exact revC2_cone_neg hv
  obtain ⟨t, ht, htD, hchron⟩ := c2_chron_exit_of_reconverging (S := revC2 S)
    hdim hcomplete.reverse_c2 hRic.reverse_c2 hmax h0 hinit
    (revC2_reconvergingAt.mpr hR)
  rw [hp] at hchron
  exact ⟨t, ht, htD, revC2_chron.mp hchron⟩

/-- The per-ray result expressed in the REVERSED spacetime's actual chosen
maxGeo family; uniqueness above transports the actual legal parameter/value. -/
theorem C2PastConeReconvergence.rev_chron_exit
    {p : X} (hrec : S.C2PastConeReconvergence p)
    (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (hRic : S.C2RicciConvergence)
    {k : E} (hk : (revC2 S).C2ConeAt p k)
    (hnull : ((revC2 S).met p).g (chartAt E p p) k k = 0) :
    ∃ t : ℝ, 0 < t ∧ t ∈ (revC2 S).maxDom p k 0 ∧
      (revC2 S).C2Chron p ((revC2 S).maxGeo p k 0 t) := by
  have hkv : S.C2ConeAt p (-k) := by
    simpa only [revC2_revC2] using revC2_cone_neg hk
  have hnullv : (S.met p).g (chartAt E p p) (-k) (-k) = 0 := by
    change (S.met p).g (chartAt E p p) k k = 0 at hnull
    simpa only [map_neg, _root_.neg_apply, neg_neg] using hnull
  obtain ⟨t, ht, htD, hc⟩ := hrec.chron_exit hdim hcomplete hRic hkv hnullv
  simp only [neg_neg] at htD hc
  obtain ⟨hD, heq⟩ := revC2_maxGeo_domain_eqOn (S := S) p k 0
  refine ⟨t, ht, by rw [hD]; exact htD, ?_⟩
  rw [heq htD]
  exact revC2_chron.mpr hc

end LorentzSpacetimeC2
end SingularityLab.Geometry
