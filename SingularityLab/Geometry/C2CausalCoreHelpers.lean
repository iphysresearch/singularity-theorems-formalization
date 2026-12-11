import SingularityLab.Geometry.C2CausalSets
import SingularityLab.Geometry.C2Q3Spec
import SingularityLab.Geometry.C2PastCausalRay
import SingularityLab.Geometry.C2GeodesicFuture
import SingularityLab.Geometry.SG30Main

/-!
# Actual closure, compact escape and conjugate-line obstructions

Actual C² helpers towards HP p.538. No provider record, global hyperbolicity, Cauchy surface,
completeness, unproved limit-curve theorem, or legacy hfuture/double-meet input is used.
These helpers do not yet construct the full two-sided limit line or prove p.538.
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

/-- Closure of the actual finite-piece C² causal relation, not closure of a smooth surrogate. -/
def C2JBar (S : LorentzSpacetimeC2 E X) : Set (X × X) :=
  closure {q : X × X | S.C2Caus q.1 q.2}

theorem c2Caus_mem_jbar {x y : X} (h : S.C2Caus x y) : (x, y) ∈ S.C2JBar := subset_closure h

theorem isClosed_c2JBar : IsClosed S.C2JBar := isClosed_closure

/-- The actual closure obstruction used by ChronStrong; a strict reverse relation closes a loop. -/
theorem not_c2Chronological_of_jbar {x y : X} (hxy : S.C2Chron x y)
    (hJ : (y, x) ∈ S.C2JBar) : ¬ S.C2IsChronological := by
  intro hchr
  obtain ⟨U, hU, V, hV, hUV⟩ := S.c2_chron_open hxy
  obtain ⟨⟨y', x'⟩, hmem, hcaus⟩ :=
    mem_closure_iff_nhds.1 hJ (V ×ˢ U) (prod_mem_nhds hV hU)
  exact hchr x' ((hUV x' hmem.2 y' hmem.1).trans_caus hcaus)

/-- Left saturation follows from actual nearby timelike points, endpoint openness and push-up. -/
theorem c2JBar_left {x y z : X} (hxy : S.C2Caus x y) (hJ : (y, z) ∈ S.C2JBar) :
    (x, z) ∈ S.C2JBar := by
  rw [C2JBar, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨x', hx'A, hx'x⟩ := S.exists_c2Chron_near_past x A hA
  have hx'y : S.C2Chron x' y := hx'x.trans_caus hxy
  obtain ⟨U, hU, V, hV, hUV⟩ := S.c2_chron_open hx'y
  obtain ⟨⟨y', z'⟩, hmem, hcaus⟩ :=
    mem_closure_iff_nhds.1 hJ (V ×ˢ B) (prod_mem_nhds hV hB)
  exact ⟨(x', z'), hAB ⟨hx'A, hmem.2⟩,
    ((hUV x' (mem_of_mem_nhds hU) y' hmem.1).trans_caus hcaus).caus⟩

/-- Right saturation is proved directly, without assuming a C² time-reversed spacetime API. -/
theorem c2JBar_right {x y z : X} (hJ : (x, y) ∈ S.C2JBar) (hyz : S.C2Caus y z) :
    (x, z) ∈ S.C2JBar := by
  rw [C2JBar, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨z', hz'B, hzz'⟩ := S.exists_c2Chron_near_future z B hB
  have hyz' : S.C2Chron y z' := hyz.trans_chron hzz'
  obtain ⟨U, hU, V, hV, hUV⟩ := S.c2_chron_open hyz'
  obtain ⟨⟨x', y'⟩, hmem, hcaus⟩ :=
    mem_closure_iff_nhds.1 hJ (A ×ˢ U) (prod_mem_nhds hA hU)
  exact ⟨(x', z'), hAB ⟨hmem.1, hz'B⟩,
    (hcaus.trans_chron (hUV y' hmem.2 z' (mem_of_mem_nhds hV))).caus⟩

theorem c2JBar_saturate {u x y v : X} (hux : S.C2Caus u x)
    (hJ : (x, y) ∈ S.C2JBar) (hyv : S.C2Caus y v) : (u, v) ∈ S.C2JBar :=
  c2JBar_right (c2JBar_left hux hJ) hyv

/-- A recurring actual causal ray converges at a point of strong causality. -/
theorem C2PastCausalRay.tendsto_of_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c) {p : X}
    (hsc : S.C2StronglyCausalAt p) (hfr : ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U) :
    Tendsto c atBot (𝓝 p) := by
  intro U hU
  obtain ⟨V, hV, -, hVc⟩ := hsc U hU
  obtain ⟨t₁, ht₁V, ht₁0⟩ := ((hfr V hV).and_eventually (eventually_le_atBot 0)).exists
  rw [Filter.mem_map, mem_atBot_sets]
  refine ⟨t₁, fun t ht => ?_⟩
  obtain ⟨t₂, ht₂V, ht₂⟩ := ((hfr V hV).and_eventually (eventually_lt_atBot t)).exists
  have hPW : S.IsPWFutureCausalC2 c t₂ t₁ :=
    (hc (t₂ - 1) (by linarith)).restrict (by linarith) (by linarith) ht₁0
  exact hVc c t₂ t₁ ⟨by linarith, hPW⟩ ht₂V ht₁V t ⟨ht₂.le, ht⟩

theorem C2PastCausalRay.not_frequently {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) (p : X) :
    ¬ ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U :=
  fun hfr => hno ⟨p, hc.tendsto_of_frequently (hsc p) hfr⟩

/-- Actual strong causality plus actual absence of a past endpoint gives compact escape. -/
theorem C2PastCausalRay.eventually_not_mem {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) {Q : Set X} (hQ : IsCompact Q) :
    ∀ᶠ t in atBot, c t ∉ Q := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [not_not] at h
  obtain ⟨p, -, hp⟩ := hQ.exists_mapClusterPt_of_frequently h
  exact hc.not_frequently hno hsc p (mapClusterPt_iff_frequently.1 hp)

theorem C2PastCausalRay.exists_not_mem {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) {Q : Set X} (hQ : IsCompact Q) (T : ℝ) :
    ∃ t ≤ T, c t ∉ Q :=
  ((hc.eventually_not_mem hno hsc hQ).and (eventually_le_atBot T)).exists.imp
    (fun _ h => ⟨h.2, h.1⟩)

theorem C2PastCausalRay.tendsto_cocompact {c : ℝ → X} (hc : S.C2PastCausalRay c)
    (hno : C2NoPastEnd c) (hsc : S.C2StronglyCausal) :
    Tendsto (fun n : ℕ => c (-(n : ℝ))) atTop (cocompact X) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
  have h1 := hc.eventually_not_mem hno hsc hQ
  have h2 : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1] with n hn
  exact hQs hn

/-- The actual full-speed SG30 competitor gives actual chronology beyond an interior
conjugate pair. This is a theorem application, not a nonmaximality input field. -/
theorem c2Chron_of_conjugate_causal {G : ℝ → X} {D : Set ℝ} {a b t₀ t₁ : ℝ}
    (hG : S.IsSpacetimeGeodesic G D) (hsub : Icc a b ⊆ D) (hcc : S.CCPiece G a b)
    (hat₀ : a ≤ t₀) (ht₁b : t₁ < b) (hconj : S.IsConjugateAlong G D t₀ t₁) :
    S.C2Chron (G a) (G b) := by
  obtain ⟨d, hT, -, hda, hdb, -, -⟩ :=
    causalConjugateLongerIn S univ isOpen_univ G D a b t₀ t₁ hG hsub hcc hat₀ ht₁b hconj
      (fun _ _ => mem_univ _)
  exact ⟨d, a, b, hT, hda, hdb, fun _ _ => mem_univ _⟩

/-- HP condition (2) excludes every actual entire achronal maximal causal geodesic.
Producing that full line from a compact disconnection is still a separate theorem to port. -/
theorem C2AllCausalGeodesicsConjugate.no_achronal_maximal_causal
    (hconj : S.C2AllCausalGeodesicsConjugate) {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t))
    (hA : S.C2IsAchronal (G '' D)) : False := by
  obtain ⟨t₀, ht₀, t₁, ht₁, ht01, hcj⟩ := hconj G D hG hC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.1.1 t₁ ht₁
  let b := t₁ + δ / 2
  have hb : b ∈ D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [b]
    constructor <;> linarith
  have ht₁b : t₁ < b := by dsimp [b]; linarith
  have hsub : Icc t₀ b ⊆ D := hG.1.2.1.Icc_subset ht₀ hb
  have hcc : S.CCPiece G t₀ b := hG.1.ccPiece_of_initial ht₀ (hC t₀ ht₀).1
    (hC t₀ ht₀).2.1 (hC t₀ ht₀).2.2 (by linarith) hsub
  exact hA ⟨t₀, ht₀, rfl⟩ ⟨b, hb, rfl⟩
    (c2Chron_of_conjugate_causal hG.1 hsub hcc le_rfl ht₁b hcj)

/-- The timelike limit-line case needs length maximality, not achronality. Every compact
subsegment is compared with the original finite-piece causal competitor class on all of X.
This property must be CONSTRUCTED by the two-sided near-maximal-curve argument. -/
theorem C2AllCausalGeodesicsConjugate.no_lengthMax_maximal_causal
    (hconj : S.C2AllCausalGeodesicsConjugate) {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t))
    (hL : ∀ a ∈ D, ∀ b ∈ D, a < b → SG29Spec.LengthMaxIn S univ G a b) : False := by
  obtain ⟨t₀, ht₀, t₁, ht₁, ht01, hcj⟩ := hconj G D hG hC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.1.1 t₁ ht₁
  let b := t₁ + δ / 2
  have hb : b ∈ D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [b]
    constructor <;> linarith
  have ht₁b : t₁ < b := by dsimp [b]; linarith
  have ht₀b : t₀ < b := ht01.trans ht₁b
  have hsub : Icc t₀ b ⊆ D := hG.1.2.1.Icc_subset ht₀ hb
  have hcc : S.CCPiece G t₀ b := hG.1.ccPiece_of_initial ht₀ (hC t₀ ht₀).1
    (hC t₀ ht₀).2.1 (hC t₀ ht₀).2.2 ht₀b hsub
  exact maximalCausalNoInteriorConjugate S univ isOpen_univ G D t₀ b hG.1 hsub hcc
    (hL t₀ ht₀ b hb ht₀b) t₀ t₁ le_rfl ht01 ht₁b hcj

/-- The existing one-sided boundary generator excludes a conjugate pair strictly inside
its past boundary part; it does NOT exclude arbitrary pairs in its future continuation. -/
theorem no_past_interior_conjugate_on_boundary {A : Set X} {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) (h0 : (0 : ℝ) ∈ D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t))
    (hfront : ∀ t ∈ D, t ≤ 0 → G t ∈ frontier (S.C2IFut A))
    {t₀ t₁ : ℝ} (hcj : S.IsConjugateAlong G D t₀ t₁) (ht₁ : t₁ < 0) : False := by
  have ht₀D := hcj.2.1
  have ht₁D := hcj.2.2.1
  have ht01 := hcj.2.2.2.1
  let b := t₁ / 2
  have htb : t₁ < b := by dsimp [b]; linarith
  have hb0 : b ≤ 0 := by dsimp [b]; linarith
  have hbD : b ∈ D := hG.2.1.Icc_subset ht₁D h0 ⟨htb.le, hb0⟩
  have hsub : Icc t₀ b ⊆ D := hG.2.1.Icc_subset ht₀D hbD
  have hcc : S.CCPiece G t₀ b := hG.ccPiece_of_initial ht₀D (hC t₀ ht₀D).1
    (hC t₀ ht₀D).2.1 (hC t₀ ht₀D).2.2 (by linarith) hsub
  exact not_c2Chron_of_mem_frontier (hfront t₀ ht₀D (by linarith)) (hfront b hbD hb0)
    (c2Chron_of_conjugate_causal hG hsub hcc le_rfl htb hcj)

end LorentzSpacetimeC2
end SingularityLab.Geometry
