import SingularityLab.Geometry.C2PointConeArea
import SingularityLab.Geometry.SG31Conj
import SingularityLab.Geometry.C2GeodesicFuture
import SingularityLab.Geometry.C2HP1970Statement

/-!
Actual cone-area/point-source trigger bridge,
including a ray already conjugate to the vertex and negative theta after an
earlier caustic. The angular family, Gram area and log derivative are ACTUAL
geometric definitions, not screen-matrix fields. The first-caustic and MVT
argument constructs a regular negative-expansion section. No Ricci/completeness
or HP conclusion is assumed. All-ray consumers retain every original v.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE SG31Spec
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Actual area changes from diverging to reconverging BEFORE its first caustic.
Every term is read from the actual cone's angular initial-value family. -/
def C2PointConeAreaReconvergingWith (p : X) (k l₀ : E) (f₀ : Fin 2 → E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ∈ S.maxDom p k 0 ∧
    (∀ s : ℝ, 0 < s → s ≤ b → s ∈ S.maxDom p k 0 ∧ 0 < S.c2PointConeArea p k l₀ f₀ s) ∧
    0 < S.c2PointConeTheta p k l₀ f₀ a ∧ S.c2PointConeTheta p k l₀ f₀ b < 0

def C2PointConeAreaReconvergingDir (p : X) (k : E) : Prop :=
  ∃ (l₀ : E) (f₀ : Fin 2 → E), S.C2PointConeFrame p k l₀ f₀ ∧
    S.C2PointConeAreaReconvergingWith p k l₀ f₀

/-- The geometric trigger allows an already-conjugate ray as well as the exact
point-source screen input. Their relation to ACTUAL area is proved below. -/
def C2PointConeTrigger (p : X) (k : E) : Prop :=
  (∃ b : ℝ, 0 < b ∧ b ∈ S.maxDom p k 0 ∧
    S.IsConjugateAlong (S.maxGeo p k 0) (S.maxDom p k 0) 0 b) ∨
  ∃ t₁ θ₁ : ℝ, C2ReconvergingAt S 2 (S.maxGeo p k 0) (S.maxDom p k 0) t₁ θ₁

variable {S} [Fact (Module.finrank ℝ E = 4)]
variable {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

theorem C2PointConeFrame.ne_zero (hF : S.C2PointConeFrame p k l₀ f₀) : k ≠ 0 := by
  intro hz
  have h := hF.cross
  rw [hz, map_zero, zero_apply] at h
  norm_num at h

theorem c2PointConeArea_nonneg (t : ℝ) : 0 ≤ S.c2PointConeArea p k l₀ f₀ t :=
  Real.sqrt_nonneg _

/-- Genuine actual linear Jacobi algebra for the longitudinal component. -/
theorem IsJacobiAlong.c2_add_tangent {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) {J : ℝ → E} (hJ : S.IsJacobiAlong G J D) (c : ℝ) :
    S.IsJacobiAlong G (fun t => J t + (c * t) • vel G t) D ∧
      ∀ t ∈ D, S.covDA G (fun t => J t + (c * t) • vel G t) t =
        S.covDA G J t + c • vel G t := by
  obtain ⟨hT, hDT⟩ := S.tangent_jacobi hG c 0
  simp only [sub_zero] at hT hDT
  obtain ⟨h1, h2⟩ := IsJacobiAlong.sum S hG (Finset.univ : Finset (Fin 2)) ![1, 1]
    (J := ![J, fun t => (c * t) • vel G t]) (by
      intro m _
      fin_cases m
      · exact hJ
      · exact hT)
  have hf : (fun t => ∑ m ∈ (Finset.univ : Finset (Fin 2)),
      (![1, 1] : Fin 2 → ℝ) m • (![J, fun t => (c * t) • vel G t] : Fin 2 → ℝ → E) m t) =
      (fun t => J t + (c * t) • vel G t) := by funext t; simp [Fin.sum_univ_two]
  rw [hf] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  rw [h2 t ht]
  simp [Fin.sum_univ_two, hDT t ht]

theorem C2PointConeFrame.coneMatA_det_eq_zero_iff (hF : S.C2PointConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0))
    (h0 : ∀ j, f j 0 = f₀ j) {b : ℝ} (hb : b ∈ S.maxDom p k 0) (hb0 : 0 < b) :
    (S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) b).det = 0 ↔
      S.IsConjugateAlong (S.maxGeo p k 0) (S.maxDom p k 0) 0 b := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := (S.maxGeo_spec p k 0).2.2.2.1.1
  obtain ⟨h0D, hp, hv, -, -⟩ := S.maxGeo_spec p k 0
  constructor
  · intro hdet
    exact (S.detZeroConjNull 2 hdim _ _ _ _ _ 0 b hL
      (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1) h0D hb hb0
      (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.1)
      (fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.2.trans (h0 j).symm) hdet).1
  · rintro ⟨-, -, -, -, J, hJ, hJ0, hDJ0, hJb⟩
    set v := S.covDA (S.maxGeo p k 0) J 0 with hv_def
    have hkv : (S.met p).g (chartAt E p p) k v = 0 := by
      have h := (S.conjugate_orthogonal hγ h0D hb hb0 hJ hJ0 hDJ0 hJb).1 0 h0D
      have h' := h.2
      rw [c2_gA_maxGeo_zero, hv] at h'
      exact h'
    set c : Fin 2 → ℝ := fun i => (S.met p).g (chartAt E p p) (f₀ i) v with hc_def
    set β : ℝ := -(S.met p).g (chartAt E p p) l₀ v with hβ_def
    have hvexp : v = β • k + ∑ i, c i • f₀ i :=
      FormAlg.null_expand ((S.met p).isSymmForm_g (S.met_mem_U p)) hF.null_k hF.null_l
        hF.cross hF.perp_k hF.perp_l hF.orthonormal hdim hkv
    obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun i _ =>
      (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ i).1
    obtain ⟨hW, hDW⟩ := IsJacobiAlong.c2_add_tangent hγ hJs β
    have hJW := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJ hW h0D
      (by simp [hJ0, (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ _).2.1]) (by
        rw [hDW 0 h0D, hDs 0 h0D, hv]
        simp only [fun i => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ i).2.2]
        rw [← hv_def, hvexp, add_comm]) hb
    simp only at hJW
    rw [hJb] at hJW
    have hvel : vel (E := E) (S.maxGeo p k 0) b ≠ 0 :=
      hγ.vel_ne_zero_of_initial h0D (by rw [hv]; exact hF.ne_zero) b hb
    by_cases hc : c = 0
    · exfalso
      have hsum : ∑ i, c i • S.c2PointConeAngularJ p k l₀ f₀ i b = 0 := by simp [hc]
      rw [hsum, zero_add] at hJW
      have hβb : β * b = 0 := (smul_eq_zero.1 hJW.symm).resolve_right hvel
      have hβ : β = 0 := (mul_eq_zero.1 hβb).resolve_right hb0.ne'
      apply hDJ0
      rw [hvexp, hβ, hc]
      simp
    · refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, ?_⟩
      ext m
      have h1 := congrArg ((S.met (S.maxGeo p k 0 b)).g
        (chartAt E (S.maxGeo p k 0 b) (S.maxGeo p k 0 b)) (f m b)) hJW
      have hpk := hL.perp_k b hb m
      simp only [gA] at hpk
      rw [(S.met _).symm (S.met_mem_U _)] at hpk
      simp only [map_zero, map_add, map_sum, map_smul, smul_eq_mul, hpk, mul_zero,
        add_zero] at h1
      have e : ∀ i, S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) b m i =
          (S.met (S.maxGeo p k 0 b)).g (chartAt E (S.maxGeo p k 0 b) (S.maxGeo p k 0 b)) (f m b)
            (S.c2PointConeAngularJ p k l₀ f₀ i b) := fun i => rfl
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, e]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1.symm

/-- **`a(b) = 0 ↔ b` conjugate to the vertex** (frame free, `b > 0` in the maximal domain). -/
theorem C2PointConeFrame.coneArea_eq_zero_iff (hF : S.C2PointConeFrame p k l₀ f₀) {b : ℝ}
    (hb : b ∈ S.maxDom p k 0) (hb0 : 0 < b) :
    S.c2PointConeArea p k l₀ f₀ b = 0 ↔ S.IsConjugateAlong (S.maxGeo p k 0) (S.maxDom p k 0) 0 b := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  rw [hF.coneArea_eq_abs_det hL hb, abs_eq_zero]
  exact hF.coneMatA_det_eq_zero_iff hL h0 hb hb0

theorem C2PointConeFrame.areaReconvergingWith_of_zero (hF : S.C2PointConeFrame p k l₀ f₀) {t₀ : ℝ}
    (ht₀D : t₀ ∈ S.maxDom p k 0) (ht₀ : 0 < t₀) (hz : S.c2PointConeArea p k l₀ f₀ t₀ = 0) :
    S.C2PointConeAreaReconvergingWith p k l₀ f₀ := by
  obtain ⟨ε, hε, hvert⟩ := hF.exists_vertex_divergence
  have hγ := (S.maxGeo_spec p k 0).2.2.2.1.1
  have h0D := (S.maxGeo_spec p k 0).1
  have hIcc : Icc 0 t₀ ⊆ S.maxDom p k 0 := hγ.2.1.Icc_subset h0D ht₀D
  set δ := min (ε / 2) (t₀ / 2) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδt : δ ≤ t₀ := (min_le_right _ _).trans (by linarith)
  have hcont : ContinuousOn (S.c2PointConeArea p k l₀ f₀) (Icc 0 t₀) := fun s hs =>
    (hF.continuousAt_coneArea (hIcc hs)).continuousWithinAt
  set Z := Icc δ t₀ ∩ S.c2PointConeArea p k l₀ f₀ ⁻¹' {0} with hZ_def
  have hZc : IsClosed Z := (hcont.mono (Icc_subset_Icc hδ.le le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := ⟨t₀, ⟨hδt, le_rfl⟩, hz⟩
  have hZb : BddBelow Z := ⟨δ, fun s hs => hs.1.1⟩
  have hTZ : sInf Z ∈ Z := hZc.csInf_mem hZne hZb
  set T := sInf Z with hT_def
  have hδT : δ ≤ T := hTZ.1.1
  have hTt : T ≤ t₀ := hTZ.1.2
  have haT : S.c2PointConeArea p k l₀ f₀ T = 0 := hTZ.2
  have hposT : ∀ s, 0 < s → s < T → s ∈ S.maxDom p k 0 ∧ 0 < S.c2PointConeArea p k l₀ f₀ s := by
    intro s hs hsT
    have hsD : s ∈ S.maxDom p k 0 := hIcc ⟨hs.le, (hsT.trans_le hTt).le⟩
    refine ⟨hsD, lt_of_le_of_ne (c2PointConeArea_nonneg s) (Ne.symm fun h0 => ?_)⟩
    rcases lt_or_ge s δ with hsδ | hδs
    · exact absurd h0 (hvert s hs (hsδ.trans hδε)).2.1.ne'
    · exact absurd (csInf_le hZb ⟨⟨hδs, (hsT.trans_le hTt).le⟩, h0⟩) (not_le.2 hsT)
  set a₀ := δ / 2 with ha₀_def
  have ha₀ : 0 < a₀ := by positivity
  have ha₀T : a₀ < T := by linarith
  obtain ⟨-, -, hθa₀⟩ := hvert a₀ ha₀ (by linarith)
  have hc2 : ContinuousOn (S.c2PointConeArea p k l₀ f₀) (Icc a₀ T) :=
    hcont.mono (Icc_subset_Icc ha₀.le hTt)
  have hd2 : DifferentiableOn ℝ (S.c2PointConeArea p k l₀ f₀) (Ioo a₀ T) := fun s hs => by
    obtain ⟨hsD, hsp⟩ := hposT s (ha₀.trans hs.1) hs.2
    exact (hF.hasDerivAt_coneArea hsD hsp).1.differentiableAt.differentiableWithinAt
  obtain ⟨b, hb, hderiv⟩ := exists_deriv_eq_slope (S.c2PointConeArea p k l₀ f₀) ha₀T hc2 hd2
  obtain ⟨hbD, hbp⟩ := hposT b (ha₀.trans hb.1) hb.2
  have haa₀ := (hposT a₀ ha₀ ha₀T).2
  refine ⟨a₀, b, ha₀, hb.1, hbD, fun s hs hsb => hposT s hs (hsb.trans_lt hb.2), hθa₀, ?_⟩
  rw [(hF.hasDerivAt_coneArea hbD hbp).2, hderiv, haT]
  have hT0 : 0 < T - a₀ := by linarith
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hT0) hbp

theorem c2PointConeFrame_of_frameAlong {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.maxGeo p k 0) l f (S.maxDom p k 0)) :
    S.C2PointConeFrame p k (l 0) (fun j => f j 0) := by
  obtain ⟨h0D, -, hv, -, -⟩ := S.maxGeo_spec p k 0
  have e : ∀ V W : ℝ → E, S.gA (S.maxGeo p k 0) V W 0 = (S.met p).g (chartAt E p p) (V 0) (W 0) :=
    c2_gA_maxGeo_zero
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun i j => ?_⟩
  · have := hL.null 0 h0D; rw [e, hv] at this; exact this
  · have := hL.null_l 0 h0D; rw [e] at this; exact this
  · have := hL.cross 0 h0D; rw [e, hv] at this; exact this
  · have := hL.perp_k 0 h0D j; rw [e, hv] at this; exact this
  · have := hL.perp_l 0 h0D j; rw [e] at this; exact this
  · have := hL.orthonormal 0 h0D i j; rw [e] at this; exact this

theorem c2PointConeAreaReconvergingDir_of_trigger {k : E} (hk : k ≠ 0)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (h : S.C2PointConeTrigger p k) :
    S.C2PointConeAreaReconvergingDir p k := by
  have hγ := (S.maxGeo_spec p k 0).2.2.2.1.1
  have h0D := (S.maxGeo_spec p k 0).1
  rcases h with ⟨t, ht, htD, hconj⟩ | ⟨t₁, θ₁, l, f, J, hL, hJ, hJ0, hDJ0, ht₁D, ht₁, hdet, hθeq, hθneg⟩
  · obtain ⟨l₀, f₀, hF⟩ := exists_c2PointConeFrame (S := S) (Fact.out : Module.finrank ℝ E = 4) hnull hk
    exact ⟨l₀, f₀, hF, hF.areaReconvergingWith_of_zero htD ht
      ((hF.coneArea_eq_zero_iff htD ht).2 hconj)⟩
  · have hF := c2PointConeFrame_of_frameAlong hL
    refine ⟨l 0, fun j => f j 0, hF, ?_⟩
    -- the given Jacobi fields are the actual angular derivatives of the frame read at `0`
    have hJeq : ∀ j, EqOn (J j) (S.c2PointConeAngularJ p k (l 0) (fun j => f j 0) j) (S.maxDom p k 0) := fun j =>
      IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl (hJ j)
        (c2PointConeAngularJ_jacobi (S := S) p k (l 0) (fun j => f j 0) j).1 h0D
        (by rw [hJ0 j, (c2PointConeAngularJ_jacobi (S := S) p k (l 0) (fun j => f j 0) j).2.1])
        (by rw [hDJ0 j, (c2PointConeAngularJ_jacobi (S := S) p k (l 0) (fun j => f j 0) j).2.2])
    have hev : ∀ j, J j =ᶠ[𝓝 t₁] S.c2PointConeAngularJ p k (l 0) (fun j => f j 0) j := fun j =>
      Filter.mem_of_superset (hγ.1.mem_nhds ht₁D) fun s hs => hJeq j hs
    have hA : S.jacobiMatA (S.maxGeo p k 0) f J t₁ =
        S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k (l 0) (fun j => f j 0)) t₁ := by
      ext i j; simp only [jacobiMatA, gA, hJeq j ht₁D]
    have hP : S.jacobiMatA' (S.maxGeo p k 0) f J t₁ =
        S.jacobiMatA' (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k (l 0) (fun j => f j 0)) t₁ := by
      ext i j; simp only [jacobiMatA', gA, S.covDA_congr (hev j)]
    rw [hA] at hdet
    have hθ : theta (S.jacobiMatA (S.maxGeo p k 0) f
        (S.c2PointConeAngularJ p k (l 0) (fun j => f j 0)) t₁)
        (S.jacobiMatA' (S.maxGeo p k 0) f
          (S.c2PointConeAngularJ p k (l 0) (fun j => f j 0)) t₁) < 0 := by
      rw [← hA, ← hP, hθeq]
      exact hθneg
    by_cases hall : ∀ s, 0 < s → s ≤ t₁ → 0 < S.c2PointConeArea p k (l 0) (fun j => f j 0) s
    · obtain ⟨ε, hε, hvert⟩ := hF.exists_vertex_divergence
      have hIcc : Icc 0 t₁ ⊆ S.maxDom p k 0 := hγ.2.1.Icc_subset h0D ht₁D
      set a := min (ε / 2) (t₁ / 2) with ha_def
      have ha : 0 < a := lt_min (by linarith) (by linarith)
      have hat : a < t₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have haε : a < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨a, t₁, ha, hat, ht₁D, fun s hs hst => ⟨hIcc ⟨hs.le, hst⟩, hall s hs hst⟩,
        (hvert a ha haε).2.2, ?_⟩
      rw [hF.coneTheta_eq_theta hL ht₁D (hall t₁ ht₁ le_rfl)]
      exact hθ
    · push Not at hall
      obtain ⟨s, hs, hst, hs0⟩ := hall
      have hsD : s ∈ S.maxDom p k 0 := hγ.2.1.Icc_subset h0D ht₁D ⟨hs.le, hst⟩
      exact hF.areaReconvergingWith_of_zero hsD hs (le_antisymm hs0 (c2PointConeArea_nonneg s))


/-- ACTUAL area reconvergence supplies all fields of the frozen Jacobi input. -/
theorem c2ReconvergingAt_of_pointConeArea {k : E}
    (h : S.C2PointConeAreaReconvergingDir p k) :
    ∃ t₁ θ₁ : ℝ, C2ReconvergingAt S 2 (S.maxGeo p k 0) (S.maxDom p k 0) t₁ θ₁ := by
  obtain ⟨l₀, f₀, hF, a, b, ha, hab, hb, hpos, hθa, hθb⟩ := h
  obtain ⟨l, f, hL, hl0, hf0⟩ := hF.exists_frameAlong
  have hb0 : 0 < b := ha.trans hab
  have hab' : 0 < S.c2PointConeArea p k l₀ f₀ b := (hpos b hb0 le_rfl).2
  refine ⟨b, S.c2PointConeTheta p k l₀ f₀ b, l, f,
    S.c2PointConeAngularJ p k l₀ f₀, hL,
    fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).1,
    fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.1,
    fun j => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ j).2.2.trans (hf0 j).symm,
    hb, hb0, ?_, ?_, hθb⟩
  · intro hd
    rw [hF.coneArea_eq_abs_det hL hb, hd, abs_zero] at hab'
    exact lt_irrefl _ hab'
  · exact (hF.coneTheta_eq_theta hL hb hab').symm

/-- In particular an ALREADY-CONJUGATE ray yields an actual regular negative
expansion section before its first caustic, then the exact frozen Jacobi input. -/
theorem c2ReconvergingAt_of_positive_conjugate {k : E} (hk : k ≠ 0)
    (hnull : (S.met p).g (chartAt E p p) k k = 0)
    {b : ℝ} (hb0 : 0 < b) (hbD : b ∈ S.maxDom p k 0)
    (hcj : S.IsConjugateAlong (S.maxGeo p k 0) (S.maxDom p k 0) 0 b) :
    ∃ t₁ θ₁ : ℝ, C2ReconvergingAt S 2 (S.maxGeo p k 0) (S.maxDom p k 0) t₁ θ₁ :=
  c2ReconvergingAt_of_pointConeArea
    (c2PointConeAreaReconvergingDir_of_trigger hk hnull (Or.inl ⟨b, hb0, hbD, hcj⟩))

/-- Full trigger equivalence, including prior-caustic and already-conjugate cases. -/
theorem c2PointConeAreaReconvergingDir_iff_trigger {k : E} (hk : k ≠ 0)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) :
    S.C2PointConeAreaReconvergingDir p k ↔ S.C2PointConeTrigger p k :=
  ⟨fun h => Or.inr (c2ReconvergingAt_of_pointConeArea h),
    c2PointConeAreaReconvergingDir_of_trigger hk hnull⟩

/-- Area reconvergence is equivalent even to the pure frozen negative-theta
branch, because a first caustic itself forces a regular negative section. -/
theorem c2PointConeAreaReconvergingDir_iff_reconvergingAt {k : E} (hk : k ≠ 0)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) :
    S.C2PointConeAreaReconvergingDir p k ↔
      ∃ t₁ θ₁ : ℝ, C2ReconvergingAt S 2 (S.maxGeo p k 0) (S.maxDom p k 0) t₁ θ₁ :=
  ⟨c2ReconvergingAt_of_pointConeArea,
    fun h => c2PointConeAreaReconvergingDir_of_trigger hk hnull (Or.inr h)⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
