import SingularityLab.Geometry.PointConeArea
import SingularityLab.Geometry.ClassicalHP

/-!
# SG-12 C: first caustic, the complete iff with the old point-source trigger, and the area HP root

* `coneMatA_det_eq_zero_iff`, `coneArea_eq_zero_iff`: for every `b > 0` in the maximal domain,
  the actual point-cone screen matrix degenerates at `b` (equivalently the area vanishes) **iff**
  `b` is conjugate to the vertex along `G`.  The reverse direction is proved, not assumed: for a
  Jacobi field vanishing at `0` and `b`, `g(G',J)` is affine and vanishes at both ends, so
  `D_tJ(0) ⊥ k`; decomposing `D_tJ(0)` in the legal frame and using Jacobi uniqueness gives a
  non-zero screen kernel vector of `A(b)` (a pure multiple of `G'` would vanish only at `0`).
* `areaReconvergingWith_of_zero`: **any** positive caustic forces the area to change from
  expanding to contracting before the **first** caustic: the first zero `T` of `a` exists (the
  vertex gives `a > 0` on `(0,ε)`), and the mean value theorem on `[a₀,T]` gives a regular `b < T`
  with `Θ(b) < 0`.
* `areaReconvergingDir_iff`: **SG-12 main bridge** `AreaReconvergingDir p k ↔ IsReconvergingDir p k`
  for every `S`, `p`, future null `k`.  The old trigger's conjugate branch, and a negative-θ point
  possibly lying after an earlier caustic, are both handled; no curvature, causality, genericity,
  completeness or budget hypothesis is used.
* Future/past cone iffs, the area three-branch trigger `HPTrappingConditionArea` (branches (i)/(iii)
  literally unchanged) and its equivalence with `HPTrappingCondition`, the classical HP root with
  the area trigger and its maximal-affine-domain witness (main and dual).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

/-- **HP 1970 (3.23) with the area version of the point-source branch**: branches (i) and (iii)
literally as in `HPTrappingCondition`. -/
def HPTrappingConditionArea (S : LorentzSpacetime E X) : Prop :=
  (∃ Sg : Set X, S.IsClosedTrappedSurface Sg) ∨ (∃ p : X, S.IsPastAreaReconvergingCone p) ∨
    ∃ Sg : Set X, S.IsCompactSpacelikeHypersurface Sg

/-- The time-dual alternative with the area point-source branch. -/
def HPTrappingConditionAreaDual (S : LorentzSpacetime E X) : Prop :=
  (∃ Sg : Set X, S.IsClosedPastTrappedSurface Sg) ∨ ∃ p : X, S.IsFutureAreaReconvergingCone p

variable {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

theorem IsConeFrame.ne_zero (hF : S.IsConeFrame p k l₀ f₀) : k ≠ 0 := by
  intro h; have := hF.cross; simp [h] at this

theorem coneArea_nonneg (t : ℝ) : 0 ≤ S.coneArea p k l₀ f₀ t := Real.sqrt_nonneg _

/-- Along a Jacobi field, `g(γ', J)` is affine in the parameter. -/
theorem IsJacobiAlong.gA_vel_affine {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    S.gA γ (vel γ) J t = S.gA γ (vel γ) J t₀ + (t - t₀) * S.gA γ (vel γ) (S.covDA γ J) t₀ := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) (S.covDA γ J)) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).2.1
    have hR : S.gA γ (vel γ) (S.covDA γ (S.covDA γ J)) u = 0 := by
      have heq := eq_neg_of_add_eq_zero_left (hJ u hu).2.2
      simp only [gA, heq, map_neg, riemA, (S.met (γ u)).g_riem_tangent (S.met_mem_U _),
        neg_zero]
    rwa [show S.gA γ (S.covDA γ (vel γ)) (S.covDA γ J) u = 0 by
      simp [gA, (hv u hu).2], hR, add_zero] at this
  set μ := S.gA γ (vel γ) (S.covDA γ J) t₀
  have hhc : ∀ u ∈ I, S.gA γ (vel γ) (S.covDA γ J) u = μ := fun u hu =>
    hγ.1.is_const_of_deriv_eq_zero hγ.2.1
      (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hdh u hu).deriv) hu ht₀
  have hdf : ∀ u ∈ I, HasDerivAt (fun s => S.gA γ (vel γ) J s - (s - t₀) * μ) 0 u := fun u hu => by
    have h1 := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1
    rw [show S.gA γ (S.covDA γ (vel γ)) J u = 0 by simp [gA, (hv u hu).2], hhc u hu,
      zero_add] at h1
    have h2 := ((hasDerivAt_id u).sub_const t₀).mul_const μ
    have h3 := h1.sub h2
    rw [one_mul, sub_self] at h3
    exact h3
  have h := hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdf u hu).deriv) ht ht₀
  simp only [sub_self, zero_mul, sub_zero] at h
  linarith

/-! ### Caustics of the actual point cone are exactly the conjugate points -/

/-- **`det A(b) = 0 ↔ b` conjugate to the vertex** (`b > 0` in the maximal domain). -/
theorem IsConeFrame.coneMatA_det_eq_zero_iff (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E}
    {f : Fin 2 → ℝ → E} (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k))
    (h0 : ∀ j, f j 0 = f₀ j) {b : ℝ} (hb : b ∈ S.geodDom p k) (hb0 : 0 < b) :
    (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) b).det = 0 ↔
      S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := S.geodAt_isGeodesic p k
  obtain ⟨h0D, hp, hv, -, -⟩ := S.geodAt_spec p k
  constructor
  · intro hdet
    exact S.conjugate_of_det_zero_null_along hL hdim (fun j => (S.coneJ_jacobi p k l₀ f₀ j).1)
      h0D hb hb0 (fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.1)
      (fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.2.trans (h0 j).symm) hdet
  · rintro ⟨-, -, -, -, J, hJ, hJ0, hDJ0, hJb⟩
    set v := S.covDA (S.geodAt p k) J 0 with hv_def
    have hkv : (S.met p).g (chartAt E p p) k v = 0 := by
      have h := IsJacobiAlong.gA_vel_affine hγ hJ h0D hb
      rw [show S.gA (S.geodAt p k) (vel (S.geodAt p k)) J b = 0 by simp [gA, hJb],
        show S.gA (S.geodAt p k) (vel (S.geodAt p k)) J 0 = 0 by simp [gA, hJ0],
        gA_geodAt_zero, hv, sub_zero, zero_add] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hb0.ne'
    set c : Fin 2 → ℝ := fun i => (S.met p).g (chartAt E p p) (f₀ i) v with hc_def
    set β : ℝ := -(S.met p).g (chartAt E p p) l₀ v with hβ_def
    have hvexp : v = β • k + ∑ i, c i • f₀ i :=
      (S.met p).null_expand (S.met_mem_U p) hF.null_k hF.null_l hF.cross hF.perp_k hF.perp_l
        hF.orthonormal hdim hkv
    obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun i _ =>
      (S.coneJ_jacobi p k l₀ f₀ i).1
    obtain ⟨hW, hDW⟩ := IsJacobiAlong.add_tangent hγ hJs β
    have hJW := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJ hW h0D
      (by simp [hJ0, (S.coneJ_jacobi p k l₀ f₀ _).2.1]) (by
        rw [hDW 0 h0D, hDs 0 h0D, hv]
        simp only [fun i => (S.coneJ_jacobi p k l₀ f₀ i).2.2]
        rw [← hv_def, hvexp, add_comm]) hb
    simp only at hJW
    rw [hJb] at hJW
    have hvel : vel (E := E) (S.geodAt p k) b ≠ 0 :=
      hγ.vel_ne_zero S h0D (by rw [hv]; exact hF.ne_zero) hb
    by_cases hc : c = 0
    · exfalso
      have hsum : ∑ i, c i • S.coneJ p k l₀ f₀ i b = 0 := by simp [hc]
      rw [hsum, zero_add] at hJW
      have hβb : β * b = 0 := (smul_eq_zero.1 hJW.symm).resolve_right hvel
      have hβ : β = 0 := (mul_eq_zero.1 hβb).resolve_right hb0.ne'
      apply hDJ0
      rw [hvexp, hβ, hc]
      simp
    · refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, ?_⟩
      ext m
      have h1 := congrArg ((S.met (S.geodAt p k b)).g
        (chartAt E (S.geodAt p k b) (S.geodAt p k b)) (f m b)) hJW
      have hpk := hL.perp_k b hb m
      simp only [gA] at hpk
      rw [(S.met _).symm (S.met_mem_U _)] at hpk
      simp only [map_zero, map_add, map_sum, map_smul, smul_eq_mul, hpk, mul_zero,
        add_zero] at h1
      have e : ∀ i, S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) b m i =
          (S.met (S.geodAt p k b)).g (chartAt E (S.geodAt p k b) (S.geodAt p k b)) (f m b)
            (S.coneJ p k l₀ f₀ i b) := fun i => rfl
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, e]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1.symm

/-- **`a(b) = 0 ↔ b` conjugate to the vertex** (frame free, `b > 0` in the maximal domain). -/
theorem IsConeFrame.coneArea_eq_zero_iff (hF : S.IsConeFrame p k l₀ f₀) {b : ℝ}
    (hb : b ∈ S.geodDom p k) (hb0 : 0 < b) :
    S.coneArea p k l₀ f₀ b = 0 ↔ S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b := by
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  rw [hF.coneArea_eq_abs_det hL hb, abs_eq_zero]
  exact hF.coneMatA_det_eq_zero_iff hL h0 hb hb0

/-! ### The two directions of the bridge -/

/-- **Area reconvergence ⇒ the old negative-θ branch**; every field is supplied by the actual
construction (transported frame, angular derivatives, `a = |det A|`, `Θ = θ(A,P)`). -/
theorem isReconvergingDir_of_areaReconvergingDir {k : E} (h : S.AreaReconvergingDir p k) :
    S.IsReconvergingDir p k := by
  obtain ⟨l₀, f₀, hF, a, b, ha, hab, hb, hpos, -, hθb⟩ := h
  obtain ⟨l, f, hL, -, h0⟩ := hF.exists_frameAlong
  have hab' := (hpos b (ha.trans hab) le_rfl).2
  right
  refine ⟨l, f, S.coneJ p k l₀ f₀, hL, fun j => (S.coneJ_jacobi p k l₀ f₀ j).1,
    fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.1,
    fun j => (S.coneJ_jacobi p k l₀ f₀ j).2.2.trans (h0 j).symm, b, hb, ha.trans hab, ?_, ?_⟩
  · intro hd
    rw [hF.coneArea_eq_abs_det hL hb, hd, abs_zero] at hab'
    exact lt_irrefl _ hab'
  · rw [← hF.coneTheta_eq_theta hL hb hab']
    exact hθb

/-- **First caustic**: a positive zero of the area forces area reconvergence before the first
caustic. -/
theorem IsConeFrame.areaReconvergingWith_of_zero (hF : S.IsConeFrame p k l₀ f₀) {t₀ : ℝ}
    (ht₀D : t₀ ∈ S.geodDom p k) (ht₀ : 0 < t₀) (hz : S.coneArea p k l₀ f₀ t₀ = 0) :
    S.AreaReconvergingWith p k l₀ f₀ := by
  obtain ⟨ε, hε, hvert⟩ := hF.exists_vertex_divergence
  have hγ := S.geodAt_isGeodesic p k
  have h0D := (S.geodAt_spec p k).1
  have hIcc : Icc 0 t₀ ⊆ S.geodDom p k := hγ.2.1.Icc_subset h0D ht₀D
  set δ := min (ε / 2) (t₀ / 2) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδt : δ ≤ t₀ := (min_le_right _ _).trans (by linarith)
  have hcont : ContinuousOn (S.coneArea p k l₀ f₀) (Icc 0 t₀) := fun s hs =>
    (hF.continuousAt_coneArea (hIcc hs)).continuousWithinAt
  set Z := Icc δ t₀ ∩ S.coneArea p k l₀ f₀ ⁻¹' {0} with hZ_def
  have hZc : IsClosed Z := (hcont.mono (Icc_subset_Icc hδ.le le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := ⟨t₀, ⟨hδt, le_rfl⟩, hz⟩
  have hZb : BddBelow Z := ⟨δ, fun s hs => hs.1.1⟩
  have hTZ : sInf Z ∈ Z := hZc.csInf_mem hZne hZb
  set T := sInf Z with hT_def
  have hδT : δ ≤ T := hTZ.1.1
  have hTt : T ≤ t₀ := hTZ.1.2
  have haT : S.coneArea p k l₀ f₀ T = 0 := hTZ.2
  have hposT : ∀ s, 0 < s → s < T → s ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ s := by
    intro s hs hsT
    have hsD : s ∈ S.geodDom p k := hIcc ⟨hs.le, (hsT.trans_le hTt).le⟩
    refine ⟨hsD, lt_of_le_of_ne (coneArea_nonneg s) (Ne.symm fun h0 => ?_)⟩
    rcases lt_or_ge s δ with hsδ | hδs
    · exact absurd h0 (hvert s hs (hsδ.trans hδε)).2.1.ne'
    · exact absurd (csInf_le hZb ⟨⟨hδs, (hsT.trans_le hTt).le⟩, h0⟩) (not_le.2 hsT)
  set a₀ := δ / 2 with ha₀_def
  have ha₀ : 0 < a₀ := by positivity
  have ha₀T : a₀ < T := by linarith
  obtain ⟨-, -, hθa₀⟩ := hvert a₀ ha₀ (by linarith)
  have hc2 : ContinuousOn (S.coneArea p k l₀ f₀) (Icc a₀ T) :=
    hcont.mono (Icc_subset_Icc ha₀.le hTt)
  have hd2 : DifferentiableOn ℝ (S.coneArea p k l₀ f₀) (Ioo a₀ T) := fun s hs => by
    obtain ⟨hsD, hsp⟩ := hposT s (ha₀.trans hs.1) hs.2
    exact (hF.hasDerivAt_coneArea hsD hsp).1.differentiableAt.differentiableWithinAt
  obtain ⟨b, hb, hderiv⟩ := exists_deriv_eq_slope (S.coneArea p k l₀ f₀) ha₀T hc2 hd2
  obtain ⟨hbD, hbp⟩ := hposT b (ha₀.trans hb.1) hb.2
  have haa₀ := (hposT a₀ ha₀ ha₀T).2
  refine ⟨a₀, b, ha₀, hb.1, hbD, fun s hs hsb => hposT s hs (hsb.trans_lt hb.2), hθa₀, ?_⟩
  rw [(hF.hasDerivAt_coneArea hbD hbp).2, hderiv, haT]
  have hT0 : 0 < T - a₀ := by linarith
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hT0) hbp

/-- A legal frame at `p` read off from a parallel null frame along `G` at the vertex. -/
theorem isConeFrame_of_frameAlong {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) :
    S.IsConeFrame p k (l 0) (fun j => f j 0) := by
  obtain ⟨h0D, -, hv, -, -⟩ := S.geodAt_spec p k
  have e : ∀ V W : ℝ → E, S.gA (S.geodAt p k) V W 0 = (S.met p).g (chartAt E p p) (V 0) (W 0) :=
    gA_geodAt_zero
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun i j => ?_⟩
  · have := hL.null 0 h0D; rw [e, hv] at this; exact this
  · have := hL.null_l 0 h0D; rw [e] at this; exact this
  · have := hL.cross 0 h0D; rw [e, hv] at this; exact this
  · have := hL.perp_k 0 h0D j; rw [e, hv] at this; exact this
  · have := hL.perp_l 0 h0D j; rw [e] at this; exact this
  · have := hL.orthonormal 0 h0D i j; rw [e] at this; exact this

/-- **The old trigger ⇒ area reconvergence before the first caustic**, including the conjugate
branch and a negative-θ point lying after an earlier caustic. -/
theorem areaReconvergingDir_of_isReconvergingDir {k : E} (hk : S.CCone p k)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (h : S.IsReconvergingDir p k) :
    S.AreaReconvergingDir p k := by
  have hγ := S.geodAt_isGeodesic p k
  have h0D := (S.geodAt_spec p k).1
  rcases h with ⟨t, ht, htD, hconj⟩ | ⟨l, f, J, hL, hJ, hJ0, hDJ0, t₁, ht₁D, ht₁, hdet, hθ⟩
  · obtain ⟨l₀, f₀, hF⟩ := S.exists_coneFrame hnull hk.1
    exact ⟨l₀, f₀, hF, hF.areaReconvergingWith_of_zero htD ht
      ((hF.coneArea_eq_zero_iff htD ht).2 hconj)⟩
  · have hF := isConeFrame_of_frameAlong hL
    refine ⟨l 0, fun j => f j 0, hF, ?_⟩
    -- the given Jacobi fields are the actual angular derivatives of the frame read at `0`
    have hJeq : ∀ j, EqOn (J j) (S.coneJ p k (l 0) (fun j => f j 0) j) (S.geodDom p k) := fun j =>
      IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl (hJ j)
        (S.coneJ_jacobi p k (l 0) (fun j => f j 0) j).1 h0D
        (by rw [hJ0 j, (S.coneJ_jacobi p k (l 0) (fun j => f j 0) j).2.1])
        (by rw [hDJ0 j, (S.coneJ_jacobi p k (l 0) (fun j => f j 0) j).2.2])
    have hev : ∀ j, J j =ᶠ[𝓝 t₁] S.coneJ p k (l 0) (fun j => f j 0) j := fun j =>
      Filter.mem_of_superset (hγ.1.mem_nhds ht₁D) fun s hs => hJeq j hs
    have hA : S.jacobiMatA (S.geodAt p k) f J t₁ =
        S.jacobiMatA (S.geodAt p k) f (S.coneJ p k (l 0) (fun j => f j 0)) t₁ := by
      ext i j; simp only [jacobiMatA, gA, hJeq j ht₁D]
    have hP : S.jacobiMatA' (S.geodAt p k) f J t₁ =
        S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k (l 0) (fun j => f j 0)) t₁ := by
      ext i j; simp only [jacobiMatA', gA, S.covDA_congr (hev j)]
    rw [hA] at hdet
    rw [hA, hP] at hθ
    by_cases hall : ∀ s, 0 < s → s ≤ t₁ → 0 < S.coneArea p k (l 0) (fun j => f j 0) s
    · obtain ⟨ε, hε, hvert⟩ := hF.exists_vertex_divergence
      have hIcc : Icc 0 t₁ ⊆ S.geodDom p k := hγ.2.1.Icc_subset h0D ht₁D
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
      have hsD : s ∈ S.geodDom p k := hγ.2.1.Icc_subset h0D ht₁D ⟨hs.le, hst⟩
      exact hF.areaReconvergingWith_of_zero hsD hs (le_antisymm hs0 (coneArea_nonneg s))

/-- **SG-12 main bridge**: for every space-time, point and future null direction, area
reconvergence of the actual point cone before its first caustic is equivalent to the old
point-source trigger. -/
theorem areaReconvergingDir_iff (S : LorentzSpacetime E X) {p : X} {k : E} (hk : S.CCone p k)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) :
    S.AreaReconvergingDir p k ↔ S.IsReconvergingDir p k :=
  ⟨isReconvergingDir_of_areaReconvergingDir, areaReconvergingDir_of_isReconvergingDir hk hnull⟩

/-- **Future cone iff.** -/
theorem isFutureAreaReconvergingCone_iff (S : LorentzSpacetime E X) (p : X) :
    S.IsFutureAreaReconvergingCone p ↔ S.IsFutureReconvergingCone p :=
  ⟨fun h k hC hn => (S.areaReconvergingDir_iff hC hn).1 (h k hC hn),
    fun h k hC hn => (S.areaReconvergingDir_iff hC hn).2 (h k hC hn)⟩

/-- **Past cone iff** (time reverse; HP 1970 (3.23)(ii)). -/
theorem isPastAreaReconvergingCone_iff (S : LorentzSpacetime E X) (p : X) :
    S.IsPastAreaReconvergingCone p ↔ S.IsPastReconvergingCone p :=
  S.rev.isFutureAreaReconvergingCone_iff p

/-- **The area three-branch trigger is the old trigger.** -/
theorem hpTrappingConditionArea_iff (S : LorentzSpacetime E X) :
    S.HPTrappingConditionArea ↔ S.HPTrappingCondition :=
  or_congr_right (or_congr_left (exists_congr fun p => S.isPastAreaReconvergingCone_iff p))

theorem hpTrappingConditionAreaDual_iff (S : LorentzSpacetime E X) :
    S.HPTrappingConditionAreaDual ↔ S.HPTrappingConditionDual :=
  or_congr_right (exists_congr fun p => S.isFutureAreaReconvergingCone_iff p)

/-- **Classical smooth Hawking–Penrose theorem with the area version of the light-cone
trigger.** -/
theorem hawking_penrose_classical_area (S : LorentzSpacetime E X) (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionArea) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_classical hchr hric hgen (S.hpTrappingConditionArea_iff.1 htrap)

theorem hawking_penrose_classical_area_dual (S : LorentzSpacetime E X)
    (hchr : S.IsChronological) (hric : S.RicciConvergence) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionAreaDual) : ¬ S.IsCausallyComplete :=
  hawking_penrose_classical_dual hchr hric hgen (S.hpTrappingConditionAreaDual_iff.1 htrap)

/-- **Maximal-affine-domain witness** for the area trigger. -/
theorem hawking_penrose_classical_area_witness (S : LorentzSpacetime E X)
    (hchr : S.IsChronological) (hric : S.RicciConvergence) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionArea) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (S.hawking_penrose_classical_area hchr hric hgen htrap)

theorem hawking_penrose_classical_area_dual_witness (S : LorentzSpacetime E X)
    (hchr : S.IsChronological) (hric : S.RicciConvergence) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionAreaDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (S.hawking_penrose_classical_area_dual hchr hric hgen htrap)

end LorentzSpacetime

end SingularityLab.Geometry
