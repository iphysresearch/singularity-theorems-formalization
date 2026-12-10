import SingularityLab.Geometry.C2PastConeAreaBridge

/-!
Actual point-cone area and log-area expansion are
independent of the initial legal null frame: arbitrary null partner, O(2)
screen rotation/reflection and tangential screen shifts are allowed. The
angular Jacobi fields are identified by ACTUAL initial-value uniqueness.
No frame-compatibility, independence, or regularity provider is introduced.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}

theorem C2PointConeFrame.coneJ_frame_change {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l₀ f₀) (hF' : S.C2PointConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (j : Fin 2) :
    S.c2PointConeAngularJ p k l₀' f₀' j t =
      ∑ i, (S.met p).g (chartAt E p p) (f₀ i) (f₀' j) • S.c2PointConeAngularJ p k l₀ f₀ i t +
        (-(S.met p).g (chartAt E p p) l₀ (f₀' j) * t) • vel (S.maxGeo p k 0) t := by
  have hγ := (S.maxGeo_spec p k 0).2.2.2.1.1
  have h0D := (S.maxGeo_spec p k 0).1
  set R : Fin 2 → ℝ := fun i => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)
  set c : ℝ := -(S.met p).g (chartAt E p p) l₀ (f₀' j)
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ R fun i _ =>
    (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ i).1
  obtain ⟨hW, hDW⟩ := IsJacobiAlong.c2_add_tangent hγ hJs c
  refine IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl (c2PointConeAngularJ_jacobi (S := S) p k l₀' f₀' j).1 hW h0D
    ?_ ?_ ht
  · simp [(c2PointConeAngularJ_jacobi (S := S) p k l₀' f₀' j).2.1, (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ _).2.1]
  · rw [(c2PointConeAngularJ_jacobi (S := S) p k l₀' f₀' j).2.2, hDW 0 h0D, hDs 0 h0D, (S.maxGeo_spec p k 0).2.2.1]
    simp only [fun i => (c2PointConeAngularJ_jacobi (S := S) p k l₀ f₀ i).2.2]
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    rw [FormAlg.null_expand ((S.met p).isSymmForm_g (S.met_mem_U p)) hF.null_k hF.null_l
      hF.cross hF.perp_k hF.perp_l hF.orthonormal hdim (hF'.perp_k j), add_comm]

/-- The screen matrix of a legal frame change is orthogonal. -/
theorem C2PointConeFrame.frameMatrix_orth {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l₀ f₀) (hF' : S.C2PointConeFrame p k l₀' f₀') :
    (Matrix.of fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j))ᵀ *
      Matrix.of (fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)) = 1 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  ext i j
  have hexp := FormAlg.null_expand ((S.met p).isSymmForm_g (S.met_mem_U p)) hF.null_k hF.null_l
    hF.cross hF.perp_k hF.perp_l hF.orthonormal hdim (hF'.perp_k i)
  have hon := hF'.orthonormal i j
  rw [hexp] at hon
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, hF'.perp_k j, mul_zero, zero_add] at hon
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hon]

/-- **Frame independence of the area** on the maximal domain. -/
theorem C2PointConeFrame.coneArea_frame_indep {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l₀ f₀) (hF' : S.C2PointConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeArea p k l₀' f₀' t = S.c2PointConeArea p k l₀ f₀ t := by
  obtain ⟨l, f, hL, -, -⟩ := hF.exists_frameAlong
  set R := Matrix.of fun i j => (S.met p).g (chartAt E p p) (f₀ i) (f₀' j)
  have hA : S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀' f₀') t =
      S.jacobiMatA (S.maxGeo p k 0) f (S.c2PointConeAngularJ p k l₀ f₀) t * R := by
    ext m j
    have hpk := hL.perp_k t ht m
    simp only [gA] at hpk
    rw [(S.met (S.maxGeo p k 0 t)).symm (S.met_mem_U _)] at hpk
    simp only [jacobiMatA, gA, Matrix.mul_apply, Matrix.of_apply, R]
    rw [hF.coneJ_frame_change hF' ht j]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, hpk, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hR : |R.det| = 1 := by
    have h := congrArg Matrix.det (hF.frameMatrix_orth hF')
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have h1 : |R.det| * |R.det| = 1 := by rw [abs_mul_abs_self]; exact h
    nlinarith [abs_nonneg R.det]
  rw [hF'.coneArea_eq_abs_det hL ht, hF.coneArea_eq_abs_det hL ht, hA, Matrix.det_mul, abs_mul,
    hR, mul_one]

/-- **Frame independence of the expansion** on the maximal domain. -/
theorem C2PointConeFrame.coneTheta_frame_indep {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l₀ f₀) (hF' : S.C2PointConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    S.c2PointConeTheta p k l₀' f₀' t = S.c2PointConeTheta p k l₀ f₀ t := by
  have hev : S.c2PointConeArea p k l₀' f₀' =ᶠ[𝓝 t] S.c2PointConeArea p k l₀ f₀ :=
    Filter.mem_of_superset (((S.maxGeo_spec p k 0).2.2.2.1.1).1.mem_nhds ht) fun _ hs =>
      hF.coneArea_frame_indep hF' hs
  exact (hev.fun_comp Real.log).deriv_eq

/-- **Frame independence of area reconvergence.** -/
theorem C2PointConeFrame.areaReconvergingWith_congr {l₀' : E} {f₀' : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l₀ f₀) (hF' : S.C2PointConeFrame p k l₀' f₀') :
    S.C2PointConeAreaReconvergingWith p k l₀ f₀ ↔ S.C2PointConeAreaReconvergingWith p k l₀' f₀' := by
  have key : ∀ {l₁ l₂ : E} {f₁ f₂ : Fin 2 → E}, S.C2PointConeFrame p k l₁ f₁ → S.C2PointConeFrame p k l₂ f₂ →
      S.C2PointConeAreaReconvergingWith p k l₁ f₁ → S.C2PointConeAreaReconvergingWith p k l₂ f₂ := by
    rintro l₁ l₂ f₁ f₂ h₁ h₂ ⟨a, b, ha, hab, hb, hpos, hθa, hθb⟩
    have haD := (hpos a ha hab.le).1
    refine ⟨a, b, ha, hab, hb, fun s hs hsb => ?_, ?_, ?_⟩
    · obtain ⟨hsD, has⟩ := hpos s hs hsb
      exact ⟨hsD, by rwa [h₁.coneArea_frame_indep h₂ hsD]⟩
    · rwa [h₁.coneTheta_frame_indep h₂ haD]
    · rwa [h₁.coneTheta_frame_indep h₂ hb]
  exact ⟨key hF hF', key hF' hF⟩

/-- **Area reconvergence does not depend on the legal frame** (legal frames exist). -/
theorem c2PointConeAreaReconvergingDir_iff_forall (S : LorentzSpacetimeC2 E X) {p : X} {k : E}
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (hk0 : k ≠ 0) :
    S.C2PointConeAreaReconvergingDir p k ↔
      ∀ (l₀ : E) (f₀ : Fin 2 → E), S.C2PointConeFrame p k l₀ f₀ → S.C2PointConeAreaReconvergingWith p k l₀ f₀ := by
  constructor
  · rintro ⟨l₁, f₁, h₁, hW⟩ l₀ f₀ hF
    exact (h₁.areaReconvergingWith_congr hF).1 hW
  · intro h
    obtain ⟨l₀, f₀, hF⟩ := exists_c2PointConeFrame (S := S) (Fact.out : Module.finrank ℝ E = 4) hnull hk0
    exact ⟨l₀, f₀, hF, h l₀ f₀ hF⟩

variable (S)

/-- ALL original directions and ALL legal initial frames, followed on the same
actual past generators with initial -v. -/
def C2PastConeAreaReconvergenceAllFrames (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∀ (l : E) (f : Fin 2 → E), S.C2PointConeFrame p (-v) l f →
      S.C2PointConeAreaReconvergingWith p (-v) l f

variable {S}

/-- The actual all-frame statement is equivalent to the actual framed geometric
area predicate; no preferred frame is a hidden final hypothesis. -/
theorem c2PastConeAreaReconvergenceAllFrames_iff (p : X) :
    S.C2PastConeAreaReconvergenceAllFrames p ↔ S.C2PastConeAreaReconvergence p := by
  have hn : ∀ {v : E}, (S.met p).g (chartAt E p p) v v = 0 →
      (S.met p).g (chartAt E p p) (-v) (-v) = 0 := by
    intro v hv
    simpa only [map_neg, _root_.neg_apply, neg_neg] using hv
  constructor
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_forall (S := S)
      (hn hnull) (neg_ne_zero.mpr hv.1)).mpr (h v hv hnull)
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_forall (S := S)
      (hn hnull) (neg_ne_zero.mpr hv.1)).mp (h v hv hnull)

/-- Frame-independent ALL-ray actual area and the original frozen input are
equivalent. This does not change either original definition. -/
theorem c2PastConeAreaReconvergenceAllFrames_iff_reconverging (p : X) :
    S.C2PastConeAreaReconvergenceAllFrames p ↔ S.C2PastConeReconvergence p :=
  (c2PastConeAreaReconvergenceAllFrames_iff p).trans
    (c2PastConeAreaReconvergence_iff (Fact.out : Module.finrank ℝ E = 4) p)

end LorentzSpacetimeC2
end SingularityLab.Geometry
