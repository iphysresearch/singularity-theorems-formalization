import SingularityLab.Geometry.SpacelikeLocal

/-!
# SG-04 B: a compact spacelike hypersurface gives a trapped set (HP 1970 p. 544, (3.23)(iii))

`IsCompactSpacelikeHypersurface Sg`: `Sg ⊆ X` is non-empty, compact, and a boundaryless embedded
spacelike submanifold of dimension 3 (patches modelled on `ℝ³ = EuclideanSpace ℝ (Fin 3)`).  It is
**not** assumed to be achronal, a Cauchy surface, or to have any extrinsic-curvature sign.

Under strong causality only (no curvature or completeness condition is needed for this branch):

* `exists_not_perp_hypersurface`: a non-zero null vector is never orthogonal to a 3-dimensional
  spacelike subspace;
* `EFut_subset_hypersurface`: `E⁺(Sg) ⊆ Sg` — a point of `J⁺(Sg) \ Sg` lies on a null geodesic from
  `Sg` (generator lemma), whose initial direction is not normal, so it enters `I⁺(Sg)` at once
  (`exit_of_nonnormal`);
* hence `E⁺(Sg) = Sg \ I⁺(Sg)` is compact and, `Sg` being locally achronal
  (`isLocallyAchronal_of_patches`), `Sg \ I⁺(Sg)` is a future trapped set
  (`isFutureTrapped_hypersurface`); the past version follows by time reversal.
This replaces HP's covering-space remark ("we lose no generality by assuming `S` achronal") by a
direct proof.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A non-zero null vector is not orthogonal to a 3-dimensional spacelike subspace** (in a
4-dimensional Lorentzian space). -/
theorem exists_not_perp_hypersurface {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] (hF : Module.finrank ℝ F' = 3) (hE : Module.finrank ℝ E = 4)
    {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) (D : F' →L[ℝ] E)
    (hsp : ∀ u, u ≠ 0 → 0 < b (D u) (D u)) {v : E} (hv : b v v = 0) (hv0 : v ≠ 0) :
    ∃ w, b v (D w) ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  apply hv0
  have hinj : Function.Injective D := by
    intro u₁ u₂ h
    by_contra hne
    have := hsp (u₁ - u₂) (sub_ne_zero.2 hne)
    simp [map_sub, h] at this
  set W : Submodule ℝ E := LinearMap.range (D : F' →ₗ[ℝ] E)
  have hW : Module.finrank ℝ W = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj, hF]
  have hvW : v ∉ W := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h => hv0 (by rw [← hu, h]; simp)
    have := hsp u hu0
    simp only [ContinuousLinearMap.coe_coe] at hu
    rw [hu, hv] at this
    exact lt_irrefl _ this
  have hinf : W ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzW, hzv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hzv
    by_contra hc
    have hc0 : c ≠ 0 := fun h => hc (by simp [h])
    exact hvW (by simpa [hc0] using W.smul_mem c⁻¹ hzW)
  have hsup : W ⊔ Submodule.span ℝ {v} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v})
    rw [hinf, finrank_bot, add_zero, hW, finrank_span_singleton hv0] at h1
    rw [h1, hE]
  refine hb.eq_zero_of_forall fun z => ?_
  have hz : z ∈ W ⊔ Submodule.span ℝ {v} := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp only [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe, hno u, hv, mul_zero,
    zero_add]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Compact spacelike hypersurface** (non-empty, compact, boundaryless embedded, spacelike,
dimension 3); no achronality, Cauchy property or curvature condition. -/
def IsCompactSpacelikeHypersurface (Sg : Set X) : Prop :=
  Sg.Nonempty ∧ IsCompact Sg ∧
    ∀ x ∈ Sg, ∃ P : S.SpacelikePatch Sg (EuclideanSpace ℝ (Fin 3)), x ∈ P.U

variable {S}

/-- **Null geodesics from a spacelike hypersurface enter its chronological future at once**;
hence `E⁺(Sg) ⊆ Sg`. -/
theorem EFut_subset_hypersurface (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsCompactSpacelikeHypersurface Sg) : S.EFut Sg ⊆ Sg := by
  classical
  intro q hq
  obtain ⟨⟨x, hx, hxq⟩, hqI⟩ := hq
  by_contra hqS
  rcases hxq with h | ⟨c, a, b, hc, hca, hcb⟩
  · exact hqS (h ▸ hx)
  have hne : c a ≠ c b := by rw [hca, hcb]; exact fun h => hqS (h ▸ hx)
  have hnc : ¬ S.Chron (c a) (c b) := by rw [hca, hcb]; exact fun h => hqI ⟨x, hx, h⟩
  obtain ⟨v, T, hT, hTd, hGT, hvC, hvn⟩ := exists_null_geodesic_of_not_chron hsc hc hne hnc
  rw [hca] at hGT hvC hvn hTd
  rw [hcb] at hGT
  obtain ⟨P, hxU⟩ := hSg.2.2 x hx
  obtain ⟨hy₀, hxeq, hφeq⟩ := P.param hx hxU
  set y₀ := P.ψ (P.e x)
  have hxsrc : x ∈ P.e.source := by rw [← hxeq]; exact P.mem_source hy₀
  set k := trD (chartAt E x) P.e x v
  have hg := S.g_trD (chart_mem_atlas E x) P.he (mem_chart_source E x) hxsrc v v
  have hk : (S.metric P.e P.he).g (P.φ y₀) k k = 0 := by
    rw [hφeq, ← hg]; exact hvn
  have hkf : (S.metric P.e P.he).g (P.φ y₀) (S.timeField P.e P.he (P.φ y₀)) k < 0 := by
    rw [hφeq]
    exact (S.isFutureVec_iff_chart hvC.2.1 hvC.1 P.he hxsrc).1 hvC.2.2
  have hkv0 : trD P.e (chartAt E x) x k = v :=
    trD_inv (chart_mem_atlas E x) P.he (mem_chart_source E x) hxsrc v
  have hk0 : k ≠ 0 := fun h0 => hvC.1 (by rw [← hkv0, h0, map_zero])
  have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨w, hw⟩ := exists_not_perp_hypersurface hdimF (Fact.out)
    ((S.metric P.e P.he).lorentz _ (P.mem_U_metric hy₀)) (fderiv ℝ P.φ y₀)
    (P.spacelike y₀ hy₀) hk hk0
  have hev := exit_of_nonnormal P hy₀ hk hkf hw
  have hkv : trD P.e (chartAt E (P.e.symm (P.φ y₀))) (P.e.symm (P.φ y₀)) k = v := by
    rw [hxeq]; exact hkv0
  rw [hkv, hxeq] at hev
  obtain ⟨t, hy, htT⟩ := (hev.and (Ioo_mem_nhdsGT hT)).exists
  obtain ⟨y, hyV, hchr⟩ := hy
  -- push-up along the null geodesic from `t` to `T`
  obtain ⟨h0, -, -, hmax, -⟩ := S.geodAt_spec x v
  have hg' := S.geodAt_isGeodesic x v
  have hsub : Icc t T ⊆ S.geodDom x v := hg'.2.1.Icc_subset (hg'.2.1.Icc_subset h0 hTd
    ⟨htT.1.le, htT.2.le⟩) hTd
  have hC0 : S.CCone (S.geodAt x v 0) (vel (S.geodAt x v) 0) := by
    rw [(S.geodAt_spec x v).2.1, (S.geodAt_spec x v).2.2.1]; exact hvC
  have hC := hg'.cCone_const S h0 hC0
  have hcaus : S.Caus (S.geodAt x v t) (S.geodAt x v T) :=
    Or.inr ⟨_, t, T, hg'.isCausalCurve S htT.2 hsub fun u hu => hC u (hsub hu), rfl, rfl⟩
  exact hqI ⟨_, P.mem_Sg hyV, by rw [← hGT]; exact hchr.trans_caus hcaus⟩

/-- **The future horismos of a compact spacelike hypersurface is compact.** -/
theorem isCompact_EFut_hypersurface (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsCompactSpacelikeHypersurface Sg) : IsCompact (S.EFut Sg) := by
  have heq : S.EFut Sg = Sg \ S.IFut Sg := by
    refine Subset.antisymm (fun q hq => ⟨EFut_subset_hypersurface hsc hSg hq, hq.2⟩) ?_
    rintro q ⟨hqS, hqI⟩
    exact ⟨S.subset_JFut Sg hqS, hqI⟩
  rw [heq]
  exact hSg.2.1.diff (S.isOpen_IFut Sg)

/-- **A compact spacelike hypersurface yields the future trapped set `Sg \ I⁺(Sg)`.** -/
theorem isFutureTrapped_hypersurface (hsc : ∀ x, S.StronglyCausalAt x) {Sg : Set X}
    (hSg : S.IsCompactSpacelikeHypersurface Sg) : S.IsFutureTrapped (Sg \ S.IFut Sg) :=
  isFutureTrapped_inner hSg.2.1 (isLocallyAchronal_of_patches hsc hSg.2.2) hSg.1
    (isCompact_EFut_hypersurface hsc hSg)

end LorentzSpacetime

end SingularityLab.Geometry
