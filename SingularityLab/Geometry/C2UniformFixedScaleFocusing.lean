import SingularityLab.Geometry.C2GlobalSurfaceExpansion

/-! Common finite focal-or-affine bound in the proved single global initial affine scale. -/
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
variable {S : LorentzSpacetimeC2 E X}

/-- A single ε and bound 2/ε apply to every actual normal ray in the constructed global scale.
The affine alternative is a real finite unachieved LUB of that ray's actual maximal domain.
The focal alternative retains the actual SG34 focal/index certificate. This does not assert
that a focal point itself yields a timelike path or a global causal contradiction. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_focal_or_finite_end
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      let P := D.fixedScaleExpansionPoint hdim q;
      ∃ (ell : (Fin 2 → ℝ) → E) (J : Fin 2 → ℝ → E),
        IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        IsSurfaceJacobi S P.σ ell P.u₀ P.frame J ∧
        normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q ∧
        normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q ∧
        ((∃ F : C2FocalTimeCertificate (S := S) 2 P.σ ell P.u₀ P.frame J,
            F.t₁ ≤ 2 / ε) ∨
          ∃ T : ℝ, IsLUB (D.fixedScaleNormalDom q) T ∧
            (∀ t ∈ D.fixedScaleNormalDom q, t < T) ∧ T ≤ 2 / ε) := by
  obtain ⟨ε, hε, hmargin⟩ := D.exists_uniform_fixedScaleExpansion_margin hdim
  refine ⟨ε, hε, fun q => ?_⟩
  let P := D.fixedScaleExpansionPoint hdim q
  obtain ⟨hp, hC, ell, hell, hval, hf, hneg⟩ := D.fixedScaleExpansionPoint_spec hdim q
  change P.σ P.u₀ = q.1.proj at hp
  change ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) at hval
  have hgeo : normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q := by
    simp only [normalGeo, fixedScaleNormalGeo, hp, hval]
  have hdom : normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q := by
    simp only [normalDom, fixedScaleNormalDom, hp, hval]
  have hθ : nullExpansion S P.σ ell P.u₀ P.frame = D.fixedScaleExpansion hdim q := by
    change _ = (S.met (P.σ P.u₀)).surfaceExpansionRead
      (surfRead (E := E) P.σ P.u₀) c2StandardFrame P.u₀ _
    rw [← hval, surfaceExpansionRead_standard_eq_nullExpansion S hell P.orthonormal]
  have hbound : 2 / -nullExpansion S P.σ ell P.u₀ P.frame ≤ 2 / ε :=
    div_le_div_of_nonneg_left (by norm_num) hε (by rw [hθ]; linarith [hmargin q])
  have hd : Module.finrank ℝ E = 2 + 1 + 1 := by omega
  have hframe := adaptedNullFrame S 2 hd P.σ ell P.u₀ hell
  obtain ⟨J, hJ⟩ := (hframe.2.2.2.2.2.2 P.frame P.orthonormal).2
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  have hR : ∀ t ∈ normalDom S P.σ ell P.u₀, 0 ≤ t →
      0 ≤ S.ricA (normalGeo S P.σ ell P.u₀) t := by
    intro t ht _
    rw [hgeo]
    exact hRic _ _ (hmax.2 t (hdom ▸ ht)).1
  refine ⟨ell, J, hell, hval, hJ, hgeo, hdom, ?_⟩
  rcases c2_trapped_focal_dichotomy 2 hd (by norm_num) P.σ ell P.u₀ P.frame
      hell P.orthonormal hneg hR J hJ with F | haffine
  · exact Or.inl ⟨F, F.t₁_bound.trans hbound⟩
  · have hUB : ∀ t ∈ D.fixedScaleNormalDom q, t < 2 / ε := by
      intro t ht
      exact (haffine t (hdom.symm ▸ ht)).trans_le (by simpa using hbound)
    obtain ⟨T, hT, hTstrict⟩ := c2_finite_upper_end hmax.1
      ⟨2 / ε, fun t ht => (hUB t ht).le⟩
    exact Or.inr ⟨T, hT, hTstrict, hT.2 (fun t ht => (hUB t ht).le)⟩

/-- Under the actual causal-completeness reductio, every constructed normal ray has a focal
certificate by the same finite affine bound. Completeness is explicit and is used only to
exclude the independently proved finite-domain alternative. -/
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_focal_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      let P := D.fixedScaleExpansionPoint hdim q;
      ∃ (ell : (Fin 2 → ℝ) → E) (J : Fin 2 → ℝ → E),
        IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        IsSurfaceJacobi S P.σ ell P.u₀ P.frame J ∧
        normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q ∧
        normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q ∧
        ∃ F : C2FocalTimeCertificate (S := S) 2 P.σ ell P.u₀ P.frame J,
          F.t₁ ≤ 2 / ε := by
  obtain ⟨ε, hε, hbound⟩ := D.uniform_fixedScale_focal_or_finite_end hdim hRic
  refine ⟨ε, hε, fun q => ?_⟩
  obtain ⟨ell, J, hell, hval, hJ, hgeo, hdom, hbranch⟩ := hbound q
  rcases hbranch with hfocus | ⟨T, hT, hstrict, hTB⟩
  · exact ⟨ell, J, hell, hval, hJ, hgeo, hdom, hfocus⟩
  · have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
    have hD : D.fixedScaleNormalDom q = univ := hcomplete _ _ hmax.1
      (fun t ht => (hmax.2 t ht).1)
    have hlt := hstrict (T + 1) (by rw [hD]; exact Set.mem_univ _)
    linarith

end LorentzSpacetimeC2
end SingularityLab.Geometry
