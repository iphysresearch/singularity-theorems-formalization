import SingularityLab.Geometry.GeodesicFlow

/-!
# SG-02 closeout 4a: pointwise first and second variation of energy (chart level)

For a `C³` two-parameter map `F(s,τ)` in a coordinate domain whose slice `τ ↦ F(0,τ)` is a geodesic
at `τ = t₀`, with `T = ∂_τF`, variation field `V = ∂_sF(0,·)` and acceleration
`A = D_s∂_sF(0,·) = ∂_s²F + Γ(V,V)`:

* `hasDerivAt_energy`: `∂_s g(∂_τF, ∂_τF) = 2 g(D_s∂_τF, ∂_τF)` (all `s`), and
  `covDs_eq_covDt`: `D_s∂_τF = D_τ∂_sF` at `s = 0`;
* `hasDerivAt_energy_deriv` (**second variation of energy, pointwise**, any `C³` variation):
  `∂_s² g(∂_τF,∂_τF)|_{s=0} = 2( g(D_τV,D_τV) − g(R(V,T)T,V) + g(D_τA, T) )`;
* `hasDerivAt_g_acc`: along the geodesic, `(g(A,T))' = g(D_τA,T)`.

The curvature commutation `D_sD_τ∂_sF − D_τD_s∂_sF = R(V,T)V` is proved inside
(`covDs_P_sub`), in the frozen convention `R(X,Y)Z = ∇_X∇_YZ − ∇_Y∇_XZ − ∇_{[X,Y]}Z`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A `C³` two-parameter map into the coordinate domain (no geodesic condition on the slices). -/
structure IsVariation (F : ℝ × ℝ → E) (O : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q
  mem_U : ∀ q ∈ O, F q ∈ M.U

variable {M}

namespace IsVariation

variable {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)} (hF : M.IsVariation F O)
include hF

theorem differentiableAt {q : ℝ × ℝ} (hq : q ∈ O) : DifferentiableAt ℝ F q :=
  (hF.contDiffAt q hq).differentiableAt (by norm_num)

theorem differentiableAt_fderiv {q : ℝ × ℝ} (hq : q ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ F) q :=
  ((hF.contDiffAt q hq).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)

theorem differentiableAt_fderiv2 {q : ℝ × ℝ} (hq : q ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q :=
  (((hF.contDiffAt q hq).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)

theorem eventually_mem_snd {s t : ℝ} (h : (s, t) ∈ O) : ∀ᶠ τ in 𝓝 t, (s, τ) ∈ O :=
  ((continuous_const.prodMk continuous_id).continuousAt (x := t)).preimage_mem_nhds
    (hF.isOpen.mem_nhds h)

theorem eventually_mem_fst {s t : ℝ} (h : (s, t) ∈ O) : ∀ᶠ σ in 𝓝 s, (σ, t) ∈ O :=
  ((continuous_id.prodMk continuous_const).continuousAt (x := s)).preimage_mem_nhds
    (hF.isOpen.mem_nhds h)

theorem deriv_snd {s t : ℝ} (h : (s, t) ∈ O) :
    deriv (fun τ => F (s, τ)) t = fderiv ℝ F (s, t) (0, 1) :=
  (hasDerivAt_slice_snd (hF.differentiableAt h)).deriv

theorem deriv_fst {s t : ℝ} (h : (s, t) ∈ O) :
    deriv (fun σ => F (σ, t)) s = fderiv ℝ F (s, t) (1, 0) :=
  (hasDerivAt_slice_fst (hF.differentiableAt h)).deriv

/-- `D_s ∂_τ F` along the slice `σ ↦ F(σ, t)`, written with partial derivatives. -/
theorem covDs_N {s t : ℝ} (h : (s, t) ∈ O) :
    M.covD (fun σ => F (σ, t)) (fun σ => fderiv ℝ F (σ, t) (0, 1)) s =
      fderiv ℝ (fderiv ℝ F) (s, t) (1, 0) (0, 1) +
        M.Γ (F (s, t)) (fderiv ℝ F (s, t) (1, 0)) (fderiv ℝ F (s, t) (0, 1)) := by
  have h1 := hasDerivAt_slice_fst (G := fun r => fderiv ℝ F r (0, 1)) (s := s) (t := t)
    (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv h) _)
  rw [fderiv_fderiv_apply (hF.differentiableAt_fderiv h)] at h1
  simp only [covD, h1.deriv, hF.deriv_fst h]

/-- **`D_s ∂_τ F = D_τ ∂_s F`** at every point (only `C²` and the symmetry of `Γ` are used). -/
theorem covDs_eq_covDt {s t : ℝ} (h : (s, t) ∈ O) :
    M.covD (fun σ => F (σ, t)) (fun σ => fderiv ℝ F (σ, t) (0, 1)) s =
      M.covD (fun τ => F (s, τ)) (fun τ => fderiv ℝ F (s, τ) (1, 0)) t := by
  have h2 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ F r (1, 0)) (s := s) (t := t)
    (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv h) _)
  rw [fderiv_fderiv_apply (hF.differentiableAt_fderiv h)] at h2
  rw [hF.covDs_N h]
  simp only [covD, h2.deriv, hF.deriv_snd h]
  rw [fderiv_fderiv_symm (hF.contDiffAt _ h) (by norm_num) (0, 1) (1, 0),
    M.Γ_symm (hF.mem_U _ h)]

/-- **First variation of energy** (pointwise in `τ = t`, every `s`). -/
theorem hasDerivAt_energy {s t : ℝ} (h : (s, t) ∈ O) :
    HasDerivAt (fun σ => M.g (F (σ, t)) (fderiv ℝ F (σ, t) (0, 1)) (fderiv ℝ F (σ, t) (0, 1)))
      (2 * M.g (F (s, t)) (fderiv ℝ (fderiv ℝ F) (s, t) (1, 0) (0, 1) +
          M.Γ (F (s, t)) (fderiv ℝ F (s, t) (1, 0)) (fderiv ℝ F (s, t) (0, 1)))
        (fderiv ℝ F (s, t) (0, 1))) s := by
  have hN : DifferentiableAt ℝ (fun σ => fderiv ℝ F (σ, t) (0, 1)) s :=
    (hasDerivAt_slice_fst (G := fun r => fderiv ℝ F r (0, 1)) (s := s) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv h) _)).differentiableAt
  have hc : DifferentiableAt ℝ (fun σ => F (σ, t)) s :=
    (hasDerivAt_slice_fst (hF.differentiableAt h)).differentiableAt
  have := M.hasDerivAt_g_along (γ := fun σ => F (σ, t)) (hF.mem_U _ h) hc hN hN
  rw [hF.covDs_N h, M.symm (hF.mem_U _ h) (fderiv ℝ F (s, t) (0, 1))] at this
  convert this using 1; ring

/-- The second partial `∂_s²F + Γ(∂_sF,∂_sF)` along the base slice (the acceleration). -/
noncomputable def acc (F : ℝ × ℝ → E) (M : LorentzMetric E) (τ : ℝ) : E :=
  fderiv ℝ (fderiv ℝ F) (0, τ) (1, 0) (1, 0) +
    M.Γ (F (0, τ)) (fderiv ℝ F (0, τ) (1, 0)) (fderiv ℝ F (0, τ) (1, 0))

/-- **Second variation of energy, pointwise** at `s = 0`, `τ = t` (any `C³` variation; the
geodesic condition on the base slice is only used afterwards, in `hasDerivAt_g_acc`). -/
theorem hasDerivAt_energy_deriv {t : ℝ} (ht : ((0 : ℝ), t) ∈ O) :
    HasDerivAt (fun σ => 2 * M.g (F (σ, t)) (fderiv ℝ (fderiv ℝ F) (σ, t) (1, 0) (0, 1) +
          M.Γ (F (σ, t)) (fderiv ℝ F (σ, t) (1, 0)) (fderiv ℝ F (σ, t) (0, 1)))
        (fderiv ℝ F (σ, t) (0, 1)))
      (2 * (M.indexIntegrandGeom (fun τ => F (0, τ)) (fun τ => fderiv ℝ F (0, τ) (1, 0)) t +
        M.g (F (0, t)) (M.covD (fun τ => F (0, τ)) (acc F M) t) (fderiv ℝ F (0, t) (0, 1)))) 0 := by
  set p : ℝ × ℝ := (0, t)
  set e₁ : ℝ × ℝ := (1, 0)
  set e₂ : ℝ × ℝ := (0, 1)
  set D := fderiv ℝ F
  set H := fderiv ℝ (fderiv ℝ F)
  set K3 := fderiv ℝ (fderiv ℝ (fderiv ℝ F))
  have hFp := hF.contDiffAt p ht
  have hUp := hF.mem_U p ht
  have hΓd := M.differentiableAt_Γ hUp
  -- `s`-derivatives along `σ ↦ F(σ,t)` at `σ = 0`
  have dF_s : HasDerivAt (fun σ => F (σ, t)) (D p e₁) 0 :=
    hasDerivAt_slice_fst (hF.differentiableAt ht)
  have dD1_s : HasDerivAt (fun σ => D (σ, t) e₁) (H p e₁ e₁) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => D r e₁) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dD2_s : HasDerivAt (fun σ => D (σ, t) e₂) (H p e₁ e₂) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => D r e₂) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dH12_s : HasDerivAt (fun σ => H (σ, t) e₁ e₂) (K3 p e₁ e₁ e₂) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => H r e₁ e₂) (s := 0) (t := t)
      (differentiableAt_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht) _ _)
    rwa [fderiv_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht)] at h
  have dΓ_s : HasDerivAt (fun σ => M.Γ (F (σ, t))) (fderiv ℝ M.Γ (F p) (D p e₁)) 0 := by
    have h := hΓd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dF_s
    exact h
  -- `τ`-derivatives along `τ ↦ F(0,τ)` at `τ = t`
  have dF_t : HasDerivAt (fun τ => F (0, τ)) (D p e₂) t :=
    hasDerivAt_slice_snd (hF.differentiableAt ht)
  have dD1_t : HasDerivAt (fun τ => D (0, τ) e₁) (H p e₂ e₁) t := by
    have h := hasDerivAt_slice_snd (G := fun r => D r e₁) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dH11_t : HasDerivAt (fun τ => H (0, τ) e₁ e₁) (K3 p e₂ e₁ e₁) t := by
    have h := hasDerivAt_slice_snd (G := fun r => H r e₁ e₁) (s := 0) (t := t)
      (differentiableAt_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht) _ _)
    rwa [fderiv_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht)] at h
  have dΓ_t : HasDerivAt (fun τ => M.Γ (F (0, τ))) (fderiv ℝ M.Γ (F p) (D p e₂)) t := by
    have h := hΓd.hasFDerivAt.comp_hasDerivAt t dF_t
    exact h
  -- the field `P(σ) = D_s ∂_τ F` and its covariant `s`-derivative at `0`
  set P : ℝ → E := fun σ => H (σ, t) e₁ e₂ + M.Γ (F (σ, t)) (D (σ, t) e₁) (D (σ, t) e₂)
  have dP : HasDerivAt P (K3 p e₁ e₁ e₂ + ((fderiv ℝ M.Γ (F p) (D p e₁) (D p e₁) +
      M.Γ (F p) (H p e₁ e₁)) (D p e₂) + M.Γ (F p) (D p e₁) (H p e₁ e₂))) 0 := by
    have := dH12_s.add ((dΓ_s.clm_apply dD1_s).clm_apply dD2_s)
    exact this
  have hN : DifferentiableAt ℝ (fun σ => D (σ, t) e₂) 0 := dD2_s.differentiableAt
  have hc : DifferentiableAt ℝ (fun σ => F (σ, t)) 0 := dF_s.differentiableAt
  have hgP := M.hasDerivAt_g_along (γ := fun σ => F (σ, t)) hUp hc dP.differentiableAt hN
  -- `D_s N = P` near `0`, so `D_s N (0) = P 0`
  have hcovN : M.covD (fun σ => F (σ, t)) (fun σ => D (σ, t) e₂) 0 = P 0 := hF.covDs_N ht
  have hcovP : M.covD (fun σ => F (σ, t)) P 0 = deriv P 0 + M.Γ (F p) (D p e₁) (P 0) := by
    simp only [covD, hF.deriv_fst ht]; rfl
  rw [hcovN, hcovP, dP.deriv] at hgP
  -- the acceleration along `τ` and its covariant derivative
  have hA_ev : acc F M =ᶠ[𝓝 t] fun τ => H (0, τ) e₁ e₁ + M.Γ (F (0, τ)) (D (0, τ) e₁) (D (0, τ) e₁) :=
    Filter.Eventually.of_forall fun τ => rfl
  have dA : HasDerivAt (acc F M) (K3 p e₂ e₁ e₁ + ((fderiv ℝ M.Γ (F p) (D p e₂) (D p e₁) +
      M.Γ (F p) (H p e₂ e₁)) (D p e₁) + M.Γ (F p) (D p e₁) (H p e₂ e₁))) t := by
    have := dH11_t.add ((dΓ_t.clm_apply dD1_t).clm_apply dD1_t)
    exact this
  have hcovA : M.covD (fun τ => F (0, τ)) (acc F M) t =
      deriv (acc F M) t + M.Γ (F p) (D p e₂) (acc F M t) := by
    simp only [covD, hF.deriv_snd ht]; rfl
  -- the base slice: velocity and `D_τ V`
  have hV_ev : (fun τ => D (0, τ) e₁) = fun τ => D (0, τ) e₁ := rfl
  have hcovV : M.covD (fun τ => F (0, τ)) (fun τ => D (0, τ) e₁) t =
      H p e₂ e₁ + M.Γ (F p) (D p e₂) (D p e₁) := by
    simp only [covD, dD1_t.deriv, hF.deriv_snd ht]; rfl
  -- symmetries
  have hH12 : H p e₁ e₂ = H p e₂ e₁ := fderiv_fderiv_symm hFp (by norm_num) _ _
  have hK : K3 p e₁ e₁ e₂ = K3 p e₂ e₁ e₁ := by
    rw [fderiv3_symm₂₃ hFp, fderiv3_symm₁₂ hFp]
  set x := F p
  set T := D p e₂
  set Vv := D p e₁
  -- the curvature commutation: `D_s P − D_τ A = R(V,T)V`
  have hcomm : K3 p e₁ e₁ e₂ + ((fderiv ℝ M.Γ x Vv Vv + M.Γ x (H p e₁ e₁)) T +
      M.Γ x Vv (H p e₁ e₂)) + M.Γ x Vv (P 0) =
      M.covD (fun τ => F (0, τ)) (acc F M) t + M.riem x Vv T Vv := by
    rw [hcovA, dA.deriv]
    simp only [P, acc, riem, _root_.add_apply]
    have s1 := M.Γ_symm hUp (H p e₁ e₁) T
    have s2 := M.Γ_symm hUp Vv T
    have s3 := M.DΓ_symm hUp Vv Vv T
    have s4 := M.Γ_symm hUp (H p e₂ e₁) Vv
    rw [hH12, hK]
    simp only [map_add]
    rw [s2] at *
    linear_combination (norm := module) s1 + s3 - s4
  -- assemble
  refine (hgP.const_mul 2).congr_deriv ?_
  · rw [hcomm]
    have hR : M.g x (M.riem x Vv T Vv) T = -M.g x (M.riem x Vv T T) Vv := by
      have := M.Rm_antisymm₃₄ hUp Vv T Vv T
      simp only [Rm] at this
      exact this
    have hPV : P 0 = M.covD (fun τ => F (0, τ)) (fun τ => D (0, τ) e₁) t := by
      rw [hcovV]; simp only [P]; rw [hH12, M.Γ_symm hUp Vv T]
    simp only [indexIntegrandGeom, map_add, _root_.add_apply, hR, hF.deriv_snd ht]
    rw [← hPV]
    ring

end IsVariation

/-- Along a geodesic, `(g(A,T))' = g(D_τA, T)`. -/
theorem hasDerivAt_g_acc {γ A : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγd : HasDerivAt γ (deriv γ t) t)
    (hgeo : HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t)
    (hA : DifferentiableAt ℝ A t) :
    HasDerivAt (fun τ => M.g (γ τ) (A τ) (deriv γ τ)) (M.g (γ t) (M.covD γ A t) (deriv γ t)) t := by
  have := M.hasDerivAt_g_along hγU hγd.differentiableAt hA hgeo.differentiableAt
  have h0 : M.covD γ (deriv γ) t = 0 := by simp [covD, hgeo.deriv]
  rwa [h0, map_zero, add_zero] at this

end LorentzMetric

end SingularityLab.Geometry
