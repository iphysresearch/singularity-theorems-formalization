import SingularityLab.Analysis.FlowSmooth
import SingularityLab.Geometry.AlongFrame
import SingularityLab.Geometry.Reparam

/-!
# SG-02 closeout 3c: smooth geodesic flow (chart level) and smooth chart representatives

* `contDiffOn_geodesicField`: the geodesic spray `(x,v) ↦ (v, −Γ(x)(v,v))` is `C^∞` on `U × E`.
* `flowGeod`: the (chart) geodesic flow `(T, (x,v)) ↦` state at time `T` of the maximal chart geodesic
  with data `(x,v)` at `0`; `flowDom` its domain.  **`isOpen_flowDom`, `contDiffOn_flowGeod`: the
  domain is open and the flow is `C^∞` on it** (from `Analysis.exists_smooth_solution` applied to the
  time-rescaled system `β' = T • spray(β)`).
* `flowGeod_eq`: any chart geodesic computes the flow.
* `IsGeodesic.contDiffOn`: chart geodesics are `C^∞`; `contDiffOn_linear`: solutions of linear ODEs
  with `C^∞` coefficients are `C^∞` (applied to parallel and Jacobi fields in charts).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Solutions of linear ODEs with smooth coefficients are smooth. -/
theorem contDiffOn_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
    (hI : IsOpen I) {A : ℝ → F →L[ℝ] F} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A I) {x : ℝ → F}
    (hx : ∀ t ∈ I, HasDerivAt x (A t (x t)) t) : ContDiffOn ℝ (⊤ : ℕ∞) x I := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n x I := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht => (hx t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun t ht => (hx t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have : ContDiffOn ℝ n (fun t => A t (x t)) I := (hA.of_le (by exact_mod_cast le_top)).clm_apply ih
      exact this.congr fun t ht => (hx t ht).deriv
  exact contDiffOn_infty.2 fun n => key n

namespace LorentzMetric

variable (M : LorentzMetric E)

theorem contDiffOn_geodesicField : ContDiffOn ℝ (⊤ : ℕ∞) M.geodesicField (M.U ×ˢ univ) := by
  intro q hq
  have hΓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E × E => M.Γ q.1) q :=
    (M.contDiffAt_Γ hq.1).comp q contDiffAt_fst
  exact (contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg)
    |>.contDiffWithinAt

theorem isOpen_U_prod : IsOpen (M.U ×ˢ (univ : Set E)) := M.isOpen_U.prod isOpen_univ

variable {M}

/-- A solution of the time-rescaled spray `β' = T • spray(β)` projects to a geodesic. -/
theorem geodesic_of_rescaled {T : ℝ} {β : ℝ → E × E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJn : J.Nonempty) (hβU : ∀ τ ∈ J, (β τ).1 ∈ M.U)
    (hβ : ∀ τ ∈ J, HasDerivAt β (T • M.geodesicField (β τ)) τ) :
    M.IsGeodesic (fun τ => (β τ).1) J ∧ ∀ τ ∈ J, deriv (fun τ => (β τ).1) τ = T • (β τ).2 := by
  have h1 : ∀ τ ∈ J, HasDerivAt (fun τ => (β τ).1) (T • (β τ).2) τ := fun τ hτ => by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := β τ)).comp_hasDerivAt τ (hβ τ hτ)
    simp only [geodesicField, coe_fst', Prod.smul_fst] at this
    exact this
  have hd : ∀ τ ∈ J, deriv (fun τ => (β τ).1) τ = T • (β τ).2 := fun τ hτ => (h1 τ hτ).deriv
  refine ⟨⟨hJ, hJc, hJn, hβU, fun τ hτ => by rw [hd τ hτ]; exact h1 τ hτ, fun τ hτ => ?_⟩, hd⟩
  have h2 : HasDerivAt (fun τ => T • (β τ).2) (T • (T • -M.Γ (β τ).1 (β τ).2 (β τ).2)) τ := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := β τ)).comp_hasDerivAt τ (hβ τ hτ)
    simp only [geodesicField] at this
    exact this.const_smul T
  have hev : deriv (fun τ => (β τ).1) =ᶠ[𝓝 τ] fun τ => T • (β τ).2 :=
    Filter.mem_of_superset (hJ.mem_nhds hτ) fun s hs => hd s hs
  refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hd τ hτ]
  simp only [map_smul, smul_apply, smul_neg, smul_smul]

/-! ### The chart geodesic flow -/

variable (M)

/-- The maximal chart geodesic with initial data `z` at `0` (junk if `z.1 ∉ U`). -/
noncomputable def maxG (z : E × E) : (ℝ → E) × Set ℝ := by
  classical
  exact if h : z.1 ∈ M.U then
    (Classical.choose (M.exists_maximal_geodesic h z.2 0),
      Classical.choose (Classical.choose_spec (M.exists_maximal_geodesic h z.2 0)))
  else (fun _ => z.1, ∅)

theorem maxG_spec {z : E × E} (h : z.1 ∈ M.U) :
    (0 : ℝ) ∈ (M.maxG z).2 ∧ (M.maxG z).1 0 = z.1 ∧ deriv (M.maxG z).1 0 = z.2 ∧
      M.IsMaximalGeodesic (M.maxG z).1 (M.maxG z).2 ∧
      ∀ (γ' : ℝ → E) (J : Set ℝ), M.IsGeodesic γ' J → (0 : ℝ) ∈ J → γ' 0 = z.1 →
        deriv γ' 0 = z.2 → J ⊆ (M.maxG z).2 ∧ EqOn γ' (M.maxG z).1 J := by
  simp only [maxG, h, dif_pos]
  exact Classical.choose_spec (Classical.choose_spec (M.exists_maximal_geodesic h z.2 0))

/-- Domain of the chart geodesic flow. -/
def flowDom : Set (ℝ × (E × E)) := {q | q.2.1 ∈ M.U ∧ q.1 ∈ (M.maxG q.2).2}

/-- **Chart geodesic flow**: state at time `q.1` of the maximal geodesic with data `q.2`. -/
noncomputable def flowGeod (q : ℝ × (E × E)) : E × E :=
  ((M.maxG q.2).1 q.1, deriv (M.maxG q.2).1 q.1)

variable {M}

/-- Every chart geodesic through the data computes the flow. -/
theorem flowGeod_eq {σ : ℝ → E} {J : Set ℝ} (hσ : M.IsGeodesic σ J) (h0 : (0 : ℝ) ∈ J) {T : ℝ}
    (hT : T ∈ J) : (T, (σ 0, deriv σ 0)) ∈ M.flowDom ∧
      M.flowGeod (T, (σ 0, deriv σ 0)) = (σ T, deriv σ T) := by
  have hU : σ 0 ∈ M.U := hσ.mem_U 0 h0
  obtain ⟨-, -, -, -, hmax⟩ := M.maxG_spec (z := (σ 0, deriv σ 0)) hU
  obtain ⟨hsub, heq⟩ := hmax σ J hσ h0 rfl rfl
  refine ⟨⟨hU, hsub hT⟩, ?_⟩
  have hev : σ =ᶠ[𝓝 T] (M.maxG (σ 0, deriv σ 0)).1 :=
    Filter.mem_of_superset (hσ.isOpen.mem_nhds hT) heq
  simp only [flowGeod, ← heq hT, ← hev.deriv_eq]

theorem flowGeod_zero {z : E × E} (h : z.1 ∈ M.U) : (0, z) ∈ M.flowDom ∧ M.flowGeod (0, z) = z := by
  obtain ⟨h0, hx, hv, -, -⟩ := M.maxG_spec h
  exact ⟨⟨h, h0⟩, Prod.ext hx hv⟩

theorem maxG_geodesic {z : E × E} (h : z.1 ∈ M.U) : M.IsGeodesic (M.maxG z).1 (M.maxG z).2 :=
  (M.maxG_spec h).2.2.2.1.1

/-- **The chart geodesic flow is `C^∞` near every point of its domain** (and the domain is a
neighbourhood of each of its points). -/
theorem flowGeod_contDiffAt {q₀ : ℝ × (E × E)} (hq₀ : q₀ ∈ M.flowDom) :
    M.flowDom ∈ 𝓝 q₀ ∧ ContDiffAt ℝ (⊤ : ℕ∞) M.flowGeod q₀ := by
  obtain ⟨T₀, z₀⟩ := q₀
  obtain ⟨hzU, hT₀⟩ := hq₀
  set γ₀ := (M.maxG z₀).1
  set I₀ := (M.maxG z₀).2
  obtain ⟨h00, hx0, hv0, ⟨hγ₀, -⟩, -⟩ := M.maxG_spec hzU
  -- a margin `δ` with `T₀ τ ∈ I₀` for `τ ∈ [-δ, 1+δ]`
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, T₀ * τ ∈ I₀ := fun τ hτ => by
    have hc := isPreconnected_iff_ordConnected.1 hγ₀.isPreconnected
    rcases le_total 0 T₀ with h | h
    · exact hc.out h00 hT₀ ⟨mul_nonneg h hτ.1, by nlinarith [hτ.2]⟩
    · exact hc.out hT₀ h00 ⟨by nlinarith [hτ.2], mul_nonpos_of_nonpos_of_nonneg h hτ.1⟩
  have hcomp : IsCompact ((fun τ => T₀ * τ) '' Icc (0 : ℝ) 1) := isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε, hεI⟩ := hcomp.exists_cthickening_subset_open hγ₀.isOpen
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg τ hτ)
  set δ : ℝ := ε / (|T₀| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmarg : ∀ τ ∈ Icc (-δ) (1 + δ), T₀ * τ ∈ I₀ := fun τ hτ => by
    apply hεI
    set τ' := max 0 (min τ 1)
    have hτ' : τ' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    refine Metric.mem_cthickening_of_dist_le _ (T₀ * τ') _ _ ⟨τ', hτ', rfl⟩ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have h1 : |τ - τ'| ≤ δ := by
      rw [abs_le]; constructor
      · simp only [τ']; rcases le_total τ 1 with h | h
        · rw [min_eq_left h]; rcases le_total 0 τ with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith [hτ.1]
        · rw [min_eq_right h, max_eq_right zero_le_one]; linarith
      · simp only [τ']; rcases le_total τ 1 with h | h
        · rw [min_eq_left h]; rcases le_total 0 τ with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_right h, max_eq_right zero_le_one]; linarith [hτ.2]
    calc |T₀| * |τ - τ'| ≤ |T₀| * δ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ (|T₀| + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by simp only [δ]; field_simp
  -- the rescaled base solution
  set α₀ : ℝ → E × E := fun τ => (γ₀ (T₀ * τ), deriv γ₀ (T₀ * τ))
  have hα₀ : ∀ τ ∈ Icc (-δ) (1 + δ), HasDerivAt α₀ (T₀ • M.geodesicField (α₀ τ)) τ := by
    intro τ hτ
    have hd := (hγ₀.hasDerivAt_prod (hmarg τ hτ)).scomp τ ((hasDerivAt_id τ).const_mul T₀)
    simpa [α₀, Function.comp_def, mul_one] using hd
  have hW₀ : ∀ τ ∈ Icc (-δ) (1 + δ), (T₀, α₀ τ) ∈ (univ : Set ℝ) ×ˢ (M.U ×ˢ univ) :=
    fun τ hτ => ⟨mem_univ _, hγ₀.mem_U _ (hmarg τ hτ), mem_univ _⟩
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (E × E) => p.1 • M.geodesicField p.2)
      ((univ : Set ℝ) ×ˢ (M.U ×ˢ univ)) := by
    refine contDiffOn_fst.smul ?_
    exact (M.contDiffOn_geodesicField).comp contDiffOn_snd fun p hp => hp.2
  have h0mem : (0 : ℝ) ∈ Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨U, sol, hUo, hqU, hsol, hsm, -⟩ := Analysis.exists_smooth_solution
    (isOpen_univ.prod M.isOpen_U_prod) hf (by linarith) h0mem hα₀ hW₀
  have hα0 : α₀ 0 = z₀ := by simp [α₀, hx0, hv0, γ₀]
  rw [hα0] at hqU hsm
  -- on `U` the flow is the time-`1` value of the solution
  have hflow : ∀ q ∈ U, q ∈ M.flowDom ∧ M.flowGeod q = sol q 1 := by
    rintro ⟨T, z⟩ hq
    obtain ⟨hs0, hsW, hsd⟩ := hsol (T, z) hq
    have hJ : (0 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    obtain ⟨hu, hud⟩ := geodesic_of_rescaled (M := M) (T := T) (β := sol (T, z)) isOpen_Ioo
      isPreconnected_Ioo ⟨0, hJ⟩ (fun τ hτ => (hsW τ (Ioo_subset_Icc_self hτ)).2.1)
      (fun τ hτ => hsd τ hτ)
    have hs0' : sol (T, z) 0 = z := hs0
    by_cases hT : T = 0
    · subst hT
      have hconst : ∀ τ ∈ Ioo (-δ) (1 + δ), sol (0, z) τ = z := by
        intro τ hτ
        have hd0 : ∀ s ∈ Ioo (-δ) (1 + δ), HasDerivAt (sol (0, z)) 0 s := fun s hs => by
          simpa using hsd s hs
        have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun s hs => (hd0 s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => (hd0 s hs).deriv) hτ hJ
        rw [this, hs0']
      have hzU' : z.1 ∈ M.U := by have := hsW 0 (Ioo_subset_Icc_self hJ); rw [hs0'] at this; exact this.2.1
      obtain ⟨hm, he⟩ := flowGeod_zero hzU'
      exact ⟨hm, he.trans (hconst 1 h1).symm⟩
    · -- undo the time rescaling
      obtain ⟨hσ, hσd⟩ := hu.comp_affine (inv_ne_zero hT) 0
      set σ := fun s => (sol (T, z) (T⁻¹ * s + 0)).1
      have hm0 : (0 : ℝ) ∈ (fun s => T⁻¹ * s + 0) ⁻¹' Ioo (-δ) (1 + δ) := by simpa using hJ
      have hmT : T ∈ (fun s => T⁻¹ * s + 0) ⁻¹' Ioo (-δ) (1 + δ) := by
        simp only [mem_preimage, add_zero, inv_mul_cancel₀ hT]; exact h1
      have hσ0 : σ 0 = z.1 := by simp [σ, hs0']
      have hσd0 : deriv σ 0 = z.2 := by
        rw [hσd 0 hm0]; simp only [mul_zero, zero_add]
        rw [hud 0 hJ, hs0', smul_smul, inv_mul_cancel₀ hT, one_smul]
      have hσT : σ T = (sol (T, z) 1).1 := by simp [σ, inv_mul_cancel₀ hT]
      have hσdT : deriv σ T = (sol (T, z) 1).2 := by
        rw [hσd T hmT]; simp only [add_zero, inv_mul_cancel₀ hT]
        rw [hud 1 h1, smul_smul, inv_mul_cancel₀ hT, one_smul]
      obtain ⟨hm, he⟩ := flowGeod_eq hσ hm0 hmT
      rw [hσ0, hσd0] at hm he
      exact ⟨hm, he.trans (Prod.ext hσT hσdT)⟩
  refine ⟨Filter.mem_of_superset (hUo.mem_nhds hqU) fun q hq => (hflow q hq).1, ?_⟩
  refine (hsm 1 ⟨by linarith, by linarith⟩).congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset (hUo.mem_nhds hqU) fun q hq => (hflow q hq).2

theorem isOpen_flowDom : IsOpen M.flowDom :=
  isOpen_iff_mem_nhds.2 fun _ hq => (flowGeod_contDiffAt hq).1

theorem contDiffOn_flowGeod : ContDiffOn ℝ (⊤ : ℕ∞) M.flowGeod M.flowDom := fun _ hq =>
  (flowGeod_contDiffAt hq).2.contDiffWithinAt

/-- **Chart geodesics are `C^∞`.** -/
theorem IsGeodesic.contDiffOn {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) :
    ContDiffOn ℝ (⊤ : ℕ∞) γ I := by
  intro t₀ ht₀
  obtain ⟨hσ, hσd⟩ := h.comp_affine one_ne_zero t₀
  have hm0 : (0 : ℝ) ∈ (fun s => 1 * s + t₀) ⁻¹' I := by simpa using ht₀
  have e1 : γ (1 * 0 + t₀) = γ t₀ := by simp
  have e2 : deriv (fun s => γ (1 * s + t₀)) 0 = deriv γ t₀ := by rw [hσd 0 hm0]; simp
  have heq : ∀ t ∈ I, γ t = (M.flowGeod (t - t₀, (γ t₀, deriv γ t₀))).1 := fun t ht => by
    have hmt : t - t₀ ∈ (fun s => 1 * s + t₀) ⁻¹' I := by simpa using ht
    obtain ⟨-, he⟩ := flowGeod_eq hσ hm0 hmt
    rw [e1, e2] at he
    rw [he]; simp
  have hdom : (t₀ - t₀, (γ t₀, deriv γ t₀)) ∈ M.flowDom := by
    have hmt : t₀ - t₀ ∈ (fun s => 1 * s + t₀) ⁻¹' I := by simpa using ht₀
    have := (flowGeod_eq hσ hm0 hmt).1
    beta_reduce at this
    rwa [e1, e2] at this
  have hsm := (contDiffAt_fst.comp _ (flowGeod_contDiffAt hdom).2).comp t₀
    ((contDiffAt_id.sub contDiffAt_const).prodMk contDiffAt_const)
  exact (hsm.congr_of_eventuallyEq (Filter.mem_of_superset (h.isOpen.mem_nhds ht₀)
    fun t ht => heq t ht)).contDiffWithinAt

end LorentzMetric

end SingularityLab.Geometry
