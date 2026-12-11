import SingularityLab.Geometry.Curvature
import SingularityLab.Analysis.LinearODE

/-!
# SG-02 A: curves, covariant derivative along curves, geodesics, parallel transport

All objects use the **same** constructed Christoffel map `M.Γ` of the metric `M.g`.

* `covD γ V t = V'(t) + Γ(γ t)(γ'(t), V t)` — covariant derivative along a curve; product rule
  `hasDerivAt_g_along` (`d/dt g(V,W) = g(DV,W) + g(V,DW)`, from metric compatibility).
* `IsGeodesic γ I`: `I` a nonempty open connected parameter interval, `γ(I) ⊆ U`, and the geodesic
  equation `γ'' = −Γ(γ',γ')`, i.e. `covD γ γ' = 0` (`covD_velocity`).
* local existence (`exists_geodesic`, Picard–Lindelöf on `E × E`) and uniqueness
  (`IsGeodesic.eqOn`, on the whole common interval);
* maximal extension (`exists_maximal_geodesic`): union of all geodesics with the same initial data,
  same affine parameter; every such geodesic is a restriction of it.  Maximality is relative to the
  coordinate domain `U` (coordinate-local model) and is **not** a completeness statement.
* parallel transport existence on compact subintervals (`exists_parallel`) and preservation of `g`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- Covariant derivative of a vector field `V` along a curve `γ`. -/
noncomputable def covD (γ V : ℝ → E) (t : ℝ) : E := deriv V t + M.Γ (γ t) (deriv γ t) (V t)

/-- **Product rule along a curve** (metric compatibility). -/
theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring

/-- `g(V,W)` is constant on a preconnected open set along which `V`, `W` are parallel. -/
theorem g_const_of_covD_zero {γ V W : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hγU : ∀ t ∈ I, γ t ∈ M.U) (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hV : ∀ t ∈ I, DifferentiableAt ℝ V t) (hW : ∀ t ∈ I, DifferentiableAt ℝ W t)
    (hDV : ∀ t ∈ I, M.covD γ V t = 0) (hDW : ∀ t ∈ I, M.covD γ W t = 0) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    M.g (γ s) (V s) (W s) = M.g (γ t) (V t) (W t) := by
  have hd : ∀ u ∈ I, HasDerivAt (fun s => M.g (γ s) (V s) (W s)) 0 u := by
    intro u hu
    have := M.hasDerivAt_g_along (hγU u hu) (hγ u hu) (hV u hu) (hW u hu)
    rwa [hDV u hu, hDW u hu, map_zero, _root_.zero_apply, map_zero, zero_add]
      at this
  exact hI.is_const_of_deriv_eq_zero hIc (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) hs ht

/-- **Geodesic** on a nonempty open connected parameter interval `I`. -/
structure IsGeodesic (γ : ℝ → E) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  nonempty : I.Nonempty
  mem_U : ∀ t ∈ I, γ t ∈ M.U
  hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t
  hasDerivAt_deriv : ∀ t ∈ I, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t

variable {M}

/-- The geodesic equation is `covD γ γ' = 0`. -/
theorem IsGeodesic.covD_velocity {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : M.covD γ (deriv γ) t = 0 := by
  simp [covD, (h.hasDerivAt_deriv t ht).deriv]

/-- `g(γ',γ')` is constant along a geodesic (so causal character and unit normalisation are
preserved). -/
theorem IsGeodesic.g_velocity_const {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    M.g (γ s) (deriv γ s) (deriv γ s) = M.g (γ t) (deriv γ t) (deriv γ t) :=
  M.g_const_of_covD_zero h.isOpen h.isPreconnected h.mem_U
    (fun u hu => (h.hasDerivAt u hu).differentiableAt)
    (fun u hu => (h.hasDerivAt_deriv u hu).differentiableAt)
    (fun u hu => (h.hasDerivAt_deriv u hu).differentiableAt)
    (fun _ hu => h.covD_velocity hu) (fun _ hu => h.covD_velocity hu) hs ht

variable (M)

/-- The first-order geodesic vector field on `E × E`: `(x, p) ↦ (p, −Γ x p p)`. -/
noncomputable def geodesicField (q : E × E) : E × E := (q.2, -M.Γ q.1 q.2 q.2)

theorem contDiffAt_geodesicField {q : E × E} (hq : q.1 ∈ M.U) :
    ContDiffAt ℝ 1 M.geodesicField q := by
  have hΓ : ContDiffAt ℝ 1 (fun q : E × E => M.Γ q.1) q :=
    ((M.contDiffAt_Γ hq).of_le (by exact_mod_cast le_top)).comp q contDiffAt_fst
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

variable {M}

/-- A geodesic gives an integral curve of `geodesicField`. -/
theorem IsGeodesic.hasDerivAt_prod {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (M.geodesicField (γ t, deriv γ t)) t :=
  (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)

/-- **Local uniqueness** at a point where the data agree. -/
theorem IsGeodesic.eventuallyEq {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ} (h₁ : M.IsGeodesic γ₁ I₁)
    (h₂ : M.IsGeodesic γ₂ I₂) {t₀ : ℝ} (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂)
    (heq : (γ₁ t₀, deriv γ₁ t₀) = (γ₂ t₀, deriv γ₂ t₀)) :
    (fun s => (γ₁ s, deriv γ₁ s)) =ᶠ[𝓝 t₀] (fun s => (γ₂ s, deriv γ₂ s)) := by
  obtain ⟨K, s, hs, hK⟩ := (M.contDiffAt_geodesicField (q := (γ₁ t₀, deriv γ₁ t₀))
    (h₁.mem_U t₀ ht₁)).exists_lipschitzOnWith
  have hc₁ : ContinuousAt (fun s => (γ₁ s, deriv γ₁ s)) t₀ :=
    (h₁.hasDerivAt_prod ht₁).continuousAt
  have hc₂ : ContinuousAt (fun s => (γ₂ s, deriv γ₂ s)) t₀ :=
    (h₂.hasDerivAt_prod ht₂).continuousAt
  have hs₂ : s ∈ 𝓝 (γ₂ t₀, deriv γ₂ t₀) := by rw [← heq]; exact hs
  apply ODE_solution_unique_of_eventually (v := fun _ => M.geodesicField) (s := fun _ => s)
    (K := K) (Eventually.of_forall fun _ => hK)
  · filter_upwards [h₁.isOpen.mem_nhds ht₁, hc₁.preimage_mem_nhds hs] with r hr hrs
    exact ⟨h₁.hasDerivAt_prod hr, hrs⟩
  · filter_upwards [h₂.isOpen.mem_nhds ht₂, hc₂.preimage_mem_nhds hs₂] with r hr hrs
    exact ⟨h₂.hasDerivAt_prod hr, hrs⟩
  · exact heq

/-- **Uniqueness of geodesics** on the whole common parameter interval. -/
theorem IsGeodesic.eqOn {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ} (h₁ : M.IsGeodesic γ₁ I₁)
    (h₂ : M.IsGeodesic γ₂ I₂) {t₀ : ℝ} (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂)
    (hx : γ₁ t₀ = γ₂ t₀) (hv : deriv γ₁ t₀ = deriv γ₂ t₀) :
    EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (deriv γ₁) (deriv γ₂) (I₁ ∩ I₂) := by
  set Φ₁ := fun s => (γ₁ s, deriv γ₁ s)
  set Φ₂ := fun s => (γ₂ s, deriv γ₂ s)
  set P := I₁ ∩ I₂
  have hPo : IsOpen P := h₁.isOpen.inter h₂.isOpen
  have hPc : IsPreconnected P := by
    rw [isPreconnected_iff_ordConnected] at *
    exact (isPreconnected_iff_ordConnected.1 h₁.isPreconnected).inter
      (isPreconnected_iff_ordConnected.1 h₂.isPreconnected)
  set u := {t | ∀ᶠ s in 𝓝 t, Φ₁ s = Φ₂ s}
  have hcont : ContinuousOn (fun s => Φ₁ s - Φ₂ s) P := fun t ht =>
    ((h₁.hasDerivAt_prod ht.1).continuousAt.sub
      (h₂.hasDerivAt_prod ht.2).continuousAt).continuousWithinAt
  set v := P ∩ (fun s => Φ₁ s - Φ₂ s) ⁻¹' {0}ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv' : IsOpen v := hcont.isOpen_inter_preimage hPo isOpen_compl_singleton
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro t htu htv
    exact htv.2 (by simp [htu.self_of_nhds])
  have hcover : P ⊆ u ∪ v := by
    intro t ht
    by_cases h : Φ₁ t = Φ₂ t
    · exact Or.inl (h₁.eventuallyEq h₂ ht.1 ht.2 h)
    · exact Or.inr ⟨ht, by simpa [sub_eq_zero] using h⟩
  have hne : (P ∩ u).Nonempty :=
    ⟨t₀, ⟨ht₁, ht₂⟩, h₁.eventuallyEq h₂ ht₁ ht₂ (by simp [hx, hv])⟩
  have hsub := hPc.subset_left_of_subset_union hu hv' hdisj hcover hne
  have hall : ∀ t ∈ P, Φ₁ t = Φ₂ t := fun t ht => (hsub ht).self_of_nhds
  exact ⟨fun t ht => congrArg Prod.fst (hall t ht), fun t ht => congrArg Prod.snd (hall t ht)⟩

/-- **Local existence of geodesics** with arbitrary initial point in `U` and velocity. -/
theorem exists_geodesic {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → E, γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (M.contDiffAt_geodesicField (q := (x₀, v₀)) hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      t₀
  set γ : ℝ → E := fun t => (α t).1
  have hγd : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt γ (α t).2 t := fun t ht => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
    exact h
  have hderiv : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv γ t = (α t).2 := fun t ht => (hγd t ht).deriv
  have hderiv_ev : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv γ =ᶠ[𝓝 t] fun s => (α s).2 :=
    fun t ht => Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hderiv s hs
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  -- shrink so that the curve stays in `U`
  have hcont : ContinuousAt γ t₀ := (hγd t₀ ht₀).continuousAt
  have hU : γ ⁻¹' M.U ∈ 𝓝 t₀ := hcont.preimage_mem_nhds (M.isOpen_U.mem_nhds (by simp [γ, hα0, hx]))
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hδ
  have hsub : Ioo (t₀ - ε') (t₀ + ε') ⊆ Ioo (t₀ - ε) (t₀ + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  refine ⟨ε', hε', γ, by simp [γ, hα0], by rw [hderiv t₀ ht₀, hα0], ?_⟩
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨t₀, by constructor <;> linarith⟩, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · apply hδU
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε δ]
  · rw [hderiv t (hsub ht)]; exact hγd t (hsub ht)
  · have h2 : HasDerivAt (fun s => (α s).2) (-M.Γ (α t).1 (α t).2 (α t).2) t := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t (hsub ht))
      exact h
    rw [hderiv t (hsub ht)]
    exact h2.congr_of_eventuallyEq (hderiv_ev t (hsub ht))

/-- **Maximal geodesic** (relative to the coordinate domain `U`): no geodesic on a larger
interval extends it with the same affine parameter. -/
def IsMaximalGeodesic (M : LorentzMetric E) (γ : ℝ → E) (I : Set ℝ) : Prop :=
  M.IsGeodesic γ I ∧ ∀ (γ' : ℝ → E) (J : Set ℝ), M.IsGeodesic γ' J → I ⊆ J → EqOn γ γ' I → J ⊆ I

/-- **Existence of the maximal extension.**  Given initial data `(x₀, v₀)` at `t₀`, there is a
geodesic `γ` on `I ∋ t₀` with this data which is maximal, and every geodesic with the same
data at `t₀` is a restriction of `γ`. -/
theorem exists_maximal_geodesic {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ (γ : ℝ → E) (I : Set ℝ), t₀ ∈ I ∧ γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsMaximalGeodesic γ I ∧
      ∀ (γ' : ℝ → E) (J : Set ℝ), M.IsGeodesic γ' J → t₀ ∈ J → γ' t₀ = x₀ →
        deriv γ' t₀ = v₀ → J ⊆ I ∧ EqOn γ' γ J := by
  classical
  -- admissible pairs
  let Good : (ℝ → E) × Set ℝ → Prop := fun p =>
    M.IsGeodesic p.1 p.2 ∧ t₀ ∈ p.2 ∧ p.1 t₀ = x₀ ∧ deriv p.1 t₀ = v₀
  have agree : ∀ p q, Good p → Good q → EqOn p.1 q.1 (p.2 ∩ q.2) := fun p q hp hq =>
    (hp.1.eqOn hq.1 hp.2.1 hq.2.1 (hp.2.2.1.trans hq.2.2.1.symm)
      (hp.2.2.2.trans hq.2.2.2.symm)).1
  set I : Set ℝ := ⋃₀ {J | ∃ γ', Good (γ', J)}
  have memI : ∀ t, t ∈ I ↔ ∃ p, Good p ∧ t ∈ p.2 := by
    intro t
    simp only [I, mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨J, ⟨γ', hg⟩, ht⟩; exact ⟨(γ', J), hg, ht⟩
    · rintro ⟨p, hp, ht⟩; exact ⟨p.2, ⟨p.1, hp⟩, ht⟩
  let γ : ℝ → E := fun t => if h : ∃ p, Good p ∧ t ∈ p.2 then h.choose.1 t else x₀
  have γ_eq : ∀ p, Good p → EqOn γ p.1 p.2 := by
    intro p hp t ht
    have h : ∃ p, Good p ∧ t ∈ p.2 := ⟨p, hp, ht⟩
    simp only [γ, dif_pos h]
    exact agree _ _ h.choose_spec.1 hp ⟨h.choose_spec.2, ht⟩
  have γ_ev : ∀ p, Good p → ∀ t ∈ p.2, γ =ᶠ[𝓝 t] p.1 := fun p hp t ht =>
    Filter.mem_of_superset (hp.1.isOpen.mem_nhds ht) (γ_eq p hp)
  -- a local geodesic exists
  obtain ⟨ε, hε, γ₀, hγ₀x, hγ₀v, hγ₀⟩ := M.exists_geodesic hx v₀ t₀
  have hgood₀ : Good (γ₀, Ioo (t₀ - ε) (t₀ + ε)) :=
    ⟨hγ₀, ⟨by linarith, by linarith⟩, hγ₀x, hγ₀v⟩
  have ht₀I : t₀ ∈ I := (memI t₀).2 ⟨_, hgood₀, hgood₀.2.1⟩
  have hgeo : M.IsGeodesic γ I := by
    refine ⟨?_, ?_, ⟨t₀, ht₀I⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact isOpen_sUnion fun J ⟨γ', hg⟩ => hg.1.isOpen
    · exact isPreconnected_sUnion t₀ _ (fun J ⟨γ', hg⟩ => hg.2.1)
        (fun J ⟨γ', hg⟩ => hg.1.isPreconnected)
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      rw [γ_eq p hp htp]; exact hp.1.mem_U t htp
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      rw [(γ_ev p hp t htp).deriv_eq]
      exact (hp.1.hasDerivAt t htp).congr_of_eventuallyEq (γ_ev p hp t htp)
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      have hd : deriv γ =ᶠ[𝓝 t] deriv p.1 :=
        Filter.mem_of_superset (hp.1.isOpen.mem_nhds htp) fun s hs => (γ_ev p hp s hs).deriv_eq
      rw [hd.self_of_nhds, γ_eq p hp htp]
      exact (hp.1.hasDerivAt_deriv t htp).congr_of_eventuallyEq hd
  have hγx : γ t₀ = x₀ := by rw [γ_eq _ hgood₀ hgood₀.2.1]; exact hγ₀x
  have hγv : deriv γ t₀ = v₀ := by
    rw [(γ_ev _ hgood₀ t₀ hgood₀.2.1).deriv_eq]; exact hγ₀v
  refine ⟨γ, I, ht₀I, hγx, hγv, ⟨hgeo, fun γ' J hJ hIJ hEq => ?_⟩, fun γ' J hJ ht hx' hv' => ?_⟩
  · have hv'' : deriv γ' t₀ = v₀ := by
      have hev : γ =ᶠ[𝓝 t₀] γ' := Filter.mem_of_superset (hgeo.isOpen.mem_nhds ht₀I) hEq
      rw [← hev.deriv_eq, hγv]
    have hgood : Good (γ', J) := ⟨hJ, hIJ ht₀I, (hEq ht₀I).symm.trans hγx, hv''⟩
    intro t ht
    exact (memI t).2 ⟨_, hgood, ht⟩
  · have hgood : Good (γ', J) := ⟨hJ, ht, hx', hv'⟩
    refine ⟨fun t htJ => (memI t).2 ⟨_, hgood, htJ⟩, fun t htJ => (γ_eq _ hgood htJ).symm⟩

/-- A geodesic whose velocity vanishes somewhere is constant; hence a null geodesic with
nonzero initial tangent has nonzero tangent on its whole interval. -/
theorem IsGeodesic.deriv_ne_zero {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv : deriv γ t₀ ≠ 0) : deriv γ t ≠ 0 := by
  intro h0
  have hc : M.IsGeodesic (fun _ => γ t) univ := by
    refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => h.mem_U t ht,
      fun s _ => ?_, fun s _ => ?_⟩
    · simpa using hasDerivAt_const s (γ t)
    · simpa using hasDerivAt_const s (0 : E)
  have := (h.eqOn hc ht (mem_univ t) rfl (by simpa using h0)).2 ⟨ht₀, mem_univ t₀⟩
  exact hv (by simpa using this)

variable (M)

/-- **Parallel transport existence** along a `C¹`-velocity curve on compact subintervals:
for `[c,d] ⊆ I` and `t₀ ∈ [c,d]`, every vector at `t₀` extends to a field `V` with `covD γ V = 0`
on `[c,d]` (genuine two-sided derivatives). -/
theorem exists_parallel {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (v : E) :
    ∃ V : ℝ → E, V t₀ = v ∧
      ∀ t ∈ Icc c d, HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t := by
  have hcont : ContinuousOn (fun t => -M.Γ (γ t) (deriv γ t)) I := by
    intro t ht
    have h1 : ContinuousAt (fun s => M.Γ (γ s)) t :=
      (M.differentiableAt_Γ (h.mem_U t ht)).continuousAt.comp (h.hasDerivAt t ht).continuousAt
    have h2 : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
    exact (h1.clm_apply h2).neg.continuousWithinAt
  obtain ⟨V, hV0, hV⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hcont hc hd ht₀ v
  exact ⟨V, hV0, fun t ht => by simpa using hV t ht⟩

/-- A parallel field (in the sense of `exists_parallel`) has `covD = 0`. -/
theorem covD_eq_zero_of_parallel {γ V : ℝ → E} {t : ℝ}
    (hV : HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t) : M.covD γ V t = 0 := by
  simp [covD, hV.deriv]

end LorentzMetric

end SingularityLab.Geometry
