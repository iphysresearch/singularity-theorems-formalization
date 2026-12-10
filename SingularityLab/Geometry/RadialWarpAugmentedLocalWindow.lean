import SingularityLab.Geometry.RadialWarpAugmentedField
import SingularityLab.Analysis.C1Flow
import SingularityLab.Analysis.FlowSmooth

/-! Actual smooth augmented-field uniqueness, genuine joint local C1 flow, and common finite-window existence with precisely the fixed-time data smoothness supplied by the actual flow theorem. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
open Set Filter Topology

/-- Local Lipschitz uniqueness from the ACTUAL smooth field, no Lipschitz provider. -/
theorem solution_eventuallyEq {A B : ℝ → State} {I J : Set ℝ}
    (hIo : IsOpen I) (hJo : IsOpen J)
    (hAmem : ∀ s ∈ I, A s ∈ stateDomain)
    (hA : ∀ s ∈ I, HasDerivAt A (field (A s)) s)
    (hB : ∀ s ∈ J, HasDerivAt B (field (B s)) s)
    {s₀ : ℝ} (hsI : s₀ ∈ I) (hsJ : s₀ ∈ J) (hAB : A s₀ = B s₀) :
    A =ᶠ[𝓝 s₀] B := by
  have hF : ContDiffAt ℝ 1 field (A s₀) :=
    (field_contDiffAt (hAmem s₀ hsI)).of_le (by simp)
  obtain ⟨K, N, hN, hLip⟩ := hF.exists_lipschitzOnWith
  have hNB : N ∈ 𝓝 (B s₀) := by rw [← hAB]; exact hN
  apply ODE_solution_unique_of_eventually (v := fun _ => field) (s := fun _ => N) (K := K)
    (Eventually.of_forall fun _ => hLip)
  · filter_upwards [hIo.mem_nhds hsI, (hA s₀ hsI).continuousAt.preimage_mem_nhds hN] with s hs hsN
    exact ⟨hA s hs, hsN⟩
  · filter_upwards [hJo.mem_nhds hsJ, (hB s₀ hsJ).continuousAt.preimage_mem_nhds hNB] with s hs hsN
    exact ⟨hB s hs, hsN⟩
  · exact hAB

/-- Whole common proper interval uniqueness for ACTUAL F trajectories. -/
theorem solution_eqOn {A B : ℝ → State} {I J : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hAmem : ∀ s ∈ I, A s ∈ stateDomain)
    (hA : ∀ s ∈ I, HasDerivAt A (field (A s)) s)
    (hB : ∀ s ∈ J, HasDerivAt B (field (B s)) s)
    {s₀ : ℝ} (hsI : s₀ ∈ I) (hsJ : s₀ ∈ J) (hAB : A s₀ = B s₀) : EqOn A B (I ∩ J) := by
  let K := I ∩ J
  have hKo : IsOpen K := hIo.inter hJo
  have hKc : IsPreconnected K := isPreconnected_iff_ordConnected.mpr
    ((isPreconnected_iff_ordConnected.mp hIc).inter (isPreconnected_iff_ordConnected.mp hJc))
  let U : Set ℝ := {t | A =ᶠ[𝓝 t] B}
  let V : Set ℝ := K ∩ (fun t => A t-B t) ⁻¹' {0}ᶜ
  have hcont : ContinuousOn (fun t => A t-B t) K := fun t ht =>
    ((hA t ht.1).continuousAt.sub (hB t ht.2).continuousAt).continuousWithinAt
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hV : IsOpen V := hcont.isOpen_inter_preimage hKo isOpen_compl_singleton
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro t htu htv
    exact htv.2 (by simp [htu.self_of_nhds])
  have hcover : K ⊆ U ∪ V := by
    intro t ht
    by_cases he : A t = B t
    · exact Or.inl (solution_eventuallyEq hIo hJo hAmem hA hB ht.1 ht.2 he)
    · exact Or.inr ⟨ht, by simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff,
        sub_eq_zero] using he⟩
  have hnonempty : (K ∩ U).Nonempty :=
    ⟨s₀, ⟨hsI, hsJ⟩, solution_eventuallyEq hIo hJo hAmem hA hB hsI hsJ hAB⟩
  exact fun t ht => (hKc.subset_left_of_subset_union hU hV hdisj hcover hnonempty ht).self_of_nhds

/-- This identifies actual F solutions with actual geodesic + parallel-IVP fields.
The supplied field equations are compatibility inputs to this LOCAL lemma, obtained from
actual global parallel transport; they are not fields of N or a final spacetime witness. -/
theorem solution_eq_actual_pack {A : ℝ → State} {γ e0 e1 : ℝ → Minkowski.E4} {I J : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hAmem : ∀ s ∈ I, A s ∈ stateDomain)
    (hA : ∀ s ∈ I, HasDerivAt A (field (A s)) s)
    (hG : metric.IsGeodesic γ J)
    (he0 : ∀ s ∈ J, HasDerivAt e0 (-metric.Γ (γ s) (deriv γ s) (e0 s)) s)
    (he1 : ∀ s ∈ J, HasDerivAt e1 (-metric.Γ (γ s) (deriv γ s) (e1 s)) s)
    {s₀ : ℝ} (hsI : s₀ ∈ I) (hsJ : s₀ ∈ J) (h0 : A s₀ = pack γ e0 e1 s₀) :
    EqOn A (pack γ e0 e1) (I ∩ J) :=
  solution_eqOn hIo hIc hG.isOpen hG.isPreconnected hAmem hA
    (fun _ hs => pack_hasDerivAt hG he0 he1 hs) hsI hsJ h0

/-- A GENUINE jointly C¹ local flow and its uniqueness on a common open box.
Everything is OUTPUT of the existing C¹ ODE theorem applied to the ACTUAL field. -/
theorem exists_local_joint_flow {q₀ : State} (hq₀ : q₀ ∈ stateDomain) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ V : Set State, IsOpen V ∧ q₀ ∈ V ∧ V ⊆ stateDomain ∧
      ∃ Φ : ℝ × State → State,
        (∀ z ∈ V, Φ (t₀, z) = z) ∧
        (∀ z ∈ V, ∀ t ∈ Ioo (t₀-ε) (t₀+ε),
          Φ (t,z) ∈ stateDomain ∧ HasDerivAt (fun r => Φ (r,z)) (field (Φ (t,z))) t) ∧
        ContDiffOn ℝ 1 Φ (Ioo (t₀-ε) (t₀+ε) ×ˢ V) ∧
        (∀ z ∈ V, ∀ σ : ℝ → State, ∀ J : Set ℝ, IsOpen J → IsPreconnected J → t₀ ∈ J →
          σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (field (σ t)) t) →
          EqOn σ (fun t => Φ (t,z)) (J ∩ Ioo (t₀-ε) (t₀+ε))) := by
  obtain ⟨ε, hε, V, hVo, hqV, hVW, Φ, hi, hd, hc, hu, -⟩ :=
    Analysis.exists_c1_flow isOpen_stateDomain field_c1 hq₀ t₀
  exact ⟨ε, hε, V, hVo, hqV, hVW, Φ, hi, hd, hc, hu⟩

/-- Common WHOLE finite-window existence with exactly the PUBLIC smooth-dependence output.
There is NO joint(t,data) continuity conclusion in this declaration. -/
theorem exists_common_window_family {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {A₀ : ℝ → State} (hA₀ : ∀ t ∈ Icc a b, HasDerivAt A₀ (field (A₀ t)) t)
    (hmem₀ : ∀ t ∈ Icc a b, A₀ t ∈ stateDomain) :
    ∃ V : Set State, IsOpen V ∧ A₀ 0 ∈ V ∧ V ⊆ stateDomain ∧
      ∃ σ : State → ℝ → State,
        (∀ q ∈ V, σ q 0 = q ∧ (∀ t ∈ Icc a b, σ q t ∈ stateDomain) ∧
          ∀ t ∈ Ioo a b, HasDerivAt (σ q) (field (σ q t)) t) ∧
        (∀ t ∈ Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun q => σ q t) (A₀ 0)) ∧
        (∀ t ∈ Icc a b, σ (A₀ 0) t = A₀ t) := by
  have hW : IsOpen ((univ : Set ℝ) ×ˢ stateDomain) := isOpen_univ.prod isOpen_stateDomain
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × State => field q.2)
      ((univ : Set ℝ) ×ˢ stateDomain) :=
    field_contDiffOn.comp contDiffOn_snd (fun q hq => hq.2)
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  obtain ⟨U, sol, hUo, hbase, hsol, hsm, href⟩ := Analysis.exists_smooth_solution
    hW hf (by linarith : a ≤ b) h0 (p₀ := (0 : ℝ)) hA₀
    (fun t ht => ⟨mem_univ _, hmem₀ t ht⟩)
  let V : Set State := (fun q : State => ((0 : ℝ), q)) ⁻¹' U
  let σ : State → ℝ → State := fun q => sol (0,q)
  have hVo : IsOpen V := hUo.preimage (continuous_const.prodMk continuous_id)
  have hVdom : V ⊆ stateDomain := by
    intro q hq
    have hh := (hsol (0,q) hq).2.1 0 h0
    rw [(hsol (0,q) hq).1] at hh
    exact hh.2
  refine ⟨V, hVo, hbase, hVdom, σ, fun q hq => ?_, fun t ht => ?_, href⟩
  · exact ⟨(hsol (0,q) hq).1, fun t ht => ((hsol (0,q) hq).2.1 t ht).2,
      (hsol (0,q) hq).2.2⟩
  · exact (hsm t ht).comp (A₀ 0) (contDiffAt_const.prodMk contDiffAt_id)

end SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
