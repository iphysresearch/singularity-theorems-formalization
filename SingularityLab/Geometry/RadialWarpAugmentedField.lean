import SingularityLab.Geometry.RadialWarpControlledNullWindow
import SingularityLab.Geometry.C2PhaseFlow
import SingularityLab.Geometry.GeodesicFlow

/-! Actual augmented parent geodesic equation and two actual parallel fields, on the original proper domains. No unit normalization is imposed on timelike data. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
open Set Filter Topology
open Minkowski (E4)

abbrev State := (E4 × E4) × (E4 × E4)

def stateDomain : Set State := (metric.U ×ˢ (univ : Set E4)) ×ˢ (univ : Set (E4 × E4))

/-- ACTUAL parent Christoffel equation, not a declared geodesic/parallel provider. -/
noncomputable def field (q : State) : State :=
  ((q.1.2, -metric.Γ q.1.1 q.1.2 q.1.2),
    (-metric.Γ q.1.1 q.1.2 q.2.1, -metric.Γ q.1.1 q.1.2 q.2.2))

theorem isOpen_stateDomain : IsOpen stateDomain :=
  (metric.isOpen_U.prod isOpen_univ).prod isOpen_univ

theorem field_contDiffAt {q : State} (hq : q ∈ stateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) field q := by
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : State => q.1.1) q :=
    contDiffAt_fst.comp q contDiffAt_fst
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : State => q.1.2) q :=
    contDiffAt_snd.comp q contDiffAt_fst
  have he0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : State => q.2.1) q :=
    contDiffAt_fst.comp q contDiffAt_snd
  have he1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : State => q.2.2) q :=
    contDiffAt_snd.comp q contDiffAt_snd
  have hΓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : State => metric.Γ q.1.1) q :=
    by
      have hΓ0 : ContDiffAt ℝ (⊤ : ℕ∞) metric.Γ q.1.1 := metric.contDiffAt_Γ hq.1.1
      convert! hΓ0.comp q hz using 1 <;> rfl
  exact (hv.prodMk ((hΓ.clm_apply hv).clm_apply hv).neg).prodMk
    (((hΓ.clm_apply hv).clm_apply he0).neg.prodMk
      ((hΓ.clm_apply hv).clm_apply he1).neg)

theorem field_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) field stateDomain :=
  fun _ hq => (field_contDiffAt hq).contDiffWithinAt

theorem field_c1 : ContDiffOn ℝ 1 field stateDomain := field_contDiffOn.of_le (by simp)

/-- The four ACTUAL vector equations follow by actual continuous linear projections. -/
theorem component_equations {A : ℝ → State} {s : ℝ}
    (hA : HasDerivAt A (field (A s)) s) :
    HasDerivAt (fun r => (A r).1.1) (A s).1.2 s ∧
    HasDerivAt (fun r => (A r).1.2) (-metric.Γ (A s).1.1 (A s).1.2 (A s).1.2) s ∧
    HasDerivAt (fun r => (A r).2.1) (-metric.Γ (A s).1.1 (A s).1.2 (A s).2.1) s ∧
    HasDerivAt (fun r => (A r).2.2) (-metric.Γ (A s).1.1 (A s).1.2 (A s).2.2) s :=
  ⟨hasDerivAt_prod_fst (hasDerivAt_prod_fst hA),
    hasDerivAt_prod_snd (hasDerivAt_prod_fst hA),
    hasDerivAt_prod_fst (hasDerivAt_prod_snd hA),
    hasDerivAt_prod_snd (hasDerivAt_prod_snd hA)⟩

/-- Original proper open interval retained; derivative equality is differentiated only
through its WHOLE actual neighborhood germ. -/
theorem project_geodesic {A : ℝ → State} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hmem : ∀ s ∈ J, A s ∈ stateDomain)
    (hA : ∀ s ∈ J, HasDerivAt A (field (A s)) s) :
    metric.IsGeodesic (fun s => (A s).1.1) J ∧
      ∀ s ∈ J, deriv (fun r => (A r).1.1) s = (A s).1.2 := by
  have hd : ∀ s ∈ J, deriv (fun r => (A r).1.1) s = (A s).1.2 :=
    fun s hs => (component_equations (hA s hs)).1.deriv
  refine ⟨⟨hJo, hJc, hJn, fun s hs => (hmem s hs).1.1,
    fun s hs => ?_, fun s hs => ?_⟩, hd⟩
  · rw [hd s hs]
    exact (component_equations (hA s hs)).1
  · have hev : deriv (fun r => (A r).1.1) =ᶠ[𝓝 s] fun r => (A r).1.2 :=
      Filter.mem_of_superset (hJo.mem_nhds hs) fun r hr => hd r hr
    rw [hd s hs]
    exact (component_equations (hA s hs)).2.1.congr_of_eventuallyEq hev

theorem project_parallel {A : ℝ → State} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hmem : ∀ s ∈ J, A s ∈ stateDomain)
    (hA : ∀ s ∈ J, HasDerivAt A (field (A s)) s) :
    (∀ s ∈ J, HasDerivAt (fun r => (A r).2.1)
      (-metric.Γ (A s).1.1 (deriv (fun r => (A r).1.1) s) (A s).2.1) s) ∧
    (∀ s ∈ J, HasDerivAt (fun r => (A r).2.2)
      (-metric.Γ (A s).1.1 (deriv (fun r => (A r).1.1) s) (A s).2.2) s) := by
  have hd := (project_geodesic hJo hJc hJn hmem hA).2
  exact ⟨fun s hs => by rw [hd s hs]; exact (component_equations (hA s hs)).2.2.1,
    fun s hs => by rw [hd s hs]; exact (component_equations (hA s hs)).2.2.2⟩

theorem project_covD_zero {A : ℝ → State} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hmem : ∀ s ∈ J, A s ∈ stateDomain)
    (hA : ∀ s ∈ J, HasDerivAt A (field (A s)) s) :
    ∀ s ∈ J, metric.covD (fun r => (A r).1.1) (fun r => (A r).2.1) s = 0 ∧
      metric.covD (fun r => (A r).1.1) (fun r => (A r).2.2) s = 0 := by
  obtain ⟨he0, he1⟩ := project_parallel hJo hJc hJn hmem hA
  exact fun s hs => ⟨LorentzMetric.covD_eq_zero_of_parallel metric (he0 s hs),
    LorentzMetric.covD_eq_zero_of_parallel metric (he1 s hs)⟩

noncomputable def pack (γ e0 e1 : ℝ → E4) (s : ℝ) : State := ((γ s, deriv γ s), (e0 s, e1 s))

theorem pack_mem_domain {γ e0 e1 : ℝ → E4} {J : Set ℝ}
    (hG : metric.IsGeodesic γ J) {s : ℝ} (hs : s ∈ J) : pack γ e0 e1 s ∈ stateDomain :=
  ⟨⟨hG.mem_U s hs, mem_univ _⟩, mem_univ _⟩

/-- Actual geodesic and actual two parallel-field equations BUILD an actual F solution. -/
theorem pack_hasDerivAt {γ e0 e1 : ℝ → E4} {J : Set ℝ}
    (hG : metric.IsGeodesic γ J)
    (he0 : ∀ s ∈ J, HasDerivAt e0 (-metric.Γ (γ s) (deriv γ s) (e0 s)) s)
    (he1 : ∀ s ∈ J, HasDerivAt e1 (-metric.Γ (γ s) (deriv γ s) (e1 s)) s)
    {s : ℝ} (hs : s ∈ J) : HasDerivAt (pack γ e0 e1) (field (pack γ e0 e1 s)) s :=
  ((hG.hasDerivAt s hs).prodMk (hG.hasDerivAt_deriv s hs)).prodMk
    ((he0 s hs).prodMk (he1 s hs))

/-- Actual coordinate maximal affine geodesic/domain produced by the EXISTING IVP.
No domain equality or completeness is assumed. -/
theorem project_in_actual_maxG {A : ℝ → State} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (h0 : (0 : ℝ) ∈ J)
    (hmem : ∀ s ∈ J, A s ∈ stateDomain)
    (hA : ∀ s ∈ J, HasDerivAt A (field (A s)) s) :
    J ⊆ (metric.maxG ((A 0).1.1, (A 0).1.2)).2 ∧
      EqOn (fun s => (A s).1.1) (metric.maxG ((A 0).1.1, (A 0).1.2)).1 J := by
  obtain ⟨hG, hd⟩ := project_geodesic hJo hJc ⟨0, h0⟩ hmem hA
  exact (metric.maxG_spec (hmem 0 h0).1.1).2.2.2.2
    (fun s => (A s).1.1) J hG h0 rfl (hd 0 h0)

end SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
