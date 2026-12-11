import SingularityLab.Geometry.C2CompactNullDevelopment

/-!
Finite-Icc-cover affine development. The scalar pasting proof is
copied verbatim from the checked private helper under a public name. The backward development
proof is copied verbatim except its weaker Icc-cover input and its single cover invocation.
The old public API remains available unchanged through the imported module. If moved into the
original file instead, retain it with the wrapper shown in the trailing comment.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {A : Set X} {c : ℝ → X}

theorem c2_boundary_scalar_paste {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hb0 : b ≤ 0)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g (Icc m b))
    (hmf : StrictMonoOn f (Icc a m)) (hmg : StrictMonoOn g (Icc m b))
    (hfg : f =ᶠ[𝓝[Iic (0 : ℝ)] m] g) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc a b) ∧ StrictMonoOn h (Icc a b) ∧
      EqOn h f (Icc a m) ∧ EqOn h g (Icc m b) ∧
      h =ᶠ[𝓝[Iic (0 : ℝ)] a] f ∧ h =ᶠ[𝓝[Iic (0 : ℝ)] b] g := by
  let h : ℝ → ℝ := fun s => if s ≤ m then f s else g s
  have hfm : f m = g m := hfg.eq_of_nhdsWithin (hmb.trans hb0)
  have hleft : EqOn h f (Icc a m) := fun s hs => if_pos hs.2
  have hright : EqOn h g (Icc m b) := by
    intro s hs
    by_cases hsm : s ≤ m
    · have hsm' : s = m := le_antisymm hsm hs.1
      subst s
      exact (if_pos le_rfl).trans hfm
    · exact if_neg hsm
  have hcontL := hf.congr hleft
  have hcontR := hg.congr hright
  have hmonoL : StrictMonoOn h (Icc a m) := by
    intro s hs t ht hst
    rw [hleft hs, hleft ht]
    exact hmf hs ht hst
  have hmonoR : StrictMonoOn h (Icc m b) := by
    intro s hs t ht hst
    rw [hright hs, hright ht]
    exact hmg hs ht hst
  refine ⟨h, ?_, ?_, hleft, hright, ?_, ?_⟩
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hmonoL.union hmonoR (isGreatest_Icc ham) (isLeast_Icc hmb)
  · rcases ham.lt_or_eq with ham' | rfl
    · filter_upwards [(eventually_lt_nhds ham').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_pos hs.le
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · rfl
      · exact hs.symm
  · rcases hmb.lt_or_eq with hmb' | rfl
    · filter_upwards [(eventually_gt_nhds hmb').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_neg (not_le.mpr hs)
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · exact hs
      · rfl


theorem c2_boundary_compact_development_on
    {a b : ℝ} (hcover : ∀ t ∈ Icc a b, ∃ q : C2BoundaryArcChart S A c, t ∈ q.window)
    (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (hbq : b ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
      a ∈ qL.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧ f =ᶠ[𝓝[Iic (0 : ℝ)] b] R.scalar := by
  classical
  let U (q : C2BoundaryArcChart S A c) : Set (Icc a b) := Subtype.val ⁻¹' q.window
  have hUopen : ∀ q, IsOpen (U q) := fun q => q.window_open.preimage continuous_subtype_val
  have hUcover : univ ⊆ ⋃ q, U q := by
    intro s hs
    obtain ⟨q, hq⟩ := hcover s s.property
    exact mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hUopen hUcover
  have hstart : (t 0 : ℝ) = a := ht0
  have hfinish : (t N : ℝ) = b := hN N le_rfl
  have hstep : ∀ n (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀),
      (t n : ℝ) ∈ q.window →
      ∃ (f : ℝ → ℝ) (qL : C2BoundaryArcChart S A c) (RL : qL.Realization p₀ v₀),
        a ∈ qL.window ∧ ContinuousOn f (Icc a (t n : ℝ)) ∧
        StrictMonoOn f (Icc a (t n : ℝ)) ∧
        (∀ s ∈ Icc a (t n : ℝ), f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
        f =ᶠ[𝓝[Iic (0 : ℝ)] a] RL.scalar ∧
        f =ᶠ[𝓝[Iic (0 : ℝ)] (t n : ℝ)] R.scalar := by
    intro n
    induction n with
    | zero =>
      intro q R hq
      rw [hstart] at hq ⊢
      refine ⟨R.scalar, q, R, hq, ?_, ?_, ?_, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
      · simpa only [Icc_self] using (continuousOn_singleton R.scalar a)
      · intro s hs r hr hsr
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        have hr' : r = a := by simpa only [Icc_self, mem_singleton_iff] using hr
        exact False.elim (by linarith)
      · intro s hs
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        subst s
        exact R.trace (q.mem_interval hq (hab.trans hb0))
    | succ n ih =>
      intro q R hq
      obtain ⟨qC, hC⟩ := hcell n
      have htn : (t n : ℝ) ≤ t (n + 1) := htmono (Nat.le_succ n)
      have hCleft : (t n : ℝ) ∈ qC.window := hC ⟨le_rfl, htmono (Nat.le_succ n)⟩
      have hCright : (t (n + 1) : ℝ) ∈ qC.window := hC ⟨htmono (Nat.le_succ n), le_rfl⟩
      obtain ⟨RC, hRC⟩ := C2BoundaryArcChart.transport R ((t (n + 1)).property.2.trans hb0) hq hCright
      obtain ⟨fL, qL, RL, haL, hfL, hmL, htraceL, hgermL, hgermM⟩ := ih qC RC hCleft
      have hsubC : Icc (t n : ℝ) (t (n + 1) : ℝ) ⊆ Icc qC.u qC.v := by
        intro s hs
        have hsab : s ∈ Icc a b :=
          ⟨(t n).property.1.trans hs.1, hs.2.trans (t (n + 1)).property.2⟩
        exact qC.mem_interval (hC (show (⟨s, hsab⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hs))
          (hsab.2.trans hb0)
      obtain ⟨f, hf, hm, heqL, heqC, hga, hgb⟩ := c2_boundary_scalar_paste (t n).property.1 htn
        ((t (n + 1)).property.2.trans hb0) hfL (RC.continuous.mono hsubC)
        hmL (RC.strictMono.mono hsubC) hgermM
      refine ⟨f, qL, RL, haL, hf, hm, ?_, hga.trans hgermL, hgb.trans hRC.symm⟩
      intro s hs
      by_cases hsm : s ≤ (t n : ℝ)
      · rw [heqL ⟨hs.1, hsm⟩]
        exact htraceL s ⟨hs.1, hsm⟩
      · rw [heqC ⟨(not_le.mp hsm).le, hs.2⟩]
        exact RC.trace (hsubC ⟨(not_le.mp hsm).le, hs.2⟩)
  simpa only [hfinish] using hstep N q R (by simpa only [hfinish] using hbq)


/-- The forward finite version keeps an ACTUALLY REALIZED initial arc fixed. Positive affine
realizations of all later arcs are constructed by the already checked overlap transport. -/
theorem c2_boundary_compact_development_forward_on
    {a b : ℝ} (hcover : ∀ t ∈ Icc a b,
      ∃ q : C2BoundaryArcChart S A c, t ∈ q.window)
    (hab : a ≤ b) (hb0 : b ≤ 0) {p₀ : X} {v₀ : E}
    (q : C2BoundaryArcChart S A c) (R : q.Realization p₀ v₀) (haq : a ∈ q.window) :
    ∃ (f : ℝ → ℝ) (qR : C2BoundaryArcChart S A c) (RR : qR.Realization p₀ v₀),
      b ∈ qR.window ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
      (∀ s ∈ Icc a b, f s ∈ S.maxDom p₀ v₀ 0 ∧
        c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] R.scalar ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] b] RR.scalar := by
  classical
  let U (q : C2BoundaryArcChart S A c) : Set (Icc a b) := Subtype.val ⁻¹' q.window
  have hUopen : ∀ q, IsOpen (U q) := fun q => q.window_open.preimage continuous_subtype_val
  have hUcover : univ ⊆ ⋃ q, U q := by
    intro s hs
    obtain ⟨q, hq⟩ := hcover s s.property
    exact mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hUopen hUcover
  have hstart : (t 0 : ℝ) = a := ht0
  have hfinish : (t N : ℝ) = b := hN N le_rfl
  have hstep : ∀ n, ∃ (f : ℝ → ℝ) (qR : C2BoundaryArcChart S A c)
      (RR : qR.Realization p₀ v₀),
      (t n : ℝ) ∈ qR.window ∧ ContinuousOn f (Icc a (t n : ℝ)) ∧
      StrictMonoOn f (Icc a (t n : ℝ)) ∧
      (∀ s ∈ Icc a (t n : ℝ), f s ∈ S.maxDom p₀ v₀ 0 ∧
        c s = S.maxGeo p₀ v₀ 0 (f s)) ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] a] R.scalar ∧
      f =ᶠ[𝓝[Iic (0 : ℝ)] (t n : ℝ)] RR.scalar := by
    intro n
    induction n with
    | zero =>
      rw [hstart]
      refine ⟨R.scalar, q, R, haq, ?_, ?_, ?_,
        Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
      · simpa only [Icc_self] using continuousOn_singleton R.scalar a
      · intro s hs r hr hsr
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        have hr' : r = a := by simpa only [Icc_self, mem_singleton_iff] using hr
        exact False.elim (by linarith)
      · intro s hs
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        subst s
        exact R.trace (q.mem_interval haq (hab.trans hb0))
    | succ n ih =>
      obtain ⟨fL, qL, RL, hqL, hfL, hmL, htraceL, hgermA, hgermM⟩ := ih
      obtain ⟨qC, hC⟩ := hcell n
      have htn : (t n : ℝ) ≤ t (n + 1) := htmono (Nat.le_succ n)
      have hCleft : (t n : ℝ) ∈ qC.window := hC ⟨le_rfl, htn⟩
      have hCright : (t (n + 1) : ℝ) ∈ qC.window := hC ⟨htn, le_rfl⟩
      obtain ⟨RC, hRC⟩ := C2BoundaryArcChart.transport RL
        ((t n).property.2.trans hb0) hqL hCleft
      have hsubC : Icc (t n : ℝ) (t (n + 1) : ℝ) ⊆ Icc qC.u qC.v := by
        intro s hs
        have hsab : s ∈ Icc a b :=
          ⟨(t n).property.1.trans hs.1, hs.2.trans (t (n + 1)).property.2⟩
        exact qC.mem_interval
          (hC (show (⟨s, hsab⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hs))
          (hsab.2.trans hb0)
      obtain ⟨f, hf, hm, heqL, heqC, hga, hgb⟩ := c2_boundary_scalar_paste
        (t n).property.1 htn ((t (n + 1)).property.2.trans hb0)
        hfL (RC.continuous.mono hsubC) hmL (RC.strictMono.mono hsubC)
        (hgermM.trans hRC)
      refine ⟨f, qC, RC, hCright, hf, hm, ?_, hga.trans hgermA, hgb⟩
      intro s hs
      by_cases hsm : s ≤ (t n : ℝ)
      · rw [heqL ⟨hs.1, hsm⟩]
        exact htraceL s ⟨hs.1, hsm⟩
      · rw [heqC ⟨(not_le.mp hsm).le, hs.2⟩]
        exact RC.trace (hsubC ⟨(not_le.mp hsm).le, hs.2⟩)
  simpa only [hfinish] using hstep N

/- Original theorem's body can become this wrapper if the new theorem is inserted there:
  c2_boundary_compact_development_on
    (fun t ht => hcover t (ht.2.trans hb0)) hab hb0 q R hbq
-/

end LorentzSpacetimeC2
end SingularityLab.Geometry
