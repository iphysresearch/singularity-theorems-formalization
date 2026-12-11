import SingularityLab.Geometry.C2RadialGSeg
import SingularityLab.Geometry.C2PastQuasiLimit

/-!
Actual incoming quasi-limit chains with genuine actual
radial causal geodesic segments and proved per-cell proper-time upper bounds.
All values, marked parameters, local charts and nonconvergence are obtained from
the existing actual pastQuasiLimit of the SAME original family and ultrafilter.
No length-semicontinuity, chain, limit-curve or geodesic provider is an input.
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

/-- Internal incoming-chain data. The construction theorem below proves every
field from the actual family; accumulation of the per-cell bounds is separate. -/
structure C2PastChain (S : LorentzSpacetimeC2 E X) {ι : Type*}
    (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ) (x : X) where
  y : ℕ → X
  t : ℕ → ι → ℝ
  ℓ : ℕ → ℝ
  seg : ∀ j, C2GSeg S (y (j + 1)) (y j) (ℓ j)
  y0 : y 0 = x
  t0 : t 0 = b
  lim : ∀ j, Tendsto (fun n => c n (t j n)) 𝒰 (𝓝 (y j))
  mono : ∀ j, ∀ᶠ n in 𝒰,
    a n ≤ t (j + 1) n ∧ t (j + 1) n ≤ t j n ∧ t j n ≤ b n
  len : ∀ j, ∀ ε > 0, ∀ᶠ n in 𝒰,
    S.properTimeC2 (c n) (t (j + 1) n) (t j n) < ℓ j + ε
  noLim : ¬ ∃ p, Tendsto y atTop (𝓝 p)

variable {S : LorentzSpacetimeC2 E X}

/-- Existing actual incoming quasi-limit alternatives, strengthened by actual
radial geodesic realization and PROVED per-cell actual proper-time bounds. -/
theorem c2_pastQuasiLimit_chain {ι : Type*} (𝒰 : Ultrafilter ι)
    (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ n in 𝒰, S.IsPWFutureCausalC2 (c n) (a n) (b n)) {x : X}
    (hx : Tendsto (fun n => c n (b n)) 𝒰 (𝓝 x)) :
    (∃ z, Tendsto (fun n => c n (a n)) 𝒰 (𝓝 z)) ∨
      Nonempty (C2PastChain S 𝒰 c a b x) := by
  rcases pastQuasiLimit 𝒰 c a b hc hx with
    ⟨z, hz, _⟩ | ⟨y,t,q,L,r,hy0,ht0,hr,hlim,hbd,hrel,hcaus,hno⟩
  · exact Or.inl ⟨z, hz⟩
  right
  have hinner : ∀ j,
      y (j + 1) ∈ chartBallSet (L j).e ((L j).e (q j)) (L j).ri ∧
      y j ∈ chartBallSet (L j).e ((L j).e (q j)) (L j).ri := by
    intro j
    exact ⟨C2ChartBall.CB_sub_inner (L j).hcmp (hr j).2
      (C2ChartBall.SB_sub_CB _ _ _ (hrel j).2.1),
      C2ChartBall.CB_sub_inner (L j).hcmp (hr j).2 (hrel j).1⟩
  have houter : ∀ j,
      y (j + 1) ∈ (L j).outerSet ∧ y j ∈ (L j).outerSet := by
    intro j
    exact ⟨C2ChartBall.CB_sub_outer (L j).hcmp (hr j).2
      (C2ChartBall.SB_sub_CB _ _ _ (hrel j).2.1),
      C2ChartBall.CB_sub_outer (L j).hcmp (hr j).2 (hrel j).1⟩
  refine ⟨⟨y, t, fun j => (L j).logLength (y (j + 1)) (y j),
    fun j => (L j).radialGSeg_of_causIn (hinner j).1 (hinner j).2
      (hrel j).2.2.1 (hrel j).2.2.2.symm,
    hy0, ht0, hlim, fun j => (hbd j).mono (fun n hn =>
      ⟨hn.1, hn.2.1.le, hn.2.2.1⟩), fun j ε hε => ?_, hno⟩⟩
  have hcont := ((L j).continuousOn_logLength
    (y (j + 1), y j) (houter j)).tendsto
  have hpair : Tendsto (fun n => (c n (t (j + 1) n), c n (t j n))) 𝒰
      (𝓝[(L j).outerSet ×ˢ (L j).outerSet] (y (j + 1), y j)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(hlim (j + 1)).prodMk_nhds (hlim j), ?_⟩
    filter_upwards [hbd j] with n hn
    exact ⟨C2ChartBall.CB_sub_outer (L j).hcmp (hr j).2
      (hn.2.2.2 _ ⟨le_rfl, hn.2.1.le⟩),
      C2ChartBall.CB_sub_outer (L j).hcmp (hr j).2
        (hn.2.2.2 _ ⟨hn.2.1.le, le_rfl⟩)⟩
  have hrho := (hcont.comp hpair).eventually
    (gt_mem_nhds (lt_add_of_pos_right ((L j).logLength (y (j + 1)) (y j)) hε))
  filter_upwards [hbd j, hc, hrho] with n hn hcn hrhon
  have hpiece := hcn.restrict hn.1 hn.2.1 hn.2.2.1
  have htrace : ∀ s ∈ Icc (t (j + 1) n) (t j n), c n s ∈ (L j).outerSet :=
    fun s hs => C2ChartBall.CB_sub_outer (L j).hcmp (hr j).2 (hn.2.2.2 s hs)
  exact lt_of_le_of_lt ((L j).properTimeC2_le_logLength hpiece htrace) hrhon

end LorentzSpacetimeC2
end SingularityLab.Geometry
