import SingularityLab.Geometry.C2ThreeBlockRaw
import SingularityLab.Geometry.C2CellBaseGeometry
import SingularityLab.Geometry.C2RawJunctionContinuity
import SingularityLab.Geometry.C2ChartRepresentativeExtension

/-!
Consumers of the constructed actual finite canonical arrays:
same-global-profile endpoint equality, actual same-partner trD, genuine uncorrected raw
continuity, and central future pairing from ONE actual initial normal. No TLPiece/Chron
provider or all-normal future assumption is introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

namespace SingularityLab.Geometry

open Set Filter Topology
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The two matching hypotheses are precisely proved EqOn conclusions of the actual finite
construction. Both adjacent values refer to ONE ν and ONE physical n along ONE γ. -/
theorem c2_finite_canonical_junction_values {N : ℕ} {γ : ℝ → X} {n : ℝ → E}
    {ν : ℝ → ℝ} {Le : ℕ → ℝ → E} {νe : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X E}
    (hstep : ∀ i < N, T i < T (i + 1)) (he : ∀ i < N, e i ∈ atlas E X)
    (hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source)
    (hLe : ∀ i < N, EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))))
    (hνe : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1)))) :
    ∀ i : ℕ, 0 < i → i < N →
      νe (i - 1) (T i) = νe i (T i) ∧
      Le i (T i) = trD (e (i - 1)) (e i) (γ (T i)) (Le (i - 1) (T i)) := by
  intro i hi0 hiN
  have hp : i - 1 < N := by omega
  have hpi : i - 1 + 1 = i := by omega
  have ha : T i ∈ Icc (T i) (T (i + 1)) := ⟨le_rfl, (hstep i hiN).le⟩
  have hb : T i ∈ Icc (T (i - 1)) (T (i - 1 + 1)) := by
    rw [hpi]
    exact ⟨by simpa only [hpi] using (hstep (i - 1) hp).le, le_rfl⟩
  refine ⟨((hνe (i - 1) hp) hb).trans ((hνe i hiN) ha).symm, ?_⟩
  exact c2_chart_extensions_transition (he (i - 1) hp) (he i hiN)
    (hsrc (i - 1) hp (T i) hb) (hsrc i hiN (T i) ha)
    ((hLe (i - 1) hp) hb) ((hLe i hiN) ha)

/-- Uncorrected raw endpoint continuity is NOT an additional provider. It follows from
actual head_cont/rad_cont (which themselves use the genuine actual variation boxes). -/
theorem c2_actual_three_block_raw_continuous_base (S : LorentzSpacetimeC2 E X)
    {d N₁ N₂ : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀) (V₁ V₂ : ℝ → E) (τ : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ell u₀)
    (hsrc₀ : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (T : ℕ → ℝ) (hT0 : T 0 = 0) (hTτ : T 1 = τ)
    (hI : ∀ i < N₁ + 1 + N₂, Icc (T i) (T (i + 1)) ⊆ normalDom S σ ell u₀) :
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S (normalGeo S σ ell u₀) V₁) (radialFam S (normalGeo S σ ell u₀) V₂) N₁
    ∀ i < N₁ + 1 + N₂, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun p : ℝ × ℝ => R i p.1 p.2) (0, t) := by
  dsimp only
  obtain ⟨-, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  obtain ⟨η, hη, hH⟩ := head_cont S σ ell u₀ w hσ V₁ τ hV₁ hτ hτD hsrc₀
  intro i hi t ht
  by_cases hi0 : i = 0
  · subst i
    have ht' : t ∈ Icc 0 τ := by simpa only [hT0, hTτ] using ht
    simpa [c2ThreeBlockRaw] using
      (hH t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩).1
  · by_cases hi₁ : i ≤ N₁
    · simpa only [c2ThreeBlockRaw, if_neg hi0, if_pos hi₁, radialFam] using
        (rad_cont S hmax.1 hV₁ (hI i hi ht)).1
    · simpa only [c2ThreeBlockRaw, if_neg hi0, if_neg hi₁, radialFam] using
        (rad_cont S hmax.1 hV₂ (hI i hi ht)).1

/-- All actual canonical central phases are future from ONE normal ray's initial future
value. The base germs are proved by the finite canonical construction; no completeness,
global Cauchy condition or future condition for every possible normal is used. -/
theorem c2_finite_canonical_centers_future (S : LorentzSpacetimeC2 E X)
    {d N : ℕ} {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (hσ : IsNullNormalSurfaceAt S σ ell u₀) (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    {T : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X E} {R : ℕ → ℝ → ℝ → X}
    {Le : ℕ → ℝ → E} {νe : ℕ → ℝ → ℝ}
    (hstep : ∀ i < N, T i < T (i + 1)) (he : ∀ i < N, e i ∈ atlas E X)
    (hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ normalDom S σ ell u₀)
    (hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), normalGeo S σ ell u₀ t ∈ (e i).source)
    (hbase : ∀ i < N, (R i) 0 =ᶠ[𝓝 (T i)] normalGeo S σ ell u₀) :
    ∀ (i : ℕ) (hi : i < N),
      (S.metric (e i) (he i hi)).g ((e i) (chartCorr (e i) (R i) (νe i) (Le i) 0 (T i)))
        (S.timeField (e i) (he i hi) ((e i) (chartCorr (e i) (R i) (νe i) (Le i) 0 (T i))))
        (c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (0, T i)) < 0 := by
  obtain ⟨h0D, hp0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hprop := hmax.1.future_causal_of_initial h0D
    (by rw [hv0]; exact hσ.2.2.2.2.2)
    (normalGeo_null S hσ h0D).le (by rw [hp0, hv0]; exact hfut)
  intro i hi
  have ht : T i ∈ Icc (T i) (T (i + 1)) := ⟨le_rfl, (hstep i hi).le⟩
  have hti := hI i hi ht
  have hphase := c2_chartCorr_central_future_pair S (F := R i) (ν := νe i) (L := Le i)
    (he i hi) (hbase i hi) (hmax.1.curveDiffAt S hti) (hsrc i hi (T i) ht)
    (hprop (T i) hti).1 (hprop (T i) hti).2.1 (hprop (T i) hti).2.2
  exact hphase.2.2

end SingularityLab.Geometry
