import SingularityLab.Geometry.C2PastRayAppend
import SingularityLab.Geometry.C2PastGenerator

/-!
Actual C² development/horizon vocabulary over the ORIGINAL
finite PW classes, followed by the first genuine closure-ray replacement theorem. No GH,
Cauchy-surface, limit-curve, strong-causality or HP-core provider is an input. Definitions
alone do not assert existence of past-inextendible timelike rays through every point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

def C2PastTimelikeRay (c : ℝ → X) : Prop := ∀ a < 0, S.IsPWFutureTimelikeC2 c a 0

def C2IsPastInextCausal (c : ℝ → X) : Prop := S.C2PastCausalRay c ∧ C2NoPastEnd c

def C2IsPastInextTimelike (c : ℝ → X) : Prop := S.C2PastTimelikeRay c ∧ C2NoPastEnd c

def C2IPast (A : Set X) : Set X := {x | ∃ y ∈ A, S.C2Chron x y}

/-- Every actual past-inextendible timelike ray ending at x meets B. -/
def C2DPlusT (B : Set X) : Set X :=
  {x | ∀ c : ℝ → X, S.C2IsPastInextTimelike c → c 0 = x → ∃ t ≤ 0, c t ∈ B}

/-- Every actual past-inextendible causal ray ending at x meets B. -/
def C2DPlus (B : Set X) : Set X :=
  {x | ∀ c : ℝ → X, S.C2IsPastInextCausal c → c 0 = x → ∃ t ≤ 0, c t ∈ B}

def C2HPlus (B : Set X) : Set X := closure (S.C2DPlusT B) \ S.C2IPast (S.C2DPlusT B)

variable {S}

theorem C2PastTimelikeRay.causal {c : ℝ → X} (hc : S.C2PastTimelikeRay c) :
    S.C2PastCausalRay c := fun a ha => pw_timelike_causal (hc a ha)

theorem C2IsPastInextTimelike.causal {c : ℝ → X} (hc : S.C2IsPastInextTimelike c) :
    S.C2IsPastInextCausal c := ⟨hc.1.causal, hc.2⟩

theorem isOpen_c2IPast (A : Set X) : IsOpen (S.C2IPast A) := by
  have heq : S.C2IPast A = ⋃ y ∈ A, {x | S.C2Chron x y} := by ext x; simp [C2IPast]
  rw [heq]
  exact isOpen_biUnion (fun y _ => S.isOpen_c2ChronPast y)

theorem c2DPlus_subset_c2DPlusT (B : Set X) : S.C2DPlus B ⊆ S.C2DPlusT B :=
  fun _ hx c hc hc0 => hx c hc.causal hc0

theorem subset_c2DPlusT (B : Set X) : B ⊆ S.C2DPlusT B := by
  intro x hx c hc hc0
  exact ⟨0, le_rfl, by rw [hc0]; exact hx⟩

theorem subset_c2DPlus (B : Set X) : B ⊆ S.C2DPlus B := by
  intro x hx c hc hc0
  exact ⟨0, le_rfl, by rw [hc0]; exact hx⟩

/-- First actual horizon engine: an actual past-inextendible causal ray from IFut Z that
avoids EFut Z can be replaced by one wholly in closure(JFut Z), with the same final point.
The nonreachable boundary branch uses the ALREADY CONSTRUCTED actual C² past generator. -/
theorem c2_exists_past_ray_in_closure {Z : Set X} (hZ : IsClosed Z) {y : X}
    (hy : y ∈ S.C2IFut Z) {c : ℝ → X} (hc : S.C2IsPastInextCausal c)
    (hc0 : c 0 = y) (hcE : ∀ t ≤ 0, c t ∉ S.C2EFut Z) :
    ∃ d : ℝ → X, S.C2IsPastInextCausal d ∧ d 0 = y ∧
      ∀ t ≤ 0, d t ∈ closure (S.C2JFut Z) := by
  classical
  by_cases hall : ∀ t ≤ 0, c t ∈ S.C2IFut Z
  · exact ⟨c, hc, hc0, fun t ht => subset_closure (S.c2IFut_subset_c2JFut Z (hall t ht))⟩
  push_neg at hall
  obtain ⟨t₀, ht₀, ht₀I⟩ := hall
  have ht₀' : t₀ < 0 := lt_of_le_of_ne ht₀ (fun h => ht₀I (h ▸ hc0 ▸ hy))
  have hcont : ContinuousOn c (Icc t₀ 0) := (hc.1 t₀ ht₀').continuousOn
  let B : Set ℝ := {t | t ∈ Icc t₀ 0 ∧ c t ∉ S.C2IFut Z}
  have hBclosed : IsClosed B := by
    have h := hcont.preimage_isClosed_of_isClosed isClosed_Icc (S.isOpen_c2IFut Z).isClosed_compl
    have heq : B = Icc t₀ 0 ∩ c ⁻¹' (S.C2IFut Z)ᶜ := by ext t; rfl
    rw [heq]
    exact h
  have hBn : B.Nonempty := ⟨t₀, ⟨le_rfl, ht₀⟩, ht₀I⟩
  have hBbd : BddAbove B := ⟨0, fun t ht => ht.1.2⟩
  let τ := sSup B
  have hτ : τ ∈ B := hBclosed.csSup_mem hBn hBbd
  have hτ0 : τ < 0 := lt_of_le_of_ne hτ.1.2 (fun h => hτ.2 (by rw [h, hc0]; exact hy))
  have hafter : ∀ t ∈ Ioc τ 0, c t ∈ S.C2IFut Z := by
    intro t ht
    by_contra hnot
    exact (not_le.mpr ht.1) (le_csSup hBbd ⟨⟨hτ.1.1.trans ht.1.le, ht.2⟩, hnot⟩)
  have hτcl : c τ ∈ closure (S.C2JFut Z) := by
    have hcw : ContinuousWithinAt c (Ioc τ 0) τ :=
      (hcont τ hτ.1).mono (fun t ht => ⟨hτ.1.1.trans ht.1.le, ht.2⟩)
    have hmem : τ ∈ closure (Ioc τ 0) := by
      rw [closure_Ioc hτ0.ne]
      exact ⟨le_rfl, hτ0.le⟩
    have hsub : c '' Ioc τ 0 ⊆ S.C2JFut Z := by
      rintro _ ⟨t, ht, rfl⟩
      exact S.c2IFut_subset_c2JFut Z (hafter t ht)
    exact closure_mono hsub (hcw.mem_closure_image hmem)
  have hτJ : c τ ∉ S.C2JFut Z := fun h => hcE τ hτ0.le ⟨h, hτ.2⟩
  obtain ⟨β, hβ0, hβray, hβno, hβfront, hβcaus⟩ := exists_c2PastGenerator hZ hτcl hτJ
  have hβcl : ∀ t ≤ 0, β t ∈ closure (S.C2JFut Z) := by
    intro t ht
    have h := hβfront t ht
    rw [(S.isOpen_c2IFut Z).frontier_eq] at h
    rw [S.closure_c2JFut_eq_closure_c2IFut Z]
    exact h.1
  have hκ : S.IsPWFutureCausalC2 c τ 0 := hc.1 τ hτ0
  refine ⟨c2AppendRay c τ 0 β,
    ⟨C2PastCausalRay.append hκ hβray hβ0.symm, hβno.append c τ 0⟩, ?_, ?_⟩
  · rw [c2AppendRay_zero hτ0, hc0]
  · intro t ht
    rcases le_or_gt t (τ - 0) with h | h
    · rw [c2AppendRay_of_le h]
      exact hβcl _ (by linarith)
    · rw [c2AppendRay_of_lt h, add_zero]
      exact subset_closure (S.c2IFut_subset_c2JFut Z (hafter t ⟨by linarith, ht⟩))

end LorentzSpacetimeC2
end SingularityLab.Geometry
