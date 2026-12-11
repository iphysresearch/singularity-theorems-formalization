import SingularityLab.Geometry.C2LocalCausalClosed
import Mathlib.Topology.CompactOpen

/-!
Explicit C-infinity timelike curves, compact-open
limits on all compact subintervals, and the primary paper p533 footnote's
neighborhood characterization. The paper writes "smooth" without specifying
its differentiability order in that curve sentence. C-infinity is an explicit
conservative choice here, not an assertion that "smooth" was defined as C1.
NO PW-to-smooth equivalence is claimed in this module. That requires actual
nonzero-future-velocity smoothing, which is a separate mathematical obligation.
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

/-- GENUINE C-infinity regularity at EVERY closed-segment point, including both
endpoints, and EVERYWHERE strictly timelike future velocity. No zero-speed
reparameterization can satisfy the strict actual norm condition. -/
def C2SmoothTLPiece (σ : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ ∀ t ∈ Icc a b, ContinuousAt σ t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)

/-- Smooth endpoint chronology in an explicit open/ambient region. The witness
itself is C-infinity; finite piecewise chronology is NOT a field. -/
def C2SmoothChronIn (R : Set X) (x y : X) : Prop :=
  ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧
    σ a = x ∧ σ b = y ∧ ∀ t ∈ Icc a b, σ t ∈ R

/-- Actual C-infinity timelike traces in the true compact-open function space.
Approximants have varying endpoints; fixing endpoints would wrongly exclude
null endpoint pairs. -/
def c2SmoothTimelikeTraceSet (a b : ℝ) : Set C(Icc a b, X) :=
  {f | ∃ σ : ℝ → X, S.C2SmoothTLPiece σ a b ∧ ∀ t : Icc a b, f t = σ t}

/-- Primary HP p533 footnote, with endpoint neighborhoods (equivalently open
endpoint neighborhoods) and an open set containing the WHOLE subcurve image.
This stores only actual smooth timelike approximants, no endpoint-causal field. -/
def C2HPTimelikeApproxOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ u v : ℝ, u < v → Icc u v ⊆ I → ∀ A B G : Set X,
    A ∈ 𝓝 (c u) → B ∈ 𝓝 (c v) → IsOpen G →
    (∀ t ∈ Icc u v, c t ∈ G) →
    ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧
      σ a ∈ A ∧ σ b ∈ B ∧ ∀ t ∈ Icc a b, σ t ∈ G

/-- Actual primary-paper neighborhood version on a connected closed parameter
portion. Degenerate singleton portions are allowed; their endpoint relation
will be reflexive. Infinite closed portions are tested on EVERY compact subinterval. -/
def C2HPCausalCurveOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  IsClosed I ∧ IsPreconnected I ∧ I.Nonempty ∧ ContinuousOn c I ∧
    S.C2HPTimelikeApproxOn c I

variable {S}

def c2CurveTrace {a b : ℝ} (c : ℝ → X) (hc : ContinuousOn c (Icc a b)) : C(Icc a b, X) :=
  ⟨fun t => c t, continuousOn_iff_continuous_domRestrict.mp hc⟩

variable (S)

/-- Explicit local compact-open limiting class. Every compact nondegenerate
subinterval's continuous trace lies in the closure of GENUINE smooth timelike
traces. Closure means actual topological limits (nets), not a causal conclusion. -/
def C2HPCompactOpenCausalOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  IsClosed I ∧ IsPreconnected I ∧ I.Nonempty ∧
    ∃ hc : ContinuousOn c I, ∀ a b : ℝ, a < b → ∀ hsub : Icc a b ⊆ I,
      c2CurveTrace c (hc.mono hsub) ∈ closure (S.c2SmoothTimelikeTraceSet a b)

variable {S}

theorem C2SmoothTLPiece.tlPiece {σ : ℝ → X} {a b : ℝ}
    (h : S.C2SmoothTLPiece σ a b) : S.TLPiece σ a b := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨hc, hSmooth, hn, hf⟩ := h.2 t ht
  exact ⟨hc, hSmooth.of_le (by simp), hn, hf⟩

theorem C2SmoothTLPiece.pwTimelike {σ : ℝ → X} {a b : ℝ}
    (h : S.C2SmoothTLPiece σ a b) : S.IsPWFutureTimelikeC2 σ a b :=
  PWC2.piece σ h.tlPiece (fun _ _ => rfl)

theorem C2SmoothTLPiece.pwCausal {σ : ℝ → X} {a b : ℝ}
    (h : S.C2SmoothTLPiece σ a b) : S.IsPWFutureCausalC2 σ a b :=
  pw_timelike_causal h.pwTimelike

theorem C2SmoothChronIn.chronIn {R : Set X} {x y : X}
    (h : S.C2SmoothChronIn R x y) : S.ChronIn R x y := by
  obtain ⟨σ, a, b, hσ, hx, hy, him⟩ := h
  exact ⟨σ, a, b, hσ.pwTimelike, hx, hy, him⟩

/-- Genuine compact-open limits satisfy the paper's endpoint-neighborhood
approximation condition. This direction uses only actual compact-open topology;
it does NOT assert the reverse curve-class equivalence before smoothing. -/
theorem C2HPCompactOpenCausalOn.hpCausalCurveOn {c : ℝ → X} {I : Set ℝ}
    (h : S.C2HPCompactOpenCausalOn c I) : S.C2HPCausalCurveOn c I := by
  obtain ⟨hclosed, hconn, hne, hc, hlim⟩ := h
  refine ⟨hclosed, hconn, hne, hc, ?_⟩
  intro a b hab hsub A B G hA hB hG hcG
  let aI : Icc a b := ⟨a, le_rfl, hab.le⟩
  let bI : Icc a b := ⟨b, hab.le, le_rfl⟩
  let f : C(Icc a b, X) := c2CurveTrace c (hc.mono hsub)
  have hAN : {g : C(Icc a b, X) | g aI ∈ A} ∈ 𝓝 f :=
    (continuous_eval_const aI).continuousAt.preimage_mem_nhds hA
  have hBN : {g : C(Icc a b, X) | g bI ∈ B} ∈ 𝓝 f :=
    (continuous_eval_const bI).continuousAt.preimage_mem_nhds hB
  have hGN : {g : C(Icc a b, X) | MapsTo g univ G} ∈ 𝓝 f :=
    ContinuousMap.eventually_mapsTo isCompact_univ hG (fun t _ => hcG t t.property)
  obtain ⟨g, hgN, hg⟩ := mem_closure_iff_nhds.mp (hlim a b hab hsub)
    _ (inter_mem hAN (inter_mem hBN hGN))
  obtain ⟨σ, hσ, heq⟩ := hg
  refine ⟨σ, a, b, hσ, ?_, ?_, fun t ht => ?_⟩
  · rw [← heq aI]
    exact hgN.1
  · rw [← heq bI]
    exact hgN.2.1
  · rw [← heq ⟨t, ht⟩]
    have hmaps : MapsTo g univ G := hgN.2.2
    exact hmaps (x := (⟨t, ht⟩ : Icc a b)) (mem_univ _)

/-- The primary neighborhood limiting class has an ACTUAL finite-PW causal
endpoint connection when this compact subcurve is contained in one actual
comparison neighborhood. Closed local log comparison does the work; endpoint
finite-PW reachability is a conclusion, never a field in the limiting class. -/
theorem c2_local_causIn_of_hp_approx
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : SG27Spec.LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K V : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    (hV : IsOpen V) (hVK : V ⊆ K)
    {c : ℝ → X} {I : Set ℝ} (happrox : S.C2HPTimelikeApproxOn c I)
    {u v : ℝ} (huv : u < v) (hsub : Icc u v ⊆ I)
    (hcV : ∀ t ∈ Icc u v, c t ∈ V) :
    S.CausIn (chartBallSet e (e p) ro) (c u) (c v) := by
  have hRO : IsOpen (chartBallSet e (e p) ro) := by
    rcases hcmp.1 with
      ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
    exact hRO
  have hUR : chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro := by
    rcases hcmp.1 with
      ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
    exact hUR
  have huV : c u ∈ V := hcV u ⟨le_rfl, huv.le⟩
  have hvV : c v ∈ V := hcV v ⟨huv.le, le_rfl⟩
  have hclosed := isClosed_local_causIn hcmp hK hKU
  have hpair : (c u, c v) ∈ {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} := by
    apply hclosed.closure_subset
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨σ, a, b, hσ, hσa, hσb, him⟩ := happrox u v huv hsub
      (A ∩ V) (B ∩ V) (chartBallSet e (e p) ro)
      (inter_mem hA (hV.mem_nhds huV)) (inter_mem hB (hV.mem_nhds hvV)) hRO
      (fun t ht => hUR (hKU (hVK (hcV t ht))))
    refine ⟨(σ a, σ b), hAB ⟨hσa.1, hσb.1⟩,
      hVK hσa.2, hVK hσb.2, Or.inr ?_⟩
    exact ⟨σ, a, b, hσ.pwCausal, rfl, rfl, him⟩
  exact hpair.2.2

end LorentzSpacetimeC2
end SingularityLab.Geometry
