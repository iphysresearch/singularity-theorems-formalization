import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.Geometry.C2SpacetimeBridge
import SingularityLab.Geometry.AlongFrame

/-!
# SG-20 bridge: the frozen smooth along-curve layer agrees with the `C²` layer lowered by `toC2`

One-way consistency only (smooth ⇒ `C²`; there is no converse and no general `C²` theorem uses
this file).  For an old smooth space-time `S`, on the same `γ`, `V`, `J`, `e`, `l`, `I`:

* `covDA`, `riemA`, `ricA` of `S.toC2` coincide with those of `S` (definitional: both are built from
  the same chart metric `g` through the same `Γ`);
* `ParallelAt`/`IsParallelAlong`, `JacobiAt`/`IsJacobiAlong` and the timelike/null frame predicates
  are equivalent (the `C²` Jacobi predicate only regroups the two fixed-chart differentiability
  conditions; the geodesic predicate is the SG-19 bridge `toC2_isSpacetimeGeodesic_iff`);
* the matrices `A`, `P`, `K` of one frame/Jacobi family are equal.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

theorem toC2_covDA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : S.toC2.covDA γ V t = S.covDA γ V t := rfl

theorem toC2_riemA (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ) :
    S.toC2.riemA γ U V W t = S.riemA γ U V W t := rfl

theorem toC2_ricA (γ : ℝ → X) (t : ℝ) : S.toC2.ricA γ t = S.ricA γ t := rfl

theorem toC2_parallelAt_iff (γ : ℝ → X) (V : ℝ → E) (t : ℝ) :
    S.toC2.ParallelAt γ V t ↔ S.ParallelAt γ V t := Iff.rfl

theorem toC2_isParallelAlong_iff (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) :
    S.toC2.IsParallelAlong γ V I ↔ S.IsParallelAlong γ V I := Iff.rfl

theorem toC2_jacobiAt_iff (γ : ℝ → X) (J : ℝ → E) (t : ℝ) :
    S.toC2.JacobiAt γ J t ↔ S.JacobiAt γ J t :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem toC2_isJacobiAlong_iff (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ) :
    S.toC2.IsJacobiAlong γ J I ↔ S.IsJacobiAlong γ J I :=
  ⟨fun h t ht => (S.toC2_jacobiAt_iff γ J t).1 (h t ht),
    fun h t ht => (S.toC2_jacobiAt_iff γ J t).2 (h t ht)⟩

theorem toC2_timelikeFrame_iff {d : ℕ} (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ) :
    S.toC2.IsTimelikeFrameAlong γ e I ↔ S.IsTimelikeFrameAlong γ e I :=
  ⟨fun h => ⟨(S.toC2_isSpacetimeGeodesic_iff γ I).1 h.geod,
      fun i => (S.toC2_isParallelAlong_iff γ (e i) I).1 (h.parallel i),
      h.unit, h.perp, h.orthonormal⟩,
    fun h => ⟨(S.toC2_isSpacetimeGeodesic_iff γ I).2 h.geod,
      fun i => (S.toC2_isParallelAlong_iff γ (e i) I).2 (h.parallel i),
      h.unit, h.perp, h.orthonormal⟩⟩

theorem toC2_nullFrame_iff {d : ℕ} (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ) :
    S.toC2.IsNullFrameAlong γ l e I ↔ S.IsNullFrameAlong γ l e I :=
  ⟨fun h => ⟨(S.toC2_isSpacetimeGeodesic_iff γ I).1 h.geod,
      (S.toC2_isParallelAlong_iff γ l I).1 h.parallel_l,
      fun i => (S.toC2_isParallelAlong_iff γ (e i) I).1 (h.parallel i),
      h.null, h.null_l, h.cross, h.perp_k, h.perp_l, h.orthonormal⟩,
    fun h => ⟨(S.toC2_isSpacetimeGeodesic_iff γ I).2 h.geod,
      (S.toC2_isParallelAlong_iff γ l I).2 h.parallel_l,
      fun i => (S.toC2_isParallelAlong_iff γ (e i) I).2 (h.parallel i),
      h.null, h.null_l, h.cross, h.perp_k, h.perp_l, h.orthonormal⟩⟩

theorem toC2_matrices {d : ℕ} (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    S.toC2.jacobiMatA γ e J t = S.jacobiMatA γ e J t ∧
      S.toC2.jacobiMatA' γ e J t = S.jacobiMatA' γ e J t ∧
      S.toC2.tidalA γ e t = S.tidalA γ e t := ⟨rfl, rfl, rfl⟩

/-- **Consistency with the frozen smooth layer** (all statements at once; one-way). -/
theorem toC2_alongBridge :
    (∀ (γ : ℝ → X) (V : ℝ → E) (t : ℝ), S.toC2.covDA γ V t = S.covDA γ V t) ∧
    (∀ (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ), S.toC2.riemA γ U V W t = S.riemA γ U V W t) ∧
    (∀ (γ : ℝ → X) (t : ℝ), S.toC2.ricA γ t = S.ricA γ t) ∧
    (∀ (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ),
      S.toC2.IsParallelAlong γ V I ↔ S.IsParallelAlong γ V I) ∧
    (∀ (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ),
      S.toC2.IsJacobiAlong γ J I ↔ S.IsJacobiAlong γ J I) ∧
    (∀ (d : ℕ) (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ),
      S.toC2.IsTimelikeFrameAlong γ e I ↔ S.IsTimelikeFrameAlong γ e I) ∧
    (∀ (d : ℕ) (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ),
      S.toC2.IsNullFrameAlong γ l e I ↔ S.IsNullFrameAlong γ l e I) ∧
    (∀ (d : ℕ) (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ),
      S.toC2.jacobiMatA γ e J t = S.jacobiMatA γ e J t ∧
        S.toC2.jacobiMatA' γ e J t = S.jacobiMatA' γ e J t ∧
        S.toC2.tidalA γ e t = S.tidalA γ e t) :=
  ⟨S.toC2_covDA, S.toC2_riemA, S.toC2_ricA, S.toC2_isParallelAlong_iff,
    S.toC2_isJacobiAlong_iff, fun _ γ e I => S.toC2_timelikeFrame_iff γ e I,
    fun _ γ l e I => S.toC2_nullFrame_iff γ l e I, fun _ γ e J t => S.toC2_matrices γ e J t⟩

end LorentzSpacetime

end SingularityLab.Geometry
