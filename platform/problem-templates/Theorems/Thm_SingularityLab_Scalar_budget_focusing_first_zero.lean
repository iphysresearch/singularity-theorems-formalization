import Mathlib


/-!
# SG-01: finite-interval budget focusing lemma (scalar layer)

Frozen contract (`notes/SG_00_01_CC.md` §2).  Let `W : ℝ → ℝ` be `C²`, with genuine derivatives
`W'`, `W''` supplied as `HasDerivAt` data and `W''` continuous, and let `a` be continuous and
nonnegative on `[0,T]`.  Assume

* `W 0 = 1`, `W' 0 = -κ`;
* `W'' t ≤ a t * W t` for every `t ∈ [0,T]` with `0 < W t`;
* `A := ∫₀ᵀ a < κ` and `1 ≤ (κ - A) * T`.

Then `W` vanishes somewhere in `(0,T]` (`budget_focusing`).

The proof does **not** assume that `W` is decreasing or bounded by `1`; this is established by a
bootstrap (`deriv_neg_of_pos`): on any `[0,τ] ⊆ [0,T]` where `W > 0`, the first time `t₁` at which
`W'` would lose its negative sign has `W ≤ 1` on `[0,t₁]`, hence `W'' ≤ a` there, and integrating
gives `W' t₁ ≤ -κ + A < 0`, a contradiction.

This is a statement about a single real function.  It is *not* a geodesic-incompleteness statement.
A geometric reading of a zero of `W` as a caustic of a congruence requires a bridge that is not yet
built (see `ThetaBridge`).
-/

namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section Budget

variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}





















end Budget

section ContDiff

variable {W a : ℝ → ℝ} {T κ : ℝ}





end ContDiff

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}

theorem SingularityLab.Scalar.budget_focusing_first_zero
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t₀ ∈ Ioc 0 T, W t₀ = 0 ∧ (∀ s ∈ Ico 0 t₀, 0 < W s) ∧
      W' t₀ ≤ -(κ - ∫ s in (0)..T, a s) := by sorry
