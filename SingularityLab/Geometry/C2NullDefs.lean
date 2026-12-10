import SingularityLab.Geometry.C2ConjDefs

/-!
# SG-25 input definitions (pure constructions)

Plain definitions only: no regularity, common domain, energy expansion, timelike, future or
endpoint content is stored in any of them (contract §3–§4).

* `auxField V Z u = V + u Z`, a field along `γ` for a fixed real `u`.
* `corrVar γ V Z s t = radialVar γ (V + (s/2) Z) s t` (on its legal domain this is
  `exp_{γ t}(s V t + s² Z t / 2)`; no exponential/normal system is used), `corrSlice`,
  `corrEnergy` (the actual metric norm of the actual `t`-velocity of the slice).
* `corrDensity γ V Z t = q_V(t) + g(D_tZ, γ')` (the coefficient `Q`).
* `auxVar γ V Z r u t = radialVar γ (V + u Z) r t`, `auxEnergy` (the auxiliary family `G`, `e`).
* `corrSlope` (`c = IΣ/(b − a)`), `corrPrim` (`H + ∫_τ^t (c − q_V)`), the cumulative primitives
  `corrH0`, `corrH1`, `corrH2`, `corrField L h = −h L` and the corrections `corrZ0`, `corrZ1`,
  `corrZ2` of the three-piece broken field.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Input) the field `V + u Z` for a fixed real parameter `u`. -/
def auxField (V Z : ℝ → E) (u : ℝ) : ℝ → E := fun r => V r + u • Z r

/-- (Input) the correction field `Z = −h L`. -/
def corrField (L : ℝ → E) (h : ℝ → ℝ) (t : ℝ) : E := -(h t) • L t

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) the corrected family `corrVar(s,t) = radialVar γ (V + (s/2) Z) s t`. -/
noncomputable def corrVar (γ : ℝ → X) (V Z : ℝ → E) (s t : ℝ) : X :=
  S.radialVar γ (fun r => V r + (s / 2) • Z r) s t

/-- The `t`-slice of the corrected family. -/
noncomputable def corrSlice (γ : ℝ → X) (V Z : ℝ → E) (s : ℝ) : ℝ → X :=
  fun t => S.corrVar γ V Z s t

/-- The actual energy density `g(σ_s', σ_s')` of the corrected slice. -/
noncomputable def corrEnergy (γ : ℝ → X) (V Z : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.corrSlice γ V Z s) (vel (S.corrSlice γ V Z s)) (vel (S.corrSlice γ V Z s)) t

/-- The coefficient `Q(t) = q_V(t) + g(D_tZ, γ')`. -/
noncomputable def corrDensity (γ : ℝ → X) (V Z : ℝ → E) (t : ℝ) : ℝ :=
  S.indexDensity γ V t + S.gA γ (S.covDA γ Z) (vel γ) t

/-- (Construction) the auxiliary family `G(r,u,t) = radialVar γ (V + u Z) r t`. -/
noncomputable def auxVar (γ : ℝ → X) (V Z : ℝ → E) (r u t : ℝ) : X :=
  S.radialVar γ (auxField V Z u) r t

/-- The auxiliary energy `e(r,u,t) = g(∂ₜG, ∂ₜG)`. -/
noncomputable def auxEnergy (γ : ℝ → X) (V Z : ℝ → E) (r u t : ℝ) : ℝ :=
  S.energyDensity γ (auxField V Z u) r t

/-- The slope `c = (I₀ + I₁ + I₂) / (b − a)` of the three-piece broken field. -/
noncomputable def corrSlope (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ :=
  (S.indexForm γ V₀ a m₁ + S.indexForm γ V₁ m₁ m₂ + S.indexForm γ V₂ m₂ b) / (b - a)

/-- The primitive `h(t) = H + ∫_τ^t (c − q_V)`. -/
noncomputable def corrPrim (γ : ℝ → X) (V : ℝ → E) (c H τ : ℝ) (t : ℝ) : ℝ :=
  H + ∫ r in τ..t, (c - S.indexDensity γ V r)

/-- First cumulative primitive `h₀(t) = ∫_a^t (c − q₀)`. -/
noncomputable def corrH0 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₀ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) 0 a

/-- Second cumulative primitive `h₁(t) = h₀(m₁) + ∫_{m₁}^t (c − q₁)`. -/
noncomputable def corrH1 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₁ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b m₁) m₁

/-- Third cumulative primitive `h₂(t) = h₁(m₂) + ∫_{m₂}^t (c − q₂)`. -/
noncomputable def corrH2 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₂ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b m₂) m₂

/-- First correction `Z₀ = −h₀ L`. -/
noncomputable def corrZ0 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b)

/-- Second correction `Z₁ = −h₁ L`. -/
noncomputable def corrZ1 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b)

/-- Third correction `Z₂ = −h₂ L`. -/
noncomputable def corrZ2 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b)

end LorentzSpacetimeC2

end SingularityLab.Geometry
