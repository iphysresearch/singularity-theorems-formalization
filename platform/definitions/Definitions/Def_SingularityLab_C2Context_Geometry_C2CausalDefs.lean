import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2RadialDefs




namespace SingularityLab.Geometry

open Set

/-- (Construction, metric-free) `c` is piecewise-`Q` on `[a,b]`: a finite concatenation of
`Q`-pieces on consecutive closed intervals, `c` agreeing in `X` with each piece on its whole
closed interval. -/
inductive PWC2 {X : Type*} (Q : (ℝ → X) → ℝ → ℝ → Prop) (c : ℝ → X) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : EqOn c σ (Icc a b)) : PWC2 Q c a b
  | trans {a b d : ℝ} : PWC2 Q c a b → PWC2 Q c b d → PWC2 Q c a d





namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)







/-- (Construction) `σ` is an actual `C¹` future-directed causal curve on `[a,b]`. -/
def IsFutureCausalC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    vel (E := E) σ t ≠ 0 ∧ S.gA σ (vel σ) (vel σ) t ≤ 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)


/-- (Construction) a non-degenerate actual `C¹` future timelike piece. -/
def TLPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureTimelikeC1On σ a b

/-- (Construction) a non-degenerate actual `C¹` future causal piece. -/
def CCPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureCausalC1On σ a b

/-- (Construction) actual finite piecewise `C¹` future timelike curve. -/
def IsPWFutureTimelikeC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.TLPiece σ s t) c a b

/-- (Construction) actual finite piecewise `C¹` future causal curve. -/
def IsPWFutureCausalC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.CCPiece σ s t) c a b











/-- (Construction) `x ≪ y` inside `R`: an actual finite piecewise `C¹` future timelike
connection with all values in `R`. -/
def ChronIn (R : Set X) (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

/-- (Construction) `x ≤ y` inside `R`: `x = y`, or an actual finite piecewise `C¹` (nonzero)
future causal connection with all values in `R`. -/
def CausIn (R : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

end LorentzSpacetimeC2

end SingularityLab.Geometry
