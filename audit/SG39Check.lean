import SingularityLab.Geometry.SG39CtlConsumer

/-!
# SG-39 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each SG-39 target is closed by its production theorem, by type ascription: G32
   `RadialDensityCoeff`, G33 `CorrectionCoefficient`, G34 `SurfaceDensityIndex`, G35
   `SurfaceCorrectionDichotomy`, the root, every control of `SG39Controls`, and the two consumers.
2. Definitional binding (`rfl` / `Iff.rfl`): root, constructions, predicates, control inputs and the
   ten registered helper definitions of the proof modules unfold to the frozen vocabulary.
3. Same-object checks on `TwoChart.S`: G32 applied to the actual radial family of the `x`-screen field
   (curvature `a a″ f²` in its second coefficient); G33 through the consumer; the closed forms.
4. Dependency binding: the general theorems reach the frozen results they apply; the consumers reach
   the general theorems; the **direct controls** reach none of the SG-39 general theorems; the
   consumer through G33 reaches none of the direct coefficient closed forms, the consumer through
   G34/G35 none of the direct coefficient closed forms; module separation (transitive imports):
   `SG39Ctl` does not import `SG39Main`/`SG39CtlConsumer`, `SG39Main` does not import `SG39Ctl`.
5. Declaration table: every constant of the four SG-39 modules with kind, line range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec module contains no theorem, and the proof modules contain no user definition other than
   the ten registered helpers.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Check

open Set Filter Topology SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG38Spec.Control SG39Spec
  SG39Spec.Control

/-! ### 1. Closure of the targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : RadialDensityCoeff S := radialDensityCoeff S
example (S : LorentzSpacetimeC2 E X) : CorrectionCoefficient S := correctionCoefficient S
example (S : LorentzSpacetimeC2 E X) : SurfaceDensityIndex S := surfaceDensityIndex S
example (S : LorentzSpacetimeC2 E X) : SurfaceCorrectionDichotomy S := surfaceCorrectionDichotomy S
example (S : LorentzSpacetimeC2 E X) : SG39MainRoot S := sg39MainRoot S

example : TCXIndexData := tcXIndexData
example : TCTwoFamilies := tcTwoFamilies
example : TCXNoCorrection := tcXNoCorrection
example : TCRegularityObstruction := tcRegularityObstruction
example : TCMixedConnection := tcMixedConnection
example : SG39Controls := sg39Controls
example : TCCorrectionViaG33 := tcCorrectionViaG33
example : TCSurfaceFamilyViaG34 := tcSurfaceFamilyViaG34

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG39MainRoot S ↔ RadialDensityCoeff S ∧ CorrectionCoefficient S ∧ SurfaceDensityIndex S ∧
      SurfaceCorrectionDichotomy S := Iff.rfl

example : SG39Controls ↔ TCXIndexData ∧ TCTwoFamilies ∧ TCXNoCorrection ∧
    TCRegularityObstruction ∧ TCMixedConnection := Iff.rfl

example (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) :
    famFirst S c t = deriv (fun s => famDensity S c s t) 0 := rfl
example (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) :
    famSecond S c t = deriv (deriv (fun s => famDensity S c s t)) 0 := rfl
example (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) :
    radialFam S γ V s t = S.radialVar γ V s t := rfl
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ s t : ℝ) :
    surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s t = surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s t := rfl
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) :
    headAcc S σ ℓ u₀ w V τ t = (1 - t / τ) • deriv (deriv (startCorr (E := E) σ u₀ w)) 0 +
      (t / τ) • deriv (deriv (joinCorr S σ ℓ u₀ V τ)) 0 +
      (S.met (σ u₀)).Γ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
        (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t)
        (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t) := rfl
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) :
    headPair S σ ℓ u₀ w V τ t = (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
      (headAcc S σ ℓ u₀ w V τ t) (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) := rfl
example (τ t₁ b : ℝ) : pieceSet τ t₁ b = Ioo 0 τ ∪ Ioo τ t₁ ∪ Ioo t₁ b := rfl
example (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t Q₁ Q₂ : ℝ) :
    HasFamCoeffs S c t Q₁ Q₂ ↔ ∃ D₁ : ℝ → ℝ,
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => famDensity S c r t) (D₁ s) s) ∧
      D₁ 0 = Q₁ ∧ HasDerivAt D₁ Q₂ 0 := Iff.rfl
example (S : LorentzSpacetimeC2 E X) (c c' : ℝ → ℝ → X) (t : ℝ) (ν : ℝ → ℝ) :
    IsChartCorrectionAt S c c' t ν ↔
    ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (N : ℝ → ℝ → E) (L : ℝ → E),
      (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source ∧ c' p.1 p.2 ∈ e.source ∧
        e (c' p.1 p.2) = e (c p.1 p.2) + p.1 ^ 2 • N p.1 p.2) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t ∧
        DifferentiableAt ℝ (fun r => N s r) t) ∧
      ContDiffAt ℝ 2 (fun s => e (c s t)) 0 ∧ ContDiffAt ℝ 2 (fun s => famVelRead e c (s, t)) 0 ∧
      ContDiffAt ℝ 2 (fun s => N s t) 0 ∧ ContDiffAt ℝ 2 (fun s => deriv (fun r => N s r) t) 0 ∧
      (∀ᶠ r in 𝓝 t, N 0 r = ν r • L r) ∧ DifferentiableAt ℝ ν t ∧ DifferentiableAt ℝ L t ∧
      (∀ᶠ r in 𝓝 t, (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r) = -1) :=
  Iff.rfl

-- control inputs
example (t : ℝ) : fX t = 1 - 2 * t / 5 := rfl
example : cZero = StrictC2.a (-5 / 4) * StrictC2.da (-5 / 4) := rfl
example : VX = TwoChart.physField gamTC (fun r => fX r • (StrictC2.ev 1 : StrictC2.E4)) := rfl
example (t : ℝ) : kA t =
    2 * fX t * (-(2 / 5)) * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero) +
      fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t)) :=
  rfl
example (s t : ℝ) : famXAPhys s t = ![-5 / 4 + t - s ^ 2 / 2 *
      (fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero)),
    s * fX t, -5 / 4 + t, 0] := rfl
example (s t : ℝ) : famXA s t = TwoChart.H.symm (famXAPhys s t) := rfl
example : lVec = ![1 / 2, 0, -1 / 2, 0] := rfl
example (ν : ℝ → ℝ) (s t : ℝ) : famXAc ν s t = TwoChart.H.symm (famXAPhys s t + (s ^ 2 * ν t) • lVec) :=
  rfl
example (t : ℝ) : qA t = 2 * kA t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 := rfl
example : avgA = 2 / 5 * ∫ r in (0 : ℝ)..(5 / 2), qA r := rfl
example (t : ℝ) : nuA t = 1 / 4 * ∫ r in (0 : ℝ)..t, (qA r - avgA) := rfl
example (t : ℝ) : nuX t =
    -(fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero)) / 2 := rfl
example : wB = uStd 0 + (3 : ℝ) • uStd 1 := rfl
example : VB = TwoChart.physField gamTC
    (fun r => fX r • ((StrictC2.ev 1 : StrictC2.E4) + (3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4))) := rfl
example (ν : ℝ → ℝ) (s t : ℝ) : famBPhys ν s t =
    ![-5 / 4 + t - s ^ 2 * (3 * fX t) ^ 2 / 4 + s ^ 2 * ν t / 2, s * fX t,
      -5 / 4 + t + s ^ 2 * (3 * fX t) ^ 2 / 4 - s ^ 2 * ν t / 2, s * (3 * fX t)] := rfl
example (ν : ℝ → ℝ) (s t : ℝ) : famB ν s t = TwoChart.H.symm (famBPhys ν s t) := rfl
example (t : ℝ) : qB t = -(72 / 5) * fX t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + 72 / 25 := rfl
example : avgB = 2 / 5 * ∫ r in (0 : ℝ)..(5 / 2), qB r := rfl
example (t : ℝ) : nuB t = 1 / 4 * ∫ r in (0 : ℝ)..t, (qB r - avgB) := rfl
-- the ten registered helper definitions of the proof modules
example (t : ℝ) : mA t =
    fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero) := rfl
example (α β m τ s : ℝ) : formF α β m τ s =
    α + β * s ^ 2 + 4 / 25 * StrictC2.a (τ + s ^ 2 * m) ^ 2 := rfl
example (s t : ℝ) : famXAVel s t = ![1 - s ^ 2 / 2 * kA t, s * (-(2 / 5)), 1, 0] := rfl
example (t : ℝ) : mX t = fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t)) := rfl
example (t : ℝ) : kX t =
    2 * fX t * (-(2 / 5)) * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t)) +
      fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t)) :=
  rfl
example (ν' : ℝ → ℝ) (s t : ℝ) : famXAcVel ν' s t = famXAVel s t + (s ^ 2 * ν' t) • lVec := rfl
example (ν' : ℝ → ℝ) (s t : ℝ) : famBVel ν' s t =
    ![1 + 9 / 5 * s ^ 2 * fX t + s ^ 2 * ν' t / 2, s * (-(2 / 5)),
      1 - 9 / 5 * s ^ 2 * fX t - s ^ 2 * ν' t / 2, s * (3 * (-(2 / 5)))] := rfl
example (t : ℝ) : nuBD t = (qB t - avgB) / 4 := rfl
example (M : LorentzMetricC2 E) (x p1 p2 u0 u1 u2 : E) : chartQ M x p1 p2 u0 u1 u2 =
    fderiv ℝ (fderiv ℝ M.g) x p1 p1 u0 u0 + fderiv ℝ M.g x p2 u0 u0 +
      2 * fderiv ℝ M.g x p1 u1 u0 + 2 * (fderiv ℝ M.g x p1 u1 u0 + M.g x u2 u0 + M.g x u1 u1) := rfl
example (s t : ℝ) : fxPhys s t = ![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0] := rfl

end Closure

/-! ### 3. Same-object checks (actual strict `C²` two-chart object) -/

/-- G32 on the actual radial family of the `x`-screen field: the second coefficient carries the
curvature term `a a″ f²` (`a″ = 6|τ|`). -/
example (t : ℝ) : famSecond TwoChart.S (radialFam TwoChart.S gamTC VX) t =
    2 * ((StrictC2.a (-5 / 4 + t) * (-(2 / 5)) + StrictC2.da (-5 / 4 + t) * fX t) ^ 2 +
      StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t) * fX t ^ 2) := by
  rw [(coeffs_unique (radialDensityCoeff TwoChart.S gamTC univ VX gamTC_geo c1Along_VX t
    (mem_univ t)).2).2, indexDensity_VX]

/-- G33 through the consumer, in the same object. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    famSecond TwoChart.S famXA t = famSecond TwoChart.S famXTC t - 4 * deriv nuX t :=
  (tcCorrectionViaG33 t ht).2

example (t : ℝ) : famXA 0 t = gamTC t := tcTwoFamilies.2.1 t

example (t : ℝ) : HasFamCoeffs TwoChart.S (famB nuB) t 0 avgB := coeffs_famB_nuB t

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-39 modules. -/
partial def reach (env : Environment) (inSG : Name → Bool) (start : Name) : NameSet :=
  go [start] {}
where
  go : List Name → NameSet → NameSet
    | [], acc => acc
    | n :: rest, acc =>
      if acc.contains n then go rest acc
      else
        let acc := acc.insert n
        if inSG n then
          match env.find? n with
          | some ci => go (ci.getUsedConstantsAsSet.toList ++ rest) acc
          | none => go rest acc
        else go rest acc

/-- Transitive import closure of a module (the module itself included). -/
partial def importClosure (env : Environment) (m : Name) : NameSet :=
  go [m] {}
where
  go : List Name → NameSet → NameSet
    | [], acc => acc
    | n :: rest, acc =>
      if acc.contains n then go rest acc
      else
        let acc := acc.insert n
        match env.getModuleIdx? n with
        | some i => go ((env.header.moduleData[i.toNat]!.imports.map (·.module)).toList ++ rest) acc
        | none => go rest acc

def sgMods : List Name :=
  [`SingularityLab.Geometry.SG39Spec, `SingularityLab.Geometry.SG39Ctl,
    `SingularityLab.Geometry.SG39Main, `SingularityLab.Geometry.SG39CtlConsumer]

def specMods : List Name := [`SingularityLab.Geometry.SG39Spec]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above). -/
def helperDefs : List Name :=
  [``SG39Spec.Control.mA, ``SG39Spec.Control.formF, ``SG39Spec.Control.famXAVel,
    ``SG39Spec.Control.mX, ``SG39Spec.Control.kX, ``SG39Spec.Control.famXAcVel,
    ``SG39Spec.Control.famBVel, ``SG39Spec.Control.nuBD, ``SG39Spec.chartQ,
    ``SG39Spec.Control.fxPhys]

elab "#sg39_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 4 do throwError "SG39-BIND FAIL: SG-39 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``SG39Spec.radialDensityCoeff, ``radialSecondVariation),
     (``SG39Spec.famDensity_chart_ev, ``LorentzSpacetimeC2.gA_vel_chart),
     (``SG39Spec.famDensity_chart_ev, ``curveDiffAt_of_chart),
     (``SG39Spec.chart_coeffs, ``LorentzMetricC2.sg35_hasDerivAt_gUU),
     (``SG39Spec.chart_coeffs, ``LorentzMetricC2.sg35_hasDerivAt_e1),
     (``SG39Spec.correction_algebra, ``LorentzMetricC2.compat),
     (``SG39Spec.correction_algebra, ``LorentzMetricC2.Γ_symm),
     (``SG39Spec.correction_general, ``SG39Spec.chart_coeffs),
     (``SG39Spec.correction_general, ``SG39Spec.correction_algebra),
     (``SG39Spec.correction_general, ``SG39Spec.famDensity_chart_ev),
     (``SG39Spec.correction_general, ``SG39Spec.chartQ_shift),
     (``SG39Spec.correction_general, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.chart_Ioo),
     (``SG39Spec.correctionCoefficient, ``SG39Spec.correction_general),
     (``SG39Spec.head_piece, ``SG35Spec.startCorr_props),
     (``SG39Spec.head_piece, ``SG35Spec.joinCorr_props),
     (``SG39Spec.head_piece, ``LorentzMetricC2.sg35_second_var_algebra),
     (``SG39Spec.head_piece, ``SG39Spec.chart_coeffs),
     (``SG39Spec.head_piece, ``SG39Spec.famDensity_chart_ev),
     (``SG39Spec.head_piece, ``LorentzSpacetimeC2.rep_covDA),
     (``SG39Spec.head_piece, ``LorentzSpacetimeC2.riemA_chart),
     (``SG39Spec.head_piece, ``SG35Chart.hasDerivAt_phi_t),
     (``SG39Spec.radial_cont, ``radialSecondVariation),
     (``SG39Spec.coeffs_radial_piece, ``SG39Spec.radialDensityCoeff),
     (``SG39Spec.coeffs_radial_piece, ``SG35Spec.gA_vel_congr),
     (``SG39Spec.surfaceDensityIndex, ``SG39Spec.head_piece),
     (``SG39Spec.surfaceDensityIndex, ``SG39Spec.coeffs_radial_piece),
     (``SG39Spec.surfaceDensityIndex, ``SG39Spec.radial_cont),
     (``SG39Spec.surfaceDensityIndex, ``SG39Spec.hasDerivAt_gAV),
     (``SG39Spec.surfaceDensityIndex, ``SG32Spec.chiForm_eq),
     (``SG39Spec.surfaceDensityIndex, ``SG32Spec.normalGeo_spec),
     (``SG39Spec.surfaceCorrectionDichotomy, ``SG39Spec.surfaceDensityIndex),
     (``SG39Spec.surfaceCorrectionDichotomy, ``SG39Spec.correctionCoefficient),
     (``SG39Spec.surfaceCorrectionDichotomy, ``SG35Spec.surfaceStartBridge),
     (``SG39Spec.surfaceCorrectionDichotomy, ``intervalIntegral.integral_hasDerivAt_right),
     (``SG39Spec.sg39MainRoot, ``SG39Spec.radialDensityCoeff),
     (``SG39Spec.sg39MainRoot, ``SG39Spec.correctionCoefficient),
     (``SG39Spec.sg39MainRoot, ``SG39Spec.surfaceDensityIndex),
     (``SG39Spec.sg39MainRoot, ``SG39Spec.surfaceCorrectionDichotomy),
     (``SG39Spec.Control.tcXIndexData, ``SG39Spec.Control.indexDensity_VX),
     (``SG39Spec.Control.tcXIndexData, ``SG39Spec.Control.chi_p),
     (``SG39Spec.Control.riemA_VX, ``TwoChart.riem_e1_null_null),
     (``SG39Spec.Control.covDA_phys_smul, ``TwoChart.covD_phys_field),
     (``SG39Spec.Control.famDensity_phys, ``SG38Spec.Control.gA_physCurve),
     (``SG39Spec.Control.tcTwoFamilies, ``SG39Spec.Control.coeffs_famXA),
     (``SG39Spec.Control.tcTwoFamilies, ``SG39Spec.Control.indexForm_VX),
     (``SG39Spec.Control.tcXNoCorrection, ``SG38Spec.longitudinalAveraging),
     (``SG39Spec.Control.tcRegularityObstruction, ``SG39Spec.Control.not_chartC2_famXAc),
     (``SG39Spec.Control.not_chartC2_famXAc, ``SG39Spec.Control.not_differentiableAt_kA),
     (``SG39Spec.Control.not_differentiableAt_dda, ``not_differentiableAt_abs_zero),
     (``SG39Spec.Control.tcMixedConnection, ``SG38Spec.normalFamilyCriterion),
     (``SG39Spec.Control.tcMixedConnection, ``SG39Spec.Control.chartC2_famB),
     (``SG39Spec.Control.tcMixedConnection, ``SG39Spec.Control.mixedIndex),
     (``SG39Spec.Control.tcCorrectionViaG33, ``SG39Spec.correctionCoefficient),
     (``SG39Spec.Control.tcCorrectionViaG33, ``SG39Spec.Control.corr_eMinus),
     (``SG39Spec.Control.tcCorrectionViaG33, ``SG39Spec.Control.corr_ePlus),
     (``SG39Spec.Control.corr_eMinus, ``TwoChart.metric_eMinus_g),
     (``SG39Spec.Control.corr_ePlus, ``TwoChart.metric_ePlus_g),
     (``SG39Spec.Control.tcSurfaceFamilyViaG34, ``SG39Spec.surfaceDensityIndex),
     (``SG39Spec.Control.tcSurfaceFamilyViaG34, ``SG39Spec.surfaceCorrectionDichotomy),
     (``SG39Spec.Control.tcSurfaceFamilyViaG34, ``SG39Spec.Control.c1Along_VB),
     (``SG39Spec.Control.tcSurfaceFamilyViaG34, ``SG39Spec.Control.mixedIndex)]
  -- direct controls must NOT use the general SG-39 theorems
  let direct : List Name := [``SG39Spec.Control.tcXIndexData, ``SG39Spec.Control.tcTwoFamilies,
    ``SG39Spec.Control.tcXNoCorrection, ``SG39Spec.Control.tcRegularityObstruction,
    ``SG39Spec.Control.tcMixedConnection, ``SG39Spec.Control.sg39Controls]
  let general : List Name := [``SG39Spec.radialDensityCoeff, ``SG39Spec.chart_coeffs,
    ``SG39Spec.famDensity_chart_ev, ``SG39Spec.correction_general, ``SG39Spec.correctionCoefficient,
    ``SG39Spec.head_piece, ``SG39Spec.coeffs_radial_piece, ``SG39Spec.surfaceDensityIndex,
    ``SG39Spec.surfaceCorrectionDichotomy, ``SG39Spec.sg39MainRoot]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG39-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG39-INDEP {thm} reaches {tgt}: {r}"
  -- the consumer through G33 does not use the direct coefficient closed forms
  for tgt in [``SG39Spec.Control.coeffs_famXA, ``SG39Spec.Control.coeffs_famXTC,
      ``SG39Spec.Control.famDensity_famXA, ``SG39Spec.Control.famDensity_famXTC,
      ``SG39Spec.Control.tcTwoFamilies] do
    let r := (reach env inSG ``SG39Spec.Control.tcCorrectionViaG33).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG39-INDEP {``SG39Spec.Control.tcCorrectionViaG33} reaches {tgt}: {r}"
  -- the consumer through G34/G35 does not use the direct coefficient closed forms
  for tgt in [``SG39Spec.Control.coeffs_famXA, ``SG39Spec.Control.coeffs_famXTC,
      ``SG39Spec.Control.coeffs_famB] do
    let r := (reach env inSG ``SG39Spec.Control.tcSurfaceFamilyViaG34).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG39-INDEP {``SG39Spec.Control.tcSurfaceFamilyViaG34} reaches {tgt}: {r}"
  -- module separation through transitive imports
  let ctlClosure := importClosure env `SingularityLab.Geometry.SG39Ctl
  for m in [`SingularityLab.Geometry.SG39Main, `SingularityLab.Geometry.SG39CtlConsumer] do
    let r := ctlClosure.contains m
    if r then bad := bad + 1
    logInfo m!"SG39-INDEP SG39Ctl imports* {m}: {r}"
  let mainClosure := importClosure env `SingularityLab.Geometry.SG39Main
  for m in [`SingularityLab.Geometry.SG39Ctl] do
    let r := mainClosure.contains m
    if r then bad := bad + 1
    logInfo m!"SG39-INDEP SG39Main imports* {m}: {r}"
  let mut nSpec : Nat := 0
  let mut nOther : Nat := 0
  let mut nonStd : Nat := 0
  let mut specThm : Nat := 0
  let mut otherUserDef : Nat := 0
  let mut nHelper : Nat := 0
  for m in sgMods do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let names := env.header.moduleData[i.toNat]!.constNames
    for n in names do
      let some ci := env.find? n | throwError "missing constant {n}"
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
        | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOT" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let axs ← liftCoreM (collectAxioms n)
      let extra := axs.filter (fun a => !stdAxioms.contains a)
      unless extra.isEmpty do nonStd := nonStd + 1
      if kind == "AXIOM" || kind == "OPAQUE" then nonStd := nonStd + 1
      let rng ← liftCoreM (findDeclarationRanges? n)
      let lines := match rng with
        | some r => s!"L{r.range.pos.line}-{r.range.endPos.line}"
        | none => "L?"
      if specMods.contains m then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else
        nOther := nOther + 1
        if kind == "def" && !n.isInternalDetail then
          if helperDefs.contains n then nHelper := nHelper + 1
          else otherUserDef := otherUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG39-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG39-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 && nHelper == 10 do
    throwError "SG39-BIND FAIL"
  logInfo "SG39-BIND PASS"

#sg39_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms SG39Spec.radialDensityCoeff
#print axioms SG39Spec.correction_general
#print axioms SG39Spec.correctionCoefficient
#print axioms SG39Spec.head_piece
#print axioms SG39Spec.surfaceDensityIndex
#print axioms SG39Spec.surfaceCorrectionDichotomy
#print axioms SG39Spec.sg39MainRoot
#print axioms SG39Spec.Control.tcXIndexData
#print axioms SG39Spec.Control.tcTwoFamilies
#print axioms SG39Spec.Control.tcXNoCorrection
#print axioms SG39Spec.Control.tcRegularityObstruction
#print axioms SG39Spec.Control.tcMixedConnection
#print axioms SG39Spec.Control.sg39Controls
#print axioms SG39Spec.Control.tcCorrectionViaG33
#print axioms SG39Spec.Control.tcSurfaceFamilyViaG34

end SG39Check

end SingularityLab.Geometry
