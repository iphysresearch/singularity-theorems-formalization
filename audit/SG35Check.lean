import SingularityLab.Geometry.SG35CtlConsumer

/-!
# SG-35 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each C1 target (four general targets, the root, eight controls and their conjunction) is closed
   by its production theorem, by type ascription.
2. Definitional binding (`rfl` / `Iff.rfl`): the root is exactly `G12 ∧ G13 ∧ G14 ∧ G15`; the
   constructions `startCorr`, `joinCorr`, `headRead`, `headVar`, `surfStartVar`, `surfStartEnergy`,
   `focalBroken₁/₂` unfold to the frozen vocabulary (`maxGeo`, chart readings, `rep`, `vel`, frozen
   `curveEnergyC2`, SG-34 `screenFocal`/`conjCorrector`); the four helper definitions of the proof
   modules (`SG35Chart.phi`, `SG35Chart.uvel`, `HeadConcl`, `kk`) unfold to explicit formulas / the
   body of G12.
3. Same-object checks: G15 implies the frozen SG-32 `TrappedNormalDichotomy` by projection; the
   head reading is the chart family of `SG35Chart` (`headRead_eq`).
4. Dependency binding: the proof terms reach the frozen general theorems they are meant to apply
   (transitive closure through SG-35 constants only); the direct controls do **not** reach any SG-35
   general theorem, and the module `SG35Ctl` imports none of the SG-35 proof modules.
5. Declaration table: every constant of the six SG-35 modules with kind, declaration range and
   axiom closure; the run fails unless every closure is inside `{propext, Classical.choice,
   Quot.sound}`, the spec module contains no theorem, and the other modules contain no user
   definition outside the four listed helper definitions.
6. `#print axioms` for the closing theorems (and the post-review discrimination control
   `ctlSignNormDiscrimination`, which is not a C1 target).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Check

open Set Filter Topology MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec

/-! ### 1. Closure of the registered targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : HeadSecondVariation S := headSecondVariation S
example (S : LorentzSpacetimeC2 E X) : SurfaceStartBridge S := surfaceStartBridge S
example (S : LorentzSpacetimeC2 E X) : FocalSurfaceVariation S := focalSurfaceVariation S
example (S : LorentzSpacetimeC2 E X) : TrappedSurfaceVariationPackage S :=
  trappedSurfaceVariationPackage S
example (S : LorentzSpacetimeC2 E X) : SG35MainRoot S := sg35MainRoot S

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG35MainRoot S ↔ (HeadSecondVariation S ∧ SurfaceStartBridge S ∧ FocalSurfaceVariation S ∧
      TrappedSurfaceVariationPackage S) := Iff.rfl

example {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ w : Fin d → ℝ) :
    startCorr (E := E) σ u₀ w = fun s => chartAt E (σ u₀) (σ (u₀ + s • w)) -
      chartAt E (σ u₀) (σ u₀) - s • fderiv ℝ (fun u => chartAt E (σ u₀) (σ u)) u₀ w := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (V : ℝ → E) (τ : ℝ) :
    joinCorr S σ ℓ u₀ V τ = fun s =>
      chartAt E (σ u₀) (S.maxGeo (S.maxGeo (σ u₀) (ℓ u₀) 0 τ) (V τ) 0 s) -
        chartAt E (σ u₀) (S.maxGeo (σ u₀) (ℓ u₀) 0 τ) -
        s • rep (chartAt E (σ u₀)) (S.maxGeo (σ u₀) (ℓ u₀) 0) V τ := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ s t : ℝ) :
    headVar S σ ℓ u₀ w V τ s t = (chartAt E (σ u₀)).symm
      (chartAt E (σ u₀) (S.maxGeo (σ u₀) (ℓ u₀) 0 t) +
        s • rep (chartAt E (σ u₀)) (S.maxGeo (σ u₀) (ℓ u₀) 0) V t +
        (1 - t / τ) • startCorr σ u₀ w s + (t / τ) • joinCorr S σ ℓ u₀ V τ s) := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ s t : ℝ) :
    surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s t =
      if t ≤ τ then headVar S σ ℓ u₀ w V₁ τ s t
      else if t ≤ t₁ then S.maxGeo (S.maxGeo (σ u₀) (ℓ u₀) 0 t) (V₁ t) 0 s
      else S.maxGeo (S.maxGeo (σ u₀) (ℓ u₀) 0 t) (V₂ t) 0 s := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ b s : ℝ) :
    surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b s = (1 / 2) * ∫ t in (0 : ℝ)..b,
      S.gA (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s) (vel (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s))
        (vel (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s)) t := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) (P : ℝ → E) (b ε : ℝ) :
    focalBroken₁ S σ ℓ u₀ J c β t₁ P b ε =
      fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t := rfl

example (P : ℝ → E) (t₁ b ε : ℝ) :
    focalBroken₂ P t₁ b ε = fun t => ε • conjCorrector P 0 t₁ b t := rfl

-- helper definitions of the proof modules
example (G V K₀ K₁ : ℝ → E) (τ s t : ℝ) :
    SG35Chart.phi G V K₀ K₁ τ s t = G t + s • V t + (1 - t / τ) • K₀ s + (t / τ) • K₁ s := rfl

example (T V' K₀ K₁ : ℝ → E) (τ s t : ℝ) :
    SG35Chart.uvel T V' K₀ K₁ τ s t = T t + s • V' t + (1 / τ) • (K₁ s - K₀ s) := rfl

example (S : LorentzSpacetimeC2 E X) :
    HeadSecondVariation S ↔ ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
      (u₀ w : Fin d → ℝ), IsNullNormalSurfaceAt S σ ℓ u₀ →
      ∀ (V : ℝ → E) (τ : ℝ), C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀) →
        V 0 = surfTan σ u₀ w → 0 < τ → τ ∈ normalDom S σ ℓ u₀ →
        (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
        ∃ δ : ℝ, 0 < δ ∧ HeadConcl S σ ℓ u₀ w V τ δ := Iff.rfl

example (s : ℝ) : kk s = Real.sqrt (1 - s ^ 2) - 1 := rfl

/-! ### 3. Same-object checks -/

/-- G15 strengthens the frozen SG-32 G5 (same frame, same maximal domain, same focal data). -/
example (S : LorentzSpacetimeC2 E X) :
    TrappedSurfaceVariationPackage S → TrappedNormalDichotomy S := by
  intro hP d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  obtain ⟨n, e, hF, he0, hdich⟩ := hP d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  refine ⟨n, e, hF, he0, ?_⟩
  rcases hdich with ⟨t₁, ht₁, hpos, hle, hIcc, hfoc, c, hc, β, hβ, -⟩ | hinc
  · exact Or.inl ⟨t₁, ht₁, hpos, hle, hIcc, hfoc, c, hc, β, hβ⟩
  · exact Or.inr hinc

/-- The head reading is the chart family of `SG35Chart`. -/
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ : ℝ) :
    headRead S σ ℓ u₀ w V τ = SG35Chart.phi (fun t => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V) (startCorr (E := E) σ u₀ w)
      (joinCorr S σ ℓ u₀ V τ) τ := headRead_eq S w V τ

end Closure

example : CtlSurfaceStartNumbers := ctlSurfaceStartNumbers
example : CtlFocalZeroEnergy := ctlFocalZeroEnergy
example : CtlOutgoingEnergy := ctlOutgoingEnergy
example : CtlBoundarySign := ctlBoundarySign
example : CtlNaiveEndpoints := ctlNaiveEndpoints
example : CtlJunctionMismatch := ctlJunctionMismatch
example : CtlSurfaceVariationConsumer := ctlSurfaceVariationConsumer
example : CtlOutgoingNoNegEnergy := ctlOutgoingNoNegEnergy
example : SG35Controls := sg35Controls

/-- Post-review discrimination control (review finding L1): uniqueness of the derivative rules out
the wrong-sign, boundary-free and doubled values. -/
example :
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (79 / 121 - (-1)) 0 ∧
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (79 / 121) 0 ∧
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (2 * (79 / 121 + -1)) 0 := ctlSignNormDiscrimination

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-35 modules. -/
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

def sgMods : List Name :=
  [`SingularityLab.Geometry.SG35Spec, `SingularityLab.Geometry.SG35Chart,
    `SingularityLab.Geometry.SG35Head, `SingularityLab.Geometry.SG35Bridge,
    `SingularityLab.Geometry.SG35Ctl, `SingularityLab.Geometry.SG35CtlConsumer]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above). -/
def helperDefs : List Name :=
  [``SG35Chart.phi, ``SG35Chart.uvel, ``SG35Spec.HeadConcl, ``SG35Spec.kk]

elab "#sg35_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 6 do throwError "SG35-BIND FAIL: SG-35 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``headSecondVariation, ``head_aux),
     (``head_aux, ``SG35Chart.head_chart),
     (``headSecondVariation, ``SG35Chart.head_chart),
     (``headSecondVariation, ``LorentzMetricC2.sg35_second_var_algebra),
     (``headSecondVariation, ``LorentzMetricC2.compat_deriv),
     (``headSecondVariation, ``LorentzMetricC2.g_riem_antisymm),
     (``headSecondVariation, ``Analysis.hasDerivAt_integral_of_sDeriv),
     (``headSecondVariation, ``LorentzSpacetimeC2.contDiffAt_radialZeta),
     (``headSecondVariation, ``LorentzSpacetimeC2.rep_covDA),
     (``headSecondVariation, ``LorentzSpacetimeC2.riemA_chart),
     (``headSecondVariation, ``LorentzSpacetimeC2.maxGeo_spec),
     (``surfaceStartBridge, ``head_aux),
     (``surfaceStartBridge, ``radialSecondVariation),
     (``surfaceStartBridge, ``SG32Spec.weingartenBridge),
     (``surfaceStartBridge, ``SG32Spec.normalGeo_null),
     (``surfaceStartBridge, ``SG32Spec.gBase_ell_tan),
     (``surfaceStartBridge, ``LorentzSpacetimeC2.indexDensity_continuousOn),
     (``surfaceStartBridge, ``LorentzSpacetimeC2.radialVar_of_zero),
     (``focalSurfaceVariation, ``SG34Spec.surfaceFocalIndex),
     (``focalSurfaceVariation, ``surfaceStartBridge),
     (``focalSurfaceVariation, ``Analysis.lt_of_deriv2_pos),
     (``trappedSurfaceVariationPackage, ``SG34Spec.trappedFocalIndexPackage),
     (``trappedSurfaceVariationPackage, ``surfaceStartBridge),
     (``sg35MainRoot, ``trappedSurfaceVariationPackage),
     (``ctlSurfaceVariationConsumer, ``trappedSurfaceVariationPackage),
     (``ctlSurfaceVariationConsumer, ``SG32Spec.ctlSphereConsumer),
     (``ctlOutgoingNoNegEnergy, ``surfaceStartBridge),
     (``ctlOutgoingNoNegEnergy, ``SG34Spec.ctlOutgoingNoNegIndex),
     (``ctlBoundarySign, ``SG34Spec.chiForm_ellE),
     (``ctlSurfaceStartNumbers, ``LorentzSpacetimeC2.maxGeo_spec)]
  -- direct controls must NOT use any SG-35 general theorem
  let direct : List Name := [``ctlSurfaceStartNumbers, ``ctlFocalZeroEnergy, ``ctlOutgoingEnergy,
    ``ctlBoundarySign, ``ctlNaiveEndpoints, ``ctlJunctionMismatch, ``ctlSignNormDiscrimination]
  let general : List Name := [``headSecondVariation, ``head_aux, ``surfaceStartBridge,
    ``focalSurfaceVariation, ``trappedSurfaceVariationPackage, ``SG35Chart.head_chart]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG35-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG35-INDEP {thm} reaches {tgt}: {r}"
  let some ctlIdx := env.getModuleIdx? `SingularityLab.Geometry.SG35Ctl | throwError "no SG35Ctl"
  let ctlImports := env.header.moduleData[ctlIdx.toNat]!.imports.map (·.module)
  for m in [`SingularityLab.Geometry.SG35Bridge, `SingularityLab.Geometry.SG35Head,
      `SingularityLab.Geometry.SG35Chart] do
    let r := ctlImports.contains m
    if r then bad := bad + 1
    logInfo m!"SG35-INDEP SG35Ctl imports {m}: {r}"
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
      if m == `SingularityLab.Geometry.SG35Spec then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else
        nOther := nOther + 1
        if kind == "def" && !n.isInternalDetail then
          if helperDefs.contains n then nHelper := nHelper + 1
          else otherUserDef := otherUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG35-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG35-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 && nHelper == 4 do
    throwError "SG35-BIND FAIL"
  logInfo "SG35-BIND PASS"

#sg35_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms headSecondVariation
#print axioms surfaceStartBridge
#print axioms focalSurfaceVariation
#print axioms trappedSurfaceVariationPackage
#print axioms sg35MainRoot
#print axioms ctlSurfaceStartNumbers
#print axioms ctlFocalZeroEnergy
#print axioms ctlOutgoingEnergy
#print axioms ctlBoundarySign
#print axioms ctlNaiveEndpoints
#print axioms ctlJunctionMismatch
#print axioms ctlSurfaceVariationConsumer
#print axioms ctlOutgoingNoNegEnergy
#print axioms sg35Controls
#print axioms ctlSignNormDiscrimination

end SG35Check

end SingularityLab.Geometry
