import SingularityLab.Geometry.SG36MainB
import SingularityLab.Geometry.SG36MainC
import SingularityLab.Geometry.SG36CtlConsumer

/-!
# SG-36 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each **proved** SG-36 target is closed by its production theorem, by type ascription: the C1b
   corrected targets (`CorrectionWeightedAverageC`, `ChordRegularC`, `ChordTimelikeOfDensityC`), the
   general sign lemma `FutureSignPersists`, and the controls (`SurfaceStartObstruction`,
   `ChordClosedForm`, `ChordConnectionWitness`, `SG36Controls`).
   The C1 statements `CorrectionWeightedAverage`, `ChordRegular`, `ChordTimelikeOfDensity` are
   **not** claimed: they are recorded in `SG36SpecB` as corrected because they are not provable as
   stated (missing fixed-end / chart-source / moving-chart-continuity hypotheses).
2. Definitional binding (`rfl` / `Iff.rfl`): `SG36MainRoot` is exactly the conjunction of the three
   C1b targets; `SG36Controls` is exactly the obstruction and the closed form; the constructions
   `chordRead`, `chordPoint`, `chordSlice`, `chordVel`, `chordEnergy`, `cUp`, `cVel` unfold to the
   frozen vocabulary (`chartAt`, `surfRead`, `normalGeo`, `curveEnergyC2`).
3. Same-object checks: the witness's `chordPoint` is the `chordRead` chord read in the identity
   chart (`chordPoint_smink`); its slice velocity is `cVel` (`vel_chordSlice`) and its pointwise
   mass is `(√(1−s²) − 1)/2` (`cVel_eta`).
4. Dependency binding: the proof terms reach the frozen general theorems they apply
   (`CorrectionWeightedAverageC` reaches `integral_c_sub`; `chordTimelikeOfDensityC` reaches
   `futureSignPersists` and `pos_of_perp_timelike`; the impossibility reaches `corrEnergyUniform`
   and `correctionWeightedAverageC`); the **direct controls** (`surfaceStartObstruction`,
   `chordClosedForm`, and the Minkowski witness) do not reach the general C1b theorems, and
   `SG36Ctl` imports no SG-36 proof module.
5. Declaration table: every constant of the six SG-36 modules with kind, line range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec modules contain no theorem, and other modules contain no user definition outside the
   registered helper definitions.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Check

open Set Filter Topology MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec
open Minkowski (E4 ev)

/-! ### 1. Closure of the proved targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example : FutureSignPersists := futureSignPersists
example (S : LorentzSpacetimeC2 E X) : CorrectionWeightedAverageC S := correctionWeightedAverageC S
example (S : LorentzSpacetimeC2 E X) : ChordRegularC S := chordRegularC S
example (S : LorentzSpacetimeC2 E X) : ChordTimelikeOfDensityC S := chordTimelikeOfDensityC S
example (S : LorentzSpacetimeC2 E X) : SG36MainRoot S := sg36MainRoot S
example (S : LorentzSpacetimeC2 E X) : CorrectionImpossibility S := correctionImpossibility S
example (S : LorentzSpacetimeC2 E X) : CorrectionRouteIndexNonpos S :=
  correctionRouteIndexNonpos S
example (S : LorentzSpacetimeC2 E X) : SG36MainRootC S := sg36MainRootC S
example (S : LorentzSpacetimeC2 E X) :
    SG36MainRootC S ↔ SG36MainRoot S ∧ CorrectionImpossibility S ∧ CorrectionRouteIndexNonpos S :=
  Iff.rfl
example : ¬ (∃ (Z₁ Z₂ : ℝ → E4) (c₁ c₂ : ℝ),
      C1Along (normalGeo Smink sphS ellIn 0) Z₁ (normalDom Smink sphS ellIn 0) ∧
      C1Along (normalGeo Smink sphS ellIn 0) Z₂ (normalDom Smink sphS ellIn 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Smink.corrDensity (normalGeo Smink sphS ellIn 0) ctlV₁ Z₁ t = c₁) ∧
      (∀ t ∈ Icc (1:ℝ) 2,
        Smink.corrDensity (normalGeo Smink sphS ellIn 0) ctlV₂ Z₂ t = c₂) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
        Smink.corrEnergy (normalGeo Smink sphS ellIn 0) ctlV₁ Z₁ s t < 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc (1:ℝ) 2,
        Smink.corrEnergy (normalGeo Smink sphS ellIn 0) ctlV₂ Z₂ s t < 0) ∧
      Smink.corrPrim (normalGeo Smink sphS ellIn 0) ctlV₂ c₂
        (Smink.corrPrim (normalGeo Smink sphS ellIn 0) ctlV₁ c₁ 0 0 1) 1 2 = 0) :=
  surfaceStartObstruction_impossibility

example : SurfaceStartObstruction := surfaceStartObstruction
example : ChordClosedForm := chordClosedForm
example : ChordConnectionWitness := chordConnectionWitness
example : SG36Controls := sg36Controls

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG36MainRoot S ↔ CorrectionWeightedAverageC S ∧ ChordRegularC S ∧
      ChordTimelikeOfDensityC S := Iff.rfl

example : SG36Controls ↔ SurfaceStartObstruction ∧ ChordClosedForm := Iff.rfl

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    chordRead S σ ℓ u₀ w b s t = surfRead σ u₀ (u₀ + s • w) +
      (t / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w)) := rfl

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    chordPoint S σ ℓ u₀ w b s t =
      (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s t) := rfl

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s : ℝ) :
    chordVel S σ ℓ u₀ w b s =
      (1 / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w)) := rfl

example (s : ℝ) : cBase s = ![0, s, 0, Real.sqrt (1 - s ^ 2)] := rfl

example (s : ℝ) : cUp s =
    fun t => cBase s + t • cHalf s := rfl

/-! ### 3. Same-object checks -/

example (s t : ℝ) :
    chordPoint Smink sphS ellIn 0 (uStd 0) 2 s t = cUp s t :=
  chordPoint_smink s t

example (s t : ℝ) :
    vel (E := E4) (cUp s) t = cVel s :=
  vel_chordSlice s t

example (s : ℝ) (hs : |s| < 1) :
    Minkowski.eta (cVel s) (cVel s) =
      (Real.sqrt (1 - s ^ 2) - 1) / 2 := cVel_eta s hs

example (s : ℝ) : Minkowski.eta (ev 0 : E4) (cVel s) < 0 := cVel_future s

end Closure

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-36 modules. -/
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
  [`SingularityLab.Geometry.SG36Spec, `SingularityLab.Geometry.SG36SpecB,
    `SingularityLab.Geometry.SG36SpecC, `SingularityLab.Geometry.SG36Ctl,
    `SingularityLab.Geometry.SG36Main, `SingularityLab.Geometry.SG36MainB,
    `SingularityLab.Geometry.SG36MainC, `SingularityLab.Geometry.SG36CtlConsumer]

def specMods : List Name :=
  [`SingularityLab.Geometry.SG36Spec, `SingularityLab.Geometry.SG36SpecB,
    `SingularityLab.Geometry.SG36SpecC]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above). -/
def helperDefs : List Name :=
  [``spVel, ``cBase, ``cHalf,
    ``cUp, ``cVel, ``SG36Spec.SG36MainRoot, ``SG36Spec.SG36MainRootC]

elab "#sg36_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 8 do throwError "SG36-BIND FAIL: SG-36 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``correctionWeightedAverageC, ``LorentzSpacetimeC2.integral_c_sub),
     (``correctionWeightedAverageC, ``LorentzSpacetimeC2.corrPrim),
     (``correctionWeightedAverageC, ``LorentzSpacetimeC2.indexForm),
     (``correctionWeightedAverageC, ``LorentzSpacetimeC2.corrPrim),
     (``chordRegularC, ``chordRead_hasDerivAt),
     (``chordRegularC, ``chordRead_contDiffAt),
     (``chordRegularC, ``contDiffAt_pref_of_chart),
     (``chordTimelikeOfDensityC, ``futureSignPersists),
     (``chordTimelikeOfDensityC, ``IsLorentzian.pos_of_perp_timelike),
     (``chordTimelikeOfDensityC, ``LorentzSpacetimeC2.timeField_timelike),
     (``sg36MainRoot, ``correctionWeightedAverageC),
     (``sg36MainRoot, ``chordRegularC),
     (``sg36MainRoot, ``chordTimelikeOfDensityC),
     (``chordConnectionWitness, ``chordPoint_smink),
     (``chordConnectionWitness, ``cVel_eta),
     (``chordConnectionWitness, ``cVel_future),
     (``chordConnectionWitness, ``chordStart_smink),
     (``chordConnectionWitness, ``chordEnd_smink'),
     (``chordConnectionWitness, ``SG36Spec.futureVec_smink),
     (``correctionImpossibility, ``LorentzSpacetimeC2.corrEnergyUniform),
     (``correctionImpossibility, ``LorentzSpacetimeC2.corrDensity),
     (``correctionRouteIndexNonpos, ``correctionImpossibility),
     (``correctionRouteIndexNonpos, ``correctionWeightedAverageC),
     (``sg36MainRootC, ``correctionImpossibility),
     (``sg36MainRootC, ``correctionRouteIndexNonpos),
     (``surfaceStartObstruction_impossibility, ``correctionRouteIndexNonpos),
     (``surfaceStartObstruction_impossibility, ``smink_broken_screen),
     (``surfaceStartObstruction_impossibility, ``smink_normal_null),
     (``surfaceStartObstruction_impossibility, ``SG35Spec.ctlBoundarySign),
     (``surfaceStartObstruction, ``SG35Spec.ctlSurfaceStartNumbers),
     (``surfaceStartObstruction, ``surfStart_spacelike_at),
     (``surfaceStartObstruction, ``SG35Spec.ctlBoundarySign),
     (``surfStart_spacelike_at, ``SG35Spec.ctlV₂_eq),
     (``surfStart_spacelike_at, ``SG35Spec.surfStartVar_smink)]
  -- direct controls and the witness must NOT use the general C1b theorems
  let direct : List Name := [``surfaceStartObstruction, ``chordClosedForm,
    ``chordConnectionWitness, ``sg36Controls]
  let general : List Name := [``correctionWeightedAverageC, ``chordRegularC,
    ``chordTimelikeOfDensityC, ``chordRead_hasDerivAt, ``chordRead_contDiffAt,
    ``correctionImpossibility, ``correctionRouteIndexNonpos]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG36-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG36-INDEP {thm} reaches {tgt}: {r}"
  let some ctlIdx := env.getModuleIdx? `SingularityLab.Geometry.SG36Ctl
    | throwError "no SG36Ctl"
  let ctlImports := env.header.moduleData[ctlIdx.toNat]!.imports.map (·.module)
  for m in [`SingularityLab.Geometry.SG36Main, `SingularityLab.Geometry.SG36MainB,
      `SingularityLab.Geometry.SG36MainC, `SingularityLab.Geometry.SG36CtlConsumer] do
    let r := ctlImports.contains m
    if r then bad := bad + 1
    logInfo m!"SG36-INDEP SG36Ctl imports {m}: {r}"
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
      logInfo (s!"SG36-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG36-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 && nHelper == 7 do
    throwError "SG36-BIND FAIL"
  logInfo "SG36-BIND PASS"

#sg36_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms futureSignPersists
#print axioms correctionWeightedAverageC
#print axioms chordRegularC
#print axioms chordTimelikeOfDensityC
#print axioms sg36MainRoot
#print axioms surfaceStartObstruction
#print axioms chordClosedForm
#print axioms chordConnectionWitness
#print axioms sg36Controls
#print axioms correctionImpossibility
#print axioms correctionRouteIndexNonpos
#print axioms surfaceStartObstruction_impossibility
#print axioms sg36MainRootC

end SG36Check

end SingularityLab.Geometry
