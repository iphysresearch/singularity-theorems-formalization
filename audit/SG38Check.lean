import SingularityLab.Geometry.SG38CtlConsumer
import SingularityLab.Geometry.SG38P07

/-!
# SG-38 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each SG-38 target is closed by its production theorem, by type ascription: G27
   `FamilyDensityC2`, G28 `FamilyUniformCriterion`, G29 `NormalBaseNullFuture`, G30
   `NormalFamilyCriterion`, G31 `LongitudinalAveraging`, the root, every control of `SG38Controls`, the
   consumer `TCFamilyViaCriterion`, and the separate P-07+ search records.
2. Definitional binding (`rfl` / `Iff.rfl`): roots, constructions, premise predicate, control inputs
   and the five registered helper definitions of `SG38Ctl` unfold to the frozen vocabulary.
3. Same-object checks on the actual strict `C²` two-chart object `TwoChart.S`: the base is the actual
   normal geodesic; G27 and G29 applied to the same family/surface; the density closed form.
4. Dependency binding: the general theorems reach the frozen results they apply; the consumer reaches
   G30 but none of the direct-witness lemmas; the **direct controls** reach none of the SG-38 general
   theorems nor SG-37's general theorems; module separation (transitive imports): `SG38Ctl` does not
   import `SG38Main`/`SG38CtlConsumer`; no SG-38 P-03 module imports an SG-38 P-07+ module and
   conversely.
5. Declaration table: every constant of the six SG-38 modules with kind, line range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec modules contain no theorem, and the proof modules contain no user definition other than
   the five registered helpers.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38Check

open Set Filter Topology SG32Spec SG35Spec SG36Spec SG38Spec SG38Spec.Control SG38P07Spec

/-! ### 1. Closure of the targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : FamilyDensityC2 S := familyDensityC2 S
example (S : LorentzSpacetimeC2 E X) : FamilyUniformCriterion S := familyUniformCriterion S
example (S : LorentzSpacetimeC2 E X) : NormalBaseNullFuture S := normalBaseNullFuture S
example (S : LorentzSpacetimeC2 E X) : NormalFamilyCriterion S := normalFamilyCriterion S
example : LongitudinalAveraging := longitudinalAveraging
example (S : LorentzSpacetimeC2 E X) : SG38MainRoot S := sg38MainRoot S

example : TCSurfaceData := tcSurfaceData
example : TCFamilyClosedForm := tcFamilyClosedForm
example : TCFamilyWitness := tcFamilyWitness
example : TCZeroParamNull := tcZeroParamNull
example : TCUncorrectedSpacelike := tcUncorrectedSpacelike
example : TCReversedPast := tcReversedPast
example : TCDirectionX := tcDirectionX
example : TCCrossChart := tcCrossChart
example : SG38Controls := sg38Controls
example : TCFamilyViaCriterion := tcFamilyViaCriterion

example : PlaneWaveFamilyNotPackage := planeWaveFamilyNotPackage
example : TwoChartNotSmooth := twoChartNotSmooth
example : SG38P07Records := sg38P07Records

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG38MainRoot S ↔ FamilyDensityC2 S ∧ FamilyUniformCriterion S ∧ NormalBaseNullFuture S ∧
      NormalFamilyCriterion S ∧ LongitudinalAveraging := Iff.rfl

example : SG38Controls ↔ TCSurfaceData ∧ TCFamilyClosedForm ∧ TCFamilyWitness ∧ TCZeroParamNull ∧
    TCUncorrectedSpacelike ∧ TCReversedPast ∧ TCDirectionX ∧ TCCrossChart := Iff.rfl

example : SG38P07Records ↔ PlaneWaveFamilyNotPackage ∧ TwoChartNotSmooth := Iff.rfl

example (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (s t : ℝ) :
    famDensity S c s t = S.gA (c s) (vel (c s)) (vel (c s)) t := rfl

example (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (p : ℝ × ℝ) :
    famRead e c p = e (c p.1 p.2) := rfl

example (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (p : ℝ × ℝ) :
    famVelRead e c p = deriv (fun r => e (c p.1 r)) p.2 := rfl

example (c : ℝ → ℝ → X) (t : ℝ) :
    IsChartC2FamilyAt (E := E) c t ↔ ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source) ∧
      ContDiffAt ℝ 2 (famRead e c) (0, t) ∧ ContDiffAt ℝ 2 (famVelRead e c) (0, t) := Iff.rfl

example (u : Fin 2 → ℝ) : sigPhys u = ![-5 / 4 - u 1 ^ 2 / 4, u 0, -5 / 4 + u 1 ^ 2 / 4, u 1] := rfl
example (u : Fin 2 → ℝ) : sigTC u = TwoChart.H.symm (sigPhys u) := rfl
example (u : Fin 2 → ℝ) : ellTC u = ![1 + u 1 ^ 2 / 4, 0, 1 - u 1 ^ 2 / 4, -u 1] := rfl
example (t : ℝ) : gamTC t = TwoChart.H.symm ![-5 / 4 + t, 0, -5 / 4 + t, 0] := rfl
example (t : ℝ) : phiTC t = (1 - 2 * t / 5) ^ 3 := rfl
example (t : ℝ) : nuTC t =
    ((1 - 2 * t / 5) ^ 3 - 1 + 18 / 25 * (1 - (1 - 2 * t / 5) ^ 5) + 14 / 125 * t) / 2 := rfl
example (ν : ℝ → ℝ) (s t : ℝ) : famPhys ν s t =
    ![-5 / 4 + t - phiTC t * s ^ 2 / 4 + s ^ 2 * ν t / 2, 0,
      -5 / 4 + t + phiTC t * s ^ 2 / 4 - s ^ 2 * ν t / 2, phiTC t * s] := rfl
example (ν : ℝ → ℝ) (s t : ℝ) : famTC ν s t = TwoChart.H.symm (famPhys ν s t) := rfl
example (s : ℝ) : revTC s = fun r => famTC nuTC s (5 / 2 - r) := rfl
example (s t : ℝ) : famXTC s t = TwoChart.H.symm ![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0] :=
  rfl
-- the five registered helper definitions of `SG38Ctl`
example (p q s : ℝ) : famVelOf p q s =
    ![1 - p * s ^ 2 / 4 + s ^ 2 * q / 2, 0, 1 + p * s ^ 2 / 4 - s ^ 2 * q / 2, p * s] := rfl
example (t : ℝ) : phiD t = -(6 / 5) * (1 - 2 * t / 5) ^ 2 := rfl
example (t : ℝ) : nuD t =
    (-(6 / 5) * (1 - 2 * t / 5) ^ 2 + 36 / 25 * (1 - 2 * t / 5) ^ 4 + 14 / 125) / 2 := rfl
example (q : ℝ → ℝ) (s t : ℝ) : famVel q s t = famVelOf (phiD t) (q t) s := rfl
example (t : ℝ) : phiAnti t = phiTC t - (18 / 25) * (1 - 2 * t / 5) ^ 5 := rfl

end Closure

/-! ### 3. Same-object checks (actual strict `C²` two-chart object) -/

example (t : ℝ) : normalGeo TwoChart.S sigTC ellTC 0 t = gamTC t := nullNormalData_sigTC.2.2.2.2 t

example (t : ℝ) : famTC nuTC 0 t = gamTC t := famTC_base nuTC t

example (s : ℝ) : famTC nuTC s 0 = sigTC (0 + s • uStd 1) := famTC_start nuTC nuTC_zero s

example (s t : ℝ) : famDensity TwoChart.S (famTC nuTC) s t = -(14 / 125) * s ^ 2 :=
  famDensity_nuTC s t

/-- G27 applied to the same actual family at every base point. -/
example (t : ℝ) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => famDensity TwoChart.S (famTC nuTC) p.1 p.2) (0, t) :=
  familyDensityC2 TwoChart.S (famTC nuTC) t (chartC2_famTC t)

/-- G29 applied to the same surface: the base is null on its whole domain and future at `0`. -/
example (t : ℝ) : TwoChart.S.gA (normalGeo TwoChart.S sigTC ellTC 0)
    (vel (normalGeo TwoChart.S sigTC ellTC 0)) (vel (normalGeo TwoChart.S sigTC ellTC 0)) t = 0 :=
  (normalBaseNullFuture TwoChart.S 2 sigTC ellTC 0 nullNormal_sigTC).1 t
    (by rw [tcSurfaceData.2.2.2.2.1]; exact mem_univ t)

example : TwoChart.S.IsFutureVecC2 (normalGeo TwoChart.S sigTC ellTC 0 0)
    (vel (normalGeo TwoChart.S sigTC ellTC 0) 0) :=
  (normalBaseNullFuture TwoChart.S 2 sigTC ellTC 0 nullNormal_sigTC).2 tcSurfaceData.2.2.1

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-38 modules. -/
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
  [`SingularityLab.Geometry.SG38Spec, `SingularityLab.Geometry.SG38Ctl,
    `SingularityLab.Geometry.SG38Main, `SingularityLab.Geometry.SG38CtlConsumer,
    `SingularityLab.Geometry.SG38P07Spec, `SingularityLab.Geometry.SG38P07]

def specMods : List Name :=
  [`SingularityLab.Geometry.SG38Spec, `SingularityLab.Geometry.SG38P07Spec]

def p03Mods : List Name :=
  [`SingularityLab.Geometry.SG38Spec, `SingularityLab.Geometry.SG38Ctl,
    `SingularityLab.Geometry.SG38Main, `SingularityLab.Geometry.SG38CtlConsumer]

def p07Mods : List Name :=
  [`SingularityLab.Geometry.SG38P07Spec, `SingularityLab.Geometry.SG38P07]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above). -/
def helperDefs : List Name :=
  [``SG38Spec.Control.famVelOf, ``SG38Spec.Control.phiD, ``SG38Spec.Control.nuD,
    ``SG38Spec.Control.famVel, ``SG38Spec.Control.phiAnti]

elab "#sg38_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 6 do throwError "SG38-BIND FAIL: SG-38 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``SG38Spec.famDensity_eq_chart, ``LorentzSpacetimeC2.gA_vel_chart),
     (``SG38Spec.famDensity_eq_chart, ``curveDiffAt_of_chart),
     (``SG38Spec.famDensity_eq_chart, ``SG38Spec.slice_continuousAt),
     (``SG38Spec.slice_c1, ``contDiffAt_pref_of_chart),
     (``SG38Spec.famDensity_contDiffAt_of_chart, ``SG38Spec.famDensity_eq_chart),
     (``SG38Spec.famDensity_contDiffAt_of_chart, ``LorentzMetricC2.c2),
     (``SG38Spec.familyDensityC2, ``SG38Spec.famDensity_contDiffAt_of_chart),
     (``SG38Spec.familyUniformCriterion, ``SG37Spec.uniformSecondOrderSign),
     (``SG38Spec.familyUniformCriterion, ``SG38Spec.familyDensityC2),
     (``SG38Spec.familyUniformCriterion, ``SG38Spec.famDensity_contDiffAt_of_chart),
     (``SG38Spec.familyUniformCriterion, ``SG38Spec.slice_c1),
     (``SG38Spec.familyUniformCriterion, ``SG35Chart.exists_box),
     (``SG38Spec.familyUniformCriterion, ``SG37Spec.chordTimelikeOfDensity),
     (``SG38Spec.familyUniformCriterion, ``LorentzSpacetimeC2.isFutureVecC2_iff_chart),
     (``SG38Spec.familyUniformCriterion, ``deriv_chart),
     (``SG38Spec.familyUniformCriterion, ``LorentzSpacetimeC2.timeField_cont),
     (``SG38Spec.normalBaseNullFuture, ``LorentzSpacetimeC2.maxGeo_spec),
     (``SG38Spec.normalBaseNullFuture, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const),
     (``SG38Spec.normalFamilyCriterion, ``SG38Spec.normalBaseNullFuture),
     (``SG38Spec.normalFamilyCriterion, ``SG38Spec.familyUniformCriterion),
     (``SG38Spec.longitudinalAveraging, ``intervalIntegral.integral_eq_sub_of_hasDerivAt),
     (``SG38Spec.longitudinalAveraging, ``Continuous.integral_hasStrictDerivAt),
     (``SG38Spec.sg38MainRoot, ``SG38Spec.normalFamilyCriterion),
     (``SG38Spec.sg38MainRoot, ``SG38Spec.longitudinalAveraging),
     (``SG38Spec.Control.tcFamilyViaCriterion, ``SG38Spec.normalFamilyCriterion),
     (``SG38Spec.Control.tcFamilyViaCriterion, ``SG38Spec.Control.chartC2_famTC),
     (``SG38Spec.Control.tcFamilyViaCriterion, ``SG38Spec.Control.tcSurfaceData),
     (``SG38Spec.Control.tcFamilyViaCriterion, ``SG38Spec.Control.famDensity_nuTC),
     (``SG38Spec.Control.tcFamilyWitness, ``SG38Spec.Control.future_famTC_nu),
     (``SG38Spec.Control.tcFamilyWitness, ``SG38Spec.Control.energy_nuTC),
     (``SG38Spec.Control.tcFamilyWitness, ``SG38Spec.Control.nullNormalData_sigTC),
     (``SG38Spec.Control.nullNormalData_sigTC, ``SG38Spec.Control.shiftLine_isSpacetimeGeodesic),
     (``SG38Spec.Control.nullNormalData_sigTC, ``LorentzSpacetimeC2.maxGeo_spec),
     (``SG38Spec.Control.tcSurfaceData, ``SG38Spec.Control.isFuture_physCurve),
     (``SG38Spec.Control.famDensity_famTC, ``SG38Spec.Control.gA_physCurve),
     (``SG38Spec.Control.gA_physCurve, ``TwoChart.gA_physField),
     (``SG38Spec.Control.tcReversedPast, ``SG38Spec.Control.isFuture_physCurve),
     (``SG38Spec.Control.tcCrossChart, ``SG38Spec.Control.nullNormalData_sigTC),
     (``SG38P07Spec.planeWaveFamilyNotPackage, ``P07PlusSpec.p07Plus_planeWave_elimination),
     (``SG38P07Spec.twoChartNotSmooth, ``StrictC2.not_contDiffOn_three_g)]
  -- direct controls must NOT use the general SG-38 theorems nor SG-37's general theorems
  let direct : List Name := [``SG38Spec.Control.tcSurfaceData,
    ``SG38Spec.Control.tcFamilyClosedForm, ``SG38Spec.Control.tcFamilyWitness,
    ``SG38Spec.Control.tcZeroParamNull, ``SG38Spec.Control.tcUncorrectedSpacelike,
    ``SG38Spec.Control.tcReversedPast, ``SG38Spec.Control.tcDirectionX,
    ``SG38Spec.Control.tcCrossChart, ``SG38Spec.Control.sg38Controls]
  let general : List Name := [``SG38Spec.familyDensityC2,
    ``SG38Spec.famDensity_contDiffAt_of_chart, ``SG38Spec.familyUniformCriterion,
    ``SG38Spec.normalBaseNullFuture, ``SG38Spec.normalFamilyCriterion,
    ``SG38Spec.longitudinalAveraging, ``SG38Spec.sg38MainRoot, ``SG37Spec.chordUniformCriterion,
    ``SG37Spec.chordTimelikeOfDensity, ``SG37Spec.uniformSecondOrderSign]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG38-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG38-INDEP {thm} reaches {tgt}: {r}"
  -- the consumer reaches G30 but not the direct-witness lemmas (the two routes are separate)
  for tgt in [``SG38Spec.Control.tcFamilyWitness, ``SG38Spec.Control.future_famTC_nu,
      ``SG38Spec.Control.energy_nuTC, ``SG38Spec.Control.c1_famTC_nu] do
    let r := (reach env inSG ``SG38Spec.Control.tcFamilyViaCriterion).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG38-INDEP {``SG38Spec.Control.tcFamilyViaCriterion} reaches {tgt}: {r}"
  -- module separation through transitive imports
  let ctlClosure := importClosure env `SingularityLab.Geometry.SG38Ctl
  for m in [`SingularityLab.Geometry.SG38Main, `SingularityLab.Geometry.SG38CtlConsumer] do
    let r := ctlClosure.contains m
    if r then bad := bad + 1
    logInfo m!"SG38-INDEP SG38Ctl imports* {m}: {r}"
  for a in p03Mods do
    let cl := importClosure env a
    for m in p07Mods do
      let r := cl.contains m
      if r then bad := bad + 1
      logInfo m!"SG38-INDEP {a} imports* {m}: {r}"
  for a in p07Mods do
    let cl := importClosure env a
    for m in p03Mods do
      let r := cl.contains m
      if r then bad := bad + 1
      logInfo m!"SG38-INDEP {a} imports* {m}: {r}"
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
      logInfo (s!"SG38-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG38-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 && nHelper == 5 do
    throwError "SG38-BIND FAIL"
  logInfo "SG38-BIND PASS"

#sg38_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms SG38Spec.familyDensityC2
#print axioms SG38Spec.famDensity_contDiffAt_of_chart
#print axioms SG38Spec.familyUniformCriterion
#print axioms SG38Spec.normalBaseNullFuture
#print axioms SG38Spec.normalFamilyCriterion
#print axioms SG38Spec.longitudinalAveraging
#print axioms SG38Spec.sg38MainRoot
#print axioms SG38Spec.Control.tcSurfaceData
#print axioms SG38Spec.Control.tcFamilyClosedForm
#print axioms SG38Spec.Control.tcFamilyWitness
#print axioms SG38Spec.Control.tcZeroParamNull
#print axioms SG38Spec.Control.tcUncorrectedSpacelike
#print axioms SG38Spec.Control.tcReversedPast
#print axioms SG38Spec.Control.tcDirectionX
#print axioms SG38Spec.Control.tcCrossChart
#print axioms SG38Spec.Control.sg38Controls
#print axioms SG38Spec.Control.tcFamilyViaCriterion
#print axioms SG38P07Spec.planeWaveFamilyNotPackage
#print axioms SG38P07Spec.twoChartNotSmooth
#print axioms SG38P07Spec.sg38P07Records

end SG38Check

end SingularityLab.Geometry
