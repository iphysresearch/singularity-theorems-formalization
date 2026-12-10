import SingularityLab.Geometry.SG37Main
import SingularityLab.Geometry.SG37CtlConsumer
import SingularityLab.Geometry.SG37CtlB

/-!
# SG-37 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each SG-37 target is closed by its production theorem, by type ascription: G22 (SG-36's original
   C1 statement `ChordTimelikeOfDensity`), G23 `UniformSecondOrderSign`, G24
   `ChordDensityBinding`, G25 `ChordDensityC2`, G26 `ChordUniformCriterion`, the root, every
   control and negative control of `SG37Controls`, the C1b curvature-decisive control
   `PWDefocusFlip`, the consumer `PWChordViaCriterion`, and the N4 consequence `nuF_not_jointC2`.
2. Definitional binding (`rfl` / `Iff.rfl`): `SG37MainRoot`, `SG37Controls`, `chordDensity`,
   `chordTimePair`, the control inputs and the helper definitions `cA`, `cV` unfold to the frozen
   vocabulary.
3. Same-object checks on the actual curved object `Spw`: the chord slice is `cA s + t • cV 2 s`;
   its velocity is `cV 2 s`; its actual velocity norm is `s²(1/4 − 1/2 − (1 − t/2)²)`; the general
   binding G24 applied to the same slice returns the same `chordDensity`; `γ(t) = (t,0,0,0)`.
4. Dependency binding: the general theorems reach the frozen results they apply; the consumer reaches
   G26 but none of the direct-witness lemmas (`pwChordWitness`, `future_chordSlice_PW`, `energy_PW`);
   the **direct controls** (incl. `pwDefocusFlip`) reach none of the SG-37 general theorems nor
   SG-36's `chordTimelikeOfDensityC`/`chordRegularC`, and neither `SG37Ctl` nor `SG37CtlB` imports an
   SG-37 general proof module.
5. Declaration table: every constant of the six SG-37 modules with kind, line range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec modules contain no theorem, and the proof modules contain no user definition other than
   the two registered helpers `cA`, `cV`.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Check

open Set Filter Topology SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec SG37Spec PlaneWave
open Minkowski (E4 ev)

/-! ### 1. Closure of the targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : ChordTimelikeOfDensity S := chordTimelikeOfDensity S
example : UniformSecondOrderSign := uniformSecondOrderSign
example (S : LorentzSpacetimeC2 E X) : ChordDensityBinding S := chordDensityBinding S
example (S : LorentzSpacetimeC2 E X) : ChordDensityC2 S := chordDensityC2 S
example (S : LorentzSpacetimeC2 E X) : ChordUniformCriterion S := chordUniformCriterion S
example (S : LorentzSpacetimeC2 E X) : SG37MainRoot S := sg37MainRoot S

example : PWSurfaceData := pwSurfaceData
example : PWChordClosedForm := pwChordClosedForm
example : PWChordWitness := pwChordWitness
example : PWChordEnergy := pwChordEnergy
example : PWZeroParamNull := pwZeroParamNull
example : PWReversedPast := pwReversedPast
example : PWNegEnergySpacelike := pwNegEnergySpacelike
example : PWFocalBoundary := pwFocalBoundary
example : NoUniformRemainder := noUniformRemainder
example : PWEndpointFree := pwEndpointFree
example : PWBrokenSplice := pwBrokenSplice
example : SG37Controls := sg37Controls
example : PWChordViaCriterion := pwChordViaCriterion
example : PWDefocusFlip := pwDefocusFlip
example : ¬ ContDiffAt ℝ 2 (fun p : ℝ × ℝ => nuF p.1 p.2) (0, 0) := nuF_not_jointC2

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG37MainRoot S ↔ ChordTimelikeOfDensity S ∧ UniformSecondOrderSign ∧ ChordDensityBinding S ∧
      ChordDensityC2 S ∧ ChordUniformCriterion S := Iff.rfl

example : SG37Controls ↔ PWSurfaceData ∧ PWChordClosedForm ∧ PWChordWitness ∧ PWChordEnergy ∧
    PWZeroParamNull ∧ PWReversedPast ∧ PWNegEnergySpacelike ∧ PWFocalBoundary ∧
    NoUniformRemainder ∧ PWEndpointFree ∧ PWBrokenSplice := Iff.rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    chordDensity S σ ℓ u₀ w b s t =
      (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b s t) (chordVel S σ ℓ u₀ w b s)
        (chordVel S σ ℓ u₀ w b s) := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    chordTimePair S σ ℓ u₀ w b s t =
      (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b s t)
        (S.timeField (chartAt E (σ u₀)) (chart_mem_atlas E (σ u₀)) (chordRead S σ ℓ u₀ w b s t))
        (chordVel S σ ℓ u₀ w b s) := rfl

example (u : Fin 2 → ℝ) : sigPW u = ![0, -(u 0 ^ 2 + u 1 ^ 2) / 2, u 0, u 1] := rfl
example (u : Fin 2 → ℝ) : ellPW u = ![1, 0, -u 0, -u 1] := rfl
example (s : ℝ) : cA s = ![0, -(s ^ 2 / 2), s, 0] := rfl
example (b s : ℝ) : cV b s = ![1, s ^ 2 / (2 * b), -(s / b), 0] := rfl
example (s : ℝ) : revSlice s = fun r => chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s (2 - r) :=
  rfl
example (s t : ℝ) : nuF s t = if t = 0 then -s ^ 2 else s ^ 2 * (s ^ 2 - t) := rfl

/-! ### 3. Same-object checks (actual curved `Spw`) -/

example (t : ℝ) : normalGeo SG23Spec.Spw sigPW ellPW 0 t = ![t, 0, 0, 0] := normalGeo_PW t

example (s t : ℝ) : chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t = cA s + t • cV 2 s :=
  chordSlice_apply_PW two_ne_zero s t

example (s t : ℝ) : vel (E := E4) (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s) t = cV 2 s :=
  vel_chordSlice_PW two_ne_zero s t

example (s t : ℝ) :
    SG23Spec.Spw.gA (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s))
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s)) t =
      s ^ 2 * (1 / 2 ^ 2 - 1 / 2 - (1 - t / 2) ^ 2) := gA_chordSlice_PW two_ne_zero s t

/-- G24 applied to the same actual slice returns the fixed-chart `chordDensity`. -/
example (s t : ℝ) :
    SG23Spec.Spw.gA (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s))
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s)) t =
      chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t :=
  (chordDensityBinding SG23Spec.Spw 2 sigPW ellPW 0 (uStd 0) 2 s t (chartAt_target_E4 _ _)).1

example (s t : ℝ) : SG23Spec.Spw.IsFutureVecC2 (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t)
    (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s) t) := future_chordSlice_PW two_pos s t

example : IsNullNormalSurfaceAt SG23Spec.Spw sigPW ellPW 0 := nullNormal_PW

end Closure

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-37 modules. -/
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
  [`SingularityLab.Geometry.SG37Spec, `SingularityLab.Geometry.SG37Ctl,
    `SingularityLab.Geometry.SG37Main, `SingularityLab.Geometry.SG37CtlConsumer,
    `SingularityLab.Geometry.SG37SpecB, `SingularityLab.Geometry.SG37CtlB]

def specMods : List Name := [`SingularityLab.Geometry.SG37Spec, `SingularityLab.Geometry.SG37SpecB]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above). -/
def helperDefs : List Name := [``SG37Spec.cA, ``SG37Spec.cV]

elab "#sg37_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 6 do throwError "SG37-BIND FAIL: SG-37 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``SG37Spec.future_locally_const, ``LorentzSpacetimeC2.isFutureVecC2_iff_chart),
     (``SG37Spec.future_locally_const, ``deriv_chart),
     (``SG37Spec.future_locally_const, ``IsLorentzian.pos_of_perp_timelike),
     (``SG37Spec.future_locally_const, ``LorentzSpacetimeC2.timeField_cont),
     (``SG37Spec.chordTimelikeOfDensity, ``SG37Spec.future_locally_const),
     (``SG37Spec.chordTimelikeOfDensity, ``futureSignPersists),
     (``SG37Spec.uniformSecondOrderSign, ``SG35Chart.exists_box),
     (``SG37Spec.uniformSecondOrderSign, ``exists_hasDerivAt_eq_slope),
     (``SG37Spec.uniformSecondOrderSign, ``ContDiffOn.fderiv_of_isOpen),
     (``SG37Spec.chordSlice_chart, ``chordRead_hasDerivAt),
     (``SG37Spec.chordSlice_chart, ``chordRead_contDiffAt),
     (``SG37Spec.chordSlice_chart, ``contDiffAt_pref_of_chart),
     (``SG37Spec.chordDensityBinding, ``SG37Spec.chordSlice_chart),
     (``SG37Spec.chordDensityBinding, ``LorentzSpacetimeC2.gA_vel_chart),
     (``SG37Spec.chordDensityBinding, ``LorentzSpacetimeC2.isFutureVecC2_iff_chart),
     (``SG37Spec.chordDensityC2, ``SG37Spec.chordRead_joint),
     (``SG37Spec.chordDensityC2, ``SG37Spec.surfLine_contDiffAt),
     (``SG37Spec.chordDensityC2, ``LorentzMetricC2.c2),
     (``SG37Spec.chordUniformCriterion, ``SG37Spec.uniformSecondOrderSign),
     (``SG37Spec.chordUniformCriterion, ``SG37Spec.chordDensityC2),
     (``SG37Spec.chordUniformCriterion, ``SG37Spec.chordDensityBinding),
     (``SG37Spec.chordUniformCriterion, ``SG37Spec.chordTimelikeOfDensity),
     (``SG37Spec.chordUniformCriterion, ``SG35Chart.exists_box),
     (``SG37Spec.chordUniformCriterion, ``LorentzSpacetimeC2.timeField_cont),
     (``SG37Spec.sg37MainRoot, ``SG37Spec.chordUniformCriterion),
     (``SG37Spec.sg37MainRoot, ``SG37Spec.chordTimelikeOfDensity),
     (``SG37Spec.pwChordViaCriterion, ``SG37Spec.chordUniformCriterion),
     (``SG37Spec.pwChordViaCriterion, ``SG37Spec.nullNormal_PW),
     (``SG37Spec.pwChordViaCriterion, ``SG37Spec.deriv2_sq_mul),
     (``SG37Spec.nuF_not_jointC2, ``SG37Spec.uniformSecondOrderSign),
     (``SG37Spec.nuF_not_jointC2, ``SG37Spec.noUniformRemainder),
     (``SG37Spec.pwChordWitness, ``SG37Spec.gA_chordSlice_PW),
     (``SG37Spec.pwChordWitness, ``SG37Spec.future_chordSlice_PW),
     (``SG37Spec.pwChordWitness, ``SG37Spec.energy_PW),
     (``SG37Spec.pwSurfaceData, ``SG37Spec.normal_PW),
     (``SG37Spec.pwSurfaceData, ``PlaneWave.riemA_gamN),
     (``SG37Spec.pwSurfaceData, ``SG31Spec.ctl_ricA_gamN),
     (``SG37Spec.normal_PW, ``PlaneWave.gamN_geo_pw),
     (``SG37Spec.pwReversedPast, ``SG37Spec.vel_revSlice),
     (``SG37Spec.pwReversedPast, ``PlaneWave.isFutureVecC2_pw),
     (``SG37Spec.pwDefocusFlip, ``SG37Spec.nullNormal_neg),
     (``SG37Spec.pwDefocusFlip, ``SG37Spec.gA_chordSlice_neg),
     (``SG37Spec.pwDefocusFlip, ``PlaneWave.ricA_gamN),
     (``SG37Spec.normal_neg, ``SG37Spec.gamN_geo_neg)]
  -- direct controls must NOT use the general SG-37 theorems nor SG-36's general chord theorems
  let direct : List Name := [``SG37Spec.pwSurfaceData, ``SG37Spec.pwChordClosedForm,
    ``SG37Spec.pwChordWitness, ``SG37Spec.pwChordEnergy, ``SG37Spec.pwZeroParamNull,
    ``SG37Spec.pwReversedPast, ``SG37Spec.pwNegEnergySpacelike, ``SG37Spec.pwFocalBoundary,
    ``SG37Spec.noUniformRemainder, ``SG37Spec.pwEndpointFree, ``SG37Spec.pwBrokenSplice,
    ``SG37Spec.sg37Controls, ``SG37Spec.pwDefocusFlip]
  let general : List Name := [``SG37Spec.chordTimelikeOfDensity, ``SG37Spec.future_locally_const,
    ``SG37Spec.uniformSecondOrderSign, ``SG37Spec.chordDensityBinding, ``SG37Spec.chordDensityC2,
    ``SG37Spec.chordUniformCriterion, ``SG37Spec.chordSlice_chart, ``chordTimelikeOfDensityC,
    ``chordRegularC]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG37-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG37-INDEP {thm} reaches {tgt}: {r}"
  -- the consumer reaches G26 but not the direct-witness lemmas (the two routes are separate)
  for tgt in [``SG37Spec.pwChordWitness, ``SG37Spec.future_chordSlice_PW, ``SG37Spec.energy_PW] do
    let r := (reach env inSG ``SG37Spec.pwChordViaCriterion).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG37-INDEP {``SG37Spec.pwChordViaCriterion} reaches {tgt}: {r}"
  for (cm, cn) in [(`SingularityLab.Geometry.SG37Ctl, "SG37Ctl"),
      (`SingularityLab.Geometry.SG37CtlB, "SG37CtlB")] do
    let some ctlIdx := env.getModuleIdx? cm
      | throwError "no {cm}"
    let ctlImports := env.header.moduleData[ctlIdx.toNat]!.imports.map (·.module)
    for m in [`SingularityLab.Geometry.SG37Main, `SingularityLab.Geometry.SG37CtlConsumer] do
      let r := ctlImports.contains m
      if r then bad := bad + 1
      logInfo m!"SG37-INDEP {cn} imports {m}: {r}"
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
      logInfo (s!"SG37-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG37-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 && nHelper == 2 do
    throwError "SG37-BIND FAIL"
  logInfo "SG37-BIND PASS"

#sg37_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms chordTimelikeOfDensity
#print axioms future_locally_const
#print axioms uniformSecondOrderSign
#print axioms chordDensityBinding
#print axioms chordDensityC2
#print axioms chordUniformCriterion
#print axioms sg37MainRoot
#print axioms pwSurfaceData
#print axioms pwChordClosedForm
#print axioms pwChordWitness
#print axioms pwChordEnergy
#print axioms pwZeroParamNull
#print axioms pwReversedPast
#print axioms pwNegEnergySpacelike
#print axioms pwFocalBoundary
#print axioms noUniformRemainder
#print axioms pwEndpointFree
#print axioms pwBrokenSplice
#print axioms sg37Controls
#print axioms pwChordViaCriterion
#print axioms nuF_not_jointC2
#print axioms pwDefocusFlip

end SG37Check

end SingularityLab.Geometry
