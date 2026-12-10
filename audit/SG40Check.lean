import SingularityLab.Geometry.SG40CtlConsumer

/-!
# SG-40 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each SG-40 target is closed by its production theorem, by type ascription: G36a, G36, G36b, G37,
   G38, the root, every control of `SG40Controls`, and the two consumers.
2. Definitional binding (`rfl` / `Iff.rfl`): root, constructions, predicates, control inputs and the
   registered helper definitions of the proof modules unfold to the frozen vocabulary.
3. Same-object checks on `TwoChart.S`: the corrected family is the chart correction in both charts;
   the consumer conclusions on the actual SG-35 mixed family.
4. Dependency binding: the general theorems reach the frozen and SG-40 results they apply; the
   consumers reach the general theorems; the **direct controls** reach none of the SG-40 general
   theorems; the consumers reach none of the direct-control closed forms of other objects; module
   separation (transitive imports): `SG40Ctl` imports no SG-40 proof module; the SG-40 proof modules
   do not import `SG40Ctl`.
5. Declaration table: every constant of the eight SG-40 modules with kind, line range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec module contains no theorem other than the auxiliary proof obligations of the registered
   construction `revC2`, and the proof modules contain no user definition other than the registered
   helpers.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Check

open Set Filter Topology SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG38Spec.Control SG39Spec
  SG39Spec.Control SG40Spec SG40Spec.Control

/-! ### 1. Closure of the targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SurfFamChartRegular S := surfFamChartRegular S
example (S : LorentzSpacetimeC2 E X) : CorrectedSurfaceFamily S := correctedSurfaceFamily S
example (S : LorentzSpacetimeC2 E X) : CorrectionClauseInstance S := correctionClauseInstance S
example (S : LorentzSpacetimeC2 E X) : CorrectedPieceCriterion S := correctedPieceCriterion S
example (S : LorentzSpacetimeC2 E X) : SurfaceFamilyConnection S := surfaceFamilyConnection S
example (S : LorentzSpacetimeC2 E X) : SG40MainRoot S := sg40MainRoot S

example : TCCorrectionData := tcCorrectionData
example : TCNaiveSplice := tcNaiveSplice
example : TCNoUniformRemainder := tcNoUniformRemainder
example : SG40Spec.TCReversedPast := tcReversedPast
example : TCZeroSliceNull := tcZeroSliceNull
example : TCNegEnergySpacelike := tcNegEnergySpacelike
example : SG40Controls := sg40Controls
example : TCCorrectedInstance := tcCorrectedInstance
example : TCCorrectedConnection := tcCorrectedConnection
example : SG40Consumers := sg40Consumers

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG40MainRoot S ↔ SurfFamChartRegular S ∧ CorrectedSurfaceFamily S ∧
      CorrectionClauseInstance S ∧ CorrectedPieceCriterion S ∧ SurfaceFamilyConnection S := Iff.rfl
example : SG40Controls ↔ TCCorrectionData ∧ TCNaiveSplice ∧ TCNoUniformRemainder ∧
    SG40Spec.TCReversedPast ∧ TCZeroSliceNull ∧ TCNegEnergySpacelike := Iff.rfl
example : SG40Consumers ↔ TCCorrectedInstance ∧ TCCorrectedConnection := Iff.rfl
example (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (ν : ℝ → ℝ) (L : ℝ → E) (s t : ℝ) :
    chartCorr e c ν L s t = e.symm (e (c s t) + (s ^ 2 * ν t) • L t) := rfl
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ : ℝ) (e₂ : OpenPartialHomeomorph X E) (ν : ℝ → ℝ)
    (L₁ L₂ : ℝ → E) (s t : ℝ) :
    corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s t =
      if t ≤ t₁ then chartCorr (chartAt E (σ u₀)) (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₁ s t
      else chartCorr e₂ (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₂ s t := rfl
example (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) :
    (revC2 S).timeField e he y = -S.timeField e he y := rfl
example (S : LorentzSpacetimeC2 E X) : (revC2 S).metric = S.metric := rfl
example (e₁ e₂ : OpenPartialHomeomorph X E) (y₀ v₁ v₂ : E) :
    IsAffineAlongAt e₁ e₂ y₀ v₁ v₂ ↔ ∃ U ∈ 𝓝 y₀, U ⊆ e₁.target ∧ ∀ y ∈ U, ∀ a : ℝ,
      y + a • v₁ ∈ U → e₁.symm y ∈ e₂.source ∧ e₁.symm (y + a • v₁) ∈ e₂.source ∧
        e₂ (e₁.symm (y + a • v₁)) = e₂ (e₁.symm y) + a • v₂ := Iff.rfl
example (S : LorentzSpacetimeC2 E X) (c c' : ℝ → ℝ → X) (t : ℝ) (ν : ℝ → ℝ) :
    IsChartCorrectionAt S c c' t ν ↔ ∃ e : OpenPartialHomeomorph X E, IsChartCorrectionIn S e c c' t ν :=
  Iff.rfl
-- control inputs
example : lB = ![0, 0, -1, 0] := rfl
example (ν : ℝ → ℝ) : corrB ν =
    corrSurfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2 TwoChart.ePlus ν (fun _ => lB) (fun _ => lB) := rfl
example : surfB = surfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2 := rfl
example (s t : ℝ) : aNU s t = s ^ 2 * t / 4 - 2 * s ^ 4 * t ^ 3 / (s ^ 2 + t ^ 2) ^ 2 := rfl
example (s t : ℝ) : famNU s t = TwoChart.H.symm ![-5 / 4 + t + aNU s t, 0, -5 / 4 + t - aNU s t, 0] :=
  rfl
-- the registered helper definitions of the proof modules
example (s t : ℝ) : aNUt s t =
    s ^ 2 / 4 - 2 * s ^ 4 * (t ^ 2 * (3 * s ^ 2 - t ^ 2)) / (s ^ 2 + t ^ 2) ^ 3 := rfl
example (s t : ℝ) : nuPhys s t = ![-5 / 4 + t + aNU s t, 0, -5 / 4 + t - aNU s t, 0] := rfl
example (s t : ℝ) : nuVel s t = ![1 + aNUt s t, 0, 1 - aNUt s t, 0] := rfl
example (t s : ℝ) : fNU t s = -1 + 8 * t ^ 2 * (s ^ 2 * (3 * s ^ 2 - t ^ 2)) / (s ^ 2 + t ^ 2) ^ 3 := rfl

end Closure

/-! ### 3. Same-object checks (actual strict `C²` two-chart object) -/

example (ν : ℝ → ℝ) : corrB ν = chartCorr TwoChart.eMinus surfB ν (fun _ => lB) := corrB_eq ν
example (ν : ℝ → ℝ) : chartCorr TwoChart.ePlus surfB ν (fun _ => lB) =
    chartCorr TwoChart.eMinus surfB ν (fun _ => lB) := chartCorr_ePlus_eq_eMinus surfB ν
example : surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) = 5 / 4 * avgB := surfaceIndex_B
example (t : ℝ) : 0 < TwoChart.S.indexDensity gamTC VB t := indexDensity_VB_pos t

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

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
  [`SingularityLab.Geometry.SG40Spec, `SingularityLab.Geometry.SG40Ctl,
    `SingularityLab.Geometry.SG40Main, `SingularityLab.Geometry.SG40Corr,
    `SingularityLab.Geometry.SG40Bridge, `SingularityLab.Geometry.SG40Conn,
    `SingularityLab.Geometry.SG40Q2, `SingularityLab.Geometry.SG40CtlConsumer]

def specMods : List Name := [`SingularityLab.Geometry.SG40Spec]

def proofMods : List Name :=
  [`SingularityLab.Geometry.SG40Main, `SingularityLab.Geometry.SG40Corr,
    `SingularityLab.Geometry.SG40Bridge, `SingularityLab.Geometry.SG40Conn,
    `SingularityLab.Geometry.SG40Q2]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The helper definitions of the proof modules (bound by `rfl` above, or the structure
`GluedData` and its projections). -/
def helperDefs : List Name :=
  [``SG40Spec.Control.aNUt, ``SG40Spec.Control.nuPhys, ``SG40Spec.Control.nuVel,
    ``SG40Spec.Control.fNU]

def isGluedData (n : Name) : Bool := (`SingularityLab.Geometry.SG40Spec.GluedData).isPrefixOf n

def isRevProof (n : Name) : Bool := (`SingularityLab.Geometry.SG40Spec.revC2).isPrefixOf n

elab "#sg40_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 8 do throwError "SG40-BIND FAIL: SG-40 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``SG40Spec.radial_regular, ``radialSecondVariation),
     (``SG40Spec.radial_regular, ``LorentzSpacetimeC2.isJacobiAlong_iff_chart),
     (``SG40Spec.radial_regular, ``SG40Spec.jacobi_c2),
     (``SG40Spec.radial_regular, ``SG35Spec.joinCorr_props),
     (``SG40Spec.jacobi_c2, ``LorentzMetricC2.IsJacobiField.hasDerivAt_sys),
     (``SG40Spec.head_regular, ``SG35Spec.startCorr_props),
     (``SG40Spec.head_regular, ``SG35Chart.hasDerivAt_phi_t),
     (``SG40Spec.transfer_regular, ``transition_contDiffOn),
     (``SG40Spec.surfFamChartRegular, ``SG40Spec.transfer_regular),
     (``SG40Spec.surfFamChartRegular, ``SG40Spec.head_regular),
     (``SG40Spec.surfFamChartRegular, ``SG40Spec.radial_regular),
     (``SG40Spec.surfFam_base, ``SG40Spec.continuousAt_paste),
     (``SG40Spec.surfFam_base, ``SG40Spec.head_cont),
     (``SG40Spec.correctedSurfaceFamily, ``SG40Spec.surfFamChartRegular),
     (``SG40Spec.correctedSurfaceFamily, ``SG40Spec.surfFam_base),
     (``SG40Spec.correctedSurfaceFamily, ``SG40Spec.uniform_box),
     (``SG40Spec.correctedSurfaceFamily, ``SG40Spec.vel_corr),
     (``SG40Spec.correctedSurfaceFamily, ``SG40Spec.corr_in),
     (``SG40Spec.correctedSurfaceFamily, ``SG39Spec.correctionCoefficient),
     (``SG40Spec.correctedSurfaceFamily, ``SG35Spec.surfaceStartBridge),
     (``SG40Spec.correctionClauseInstance, ``SG40Spec.correctedSurfaceFamily),
     (``SG40Spec.correctionClauseInstance, ``SG39Spec.surfaceCorrectionDichotomy),
     (``SG40Spec.unif_taylor, ``SG40Spec.taylor2_bound),
     (``SG40Spec.unif_taylor, ``SG40Spec.box_Icc),
     (``SG40Spec.corr_expand, ``SG40Spec.corr_identity),
     (``SG40Spec.unif_corr, ``SG40Spec.corr_expand),
     (``SG40Spec.correctedPieceCriterion, ``SG40Spec.unif_taylor),
     (``SG40Spec.correctedPieceCriterion, ``SG40Spec.unif_corr),
     (``SG40Spec.correctedPieceCriterion, ``SG39Spec.correction_algebra),
     (``SG40Spec.correctedPieceCriterion, ``SG40Spec.c1CurveAt_of_chart),
     (``SG40Spec.correctedPieceCriterion, ``SG40Spec.ftl_shift),
     (``SG40Spec.correctedPieceCriterion, ``SG37Spec.chordTimelikeOfDensity),
     (``SG40Spec.correctedPieceCriterion, ``LorentzSpacetimeC2.isFutureVecC2_iff_chart),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.correctedPieceCriterion),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.correctedSurfaceFamily),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.head_piece_tl),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.radial_piece_tl),
     (``SG40Spec.head_piece_tl, ``SG40Spec.head_box),
     (``SG40Spec.radial_piece_tl, ``SG40Spec.radial_box),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.causal_future_const),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.nu_piece),
     (``SG40Spec.surfaceFamilyConnection, ``SG40Spec.splice_eventually),
     (``SG40Spec.surfaceFamilyConnection, ``SG39Spec.surfaceDensityIndex),
     (``SG40Spec.surfaceFamilyConnection, ``SG38Spec.normalBaseNullFuture),
     (``SG40Spec.sg40MainRoot, ``SG40Spec.surfaceFamilyConnection),
     (``SG40Spec.sg40MainRoot, ``SG40Spec.correctionClauseInstance),
     (``SG40Spec.Control.tcCorrectionData, ``SG40Spec.Control.affine_lB),
     (``SG40Spec.Control.tcNaiveSplice, ``SG40Spec.Control.not_affine_lVec),
     (``SG40Spec.Control.tcNoUniformRemainder, ``SG40Spec.Control.coeffs_famNU),
     (``SG40Spec.Control.tcReversedPast, ``SG40Spec.Control.future_not_rev),
     (``SG40Spec.Control.tcZeroSliceNull, ``SG40Spec.Control.corrB_zero),
     (``SG40Spec.Control.tcNegEnergySpacelike, ``SG35Spec.surfaceStartBridge),
     (``SG40Spec.Control.tcNegEnergySpacelike, ``SG39Spec.surfaceDensityIndex),
     (``SG40Spec.Control.tcCorrectedInstance, ``SG40Spec.correctionClauseInstance),
     (``SG40Spec.Control.tcCorrectedInstance, ``SG40Spec.surfFamChartRegular),
     (``SG40Spec.Control.tcCorrectedInstance, ``SG40Spec.corr_in),
     (``SG40Spec.Control.tcCorrectedConnection, ``SG40Spec.surfaceFamilyConnection),
     (``SG40Spec.Control.tcCorrectedConnection, ``SG40Spec.Control.pw_not_rev)]
  let direct : List Name := [``SG40Spec.Control.tcCorrectionData, ``SG40Spec.Control.tcNaiveSplice,
    ``SG40Spec.Control.tcNoUniformRemainder, ``SG40Spec.Control.tcReversedPast,
    ``SG40Spec.Control.tcZeroSliceNull, ``SG40Spec.Control.tcNegEnergySpacelike,
    ``SG40Spec.Control.sg40Controls]
  let general : List Name := [``SG40Spec.surfFamChartRegular, ``SG40Spec.correctedSurfaceFamily,
    ``SG40Spec.correctionClauseInstance, ``SG40Spec.correctedPieceCriterion,
    ``SG40Spec.surfaceFamilyConnection, ``SG40Spec.sg40MainRoot, ``SG40Spec.corr_in,
    ``SG40Spec.surfFam_base]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG40-DEP {thm} reaches {tgt}: {ok}"
  for thm in direct do
    for tgt in general do
      let r := (reach env inSG thm).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG40-INDEP {thm} reaches {tgt}: {r}"
  -- the consumers do not use the closed forms of the unrelated direct controls
  for cons in [``SG40Spec.Control.tcCorrectedInstance, ``SG40Spec.Control.tcCorrectedConnection] do
    for tgt in [``SG40Spec.Control.famNU_positive, ``SG40Spec.Control.coeffs_famNU,
        ``SG40Spec.Control.splice_mismatch, ``SG40Spec.Control.surfB_density_pos] do
      let r := (reach env inSG cons).contains tgt
      if r then bad := bad + 1
      logInfo m!"SG40-INDEP {cons} reaches {tgt}: {r}"
  -- module separation through transitive imports
  let ctlClosure := importClosure env `SingularityLab.Geometry.SG40Ctl
  for m in proofMods ++ [`SingularityLab.Geometry.SG40CtlConsumer] do
    let r := ctlClosure.contains m
    if r then bad := bad + 1
    logInfo m!"SG40-INDEP SG40Ctl imports* {m}: {r}"
  for pm in proofMods do
    let r := (importClosure env pm).contains `SingularityLab.Geometry.SG40Ctl
    if r then bad := bad + 1
    logInfo m!"SG40-INDEP {pm} imports* SG40Ctl: {r}"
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
        if kind == "theorem" && !n.isInternalDetail && !isRevProof n then specThm := specThm + 1
      else
        nOther := nOther + 1
        if kind == "def" && !n.isInternalDetail then
          if helperDefs.contains n || isGluedData n then nHelper := nHelper + 1
          else otherUserDef := otherUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG40-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG40-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} helper_defs={nHelper} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 do
    throwError "SG40-BIND FAIL"
  logInfo "SG40-BIND PASS"

#sg40_bind

end SG40Check

/-! ### 6. Axioms of the closing theorems -/

#print axioms SG40Spec.surfFamChartRegular
#print axioms SG40Spec.correctedSurfaceFamily
#print axioms SG40Spec.correctionClauseInstance
#print axioms SG40Spec.correctedPieceCriterion
#print axioms SG40Spec.surfaceFamilyConnection
#print axioms SG40Spec.sg40MainRoot
#print axioms SG40Spec.Control.tcCorrectionData
#print axioms SG40Spec.Control.tcNaiveSplice
#print axioms SG40Spec.Control.tcNoUniformRemainder
#print axioms SG40Spec.Control.tcReversedPast
#print axioms SG40Spec.Control.tcZeroSliceNull
#print axioms SG40Spec.Control.tcNegEnergySpacelike
#print axioms SG40Spec.Control.sg40Controls
#print axioms SG40Spec.Control.tcCorrectedInstance
#print axioms SG40Spec.Control.tcCorrectedConnection
#print axioms SG40Spec.Control.sg40Consumers

end SingularityLab.Geometry
