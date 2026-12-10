import SingularityLab

/-!
# SG-15 audit (whole library: SG-01 … SG-15 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG14Audit.lean`.)
2. `#sg15_dep_check` — dependency layering for the five SG-15 modules (`EnergyConditions`,
   `EnergyControlData`, `PrincipalPressure`, `EnergyDictionary`, `EnergyControls`):
   * **transparent definitions** (type-I frame readings, criteria, cone predicates, matter
     NEC/SEC/unit SEC/Λ threshold, `TypeIFrame` and its constructor) and the **control data** must
     not reach any curvature object, the field equation, any convergence/genericity/chronology/
     trapping notion, any HP theorem, or any SG-15 theorem: no target is stored in a definition;
   * the **general-T bridges** (unit SEC ↔ SEC, NEC ↔ NCC, Λ threshold ↔ Old, SEC ↔ Old at `Λ = 0`,
     SEC ∧ Λ ≤ 0 ⇒ Old) must not reach any type-I datum (they are not narrowed to type I) nor any
     HP theorem; the type-I criteria and the HP convention must not reach any HP theorem;
   * the single HP application uses the general bridge and the classical root only (no type-I
     datum, no area/half-line root); the controls reach no HP theorem; the direct `a = exp` failure
     of Old does not use the general bridges or the type-I iffs;
   * positive controls: the matrix trace in the frame basis and the real inverse, the actual
     null/boost witnesses (`cone_same`), the old trace reversal, `ricciConvergence_iff_timelike`,
     the classical HP witness, the constructed FLRW Ricci tensor, `traceG_self_four`, the actual
     comoving line, the old Minkowski/negDt controls are on the proof paths.
3. `#print axioms` of every SG-15 declaration, `#print` of the new definitions and structures,
   `pp.all` of the headline types; the fixed expected-type harness is `audit/SG15Expected.lean`.
4. `#sg_audit_local` (audit source self-coverage).

SG14Audit / SG14Expected / SG13Audit / SG13Expected / SG12Audit / SG12Expected / SG11RAudit /
SG11RExpected / SG11Audit / SG10…SG06 remain regressions, executed by `scripts/sg15_verify.sh`.
-/



open Lean Elab Command Meta


/-- Number of elision marks `⋯` in a string. -/
def sgCountElide (s : String) : Nat := (s.splitOn "⋯").length - 1

/-- Pretty-print with modified options. -/
def sgPPWith (f : Options → Options) (e : Expr) : MetaM Format :=
  withTheReader Core.Context (fun ctx => { ctx with options := f ctx.options }) (ppExpr e)

elab "#sg_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let deepOpts : Options → Options := fun o =>
    ((o.setBool `pp.deepTerms true).set `pp.maxSteps (100000000 : Nat))
  let fullOpts : Options → Options := fun o => (deepOpts o).setBool `pp.proofs true
  let mut count := 0
  let mut printed := 0
  let mut mods := 0
  let mut withElide := 0
  let mut deepTrunc := 0
  let mut proofElide := 0
  let mut bad : Array (Name × Name) := #[]
  let mut unresolved : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SingularityLab).isPrefixOf mod do continue
    mods := mods + 1
    logInfo m!"[module] {mod}"
    let data := env.header.moduleData[i]!
    for n in data.constNames do
      let some ci := env.find? n | continue
      count := count + 1
      let axs ← liftCoreM <| collectAxioms n
      for ax in axs do
        unless allowed.contains ax do bad := bad.push (n, ax)
      if ci matches .axiomInfo _ then bad := bad.push (n, n)
      unless n.isInternal do
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
          | .opaqueInfo _ => "opaque" | _ => "other"
        let ty ← liftTermElabM <| ppExpr ci.type
        let s := toString ty
        let c0 := sgCountElide s
        let mut cls := "none"
        if c0 > 0 then
          withElide := withElide + 1
          let tyDeep ← liftTermElabM <| sgPPWith deepOpts ci.type
          let tyFull ← liftTermElabM <| sgPPWith fullOpts ci.type
          let sDeep := toString tyDeep
          let c1 := sgCountElide sDeep
          let c2 := sgCountElide (toString tyFull)
          if c2 > 0 then unresolved := unresolved.push n
          if sDeep != s then
            deepTrunc := deepTrunc + 1
            cls := s!"default={c0} deepTermTruncation=yes proofArgsInDeepPrint={c1} fullPrint={c2}"
            logInfo m!"[deep] {n} :\n  {tyDeep}"
          else
            proofElide := proofElide + 1
            cls := s!"default={c0} deepTermTruncation=no proofArgs={c1} fullPrint={c2}"
        logInfo m!"[{mod}] {kind} {n} :\n  {ty}\n  elisions: {cls}\n  axioms: {axs.toList}"
        printed := printed + 1
  logInfo m!"SG-ELISIONS: {withElide} public constants with ⋯ in the default print: {proofElide} proof arguments only, {deepTrunc} with deep-term truncation (deep print logged); unresolved after pp.proofs: {unresolved.toList}"
  if bad.isEmpty && unresolved.isEmpty then
    logInfo m!"SG-AUDIT PASS: {mods} SingularityLab modules in the import closure, {count} constants checked ({printed} public listed); every axiom closure ⊆ {allowed}"
  else
    throwError m!"SG-AUDIT FAIL: axioms {bad.toList}; unresolved elisions {unresolved.toList}"

elab "#sg_audit_local" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.map₂.toList do
    count := count + 1
    if ci matches .axiomInfo _ then
      throwError m!"SG-AUDIT-LOCAL FAIL: axiom {n} declared in the audit file"
    let axs ← liftCoreM <| collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"SG-AUDIT-LOCAL FAIL: {n} uses disallowed axiom {ax}"
  logInfo m!"SG-AUDIT-LOCAL PASS: {count} constants declared in this audit file; no axiom declarations; closures ⊆ {allowed}"

/-- Is `n` declared in a `SingularityLab` module (or in this audit file)?  Decided by the module
index of the declaration, not by its name. -/
def sgProjConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`SingularityLab).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => (env.find? n).isSome

/-- Transitive constant-dependency closure of `root` (type and value), traversing through every
constant declared in a `SingularityLab` module. -/
def sgDepsMod (env : Environment) (root : Name) : NameSet × Nat × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut offPrefix := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if sgProjConst env n then
        if let some ci := env.find? n then
          own := own + 1
          unless (`SingularityLab).isPrefixOf n do offPrefix := offPrefix + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own, offPrefix)

/-- The namespace-prefix traversal (private-constant positive control only). -/
def sgDepsPrefix (env : Environment) (root : Name) : NameSet × Nat := Id.run do
  let mut visited : NameSet := {}
  let mut own := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless visited.contains n do
      visited := visited.insert n
      if (`SingularityLab).isPrefixOf n then
        if let some ci := env.find? n then
          own := own + 1
          for m in ci.getUsedConstantsAsSet.toList do
            unless visited.contains m do stack := stack.push m
  return (visited, own)


open SingularityLab.Geometry in
elab "#sg15_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.EnergyConditions,
    `SingularityLab.Geometry.EnergyControlData, `SingularityLab.Geometry.PrincipalPressure,
    `SingularityLab.Geometry.EnergyDictionary, `SingularityLab.Geometry.EnergyControls]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- HP theorems and conclusions (as in the SG-14 audit) plus the classical/area roots
  let hpConcl : List Name := [``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.exists_incomplete_end, ``LorentzSpacetime.AllCausalGeodesicsConjugate,
    ``LorentzSpacetime.IsFutureTrapped, ``LorentzSpacetime.hawking_penrose,
    ``LorentzSpacetime.hawking_penrose_classical, ``LorentzSpacetime.hawking_penrose_classical_witness,
    ``LorentzSpacetime.hawking_penrose_classical_area, ``LorentzSpacetime.hawking_penrose_halfline,
    ``LorentzSpacetime.hawking_penrose_halfline_witness]
  -- curvature objects, field equation and geometric convergence notions (the targets)
  let geo : List Name := [``LorentzMetric.Γ, ``LorentzMetric.riem, ``LorentzMetric.ricci,
    ``LorentzMetric.ricciForm, ``LorentzMetric.scalarCurvature, ``LorentzMetric.einsteinForm,
    ``LorentzSpacetime.EinsteinEquation, ``LorentzSpacetime.EinsteinEquationAt,
    ``LorentzSpacetime.RicciConvergence, ``LorentzSpacetime.NullRicciConvergence,
    ``LorentzSpacetime.TimelikeRicciConvergence, ``LorentzSpacetime.RicciConvergenceAt,
    ``LorentzSpacetime.NullRicciConvergenceAt, ``LorentzSpacetime.CausalGeneric,
    ``LorentzSpacetime.IsChronological, ``LorentzSpacetime.HPTrappingCondition]
  -- type-I data (the general bridges must not use them)
  let typeI : List Name := [``TypeI.IsFrame, ``TypeI.NullCriterion, ``TypeI.SECCriterion,
    ``TypeI.PressureCriterion, ``TypeI.dCoef, ``TypeI.NullPos, ``TypeI.CausalPos, ``TypeI.TimelikePos,
    ``LorentzSpacetime.TypeIFrame, ``LorentzSpacetime.TypeIFrameAt]
  -- the SG-15 theorems (no definition may be built from a proved dictionary entry)
  let thms : List Name := [``SingularityLab.Geometry.LorentzSpacetime.matterSECUnitAt_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.ricci_pref,
    ``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.pref_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_forall_at,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_forall_at,
    ``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq,
    ``SingularityLab.Geometry.TypeI.IsFrame.metric_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.stress_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.sec_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.ricci_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.null_witness,
    ``SingularityLab.Geometry.TypeI.IsFrame.boost_witness,
    ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_ricci_iff,
    ``SingularityLab.Geometry.TypeI.decomp,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.metric_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.stress_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.ricci_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSECAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_typeI,
    ``SingularityLab.Geometry.HPConvention.trace_eq,
    ``SingularityLab.Geometry.HPConvention.scalar_eq,
    ``SingularityLab.Geometry.HPConvention.einstein_eq,
    ``SingularityLab.Geometry.HPConvention.efe_iff,
    ``SingularityLab.Geometry.HPConvention.unit_iff,
    ``SingularityLab.Geometry.HPConvention.timelike_iff,
    ``SingularityLab.Geometry.HPConvention.convergence_iff,
    ``SingularityLab.Geometry.HPConvention.sec_iff,
    ``SingularityLab.Geometry.HPConvention.effective_efe_iff,
    ``SingularityLab.Geometry.HPConvention.effective_sec_iff,
    ``SingularityLab.Geometry.HPConvention.neg_inverse,
    ``SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC]
  -- (1) transparent definitions: no curvature/EFE/convergence/HP notion, no SG-15 theorem
  let coreDefs : List Name := [``SingularityLab.Geometry.TypeI.IsFrame,
    ``SingularityLab.Geometry.TypeI.IsFrame.mk,
    ``SingularityLab.Geometry.TypeI.frameVec,
    ``SingularityLab.Geometry.TypeI.dCoef,
    ``SingularityLab.Geometry.TypeI.NullCriterion,
    ``SingularityLab.Geometry.TypeI.SECCriterion,
    ``SingularityLab.Geometry.TypeI.PressureCriterion,
    ``SingularityLab.Geometry.TypeI.NullPos,
    ``SingularityLab.Geometry.TypeI.CausalPos,
    ``SingularityLab.Geometry.TypeI.TimelikePos,
    ``SingularityLab.Geometry.StressTensorField.pref,
    ``SingularityLab.Geometry.LorentzSpacetime.traceAt,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterNECAt,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterNEC,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterSECAt,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterSECUnitAt,
    ``SingularityLab.Geometry.LorentzSpacetime.MatterSECUnit,
    ``SingularityLab.Geometry.LorentzSpacetime.LambdaThresholdAt,
    ``SingularityLab.Geometry.LorentzSpacetime.LambdaThreshold,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.mk,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrameAt]
  for r in coreDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ geo ++ thms).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition {r} reaches {hits}"
  -- (2) control data: no curvature/EFE/convergence/HP notion, no SG-15 theorem
  let ctrlDefs : List Name := [``SingularityLab.Geometry.StressTensorField.zero,
    ``SingularityLab.Geometry.TypeI.diagE4,
    ``SingularityLab.Geometry.TypeI.stressA,
    ``SingularityLab.Geometry.TypeI.stressB,
    ``SingularityLab.Geometry.TypeI.constStress,
    ``SingularityLab.Geometry.TypeI.stressAT,
    ``SingularityLab.Geometry.TypeI.stressBT,
    ``SingularityLab.Geometry.minkowskiFrame]
  for r in ctrlDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ geo ++ thms).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: control datum {r} reaches {hits}"
  -- (3) pointwise geometric notions: no HP notion, no type-I datum, no SG-15 theorem
  let gAt : List Name := [``SingularityLab.Geometry.LorentzSpacetime.RicciConvergenceAt,
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergenceAt]
  for r in gAt do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ typeI ++ thms).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: pointwise geometric notion {r} reaches {hits}"
  -- (4) general-T bridges: no type-I datum, no HP theorem
  let gen : List Name := [``SingularityLab.Geometry.LorentzSpacetime.matterSECUnitAt_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.ricci_pref,
    ``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.pref_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_forall_at,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_forall_at]
  for r in gen do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ typeI).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: general bridge {r} reaches {hits}"
  -- (5) type-I criteria (pointwise and global) and the HP convention: no HP theorem
  let tiL : List Name := [``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq,
    ``SingularityLab.Geometry.TypeI.IsFrame.metric_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.stress_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.sec_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.ricci_quad,
    ``SingularityLab.Geometry.TypeI.IsFrame.null_witness,
    ``SingularityLab.Geometry.TypeI.IsFrame.boost_witness,
    ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff,
    ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_ricci_iff,
    ``SingularityLab.Geometry.TypeI.decomp,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.metric_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.stress_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.ricci_quad,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSECAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_typeI,
    ``SingularityLab.Geometry.HPConvention.trace_eq,
    ``SingularityLab.Geometry.HPConvention.scalar_eq,
    ``SingularityLab.Geometry.HPConvention.einstein_eq,
    ``SingularityLab.Geometry.HPConvention.efe_iff,
    ``SingularityLab.Geometry.HPConvention.unit_iff,
    ``SingularityLab.Geometry.HPConvention.timelike_iff,
    ``SingularityLab.Geometry.HPConvention.convergence_iff,
    ``SingularityLab.Geometry.HPConvention.sec_iff,
    ``SingularityLab.Geometry.HPConvention.effective_efe_iff,
    ``SingularityLab.Geometry.HPConvention.effective_sec_iff,
    ``SingularityLab.Geometry.HPConvention.neg_inverse,
    ``SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp]
  for r in tiL do
    let (ds, _, _) := sgDepsMod env r
    let hits := hpConcl.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: criterion/convention result {r} reaches {hits}"
  -- (6) the single HP application: general bridge only, no type-I datum, no area/halfline root
  let (dh, _, _) := sgDepsMod env ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC
  let hHits := (typeI ++ [``LorentzSpacetime.hawking_penrose_classical_area,
    ``LorentzSpacetime.hawking_penrose_halfline, ``LorentzSpacetime.hawking_penrose_halfline_witness]).filter dh.contains
  unless hHits.isEmpty do
    throwError m!"SG-DEP FAIL: the HP application reaches {hHits}"
  -- (7) controls: no HP theorem
  let ctl : List Name := [``SingularityLab.Geometry.minkowski_typeI_control,
    ``SingularityLab.Geometry.minkowski_old_via_typeI,
    ``SingularityLab.Geometry.minkowski_lambda_pos_old,
    ``SingularityLab.Geometry.minkowski_trace_crosscheck,
    ``SingularityLab.Geometry.CosmicFlrw.exp_ricci_eq,
    ``SingularityLab.Geometry.CosmicFlrw.exp_scalar,
    ``SingularityLab.Geometry.CosmicFlrw.exp_EFE,
    ``SingularityLab.Geometry.CosmicFlrw.exp_zero_energy,
    ``SingularityLab.Geometry.CosmicFlrw.exp_line_ricci,
    ``SingularityLab.Geometry.CosmicFlrw.exp_not_ricciConvergence,
    ``SingularityLab.Geometry.CosmicFlrw.exp_not_lambdaThreshold,
    ``SingularityLab.Geometry.CosmicFlrw.matterSEC_not_implies_old,
    ``SingularityLab.Geometry.TypeI.stressA_control,
    ``SingularityLab.Geometry.TypeI.stressB_control,
    ``SingularityLab.Geometry.TypeI.diagE4_isFrame,
    ``SingularityLab.Geometry.kappa_zero_NEC_control]
  for r in ctl do
    let (ds, _, _) := sgDepsMod env r
    let hits := hpConcl.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: control {r} reaches {hits}"
  -- (8) independence of the direct a = exp failure from the general bridges and the type-I iffs
  let direct : List Name := [``CosmicFlrw.exp_not_ricciConvergence, ``CosmicFlrw.exp_line_ricci,
    ``CosmicFlrw.exp_EFE, ``CosmicFlrw.exp_ricci_eq, ``CosmicFlrw.exp_scalar]
  let route : List Name := [``SingularityLab.Geometry.LorentzSpacetime.matterSECUnitAt_iff,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_nullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC,
    ``SingularityLab.Geometry.LorentzSpacetime.ricci_pref,
    ``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.pref_smul,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_forall_at,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_forall_at,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI] ++ typeI
  for r in direct do
    let (ds, _, _) := sgDepsMod env r
    let hits := route.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: direct a = exp evidence {r} reaches {hits}"
  -- positive controls: the actual objects are on the proof paths
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq, ``LinearMap.trace_eq_matrix_trace),
    (``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq, ``LinearMap.toMatrix_apply),
    (``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq, ``ContinuousLinearMap.IsInvertible.inverse_apply_eq),
    (``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq, ``SingularityLab.Geometry.LorentzMetric.formTrace),
    (``SingularityLab.Geometry.TypeI.IsFrame.sec_quad, ``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq),
    (``SingularityLab.Geometry.TypeI.IsFrame.ricci_quad, ``SingularityLab.Geometry.TypeI.IsFrame.sec_quad),
    (``SingularityLab.Geometry.TypeI.IsFrame.null_witness, ``SingularityLab.Geometry.cone_same),
    (``SingularityLab.Geometry.TypeI.IsFrame.boost_witness, ``SingularityLab.Geometry.cone_same),
    (``SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff, ``SingularityLab.Geometry.TypeI.IsFrame.null_witness),
    (``SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff, ``SingularityLab.Geometry.TypeI.decomp),
    (``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff, ``SingularityLab.Geometry.TypeI.IsFrame.boost_witness),
    (``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff, ``SingularityLab.Geometry.TypeI.IsFrame.sec_quad),
    (``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff, ``SingularityLab.Geometry.TypeI.decomp),
    (``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff, ``SingularityLab.Geometry.TypeI.IsFrame.null_witness),
    (``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff, ``SingularityLab.Geometry.TypeI.IsFrame.ricci_quad),
    (``SingularityLab.Geometry.TypeI.IsFrame.nullPos_ricci_iff, ``SingularityLab.Geometry.TypeI.IsFrame.null_witness),
    (``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq, ``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq),
    (``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.ricci_quad, ``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed),
    (``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.ricci_quad, ``SingularityLab.Geometry.TypeI.IsFrame.ricci_quad),
    (``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI, ``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI, ``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed),
    (``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI, ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_ricci_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.matterSECAt_iff_typeI, ``SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_typeI, ``SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.ricci_pref, ``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed),
    (``SingularityLab.Geometry.LorentzSpacetime.matterSECUnitAt_iff, ``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul),
    (``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul, ``SingularityLab.Geometry.LorentzSpacetime.TCone.smul),
    (``SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt, ``SingularityLab.Geometry.LorentzSpacetime.ricci_pref),
    (``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence, ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike),
    (``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence, ``SingularityLab.Geometry.LorentzSpacetime.ricci_pref),
    (``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence, ``SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul),
    (``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence, ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence, ``SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC),
    (``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC, ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI, ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI),
    (``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_typeI, ``SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC, ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_witness),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC, ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC),
    (``SingularityLab.Geometry.HPConvention.trace_eq, ``SingularityLab.Geometry.HPConvention.neg_inverse),
    (``SingularityLab.Geometry.HPConvention.efe_iff, ``SingularityLab.Geometry.HPConvention.einstein_eq),
    (``SingularityLab.Geometry.HPConvention.einstein_eq, ``SingularityLab.Geometry.HPConvention.scalar_eq),
    (``SingularityLab.Geometry.HPConvention.sec_iff, ``SingularityLab.Geometry.HPConvention.trace_eq),
    (``SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp, ``SingularityLab.Geometry.HPConvention.efe_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp, ``SingularityLab.Geometry.LorentzSpacetime.einsteinForm_eq_of_at),
    (``SingularityLab.Geometry.CosmicFlrw.exp_ricci_eq, ``SingularityLab.Geometry.CosmicFlrw.ricci_eq),
    (``SingularityLab.Geometry.CosmicFlrw.exp_scalar, ``SingularityLab.Geometry.CosmicFlrw.exp_ricciForm),
    (``SingularityLab.Geometry.CosmicFlrw.exp_scalar, ``SingularityLab.Geometry.LorentzMetric.traceG_self_four),
    (``SingularityLab.Geometry.CosmicFlrw.exp_EFE, ``SingularityLab.Geometry.CosmicFlrw.exp_ricci_eq),
    (``SingularityLab.Geometry.CosmicFlrw.exp_EFE, ``SingularityLab.Geometry.CosmicFlrw.exp_scalar),
    (``SingularityLab.Geometry.CosmicFlrw.exp_line_ricci, ``SingularityLab.Geometry.CosmicFlrw.exp_ricA_line),
    (``SingularityLab.Geometry.CosmicFlrw.exp_line_ricci, ``SingularityLab.Geometry.CosmicFlrw.line_maximal),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_ricciConvergence, ``SingularityLab.Geometry.CosmicFlrw.exp_line_ricci),
    (``SingularityLab.Geometry.CosmicFlrw.exp_not_lambdaThreshold, ``SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence),
    (``SingularityLab.Geometry.CosmicFlrw.matterSEC_not_implies_old, ``SingularityLab.Geometry.CosmicFlrw.exp_EFE),
    (``SingularityLab.Geometry.CosmicFlrw.matterSEC_not_implies_old, ``SingularityLab.Geometry.CosmicFlrw.exp_not_ricciConvergence),
    (``SingularityLab.Geometry.minkowski_typeI_control, ``SingularityLab.Geometry.minkowski_EFE_gT),
    (``SingularityLab.Geometry.minkowski_typeI_control, ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq),
    (``SingularityLab.Geometry.minkowski_trace_crosscheck, ``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq),
    (``SingularityLab.Geometry.minkowski_old_via_typeI, ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI),
    (``SingularityLab.Geometry.minkowski_lambda_pos_old, ``SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_typeI),
    (``SingularityLab.Geometry.TypeI.stressA_control, ``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq),
    (``SingularityLab.Geometry.TypeI.stressA_control, ``SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_typeI),
    (``SingularityLab.Geometry.TypeI.stressB_control, ``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq),
    (``SingularityLab.Geometry.TypeI.stressB_control, ``SingularityLab.Geometry.negDt_kN_null),
    (``SingularityLab.Geometry.kappa_zero_NEC_control, ``SingularityLab.Geometry.negDt_EFE),
    (``SingularityLab.Geometry.kappa_zero_NEC_control, ``SingularityLab.Geometry.negT_kN_negative)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control (copied from the SG-14 audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-15 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreDefs.length} transparent definitions and {ctrlDefs.length} control data free of curvature objects, the field equation, convergence/genericity/chronology/trapping notions, HP theorems and every SG-15 theorem; {gAt.length} pointwise geometric notions free of HP and type-I data; {gen.length} general-T bridges free of type-I data and HP theorems; {tiL.length} type-I criteria/convention results free of HP theorems; the HP application free of type-I data and of the area/half-line roots; {ctl.length} controls free of HP theorems; {direct.length} direct a = exp results free of the general bridges and the type-I iffs; {pos.length} positive controls (matrix trace in the frame basis, real inverse, cone_same null/boost witnesses, decomposition, trace reversal, TCone scaling, ricciConvergence_iff_timelike, classical HP witness, (−G)⁻¹ = −G⁻¹, einsteinForm, constructed FLRW Ricci, traceG_self_four, comoving line, minkowski_EFE_gT, negDt controls)"

#sg_audit

#sg15_dep_check

#print axioms SingularityLab.Geometry.TypeI.IsFrame
#print axioms SingularityLab.Geometry.TypeI.frameVec
#print axioms SingularityLab.Geometry.TypeI.dCoef
#print axioms SingularityLab.Geometry.TypeI.NullCriterion
#print axioms SingularityLab.Geometry.TypeI.SECCriterion
#print axioms SingularityLab.Geometry.TypeI.PressureCriterion
#print axioms SingularityLab.Geometry.TypeI.NullPos
#print axioms SingularityLab.Geometry.TypeI.CausalPos
#print axioms SingularityLab.Geometry.TypeI.TimelikePos
#print axioms SingularityLab.Geometry.StressTensorField.pref
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterNECAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterNEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterSECAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterSEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterSECUnitAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.MatterSECUnit
#print axioms SingularityLab.Geometry.LorentzSpacetime.LambdaThresholdAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.LambdaThreshold
#print axioms SingularityLab.Geometry.LorentzSpacetime.RicciConvergenceAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergenceAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrameAt
#print axioms SingularityLab.Geometry.StressTensorField.zero
#print axioms SingularityLab.Geometry.TypeI.diagE4
#print axioms SingularityLab.Geometry.TypeI.diagE4_apply
#print axioms SingularityLab.Geometry.TypeI.diagE4_symm
#print axioms SingularityLab.Geometry.TypeI.stressA
#print axioms SingularityLab.Geometry.TypeI.stressB
#print axioms SingularityLab.Geometry.TypeI.constStress
#print axioms SingularityLab.Geometry.TypeI.stressAT
#print axioms SingularityLab.Geometry.TypeI.stressBT
#print axioms SingularityLab.Geometry.minkowskiFrame
#print axioms SingularityLab.Geometry.TypeI.decomp
#print axioms SingularityLab.Geometry.TypeI.frameVec_zero
#print axioms SingularityLab.Geometry.TypeI.frameVec_single
#print axioms SingularityLab.Geometry.TypeI.sum_single_sq
#print axioms SingularityLab.Geometry.TypeI.sum_mul_single_sq
#print axioms SingularityLab.Geometry.TypeI.form_frameVec
#print axioms SingularityLab.Geometry.TypeI.IsFrame.metric_quad
#print axioms SingularityLab.Geometry.TypeI.IsFrame.stress_quad
#print axioms SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq
#print axioms SingularityLab.Geometry.TypeI.IsFrame.sec_quad
#print axioms SingularityLab.Geometry.TypeI.IsFrame.ricci_quad
#print axioms SingularityLab.Geometry.TypeI.IsFrame.null_witness
#print axioms SingularityLab.Geometry.TypeI.IsFrame.boost_witness
#print axioms SingularityLab.Geometry.TypeI.IsFrame.b0_ne_zero
#print axioms SingularityLab.Geometry.TypeI.IsFrame.nullPos_stress_iff
#print axioms SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff
#print axioms SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff
#print axioms SingularityLab.Geometry.TypeI.IsFrame.nullPos_ricci_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.metric_quad
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.stress_quad
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.ricci_quad
#print axioms SingularityLab.Geometry.LorentzSpacetime.timeAt_timelike
#print axioms SingularityLab.Geometry.LorentzSpacetime.met_lorentz
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSECAt_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergenceAt_iff_typeI
#print axioms SingularityLab.Geometry.HPConvention.neg_isInvertible
#print axioms SingularityLab.Geometry.HPConvention.neg_inverse
#print axioms SingularityLab.Geometry.HPConvention.trace_eq
#print axioms SingularityLab.Geometry.HPConvention.scalar_eq
#print axioms SingularityLab.Geometry.HPConvention.einstein_eq
#print axioms SingularityLab.Geometry.HPConvention.efe_iff
#print axioms SingularityLab.Geometry.HPConvention.unit_iff
#print axioms SingularityLab.Geometry.HPConvention.timelike_iff
#print axioms SingularityLab.Geometry.HPConvention.convergence_iff
#print axioms SingularityLab.Geometry.HPConvention.sec_iff
#print axioms SingularityLab.Geometry.HPConvention.effective_efe_iff
#print axioms SingularityLab.Geometry.HPConvention.effective_sec_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_forall_at
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_forall_at
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricci_pref
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_unit_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.pref_smul
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSECUnitAt_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_nullRicciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicciConvergence_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_typeI
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.traceAt_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterSEC_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.matterNEC_zero
#print axioms SingularityLab.Geometry.minkowski_typeI_control
#print axioms SingularityLab.Geometry.minkowski_trace_crosscheck
#print axioms SingularityLab.Geometry.minkowski_old_via_typeI
#print axioms SingularityLab.Geometry.minkowski_lambda_pos_old
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_ricci_eq
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_ricciForm
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_scalar
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_EFE
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_zero_energy
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_line_ricci
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_not_ricciConvergence
#print axioms SingularityLab.Geometry.CosmicFlrw.exp_not_lambdaThreshold
#print axioms SingularityLab.Geometry.CosmicFlrw.matterSEC_not_implies_old
#print axioms SingularityLab.Geometry.TypeI.eta_symm
#print axioms SingularityLab.Geometry.TypeI.eta_ev00
#print axioms SingularityLab.Geometry.TypeI.diagE4_isFrame
#print axioms SingularityLab.Geometry.TypeI.diagE4_isFrame_of
#print axioms SingularityLab.Geometry.TypeI.minkowski_future_e0
#print axioms SingularityLab.Geometry.TypeI.constFrame
#print axioms SingularityLab.Geometry.TypeI.stressA_frame
#print axioms SingularityLab.Geometry.TypeI.stressA_trace
#print axioms SingularityLab.Geometry.TypeI.stressA_sec_e0
#print axioms SingularityLab.Geometry.TypeI.stressA_control
#print axioms SingularityLab.Geometry.TypeI.stressB_frame
#print axioms SingularityLab.Geometry.TypeI.stressB_trace
#print axioms SingularityLab.Geometry.TypeI.stressB_kN
#print axioms SingularityLab.Geometry.TypeI.sqrt_two_mul_self
#print axioms SingularityLab.Geometry.TypeI.eta_w
#print axioms SingularityLab.Geometry.TypeI.eta_e0_w
#print axioms SingularityLab.Geometry.TypeI.stressB_w
#print axioms SingularityLab.Geometry.TypeI.stressB_sec_w
#print axioms SingularityLab.Geometry.TypeI.stressB_control
#print axioms SingularityLab.Geometry.kappa_zero_NEC_control
#print axioms SingularityLab.Geometry.TypeI.IsFrame.mk
#print axioms SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.mk

#print SingularityLab.Geometry.TypeI.IsFrame
#print SingularityLab.Geometry.TypeI.frameVec
#print SingularityLab.Geometry.TypeI.dCoef
#print SingularityLab.Geometry.TypeI.NullCriterion
#print SingularityLab.Geometry.TypeI.SECCriterion
#print SingularityLab.Geometry.TypeI.PressureCriterion
#print SingularityLab.Geometry.TypeI.NullPos
#print SingularityLab.Geometry.TypeI.CausalPos
#print SingularityLab.Geometry.TypeI.TimelikePos
#print SingularityLab.Geometry.StressTensorField.pref
#print SingularityLab.Geometry.LorentzSpacetime.traceAt
#print SingularityLab.Geometry.LorentzSpacetime.MatterNECAt
#print SingularityLab.Geometry.LorentzSpacetime.MatterNEC
#print SingularityLab.Geometry.LorentzSpacetime.MatterSECAt
#print SingularityLab.Geometry.LorentzSpacetime.MatterSEC
#print SingularityLab.Geometry.LorentzSpacetime.MatterSECUnitAt
#print SingularityLab.Geometry.LorentzSpacetime.MatterSECUnit
#print SingularityLab.Geometry.LorentzSpacetime.LambdaThresholdAt
#print SingularityLab.Geometry.LorentzSpacetime.LambdaThreshold
#print SingularityLab.Geometry.LorentzSpacetime.TypeIFrame
#print SingularityLab.Geometry.LorentzSpacetime.TypeIFrameAt
#print SingularityLab.Geometry.StressTensorField.zero
#print SingularityLab.Geometry.TypeI.diagE4
#print SingularityLab.Geometry.TypeI.stressA
#print SingularityLab.Geometry.TypeI.stressB
#print SingularityLab.Geometry.TypeI.constStress
#print SingularityLab.Geometry.TypeI.stressAT
#print SingularityLab.Geometry.TypeI.stressBT
#print SingularityLab.Geometry.minkowskiFrame

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq
set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.IsFrame.ricci_quad
set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.IsFrame.timelikePos_sec_iff
set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.traceT_eq
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.matterNEC_iff_nullRicciConvergence
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.lambdaThreshold_iff_ricciConvergence
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.matterSEC_iff_ricciConvergence
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_of_matterSEC
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_typeI
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.matterSECUnit_iff_matterSEC
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.einsteinEquationAt_iff_hp
set_option pp.all true in
#check @SingularityLab.Geometry.HPConvention.efe_iff
set_option pp.all true in
#check @SingularityLab.Geometry.HPConvention.effective_sec_iff
set_option pp.all true in
#check @SingularityLab.Geometry.CosmicFlrw.exp_EFE
set_option pp.all true in
#check @SingularityLab.Geometry.CosmicFlrw.matterSEC_not_implies_old
set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.stressA_control
set_option pp.all true in
#check @SingularityLab.Geometry.TypeI.stressB_control
set_option pp.all true in
#check @SingularityLab.Geometry.minkowski_typeI_control
set_option pp.all true in
#check @SingularityLab.Geometry.kappa_zero_NEC_control

#sg_audit_local
