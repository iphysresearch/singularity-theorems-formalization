import SingularityLab

/-!
# SG-11R audit (whole library: SG-01 … SG-11R modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification; fails
   on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
2. `#sg11r_dep_check` — dependency layering for the four SG-11R modules
   (`ScalarMatterTrigger`, `ScalarPotential`, `ScalarKGHP`, `ScalarPointControls`):
   * every target module must exist and be non-empty (a silent rename would otherwise pass);
   * tier R1 (`ScalarMatterTrigger`): the trigger conversion must **not** reach chronology, the
     plateau averages, genericity or completeness, and must reach the proved scalar NCC, the
     half-line bridge and the budget equivalences;
   * tier R2 (`ScalarPotential`, `ScalarKGHP`): the smooth system must be the SG-11 system for
     `U.toFun`; the HP wrappers must reach the accepted minimal root and must **not** be required to
     consume the Klein–Gordon half (the audit asserts the EFE projection is reachable and records
     whether KG is reachable, without requiring it);
   * tier R3 (`ScalarPointControls`): the budget and the conjugate point must reach the actual
     `scalarStress` number, `phiU_scalarEFE` and SG-10's matter point-source lemma.
   * structural: the scalar average, `dform`, `covector` and the independent stress remain free of
     Ricci data; the minimal SG-11 root still does not reach Klein–Gordon.
3. `#print axioms` of the SG-11R results, `#print` of the new definitions, `pp.all` of the headline
   types, and the fixed expected-type harness is a separate file (`audit/SG11RExpected.lean`).
4. `#sg_audit_local` (audit source self-coverage).

SG11Audit / SG10…SG06 remain regressions and are executed by the SG-11R verification script.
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
elab "#sg11r_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.ScalarMatterTrigger,
    `SingularityLab.Geometry.ScalarPotential, `SingularityLab.Geometry.ScalarKGHP,
    `SingularityLab.Geometry.ScalarPointControls]
  -- every target module must be present and non-empty
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- conversion must not consume chronology / averages / genericity / completeness
  let notAllowed : List Name := [``LorentzSpacetime.IsChronological,
    ``LorentzSpacetime.TimelikePlateauAverage, ``LorentzSpacetime.ScalarTimelikePlateauAverage,
    ``LorentzSpacetime.CausalGeneric, ``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.TimelikeMatterPlateauAverage, ``LorentzSpacetime.NullMatterPlateauAverage]
  for r in [``LorentzSpacetime.originalTrigger_implies_matterBudget,
      ``LorentzSpacetime.originalTriggerDual_implies_matterBudget] do
    let (ds, _, _) := sgDepsMod env r
    let hits := notAllowed.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} consumes {hits}"
  -- the conversion must really be supplied by the proved NCC chain and the budget equivalences
  let convControls : List (Name × Name) := [
    (``LorentzSpacetime.originalTrigger_implies_matterBudget,
      ``LorentzSpacetime.scalar_nullRicciConvergence),
    (``LorentzSpacetime.scalar_nullHalfLine,
      ``LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage),
    (``LorentzSpacetime.originalTrigger_implies_matterBudget,
      ``LorentzSpacetime.trappedSurfaceMatterBudget_iff),
    (``LorentzSpacetime.originalTrigger_implies_matterBudget,
      ``LorentzSpacetime.reconvergingMatterBudget_iff),
    (``LorentzSpacetime.originalTriggerDual_implies_matterBudget,
      ``LorentzSpacetime.HPMatterBudgetTrappingConditionDual)]
  -- the original-trigger roots must really pass through SG-10's matter root
  let rootControls : List (Name × Name) := [
    (``LorentzSpacetime.hawking_penrose_scalar_via_matter,
      ``LorentzSpacetime.hawking_penrose_matterBudget),
    (``LorentzSpacetime.hawking_penrose_scalar_via_matter,
      ``LorentzSpacetime.originalTrigger_implies_matterBudget),
    (``LorentzSpacetime.hawking_penrose_scalar_via_matter_dual,
      ``LorentzSpacetime.hawking_penrose_matterBudget_dual),
    (``LorentzSpacetime.hawking_penrose_scalar_via_matter,
      ``LorentzSpacetime.TimelikeMatterPlateauAverage_scalarStress),
    (``LorentzSpacetime.hawking_penrose_scalar_via_matter,
      ``LorentzSpacetime.scalarStress),
    -- R2: the wrappers reach the accepted minimal root and the system projections
    (``LorentzSpacetime.hawking_penrose_scalarKG,
      ``LorentzSpacetime.hawking_penrose_scalar),
    (``LorentzSpacetime.hawking_penrose_scalarKG,
      ``LorentzSpacetime.SmoothEinsteinKGSystem.scalarEinstein),
    (``LorentzSpacetime.hawking_penrose_scalarKG,
      ``LorentzSpacetime.SmoothEinsteinKGSystem),
    (``LorentzSpacetime.hawking_penrose_scalarKG_witness,
      ``LorentzSpacetime.hawking_penrose_scalarKG),
    (``LorentzSpacetime.hawking_penrose_scalarKG_witness,
      ``LorentzSpacetime.exists_incomplete_end),
    (``LorentzSpacetime.hawking_penrose_scalarKG_via_matter,
      ``LorentzSpacetime.hawking_penrose_scalar_via_matter),
    (``LorentzSpacetime.SmoothEinsteinKGSystem,
      ``LorentzSpacetime.EinsteinKGSystem),
    (``LorentzSpacetime.SmoothEinsteinKGSystem.kleinGordon,
      ``LorentzSpacetime.KleinGordon),
    -- R4: the smoothness field is really used
    (``SingularityLab.Geometry.SmoothPotential.differentiable,
      ``ContDiff.differentiable),
    (``SingularityLab.Geometry.SmoothPotential.hasDerivAt,
      ``DifferentiableAt.hasDerivAt),
    (``SingularityLab.Geometry.SmoothPotential,
      ``ContDiff),
    -- R3: the actual scalar stress budget and the SG-10 point-source lemma
    (``SingularityLab.Geometry.phiU_scalarStress_matterBudget,
      ``SingularityLab.Geometry.phiU_scalarStress_indexCost_eq),
    (``SingularityLab.Geometry.phiU_scalarStress_matterBudget,
      ``LorentzSpacetime.matterPlateauFocusingBudget),
    (``SingularityLab.Geometry.phiU_scalarStress_indexCost_eq,
      ``SingularityLab.Geometry.phiU_scalarEFE),
    (``SingularityLab.Geometry.phiU_scalarStress_conjugate,
      ``LorentzSpacetime.exists_conjugate_of_matterPointBudget_along),
    (``SingularityLab.Geometry.phiU_scalarStress_conjugate,
      ``SingularityLab.Geometry.phiU_scalarStress_matterBudget),
    (``SingularityLab.Geometry.phiU_scalarStress_conjugate,
      ``LorentzSpacetime.matterPlateauFocusingBudget),
    (``SingularityLab.Geometry.phiU_scalarStress_conjugate,
      ``LorentzSpacetime.scalarStress),
    (``SingularityLab.Geometry.phiU_scalarStress_flux_gamN,
      ``LorentzSpacetime.scalarStress),
    -- controls: the smooth systems are inhabited and the negative control stays negative
    (``SingularityLab.Geometry.phiU_smoothSystem,
      ``SingularityLab.Geometry.phiU_EinsteinKG),
    (``SingularityLab.Geometry.phiZero_smoothSystem,
      ``SingularityLab.Geometry.phiZero_EinsteinKG),
    (``SingularityLab.Geometry.phiZero_smoothUPlusOne_EFE_fails,
      ``SingularityLab.Geometry.phiZero_UPlusOne_EFE_fails)]
  for (r, f) in convControls ++ rootControls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  -- structural: the SG-11 minimal root still must not consume Klein–Gordon; the scalar average,
  -- dform, covector and the independent stress stay free of Ricci data
  let ricciNames : List Name := [``LorentzSpacetime.ricA, ``LorentzMetric.ricci,
    ``LorentzMetric.ricciForm, ``LorentzMetric.scalarCurvature, ``LorentzMetric.einsteinForm]
  let (dsRoot, _, _) := sgDepsMod env ``LorentzSpacetime.hawking_penrose_scalar
  for f in [``LorentzSpacetime.KleinGordon, ``LorentzSpacetime.EinsteinKGSystem,
      ``LorentzSpacetime.boxChart, ``LorentzSpacetime.hessChart] do
    if dsRoot.contains f then
      throwError m!"SG-DEP FAIL: the minimal root reaches {f}"
  for r in [``LorentzSpacetime.ScalarTimelikePlateauAverage,
      ``LorentzSpacetime.scalarTimelikeIntegrand, ``SingularityLab.Geometry.ScalarField.dform,
      ``SingularityLab.Geometry.ScalarField.covector,
      ``LorentzSpacetime.scalarStressT] do
    let (ds, _, _) := sgDepsMod env r
    let hits := ricciNames.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on Ricci data {hits}"
  -- whether the R2 wrapper actually consumes the KG half (recorded, not required)
  let (dsKG, _, _) := sgDepsMod env ``LorentzSpacetime.hawking_penrose_scalarKG
  let kgReach := dsKG.contains ``LorentzSpacetime.KleinGordon
  logInfo m!"[dep-KG] hawking_penrose_scalarKG reaches KleinGordon: {kgReach} (expected: not required by the singularity argument)"
  let mut total := 0
  for (m, n) in counts do
    let (ds, own, off) := sgDepsMod env ``LorentzSpacetime.originalTrigger_implies_matterBudget
    total := total + own
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control: the module-based traversal must see private constants
  -- that the namespace-prefix traversal misses (a silently empty traversal would pass every check)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-11R modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; trigger conversion free of chronology/average/genericity/completeness; original-trigger roots pass through SG-10's matter root; smooth system is the SG-11 system for U.toFun; the R3 budget and conjugate use the actual scalarStress with phiU_scalarEFE and SG-10's point-source lemma; {convControls.length + rootControls.length} positive controls; minimal root still free of Klein–Gordon"

#sg_audit

#sg11r_dep_check

-- SG-11R results: axiom closures
#print axioms SingularityLab.Geometry.LorentzSpacetime.originalTrigger_implies_matterBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.originalTriggerDual_implies_matterBudget
#print axioms SingularityLab.Geometry.LorentzSpacetime.scalar_nullHalfLine
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_dual_witness
#print axioms SingularityLab.Geometry.SmoothPotential
#print axioms SingularityLab.Geometry.SmoothPotential.differentiable
#print axioms SingularityLab.Geometry.SmoothPotential.differentiableAt
#print axioms SingularityLab.Geometry.SmoothPotential.hasDerivAt
#print axioms SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem
#print axioms SingularityLab.Geometry.LorentzSpacetime.smoothEinsteinKGSystem_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.scalarEinstein
#print axioms SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.kleinGordon
#print axioms SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.box_eq_deriv
#print axioms SingularityLab.Geometry.smoothUZero
#print axioms SingularityLab.Geometry.smoothUMinusOne
#print axioms SingularityLab.Geometry.smoothUPlusOne
#print axioms SingularityLab.Geometry.smoothUZero_deriv
#print axioms SingularityLab.Geometry.smoothUMinusOne_deriv
#print axioms SingularityLab.Geometry.smoothUPlusOne_deriv
#print axioms SingularityLab.Geometry.phiU_smoothSystem
#print axioms SingularityLab.Geometry.phiZero_smoothSystem
#print axioms SingularityLab.Geometry.phiZero_smoothUPlusOne_EFE_fails
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_via_matter
#print axioms SingularityLab.Geometry.phiU_smoothSystem_inhabited
#print axioms SingularityLab.Geometry.phiZero_smoothSystem_inhabited
#print axioms SingularityLab.Geometry.phiU_scalarStress_flux_gamN
#print axioms SingularityLab.Geometry.phiU_scalarStress_indexCost_eq
#print axioms SingularityLab.Geometry.phiU_scalarStress_matterBudget
#print axioms SingularityLab.Geometry.phiU_scalarStress_conjugate
#print axioms SingularityLab.Geometry.phiU_scalarStress_conjugate_scope

-- SG-11R new definitions: complete printouts
#print SingularityLab.Geometry.SmoothPotential
#print SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem
#print SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation

open SingularityLab.Geometry
-- SG-11R headline types (pp.all)
set_option pp.all true in
#check @LorentzSpacetime.originalTrigger_implies_matterBudget
set_option pp.all true in
#check @LorentzSpacetime.originalTriggerDual_implies_matterBudget
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_via_matter
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_via_matter_dual
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_via_matter_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalar_via_matter_dual_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalarKG
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalarKG_dual
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalarKG_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalarKG_dual_witness
set_option pp.all true in
#check @LorentzSpacetime.hawking_penrose_scalarKG_via_matter
set_option pp.all true in
#check @LorentzSpacetime.SmoothEinsteinKGSystem
set_option pp.all true in
#check @SingularityLab.Geometry.SmoothPotential.hasDerivAt
set_option pp.all true in
#check @SingularityLab.Geometry.phiU_scalarStress_matterBudget
set_option pp.all true in
#check @SingularityLab.Geometry.phiU_scalarStress_conjugate

#sg_audit_local
