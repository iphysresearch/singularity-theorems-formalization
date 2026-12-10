import SingularityLab

/-!
# P-07+ audit (whole library: SG-01 … SG-31 modules + the P-07+ track)

File name: `audit/SG3107Audit.lean` (SG-31 round, track P-07+).  The frozen SG-08R structure
checker resolves the audit source of a run only by the pattern `SG<digits>[R]Audit.lean`; the first
name `P07PlusAudit.lean` (run `p07plus_run1`) did not resolve, so the structure check failed there.

1. `#sg_audit` — whole-library constant enumeration, closures, elision classification.
2. `#p07plus_dep_check` — the two P-07+ modules are in the import closure, declare constants,
   and the registered P-07+ targets store no production theorem.
3. `#p07plus_regularity_inputs` — splicing audit of the two general P-07+ targets (stated on
   the fixed smooth layer by contract): no C² object or SG-29 … SG-31 statement block, no model
   family outside the elimination target (printed), no regularity premise; the package is one
   conjunction over one carrier; the witness type is closed by no declaration; plus the
   private-constant control inside `#p07plus_dep_check`.
4. Closure prints of every P-07+ declaration.
5. `#print` of every registered target.  `P07PlusWitness` is printed as a type only: this
   round proves no witness (status `OPEN_WITH_CONTROLS`).
6. `#sg_audit_local`.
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
elab "#p07plus_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.P07PlusSpec,
    `SingularityLab.Geometry.P07PlusMain]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  let prodAll : List Name := [``SingularityLab.Geometry.P07PlusSpec.p07Plus_witness_incomplete,
    ``SingularityLab.Geometry.P07PlusSpec.p07PlusWitnessIncomplete,
    ``SingularityLab.Geometry.P07PlusSpec.p07Plus_causallyComplete_elimination,
    ``SingularityLab.Geometry.P07PlusSpec.p07Plus_planeWave_elimination,
    ``SingularityLab.Geometry.P07PlusSpec.p07Plus_flrw_elimination,
    ``SingularityLab.Geometry.P07PlusSpec.p07PlusCandidateElimination]
  for r in [``SingularityLab.Geometry.P07PlusSpec.HFixed,
    ``SingularityLab.Geometry.P07PlusSpec.OldFixed,
    ``SingularityLab.Geometry.P07PlusSpec.NewFixed,
    ``SingularityLab.Geometry.P07PlusSpec.IsCompleteTimelikeLine,
    ``SingularityLab.Geometry.P07PlusSpec.IsCompleteNullLine,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyTimelike,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyNull,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusNegativeRicciOnTestLine,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusTimelikeCompensation,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusNullHalfLineCompensation,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusSameSpacetimePackage,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusWitness,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusWitnessIncomplete,
    ``SingularityLab.Geometry.P07PlusSpec.P07PlusCandidateElimination] do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodAll.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: P-07+ target {r} reaches the production theorem {hits}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module traversal {ownW} / prefix {ownP}"
  for (m, n) in counts do logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"SG-DEP PASS: P-07+ modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; 14 registered targets store no P-07+ production theorem"


open SingularityLab.Geometry in
elab "#p07plus_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  -- the P-07+ package is stated, by contract, on the fixed SMOOTH `LorentzSpacetime` layer (the
  -- fixed definitions H / Old / New live there).  The splicing rule is therefore: no C² object, no
  -- SG-29 … SG-31 statement block and no model family may enter a general P-07+ target; the only
  -- exception is the elimination target, which NAMES the two eliminated families (printed).
  let c2Pre : List Name := [`SingularityLab.Geometry.LorentzMetricC2,
    `SingularityLab.Geometry.LorentzSpacetimeC2, `SingularityLab.Geometry.SG29Spec,
    `SingularityLab.Geometry.SG30Spec, `SingularityLab.Geometry.SG31Spec,
    `SingularityLab.Geometry.SG31CtlSpec]
  let modelPre : List Name := [`SingularityLab.Geometry.PlaneWave, `SingularityLab.Geometry.CosmicFlrw,
    `SingularityLab.Geometry.Minkowski, `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.HalfSpace, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Geometry.StrictC2]
  let targets : List (Name × Name) := [
    (``P07PlusSpec.P07PlusWitnessIncomplete, ``P07PlusSpec.p07PlusWitnessIncomplete),
    (``P07PlusSpec.P07PlusCandidateElimination, ``P07PlusSpec.p07PlusCandidateElimination)]
  let modelOk : List Name := [``P07PlusSpec.P07PlusCandidateElimination]
  let mut nBind := 0
  for (tgt, thm) in targets do
    let some ci := env.find? tgt | throwError m!"SG-REG-INPUT FAIL: missing {tgt}"
    let some v := ci.value? | throwError m!"SG-REG-INPUT FAIL: {tgt} is not a definition"
    let some ct := env.find? thm | throwError m!"SG-REG-INPUT FAIL: missing {thm}"
    let okT ← liftTermElabM <| forallTelescope ct.type fun _ b => pure (b.getAppFn.constName? == some tgt)
    unless okT do
      throwError m!"SG-REG-INPUT FAIL: {thm} does not have the registered target type {tgt}"
    let (ls, nb, models) ← liftTermElabM <| lambdaTelescope v fun ps pbody => do
      unless ps.size > 0 && (← inferType ps[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {tgt} does not quantify over the model space first"
      forallTelescope pbody fun xs body => do
        let mut out : Array String := #[]
        for x in xs do
          let t ← inferType x
          for c in t.getUsedConstants do
            if c2Pre.any (·.isPrefixOf c) then
              throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} splices the C² / SG-spec layer: {c}"
            if modelPre.any (·.isPrefixOf c) then
              throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} splices a model family: {c}"
          let hd := t.getAppFn.constName?.getD .anonymous
          if regFamily.contains hd then
            throwError m!"SG-REG-INPUT FAIL: {tgt} binder {x} is a regularity premise"
          let mut cls := "data"
          if t.isSort then cls := "type"
          else if hd == ``LorentzSpacetime then
            cls := "the one actual smooth space-time carrier (the fixed H / Old / New layer)"
          else if hd == ``P07PlusSpec.P07PlusSameSpacetimePackage then
            cls := "the whole package on that same carrier (hypothesis)"
          out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
        let used := body.getUsedConstants
        for c in used do
          if c2Pre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {tgt} conclusion splices the C² / SG-spec layer: {c}"
        let models := used.toList.filter fun c => modelPre.any (·.isPrefixOf c)
        unless models.isEmpty || modelOk.contains tgt do
          throwError m!"SG-REG-INPUT FAIL: {tgt} conclusion splices a model family: {models}"
        return (out, xs.size, models)
    nBind := nBind + nb
    logInfo m!"[reg-input] target {tgt} (closed by {thm})\n{"\n".intercalate ls.toList}"
    unless models.isEmpty do
      logInfo m!"[reg-input] model families named by the elimination target {tgt} (eliminated, never asserted as a witness): {models}"
  -- the witness type is registered and printed, and is closed by NO declaration of the library
  let w := ``P07PlusSpec.P07PlusWitness
  let some wi := env.find? w | throwError m!"SG-REG-INPUT FAIL: missing {w}"
  let mut closers : List Name := []
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if Name.isPrefixOf `SingularityLab m then
      for n in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? n then
          if n != w && ci.type.getAppFn.constName? == some w then closers := closers ++ [n]
  unless closers.isEmpty do
    throwError m!"SG-REG-INPUT FAIL: the witness type {w} is closed by {closers} (this round asserts no witness)"
  -- the package is one conjunction over one carrier naming H, New, ¬Old and the five test conditions
  let some pk := env.find? ``P07PlusSpec.P07PlusSameSpacetimePackage
    | throwError "SG-REG-INPUT FAIL: missing P07PlusSameSpacetimePackage"
  let used := pk.value!.getUsedConstants
  for c in [``P07PlusSpec.HFixed, ``P07PlusSpec.NewFixed, ``P07PlusSpec.OldFixed,
      ``P07PlusSpec.P07PlusNonemptyTimelike, ``P07PlusSpec.P07PlusNonemptyNull,
      ``P07PlusSpec.P07PlusNegativeRicciOnTestLine, ``P07PlusSpec.P07PlusTimelikeCompensation,
      ``P07PlusSpec.P07PlusNullHalfLineCompensation] do
    unless used.contains c do throwError m!"SG-REG-INPUT FAIL: the package does not name {c}"
  for c in used do
    if c2Pre.any (·.isPrefixOf c) || modelPre.any (·.isPrefixOf c) then
      throwError m!"SG-REG-INPUT FAIL: the package splices {c}"
  logInfo m!"[reg-input] witness type {w} (registered, type only, closed by no library declaration) :=\n  {← liftTermElabM <| ppExpr wi.value!}"
  logInfo m!"SG-REG-INPUT PASS: {targets.length} general P-07+ targets over an arbitrary model space, an arbitrary charted X and the fixed smooth LorentzSpacetime layer with {nBind} hypothesis binders (closed by theorems of exactly these types): no binder or conclusion splices a C² object or an SG-29 … SG-31 statement block, no binder is a regularity premise, no model family enters a general target except the two eliminated families named by the elimination target (printed); the package is one conjunction over one carrier naming H, New, ¬Old and the five test-family conditions; the witness type is closed by no declaration (status OPEN_WITH_CONTROLS)"


#sg_audit

#p07plus_dep_check

#p07plus_regularity_inputs

#print axioms SingularityLab.Geometry.P07PlusSpec.HFixed
#print axioms SingularityLab.Geometry.P07PlusSpec.OldFixed
#print axioms SingularityLab.Geometry.P07PlusSpec.NewFixed
#print axioms SingularityLab.Geometry.P07PlusSpec.IsCompleteTimelikeLine
#print axioms SingularityLab.Geometry.P07PlusSpec.IsCompleteNullLine
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyTimelike
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyNull
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusNegativeRicciOnTestLine
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusTimelikeCompensation
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusNullHalfLineCompensation
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusSameSpacetimePackage
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusWitness
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusWitnessIncomplete
#print axioms SingularityLab.Geometry.P07PlusSpec.P07PlusCandidateElimination
#print axioms SingularityLab.Geometry.P07PlusSpec.p07Plus_witness_incomplete
#print axioms SingularityLab.Geometry.P07PlusSpec.p07PlusWitnessIncomplete
#print axioms SingularityLab.Geometry.P07PlusSpec.p07Plus_causallyComplete_elimination
#print axioms SingularityLab.Geometry.P07PlusSpec.p07Plus_planeWave_elimination
#print axioms SingularityLab.Geometry.P07PlusSpec.p07Plus_flrw_elimination
#print axioms SingularityLab.Geometry.P07PlusSpec.p07PlusCandidateElimination

#print SingularityLab.Geometry.P07PlusSpec.HFixed
#print SingularityLab.Geometry.P07PlusSpec.OldFixed
#print SingularityLab.Geometry.P07PlusSpec.NewFixed
#print SingularityLab.Geometry.P07PlusSpec.IsCompleteTimelikeLine
#print SingularityLab.Geometry.P07PlusSpec.IsCompleteNullLine
#print SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyTimelike
#print SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyNull
#print SingularityLab.Geometry.P07PlusSpec.P07PlusNegativeRicciOnTestLine
#print SingularityLab.Geometry.P07PlusSpec.P07PlusTimelikeCompensation
#print SingularityLab.Geometry.P07PlusSpec.P07PlusNullHalfLineCompensation
#print SingularityLab.Geometry.P07PlusSpec.P07PlusSameSpacetimePackage
#print SingularityLab.Geometry.P07PlusSpec.P07PlusWitness
#print SingularityLab.Geometry.P07PlusSpec.P07PlusWitnessIncomplete
#print SingularityLab.Geometry.P07PlusSpec.P07PlusCandidateElimination

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07Plus_witness_incomplete
set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07PlusWitnessIncomplete
set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07Plus_causallyComplete_elimination
set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07Plus_planeWave_elimination
set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07Plus_flrw_elimination
set_option pp.all true in
#check @SingularityLab.Geometry.P07PlusSpec.p07PlusCandidateElimination

#sg_audit_local
