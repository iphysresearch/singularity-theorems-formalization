import SingularityLab

/-!
# SG-16 audit (whole library: SG-01 … SG-16 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG15Audit.lean`.)
2. `#sg16_dep_check` — dependency layering for the seven SG-16 modules:
   * the **scalar objects** `total`/`pastPart`/`futurePart`/`IsL1` and the **profiles**
     `plateau3`/`plateauDiff` reach no averaged condition (`plateauQ`, `halfQ`, the three scalar
     average predicates), no space-time average/New/H notion, no `Filter.Tendsto`, no HP theorem
     and no SG-16 theorem: no limit, integral inequality or average conclusion is stored in a
     definition;
   * the **space-time L¹ domains / integral readings** additionally reach no model object;
   * the **scalar results** reach no space-time object or model profile; the **arbitrary-S
     bridges** reach no plane-wave object or profile (model independence) and no HP theorem; the
     controls reach no HP theorem;
   * positive controls: dominated convergence, the old `bumpAt_eq_one/zero`, the honest
     interval/set-integral identification, `integral_comp_neg_Ioi`, `integral_add_compl`, the
     original averaged definitions, the FTC, `continuous_ricA_null`, `fluxT_eq_ricA_null_pointwise`,
     `EinsteinEquation`, `ricA_affine`, the affine change of variables, the actual `γT`/`γN`
     lines and `not_causalGeneric` are on the proof paths; the `controlQ` null-half failure uses
     the actual `γN`, `ricA_gamN` and the old `halfQ_controlQ_three`.
3. `#print axioms` of every SG-16 declaration, `#print` of the new definitions, `pp.all` of the
   headline types; the fixed expected-type harness is `audit/SG16Expected.lean`.
4. `#sg_audit_local` (audit source self-coverage).

SG15Audit / SG15Expected / SG14Audit / SG14Expected / … / SG06 remain regressions, executed by
`scripts/sg16_verify.sh`.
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
elab "#sg16_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.MatrixODE.AverageIntegral,
    `SingularityLab.MatrixODE.AverageIntegralControls,
    `SingularityLab.MatrixODE.AverageIntegralLimit,
    `SingularityLab.MatrixODE.PulseControls,
    `SingularityLab.Geometry.AverageIntegralDomain,
    `SingularityLab.Geometry.AverageIntegralBridge,
    `SingularityLab.Geometry.PlaneWaveIntegral]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  -- HP theorems and conclusions (as in the SG-15 audit)
  let hpConcl : List Name := [``LorentzSpacetime.IsCausallyComplete,
    ``LorentzSpacetime.exists_incomplete_end, ``LorentzSpacetime.AllCausalGeodesicsConjugate,
    ``LorentzSpacetime.IsFutureTrapped, ``LorentzSpacetime.hawking_penrose,
    ``LorentzSpacetime.hawking_penrose_classical, ``LorentzSpacetime.hawking_penrose_classical_witness,
    ``LorentzSpacetime.hawking_penrose_classical_area, ``LorentzSpacetime.hawking_penrose_halfline,
    ``LorentzSpacetime.hawking_penrose_halfline_witness]
  -- averaged conditions, limits and the original New/H ingredients (never stored in a definition)
  let avg : List Name := [``SingularityLab.MatrixODE.plateauQ, ``SingularityLab.MatrixODE.halfQ,
    ``SingularityLab.MatrixODE.PlateauAverageNonneg, ``SingularityLab.MatrixODE.ForwardHalfPlateauAverage,
    ``SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage, ``LorentzSpacetime.TimelikePlateauAverage,
    ``LorentzSpacetime.NullPlateauAverage, ``LorentzSpacetime.NullHalfLinePlateauAverage,
    ``LorentzSpacetime.RicciConvergence, ``LorentzSpacetime.CausalGeneric,
    ``LorentzSpacetime.IsChronological, ``LorentzSpacetime.HPTrappingCondition, ``Filter.Tendsto]
  -- model objects (the arbitrary-S bridges and the scalar layer must not use them)
  let model : List Name := [``PlaneWave.spacetime, ``PlaneWave.metric, ``PlaneWave.g,
    ``PlaneWave.gamT, ``PlaneWave.gamN, ``PlaneWave.ricA_affine, ``SingularityLab.MatrixODE.controlQ,
    ``SingularityLab.MatrixODE.plateau3, ``SingularityLab.MatrixODE.plateauDiff]
  -- every SG-16 theorem
  let thms : List Name := [``SingularityLab.MatrixODE.total_eq_pastPart_add_futurePart,
    ``SingularityLab.MatrixODE.futurePart_neg,
    ``SingularityLab.MatrixODE.bumpAt_sq_mem,
    ``SingularityLab.MatrixODE.plateauQ_eq_integral,
    ``SingularityLab.MatrixODE.halfQ_eq_setIntegral,
    ``SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul,
    ``SingularityLab.MatrixODE.tendsto_plateauQ,
    ``SingularityLab.MatrixODE.tendsto_halfQ,
    ``SingularityLab.MatrixODE.tendsto_halfQ_refl,
    ``SingularityLab.MatrixODE.nonneg_iff_of_tendsto,
    ``SingularityLab.MatrixODE.plateauAverageNonneg_iff,
    ``SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero,
    ``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_past_le_total,
    ``SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalf_implies_nullRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero,
    ``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_kappa_fluxT,
    ``SingularityLab.Geometry.LorentzSpacetime.integrable_ricA_iff_integrable_fluxT_null,
    ``SingularityLab.Geometry.LorentzSpacetime.setIntegral_ricA_eq_kappa_fluxT_null,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicL1_iff_nullFluxL1,
    ``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts,
    ``SingularityLab.MatrixODE.total_eq_intervalIntegral,
    ``SingularityLab.MatrixODE.pastPart_comp_add_right,
    ``SingularityLab.MatrixODE.integrable_plateau,
    ``SingularityLab.MatrixODE.total_plateau_eq,
    ``SingularityLab.MatrixODE.total_plateau_pos,
    ``SingularityLab.MatrixODE.pastPart_plateau_nonneg,
    ``SingularityLab.MatrixODE.pastPart_plateau_mono,
    ``SingularityLab.MatrixODE.pastPart_plateau_le_total,
    ``SingularityLab.MatrixODE.plateau3_eq_zero,
    ``SingularityLab.MatrixODE.hasCompactSupport_plateau3,
    ``SingularityLab.MatrixODE.integrable_plateau3,
    ``SingularityLab.MatrixODE.plateau3_eq,
    ``SingularityLab.MatrixODE.total_plateau3,
    ``SingularityLab.MatrixODE.pastPart_plateau3,
    ``SingularityLab.MatrixODE.twoSidedHalf_plateau3,
    ``SingularityLab.MatrixODE.integrable_controlQ,
    ``SingularityLab.MatrixODE.total_controlQ,
    ``SingularityLab.MatrixODE.futurePart_controlQ_three,
    ``SingularityLab.MatrixODE.futurePart_controlQ_three_neg,
    ``SingularityLab.MatrixODE.integrable_plateauDiff,
    ``SingularityLab.MatrixODE.total_plateauDiff,
    ``SingularityLab.MatrixODE.plateauDiff_zero,
    ``SingularityLab.MatrixODE.plateauDiff_control,
    ``SingularityLab.MatrixODE.contDiff_plateau3,
    ``SingularityLab.MatrixODE.plateau3_zero,
    ``SingularityLab.Geometry.PlaneWave.ricA_integrable_total,
    ``SingularityLab.Geometry.PlaneWave.ricL1,
    ``SingularityLab.Geometry.PlaneWave.total_ricA_nonneg,
    ``SingularityLab.Geometry.PlaneWave.not_ricciConvergence_of_neg,
    ``SingularityLab.Geometry.PlaneWave.plateau3_integrable_ricA,
    ``SingularityLab.Geometry.PlaneWave.plateau3_new,
    ``SingularityLab.Geometry.PlaneWave.plateau3_ricA_zero,
    ``SingularityLab.Geometry.PlaneWave.plateau3_not_ricciConvergence,
    ``SingularityLab.Geometry.PlaneWave.plateau3_not_causalGeneric,
    ``SingularityLab.Geometry.PlaneWave.plateau3_control,
    ``SingularityLab.Geometry.PlaneWave.controlQ_integrable_ricA,
    ``SingularityLab.Geometry.PlaneWave.controlQ_total_nonneg,
    ``SingularityLab.Geometry.PlaneWave.controlQ_ricNonneg,
    ``SingularityLab.Geometry.PlaneWave.controlQ_fullLine,
    ``SingularityLab.Geometry.PlaneWave.controlQ_futurePart_ricA_gamN_three,
    ``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage,
    ``SingularityLab.Geometry.PlaneWave.controlQ_not_causalGeneric,
    ``SingularityLab.Geometry.PlaneWave.controlQ_separation]
  -- (1) transparent scalar objects and profiles: no averaged condition/limit/New/H notion, no
  --     integrability, no SG-16 theorem (total/pastPart/futurePart are bare Lebesgue integrals)
  let sDefs : List Name := [``SingularityLab.MatrixODE.total,
    ``SingularityLab.MatrixODE.pastPart,
    ``SingularityLab.MatrixODE.futurePart,
    ``SingularityLab.MatrixODE.IsL1,
    ``SingularityLab.MatrixODE.plateau3,
    ``SingularityLab.MatrixODE.plateauDiff]
  for r in sDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ avg ++ thms).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition {r} reaches {hits}"
  -- (2) space-time L¹ domains / integral readings: no averaged condition, New/H notion, limit,
  --     model object or SG-16 theorem
  let dDefs : List Name := [``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicL1,
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicL1,
    ``SingularityLab.Geometry.LorentzSpacetime.timelikeRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicPastNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicFutureNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.NullFluxL1]
  for r in dDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ avg ++ model ++ thms).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: domain definition {r} reaches {hits}"
  -- (3) scalar limits / classification: no space-time object, no model profile, no HP theorem
  let sc : List Name := [``SingularityLab.MatrixODE.total_eq_pastPart_add_futurePart,
    ``SingularityLab.MatrixODE.futurePart_neg,
    ``SingularityLab.MatrixODE.bumpAt_sq_mem,
    ``SingularityLab.MatrixODE.plateauQ_eq_integral,
    ``SingularityLab.MatrixODE.halfQ_eq_setIntegral,
    ``SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul,
    ``SingularityLab.MatrixODE.tendsto_plateauQ,
    ``SingularityLab.MatrixODE.tendsto_halfQ,
    ``SingularityLab.MatrixODE.tendsto_halfQ_refl,
    ``SingularityLab.MatrixODE.nonneg_iff_of_tendsto,
    ``SingularityLab.MatrixODE.plateauAverageNonneg_iff,
    ``SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total,
    ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero]
  for r in sc do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ model ++ [``LorentzSpacetime.ricA]).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: scalar result {r} reaches {hits}"
  -- (4) arbitrary-S geometric and matter bridges: no model object, no HP theorem
  let br : List Name := [``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_past_le_total,
    ``SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalf_implies_nullRicNonneg,
    ``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero,
    ``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_kappa_fluxT,
    ``SingularityLab.Geometry.LorentzSpacetime.integrable_ricA_iff_integrable_fluxT_null,
    ``SingularityLab.Geometry.LorentzSpacetime.setIntegral_ricA_eq_kappa_fluxT_null,
    ``SingularityLab.Geometry.LorentzSpacetime.nullRicL1_iff_nullFluxL1,
    ``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC,
    ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts]
  for r in br do
    let (ds, _, _) := sgDepsMod env r
    let hits := (hpConcl ++ model).filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: arbitrary-S bridge {r} reaches {hits}"
  -- (5) controls: no HP theorem
  let ctl : List Name := [``SingularityLab.MatrixODE.total_eq_intervalIntegral,
    ``SingularityLab.MatrixODE.pastPart_comp_add_right,
    ``SingularityLab.MatrixODE.integrable_plateau,
    ``SingularityLab.MatrixODE.total_plateau_eq,
    ``SingularityLab.MatrixODE.total_plateau_pos,
    ``SingularityLab.MatrixODE.pastPart_plateau_nonneg,
    ``SingularityLab.MatrixODE.pastPart_plateau_mono,
    ``SingularityLab.MatrixODE.pastPart_plateau_le_total,
    ``SingularityLab.MatrixODE.plateau3_eq_zero,
    ``SingularityLab.MatrixODE.hasCompactSupport_plateau3,
    ``SingularityLab.MatrixODE.integrable_plateau3,
    ``SingularityLab.MatrixODE.plateau3_eq,
    ``SingularityLab.MatrixODE.total_plateau3,
    ``SingularityLab.MatrixODE.pastPart_plateau3,
    ``SingularityLab.MatrixODE.twoSidedHalf_plateau3,
    ``SingularityLab.MatrixODE.integrable_controlQ,
    ``SingularityLab.MatrixODE.total_controlQ,
    ``SingularityLab.MatrixODE.futurePart_controlQ_three,
    ``SingularityLab.MatrixODE.futurePart_controlQ_three_neg,
    ``SingularityLab.MatrixODE.integrable_plateauDiff,
    ``SingularityLab.MatrixODE.total_plateauDiff,
    ``SingularityLab.MatrixODE.plateauDiff_zero,
    ``SingularityLab.MatrixODE.plateauDiff_control,
    ``SingularityLab.MatrixODE.contDiff_plateau3,
    ``SingularityLab.MatrixODE.plateau3_zero,
    ``SingularityLab.Geometry.PlaneWave.ricA_integrable_total,
    ``SingularityLab.Geometry.PlaneWave.ricL1,
    ``SingularityLab.Geometry.PlaneWave.total_ricA_nonneg,
    ``SingularityLab.Geometry.PlaneWave.not_ricciConvergence_of_neg,
    ``SingularityLab.Geometry.PlaneWave.plateau3_integrable_ricA,
    ``SingularityLab.Geometry.PlaneWave.plateau3_new,
    ``SingularityLab.Geometry.PlaneWave.plateau3_ricA_zero,
    ``SingularityLab.Geometry.PlaneWave.plateau3_not_ricciConvergence,
    ``SingularityLab.Geometry.PlaneWave.plateau3_not_causalGeneric,
    ``SingularityLab.Geometry.PlaneWave.plateau3_control,
    ``SingularityLab.Geometry.PlaneWave.controlQ_integrable_ricA,
    ``SingularityLab.Geometry.PlaneWave.controlQ_total_nonneg,
    ``SingularityLab.Geometry.PlaneWave.controlQ_ricNonneg,
    ``SingularityLab.Geometry.PlaneWave.controlQ_fullLine,
    ``SingularityLab.Geometry.PlaneWave.controlQ_futurePart_ricA_gamN_three,
    ``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage,
    ``SingularityLab.Geometry.PlaneWave.controlQ_not_causalGeneric,
    ``SingularityLab.Geometry.PlaneWave.controlQ_separation]
  for r in ctl do
    let (ds, _, _) := sgDepsMod env r
    let hits := hpConcl.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: control {r} reaches {hits}"
  -- positive controls: the actual objects are on the proof paths
  let pos : List (Name × Name) := [(``SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul, ``MeasureTheory.tendsto_integral_filter_of_dominated_convergence),
    (``SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul, ``SingularityLab.MatrixODE.bumpAt_eq_one),
    (``SingularityLab.MatrixODE.plateauQ_eq_integral, ``SingularityLab.MatrixODE.plateauQ),
    (``SingularityLab.MatrixODE.plateauQ_eq_integral, ``SingularityLab.MatrixODE.bumpAt_eq_zero),
    (``SingularityLab.MatrixODE.plateauQ_eq_integral, ``intervalIntegral.integral_of_le),
    (``SingularityLab.MatrixODE.plateauQ_eq_integral, ``MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero),
    (``SingularityLab.MatrixODE.halfQ_eq_setIntegral, ``SingularityLab.MatrixODE.halfQ),
    (``SingularityLab.MatrixODE.halfQ_eq_setIntegral, ``MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero),
    (``SingularityLab.MatrixODE.tendsto_plateauQ, ``SingularityLab.MatrixODE.plateauQ_eq_integral),
    (``SingularityLab.MatrixODE.tendsto_plateauQ, ``SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul),
    (``SingularityLab.MatrixODE.tendsto_halfQ, ``SingularityLab.MatrixODE.halfQ_eq_setIntegral),
    (``SingularityLab.MatrixODE.tendsto_halfQ_refl, ``SingularityLab.MatrixODE.futurePart_neg),
    (``SingularityLab.MatrixODE.futurePart_neg, ``integral_comp_neg_Ioi),
    (``SingularityLab.MatrixODE.total_eq_pastPart_add_futurePart, ``MeasureTheory.integral_add_compl),
    (``SingularityLab.MatrixODE.plateauAverageNonneg_iff, ``SingularityLab.MatrixODE.PlateauAverageNonneg),
    (``SingularityLab.MatrixODE.plateauAverageNonneg_iff, ``SingularityLab.MatrixODE.nonneg_iff_of_tendsto),
    (``SingularityLab.MatrixODE.plateauAverageNonneg_iff, ``SingularityLab.MatrixODE.tendsto_plateauQ),
    (``SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff, ``SingularityLab.MatrixODE.ForwardHalfPlateauAverage),
    (``SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff, ``SingularityLab.MatrixODE.tendsto_halfQ),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff, ``SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff, ``SingularityLab.MatrixODE.futurePart_neg),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero, ``Continuous.integral_hasStrictDerivAt),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero, ``intervalIntegral.integral_Iic_sub_Iic),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_of_nonneg),
    (``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg, ``SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg, ``SingularityLab.MatrixODE.plateauAverageNonneg_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg, ``SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts, ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff),
    (``SingularityLab.Geometry.LorentzSpacetime.nullHalf_implies_nullRicNonneg, ``SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.nullPlateauAverage),
    (``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero, ``SingularityLab.Geometry.LorentzSpacetime.continuous_ricA_null),
    (``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero),
    (``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_kappa_fluxT, ``SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null_pointwise),
    (``SingularityLab.Geometry.LorentzSpacetime.ricA_eq_kappa_fluxT, ``SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation),
    (``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC, ``SingularityLab.Geometry.LorentzSpacetime.nullRicL1_iff_nullFluxL1),
    (``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts, ``SingularityLab.Geometry.LorentzSpacetime.setIntegral_ricA_eq_kappa_fluxT_null),
    (``SingularityLab.Geometry.PlaneWave.ricA_integrable_total, ``SingularityLab.Geometry.PlaneWave.ricA_affine),
    (``SingularityLab.Geometry.PlaneWave.ricA_integrable_total, ``MeasureTheory.Measure.integral_comp_mul_left),
    (``SingularityLab.Geometry.PlaneWave.ricA_integrable_total, ``MeasureTheory.Integrable.comp_mul_left'),
    (``SingularityLab.Geometry.PlaneWave.ricA_integrable_total, ``SingularityLab.Geometry.PlaneWave.spacetime),
    (``SingularityLab.MatrixODE.twoSidedHalf_plateau3, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total),
    (``SingularityLab.MatrixODE.twoSidedHalf_plateau3, ``SingularityLab.MatrixODE.pastPart_plateau3),
    (``SingularityLab.MatrixODE.total_plateau3, ``SingularityLab.MatrixODE.two_le_integral_plateau),
    (``SingularityLab.MatrixODE.pastPart_plateau3, ``SingularityLab.MatrixODE.pastPart_comp_add_right),
    (``SingularityLab.MatrixODE.total_controlQ, ``SingularityLab.MatrixODE.integral_controlQ),
    (``SingularityLab.MatrixODE.futurePart_controlQ_three, ``SingularityLab.MatrixODE.halfQ_controlQ_three),
    (``SingularityLab.MatrixODE.futurePart_controlQ_three, ``SingularityLab.MatrixODE.tendsto_halfQ),
    (``SingularityLab.MatrixODE.plateauDiff_control, ``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero),
    (``SingularityLab.Geometry.PlaneWave.plateau3_new, ``SingularityLab.Geometry.PlaneWave.timelikePlateauAverage),
    (``SingularityLab.Geometry.PlaneWave.plateau3_new, ``SingularityLab.Geometry.PlaneWave.nullHalfLinePlateauAverage),
    (``SingularityLab.Geometry.PlaneWave.plateau3_new, ``SingularityLab.MatrixODE.twoSidedHalf_plateau3),
    (``SingularityLab.Geometry.PlaneWave.plateau3_ricA_zero, ``SingularityLab.Geometry.PlaneWave.ricA_gamT),
    (``SingularityLab.Geometry.PlaneWave.plateau3_ricA_zero, ``SingularityLab.Geometry.PlaneWave.ricA_gamN),
    (``SingularityLab.Geometry.PlaneWave.plateau3_not_ricciConvergence, ``SingularityLab.Geometry.PlaneWave.gamN_null),
    (``SingularityLab.Geometry.PlaneWave.plateau3_not_ricciConvergence, ``SingularityLab.Geometry.PlaneWave.ricA_gamN),
    (``SingularityLab.Geometry.PlaneWave.plateau3_control, ``SingularityLab.Geometry.PlaneWave.isMaximal_gamT),
    (``SingularityLab.Geometry.PlaneWave.plateau3_control, ``SingularityLab.Geometry.PlaneWave.gamT_timelike),
    (``SingularityLab.Geometry.PlaneWave.plateau3_control, ``SingularityLab.Geometry.PlaneWave.isMaximal_gamN),
    (``SingularityLab.Geometry.PlaneWave.plateau3_control, ``SingularityLab.Geometry.PlaneWave.not_causalGeneric),
    (``SingularityLab.Geometry.PlaneWave.plateau3_control, ``SingularityLab.Geometry.PlaneWave.ricL1),
    (``SingularityLab.Geometry.PlaneWave.controlQ_fullLine, ``SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg),
    (``SingularityLab.Geometry.PlaneWave.controlQ_fullLine, ``SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg),
    (``SingularityLab.Geometry.PlaneWave.controlQ_fullLine, ``SingularityLab.Geometry.PlaneWave.ricA_integrable_total),
    (``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage, ``SingularityLab.Geometry.PlaneWave.gamN_null),
    (``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage, ``SingularityLab.Geometry.PlaneWave.isMaximal_gamN),
    (``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage, ``SingularityLab.Geometry.PlaneWave.ricA_gamN),
    (``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage, ``SingularityLab.MatrixODE.futurePart_controlQ_three),
    (``SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage, ``SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts),
    (``SingularityLab.Geometry.PlaneWave.controlQ_separation, ``SingularityLab.Geometry.PlaneWave.isMaximal_gamT),
    (``SingularityLab.Geometry.PlaneWave.controlQ_separation, ``SingularityLab.Geometry.PlaneWave.not_causalGeneric)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  -- private/generated constant control (copied from the SG-15 audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-16 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {sDefs.length} scalar definitions/profiles free of averaged conditions, limits, New/H notions, HP theorems and every SG-16 theorem; {dDefs.length} space-time domain definitions additionally free of model objects; {sc.length} scalar results free of space-time objects, model profiles and HP theorems; {br.length} arbitrary-S bridges free of model objects and HP theorems; {ctl.length} controls free of HP theorems; {pos.length} positive controls (dominated convergence, bumpAt_eq_one/zero, interval/set-integral identification, integral_comp_neg_Ioi, integral_add_compl, original averaged definitions, FTC, continuous_ricA_null, fluxT_eq_ricA_null_pointwise, EinsteinEquation, ricA_affine, affine change of variables, two_le_integral_plateau, integral_controlQ, halfQ_controlQ_three, actual gamT/gamN lines, not_causalGeneric)"

#sg_audit

#sg16_dep_check

#print axioms SingularityLab.MatrixODE.total
#print axioms SingularityLab.MatrixODE.pastPart
#print axioms SingularityLab.MatrixODE.futurePart
#print axioms SingularityLab.MatrixODE.IsL1
#print axioms SingularityLab.MatrixODE.plateau3
#print axioms SingularityLab.MatrixODE.contDiff_plateau3
#print axioms SingularityLab.MatrixODE.plateau3_zero
#print axioms SingularityLab.MatrixODE.plateauDiff
#print axioms SingularityLab.MatrixODE.total_eq_pastPart_add_futurePart
#print axioms SingularityLab.MatrixODE.futurePart_neg
#print axioms SingularityLab.MatrixODE.bumpAt_sq_mem
#print axioms SingularityLab.MatrixODE.plateauQ_eq_integral
#print axioms SingularityLab.MatrixODE.halfQ_eq_setIntegral
#print axioms SingularityLab.MatrixODE.tendsto_integral_bumpAt_sq_mul
#print axioms SingularityLab.MatrixODE.tendsto_plateauQ
#print axioms SingularityLab.MatrixODE.tendsto_halfQ
#print axioms SingularityLab.MatrixODE.tendsto_halfQ_refl
#print axioms SingularityLab.MatrixODE.nonneg_iff_of_tendsto
#print axioms SingularityLab.MatrixODE.plateauAverageNonneg_iff
#print axioms SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero
#print axioms SingularityLab.MatrixODE.total_eq_intervalIntegral
#print axioms SingularityLab.MatrixODE.pastPart_comp_add_right
#print axioms SingularityLab.MatrixODE.integrable_plateau
#print axioms SingularityLab.MatrixODE.total_plateau_eq
#print axioms SingularityLab.MatrixODE.total_plateau_pos
#print axioms SingularityLab.MatrixODE.pastPart_plateau_nonneg
#print axioms SingularityLab.MatrixODE.pastPart_plateau_mono
#print axioms SingularityLab.MatrixODE.pastPart_plateau_le_total
#print axioms SingularityLab.MatrixODE.plateau3_eq_zero
#print axioms SingularityLab.MatrixODE.hasCompactSupport_plateau3
#print axioms SingularityLab.MatrixODE.integrable_plateau3
#print axioms SingularityLab.MatrixODE.plateau3_eq
#print axioms SingularityLab.MatrixODE.total_plateau3
#print axioms SingularityLab.MatrixODE.pastPart_plateau3
#print axioms SingularityLab.MatrixODE.twoSidedHalf_plateau3
#print axioms SingularityLab.MatrixODE.integrable_controlQ
#print axioms SingularityLab.MatrixODE.total_controlQ
#print axioms SingularityLab.MatrixODE.futurePart_controlQ_three
#print axioms SingularityLab.MatrixODE.futurePart_controlQ_three_neg
#print axioms SingularityLab.MatrixODE.integrable_plateauDiff
#print axioms SingularityLab.MatrixODE.total_plateauDiff
#print axioms SingularityLab.MatrixODE.plateauDiff_zero
#print axioms SingularityLab.MatrixODE.plateauDiff_control
#print axioms SingularityLab.Geometry.LorentzSpacetime.TimelikeRicL1
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikeRicNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullRicL1
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicPastNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicFutureNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullFluxL1
#print axioms SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_past_le_total
#print axioms SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullHalf_implies_nullRicNonneg
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero
#print axioms SingularityLab.Geometry.LorentzSpacetime.ricA_eq_kappa_fluxT
#print axioms SingularityLab.Geometry.LorentzSpacetime.integrable_ricA_iff_integrable_fluxT_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.setIntegral_ricA_eq_kappa_fluxT_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullRicL1_iff_nullFluxL1
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC
#print axioms SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts
#print axioms SingularityLab.Geometry.PlaneWave.ricA_integrable_total
#print axioms SingularityLab.Geometry.PlaneWave.ricL1
#print axioms SingularityLab.Geometry.PlaneWave.total_ricA_nonneg
#print axioms SingularityLab.Geometry.PlaneWave.not_ricciConvergence_of_neg
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_integrable_ricA
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_new
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_ricA_zero
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_not_ricciConvergence
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_not_causalGeneric
#print axioms SingularityLab.Geometry.PlaneWave.plateau3_control
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_integrable_ricA
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_total_nonneg
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_ricNonneg
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_fullLine
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_futurePart_ricA_gamN_three
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_not_causalGeneric
#print axioms SingularityLab.Geometry.PlaneWave.controlQ_separation

#print SingularityLab.MatrixODE.total
#print SingularityLab.MatrixODE.pastPart
#print SingularityLab.MatrixODE.futurePart
#print SingularityLab.MatrixODE.IsL1
#print SingularityLab.MatrixODE.plateau3
#print SingularityLab.MatrixODE.plateauDiff
#print SingularityLab.Geometry.LorentzSpacetime.TimelikeRicL1
#print SingularityLab.Geometry.LorentzSpacetime.NullRicL1
#print SingularityLab.Geometry.LorentzSpacetime.timelikeRicNonneg
#print SingularityLab.Geometry.LorentzSpacetime.nullRicNonneg
#print SingularityLab.Geometry.LorentzSpacetime.nullRicPastNonneg
#print SingularityLab.Geometry.LorentzSpacetime.nullRicFutureNonneg
#print SingularityLab.Geometry.LorentzSpacetime.NullFluxL1

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.MatrixODE.tendsto_plateauQ
set_option pp.all true in
#check @SingularityLab.MatrixODE.tendsto_halfQ
set_option pp.all true in
#check @SingularityLab.MatrixODE.tendsto_halfQ_refl
set_option pp.all true in
#check @SingularityLab.MatrixODE.plateauAverageNonneg_iff
set_option pp.all true in
#check @SingularityLab.MatrixODE.forwardHalfPlateauAverage_iff
set_option pp.all true in
#check @SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff
set_option pp.all true in
#check @SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total
set_option pp.all true in
#check @SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.integrable_ricA_iff_integrable_fluxT_null
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.ricA_integrable_total
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.plateau3_control
set_option pp.all true in
#check @SingularityLab.Geometry.PlaneWave.controlQ_separation
set_option pp.all true in
#check @SingularityLab.MatrixODE.plateauDiff_control

#sg_audit_local
