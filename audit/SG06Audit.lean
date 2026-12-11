import SingularityLab

/-!
# SG-06 audit (whole library: SG-01 … SG-06 modules)

1. `#sg_audit` (as in SG-04/SG-05, unchanged code): every constant of every `SingularityLab`
   module in the **actual import closure** of this file — public, private and generated — is
   enumerated, its axiom closure is computed (`Lean.collectAxioms`) and the audit **fails** on any
   axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`; public constants
   are printed with kind/type/axioms, every elision `⋯` of the default print is classified, and a
   `pp.proofs` print must contain no `⋯`.
2. `#sg06_dep_check` (strengthened per the SG-05 review §5.5): the dependency closure (types **and**
   values) is traversed through every constant **declared in a `SingularityLab` module** (decided by
   `Environment.getModuleIdxFor?`, so private `_private.…` and generated auxiliary constants and any
   `_root_` names are followed; no namespace-prefix filter).  The checked set is **every constant
   declared in the SG-06 modules** `MatrixODE.HalfLineAverage`, `MatrixODE.HalfLineControls`,
   `Geometry.NullHalfAverage`, `Geometry.HalfLineHP` (enumerated from the module data) plus the two
   curvature-free compactness lemmas split out of SG-05 proofs, minus four named comparison results
   (which are positive controls).  None may reach pointwise `RicciConvergence`,
   `TimelikeRicciConvergence`, `NullRicciConvergence`, `ricciConvergence_iff_timelike`, the pointwise
   tidal / exit / horismos / budget-focusing interfaces, or the SG-05 NCC-based full-line conjugacy.
   Positive controls: the comparison results and old roots do reach the forbidden constants, and the
   traversal enters a private constant that a namespace-prefix traversal skips.
3. `#print axioms` of the SG-06 results; deep and `pp.all` prints of the SG-06 definitions
   (`halfQ`, `ForwardHalfPlateauAverage`, `TwoSidedHalfPlateauAverage`, `NullHalfLinePlateauAverage`,
   `NullPlateauAverage`, `controlP`, `controlKP`), the reused SG-05 definitions, the unchanged SG-04
   hypothesis and trigger predicates, and the final SG-06 roots.
4. `#sg_audit_local` checks the constants declared in this file (audit source self-coverage).

Earlier audit files (SG-01 … SG-05) are kept unchanged.
Run: `lake env lean -DautoImplicit=false audit/SG06Audit.lean`.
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
constant declared in a `SingularityLab` module (constants of other modules cannot refer back to
`SingularityLab`, the import graph being acyclic).  Returns the closure, the number of project
constants traversed and the number of those whose name is not under the `SingularityLab`
namespace (private / `_root_` / other generated names). -/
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

/-- The SG-05 namespace-prefix traversal (for the private-constant positive control only). -/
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

elab "#sg06_dep_check" : command => do
  let env ← getEnv
  let forbidden : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence,
    ``SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike,
    ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg,
    ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg_via_avg,
    ``SingularityLab.MatrixODE.matrix_budget_focusing,
    ``SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_timelike,
    ``SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null,
    ``SingularityLab.Geometry.LorentzSpacetime.focusing_null_along,
    ``SingularityLab.Geometry.LorentzSpacetime.focusing_timelike_along,
    ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_null_along,
    ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_along,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point,
    ``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg,
    ``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_complete]
  let newMods : List Name := [`SingularityLab.MatrixODE.HalfLineAverage,
    `SingularityLab.MatrixODE.HalfLineControls, `SingularityLab.Geometry.NullHalfAverage,
    `SingularityLab.Geometry.HalfLineHP]
  let extra : List Name := [``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit,
    ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit]
  -- comparison results: they are allowed (and expected) to use the old conditions
  let comparisons : List Name := [
    ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline,
    ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline]
  let mut roots : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless newMods.contains mod do continue
    for n in env.header.moduleData[i]!.constNames do
      unless comparisons.any (fun c => c.isPrefixOf n) do roots := roots.push n
  for n in extra do roots := roots.push n
  let mut offTotal := 0
  for r in roots do
    let (ds, own, off) := sgDepsMod env r
    offTotal := offTotal + off
    let hits := forbidden.filter ds.contains
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: {r} depends on {hits}"
    unless r.isInternal do
      logInfo m!"[dep] {r}: {own} project constants traversed ({off} outside the SingularityLab namespace); none of the forbidden"
  -- positive controls: the checker sees the old conditions where they are used
  let controls : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline,
      ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline,
      ``SingularityLab.Geometry.LorentzSpacetime.RicciConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average,
      ``SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average,
      ``SingularityLab.Geometry.LorentzSpacetime.focusing_null_along),
    (``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc,
      ``SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit),
    (``SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null,
      ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg),
    (``SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg,
      ``SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence)]
  for (r, f) in controls do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  -- private-constant control: `hasDerivAt_W` uses a private helper; the module-based traversal
  -- enters it, the namespace-prefix traversal does not
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix traversal {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace (private: {priv}); namespace-prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: {roots.size} checked constants (all constants of the 4 SG-06 modules except {comparisons.length} comparison results, plus the 2 split lemmas) have no dependency on {forbidden.length} forbidden constants {forbidden}; {offTotal} off-namespace project constants traversed in total; {controls.length} positive controls OK"

#sg_audit

#sg06_dep_check

-- SG-06 results (and the SG-04/SG-05 statements whose proofs moved or were split)
#print axioms SingularityLab.MatrixODE.halfQ
#print axioms SingularityLab.MatrixODE.ForwardHalfPlateauAverage
#print axioms SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
#print axioms SingularityLab.MatrixODE.forwardHalfPlateauAverage_of_nonneg
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_of_nonneg
#print axioms SingularityLab.MatrixODE.bumpAt_neg
#print axioms SingularityLab.MatrixODE.plateauQ_eq_halfQ_add
#print axioms SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg
#print axioms SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous
#print axioms SingularityLab.MatrixODE.halfQ_comp_affine_pos
#print axioms SingularityLab.MatrixODE.halfQ_comp_affine_neg
#print axioms SingularityLab.MatrixODE.ForwardHalfPlateauAverage.comp_pos
#print axioms SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_pos_iff
#print axioms SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_neg_iff
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff
#print axioms SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_neg_iff
#print axioms SingularityLab.MatrixODE.sum_indexForm_half_le
#print axioms SingularityLab.MatrixODE.exists_det_zero_of_halfAvg
#print axioms SingularityLab.MatrixODE.exists_det_zero_of_forwardHalf
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_twoSided
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg
#print axioms SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg_via_avg
#print axioms SingularityLab.MatrixODE.halfQ_controlQ_three
#print axioms SingularityLab.MatrixODE.not_forwardHalf_controlQ
#print axioms SingularityLab.MatrixODE.fullLine_not_forwardHalf
#print axioms SingularityLab.MatrixODE.not_forall_fullLine_imp_forwardHalf
#print axioms SingularityLab.MatrixODE.hasCompactSupport_plateau
#print axioms SingularityLab.MatrixODE.integral_plateau_le_four
#print axioms SingularityLab.MatrixODE.contDiff_controlP
#print axioms SingularityLab.MatrixODE.continuous_controlP
#print axioms SingularityLab.MatrixODE.controlP_zero
#print axioms SingularityLab.MatrixODE.controlP_eq_one
#print axioms SingularityLab.MatrixODE.controlP_neg
#print axioms SingularityLab.MatrixODE.not_nonneg_controlP
#print axioms SingularityLab.MatrixODE.not_hasCompactSupport_controlP
#print axioms SingularityLab.MatrixODE.halfQ_controlP_ge
#print axioms SingularityLab.MatrixODE.forwardHalf_controlP
#print axioms SingularityLab.MatrixODE.twoSidedHalf_controlP
#print axioms SingularityLab.MatrixODE.halfline_scalar_strictness
#print axioms SingularityLab.MatrixODE.controlKP_trace
#print axioms SingularityLab.MatrixODE.continuous_controlKP
#print axioms SingularityLab.MatrixODE.controlKP_symm
#print axioms SingularityLab.MatrixODE.controlKP_zero_ne_zero
#print axioms SingularityLab.MatrixODE.halfline_matrix_strictness
#print axioms SingularityLab.MatrixODE.controlKP_exists_neg_index
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_iff_chart
#print axioms SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_comp_affine_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_pos_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_neg_iff
#print axioms SingularityLab.Geometry.LorentzSpacetime.null_comp_affine
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.rev
#print axioms SingularityLab.Geometry.LorentzSpacetime.continuous_ricA_null
#print axioms SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.nullPlateauAverage
#print axioms SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null_avg
#print axioms SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_fullavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_halfavg_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.conjugate_of_halfavg_null_along
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.halfline_core
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_halfavg
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline
#print axioms SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline
#print axioms SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline
#print axioms SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage
#print axioms SingularityLab.Geometry.minkowski_nullPlateauAverage
#print axioms SingularityLab.Geometry.minkowski_halfline_curvature

-- definitions (deep print)
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.proofs true
#print SingularityLab.MatrixODE.plateau
#print SingularityLab.MatrixODE.bumpAt
#print SingularityLab.MatrixODE.plateauQ
#print SingularityLab.MatrixODE.PlateauAverageNonneg
#print SingularityLab.MatrixODE.halfQ
#print SingularityLab.MatrixODE.ForwardHalfPlateauAverage
#print SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
#print SingularityLab.MatrixODE.controlQ
#print SingularityLab.MatrixODE.controlP
#print SingularityLab.MatrixODE.controlKP
#print SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
#print SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.ricA
#print SingularityLab.Geometry.vel
#print SingularityLab.Geometry.LorentzSpacetime.gA
#print SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
#print SingularityLab.Geometry.LorentzSpacetime.IsGenericAt
#print SingularityLab.Geometry.LorentzMetric.IsGenericVec
#print SingularityLab.Geometry.LorentzMetric.genTensor
#print SingularityLab.Geometry.LorentzMetric.tidalForm
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface
#print SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch
#print SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir
#print SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone
#print SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface
#print SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate
#print SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological
#print SingularityLab.Geometry.LorentzSpacetime.CCone
#print SingularityLab.Geometry.LorentzSpacetime.TCone

-- final SG-06 roots and main lemmas, fully elaborated (`pp.all`)
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage
set_option pp.all true in
#check @SingularityLab.MatrixODE.exists_det_zero_of_halfAvg
set_option pp.all true in
#check @SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg
set_option pp.all true in
#check @SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff
set_option pp.all true in
#check @SingularityLab.MatrixODE.fullLine_not_forwardHalf
set_option pp.all true in
#check @SingularityLab.MatrixODE.halfline_scalar_strictness
set_option pp.all true in
#check @SingularityLab.MatrixODE.halfline_matrix_strictness

-- the half-line conditions and the trigger/completeness predicates unfolded once with `pp.all`
set_option pp.all true in
#print SingularityLab.MatrixODE.halfQ
set_option pp.all true in
#print SingularityLab.MatrixODE.ForwardHalfPlateauAverage
set_option pp.all true in
#print SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage
set_option pp.all true in
#print SingularityLab.MatrixODE.PlateauAverageNonneg
set_option pp.all true in
#print SingularityLab.MatrixODE.plateauQ
set_option pp.all true in
#print SingularityLab.MatrixODE.bumpAt
set_option pp.all true in
#print SingularityLab.MatrixODE.plateau
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.ricA
set_option pp.all true in
#print SingularityLab.Geometry.vel
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.CausalGeneric
set_option pp.all true in
#print SingularityLab.Geometry.LorentzSpacetime.IsChronological

#sg_audit_local
