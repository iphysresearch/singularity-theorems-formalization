import SingularityLab

/-!
# SG-17 audit (whole library: SG-01 … SG-17 modules)

1. `#sg_audit` — whole-library constant enumeration (module-owned public / private / generated),
   axiom closures, elision classification; fails on any axiom outside
   `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.  (Helpers copied verbatim
   from `audit/SG16Audit.lean`.)
2. `#sg17_dep_check` — dependency layering for the seven SG-17 modules:
   * the **core `C²` layer** (`C2Defs` except `toC2`, `C2Metric`, `C2Curvature`, `C2Geodesic`)
     reaches no constant of the smooth layer (`LorentzMetric`, its `Γ`/curvature/curves, the
     smooth `C^∞` field, `toC2`, flows, space-times, Minkowski, the control model): the only frozen
     constants on its proof paths are the pointwise Lorentz algebra and the generic Koszul helpers;
   * the **strict `C²` control** likewise never reaches the smooth layer;
   * no SG-17 theorem is stored in a definition; the explicit candidates `Gam`, `DGam`, `gam`,
     `ric00` are not defined through the constructed objects;
   * `LorentzMetricC2` has exactly the fields `U`, `isOpen_U`, `g`, `c2 : ContDiffOn ℝ 2 g U`,
     `lorentz`;
   * positive controls (the `C²` field, inverse smoothness, Koszul, Lie bracket, symmetric second
     derivative, trace, Lipschitz/ODE uniqueness/Picard–Lindelöf, compatibility, Minkowski
     regression, non-differentiability of `|t|`).
3. `#sg17_regularity_inputs` — the **regularity input audit**: every core `C²` theorem is printed
   with all binders and their classification; it fails if a binder mentions the smooth layer or a
   fixed dimension, is an existence/uniqueness premise, or is a regularity premise on `g`, `Γ`,
   `DΓ`, curvature or the spray, or carries a `ContDiff` order other than `1`/`2`.  The bridge
   theorems are listed separately as smooth-lowering consistency statements.
4. `#print axioms` of every SG-17 declaration, `#print` of the new definitions, `pp.all` of the
   headline types; the fixed expected-type harness is `audit/SG17Expected.lean`.
5. `#sg_audit_local` (audit source self-coverage).

SG16Audit / SG16Expected / SG15Audit / … / SG06 remain regressions, executed by
`scripts/sg17_verify.sh`.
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
elab "#sg17_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2Defs,
    `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature,
    `SingularityLab.Geometry.C2Geodesic,
    `SingularityLab.Geometry.C2Bridge,
    `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2Example]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {m} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {m} declares nothing"
    counts := counts ++ [(m, n)]
  let modOf : Name → Option Name := fun n =>
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let coreMods : List Name := [`SingularityLab.Geometry.C2Defs, `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature, `SingularityLab.Geometry.C2Geodesic]
  let exMods : List Name := [`SingularityLab.Geometry.C2ExampleDefs, `SingularityLab.Geometry.C2Example]
  let lorentzMod : Name := `SingularityLab.Geometry.Lorentz
  -- the only frozen-layer constants a core C² constant may reach: generic pointwise algebra
  let allowFrozen : List Name := [``koszulL, ``koszulL_apply, ``rot3L, ``rot3L_apply,
    ``fderiv_apply₂, ``hasFDerivAt_apply₂]
  let coreDefs : List Name := [``SingularityLab.Geometry.LorentzMetricC2,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.riem,
    ``SingularityLab.Geometry.LorentzMetricC2.riemOp,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci,
    ``SingularityLab.Geometry.LorentzMetricC2.covD,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic,
    ``SingularityLab.Geometry.LorentzMetricC2.geodesicField]
  let coreThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.riemOp_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.symm,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_g,
    ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_fderiv_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_fderiv_g,
    ``SingularityLab.Geometry.LorentzMetricC2.Dg_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.isInvertible,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_inverse_g,
    ``SingularityLab.Geometry.LorentzMetricC2.g_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.compat,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_unique,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_fderiv_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_fderiv_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.fderiv_nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_trace,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci,
    ``SingularityLab.Geometry.LorentzMetricC2.hasDerivAt_g_along,
    ``SingularityLab.Geometry.LorentzMetricC2.g_const_of_covD_zero,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.covD_velocity,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic]
  let exDefs : List Name := [``SingularityLab.Geometry.StrictC2.E4,
    ``SingularityLab.Geometry.StrictC2.ev,
    ``SingularityLab.Geometry.StrictC2.a,
    ``SingularityLab.Geometry.StrictC2.da,
    ``SingularityLab.Geometry.StrictC2.dda,
    ``SingularityLab.Geometry.StrictC2.cf,
    ``SingularityLab.Geometry.StrictC2.g,
    ``SingularityLab.Geometry.StrictC2.metric,
    ``SingularityLab.Geometry.StrictC2.Gam,
    ``SingularityLab.Geometry.StrictC2.DGam,
    ``SingularityLab.Geometry.StrictC2.gam,
    ``SingularityLab.Geometry.StrictC2.ric00]
  let exCand : List Name := [``SingularityLab.Geometry.StrictC2.Gam,
    ``SingularityLab.Geometry.StrictC2.DGam,
    ``SingularityLab.Geometry.StrictC2.gam,
    ``SingularityLab.Geometry.StrictC2.ric00]
  let exThms : List Name := [``SingularityLab.Geometry.StrictC2.cf_apply,
    ``SingularityLab.Geometry.StrictC2.g_apply,
    ``SingularityLab.Geometry.StrictC2.a_pos,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_mulAbs,
    ``SingularityLab.Geometry.StrictC2.deriv_mulAbs,
    ``SingularityLab.Geometry.StrictC2.abs_cube_eq,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_absCube,
    ``SingularityLab.Geometry.StrictC2.deriv_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_mulAbs,
    ``SingularityLab.Geometry.StrictC2.contDiff_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiffAt_deriv_of_succ,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_a,
    ``SingularityLab.Geometry.StrictC2.contDiff_g,
    ``SingularityLab.Geometry.StrictC2.isLorentzian_g,
    ``SingularityLab.Geometry.StrictC2.metric_g,
    ``SingularityLab.Geometry.StrictC2.g_line_e1,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g,
    ``SingularityLab.Geometry.StrictC2.not_contDiffOn_three_g,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_a,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_da,
    ``SingularityLab.Geometry.StrictC2.hasFDerivAt_g,
    ``SingularityLab.Geometry.StrictC2.fderiv_g_apply,
    ``SingularityLab.Geometry.StrictC2.Γ_eq,
    ``SingularityLab.Geometry.StrictC2.Γ_coord,
    ``SingularityLab.Geometry.StrictC2.Γ_nontrivial,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_line_E4,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_Gam_line,
    ``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_gam,
    ``SingularityLab.Geometry.StrictC2.deriv_gam,
    ``SingularityLab.Geometry.StrictC2.Gam_e0_e0,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic_univ,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic,
    ``SingularityLab.Geometry.StrictC2.eqOn_gam,
    ``SingularityLab.Geometry.StrictC2.ricci_e0,
    ``SingularityLab.Geometry.StrictC2.ricci_line,
    ``SingularityLab.Geometry.StrictC2.ricci_line_fun,
    ``SingularityLab.Geometry.StrictC2.continuous_ricci_line,
    ``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line,
    ``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control]
  let bridgeThms : List Name := [``SingularityLab.Geometry.LorentzMetric.toC2_U,
    ``SingularityLab.Geometry.LorentzMetric.toC2_g,
    ``SingularityLab.Geometry.LorentzMetric.toC2_Γ,
    ``SingularityLab.Geometry.LorentzMetric.toC2_nabla,
    ``SingularityLab.Geometry.LorentzMetric.toC2_riem,
    ``SingularityLab.Geometry.LorentzMetric.toC2_ricci,
    ``SingularityLab.Geometry.LorentzMetric.toC2_covD,
    ``SingularityLab.Geometry.LorentzMetric.toC2_geodesicField,
    ``SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff]
  -- (1) core C² layer: closure free of the smooth layer (no `LorentzMetric`, no `toC2`, no
  --     smooth curvature/curve/flow module, no space-time, no model); frozen constants ⊆ allow-list
  let mut frozenCore : NameSet := {}
  for r in coreDefs ++ coreThms do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzMetric.toC2 then
      throwError m!"SG-DEP FAIL: core C² constant {r} reaches the smooth bridge LorentzMetric.toC2"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          unless coreMods.contains m do
            if m == lorentzMod || allowFrozen.any (·.isPrefixOf n) then
              frozenCore := frozenCore.insert n
            else
              throwError m!"SG-DEP FAIL: core C² constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: core C² constant {r} reaches audit-local {n}"
  -- (2) strict C² control: closure inside core ∪ example ∪ the same frozen allow-list (never the
  --     smooth `LorentzMetric` / `toC2`, Minkowski or space-time objects)
  let exNoCtl : List Name := [``SingularityLab.Geometry.StrictC2.E4,
    ``SingularityLab.Geometry.StrictC2.ev,
    ``SingularityLab.Geometry.StrictC2.a,
    ``SingularityLab.Geometry.StrictC2.da,
    ``SingularityLab.Geometry.StrictC2.dda,
    ``SingularityLab.Geometry.StrictC2.cf,
    ``SingularityLab.Geometry.StrictC2.g,
    ``SingularityLab.Geometry.StrictC2.metric,
    ``SingularityLab.Geometry.StrictC2.Gam,
    ``SingularityLab.Geometry.StrictC2.DGam,
    ``SingularityLab.Geometry.StrictC2.gam,
    ``SingularityLab.Geometry.StrictC2.ric00,
    ``SingularityLab.Geometry.StrictC2.cf_apply,
    ``SingularityLab.Geometry.StrictC2.g_apply,
    ``SingularityLab.Geometry.StrictC2.a_pos,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_mulAbs,
    ``SingularityLab.Geometry.StrictC2.deriv_mulAbs,
    ``SingularityLab.Geometry.StrictC2.abs_cube_eq,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_absCube,
    ``SingularityLab.Geometry.StrictC2.deriv_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_mulAbs,
    ``SingularityLab.Geometry.StrictC2.contDiff_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiffAt_deriv_of_succ,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_a,
    ``SingularityLab.Geometry.StrictC2.contDiff_g,
    ``SingularityLab.Geometry.StrictC2.isLorentzian_g,
    ``SingularityLab.Geometry.StrictC2.metric_g,
    ``SingularityLab.Geometry.StrictC2.g_line_e1,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g,
    ``SingularityLab.Geometry.StrictC2.not_contDiffOn_three_g,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_a,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_da,
    ``SingularityLab.Geometry.StrictC2.hasFDerivAt_g,
    ``SingularityLab.Geometry.StrictC2.fderiv_g_apply,
    ``SingularityLab.Geometry.StrictC2.Γ_eq,
    ``SingularityLab.Geometry.StrictC2.Γ_coord,
    ``SingularityLab.Geometry.StrictC2.Γ_nontrivial,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_line_E4,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_Gam_line,
    ``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_gam,
    ``SingularityLab.Geometry.StrictC2.deriv_gam,
    ``SingularityLab.Geometry.StrictC2.Gam_e0_e0,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic_univ,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic,
    ``SingularityLab.Geometry.StrictC2.eqOn_gam,
    ``SingularityLab.Geometry.StrictC2.ricci_e0,
    ``SingularityLab.Geometry.StrictC2.ricci_line,
    ``SingularityLab.Geometry.StrictC2.ricci_line_fun,
    ``SingularityLab.Geometry.StrictC2.continuous_ricci_line,
    ``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line]
  for r in exNoCtl do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzMetric.toC2 then
      throwError m!"SG-DEP FAIL: example constant {r} reaches LorentzMetric.toC2"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          unless coreMods.contains m || exMods.contains m || m == lorentzMod || allowFrozen.any (·.isPrefixOf n) do
            throwError m!"SG-DEP FAIL: example constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: example constant {r} reaches audit-local {n}"
  -- (3) no conclusion stored in a definition: core definitions reach no SG-17 theorem; the explicit
  --     candidates reach no constructed object (not defined through Γ/curvature/the metric object)
  for r in coreDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (coreThms ++ exThms ++ bridgeThms).filter ds.contains
    unless hits.isEmpty do throwError m!"SG-DEP FAIL: core definition {r} reaches {hits}"
  for r in exDefs do
    let (ds, _, _) := sgDepsMod env r
    let hits := (coreThms ++ bridgeThms ++ (exThms.filter fun n => n != ``StrictC2.contDiff_g &&
      n != ``StrictC2.isLorentzian_g && !(sgDepsMod env ``StrictC2.metric).1.contains n)).filter ds.contains
    unless hits.isEmpty do throwError m!"SG-DEP FAIL: example definition {r} reaches {hits}"
  for r in exCand do
    let (ds, _, _) := sgDepsMod env r
    let hits := (coreDefs ++ [``StrictC2.metric]).filter ds.contains
    unless hits.isEmpty do throwError m!"SG-DEP FAIL: explicit candidate {r} reaches the constructed objects {hits}"
  -- (4) structure inputs: exactly the five geometric fields; `c2` is literally `C²`
  let fs := getStructureFields env ``LorentzMetricC2
  unless fs == #[`U, `isOpen_U, `g, `c2, `lorentz] do
    throwError m!"SG-DEP FAIL: LorentzMetricC2 fields {fs}"
  let some c2i := env.find? ``LorentzMetricC2.c2 | throwError "SG-DEP FAIL: no c2 field"
  let c2s := toString (← liftTermElabM <| ppExpr c2i.type)
  unless c2s.endsWith "ContDiffOn ℝ 2 self.g self.U" do
    throwError m!"SG-DEP FAIL: c2 field type {c2s}"
  let gfs := getStructureFields env ``LorentzMetricC2.IsGeodesic
  unless gfs == #[`isOpen, `isPreconnected, `nonempty, `mem_U, `hasDerivAt, `hasDerivAt_deriv] do
    throwError m!"SG-DEP FAIL: IsGeodesic fields {gfs}"
  -- positive controls
  let pos : List (Name × Name) := [(``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_g, ``SingularityLab.Geometry.LorentzMetricC2.c2),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_fderiv_g, ``ContDiffAt.fderiv_right),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g, ``ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_g),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_fderiv_g),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ, ``SingularityLab.Geometry.koszulL),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ, ``ContDiffAt.clm_comp),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ),
    (``SingularityLab.Geometry.LorentzMetricC2.g_Γ, ``SingularityLab.Geometry.koszulL_apply),
    (``SingularityLab.Geometry.LorentzMetricC2.g_Γ, ``ContinuousLinearMap.IsInvertible.self_apply_inverse),
    (``SingularityLab.Geometry.LorentzMetricC2.Γ_unique, ``SingularityLab.Geometry.LorentzMetricC2.g_Γ),
    (``SingularityLab.Geometry.LorentzMetricC2.Γ_unique, ``SingularityLab.Geometry.IsLorentzian.injective),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousAt_fderiv_Γ, ``ContDiffAt.continuousAt_fderiv),
    (``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla, ``VectorField.lieBracket),
    (``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla, ``ContDiffAt.isSymmSndFDerivAt),
    (``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla, ``SingularityLab.Geometry.LorentzMetricC2.fderiv_nabla),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem, ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_fderiv_Γ),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci, ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci, ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis),
    (``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis, ``LinearMap.trace_eq_matrix_trace),
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField, ``ContDiffAt.exists_lipschitzOnWith),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq, ``ODE_solution_unique_of_eventually),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq, ``ContDiffAt.exists_lipschitzOnWith),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn, ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic, ``ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic, ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const, ``SingularityLab.Geometry.LorentzMetricC2.compat),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const, ``SingularityLab.Geometry.LorentzMetricC2.g_const_of_covD_zero),
    (``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control, ``SingularityLab.Geometry.Minkowski.minkowski_Γ),
    (``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control, ``SingularityLab.Geometry.Minkowski.minkowski_ricci),
    (``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control, ``SingularityLab.Geometry.Minkowski.geodesic_timeline),
    (``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control, ``SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff),
    (``SingularityLab.Geometry.StrictC2.metric, ``SingularityLab.Geometry.StrictC2.contDiff_g),
    (``SingularityLab.Geometry.StrictC2.metric, ``SingularityLab.Geometry.StrictC2.isLorentzian_g),
    (``SingularityLab.Geometry.StrictC2.contDiff_g, ``SingularityLab.Geometry.StrictC2.contDiff_absCube),
    (``SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube, ``not_differentiableAt_abs_zero),
    (``SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g, ``SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube),
    (``SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g, ``SingularityLab.Geometry.StrictC2.g_line_e1),
    (``SingularityLab.Geometry.StrictC2.Γ_eq, ``SingularityLab.Geometry.LorentzMetricC2.g_Γ),
    (``SingularityLab.Geometry.StrictC2.Γ_eq, ``SingularityLab.Geometry.StrictC2.fderiv_g_apply),
    (``SingularityLab.Geometry.StrictC2.Γ_eq, ``SingularityLab.Geometry.IsLorentzian.injective),
    (``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply, ``SingularityLab.Geometry.StrictC2.Γ_eq),
    (``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply, ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_Γ),
    (``SingularityLab.Geometry.StrictC2.gam_isGeodesic_univ, ``SingularityLab.Geometry.StrictC2.Γ_eq),
    (``SingularityLab.Geometry.StrictC2.eqOn_gam, ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn),
    (``SingularityLab.Geometry.StrictC2.ricci_e0, ``LinearMap.trace_eq_matrix_trace),
    (``SingularityLab.Geometry.StrictC2.ricci_e0, ``SingularityLab.Geometry.LorentzMetricC2.ricci),
    (``SingularityLab.Geometry.StrictC2.ricci_e0, ``SingularityLab.Geometry.LorentzMetricC2.riem),
    (``SingularityLab.Geometry.StrictC2.ricci_e0, ``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply),
    (``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line, ``SingularityLab.Geometry.StrictC2.ricci_line),
    (``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line, ``not_differentiableAt_abs_zero)]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: positive control {r} ∌ {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"[dep-frozen] frozen-layer constants reached by the core C² layer: {frozenCore.toList}"
  logInfo m!"[dep-fields] LorentzMetricC2 fields {fs}; c2 : {c2s}; IsGeodesic fields {gfs}"
  -- private/generated constant control (copied from the SG-16 audit)
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control (module traversal {ownW}, prefix {ownP}, private {priv})"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module-based traversal visits {ownW} project constants incl. {offW} outside the namespace; prefix traversal visits {ownP}"
  logInfo m!"SG-DEP PASS: SG-17 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreDefs.length + coreThms.length} core C² constants reach no smooth LorentzMetric/toC2/curvature/curve/flow/space-time/model constant (frozen constants reached: {frozenCore.size}, all in Geometry.Lorentz or the generic Koszul helpers); {exDefs.length + exThms.length} strict-C² control constants likewise; {coreDefs.length} core definitions and {exDefs.length} example definitions store no SG-17 theorem; {exCand.length} explicit candidates are not defined through the constructed objects; structure fields exactly U/isOpen_U/g/c2(C²)/lorentz; {pos.length} positive controls (C² field, fderiv_right, inverse smoothness at invertible maps, koszul, lieBracket, symmetric second derivative, continuousAt_fderiv, trace, Lipschitz, ODE uniqueness, Picard–Lindelöf, compatibility, Minkowski regression, |t| non-differentiability)"

open SingularityLab.Geometry in
elab "#sg17_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt, ``HasDerivAt,
    ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let cdFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Module.finrank, ``Fin]
  let c2Pre : Name := `SingularityLab.Geometry.LorentzMetricC2
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Analysis]
  let core : List Name := [``SingularityLab.Geometry.LorentzMetricC2.riemOp_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.symm,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_g,
    ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_fderiv_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_fderiv_g,
    ``SingularityLab.Geometry.LorentzMetricC2.Dg_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.isInvertible,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_inverse_g,
    ``SingularityLab.Geometry.LorentzMetricC2.g_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.compat,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_unique,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.differentiableAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousAt_fderiv_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_fderiv_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.fderiv_nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_trace,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci,
    ``SingularityLab.Geometry.LorentzMetricC2.hasDerivAt_g_along,
    ``SingularityLab.Geometry.LorentzMetricC2.g_const_of_covD_zero,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.covD_velocity,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic]
  let head : List Name := [``SingularityLab.Geometry.LorentzMetricC2.g_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.compat,
    ``SingularityLab.Geometry.LorentzMetricC2.Γ_unique,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_fderiv_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_inverse_g,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_fderiv_Γ,
    ``SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla,
    ``SingularityLab.Geometry.LorentzMetricC2.ricci_eq_trace,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem,
    ``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci,
    ``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod,
    ``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn,
    ``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const]
  let bridge : List Name := [``SingularityLab.Geometry.LorentzMetric.toC2_U,
    ``SingularityLab.Geometry.LorentzMetric.toC2_g,
    ``SingularityLab.Geometry.LorentzMetric.toC2_Γ,
    ``SingularityLab.Geometry.LorentzMetric.toC2_nabla,
    ``SingularityLab.Geometry.LorentzMetric.toC2_riem,
    ``SingularityLab.Geometry.LorentzMetric.toC2_ricci,
    ``SingularityLab.Geometry.LorentzMetric.toC2_covD,
    ``SingularityLab.Geometry.LorentzMetric.toC2_geodesicField,
    ``SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff]
  let ex : List Name := [``SingularityLab.Geometry.StrictC2.cf_apply,
    ``SingularityLab.Geometry.StrictC2.g_apply,
    ``SingularityLab.Geometry.StrictC2.a_pos,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_mulAbs,
    ``SingularityLab.Geometry.StrictC2.deriv_mulAbs,
    ``SingularityLab.Geometry.StrictC2.abs_cube_eq,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_absCube,
    ``SingularityLab.Geometry.StrictC2.deriv_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_mulAbs,
    ``SingularityLab.Geometry.StrictC2.contDiff_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiffAt_deriv_of_succ,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube,
    ``SingularityLab.Geometry.StrictC2.contDiff_a,
    ``SingularityLab.Geometry.StrictC2.contDiff_g,
    ``SingularityLab.Geometry.StrictC2.isLorentzian_g,
    ``SingularityLab.Geometry.StrictC2.metric_g,
    ``SingularityLab.Geometry.StrictC2.g_line_e1,
    ``SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g,
    ``SingularityLab.Geometry.StrictC2.not_contDiffOn_three_g,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_a,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_da,
    ``SingularityLab.Geometry.StrictC2.hasFDerivAt_g,
    ``SingularityLab.Geometry.StrictC2.fderiv_g_apply,
    ``SingularityLab.Geometry.StrictC2.Γ_eq,
    ``SingularityLab.Geometry.StrictC2.Γ_coord,
    ``SingularityLab.Geometry.StrictC2.Γ_nontrivial,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_line_E4,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_Gam_line,
    ``SingularityLab.Geometry.StrictC2.fderiv_Γ_apply,
    ``SingularityLab.Geometry.StrictC2.hasDerivAt_gam,
    ``SingularityLab.Geometry.StrictC2.deriv_gam,
    ``SingularityLab.Geometry.StrictC2.Gam_e0_e0,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic_univ,
    ``SingularityLab.Geometry.StrictC2.gam_isGeodesic,
    ``SingularityLab.Geometry.StrictC2.eqOn_gam,
    ``SingularityLab.Geometry.StrictC2.ricci_e0,
    ``SingularityLab.Geometry.StrictC2.ricci_line,
    ``SingularityLab.Geometry.StrictC2.ricci_line_fun,
    ``SingularityLab.Geometry.StrictC2.continuous_ricci_line,
    ``SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line]
  let mut nBind := 0
  let mut nTest := 0
  for r in core do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    let (ls, nb, nt) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      let mut nt := 0
      if xs.isEmpty then throwError m!"SG-REG-INPUT FAIL: {r} has no binders"
      unless (← inferType xs[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {r} does not quantify over the model space first"
      for x in xs do
        let t ← inferType x
        let cs := t.getUsedConstants
        for c in cs do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} mentions {c}"
          if bannedBinder.contains c then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} : {t} mentions {c} (existence/uniqueness/dimension premise)"
        let hd := t.getAppFn.constName?.getD .anonymous
        let mut cls := "data"
        if t.isSort then cls := "model space"
        else if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then cls := "instance"
        else if hd == ``LorentzMetricC2 then cls := "C² metric input"
        else if hd == ``LorentzMetricC2.IsGeodesic then cls := "given geodesic (data, not existence)"
        else if hd == ``Membership.mem then cls := "membership"
        if cs.contains ``LorentzMetricC2.IsGeodesic && hd != ``LorentzMetricC2.IsGeodesic then
          throwError m!"SG-REG-INPUT FAIL: {r} binder {x} : {t} quantifies over geodesics"
        if regFamily.contains hd then
          if cs.any (c2Pre.isPrefixOf ·) then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} : {t} is a regularity premise on a constructed object"
          cls := "regularity of a test field/curve"
          nt := nt + 1
          if cdFamily.contains hd then
            let mut ok := false
            for a in t.getAppArgs do
              if toString (← ppExpr (← inferType a)) == "WithTop ℕ∞" then
                let s := toString (← ppExpr a)
                if s == "1" || s == "2" then ok := true
            unless ok do
              throwError m!"SG-REG-INPUT FAIL: {r} binder {x} : {t} has order other than 1 or 2"
            cls := "C¹/C² test vector field (curvature operator identity)"
        out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
      -- a fixed dimension could only enter as a hypothesis (binders are checked above); the
      -- conclusion may use `Fin (finrank ℝ E)` (basis expansion), but no smooth/model object
      for c in body.getUsedConstants do
        if smoothPre.any (·.isPrefixOf c) then
          throwError m!"SG-REG-INPUT FAIL: {r} conclusion mentions {c}"
      return (out, xs.size, nt)
    nBind := nBind + nb
    nTest := nTest + nt
    let tag := if head.contains r then "core-headline" else "core"
    logInfo m!"[reg-input] {tag} {r}\n{"\n".intercalate ls.toList}"
  for r in bridge do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    unless ci.type.getUsedConstants.contains ``LorentzMetric do
      throwError m!"SG-REG-INPUT FAIL: bridge {r} does not take a smooth LorentzMetric"
    logInfo m!"[reg-input] smooth-lowering consistency {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  for r in ([``SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control]) do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    for c in ci.type.getUsedConstants do
      if [`SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.StrictC2].any (·.isPrefixOf c) then
        throwError m!"SG-REG-INPUT FAIL: bridge control {r} mentions {c}"
    logInfo m!"[reg-input] bridge control {r} :
  {← liftTermElabM <| ppExpr ci.type}"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    for c in ci.type.getUsedConstants do
      if (smoothPre.filter (· != `SingularityLab.Geometry.StrictC2)).any (·.isPrefixOf c) then
        throwError m!"SG-REG-INPUT FAIL: example {r} mentions {c}"
  logInfo m!"SG-REG-INPUT PASS: {core.length} core C² theorems ({head.length} headline) over an arbitrary model space with {nBind} binders: no binder mentions the smooth layer, Minkowski, the control model or a fixed dimension; no binder is an existence/uniqueness/EqOn/Lipschitz premise or quantifies over geodesics; {nTest} regularity binders all concern test fields/curves (none on g, Γ, DΓ, curvature or the spray), every ContDiff order is 1 or 2; {bridge.length} bridge theorems are smooth-lowering consistency statements (take a smooth LorentzMetric); {ex.length} control theorems (incl. the Minkowski regression) mention no smooth/space-time/Minkowski object"

#sg_audit

#sg17_dep_check

#sg17_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzMetricC2
#print axioms SingularityLab.Geometry.LorentzMetricC2.Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.nabla
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem
#print axioms SingularityLab.Geometry.LorentzMetricC2.riemOp
#print axioms SingularityLab.Geometry.LorentzMetricC2.riemOp_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci
#print axioms SingularityLab.Geometry.LorentzMetricC2.covD
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
#print axioms SingularityLab.Geometry.LorentzMetricC2.geodesicField
#print axioms SingularityLab.Geometry.LorentzMetric.toC2
#print axioms SingularityLab.Geometry.LorentzMetricC2.symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffAt_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.differentiableAt_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffAt_fderiv_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffOn_fderiv_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.Dg_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.isInvertible
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffAt_inverse_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffOn_inverse_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.g_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.Γ_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.compat
#print axioms SingularityLab.Geometry.LorentzMetricC2.Γ_unique
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffAt_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.differentiableAt_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousAt_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousAt_fderiv_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousOn_fderiv_Γ
#print axioms SingularityLab.Geometry.LorentzMetricC2.fderiv_nabla
#print axioms SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_eq_trace
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem
#print axioms SingularityLab.Geometry.LorentzMetricC2.ricci_eq_sum_basis
#print axioms SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci
#print axioms SingularityLab.Geometry.LorentzMetricC2.hasDerivAt_g_along
#print axioms SingularityLab.Geometry.LorentzMetricC2.g_const_of_covD_zero
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.covD_velocity
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffAt_geodesicField
#print axioms SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eventuallyEq
#print axioms SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn
#print axioms SingularityLab.Geometry.LorentzMetricC2.exists_geodesic
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_U
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_g
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_Γ
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_nabla
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_riem
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_ricci
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_covD
#print axioms SingularityLab.Geometry.LorentzMetric.toC2_geodesicField
#print axioms SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff
#print axioms SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control
#print axioms SingularityLab.Geometry.StrictC2.E4
#print axioms SingularityLab.Geometry.StrictC2.ev
#print axioms SingularityLab.Geometry.StrictC2.a
#print axioms SingularityLab.Geometry.StrictC2.da
#print axioms SingularityLab.Geometry.StrictC2.dda
#print axioms SingularityLab.Geometry.StrictC2.cf
#print axioms SingularityLab.Geometry.StrictC2.cf_apply
#print axioms SingularityLab.Geometry.StrictC2.g
#print axioms SingularityLab.Geometry.StrictC2.g_apply
#print axioms SingularityLab.Geometry.StrictC2.a_pos
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_mulAbs
#print axioms SingularityLab.Geometry.StrictC2.deriv_mulAbs
#print axioms SingularityLab.Geometry.StrictC2.abs_cube_eq
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_absCube
#print axioms SingularityLab.Geometry.StrictC2.deriv_absCube
#print axioms SingularityLab.Geometry.StrictC2.contDiff_mulAbs
#print axioms SingularityLab.Geometry.StrictC2.contDiff_absCube
#print axioms SingularityLab.Geometry.StrictC2.contDiffAt_deriv_of_succ
#print axioms SingularityLab.Geometry.StrictC2.not_contDiffAt_absCube
#print axioms SingularityLab.Geometry.StrictC2.contDiff_a
#print axioms SingularityLab.Geometry.StrictC2.contDiff_g
#print axioms SingularityLab.Geometry.StrictC2.isLorentzian_g
#print axioms SingularityLab.Geometry.StrictC2.metric
#print axioms SingularityLab.Geometry.StrictC2.Gam
#print axioms SingularityLab.Geometry.StrictC2.DGam
#print axioms SingularityLab.Geometry.StrictC2.gam
#print axioms SingularityLab.Geometry.StrictC2.ric00
#print axioms SingularityLab.Geometry.StrictC2.metric_g
#print axioms SingularityLab.Geometry.StrictC2.g_line_e1
#print axioms SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g
#print axioms SingularityLab.Geometry.StrictC2.not_contDiffOn_three_g
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_a
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_da
#print axioms SingularityLab.Geometry.StrictC2.hasFDerivAt_g
#print axioms SingularityLab.Geometry.StrictC2.fderiv_g_apply
#print axioms SingularityLab.Geometry.StrictC2.Γ_eq
#print axioms SingularityLab.Geometry.StrictC2.Γ_coord
#print axioms SingularityLab.Geometry.StrictC2.Γ_nontrivial
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_line_E4
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_Gam_line
#print axioms SingularityLab.Geometry.StrictC2.fderiv_Γ_apply
#print axioms SingularityLab.Geometry.StrictC2.hasDerivAt_gam
#print axioms SingularityLab.Geometry.StrictC2.deriv_gam
#print axioms SingularityLab.Geometry.StrictC2.Gam_e0_e0
#print axioms SingularityLab.Geometry.StrictC2.gam_isGeodesic_univ
#print axioms SingularityLab.Geometry.StrictC2.gam_isGeodesic
#print axioms SingularityLab.Geometry.StrictC2.eqOn_gam
#print axioms SingularityLab.Geometry.StrictC2.ricci_e0
#print axioms SingularityLab.Geometry.StrictC2.ricci_line
#print axioms SingularityLab.Geometry.StrictC2.ricci_line_fun
#print axioms SingularityLab.Geometry.StrictC2.continuous_ricci_line
#print axioms SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line

#print SingularityLab.Geometry.LorentzMetricC2
#print SingularityLab.Geometry.LorentzMetricC2.Γ
#print SingularityLab.Geometry.LorentzMetricC2.nabla
#print SingularityLab.Geometry.LorentzMetricC2.riem
#print SingularityLab.Geometry.LorentzMetricC2.riemOp
#print SingularityLab.Geometry.LorentzMetricC2.ricci
#print SingularityLab.Geometry.LorentzMetricC2.covD
#print SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
#print SingularityLab.Geometry.LorentzMetricC2.geodesicField
#print SingularityLab.Geometry.LorentzMetric.toC2
#print SingularityLab.Geometry.StrictC2.E4
#print SingularityLab.Geometry.StrictC2.ev
#print SingularityLab.Geometry.StrictC2.a
#print SingularityLab.Geometry.StrictC2.da
#print SingularityLab.Geometry.StrictC2.dda
#print SingularityLab.Geometry.StrictC2.cf
#print SingularityLab.Geometry.StrictC2.g
#print SingularityLab.Geometry.StrictC2.metric
#print SingularityLab.Geometry.StrictC2.Gam
#print SingularityLab.Geometry.StrictC2.DGam
#print SingularityLab.Geometry.StrictC2.gam
#print SingularityLab.Geometry.StrictC2.ric00

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.g_Γ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.Γ_symm
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.compat
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.Γ_unique
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.contDiffOn_fderiv_g
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.contDiffOn_inverse_g
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.continuousOn_fderiv_Γ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.riem_eq_nabla
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ricci_eq_trace
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.contDiffOn_geodesicField
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.exists_geodesic
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.minkowski_toC2_control
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.not_contDiffAt_three_g
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.not_contDiffOn_three_g
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.Γ_eq
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.Γ_coord
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.Γ_nontrivial
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.gam_isGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.eqOn_gam
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.ricci_e0
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.ricci_line
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.continuous_ricci_line
set_option pp.all true in
#check @SingularityLab.Geometry.StrictC2.not_differentiableAt_ricci_line

#sg_audit_local
