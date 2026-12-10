import SingularityLab

/-!
# SG-18 audit (whole library: SG-01 … SG-18 modules)

1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;
   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.
   (Helpers copied verbatim from `audit/SG16Audit.lean`.)
2. `#sg18_dep_check` — dependency layering for the six SG-18 modules:
   * the **core covariance layer** (`C2ChartDefs`, `C2Chart`) reaches no smooth `LorentzMetric`,
     no `ChartChange`, no smooth curvature/curve/space-time module, no Minkowski, no `StrictC2`,
     no `C2Example`, no bridge and no `Analysis` module; the only frozen constants on its proof
     paths are the pointwise Lorentz algebra and the generic Koszul helpers;
   * the **controls** (`C3ShearDefs`, `C3ShearFlat`, `C3ShearStrict`) stay inside core + controls
     plus their own declared target (`Minkowski` for flat, `StrictC2` for strict);
   * no SG-18 theorem is stored in a core definition;
   * `ChartMapC3` has exactly the fields `V`, `isOpen_V`, `φ`, `c3 : ContDiffOn ℝ 3 φ V`, `maps`,
     `invertible`;
   * positive controls: the control theorems actually call the general covariance theorems
     (`Γ_pullback_apply`, `ricci_pullback`, `isGeodesic_iff`).
3. `#sg18_regularity_inputs` — the regularity input audit (same discipline as SG-17).
4. `#print axioms` of every SG-18 declaration, `#print` of the new definitions, `pp.all` of the
   headline types; the fixed expected-type harness is `audit/SG18Expected.lean`.
   **A disclosed ordering deviation applies**: the core proofs were compiled before the expected
   types were written; the types were then checked against the production statements with no
   weakening (see the SG-18 handoff section).
5. `#sg_audit_local`.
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
elab "#sg18_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [`SingularityLab.Geometry.C2ChartDefs,
    `SingularityLab.Geometry.C2Chart,
    `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.C3ShearDefs,
    `SingularityLab.Geometry.C3ShearFlat,
    `SingularityLab.Geometry.C3ShearStrict]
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
  let coreMods : List Name := [`SingularityLab.Geometry.C2ChartDefs,
    `SingularityLab.Geometry.C2Chart]
  -- the whole SG-17 `C²` layer (definitions, their generated proof terms, connection, curvature,
  -- geodesics, one-way bridge): the controls may use all of it, the core theorem layer may too
  let c2Layer : List Name := [`SingularityLab.Geometry.C2Defs,
    `SingularityLab.Geometry.C2Metric, `SingularityLab.Geometry.C2Curvature,
    `SingularityLab.Geometry.C2Geodesic, `SingularityLab.Geometry.C2Bridge]
  let bridgeMods : List Name := [`SingularityLab.Geometry.C2ChartBridge]
  let ctlMods : List Name := [`SingularityLab.Geometry.C3ShearDefs,
    `SingularityLab.Geometry.C3ShearFlat, `SingularityLab.Geometry.C3ShearStrict]
  -- modules that the *core* covariance layer must never reach
  let banned : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.Curvature,
    `SingularityLab.Geometry.Curve, `SingularityLab.Geometry.Spacetime,
    `SingularityLab.Geometry.Minkowski, `SingularityLab.Geometry.StrictC2,
    `SingularityLab.Geometry.C2Example, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2ChartBridge, `SingularityLab.Geometry.C2Bridge,
    `SingularityLab.Geometry.GeodesicFlow, `SingularityLab.Analysis]
  let allowFrozen : List Name := [``koszulL, ``koszulL_apply, ``rot3L, ``rot3L_apply,
    ``fderiv_apply₂, ``hasFDerivAt_apply₂]
  let lorentzMod : Name := `SingularityLab.Geometry.Lorentz
  let coreAll : List Name := [``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isLorentzian_pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_φ,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_φ,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Dφ_injective,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D2φ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D3φ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_U,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_g,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris_apply,
    ``SingularityLab.Geometry.hasDerivAt_lineC3,
    ``SingularityLab.Geometry.fderiv_apply_const,
    ``SingularityLab.Geometry.LorentzMetricC2.covD_congr,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.fderiv_chris,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.fderiv_pullback_g,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_of_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback]
  let bridgeAll : List Name := [``SingularityLab.Geometry.LorentzMetric.ChartMap.toC3,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.toC3_V,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_U,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_g,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_Γ,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_riem,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_ricci,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_covD,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_isGeodesic_iff]
  let ctlAll : List Name := [``SingularityLab.Geometry.Shear.E4,
    ``SingularityLab.Geometry.Shear.ev,
    ``SingularityLab.Geometry.Shear.h,
    ``SingularityLab.Geometry.Shear.dh,
    ``SingularityLab.Geometry.Shear.ddh,
    ``SingularityLab.Geometry.Shear.dddh,
    ``SingularityLab.Geometry.Shear.hasDerivAt_h,
    ``SingularityLab.Geometry.Shear.deriv_h,
    ``SingularityLab.Geometry.Shear.hasDerivAt_dh,
    ``SingularityLab.Geometry.Shear.deriv_dh,
    ``SingularityLab.Geometry.Shear.hasDerivAt_ddh,
    ``SingularityLab.Geometry.Shear.deriv_ddh,
    ``SingularityLab.Geometry.Shear.contDiff_h,
    ``SingularityLab.Geometry.Shear.not_contDiffAt_four_h,
    ``SingularityLab.Geometry.Shear.Phi,
    ``SingularityLab.Geometry.Shear.Psi,
    ``SingularityLab.Geometry.Shear.P0,
    ``SingularityLab.Geometry.Shear.P0_apply,
    ``SingularityLab.Geometry.Shear.K,
    ``SingularityLab.Geometry.Shear.L,
    ``SingularityLab.Geometry.Shear.Linv,
    ``SingularityLab.Geometry.Shear.ev_zero,
    ``SingularityLab.Geometry.Shear.ev_one_zero,
    ``SingularityLab.Geometry.Shear.K_apply,
    ``SingularityLab.Geometry.Shear.toSpan_comp,
    ``SingularityLab.Geometry.Shear.smul_smulRight,
    ``SingularityLab.Geometry.Shear.hasFDerivAt_h_apply,
    ``SingularityLab.Geometry.Shear.L_apply,
    ``SingularityLab.Geometry.Shear.Linv_apply,
    ``SingularityLab.Geometry.Shear.Linv_L_apply,
    ``SingularityLab.Geometry.Shear.L_Linv_apply,
    ``SingularityLab.Geometry.Shear.invertible_L,
    ``SingularityLab.Geometry.Shear.contDiff_Phi,
    ``SingularityLab.Geometry.Shear.not_contDiffAt_four_Phi,
    ``SingularityLab.Geometry.Shear.hasFDerivAt_Phi,
    ``SingularityLab.Geometry.Shear.fderiv_Phi,
    ``SingularityLab.Geometry.Shear.phi_invertible,
    ``SingularityLab.Geometry.Shear.D2,
    ``SingularityLab.Geometry.Shear.hasFDerivAt_L,
    ``SingularityLab.Geometry.Shear.fderiv_L,
    ``SingularityLab.Geometry.Shear.fderiv_fderiv_Phi_apply,
    ``SingularityLab.Geometry.Shear.D2Phi_symm,
    ``SingularityLab.Geometry.Shear.c,
    ``SingularityLab.Geometry.Shear.hasDerivAt_c,
    ``SingularityLab.Geometry.Shear.deriv_c,
    ``SingularityLab.Geometry.Shear.c_zero,
    ``SingularityLab.Geometry.Shear.deriv_c_zero,
    ``SingularityLab.Geometry.Shear.contDiff_c,
    ``SingularityLab.Geometry.Shear.Phi_c,
    ``SingularityLab.Geometry.Shear.deriv_Phi_at_c,
    ``SingularityLab.Geometry.ShearFlat.E4,
    ``SingularityLab.Geometry.ShearFlat.target,
    ``SingularityLab.Geometry.ShearFlat.target_U,
    ``SingularityLab.Geometry.ShearFlat.chart,
    ``SingularityLab.Geometry.ShearFlat.target_Γ,
    ``SingularityLab.Geometry.ShearFlat.target_riem,
    ``SingularityLab.Geometry.ShearFlat.target_ricci,
    ``SingularityLab.Geometry.ShearFlat.fderiv_Phi_zero,
    ``SingularityLab.Geometry.ShearFlat.fderiv_Phi_one,
    ``SingularityLab.Geometry.ShearFlat.fderiv_Phi_two,
    ``SingularityLab.Geometry.ShearFlat.fderiv_Phi_three,
    ``SingularityLab.Geometry.ShearFlat.pullback_g_apply,
    ``SingularityLab.Geometry.ShearFlat.pullback_first,
    ``SingularityLab.Geometry.ShearFlat.not_contDiffAt_three_pullback,
    ``SingularityLab.Geometry.ShearFlat.L_smul_e1,
    ``SingularityLab.Geometry.ShearFlat.Γ_pullback_apply_flat,
    ``SingularityLab.Geometry.ShearFlat.Γ_pullback_e0,
    ``SingularityLab.Geometry.ShearFlat.riem_pullback_zero,
    ``SingularityLab.Geometry.ShearFlat.ricci_pullback_zero,
    ``SingularityLab.Geometry.ShearFlat.Phi_c_timeline,
    ``SingularityLab.Geometry.ShearFlat.timeline_geodesic_Ioo,
    ``SingularityLab.Geometry.ShearFlat.c_isGeodesic,
    ``SingularityLab.Geometry.ShearFlat.deriv_c_formula,
    ``SingularityLab.Geometry.ShearFlat.g_velocity,
    ``SingularityLab.Geometry.ShearStrict.E4,
    ``SingularityLab.Geometry.ShearStrict.target,
    ``SingularityLab.Geometry.ShearStrict.chart,
    ``SingularityLab.Geometry.ShearStrict.fderiv_Phi_zero,
    ``SingularityLab.Geometry.ShearStrict.fderiv_Phi_one,
    ``SingularityLab.Geometry.ShearStrict.fderiv_Phi_two,
    ``SingularityLab.Geometry.ShearStrict.fderiv_Phi_three,
    ``SingularityLab.Geometry.ShearStrict.pullback_g_apply,
    ``SingularityLab.Geometry.ShearStrict.pullback_e1e1,
    ``SingularityLab.Geometry.ShearStrict.not_contDiffAt_three_pullback,
    ``SingularityLab.Geometry.ShearStrict.Phi_c_gam,
    ``SingularityLab.Geometry.ShearStrict.gam_geodesic_Ioo,
    ``SingularityLab.Geometry.ShearStrict.c_isGeodesic,
    ``SingularityLab.Geometry.ShearStrict.ricci_curve,
    ``SingularityLab.Geometry.ShearStrict.continuous_ricci_curve,
    ``SingularityLab.Geometry.ShearStrict.not_differentiableAt_ricci_curve]
  -- (1) core: no smooth metric / chart-change / model / bridge / analysis constant
  let mut frozenCore : NameSet := {}
  for r in coreAll do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzMetric then
      throwError m!"SG-DEP FAIL: core constant {r} reaches the smooth LorentzMetric"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if banned.contains m then
            throwError m!"SG-DEP FAIL: core constant {r} reaches {n} from {m}"
          if m == lorentzMod || allowFrozen.any (·.isPrefixOf n) then
            frozenCore := frozenCore.insert n
        | none => throwError m!"SG-DEP FAIL: core constant {r} reaches audit-local {n}"
  -- (2) controls: stay inside core + controls + the writer's own declared model target
  -- Controls: by contract §4.5/§5 the two designated regression controls may receive the old
  -- *smooth* metric of their declared target (`Minkowski.minkowski` lowered by
  -- `LorentzMetric.toC2`, `StrictC2.metric`) — hence `Geometry.LeviCivita` (the `LorentzMetric`
  -- structure), `Geometry.Curvature`/`Geometry.Minkowski` (the target's own `Γ`/`R`/`Ric`
  -- definitions) and `C2ExampleDefs` may appear **in the target**.  What no control may use is the
  -- old smooth *chart-change theorem layer*, the curve/flow layer, a space-time or `Analysis`
  -- module: the covariance exercised by the controls must be this round's general one (checked
  -- separately by the positive controls below).
  let ctlBanned : List Name := [`SingularityLab.Geometry.ChartChange,
    `SingularityLab.Geometry.GeodesicFlow, `SingularityLab.Geometry.Spacetime,
    `SingularityLab.Analysis]
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBanned.contains m then
            throwError m!"SG-DEP FAIL: control constant {r} reaches the smooth theory {n} from {m}"
          let ok := coreMods.contains m || c2Layer.contains m || ctlMods.contains m
            || m == lorentzMod || m == `SingularityLab.Geometry.LeviCivita
            || m == `SingularityLab.Geometry.Minkowski || m == `SingularityLab.Geometry.StrictC2
            || m == `SingularityLab.Geometry.Curvature || m == `SingularityLab.Geometry.Curve
            || m == `SingularityLab.Geometry.C2ExampleDefs
            || m == `SingularityLab.Geometry.C2Example || allowFrozen.any (·.isPrefixOf n)
          unless ok do throwError m!"SG-DEP FAIL: control constant {r} reaches {n} from {m}"
        | none => throwError m!"SG-DEP FAIL: control constant {r} reaches audit-local {n}"
  -- (3) no covariance law stored in a definition.  Building the pulled-back metric necessarily
  -- reaches the two object-forming facts (`contDiffOn_pullForm`, `isLorentzian_pullForm`, and their
  -- helper chain) as the structure field proofs; what must NOT be reachable from a definition is
  -- any *transformation law* or geodesic/curvature statement (those are the theorems of this round).
  let covLaws : List Name := [``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_of_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D2φ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D3φ_symm]
  for r in [``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris] do
    let (ds, _, _) := sgDepsMod env r
    let hits := (covLaws ++ bridgeAll ++ ctlAll).filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: core definition {r} reaches the law/proved statement {hits}"
  -- (4) structure inputs: exactly six geometric fields; c3 is literally `ContDiffOn ℝ 3 φ V`
  let fs := getStructureFields env ``LorentzMetricC2.ChartMapC3
  unless fs == #[`V, `isOpen_V, `φ, `c3, `maps, `invertible] do
    throwError m!"SG-DEP FAIL: ChartMapC3 fields {fs}"
  let some c3i := env.find? ``LorentzMetricC2.ChartMapC3.c3
    | throwError "SG-DEP FAIL: no c3 field"
  let c3s := toString (← liftTermElabM <| ppExpr c3i.type)
  unless c3s.endsWith "ContDiffOn ℝ 3 self.φ self.V" do
    throwError m!"SG-DEP FAIL: c3 field type {c3s}"
  let gfs := getStructureFields env ``LorentzMetricC2.IsGeodesic
  unless gfs == #[`isOpen, `isPreconnected, `nonempty, `mem_U, `hasDerivAt,
      `hasDerivAt_deriv] do
    throwError m!"SG-DEP FAIL: IsGeodesic fields {gfs}"
  -- (5) positive controls: the general theorems are reached from the controls
  let ctlPos : List (Name × Name) := [
    (``SingularityLab.Geometry.ShearFlat.Γ_pullback_apply_flat,
      ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply),
    (``SingularityLab.Geometry.ShearStrict.ricci_curve,
      ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback),
    (``SingularityLab.Geometry.ShearStrict.c_isGeodesic,
      ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff),
    (``SingularityLab.Geometry.ShearFlat.c_isGeodesic,
      ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff)]
  for (r, f) in ctlPos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: control {r} does not call the general theorem {f}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {m} declares {n} constants"
  logInfo m!"[dep-frozen] frozen-layer constants reached by the core layer: {frozenCore.toList}"
  logInfo m!"[dep-fields] ChartMapC3 fields {fs}; c3 : {c3s}; IsGeodesic fields {gfs}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {rW}: module traversal {ownW} / prefix {ownP}"
  logInfo m!"SG-DEP PASS: SG-18 modules {counts.map (·.2) |>.foldl (·+·) 0} constants across {counts.length} modules; {coreAll.length} core covariance constants reach no smooth LorentzMetric / ChartChange / curvature / curve / space-time / Minkowski / StrictC2 / bridge / analysis constant (frozen constants reached: {frozenCore.size}, all pointwise Lorentz algebra or the generic Koszul helpers); {ctlAll.length} control constants stay inside core + controls (+ their own target model); 4 core definitions store no SG-18 theorem; ChartMapC3 fields exactly V/isOpen_V/φ/c3(ContDiffOn 3)/maps/invertible; {ctlPos.length} control theorems call the general covariance theorems"


open SingularityLab.Geometry in
elab "#sg18_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let cdFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Module.finrank, ``Fin]
  let c2Pre : Name := `SingularityLab.Geometry.LorentzMetricC2
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Analysis,
    `SingularityLab.Geometry.ChartChange]
  let core : List Name := [``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris_apply,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_pullForm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D2φ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D3φ_symm,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_of_comp,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback]
  let mapThms : List Name := [``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_φ,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv_fderiv,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Dφ_injective,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_g,
    ``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_U]
  let bridge : List Name := [``SingularityLab.Geometry.LorentzMetric.ChartMap.toC3,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.toC3_V,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_U,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_g,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_Γ,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_riem,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_ricci,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_covD,
    ``SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_isGeodesic_iff]
  let ex : List Name := [``SingularityLab.Geometry.ShearFlat.c_isGeodesic,
    ``SingularityLab.Geometry.ShearStrict.c_isGeodesic,
    ``SingularityLab.Geometry.ShearFlat.g_velocity]
  let mut nBind := 0
  let mut nTest := 0
  for r in core do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    let (ls, nb, nt) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      let mut nt := 0
      unless (← inferType xs[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {r} does not quantify over the model space first"
      for x in xs do
        let t ← inferType x
        let cs := t.getUsedConstants
        for c in cs do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} mentions {c}"
          if bannedBinder.contains c then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} mentions {c}"
        let hd := t.getAppFn.constName?.getD .anonymous
        let mut cls := "data"
        if t.isSort then cls := "model space"
        else if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then cls := "instance"
        else if hd == ``LorentzMetricC2 then cls := "C² metric input"
        else if hd == ``LorentzMetricC2.ChartMapC3 then cls := "C³ chart input"
        else if hd == ``LorentzMetricC2.IsGeodesic then cls := "given geodesic (data, not existence)"
        else if hd == ``Membership.mem then cls := "membership"
        if regFamily.contains hd then
          if cs.any (c2Pre.isPrefixOf ·) then
            throwError m!"SG-REG-INPUT FAIL: {r} binder {x} is a regularity premise on a constructed object"
          cls := "regularity of a test field/curve"
          nt := nt + 1
          if cdFamily.contains hd then
            let mut ok := false
            for a in t.getAppArgs do
              if toString (← ppExpr (← inferType a)) == "WithTop ℕ∞" then
                let s := toString (← ppExpr a)
                if s == "1" || s == "2" then ok := true
            unless ok do
              throwError m!"SG-REG-INPUT FAIL: {r} binder {x} has order other than 1 or 2"
        out := out.push s!"  ({← ppExpr x} : {← ppExpr t})  [{cls}]"
      for c in body.getUsedConstants do
        if smoothPre.any (·.isPrefixOf c) then
          throwError m!"SG-REG-INPUT FAIL: {r} conclusion mentions {c}"
      return (out, xs.size, nt)
    nBind := nBind + nb
    nTest := nTest + nt
    logInfo m!"[reg-input] core {r}\n{"\n".intercalate ls.toList}"
  for r in mapThms do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    for c in ci.type.getUsedConstants do
      if [`SingularityLab.Geometry.Minkowski, `SingularityLab.Geometry.StrictC2,
          `SingularityLab.Geometry.LorentzMetric].any (·.isPrefixOf c) then
        throwError m!"SG-REG-INPUT FAIL: {r} mentions {c}"
  for r in bridge do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    unless ci.type.getUsedConstants.contains ``LorentzMetric do
      throwError m!"SG-REG-INPUT FAIL: bridge {r} does not take a smooth LorentzMetric"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {r}"
    logInfo m!"[reg-input] control {r} :\n  {← liftTermElabM <| ppExpr ci.type}"
  logInfo m!"SG-REG-INPUT PASS: {core.length} core covariance theorems over an arbitrary model space and an arbitrary ChartMapC3 with {nBind} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2 or a fixed dimension; no binder is an existence/uniqueness/EqOn/Lipschitz premise; {nTest} regularity binders all concern test fields/curves, order 1 or 2; {mapThms.length} chart-map/regularity facts mention no model object; {bridge.length} bridge theorems are smooth-lowering consistency statements"

#sg_audit

#sg18_dep_check

#sg18_regularity_inputs

#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isLorentzian_pullForm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_φ
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_φ
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_fderiv
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_fderiv_fderiv
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.differentiableAt_fderiv_fderiv
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Dφ_injective
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D2φ_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.D3φ_symm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffAt_pullForm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_pullForm
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_U
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris_apply
#print axioms SingularityLab.Geometry.hasDerivAt_lineC3
#print axioms SingularityLab.Geometry.fderiv_apply_const
#print axioms SingularityLab.Geometry.LorentzMetricC2.covD_congr
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.fderiv_chris
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.fderiv_pullback_g
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_comp
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_of_comp
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback
#print axioms SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.toC3
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.toC3_V
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_U
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_g
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_Γ
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_riem
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_ricci
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_covD
#print axioms SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_isGeodesic_iff
#print axioms SingularityLab.Geometry.Shear.E4
#print axioms SingularityLab.Geometry.Shear.ev
#print axioms SingularityLab.Geometry.Shear.h
#print axioms SingularityLab.Geometry.Shear.dh
#print axioms SingularityLab.Geometry.Shear.ddh
#print axioms SingularityLab.Geometry.Shear.dddh
#print axioms SingularityLab.Geometry.Shear.hasDerivAt_h
#print axioms SingularityLab.Geometry.Shear.deriv_h
#print axioms SingularityLab.Geometry.Shear.hasDerivAt_dh
#print axioms SingularityLab.Geometry.Shear.deriv_dh
#print axioms SingularityLab.Geometry.Shear.hasDerivAt_ddh
#print axioms SingularityLab.Geometry.Shear.deriv_ddh
#print axioms SingularityLab.Geometry.Shear.contDiff_h
#print axioms SingularityLab.Geometry.Shear.not_contDiffAt_four_h
#print axioms SingularityLab.Geometry.Shear.Phi
#print axioms SingularityLab.Geometry.Shear.Psi
#print axioms SingularityLab.Geometry.Shear.P0
#print axioms SingularityLab.Geometry.Shear.P0_apply
#print axioms SingularityLab.Geometry.Shear.K
#print axioms SingularityLab.Geometry.Shear.L
#print axioms SingularityLab.Geometry.Shear.Linv
#print axioms SingularityLab.Geometry.Shear.ev_zero
#print axioms SingularityLab.Geometry.Shear.ev_one_zero
#print axioms SingularityLab.Geometry.Shear.K_apply
#print axioms SingularityLab.Geometry.Shear.toSpan_comp
#print axioms SingularityLab.Geometry.Shear.smul_smulRight
#print axioms SingularityLab.Geometry.Shear.hasFDerivAt_h_apply
#print axioms SingularityLab.Geometry.Shear.L_apply
#print axioms SingularityLab.Geometry.Shear.Linv_apply
#print axioms SingularityLab.Geometry.Shear.Linv_L_apply
#print axioms SingularityLab.Geometry.Shear.L_Linv_apply
#print axioms SingularityLab.Geometry.Shear.invertible_L
#print axioms SingularityLab.Geometry.Shear.contDiff_Phi
#print axioms SingularityLab.Geometry.Shear.not_contDiffAt_four_Phi
#print axioms SingularityLab.Geometry.Shear.hasFDerivAt_Phi
#print axioms SingularityLab.Geometry.Shear.fderiv_Phi
#print axioms SingularityLab.Geometry.Shear.phi_invertible
#print axioms SingularityLab.Geometry.Shear.D2
#print axioms SingularityLab.Geometry.Shear.hasFDerivAt_L
#print axioms SingularityLab.Geometry.Shear.fderiv_L
#print axioms SingularityLab.Geometry.Shear.fderiv_fderiv_Phi_apply
#print axioms SingularityLab.Geometry.Shear.D2Phi_symm
#print axioms SingularityLab.Geometry.Shear.c
#print axioms SingularityLab.Geometry.Shear.hasDerivAt_c
#print axioms SingularityLab.Geometry.Shear.deriv_c
#print axioms SingularityLab.Geometry.Shear.c_zero
#print axioms SingularityLab.Geometry.Shear.deriv_c_zero
#print axioms SingularityLab.Geometry.Shear.contDiff_c
#print axioms SingularityLab.Geometry.Shear.Phi_c
#print axioms SingularityLab.Geometry.Shear.deriv_Phi_at_c
#print axioms SingularityLab.Geometry.ShearFlat.E4
#print axioms SingularityLab.Geometry.ShearFlat.target
#print axioms SingularityLab.Geometry.ShearFlat.target_U
#print axioms SingularityLab.Geometry.ShearFlat.chart
#print axioms SingularityLab.Geometry.ShearFlat.target_Γ
#print axioms SingularityLab.Geometry.ShearFlat.target_riem
#print axioms SingularityLab.Geometry.ShearFlat.target_ricci
#print axioms SingularityLab.Geometry.ShearFlat.fderiv_Phi_zero
#print axioms SingularityLab.Geometry.ShearFlat.fderiv_Phi_one
#print axioms SingularityLab.Geometry.ShearFlat.fderiv_Phi_two
#print axioms SingularityLab.Geometry.ShearFlat.fderiv_Phi_three
#print axioms SingularityLab.Geometry.ShearFlat.pullback_g_apply
#print axioms SingularityLab.Geometry.ShearFlat.pullback_first
#print axioms SingularityLab.Geometry.ShearFlat.not_contDiffAt_three_pullback
#print axioms SingularityLab.Geometry.ShearFlat.L_smul_e1
#print axioms SingularityLab.Geometry.ShearFlat.Γ_pullback_apply_flat
#print axioms SingularityLab.Geometry.ShearFlat.Γ_pullback_e0
#print axioms SingularityLab.Geometry.ShearFlat.riem_pullback_zero
#print axioms SingularityLab.Geometry.ShearFlat.ricci_pullback_zero
#print axioms SingularityLab.Geometry.ShearFlat.Phi_c_timeline
#print axioms SingularityLab.Geometry.ShearFlat.timeline_geodesic_Ioo
#print axioms SingularityLab.Geometry.ShearFlat.c_isGeodesic
#print axioms SingularityLab.Geometry.ShearFlat.deriv_c_formula
#print axioms SingularityLab.Geometry.ShearFlat.g_velocity
#print axioms SingularityLab.Geometry.ShearStrict.E4
#print axioms SingularityLab.Geometry.ShearStrict.target
#print axioms SingularityLab.Geometry.ShearStrict.chart
#print axioms SingularityLab.Geometry.ShearStrict.fderiv_Phi_zero
#print axioms SingularityLab.Geometry.ShearStrict.fderiv_Phi_one
#print axioms SingularityLab.Geometry.ShearStrict.fderiv_Phi_two
#print axioms SingularityLab.Geometry.ShearStrict.fderiv_Phi_three
#print axioms SingularityLab.Geometry.ShearStrict.pullback_g_apply
#print axioms SingularityLab.Geometry.ShearStrict.pullback_e1e1
#print axioms SingularityLab.Geometry.ShearStrict.not_contDiffAt_three_pullback
#print axioms SingularityLab.Geometry.ShearStrict.Phi_c_gam
#print axioms SingularityLab.Geometry.ShearStrict.gam_geodesic_Ioo
#print axioms SingularityLab.Geometry.ShearStrict.c_isGeodesic
#print axioms SingularityLab.Geometry.ShearStrict.ricci_curve
#print axioms SingularityLab.Geometry.ShearStrict.continuous_ricci_curve
#print axioms SingularityLab.Geometry.ShearStrict.not_differentiableAt_ricci_curve

#print SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
#print SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullForm
#print SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback
#print SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.chris
#print SingularityLab.Geometry.LorentzMetric.ChartMap.toC3

open SingularityLab.Geometry

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.contDiffOn_pullForm
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback_apply
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_comp
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_of_comp
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_U
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_g
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_Γ
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_riem
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_ricci
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_covD
set_option pp.all true in
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.bridge_isGeodesic_iff
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.contDiff_h
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.not_contDiffAt_four_h
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.contDiff_Phi
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.not_contDiffAt_four_Phi
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.invertible_L
set_option pp.all true in
#check @SingularityLab.Geometry.Shear.fderiv_fderiv_Phi_apply
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.pullback_g_apply
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.pullback_first
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.not_contDiffAt_three_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.Γ_pullback_apply_flat
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.Γ_pullback_e0
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.riem_pullback_zero
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.ricci_pullback_zero
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.c_isGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.ShearFlat.g_velocity
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.pullback_g_apply
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.pullback_e1e1
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.not_contDiffAt_three_pullback
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.c_isGeodesic
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.ricci_curve
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.continuous_ricci_curve
set_option pp.all true in
#check @SingularityLab.Geometry.ShearStrict.not_differentiableAt_ricci_curve

#sg_audit_local
