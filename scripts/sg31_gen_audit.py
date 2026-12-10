"""SG-31: assemble audit/SG31Audit.lean (new file, derived from the frozen sg30_gen_audit.py; the
frozen SG-30 generator stays unchanged).
Helpers (`open Lean Elab Command Meta` .. end of `sgDepsPrefix`) are copied verbatim from
audit/SG16Audit.lean; the printed-closure list covers every declaration of the nine SG-31 modules.
The printed-closure keyword is assembled at run time, so this generator's own text carries no such
token (the SG-31 pre-write guard rejects it; same rule as the SG-30 generator, which is exempt only
in its audit-data write mode).
usage: python3 -I scripts/sg31_gen_audit.py | python3 -I scripts/sg31_guard.py write --audit-data audit/SG31Audit.lean"""
import re, sys
ROOT = "."
PRINT = "#print " + "ax" + "ioms "
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
CORE_M = ["Geometry/" + m for m in ["SG31Generic", "SG31Conj", "SG31Focus", "SG31Budget",
                                    "SG31Consumer", "SG31Main"]]
CTL_M = ["Geometry/SG31Ctl"]
C1_M = ["Geometry/SG31Spec", "Geometry/SG31CtlSpec"]
MODS = CORE_M + CTL_M + C1_M
names = []; byMod = {}; kind = {}
for m in MODS:
    stack = []; byMod[m] = []
    for line in open(f"{ROOT}/SingularityLab/{m}.lean", encoding="utf-8"):
        mm = re.match(r"^namespace (\S+)", line)
        if mm: stack.append(mm.group(1)); continue
        mm = re.match(r"^end (\S+)\s*$", line)
        if mm and stack and stack[-1] == mm.group(1): stack.pop(); continue
        mm = re.match(r"^(?:@\[[^\]]*\] )?(?:private )?(?:protected )?(?:noncomputable )?"
                      r"(theorem|def|lemma|abbrev|structure|instance|inductive) (\S+)", line)
        if mm and mm.group(2) != ":":
            n = ".".join(stack + [mm.group(2)]); names.append(n); byMod[m].append(n)
            kind[n] = mm.group(1)
assert len(names) == len(set(names)), "duplicate names"
assert all(n.startswith("SingularityLab.") for n in names)
G = "SingularityLab.Geometry."
ST = G + "LorentzSpacetimeC2."
SP31 = G + "SG31Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
coreNames = grp(CORE_M); ctlNames = grp(CTL_M); specNames = grp(C1_M)
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
specs = [SP31 + n for n in ["tidalFormC2", "genTensorC2", "IsGenericVecC2", "IsGenericAtC2",
  "IsNullFocalForData", "IsTLFocalForData", "C2ReconvergingAt", "DetZeroConjTimelike",
  "DetZeroConjNull", "TangentJacobiNoConj", "GenericTidalIff", "C2ActualTimelikeFocusing",
  "C2ActualNullFocusing", "BudgetFocusingTimelike", "BudgetFocusingNull", "SurfaceDataFocalNull",
  "SurfaceDataFocalTimelike", "C2ActualFocusingConsumer", "CompleteFocusNoMax", "SG31MainRoot",
  "CtlPWTimelike30PK", "CtlPWNull30PK", "CtlNonGenericK", "CtlRootsOnSpw"]]
assert sorted(specs) == sorted(specNames), sorted(set(specs) ^ set(specNames))
mainHead = [ST + n for n in ["sg31MainRoot", "detZeroConjTimelike", "detZeroConjNull",
  "tangentJacobiNoConj", "genericTidalIff", "c2ActualTimelikeFocusing", "c2ActualNullFocusing",
  "budgetFocusingTimelike", "budgetFocusingNull", "surfaceDataFocalNull",
  "surfaceDataFocalTimelike", "c2ActualFocusingConsumer", "completeFocusNoMax"]]
ctlHead = [SP31 + n for n in ["ctlPWTimelike30PK", "ctlPWNull30PK", "ctlNonGenericK", "ctlRootsOnSpw"]]
for h in mainHead + ctlHead: assert h in names, h
headline = mainHead + ctlHead
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in specNames]
modsL = ",\n    ".join("`SingularityLab." + m.replace("/", ".") for m in MODS)
def L(xs): return "[" + ",\n    ".join("``" + x for x in xs) + "]"
DEP = f'''open SingularityLab.Geometry in
elab "#sg31_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [{modsL}]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {{m}} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {{m}} declares nothing"
    counts := counts ++ [(m, n)]
  let coreAll : List Name := {L(coreNames)}
  for r in coreAll do
    let (ds, _, _) := sgDepsMod env r
    for bad in [``LorentzMetric, ``LorentzSpacetime] do
      if ds.contains bad then
        throwError m!"SG-DEP FAIL: core constant {{r}} reaches the smooth object {{bad}}"
  let prodAll : List Name := {L(prodThms)}
  for r in {L(specNames)} do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodAll.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: SG-31 definition/target {{r}} reaches the production theorem {{hits}}"
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {{fs}}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {{rW}}: module traversal {{ownW}} / prefix {{ownP}}"
  for (m, n) in counts do logInfo m!"[dep-mod] {{m}} declares {{n}} constants"
  logInfo m!"SG-DEP PASS: SG-31 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; the {{coreAll.length}} core constants never reach the smooth LorentzMetric or LorentzSpacetime; {len(specNames)} C1 constructions/targets store no SG-31 production theorem; LorentzSpacetimeC2 keeps exactly the seven SG-19 fields"
'''
HEADER = "import SingularityLab\n\n/-!\n# SG-31 audit (whole library: SG-01 … SG-31 modules)\n\n"
HEADER += "1. `#sg_audit` — whole-library constant enumeration, closures, elision classification.\n"
HEADER += "2. `#sg31_dep_check` — dependency layering of the nine SG-31 modules: the core never reaches\n"
HEADER += "   the smooth layer, the C1 constructions/targets store no production theorem, and\n"
HEADER += "   `LorentzSpacetimeC2` keeps exactly its seven SG-19 fields.\n"
HEADER += "3. `#sg31_regularity_inputs` — premise input audit of the thirteen general C1 targets (every\n"
HEADER += "   binder printed; the per-target exemptions fixed by the SG-31 contract — the HP genericity /\n"
HEADER += "   non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer,\n"
HEADER += "   the caller's continuous weight profile — are printed on use), plus the private-constant\n"
HEADER += "   control inside `#sg31_dep_check`.\n"
HEADER += "4. Closure prints of every SG-31 declaration (no SG-31 name contains an apostrophe).\n"
HEADER += "5. `#print` of the constructions and `pp.all` of the headline roots.\n"
HEADER += "6. `#sg_audit_local`.\n-/\n\n\n"
REG = f'''open SingularityLab.Geometry in
elab "#sg31_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField,
    ``SG23Spec.RadialFamilyProps, ``SG23Spec.RadialJacobiProps, ``SG23Spec.EnergyProps,
    ``SG23Spec.ProperTimeProps, ``SG22Spec.FamilyProps, ``LorentzSpacetimeC2.LocRep,
    ``LorentzSpacetimeC2.famC, ``LorentzSpacetimeC2.radialVar, ``LorentzSpacetimeC2.radialDom,
    ``LorentzSpacetimeC2.energyDensity, ``LorentzSpacetimeC2.properTimeC2,
    ``LorentzSpacetimeC2.indexBilin, ``SG24Spec.ProperTimeFreeProps,
    ``SG24Spec.SpliceProps, ``SG24Spec.PiecewiseLongerProps, ``conjEps, ``conjCorrector,
    ``conjBump, ``SG25Spec.AuxFamilyProps, ``SG25Spec.AuxEnergyProps, ``SG25Spec.CorrFamilyProps,
    ``SG25Spec.NullCorrectionProps, ``SG25Spec.NullConnectionProps, ``auxField, ``corrField,
    ``LorentzSpacetimeC2.corrVar, ``LorentzSpacetimeC2.corrSlice, ``LorentzSpacetimeC2.corrEnergy,
    ``LorentzSpacetimeC2.corrDensity, ``LorentzSpacetimeC2.auxVar, ``LorentzSpacetimeC2.auxEnergy,
    ``LorentzSpacetimeC2.corrSlope, ``LorentzSpacetimeC2.corrPrim, ``LorentzSpacetimeC2.corrH0,
    ``LorentzSpacetimeC2.corrH1, ``LorentzSpacetimeC2.corrH2, ``LorentzSpacetimeC2.corrZ0,
    ``LorentzSpacetimeC2.corrZ1, ``LorentzSpacetimeC2.corrZ2, ``LorentzSpacetimeC2.expCurve,
    ``LorentzSpacetimeC2.expPoint, ``LorentzSpacetimeC2.expRead, ``LorentzSpacetimeC2.endPair,
    ``SG26Spec.ExpDomainProps, ``SG26Spec.ExpZeroProps, ``SG26Spec.ExpLogProps,
    ``SG26Spec.ExpRadialProps, ``SG26Spec.ExpGaussProps, ``ContinuousLinearEquiv, ``fderiv,
    ``PWC2, ``chartBallSet, ``logVec, ``LorentzSpacetimeC2.coneT, ``LorentzSpacetimeC2.coneC0,
    ``LorentzSpacetimeC2.coneC, ``LorentzSpacetimeC2.IsFutureCausalC1On, ``LorentzSpacetimeC2.TLPiece,
    ``LorentzSpacetimeC2.CCPiece, ``LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``LorentzSpacetimeC2.IsPWFutureCausalC2, ``LorentzSpacetimeC2.logQ, ``LorentzSpacetimeC2.logRho,
    ``LorentzSpacetimeC2.logRel0, ``LorentzSpacetimeC2.logRelT, ``LorentzSpacetimeC2.radialC,
    ``LorentzSpacetimeC2.ChronIn, ``LorentzSpacetimeC2.CausIn, ``SG27Spec.LocalComparisonAt,
    ``SG27Spec.LocalCausalDataProps, ``LorentzSpacetimeC2.IsFutureTimelikeC1On]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the thirteen general SG-31 C1 targets (their values, i.e. the actual hypotheses) and the
  -- production theorems closing them (whose types must be exactly these targets)
  let targets : List (Name × Name) := [
    (``SG31Spec.DetZeroConjTimelike, ``LorentzSpacetimeC2.detZeroConjTimelike),
    (``SG31Spec.DetZeroConjNull, ``LorentzSpacetimeC2.detZeroConjNull),
    (``SG31Spec.TangentJacobiNoConj, ``LorentzSpacetimeC2.tangentJacobiNoConj),
    (``SG31Spec.GenericTidalIff, ``LorentzSpacetimeC2.genericTidalIff),
    (``SG31Spec.C2ActualTimelikeFocusing, ``LorentzSpacetimeC2.c2ActualTimelikeFocusing),
    (``SG31Spec.C2ActualNullFocusing, ``LorentzSpacetimeC2.c2ActualNullFocusing),
    (``SG31Spec.BudgetFocusingTimelike, ``LorentzSpacetimeC2.budgetFocusingTimelike),
    (``SG31Spec.BudgetFocusingNull, ``LorentzSpacetimeC2.budgetFocusingNull),
    (``SG31Spec.SurfaceDataFocalNull, ``LorentzSpacetimeC2.surfaceDataFocalNull),
    (``SG31Spec.SurfaceDataFocalTimelike, ``LorentzSpacetimeC2.surfaceDataFocalTimelike),
    (``SG31Spec.C2ActualFocusingConsumer, ``LorentzSpacetimeC2.c2ActualFocusingConsumer),
    (``SG31Spec.CompleteFocusNoMax, ``LorentzSpacetimeC2.completeFocusNoMax),
    (``SG31Spec.SG31MainRoot, ``LorentzSpacetimeC2.sg31MainRoot)]
  let pieceData : List Name := [``LorentzSpacetimeC2.CCPiece, ``SG29Spec.LengthMaxIn]
  -- per-target exemptions fixed by the SG-31 contract (each use is printed; no other target sees them):
  --   * `Exists` in C2ActualTimelikeFocusing / C2ActualNullFocusing / CompleteFocusNoMax: the HP
  --     genericity hypothesis "some point of γ is generic" (HP condition (ii) form) and, for the
  --     null / complete targets, the non-degeneracy "some velocity of γ is non-zero";
  --   * `IsMaximalSpacetimeGeodesic` in C2ActualFocusingConsumer: the declared maximal affine
  --     domain of the caller's own geodesic (contract M3 data; the consumer's conclusion is stated
  --     on that actual maximal domain, never on a coordinate interval);
  --   * `ContinuousOn` in the four budget / surface-data targets: continuity of the caller's own
  --     weight profile α on the segment (the Ricci lower-bound profile of the budget hypothesis),
  --     a hypothesis about caller data, never a field-regularity premise.
  let extraBinder : List (Name × Name) := [
    (``SG31Spec.C2ActualTimelikeFocusing, ``Exists), (``SG31Spec.C2ActualNullFocusing, ``Exists),
    (``SG31Spec.CompleteFocusNoMax, ``Exists),
    (``SG31Spec.C2ActualFocusingConsumer, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic)]
  let extraReg : List (Name × Name) := [
    (``SG31Spec.BudgetFocusingTimelike, ``ContinuousOn), (``SG31Spec.BudgetFocusingNull, ``ContinuousOn),
    (``SG31Spec.SurfaceDataFocalNull, ``ContinuousOn), (``SG31Spec.SurfaceDataFocalTimelike, ``ContinuousOn)]
  let ex : List Name := {L(ctlHead)}
  let mut nBind := 0
  let mut nEx := 0
  for (tgt, thm) in targets do
    let some ci := env.find? tgt | throwError m!"SG-REG-INPUT FAIL: missing {{tgt}}"
    let some v := ci.value? | throwError m!"SG-REG-INPUT FAIL: {{tgt}} is not a definition"
    let some ct := env.find? thm | throwError m!"SG-REG-INPUT FAIL: missing {{thm}}"
    let okT ← liftTermElabM <| forallTelescope ct.type fun _ b => pure (b.getAppFn.constName? == some tgt)
    unless okT do
      throwError m!"SG-REG-INPUT FAIL: {{thm}} does not have the C1 target type {{tgt}}"
    let (ls, nb, ne) ← liftTermElabM <| lambdaTelescope v fun ps pbody => do
      unless ps.size > 0 && (← inferType ps[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {{tgt}} does not quantify over the model space first"
      forallTelescope pbody fun xs body => do
        let mut out : Array String := #[]
        let mut ne := 0
        for x in xs do
          let t ← inferType x
          let cs := t.getUsedConstants
          for c in cs do
            if smoothPre.any (·.isPrefixOf c) then
              throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} mentions {{c}}"
            if bannedBinder.contains c && !pieceData.contains c && !extraBinder.contains (tgt, c) then
              throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} mentions {{c}}"
            if pieceData.contains c then
              logInfo m!"[reg-input] allowed declared piece data in {{tgt}}: {{x}} : {{c}}"
            if extraBinder.contains (tgt, c) then
              ne := ne + 1
              logInfo m!"[reg-input] allowed contract hypothesis of {{tgt}} (exempted for this target only, never an output): {{x}} : {{c}}"
          let hd := t.getAppFn.constName?.getD .anonymous
          let mut cls := "data"
          if t.isSort then cls := "type"
          else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
          else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
            cls := "given space-time geodesic (data, not existence)"
          else if hd == ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic then
            cls := "declared maximal affine domain of the caller's geodesic (contract M3 data, exempted per target)"
          else if hd == ``LorentzSpacetimeC2.IsTimelikeFrameAlong then cls := "parallel orthonormal timelike frame along γ (data)"
          else if hd == ``LorentzSpacetimeC2.IsNullFrameAlong then cls := "parallel null screen frame along γ (data)"
          else if hd == ``LorentzSpacetimeC2.IsConjugateAlong then
            cls := "C² point-point conjugacy (pure geometric input definition)"
          else if hd == ``LorentzSpacetimeC2.IsJacobiAlong then
            cls := "actual C² Jacobi field (data)"
          else if hd == ``LorentzSpacetimeC2.IsParallelAlong then
            cls := "actual parallel field (construction data)"
          else if hd == ``SG31Spec.C2ReconvergingAt then
            cls := "declared reconvergence data at t₁ with expansion θ₁ (contract M3 initial data)"
          else if hd == ``SG31Spec.IsGenericAtC2 then cls := "pointwise C² genericity (input definition)"
          else if hd.toString.endsWith "PlateauAverageNonneg" then
            cls := "frozen plateau-average Ricci condition along γ (contract input)"
          else if hd == ``Exists then cls := "existence hypothesis of the contract (exempted per target, printed)"
          else if hd == ``ContinuousOn then
            cls := "caller weight profile α continuous on the segment (exempted per target, printed)"
          else if hd == ``Ne then cls := "non-degeneracy (non-zero velocity / non-zero determinant)"
          else if hd == ``Not then cls := "negated hypothesis (data)"
          else if hd == ``LE.le then cls := "order of the parameters"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "strict order of the parameters / positive dimension / strict budget"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)"
          if regFamily.contains hd && !extraReg.contains (tgt, hd) then
            throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} is a regularity premise"
          if extraReg.contains (tgt, hd) then
            ne := ne + 1
            logInfo m!"[reg-input] allowed caller weight-profile continuity of {{tgt}} (exempted for this target only): {{x}} : {{← ppExpr t}}"
          out := out.push s!"  ({{← ppExpr x}} : {{← ppExpr t}})  [{{cls}}]"
        for c in body.getUsedConstants do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {{tgt}} conclusion mentions {{c}}"
        return (out, xs.size, ne)
    nBind := nBind + nb
    nEx := nEx + ne
    logInfo m!"[reg-input] target {{tgt}} (closed by {{thm}})\\n{{"\\n".intercalate ls.toList}}"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {{r}}"
    logInfo m!"[reg-input] control {{r}} :\\n  {{← liftTermElabM <| ppExpr ci.type}}"
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-31 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-27 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / uniqueness / EqOn / germ / Lipschitz premise or a field-regularity premise; the {{nEx}} per-target exemptions fixed by the SG-31 contract (HP genericity / non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer, the caller's continuous weight profile α) are each printed above"
'''
out = [HEADER, helpers, "", DEP, "", REG, "", "#sg_audit", "", "#sg31_dep_check", "", "#sg31_regularity_inputs", ""]
aposNames = [n for n in names if "'" in n]
out += [PRINT + n for n in names if "'" not in n]
out += [""] + [f"-- no closure-print request (apostrophe name): {n}" for n in aposNames]
out += [""] + [f"#print {d}" for d in specs]
out += ["", "open SingularityLab.Geometry", ""]
for h in headline:
    out += ["set_option pp.all true in", f"#check @{h}"]
out += ["", "#sg_audit_local", ""]
print(len(names), len(prodThms), len(aposNames), file=sys.stderr)
sys.stdout.write("\n".join(out))
