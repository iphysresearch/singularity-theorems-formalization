import SingularityLab

/-!
# SG-01 audit

1. `#sg_audit` enumerates every constant declared in a module under `SingularityLab`, prints its kind
   and full type, computes its axiom closure (`Lean.collectAxioms`), and **fails** if any axiom outside
   `{propext, Classical.choice, Quot.sound}` (e.g. `sorryAx`) occurs or if any `axiom` is declared.
2. `#print axioms` for each main public result (standard output format).
3. `#sg_audit_local` (last command) checks every constant declared in this audit file itself:
   none may be an `axiom`, and axiom closures must stay in the approved set.  Text after it is covered
   by the comment-aware source scan `scripts/lean_source_scan.py` (forbids `axiom`, `#exit`, …).

Run: `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean`.
-/

open Lean Elab Command Meta

elab "#sg_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut printed := 0
  let mut bad : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SingularityLab).isPrefixOf mod do continue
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
        logInfo m!"[{mod}] {kind} {n} :\n  {ty}\n  axioms: {axs.toList}"
        printed := printed + 1
  if bad.isEmpty then
    logInfo m!"SG-AUDIT PASS: {count} constants checked ({printed} public listed); every axiom closure ⊆ {allowed}"
  else
    throwError m!"SG-AUDIT FAIL: {bad.toList}"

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

#sg_audit

#print axioms SingularityLab.Scalar.budget_focusing
#print axioms SingularityLab.Scalar.budget_focusing_contract
#print axioms SingularityLab.Scalar.budget_focusing_contDiff
#print axioms SingularityLab.Scalar.budget_focusing_first_zero
#print axioms SingularityLab.Scalar.deriv_neg_of_pos
#print axioms SingularityLab.Scalar.classical_focusing
#print axioms SingularityLab.Scalar.classical_focusing_of_le
#print axioms SingularityLab.Scalar.classical_focusing_contDiff
#print axioms SingularityLab.Scalar.concave_implies_budget_comparison
#print axioms SingularityLab.Scalar.Example.focusing
#print axioms SingularityLab.Scalar.Example.focusing_contDiff
#print axioms SingularityLab.Scalar.Example.new_and_not_old
#print axioms SingularityLab.Scalar.Example.W_one
#print axioms SingularityLab.Scalar.Example.defect_eq
#print axioms SingularityLab.Scalar.expansion_riccati
#print axioms SingularityLab.Scalar.scalar_raychaudhuri_iff
#print axioms SingularityLab.Scalar.scalar_raychaudhuri_budget_focusing
#print axioms SingularityLab.Scalar.budget_focusing_theta_blowup

-- definition bodies (so that the values of the explicit instance and of `expansion` are visible)
#print SingularityLab.Scalar.expansion
#print SingularityLab.Scalar.Example.W
#print SingularityLab.Scalar.Example.W'
#print SingularityLab.Scalar.Example.W''
#print SingularityLab.Scalar.Example.a
#print SingularityLab.Scalar.Example.T
#print SingularityLab.Scalar.Example.κ

#sg_audit_local
