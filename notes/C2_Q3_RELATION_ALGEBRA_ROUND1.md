# C² Q3 relation algebra round 1

Status: WIP, 2026-11-15. This record was registered after exploratory edits and failing checks;
it is not a pre-proof C1 receipt. Existing curve-tools round 1 is a separate preceding increment.

Scope: actual finite piecewise C² causal/timelike curve affine transport and concatenation,
then transitivity of actual ChronIn/CausIn and C2Chron/C2Caus. This discharges foundational Q3
relation algebra only. Openness, push-up, limit curves and Q4/Q5 remain open.

Budget: two production modules (C2CausalPW plus new C2CausalRelations), one root import if scoped
checks pass, focused audit and controls, under 20 MiB new tracked evidence and under 100 MiB
build output. No dependency changes, no full build/fresh closure. One validation at a time.

Acceptance: direct source elaboration and explicit artifact emission; an audit importing the
new artifact checks exact theorem types and prints axiom closure; a negative control drops the
join equality and must fail for the intended missing hypothesis; an independent semantic review
checks actual C² scope, endpoint agreement and set containment. Every receipt binds source SHA.
A and B remain OPEN / OPEN_WITH_CONTROLS regardless of this round's result.

Initial state: HEAD 7923e180, branch worktree-sg35-q2a, existing curve-tools increment and old
untracked migration/failure evidence preserved. Disk 87%, available memory about 1.4 TiB;
no SingularityLab heavy verifier or project lock observed. Other project processes were read
only and untouched. Toolchain Lean v4.33.1; locked mathlib unchanged.

## Results

- `C2CausalRelations.lean` direct elaboration and explicit OLean/ILean emission: rc=0.
- Root import elaboration: rc=0 (cached dependencies; not a clean build).
- `audit/C2Q3RelationsCheck.lean`: rc=0. Nine selected declarations depend only on
  propext, Classical.choice, Quot.sound; actual arbitrary-C² types and same-R consumers compile.
- Negative missing-join control: rc=1 as expected; hcR cannot fill `c b = d u`.
- Non-fresh module leanchecker for C2CausalPW and C2CausalRelations: both rc=0.
- Independent semantic review: ACCEPT; same-set and endpoint semantics verified.
- Receipt with exact source/artifact/log SHA and command/rc records:
  `logs/c2_q3_relation_algebra_round1/receipt.json`.
- Earlier exploratory scratch/import-path attempts are retained as development evidence and
  are not acceptance evidence. Initial C1 registration was late and remains disclosed.
- Root now imports the new relation module. A remains OPEN; B remains OPEN_WITH_CONTROLS.
  No isolated clean build, full root rebuild or fresh whole-closure run was performed.

Next: local logRelT openness at actual C² endpoints, then chronology openness and mixed push-up.
