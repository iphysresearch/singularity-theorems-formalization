import Lean

/-!
# Build-time evidence that `autoImplicit = false` is in effect

Both checks below fail the build of this module if the library is compiled with
`autoImplicit = true` (Lean's default).  Negative control: `logs/<run>/autoImplicit_negative_control.log`
written by `scripts/sg01_verify.sh` (the same file compiled with plain `lake env lean`, i.e. without the
lakefile options, must fail).
-/

open Lean Elab Command in
run_cmd do
  if Lean.Elab.autoImplicit.get (← getOptions) then
    throwError "SingularityLab must be built with autoImplicit = false"

/--
error: Unknown identifier `x`

Note: It is not possible to treat `x` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `x`

Note: It is not possible to treat `x` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
example : x = x := rfl
