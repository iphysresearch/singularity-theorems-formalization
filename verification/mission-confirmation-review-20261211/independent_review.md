# Independent review of currently attached Prove2Me items

Review date: 2026-12-11. Scope: the saved live API readback in `live/`, the two staged upload manifests, the original three scalar source modules, and existing validation/proof-readback receipts. This review did not mutate a mission, confirm an item, submit a mission, or run Lean again.

**Verdict:** the seven currently attached items in the smooth mission can reasonably receive the author's **All confirm**, understood as confirmation of these exact six scalar theorems and one scalar definition. No mathematical statement/NLP mismatch requiring a correction was found. This does **not** confirm completion or transfer of the whole smooth library or of a singularity/incompleteness theorem. The C² mission cannot yet be endorsed as a completed upload: it has **zero items and zero goals**, and its actual causal-core and endpoint declarations remain untransplanted.

## Evidence and checks

- Smooth mission: `Draft`, `item_count = 7`, `confirmed_count = 0`; one definition, one supporting milestone, five theorem goals. All six theorem nodes are public `Proved`, each with one `ACCEPTED` submission and no error message. The definition is public. Live item flags are empty. Built-in item readback fields are null and audit lists are empty; these fields must not be described as completed platform semantic audits.
- C² mission: `Draft`, `item_count = 0`, `confirmed_count = 0`, `goal_item_ids = []`.
- For every theorem, the live formal statement, preamble, title and natural-language statement match the appropriate staged payload exactly. The preambles explicitly bind the real functions and parameters; the primes in `W'` and `W''` are names constrained by genuine `HasDerivAt` hypotheses, not unverified derivative notation.
- Existing proof readback receipts record exact uploaded/returned proof hashes for all six accepted submissions. Existing local validation records check equality with the original Lean types and the allowed standard axioms. Server acceptance alone was not used as a substitute for the following semantic review.
- The `by sorry` suffix in the problem statement field is the platform's theorem-problem template. The separate accepted proof submissions are the proof evidence; the template suffix must not be confused with the content of those proofs.

## Item-by-item semantic review

| Item | Exact content and edge cases | Result |
| --- | --- | --- |
| `deriv_neg_of_pos` | Global genuine first/second derivatives, continuous second derivative, nonnegative continuous comparison coefficient on `[0,T]`, initial values, positive-region comparison, strict integral budget, `τ ≤ T`, and positivity on `[0,τ]`. Conclusion is derivative negativity on that interval. Empty intervals are permitted and explicitly disclosed; the NLP does not claim an interval exists. | Confirmable as stated. |
| `budget_focusing` | Adds `1 ≤ (κ−A)T` and concludes a zero in `(0,T]`. The NLP's claim that `T > 0` and `κ > 0` follow is correct: the strict gap and length force positive `T`, after which nonnegativity of the integral gives positive `κ`. No geometric or global conclusion is claimed. | Confirmable as stated. |
| `classical_focusing` | Requires `κ > 0`, genuine derivatives, continuous second derivative, and concavity only where the amplitude is positive on `[0,κ⁻¹]`. It concludes a scalar zero in `(0,κ⁻¹]`. | Confirmable as stated. |
| `budget_focusing_first_zero` | Same budget/length hypotheses; positivity is on `[0,t₀)` and the zero is in `(0,T]`. The formal derivative bound is `W'(t₀) ≤ −(κ−A)`; the NLP's further `< 0` follows immediately from the strict budget hypothesis. “First zero” means first after the normalized initial point, not first on all of ℝ. | Confirmable as stated. |
| `scalar_raychaudhuri_iff` | Pointwise hypotheses require `d ≠ 0`, `W(t) ≠ 0`, and both genuine derivative relations at `t`. It is an equivalence of scalar equations. `σsq` and `R` are arbitrary real parameters; the NLP explicitly prevents the superscript-like notation from implying nonnegativity. No Ricci tensor or geometric Raychaudhuri equation is derived. | Confirmable as stated. |
| `budget_focusing_theta_blowup` | Same budget hypotheses plus `d > 0`; concludes a first zero and the left-hand filter limit of `dW'/W` to `−∞`. It does not assert that the total real-valued definition has an infinite value at the zero, or that a geodesic is incomplete. | Confirmable as stated. |
| `expansion` | Exactly `d * W' t / W t`, for all real inputs and arbitrary functions. Real division is total in Lean; at `W(t)=0` the value is zero. The NLP expressly separates this definition from the nonvanishing and derivative hypotheses used by logarithmic-derivative identities. | Confirmable as stated. |

## Remaining publication boundaries

The mission descriptions already disclose the partial transfer and distinguish scalar results from geometric focusing and global incompleteness. A paired “Singularity Theorems I/II” series title can identify the planned collection, provided these disclosures remain prominent. Renaming does not change the seven-item boundary or make the empty C² mission complete.

No statement correction is required before confirming the seven current smooth items. An optional presentation improvement is to mark the copied historical source comments as historical: the expansion definition and θ/W preambles retain the early note “no such objects exist in this project yet” and “geometric bridge pending (SG-02)”. Those sentences describe the early scalar module, not the current whole source repository. They do not alter the Lean definition or the correctly bounded item NLP.

The intended GitHub source links are expressly marked as awaiting authenticated push. They are not evidence of a successful public source mirror. Public Project launch, whole-library upload, GitHub publication, and a Zenodo DOI remain independent publication gates. This report grants none of those statuses.
