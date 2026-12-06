# Preview a shared reduction-credit budget

This is a proposal to pilot **one descendant credit budget per canonical catalogue root**. A Lean-valid reduction remains visible and usable. A child only earns proposed credit after a usefulness review bound to its exact statement. A short proof is not a reason to reject a useful lemma.

This tool only reads a prepared JSON file and prints a report. It does not query the GitHub API, run Lean, modify credits, deploy, or affect merge order. The existing checker continues to decide whether a proof passes Lean.

## Run

```text
python3 tools/reduction_credit_shadow.py pilot.json
python3 -m unittest discover -s tests -p 'test_reduction_credit_shadow.py'
```

Use input from a maintainer export, not fields supplied by submitters. Example:

```json
{
  "root_budgets": {"example-root": 5},
  "already_paid": [],
  "candidates": [
    {
      "root_id": "example-root",
      "target_id": "example-root.R1.H1",
      "intake_order": 1,
      "statement_sha256": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
      "requested_points": 4,
      "lean_passed": true,
      "easy_hint": true,
      "review": {
        "decision": "approve",
        "statement_sha256": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
      }
    }
  ]
}
```

Resolve root IDs through catalogue ancestry; do not use a caller-supplied root or parse a suffix as authority. Export one canonical ordering from recorded intake, regardless of submission channel. The pilot accepts only one candidate row per target ID; the exporter should resolve multiple filings through the existing priority process first. Each historical paid row contains root ID, target ID, statement SHA-256 and points; preserve those awards. Historical roots already beyond the proposed cap are flagged, not debited. Invalid or ambiguous input exits with status 2.

Use one fingerprint from the trusted checked statement representation and bind the review to it. Identical digests within a root are a conservative duplicate signal, not a test of mathematical equivalence. The optional easy hint never determines the outcome. Reviewers should check that a proposed leaf fills a real gap in the parent, does not restate it, and is not redundant with another child. Record approved/rejected/needs-review separately from Lean pass/fail.

## Rollout

1. Export a small representative set, e.g. 50 recent reductions with child proofs from single and batch submissions. Record exactly what was sampled.
2. Run this tool in shadow mode. Compare independent reviewer agreement, holds/false positives, and fraction of credit concentrated among many sibling leaves. Estimate potential checker load saved separately: a scoring-only hold has no immediate effect on checker runs.
3. Review disagreements and choose a cap before proposing enforcement. To go live, persist the reviewed fingerprint and allocations transactionally with an idempotency key for each award. Use the same policy for both submission channels. Do not modify historical credit or make this preview the source of truth.
