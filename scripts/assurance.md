# Offline assertion reader

Run locally with Python 3.10 or later. No scheduler, network client, repair or persistent state.
Use a trusted producer to prepare a complete, sorted assertion set for **one** rule, scope, policy and cut.
The reader evaluates these normalized facts only. It cannot certify the producer, reconstruct missing history,
authenticate an arbitrary manifest or decide eligibility. Keep the evidence, mappings, exclusions, policy interval,
watermarks and original signed manifest with the custodian. Obtain the expected SHA-256 independently.

    python3 -B scripts/assurance.py EXPECTED_SHA256 < assertions.jsonl
    python3 -B -m unittest discover -s tests -p test_assurance.py

Use UTF-8 JSON Lines terminated by LF. The first object has exactly the following fields.

    {"version":1,"rule":"M22","scope":"fixture","generation":1,"cutoff":12,"observed":14,"policy":"p1","complete":true,"rows":1,"source":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","view":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","environment":"synthetic"}
    ["cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",[503,false]]

Use synthetic or snapshot. Source and view are lowercase SHA-256 pins of the authoritative and observed manifests.
Times are integer UTC ticks in one declared precision. Generation increases within scope. Use opaque non-personal
scope and policy codes. Each assertion is a pair of unique ascending 64-character lowercase hex key and field array.
Keys must be opaque producer tokens, stable within scope. Never export private identifiers. The producer must join
the full union, account for exclusions, resolve versions and apply any deadline or time uncertainty before comparison.
Missing facts use null. Incompatible, missing or partial inputs require complete=false or no report.
Use a distinct complete scope for an independently sufficient contradiction. A known contradiction can
survive missing unrelated fields in that scope. Invalid supplied values fail the partition even on partial rows.
A job failure in M18 is distinct from an absent disposition, which requires an independent deadline check.

| Rule | Ordered fields and scope |
|---|---|
| M01 | Mapped, outcome or none, valid step with parent, documented exclusion. Structural membership only. |
| M02 | Expected and displayed count, including 0/1 predicate membership. |
| M03 | Claim (accepted, checked, queue or limited), member (proof, statement, reduction or absent), exact target/head/blob/polarity match, checked successfully, accepted, open at cutoff. Resolve mixed submissions per member. |
| M04 | Sequence, original line, entry hash, parsed previous hash, expected previous hash from independently ordered chain. Producer pins genesis, sequence coverage and head. |
| M05 | Landing time, observation time, versioned phrase class (absence, guarantee or limited). Wording only. |
| M06 | Authorized, due time, successful projection checkpoint, visible multiplicity for one role. |
| M07 | Entitlement, signed movement, distinct commits, active first decisions, role match per authorized share. Pair with M19 for unexpected effects. |
| M08 | Unresolved statement flag, unqualified original claim. No scientific verdict. |
| M09 | Remaining, excluded, promised available. One-sided eligibility screen. |
| M10 | Strictly larger count, zero-based board offset, shared/ordinal/unknown policy, two identically labelled ranks. |
| M11 | Snapshot time, observation, approved age budget, claims current. Freshness only. |
| M12 | Covered activity, categorical denial in same covered period. |
| M13 | Start inclusive, end exclusive, named event time, included. |
| M14 | Origin and view (proof, disproof or missing), aligned/converged/unmatched. Convergence requires later evidence. |
| M15 | Expected USD, GBP, displayed USD, GBP in integer minor units, one amount per prize. |
| M16 | Expected and observed multiplicity, content matches, parent matches, exact/historical/wrong_path/unresolved/body_only. Separate each role. |
| M17 | Source allowed, candidate count, declared match. One single-valued role. |
| M18 | Deadline, independent clock, success/suppressed/unchanged/failure/missing at deadline. |
| M19 | Required count, distinct durable commits, exact payload, first decisions, conflicting event reuse per logical effect. |
| M20 | Intended and stored content identifiers, running, schema and mappings verified, ready or skipped. |
| M21 | Terminal state (ok/error/lost), setup complete, ready, retry failed after commit, hits, expected hits. |
| M22 | HTTP status, complete render on a route expecting 200. |

A zero exit means all applicable assertions in this partition passed. Exit 1 requires review, including a wholly
inapplicable or empty partition. Exit 2 means execution failed. Treat a missing process result as failure.
Only trust the final report after pin validation. Reports sample up to 20 opaque incidents.
Never combine partitions into an overall pass without an independent coverage check.
Reports include `keys`, the SHA-256 of the concatenated ascending ASCII key strings, each 64 bytes.
Use compare() only on reports from this reader. Aggregate comparison requires consecutive generation numbers,
nondecreasing cutoff and observation times, matching keys and no insufficient-evidence rows. It abstains on
older reports lacking the key digest. Equal key sets cannot prove source completeness or authenticate a cut.
A lower count never closes a finding. Keep synthetic and snapshot findings separate.
Lines are limited to 64 KiB, partitions to 8 GiB and processing to 20 minutes between reads.
Run with an external memory and wall-time limit for stalled input. This prototype does not implement a journal.
