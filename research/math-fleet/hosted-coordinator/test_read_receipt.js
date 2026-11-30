/* Pure-JavaScript receipt-reader tests; pass the pinned coordinator source text explicitly. */
(function installMathFleetReceiptReaderTests(root) {
  "use strict";
  root.runMathFleetReceiptReaderTests = function run(codec, reader, coordinatorText) {
    const c = codec, decode = reader.decode, errors = [], passed = [];
    const copy = object => JSON.parse(JSON.stringify(object));
    const part = (text, path, commit) => ({ text, path, commit, sha256: c.sha256(text), blob_sha: c.gitBlobSHA(text) });
    const generated = "2026-11-30T05:30:00Z", head = "b".repeat(40);
    const state = { schema_version: 1, revision: 0, updated_at: "2026-11-30T05:29:00Z",
      deployment: { ready: true }, config: { worker_count: 10, lease_seconds: 5400, heartbeat_seconds: 600 },
      workers: Object.fromEntries(Array.from({ length: 10 }, (_, i) =>
        ["w" + String(i + 1).padStart(2, "0"), { generation: 0, lease: null }])),
      targets: {}, assignments: {}, events: [], note: "数学 ∀😀 λ\nquote:\"" };
    const requestedAction = { op: "acquire", worker: "w01", run_id: "test-only-synthetic-run", target: null };
    const control = { ...part(JSON.stringify(state) + "\n", "research/math-fleet/CONTROL.json", head), head_sha: head };
    delete control.commit;
    const action = { ...requestedAction, now: generated };
    const proposal = c.plan(control.text, action, control.blob_sha, head);
    const fixture = {
      schema_version: 1, kind: "math_fleet_coordination_plan", repository: "tharunekam/open-math-agents",
      control_branch: "research/math-fleet-control", generated_at: generated,
      completed_at: "2026-11-30T05:30:01Z", action,
      request: part(JSON.stringify({ schema_version: 1, action: requestedAction }) + "\n",
        "research/math-fleet/hosted-coordinator/request.json", "a".repeat(40)),
      coordinator: part(coordinatorText, "research/math-fleet/tools/coordination.py",
        "95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff"),
      control, proposal, verification: c.verifyProposal(proposal, control.text, control.blob_sha, head),
      original_exit_codes: { plan: 0, "verify-proposal": 0 },
      snapshot_still_current_at_completion: true, remote_write_performed: false
    };
    const bytes = text => Array.from(text).reduce((n, s) => n + (s.codePointAt(0) < 0x80 ? 1 :
      s.codePointAt(0) < 0x800 ? 2 : s.codePointAt(0) < 0x10000 ? 3 : 4), 0);
    const raw = object => JSON.stringify(object) + "\n";
    const frames = text => {
      const points = Array.from(text), count = Math.ceil(points.length / 400), sha256 = c.sha256(text), lines = [];
      for (let index = 0; index < count; index++) lines.push("MATHFLEET_COORDINATOR_RECEIPT " +
        JSON.stringify({ index, count, sha256, text: points.slice(index * 400, (index + 1) * 400).join("") }));
      lines.push("MATHFLEET_COORDINATOR_DONE " + JSON.stringify({ count, sha256, bytes: bytes(text) }));
      return lines;
    };
    const base = frames(raw(fixture)), options = { now: "2026-11-30T05:30:02Z",
      expected: { request: { commit: fixture.request.commit, sha256: fixture.request.sha256 } } };
    const execute = (name, accepted, operation) => {
      try { const result = operation(); if (!accepted) errors.push(name + ": unexpectedly accepted"); else {
        if (result.remote_write_performed !== false || result.requires_remote_cas_and_readback !== true)
          errors.push(name + ": unsafe result flags"); else passed.push(name); } }
      catch (error) { if (accepted) errors.push(name + ": " + error.message); else passed.push(name); }
    };
    const check = (name, lines, opts = options, accepted = false) =>
      execute(name, accepted, () => decode(lines.join("\n"), opts, c));
    const mutated = (name, change) => { const value = copy(fixture); change(value); check(name, frames(raw(value))); };
    const frameChange = (name, index, change) => {
      const lines = base.slice(), prefix = index === lines.length - 1 ? "MATHFLEET_COORDINATOR_DONE " :
        "MATHFLEET_COORDINATOR_RECEIPT ";
      const value = JSON.parse(lines[index].slice(prefix.length)); change(value);
      lines[index] = prefix + JSON.stringify(value); check(name, lines);
    };
    check("valid Unicode, quotes, escaped newline", base, options, true);
    check("valid timestamp prefixes and CRLF", base.map(line => "2026-11-30T05:30:01.0000000Z " + line + "\r"), options, true);
    check("valid nonframe log noise", ["setup", "stdout text", ...base, "cleanup"], options, true);
    check("valid historical audit without freshness claim", base, {}, true);
    check("valid freshness boundary exactly 60s", base, { now: "2026-11-30T05:31:00Z" }, true);
    check("truncated DONE", base.slice(0, -1));
    check("missing middle chunk", base.filter((_, i) => i !== 2));
    check("duplicate chunk", [...base.slice(0, 2), base[1], ...base.slice(2)]);
    check("swapped chunks", [base[1], base[0], ...base.slice(2)]);
    check("duplicate DONE", [...base, base[base.length - 1]]);
    check("chunk after DONE", [...base, base[0]]);
    check("DONE without chunks", base.slice(-1));
    check("unknown reserved frame", [...base.slice(0, -1), "MATHFLEET_COORDINATOR_BROKEN {}", base.at(-1)]);
    frameChange("mixed digest", 1, value => { value.sha256 = "0".repeat(64); });
    frameChange("mixed count", 1, value => { value.count++; });
    frameChange("zero count", 0, value => { value.count = 0; });
    frameChange("noninteger count", 0, value => { value.count = 1.5; });
    frameChange("too many chunks", 0, value => { value.count = 8193; });
    frameChange("string index", 0, value => { value.index = "0"; });
    frameChange("extra frame field", 0, value => { value.extra = true; });
    frameChange("empty chunk", 0, value => { value.text = ""; });
    frameChange("oversized chunk", 0, value => { value.text = "a".repeat(401); });
    frameChange("unpaired Unicode surrogate", 0, value => { value.text = "\ud800"; });
    frameChange("edited chunk with unchanged digest", 0, value => { value.text = value.text.replace("schema", "Schema"); });
    frameChange("wrong byte count", base.length - 1, value => { value.bytes++; });
    frameChange("missing DONE byte count", base.length - 1, value => { delete value.bytes; });
    check("missing final newline", frames(raw(fixture).slice(0, -1)));
    check("double final newline", frames(raw(fixture) + "\n"));
    check("duplicate receipt key", frames(raw(fixture).replace('{"schema_version":1,', '{"schema_version":1,"schema_version":1,')));
    check("duplicate frame key", base.map((line, i) => i ? line : line.replace('{"index":0,', '{"index":0,"index":0,')));
    mutated("wrong repository", value => { value.repository = "another/repository"; });
    mutated("wrong control branch", value => { value.control_branch = "main"; });
    mutated("snapshot changed", value => { value.snapshot_still_current_at_completion = false; });
    mutated("remote write reported", value => { value.remote_write_performed = true; });
    mutated("planner failed", value => { value.original_exit_codes.plan = 1; });
    mutated("verifier failed", value => { value.original_exit_codes["verify-proposal"] = 1; });
    mutated("verification not valid", value => { value.verification.valid_for_snapshot = false; });
    mutated("verification reports mutation", value => { value.verification.remote_write_performed = true; });
    mutated("source bytes differ", value => { value.coordinator.text += "# changed\n"; });
    mutated("replacement source with updated hashes", value => {
      value.coordinator.text += "# changed\n"; value.coordinator.sha256 = c.sha256(value.coordinator.text);
      value.coordinator.blob_sha = c.gitBlobSHA(value.coordinator.text);
    });
    mutated("wrong request path", value => { value.request.path = "other/request.json"; });
    mutated("wrong control Git blob", value => { value.control.blob_sha = "0".repeat(40); });
    mutated("invalid timestamp", value => { value.generated_at = "not a date"; });
    mutated("invalid calendar date", value => { value.generated_at = "2026-02-30T05:30:00Z"; });
    mutated("completion before generation", value => { value.completed_at = "2026-11-30T05:29:59Z"; });
    mutated("action after completion", value => { value.action.now = "2026-11-30T05:30:02Z"; });
    check("stale 61-second source", base, { now: "2026-11-30T05:31:01Z" });
    check("future receipt", base, { now: "2026-11-30T05:29:59Z" });
    check("freshness override above 60s", base, { now: options.now, maxAgeSeconds: 61 });
    check("wrong expected request commit", base, { expected: { request: { commit: "f".repeat(40) } } });
    check("wrong expected source hash", base, { expected: { coordinator: { sha256: "f".repeat(64) } } });
    check("unsupported expected provenance", base, { expected: { action: { op: "take" } } });
    const crossMutated = (name, change) => {
      const value = copy(fixture); change(value); check(name, frames(raw(value)), { now: options.now });
    };
    const replaceRequest = (value, change) => {
      const request = JSON.parse(value.request.text); change(request); value.request.text = JSON.stringify(request) + "\n";
      value.request.sha256 = c.sha256(value.request.text); value.request.blob_sha = c.gitBlobSHA(value.request.text);
    };
    crossMutated("rehashed request action differs", value => replaceRequest(value, request => { request.action.worker = "w02"; }));
    crossMutated("rehashed request specifies now", value => replaceRequest(value, request => { request.action.now = generated; }));
    crossMutated("rehashed receipt action differs", value => { value.action.worker = "w02"; });
    crossMutated("rehashed proposal action differs", value => { value.proposal.action.worker = "w02"; });
    crossMutated("rehashed generated timestamp differs", value => { value.generated_at = "2026-11-30T05:29:59Z"; });
    crossMutated("rehashed proposal schema differs", value => { value.proposal.schema_version = 2; });
    crossMutated("rehashed proposal reports mutation", value => { value.proposal.remote_write_performed = true; });
    crossMutated("rehashed requires head differs", value => { value.proposal.requires.branch_head_sha = "c".repeat(40); });
    crossMutated("rehashed requires blob differs", value => { value.proposal.requires.control_blob_sha = "c".repeat(40); });
    crossMutated("rehashed requires revision differs", value => { value.proposal.requires.state_revision++; });
    crossMutated("rehashed requires canonical digest differs", value => { value.proposal.requires.state_sha256 = value.control.sha256; });
    crossMutated("rehashed proposed state differs", value => { value.proposal.proposed_state.revision++; });
    crossMutated("rehashed proposed content differs", value => { value.proposal.proposed_content += " "; });
    crossMutated("rehashed confirmation blob differs", value => { value.proposal.confirmation.control_blob_sha = "c".repeat(40); });
    crossMutated("rehashed confirmation digest differs", value => { value.proposal.confirmation.state_sha256 = "c".repeat(64); });
    crossMutated("rehashed confirmation revision differs", value => { value.proposal.confirmation.state_revision++; });
    const output = decode(base.join("\n"), {}, c);
    if (output.freshness_verified !== false || output.raw !== raw(fixture)) errors.push("historical audit mislabeled or bytes changed");
    return { tests: passed.length + errors.length, passed: passed.length, failures: errors,
      names: passed, fixture_chunks: base.length - 1, fixture_unicode_scalar_count: Array.from(raw(fixture)).length,
      fixture_bytes: bytes(raw(fixture)), synthetic_worker_adapter_plan_verified: true, original_python_invocations: 0, remote_writes_performed: 0 };
  };
})(globalThis);
