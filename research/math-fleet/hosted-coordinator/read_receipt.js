/* Read authenticated GitHub job logs. Requires the pinned MathFleetWorkerCoordinator codec.
 * Decoding validates a recorded plan; it never applies it or authorizes a remote write. */
(function installMathFleetReceiptReader(root) {
  "use strict";
  const FRAME = "MATHFLEET_COORDINATOR_RECEIPT ", DONE = "MATHFLEET_COORDINATOR_DONE ";
  const PIN = { commit: "95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff",
    path: "research/math-fleet/tools/coordination.py", blob_sha: "065eb9ba371c29a2939d478e430c22b78ea36a1b",
    sha256: "d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0" };
  const OWN = (object, key) => Object.prototype.hasOwnProperty.call(object, key);
  const fail = message => { throw new Error("Coordinator receipt: " + message); };
  const require = (test, message) => { if (!test) fail(message); };
  const object = value => value !== null && typeof value === "object" && !Array.isArray(value);
  const digest = value => typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
  const git = value => typeof value === "string" && /^[0-9a-f]{40}$/.test(value);
  const keys = (value, names) => object(value) && Object.keys(value).length === names.length &&
    names.every(name => OWN(value, name));
  function utf8Length(value) {
    let size = 0;
    for (const character of value) {
      const point = character.codePointAt(0);
      require(point < 0xd800 || point > 0xdfff, "unpaired Unicode surrogate");
      size += point < 0x80 ? 1 : point < 0x800 ? 2 : point < 0x10000 ? 3 : 4;
    }
    return size;
  }
  function decode(log, options = {}, codec = root.MathFleetWorkerCoordinator) {
    require(typeof log === "string" && log.length <= 16000000, "invalid or oversized log");
    require(object(options) && codec && ["parseJSON", "sha256", "gitBlobSHA", "timepoint", "content", "digest"]
      .every(name => typeof codec[name] === "function"), "options or pinned codec missing");
    let count, hash, done = null;
    const chunks = [];
    for (let line of log.split(/\r?\n/)) {
      line = line.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /, "");
      if (!line.startsWith("MATHFLEET_COORDINATOR_")) continue;
      require(done === null, "frame after completion or duplicate completion");
      require(line.startsWith(FRAME) || line.startsWith(DONE), "unknown or malformed frame");
      const chunk = line.startsWith(FRAME);
      const record = codec.parseJSON(line.slice(chunk ? FRAME.length : DONE.length));
      require(keys(record, chunk ? ["index", "count", "sha256", "text"] :
        ["count", "sha256", "bytes"]), "unexpected frame fields");
      require(Number.isSafeInteger(record.count) && record.count > 0 && record.count <= 8192 &&
        digest(record.sha256), "invalid frame manifest");
      if (count === undefined) { count = record.count; hash = record.sha256; }
      require(count === record.count && hash === record.sha256, "mixed receipt frames");
      if (chunk) {
        require(record.index === chunks.length && chunks.length < count, "duplicate or missing sequence");
        require(typeof record.text === "string" && Array.from(record.text).length > 0 &&
          Array.from(record.text).length <= 400, "invalid chunk text");
        chunks.push(record.text);
      } else {
        require(chunks.length === count, "incomplete receipt");
        require(Number.isSafeInteger(record.bytes) && record.bytes > 0 && record.bytes <= 8000000,
          "invalid receipt byte count");
        done = record;
      }
    }
    require(done !== null && chunks.length === count, "missing completion or incomplete receipt");
    const raw = chunks.join("");
    require(raw.endsWith("\n") && !raw.endsWith("\n\n"), "missing exact final newline");
    require(utf8Length(raw) === done.bytes && codec.sha256(raw) === hash, "receipt integrity mismatch");
    const receipt = codec.parseJSON(raw);
    require(object(receipt) && receipt.schema_version === 1 &&
      receipt.kind === "math_fleet_coordination_plan" &&
      receipt.repository === "tharunekam/open-math-agents" &&
      receipt.control_branch === "research/math-fleet-control", "wrong receipt identity");
    require(receipt.remote_write_performed === false && receipt.snapshot_still_current_at_completion === true &&
      object(receipt.original_exit_codes) && receipt.original_exit_codes.plan === 0 &&
      receipt.original_exit_codes["verify-proposal"] === 0, "plan was not successfully verified");
    for (const name of ["request", "coordinator", "control"]) {
      const part = receipt[name];
      require(object(part) && typeof part.text === "string" && digest(part.sha256) && git(part.blob_sha) &&
        typeof part.path === "string" && git(part[name === "control" ? "head_sha" : "commit"]),
        "invalid " + name + " provenance");
      require(codec.sha256(part.text) === part.sha256 && codec.gitBlobSHA(part.text) === part.blob_sha,
        name + " content integrity mismatch");
    }
    require(Object.entries(PIN).every(([field, value]) => receipt.coordinator[field] === value) &&
      receipt.request.path === "research/math-fleet/hosted-coordinator/request.json" &&
      receipt.control.path === "research/math-fleet/CONTROL.json", "wrong source or path pin");
    require(object(receipt.action) && object(receipt.proposal) &&
      keys(receipt.verification, ["valid_for_snapshot", "remote_write_performed", "requires_remote_cas_and_readback"]) &&
      receipt.verification.valid_for_snapshot === true && receipt.verification.remote_write_performed === false &&
      receipt.verification.requires_remote_cas_and_readback === true, "invalid original verification");
    const request = codec.parseJSON(receipt.request.text), current = codec.parseJSON(receipt.control.text);
    const proposal = receipt.proposal, equal = (left, right) => codec.content(left) === codec.content(right);
    require(object(request) && request.schema_version === 1 && object(request.action) &&
      !OWN(request.action, "now") && object(current), "invalid request or CONTROL object");
    require(receipt.action.now === receipt.generated_at &&
      equal({ ...request.action, now: receipt.generated_at }, receipt.action) &&
      equal(receipt.action, proposal.action), "request, timestamp and proposal actions differ");
    require(proposal.schema_version === 1 && proposal.remote_write_performed === false &&
      object(proposal.proposed_state) && typeof proposal.proposed_content === "string",
      "invalid proposal schema or mutation flag");
    require(equal(proposal.requires, { control_blob_sha: receipt.control.blob_sha,
      branch_head_sha: receipt.control.head_sha, state_revision: current.revision,
      state_sha256: codec.digest(current) }), "proposal snapshot differs from CONTROL");
    require(proposal.proposed_content === codec.content(proposal.proposed_state) &&
      equal(proposal.confirmation, { control_blob_sha: codec.gitBlobSHA(proposal.proposed_content),
        state_sha256: codec.sha256(proposal.proposed_content), state_revision: proposal.proposed_state.revision }),
      "proposal state, content and confirmation differ");
    if (OWN(options, "expected")) {
      require(object(options.expected), "invalid expected provenance");
      for (const [name, fields] of Object.entries(options.expected)) {
        require(["request", "coordinator", "control"].includes(name) && object(fields),
          "unsupported expected provenance");
        for (const [field, value] of Object.entries(fields))
          require(typeof value === "string" && receipt[name][field] === value, "expected provenance mismatch");
      }
    }
    let freshnessVerified = false;
    if (OWN(options, "now")) {
      const limit = OWN(options, "maxAgeSeconds") ? options.maxAgeSeconds : 60;
      require(Number.isInteger(limit) && limit >= 0 && limit <= 60, "freshness limit exceeds 60 seconds");
      const now = codec.timepoint(options.now), generated = codec.timepoint(receipt.generated_at);
      const completed = codec.timepoint(receipt.completed_at), actionTime = codec.timepoint(receipt.action.now);
      require(generated <= completed && actionTime <= completed, "inconsistent receipt timestamps");
      for (const time of [generated, completed, actionTime])
        require(time <= now && now - time <= BigInt(limit) * 1000000n, "receipt stale or future dated");
      freshnessVerified = true;
    }
    return { receipt, raw, sha256: hash, freshness_verified: freshnessVerified,
      remote_write_performed: false, requires_remote_cas_and_readback: true };
  }
  root.MathFleetReceiptReader = Object.freeze({ decode });
})(globalThis);
