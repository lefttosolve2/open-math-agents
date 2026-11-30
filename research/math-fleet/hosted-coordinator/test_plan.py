#!/usr/bin/env python3
"""Offline tests; --coordinator must be the exact original pinned fixture."""
import argparse
import base64
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import types
import unittest

parser = argparse.ArgumentParser(add_help=False)
parser.add_argument("--coordinator", required=True)
args, remaining = parser.parse_known_args()
sys.argv = [sys.argv[0]] + remaining
spec = importlib.util.spec_from_file_location("hosted_plan", Path(__file__).with_name("plan.py"))
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
SOURCE = driver.verified_source(Path(args.coordinator).read_bytes())
original = types.ModuleType("original_coordination")
exec(compile(SOURCE, args.coordinator, "exec"), original.__dict__)
NOW = "2000-01-01T00:00:00Z"
HEAD = "a" * 40


class FakeReader:
    def __init__(self, state, change_head=False):
        self.raw = original.content(state).encode()
        self.calls = []
        self.change_head = change_head

    def get(self, endpoint):
        self.calls.append(endpoint)
        if endpoint == driver.REF_ENDPOINT:
            head = "b" * 40 if self.change_head and len(self.calls) > 1 else HEAD
            return {"ref": "refs/heads/" + driver.CONTROL_BRANCH,
                    "object": {"type": "commit", "sha": head}}
        assert endpoint == "/contents/" + driver.CONTROL_PATH + "?ref=" + HEAD
        return {"type": "file", "path": driver.CONTROL_PATH, "encoding": "base64",
                "sha": driver.git_blob(self.raw), "content": base64.b64encode(self.raw).decode()}


class PlannerTests(unittest.TestCase):
    def initial(self):
        return original.initial_state(NOW, ready=True)

    def execute(self, state, action):
        raw = original.content(state).encode()
        return driver.run_original(SOURCE, raw, action, HEAD, driver.git_blob(raw))[0]

    def acquire(self):
        return self.execute(self.initial(), {"op": "acquire", "worker": "w01",
            "run_id": "synthetic-owner", "now": NOW, "target": None})["proposed_state"]

    def test_source_integrity(self):
        with self.assertRaisesRegex(driver.PlannerError, "integrity"):
            driver.verified_source(SOURCE + b"\n")

    def test_request_integrity(self):
        with self.assertRaisesRegex(driver.PlannerError, "integrity"):
            driver.parse_request(b"{}", "0" * 40)

    def test_caller_now_and_bool_schema_rejected(self):
        for request in ({"schema_version": 1, "action": {"now": "2999-01-01T00:00:00Z"}},
                        {"schema_version": True, "action": {}},
                        {"schema_version": 1, "action": {}, "extra": True}):
            raw = json.dumps(request).encode()
            with self.assertRaises(driver.PlannerError):
                driver.parse_request(raw, driver.git_blob(raw))

    def test_duplicate_request_key_rejected(self):
        raw = b'{"schema_version":1,"action":{},"action":{}}'
        with self.assertRaisesRegex(driver.PlannerError, "duplicate"):
            driver.parse_request(raw, driver.git_blob(raw))

    def test_wrong_endpoint_and_redirect_rejected(self):
        with self.assertRaisesRegex(driver.PlannerError, "scope"):
            driver.GitHubReader("synthetic-token").get("/contents/other?ref=" + HEAD)
        with self.assertRaisesRegex(driver.PlannerError, "redirect"):
            driver.RefuseRedirect().redirect_request(None, None, 302, "", {}, "https://example.invalid")

    def test_control_bound_to_captured_commit(self):
        reader = FakeReader(self.initial())
        head, blob, raw = driver.read_control(reader)
        self.assertEqual((head, blob), (HEAD, driver.git_blob(raw)))
        self.assertEqual(reader.calls, [driver.REF_ENDPOINT,
            "/contents/" + driver.CONTROL_PATH + "?ref=" + HEAD])

    def test_acquire_take_and_verify_original_cli(self):
        state = self.acquire()
        self.assertEqual(state["workers"]["w01"]["generation"], 1)
        target = next("synthetic-" + str(i) for i in range(1000)
                      if original.shard("synthetic-" + str(i)) == "w01")
        proposal = self.execute(state, {"op": "take", "worker": "w01", "run_id": "synthetic-owner",
            "worker_generation": 1, "target": target, "now": "2000-01-01T00:00:01Z"})
        self.assertEqual(proposal["proposed_state"]["targets"][target]["lease"]["worker"], "w01")
        self.assertTrue(proposal["result"]["changed"])

    def test_busy_original_cli(self):
        proposal = self.execute(self.acquire(), {"op": "acquire", "worker": "w01",
            "run_id": "synthetic-other", "now": "2000-01-01T00:00:01Z", "target": None})
        self.assertEqual(proposal["result"]["outcome"], "busy")
        self.assertFalse(proposal["result"]["changed"])

    def test_wrong_shard_and_stale_generation_original_cli(self):
        state = self.acquire()
        other = next("synthetic-" + str(i) for i in range(1000)
                     if original.shard("synthetic-" + str(i)) != "w01")
        for action, message in [
            ({"op": "take", "worker_generation": 1, "target": other}, "another shard"),
            ({"op": "heartbeat", "worker_generation": 0, "target": None}, "stale worker fence")]:
            action.update(worker="w01", run_id="synthetic-owner", now="2000-01-01T00:00:01Z")
            with self.assertRaisesRegex(driver.PlannerError, message):
                self.execute(state, action)

    def test_receipt_and_head_change(self):
        request = b'{"schema_version":1,"action":{"op":"acquire","worker":"w01","run_id":"synthetic","target":null}}\n'
        inputs = (request, "c" * 40, driver.git_blob(request), SOURCE)
        receipt = driver.build_receipt(*inputs, FakeReader(self.initial()))
        self.assertEqual(receipt["original_exit_codes"], {"plan": 0, "verify-proposal": 0})
        self.assertEqual(receipt["action"]["now"], receipt["generated_at"])
        self.assertFalse(receipt["remote_write_performed"])
        with self.assertRaisesRegex(driver.PlannerError, "head changed"):
            driver.build_receipt(*inputs, FakeReader(self.initial(), change_head=True))
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            driver.emit_receipt(receipt)
        lines = output.getvalue().splitlines()
        self.assertTrue(all(len(line) <= 1024 for line in lines))
        chunks = [json.loads(line.removeprefix("MATHFLEET_COORDINATOR_RECEIPT ")) for line in lines[:-1]]
        done = json.loads(lines[-1].removeprefix("MATHFLEET_COORDINATOR_DONE "))
        self.assertEqual([c["index"] for c in chunks], list(range(done["count"])))
        joined = "".join(c["text"] for c in chunks).encode()
        self.assertEqual((driver.sha256(joined), len(joined)), (done["sha256"], done["bytes"]))
        self.assertTrue(all(c["count"] == done["count"] and c["sha256"] == done["sha256"] for c in chunks))
        self.assertEqual(driver.decode_json(joined), receipt)


if __name__ == "__main__":
    unittest.main()
