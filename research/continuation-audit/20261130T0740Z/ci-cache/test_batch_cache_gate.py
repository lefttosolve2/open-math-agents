"""Check generated workflow parity and cache admission using the actual workflow DAG.

Run with an optional repository directory argument. PyYAML is used only by this
local audit; the proposed repository change has no new runtime dependency.
"""
import ast
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path

import yaml

ROOT = Path(sys.argv.pop(1)) if len(sys.argv) > 1 else Path(__file__).parent / "candidate"
ROOT = ROOT.resolve()
ORIGINAL = Path(__file__).parent / "original"


def read_workflow(root, name):
    return yaml.load((root / ".github/workflows" / name).read_text(), Loader=yaml.BaseLoader)


def dependencies(job):
    value = job.get("needs", [])
    return value if isinstance(value, list) else [value]


def expression_value(expression, context):
    """Interpret only the expression forms appearing in these job conditions."""
    expression = expression.removeprefix("${{").removesuffix("}}").strip()
    expression = expression.replace("&&", " and ").replace("||", " or ")
    expression = re.sub(r"!(?!=)", " not ", expression).strip()

    def visit(node):
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Name):
            return context[node.id]
        if isinstance(node, ast.Attribute):
            return visit(node.value).get(node.attr, "")
        if isinstance(node, ast.BoolOp):
            values = [bool(visit(value)) for value in node.values]
            return all(values) if isinstance(node.op, ast.And) else any(values)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            return not visit(node.operand)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            left, right = visit(node.left), visit(node.comparators[0])
            if isinstance(node.ops[0], ast.Eq):
                return left == right
            if isinstance(node.ops[0], ast.NotEq):
                return left != right
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.args and not node.keywords:
            if node.func.id in {"always", "cancelled", "success", "failure"}:
                return context[node.func.id]
        raise AssertionError(f"unsupported workflow expression: {ast.dump(node)}")

    return visit(ast.parse(expression, mode="eval").body)


class BatchCacheGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.batch = read_workflow(ROOT, "batch-check.yml")
        cls.warm = read_workflow(ROOT, "warm-lean-cache.yml")

    def eligible(self, job_name, results, *, early=False, started="", cancelled=False):
        job = self.batch["jobs"][job_name]
        needs = dependencies(job)
        if any(results.get(name) not in {"success", "failure", "skipped", "cancelled"} for name in needs):
            return False
        success = all(results[name] == "success" for name in needs)
        condition = job.get("if", "success()")
        if not re.search(r"\b(?:always|cancelled|success|failure)\(", condition) and not success:
            return False
        context = {
            "github": {"event_name": "workflow_dispatch"},
            "inputs": {"early_shard": early},
            "needs": {name: {"result": value, "outputs": {"started": started if name == "early" else ""}}
                      for name, value in results.items()},
            "always": True, "cancelled": cancelled, "success": success,
            "failure": any(results.get(name) == "failure" for name in needs),
        }
        return bool(expression_value(condition, context))

    def test_generated_workflow_matches_source(self):
        actual = subprocess.check_output([sys.executable, "-I", "tools/batch_check_yml.py"], cwd=ROOT)
        self.assertEqual(actual, (ROOT / ".github/workflows/batch-check.yml").read_bytes())

    def test_one_existing_cache_builder_is_called(self):
        jobs = self.batch["jobs"]
        self.assertEqual(jobs["warm"]["uses"], "./.github/workflows/warm-lean-cache.yml")
        self.assertIn("workflow_call", self.warm["on"])
        self.assertEqual([name for name, job in jobs.items() if "uses" in job], ["warm"])

    def test_every_shard_path_waits_for_warm(self):
        for name in ["check", "early", "fallback"]:
            with self.subTest(job=name):
                self.assertIn("warm", dependencies(self.batch["jobs"][name]))

    def test_no_shard_runs_during_cold_cache_build(self):
        for phase in ["queued", "in_progress"]:
            for name in ["check", "early", "fallback"]:
                with self.subTest(phase=phase, job=name):
                    self.assertFalse(self.eligible(name, {"warm": phase, "census": "success", "early": "skipped"}, early=True))

    def test_warm_failure_cannot_be_bypassed_by_fallback_always(self):
        for result in ["failure", "cancelled", "skipped"]:
            for name in ["check", "early", "fallback"]:
                with self.subTest(result=result, job=name):
                    self.assertFalse(self.eligible(name, {"warm": result, "census": "success", "early": "skipped"}, early=True))

    def test_successful_warm_runs_regular_and_fallback_shards(self):
        results = {"warm": "success", "census": "success", "early": "skipped"}
        self.assertTrue(self.eligible("check", results))
        self.assertFalse(self.eligible("early", results))
        self.assertTrue(self.eligible("fallback", results))

    def test_early_worker_can_overlap_census_after_warm(self):
        results = {"warm": "success", "census": "in_progress", "early": "in_progress"}
        self.assertTrue(self.eligible("early", results, early=True))
        self.assertFalse(self.eligible("check", results, early=True))
        self.assertFalse(self.eligible("fallback", results, early=True))

    def test_early_worker_and_fallback_do_not_duplicate_shard_zero(self):
        results = {"warm": "success", "census": "success", "early": "success"}
        self.assertFalse(self.eligible("fallback", results, early=True, started="yes"))
        self.assertTrue(self.eligible("fallback", {**results, "early": "failure"}, early=True))

    def test_census_failure_or_cancellation_still_blocks_fallback(self):
        results = {"warm": "success", "census": "failure", "early": "skipped"}
        self.assertFalse(self.eligible("check", results))
        self.assertFalse(self.eligible("fallback", results))
        self.assertFalse(self.eligible("fallback", {**results, "census": "success"}, cancelled=True))

    def test_cache_key_paths_and_strict_restore_match_builder(self):
        restore = next(step for step in self.batch["jobs"]["check"]["steps"] if step.get("id") == "cache")
        warm_steps = self.warm["jobs"]["warm"]["steps"]
        for step in warm_steps:
            if step.get("uses", "").startswith("actions/cache/"):
                self.assertEqual(step["with"]["key"], restore["with"]["key"])
                self.assertEqual(step["with"]["path"], restore["with"]["path"])
        self.assertEqual(restore["with"]["fail-on-cache-miss"], "true")

    def test_permissions_and_concurrency_remain_read_only_and_separate(self):
        self.assertEqual(self.batch["permissions"], {"contents": "read", "actions": "read"})
        self.assertEqual(self.warm["permissions"], {"contents": "read"})
        self.assertNotEqual(self.batch["concurrency"]["group"], self.warm["concurrency"]["group"])
        self.assertEqual(self.batch["concurrency"]["cancel-in-progress"], "false")
        self.assertEqual(self.warm["concurrency"]["cancel-in-progress"], "false")

    def test_build_and_proof_steps_are_unchanged(self):
        old_batch = read_workflow(ORIGINAL, "batch-check.yml")
        old_warm = read_workflow(ORIGINAL, "warm-lean-cache.yml")
        old_steps = old_warm["jobs"]["warm"]["steps"]
        self.assertEqual(self.warm["jobs"]["warm"]["steps"][:len(old_steps)], old_steps)
        self.assertEqual({key: value for key, value in self.warm["jobs"]["warm"].items() if key != "steps"},
                         {key: value for key, value in old_warm["jobs"]["warm"].items() if key != "steps"})
        self.assertEqual(self.warm["env"], old_warm["env"])
        for name in ["check", "early", "fallback"]:
            self.assertEqual(self.batch["jobs"][name]["steps"], old_batch["jobs"][name]["steps"])
            self.assertEqual(self.batch["jobs"][name]["env"], old_batch["jobs"][name]["env"])

    def test_final_readiness_lookup_is_strict_and_after_save(self):
        steps = self.warm["jobs"]["warm"]["steps"]
        save_index = next(i for i, step in enumerate(steps) if step.get("uses", "").startswith("actions/cache/save@"))
        ready_index = next(i for i, step in enumerate(steps) if step.get("id") == "ready")
        ready = steps[ready_index]
        self.assertGreater(ready_index, save_index)
        self.assertEqual(ready["uses"], "actions/cache/restore@v4")
        self.assertEqual(ready["with"]["lookup-only"], "true")
        self.assertEqual(ready["with"]["fail-on-cache-miss"], "true")
        self.assertNotIn("restore-keys", ready["with"])
        self.assertNotIn("continue-on-error", ready)
        self.assertNotIn("if", ready)

    def test_failed_save_or_missing_lookup_blocks_every_shard(self):
        gate = self.warm["jobs"]["warm"]["steps"][-1]
        self.assertEqual(gate["env"]["CACHE_HIT"], "${{ steps.ready.outputs.cache-hit }}")
        self.assertNotIn("continue-on-error", gate)
        self.assertNotIn("if", gate)
        for hit in ["true", "false", ""]:
            with self.subTest(cache_hit=hit):
                run = subprocess.run(["bash", "-e", "-c", gate["run"]],
                                     env={**os.environ, "CACHE_HIT": hit}, capture_output=True, text=True)
                self.assertEqual(run.returncode == 0, hit == "true")
                results = {"warm": "success" if run.returncode == 0 else "failure",
                           "census": "success", "early": "skipped"}
                self.assertEqual(self.eligible("check", results), hit == "true")
                self.assertEqual(self.eligible("fallback", results), hit == "true")
                self.assertEqual(self.eligible("early", results, early=True), hit == "true")


if __name__ == "__main__":
    unittest.main(verbosity=2)
