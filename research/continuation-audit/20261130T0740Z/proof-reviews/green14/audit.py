"""Independently bind the completed diagnostic to its exact source and target.

This does not rerun Lean or claim the official one-file acceptance gate passed.
"""
import ast
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def digest(name):
    data = (ROOT / name).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def norm(text):
    return " ".join(text.split())


receipt = json.loads((ROOT / "actual-run-receipt.json").read_text())
terminal = next(m for m in receipt["modules"] if m["role"] == "terminal")
assert receipt["run_head"] == "21c01e9027aa6ebdf444248abd64c84fe4f486a4"
assert receipt["run_id"] == "46366940666"
assert receipt["kernel_verified_conditional_terminal"] is True
assert receipt["registered_full_h1_verified"] is False
assert receipt["official_acceptance"] is False
assert terminal["requires_evidence_for_383_closures"] is False
assert digest("Green15Terminal2044.lean") == terminal["source"]
assert digest("guard.lean.txt") == terminal["guard"]
assert digest("run_terminal2044_check.py") == receipt["runner"]
assert digest("run_kernel_batch.py")["sha256"] == receipt["axiom_auditor_sha256"]

source = (ROOT / "Green15Terminal2044.lean").read_text()
guard = (ROOT / "guard.lean.txt").read_text()
registered = (ROOT / "registered-reduction.lean").read_text()
raw_registered = (ROOT / "registered-reduction.lean").read_bytes()
git_blob = hashlib.sha1(b"blob " + str(len(raw_registered)).encode() + b"\0" + raw_registered).hexdigest()
assert git_blob == receipt["reduction_blob"]
assert git_blob == "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6"
augmented = source.encode() + b"\n" + guard.encode()
imported = b"import Green15Terminal2044\n\n" + guard.encode()
for data, key in [(augmented, "augmented_source"), (imported, "import_guard")]:
    assert {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()} == terminal[key]

target = registered.split("def H1 : Prop :=", 1)[1].split("def H2 : Prop :=", 1)[0].strip()
statement = re.search(r"theorem OMA\.solution\s*:\s*(.*?)\s*:=", source, re.S).group(1)
guard_statement = guard.split("#check (_root_.OMA.solution :", 1)[1].split("\n#print axioms", 1)[0].strip()
assert guard_statement.endswith(")")
assert norm(statement) == norm(guard_statement[:-1])
premises = [(74, False), (77, False), (80, False), (83, False), (86, False),
            (89, False), (92, False), (95, False), (98, True), (53, False)]
assert receipt["color_premises"] == [list(x) for x in premises]
stripped = statement
for point, color in premises:
    literal = f"r (Fin.ofNat 217 {point}) = {str(color).lower()} →"
    assert stripped.count(literal) == 1
    stripped = stripped.replace(literal, "", 1)
assert norm(stripped) == norm(target)
assert len(statement) < 2000

# Reuse only the unchanged linter's comment parser and forbidden-pattern data.
# Its catalogue-target resolution cannot apply until the child reduction exists.
lint_ast = ast.parse((ROOT / "lint.py").read_text())
strip_fn = next(n for n in lint_ast.body if isinstance(n, ast.FunctionDef) and n.name == "strip_comments")
ns = {"re": re}
exec(compile(ast.Module(body=[strip_fn], type_ignores=[]), "pinned_strip_comments", "exec"), ns)
code = ns["strip_comments"](source)
banned_node = next(n for n in lint_ast.body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "BANNED" for t in n.targets))
banned = ast.literal_eval(banned_node.value)
assert not [p for p in banned if re.search(p, code)]
assert '"' not in code and "\0" not in code
assert len(source.encode()) < 512 * 1024
imports = re.findall(r"(?m)^import .*", code)
assert imports == ["import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1", "import Mathlib"]
for attr in re.findall(r"@\[([^\]]*)\]", code):
    assert attr.strip() in ["simp", "local simp"]
for name, val, scoped in re.findall(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?", code):
    assert name in ["maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"]
    assert val.isdigit() and scoped
assert len(re.findall(r"\btheorem\s+OMA\.solution\s*:", code)) == 1
assert len(re.findall(r"\bOMA\.(solution|disproof)\b", code)) == 1
assert len(re.findall(r"private def c\d+\s*:\s*Closed", code)) == 780
kernel_computations = len(re.findall(r"decide \+kernel", code))
allowed = {"Classical.choice", "Quot.sound", "propext"}
for stage in terminal["stages"]:
    assert stage["exit_code"] == 0 and stage["verified"] is True
    assert set(stage["axioms"]) == allowed
    assert stage["elapsed_seconds"] < stage["timeout_seconds"]

evidence = (ROOT / "compiler-evidence.txt").read_text()
actual_reports = re.findall(r"(?m)^'OMA\.solution' depends on axioms: \[([^\]]*)\]$", evidence)
assert len(actual_reports) == 4
assert all({n.strip() for n in report.split(",")} == allowed for report in actual_reports)
assert "Maximum resident set size (kbytes): 8612820" in evidence

result = {
    "review": "independent_completed_terminal2044_evidence_audit",
    "result": "pass_with_explicit_scope_limits",
    "run_id": receipt["run_id"],
    "run_head": receipt["run_head"],
    "source": digest("Green15Terminal2044.lean"),
    "guard": digest("guard.lean.txt"),
    "registered_reduction_blob": git_blob,
    "guard_exactly_matches_source_type": True,
    "removing_exactly_ten_literal_premises_recovers_registered_H1": True,
    "ten_literal_premises": [list(x) for x in premises],
    "full_source_characters_in_literal_type": len(statement),
    "bounded_kernel_computation_expressions": kernel_computations,
    "local_closed_state_definitions": 780,
    "general_static_source_rules": "pass_against_pinned_linter_rules",
    "compiler_seconds": terminal["stages"][0]["elapsed_seconds"],
    "compiler_max_rss_kib": 8612820,
    "import_guard_seconds": terminal["stages"][1]["elapsed_seconds"],
    "axioms": sorted(allowed),
    "actual_compiler_report_count_in_job": 4,
    "official_catalog_acceptance": False,
    "unconditional_registered_H1_proved_by_this_terminal": False,
    "live_worker_branch_mutated": False,
    "limits": [
        "The ten color premises select one terminal; other branches still need proof.",
        "The proof currently imports the existing H1 parent, not a newly registered conditional child reduction.",
        "The exact official checker was not executed in this diagnostic. It needs the registered child type and immediate-parent import.",
        "The diagnostic uses -j1 -DElab.async=false -M10000, while tools/check.sh invokes default lake env lean; kernel soundness is established, but official resource behavior is not yet measured.",
        "Source and imported guard are kernel accepted under the pinned diagnostic; archive SHA256 was observed in hosted upload output, not independently downloaded here."
    ],
    "next_action": "Active w04 owner should package and check the ordinary case reductions and all terminal proofs in dependency order using the unchanged official gate."
}
(ROOT / "REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
