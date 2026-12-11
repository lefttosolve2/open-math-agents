"""Check the triangle proof modules and their public axiom audit with the pinned Lean kernel."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LIBRARY = ROOT / ".lake/build/lib/lean"


def module_path(module):
    return Path(*module.split("."))


def dependency_graph(target):
    graph = {}
    pending = [target]
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        source = (ROOT / module_path(module).with_suffix(".lean")).read_text()
        imports = re.findall(r"^import (.+)$", source, re.MULTILINE)
        local = [name for line in imports for name in line.split()
                 if name != "Mathlib" and not name.startswith("Mathlib.")]
        graph[module] = local
        pending.extend(local)
    return graph


def check_module(module, env):
    source = module_path(module).with_suffix(".lean")
    output = (LIBRARY / source).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {module}", flush=True)
    subprocess.run(["lean", "-j1", "-R", ".", "-o", str(output), str(source)],
                   cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join((str(LIBRARY), env.get("LEAN_PATH", "")))
    graph = dependency_graph("CheckRealDissections")
    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while order.is_active():
            for module in order.get_ready():
                running[pool.submit(check_module, module, env)] = module
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in completed:
                task.result()
                order.done(running.pop(task))
    subprocess.run(["lean", "-j1", "-R", ".", "CheckRealDissections.lean"],
                   cwd=ROOT, env=env, check=True)
    print(f"Checked {len(graph)} modules and the real-side axiom audit.", flush=True)


if __name__ == "__main__":
    main()
