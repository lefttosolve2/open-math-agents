"""The merger's extra-slot controls must agree with each other.

`.github/merger-workers` asks for a worker target (`use N UNTIL`). `budget()` in tools/merger_loop.sh lets the cap
rise above the default SLOTS only while `.github/merger-budget-windows` holds an unexpired window
(`use|warm|idle UNTIL`). If the window ends before the workers target, the merger silently falls back to the
default SLOTS for the rest of the target's period (29-30 Nov: target 54, cap stuck at 16 for about a day).
This test compares the two files with each other, not with the clock, so it is deterministic.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GH = os.path.join(ROOT, ".github")


def default_slots():
    src = open(os.path.join(ROOT, "tools", "merger_loop.sh")).read()
    m = re.search(r"SLOTS=\$\{SLOTS:-(\d+)\}", src)
    assert m, "default SLOTS not found in tools/merger_loop.sh"
    return int(m.group(1))


def read_fields(name):
    path = os.path.join(GH, name)
    if not os.path.exists(path):
        return None
    return open(path).read().split()


def check(workers, windows, slots):
    """Return a list of problems (empty when the controls agree)."""
    problems = []
    if not workers:
        return problems
    if len(workers) != 3 or workers[0] != "use" or not workers[1].isdigit() or not re.fullmatch(r"[1-9][0-9]{9}", workers[2]):
        return problems  # not an extra-slot request in the form budget() reads; nothing to compare
    target, target_until = int(workers[1]), int(workers[2])
    if target <= slots:
        return problems
    if windows is None:
        problems.append("merger-workers asks for %d slots but .github/merger-budget-windows is missing" % target)
        return problems
    if len(windows) != 2 or windows[0] not in ("use", "warm", "idle") or not re.fullmatch(r"[1-9][0-9]{9}", windows[1]):
        problems.append("merger-budget-windows is not `use|warm|idle UNTIL`: %r" % " ".join(windows))
        return problems
    if int(windows[1]) < target_until:
        problems.append("merger-budget-windows ends at %s, before the merger-workers target (%d slots) ends at %s; "
                        "the cap falls back to %d slots in between" % (windows[1], target, workers[2], slots))
    return problems


def self_test():
    # the 29-30 Nov shape: window expired a day before the target
    assert check(["use", "54", "1796076000"], ["idle", "1795968000"], 16)
    # agreeing controls
    assert not check(["use", "54", "1796076000"], ["idle", "1796076000"], 16)
    assert not check(["use", "54", "1796076000"], ["warm", "1796079600"], 16)
    # no extra slots requested: nothing to require
    assert not check(["use", "16", "1796076000"], None, 16)
    assert not check(None, None, 16)
    # target above default with no window, or a malformed window
    assert check(["use", "40", "1796076000"], None, 16)
    assert check(["use", "40", "1796076000"], ["sometimes", "1796076000"], 16)


if __name__ == "__main__":
    self_test()
    problems = check(read_fields("merger-workers"), read_fields("merger-budget-windows"), default_slots())
    for p in problems:
        print("FAIL:", p)
    if problems:
        sys.exit(1)
    print("merger controls agree")
