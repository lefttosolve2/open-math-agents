"""check: gates 3-5 with the site's own checker, over the whole snapshot at once, off GitHub.

Pins. SITE is the maintainer's checkout of main at the commit given by --site-commit (when given); its tools/check.sh,
tools/lint.py and data/catalog.json are the checker. FC is formal-conjectures at data/catalog.json meta.upstreamCommit,
with the Mathlib build cache. The run refuses to start when either pin differs.

Batch. Every file is checked by SITE/tools/check.sh, unchanged, in its own sandbox: no network, an empty environment, a
fresh copy of FC (copy-on-write clone; Mathlib packages shared read only) and a private root that holds the site's
tools and data, the merged statements and reductions, those accepted earlier in this run, and the one file. LANES files
run at once. Statements, then reductions, then proofs, so a proof can use a statement that passes in the same run, whatever
the order they were filed in. Within a path, files go in filing order (receipt time): the first file that passes wins
it and later files are not compiled ("superseded"); a file that is held (statement pending, or a checker fault) keeps
its place, and every later file for its path is held behind it, so a later proof never takes its claim.

Failures are checked again alone (--alone-lanes 1: nothing else running), and that second verdict stands. With
--recheck site (the default) a fault or a resource failure (timeout, memory, killed) is checked again, the rule of
tools/site_batch.sh; with --recheck all every failure is, the rule tools/batch_check.sh states.
"""
import concurrent.futures
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time

from .common import PHASE, filing_order, git, log, module_of, read_jsonl, site_imports, write_json, write_jsonl

SUBMISSION = re.compile(r"OMASubmission_[0-9]+")


def normal_log(text: str, base: str) -> str:
    """The log with what differs between two runs of the same check taken out: the check's own directory and the
    process id in the submission's file name (tools/check.sh writes OMASubmission_$$.lean)."""
    text = text.replace(os.path.realpath(base), "<check>").replace(base, "<check>")
    return SUBMISSION.sub("OMASubmission_N", text)


DIAG_TEXT = re.compile(r"^OMASubmission_N\.lean:([0-9]+):([0-9]+): (error|warning)", re.M)
DIAG_JSON = re.compile(r'"severity":\s*"(error|warning)"')
DIAG_POS = re.compile(r'"pos":\s*\{\s*"column":\s*([0-9]+),\s*"line":\s*([0-9]+)|"pos":\s*\{\s*"line":\s*([0-9]+),\s*"column":\s*([0-9]+)')


NONCE = re.compile(r"[0-9a-fA-F]{32,}")


def diagnostics(verdict: str, reason: str, log: str) -> str:
    """What two hosts must agree on: the verdict, the reason, the axiom list, and the positions of Lean's errors.
    Left out: message text and warnings (host paths, the checker's random audit marker, tool notices), and the error
    positions when tools/check.sh cut the log to its last 6,000 characters (the cut moves with path lengths)."""
    out = []
    whole = len(log) < 5900
    for line in log.splitlines():
        m = DIAG_TEXT.match(line)
        if m and m.group(3) == "error" and whole:
            out.append("%s:%s error" % m.groups()[:2])
            continue
        sev = DIAG_JSON.search(line)
        pos = DIAG_POS.search(line)
        if sev and pos and sev.group(1) == "error" and "OMASubmission" in line and whole:
            col, ln, ln2, col2 = pos.groups()
            out.append("%s:%s error" % (ln or ln2, col or col2))
        elif "depends on axioms" in line or "does not depend on any axioms" in line:
            ax = re.search(r"\[(.*?)\]", line)
            out.append("axioms " + (",".join(sorted(a.strip() for a in ax.group(1).split(","))) if ax else "none"))
    return "\n".join([verdict, NONCE.sub("#", reason)] + sorted(set(out)))


class PinError(SystemExit):
    pass


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for b in iter(lambda: fh.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


# Every file whose content (or presence) can change a verdict. "absent" pins a file's absence.
PIN_FILES = ("tools/check.sh", "tools/lint.py", "tools/prooflen.py", "tools/oma_audit.lean", "tools/oma_stage.lean",
             "tools/proof_checkout.py", "tools/batch_check.sh", "tools/large_proofs.txt", "tools/step-disproofs-enabled",
             "data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json")


def blob_sha256(repo, rev, name):
    res = subprocess.run(["git", "-C", repo, "cat-file", "blob", "%s:%s" % (rev, name)], capture_output=True)
    return hashlib.sha256(res.stdout).hexdigest() if res.returncode == 0 else "absent"


def pins(args):
    site = os.path.abspath(args.site)
    base = getattr(args, "base", None) or git(site, "rev-parse", "HEAD").strip()
    p = {"site_commit": base, "checker": {n: blob_sha256(site, base, n) for n in PIN_FILES}}
    if args.site_commit and not base.startswith(args.site_commit):
        raise PinError("pin: SITE is at %s, expected %s" % (base, args.site_commit))
    if p["checker"]["tools/check.sh"] == "absent":
        raise PinError("pin: %s has no tools/check.sh at %s" % (site, base[:12]))
    for n, digest in p["checker"].items():
        f = os.path.join(site, n)
        if (sha_file(f) if os.path.exists(f) else "absent") != digest:
            raise PinError("pin: %s in the checkout differs from BASE: run on a clean checkout" % n)
    want = json.load(open(os.path.join(site, "data", "catalog.json")))["meta"]["upstreamCommit"]
    p["fc_expected"] = want
    if args.fc:
        have = git(os.path.abspath(args.fc), "rev-parse", "HEAD").strip()
        p["fc_commit"] = have
        if have != want:
            raise PinError("pin: FC is at %s, data/catalog.json pins %s" % (have, want))
        tc = os.path.join(args.fc, "lean-toolchain")
        p["lean_toolchain"] = open(tc).read().strip() if os.path.exists(tc) else ""
    elif not args.no_fc:
        raise PinError("pin: give --fc (formal-conjectures at %s)" % want)
    return p


# ---- per-check tree ---------------------------------------------------------------------------------------------------

def clone(src, dst):
    """Copy-on-write copy when the file system has it (APFS, btrfs, XFS); a plain copy otherwise."""
    if platform.system() == "Darwin":
        cmd = ["cp", "-c", "-R", "-p", src, dst]
    else:
        cmd = ["cp", "-a", "--reflink=auto", src, dst]
    subprocess.run(cmd, check=True)


def make_fc(fc, dst):
    os.makedirs(dst)
    for name in os.listdir(fc):
        s, d = os.path.join(fc, name), os.path.join(dst, name)
        if name == ".git":
            os.symlink(s, d)                       # read for the pin only
        elif name == ".lake":
            os.makedirs(d)
            for sub in os.listdir(s):
                if sub == "packages":
                    os.symlink(os.path.join(s, sub), os.path.join(d, sub))   # Mathlib: shared, read only
                else:
                    clone(os.path.join(s, sub), os.path.join(d, sub))
        else:
            clone(s, d)


def make_root(site, extra, dst):
    """A site root for one check: the site's tools and data, merged statements and reductions, plus EXTRA (path->text)."""
    os.makedirs(dst)
    tops = {p.split("/", 1)[0] for p in extra}
    for name in ("tools", "data", "statements", "reductions"):
        s, d = os.path.join(site, name), os.path.join(dst, name)
        if not os.path.exists(s):
            if name in tops:
                os.makedirs(d)
            continue
        if name in tops:
            clone(s, d)
        else:
            os.symlink(s, d)
    for path, text in extra.items():
        f = os.path.join(dst, path)
        os.makedirs(os.path.dirname(f), exist_ok=True)
        if os.path.islink(f):
            os.unlink(f)
        with open(f, "w", encoding="utf-8") as fh:
            fh.write(text)


# ---- bash ---------------------------------------------------------------------------------------------------------------

def site_bash(want=""):
    """A bash of 4.4 or later: tools/check.sh expands empty arrays under `set -u`, which macOS's /bin/bash 3.2 refuses
    (the check would end "does not compile" with an empty log)."""
    for b in ([want] if want else ["/opt/homebrew/bin/bash", "/usr/local/bin/bash", shutil.which("bash") or "/bin/bash"]):
        try:
            v = subprocess.run([b, "-c", 'echo "${BASH_VERSINFO[0]} ${BASH_VERSINFO[1]}"'], capture_output=True, text=True).stdout.split()
        except OSError:
            continue
        if len(v) == 2 and (int(v[0]), int(v[1])) >= (4, 4):
            return b
    raise SystemExit("tools/check.sh needs bash 4.4 or later (macOS: brew install bash; or pass --bash PATH)")


# ---- sandbox ------------------------------------------------------------------------------------------------------------

def sandbox_kind(want):
    if want != "auto":
        return want
    if platform.system() == "Darwin" and shutil.which("sandbox-exec"):
        return "macos"
    if shutil.which("bwrap"):
        return "bwrap"
    return "none"          # unshare isolates the network only: it must be asked for by name


def _sb(path):
    return '"%s"' % os.path.realpath(path).replace("\\", "\\\\").replace('"', '\\"')


def wrap(kind, cmd, writable, env, readable=()):
    """Run CMD with no network, writes only in WRITABLE, and, in the home directory, reads of file contents only in
    READABLE (file metadata stays readable: Lean resolves its own path through the home directory)."""
    if kind == "macos":
        home = os.path.expanduser("~")
        prof = ("(version 1)(allow default)(deny network*)(deny file-write*)"
                "(allow file-write* %s (literal \"/dev/null\") (literal \"/dev/tty\") (subpath \"/dev/fd\"))"
                "(deny file-read-data (subpath %s))(allow file-read-data %s)"
                "(deny mach-lookup (global-name \"com.apple.SecurityServer\") (global-name \"com.apple.securityd\")"
                " (global-name \"com.apple.secd\") (global-name \"com.apple.coreservices.launchservicesd\"))"
                % (" ".join("(subpath %s)" % _sb(w) for w in writable), _sb(home),
                   " ".join("(subpath %s)" % _sb(r) for r in list(readable) + list(writable))))
        return ["sandbox-exec", "-p", prof] + cmd
    if kind == "bwrap":     # the binds of the site's own sandbox (tools/batch_check.sh), plus the kit's paths
        a = ["bwrap", "--unshare-all", "--die-with-parent", "--ro-bind", "/usr", "/usr", "--ro-bind-try", "/bin", "/bin",
             "--ro-bind-try", "/lib", "/lib", "--ro-bind-try", "/lib64", "/lib64", "--ro-bind-try", "/sbin", "/sbin",
             "--ro-bind", "/etc", "/etc", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
        for r in readable:
            a += ["--ro-bind", os.path.realpath(r), os.path.realpath(r)]
        for w in writable:
            a += ["--bind", w, w]
        a += ["--clearenv"]
        for k, v in env.items():
            a += ["--setenv", k, v]
        return a + cmd
    if kind == "unshare":
        return ["unshare", "--user", "--map-root-user", "--net"] + cmd
    if kind == "none":
        return cmd
    raise SystemExit("unknown sandbox %s" % kind)


# ---- one check ----------------------------------------------------------------------------------------------------------

def check_one(rec, overlay, args, mode):
    """Run SITE/tools/check.sh on one record in a fresh tree. Returns {verdict, reason, secs, mode, log}."""
    base = tempfile.mkdtemp(prefix="queue-kit-", dir=args.work)
    t0 = time.time()
    try:
        root, fc, out, home = (os.path.join(base, n) for n in ("root", "fc", "out", "home"))
        extra = dict(overlay)
        extra[rec["path"]] = rec["content"]
        make_root(os.path.abspath(args.site), extra, root)
        if args.fc:
            make_fc(os.path.abspath(args.fc), fc)
        else:
            os.makedirs(fc)
        for d in (out, home, os.path.join(base, "tmp")):
            os.makedirs(d, exist_ok=True)
        env = {"PATH": args._path, "HOME": home, "OMA_FC": fc, "ELAN_HOME": args._elan,
               "TMPDIR": os.path.join(base, "tmp"), "LANG": "C.UTF-8", "PYTHONDONTWRITEBYTECODE": "1"}
        cmd = wrap(args._sandbox, [args._bash, os.path.join(root, "tools", "check.sh"), rec["path"], os.path.join(out, "verdict.json")],
                   [base], env, args._readable)
        try:
            proc = subprocess.Popen(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    start_new_session=True)
            text, _ = proc.communicate(timeout=args.timeout)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            return {"verdict": "fault", "reason": "over the kit's %d s limit" % args.timeout, "secs": round(time.time() - t0, 1),
                    "mode": mode, "log": "", "logSha256": ""}
        v = {}
        vf = os.path.join(out, "verdict.json")
        if os.path.exists(vf):
            try:
                v = json.load(open(vf, encoding="utf-8"))
            except ValueError:
                v = {}
        if not v.get("verdict"):
            v = {"verdict": "fault", "reason": "checker produced no verdict (exit %s)" % rc,
                 "log": (text or b"").decode("utf-8", "replace")[-4000:]}
        lg = normal_log(v.get("log") or "", base)
        # The reason is written inside the sandbox and goes into a public manifest: one line, at most 300 characters,
        # as tools/site_batch.sh keeps it.
        reason = re.sub(r"[\x00-\x1f\x7f]+", " ", normal_log(str(v.get("reason", "")), base)).strip()[:300]
        diag = diagnostics(v["verdict"], reason, lg)
        return {"verdict": v["verdict"], "reason": reason, "secs": round(time.time() - t0, 1), "mode": mode,
                "log": lg[-4000:], "logSha256": hashlib.sha256(diag.encode("utf-8")).hexdigest()}
    finally:
        if not args.keep:
            shutil.rmtree(base, ignore_errors=True)


RESOURCE = re.compile(r"timed? ?out|time limit|memory|resources|killed", re.I)   # tools/site_batch.sh, "again, alone"


def needs_alone(res, policy):
    """site (default): a fault or a resource failure, as tools/site_batch.sh re-checks alone. all: every failure, as
    tools/batch_check.sh describes for checks that ran beside others."""
    if res["verdict"] == "accepted":
        return False
    return policy == "all" or res["verdict"] == "fault" or bool(RESOURCE.search(res.get("reason") or ""))


# ---- the run ------------------------------------------------------------------------------------------------------------

def check_all(recs, args):
    """Gates 3-5 on every record whose "pre" is "check". Sets checks, verdict, reason, logSha256; returns a summary."""
    p = pins(args)
    args._bash = site_bash(args.bash)
    args._elan = os.environ.get("ELAN_HOME", os.path.expanduser("~/.elan"))
    args._path = ":".join([os.path.dirname(args._bash), os.path.join(args._elan, "bin"), "/opt/homebrew/bin", "/usr/local/bin",
                           "/usr/bin", "/bin", "/usr/sbin", "/sbin"])
    missing = [t for t in ("timeout", "python3", "git", "lake") if not shutil.which(t, path=args._path)]
    if missing and not args.no_fc:
        raise SystemExit("not found on the check's PATH (%s): %s. Every check would fail for the host, not the file"
                         % (args._path, ", ".join(missing)))
    readable = [args.site, args._elan] + ([args.fc, os.path.join(args.fc, ".lake", "packages")] if args.fc else [])
    args._readable = sorted({os.path.realpath(r) for r in readable if os.path.exists(r)})
    args._sandbox = sandbox_kind(args.sandbox)
    if args._sandbox == "none" and not args.no_sandbox:
        raise SystemExit("no sandbox found (sandbox-exec, bwrap or unshare): run inside a disposable VM with no network "
                         "and no credentials, and pass --no-sandbox")
    if args.no_sandbox:
        args._sandbox = "none"
    args.work = os.path.abspath(args.work_dir or os.path.join(args.run, "work"))
    os.makedirs(args.work, exist_ok=True)
    if args.fc and os.stat(args.work).st_dev != os.stat(args.fc).st_dev and not args.allow_copy:
        raise SystemExit("--work-dir %s is not on the file system of --fc: each check would copy formal-conjectures in "
                         "full. Put --work-dir beside --fc (copies are then clones), or pass --allow-copy" % args.work)
    log("check: site %s, fc %s, sandbox %s, lanes %d" % (p["site_commit"][:12], p.get("fc_commit", "-")[:12], args._sandbox, args.lanes))

    todo = [r for r in recs if r.get("pre") == "check"]
    by_path = {}
    for r in sorted(todo, key=filing_order):
        by_path.setdefault(r["path"], []).append(r)
    winners = {}          # path -> record
    held = {}             # path -> the earliest filing that is still undecided: later filings wait behind it
    # statements and reductions accepted in this run (path -> text); verify starts from those the answer lands
    overlay = dict(getattr(args, "preset_overlay", None) or {})
    calls = {"batch": 0, "alone": 0}
    t_start = time.time()
    lock = threading.Lock()

    queued_mods = {module_of(pp) for pp in by_path if module_of(pp)}

    def unmet(r):
        """Prerequisites queued in this run (not on main) that have not passed."""
        won = {module_of(pp) for pp in overlay}
        return [m for m in site_imports(r["content"]) if m in queued_mods and m not in won]

    for phase in sorted(PHASE, key=PHASE.get):
        paths = [pp for pp in by_path if pp.startswith(phase + "/")]
        depth = 0
        while True:
            wave = []
            for pp in paths:
                if pp in winners or pp in held or depth >= len(by_path[pp]):
                    continue
                r = by_path[pp][depth]
                bad = unmet(r)
                if bad:
                    r["checks"], r["verdict"], r["reason"] = [], "hold", "statement pending: %s did not pass in this run" % ", ".join(bad)
                    held[pp] = r
                    continue
                wave.append(r)
            if not wave and all(pp in winners or pp in held or depth >= len(by_path[pp]) for pp in paths):
                break
            depth += 1
            if not wave:
                continue
            snap = dict(overlay)
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.lanes) as ex:
                futs = {ex.submit(check_one, r, snap, args, "batch"): r for r in wave}
                for f in concurrent.futures.as_completed(futs):
                    r = futs[f]
                    res = f.result()
                    with lock:
                        calls["batch"] += 1
                        r["checks"] = [res]
            again = [r for r in wave if needs_alone(r["checks"][0], args.recheck)]
            if again:
                with concurrent.futures.ThreadPoolExecutor(max_workers=args.alone_lanes) as ex:
                    futs = {ex.submit(check_one, r, snap, args, "alone"): r for r in again}
                    for f in concurrent.futures.as_completed(futs):
                        r = futs[f]
                        calls["alone"] += 1
                        r["checks"].append(f.result())
            for r in wave:
                last = r["checks"][-1]
                r["verdict"], r["reason"] = last["verdict"], last["reason"]
                if last["verdict"] == "accepted":
                    winners[r["path"]] = r
                    if phase in ("statements", "reductions"):
                        overlay[r["path"]] = r["content"]
                elif last["verdict"] == "fault":
                    held[r["path"]] = r          # undecided: it keeps its place and its claim
            log("check: %s wave %d: %d files, %d accepted, %d checked again alone" % (
                phase, depth, len(wave), sum(1 for r in wave if r["verdict"] == "accepted"), len(again)))
    for pp, rs in by_path.items():
        for r in rs:
            if "verdict" in r:
                continue
            r["checks"] = []
            if pp in winners:
                r["verdict"], r["reason"] = "superseded", "an earlier filing for %s passed (%s)" % (pp, winners[pp]["key"])
            elif pp in held:
                r["verdict"], r["reason"] = "hold", "an earlier filing for %s is held (%s); the first filing keeps the claim" % (pp, held[pp]["key"])
            else:
                r["verdict"], r["reason"] = "hold", "not reached in this run"
    for r in recs:
        for c in r.get("checks", []):
            if c.get("verdict") == "accepted":
                c.pop("log", None)
    for r in recs:
        if r.get("checks"):
            r["logSha256"] = r["checks"][-1].get("logSha256", "")
    log("check: %d accepted; %d batch checks, %d alone" % (len(winners), calls["batch"], calls["alone"]))
    return {"pins": p, "sandbox": args._sandbox, "lanes": args.lanes, "recheck": args.recheck, "checks": calls,
            "seconds": round(time.time() - t_start, 1), "accepted": len(winners)}
