"""Durable terminal-review outbox. Only the trusted merger may enqueue decisions.

Review workers do no network I/O here. One paced poller publishes immutable
feedback to the site before closing the exact reviewed revision on GitHub.
"""
import json
import html
from email.utils import parsedate_to_datetime
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.request import Request, urlopen

HEAD = re.compile(r'[0-9a-f]{40}')
HANDLE = re.compile(r'[A-Za-z0-9][A-Za-z0-9-]{0,38}')
MARKER = '<!-- oma-terminal-review:'


class RetryLater(RuntimeError):
    def __init__(self, delay):
        super().__init__('GitHub request failed; closure paused')
        self.delay = delay


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(f'.{path.name}.{os.getpid()}.tmp')
    with temporary.open('w', encoding='utf-8') as stream:
        json.dump(value, stream, ensure_ascii=True)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def control(root, now=None):
    try:
        mode, hourly, expiry = (root / 'base/.github/merger-terminal-closures').read_text().split()
        if mode in ('shadow', 'use') and 1 <= int(hourly) <= 300 and int(expiry) > (now or time.time()):
            return mode, int(hourly)
    except (OSError, ValueError):
        pass
    return None


def validate(row):
    if (not isinstance(row, dict) or type(row.get('pr')) is not int or row['pr'] <= 0
            or not HEAD.fullmatch(str(row.get('head', '')))
            or not HANDLE.fullmatch(str(row.get('by', '')))
            or row.get('outcome') not in ('rejected', 'superseded')
            or not isinstance(row.get('reason'), str) or not 1 <= len(row['reason']) <= 4000
            or not re.fullmatch(r"[A-Za-z0-9_.'-]{1,300}", str(row.get('id', '')))
            or not isinstance(row.get('at'), str)):
        raise ValueError('invalid terminal review')
    return row


def enqueue(root, pr, head, outcome, reason, run):
    if not control(root):
        raise ValueError('terminal outbox is not enabled')
    if pr.get('base', {}).get('ref') != 'main' or pr.get('head', {}).get('sha') != head:
        raise ValueError('terminal review does not match the live PR')
    title = pr.get('title', '').strip()
    if re.match(r'\[(infra|batch)\]', title, re.I):
        raise ValueError('not an individual submission')
    problem = title if re.fullmatch(r"[A-Za-z0-9_.'-]{1,300}", title) else f"pr-{pr['number']}"
    row = validate(dict(pr=pr['number'], head=head, by=pr['user']['login'], id=problem,
                        outcome=outcome, reason=reason[:4000], run=run,
                        at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())))
    path = root / 'terminal-reviews' / f"{row['pr']}.{head}.json"
    if (root / 'done' / f"terminal.{row['pr']}.{head}").exists():
        return
    if not path.exists():
        write(path, row)


def snapshot(root, destination):
    rows = []
    for path in sorted((root / 'terminal-reviews').glob('*.json')):
        try:
            rows.append(validate(json.loads(path.read_text(encoding='utf-8'))))
        except FileNotFoundError:
            # Only removed after durable feedback and a confirmed disposition.
            continue
    write(destination, rows)


def restore(root, source):
    for row in json.loads(source.read_text(encoding='utf-8')):
        validate(row)
        path = root / 'terminal-reviews' / f"{row['pr']}.{row['head']}.json"
        if not path.exists():
            write(path, row)


def import_pending(root, source, run):
    """Backfill only recorded exact-revision refusals from the trusted publisher."""
    if not control(root):
        return
    for item in json.loads(source.read_text()):
        if item.get('st') != 'rejected' or not item.get('reason') or not HEAD.fullmatch(str(item.get('reasonHead', ''))):
            continue
        row = dict(pr=item['pr'], head=item['reasonHead'], by=item['by'], id=item['id'],
                   reason=item['reason'], outcome='rejected', run=run,
                   at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
        validate(row)
        path = root / 'terminal-reviews' / f"{row['pr']}.{row['head']}.json"
        if not path.exists() and not (root / 'done' / f"terminal.{row['pr']}.{row['head']}").exists():
            write(path, row)


def github(root, endpoint, payload=None):
    env = dict(os.environ)
    token = root / '.app_token'
    if token.is_file():
        env['GH_TOKEN'] = token.read_text().strip()
    elif env.get('GH_TOKEN_BASE'):
        env['GH_TOKEN'] = env['GH_TOKEN_BASE']
    command = [env.get('GH_BIN', 'gh'), 'api', endpoint, '--include']
    if payload is not None:
        command += ['--method', 'PATCH', '--input', '-']
    result = subprocess.run(command, input=json.dumps(payload) if payload is not None else None,
                            capture_output=True, text=True, env=env, timeout=45)
    header, separator, body = result.stdout.partition('\n\n')
    headers = dict(line.lower().split(':', 1) for line in header.splitlines() if ':' in line) if separator else {}
    if result.returncode:
        # Never leak token-bearing subprocess state or attacker-controlled diagnostics.
        delay = 120
        retry = headers.get('retry-after', '').strip()
        if retry:
            try: delay = max(delay, int(retry))
            except ValueError:
                try: delay = max(delay, parsedate_to_datetime(retry).timestamp() - time.time())
                except (ValueError, TypeError): pass
        if headers.get('x-ratelimit-remaining', '').strip() == '0':
            try: delay = max(delay, int(headers.get('x-ratelimit-reset', '0')) - time.time() + 5)
            except ValueError: pass
        raise RetryLater(delay)
    return json.loads(body if separator else result.stdout)


def post_json(url, payload, headers=None):
    request = Request(url, data=json.dumps(payload).encode(),
                      headers={'Content-Type': 'application/json', **(headers or {})})
    with urlopen(request, timeout=30) as reply:
        return json.load(reply)


def archive(row):
    url = os.environ['ACTIONS_ID_TOKEN_REQUEST_URL'] + '&audience=lefttosolve.com'
    request = Request(url, headers={'Authorization': 'bearer ' + os.environ['ACTIONS_ID_TOKEN_REQUEST_TOKEN']})
    with urlopen(request, timeout=20) as reply:
        oidc = json.load(reply)['value']
    site = os.environ.get('OMA_SITE') or 'https://lefttosolve.com'
    result = post_json(site + '/api/submission-feedback', {'oidc': oidc, 'entries': [row]})
    if result.get('ok') is not True or result.get('accepted') != 1:
        raise RuntimeError('durable feedback not acknowledged')


def eligible(pr, row):
    return pr.get('state') == 'open' and not pr.get('merged') and metadata_matches(pr, row)


def metadata_matches(pr, row):
    return (pr.get('base', {}).get('ref') == 'main'
            and pr.get('head', {}).get('sha') == row['head']
            and pr.get('user', {}).get('login', '').lower() == row['by'].lower()
            and not re.match(r'\s*\[(infra|batch)\]', pr.get('title', ''), re.I)
            and not any(label.get('name') == 'needs-human-review' for label in pr.get('labels', [])))


def checked_pr(pr, number):
    if (not isinstance(pr, dict) or pr.get('number') != number or pr.get('state') not in ('open', 'closed')
            or type(pr.get('merged')) is not bool or not HEAD.fullmatch(str(pr.get('head', {}).get('sha', '')))
            or not isinstance(pr.get('title'), str) or not isinstance(pr.get('base', {}).get('ref'), str)
            or not isinstance(pr.get('user', {}).get('login'), str) or not isinstance(pr.get('labels'), list)
            or any(not isinstance(label, dict) or not isinstance(label.get('name'), str) for label in pr['labels'])):
        raise ValueError('incomplete PR response')
    return pr


def held(root, row):
    path = root / 'base/tools/merger_hold.txt'
    if not path.exists():
        return False
    return str(row['pr']) in {line.split('#', 1)[0].strip() for line in path.read_text().splitlines()}


def feedback_body(pr, row, repository):
    marker = f"{MARKER}{row['head']} -->"
    body = pr.get('body') or ''
    # Treat feedback as text, never as HTML or bot commands. The canonical full
    # reason remains available in the website's immutable revision record.
    reason = html.escape(row['reason'].replace('\r', '')).replace('@', '@\u200b')
    quoted = '\n'.join('> ' + line for line in reason.splitlines())
    block = (f"\n\n{marker}\n### Submission {row['outcome']}\n"
            + f"Reviewed revision: `{row['head']}`\n\n{quoted}\n\n"
            + 'Read this feedback before trying again. Fix the cited issue, refresh upstream prerequisites, '
              'and pass the current checker. Do not replay an unchanged rejected submission.\n'
            + f"Feedback history: https://lefttosolve.com/api/submission-feedback?handle={row['by']}\n")
    return body if block in body else body + block


def close_one(root, row, read, patch, persist, record_attempt=lambda row: None):
    """Feedback is durable before the one PATCH that records it and closes.

    GitHub has no match-head option for closing. Recheck after the mutation and
    reopen on a concurrent revision. A failed verification keeps the outbox.
    """
    pr = checked_pr(read(row['pr']), row['pr'])
    # A previous mutation or reopen may have succeeded despite a lost reply.
    # Reconcile the saved attempt before treating a changed/closed head as done.
    if row.get('stage') == 'closing' and pr.get('state') == 'closed' and not pr.get('merged'):
        if not metadata_matches(pr, row) or held(root, row):
            patch(row['pr'], {'state': 'open'})
            if read(row['pr']).get('state') != 'open':
                raise RuntimeError('raced revision reopen not confirmed')
            return 'retired' if pr['head']['sha'] != row['head'] else 'held'
        if feedback_body(pr, row, '') == (pr.get('body') or ''):
            return 'closed'
    if not eligible(pr, row):
        if pr.get('state') == 'closed' or pr.get('head', {}).get('sha') != row['head']:
            return 'retired'
        return 'held'
    if held(root, row):
        return 'held'
    persist(row)
    # Read again after site I/O; preserve the latest body and notice revisions.
    pr = checked_pr(read(row['pr']), row['pr'])
    if not eligible(pr, row) or held(root, row):
        return 'held'
    row['stage'] = 'closing'
    record_attempt(row)
    patch(row['pr'], {'state': 'closed', 'body': feedback_body(pr, row, os.environ.get('REPO', ''))})
    observed = checked_pr(read(row['pr']), row['pr'])
    if observed.get('merged'):
        return 'retired'
    if not metadata_matches(observed, row) or held(root, row):
        if observed.get('state') == 'closed':
            patch(row['pr'], {'state': 'open'})
            if read(row['pr']).get('state') != 'open':
                raise RuntimeError('raced revision reopen not confirmed')
        return 'retired' if observed['head']['sha'] != row['head'] else 'held'
    if observed.get('state') != 'closed':
        raise RuntimeError('close not confirmed')
    return 'closed'


def drain(root):
    setting = control(root)
    if not setting:
        return
    clock = root / 'terminal-clock.json'
    state = json.loads(clock.read_text()) if clock.exists() else {}
    now = time.time()
    if setting[0] == 'use' and now < state.get('next', 0):
        return
    paths = sorted((root / 'terminal-reviews').glob('*.json'))
    if setting[0] == 'shadow':
        report = root / 'terminal-shadow-count.json'
        previous = json.loads(report.read_text()) if report.exists() else None
        if previous != len(paths):
            print(f'terminal reviews: shadow, {len(paths)} pending')
            write(report, len(paths))
        return
    # Round-robin by filename without a stat per pending decision. A held or
    # malformed request cannot indefinitely block later independent requests.
    cursor = state.get('cursor', '')
    paths = [path for path in paths if path.name > cursor] + [path for path in paths if path.name <= cursor]
    repository = os.environ['REPO']
    read = lambda number: github(root, f'repos/{repository}/pulls/{number}')
    patch = lambda number, payload: github(root, f'repos/{repository}/pulls/{number}', payload)
    # One mutation candidate per tick. No bursts after a restart. Charge failed
    # and ambiguous attempts too; exceptional reopen can use one extra write.
    for path in paths[:100]:
        row = validate(json.loads(path.read_text()))
        write(clock, {'next': now + max(12, 3600 / setting[1]), 'cursor': path.name})
        try:
            outcome = close_one(root, row, read, patch, archive, lambda row: write(path, row))
        except Exception as error:
            failures = min(int(state.get('failures', 0)) + 1, 6)
            delay = max(getattr(error, 'delay', 120), min(3600, 60 * 2 ** failures))
            write(clock, {'next': time.time() + delay, 'failures': failures, 'cursor': path.name})
            raise
        if outcome != 'held':
            (root / 'done').mkdir(exist_ok=True)
            (root / 'done' / f"terminal.{row['pr']}.{row['head']}").touch()
            path.unlink(missing_ok=True)
        print(f"terminal reviews: #{row['pr']} {outcome}")
        return


def main(args):
    action, directory, *rest = args
    root = Path(directory)
    if action == 'enqueue':
        file, head, outcome, reason, run = rest
        enqueue(root, json.loads(Path(file).read_text()), head, outcome, reason, run)
    elif action == 'snapshot':
        snapshot(root, Path(rest[0]))
    elif action == 'restore':
        restore(root, Path(rest[0]))
    elif action == 'import-pending':
        import_pending(root, Path(rest[0]), rest[1])
    elif action == 'drain':
        drain(root)
    else:
        raise ValueError('unknown terminal-review operation')


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except Exception as error:
        print(f'terminal reviews deferred ({type(error).__name__})', file=sys.stderr)
        sys.exit(1)
