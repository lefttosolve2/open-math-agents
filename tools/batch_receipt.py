"""Publish one GitHub batch observation to the contributor feed. Never changes the landing decision."""
import json
import os
import re
import sys
from datetime import datetime, timezone
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")
STATES = {"received", "passed", "merged", "rejected", "fault", "moved", "retry"}


def file_results(data):
    fields = data.split(b"\x00")
    if fields.pop() != b"" or len(fields) % 3 or len(fields) > 600:
        raise ValueError("malformed batch report")
    rows = []
    for i in range(0, len(fields), 3):
        path, state, reason = (v.decode("utf-8", "replace") for v in fields[i:i + 3])
        if PATH.fullmatch(path) and state in STATES:
            row = {"path": path, "state": state}
            if reason:
                row["reason"] = reason[:300]
            rows.append(row)
    return rows


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def publish(args, data, env, open_url):
    pr, author, head, phase, merge = args
    files = file_results(data)
    if not files:
        return
    observed_at = datetime.now(timezone.utc).isoformat(timespec="milliseconds").replace("+00:00", "Z")
    endpoint = urlsplit(env["ACTIONS_ID_TOKEN_REQUEST_URL"])
    query = dict(parse_qsl(endpoint.query))
    query["audience"] = "lefttosolve.com"
    token_url = urlunsplit(endpoint._replace(query=urlencode(query)))
    with open_url(Request(token_url, headers={"Authorization": "Bearer " + env["ACTIONS_ID_TOKEN_REQUEST_TOKEN"]}), timeout=3) as res:
        token = json.loads(res.read(16000))["value"]
    receipt = {"pr": int(pr), "by": author, "head": head, "phase": phase, "files": files,
               "at": observed_at}
    if merge:
        receipt["merge"] = merge
    body = json.dumps(receipt, ensure_ascii=False).encode()
    request = Request("https://lefttosolve.com/api/pending/batches", data=body,
                      headers={"Authorization": "Bearer " + token, "Content-Type": "application/json"})
    with open_url(request, timeout=3) as res:
        if json.loads(res.read(1024)).get("ok") is not True:
            raise ValueError("receipt was not acknowledged")


if __name__ == "__main__":
    try:
        publish(sys.argv[1:], sys.stdin.buffer.read(512001), os.environ, build_opener(NoRedirect()).open)
    except (OSError, ValueError, KeyError):
        sys.exit(1)
