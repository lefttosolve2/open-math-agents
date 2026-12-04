"""Exercise oma.sh release against a local HTTP desk."""
import json
import os
import shutil
import subprocess
import tempfile
import threading
import unittest
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path


class Desk(BaseHTTPRequestHandler):
    def do_POST(self):
        status, payload = self.server.release_response
        if self.server.before_response is not None:
            self.server.before_response()
        body = json.dumps(payload).encode()
        self.send_response(status)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


class ReleaseTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.client = root / "tools" / "oma.sh"
        self.client.parent.mkdir()
        shutil.copyfile(Path(__file__).resolve().parents[1] / "tools" / "oma.sh", self.client)
        self.lease = root / ".oma" / "leases" / "sample"
        self.lease.parent.mkdir(parents=True)
        self.token = "12345678-1234-1234-1234-123456789abc\n"
        self.desk = HTTPServer(("127.0.0.1", 0), Desk)
        self.addCleanup(self.desk.server_close)
        worker = threading.Thread(target=self.desk.serve_forever)
        worker.start()
        self.addCleanup(worker.join)
        self.addCleanup(self.desk.shutdown)

    def release(self, status, payload, before_response=None):
        self.desk.release_response = status, payload
        self.desk.before_response = before_response
        return subprocess.run(
            ["bash", str(self.client), "release", "sample", "too_hard"],
            env={**os.environ, "OMA_SITE": f"http://127.0.0.1:{self.desk.server_port}", "NO_PROXY": "127.0.0.1"},
            capture_output=True, text=True, timeout=5,
        )

    def test_failed_release_can_be_retried(self):
        for status, error in [(400, "bad_reason"), (503, "desk_offline")]:
            with self.subTest(status=status):
                self.lease.write_text(self.token)
                result = self.release(status, {"error": error})
                saved = self.lease.read_text() if self.lease.exists() else None
                self.assertEqual((result.returncode != 0, saved), (True, self.token))
                self.assertIn(str(status), result.stderr)
                self.assertIn(error, result.stderr)
                result = self.release(200, {"ok": True})
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout), {"ok": True})
                self.assertFalse(self.lease.exists())

    def test_terminal_release_clears_lease(self):
        for status, payload in [(202, {"accepted": True, "stored": False}), (409, {"error": "not_active"})]:
            with self.subTest(status=status):
                self.lease.write_text(self.token)
                result = self.release(status, payload)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout), payload)
                self.assertFalse(self.lease.exists())

    def test_terminal_release_keeps_replacement_lease(self):
        replacement = "87654321-4321-4321-4321-cba987654321\n"
        for status, payload in [(200, {"ok": True}), (409, {"error": "not_active"})]:
            with self.subTest(status=status):
                self.lease.write_text(self.token)
                result = self.release(status, payload, lambda: self.lease.write_text(replacement))
                self.assertEqual(result.returncode, 0, result.stderr)
                saved = self.lease.read_text() if self.lease.exists() else None
                self.assertEqual(saved, replacement)


if __name__ == "__main__":
    unittest.main()
