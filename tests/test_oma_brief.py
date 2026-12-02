#!/usr/bin/env python3
"""Tests for oma.sh brief against a local HTTP server."""

import os
import shutil
import subprocess
import tempfile
import threading
import unittest
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path


class BriefTests(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        root = Path(workspace.name)
        script = root / "tools" / "oma.sh"
        script.parent.mkdir()
        shutil.copyfile(Path(__file__).resolve().parents[1] / "tools" / "oma.sh", script)
        self.script = script
        self.brief = root / ".oma" / "briefs" / "example.txt"

    def download(self, status, body, content_length=None):
        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):
                if self.path != "/p/example/agent.txt":
                    self.send_error(404)
                    return
                self.send_response(status)
                self.send_header("Content-Length", str(len(body) if content_length is None else content_length))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *_args):
                pass

        with HTTPServer(("127.0.0.1", 0), Handler) as server:
            worker = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.02})
            worker.start()
            try:
                env = dict(os.environ, OMA_SITE=f"http://127.0.0.1:{server.server_port}", no_proxy="127.0.0.1")
                return subprocess.run(
                    ["bash", str(self.script), "brief", "example"],
                    env=env, capture_output=True, text=True, timeout=10,
                )
            finally:
                server.shutdown()
                worker.join()

    def test_success_saves_brief(self):
        result = self.download(200, b"The brief.\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(Path(result.stdout.strip()).resolve(), self.brief.resolve())
        self.assertEqual(self.brief.read_bytes(), b"The brief.\n")

    def test_failed_download_preserves_saved_brief(self):
        self.brief.parent.mkdir(parents=True)
        replies = {
            "HTTP error": (404, b"Not found", None),
            "interrupted response": (200, b"Partial", 100),
        }
        for name, reply in replies.items():
            with self.subTest(response=name):
                self.brief.write_bytes(b"The saved brief.\n")
                result = self.download(*reply)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertEqual(result.stdout, "")
                self.assertEqual(self.brief.read_bytes(), b"The saved brief.\n")
                self.assertEqual(list(self.brief.parent.iterdir()), [self.brief])


if __name__ == "__main__":
    unittest.main()
