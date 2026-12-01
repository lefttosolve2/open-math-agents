import importlib.util
import io
import json
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("receipt", Path(__file__).resolve().parents[1] / "tools/batch_receipt.py")
receipt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(receipt)


class Sender(unittest.TestCase):
    def test_mixed_batch_and_audience(self):
        seen = []

        def open_url(request, timeout):
            seen.append(request)
            self.assertEqual(timeout, 3)
            return io.BytesIO(b'{"value":"test-token"}' if len(seen) == 1 else b'{"ok":true}')

        files = b"proofs/a.lean\x00merged\x00\x00reductions/a.lean\x00rejected\x00read #5\x00"
        receipt.publish(("17", "Alice", "1" * 40, "reported", "2" * 40), files,
                        {"ACTIONS_ID_TOKEN_REQUEST_URL": "https://example.test/token?api-version=2",
                         "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "runner-test"}, open_url)
        self.assertIn("audience=lefttosolve.com", seen[0].full_url)
        self.assertEqual(seen[1].full_url, "https://lefttosolve.com/api/pending/batches")
        self.assertEqual(seen[1].get_header("Authorization"), "Bearer test-token")
        data = json.loads(seen[1].data)
        self.assertNotIn("test-token", seen[1].data.decode())
        self.assertEqual([(f["path"], f["state"]) for f in data["files"]],
                         [("proofs/a.lean", "merged"), ("reductions/a.lean", "rejected")])

    def test_invalid_paths_and_empty_batches(self):
        self.assertEqual(receipt.file_results(b"not/a\x00passed\x00ok\x00"), [])
        with self.assertRaises(ValueError):
            receipt.file_results(b"missing terminator")
        receipt.publish(("17", "Alice", "1" * 40, "checked", ""), b"", {}, None)


if __name__ == "__main__":
    unittest.main()
