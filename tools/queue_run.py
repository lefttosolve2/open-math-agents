#!/usr/bin/env python3
"""Queue kit: python3 -I tools/queue_run.py <command> --help. See docs/queue-kit.md."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from queue_kit.__main__ import main  # noqa: E402

sys.exit(main())
