"""Test stand-in for the site's tools/prooflen.py (same arguments, same output): OLD NEW -> 'shorter|not_shorter NEW OLD'.
Length: comments and whitespace removed. Shorter: new <= 0.95 * old and old - new >= 20."""
import re
import sys


def length(path):
    text = open(path, encoding="utf-8", errors="replace").read()
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    return len(re.sub(r"\s+", "", text))


old, new = length(sys.argv[1]), length(sys.argv[2])
print("%s %d %d" % ("shorter" if new <= old * 0.95 and old - new >= 20 else "not_shorter", new, old))
