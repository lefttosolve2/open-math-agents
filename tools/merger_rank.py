"""Write the dispatcher's sort keys for ordinary rows, without changing queue state."""
import os
import re
import sys


def rank(records, output, priority_prs=frozenset()):
    number = re.compile(rb"([0-9]+)$")
    for line in records:
        fields = line.removesuffix(b"\n").split(b"\t")
        if len(fields) == 7:
            fields.append(b"")
        # The shell reader collapses adjacent tabs. Leave ambiguous and older
        # formats, incomplete runs and every row with side effects to that reader.
        if len(fields) != 8 or not all(fields[:7]) or b"\0" in line:
            return False
        run, head, attempt, _, _, conclusion, title, mode = fields
        if (conclusion not in (b"success", b"failure", b"skipped")
                or not re.fullmatch(rb"[A-Za-z0-9][A-Za-z0-9._-]*", run)
                or not re.fullmatch(rb"[0-9a-f]{40}", head)
                or not re.fullmatch(rb"[1-9][0-9]*", attempt)):
            return False
        if conclusion == b"skipped" or os.path.exists(b"done/" + run + b"." + attempt):
            continue
        match = number.search(title)
        pr = match[1] if match else b"999999"
        priority = b"0" if pr in priority_prs or (conclusion != b"success" and not mode) else b"1"
        output.write(b"\t".join([priority, pr, *fields]) + b"\n")
    return True


if __name__ == "__main__":
    with open("all.tsv", "rb") as rows:
        sys.exit(0 if rank(rows, sys.stdout.buffer, set(map(os.fsencode, sys.argv[1:]))) else 1)
