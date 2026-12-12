"""Dyadic a-posteriori integration, bounding the time of return to Tucker's section."""

import numpy as np
from math import isqrt

S = 2**22
H = 128
D = 4


def ceildiv(x, y):
    return -((-x) // y)


def step(c, r):
    # Coefficients in units 1/S over theta in [0,1], with physical time step 1/H.
    # Keep failed coarse enclosures small. Polynomial products use unbounded integers.
    assert np.max(np.abs(c)) < 85 * S and np.max(r) < 100 * S
    coeff = [c]
    residual = np.zeros(len(c), dtype=object)
    for m in range(2 * D + 1):
        xm, ym, zm = coeff[m].T if m <= D else (0, 0, 0)
        xz = 0
        xy = 0
        for i in range(max(0, m - D), min(D, m) + 1):
            xz = xz + coeff[i][:, 0] * coeff[m - i][:, 2]
            xy = xy + coeff[i][:, 0] * coeff[m - i][:, 1]
        # Three times S times the scaled vector-field coefficient.
        f0 = 30 * S * (ym - xm)
        f1 = 3 * ((28 * xm - ym) * S - xz)
        f2 = 3 * xy - 8 * S * zm
        den = 3 * S * H
        if m < D:
            out = np.column_stack(
                [(f + (m + 1) * den // 2) // ((m + 1) * den) for f in (f0, f1, f2)]
            )
            assert np.max(np.abs(out)) < 10 * S
            coeff.append(out)
            residual += (m + 1) * 3  # upper bound on the l1 residual due to rounding
        else:
            residual += ceildiv(abs(f0) + abs(f1) + abs(f2), den)
    delta = sum(abs(p) for p in coeff[1:])
    x, y, z = c.T
    # Euclidean logarithmic norm from the symmetric part of the Lorenz Jacobian.
    yy = abs(y) + delta[:, 1]
    zz = abs(z - 38 * S) + delta[:, 2]
    assert max(np.max(yy), np.max(zz)) < 170 * S
    k = np.searchsorted(MU_LIMITS, yy * yy + zz * zz)
    assert np.max(k) < H // 2
    # exp(k/H) <= H/(H-k); k >= 0. Handles integrated defect as well.
    rnew = ceildiv((r + residual) * H, H - k)
    return sum(coeff), rnew, delta


MU_LIMITS = np.array([((2 * k + 11) ** 2 - 81) * S**2 for k in range(64)], dtype=object)

REVERSE_LIMITS = np.array(
    [
        max(-1, (4 * (k - 10) * (3 * k - 8) * S * S) // 3) if k >= 10 else -1
        for k in range(160)
    ],
    dtype=object,
)


def batch(boxes, cost_limit):
    # Each box is (u0,u1,v0,v1) in units 1/(256*subdivision).
    nums, sub = boxes
    den = 256 * sub
    uc = (nums[:, 0] + nums[:, 1]) * S // (2 * den)
    vc = (nums[:, 2] + nums[:, 3]) * S // (2 * den)
    assert S % (2 * den) == 0
    assert max(np.max(abs(uc)), np.max(abs(vc))) < 6 * S
    root = isqrt(1201 * S * S)
    # radius from initial coordinate widths and from enclosing sqrt(1201).
    x = uc + vc
    y = (9 * S * (uc + vc) + root * (uc - vc)) // (20 * S)
    c = np.column_stack((x, y, np.full(len(x), 27 * S, dtype=object)))
    # dx <= du+dv and dy <= 2.2 du+1.3 dv. L1 dominates Euclidean.
    du = (nums[:, 1] - nums[:, 0]) * S // (2 * den)
    dv = (nums[:, 3] - nums[:, 2]) * S // (2 * den)
    r = ceildiv(32 * du + 23 * dv, 10) + 4
    crossed = np.zeros(len(c), dtype=bool)
    ids = np.arange(len(c))
    budget = np.zeros(len(c), dtype=object)
    for k in range(3 * H // 2):
        old = c
        c, r, delta = step(c, r)
        # A downward traverse counts once known that the intervening plane
        # crossing is inside the physical section. Use an enclosure of the
        # entire step whenever a crossing is possible.
        dx, dy, dz = (delta + r[:, None]).T
        x, y, z = old.T
        # u=(20y-9x+sqrt(1201)x)/(2sqrt(1201)), v=x-u.
        # Equivalently (x/2) +/- (20y-9x)/(2 sqrt(1201)).
        # Check both by direct centered evaluation, keeping cancellation.
        # 34.65 < sqrt(1201) < 34.66, approximate with 35; allow 0.35 |x|.
        extent = 44 * dx + 20 * dy + ceildiv(35 * abs(x), 100)
        insection = (abs(35 * x + 20 * y - 9 * x) + extent < 12 * 34 * S) & (
            abs(35 * x - 20 * y + 9 * x) + extent < 12 * 34 * S
        )
        yy = abs(y) + dy
        zz = abs(z - 38 * S) + dz
        assert max(np.max(yy), np.max(zz)) < 250 * S
        reverse = np.searchsorted(REVERSE_LIMITS, yy * yy + zz * zz)
        assert np.max(reverse) < len(REVERSE_LIMITS)
        budget += reverse
        possible = abs(z - 27 * S) <= dz
        strict_down = x * y + abs(x) * dy + abs(y) * dx + dx * dy < 72 * S * S
        crossed &= (~possible) | (insection & strict_down)
        done = crossed & (c[:, 2] + r < 27 * S) & (budget <= cost_limit * H)
        crossed |= c[:, 2] - r > 27 * S
        keep = ~done
        c, r, ids, crossed, budget = (
            c[keep],
            r[keep],
            ids[keep],
            crossed[keep],
            budget[keep],
        )
        if len(c) == 0:
            return ids
        # Cells whose crude bounds grow too wide can be split and retried.
        if np.max(r) >= 95 * S:
            return ids
    return ids


def roof_check(cells, min_level, max_level, cost_limit):
    boxes = np.array([[x - 1, x + 1, y - 1, y + 1] for x, y in cells], dtype=object)
    sub = 1
    while len(boxes):
        x0, x1, y0, y1 = boxes.T
        boxes = boxes[
            (120 * x1 - 43 * y0 >= min_level * sub)
            & (120 * x0 - 43 * y1 <= max_level * sub)
        ]
        failed = []
        for i in range(0, len(boxes), 2048):
            part = boxes[i : i + 2048]
            failed.extend(part[batch((part, sub), cost_limit)].tolist())
        print(
            "roof: subdivision",
            sub,
            "checked",
            len(boxes),
            "subboxes, refining",
            len(failed),
            flush=True,
        )
        if not failed:
            break
        assert sub < 32
        a, b, c, d = np.array(failed, dtype=object).T
        boxes = np.concatenate(
            [
                np.column_stack((lo, hi, bot, top))
                for lo, hi in [(2 * a, a + b), (a + b, 2 * b)]
                for bot, top in [(2 * c, c + d), (c + d, 2 * d)]
            ]
        )
        sub *= 2


"""Finite crossing and Hausdorff-dimension certificate for Tucker's return map."""
import base64
import hashlib
import itertools
import json
import lzma
import struct
from collections import deque
from fractions import Fraction as Q
from math import comb

# s=(120*u-43*v)/50. All s endpoints below are in units of 1/12800.
LOW = 2560  # 0.2
LARGE = 52800  # 4.125
MIDDLE = 40320  # 3.15
SMALL = 23808  # 1.86
SAME = 23680  # 1.85


def interval(x0, x1, y0, y1):
    return 120 * x0 - 43 * y1, 120 * x1 - 43 * y0


def load_rectangles():
    raw = lzma.decompress(base64.b64decode(TUCKER_DATA))
    assert (
        hashlib.sha256(raw).hexdigest()
        == "966ec774277947a21f163a392b53b3336b5d6a55f512e26b8a6acbc2bd006869"
    )
    rows = {}
    for x, y, lx, ly, rx, ry in struct.iter_unpack(">6h", raw):
        assert lx <= rx and ly <= ry
        lo, hi = interval(x - 1, x + 1, y - 1, y + 1)
        # Pad by three grid units, covering even any full source cell
        # meeting the published target box (one grid unit of padding).
        low_return, high_return = interval(lx - 3, rx + 3, ly - 3, ry + 3)
        rows[x, y] = lo, hi, low_return, high_return
        rows[-x, -y] = -hi, -lo, -high_return, -low_return
    assert len(rows) == 2 * 7259
    return rows


def seed_crossing(rows):
    # A connected chain of adjacent cell centers supplies a continuous path.
    start = {pt for pt in rows if 120 * pt[0] - 43 * pt[1] < LOW}
    seen = set(start)
    queue = deque(sorted(start))
    while queue:
        x, y = queue.popleft()
        if 120 * x - 43 * y > LARGE:
            return
        for pt in ((x + 2, y), (x - 2, y), (x, y + 2), (x, y - 2)):
            if pt in rows and pt not in seen:
                queue.append(pt)
                seen.add(pt)
    raise AssertionError("no crossing from the trapping region")


def check_transversality(cells):
    # Both physical coordinates have absolute value < 6 on the source cells.
    # sqrt(1201) is enclosed between 34.65 and 34.66.
    assert 3465**2 < 1201 * 10000 < 3466**2
    for u, v in cells:
        for i, j in itertools.product((u - 1, u + 1), (v - 1, v + 1)):
            assert abs(i + j) < 6 * 256
            for t in (3465, 3466):
                assert abs(900 * (i + j) + t * (i - j)) < 6 * 2000 * 256


def certificate():
    rows = load_rectangles()
    seed_crossing(rows)

    def endpoint(s):
        values = [(c, d) for a, b, c, d in rows.values() if a <= s <= b]
        return min(c for c, d in values), max(d for c, d in values)

    assert endpoint(LOW)[1] < -LARGE
    assert endpoint(LARGE)[0] > MIDDLE
    assert endpoint(MIDDLE)[0] > SMALL
    assert endpoint(SMALL)[0] > -LOW
    # Positive-to-positive visits cost less than general visits.
    for a, b, c, d in rows.values():
        if b >= LOW and a <= SAME:
            assert d < LOW
    for threshold, cost in [(LOW, 20), (SAME, 13)]:
        cells = [p for p, (a, b, c, d) in rows.items() if b >= threshold and a <= LARGE]
        check_transversality(cells)
        roof_check(cells, threshold, LARGE, cost)
    # Fixed-composition words of 1000 alternating sign runs.
    n1, n2, n3 = 493, 311, 196
    words = comb(1000, n1) * comb(1000 - n1, n2)
    assert n1 + n2 + n3 == 1000
    budget = 20 * 1000 + 13 * (n2 + 2 * n3)
    # ln 2=2 atanh(1/3); the omitted power series terms are positive.
    log2_lower = sum(2 * Q(1, 3) ** (2 * j + 1) / (2 * j + 1) for j in range(6))
    dimension_extra = Q(words.bit_length() - 1) * log2_lower / (budget + 3)
    assert dimension_extra > Q(3512, 100000)
    # Leonov's upper bound 3-(82/3)/(11+sqrt(1201)).
    sqrt_upper = Q(isqrt(1201 * 10**16) + 1, 10**8)
    assert sqrt_upper**2 > 1201
    assert 3 - Q(82, 3) / (11 + sqrt_upper) < Q(2401313, 1000000)
    print(json.dumps({"interval": ["2.03512", "2.401313"]}))


# Source and return cell coordinates from Tucker (2002), sorted, packed >6h.
TUCKER_DATA = (
    b"/Td6WFoAAATm1rRGAgAhARYAAAB0L+Wj4VRDN4NdAH2DW5ax7PVXyv+Cma04DGbsTUMt4j5GSULg8zIWPRzXqUpAbi9eCm/TW+pJ"
    b"VHD3LZHvZJfSXt1o1xsTeh5iPwRmx6ZMKFmvXORqY1UGIMvDKoFYfJwcvZ5pttN7Uvx795f66MRiuLTm074vYFAkFL/RKxwslueP"
    b"khb7v+nYwofTeSl4mS0wGwc9NxFBM8Wn8KuU22Wk4JUN5gJfl4bNzVeworrf0W60NrL+jw26AA0f6UGH50vWaPyhghXgVupIlHOs"
    b"OPlk74BdWlwsv02vVBD/RnmRnC8opq8iVyCs9qAw775pGt/8WhHq6W47DKSYH9cTKfHQuKNyhvUcfQOc2fun0fp21NrdxJ6Iwj3u"
    b"qE3Gptc2Y2fi3S3E5qv7lyMrS2dNVd594yQ2InPrP/uT2yT3c14YMpd9VrRXLqaRSD5uTWbSXC0THw4iNnyMxp9tVGULyHUvqFRA"
    b"whmA2wiE8rRI3XcY2UoQkWIz8xesPO0FizlBDtjyje8woHm5sAre/nOeNJeHYZD6dugqhqIUkvWAkvJ62Ep1kzim9DpZZzkgYE6E"
    b"RWrJjeZOVeF6LbdBs1r4g0JxL9uluW8NYG7qSioA5MFYYtatEfxmWwschEqutjEVOwSzazuV5jGrqzsWc2pTenpGb3qZSmSS+4fw"
    b"RA/nb+JyJqyC3RuusbVzoneoTVIlolrnugxKyjGhO43askL+lCabqllOgyMuuYWDye+JeEGIOacX1Hog+YrkIBm5Oh1AP0cnXY5A"
    b"rI8XR/x0EL2xxoUyGtxFlIYmdxhZI3sm3lVeponPMM9pdnQ+hIEPLutO6JqrD+ahecfdWlqq5CHdZ8999lpRYpCbFVWOGS4ohTvD"
    b"5ghMNC9+YNvfgj7LsiagKGyM8efV9BwYRP+pGHPaRbK9shOh6bWt32fOAhZyB8IE/dhJc4aaBapmw35ee9+xdp7QYKWU5KiCIZ9U"
    b"u3VouZIFy2/Tds6rIq0Chin84iZ2Te9L6t2f7nUbH2oy+WvPs40xX1mz7b5tl21J6o/5SA4I5fNfW1RzAczrqkhQBUbPxXu3+H+j"
    b"TqLzYi8IC0STfwdLj6lqhO1OfirCQ+inOzosLE4i3WinxlNnbwsbL/r+O8KjTCeqW/6bc0u0aNq5iIyug85UxH7Oiq7OMDgirjEy"
    b"881jqEwZ9r/BcuFnaBQtSE7kgyv2+CEcibnK03MhC3PcFsQVmQH39LFVrIpGw9R4NQTzG5LIPeoQt4R5l8ESeuufCQ7lpGD5qcmX"
    b"Q/UB2Xx2+TYeTB4WAyRpUlajd7vcd4WTFozjujhyGxuz0SdlIs1Y22qORBWv1eTwuKlzg1RCf/9vUtX79h8x8aI1/Ybgny/xyBoy"
    b"7exDXKYUOjhJD2svaybDDJWQfMkX4ImulG/sksBBx+apx+Zjief//JK2QeATgGWKp8QzJNnvAw5RV0jzuBTlbJjGluf4rshdTYd6"
    b"7+PW+Yw56jHccijLq3OcyztVV8hfQUqwQKoy8Q4oVt+hHpaQwA3PguUGDuG4K45iEi+gMP14j6tCvSCR5XSgzwJ53QrqhX9lAmdK"
    b"3RsO8O+Xw0pw1PffBuo+cHxnPKxZLNNqxmSC/boauoZ17IhooN16GxthL2gEkQFnYncl4VVkYaiLCiXJNgcdLY22pUurM0mNwWk6"
    b"kSydR7aQIJCnaeiDtWFQ5K4BeCZMYniMjYgp2KdTcTh43o7qZWXR3J4e8GzEoEL909QdKjcPFEPXurAWZ5cLAMgnTA8a134Hfhgw"
    b"CkFkPPFF73CXiwBbHAQcSWG4Vz/5cLi1V5QT33w0Q+kX5dXoWkmqmeqSvsndBTJGeKdv/jjFwWoW69B1WXQtHhlXk4st9R7SN95/"
    b"sXJ4vJY9K4G9mHSlT9SPRm/BQpSf4M8FDknSXJ9NaZROeXJ56h0bTMmtP1lrNbnp8ZVWJyrzUONaqhQWfYQDNd5UbxdyMfa0mtfF"
    b"tNozRvZPRnhEMp9rOzwR/v3QdP15pwPNo+eFCbxhZC0ockWWvjKkBjbpvygoApvKOgmq2cdtlenctc6Ogyfzh+Ya0tVvA9DocGE9"
    b"q+Egpuv7p8kKp8xdvI5uhp2MDdT/SEsoVWpNbxQK7sMtKWUZMV5lq5eKt0v+tIErPamnDbYnfoTFcpr+TIs83GDO99WpmFpHz2Wt"
    b"J6tYcsHSBQelB4WnTmtnQg1uBo3xW+Yoqkv7mQGvefXM0xD+BtZfi/JMiYaT2yTmChd7Bgm+AZQ+SKLhcISqmlNIZVAOd0xMisx8"
    b"0WWJr90E4pexevDy8VvwbE0UdHrDAP7pt1zT29kJEmwyLlN3jTWu7ll29IeN1Pv0GF/WVJsYA9v7TcXnbVIcZyk8UqYOOWYC4P71"
    b"0BuY9oDzP+7XN2afoDXT3sgCQTinIfmFbL/yxfjnAU8PAD2z9iAMpXAzW1PIxXJgOwQjypRDH3TybtO249mtFVfICwIDPkM5XpJR"
    b"zZEjzvAV52D7TS4V1iszTDbhS0x+dlIXpuEXH/3NjDr392oZiXBhBxu+bywl+lRMn1WJReZZX6UTVZ2TlwP52TztciSul4cpVop4"
    b"IX7DgDZtuMX1f2mL3jjyJ/lNIWfC+7wlsArEgOrb03heErPbnOmrh6l0C4Bax83zp2kcIkgXd4wut8IznNZnY+PdKeadMlwP7lny"
    b"zjP4dO3WOUja7WjZtA457oei7zFdXG7rvsasJ8SJxFMx4yibvELUFdNRlkY0KhypFJn7xqmTcIHmN+CleQldYtsFPG4Vr/O4hEcr"
    b"zQqOhnK+Zy75SjPtfjxweLanfXm7IjjbQ9rKW11/MRMAyk07xS67nhcoaKtgS4XcD8jGaIr4Z/zvJcrtwLrDrY4rDkRysymNf6Da"
    b"7wD+z99REXD3a63QUmanTUotQfuP2OlZ7jCFpq8Je7q1DE0WjPsCNSUcdAhwUm0z0NOD+rpehzbZ2dsUSuCcWWwxwthWFrS41sBY"
    b"ggXC4Wdh33G9EWAP50Mj3dSaWWMV9r5mlVpQ3bikoFaKjrVcYsRMNFHJWObxsy5WJqYtDpHu0UdB+nVM58oM2HETLWFFWomHRjNj"
    b"RcvVedrBzXtNq+DYT5sUzedb9XTrN2iEhlkAg2cr1Mn+M3DH9Gxz9fvN1SRPMiFbZs37B4mw5P1m+BCT7sym9cmtiI6GizTYp38K"
    b"mhA9SV6WtjO8vxs4F2zjuib1tEOKooMr2hA/XmSHfgJ7UPGysPKPdlItk62h+w8q4qmIJOxZJU7TQwSsrJN9HPSY2Q7BwNuPDJ5F"
    b"rp7sod4PhG/xUH4rZz7ekbsaQFQynNgpMM/JVODpFZnC2GHwOw8Gi03kuu6WZ5nGsMdBl9n90qkFU3CJmZTfIWNixJwJ8egrbnkr"
    b"XUjmaPgUbp1HzWREWp+TosqhHvPRgFih3CUORtU2EHzMeBlTyOfu/h8ksNFXk/UIx84yXaTjNKpcjVatKg5VVJgdaspP5ksn4qFG"
    b"xtyK7hPO3n/e3U6rZ4BBDKWpLatrwwoVeceG0tHlZupFr9ZKCzBbleTg/Adpq7Jkgy8l6vCP4zqkDq78PhcWnWYYp9cr+4Q+Qevl"
    b"PriNUFMbmvbC5WZmyaOJxG685NoCifTdkg3RYacZr7yBZJuEvNsQ9HOGVtEmrHht2SxDB3EYvP3a8S+iFFmmdORztjA/0I49s/DB"
    b"J+jheHg7X8rYG5TsttmKbJFtod3IfNssqwV1vh+3ogTASTfRjV8bzWdFvImX2bvTfStDecMEze3QuHUjQ8/94HRr92bu9/GRN9jP"
    b"Vw+vo6Z0r2aGLlW4vV5k/Mw4F+M9OKllX5B7rZDYCi9jRf6pktrQBXuHWsVB9tydONKeFXly0XZXbOPCNB9BkJnyoaoWUyz66zKk"
    b"sv+/26+/k9a2U9MokdfQyLcUWxF0MX+i4HL/U2oGN5VblKjJLHCQI6DUFu7H0PuFTPBtkfwSZ+Ja5eJQGTOkyuY9WriBfVbq1RQ1"
    b"Z1h/KfHe5vdXwFV7OuqNFbnoKvpTWo1dhowKGQybuFmzmVLr7MdvwlW7AxXZecI+Yp+SgvrR7VsEP5H/BUUI8+9cP7/jEieNQi17"
    b"PWCVxwH6c9JR4cwkj7F5G/DfSUDBEkWkjoS6cbJEyf1zzcqTtkj0EXyLGQ+SafhuHaQSDLqfCQpa6Br2CwRNmDH5vG2yqE0q1RRz"
    b"1bvfWd8TXWSbe9lUA1EfiLd27pmfvAo+XmrCOIQyKMJ/e2MPxGJ28i6SAFrvYRRO95tCWxyYXRyXklYU7zecaGaIBA+a40ejJq8/"
    b"TEcL9sPJjQyGKBwKBqwE3vMA/hq8dSSE81vbglo/irI0VPrkohIB2UbOaeNXBFvtVxf0dfZkDTrzR8zd29n2DmLtBHHQxmqJx4aJ"
    b"dQzvWht3e+4PduRpM429GiQVUBcNpmG9UesuFq1KhPLNV+NYLs+TJG5du8EB63lzEvK35milXqnCNu+AlWFq7kXj57xiOcSXLsFs"
    b"/Lc56hJ8qn5bv4fExEXZ4rx4Rc0TIzLvH3luhoPhjMyUeb/0guWtmia7S043P+WHox/sUjJ0p7Olrc8Aigz49ILxdlS6dBGLWZib"
    b"q/ozsKW+X/xT4hjXIryhkgz3iVQXXynrAIiwXBo0oLzo9qAvS9gjNyvBfBKs56Dru+iyea1ohx/UA0nspahY0ZfEmrco9ScNoSme"
    b"WOPcTzYAlqxdXZKuP2SYMcMe3ZS41AM2CqohqKBOh4CtBT+uKAO1drEWdCHSYqb0MSyAk6+grHwtbtfXHItfbc+IMLMg66kTiWwY"
    b"J6dt1cg53DwnJZdi5v0iKrb8FPKXXKtbEMM1goGn35cOqI88jsn5Y+lqxvCGZKOa2eHS4X84k5IzQM0qdi+DRbhZDFMw5qt8ZdFg"
    b"A4aV5ILMv+JaGyFHmNo0uxQITjzPMe5Cp4UsVkpFouEjKwOW7oHjgUSBgHMSZ3weZoC9YSzF65IQ9LXoiD34Ho1A+J7T8HqmEyRj"
    b"i1dipbRUliM020V+bFohZ8uBd+3jHSNRrUUVdQohLMt1UPIbkmprL5ymC2VXrvQQc86AubGyLAcu7V/r5e43YAfXCW6pnDEHKdrI"
    b"IXtFm5h5yWqnjRPMCmicVNpFyWRFXiLphzOBw3huWzCOFjOj5vpuFwoD7PExR2gDbgFkQ0G4xG0tyq7aHjRHfLZsap2l7j3lFRcH"
    b"QtrpJqxKX7kgZWxFqACWgS6Yf+AqTQCQMKaHoJcitGAyFHKtKq93fH4MrcT3gBMBr4wUJQ63Mat3j7b0t+0gsEAlUSWPg33I7SpW"
    b"kaYt+ae5WRXY2C23YV0/K7zBZi48mpFCCmQYC4ntYKY/LcIhwcxvXwcI4NS2DgPhg1tfZTcrc9ppJhYmKJUh9KiL3UWO+Ml3Ddoc"
    b"EVjCsdhlVgRIGQQyPzqjHTiMSsr0bGsZMX/m0kj72HaQgS2C5F9F1QUL9kIX1fqmSQ2km8ol/YtodJTmbHt027TiwoJfDmtGifTK"
    b"pyC4Esqxi3c1Rrz3SznLaXkMoHNstODeKsrwZmsriDOSdaX3ydEK109RO1Khls2g/7lMNKWJePlV3qdvQ5jiojlk6mmVtmhWGc/7"
    b"rQXxazCPNK1PiewJTouXcgC0ch+t3M2c4oNVDEgs7HRJHOY7S3dFmXRhjemVREV9cma8ARpwVdCHgYOEE18zBMGsL8d94gmnVLYO"
    b"jqJvOBUGNOrUR1tDXnN01VA3yyAs/L2m6N9M5XlGbptHC+npacA5xkqDBnoHM9me3U2ahvQuVUSfIa5NPhgOqM79KPfuB1gwCXq8"
    b"wkxsEug1R2OGAK7c32nGEw+ugLjATYuyIUEaKKEYwpNnQ9pwAEcpQS5f33D/wiJ2uvKsmWLxKSyop8l8Zpdt2hl6MjB++t313mkQ"
    b"133lgIKfbNMvduStLannpCCdCP33rRBfA7VJIZtdulSsOnOPMPxXRUgUa4CZ5mr9X+7UusV/uceT76hAtJPzUnjBypuFL8MCrTw0"
    b"jk55A9ktcmo+kKf8M3/BxAHqhYmiiTIHbMvpyz1J3HogCOQFT4OZbNjBnDV2FQM22SyJyuHnGiaEAbxm8/cOfdszd9Ug74sSS7s/"
    b"yL9DbuVYaj3PxW7xC88p4H1xjtfhNKnPI8sEH/h/ihzQFgyyJEQhRfutwoVBpGN1MEyZzl6vgoIjQYj0RcLCwL1a9ieRVQ4X+IFJ"
    b"jGTmRuS2l1Z0mcsoguBI8mJAh3B1411cJ10/q0yD7iRf1nUhSgIAFBxbkbawtyyPgfjkAwmyI/FGjwmjM+QnsSFdCSaMd8pQ8vKp"
    b"eR3+mF5c3D79zvxTXt/udDSHJVyQkySE49HYnhP/+zwMjKVzvbxSqofBXCgiBsP36Oi7g6aRmUpzRqt0x/ruZp/a/W3i/WxTE0CJ"
    b"UDErzLRp0Z+WtvquoebxTGxGA57wsnrywkl8EbOX4TCR5SWyIx11sgt8zS9xS6shmejC7+6XcruLGeLhrFtcyoCZ1MWY5r4HbarR"
    b"ATDXKWfTWTtnTzO2sTtGZFfacRCFYL7CYYjGzUNf0Rp7ChbruZUcz580KvuQ8dFGhopOMooejcoiab944moVgzNgS4RqQCfmx0Q+"
    b"fPddzQ+zOTU9Cod84qRSRKbAH743p0mZYRgPg3YHXV4jZTSu3uaqKWHpvgGIBdN1agA0P7f5MUaXA4JbTQjaCVzZLrng4HpnUkYR"
    b"IbGSkPI927hkqDg23UfpwRlIsMqAXbDeFuuoFUPMFCluviA4Xkok9OM5WjxgZ64G5WgOOieBTFUV5G/HEQLKN7BNMsMbzrr0r8Lz"
    b"r5g2EsZ5JTYHhC1rJgpkQslXWxeR626bSQ0NexkSH1eE90Jyh+vlQwJ//F8WRseOn1ojsDKMaMTtG6NQmUJqZ5wMwEwfr98SEo3S"
    b"eRy1OJLeMd9C1Lpn21r7RwbjBp5NQ6Qsg4afo+yUzUs9cUTzB5OEpOjYI+SfdJoermzoRqfyBBF2UyAAWeZUx1IC43wk0oQaBQc3"
    b"LVzPZY7hkBTwMPto/647EYsaUD2NbOsPdul906//uuqA/e0ncJyes1nE1N6KYDq14mBdMw60SxkgWwxCk90+9vO8wVIbaQCPSUgS"
    b"oiNO/b8+thtnRCuu/Z04IYZekNUysflKszu8RmkHH+Vhu6sr4mN0OCZFXHkkZXUz2LH9uYts4Zf81LTFzkOx5QOFqUR31eG9doRb"
    b"gMfsrhs0JmAVw7+2n9LdI9Ytp0LeSkCHe83OXgPbTj8fdHz3B4HLsQhe2V1MBb14e9npCbqEK5FQoDdye4iJ5Op1PyYjSDFlHZNh"
    b"NEbNPF/1PZMT9Dz9B852m8BDUPS+te+N94/sXu8NitOucjznNJRpbrM+4+SqVdo7Dyw/PJw/jeY3GT7osDPIb1lRwOsGga8bqK3x"
    b"hQ/q9Ml10/PqDi3u1mMGBp7hi+qbAHITAYt7COeU5C+eICnoATQqYAfwdW6ZfKUdOVv3CydDhuGK4g+fcnrCvwVKlcAsngGxY97D"
    b"zT+IWvBku3qA7bmdMxFklR2Mf5JvaXMBLMR9RJXHjFsYZY52H241pZvrYsE67oh2Xa162cve8nnvg9jsWXpxnMywXKILXVuztn8E"
    b"8i7WtlRtw0sMeXP5/coyUstFTjrMaNCtWYX7DkYOH+mfz1HE26DiF/yKI5Y/Mx5TEboe2iksbTHlBT4QCKPXOP41wUbe3jhPxyZa"
    b"xfd2wKw9WRJ332TuWV0EloWmCH7zzrNahqHjisBCWMKUWMD/ncnn2MAepWlA4GR3F9DAt65BTvmx2RDKJfPcJyA5A60LAVi6KZet"
    b"BKHn0HzT4fTQdQQkwwQNca0/XZFveKrD4k1Ht4ZL5u5a8mX1EgBFBplFyCKZxmIy/SpTCIaNCfRZATRlyghVLPvJTTMSDEzIUhld"
    b"oAERoPV/ELDlc2jqw61omZnVqaTa86yd1y9ZZ5ZxMB+RTw1Z3plSftKbfE+nI2y3h2h+KM5oRMFQz+/+2Xy/z25VIKEWPTWN5gUN"
    b"HCKu+cwm+pB+8/Jft1BNB7TQYjw1yCYLDMPAQ8+/1+zEc+BeCFk91iUEN2+9t4lt6bOGhvmz1/R06t8Raj2AxGYociPIWkhhNLNi"
    b"Tzcm0oaRrRHt6YQYNETMDYSElvfJYS5MGRqUb+jwj0pvqOXpSXVoFTVmNRQ7TfmWJSMCF5xJ5Jf6OJblHMBgc+k3CRfI/8NINnlV"
    b"ZCjGRqrV3psiJPCCBq78cvPakxiZ5FQO6wp2Xg83b0mmbUoXrJdB8X7eRImr2ftCaKVX2ZSqVlBCeJ2mtoU5jGjobCO1QLew1iT9"
    b"0LboxtkIvJKTWyvFTz1h4byGLaP5umNd1WTpWNuwy3TNPPUmz46p+erjO8EAVhOXvVepYdr4JRCGhcWsrBE9ec1qJanz4qKr91/4"
    b"AKR/8Qh86hfn6VQa1Q671O8FajGr/Zq0n1nPdzQ21IAEbdsTJTtlTn3JIKozRBxBP20yF7u8dGiDz9TtEfJhrSWbKgf8yLCviiX5"
    b"38aDjaO4LRcO6pvGP0HxV2qIAA8DB9u3fhr3zdj8/51mRVM1hAX4dinPjKiLt2VtZ2Dcoaq1rO0Aokft4mM2HMJVSB3i/xz8OSZf"
    b"ORdipob0BKKL5rQchuhe1OpFu0o73jLmQpU/EQ88NZMDhPbnWUc7s1iWDkZnNe0Uyp2etH6fRP4U2MD1uEenBncEw//Yn2Fa2WjN"
    b"on8594gQ2VK3ldDH32Le9Nj/+WKhF7SKr5Sx+Fv/3CXznC7mi3f2FHKg4CxqB7vJRJVAiD7PqOPm8Z7vxoajjAmg/OxVIvMYvf8Q"
    b"Xuyx2pVOlWIHPIt7V0CxGoVvWikhfvwCMohA6TNrz+FFS+QNAHfqanESL36W9HxbajS+LxXGjP/f4qxQNUSI87SSmDg60Be+EXZ9"
    b"nAFOtClMcWItx8p7KlT9aVE65S1tbO6G5V2gAm+QsfahF/SzefCemKI//0sOpBFTFlca74VmDzuHRE1mtho3FJOg2rwId4PTZCYW"
    b"6VaSQjeBKAz3VzL/3wfS8rSC+qGSWwi4XKU6O9YWaHcXmK3RtdWxajVZGJ1ETwe+oT/LA1JWOn4yGipH/Oa+5f6oVD20z9sE6l7N"
    b"YICUKbwHkANRbFFf7tufKgEKSWhJAcVth1SeUekvnutEjMWTPTvrVm0kY8B261nY9K6Uh74XrAbFs0MV47XT/a0vgdgGeKMeZEFZ"
    b"Lj1SzLXxyheoCLEBPnY0Es42Xr9M6OQ0S4+Z1+blvENv+xHWxM1O0V9JfcOIYr8jS4WlhDibf9V++cwpMVWnJwj1aIjIdglM8OoB"
    b"0ZrXBPidHbh3vLxPcJkAZ7H7IPCDIxzHmkHLmT2m3Q6kfcXuUe7srxEQHFLwO7zD4+iCQ2F8N81F82g3xRh+QRy+PEbd+ltv+z0N"
    b"NS0/zqwb4xBR3vcYlh+pVjB3LTT3o47doombHIKnb4lboqRlaivAp4+IwXvX5UJAxk8bqPZaoN0rTz5HsnaKP5/ghwT4hn3S41Pa"
    b"JFxPXCuyeZKczjpXNJxyDhbn6RqG02Iy+D3b2JbYHFCFpLlgMwyWngWgldPJTDsfdyE1IRqwd3LAdDGUwYNhLyBdtaWdE4ZrhYsD"
    b"VvaErTNC5t1RwoEgx17phrYf1Wxpzewk18flh7qFk7CLoi9zbjmeYPKq+JFgN+e9dVU60Je+HoSPkH/HZfiQ+OFhITdSlyx9ieWp"
    b"T5uh01nYVnVod+UQ51d/aY0aVlB+GotnCftWCWzTSTFkP7erT7hYp9h06jl4dB6JwjGmxiXQQeq7zWP1P/RBojEV3RX9wDqa0vGh"
    b"9NNJbxkV8+oNv3mjR89QfggYPRvcY+VoKVOCj9SIlRmSCrWIxi/68IJajzqFizR1jlMqgH6fCYqt4bw/U8vzONEsoPn0y6QGPyzY"
    b"me52BT9HaN0kt+2QDfmRX2dygcA8Sz+xMrGt6uQwC83qs7J7gPKAThJdVSZCRzcwVnXIXIkhEbPk8dd7ewBauajKYXLtvqC44GIt"
    b"HqHABJTU6HDHq0ikVW5qTiWUk75Dtq0TrJNDm76Nb3ukzRpdAB3mn69NM7i97RocBVcKuX2UXcsNOUzojdoY2maEtbJPF6Um+IxH"
    b"wKkWxZiVr9q24ZAlz2mJA2wemxsBi7aT86wPzBtvcmMyO0XJwJ+VFYFM7scXpJCbrCgTnFoACO7amIxrNmJPE1RRXANwSabWCbCX"
    b"FkNLYK+XYodzlSAs2tNtKNoUkKo1g0qKWegwCVso0xo8Dq9XFzHI1zMDbWrQIMrfb/ezVouUoz2JRME2THkv6xn2oe7q2m6DZEwA"
    b"N9uf5PWTYjGD/MjOZjHx88Vz/Sa4Be9EjcsynC4hz1ydxOBLFhXpIrcX79YspRqb6C2dG2ZHSo1SlsS+SPGfp5sgcLG06GNBG2cX"
    b"Aon65nDeJ8IolMxBodxs+2e9AAnIL/bcJ0OFD9HUfPWgp4qu3o+mQ9BhdPS8RqJS2sQkazkd2KXf0480+48Xujc+Qx5xeamc1HfR"
    b"5N47XU2X2n4FkVRmqDeMdmzO9hMnE12wtMiSLZSnm8MMp+hzncFyfFsQMBFgV8nQLqUtScFL2of/slWJPTTza0aIJAfNg4P3bRHQ"
    b"Qp/nx4GSkMWcXkRicRjr0EKQm5zd2/KAj5alx5Di87/OY9rDtxc/VsWX0V/RtWIzkU3Ld0o5oQARcbHTXYpcBFtN3bxbDcvSQ91T"
    b"J0n6ZFGAxZaesNv31+9MlE32P2VDRnY1SeVbD1wDkv4Nr5atbGLbbkQavieJKzjMOP0RezPLvUk1uUHEIvIfaiP+leBlx86B6vi2"
    b"oWJE/oN71bk0BPqurQtlWCKbSLDTTO9PpNInMICr9h7IGs97XWn3H4MK/j1wO6AP4GcDuQEiXeOnFButiqhuz54BWR2QeHRM+CLi"
    b"5s/uQBpvS1KD2DbIuP3+6nXawtFjmfanplE8LX61aIl+x/ceOkRztppmhpJq3PfbsrhSv2lzG1mkBsiWn9OqPu5zlLuoS0CdLd5E"
    b"Ogobuwl4a14tQCfZOO3Ejjn8VzoMpYQ8hHE7eS+eab8wMFGVQps/vPd4n+3SdjMc63IoOIH6nspVtBgsXo1dIv9lEqlrEug2qK6r"
    b"gwigLq/APP3gMZ8q2isMnZeAm+fsNLBJrXN+9WNNmVA0D1MZRMnrbMJNrxvQMu9nsgEhl8urwCHZi4MMyR1kiX5mfcsHbLcJqXNH"
    b"XiwZr1EWPyjB20h5A/Wm6RpRIImhY0F+PJ1zV0ainGrXJcgYNHUI6oNsoXo3ToOe6MpSla9AH0ePWAR2oztWDls1XzSj7ZvNlbGh"
    b"LnK49d3jpHzHx4zoBhCtz6+CxW9UY3UakbOSgXhlJlaXulyvz6Opy3fWEUAXc4IooAXXMdDqZoGlVXXHFHF+9rWZiDsROwC8C8ZA"
    b"JsyN/LqdYuGTjHb+NX3kH66rOA1As4gctWXQNrJy/Xr+NvdPjsIox1qovjcWGNPuZ3X7uoemOL+RZQkBHecDftYQ+UTNv5VIlDIA"
    b"gzHSjQpfRdu2yDNHXpHEQMEIBaWW6UZR/XwEbQhHCPp4oBDTtWvVTYiY/EKYqBn869O9h24Sbwnt/mZWgmz6W+bCnYIjNnBJokSs"
    b"KtYKzdgY2zianxhZtqYrVtzTq/hP+Fs7WbqqUkzB1g10LfK7UM2YvZg0YBRrrbWXK3yhSrHl1yVOIPslOoG0jIuIoMOvglEzHGiB"
    b"WL8n51bfINaTTbBG7DhMkzxadrPxjz79aPO0u+UiRXtCbJ/I7A86uKpoBW1igNK89XOYk7Qb84b11CwZ0+pxCMatBfyLgKJZYK82"
    b"WJhjGET4LNhGz/gQYTKLJ5OHTL2NX21ie/dtxMSDEPtlItgFt4lNpiGrhExaL3fvmICJ3NjQa90mKdk7mk+a41TZBgeLjop1RMH/"
    b"zuHqYV/7TQHpO4MxetW0lyrU/tpaLW6Y4X7n/b2XK701Jm9MDFK4zRGmCgZzbu69fxCpurfAenFtx3b07o6fdSp/yttvz2lmtLvP"
    b"HPu8JJ5m7Ky1E1yAjXtLJGLfHZz/SVtEq3zF8QtpMYTyK2PXb4CKs5dTtz57qmp/HzODhNlh+8IuTbOSJ1fWmlobmAZfJya6fSYD"
    b"C+Vy9N8jHkB2Bk0SEOuPEebMaMHqzLGvtR1ViTT1dxAgHSmEXMHUhESjVVeWpNZNxUwYyJ2lyZHC+wSCsIZFCsJIHucYjDjnk1HK"
    b"PBnfaq93gwSbZ+bofTwlVKAeTOxnl7p30mtmDT+sTzfzbp0g0F2Bw8cutOP0SX41Tdjwc1E8HaEsGjGdEfPbtLds8htdCxzSqiRp"
    b"O+RUMPhhfMSIXww1Harhsky/v4HidjI09bMlY42IJiX+SKAME6bxTTzZVQdsZdkeMj3mSi3U5cAZsSuOw7MsKT1WLjsUk6Ua7hcM"
    b"yPOCXqwFSVicPxP1+2QqO41/zs4XBD74Qj1/OGVOp6FOhAflyTr+uC5w3xxVcOdTSM616tqAOKxIbS8GBFnYyl/QRZ/SDYZ4JvEN"
    b"MZw4bTKN9uz1PPCC+xANFxynG/PCVYeHqwMDZV5qEPPEgXYbykXneeEfF3jQ02VetADxvJEdIyow31NqHpuCHuSlNRAUebw1qkoQ"
    b"4UKph2sBSrEFvB03guaIwHJXBWZUiB1t0Ix5FCkbsIckz1N6MR4xSMoQcCSWczlaEYWm9Ug5grcXh0nrAfrStOtGHWF6bUu5k4qL"
    b"husEeht5tlOtQl8xaGoXh910BUrKDIXyZME07dxmOosLvpeCZRMC3Gh7Sdac9U8pYjKI8N3ukjmR8u57D64DtNPQ4OfsX9phagpm"
    b"2QhYyYdfoZp1pUsONimwB5s/l6byaD4ljJhO6J2bxO9CAvCV7p88Kk2IUJHNGLOZzMH/vuH2uWiIjHd8p8XumsAEkt3QtcBvFAnO"
    b"TQLUZvAIXUsUE/Exee6GVgYGCdrCaGIcDpaFAAnR73S8s0Db5DNEcPinrx9AKTQjYNhhNIEbIFvAHSwP0JlbuAbW6ytfYG1w6++H"
    b"+FqogoTDFvu9o+/ZYxW6oQbFhqJLIEoRNY7/L6wvx7nd9mY6pR7rF6BYVEDXUMgTfiFhTRVrwW8+WSGlSQE7rWkS2YK9+XSD8H4t"
    b"xHxRCnzDCmpXAAR5nG/aPA6G24nJMCFshkwe9CzVfrN/6F7KcMU+TbXYpj11NYDZBaMGuUP1J0I3UAop+VTobC5Oh3Bm43SfOvcX"
    b"AN7S1Emryy7NiebK9iKgdXxIZRiJDdLGHpiV9gWp/1YZ8b7jAIsVoexG4UiFza94dr49CPuyqH8IqpTrAU6NQm71Jumk2oY1lNdT"
    b"xbm46u3jBL01ILy9ID/Mrr4cBF46qyzU4ve88WY99iJbjIiJ1ilLOLFSnAddhQJAAmopWKBhywZhWCfa1oAV2tgP79eUn0w8hhWT"
    b"EwVkmimJRSTzN7KO2rnavPGFRB3cOWx9Hzhf2K84rnztR/kSONyGteyIuUfoKvvFomGPPxK2E5vJSiHtpS+UJsh1OyFGuN4rc6vK"
    b"41nfJixq5LEe+TAGQLfSQGU7lcKPxLawCxCUomeI9RvEnbChWWwMwpGoVb0WRPoEzeAcMEm7Q9HPD4vFrUBNaY5OHq2uy77OeeYB"
    b"mNWE6IlHkSvFGurgAMfq/rHD9aKz/YLjuUki47cViTEdmedab2ShUTs0wuotJiQLu4VgjMza1fnE2flZlAVibmh7AnzyorkbJIjQ"
    b"C+eX5gJ1u1l2n5W5fSllkDBr6AJS7uAOhXDYb34XhOthj5BqfcaoLMT9nO+N1Zi/YkNRDRzq0/NAu9BVm6itLR2/gxpU0XK+Hj/F"
    b"4CTHLr+gzGcs7O3BcPj7GLqllY2HPPSWoQZ5FJJS/7ek3sAR2KJ8IYYQnxeVqy/1MSDgXQYGOJqxz4gTjYhE/qOHCId5vxHTgJh0"
    b"ZD3U8C048vWkm9Hp2s7szZYLRIVv1aRhhdhQYzUSn1X7JFNiUpP1+bjuP+nHOiiqTbHeGHYhmeJw3I1DZ0XH0QyC0d5hTTe/7gBf"
    b"I5SRYi7iYVpOX75nfn4A1W+CJCYb3ofQQDt8GBqsbJ9kxbMagUP6CtOC+oVvIZqbGEm4IC5gzB7lSVxS+C8YjaALaEOwwZivh8B6"
    b"g1ccIkEkDye6ga3H1LTWy2fgXmUsb1ZwJ42/PpyTVg5BIj5wJ6qbXIt3N5Dg5dLvgJYPduqMXC6/ffGpc/0a8JL19m3cXLzdqAWy"
    b"xCExcS5okY9RV9EZ8azUIjablPP0MDlT6utrco6j2w98/YdgkJ1U2V6tmenpZ5uJ2ly9xbk2194KMolegvkJiyNqw1qOmbrycQ1r"
    b"+Lw0MTmzs7lllzSDky3Yizi0Q9t2UXuLN8CpsgTM/YpbLwE0FLVvWIRbF6qLe1sPRs5dDgg72YiMGcEWF7DBH427UheYycQm/vGc"
    b"SrqeZQclzGiaxkbhgBdadMxqZLAQaJssACbZxzs99TDyU1qm9kpXrIHS9UjdIfgiSotL/ARFXTA8QrdFdZ91bHWeWswwqhzuCFCP"
    b"AwaLj2hIO8ic2Ejo0xiqOZIEQu/C3b2r39yj2aGGGjXu8We3Vi01E8UiMpcnr+mBZynT0FpLTK26Qs/2ltKibV0/N2gtchq1h63C"
    b"5u0vkEAlMquj3chTTd8fSGZzf47PrtaVXbhLQ7S7K5y36jb355tsptnHqZ68/giW6sTYEXgh4adXw/kU6dkwYkv0wNLdOYHX16j4"
    b"K1hNunfpMolT2xAqfARRSj3/jDo/6KtC6ZC2ML96j4CKPm3Xqvkh5X9sAoAvsIUlt/7XJiSvpEM0zQYPzaGsnY+0Vz0Qf254W3t6"
    b"T6MEjLiP5OpfX5hRTGrofBrNy85yMTkfLWywXohIsvrQ4BdQ98SiG3rVmwotOac+JL7Dk/ZTGBjytw56CW1piG+beBjX/lBMbyDq"
    b"hOwBBBnxEM7uz6Hy3gIa/sc41S5daOIKXamnJpA9tBNEGlj7/l/+f1E5x47ILef+v+PzzDvnyv9KcBMPo51K2pNl1cHwveq8WmaB"
    b"tFxVfCDhqlPY6YlMgwg3d3OYRXYsZiQgDYSoVoZe/0u8cT2mOiCfW+NSMHPJQe0OdhMXMIWi+WEgLn3AUCvWaareilPnciD31J7k"
    b"EXnkhdircMZP7NdKFBMFplJdBR3URL8KCSzAQFxutp0mDT/JVqSdKuE7KYdHQ4kT5vGAXzkImWisIVagqlsUuBJk6UpGVRwaQjLZ"
    b"iG8fUU7GMHptRc2OyxaogBp0FZVn3vzCul+kBXohkzgtMUqp8VZ5pxaGzlUer5djGI6scPC5+gk2b4U63mxGRnFgfyBC1jZAtb87"
    b"i1YFDSYoQIPz1e4qkjEGnGkAYO2xEnpNI5LHxbPvZSioztVcenQR50pML4b5R+9CvmVzywlrGsAMhj5WVLHqyFoZhPTJys31rdz8"
    b"qo+i+6dPEmTyidTdo7vhJYqtPDyXNWnEAwQDcFUBmyEQqMesTNb1Y+jRoOkYhz69dGPFL+GQ6OiHAEFVGgSmCV7a+DnXooH8h4Uj"
    b"tM1J+TFHHrIP1YQDG8ywWH+JSGcyWL3TAc9A4UwGuT2AjOPRKCEeBLi5fO2xKBviuGKY9lTfZwAZJB3YOyush9DDhxclUQUnTPWs"
    b"/o1FP+b8Jj+vsqSnuGsz9dgry9Xv0LOgvaRz1GDBzLo0VUCGO1fr9mlvpZYUGVWC7bCf1qJHBjNr+XNwEmcDXzhsw8/bS68m0VNN"
    b"Fx703nqErvwVxBZTqijyHLvZCvm6ZBhAwpTyHBmIlCOcdc58ehAV9gdRLLQNOP8LBhJ8b0fFDq5dXRcgktMQ9VRhym9lOmKJELGZ"
    b"NvoYSSaY2exezDDfUr/z4sRMhhQryTWY5cqVev5mXp+mnXUaX3sZmUqAK41XMriDI2/xve8ErdZbihZqGqKeJMImp7o857T7yg+f"
    b"wZvdze0oQSTWs2Ugu/OQ9WX4ms33mEzFDyroel/DFr5B74xUiDaeI0DJVgEpj/MUJ1f3MBgl50lkDE0jNt+q8iM+iSB28v5/eDTR"
    b"ZJ9j8OUliNmmPDm3MQTE19PhjjCq/od+ccrG0UtzabDN3qUN0WBksmE14Z0xc8687RvlZ0jpcNgA/oly+O5UNhUp0uQnYoKTxqVT"
    b"Pp2Wf4cnkbVSQ0U5QzXg3ir1rYollxDL8CaViY65sEwZMwjzIt4pX3zpw9gxD1WYvcW6fhz56khijB5xyWCo1VJJ1yCJ0j+kappZ"
    b"lu6KD4cWo4yFHCEnrpHitkROJMvRa7g0WFsTj0d2btRVnVessfraOBaawvSqJLOXZAqS7lncog1sEwjIhTs+HmMEzkE+vrmRvUqR"
    b"lU9NFrPqa8H9K6JTELwB8cB3mE8dkMm94tklg+SGp2Vuswt9bd+LtibEB6nykKXd6Vax+XbHPHTUeInjpRlQMHg3/98zxbZZzi7n"
    b"WC+rM0wZlfgQp9O1E9+mWlIPTvamyW5mbt26pyoMSUj0wzNjdJB4IwIzdckjWHIyRS7QDSSvbYL4fa/2kben5GIN6f00JQx2dqSl"
    b"doSy0zIP1MaFhRFPYjwR2AgF6I5TVvu6+5pMBhfaeKucPKcHk7fA9i+jrLfhW8wHS1bez/jceH6faOQSvUxFUkJQJx6mOtdOFnr2"
    b"mnwneWeQdfrsqStcimNyXQe1uhZ/AMzFDNU7eAFLN5tBtlm+LWVMjugUmUCgovDZvcmsfgVlyopiEctA+adiSCnsFITQymtAhXyx"
    b"gmmk/x5VX/YNoh4UHim943Xo4Gt/Bt1v66DbwoRdVoUE18F87/bMTmbkyI7hGTLIxbfyuUKRbNkOtEGEdC5CMsLh9ZXqCLdVY9Ff"
    b"r++Jt2j7LNhWtVtnwM3jCdr+xS3mOuDK+GbmLa0Dqg5ovIr1KzbCoBnedNvpDMMinFKK4tjRcTBQP9XQlNhAL94tFFLqieoOxZkP"
    b"jp16tWwQ1ogx2lKDGG7WnXG7tHDAw/F6yGwg6mzkViVw8Cp51gY7nNV9b4E87Nx8BCu4oWhHBgX4MGvAeCrkgujogISyQarXFBZ1"
    b"k/qPsqGZfatnTrbu5vEduR6JuASNO5lkAgZpHGLyN9NRGXlSwpAsapRErHRX0OwpFLL1XQ0n5UtvumiQNPm+87Yf9Ty6uTR7+LCR"
    b"DI/FYcKDsiZ9gfz0w3W4dIt9d2cZTxcNDqhP3jpEZ7xIXAKfGf/2xN3lEFLmUwGyo9+yvJreFQhcne/QujXH/M+lTB9LpQsHbaUw"
    b"xarx0t9sz+fiRhVQveDlmYsIPJ6DbHPXRP5yWgEV9ez3qgaD491knmD34RUnrHYWPW9+vApuoVFmXRaEgHlhpOTPqSxd67dXAz4Y"
    b"vwnQNBaKKKTO3ieJFbuGtY3d3RjlumedAiqZvkOAjP9FAMl1+s107HavL0QRNGEPQAu+QwtXFnguNb1AH7yhCRfpCdr7Bbt2gK7K"
    b"K4P1nGh0R2ESpCOc2wtdcF5qxqq1KY3slbLkoCUzb49NzrcplAJn1f1BZQ0rtVWCh1h1Q9h9Cg+02QwsqEBfSM6kqhV34GC+FcYY"
    b"DYeaUJ6F1iTDUIQqQrmy126EI0DHRpOeJiuj6hnAKsdOuOwUOpVi/yfuLDE3xo6a/4bx7+U3qEV+YkZNsV/F7t4PEuRCgC5wm5ck"
    b"yoYqA/J/xBA8j+jpEGkfjKisDNPR2TjQXrvBuK7VI3UtH90FMmaKg4Yan+5oHC9UhWNcelMSpA3EK1RQj39eb1E7GSEfk/K+WyDW"
    b"cqB/kuRgNVsZtjCAKa+90pi+PYqkBBMmKLUz4tux8FwFQdi687tRclBr8jDq7Mg7voVlQDMVgeY4XqPl/MSKEJwNaP8Bb1xziovC"
    b"uHtf2uOlucmYx6IUxwPXmdAdgoRbFA5Mj4DZIAPX+yvBfHogngbNCrVaw6Yfji91lDv0+UzWy+LRwFLaXO0Tt8YsAzxEL7j0wubi"
    b"4WtLcULNe7T8XQmrFg+dx/eJwqPPTslArokVy3Y75gJXG/hlXYa71DzqQSN3m2sjenbUe0YuivuuutndTqKmX94w8Ux6lSEhpGm+"
    b"en50u/dshfu5/4lYiZokuiAk7BPYfFI4KxnuTMrlAJmdp3TMktxTgGJ8CecwiUSoTu+8EAJlwjtNRKeg/DsFcgPCNomg7TvuEJRo"
    b"IK3wJUmlc03/75ZrECZbsdkiFUgiVvBr0t9YT00XeJ7V0QYDBxZzq/5K5GG2lZv28SnIIJr23LPCvXdqOpFagF+bdIULGdVVGfru"
    b"Hwbah4cs3attUF1nmtvW8N1j/ydBNEdsiY+hNNiXbmmAdO/6e+SaoTEnjzCZzTCs5GyeUyVQmuzpEVJlqQ0VZXOeTYXTRo8/j6mX"
    b"TwxoXAKjG7LtFP9zVIy6Fxf3rjVXzRmLOZ82Z+5DGfeuEWA4/5tWoFCGdxo/pCC8uffGSRc8IXQeSM0EJd2gBtsOUXHsNpOdyHRW"
    b"XZs7S81g6n1FpMhe50vAoMkGAjBqTES3IrXZyzmFwdWs0QmpAHHABxqXGHzQFMAPFpG56zlqjgY2SdtzxZXP2rcbJfmZyPzYMYLz"
    b"Vv1zJZWNOmMPN4eNPwSlq19m3yVYLkLtoh0+oELDLUlorikGnXvpnGAKQ+IWnfkYpYGHoW3dKMucEvkvxp1YOAL2SssOJymRIVTR"
    b"4bxshbEkN2v72Z+PPVs93vk3D35xOl1Ic8wwIdtUXJr8PZLhxX8Av4uFb8HIDN/5ipd3BWMpwXhYOk2W9ICFBMdPo/xh0pd8ADlj"
    b"ywSt+42fyhiB7hNBmJFJltiLu09wQ0YNv5vx1c+Vnn+K/lhGyhVEaUHBLu/ReL16gfLgdQaS0rro+iT2PZBaIL7l36t2i54HAO8s"
    b"7dn9eii4q7CB01nTXMFBZh3Oc2A1QXTOrLbmj3twdChFVYGuMp+APYqdHomF51+slExPjE0T0CddHNI49NSdx+eEdfQtV7GpHmES"
    b"/RHiSsF5EqHsNN8c4BJ7vI2GOO41byUpp1qa2pk3Ds7imWAB8/NP2zN8/3oJC9XSM+KslafQvgIKsREqsSnFPIq4AAAA6QOQdMjm"
    b"YpIAAZ9vxKgFABsRNGexxGf7AgAAAAAEWVo="
)

if __name__ == "__main__":
    certificate()
