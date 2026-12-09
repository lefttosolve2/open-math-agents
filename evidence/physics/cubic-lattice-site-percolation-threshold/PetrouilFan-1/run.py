"""Certified enclosure for cubic-lattice-site-percolation-threshold
(https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold).

Prints ONE JSON line last: {"interval": ["lo", "hi"]} with exact rational endpoints.

Method (see README.md for the full argument):
  * lower end: let c_n be the exact number of n-step self-avoiding walks of Z^3 from a
    fixed origin.  Submultiplicativity c_{n+m} <= c_n c_m gives c_n^(1/n) >= mu (the
    connective constant), and a first-moment + Borel-Cantelli argument gives
    p_c >= 1/mu.  Hence p_c >= c_n^(-1/n), and the program verifies an exact rational
    p/q <= c_n^(-1/n) with integer arithmetic only (no floats).
  * upper end: p_c < 1/2 (Campanino-Russo, Ann. Probab. 13 (1985) 478-491).

The only computation is the exact integer walk count; there is no floating point
anywhere and therefore no rounding error to bound.
"""
import json
import sys

N = 13            # self-avoiding-walk length; c_13 = 943974510 (OEIS A001412)
SCALE = 10_000    # denominator of the lower endpoint


def saw_count(n):
    """Exact number of n-step self-avoiding walks of Z^3 starting at a fixed origin."""
    W = 2 * n + 5          # coordinates stay in [-(n+1), n+1] during the search
    S = n + 2
    visited = bytearray(W * W * W)
    dirs = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
    total = 0
    sys.setrecursionlimit(100000)

    def dfs(x, y, z, d):
        nonlocal total
        if d == n:
            total += 1
            return
        for dx, dy, dz in dirs:
            nx, ny, nz = x + dx, y + dy, z + dz
            i = ((nx + S) * W + (ny + S)) * W + (nz + S)
            if not visited[i]:
                visited[i] = 1
                dfs(nx, ny, nz, d + 1)
                visited[i] = 0

    visited[(S * W + S) * W + S] = 1        # origin
    visited[((1 + S) * W + S) * W + S] = 1  # first step fixed to +x
    dfs(1, 0, 0, 1)
    return 6 * total                       # the 6 first steps are equivalent


def lower_endpoint(c, n, scale):
    """Largest p with c * p**n <= scale**n, exact integer bisection.

    p/scale <= c^(-1/n)  <=>  c * p**n <= scale**n, so p/scale is a certified
    lower bound for p_c given p_c >= c^(-1/n).
    """
    lo, hi = 0, scale
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if c * mid ** n <= scale ** n:
            lo = mid
        else:
            hi = mid - 1
    assert c * lo ** n <= scale ** n            # final exact check
    assert c * (lo + 1) ** n > scale ** n       # and it is the best one at this scale
    return lo


def enclosure():
    c = saw_count(N)
    assert c == 943974510, f"unexpected walk count {c}"   # exact value, OEIS A001412
    p = lower_endpoint(c, N, SCALE)
    return f"{p}/{SCALE}", "1/2"


lo, hi = enclosure()
print(json.dumps({"interval": [lo, hi]}), flush=True)
