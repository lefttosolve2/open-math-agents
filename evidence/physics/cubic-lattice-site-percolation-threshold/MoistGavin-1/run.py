# Adapted under Apache-2.0 from nikcron, PR 263675,
# bc341aada6ad9eca96fdda22751cc07cc4565fd0 (including its first ten links).
# Changes by MoistGavin: an invariant geometric split of each category,
# a second family of entry policies, and further comparisons at lower p.
from fractions import Fraction as F
import base64
import zlib
import json
import numpy as np


# Upper certificate. Bit 9*x + 3*y + z is the site (x,y,z).
MASS = 1 << 52
RATE = 1 << 18
ADMIT = 1 << 22
FRONT = 1 << 30
BASE = 3**5


def face_geometry():
    labels = np.arange(9).reshape(3, 3)
    perms = np.reshape([np.rot90(u, k) for k in range(4)
                        for u in (labels, labels.T)], (8, 9))
    masks = np.arange(512)
    orbit = (((masks[:, None, None] >> perms) & 1) @ (1 << np.arange(9))).T
    reps, classes = np.unique(orbit.min(0), return_inverse=True)
    assert len(reps) == 102
    a = np.arange(27).reshape((3, 3, 3))
    faces = np.array([a[2], a[:, 0], a[:, 2], a[:, :, 0], a[:, :, 2]]).reshape(5, 9)
    sides = [int(sum(1 << x[:3])) for x in faces[1:]]
    action = np.array([[0]+[1+sides.index(g[v]) for v in sides] for g in orbit])
    assert np.all(np.sort(action, axis=1) == np.arange(5))
    return orbit, reps, classes, faces, action


def transform(action, base):
    powers = base**np.arange(5)
    digits = (np.arange(base**5)[:, None]//powers) % base
    return np.int32([digits @ powers[a] for a in action])


def plane_neighbours():
    a = np.arange(512, dtype=np.int32)
    return (((a & 0b011011011) << 1) | ((a & 0b110110110) >> 1)
            | (a << 3) | (a >> 3)) & 511


def back_neighbours(x, adj):
    return adj[x & 511] | (adj[x >> 9] << 9) | (x >> 9) | ((x & 511) << 9)


def components(m, adj):
    answer = []
    for i in range(9):
        old = m & (1 << i)
        while True:
            new = old | (m & back_neighbours(old, adj))
            if np.array_equal(old, new):
                break
            old = new
        answer.append(old)
    return np.array(answer)


def partition(r, flags, parts, adj):
    # Components on r, with a connection whenever two sites in r
    # touch the same open component in the back two layers.
    cur = np.full(parts.shape[1], r, dtype=np.int32)
    code = np.zeros(len(cur), np.int64)
    for i in range(5):
        if not np.any(cur):
            break
        a = cur & -cur
        while True:
            b = adj[a]
            for f in flags:
                b |= np.where((a >> f) & 1, parts[f], 0)
            b = (a | b) & cur
            if np.array_equal(a, b):
                break
            a = b
        cur ^= a
        code |= a.astype(np.int64) << (9*i)
    assert not np.any(cur)
    return code


def mask_on_face(region, face):
    return sum(((region >> int(s)) & 1) << j for j, s in enumerate(face))


def region_groups(orbit, reps, classes, faces):
    adj = plane_neighbours()
    m = np.arange(1 << 18, dtype=np.int32)
    parts = components(m, adj)
    for r in map(int, reps[1:]):
        flags = np.flatnonzero((r >> np.arange(9)) & 1)
        # Keep each possible reached region exactly once.
        valid = np.bitwise_or.reduce(parts[flags], axis=0) == m
        t = m[valid]
        bdry = (back_neighbours(t, adj) | r) & ~t
        d = (adj[r] | t) & (511 ^ r)
        op = np.bitwise_count(t) + r.bit_count()
        cl = np.bitwise_count(bdry) + np.bitwise_count(d)
        assert np.all(op + cl <= 27)
        region = (t << 9) | r
        exits = np.column_stack([classes[mask_on_face(region, f)]
                                 for f in faces]).astype(np.uint8)
        code = (partition(r, flags, parts[:, valid], adj) << 9) | d
        order = code.argsort()
        keys = code[order]
        cut = np.r_[0, np.flatnonzero(keys[1:] != keys[:-1])+1, len(keys)]
        stab = int(np.count_nonzero(orbit[:, r] == r))
        for lo, hi in zip(cut[:-1], cut[1:]):
            ix = order[lo:hi]
            key = int(keys[lo])
            cells = np.array([(key >> (9*i)) & 511 for i in range(1, 6)])
            cells = cells[cells != 0]
            outside = 511 ^ (r | (key & 511))
            entry = orbit[:, reps]
            hits = np.all((entry[:, :, None] & cells) != 0, axis=2)
            extra = np.bitwise_count(entry & outside)
            yield hits, extra, stab, exits[ix], op[ix], cl[ix]


def census():
    orbit, reps, classes, faces, action = face_geometry()
    rot = transform(action, 3)[:, :, None]*32 + transform(action, 2)[:, None, :]
    tag, mask, extra, stab, x, count = [], [], [], [], [], []
    for g, (h, e, s, y, a, b) in enumerate(region_groups(orbit, reps, classes, faces)):
        mask.append(h)
        extra.append(e)
        stab.append(s)
        x.append(y)
        count.append(a.astype(np.int32)*28 + b)
        bins = np.minimum(np.bitwise_count(reps[y]), 2)
        tag.append(g*BASE + bins.astype(np.int32) @ (3**np.arange(5, dtype=np.int32)))
    assert len(x) == 632 and sum(map(len, x)) == 11845806
    return (np.concatenate(x), np.concatenate(count), np.concatenate(tag),
            np.array(mask), np.array(extra), np.array(stab), rot)


def split_grid(grid, reference):
    """Refine the 243 classes by one permutation-invariant bit."""
    X, count, tag, mask, extra, stabilizer, rot = grid
    reps = face_geometry()[1]
    sizes = np.minimum(np.bitwise_count(reps), 2)
    centers = np.array([0, 300, 479], dtype=np.int64)
    score = 1000*reference - RATE*centers[sizes]
    assert np.max(np.abs(score)) <= 1000*RATE
    new = np.empty_like(tag)
    for j in range(0, len(tag), 65536):
        sl = slice(j, j+65536)
        high = score[X[sl]].sum(axis=1) > 0
        new[sl] = tag[sl] + BASE*((tag[sl]//BASE) + high)
    perm = np.concatenate((rot, rot + BASE*32), axis=1)
    return X, count, new, mask, extra, stabilizer, perm


def down(x):
    return x.numerator // x.denominator


def up(x):
    return -down(-x)


def totals(p, rates, grid):
    X, count, tag, mask, extra, stabilizer, rot = grid
    BINS = rot.shape[1]
    assert BINS in (243, 486)
    q = 1-p
    prob = [MASS*p**a*q**b for a in range(28) for b in range(28)]
    mass_hi = np.array([up(x) for x in prob], np.int64)
    mass_lo = np.array([down(x) for x in prob], np.int64)

    def histogram(k, w, start, n):
        # Nonnegative integer addition. A reached 2^53 could never decrease.
        a = np.bincount(k, weights=w, minlength=n)
        assert np.all(a < 1 << 53)
        raw[start:start+n, col] += a.astype(np.int64)

    raw = np.zeros((len(stabilizer)*BINS, 32), np.int64)
    block = 1 << 16
    for t in range(0, len(tag), block):
        sl = slice(t, t+block)
        code = count[sl]
        first = int(tag[t]//BINS)*BINS
        keys = tag[sl]-first
        n = int(keys.max())+1
        col = 0
        histogram(keys, mass_lo[code], first, n)
        val = np.empty((32, len(keys)), dtype=np.int64)
        val[0] = mass_hi[code]
        for j in range(5):
            factor = RATE - rates[X[sl, j]]
            a = val[:1 << j]
            target = val[1 << j:2 << j]
            # ceil(a*factor/RATE) without forming the full product
            target[:] = (a >> 18)*factor
            target += (((a & (RATE-1))*factor + RATE-1) >> 18)
        for col in range(1, 32):
            histogram(keys, val[col], first, n)
    assert np.all((raw >= 0) & (raw < MASS))
    raw = raw.reshape(len(stabilizer), -1)

    # Front multiplier rounded down for admitted mass, up for miss masses.
    w = np.zeros(mask.shape, dtype=np.int64)
    for s in (1, 2, 4, 8):
        rows = stabilizer == s
        assert np.all(np.isin(stabilizer, [1, 2, 4, 8]))
        base = np.array([up(FRONT*q**j/s) for j in range(10)], dtype=np.int64)
        w[rows] = mask[rows]*base[extra[rows]]
    # For exact multiples use the same value. Subtracting a unit on every
    # positive cell for the lower bound is conservative and keeps one big
    # matrix product per digit.
    h = w.transpose(1, 2, 0).reshape(-1, len(stabilizer)).astype(np.float64)
    assert len(stabilizer) < 1024 and w.max() <= FRONT
    result = np.zeros((102, BINS, 32), dtype=np.int64)
    # Deal with rotations a few rows at a time to limit peak memory.
    for j in range(0, 102, 17):
        H = h.reshape(8, 102, -1)[:, j:j+17].reshape(8*17, -1)
        carry = np.zeros((8*17, raw.shape[1]), np.int64)
        for digit in (0, 13, 26, 39):
            part = ((raw >> digit) & 8191).astype(np.float64)
            a = (H @ part).astype(np.int64)
            if digit == 0:
                a += FRONT-1
                a[:, ::32] -= FRONT-1
            if digit in (0, 13):
                carry = (carry+a) >> 13
            if digit == 26:
                carry = (carry+a) >> 4
            if digit == 39:
                carry += a << 9
        # The column with no requested faces is the lower bound on mass.
        # Rounding-up of H here is compensated by one unit per active term.
        lower = carry[:, ::32]
        nonzero = (H > 0).astype(np.float64)
        u = raw[:, ::32]
        hi = (nonzero @ (u >> 26).astype(np.float64)).astype(np.int64)
        lo = (nonzero @ (u & ((1 << 26)-1)).astype(np.float64)).astype(np.int64)
        lower -= ((hi << 26)+lo+FRONT-1) >> 30
        assert np.all((carry >= 0) & (carry <= MASS*2))
        for g in range(8):
            result[j:j+17] += carry[g*17:(g+1)*17][:, rot[g]]
    return result


def verify_link(p, q, rates, policy, grid):
    assert rates[0] == 0 and np.all((rates[1:] > 0) & (rates[1:] <= RATE))
    assert np.all((0 <= policy) & (policy <= ADMIT)) and not policy[:, 0].any()
    moments = totals(p, rates, grid)
    cuts = [(1-q)**s.bit_count() for s in range(32)]
    smallest, slack = F(1), F(1)
    for i in range(1, 102):
        assert np.max(moments[i]) <= MASS*2
        a = policy[i]
        m = moments[i]
        full = m[a == ADMIT].sum(axis=0).tolist()
        partial = np.flatnonzero((a > 0) & (a < ADMIT)).tolist()
        bounds = [total*ADMIT + sum(int(a[j])*int(m[j, h]) for j in partial)
                  for h, total in enumerate(full)]
        assert bounds[0]*RATE >= int(rates[i])*MASS*ADMIT
        smallest = min(smallest, F(bounds[0], ADMIT*MASS)-F(int(rates[i]), RATE))
        for s in range(1, 32):
            assert bounds[s] <= bounds[0]*cuts[s]
            slack = min(slack, (bounds[0]*cuts[s]-bounds[s])/(ADMIT*MASS))
    return smallest, slack


# Suggested rates and policies. Each parameter is in units of 1/100000.
STEPS = [
    (46300,
     b"eNrtXQtwFeUVPvmXxEBIQuIlL96vQHiGhEcgD5YKE3BaqtQatWghrTYDloGKbVEsoqhVCHWsKFURxQIOUKtYicKMVLTFaS2+"
     b"qAjU8rS0VnnoKGihdGfS4QK5ufs653/tvzM7/Nxs9uz57/n+7zvf3rsBAOiXnwI/r02BVdtS4KoPU+DKSgbHcxicHM3gi14M"
     b"XprJYOICBhtWMnh+XgpkFjDoWcRg3zQGry9hkLqewRrn58eWM8h/0nntHQYvv8ngyX8yyBrB4P6lDC57lsGduxlsf4/Bl18w"
     b"GOUc++XfGAw4wODvbSyYm2nBgh4WHLqYwWDn+G6NDOwdDHZ9wGBtigVNaxk85Pxe/iHn31wLqrMsaDPAgolPM/j8OQaLPmVw"
     b"9yfO9TnHv5BnQfF+BhOc49cUWHDgoDMusuBeZ08dZcHDzuunjzKY3tWCRX0suMk5X0aVBcOcfw/nWzB0uAXvxpyfVVtwZoQF"
     b"VZdb0OhcY22xBY+XWPCdcRYcd87VwzlX/VgLaq6w4GfO6+UTLHhuvAX3TbVgmjOeNMWCxd+24KMfOv8/6cypE2ttrQX7nXO+"
     b"9Q0LPptmwZaJFjzwPQv+VW/BY3Ms2DnXgm53WWA2s5nNbLib/f/d7edBj7nw9daPeXpWa9djt7JHYQ4vfD3o/Mg8hzbHObQF"
     b"zKEbLsLE4lkbJhZW/Vxyfb7JS/pjRGJZnlhTZloGy5Lga8PcGo3wJRrLOmpsnnNInVfz9sKJHG5zeO8VKVquGzzXw7rZA43G"
     b"NrGE1/yzsbYmLyV42faB5SCxbA/vV6Kx3/3863/gmv6taGyMuLzrEHuugswtxTl51byuuxxYbrguRorl1scGywbLumKZR18M"
     b"HOrQH+/P+G0J0RxS9LC8sMw7VsucHzqcSYrlN+cUGywrjeXkvNzzvSEGy5JgedxXNUDLy/HjVv2yq+ZYxtaQdpI6t100PB0v"
     b"P74oC70O1dfY4rH8l0faG42tBZaBCMvJY+19t8ZgWRIsHxnbzWCZFMvgAyNuseyQuHaLhcn1dgTzsjnPYbhYVV37SJYXbyzb"
     b"HjhFxXXeRsCUv1h1TzGNvOXE+09PZ0SQ81TlZf66d8SsThw1dvM4NrRciGdOnRf1ethwe28hen7F0os46g2DZRm50m+sUS9W"
     b"K6o3VI6VOO6N75cavlUOy6bm5cbXORq7c5bJy2DZ4EuDml94sq3JS2ssg49YdqhYD14bCxVrfF2VgDUKzLoRyR5WFh8bkOcZ"
     b"ONY/1r0huWo+bcZoCerfYM3wMs75J3+rBuTjSuC4RonlyoNNfYVogF31NWA0gPGxzx0vua1QO3zp6mP/6kih4VuDZV/jo3dV"
     b"GHxFcN14/f0ig2WFsTzz2iLDy4rw8vGGAsO30n7nEVrx2fzUTJDePFhNXr+3MsAcisiLwpvCuubgnsP58w8+r1mWvKKA5aB+"
     b"EQWWAXEO9b4nVb6gvZB7UiO79zA+vBLfecSuVffz1K7PQ64NOfKixlef0mFC9PxPlmQBP71hsBwcy2K9r3UFXYixbPrlIHHH"
     b"lWWaPljRZwTNSstUuOajobE3V16k5Rr1fGovIb2Dvhrb1hTLqnNlfN/QPdvkZZ4rEuI8QTzhlufpVJrmq05ObawKOId889L3"
     b"uSL+cH3H9jGS5SUrlrHqUFcfO9z5G5blgQpadONOns8iUP0+karel18shzkPrveFO4f884rNzyWt+SMZbYGX38XTc6DPSzSW"
     b"/XNN76tLA/AXJW8CxzoRU4eiePnlTUXcYi17q4Pxp5V9FgFPfIniFLXzWt6zo5A5nFFOe48je8dIg2XE92v7voHa8JdePnb8"
     b"/JduLdIyr9ixQtC7X5Z1C+KzJTtPGJ8kvu3ay5Jcp5dc3K4x8bZ1/gBo/f4gBMSE1+vh6Tm45cLzGL95RQnLdkj8itQbdDgN"
     b"FwsTy9R6o3nr+92YBDjVEctB1kwIgK9gnvAHO0rQveVxsTJiTgGkGgsTK0xePOqw+fWtnboZLEv7uS8vXInBBSJ5mZc+DBNL"
     b"Xl6+YVuG4WVteBnDDwl+/g7VGZJj2fucDJnaA9Tx9LB1SxgPREfvSwQvY3KlzTGWfFhWy59v3hbuqJCAT6OC5WR9rl9vOeh5"
     b"gvKyv/McebsAwul50XkBEpZ51SGPNSRKvEzFZWHOyU9j59dmktZh3/3ZoA5Xio5ldjG8bAMdLweN5e13WV17ovVQF17m4WO3"
     b"HFc2Zhte5u738uPlyf8dCGG40soeTdAvR4krDS+b7zyq4WOvq25D3Oslvv5Hpw1Hwpc+vGy+86g3L09ZOTQcvjZ2NbwsdSyz"
     b"q/0ZzubrOdbAXI8JpgGS/+7lqzJD9rB2wOu0Ax+z/KYhHPkLTCxl7gVg3ZMCJO/LKy78YfnRwjwifIn29HSo+ZZ5zXhxGOl6"
     b"SJ+X7D62LRGWbcDg5XPHB17rEXIOKXUpdY8sb7+8/JudjZ5XSGO7/5xGY587rptXo4TGrr6lJnB9bpg+SrKeF5DWkyj33dHS"
     b"2He+08vX+z7sht6gtsam9rFpNbY4vaGDxrY9cKWbxg6rRcVq7BszOwesDTk09s0fDtFGY687qtOz9XTX2F75i6cfZSOtGzz5"
     b"S4dYzePPL4txXDdszWLJqLGptChVD4ub16c/LvKV1+yDlaC2FtU1lhy8XBXrQqyxg2IWAL//io/rn0pXWmOr+bnK+Pn39TO6"
     b"OpoaG4jXXjG8rM53K3iuUe6xmk4NMrzMHbthuDgMlt3HrxTHP09yaIGfvwsjBy83Ds4G9Xo9nnpARZyGxTLGvSSR/XL4db7y"
     b"nhJJfbYL/KKGakG8bINMvBzt72QF8b707pdpnnHHj5ef6VNGGmvbb1IV782j2C9jYFAkf3kfT2IFaP1yU8fChLESv24Dbb9s"
     b"vGWjsZPxchgM8tTYWF6TCO8LIojl8HlV7AQw3pdXrwqjDuXW2K+9MgypDv1d8+mxWRHuKw0v4+Ult7dMrbE35ZRxi0WdV+Pk"
     b"Sm2wXH4y3fTRRmMT9N0qamxqHxuPK09V5EikN3TR2HZIje1Vi+rmY/OKJVZjb0gbBLx4ecyV5WfHeWuZ0djSfgchcayyr1P6"
     b"vVS613jLWLGGduqQ8JgtX2unIJYBjMam0aLFawq11NgrxhdqgGUd10PVfeywNS9WY2fM7i7ExzbPCOITa/2JSjDel/q8PGbP"
     b"ION9meeKGF6OyP1lcd4Xzj2pc8eDVlei1/x/9vcTxMsUWI4KL2NgUCR/tRzvPp4lGS9T+2wAKvtsvy7IVbx3MPek9OZl2n55"
     b"T+d00lhnDhaAyv2y+ayIHv2yb05ZmKF4v6y6jx1kDTf9cjSw7K828hqLlMDyoN+XaIpl1dcombDcmi4O08MGOQ9Ov+wXy3sG"
     b"d/RRG+LyeqT7GCE1nz+lP7fewUteH71RZLAsvfeFo6PSY1mEnCLS+6LuzXnUYcvxjI87kOa1eXM7MP1yNDQ2PZZNv4z5fm16"
     b"oh0YXjZYTrRfd2uOEli+j5WZftn0yxpjueV40uERmvIyaIDlluPFTRcbLJt+OeF448A8MP0yZs3T9sv3/DlGmlf57gKITr8c"
     b"1seGAOuGjVjzACv/WBqiPuPH7H01HcnH9uvf2ijXT/McBpt43eA5J9S5A2csJ6tJQKhDQK5522csm2jdwFrrgtXDM1fFCPg0"
     b"8XmWnmknGZZxNJt+GtsNyxjrJ3BYh0XUBm8sx8fD+/VO+Hr9tFxiHgHJsCwDP+qKZZCq5r387hsHeqNgefaiAQQ5Bl+7bp7T"
     b"TVONLTNORcyhN3z9dV6GBFyJXxvzt6YSaDYqH4BXL6wiL+vKufhYpqjnM2NSOda8+/k/qxspAZap8Y7FL7RYblrFBK1jqvKy"
     b"CvekxOCi8ZJC4ntSQecQ0yeUwSOSQbPp4H1h+1EU/BVcJ0xdUUFcJzi5rFjcgYAfcd6vV39UJahfVkW3yOh9idrcrifI++X2"
     b"u/HxbZeWhqwfL9eMnZeXWDbBHFLXoU285nvJyz3nrPQ8iecwGUd7yd3tuGT4Dfqe2iFjNY8/eSzl7PgH09NDYhmjVm3JYomo"
     b"Qxuql4V5BjKQ5pX1hz6KY9kLBt3vSc35RzshPlJ9bQmRrsNeo7B64cTH776jP8H5wx7jfe2l/6wIVu8s4l4AlY+N72+sLqmQ"
     b"2FsW5eHYAjEok/cVP+b+1DzQpxem9r7i47RlJcR+lyivEoSsG7cWpkmWF/W9GH5cgMfLPNc6flgOM4cTbulIjGVqTctzvZKt"
     b"DkXdJ8L3sX+RUczRq9fBx6ZcN6jrAQjWQ559ASiCZQqux1kbcwuHnh1/f3wOyKexKb0vuTRAa8ecWJ2LgB3MvFTshd2vufLu"
     b"Lkh6SQY/QQYupuAUan8DC8uUvGxzXqMS7x/PzOSoD2WuDX/H/+mJEYIwKBuWqbUftb8R329/O/73u7f8e5QEWOa5FlHglOda"
     b"wbMHkRHLXvtZrPtWPDQ2ln4Lo7GxdB11n8uTc92PSbt6JMra9buvYor079h6/vw6fCmvrSBe5olBav+Egk/FY7DrNW2JeRlA"
     b"jN8FxBikxfL/AEw3xzQ="),
    (44200,
     b"eNrtXQuQjtcZfvf77LIX7Lqt9ZfFLpa1LsvPrutRlWxNmmyk7jphjFyaRpDGJEYZSUfSxpQgDRF1GZJ2ttJEUxpGaRmRuIQh"
     b"0qI0qUuQiFRKTAz92u34M3y73+1933O+7z/fzBnf/M5/3nN5n/d93ufsAgCwPzsFckUKDN2SApVHUmBMFwNOpxpwvcSAp3MN"
     b"WDjegA3TDBi3yICsH6fA8UwDztQ3wPy+9edsA556xYCcx60+vzDgvRcMGPsXAyZuNeCtDw3o1tGAuXMNqFppwNl3DRi604C3"
     b"T1nftfpW7jFg0gEDvnfJ+u7X1t81NGFfXQM6WP3vnGXA7u0GFO81oPNFA0qXGTDa+t6Qgwb8AUyYfs2AF5ubcHCJ1Xe1Nc5H"
     b"BvzkmAF1rf5b6pgwab81V6v/mjQTcqzv9K1nwgyrDWlv/m+cU8etsbJM6NfYhMXWeOUdTRhh/flJqgnPtTXhtGHCm51MGFpo"
     b"wuf9Tbj+LwO+tPqW5Vrf727CP6yxxltjTe1iwglhQnPr81jchF+XmnDyLhPutN63VZjQ/tsmXB5tQt4ZA1b+11ZPE7pYY77U"
     b"x5rL3SYs72XCkXtMiFttzngTfjXJhDVTTNCPfvSjH9xH/L85/b3fPrd+7tTHbhxRQ0uGPUx8vqhXywD7o/IeCrY9pO9T07yo"
     b"fB5jHG2Lx1bi88UTOut1Kd8HbHJXFH2+9hhVcV+qb1uvV8Wk+GF0bek+mh/KjBvVzwc9GzOsq/r5fWbTiO2hthWWvPzI7Dr6"
     b"vHReVmoPZw3JY7NVabaLAJaFw3lhNSd/cOrj1Vb186PjRcR+6Ga91I3qvLi4aFSbxjImls+931RjWWNZESxz1MWysVz9Pm9w"
     b"EcMeUtSwGPEHZw9pcwpHPEz0q5o/UGM5ZFhOf3AAsn9qLNNhWbBh+YEGAJpjh41j3/4+E4pDklOSC8vTKnPYsKzr5fBhefu5"
     b"EuK8rLEcxrz8nREZEeTYbvUir/ENS3eCAH5IEZPt1zWrYxrxuqKm23Cdl4j4HtacUx5MNUIa57l07Khqy/Ytv1Guxk3o8jLF"
     b"3U1U+WEUbdnbLV3ULTLrunK56833hS+WaCwre+dr/37H0mYE9bKOG1jt7m1pOscScWzth2r6/Kejc6Vw7MzKphHiG9Tr0hxb"
     b"Y1ldnz85ppVeV2jupISPd6zzwuO9VXnltmO+cq5Ux6hAeprWk8PLsYHND2cs6R5CHVsFn4+qLd00x3a2df3dJppj+2gfkdxJ"
     b"2a9l0CRDY1RrXzW+L/+ih9axQ3L/tf6l3my2znYvjDCWo52Xpw7P1vhC/bksfFtrq/T9lM7LNdv63bNFOi+HJG60Pd2RzdZ9"
     b"F+MRrJcpHydfAEY/tLe19kbMk61hXesirYuzD1Yuln9e32wXmmcotofJgGX5OSU7loGcl2WuizZnZWbmRYjPJ8Y8ltv25vsb"
     b"u1tF4LzcYA1c3FuBy9wEPmI+fm3+5zlFIL9OwTnfsvlN2fC1bFQayOHz+Fgor5cT4TspJyy7GScctfmjqzK15qC8zibYbB17"
     b"PQd0vRxOjk2tH+6a0Z5tXY+dzdNxI0S2VnyZTYrlyRebseXlVZOij2XOdf17VZbGV4j0h/7v9Zbkh1j7/A1+2zM7wPicfbyt"
     b"a8v+eADtV5ZGrQLvtT+LvK7pUvT5Fw61DinH5seym/e5sRZIPk+rq7ScmEqwPyrkEXu7ZoXBhuU7/pm4X15QvwjCl4s1ljk4"
     b"26GxKWy2xp9oRWprzm8aRcQPefn2upNdIqxj22GbE8v2/QfP7hDquKFrWH92Bz3dJkJYUyEvaz/0Yyu/rE4k17VxcKn2DaXv"
     b"1zSWw2arON5byrrOXGmpzysglg+3LgEejh2Gx825eBnHfv/nbhpw831s93zHPSxanFLLPN2sxWmOXscRtYwTxDf83hcIF+cl"
     b"XJ6p05wFQR8IsIcy6mXZ2AyCX6dzx9H3JozsZ2tr+msdQ4JlgYQvKj+s/vznUECMU/C49iDr4saycOFjGHFVEGDQeQ+rqgqI"
     b"9PnqZ0ong9h/guwzlh/6H3dwTjHj/oDCWPbKYVTAcpA9DII1rLzsbQ+vjswkwKkKfshRV94+58JYFuMeCkjevOxnDwUCvtxi"
     b"Ofi72SbF0x7uXpDPgGW5us0741qwcWyaPYxqCyOWg2mVqdMLyPIytR9WvN2KEcuCOW5QalbJguUw5ErB2Md/3Dj/UH1iu0H6"
     b"YMXGIPuM5RvOLW9nI+K4BEDJf3ixjM9p+xaUKsWx6f2QwhYtx+42vo+ndTXb2hwp71NgEIjxFfa87O29w72J34WZPDmVFCM9"
     b"NuUz4osC74LR91Tg8AC0edDb/n93dYxxHyiwjGXXeQ+3CxPJz3HizBvn0zyt6+CkbAV8Poy2ZMWQRHt/1ABdL5PVXMCYB4E0"
     b"RlH8/rJ4spfv+Ys23X2vcdD2rIjGjWTQvvjyMt4c8LG88PNix/mcfyQ7QrlS40v/e1/OT+N9LWq5x6np8YrH27+75oflhLo6"
     b"h36Iw0WbX+iPFCfx+Ya8GBIF7etWn68NX8ITdrz2WT83VoMtPxwbHMbyhpelj6YQYxkLL5wakWq2IIS4xtTnvWDZK0694euh"
     b"EYUBcrHwOGfn/by3cABBXqbwKxW0cWDEMo6tM8UtGPAVbY5dO9boODatzgZwen2RJCwE8UMsDkw9PlaM8s/NBnxaFgqOXf9A"
     b"C+kc2zm3c2OZ+i5AZY5Ny7e3n4srxrGBMcaqwLHdjBME78LFOH7XRcXfgtwF+MfRhOvNJNXOFP6Pc0ZHPx4oab342J/6y+6g"
     b"NseuthnvlCdJ4/X2vjGvgcd6WRD7AKf+Yz/OxefTJNUF1HFJFZ4cPC8v2FxCoH0B490NDpY3VGaD33qZJuZg5VyK/rKwnAy4"
     b"9o/lzzalENTL3nz+0if1CDQQLP3ETYyScz9ipBd56v/kGM6YEJa6lbMG56iXeTh2TfPfuq6D9LwcRMfG4vb0v//lP1dOu1HC"
     b"mJcptEpZWiIkFZblYRMDXwCzTuQy3vXIiv+CLW7gxTpZHMD/2c3s0M728zEHy5F0bK93SVj1Mi1mzzXMR/ANIPIlrhqBSo+i"
     b"5hv2rfCDlophmaN28IJl4RHLWBqRAJX0Me9Yxslfe1akKJtHVPu9m5Ht8zzZrdgaV0yX9muLKlfav4/5bXtJPMr5fVS9DiCn"
     b"hqWu62X5IcUeUmvm9v1X7OqbBFjmjL2cPNa5fTUvnYADCwX6yNdyHz4SUwDLYbnPCoJl/Nh7rSKdmGM7z3PQgQzb/rG8ZsTY"
     b"5KxhOXXXMOZlUBiznFim1nMo9MnE52+Vlvj+7l//WF/6nVEYNVv6+wjafL1750CQw5cosOzczr1ZjjS+WhybRmdWoYa17995"
     b"eblieRlLz082jo2DqUPzG9l+XrYjVzF9CYC2/gKg5a4U+dT/endlxYnzLF8uVg/XAM4/f4jPsY+OaCDpTsr+/cLepozzoeBg"
     b"AHx8mFPHpp6P85iv9mgeEozLuZNSOQ9e2hUDOfzQ2db9VSXAp9Vw5ix7W/t29FBA+xJJgGX/vj18S47t5zufL5Cks9GuV56m"
     b"h++HBenlkji8nBj1t40tIXnzsiDAlywsezuvpwrbEM8BSwsCJJ8EBbBMsQ/O6/pZuyaK1jKY2he1j9Fy+wbDsnyv6+9L0wji"
     b"D7UmD8RzlpOXV3wYB7U4gGpYVuG8OHO3c3viVI6UO6mXzw4A/DwrpOS4MObleTfCeCeFr7W2eSwXaPWuZKiXgRjL1DkdJ/Y+"
     b"MTKTWPvCz9Grr/QhwjLcguWacA1wV3ozBFwAgw/L4IeAyIc5Na6w18vUWop9W/lMS1AvL7vHMk7srRnLDywtJMay/fs7Q5sg"
     b"5DhMLKvE2WTq5xRYptYZVMFyTQ+m1g0S9WfKMYNqDtQ1TqKtGd6OtI5eWtnJts8PyhqE5K5KRADLfvOykOTz1FzLS54FuPpV"
     b"LtBqMtQ1nf3421/LBRkcu9+pXox6HQBf7UAZW7Byrru5mYcHEudiPh2b5v5Ifu7Gqpefadgf1M2/KugSKtxJ+cfy/tZ5krAM"
     b"xFgGCIf2xYflcP7cl7OtGYVmCO+ksPVe7rsbrHN08Xn/Joz1vghJ7kh8d+2etgr4hiD2sTDmZeq7AM4cipOzDp6MMfINOfdN"
     b"xYe9/bv696xvKonnJCOWsXVsP7YodC3woJlj+BIwxC6Kmp1Pw8kqLUGJ8/kbyhXAl6wYgqVjAwG+qPL47bZ2jyojzPXAcKay"
     b"ahBZOZF6DtT1jv8xV63LCpgr/d5JAeDzeeo9x8mJvTcXMOqH8mter2PGB6YqoCXKwjK3pmGHZa95xxsX/bhfW8XqFIyciLU/"
     b"MvMyTkwozuhEVDepH9vlc3Vg9jFZtigwguNLizNAQvyRGTNVyI9ydIMg7afDOhPwXnydp96zvULIo2TFcGqt3n/sGtc3jbhe"
     b"BgVwylkfecvLA69+SwGfB8Z9BuK5+Z9zn9HdGPOLUCD+hJ1LC6WwzKmRDvuiRFI85PQNwRh/VMBaos3e0VXS2qm1dOfvDn41"
     b"Dny8vTbtS9ZTPZ/pTTo69sG7/8KM/05zFi7/3s27m/0BhzhNsYeJNn1JWkA/pI5dsnyDuva/fU0PF8R9rN2Nz3gZJ+g+Y/tG"
     b"UJ93OlPMdQXBL8ZZCEYsY8V5/7lyw8RGSLYE8h4CIgYTLfVSA9u533+qHLA1NJoamQLL1Ho7Flfn0Ov87c+Cnj2J/UEosD9B"
     b"6mWKOKzamN76xxblk87n6PUuxDoVlk9yauMUNTLWPAVBHMaYMxDhwr5PxbZy4j0B5pwigyfI0rH9z/PU3HrEfImjJqXTDHnz"
     b"Mk7cvjannDEGUt9NUI8jFMhl+Hmt98vtgK+O4MSUkDQfGXp1zfNdVtqQ4O6AKydyabBc3FgWz+TQvvzN87Mm7Ym5ELZ+6Fb7"
     b"8qvX8XIAvpwLIC/PJtqwBXUZ+R51ncLJQyjqbtr8PnlQrwB+SF1ryOFRX18vRZnDlDW9k4CHy5onRd1KXS/L0rGpuUGiT6PH"
     b"7f+vgZmXMyTxKFk8QVYco9ZyhaT4QK0V4MST42NyiObjhmP7xbsbjk3rh5ueK2K68wIG/xGK5QJZd0AUMZnCLn4c+NPmHsR3"
     b"UoIAI6rVd7K0NW/zXz+9LmM+de6zd55qmJJ1t0Wrn/8HPWl0Mw=="),
    (43100,
     b"eNrtXQtwFtUVPrlLeCQmkJBAngJJfkKCSUjIOzxWq9Zx2tqxylC0UaEFrQIWlVJLqaLiqygIUgVRhqE6DlJwAGHAWgs1ImIR"
     b"BQsSGUEYOlQrRZzK0/5TOrMZ2Pz/7t5zzr27/+7Mnezsf/c+zj3f/c757p8EAGBZWhK0DkuCwvVJsG1nErSXCvj02yS4P/rz"
     b"qgwBM34s4I7bBbz6uID1k5OgLVnA1m4Csr8vYOo0AavnC3g7+nnuwwJKHouWDQLq1gkYsV3ApiIB4rcCdj8j4Lm/COj2RrTe"
     b"JwJumyXg9GYBSe8IeOiIgF3HBFR2NWBTkoBlMwTsnSpgzkYBO/8qYOJhAXfOE7ChXUD7VgFv/UfAU18JaO1pQM7c6GcLBXyw"
     b"W8A3HwpYFa3/5ikByVsETI7WX3pGwMvRd2q/FXBXtBwqMP7XzpiPBNQYBmSnGLAs2t77/QyYEP35j9MChuYa8OUJAZcPMOBo"
     b"ngFX1RpQHx3ju9G6XdIN2F0aLdG2oNCAb0oMGNJgwKE0A54cbEBxmQEZ3zFgY/T+5AgD7mo04Mw1BtyzT8Avo++nRJ/vjLZ5"
     b"cogBky43IK3CgLNXGHBDtNw9yoCZNxgwfrwB4RVe4RVeuJf5/xLvc691zn8er45dO2YnJRFsaD1/6kCjhH10tqHJZkP6OmDj"
     b"79R9mWFfCHXGlfVk6+vUokggbUg/rxDL+H3F5uWPvxiENB5gXNOg9hXW0T22Gd7tIoUxNo8Nk3anM8wrqDYM+/ILL18xo3vg"
     b"1+v+1uSQl30UY89vioRYdlXHjDMvrBLPbp3XeeDdQR764vJ5J/OlLlTrxRWLBrWEWI59H2L5/DJxUWmIZV9gmfrSAct0Nvy8"
     b"TjDksJzz4rdhx/ZTS8sJOYVjXqZCGyYOlpft6MpgwxDLMlh+eWwTMS9zYjmMsan8MHlWhNQPaW2YGFh+5rM0RiyH+bJfsdzx"
     b"PuPxkhDLGmKZPl+26g1cYwQAy6YDP8TSiDDalKlv/3zCxHzPNmxYkY40R9CYR/yeSwY1rnaH5dbVw3y6z3Pp2EE9J7Iv03Mq"
     b"ElAj9juWL/T5bDE8AFj2c19BzfsgAXhTLyzP33WJ7/G19uMs5DGE+0ZY9MJy+/aRIVeG+IpbNt6VFsh89qt13QOD5VvvECG+"
     b"QizHLU17sgKJ5b9FeiWYju1/fK27vwF1PG13dk0o7SuMsf2M5aBxZahjy5SGo8khbgJ3vozlb4DutzXP5SCd+eLHhzvnD5Sw"
     b"g32d1n7lbHvFtFtawpxIsuz+UXXIy4h9tffuEvqhlj6vJp6py8lOqDMpuTXVyw/nT2wO8aX597Lqbs4IY+eQl13djzkWCbGc"
     b"4Lzc9YncAGCZ87JbKzV5a8fnD15U6DmvX7QnzcHYAcmHZeoAAaZAyd7bsdzbkqXIzhT7EvgQy+o55abN2JoeIOJIp5jN/VyW"
     b"rc7TOLbnXCP78d/4TiEDlmPlzvG0bnDITU6xTKGf4/vGdWtzJPYonH174dQyV/bcsSNF2xzZyf2dfyxE6evajFTluMbdo9xg"
     b"2Uk7iZWbz1wvElhzwC97sxp9Hs+o0gQSN8am0A8bXygMsRz2Fbf9yNJqUiyfGj0g5GWfngWkFfQN8eUjff7R4gJFfggodmjO"
     b"7YZkT6xcW1U+LqO9+E9fbfteDooNu711sWZ6mm7xvwyW3ZWaDdbvyq28HZCwAIChpcjNURWWQTMs29e5cmg5+IOX+cqZysFK"
     b"sLzrvR6KfB5rLdzhvTjbL1i2SsX2XPCfVoPjGx9Nr/cdllXleq/tK0Oxw4EtvTTLifxx5uWkr+Eb8xVhjbb9XVV9IYi8rMd3"
     b"OP3i8+548Mrl3n1me146JJJuE1Tta1R7RUBsCAmxXpx9XTuvjFYLfXCEknlVPl8U+oa2ffnxcmIrr+14yWHPXfWHc2O072QM"
     b"sT730o4Zox0Z35DXLr6sKgLv3y0EB2N2Oi837YAEvjhibP5r5ZYMSZ93sgde+O6olCRX++eceZke+nKDQVMRlp3mIF7xC5J+"
     b"iIFTU3JeGBjE2hO82hAc7ocye6ZVZ01ZLwn/cTeetScqiXT1c1f1vzJd+oZMnfhznzM5jcAPKXJAGXwB+IOXZc41wBdY9taX"
     b"Nyxjado3L7Lff/YsLJbwDXws4+/zlGcBGPPyjuV/l6Yw8jIFR8tg2euY8XIuvHsTZd+49+WBDH6IYTfv+v+qxyj0Xk4sU8e6"
     b"Mn1ZdcwdtRrE2N6xvGTgSKS8jBrvKjklETRYynxZVbHGdPKlJML2gcjPqfICDD7Cn9eufRlI+49J8C5nfRPwYy0sm2D5sHeb"
     b"TD1QQBRjmw5yNNzYteLvNcwxsIqYnDpO04GXrfuxt1cQ90tbtk3pC/pxuWpepsCgqQjv7nzv6hHFjLxMnTvjtFm/fzjjvEwC"
     b"/+HQrHCx/PPUAoXakQ761YX3rTX9Pfvh9XdYf9vz9QkZPvEHinjeH7ysZ46NzcvUuQZfvlz5sCCNVyf9rqvG+bJVZ0B6I3HO"
     b"q0PuoG++TM3LP1zSm4D7OPnaZGzT/nnTulpF6+53HVs9P349NjUAvMx/PdmQGeMcB+KcUTjF44Xv3vZkIwrGf3/UQIptVPEL"
     b"xb6Br28ceGVYgOJtFed64AgXsTHorc6AMwOtj6urJDnXyXhi2/bm/JEu/FCuL5qYh/OciDrnAtBLN8DCLyjCslvs2Pc1bUeE"
     b"FIPynO5lLUDSD3XjaPt2RqdkEo9BlQ3t69yyf4BP8gVdLifjweBliljRwnJ+nwri3BzL57Ha58QvEK6ds3J6bBHoq491xste"
     b"OE4+xm778OI4+KPCMoYfgmSbWO/qkA/qHGNzni/QrvvioiGMMbZ9nVPH+8cYvwwXY8Tq3nkZT1d3t+5tn/fRjMdx9oRXT/Yl"
     b"0BxM4Iud8MuKn9VpEmPH5q8Xluag+Myq9y4iyJHd5suqsOAXzUeV9ovTztjBQsP1wo6xncSiuuml7t79w7PW3/I6eFNvB+2p"
     b"0W3U/b4kdW5OvSd476tlca1CTY8zxj738+qzJUxcyamrgFSbl0zL1gBTOmjmuvWLH+fsP5wC9LysNsbO3FMPavIgQOgLMzf3"
     b"o7ZsMvalQ7xNuzeWpbf4Assr1jQSYJPCT+zvt86rltCxqc9c4tthVnoJIw9irSlnvE2r87/5WSXRXoEdY3vPlxcVVxGcEeDv"
     b"A5Une0pgmTqm5cQOhQZOHc9Q6xK0Pvl0ZhWB9uW2jikRi5o+qE+vYx9c3l+RZuXO3748nqWZ9uWdo68vHaqEu3n/FoFVmn7T"
     b"w9W7BxaXAX7MHL/On5YMtX2et6BQEX9x8iNFbOwXHZvz3IR6XSiwrEpXURVz2pfdKzOJc2FVdfx9JpWbnK1IB1BVEg3LtPP6"
     b"xYuZbPqV23YemdYroFimiIVUYJAby5z8qEpL8T6e4rwqRbk8tT29t//GF6q0Sh36wrenHrxMqy3roJEW/yBfOS+XllD8TiKn"
     b"1g0ajNm+nD6URoxlLF6m5jXrPnU2NZbV8DIvz9rfX1oXIeYvf+TLFNrXviPUMTkwYhnHVgt6pTJi2SqPLuxKgGvO/VmVtow/"
     b"r6uyW7Q9h/J3X6AFf628tJyUy16rLleUO1DE2Jy6hB9jbJNxzDjj2fxiJajRvryvxXV764ljYHfvHvhJmsYxNgUvm2x9Zbw/"
     b"nGA/xMdy/pp0Yg1fB17GsjknX5jEc9GXl185kkeqfT00Opt4XtT7G8Va66Zjc/KO/X3BI80obWYdtv/fRmNrMhXNkUIT5szf"
     b"O+g/WT2JuV4H7UsV7+iQL+t2JmVfZ++UfujzurtPOajnZWq/0iFfDiovU2OZ73yqY7nvu+WMvGaVy17qwsgdnDk4p5Yev05F"
     b"Xb5mvGwqWkcqLMN5WO6MowEJ4yDpn/j79tVTmjzbcMnsIkVnAdRaFmjm/9Tau6p9Q2csmxJYpl3fFX9uQF/HjKnpDuxj+hDL"
     b"JqNvBxXL+PZM6vT/XDu9vGJZB82cIt+3yogpAwj2KIoYmFrn8UtOwWlnfJ8szcpxycux6sraEIjWDoj3Z4g7r7dGZWmsAVKc"
     b"ldBqy7/qk+2qndkQ8YVm/sm6kUCXv3Dr2Jw6JAXvU8+LGl8UXEbLy10G2v8/+mu+SFa0R3HmHfqeSe3IGEwc+1FrUFjxgP+w"
     b"vO5gkxIsb0jpr8GZVCJg2d16zf20jhh31G3aP4/U1LHZcPnXGYyxsVX/6QVFxHsL9d6oW2yjM5bj3/f4sEkRL/Plrc0zm4l1"
     b"AI4zjgufpw0r1Ez7wtIBqHnc3XiuW5AreSYVT8eWxUWs9rF94ML2xz+B9b/GqPV5HfxNh9xElc6vSvd2Z8Mbz1Z14vNmnLMn"
     b"QPAxQNgTvOxRHDgC+GC24bmdZ19vBvzc2WT0MR1iD774RF07Vlk/rtrBmRSAv7/3hdPmikczXeYpicY7nGcKFPsJ9VrgY/m+"
     b"try4/LV3bQ8HvIzhY4DoGzg2bKtMRfAH8JFvcHINgF6xrqp3AX2tJ+wbZOuHTaMijDxoMnITEHAE5z7PqX0BY32OPIv/rKp9"
     b"9BDFawGIvkrh82rOmHSI8+n3B6vcOrOaLV46NibZh/oeNQdRxL3UGLG/X1RSoNmZFIV2xJkPcmpZ1v3bmxoZz6Q4+ZdzP/Ha"
     b"DiDiwlSEHZN4DNQxNn5uOPeNLkAbn4OiOpz25Fx3q4ypKZA8u+G5Hri8Ksb5VGeX273F65mUKdlXZ/1SzCue/eLt05g2NBFt"
     b"SJ2nyM/rs1ODHI4HHKwBFr+fuyZ3b4mhY4ODMxc3dezttrS61qXvufON7EndGbDsdU1l+jIl+jIJ2gGkvqjiKCe+iu0bFHpd"
     b"PBuCh/GACwxi+gZWviPbptd9zL4srm9RdO5DHd9i+bwJfHqUO5+8dEmh4tyTSse2v//psghbX/Q6pA4aNefZgbs6247naqZH"
     b"UduNU2vC0rFNYnyZxPakXnerXPl8LWPMwHk+QsH7JmOb+Bg/dKSP4pgTyPfnjs+3/VOVjk3Ny6DIl3TAtcnEO+pwysvd9u8u"
     b"P9qgiY7tNQYARXzhBstAdG5iPT8xfTDgxzkm6MV3qjQBHKy9eCId1MUVXrUvJzp2rD65chkKjrPue3+agpSnUOhOeulC9N+9"
     b"obCbuzZH3BMBFboEHldS444ix8QZQ/6UZqDNc1XFsaq4FYAvN8fxjRuTUxnHbyJh2e/5pg5akw66EyeuqW2Iv3ajW+3/bu24"
     b"rL7E6y5rc+gkXrbDOwYWnO0bM4710uzcJ16/QIRlVZo2dWxsKtqXOPHlfZw5RhGBjs2Zs6iKyTkxBZrs4UHkbquc+HU6cf5u"
     b"Xw621SvRGP8LD+x6ZQ=="),
    (42600,
     b"eNrtXAlwVtUVPv97SSZggmQrCYQQErJAgCyyJYbk1uK41roMS4prLXS0VUQgjgsV1EqxtnVU1KqoiFqxKtYiYl2GgkKrUEeK"
     b"rVSlC7ggVkSLSqzYf8bO/BZf8rbznXvfn/dm7vDmz/3vcu75vnPOdxOIiK5OJOjq+gR13pegTesSNK/Qouo9CVpYZNERHydo"
     b"9SSLtk2xaHanRYeelqCn9yXoio8SdFyLRVkzLdq/0KK90yzKn2fRrT+wKHG3RUNvt+jm31o0Otuin5xlUfGlFg1abtEHyyxa"
     b"scGijHMsmnGvRZc/YNFDL1j05J8suniXRT98K0G3nmnRUR0WLU6O8Y9kn9LfJ8dNjr3s6eT8D1p03SsWXbjVoqb3Leozx6I5"
     b"l1n0yBMW3bXKojeT/Y96LbmWFcnPk/1P35787q8sWvo3i4b8PTnHZxY9mvx8weMWfbQjuZZ3knMmx7uKbJqU/PfPr1vUv8ui"
     b"X//VoncTNj3zadIWRTadklzjit3Jsd6zaHm2TR8mx6IDFj2badO4Yptak58X5ti0s49N/6y06bTk+5YhNs0qsamk0abHn7Fo"
     b"SXKuKYfYNCE55sI8m+qqbDoh16Yl1TYVJNvs8TbNbbXp4aNsip/4iZ/44X3U/5rbz4P2Ofhztz5O46huWm+wYerzG1ZmhbCP"
     b"yTZUYjbE9yEHf0fPpeK5GPos3pslNtdJa7PT0ob4fenD8jcrKtIUX+i4HHMUl69ecf34NMKXNJZlnhnbMjXm2JI2RO8rXW0Y"
     b"zxVmrr5LyGGe2IZRiF/oubbOGJqWNkzXfR2ce+bcWeKyniBzKQ/7Ugzt4P14+TzoGqTPy8/niEagMaVy0XRtPWlflDZYvu6T"
     b"6hjLMZZ7GZbRjxuWEf7m/H6Wynb8/NSlbYFteNyKQoEaFsmBOucKyocUgg9NsCHFWGa04c6Hy0E2jLEcBsvr78kHx2X0vkzJ"
     b"sVH5oRlYvnQ9GRBTVMRjioqgDfXXJgMWlcRYZvDDX3zazuyfMZZRWO6sGxTHZd/n5VWPCqsRcXCj+xqyfmn7nFdyX2HsQKRH"
     b"vyLwXBTYPvO+m8XuP+bFdASWo8TzPcVHvvVs3puXptpyVHw4bt3rLci7m3TND9NxLuc26/yieF8xlsViZU/jtFySDcy1Yt7g"
     b"nPfe5yfE8TZAjq2m1cR+GNGYgt+XStPz0lM7dHUVQLG8uD0R4yvGcnxeAu2lyjrDdGyEDfE6W/kZdmR1gKHP94+1r7hFRMeW"
     b"4I0oa3qptnN3TozluEU8Lrv335A1MPC8fYqGB97XhvdLQtRlJMgbwftfdXyNpryXy576NT19WE7Xmsj5fVLBmMDz7v7cpvSs"
     b"9fTM1XHTxDTa15f85IpMA7CsPxe96JZmKK7bHqg12Df0Y/nEk3MN2xePH04+ZkQvyLHTKy6/vL5VQ+0Q671B5p23YjilY1yO"
     b"+t8vT2/JY+IN9/57puYBajHywIdo3V7X3Sh6XkldlL+2/c3npUw2DOsbMs+6VzKMygHOHl4QQSybjDX+8Tt2FYtx131dmQbw"
     b"ISeWu8MaedC6yWV+Lp+XrNPd+095qijEvR7Peo49pwHgM859Nh8oi4iO7W+u8rv6ao8vF51bR3w5thSWCcxXPJww6mj3vxkv"
     b"L2sJgWU0t/PzRukU2zAs89hw3ylWxPUH6cecHPuSYaOZtS+icw/UhMBLrLPp/z0ic3S2TX3HguOyl3HcfX7ktRlp44dtqrHX"
     b"3QX0Lt6Qm+uOm/uD76S4OBPxuXOf/NomYc1BSusgqN24cvt7l2YQd000alGVmP9gciqpcQjOV/MXpnRCe5sNvifiz9/eWDJe"
     b"kKOUYX5ogr7hby/rB5QCOI0Hg395sc4wLPuz/40f67jz/f/31a+2svPVxE054HxGgcfhr/Uwv2eOzXuHPe2vPv3s9uI0isv+"
     b"1rBuQ3/wHZMSxBRXnOWKp3JYtvISWmrYzQ/lCWr+6EZgLKM5hNISyzPHlGqPXws7+4Fjgbl61Df6VgL0CtKEa3Rc5s+1nugq"
     b"AsQ1/XH54n8XBt7XjHNrBflQRRDLUbzXc27Tfo76f0Wi+Hg5F45xvPL8F8/pSw/tYXwva+jp50HGUT2ME8Y3EDmSl/G7s0t3"
     b"e+95nBUDKjzuPQzPEDNPkFFYLl6Q5bjPqxe1h8Rv0LMIq8UFxanOPl5wx+HPqTbmvIyQ2PlqnwMNbT6xE4Y3guQACDx7nYsE"
     b"ONN5nGMGVYbAYBB+/ur7RcuaQmLZnLjT3bn/a00D1Ibh4pdpdg6rSfLyYVSwzBtPOcZxbh1dtY5znfBc6u/ZP9o0jAmDYc6C"
     b"2zeQmkOwfR17WTM4LivCxmUuvQiNZfKps0Xjfd2ccse9d545ARAvOGNfeG1z+vNNxK9NofMW0zQ39zW8sPswMJbD1Ph+sazE"
     b"sPn263nEkwMEz3v5/FDS95C1nok2RGhWzu36kraA4xMbb+PvO7j6c+nYivj08PD4+uPIOsDZ+dvX15oaAGfExTloO+jiEETe"
     b"677+H63MZ8IUOo4jfAa9BkkfRnOg/nOZ3KcNYEMkP6BqWLk82QQcXbO9CrA29HdjLHttN+wfBc5LTYjL/s5l0uSWSPPGt85o"
     b"AXM1IhdVgnP5W88HHTmR2FfbNRMMwy9XvazA3M7Fq6k+1982EBpf6rNztdfL+L914tnX/c+M0FQvK9JfL+uKy/z+sOFnhzh+"
     b"3txeSNGrlxGaDDpWorFMpF/74sfRmmsHate3Tft97KZdQ3u4g6Ae7ijC3RPt/rEFzL0pJFdw1Y9KE+dIci86x3Z+3zwHwZ8o"
     b"LCsXfCkP2KHAfTZOLe5hPr/24RjHj6+isIzQc3jWsHh1haCehqgxJfMo/hh9y90FxmLZ231/cCzXL+8TQSyjax/EGnoDlnX1"
     b"SbXXFpVrz7F7xrWXPn5ybHSumMLy1rkjCFubo+M+D9aOnNHXdfz3xo4U3Jcu+0vzgJ+4HCbmuvdZsKwhRFwOg+XelmOna1yW"
     b"xLv++4WKIwcwYVkFxvLUhsE+c2yuuMwVK71oX1x+4j7OW5mlpF8rdh5zy/4mMMbR2rtp9bJXDErk0t3j66qGAdrzQy/vE+sO"
     b"D4Fl9N0E2mcUmDf4842dq6oIm7eYiGWOHNvtLLofp+hORL2J1qC85NiI2BHFHDLVumoqA5/XJ9sLiD/nl8QpqiaSwfKWtaVM"
     b"dSUCyxx6iClYRuQz/sYpPTmHfZ0zt7ULagKK9GgOYTncnBxb3+8ecMxFIA5B1w6m6VFc8/qba+U7fUhO63Nfz9p+EyhcXDYJ"
     b"y1hNo2DbGGZcSGDZeY/jGvtStPN5XbzHwz+LTiwH21NXvSzp8877Gv6dhJZ6uXPeKE31ghy+/lNTb1hcxvIk/t7Q39oGl7T6"
     b"xLLygFPloV7mqiudbfLillIWW51f385wFmFrB8QdjWlzSe5FETZnQNTm/sb/fsd4Jj9E+wkiD+T3pY1TRxI2n1RgTClADDIB"
     b"4/5suGl0JemJ9dxcQYw+r6u2kpw31U7KHwLOmRVhc2x/Z9d+diVFI16TYTbk4lU0lnli0PDpmSCtXne+akJc1hVTnD/fMbuy"
     b"l2E5KnGZZ49PrWwV1IskNSUJDVOHDuz8vnr+WE3alwlcGvW4jNYcooHlgedka8qxdWkdwX11zYJag+OynB3MiMs8mK16s94w"
     b"/0fXsCT4XbQe5dzaH2kV5Cj31mTnstv/mFnlgjUgAss8Z3F8VrFh+o/JNay/PtN35BA2n+fJIfvfXCeGZX13UlxrNkH7MutO"
     b"atr4ArDPUMR5Q1JnNlnHdm4LGg+JRL28Z10l6ckJsfc4j/202YC1IbCJ5n/nMbtyszTp+frj8riJdRGPy7q43TTtqxuuPmy0"
     b"wfGLv74u+15Nr43LstwSBsuSeEHMZZr2RVowfvlmG1AvpNodhQUGxGV0HRS8f8bA/LhejvzfL5uns62vbNByXnOr+0U8LqPv"
     b"j7D1snm1JL+Pbbf7se/x3ZOrBPGCuG9SYCxI2iEq9g/eJpfnU7i/efSThxPx1OZKLH5tP66O4eyIMV4j/MT5u9X7+zPhGsEz"
     b"iPqLwGeBzqtJEMvKYCzz8/Cpg6oFsYzyAamaSBmAZV28ynPWVw4o84jl7h4/ebjb+k2szTns721f3/5dMcnlq3K5jd/1VG4t"
     b"E6yXg9uwcO9gw/IBRcHjsvIZdxC1uQl3N+61Q3Fzs6Amk3rfd0GTAfq/exsxrMYA7jVBM1dADu8dOvaVsxrZz+6O9nZN91O6"
     b"8kO0zmayjq3LhpI6tr/2yPyEFiybkctJxh0Taj3n/svnVvQyLKu0wXJGVa1g/DItp5LcCxqPRNjYrQfLfzg7QzMGuXyPQLZ1"
     b"f79vV7VhNRE2Vl651hasNSTvhpTBHKjE7HzX7EGaYrRfHTvsWfQ0vqKmt2oZcyRi0Nn88DwJxFl0zSWZ26BrHy4cIbiUB8vl"
     b"i8u68Xm3uxUSxlfYO5egWCYwlnniwv1j6wG+KqcJPLkwl/TUQbrwiOYEL3dSYfLwMLU5Oi/iji9EsrEM4Uup9uyaVu33Drp4"
     b"Bq99Bf/uw40JD1j2G5eD2qT7cV5ak6dJl+bow5lvmMADkvm/v3n3dAwhrDYiqRVw5QySd1KSMRc9rzLA5xG5NFpvDI7f8zrH"
     b"GJDT6q+Rv9ymvlHvIT9UmviNDMMgdj37jxwH0Hmc+5SVlwPiphLkcwJjWTKO+LPz2y9lC8Zl971P2tFicP2FwBEX9tH6FULH"
     b"Njm3J9Id02+blAfkSSJ9+ZUunAZ/39SY5drnsY4KTXkCQqvRhREibG4gGZfRtbaux013I4Z7pWDfXbQqI8D5fvHc/fUSpn0p"
     b"j/uibvRzNzv79Q0ERrycF4oH/Ng/bIwjZhyTRywrF9/wM06QPsrjz4Psiy/uv3xBP1/7qnyu1ue+VMh9hcFveD7Ec6+EDblq"
     b"Ij8cFZZbuoshHDglwdocqz+EOy8V4kx11TsIG5Im3vC3ziOm14Nx595qVhUy1cvousC5/ws3HmbsnYgMryLtT4JrljwXSc0c"
     b"XQunxnn16NzAWL5lc5uxWpN577o4hDPP1M1RpulRunIe5/4Xzh8VGMvDnm2OdezIzqXANuc/u405wyOiY0vG7rD70qVf67Yn"
     b"d4wj0XM8/LRxhnEsmh8QWgfPdyvuKWavl3m0yp60L7+ap/KgfaF51X2cEx5oYPB/lK5FAj4QtdoBrYvqqn3c200lxBRTyGDO"
     b"1+UzptVxkvmJXG68fWamIAeiz8J9rt0bG0Po2Pr9f9/aHEGNV1c+KZdv8PmbAscgXWNGRQ90breO8ft/Ebh9HpY3TMhFOeYl"
     b"ELc4f/exwdmC3OJv/BcfbSFsvaArP9R1v0DEH5cRXESC3MuvC82+qVFT/UsRiVkma1yp9uGDlQAeILHz/S9hBOIQ"),
    (42350,
     b"eNrtXQtwVdUV3e888hEIAUyQJISQAAlqIHwSEkKAU3CQoRVhCiOMgjjWcfxB1UaFamWUX5UZFWrjVC0C0o9VWqy0/igGRStQ"
     b"xA9qrR/8Va0gFC22UrBvhhnejL3J/e21z7kv986cyfVy3/nss9fea6/zYoiIeh4juvr0BO24L0FPPZmgqXmKbvo4QbO6pX4e"
     b"TNC+JkUvTlH03ysUzZ2ZIHUgQc+k2vrhirbPVnTeAkXvTlW09nJFZ35P0Zd3KTp9laKGjYpqE4rmzFK06ipFXX+m6OPUv/Xb"
     b"rGjzXEVT7lF0zhpFJ29VlL1d0XXvKPpib4K+P1PRyGmK7kj18Xzqndv+pGhQauyGRxS9tzY15i5Fj6feL/67ovsuVfTJ1Yqm"
     b"/07RjN8o2pV6/wcvKTqwWlHn1PuLX1E0L/WZLXsUjXtVUd3niialnldvUHTSG4rW71X0aKq/usOKbkz9PPayotcOKHp/t6K7"
     b"vkw9+6ei2zsn6YlWRWveVbT8g9Q8jinq/pqix1J9XXhE0Z15SapOPb83kaTmrxUVFSXpw9R978Ik7eiWpP6VSZq8KbWe1Fjv"
     b"UZKOHEzZKDtJc4qT9LJK0tMlSZqQahdVJ+mcYUm6tClJ8RVf8RVf/Jd2+Tcd+J1HHs/6xnPdzuepjX50G80m+6FsqJnsY7MN"
     b"taANtYANtYtvcI+l47EY3umyJyu2YYT269NpY4Wx/P//veeVsgzYL3Rejn2ey+cfmjTYghwXxXcylR9K+7zkuo5fhZdkZ5gN"
     b"47Fijm3PWB9P7xLbMB7LEiy7cdEgY2kPvPf/13vHY03t9NvefNzutcu9n7Gk9otjzmEagfqU4qKZ2qKB5eD4irHM0V6Y2S/G"
     b"cuSwLFEXk4Afuvv8qT9V7Fju88tCgXpZCsvSYwWNhyQWD49eWwWwIcVYZrTh0UsKQTaMsRwGy/uWZYPzsqk6RZpjo/ihfVgu"
     b"/m29oZxiM8eOSl7mwrKcztDQl2IsM/jhrG+NYvbPGMsoLL+5tFucl33vF3ncuzD7y9Un+h1/e/ru2sGAdWmmdXHlI2KKCfxx"
     b"42+VBUwxypSeTwJYJuCcpXQALaSZH78/dF91Bp0T2TBW3Diw/MkLfWE+n3n8MBPHcm6HKxLxuiJzJoXPX5K50u9Yu29virFs"
     b"FF/p/vW+YXG+Za2Xsb4x6C+dBDmh3LpmDzwJuq7d5xcIrkvHMSoS352Tx3L5QJXxvnHx6kRGxijJvJypWO76UbHFOjZC+3K+"
     b"/+Jo11Bj/fi7RbEOEBksxw2nYxPYNzjHSs9/4HMDDNXmMT+Mm031Mg/utl2Ww+STXt53fuerqQOgfGPz0R4h6k0SxDJXvHLv"
     b"c+jOJPi8kmctlTdnG4ppRGbqZfMce6YnbRMbl9pqa1b0izl2qr1TOsbietl5rAf+0StDdABpLGtoTrlgezcxLF93qJgljzw6"
     b"rzrWozpInXJry/CMPJOSHmvy3hEGdIDY54OM+3lLccRjlHS9LHM1/qonU9zgqiv95dAzGyo9xEOuGpCL21BEcC2pi7q3Tzc0"
     b"CvJJTt+QuW54ONcyDsBVU0hiWXcoLJcNKRLMp+l+Ni7sA/XJ308cJ4Dl9s6n3LRu8ujPJByT+TXzj86pPXHfd3wB+CyAS9dF"
     b"j+vcNm6pM65jT/mwt2ufC27Ptiy/aMuwjNDZSMxuixdX+XjfHN84tqIcoFvK8dud06oCj9v6RQ/LMGWS20hetupsHNoX0ev5"
     b"ZSHwYuu6bKmXzaxrbl6CfY27tpVbwLG99OPu82cdtWG/UDqirTyNLLZhiHWtLYl4jCL2nGIf7w3OFVuvrRWrByvrEoB6NswZ"
     b"ChfH5qrByVCMIoANeWJjy9QRwLiB0m3S7cKR6e9v5NzZWUhbRsUQLdi/BsZwTH5Zsq03O5b/fWcnikbdit4LBJb9tcPNxeAY"
     b"jsayjgiW3fvZ3jw68BqrqRLgq8HtNqRnReTyMpbPk6jPly/tGrm8PLx0rOPz0TOGWMCxSTB3IGs9cxx798AqktMEdMZgGZ+X"
     b"ubixe8v5pA+4JtXgvdAsNj9/b7ahdaFrIuf22u7GCOZl5/nMW1ppaC2mOLBz2zRhqJG8vHBjun7ceXmZYE4xpWNLYllbtsYg"
     b"Z1JRubzYh6Mfr75x/FKz89vp38scuN9xitN+MMJtN6/75ecdTf6/f+inH/f5v/l2dYj5cHJ1+euySTku6wyK32B74fd+wFv9"
     b"LcBp2Hd4bXjjy2WMfuh9PovWlXrAjmaKG0E4oZc5IfKy9uAb6FgX1PeCxOf2++lxUZUvG359TwEgp4TJO1xxHl2z+PUNTTz5"
     b"nQuDPPnd737lTBiVoVjm72fu9P6Oa1nQ1MVxrIt/Pg7gY4i90Iz4av9+2VkVACwjcGoqL6PqZT9YDrrvGN7Lly+Cx42JTfUA"
     b"DHLmvvB97n/6JCZtSpNcvcxlEy4N1n0OD61utADLYTRzAvih+/39s3oycYAwvNePDTn1Xi59mDunoGyoybyO7d5WjOkZsH9U"
     b"LkDUWWbykZfntx4pIeyZiKTdNCDeSuZHYlqLNuT/7m3hhnE+sYyIY5mE5XR7cnpfgO9psM1NYRlRO2gLYprcvuRcOcZQXnaf"
     b"f8P8mkjnZTvylyYsp3JuP9xURZmTl01hmaMfAvm88/1zC5KOzy/dWgewJ0Ifk+RsCB1GA+JGuv2nOV8wxqLXZaqmJgCWbasX"
     b"JLUyf3hZcqizIY5NZBfH1pSJHPvVlhyLtUTbtC90TW2Ky6XblPGjWfB4+rqExVhG1w6m9AceG159UR0Iy/LXLXtK2zmDaOvy"
     b"61dhPnv8/oH67j78jQhTF5g6n7LtXAPNq9F24+lzS8kwHz7vhq+25hz+nfcXNLbxTpB98YNljloVNRZa248Klrl0A34N8+Gl"
     b"g8B6SJC87NRf+nricAKKZW/n/Yi8zOEDBPJzTeb1GYT+htYhEbblH3fdvYWBbdi6srdxjt0+1oJy7DB5mSNuExUVDSW52jwq"
     b"HJsswDJaG5HjSOsbernmr0cn5nrg2Bqcl91yclgsa0Lm5flFuWB/iArHNsXhw3JUKd7Ow6mGnlYSmGOH57RIjs1VL/sb96bW"
     b"Qmr7d/6leCniHMH5s6/nZ524P2sD1/+PUQvGCoRGgdDJg8QNaS7dNr5e/KDOspzi554Y47MW7Mc8D295sNACTVvSPv76HH9o"
     b"cAjti4sbt+XztumlwT+b9dfKE8/+PKqQbKqt7Pi+k2S9jOAw/t556+lKsE/ahmU0/wneT8tT/v7Wz/7cgSF0bCIzug1ibmhN"
     b"nqtO4cfy3WdXkFzt4BXLZjl2TcupYD9E+jNnba5JTne1QY9C62zuY9VO6mJIb+Rclz1YNvf9Tx4sd/3yFME6XUfE32zDsvO4"
     b"JU2lEcGyH/3Zq47thWNrX/XyylWlZL5e5tK+0Httpl5edMNwwflIxjEbagf3cXufO8SqelkfGSWYp+R07FuWn2ZBXjbVp/m8"
     b"POnKcsLyPcn6JSjHoAzwMW0k/k//rE4QI7blKYQ+hsjL2pDvObfxSwojiGUb9FVsnfLVil6W+RIayzx2y02cYhmWtRiWzf3+"
     b"spw//KSxnknXNVWXIZ7bkFP89VkydLBl9XLUuU2cl6Vr1e98e4zFNaxkDCSKGsc+b9kYwXWZwrIcx1h9YQlFrV7G+54Gx8y4"
     b"XraHY/vrc0K3Psax3OmZKkF72oBl9Bxsq5fdx3rxpT7UcTk2WsdGaPXO98vXZBvRqczhC83BuPKsJjlth2uvNQBTaPy6t3k7"
     b"Bhni2O7z7PJEd0O2Tb/z+FWdIpGXs4qLMl7H7ngcm4Riph06Nlesm7u1TCz/9vtjLphjRE+DrS/Pj6COzaXlytXLfFjWJKef"
     b"8PDS59fWsPvMyP0FFmhfdp1JRVHHNqM5R1XHtk3nt4Er8vjS9ubRgPiP9nnqwFjmyY83/6vBJ5YRa5e0pykNWdKXiLBcjozb"
     b"YeU1/QTrZSwGW6eNzPh6eeo7vaBYfv2h0ZZhGcGxTWE56hxbC9qQJyYsvu6bf1eUvoHltnBNxJPvSCAfoX0v3f6wuQbMbbTx"
     b"PGKuJpL0DfRe8PCBu2eMoHC/8+gHy9paLDdfUQHUH4iuSuZFEMtoPQ2Ro+3F8hsVlYa4vdcrKJYRfB7N2fyt8Vwa7HNdkljg"
     b"9/na7jWA+GNKk0m3kyeP9fX+gzu7kF18AM2xw2BZk12am/scty3KFYxRpvKyDZq2vXn50001QB8Liy+5Wmnw9Y2C/i+psaB1"
     b"HnTtbMr+ctqXLqgQjKtI7o3XbV7KqyG7aqhMwrIp3Sb4WJOX1VmFZVkbmsHy1uJasTMpzNkKVsfG+57NWEasywyW38urtyAv"
     b"c+R0FMfm2jub83K6tTb3tVjTk4vDZy6ojByWMyMvB9Wxg9invf41rR85gFEXJYcYhczvJBx/EP5gSm8PsfaczuD8iNDqUTHW"
     b"j44dNo5RQD2cmLDsfH/XlkGB/W3djk4nnk2Y3x/MPfz5TP3408DxISralw01RUc7k0rfHzxD0g85bCsVo5BnT/GZVFg7F1xQ"
     b"IFgjS2LZX36ffWupBTWmzVi2gUO63287WNJhsSynV3PWeggdjwTf5+FyZzxwMtj30HjURuJhpw1ZFmtfmuR0CbkzKVkso7Fv"
     b"25kU9rNbspS1WJatlyXraITPOLc5ixqNYPlHc0YY0mzlzqRsw7Jk/Jz/XFeLtS+EroXAMkdOJGF+KMlzEHWWpP7p/s6qiTUW"
     b"5CNTvhFFLPP0mX95Afk/X+a+dDtnRu19xs++h/lssLGu7V8mvC5qQ3Nzs7NXH3P7LCeXCDoW2jf8xdVffJAg93NYlIbpRccm"
     b"DzqtF/u4rSuMn2vjWG7V6e+6XNxzoMF1ebEzzobXn11gAZa1oG+g/Tlo7EVi+fjPe35dK4AvKR1PEl+IWgPBqzlyiv85zJtT"
     b"Ddb00LUVxx4RaO/Q9VFHrpdt02+jXi8j4qdzu3/UEJZ4u/KSPEcsVz6bL+gDknEAnbtJEGvo/IvYO4Q+j/ZJyfjvr//Rt7j9"
     b"TROi3Z8NE4zJZMG+Z9JYaF1XG5o/D34rn80yNAd0HaQN6tjHx7ztQLYFcZubmxHItxG5z1S+5uLbOkPn4G/cuwuGCWpfOoTP"
     b"azKf4/xhefnCkYL6CaIOlYw5mszzlqhoIM5t/zU9fGpfBI7JktpIFNeVblNmoPUlUzqY5F4Ev3945lgyo//46Yfgse7wvpwI"
     b"ag6a7Kq1tUU+I8FRox6jsG3JwgEBOLb2yJ+9rJ1CxQR795FAmEo/L1rYX+zcBM+HJWOvv+e5tUUWa6eIvCx5FqAJqRm+vatc"
     b"MC+j1xW8TZurgNqgxGcRz22Yp/vc/geZ4qrH"),
    (42250,
     b"eNrtXQtwVdUV3e88EjAJIRDSlxgCAQ0QCEn45MMQyRFQAk5NlTpUKNUiItNCx9aC/ejoyCgy+O2gpY2IWBW1agG1RauiImKp"
     b"iChWbAV1DIxCxaop8QNO70w6fVTve/e3P+e+3DtzJjf3nXu+e+299jrhAQBweydAvCIGNb+OwZYNMegbU/DWmzG4wvq5990Y"
     b"JEYrGDdJwbTvK7ipNQaT2mNwsfV8yjAFW1sVrFioQFufb/iegt7nKFh9rYJPrlLw8p0KGjtiMHu69fwCBX9YruBq67PcBxSs"
     b"OktB+woFr9+k4OB6BQ9tUvDEDuvd3TE4b5qCmVZ7k5Yq+NZ1Ci56UMFjc6z+f2f9/ivrsycVzHnManu3gvrZCs6Zp+DSNQqu"
     b"/a2CWVb9A09b79yooNyq3/Gs1cfNCsqeU3CXVXLfUTDbej53tYLzXlDw2ksKWqz2Yu0KCqyfl1r1t+1VcOFmq95+6+dbCr7s"
     b"VHCzNca/7VRw9ysK3j6k4MqtCtqstorfV/DF5womW89Hfqig6ANrLbLjsNi6n6HiUHlUQf/COOi7FGy0+lp42Opzn/WzQ8Fl"
     b"PeNw9r+s33vF4btWGVcSh94D43BkeByiK7qiK7rwL+3ic+3ic+2ife3Q/tfbOaGs6St9aBdj5l6/IOvjVCf9+tivjZ86mbqG"
     b"WOvjdg21C3x1vdv5cBlCX1y2EfUV9SXdV/J5y9OFAv6Qau44sdLMviKbx7L5lXMKQT7GhbFO9+WHDV/mEK0h9bwylWM79QUZ"
     b"6g+x5wXdMKZkqm1kZl+v7yyP7DAUHFs73GuXz8HFvZe+TLENjDG7nRdnX1+fe+tzcYI11MRzkSoRltPdX9dWF2FZEMs0a9hd"
     b"sUyRF0NAnGLZIX5cXnZBf485rJ8811QsJ5/Xf1jOyG2AwB8m76/J6h/QNihtLyxYprHDfauqGdeQQo/K9LhMzW0047zsy6KD"
     b"5UxrSKl9yWPZ7r49UYcSl2OPqohjR1h27Kvhk5wIywh22LGtlDguR1iOsJy+r/GF1YTtg8u9C5pXYuTFXseQrLPr1UL0efWY"
     b"khNgvphaH8ZeUOwdAH5eqZGeU8+LYu9MwzK1NpX63a1/z/fVfufHNd0wVsrGr6jgYrn+lt6MWJbJl/+P/7RPFJnXkfVNIcGX"
     b"zH5tnFRLzOsgA7DslDNzxGVz+npkcK8oVhriN14sLIviLSrHxt+jB9/LMtgOIcKX8TwqWd74cnQGrWHy+cH5jaHAsmm2cerL"
     b"dRG+ov0Smde26ZWR9uVTK97au4xQL42wHC7tK9nX8KX9onzZc186YF/A2FcUKyWxfP/5RVEezB6Xnfe3pDSb8XxQk84lmN6L"
     b"f9b2fE41wbr5n9ePE+OI94jCfvh0lWeuG0PASbzmy/7tYc2KXCM4NsY+llcMMfbsxgTdJozc5pasIRlyrkefL2c/mcUYIzjj"
     b"crL+fT3z2eLy/B/kg0wOK+M3elzdP4TnDpyagDOWDz8yUcj3mqCzOZfEO81RXA6V37Dv68p3SzPAH/Jcm5f0RTr/cq6/rF8J"
     b"MVdP5Q81cHEAmucUuDZN07Dvd+OEGrZ8mcZn8l1P1vZEwrJmtA0sLGs2m5T7Pgf70rmoxDDOphl9rH2d6ZvHM2A5FdbARU4N"
     b"Dv3zaeZe2+nX0eTbZubWDvM4L/zcv7Vzou++Vn96ArHey5kThYMD0J2h8GN54cC4yNlNqvv2YyMRsGYi3+DUDPnm1ffkKvR8"
     b"4UB+3DAfZW6+7C4uU+Qm9vdrZlUBLk8D2DJ6mG2b22viQnkrGBxHZLRKfnxxzstLXHbTThCOHT47PPfhJsPiMp8/XLBrTIRl"
     b"4/rCzGHtx3PZuT0Y8yM+22h7qk8I50WtwVLr2PbvXjMjITRmCt3SXCzTtC+P5Y4naojHFvZ8mQ/LQepfeHisva74VJxgXiZj"
     b"WUr/97ZfFw0t9z2edVOabZ8fboUAsUwqFmiCNZfyG0GeJ+/ntp5A4A8p7N8rlokxeJA6vvDF5T3L6ohtz3leO1+Ig0zu7Fzu"
     b"OH9sKLBM/7cBUlimjcttZ5V6an9HSYOxWD6+/tTzhxJwQgotJex9UWDZ2148f2uVoWcBEBAj3mz+tDcGMvpVPizXLu8nEpfN"
     b"0M/t+50/XAlhGb+vOX8ebLiObc71owa3Nd2sCVY7bmyp6+o1sjhN+27GgF0nVf4UdA0p/Kqb9sFFPuhmvn778sOjnMbsrXzU"
     b"Y5BRWD7aN8d2jhvmjUfEHQZm7e/fGVNpAE6D1uFaQ+3JH+LhPdn+6ppRBH1pJCxjcmwnP07hM+3bWV+tAtiPH/+MxXu7rmn/"
     b"7m9Y3NEM+MLSAfzhlC7meomnWGvorUwdMIwRy9Tchi8ur95youN+NQ6dwIhlIMAyZCiWcTjAnopcpLhMpX35xbLfMdPwXhoe"
     b"6M1vfCN3jIgf25vyO+GldHI/WiUlb/E/3715wwg0Nw00Gux/dafbCl1gWQdYQ5OxjMUBvPJeCjvUIK334uWVpq1h0LjZdd/S"
     b"UuJY59ieCp/tc/EoyriJVQd8+9ULTy0k9sPU60axdyDkN/j2Xeq7g1pKE4xYtn8+Y1CBEJb55mhGX/hY3rEkWxzL46f0NmBf"
     b"qDm2X58ADHNxnuOkjdkEc6fGEbWf0Yxjo56XJn5XA23eQRGX/ZeZiQEGYJna5nGwfOw0++9sf/binkjzMg2P3QHLUmuIr3cN"
     b"vK/BI5axcg0T8mVaTrXqYCNjXDaXHz60phEk8uWarcrgNeTyD4CII+cxl+wsYcQdnw95bU9lSOIXdW5iQlz21tfMfdWMnJzK"
     b"J/Bf7dmD05xBpLr8nhNxxT4gwpGU/YflXIMzDoIgTrvuXykpcollu/7tMOEXO+nrTD1QkKY/DCxTaL9euQ2FD+e0eef7lWPL"
     b"RbB8xdqTCLQsIMA4Vf7edf1w3ShxLAfDYJC4nLw/Y8cpxFjG2ndNEF/wc9jdZ09gPF+Q4sAUZy7O5a85I8Q5dnqsYXPs5NxL"
     b"c3LQ9+XxNXkEZwHUmjZtXObl2PbPr28aRTxmGY6dfgxeODZFzHXLA3jiMi/HBoLn9nUeLe4hhGUAs+KyCf3i+OR/Fo2xtfkl"
     b"71aDt7/HzkyOfXz5YEENyHNsrDieqdpX9+XYawuGCHLsrj7bb60k8OHUMQVLx8av83HuScR4N00zp4jLGmi5sWbwjXYcO0g8"
     b"1S5s3r6db1ZUh4S/2c9rzfYRQjxNs/nDoT+rMADLXHmT9zF/dsNwYsyaheXZjXHg45y090tPLfOofXH4ZwluY1pcptAr7OsM"
     b"WjeScT3dYpmHY6ca/9inTzaAY1NoX9T2iRWDICRYDmL/UvEdZ69rp+aHAssmxOXmD+t9Y/kfC+vBLL1Xxt7CybHDop9LcWyK"
     b"+IW/X/krm1C0r8mLq9jyMhqdnDruSOmT+Fz3j809bev3PafWEI7Ng+XRHbGMyZePf7b9vCzGmEUdW8OIZfv2E32yHN/tdUUV"
     b"4Mdcbiz75b1B9Pkwchv750sbyghsm/o8hSLH1IxY1mCWhqAJcOFchjeNIOa9nBxSPm+aXH4io51Q62A4/rD28WYhHdsEPqAZ"
     b"94Vag9WMeycfl48vH5052GDdRkr7DQuWOf0hUlze38iIZc64rBlxZP+8uU8vRk2Ykx8m63+nbWKGYtkEH+VtX/quHSiULzvP"
     b"9/r6EoL8wgRdlCJfpsi1u3NcpuCEtPnyjUdHO2J55pungDxP44xN1DZDjUfTcpPuFpeB0f6TpfxAs0i+fG9ZsZD+Q7tfQ/aX"
     b"GoBlCh3b//o8v7sgypfF/p1XaixPK8pGwfUzv68Hs3hv1Bf/uXa4sVx2RxGjzzRXx7773OS/y/sgkQhdXD6UyLPt65Iv+hHn"
     b"1xHHjnRsLCxr5L44dGzOMyl57evKF4cbZocRljm0r4L7swjichi1Zef7pS/XOfb1wOlxISxzarBRXE737uJNuSChfcn9rQiA"
     b"PFfEj6e5i8pAnmObxg+p/S0+lkfuyifIhbF8uH25Jy+XOC6bpjnj3899aYL4mcjaF2u6gc4GwJej+X/3yD2DDMmX4StYToVr"
     b"QMIpEO21Br74qAOsDwW/oi60XOKBKSczYpniXWLMbsp12X7XFZvfEwnLYACW7d89Y0KBEJap7ccbHlt+khNy/VwqLgth2XX7"
     b"bi4vPNw5Li/+aIDB2ppfO5HLU9Z91tuA/EgDn6YnpZ3K+5CSXeMYOXaQuCy1bhh+A5jt076vqUfGkcaRq+IjQF4z6V5x+aw7"
     b"Gjy0z6tjL5+XLbRf+Do2vfaFz7HpdWzquEyNKep8B2dfbr85SxzLec/UhkSD1YbFBc68lXo9w4hl6jjubV/0YIp/W+E8ng2z"
     b"TLZ56vjCicdwYLlgX6lhWDbBH2LEd964bJ4u6n9et+2rBlpuTxFrsDh2NzsbItGi/bfzYGkvYh073X269jV8+08TEWMB+Byz"
     b"X4yA4RxbQ7h5NYVmrg3o138OvvxYjwA6dtD5ApJPwO3raNZY3/s7YX/d/559fnadkI4txX+oscO5bpzaqf9xblvfz4PNp8My"
     b"xl4A0TpokI1xANsPZTHaGzUHptYlOLmKBj4O4Pz87aIYwV6bheWLB+QI7RcOlunjkQlYdr6/98aEAftlApapOQOF9uVt7o0L"
     b"TgEZ7QvLtjVjHDFNx6bGhZSOzadFF5/eSDgeDixrg32v/f17m02zf5PPUzIJy5x+2P++qJI6ESxfvqRSSJMBYpuh1kwiLGfe"
     b"94rgYHnoIm//B83784YK2YOGcHBsTs2Nwr9527vyO0+KsGzM930BeD9fxr60ze/axTte9t3vu372veuafGY187wghebmpp4b"
     b"O3F6FzNXCrIm5tjGgln5KfrSSCWoju1m7l7qaIY9/Xo7nVvGE8WUruvQgDEi85LtCwvj2Fj2amNU/MoJy954y6eXVLnAsnaB"
     b"ZQwMAlTeoxjPIyi0O43kxyj0cG8285e3qhhzf06/IZX3SXJsJ+3LhNyfMxdL3h9tzfI0r7bf5BKMTYO83gIgo4Fw+hPN6P+l"
     b"sMzBebBzMYp2nMvldw5j1NilbN60fQFi/wNgFgdIlikbK4jjssm2JONvn9tUyIgLCv0/LFiWsmEZHXvGsTwRHXvc9GKPfkMb"
     b"bCcaTP2OIDNiuhbyG5oRX5x5in39L+4uI9ax3fB5nYE+H2D0L0pFsNy2eIhheaUU16XO3znji1+fAIL+GX+vs3f3Edp3inik"
     b"waycIsx2zo13Wk1y0E9riLUvirmY5sOTz3+5Os5o81L6YSZh2YRxOrfZcvtEH+2k4tRU3BgMx7Jf3wvM+HKus+LVYkb+LFVH"
     b"ittQ+xPn8ublCSR8Sel74dZRL/n5KIP1Lgo7NCHn5Yutmz/PY+PYx5f/AD1KNuk="),
    (42205,
     b"eNrtXQ1wVcUVPm9DCEkgCZIAwSSQEBOCBBNIAPPHCjWEAGqLNlVQ6VRKh1opjlCqaBG1HZFxKhStSHVaBrQ6KoK0itpWC1LE"
     b"YaiKBIOKf2ihQv2vOmhfhxkfrTfvvnvv+dl9796ZHa8ve3fvnj3fOd/5NnkAAMz5EGB1aQQGr4jAkfsi0PZZBPrvjcA3Po/A"
     b"oZcjcM2pCsY0KmidoWDulAhMfyUCN0Q/P6tUwbo2BXddomBy9OfzOhS8Mk3BwSUKpl6loHO1gkFHIjBpooIt0Wc/vlbBM9Gf"
     b"fbpWwRXtCsqvV9D7RgW77lGweIOC87cp2L0rAmdOUHBedLxbomMsi/aZtk7B5d9W0H6HgmuWKSjcrKDqIQVbdyp4b7qCz2cq"
     b"WHKbgjtWKLg12v+ORxSs/oWCodH+d29RoKLP7HhMwbcej87bqWBm9PMFqxSk/yW6nqcVZEXHm92l4PmHFYyM9m/ao6D0jwoe"
     b"269gz4sK6o9G+0ff8dLtCmqfUTDqjWh7QkHmPgXzDyiofl/Bszui73gwOs6bCs49puCJ6P38TxV85wMFuVlpUL9GgY7OtfEt"
     b"BROiY64/rGD5FwpWvq3gwJfR94i2krw0OJyfBn8anAbhFV7hFV74l07g5zqBn+sExtcu4399nDP+nvN/c+gE3pnbfkHs49Yn"
     b"vn2cbeOnT7LaEMs+fm1Itadex6Gd64nGvog2TPydL1taxWhDnTRzHXkukpTrshfL/zv+tT0KfMwFvuYyJ0aFfkgXw1O5T2rw"
     b"Q92r0GdM8GND6nUlK8fGiOE2xkPsdUFS55SJrWUp5Bs69PmUXZccx3Ye0+leJ/g5JHDvMld7YZz1SPmGF/sEadxzcXFsTbwW"
     b"qRZiOd59/v6MEMshlpMEyxR1MQTEKZYfYvlq7Hp7d1+PNayfOhcbX4CEZW/vU/TGCJA748BYI7UfJhOWaXLKiJYSRhtS6FHJ"
     b"npepuY1mXJdz29kvm8mGlNqXTmC/uPwwdv9a2VCUvJxelBZy7BDLKHm/78Jqy7FMb8ONd2YT5+UQyyGW48+15vf9CcdPNFcG"
     b"rSsx7IlVu2HqbJSfY/XB2bvBs8YRYB+E9sW5T/naekbsg+VYptamun/2os9zCH0m2XKlbP7ibGPmjk4CHTs+ltvmZDFimdMP"
     b"ObVK9/GL5g6zBF8y+/VgQ1+h/cJvr99axXQmpR3uMc9udKC59l2XyzZXaudK+bgxYV0u2J0rzcrLWK158elW6Ichlu3iUQe3"
     b"9k8iG8Y+v2BNi7FYNtk3zr03I8QXap1CO9eQvTlJua7g5yk2a1/e9agp7cWh9mUJx77x1RLLdQBujm1XvZy4jh18rraCsjAv"
     b"J53Olsr1Mg6+dpUWEOdcCg4Qa/02ZRDX5v6fffms7ABndiacC1CMj+U/mnFd1BwbJ2amH8om5tW0WO7YW0ysoSWPbmOjftie"
     b"npck53qm1MvO/ae/KoVrb+vatSaHuL7GetZUP8Rb19xlJugbIZbN0dm8tYU1PcJ6OdoGDs8AO+rl2PiflOQAf21LrX3RXFP3"
     b"9w1w/kVdk8bur2xt8jkXMPABao2dmkuYFXux6uXtUIk0F4a2zHUdn3NORTbw6Vf495H5tR6xTJ13AGQ0LvfxZzX0I523cWWt"
     b"dTznuVX5DFjuLm9CAjwcEsxNHPmLtj7NmF7+1f2YSwZ4rFPw43btQxnEOdq0vOwtNt7+ZjpjrtfE9pTCsjMXbVzf24p6+YH8"
     b"Etc+528+KUDtwOkP9mnLcusCoXVhYpnuWn6gAKleNk37isWoBTMGGIYvEMFXwU01FuyX6Vg2jWN71czl/dBry+oxNoXzMgjt"
     b"lwxne/pIrQU2BER7Ot8XbcgCWm1KM44Za6+NTTPg3ag1N+oYQjG+NzuMmV9EzBU1wb5QY9m5bVcDv7r/28aIFVie8ECmkKZE"
     b"Hedtn8t9/JMrKgNgh7bue7ctjzAm0OflhV9kAZduycnZNm7OB2m+8bunTzVAW5bH8tjmAsP0eS0wDn1evuCuCus49pODWhjj"
     b"BpbPU3A5E9blPM4XvxyIspYXvl8rpHVo67B8Yp9FK/MhWfLyif3vqq40LEZx5uVYm9KaAbbVy+O/29MA/dAOLG+bZvffPOLF"
     b"Xikuysexp+2OfTfd3SvLrcCyGWcQQce38UrEPljjJOIbx69pSwbEGT+Rd8Du4xSnNYIN4z97/9WDA87lpY8G779/6Hcu/75B"
     b"Ex/ksbxgvXJc4z2djQFwp5H2Aoh83rQ+WPiKvxdrW6sQ98tLn9j4w/7dTDCXH3xh8zS3uSAh+/h75/j2eaozjzge+udvHZvq"
     b"Xef6WVsWUk7ByjtBdFTqeKhRcIpnZwiAQWo/dJ730dNGIWEZ34Y1RYMR/YfOD0u2DXKc64FLKwj4IZbPh1jGxXKsNTw5hhHL"
     b"WHkZAztcvJfz/vjVcEa9UI3m7AMXPor/PScLO7OIdDbKeplac4OAMfPr9xfv7ecby++qHCSOzamZm4XlYLwXyw+DYArHzxtv"
     b"yQWcutI0G1Lo2FjvQ40vzYgp+bke/rHJ58sm2DDWjv20Gew4k5LJy+adLzv32bEjH+zOxVK+BAQxHwA/R1OPb4L9T9Bsz8vz"
     b"NFfm6GrLsUzBFWUwe93bJUiY0gT2pOCTqYZlrBioScfsMb/GE5YXf9wLfS2tY/sQ7DVf7vvVdQMZY4iUVhPmZbu+A4FPj1rS"
     b"1Qx21MKppgOEWP5v+4ka7frsonF1SDaUqpdx9rTr0CmW49e0ulVCI8Wz1SkftDDWcd7WUnhgPKOOjYll/mvRIyfHOYPo7vJq"
     b"kyDP+tkLABpNQDPGBHz8vvdUIbGe7N6GTR5HEAdM2AsNfL/35a3P+ubyOPNxYdlvvvPDbaRqYRu1a4q1A9jMl5Z0lTj6fFfm"
     b"qd2Mx4fl7vvwYfnwlyO/un+pJpsYy9S8McSymbkVB8tdaeXiHLv7GGEfx/5oXi6SfkjNscEoLF/8VJGFeqBpccBcjh0f4zZz"
     b"bAr/1FZj2XaOPemtUnGOfV/5YEefX7N6qDiW1cqqsF4O62VGfd6E+On//Z+fOUSEY9+7ONPV568+qZjYzpT3AHJ1MZb2y8lL"
     b"cead/eFIJPxqsK9OT4Rju/XRPnP38f++c1UFcfyX4LoQcH8p+DZ+PJz3ZD0BljnrX1q9ovNQbwLeZQKWvXHRvYVDDOByFFim"
     b"jtsAXPrMs2k9CXIfdezCytfUMdl93rzzRieIZU79+uvvn9+vGWR5chBfAuY8YrJNpGpzWzQ393EOz8oLmJdlsWz3720CqHea"
     b"LMQgJ6fVQnsthWXnPtmflDHWy0E0avd62f79cl7XqmP1ludc93d74+hwx8+HrC7zhOXm79UZHGew4o8J9TItlv98cZXBWPY7"
     b"b1Dti7MWwx/znz+K/S3tY2vrhPZIA61O6Nw+WFBqCJaxea8mXgufb5cscP83hn6+MZdYy6LQc6S0ZWrupI3CODWWd2aPIuC9"
     b"WHqmCdzGeZylrc7/BuhfL4MQyynzXQSc9nRvG9qHC2mwsdbWpyfj2QqnRsqJZdN8zwQs++9fsrMFzOKQFBybbx9HXFlhIZbN"
     b"1ako6qPN66oY38eE2K6Bp85NbJz3f1tJjGXqPIXFybHmjbXtWQOEtFO+uiw1ODanToVTN3XNOIkRy7ZwZpz1Hn2vhwF4CbHM"
     b"7T85U04n5h5mcewe92dawqm8jT/pzgYhLs1Zl6VyXsa34dbl1RZiOdZu71kjpOHI18u9hqUbXJvjYLl0UnUKYFkDX41pLpYf"
     b"/3Xs7xknbis2QOfBWdc3P84yTHuxJQbah+UNkzIZuY0JWHZ+/z9c0RPMqnlx1rhxauyMr/z1PIM1bZM5gAk1Fx/Htv9MilOj"
     b"oPXJVQerDXgf9zH/dX5TUmL58qaeYK52yqlj4GN59uFR4n5rxvmmLfkxWfOyNsw3nMc8ll6HguURExtE6uXKpgYDsCzlk7R8"
     b"cs6mDMP4oY1Y5syhOGMuOjYIvP+dlNM8frEARDlCWu8F4OUkmgAv7v1n7+knHt86+lSAjH6oCbCsEWNCfCzvmzU+xLInW5qk"
     b"OWiQyZs21rAUWMYf8+iWxgSx3N2FiUGA5TfnMOGLUyPFjFFSNYUmjiEn+OTtuUadR5w5tgXsqOMSyctuPhnmZekz+mtfrCA+"
     b"ZzFZc5DyDW8x6tmuFuDLTdR+qMFcHoXlA7F27+TRlvBDTm6TnNrXnh/0Nkr7MuHvpFaW10Nq1V/aYCybxG0ksaxBNp96H3Po"
     b"DxsZ+WHsvnjfQEv8BAhirI0xSodYNvw7gu4rHylS6534+Q3FdZb4fKxtrc0Tqjdt0XtNixUm1ClS2lciOnbQd443voZNZ9Ug"
     b"8iLwGaP8zgvMeNGAzff2vzaE0SepxwzCdam5OlWud8JsEB070bhBvaeUWAbHvpktFN8V7P6ej37UDPL6oQYZbYozd8daR1Oh"
     b"Ufo5DZbd7rvHV9uWAov5IYB5fNg07cvGubA4AE5seenBIiuwbKcGqxmx7Nwy04qJ/SrEMvfvqBdfP46g1nN/z4tmVArtkdS9"
     b"lIbDVS+YbjezOPyy5VkiOraN38N584pcIT/E4lRSfit1nmKC7scZ0yj8371VnEP9Xff+bbLs4XFgb70s6f8a7OC91HmZ1ob3"
     b"LFFCa8TKyxrM5aKcZx/uc3WmD2fMy7Zz7OSpHaakN4vkZX/ny9iXdvh/ncAzXuwc5Fl/c+2YXc68LuhGc3Ozs98zDkpc8O8X"
     b"VgzZEvffn4WAGA2yXwDt9UU+1u6lj5v+CyT7Ne4KrO/11UT2wfJDNzsnE7785GK/Mcq9zz/SMz1iGVOHOX5duOg0D9gKsheA"
     b"gB0Jro6F5SDr0kBb12u2d7h/cp8AWJbS9DhrBL/vH8eGbUXEGqNptZjzmFM7xgvp2FJ1JcU+mqxjU+tUBmCZPBeYcKbgPs5N"
     b"W+oIsCzl21JcyGQsAyOWcfbi7KlVQlh2v79sVrmxWKaJwyZj2WQ92fa8jDPmZ3X9hXRs7Ro3Jm5uFOKiGL4EzPNKxQf3/r31"
     b"eEs0EBCKXVTjdHeGQaXTAkxrOIUxNnLtFzC8m5TvBeEqsT5FK8oM0BM4c7cWiNvA6j/n7DzdEu3L5HpNE8QN2+tl6hhlgvYV"
     b"6zNzaaUIlo/AyQZr4EH2SEr70hbGQxvrZXOxfHZHmQ+O7TSP370AhtirBXANQvNq+M3uGgItTkr7NU1z0yCvuTn3mfdCTQCc"
     b"6gD+wMmLwBI/xH/2tvEFQtqsyZoAjh1aqnsJ6dvu7T8BS+Ji"),
    (42190,
     b"eNrtXQtwFtUVPv9NIIEE8iIRkBAiEvgJSQgBImjCpYhoEWsrYBWxUzv1QQVbq6JYxgeP+kIRzWgBW3UUCyqW+JgoDlCwtrSK"
     b"BbXC8KovVFBqWsFaHenOMNNl7P9nd+/ec8+5++/O3OHmz937OHu+c77zLfwAAKxtB5jUNwGbFyXgqxUJmP1ZAnptS8DuQwnY"
     b"uz0Bo6sEjB4hoOtUAQcmJGDMjgTc4Hy+4HgBt3xLwBPTBYxzfl/6XQHPTHDGzhGw+ioBH98j4IMPEzCyScDlUwRMuF5AufO7"
     b"Q8sFnHOqgJ/OFTDpZgHrHxJw3koB2esE7N+cgOGnCDjXme8fzhyvO2NO/bWA+rMFnH+vgOfnOWOedMauEjD9JQHPThKwytnX"
     b"0sXOPLcL2OuMv2iNgJ03ChjhjJ/xtIAm555bnhFQ9KyAg38VMNP5vOVOAS+2CShYL2CXM9/21wU86vz5r1ZnnlcFfPKUgOo3"
     b"BUx+TcB1Hwi4xNlj0QYBr24UcM9OAe3OXPO3Ctix3Vljv4BLnc837xGwcZeAqw8J6LFXwLJ2AUsOCCgWWSBbBLznnK+LM2b9"
     b"FgGfvitg5WEB+5xxX3zuzOW0otws2JafBYuOy4L4iq/4ii/9l/Txe+nj99Jz/k0PDfOYP908MkXjZL8w9vEa42Uf6cM+MoNt"
     b"qMs+fm0ofeDr6L0DejZrWMuUb7ifH644QRGnvM8V1bXi56UrHmLtRyUXh82V0tC5Yizryzvm1iqf0Z1BPo25TTB+CIAb502e"
     b"K6oc2/38+UR9BuVl3eeCiOcUgJiz2bPWC2tOirFsHceWHvOnm7OjtWTItdx+y5l1THwjiH3CNNNrmeLYEvksVC3Gst/+2B+U"
     b"xViOsWwxljHqYgiJU11+qMtX3evaoUUBa1iVOlc3voCVDYPHQ0CIh+rnmj2nVsv8LRMrIoRlnJxStayswzHnrGjWaEMMPYpn"
     b"Xv723C4ac0rMbfTYEJBtCExs6Pa3TsnTklP+NlzEfhhjOcRa7ud50wtiLHvasON6uWzTqNgPI41lafBcqddaMSuBOD/4fHZh"
     b"ayJVe4Km8brm1PW5rj247cYjx6X8fNInIzU9Oww/AaLngnGvLr3CFizT+Ub5rO6IPhO1XEmbv7Bbr4mDIqRpe2P5wapexrC8"
     b"4N1S8rjxSNMAYzXRsf3G3/exBF/0+kY47FPZ0G23P5VroE4B33WlukaUrg8hn2mQtYLPP+ux2jgvRyJuRLWF0aOC2Xn3m73Z"
     b"+mHtnFGWxHlb1sLmUW477+neEToXEGHZTj/843MnItkwE7EM6Gu1HqwjeF5AZENsLHPWvoLrUb/7YR/fc05+Z3isfUWaY0eJ"
     b"z3Oql3Xr2HrXmjqlPsZyjC/L62U9z/TTu7IQ3vUEu/fztbmB5tzW0MjsvRto8n8qTmVSxw5mq5eW1iPY2SS3D1ovY58FF8u6"
     b"5rzntKr/9b+8z+Xhd3/ckwGmbMGvnnNNezk/QpoDZywH2//zV59EFAf0+OHGKwoZxChdWJbKe/ty3WDyuDF+z8kZVjtwy8sA"
     b"fPOy2wraUnPvjRNEBtfLNHlZ17keGNUlAlg2cy3c0VXT+y9sLKuuBSH3KYGeA2PXwubO0vKz4pSfbyjsr/m5h7WDbm0Z/xq7"
     b"rFATBzCZl3VhGaOGxf6cHssHNgxErCvDnXHZx83K6951pJsBLKfDGvjQusFnbgKG+cVt18zrF2h8TUUx8rlwbdL/zBJU3fXu"
     b"nuUGdWyTOYKj9oWJ5aC1OdU7jtT9DVs6K9jSTF5uf7TeICcM9izmDaqxXDOPApbxrss7l5L4vMl3AQu2ljLwQ6p6nOp5mVur"
     b"5LZa5ucKkpellrx8sLU7Myyrt39+L0eTpoet90Ypf0U/bvzlugrlnIJdr7VmZxusDbE1bbcVj8sGmnpNl66FzQfAGJb7rW1Q"
     b"3tvO/EJkG+qKsepYXvxqjhZMffFiKVDrPNhrPVlSifwOwqS2rL7n3P5JEixjf0fQ2acNMRgP9WNZl//cvyXHIOdJPWZIbYHy"
     b"nDVnJA2+3wEGWMbmD7yw/Nu52HkZO9frwrJJPQqIcJS6LZk6igHHxqgxMwvLf/qyMdC909eWsNVgTdatZz5UZgnHDhajxr8Q"
     b"JY7NWdPA4NjB1ppyQYXyuSq7Y/xdXz9Y1s8xJh5/IuP8pX6uC3fnMMYykGD5sgPHW61j76usBHouqvJOypbLj02CzBNWsz16"
     b"DX+8Rwf79HMW3WOkgt2CrvX//bcXNoVcK8gYCervT8Pux79v4PAleizvWVob0ld1+YauPgVOw4yRBm2oklO89iMDYllqwfK/"
     b"3x+AcC6d7xrSxXGMOIYZD/XMs35RoYLNj16XV/RgYh+v3CSJ4iEGlk3aOWyu1BsDx1RXxlgO2b/6lfKUa3V9siHGMkss68nL"
     b"tw2vZoVls3kZWzPnooEfvW5sTDKIYyq5Q29fLBqFjOWg9TKu5jatLJuBDoaBZa/9p5+n4NwcMPd+BKNelgbG6MYyrp3nfoSd"
     b"lzGwjNFMYFki5gKMs2Dl1iBzpv587gXdEPamfu+2pUlmOV2CuXdSGP4jtfj/4IpuiJgCA/7v9i9YUgr8eLL/fvt9NQi+BAbn"
     b"xMaajVjmlstU876JvOx9xjMuyyHHabg4DAywjMEnucVbbCxjc3I9mJpePzogliXR/u3j2KfOLjOIR8k4p3ivtfAnxXFetvTv"
     b"Y+e9VG0Ffz62P/BIMC7dkuhiYe1AlZdtrJdjju13nmtf663lWfyyoYpIc6PieFTPTv1cXR8sMajLSYN2oMSy+evPeckO3kGk"
     b"u4LaBELHqPKlQXggaPQBk7qxLblYHZsPtDYz1iV06jBHr+eSNaDn+74AYYw0iGXVfKSzTuHMGThrXyZjCDaf924zjwxJ6fNt"
     b"P+4N6b/nOXOwPDVZFwLLJjUZDH01mnk5qlj+5OFico7dMdYoOLbbqk/sHcjmxSMq0uRlDA3fpFZvO5ax9ymBvt6RwPffVsiY"
     b"Yxv3TyqdTX2exvM6x3nZaStX90rp88lZPWOO/Y3283EjNWEZQ4OVoJ9XU/k/h/pCF0cyh+WLJ2YRcuyOff6mthrGXDGojo3x"
     b"DsId/+yVZaCfw+Pm37M39zUYKyQyvrDHqPiGSY7dMZZ3rRtCj+X2rBBY5lDrmcx3VHyeyobeY26dXIEao249vc4glqWyz/+i"
     b"20Dy53tntep3aIfl2FTYpMKy/nPlfKWrBsHm6li1OR+OveE7o5lpR7ZrX+b6O/qMYaazceMtpjk2LZY5fP/AhNXNylheM6Um"
     b"Y7HMTzPngGXsdfnWy7rOO39dnvI8k/eqcgOA5gfqgb9GR5l3JFs7vP2fAQg41c+xCypyierl1Pkr//Vc5LNT+D/Au8OyIl8v"
     b"t3SrAl6aOUacCYavXYX9mdTLunmvBL51in6fueP8IQbjszn/pOPhgHBemhyKYyu3vTdzJFvdZmZzgyV52Za1Yiz7Xev9O7JQ"
     b"cafvuXjzXuwYYie+vNsjY4YS4VFXTWry2dmYl6ls6N2W/KGIJC/36dspg/Om/v1M+3CEwXcfNurJbn9lvzHIZw/TuOVlHTU7"
     b"R83Te//z9uSz5QyZh2UOmps5jr34+gFE9bLbGuefwPi9zDFcYkaRhXGGAwe2EcsSeNWYduTl+8tPsZxXp+5f+Jt+sY7tc60F"
     b"G6oh+vVy6vGzP+xkCZap+ibziNtm7BpjRZzBzykm44ZJjq2/tj13XB4RljloocH20H5zHZjjcpLIlyQzLEeVY2PqVOHmfGvk"
     b"SQywzDnmB9vPkcMY2pcEmhrQZFySEcIykGB596CBFnJsOzhqYXEDRKdO4aYvmcwFVHk5WCvYNzSi9TK9z+//UT/L45hkECuo"
     b"sKwrvnmP33dDtuXal9suXdgA0dGLoh+jMOZf0zjMEu2Lym4qWIZvYDkdrkHTPoFh7FW37eGmOiJuE4bXScvjoS15Wf+cb32U"
     b"bRDLMqOw3PpW0od9JDJmg/lJ3931DOpZafBZm8SyyVq7IyynuyiwzEEzDHJv+nNNurcowzQibA6s3z47tzQpr7vtnW5MYkjM"
     b"sfXEDYCr3qDh0sXdhxFhKubYfN5r68qVUsv+58ztQ5RbsTUWaRALGO9BbNGxaTD12JH+yGdM3TatHkGkY7v9vSfXA732Esye"
     b"95+VtFDH9t7nK6cPJeI2ttQONunYHWP5ULKSWezlZk/OZ8HIy3r2M0jUQTS5LraGE0aP0uO3n5bkAy9tk4rHmszFfDl27h2d"
     b"gRfHptLkdcYH3Tp2R/2O5pfw8KrBGm0CirWDfs3hhMfziWp5kzjloGNwW9ckX8LQsb3XmjG2EvBzKCaWAYK8k8L2q+U3jGZW"
     b"V6YeM//Nrsw0BGx+ZVo/141lrz4gY4rKBwB6zMtm4Hu4dUrDzqFAr4NxxxRFnc4Ly09cU8FM+woyPyDVa7bU6cAs9tqN5Za/"
     b"q/4fKGAgd3B432FKSzSbR16uH2ydjo2vFZioTzFtmLqVHfLSkPlhOXlhPoM4L8EOHZWKw0cVyxxs6N2+vrgEAct6bLLipmqw"
     b"m7OZjCfYei+3s1BxNu97D34hSLCM831fVDUsh7x8DP+5pcBCHwYLnxGvvHzl5EEGsexX+zJ1yRQ/Sx/3BLFzmHvV1rpodtLw"
     b"ubzWSmdnGcKG3vdu/WiIFc/LDB+DAPnWhI7t5+xBxkgDz1RtnjcezwthQ5Pn8l5r8vJOyDaUDPClay1duVuGwLI3xgvbCj3X"
     b"+qyptw8s6/BVUIiBVLWwVIyHMo29wIAejhXz9e4h66riEFiWRP5jch5VHQOMYmHRhAKD2gUHjUsCjc7gfW/t+GSIOJB6zFlf"
     b"d4p1bLI5TXEbrpqMSZ+xUeuzQ/taPmsEMywDKpartpcR5WW3bfuglyVY5hCLJNE+JcQ6NlYO1cOxN9WWkujYbQdzfcQNCXxz"
     b"sdcYAB55mYPdJIPnS1UvSzBVoxX+qoxQxz765yXTqpnlL7ff+l624rqm9F5bYx0XfmUyd0swq8GaqZe/P/pkZjyZW8znVgvY"
     b"yLGp4k+Ypj7nFVv6EGlfbrvvyjywW7eRluBaQiZpX3SaA432tX9jpQLHDlIPhtHMpSV+6CeWuz8f2lpExBWlJbGRr+bftqbB"
     b"Es1NV16WDHyJJjY215xClBckck6RwFXToPpOgE6rihlw7NTj/wtKgshL"),
    (42182,
     b"eNrtXQtwVdUV3e8kARJi+IUiSUgIgQRj+AUS4CWBo4JgsahQ45RpBaYWoRSKUBiVj4Ogo1ZBRBlHW/whMtBaVHDEWsBaFPAH"
     b"iFZQkFKtH5AiLZ9WaHsdOn3WuS/33nP3Pmef9+6dOcOdm/POZ5+99tp73eQBAHD6C4DHi2PQsCgG85+IQcfjMVi5KwazTsRg"
     b"4p4YHC0X8OcaAQ83CrhkeAzecJ5lO61PkYDaiwTMvVrAMefnu68QcM1wAWduFDBtpoAN9wqY9WkMDjYI6OJ8tuUcAR84P3v5"
     b"lwLEUAH95gnIXyDgnkcF9FrtzLFRwJTtMdhfL+DfznhPOmMs+6rPQwI+vFxAxX0Cbloo4MUnBbzn9B+8RcCEkQLGXiXgR0sE"
     b"3HangMec/nVPO2ud78zh9B+yzvnX+cz49QIOO233TgFx5/m4xQLu3yDgyCYB65zxNu929uH8+/ozAh5/Q8CWtQLaveP03SFg"
     b"0ifOv84aj2521vSSgHnvO/2eFTB5l4CX9gj4/iEBw5zn6z8Q8Ot9zvMTAuCAgLuPCVh4WEBeRgbkLnPW7cx1fL+AFW86dvjQ"
     b"WeNJATudfkdPCZjttNbZGfDWORmw9NwMiK7oiq7owr+kj59LHz+XnuM/vrjGY/xk40iXxsl+Yezj1cfLPtKHfWQa2xDLPn5t"
     b"KH3g6+xnN/+pO8Jcunwj8bzXyW6KOOW9r1SdKzovrHhItR4VLg7LlVLTviIs4/GOvrmKNrVnwKdRbhMsPwSgjfM695WqOXbi"
     b"+Zw5tWnEy9j7ghTnFIAoZ7NnrnOuGRRh2bocW3qMn2zMpuaSIedK3E/LrGXiG0HsE6bpnktXji2J92KqRVj2e3/p8k4RliMs"
     b"W4xliroYQuIUyw+xfDVxzXm0bcAaVqXOVV2ze59D73ZhZUM/8bCm7fkh8a5zX2r3zw8vTSEs03DK85s6NNln3rA6RBtS6FE8"
     b"eTl/dCngcUqU2+DYEIhtqIJl6ngYbK4rbi2y0A9Bmx9OfqR1hOWQvtdjeU2KYhnThk3Xy8XPNUR+yIJTdNfL1LVzYvyx8UzC"
     b"8cHn2WHxnam5JGDzdd9NfRjvK4zfUqxZZx4VzA5DVsWJ8xzqeIKFZZ16VDjfaHwxj9BnUo0rzfKXzvbqvEwj8+rk5WmLCrRh"
     b"+e6pnYzHjYX7umqrib5+P7pfpzTGMjXvc4hRiZYbWE9Q1WD91ZXq7x2S3UPIMw0yV/DxDz7cP8KXdl4GsJsrefEyxRmd3i7Y"
     b"6oe843zEyyZ5efn6em354R9mVFiBZZNzXbS3O5HmEOGLYq7P5vU1cF5gyIbprH0F16NGflTke8zvjolDpH2lco6dSvk8p3oZ"
     b"W8fGnWvZOwMiLEf4srxexrkfuC+L3fspr/urhvUONP7kFblIPK7zs8HwNWFoLwZnJJGeY62ZQ24ftF5Wn/fzC1sy8FucMXtP"
     b"wbfP0q69iLmSosa0UT90n7flLRmW5xsUvOy+/p4zOrOol1XHrLu4gVgzB41Y1ql12KFHPSASWG7/z+wUxTIHf9CXV/sZP7uu"
     b"s+vzvIe5vWszNReAbdrX0LtSgZf1XAWd2iLFDVpevu53dYpzgQau4ZzPhME1dWynqBcSzzOub0EwF7DF8vF7cgJiWYL5HNt7"
     b"rgVrcwNiGUs/oX5uPu/VpxdJ2FNSGWj82IpWDOuUpt5HJesjFftQaubqdjv3shLluPrS2qqA+zITc7D677izhDEvJ+6PVA1i"
     b"UJvr1rGxsexdm6/+goNGhD1v2HxDMtsXX16u2tbZSJ2yJl5sEZapL1Wf15mzqeuH5Q1dGWCZA4+Y0gFo5zpytCPzfQXhZYnC"
     b"y/w0c/W2um01sxjFIQeQKYllnXOdGF+izCnUmtvobOq6j/q83J9P/ySTQc0rteG6YE1zYq1b3SZjV/YhtiEWriVQ5oe833dw"
     b"mMu97VzWXWMdSh0HvPvvv7+AOLao76tgej0zLJup9fjxCC97TtnSxnP8ERVxjXiUwKue1XlG+P6z7s1WGjlUEo4T8bLr9yM9"
     b"VWioFvPe15rjZcS1s77chrfOhm/DpVtLrM6xr/1SWJhje7ePxvVMqxw7VXk56Fz9NvZQ3te4HV0ZY9m7ZcRaWOInwfZ1w7t9"
     b"CfDovZdnskuI7aaz7sPH8qoHe1mYA4TFso2XH5sEGSdsbXj2unF8+ybW6Wcv2H2kgt2CzoV172d8P2fn9nOsudR9A6suvrp9"
     b"T+ZYPrueji/XI/oPte+ZxmnYPnQ2/OPT1f+7P3RfYQifD4NBSTxXol3ZojIEljFzm2RxnNLO7n0uWZ2FiEGsuPpfHXtulacN"
     b"5/6gFTPeCVs/+pkLq3ZQxalOXw2qg2H5oXub8bNz2WIZl0/peDl2l7sNK7+othzLktiGZrBc1qM0JbFsz99JUejSVHOdvepH"
     b"dGEQx1T8Dff+rruLibEcNNbRam4HT7Zhoh9iY1kqY/m66mxDWMbKAaSGPthYprXzHaNyiXmZAssUTQeWJQIXUPCCBNr3Vt5j"
     b"VkOw3wkcOThGwIMS8HIw05xO4dtA7G8SGWt4Yw6MZQTEMkUcA+M4DTrvDXndPfd184Q2BHGJ+rNY/MVhXzrxaCquJtra+XnE"
     b"vKwzDuvDsp/n4y8vBDNcRpGTSwv9QaaQDb1b650DkHiZonaQVmP59IEMAt+j+Kx5LP+kZzYzLIN1WNb7+9iJ+22/rVX+7A//"
     b"VshM7+KmsdvIy9ISLIfREoPNe+pK81het6+55x7Hbx1kkS7NCfumdDNgheVFn7m/93nkFm78aJKXOVx+1qP6nogWLxNHVGrU"
     b"HKj1Is5cDEbWOTmnN9DqY1j1kZvPN4UvGRI7Tff58XudQ+JXFcsYOS2Anbk3Xy6mebdii829W7PPz3P1+c8bC41jOXkfaTmW"
     b"qes4ivwQB8vH2mURYwpLm6XUo2jOrv/+LOM59rF+/azIsZs1lHp+9u3GPKQcmyIH1pkn6KzHOeQSFO8IcHLsDX85zwcvU3Au"
     b"Fp9y4GWd/ikBX++1Q/+/9WAdmM+xqW3r3X6/scrV50et72w8xz71ZMzyHJsD55rSXW2pl8PgkVeOXfem35yWSq9O7vNlW3sw"
     b"zru87sNqX8F847a3igiwT8u/k8q7GeEvc5oVRQ4mkXRsPzwoPX1+9T86sM3f1O0MmuMMRb6Hlbf76FOZwygO4+VOw/dSfM8Y"
     b"XywnG2fv84XGsXx4TAUxlm2J/xT8zjnm4OTVFzS2JcYy+MSy2Rx76aNxBvFZ1ZeA+ZpNadfUtbP7fVVFHoM63WSOTXctfLk3"
     b"sc+bPi+AMeXtGeeK+jD1m6yBhrBMre9JMKPbqPCy2RzblF664eNy0nq57d5m6Ptd8GwZ8Mqxg/netqTfI5RKMdBkjq0HywNf"
     b"68KYlwFSp17WaUN1LW7cqYHG93Lpik4EXI9vz60LmqdBrSeNzNXh+gaNGMHfy9wP40i5qM7cXoI+XQ6zntVRL0CEU8X1vPL3"
     b"8xhwpQSutbNeLKv3f2dwliFtHB/L297OSUE9SrdPmtQ9LNvLz3tAxMs28bIpfAEzfjGVY0sww5tmeLn/jvbEPIj1WZwxC/9V"
     b"YiGWzWtBR0e7/55SzsF4isao9Mqxw9xvK20g1ja58XKiFW3/Vprxso05Nmcdz5YcG/9cdk0RxFjGyTHWHItZp4/tOJ0ZcWVK"
     b"fHef92dr/u//czSDZb287L6X/AExC31eAl9etl3Hsw/L3LSvby+qD4hlffpJ44zzDeV+wcZ89ZXBDPQrnXWZLfpJmNhLjeVE"
     b"25wbUx6zc4fWxnl51gHbNVj3uVoc78qYlylsyKGu5MbLFLHRu+WOqjaCZXodEh+/Oz+tMKRHpUOODYZilM4cm/ZcpsVrjOjY"
     b"33k9B9JXwzGl/fLNsZ8dlgXpVS9T8Ls0guUHWjZEWE4JXuawlyjH/qrF6775NynwDSwnwzUgnQUQnbtOTCVaWX6ptniIxwW0"
     b"OC1eWclYB6CI25LJOaYTlvH5a+igwcj20eEDpmyYbljGObslh2sUsJzsCuKrEgnLHPIZ78/O2tLgY1+0OXldZiYzjUgajxUX"
     b"zG5FUFNwjyFnr/iD9Ui8HAbLnDnFvOaAhanalRXAi5d1np19vPz19kRxnkY/lGBfzqY+1+Hlgxnsi1qDDbbmsn7diH3DTL5x"
     b"5BJAx6ZOHfvC6aWMMUU9r9Tm/+bude4lVXXsYDa8/fYSI1jWGdvnrSoxUvPqrcc5+Ly+Wt5+LAMB7nAw9VR5K4IcO9iaT19X"
     b"BqnDy4nnU5dUMvZ/2+tWG3mZFlMvTOoVQscOe6ZNjS/hV6PiiL4BimtWPXewBpvF3VtaHiso600dWj1VruuGWYmkY0skfOmc"
     b"SzUfBjh0aw6DuG1KI/Lu89eZ9ZZoBeZrpTNzOymcr1/+BSQ/BGJMmdKIAGpGNNdYp0uCuGHHe4ebJtVq3BcWj2PpqxGW9bxf"
     b"pl3D0A01KHiPlfZmZk9duZNNWFbdl17t67lr+1pel+nUsbnVZemgY7u37JP5rHTs4Fypzw8vO6fQUHyzhReobRLp2Ny/u2/r"
     b"7TFiXvZez8z+Ay3xE6xahhuX6dS+bMQyB/082Di/mNyfgJe9W4f5zQzZ0JQGRZ3bJO5PXNw8yrGt+i4Cqhxb/xUfXu2iuXmt"
     b"J+i5A0KMUplLdV9hziuZnil9zBXUhlKDDalzElW/kiHmChYnv9zcR2E9bmcvFfYepE9TewmD36bX03dkGyJeOHs1FGQQ+A+F"
     b"nSl8XiL5fLB1vtCnQmPcoMAyZr6XLI4H9Q2/ZwEwehW33xkAZBuGjc+0tcYn/c3XOx/3zEeKGxzea1DXEVg6NreayIz2NSZW"
     b"quwn7+8exEB/o30HEenY2OdCgWWpcS/c9N5g+3poZyaY16I58FeEZR1j7tqYpRHLHPCoU8fWt/6bF9eCaf2cRhOOsOx3nNFD"
     b"2hnUsTHiBofcXoKJ3+H8+n1tuxpmdV/Q/FwyiMMUNqGoU9z7Ty9qEUL7wtAhqXxeghk+SjzrvafYwtyDQ/0erP+BibmGONRU"
     b"zSgDcoqpc+eQI6nvazE0Z6wXmcqx00EXNV8vn6isIqiXqfcFVpzd7B59wA4OTVUdG8COehknV3/sp90UcmzM3BiIeMFU7PVj"
     b"H5y1Tf1eAbOaVP3+1XvLLIntYbApieMMRY5NnWOYyg+925kZ5YbyZCwsU3CKKV6WmvBiLsd+7bD73xL+Bz1u0MU="),
    (42180,
     b"eNrtXQ1wVcUVPm9fggEkPxDCb/jnEWLCTwIhhCRvrQWxAyotYmeKAv1REWnVKo5afhSs2FoQbW1BEQcFqh0praCDOgIyKONY"
     b"qvhXrYhVO4I6QWEAOyD2dpjpc5z73r137zm7Z++7d2Yny8ve3btnz3fOd76bBACAk58DrOuTgJZlCbhlQwJ6HE3A+r0JmHcs"
     b"AVe8lYDPUgI+GC3gwWkCzpuYgD3OZ+2dNrK3gIZzBMy/VMBh5/uvTRHw44kCvrxJwNXXC9j6WwHzDibg/RYBA5x7O/5CwH7n"
     b"e8+vFiDGCxi1QED5YgF3rxUw/FFnjWcFzH0xAe82C/jKmW+jM8e9/xuzRsCHFwoY8jsBC5cI2LFRwD+d8eldAi47X8CMiwX8"
     b"ZIWApXcKeMgZP+6vzrPe4qzhjP/2Zuerc8+sLQI+ddprrwhocj6fuVzAH7YKaNsmYLMz3/bXnH04X//2uIB1ewTs2iSgyxvO"
     b"2JcFzD7gfHWe8bPtzjPtFLDgHWfcEwLm7BWw8y0B0z8RcK7z+Zb9Ah7b53x+TAC8J+CuwwKWfCqgOJmEM+91nttZ6+i7Ah7+"
     b"u2OHD51nPC7gFWfcZ18IuNlppe2T8GqnJNzTPQnxFV/xFV/4l/Txfenj+9Jz/tkfjfaYP9s80qVxsl8Y+3iN8bKP9GEfmcc2"
     b"xLKPXxtKH/g6fe+QM6oR1tLlG5nPV0xLKeKU976iulZ8XljxkOp5VHJx2FwpNe0rxjJe3tG3VuN9FQzyacxtgvFDANo4r3Nf"
     b"UeXYmc/nVIzJo7yMvS+IeE4BiDmbPWu1L0jHWLaOY0uP+bPNmWstGXKtTD+9p4GJbwSxT5imey1dHFsS78VUi7Hst3/0hj4x"
     b"lmMsW4xliro4u88v/X4dkp0BqR/Mhje/3jlgDatS53LCMr4N/cTD4Z1SIfGuc19q/YIH+lqNZR1+uOWLbjnH1H7ShGhDCj2K"
     b"Z16et2ogYk6JuQ2ODYHYhipYpo2Hp3qdhZJTrjxH5JkfAuJ5xVj++uclNSMiimVMG+aul/+Rbo39kEVO0V0vU9fOmfnrFhYQ"
     b"zg8KcRgrtwJxXsj0p08YgJ5rJrWVGN8XD54TZi0KDgAh8EttQ4p4goVlnVpKON8Y+04xoc9ELVeazV862z0DCyOgY+fG8vRj"
     b"PbVh+dQzlcbjxqYnB2mrib7eH7+tdx5jWXdtbiJGZdq1y8o01Cngu65U1zey9SHkmQZZK/j8DRsbY3xpz8sAdudKM3m53zVd"
     b"89gPAfjWkjbmStvzsvucqa6jtfHDlbPHEdTL0cLyw+mhRJpDzHsp1nr983oD52UqRuWz9hVcj9paWul7zpn7mmLtK9IcO0p8"
     b"nlO9jK1j46514smxMZZjfFmtY2P17zuvI1puxb/Xvd/thppAvve9k+2Z7QtfE9jVq4mAv1HUyxQ2NFOn09TL6usuucQ+LGeb"
     b"c26bQLJPZswH05qZ6WzSSKwwxQHaphSA3XyDIi+7P396VT8W9bLqnN2PYL2T8h5f/2wLsc/r1DqipJnjrDsBEoawLCFK2pfq"
     b"nJcv8v45bXlI5HG9TK0z0+bK1RuLIpCX9VzL3i5Fihu0WL5s/QjFtUBD/MevDQ98UodkzzAcgCKeY9kTK3ZRvwfRd6X2dAiI"
     b"ZQnm87L3WofbdfSBZQquS/G5LbwXH8s37K4ONP++nycZ1im53kdlGyMVx1Bq5up2K6jvqxx7ezxTE3BfOmMU/lqXtvVlnJcz"
     b"/W1HmtnWy3RxCRvL3rX5HYcofM+Uz0ukGCWN7KuuqdRyPUqfbrPptmKLsEx3Pf2zHkgcmxtny8So5dd2YYBlCbQalPe6r6b7"
     b"WnBeuutxbhzbzzxYmrlOLKu31bNGhtiXTh3bFAeI11LpJzadqZxTaPmnhJYS6lqYOh66fz7pYIE2nQ3P39R9srqiiCBmItnk"
     b"/ZHENqR+B4HBAfjpUfzWcm9Hr69mvC8KPwTi2AIEuDOFZffx39nr/vvF3a4oZYxlU2eBXx+9WjXIc/43FzRrxKPOOpq67jPv"
     b"PzNu6sIgL0sLsWxLXvZuPdc1es5zuHk06b5uSdcyyJV2Y7nfwqTlGo4+jt3YLhlJLA+YO4wBT6bg2DauJbXZ8N5vDVPe14ay"
     b"wYyx7N12PtPBEj8Jtq8NlSMJ8Oi9l8VbBjDLlbzq8fQjjWCm9pca7ZbrnZQtlx+bBJknbO15+rpgTtccz+lnL9hjpILdgq6F"
     b"1fczv5+zc/s+1lrqvoFVFx+8ahgrLC86MSykr2L5BoUfcsJyUF+isKFKTvF6HhkQyxIFy9OurCTYF2Y9ni2OU8Sx3GN2rC1E"
     b"xCBWXD3d39O31tOGE2eXMMs7YetHP2th8XlVLOv0VRWNGsMP3dvQn3Zni2XcfEqXl4eedLfh5sJ6y7EsiW1oBstfVvWPJJaj"
     b"+3tSJvunryaoZRLHcvtbz61jlee849ZKAq5IHesk6HtXYlI/VMWySr7IjeXKo92sxnK4XEldn1Jr15l2xYUFGvNyUCwH228P"
     b"UY+iWenBcm58fTS/AMy/jzATDx8f14CEBQn63okAkp115hcKm1DnyjB+LlHmfPrf5cS81/s5B363jNieoPHsqH1Jp3/qw3JD"
     b"Wxkz+0swn7PC1sunv67ZVsQ4tuvEKfUZUedliR7/47zME8svvdTDeF4+tayQMX4z/RmzstT1S/sxy6EAMcfOPyyb+t2Kc19s"
     b"UL73khF9mOldktla3PhhlLAcRksMtu6NzwsGWPZubZtbLNWoTWBfarxXZ+2gvtaqko7uPPON9sRaK1bTkZc5XH6eJ6hNgtyr"
     b"bvNrV1YTxEOduLYlF5upWd5sbAVaXQLz/cg3fT4XvmRI7OQe039SKiR+VbGMwWnp6xQa7s03F+PtS2rciyR+/kx7QfZx9fmn"
     b"epdmmU8flrOPkZZgmUJzDvO5Tk7IGVMUNs+0m+dWBNpjlyWtRDqGKU7NiWOr43rhDzpawrE5aAWZtvzqFGPtkZoP03Lsr86u"
     b"Ms6x8TBoI8eWoI9jS7BDA3TvN/ypBezm2Dja143JGleff2xPJWMsm+LYmTb/rnYhsCwJfMP987OOd4s5ttGfcdVXL5vl2Ll9"
     b"/q69tcCXd3n1IeQzBDu7RTMrCTg8bf5tXDvYSP7SqxNS6I1+9xVEx/aTB6Wnz5/8oCdb/qZuZwgZz6lrbZ283XtMen1vxnV9"
     b"sH19vL+KwCelFVheefZIBmdHkZfdx6yaNdSSvaj7Xu2kgQziLUXtYOq9QFgsm+XYxZubLPZ5iFBc4qL9qvcXTS4xxNm4cGyz"
     b"WObBtdSx3HTqrMjnX1uwbKr+GjJ1gMbaxzzHNpcX8O99753WgPvC8avtKzoRx3/amnrj7iJL4hu1noapmevH8g8fSIEduYZC"
     b"+8JZd3n5MGY2VPE9E3qg+5gjt/ck0Mnx7XlTRcc8q/WktvkrXxlnQZzJPub4r3sTcBtqPZ8iVlDrVDq0L1281278lo7s5brW"
     b"gj+PYbwvDvjSt9bQIvO1g86/92UuL2da5w6CAQcDZnnBVBwwwxt37a7SGN+kRjtL4jl1Ypmz3wbrr5vaB+nsJNhQL5j7mRbO"
     b"HFsCV479aM04jViWhvIL/l5q3nb/eez7q5vA7tofDGFZZ3yj9cO9iWJiPs+NY3PmSDjPv2r9cEuenwOWo+Q/UhuW7y9PG+fY"
     b"rcfLI5O/fvN61//3L2odCtHUvmzMy7ZwbBvzsrQ89nqfRc2Eurhe1l4H2YJl9/GpY/0NYVlqjL1h/Ao/pzRfXMQgzkRV+8rn"
     b"vIxzLr2O1BrJy7ufLoIoakRHfhRrX3zmB2Isu4/Zf6ImotqX+3MeerTUQj+UoE/ryLe8nA8cm5ajVtzYYCQvX/PH4ohq3RLs"
     b"1r7M5OUj9cNjLFuVl6VGn5TG4/+LByosqSvjvByFenntiW/+fg18A8vZcA1IZwFEPuw9fvL2zui2HX9d0od9JHFsxHonwq2G"
     b"5cDZKOxJdY7YWJYhsMyZY7u3ut5NyLGOyh+ipLPlF5bLrxuhgOVslyoG3fn8g+8XMOPzGPeCBvxS445W7zX3c1/e8wxsG2RF"
     b"DBkyeZDGvMyXY9PGDdCcFzLt4Ooiyzl2fuXl6l1B/2/KIPMDkzPirCe7r/XUjjSDffHSbZ7YN5iBpodvw7/cSqFp6NOxr1lc"
     b"lsdYlqBPt+SgCcc6to54OP+FpBEsY9n/1P4SjX6O33/oDsEAv5z1Xp1x3hTHxtqXNIRl/NjePGtUhPJy5vMTp8oYvH8xz7Hj"
     b"vKxnzrVf9iXWsXP1c83vYPzcMYi+AYrPrHruoDnOBNtL0RMJQ7xCasQyRl6j0sF0xFg3zMoQOraXzqtLZ6PEMriOHbWigyF/"
     b"lmBeI/IeM30bh/+XBEuPouUhpWv6KJyv3/wLSH4IxJgy5QMAF1x0hkZ/kwRxww7t7vBVY8BMnWKK28dY1ssVgfwZkoVjUfD+"
     b"VLtRYJ8ux0H70oll1X3p4L2SsW+ox8xf/bKecVyi0GDzQfuSYF4/9G63TxhArNuox7HzXy4zFN9sfCciwW5uY4uOHYYP0/KB"
     b"j58bRZyX3Z9n4NKxkczL9v8tArBwLxRY5qafe7f/LBsTCMuplf2YcQwz7z4ObW1mhmVqPVzmGZZ18nMq3m7iki7/lj7uCXLu"
     b"avfOOdCivNbEW1Oa9wVZNDc/41RtSMUTwthE11oyxFoSqYXVsf3sPciYXM+GdaaU5+X+vMOXFmp4Hiw7x/iiqC/mVRUSYDmY"
     b"b1SP6uYDyxLhLIDwjHRxzqD4kj7OVKcubYpzZsZccmd5CCybr7l4+GEYfKk/z5u/rwO+moxOHUOf/6z7agzE2pfufUnDc0IE"
     b"cgFtLOo8eQQBlnXGHw55x3Ydm5f22/xyyhCWvfs1swYZwmwYn5FWxCK8OMAhdtmel3EwdXmHYoM6Nkbc4OD/kqBO0cd/bksV"
     b"GuIDEszXRNT1BUVsdx+/YFPSh45NoZ16+/xVVa0MuKXqvUA0Pzdtx5R2oZNrud875bn+oK+mUI0JYNCGNval8X3N2NIZzHBs"
     b"zvUyRfwJk4tp80v6sbFGdOyvt6nju1uCL8kWy7zr5Sjp2FhYxq8X0u928sGxs3FjjLMAg7GXshYD4FEDeo+ZurOcGcfmNh4r"
     b"vtHa818Fw4l1G/f2yIIiBjmFAkc6NVIKrVinJh/n5bBzjr67n+v4/wLOCMJx"),
]


EXTRA = [
    (421680,
        b'eNrtnQuQVuV5x589y2VhWViW+2VZZJGLIpddgQUWeGOJtWIw0RgHTKoUEWNK0mhMqza2qJRp1CQGtBmrFTHToFSnXrCX'
        b'YGVMg62dqYOXMeCNWGoikpnCWHUmVPpl6LjS/b7vvJfn9p7v/WbOeFzPnve87/s8z+/5/8/uCgBwxVGAGyfUwejv1sEF'
        b'P6qDQ+/VwZ0v1sHtH9TB0H118OMpGWycm8EffCGDgefUQb/9dfDEz+rg3fEZ/OysDD7zuxn8zbwM3rsgg77nZHDv9Rk0'
        b'X5vBqi0ZtL1TBzcvzuAnF2Ww44YMbiz9tyvuzeCHyzJ46VsZPHFTBp3bMnj+wdIY/5TByOfq4FvdGdxXGu+80j3m3pjB'
        b'43+VwS2fzWDPb+53SwarH8nghocyOPDPGfRbkcHx0nP1uSODU2/L4KzS9fsfzWDphgzuL11/8PHSP2/OAHZmcGvpuHZv'
        b'BvtKX4fvZtD1Dxl85+kMPl+63+qXMmgt/fOrpet/+98zWPu3Gex8OYPXns+g6ZcZvHp/BnfszmDFTzKY+FoGX3syg8Ev'
        b'lK7bV7rXuxm8/UwGF7+ZwWdfz2DI+xk8UDo/82gG0w+X5pjVw/Y7M7i0NNadb2SwrHTPDQdL//wgg6sPZLD5w9K8SseT'
        b'DfVwXVM9dI+uh/RJn/RJn/RJn/RJH7+P+b8j778by3tVu78JuCbm9TEBczcVDtdrirqGpkbWECyexwRe0/P1S3YvIYrV'
        b'lMvxxqFhXEMjsIaGMOY5Y+P/f73yNS/fNSLSeRV1rLRf/mOd+Nx9pL3KfUJrOJTZq+KtYcrlNJae3oaSy659texYf3Tb'
        b'IiRNneLQ/po0Fn0uQ2A8S9cNau2QuIwzlkljRenbUPoShrlucM2rqN4X537p9AGe2rAEateD1dL3cs6ryLmcxqLtsYvv'
        b'i25qaEixEdF+xctlyj7cResBJB876eU0VsxcpvSj8u5vHA5XvZp/vmj7aaDDx8ZYH9s15ByrUp+PvYYaDuo1dMm1UH1a'
        b'bSyDkNeVnrXcWFh1g4vLeesTey5z+L0x52ziciiXV+zsl7icuJy4nLicuJy4LMxlvM+8v2gO4G8olynj07UWVmNQeP/g'
        b'npuu+UuxniH1EIC2twGCGogTe50vDxPJ5cq5BRW4Qx1j/mv77KWDPXIQM5dBYRxi1sMTX//M+rFCuRxfXst+OHq2arWD'
        b'iinYXNasl3vOV78xEzmXqXVKkT0HTi5X2i+buYax49L1kxnXUJrLsevllMs8PnaIL0HRz+Do5ctWDfFew6/entVYHIJ4'
        b'Ln/78KCUy8E/9+XjY2NzmWINQ3psA7XlY8vncnG5jKn1gGANa0EvpzhMuRwbl332Qp7Lbz84SMkaFoHLtLn8/vJG4lw2'
        b'jGtogF8v42lPuvtQnrut+bo+fcrOK7tvjlDvGtpjGMI9CnnmkP2ijQGadfDdd7Co+YC0hqH3MQpyxATMC4jrOcUacvIL'
        b'lD2bUVZXe45dm6ZacNlVY9J6y3h13u0ZHr73VKR7xtr3co2lIR8h8rFCuOxbS4Eof+3icPmy8URjQcrl6PK3aPWhOpfX'
        b'PjqQjcvXXjWKgcsUvTcAf6+o953U+uvHC+l0Kf1lFO2XRi4b4r2jXEPJmDQEa2hAVw8AEHdvw81lUKqXQ8eC4LHazhme'
        b'9DLRse6jEQXSsFr0MjByGUhz+ZaRfYnHSno56WX9ehnvmfTya8auzPt5Lvxwuve8vn+kOfJcxvQcJLSDZq2HwRSocB8I'
        b'1FaUdUK7XjYQrw+gfay0hrXLZSBgSq3qZYh0vzTMq/r5w4+OjoTLRYz5pJfTWNq5rM3H9vXcKJ8h+difPI7c2hHRe5xa'
        b'8LFduIPFZWxvuff5L96cm3zs5GPXmI8NxFwGcP99yZCxwHIuPjUqcTn2XOj6n2aIn8vVPthctqkbhqFuJC4nLtcKl6vF'
        b'q0v+YullHG8wbCzbfO79vctvHJ077nk7BnvHwKqNw4U8Xtc94hzXMM4FkOqh294N3DswQC9T+9ghc6R+12BT5zTEpCFY'
        b'Qy7f5uTzqRubheJEg7fm24tW05LG4x2VL5cNcUy6ne/fMgQwuEz7dySo6hVFn+M27n9POhMlp16evJCxx+DjcpiPrZnL'
        b'BmT7KO16GaA42lxbDdSyXy5cptbLhiDv3M6vaIXAmkhZNzRzmVovY9Ul/70485FFZa/Zv2Zo4nLN6+VYuCyjl+WeoRb0'
        b'MuZ7Isp9xNF6Hf85h1gvx94f0urlXy2ur4E1TFzWF4dJL8f9c5u69qvx11MQuEzzWfeNxjL8p3z/4tcDbL6zy3MsAB36'
        b'VMpzCB0XkOswxZoYoWfTlcvuPQDFngLh3lWbV178up4DcHo+nD32mvHTGN9T6PLWaH+Gk+bz+LnNDHFFV+evP7dflTXE'
        b'7nspOGKE6iFWH4W1nvnney6vU/BewHYfNXHZ5Hydm9G+PgAHl4Eg3zm57Pb8D727JEKdzq3NbXMvLw7zNKMrv0JrrH2d'
        b'/9Weud57fd6UJiQu++fmr1+ZR9SzUWp2Ny6fP7+TuMfWUOsw9XKlmg9VcsU2T0M8cw2+hI2PnddXYM0rtG/x59Tf3T1A'
        b'qO/l7Dc4fUXMeWniMmbO2nP5sl39y97/+KEFuc8zeeMcx3kZRhZo4DKWXsYcK3E5cblWuazBj4qDy7euWqqUy9Q+GGY8'
        b'4Piiw3a7jbX1+fYAH0ADlyk0Jv5+3bW3/ePzg4/OQupvNfRR2DGv0cemZi5WX8rpYxtHH1sqDrX38xL+vHQu+2hhKR/b'
        b'rc4f2zoCJQ7vXjOBud8oan756mWpNaTmfmguu+hlX1/LRy8bxtoYopexuOyqlzW8c5GqGwBx9wCUevnkax5a1+KoPV1Z'
        b'aQjmy+krQsD6UPb83N4svldpdi8l8KmAON4MW/5+uGNUACsx5hJ6HymO5D0bID6D5rji7OcNUe3tfT5xdjdSvEn2D5X6'
        b'bJv3Lrgalp65/udrHxtU9nmmLB+ApPUo9p3TF8LnMu/fw5QaF7ufl+Qybb0tLpd7jtaFpyL5bLXGZQ3z8v/eO3Z1M3IZ'
        b'IuSy2/5ue7ZBgV4uJpfPv6ajBvRy4nIxuMzZm8XIZSnPWReXV/9HveX1MetlithwW/8b3mhF6lso5lhrepmizuvVy0cu'
        b'nx3AZQzfVQeX5wxeVCAfWwOX8WuI2T06khpIrZdtr7fn8vtXj0MYq1hcnta/PXFZ5e90JB87Xi5zxjk1lynmBcjzPflo'
        b'amiNRC/XGpcpfAEbLhuQ57LbMe7VmQRc1lCvEpcTl4vKZZc1rD0uU/DrsvnDnOb73LCGKLjcvrGJicsxfIxFH+F7H59z'
        b'm/tDTh8Uck2lueetk8+8sHhXbb9OfO3wlxdD/u/iQcA1EHCN7Xq63IcqDrXnMsa8sGovZZ6G5LLrfH2eB6MvDckvQ5Cn'
        b'mDnoGrf2dWPbi3MV5rLxyF/X2guBPX/+fq38w9lCXAYLLvtoPd84NAgxD4G5bIjz3bXOU/ldGnMZmwV+cfiNYf2Qe2yN'
        b'12DlMqZni81c1/zyuU/vr7/e0NdjXhx6mbtvcclBqvsY77rReWi0kvXh6g/z7/O19cMIemzX+xiIrcdeu2kaiueA1//k'
        b'7QWgzR3vPqF6OW9eUr5NaM+G1QfGppcNcmxwxSEGl/1j4/QfdTj4pRgx76KXqX1R6jjU5dvw9s+GNJd/MWUpAd9dNbUU'
        b'l0PvwxWHrmPZ9BtSmpEiv0xAXmP5WtT5HqJtZerhudtmKtHLmPmFeU8pLhuiZ8a4f6jPQKeXdz7chbQOBukarHG16GVj'
        b'cR/DmO8nzrdu7wQ+LmPkMgjnXfXzY306GHtsinrok0cYayvlY1N5Dljrg8vlB1pGg7xnFTeXf+f4eEYf2zDmUeIyLpex'
        b'YpJTL1Nw2YA0l3m9Lw1cNqCTywZG/30fqN2/w+mznsD0PIY4PjnXNn/cOffMF6pL1PXQoOTvOZ+ajMRK37lQaT0AWU2k'
        b'UcNieTUU/adhzCmDlGsU64lZVyv10BhcxtKwkv3zifODrZOcuDz0ni4FMRk3l/X1uhS1F3vfa5HLIXPRzGVqjkhxmfYZ'
        b'vv10p4J5uc0xW9QncbnK+aabJhHoZaw+mTN+5Ll8RncnJL1c+fjygiHE3nLSy9x/H/uj3xtfUC5zv9PRymXbONHD5ese'
        b'H6hWL1ffi97zenNMeyQeTtLLSS/HzmVsDVvrellKF1Dnu169/KUvjnXi8tfPPi2Ay6YwPrYrl29uX8qol2PxsXHYN+HK'
        b'acTzioXLeUypRR87hGsh8zIg4+HE6GNLPZtevdzZNixCH1vbuY2PzZkvsXA5br08aXZHQbmsQS9zMjqEyyF8THo56eXy'
        b'x/bXx0Bx/g5nXg+AWaPKn5s1HRWeU4MWoNZ6+fc/++hMy2cGKI5/IqG7NeWyccxl45jL1LqVvm6E9QDUvQ3FuBTslloH'
        b'Q7BWxiGXXfLC5Zryz/bcoZEOOQhA//uDWHWDWjsDYwxT9dXYXgpFbuJr8Epfv2b0bI972vSiUGXtQ/IdnPPdfg1d+l6M'
        b'+kzFZZv6Q8E7bb4ZZ8/A2Utj6WgZLv/Xnw2o8my2uYzxPFxc1qWjDzW2ET+PPJcvHDlR2Avl9rc1czk0L3rf519WdBFy'
        b'RwuXtb0LiJ3LFN41hW+ffGwcf+zE57aXZgvFIUV8cucXpY9tgM/PN8DVmz3yJ9017GNTxkBe34LBU1vfD9u3kfLJQznF'
        b'VQ/d7nlv0yQif1uPj+2uc+V97MlXDCf2sUOYwulj69LLrvNa+fxSVT729uV1ycdG9bFj1MvJxy6Gj+3zdT1cPjplJqL/'
        b'rMnHNqDLU/1E/f/c0kL62PRzoc3T1r0txD52qP+M7WNj5HLicvKxk4+N53edOH+hdQjiPvLU+c0/zQJ0gQFa/5nTvw3l'
        b'HRDqIHz/7bFh1F4ftvdFkb9gwRcQjDHfccHi+QFpLqF+AkVeSHluRlm+U6wbhY9t4zW59POU6wzA4X9+1GcGoi6Q9m2w'
        b'eG0841DOx756zJlC/h5WbeT2sXvv24Wrm5C4I7XmNlx21ct58wKiXMPSBYaxRnHWLj7vy6+PkuXyyh3DPz6fd6y/Ai77'
        b'xIyLj22E6rZmLhuL/ZKqV9S8wKwDslzG04P469z2Rj0BlzHmJcllDboAhGpXzFym9rBPfuZBf92MmKcAMv4hp/eLHT/4'
        b'9XDNhnYHptDrYnp9IVWvNPvYJpJ9pOg38p4HgJ4FAPKamtqTp14TTT42B5t7zoftbkBcW2CKVRu9LOltao1nTi5T5zhF'
        b'XSoql6ljDCOeffSybwxAYO77r+eWz3cpeL+AdUj5V1Q+P7+P/cKs8vw9/lunK/CxfccCovtT+0hS3HH1sTl7DE6OFMnH'
        b'ztvPWNYcLLhZBB+bQvfRPucF3xwoVLs0+dg0XP7kdQf29PwtjqnP1Cvgsk+O59Uxas8Hqxel1tH+XN6zarJQvdLWnycu'
        b'6/m5r6JymTP3KXS0//MPPnCGUi5Tak9ODet3fqh9odPzdI4YYeltcfk8FHo5Jv+H0s83xLnptl+vPdlqwcoQD9aGX7ry'
        b'F6duAxF3jND3UvjkUrksdXDX1epcftDU2v9/2ScOe8/r8p+PEHr/kris53cYabn83paZAVzGmAswxAx1jmjgcsheJC7T'
        b'6Wu9XLbjaZG47PY885ePLzuvvUfmsenlzS9NiITLADFzefEdXaq4fNYHMyLhsmHM69j1MoWHw8k+DVyWmhfmmlR6n5T3'
        b'rgiHy8cmN0Wtl3f9sEGBj815H753TC1NE5NeJvsdH21clnrXg8VlIM7NxGW6v5Eow+VPDxillsv6/gas2/6OWpIFrA9O'
        b'zm66bSHEoZc5x01crs5lDN81cVnu7+MlLtPEBh+XB7/VIcRlNz985bIWkOby2LVu/1+hHzQMLTuvt8b0EXrvUyQuU/BR'
        b'm3+euJy4nPRyLfrY+xeOC+ByPk/t1xmY4pxPUz81a5wCH5sinqV8CU5fi3NcYNo7SR/bKMvrnqPt4DxHLhviPY2Ryxp6'
        b'bKmDVu88dU0zAZf9fex/vb1eFZf7Hi7//7Tq//0GAn+emstJLxf596TC9DIFl6X6bWq9LMVlCs8hcTnen/ty859r+eex'
        b'K/XZi985hVEva/CxAfi4nPTyb46ubH7UXN725EAF8YblYye9nLisjctF8rF94rD3vPa3jyatLXuWzY5QLwPErZcpuO9f'
        b'i16d1RbAZYweo1b0shSXpfKFml/auIzVb2DWVQwfuzhcrp/c6LT+l3xvuGW9S3o5cRnbx85jihYuG9DFaG1cDomrWtbL'
        b'5a957Z2hUXD5rTGuP/fVc03n10+pMR8bRy/TMKL8sflz3ZHoZalcLiqX81ipxcfGqoGa9TLnOxQpLmvTyzjzOn40i0Qv'
        b'A7j9nlSRfOzy56+c9LeVjMX69Byn72hBrzkLnm6NUC8nLqef+5KKsaSXa0Uvx+Nj9xy/v6Uph8tQIbcB8t9Tu/QA1HkK'
        b'LPm+Yd84i3lxenRY9cHtfNkp/QJzkLJn01xbsOpAtdz1YbfNOaZnLtUXYc0rZA2leksgjlUpvUBxAHGNNTXA5RCN77bX'
        b'U/9tXuIySk7JcnnRXQOJx8LvsfG4bACfyzbPrs0rTlyW/bsHict2XIYqPLXRO3l1w8Al8+cTxRiPZ974xEjifkOX32Lz'
        b'zJv3dXg8AzCtmzafH1Mb2uYvh17O65epajLGmleqJZhet+s7BSlv3wjlI1cPJvc8E6YvSXrZ4/zPVyxwiGkQi41PXbpY'
        b'KFYxe0UAWfZRM1SzXubkMu1eNK4fl/Ry0suMeplCF+Tr4fYN9Yg1E4TrKlXt7T2vq1f2VZAjnPlFoYkwtaSUhsXwwVz9'
        b'Bhcuh6wVKMlf7BoLREwxjDkOxM8glcsUzy/jQ3bfNMxSw+b5OKF5p5/Lx7c0Oz3P9/oMKDuvxg+nJy4nLpc9P/un01H2'
        b'bv4vpxJz2UVXcryLSVxOXJY6KLwvW28Zm8v5uvKuK8dBHHrZOM3r8Nx+jDVHgx8VC5c19ANYPVWIB5u4zM9lzt67lrkM'
        b'EINeXrd7kDeXJ6zrW1N62W9/AWQ9Os778HH5onfGJB9b1MdOXOb5uQtD/L2Jy7bX/+DH45Tq5byPvWasPFa1f8faa7Cs'
        b'UWHnb17cVGF9OHOHWrfi5M6BW2cR9GycfZoBGY7b3tM2fyutPUbdqNarYuUyhc8Q2tv45g4weEpSGodTN2HVQC0+nm2O'
        b'gUXu2OXX1mdOJ2ZHXq3AjlsIqG9FiUP8dwH060YVe1La3LYXBQ9uuva9rtw3DvOiXnObvgWQYgmIco1aI7id726brCCX'
        b'OT3V0Dps01u7cFmKX8BY56utI2VsuB2vfKVFqGf2qRWU7zgM8GkNzh4Ji8u+e23LZUOcC9h7ZMtljLkAk5fC9V6A2pui'
        b'eH5/b/zV3Y1EtYWHy1uvW+zIZQx/nqtHkuYyBTu4taoEl2P3LjRzGYS4jKWXXeeVuJx+f9l//e95dgm4/P4yFuN2bip/'
        b'n8fea1PAEf8139o61qIGgYIc4cyv8udzbphEzDjOmkbhZWHslyuXQ+YS2mNryBETMC+snpn6e4Eg3oxQLnMyV7Ku9uby'
        b'0pZGIi1DqYlkuGynDahrjra+t/z5xdd3Jy4nLivQR7FwmZOPxeHyjI62QnKZjqcAsj6kfw2ZdX6H97wWPTC+BvSyAT72'
        b'JS4nLnNymWJPk15OelmKy5B7n1O/0jdqvXxx1wyLfkOm5rTd16FKLycuJy7H6WNLcTnp5cRlzo8p++9X3tOd8z0uNQE8'
        b'a5SvD2AzT+x5VbqP7VjGcQ3dY6xzVofHGmLvl828qFgMSM/sOpZkbkvGYSgvsOdlhHLZBMQ85hpS98Pl5kQ9FkUuG4dc'
        b'dtlTm2d2uSYvNgBpvzD21Pa5bfYUc50xezYtMQ/wly8uUTAvA7Q9QM/5l06b5zkWWF6DEWOAOHcDtH1UaH8ITHXDtrb4'
        b'8otKe2L0ALa5lrcXIb0HRRy6zsuVy661Lp9NTe0tAT4AlvduAuq8CVwf45mD1HPU1Iti9qtULObycjGYAh6xChbPFeIJ'
        b'48TYwqtGIPRRoVzG0gUGaH3UkPtQ60rqfswouH+eXjZV8hajbnCxkrNWQ9Vr7j/WQcCFnuMfsyaiXpRrDSmuMULPFpKz'
        b'GHUjjykurHQZS0v+htZD397PBKynIYgrar4bZc9mkOqeAT6+2/aH4MAdn/WsHS6vaBpCwAiKmOFb24bVZyjgslQNKRKX'
        b'jTIuY9VhcMh1Di5z8rGoXOZ8Ziku43vLG69qKbxe1vE7IEkv69Hp/nt3yvrupJdFfx6bQvMmLie9nMdlms/2dwcRv3cA'
        b'Ao3vuoaGoEZRvwfRMi4I122umk/Zz3B+qu2hschLqn7JLcfbHhtkUTNC5pX3bMAQq0DwvUYo76jzyBDEm6+Gzcs9G+7k'
        b'xVfP5wvbFyiu8z57QdlvaMsRipgPecfB2ZNo299quVxJz0IOd8AhnqGKV5T3dck6bOMD5Hn1gLTXgBi3UvylzccJoyYx'
        b'9nIAfF6ZC5ft/Gd/bc5dYzlqqbSPnf+9b1+0NPnYBfCxdf/cF8VeSPnYhnhPsZ5fxite8PZCBc9G4XVz6h0XH5vKYwzR'
        b'RJq5nD+vn3+xnzI/WYrL2nSoVM+MUye7/ngBEpd9z0FJPgLgc1lDLyrFZYoaIsVlimskuBziY7uMRZ2bwFiHT3wmPpQp'
        b'0wXUOgX7XYC0D6xHj/j1NjY+tq3/7Mrlan6bAU2+KJ6PjTEXIMpTAzL+g4a+neKg9c93fbM5QC9j9ACSvMCPn7Fd/Ynn'
        b'VSS9HONeS80LQ+txMEXzXmP52FIxo83HphiXcx2o5+VfV/9067SPz/8XckQCeg=='),
    (421615,
        b'eNrtnAuQHVWZx7/bMyGTxyRDMnmHyYNJgmHymjyEPI9GjVBGogRWEIlEWQRjAIWKFVhcFNlFUHcRMUEJLwWhqABi2A2K'
        b'sATLJSgWDwmhIGYxtbJEak2KbAAJ7K1iyyGbe2+fx/c63edWddE19O3T55zv+37f/9+ZAQBYtRfg0o4KHPntCnzitgrs'
        b'e7UCtz1VgZv2V6B5ewV+PTGDtbMzuPjkDN5eUoH+z1Xgx89W4I3RGTz+/gw+c3oG983JYPCJGfxlSQbXrM2g5cIMll9T'
        b'/dl/VeDLCzLYfFIGt1yUwYXV//fp6zNY/4EMHvu7DO78agZTbs7g0dszuPQX1e9trcD58zP4TnW8xdV7dF1SvWZDdfxl'
        b'GTxYvd/QyzI4bWP1Pndk8Pwj1fGWZrCv+lxv/lMGo6/KYG71+qfuyWDOpRlcV71+x70ZrPtaBm/8NIPLN2Vw/hMZPFn9'
        b'+WvfymDm5gyueDCDj1bvd/rTGQyr/vfs6vWLH89gxd0Z3PO7DJ79bQb9Xsrg6Zsy+OZDGRy3JYOO5zM4577qz5/MYOX2'
        b'6pq8nMF/PFyd7+8zWPpCBgP+J4Mbq+cz92Yw6U8ZbMqa4IbvZnBKdayrd2Rgqve8ZFd1nP0ZrN5Z/dlr1XtWj39paYK1'
        b'rU2wcHgTpE/6pE/6pE/6pE/6+H3M/x15/99Y3qvR/U3ANTGvjwmYu6lzuF5T1DU0JVlDsHgeE3hNz8/ndC8iitWUy/HG'
        b'oWFcQyOwhoYw5jlj4///vP41j3xuaKTzKupYab/8x3rnc/J1nQ3uE1rDocZeFW8NUy6nsfT0NpRcdu2rZcca8vEFSJo6'
        b'xaH9NWks+lyGwHiWrhvU2iFxGWcsk8aK0reh9CUMc93gmldRvS/O/ZKph29vrxDmuwYPkSqepXobrjwtYi6nsWh77OL7'
        b'oh85p2+KjYj2K1Yu0/bhLloPIPnYSS+nsWLmMqUflXd/43C46tX88xs6u0CHj42xPrZryDlWvT4few01HNRr6JJrofq0'
        b'0VgGIa/rPWutsbDqBheX89Yn9lzm8HtjztnE5VAuL1nWkricuJy4nLicuJy4LMxlvM/cWcMC+BvKZfv4/OOvJv31fPK+'
        b'dstnc6mFjRhkc41vroVcA0jPgFMPv3KSjXdhCOZIUQ8xx+L8GIv9MggxLBmHYNG3uOQyOHK5CHHokqfUuWxSLlvlNXXP'
        b'Vm+vOXOZm8t8PfagZZW/nt/yr9ORc5lapxTZc9DAZZu5hjH3s3d2Mq6hBJeLpJdTLvus4boDTY4+c4gvUXte/z6gP3K/'
        b'IaX1yhKHIJ7Ln/9Id8rl4H/35eNj+3LZx8fG+G7ysbXncnG5jKn1gGANy6CXUxymXI6Nyz57ga2X3ddw9XGtStawCFym'
        b'zeUrt/UjzmXDuIYG+L0vH+1p+/yH3mfdy22OMQPE5z51AwifGSt+KPpq1/magOtDY486BrDXwXfvwKLmA9IaAsN6cuaI'
        b'67xAqJ5T5BR1D8D3bH++aa7QvPy/++aVEyy47KoxOb3l0Ly2f4YTTp+EdM9Y+16usQzj/TWMS7lfPlz2raVAlL92cdhx'
        b'zWiisSDlcnT5W7T60JjLX9zYn1Qvv/u8smcwA5cpem8A/l5R7zupmS+MEdLpUvrLKNovjVw2xHtHuYaSMWkI1tCArh4A'
        b'IO7ehpvLoFQvh44FwWNNvK496WWi48s7hhVIw2rRy8DIZSDN5XMf6Es8VtLLSS/r18t4z6SXX898pRmlbvxkRZPTfR54'
        b'pjnyXMb0HCS0g2ath8EUqHMfCNRWRecXKInDsvUAaQ3Ly2UgYEpZ9TJEul8a5tX4/Lz3jUpcjorLSS+nsTi5rM3H9vXc'
        b'KJ8h+djvPu46dlZE73HK4GO7cAeLy9je8qHnHzxxTvKxk49dMh8biLkM4P77kiFjgeVcfGpU4nLsufDK9YMKwOVGH2wu'
        b'29QNw1A3EpcTl8vC5Ubx6pK/bnr5qe6uQC1Mqbtt8xn7+fOPK/aPEPJ4seZCvV8U3gvWuAZ57+z08vBVY4h97JA5Ur9r'
        b'APDnMgjFBtYacvk2B58/NKSXUJxo8Nbyv3vV6/McfWzj8Y7Kj8ur+g8QyuvQ/QXC/OLzYw9MyZjXLQbtAJGNZetjG9DL'
        b'Zaw19GWldr0M0cX8Jc7/XqJInoMvK225TKuXafLO/7zfzlbg08tu+9g84khiHYGzR91T5jOOi8GasnAZQ99p5LI2vayN'
        b'yzJ6We4ZtOllKS7762U5Hyw03+3X58V/bGfkpgEZRhdJL8emzcuol7HjsOx6Wd67i2VeOy/I127X3D8Rgcs0n9Nv71WD'
        b'/5TvXzh7AAjkOVX94fQcTOA9G+9X0/1TGddKqvcL5TLnp9EemgY/p2Ar9t6BhbcASPEAHs+Mk8sLBkxj7LE531Nw9oGG'
        b'4HkkP9TeNbDk+4o1I5H6Dax8lPKxMZhCpSM455I/7sKVhxHNUYLLNvwC4OtLMeLHtt/A4jL1Oxcpv4vTO8K/f8vVU4QY'
        b'7ZJ7eXGY1/e5cjm01+Lh8rjfjCHoN9yu/+OQVmU+NjWXqWJGuofB1Mv1tCrkcMclT6k8c00+tu28QnoAKs+QQsf5jbti'
        b'71ihHDTePx+/pIPYk/TVy9xcxsxZ+zq/4YT+3jG5+etHOs6Lsyek5rJBfAYAOi8rcVkPlzW8L+DUy65c5uw/qdndc77+'
        b'E10K6qHb/b89pF0pl7l9bMzeD1j2bt9zk4l9bOp3Hzje16/XTkKIQw6N4L+Gd35pCGMPoD2XXXxsauZie6Ec8zIWXE79'
        b'vGTP9thVXUpz2UcLY+nl/GPX6mnEdT7/eLRPd4n1MqePrUEvc/bzobnsopdd87TMPnYsetkw5q9kzBd1LGjI1Tkr2hwZ'
        b'B4611xDMl7PfhoD1oWKchDeL71W+PW0ugScAxPFmGPPXlSl5rHF9ztD7SPWiAG6sxIptI/RdCq1qGGu4UXYf/Bh+49Hp'
        b'FlwGi7n55CMQ1kna8xNvmeI9r82v9Cfl8hN39Ckkl+X8LmouU86RSsPacBkrtjn1I5aGNcSxwcksal1AwVMN/Yb/d1/4'
        b'3lEBXA7dawB+7aNBL9N6Ss+cN0HB+xp8Li9f2AVx62Xa3uPsn09Rppep10pKL1PrCCweadbL1D0qQMxcdvWx4/k7nJy8'
        b'7jm2tIxE4jJF7eLMKXx99M+LFgj5AGXQy8Xh8g8fngC4OqvsehmfXyM7hjk9w3+PGyRUA6m5bHs9to8doiul+m3//b32'
        b'yXEiXN7zUhOxvyfPZbl5JR87rr/DqUEvG8Z5Yfv2ku+Mao+1e1u/xGVUH5vC7+Xj8l3nznKa19ZTpyvWy0XisoHE5cTl'
        b'xOU4ubz+PyvK1hBnrMuu62Tisu7PcedMtPTibD4Y75Js7w857w1Crqk397x18pkXRW9Qe92+9bVjIP938SDgGgi8xmY9'
        b'8+6D2RfF+MGaF1adp8zTkFwOjSWs+2DEfKM5U+QpVg66xq19TJ526xSFuWw88s619kJgz5+/X88t7xbiMlhw2adn9o1D'
        b'gxDzEJjLhjjfXes8ld+lMZcpmWIfh32P74XcY2u8BiuXMT3bQ8d6ORsTkIOu+eVzn0N/Pu/+QR71h0Mvc/ctLjnIdR/7'
        b'XL7jsg4l66OpPwTvXNbdh9P2Nmc9PwjFc8Drf6juQxmHoXo5b15GWS4boOwzf7mhDTHmJfSyQY4NzNjD4rJBj9XOCXMc'
        b'/FJ9XNZ3jWsvx+fbhOVgiD7F0t1Ya2gA592iL1OKxmUsD9YAPpextB5VfvnmNbWvhZ/LX2ruJbSGUlzOz68B8yYwxYZB'
        b'jMP8efX/zigGrRei3UIYTfkMWP2Gq2fl9vzXbmwGPN8ew++S1MvG4j5Yfa9hz2X8vqXeXoNw3mnqsbHqYWgeUdZVtzWc'
        b'sb6Tjct8PRt3LnN4sFjrI8Fltxzctms4AZcN0PKRum6UgcvUTMHicqiOy1sfg1jnY+Cyj17mzC9sj8tFL5sGta/23D88'
        b'ptvBZzNK8hSzzwGm56GOT861zR/3x8vL8PexseutDyt950Kl9QBkNZFGDWsAx6uh6D8NY04ZpFyjWE+3737jCwstdYof'
        b'l916Ue1c9qkDh85rTctCBTEZN5d5e13qGoK/7zf3nkGsYePm8ud/NSgSLlPoL81cpvasNMwrtM5QcjnpZUm9fPSnKoxc'
        b'xsrNnvPm2xYlvdzg+OgprZHoZSymxK6XKdYnFi4D47PFoZcfmzonCi6vvr5PYfTy5dd2RuLhJL0c79/7KpKPbUC+3w6Z'
        b'lyGOjbLpZYp816CXax9dr4904vLvLjyqZHoZh8uvbH8voxaIxccGoRqiTS9TzjFWLuPE1U93jRPSyxRc1vXeRPf7ZeqD'
        b'1seef2Bg8rEZuMybL3Ho5VeObEt6OenlSPSyAXw+xqKXKWqIFEPj0MufbJ4H0n+777UtR9fpBRp9XGsCeNYon3NAug+2'
        b'L0TNlPz7j9rZYfnM9j3bx44+THmfJrUXGj42z0OZXxh9F1fdyLsPdR3gHJdaR3B6iT3H0otaiLyUvPyplxfGI3egYS96'
        b'5tz2nHFCuIzpWbnWDSnPh48jP1jaD8L6TwD9nKXW4KH3tOlFfa4xhPexjQ0fje8b51Rctqk/hjGuZHwz3p6B1n+mqyG+'
        b'XPbP5Xt+dHTNa3rP6JXL7jAuS+llLG9Eg76jyn0QyF8KL5HCP7R9HhdWmsi5TOk/SHIZlNUKbZzl88xfXTqQ2PO3zWVJ'
        b'70uLj+1fDxf1nS0UtxzcxH42fx+b3is2yuqMj14uq4+NEQN5fQu2j40VM0ZxrFL41f7jHvHVJoIcxNRf/HoZpzf2uQ++'
        b'j738G+1CetkgfZczlzXrZQOa9PLgf6sArY8du15OPnbysWPxsX1+zs/l3vOGMfjPXD62Qaw/Er4rH5en3tDNyGWp9cTJ'
        b'0/0zZgMtl0N5mrhMz2XHe84cFqGPzcllAzJc9qkhGvyud86X7JmFuI+cdf6dT9vEJkaN5n//57M2kOkZKHxsCk3B2edg'
        b'xgZ3/lLxS/rcdl4GeSwq1nDHoVZuGuJrDOJYLnrZ5j62Y1HXVQAO/3PcyrGOukCzb2NAxhM2ynxsTq+v9j2XndEGYT02'
        b'tY/dKM98+MW5zsZiXgaJyzbxTpFrsfSZtc/fvLiVuHbxeV9+fZQvl/Py3ZbLPecbrhwnzuVjTmkm8LENxMFlityPhcuc'
        b'GiT/OVcOfC/Ex2VKfiUu83GZs/5g9cll4jKvj/329k4hLofGFbZedpvvFb8cwRiTGnxsDr9FOk9D41DaxzYB/JLmUVl8'
        b'bGq/l6IfjiXf48jlXQdGOerK0L2m1F+6uBzPuHlrKNnzc3I///kv+F57QbksFduurDTE88q7fyh/pXQu1lw4PSvqnsTn'
        b'Gmkfm6quUuqvnvOOnV0EXE4+ts73y5z761N7XXxsl2tsdWXefhbNx8YYV6OP7bYXm+48Qqg3pu7JtfrYHFym0nEAfBrT'
        b'xQeQqttxc3nNjRMZtX/t48TuXsr6rhAuGwIuh/i9GnohVy5jzEuOy5MXZ4xcw/J4KXwDqnzE5DIl43g0bMj59klTnZ7n'
        b'Q+uGNchVynjm5DJFPBsFOcKhYel6qh/unxHASow1BHX5i1O3gYg7hjHHKbxlDblMcVD3D76srM/l2y8ab8FTl35eN5f9'
        b'f9fs4Otf3DZCAZc5fdoycJm6Z3bbr03jRkbOZW29qxSXNfCRgnGJy1RctuOpgaLoZdfnOe9To2vOa8PN00k91Xcfr3+4'
        b'LXGZ/fcg5Lncb2hT4nIhuGwI4kQzlw3o4rKU3jEBXDZJLzc4/nRgYM157T53CBuXee+T9LIWLuezMiYuU+dI8rHLo5el'
        b'/Ae37/7+D61CetmGy1h7KsPlOQ/0rTmvJz84IfnYav5eJYDefsC/npxwfkfishouU8dG7FwG4mfT8F6AVi+/dfdkJL0c'
        b'o4/ttl+j/zwGcX389v3kf3iPOJeb3t8n6WX23/FMejkuLlO/N9HL5asf6Sf0/qioPnYIT2PkstvzXNEyDXF9iq6XNetW'
        b'6vpA4WPnMcWWy77noCQf89ftc1sPi9DHlsoXzn6Auj/RrJd7zkeuHW/B5XfF89iM2MfWxeW/35957BcQPnOZfeyi6mWc'
        b'OvPFuyYFcBmDBZh6mbOPjYXLRfKxNXNZY13N08s2PnZ59TLN36rifLeCs7aPn7moBFzWpZfv/WQ3sY+NpZcNSOvlWLh8'
        b'wX3DlbFPM5c5jyL52PHpZazfX77p50eQ1pnLfjQu6eWS6+WVNwyMRC9T5zWW3kw+dvKxY9HLNjwtjo/tuv5DTx2swMcG'
        b'kOcyVu1KXLY9Oj7eTKyX4+DyH36zIHIua+BjjFzGOd5nBkaol218Wtv8Kh6XbeY1e3cXKZf3bFqQ9HIJubx+/ajE5UL/'
        b'vS9telmbj62t39Cml4vkY9c+f/H4Dot1B4I9qn3c+pOjkl4uOZfPmDqkQFw2UF4uS/muxeTy9Q+NF5oXpV6GOrkNFvdx'
        b'6QGoWQAsTHlzy0iLeUnpAgN8fY7buO3b+zH2bDF6cb6+jSuXQ/LRdixOfwZjH33mFbKGUr0lEMdqLH0aRS9kIFzD2nI5'
        b'lIP2XP7LxZ1RcLl+7yLFQc1cbvTdxGU5LvvGA1hocG4uY3y3Xi1JXE5cPvg49aUWAS5DA57aeNR5dQOzHlJ5743P97w2'
        b'yNEHMICtC94yR4Gc34LFJso+KpZaFKoNbfPXhjtUXKauyZxcxhgXiHItJPdj6aMM8bi0z/PQ0xUkvRyLj41T5/9m1eHK'
        b'9HLt4wOfnSseq1tWjxXqo4Bxvkkv69fLycdOepnTx6bSMnk6FlN7gnBdxa+9T8wYYDEvqRzhzC/qPp+iPkuNi7V3IUzB'
        b'mAsoz1/fGgtETOHs2Sj6RlD8bD1H24ERQvPyr6uXbDyGkcsy3jJn7k8+ob+Fh0/L5cWL+kXCZalcLiqX85iC6cFS3IfW'
        b'RyrH3xUxIOPnaOBy7WtOOn+q0Lz86+ru0zILLlPxNGa9XPvYeviImvPae0Rfof6f+j6xc1lDP5D0cvo9KWpPrAxcxsmj'
        b'H5wa498VSVxudGwcuECBj11MLg9dNjTp5QbHz649NnFZDZexekUN/WS5uKzBx87nct4nhLm1aoZrrfDpNzC9u4PPn3mu'
        b'V5314expgTj2gCFWAXj6Lk4dRN1bGo9cbrT2GHWjFuOwc5nCZ+B4FxDy7FhxZUBG7+Cct7/aqqyvpvLxbHMMLOuqTX5R'
        b'sMAml7WNRa3dOPwWrL4CBNat5/zyFW1CtQszx217UfDgpmvf68p94zAv6jW36Vsw5uWrRzi5nH/NrLd6E/elUt/l9Mpc'
        b'uWzLUwBZfoFInf/tmmMd9TKFdqt99Jm5UOi9gGHcL06tqq1HwuKy75rYjmWE9iKEy67zCllDoyQHsb1rCm+K4vlDvG4q'
        b'LYPNZVc/iooLwBQzRi2Xl/1sIfDp39D7S3CZwjcwxLWOgssG8Lls8+waNEuIXqbmsgaNmbjMweXFd7eBpt+T+symsUJe'
        b'BE7tXfPd3pbaQDpHaPPr673GK9CewJhTFF4Wxn65cjlkLsCQa9Q5guUth+SUURa3IfEp39N+4Yy5QvPCrKv1+mwK7QnC'
        b'+QtAo60ac7n9pTbSmmO+P0ScyzbnnetGKONj4nL699icXDbEz182LmNp5Bi5TKuXtXG59wuznZ6n8s1pFnpZSgvo4rI+'
        b'3Ro7l/OYol0vU8dV7FxOepnniIXLfD72U4+3R+1jLzp3ulofe8eYwYnLyceORC+XwcdOelknlzXqHf7PrR+a10CjQ06/'
        b'YFsTwLNG+dQZyPEegGhe9e5jO5ZxXEOq9wL4+3XbtsMd50XFYow19BlL6iMdh6G8wJ6X634ZpDU0StaQulevt26UY1F7'
        b'OzY5ZlvHbNbnnc+OhwdYxKqLXxeyXxh72vi5Nz59rMOeAkJs+MYqKMgv1/WhmBeWRgDLmLZfq52vdgb2onnz9o0x8Jg7'
        b'Tn7RxiEg5pfPvHzjxzjWVUxd6bJfBim/KPQ+RRzaztGXyz61LqTf84l5Kn/VJ08bX3Ng6RALLlP7RXzXn3XKMYJcxupp'
        b'Kdcco87bchkC9sKA/b8VpfKuMa/H5jKWLqDwwLH0MrVHBCDjmWPdP7QHAKD991qcrOSs1UAQ2/b7+4uD3iNj9mxcayiV'
        b'Xxry2r/ePntmK9C+X9bWIwFDPfSdV0j/ZoR4gbVuUs8mdQ1HXfX1HRKXG3H5rVuGsXGZt5fWxeVVNw9W0A/LcDmflaFc'
        b'dhlLS/4WictSHKl97B0wXRmXqeteLFzG8Oe5vBQ9enmOmQ2Jy/Hr5bM39i8QlzE0WpG5TOH9auNy7HpZ2zNTcpnms+n7'
        b'w4nfO1B57y5raAjuTx17bs85f+vhhGso2QOAgpoZOhfOT14PYAIYR73vLv019bwAsc4bgjojxSxq7WCI1zBUR9jmHjjU'
        b'hMZjnTl2HkEMSHHZEPcb2nKEIuYNAZfdnvneJU1CfgJVLtfTsz7X2GrzEO2pac0bcRnL63Z9p0DtJ1B7HQZoGcrp1Rjg'
        b'5zKllgGBPZXysWnzaMfu+cS6O/nY2t8vH39Wd4CPjbFWIFirqX1s6j3F+i6nVxyjj805L0ofux67MfKuPFx+cPMI4PNR'
        b'Y+GyVC5r6wcMQZ3UwGWjMDcTl4vLZSx2y3B59t6BDlwO8bFdegDq3ASmHLfxsQ1jzeHzpf92xVjkdwGS2lZbz+9T/208'
        b'alv/2ZXLjfp6A3H4ouAZpyFzAUHPh7rOUPftWM+P0cuFrf8d+/o4+tg4NfPepcOJ/V7NPraUXpbKL04PxICMxyKjl2/8'
        b'9EwHrWerl0OYos3votDLUv2htr4xRr3M+cw4dfV/AQdMB/M='),
    (421590,
        b'eNrtnA+UVmWdx3/vHRBmHAZIZxgGGEAYGaHh3wiBO+ATYVSSZamrVtqam23pnlRMjyLGhrWewvQoJp3KhWM7aqu2auam'
        b'IZF5shZUxPVPm2ErHIK0XU6JrUT77mGPs8r7vvf58/v33Pe559zj9eXO89znz+/3+X2/d94BAPjMXoCVnSWY/NUSnNlf'
        b'gn2/L8EdT5Xg1n0laHiuBE8encHlczK46rQMDiwpQcvzJeh/tgR/GpvBlkUZfPqsDH4wN4OOD2fw+pIMbro8g8ZLMvjL'
        b'GzN4229KcNmC8r+fmsG3r8jg0vK/feKbGaxdnMHmKzO46+8ymLm+fH17BldvyGDIz0pwYV8GN5T7W1xuo2dFBnd/q9z/'
        b'BzP4Ubm99lUZnH1XBpfdkcGLj2Sw//0ZvPq/z3VdBuO/kkFf+f5n/jmDeSsz+Eb5/l/fm8HXv5DBn+7L4JrvZfC5JzPY'
        b'Vv789WszeMe/ZLD64Qw+VG7vE9syGFP+7/nl+9+zpfz/383g/qcz+OXjGYzcVW5zXQbXb8zg/T/OYNK/Z/C392cwYmsG'
        b'5z2XweA9GezYlMEZvyq39csMWl8tj7V8PX9v+fl/m8FDWQOsW5PBx8p9fe2F8rjKbX7hpQzeuy+Di7dncPNrGXSVzw1D'
        b'G2DlsAZ4d3sDpCMd6UhHOtKRjnT4Heb/zrx/N5Zt1WrfBNwT8/yYgLGbKqfrPUWdQ1MncwgWz2MC7xn4vP9zxxPt1RTL'
        b'8e5DwziHRmAODeGe59wbb/28+j37h46KdFxF7Sutl39fB4/d6ybXaCc0h0OFtSreHKZYTn3pqW0ouexaV8v2tflTC5E0'
        b'ddqH9vekvuhjGQL3s3TeoNYOics4fZnUV5S+DaUvYZjzBte4iup9ca6XTD589rXBhPGuwUOk2s9StQ1XnBYxllNftDV2'
        b'8X3RlUOa096IaL1i5TJtHe6i9QCSj530cuorZi5T+lF57RuH01Wv5l9vGd4DOnxsjPmxnUPOvqrV+dhzqOGknkOXWAvV'
        b'p7X6MghxXe1ZK/WFlTe4uJw3P7HHMoffG3PMJi6HcvnzJzUmLicuJy4nLicuJy4LcxnvOOE9IwP4G8plyv3pmgtrMSi8'
        b'fnCPTdf4pZjPkHwIgF/bhI4Ft/1/e3yyZV+cR7X+K3GHeo/5z+1PzhzvEYMYsZw3b9xcpsqHBz+/+rZMSKdAAeaQO66p'
        b'a7ZauYOKKdhc1quXT2xqf+N677TpyLFMrVOK7DlwcrnaetmMNYy5X949mXEOsblcb3o5xbLPHC5qGuToM4f4EpXH9dRH'
        b'm5HrDSmtVy/7EMRj+Yy23hTLwb/35eNj+3IZy+dx/dnkY2uP5eJyGVPrAcEc1oNeTvswxXJsXPZZC2y97D6HQ/qHKZnD'
        b'InCZNpbnn9hMHMuGcQ4N8HtfmNqTqh3Ka7fafvGnmiuO679vmC5Uu4bWGDzzhvfu2xDsmRB2YM2D77qDRc4HpDkExPkE'
        b'oRgxAeMC4nyO9bNS/AJlz2aU5dWB8+FVvRZcdtWYnN5yqPdl/wwPNR2D1GasdS9XXxriESLvK4TLvrkUiOLXbh8+cfdY'
        b'or4gxXJ08Vu0/FCby0N7hzlyx18vb33hCAYuU9TeAPy1ot53Us/MnCCk0/HHoqPejp3LhnjtKOdQck8agjk0oKsGgMji'
        b'iytX5L1T0aaXQ/uC4L5OObk16WWic0Xr6AJpWC16GRi5DKSx/PoNzcR9Jb2c9LJ+vYz3THr51f/nQSh5Y/H5DU7tnPDH'
        b'QZHHMqbnIKEdNGs9DKZAlXYgUFsVnV+gZB/WWw2Q5rB+uQwETKlXvQyRrpeGcdW+3gnjEpej4nLSy6kvTi5r87F9PTfK'
        b'Z0g+9v8/v7hpTkTvcerBx3bhDhaXsb3lQ6+XrJibfOzkY9eZjw3EXAZw/75kSF9gORafHJW4HHsszFt3RAG4XOvA5rJN'
        b'3jAMeSNxOXG5nrhcbb+6xC+WXsbxBsP6so1nv+e/pL/Few/0rTpKyOPF0keV79/zGNZ6Uew3rH4N8trZ6mVqHztkjNTv'
        b'GgD8uRyytw1xm4Zxv1HkEIp9osFby79/9F2zA7hsAK/uxch1tHxZsWMWG5d11MCcLM7v95oru4RyhSEdV+Iy1xz65hZg'
        b'XC8qLkvvQ7t2HrylVAeegy8ri6CX8fnyjRuHgQyX89fxpxsnKeNy5Xb2LFnA2C+WZpHKvZxcxtD+GrkspZcB4uCyBr3M'
        b'+Qxx6GV6LofoZSkfzH9cpr8daX4494lRNYfx1L1F4nKR9DL2PgTl+zDG+DKFjOV3LRub+7MPvHgkApdpjtWXD67Af8x3'
        b'JZI1AHjuBWrfmNNzMIFt1l6vC9dPZ5wrqdovlMucR601NDU+p2Ar9tqBhbcASPsBPJ4ZJ5ZPmjaFscaWql2p68AQzagl'
        b'lg8e5y8ZweBLA1Cx74LTh9aYQ4o1wt3/Z//HMQq0SUgdhTWf1OMyjHEtxWUbflHUn5T1mM+7gBAuU79z0VAXVf58f/ss'
        b'KI5/yFVj19KD4KgZK/Nr0UUdRDnWPs/vfOho77V+9OrDCHwACg3rvw9P/adOpJxg6yFizAP1vGnXy9XYATk616bODPHM'
        b'NfgSrnswRC+7euYUXje1Rsjv97WNw4l5CgQ5itqT1MtlPO3gz+Wblk6q2P4/vJr/9zmHH+gm1ssG+FgsVR+GcNkIzWHi'
        b'cuIyPpf//tONxFzW4EfFwmVqpuvysXlqP2DJjVt2TQ2oNzS8+8DRmI03diPsQ24/za2vfRtbGWsA7bHs4mNTMxcAt+7l'
        b'GJerz5/qee6abdkFb1cayz5aGEsvGwirYWrn+Usmj0DZh3917Pikl1neL3PWNqF7T0I7hOhl1zgN0csU+ksDl7F8bA3v'
        b'XKTyBkDcNQClXn7zPU/cO8JRy7iy0hCMl7PehoD5oYgRKW8W36t84vvHEXgCQLzfDMj6eLasxBhLaDtStSiAGyux9raU'
        b'70rBKcOYw42ydvD38MuvzLTgMli+d8HVsPTM9b8e98kJFZ+n48kGJK3nv+7HntZSSC7r8/8p6gHsel6Sy9R5ksvrAMR+'
        b'sfZG4rLOv5eC87N//LVmLlNrECm9TMvli+ZMVvC+Bp/L983piFwvV77n6aveoYDLGBzRwmVqvUyRQyieXzOXud5BxMnl'
        b'PS/kc/nBWwdFopcp9obb/K85vROJyxpyV9LLMenlwU/1Ji6r4XKR9DJ+bb/krNFC+0Qbl23vr6SXjQWXjWdfurnc/eMZ'
        b'Tn09dlF3xXF9d9swoTwvxWWsPKNhXHFweX3f8YnLictRcFlun9QDl0PHBUx7xn9vHNg8zGlcfzF0FoFeNkJ7MnG5ft4v'
        b'a+aydO4Fon3IyWUDcXNZ69548/U9P5rMxOUYDmNRR/i243Nt0z7k1EEh91Qbe948+YyLQtdUnreZrcdD/nfxIOAeCLzH'
        b'Zj7z2hk4l46bRLQPtccyxriw8jxlnIbEsut4gagdjD1vqwWx4hRjvD77NnYuG4+4c829EFjz56/XpnNnC3EZLLjsUzP7'
        b'7kODsOchMJYNcby7xheV36Uxln3qOoOeD8/8x8HINTY2TzHuwYplTM/20L5uvrAzIAZd48unnUM/7xtyhEf+4dDL3HWL'
        b'SwxytWMfyy+f18E4PzgaLaym9Y/lL908mXHstFzevKEr8HkOvf7YKSNRPAe8+idvLSAgBql0SqhezhsXlm9jkGIQKyf4'
        b'1NUx6GWDvDfo9+Hql9uQuMzlH2L0Zc/lKzfPVlKTYKyFdt8Gu342gK+7KfKha/2jgcuh7XDtQ9e+bOoNzvrQMMQXlg/m'
        b'F1837phHHO9SXPZfr+Uv9jhymaq28R1jtVjC6evEvT1CzDVE84PRfoifQ+0VGKR5GDgnnDAb8Hx7DL9LksvGoh1fP4p6'
        b'z3PUG7axDMJxx+E5UHpfuM9/bqmENLdF87Gx9h4ul+W8gvw9cMULQ6Lg8vbrZkTN5Tj+xni9czkmvZw3Pwbkuczpfclz'
        b'mffvqbpwuZZHjLHnjfI49ZlPYHqeEBZgcYTDBzt43T767UJ5iTofGsT45WJlSDsaNZ0mDYv1/FL1p2GMKQoug0heXX5q'
        b'2xvXl21sIOCy7T6Mgcs+aw3C8VK5zRVNDVFzWV+tC8ryZAiXMeYKk8sGfV9tKI1j5HLIfBrAr980c1lD3aJB7wyc7/vB'
        b'yAAuh+43/Vzubuoh0Mv4Oacu9PKaSUCrTWT08prfTkDJJy/1HI6klzVwOenl+uEyxzuduLhc28NPehlLL7cvmCOul2Pn'
        b'cvx6GQRyEaaPjcVlrP3gdr0yayXgMhZDNXOZUxdwxrsGLlc+hw9uTFxW6WO7rfuOe6ZEyGUc9k2fOj5qLn+7a5oyLlPr'
        b'Zam45tTLOHvvxORjEz6bXr08HkJ87ND4AtDDVnwu376jV8jDqQcuJ7381nPi2qGJyyTeMrdeptCYsehlA0kvV9OwvMe4'
        b'mdOq1AK1DtecAMienktfkswC4GNKfvuLfnGYwz4sin8itRYaDpvn0R5fXHnDtwagfhdA0S8Fu6VicOA86bQeIq8gL35s'
        b'48LlHhN4j/F8HoMeXx9c2W4xduo9rI3pPvWnVi+FWoO7fX7OGd2WsWwsWGl7jyFsx3ZvAOI+dGElJpdt8g9FrtDsm1HX'
        b'DLT+M42OluHyvqvmIdTGGM8joZcNxK3v8q83Pj9PAZc5dYRhbNPW+yo6lymvJbmsQS/nX79z+2zGmNLgmVNoE10+dvW4'
        b'Nop97Mrn5U0TBfKGZC1K1Relj20Yx8uZS7XGskYf22UPcPvYWGwyQnuVQrMb4njJb3Pet/oYdTeWXjaA7WN//5E+Yr1s'
        b'QEYvc/rY1FqSyiOi1MuafWzMPZB8bJwcXh8+9jU9vcnHTj72G8eozzd6s1ufj22EfOyQvCTD5bXLpjJyGef6uXOGEXO5'
        b'8udzPzsrcbnu3y9T19hF9fSwfGatXObyuw5e/3DlXMR15MzztrUEJlvd2t+17W0F9bENxFELcfTFHb+cfi/nte24DHJf'
        b'VN6vhj1vCMaoQbO4tbP9h10EPrZNTWvbF3VeBeDwPz/7vW5HXVBU3waDKXI+9qBZPYy5jkpru2hYg6BzwYJTELg/KebZ'
        b'xoszSFzO6xeIYo2zpqWujakZPfD50Hcdh96m31iwueySN97czlGjOsW5fMmuSUDrY2vmskGZ/9E/b/N4BgCe2oA6D0i9'
        b'j+D2sbH1Mqcfi8VljHHVI5cp8pUBHIbisx6fy7w+9vqWLsQ4BaBjn/HMYxp91xh9bBDK4RTzZoj2obSPbQJ0pTSPtPvY'
        b'nHzB8nspvHr8nLB9W7OQt6+Xyzbj+srIY4l9bJ+1Dh8XfT3GqTF996Gkn8DZPs4avXLfKAVcNo5c5qv97r76qABWuvrY'
        b'vusIHrFvgJbL2t4vSHkpBuQ8B18fO8/HtdWVVHmVR38dd8bU5GOj/D4kCMwbRa2O85xj+jqJfWxD4GPnrWfysePwsam1'
        b'MBDnExCJWd3vl+Pmcv/uuR5rhK2XY+eyzzMASNb2i/oHq+KyXx6Q5nKI36tBl4X4ADFymZqnFB4vVu4yDPGIyWXMnMnp'
        b'VeJcL5zi9vt4g/6rycLbomIZxX6Q8rG5YgSrTep3DSaAKTasxJgrYNgz1DGCxUosRhiQ8VSxTmCMO84TP68e/9dHWOjc'
        b'ytx8dOvouuIy1nd8PtnURuDhJC7L/s1q6prZbb3mzGtTxmXDuEacXKbwhxOXeX4PjXM+MfNqbS7j8jQGLrs9z67bJlYc'
        b'189XT1PAZQN8XM6/vu3RqYnL5GuHyWUXH9sovI6RywB6uayhxs4/J318eBR6edfuhcRcrl+9POvisRXHde8FQxi5zNmO'
        b'1DumxOW3nhMWTYjEx056OellzmeTqjc49bIh5jLWmspw+WvvLFUc16h7jq4zLlP42BQ5X1s94J9Pznm0pUBc1uApYfkA'
        b'RdXLmn1sUDAuzDmR5XL3uqaoudy/qjvAB0hcTnrZIK9X4nLcXDbEcyjD5YZ7xyjWyzJc3nLyGEcuh4wzdh/b7Xk2z2+0'
        b'8AE05Bx5H/s3fz6csX42wFWbyXE5jym1uIwxFlAev1hcNoR9aeQyZ7/UvoFmvTxw/a9LWpz08tMjxiLyVD+Xlx3ZgTQu'
        b'A3x6WfI9SD3p5SJxmVMvc8Y1hV6uNy5z+ucauAwieXX7gqGkPvamS1sKw+WXbmvwWAutPrYuvRz795fHfnxS4nLysRnZ'
        b'yslHTl0p9Wza9LIJ4DImT2PwsSv3debDE53GdenwtjrTy7FwGRT0i8Pld28/MnIua6hjNXAZiH+2qFyOWy/XvqbkMhXf'
        b'+bkc9jckOVmmmctSeaaYXI7fx46Fy5p9bD4uf+mVBYnLmN9fvquH1MdOf+9L1sfe8JMeBVzGyl2Jy+n3sWP0sbHerSQf'
        b'OzRedm+dGQWXD1wbopdD9GCMXK58va23o+LzXLW3N6Buoda5WDGVfGyNXN6/aQgxl/OuqfhVbz429c/icPlD01qUcZnz'
        b'pM7PeVyGKrENFu24eObULACWeN/16hiLcRnGnIPlidHqhXFbJzLWbNQ5jVoTufg2rlwOiUfbvjj9GYx19BlXyBxK1Zba'
        b'6nkp/4RCUxsI17CJy75rfd2MhYnLKDEly+XWbGziMiqXbZ5dSmsnLicux8xlqMFTG486L29Q7jEuz9wQ1xv5654N7xLW'
        b'Fxj6FJjmjcKPotZ9BjGWa8UKB5epczIWl/PmByuPYb1ToPLb85/n9V90CtdRVHmPOpcaqC+9bJDyvM888uvli7JpQMtZ'
        b'2jia8ZkpQnpZg2ee9DLmWmw/pj3p5aSXGfUylZbJ08OY2hME9hiHfjl0XHs+0KogRjjji0ITYXFQir8UmgWLKRhjAcSY'
        b'AgUxgqWFDcjXbBR1Iyh+toHz+pvahMbln1dPv76TkctS3jL+9fUrKz/P44vbKo7rvFNGJC4nLhNzOY8poVx20ctUXn09'
        b'cxlAK/uK9P3lJ1c3i3O5trfsy2XbvXRoO787Duv3bXTp5VvWlhhzjgY/KnGZm8vve5D6e1KcejlxOX1/mXN+dOllOy4P'
        b'3LMcDiPlcvw+tkH0EyjXPT4uf+eBDkhcrn4+tnV+JFzGqtM0c5libwAkLnNokxi4nHeEMLdSzsD21kyNWgOfmyvv7Koy'
        b'P9r8HKx8iBWDWO84OK8rj2v9B2YQzInPPNvGb7W5x8gbtWpVrFimyuEhtY3vmgLQ805K43DqJmrdjVV7G4RYNjWYmffv'
        b'1eNr+kemMtTSgBg7VH1xclBD7Lu9C6CfN04/gUOb29aigMBN27oaAuefIr5sfAADOFy28dhAKDap3y/gXO/8YhOzRpDw'
        b'yly5DI5cluIXiOT5W46abzEuCq84/9w5f6FQzcyplzljU1uNhMVl3zmx5bIRWgtqLmOMBYCXHdTvBSjyG/Xzh2pbCi1T'
        b'RC4bYi7Xmkc9XKb7WzSHfv58b3Ng+xJcpvavqD20xOVic9lA4nJ9cHnpxSNA0/ekLv3ZeCEvAif3nr28o0aMSbBYm087'
        b'cN1z5yQhDkp6y9heog1TXLgcMhYInE8NMWIC5geLKSEsMMBXN8ZR034YFgiNCzOv5nEZU3tSaiLOdwc2dcvA+d7lhxPn'
        b'HIAYuLzqD90KuKyhHkhcjun3sf+wf7YQWzn5WBwuy80nNZexeBoflx9YO9fpeabcPSPpZTXvautNL+cxRQuXpfaVNr1s'
        b'CH6Wk32Jy8XQy1h+uFHMCyPO5VFDGhOX65DLf7NxVuJy4rIy9nE+G0D9cJnjMBX///bOvpyfcckJ4JmjfOsNm3Fij6ta'
        b'O7Z9Gcc5pHovQL1eNuOiYjEgPbNrX5KxLbkPQ3khNa5K+zGkL5M7h0t/18kwh9T1cLV5o+yLuob04afL/LiN6yPLOizb'
        b'salpbecQY01dxu+qQXzG5btXQUF8AdBrNIxx2eYu3xoAY1xgsTcAaY+B5T40BPFFuQ8BMb58xmUzj1g5Ckt7uqyXQYov'
        b'A3hMpNyHlc/5TjW2T5zaxnztsbxyVifQeuaY/qfN3vDlMqeXxedR/+edDYJcpo5frjnHYAp4xLJNbIHFXNLuMb/7sbls'
        b'AEcXUHFNWi9z6FyJWDaAVwMAMeOAKQa5c3XtHHTe0lkEXBg4f7+zmTFmgTGvUnnL0v0apHybV7eAJQtMAFO0xa9ByMOY'
        b'XopmXmDNm4ZnM0h5zwAtf328L3DgDoWGjZvLz7ZMJGYExZ7RkDMr3z9xfzMBH6VyiDYuY8xV4rL896TqmctS92jmsq82'
        b'p/JS9OrledlC4jzD6XHFrpc16HSc/HDrmJDfx0562T6ONXPZgAyXtWl5DbUEJZdpjms7Wh3fO4TGJqc2B4dYNox5Bt/L'
        b'feaKQYRzKFkDgIKcGToWziOvBsiLS0lPxqW+ph4XMPhjFDrIRBg7QNwvZj1vG3tgmRNMbl9beuYT7AGsPO+zFpT1hoa6'
        b'zhDv+ZA6CueZTz63XchPoIrlanoWcrgDDvsZLDQmAD1TsOc8b34wvG7XdwqcdQvF8xjFuZGC6dhcptSeoGhNqX3sgeuu'
        b'pSVGXw6rJtTAI4oY4eyX07tz9bEx5qTIPjY1I7C8WU6vOPnYVD72YXcMV8vlX80eV0guy/3eF0U7mn2AWLhsCPNk4rIM'
        b'l7H2pBRrtDFOistY7w7cfvY79zQS+tg23jIwxSYwxbiNj42Tl9ZM6VbsS2O8C5D0gbXlFh8f0sbHtvWfXblcjfUANHUg'
        b'hZdI4c/bzCFFDWkY8p60x07tS/D5jfevbxDRywf625FYmfRyvN+TAmX5WQMX3GJ//SO9BD52CFOSXtZZs9WDXgZlz4yT'
        b'V/8HQckJrQ=='),
    (421582,
        b'eNrtnAuUVeV1x/c9gwyPAUYQZIYBZGSQp7xBFMinptJlpCWpWksVkqw+NBgJ1urSqFXx1VVj1KLFGm01QWikrSw0xISo'
        b'VZNVY6oRtOHRIlbT4AKbaqyEpIbetehijNx7z/fYr++c7651Vo7kzDnfY+/92///uTMAAMveBbhhRAW6vlyB319bgQPv'
        b'VWD91gqs2V+BHtsrsHVMBl+cmcH152ZwcEEFBuyowLptFTjYkcEPT8vg80sy+M6sDIb/TgYfLMjg3qsy6PunGfzeqgwG'
        b'vVWBq+ZlsPmcDNZ+MYMrq//fH96fwX0fz+ClazJ49IYMpj9UPf+7DG59MoPm71fg0rkZ3F193hnVe0y+NoMND2Rw9aIM'
        b'nqveb9iNGXz2H6rj+XoGbz5Xfd7CDPZXxwV3ZjDqtgzmV6/fsSGDk6/P4G+q1/94YwZfWVn9/x/P4LbqceXLGfyo+u8f'
        b'3F695okMvvxUBmdX7/dHr1THX/3f5dXrP/Fi9b8fzeCJVzPY/VIGx+yp3vPBDFY9ncGiZzMY828ZfOEb1bltyWDZ9gx6'
        b'783gJ89kcP5rGZz77xm0vZ/Buur5vHczmLovg6ezJvjq3RksrT7rr3dlsKB6z1vezGDh/gyu2F1di59nMLZ6PNOrCW7q'
        b'1wRnDm2C9Emf9Emf9Emf9Ekfv4/5/yPv/zeW92p0fxNwTczrYwLmbuocrtcUdQ1NSdYQLMZjAq/p/ve37/kYUaymXI43'
        b'Dg3jGhqBNTSEMc8ZGx/99/rXmMXHRjqvoj4r7Zf/sw59Hlk1usF9Qms41Nir4q1hyuX0LD29DSWXXftq2WcdvW8+kqZO'
        b'cWh/TXoWfS5DYDxL1w1q7ZC4jPMsk54VpW9D6UsY5rrBNa+iel+c+yVTDx8+0EyY7xo8RKp4luptuPK0iLmcnkXbYxff'
        b'F/30D1tSbES0X7FymbYPd9F6AMnHTno5PStmLlP6UXn3Nw6Hq17NP19z7STQ4WNjrI/tGnI+q16fj72GGg7qNXTJtVB9'
        b'2uhZBiGv64211rOw6gYXl/PWJ/Zc5vB7Y87ZxOVQLk/7Xu/E5cTlxOXE5cTlxGVhLuN9hm8bGsDfUC4br/Od7/YMXEPb'
        b'vsA4XIN9HpLLMvVwxQmDAtlNORfJZ3F+jMV+GaYYpopDsOhbXHIZHLlchDiU1ilYPC1yLuftF3a/US8eOHOZm8t8PXav'
        b'AccfPh/2wUTkXAbBXC6CTpHmss1cw5j7YFMX4xpKcLlIejnlMo+P7e9LbD3Yn0Aj4+vlescn105LcYjei/qt4ZUXTku5'
        b'HPy9Lx8f25fLFL4Nlvfouj5F8rHlc7m4XMbUekCwhmXQyykOUy7HxmWfvcDWy+5rOHdLPyVrWAQu0+byQze3EOeyYVxD'
        b'A/x6GVN7Ut2H8tytt2+9oqXmvH608USh3jW0x+BZN/frISBHsOZikJ5rgMYjMhZMMRbel+1cAHE9QShHTMC8gLieY/2s'
        b'FL9A2diMsrrafVy0eroFl101Jqe3HOp92Y9h/95xSPeMte/lepaGfITInxXCZd9aCkT5axeHNz7RQfQsSLkcXf4WrT40'
        b'5vKOR1sduUOhlyneSWH23gD8vaLed1KPnTpeSKfjzyW+eqiRy4Z47yjXUDImDcEaGvGYf/vNkQRjkMplbi6DUr0c+iwI'
        b'ftb6zYOTXiY6vrSurUAaVoteBkYuA2kuN0/tR/yspJeTXtavl/HGpJdfXz39KJS6sXJFk9N9Np51VOS5jOk5SGgHzVoP'
        b'gylQ5z4QqK2Kzi9QEodl6wHSGpaXy0DAlLLqZYh0vzTMq/H5ih3DE5ej4nLSy+lZnFzW5mP7em6UY0g+9oePb94+K6L3'
        b'OGXwsV24g8VlbG/5yPPjD8dZ8rGTj10WHxuIuQzg/vuSIc8Cy7n41KjE5dhzYfGwYwrA5UYfbC7b1A3DUDcSlxOXy8Tl'
        b'evHqkr8hfi8ExBiF7rbNZ9/xuz33c9O7f0//rx6aI+Txdp8Pvm4E0nsliv2i8F6wnmuQ985HL1P42CFzpH7XAODPZYqY'
        b'DFkfQ1pn5L6XguWraPDW8q/f++rEAC6HrhsQxjM1uzm5LNPLbb65g3ndYtAOENmzbLlsQC+X3dbwlV/7Gz4YtUW7Xobo'
        b'Yn5zNrLEnoMvK7XoZQr94n9+9rJ+oFUvrx4wmlhH4OzRZb+Yx/hcDNaUhcua9TJ17eXUy9q4rEEvc44hDr1Mz+UQvSzl'
        b'g/nPa8lDbUjrwxknRtUaxtP3Jr2sk8vYcVh2vay5Luma155BHbk/237yYAQu03xuubdnDf5jviuR7AHAMxawvAIM7RNa'
        b'D03gPRvv1zvrJhLXaqyYpI43+Vyuv1eQk4ux7B1YeAuAFA/gMWacXO63dz5jj01dAzl7GCzNqCWXwSFPQ2MPvNb2zqfG'
        b'OF3/y6XDHOeFFVfU/h61NjEo+0X/XUH8fnvc0t5Ec5Tgsg2/gDjesHPNZ14hXKZ+5wJCdYPTS8dn6C3/NVCI0S65l9cf'
        b'5vV9NlzG9Kvt6/xFg/rXvP81M4fkjuesT7QT9BsUucnJaGouu43hLyvjgE8XaNHL9dgBOTrXpX/28cypfQkMrcQ5L0Cs'
        b'DwbktafEewea3mB7n7HEnqSvXi4Hl+s9q33/KbnXbPj+aCR/niIOsbjM0fcC8PErcbm4XMbYU1t/Hp/LC7a3EnOZwo/i'
        b'9KX5NPttPSYq5TLN58SswsAUAL4e+9Bnzzn9meswNl8k6yEE3+dLOycCradHzW4TUS778kvKx6bmsm9ugpI4lNIO1DWQ'
        b's7cxTLnso4Wl9LJbnV/9whCUHuA/9o0ogV7m0nocPba2foaqx3bRy655GqKXDWNtpPCxafWynN8LCupG7D0ApV4O1Z5u'
        b'rLxr09EE8+XzFTsX9w5YH4ockfJmpbxKDaykiFVDwJQ81riOM/Q+Ur0oAD4rDcE6UMcVZz9PMbba9xl+UQWp/lDXVVcu'
        b'g6W/45pHQFgnac9fXt1ZczwXb29CXB+/fb9rdn8oJpel+g1qLlP285Jc1pDXMXKZwmcrA5eNsnn5/+y4nVMYuYzlVerV'
        b'y3+yMxPnMr3WjoXLcejln3R0KOAyBkeAJKd4PSVqb5nCT4iRy1zvIOLk8uWf/Fgul/9ndV8hLkvltX/ur1g3HInLFHPk'
        b'zCms/j/pZdtjxuBZBeVy2Xzs4uvl0/65I5IaSM1l2+tr6WUTwOW8Z1H1mQb4fLDu45H+PS3rXQyaQhuXpeYVB5c3bmpP'
        b'XFbPZYp5Jb2shcs/3tDKyGUg2L84uHz7lianef3x104i0Msa6lXicrHfL5eZyy5rGCuXpeNQ47Pwubz71MlMXNb9mf5n'
        b'o8Huuys2H4x3Sbb3hxx/IuSaenPPWyefeVFo9trr1rbhJMj/XTwIuAYCr7FZz7z7YPZFMX6w5oVVeynzNCSXXefrMx6M'
        b'vjQkvwxRnmLloGvc2tfAA/dMUJjLxiN/XWsvBPb8+fu1fvdkIS5DLpcnrhvkoY9849kgxDwE5rIhznfXOh/ir4bWXinO'
        b'uvR1hrgeYvTYmDzFusan36D09CiY65pfPvc5dP7zt2YF9hIcepmqb8HIQSy9g8fl0e8MZdBolEzJv8/39s5gzGWs+KHm'
        b'MiDlcvd56yYczwGv/8nbCwjIQSqdYhDiEALj0BDHs38uh98zNr1skGODPg4nfX0gEpcN0LPbID3LnsuvLxwYCXNDtQmP'
        b'b8PbP4f084axHuY/b+AVFWVcDr0PVxy6Psum3+DsDw1DfvnmMrWvRX2NhjWs/aymb09i1MtYeZQXG3g5e+GbY4WYm8/Q'
        b'lX0HAs17Ioy9wOwBcD0r1/Gv+EwvwPPtMfwuSS4bi/v4+lGGqCb4xCEQ5zII5x2H50DpfWGP3yCtbYw+Nkfs4XKZ1ytw'
        b'i4EdB5qj4HLvzZOj5nIcf2O87FyOSS/nrY8BeS5zel+Jy7h/78sl5o3yPPVZT2AaTwgLsDjC4YMdOr9k6kShukRdDw1i'
        b'/nKxMuQ+GjWdhIalHr9U/2kYc4pibUGkrj7wQvf3kf729CYCLrt4ldq57LPXR85rdtt85v6qeFzW1+tSsMZ/3x/bNQWJ'
        b'y75zAeZ4cLvPy2sGAR+XQ2LPAH7/ppnLBui9I+l5hdaZxOUPn78+YYLT+n/8u7MR1yfp5Q+fn37pnILqZZxatOKBYyLh'
        b'ctLL6e99cb/TSVxOevnIeX3rjFlJLye9LFCLyqiXa59/c99AAi5jaVvNeplTF5SNy7WPJzb1SVxm4DK1R3ffr4ZEyGXq'
        b'901xcPmpiZ2Jy+LfTdLkY3ef7/vzqcnHDhzb5vfHRKeXlyzvHyGXtZ3XnvOnBwwWypcycDnp5Y8eU17plbhM4i1z62Vt'
        b'PjanXjaM+a5XL2v4+9gL/2V8nV6g0ce1JoBnjXI7/8/n88bJzSwAPqZg1i6A4vgnUnuh4WMznpB5ceQXfd0I6wGo3wVQ'
        b'PJeC3ZzvEWr/+x3PziDyCvLyxzYvXK4xgdcYz/EY9Pw66/PHWsxdyvOR4ohP/yntpVDrIJx97LOz2TKXjQUrba8xhPex'
        b'jQ1AjEMXVmJy2ab+UPBOs29G3TPQ+s80OlqGy6t/0bvB2GxzGWM8WH0vVv3h0m7++bjpa81QTC5T9Ei0vTrO33bm4HJo'
        b'rQvn8q2PjC8Bl2Nhq5Q2p/Cu/bm85pkmVT62Hf+1+dj59XDPP00RiluK+OQeG6WPTeE5SK1593nL5XOSj032ftkw+tjU'
        b'HpoGnzzk4MxNt3vuXTWLqKfy1csGaH3s0HjOG7NBya8+pw5m9LEptBtnLnPqZWp/Xkovu+SgFr1cVB8bI8bkfOy+/zg2'
        b'+diif7tMl4+Nx2V5H/vxKUcL+dhYHMHPx19Om+lxf1wu31U5OXIfO7THtmWlFi675jJlbGvxsbHiM/bzYvrY2r6PXW8u'
        b'F6+ZgbinwBg/vlym5mbtY8PgAcQ9A7WPTdE/690vHO+LIn+p+CV9TqWXQ9aH0h+g6v9j4SZWDtY+xhyYT+xj2+hcl36e'
        b'sq5S1vnu85WnHefoYxfVtwnNO00+du3j8eGjlPlyknq5UZ758Ita97ncP8/n9+UptV6W6jOlemN8n2rXoJnE3heGXg71'
        b'n41Tvi+4qk2cyw8vn+YRM0XhsgFaHR3CZep6xalB8sc597pJEXKZkl+Jy3xc5qw/VD4w9r9r4jKvjz39qglCPnZoXLn4'
        b'2JznnCzrPl90sJ8yH5u6nhvQoWW0+thGQay6crlsPrYBWk2NNQZObU7t7cfB5d94bCTiXvP4ovPvn0/AZYpeDpTFMyeX'
        b'ZTQvvS+nmcsGmV9UehDLB/CNAUDM/Rhzh0Ijc/bhVJ6DtI9NxRr7Oj9taR/vZ13WYwKxXo7Rx/bp7QHiZSX+OP/+f0+K'
        b'0MfO28+i+dgY89LoY1NrYQ06RcN4fHtsHy67+b37bz7l8Pklq/qLcDk83vLqmJSvIsVlnzEASPqca48br6A/D60D0lym'
        b'5Ffisrz/z+ljGOLaJcV6Xy5j1sx8r3LzHScyxgZ+jp+8tm+DXJXwdqT0IEW+a+6HKXITY78wPViXZ2nJX4y6DUTcMUI/'
        b'CwTxZoRymeIA8br66LOjnbj8znXDArRnPpd157Xtfh05r1fa+hEwInYuS+WypIal4/IXfjYsci5r6F01c5mTjxSMS1zG'
        b'+ZsYeR4Nvl7Wx2W38eyZ1FpzXpX2WWxcPuu+VmKmS3iJict+e4fJZRcfW19uxsllAL1cLqpeltE7F1w+Wi2X39g4Nmq9'
        b'fOziHjXndcNNXYx6mfM+setlbf2AlI+N4ckD0Rxj1Ms4MTnttUrSyyx+gjyXz72v4shlU2K97La/U55vDZhX8rEbXT/6'
        b'nUrSyw2O3VtHFsjHLgOXqTV42bhM7Z9Q11WjVi8vPqZ31Fy+vmW8Ai4nvVxOHztELycua9TLur/35V9D7v5OB3GcaPDn'
        b'3X72uPmTAvQyps6NQS+7jWdbry5Lf1C65lBzmZN9Ulw2oIvLeUzRwmWpuOo+Tts9IoDLFHtKHVfU7000+9gG4tDL3efb'
        b'XhzhpJffWzyqVFxeeVQX0ryovazi+9hJLycu69DLics6uYzFbhkuX3PeLGIfu7x6ud76HD/+6JJxuQx6meK5icvp+9jU'
        b'zHK7z9AL2yLXy3z+PNbPvl4Z6cjlsvnYPnHIr5dfmti9j69e2ifp5RLq5WVjOxOXC/37y0kvF1kvNz6n5DIV3zVx2SCu'
        b'D0acJL1MxeXzF/ZNPnbSyyXmMpauTFz+6PmDZzbncnnXY9nha558+qSkl730sgYtkPRykfXynTdlkXAZqwYmvZx+T4rC'
        b'x45RL4fowRi5XPt88PNDa45n27/OVsBlaqZLaf/E5UbH0m/3JOZy3jkgxkPSy9q5fHE2oaB6WUrvGAcuQ53cBov7uPQA'
        b'1CwAlnzf1dRhMS8DMtrZgEyfk//ct6Z3MvZs1DWNuud38W1cuRySj7bP4vRnMPbRZ14hayjVW2rr56X8EwpNbSBcwyYu'
        b'++717OnzE5dRckqWy9ee0gHl5TKGXq6nwbm5jPGzicuJy5q5DA14auNR59UNyhgDpngwxP1G/r5/48YhwvoCQ58C07pR'
        b'+FHUus8g5nKjXOHgMnVNxuJy3vpg1TGsdwpUtS7/mhM+1QGyfRRV3aOupQbKpZcNSp2/5Kh5HuvIr5c/9buTiTmrrY8C'
        b'ofkmH1u/Xub0sTHyJellrXp572dnC2qZPD2MWTNBIMY49MuR8zr/jFYFOcKZXxSayICufpi6Z8bQ7z5M8Z0LIOYUKMgR'
        b'LC1sgK9nM8DXN2rI5fzju52ThOblX1fXN7cnLnuct19Xezx75wypOa83LkhcTlym5nIeU2LisoYc0cZlAK3s0/2dSbej'
        b'f3OLOJcbe8tH8uUPds9F8YTj18sU/QYw7rs8l1+a0pK4jMjlGaMmJC6XXi9zsk+bXsZit5ReNt5cvreztwV3bOOwiD62'
        b'SVwm0sudnaMSlwvhY2P5J0XlcsheJB873r8r0n3cv6UF+L6PXa8HaPTfFD4ARg2pff6Db3XVWR9tfSNWPcTKQSwvhfO8'
        b'9rw+t34ywZr4+jY2+Vtv7UN8tkY9AHYuU/Qzob2N754C0GtkKY2jxc+U9iV8ejbbHMvLL7DW5ouWj2fopQExd6iexclB'
        b'DblvGN8FaPMTOLS5bS8KCNy07ashcP0p8svGBzCAw2Ubjw2EcpP6/QLO+aKuvswaQcIrc+UyOHJZil/AWOcbrSNlbLgd'
        b'd2wcJtQz+9QKynccUl49dY+ExWXfNbHlsmHcC4w9suUyxlwgcC5A/LOc/arUew1/bdvzuBYiLVNELofU+eJwme5v0VDc'
        b'X4LL1P4VtYcmqZfLxGUb/zlxuYxcvuABnPW/9bJW4Ps9qe7zr2zNat5n99SRyt6JuOX1ewfbGuSYBIu1+bTd5/f+d6cQ'
        b'ByW9ZWwv0YYpLlwOmQsErqeGHDEB6wOA0w9jjZ+6b4ylp5VaT8y6eiSXf/PpYw9fs+y1DFF7Umoi2vMeT46xWHepmqOt'
        b'7wVluZy4TPO3H8vCZQAZLnN6PhSMS1ym+v1lLL0cC5fPG9/uNJ73z56a9LKad7Vl43IeU7TrZYCkl4vGvsRlOi7b6MFi'
        b'cvmchzs99qIxly83U4T0cuJy4rIGvSwVV7FzWSpfYuEyQHm4zPExNf+7Mm5uzs+41ATwrFE+ddt2ntjzqncf22cZxzXE'
        b'ZJxh3C+beVGxGJDG7PosydyWjMNQXmDPy3W/DNIamtw1/MHVIxnWkLofrrdulM+i7iFd+Rm6Poc+b/+sv0WsuuiCkP3C'
        b'2NPG417wwhyHPQWE2PCNVVCQXxwazbeW+vTDNjFtv1bHL+8K7EXz5u0bY+Axd5z8oo1DQMwvn3n5xo9xrKuYetllvwxS'
        b'flHoYoo4tJ1jHoNd89Q256l9UU7PHJOVeDW83jWzFs1T6FFzctn+fPCZLUDrMRrkmPfhMgTshQG33ycyjDEGEN5HhXIZ'
        b'SxdQcU1aL2v2w7HGENoDgCfjXJ7FxUou7uTXoKvHTiLIEazYMILrxpWDFN67hmvy+hawZIEJYIq2/DUIdThUCxvAZ6sU'
        b's2pff3bTNGVjMwrqD2ZdddHnGP5hcbn8mSWjiRkRN5efmjeAUTcZiKPfxtZBtlzGWKsic1kqJuPgcjzf+wLGeeFzecsA'
        b'sOgXKXRlUfWyVJ3RrJcB5PWyBp3uXx/e6DvFgSlJLycuF5nL2sZMqZdpPr/d3O743iEmbQ4O3pdhrDP4Xu7td1OuoWQP'
        b'QNHbUPQ/RjyX7XoAE+AJU++7a39NOS9g6MMB4vB4ObWDIV7D0J7NNvfAsiaY3GetHXgKQQxIcdkQ9xsa+jpDHPMUnoPb'
        b'mNvPA5DxE6hyuZ7ugxzugEM8u3psVEzBXvO89fH1Cmy0uWGoV9S1l7I3BqHxU48nj8tUPja3hk0+9s0vTkLyUbVpWGof'
        b'm7rfxtEOS/5iboCPjbEmycem9cE0+9igbGwa1hPz/nlcxvIYqfmlmcsGJLisQ5vo4vLOrpnKembsOunDZSwPVmNuauUy'
        b'J9couKytZ8DiMta7A7d4+Ok9JxD62DbeMjDlJjDluI2PbRhrDp8v/cFzXcjvAiR9YG21xYfpNj62rf/syuV6GhyApg+k'
        b'5KBrnIb2NgZkWE9dZ6T0Aie7cdZ/3U97i/jYD788NOnl9H1sBT42QMx6+bd+Nd1B62nRy8nHTt/Hpu6fNYwZp67+H+WT'
        b'/io='),
    (421580,
        b'eNrtnQ2wVdV1x9c7D5HHh4+P95CPB0+QB4jvyYeCiCC7CUqtZUpG42gs0VTFKVrjRxvxq4lRI2MpISOSABKDiaM2NqO1'
        b'tTE1kRicqExKMSZEo9FU0WaaxMYxNdQ69M7QyVO59579sf5r7XPOvjN3cnyce/bZe6+1fuv/P+/dEBFd/CbRZye2UM/n'
        b'W+ice1po31stdP8PW+jut1towHMt9MOpGV07N6Mbzsxo/9IWan++he79SQvt78ro3z6U0V98PKNvz8towukZvbs0o03X'
        b'ZDTkrzI6e0NGo37RQtcsyujRj2Z0z7UZXV37twu3ZrRlSUa7rs/ogc9mdOxdteP7MlrznYwOfbqFrliY0e218U6pXWPm'
        b'X2f04Jczum55Rjtq1xt/U0Z/9o3a/fxdRq/uqI23LKO3a/dFX8ho0tqMTqqd//yDGS24IaM7a+fvfSijO26s/fs/ZbS2'
        b'9r56d0Z7aj9/d13tnEcy+vxjGZ1Ru97KZ2v3X/vfT9bOP+1fa//9QEaP/Cijl3dl1PEftWtuy2jD9oyWfy+jqS9kdNnD'
        b'tbk9k9HFz2XU9p8Zvf54Rn/6UkZnvpjR2P/O6N7a8aI3M5r9y4y2Z6301dszOrc21uafZbS0ds1bXs1o2dsZXfVybS1+'
        b'l9H02vvxQa1087BW+qMxrZRe6ZVe6ZVe6ZVe6eX3Mv//zvt3Y3mtZtc3AecUeX1MwNxNg7frOWVdQ1ORNSSL+zGB5/T/'
        b'/Pt3LgbFasrl4sahEVxDo7CGBhjzkrHxwZ83PufxTx5e0HmVday0X/5jHXhlG6Y0uU5oDac6e1W+NUy5nMaKp7dBctm1'
        b'r9Ydq234YiZNneLQ/pw0Fj6XKTCetesGWjskLvOMZdJYhfRtkL6EEa4bUvMqq/cluV869fCkmwcB8z0GDxEVz1q9jVSe'
        b'ljGX01jYHrv8vuj+gcNSbBRov4rKZWwf7qL1iJKPnfRyGqvIXEb6UXnXNw5vV72afzxkax/F4WNzrI/tGkqO1ajP517D'
        b'GN7oNXTJtVB92mwsw5DXje613lhcdUOKy3nrU/RclvB7i5yzicuhXN7/WlvicuJy4nLicuJy4rIyl/lea54bE8DfUC4b'
        b'r+OOvQMD19C2LzAO53Afh+SyTj1cOG5UILuRc9EcS/JlLPbLCMUwKg7Jom9xyWVy5DIXCzTjUFunlGENpfMa3bM1igfJ'
        b'XJbmslyPvbhz6u+P37qnlzmXSTGXy6BTtLlsM9cw5h4xpEdwDTW4XCa9nHJZxsf29yU2DWwHaGR+vdzofe/X56Q4ZO9F'
        b'/dZw/U1zUi4H/96Xj4/ty2WEb8PlPbquT5l8bP1cLi+XObUeAdawCno5xWHK5aJx2WcvuPWy+xqe9rNhkaxhGbiMzeVV'
        b'G4eCc9kIrqEheb3MqT1R10Eeu635fQ+11p3XqqcXKPWuoT2GAe5RyD2H7Bc2BjDr4LvvZFHziWkNSWA90TliAuZF4HqO'
        b'WENJflFk92Yiq6v979HXT7fgsqvGlPSWQ/Pa/h4mTZvBdM2i9r1SY8WQj1TwsUK47FtLCZS/dnF426NdoLEo5XLh8rds'
        b'9aE5l09/fLgjdxB6GfFMirP3JpLvFeN9JtW5fIaSTtfSXzHVwxi5bMB7h1xDzZg0gDU06jG/a/QRgHvQymVpLlOkejl0'
        b'LAoey+zpTHoZ9F65e2yJNGwsepkEuUzQXJ5//jDwWEkvJ70cv17mu6d4+bXko4ew1I0hV7Y6XWfHikMKnsucnoOGdohZ'
        b'63EwhRpchwK1Vdn5RZHEYdV6gLSG1eUyAZhSVb1MBd2vGObV/HhN58TE5UJxOenlNJYkl2PzsX09N+Q9JB/7ve9zd8wr'
        b'0HOcKvjYLtzh4jK3t3zw8eDb5iUfO/nYFfOxCcxlIve/lwwZiyzn4lOjEpeLngs7F3aUgMvNXtxctqkbRqBuJC4nLleJ'
        b'y43i1SV/ufQyjzcYNpZtPvvev9u45xzR//tR+8bOUfJ4+4+7X5rF9FwJsV+IeOMa1zDvnY9eRvjYIXNEP2sg8ucyIiZD'
        b'1sdA64ze76Vw+SoxeGv551/04tEBXA5dNwLGM5rdklzW6eX+/LIu4XUrgnaggo1ly2VD8XLZbQ0/MmsmMytj18tUuJh/'
        b'paO7wp6DLyvLoJf5ufzQecMoVr18U88UsI7g2aM/7jlJcFwO1lSFyzHrZXTtldTLsXE5Br0seQ/F0Mt4LofoZS0fzH9e'
        b'L7w+lml9JOPERLWGxel7k16Ok8vccVh1vRxzXYprXv+zb3zuZ09f3snAZcyrY/PAOvznfFai2QOQZyxweQUc2ie0HprA'
        b'azbfr777e8G1mism0fGmn8uN94pycrEoe0cW3gIxxQN53DNPLj8zeLFgj42ugZI9DJdmjCWXySFPQ2OPiLcvrX/+un1d'
        b'jv2G/z1smzFH0N9DaxMD3i9D+tysf83nV/SC5qjBZRt+ETjeuOJTo98gRv4acPwbwvb5kjo9/5xrDptDOox2yb28/jCv'
        b'77PhMqdfbV/nh08/xnuvv7WpDeADcPUnPHE+5oyJ3uNuv7+TeLiM9hny1+2dMUMLpJcbsYNyuOPSP/t45jH4Elxc5pgX'
        b'Mca5IX3tida/BlAbCXxNIl7vqxpc/vBtHd5r++pXF4F9AENyutUoM8V9jj/aegx4XmhtnrhcLC5zz+v91796US/J6dmi'
        b'c1k6v2LhMuZ1/mcyAEe4fFH/NfzpFYfVvc5RQ08Cx0kMfOGIQymPyO/+v/aY5PeZx57LvrpSy8dG62XfeZFQjZKMQw1W'
        b'Ip9rxJbLPlpYSy+71fnf/nw0Sw9wzm8mMvnYkiwuol7W6rG19HJoLrvoZdc8DdHLRrA2hnA5z2dG+dhE8epldN0oeg+A'
        b'1Mt8HuN732t7W1iuI9tX569nxyuDAuaFyBHJ/NXy57k8Ja65cH2WY99tWckxl9DraPWiRPysNIB1QMeVZD+PuLf617nj'
        b'L9uZ6g+6rrpymSz9HV4NGweX6x8/ta3+d4x0f6mVSev57/uvLx1WUi5r9RtoLiP7eU0uY+ttebmM8NmqxuUY5uX/2U2/'
        b'mB0xl9G9In8N+fWOTJ3LeK1dFC4XRS/HwGUOjiQuc/8O8N8OnllSLks9g4iby22HDKyAXkbEhtv6X9I9kYnLiDlWjcvV'
        b'0stvrJxZUi5XzceOSy+P3X00ew1Z8NaYgtRAtF62Pb8el22u6zsWps+U/Tv6/vePbx5gWe+KoCnQzwW09qucXL7xydGJ'
        b'y9FzGTGvpJdj4fLer48S5DIB9q8oXHab64I75gP0cgz1KnE5+djl5PLq1YsqwGVD8XLZRFwD3cY68/Y+IS7H/dr5lSPI'
        b'7ndXbF4cz5Jsr085/kTIOY3mnrdOPvNCaPb663ZV63zK/1s8CjiHAs6xXU+X66DiMOYX17y46jwyT0Ny2cbXNJ41irMv'
        b'DckvA8hTzhx0jVv7mHzgkGkR5rLxyDvX2kuBPX/+fo17eaYSlymXy4PeHuXRS/vGs2GIeQrMZQPOd9c6H6JrQmuvFmdd'
        b'+joDroccPTYnT7nO8ek3kJ4egrmu+eVznQPH256YF9hLSOhlVN/CkYMc93PwdS78+FHeubxr5xhwX8fPlKmru8F9Jlfd'
        b'CIkfNJeJKZf5PQe+/idvLyggB1E6xTDEIQXGoQHHM8K3MYGxGqteNsyxgY/Ds+4cycRlQ3h2G6axHPTyLSMLwtxQbSLj'
        b'28j2zyH9vBGsh/njrftHlzomweXQ60jFoetYNv2GlmZE5VdIT4j0tdDnxLCG9cdq298nqJe58igvNvhy9uRJfUrMzWfo'
        b'zV/i0rOIveDsAXg9K9f7XzniOOLz7Tn8Lk0uG4vrGM98N6Ca4BOHBM5lUs47Cc8B6X0h7p9jbYvoY0vEHi+XZb0Ctxh4'
        b'smVQIbj8whMzC83lYnzHeNW5rKWXEVw2pM9lSe8rBi4bipPLzTxijpg3keepz3qS0P2EsICLIxI+2IHj847vVapL6Hpo'
        b'GPNXipUh14lR02loWPT9a/WfRjCnEGtLKnX1c1eM/f3xoEmtAC7bxnwRuOyz16ScL/Wv+bvNiP9fQjkux9frIlgTA5d9'
        b'50LC8eB2nSV7uwS5bMCxUSYuG8J7R9rzcvvsh744Ilouf/u5Aepc3nbYKIBeNpT0svu4066fkPQy7HtFJLmM0EFF1MuI'
        b'PE16Gfe9K9i6OqF9gKWHn/Qyl15eNW+eul4uOpeTXi4Ll9F6uf7xNQNHET+X0eyIQS9L6oKq6eX672ceHCzIZUo+NkgL'
        b'3DXy8AJyGd0/F4PLa6dOTlxW/92kOH3sR7fMTj524L09+b9TC+dj77/ssAJyObbj+nP+5phOpXypApeTXv7ge8NPBiUu'
        b'Q7xlab2MeN5RFL1sBPM9Xr0cw/dj33XljAa9QLOXa00gzxrlc0xM1+HuP9FM4axdBKznhmT7NK29iOFlcz+x55dU3fDt'
        b'AdDPAhDjIrgp+Ryh/s8PO3Ixy1rt3HqCQy675IXLOSbwHON5P4Y9v2684XCLuXPFMFc9R3PEp//U9lLQOoinJmy8u82y'
        b'xzYWrLQ9xwCvYxsbxBiHLqzk5LJN/UHUiph9M3TPgPWfMTpah8sn3jqfoTfmuB8NvWwoPh+e9/rHvjI/Ai5L6ggjeE1b'
        b'76vsXEYea3I5Br2cf/zbLccq9cNanjla++v72I3z2kTsY+ev4bEvDRRkilGKeRSPNHxsLc7y1NLVQ3qSjw17vmwc64bv'
        b'PhJjzCDyl6s+oN8x9NWGcW199bIhrI8dEs8295yXd3bHRy5oB/vY/rn52CnTBX3s0FhF6uUi+ti+vY2thjXJxw7Wyxwx'
        b'lnzs8vvYPj+X97H5uKzvYw9dMkLJx+biCH8+Pvn0XI/r83K5Z9fCgngXnPdTZB/bNZeRsa3pYxtAfBb9mIubXBoc7aXH'
        b'4ncdOF752HGMe0qC8ePLZTQ363926JfbwezA+tgvXDdIkIla++UzlnT+ovilfYzSyyHrg/QHUP1/bNw04HOMUC776FyX'
        b'fh5ZV4kk/M/dfzKVURdo+zZcXqtPPOv62G0f7iQdDcLpn0v62M3yzIdf6DV3uX7e+vjyFK2XJbWnpF/U/17/jQnCfjLy'
        b's/FyedH3+r8r7+JTRqtz+Vv/PMojZvLqmKFqcdnnHghYfzjvsyxc5vCfOfVyEbnM0W9UkcsSPnCZuSzrY6/ac7SSjx0a'
        b'V0i9LKcZi+Jjy96zAed48rHj45GkPx+jj83l9yL6YTltbnPO328YCeg94uIyb70lkuPggde9FyxU8oElYxLFOBKqG4bk'
        b'/ArEvfW//+vhqRFw2eToPiLZfo8jniXmlXd9PH+HHDoG7GOEzMWQvn/F1ZP4nKPrY8fwfHnupa3eY33/H3rBelnSx0Zr'
        b'mRAfW9IrQOd+WX3svP0sm4/NMW6MPrbbXpx9VZeShkVr51h97Bi5bLvOUnrZWNQxLb3G5RG53fPWgXMBXJb05LX689A6'
        b'4MJcA+ByHuM0ueyy5px6OWYuS3poBlyv3GrXpe+MF/THOLhsO7Zv3Xj/OVfNnRGBv+ofY999uq1JDULGM5eXa0hfn5JS'
        b'jmg9R0D68D6s9J0LCdd2RE9lAubFFRvozyJ8cqOUy2gPHNE/5MfPtEcmO3F52QMjArRnPpfjzmvb/Tp4XmddMFpQu8nF'
        b'D0azS3I5hn6Ah8tXvjIlgMsccyHGnIqhd01cxj3nlbw3rX6Ds6428r84PMYictntfrbPHl53Xs92zBPj8q8eHh6BXkZ7'
        b'WTHo5bi4nM+UUC67+Njx5WYxuUyko1urrJd19M6Ea6dEy+WND08vtF7etGJA3Xmt/HSPoF6WvE7Sy/rfwVIWH9uQvqfE'
        b'xWWemDz/kixiLpdVL+twedK2lqSXQXXyY6+ODJhX4nKz89euP6qkehlZi4rqY1eBy2i9HzOXteIkXh/7D9/tVeIy5XJ5'
        b'WV9bobm8esSMxOVC6eUy+dghejlxOUa9XNbny28+1QWOkxj8ebfPnnZRnyOXUTq3CHrZ7X5m7Zhm6Q9q1BxJLkuyT4vL'
        b'hhKXOfkl18e+fvtxAVxG7Ck6rtDPTWL2sQ0VgcvvPb515/G5XP7xmv7eZuM7hycue31XlSE5vRwDl5NeLt/vfUnqZS1/'
        b'KQYuo7V2WbnMxW4dLq+Y0A32saurlxutzy0PtleMy1XQy4hxq8BlybzW8rG59DKRDh/z3z+4o7UgelnOn+f67FfMREcu'
        b'V83H9on/g+d14uUdSS8nLicfO/39MtjHluPy/PVDk14G1dUvnNAuyGUU32PismFcH444iVcv7986JHG5kj62ppdVdi5r'
        b'adLEZc66OnH+oblcPvU3/X9Dd9aO+Ukvez1flqwzRdHLWrlcTi5vWJeVSC8bSno5br2cvu9Lsq7m6WUbPWgbS0Xgss/6'
        b'U9Pzt6zqYh936fLxhdPLycfmrSebp8xNXK68Xq4yl+uf884ZJxaEy8aBy9Qgt8niOi49ALr+E0lw+dZDuyzmJVlzuDwx'
        b'rOdw8rLJgj0buqahe34X38aVyyH5aDuWpD/DsY8+8wpZQ63eEu3RIXobdJ3kYrcJ3K/E5ZC9/swjJyQus+RU4rIel33j'
        b'gSw0uDSXOT6buJy4bBfHnzi6XYHL1ISnNh51Xt1AxhgJxYMB9xv5sTF2/WhlfcHBQRJat9h8fs6e3DZ/G+WKBJfRNZmL'
        b'y3nrw1XHiKHWIdmXf84PlneRbh+FqnvoWmqoWnrZsNT51zoXeayjvF7++bkzwZyNrY8ipfkmHzt+vSzpY3PkS9LLserl'
        b'3Z84XlHL5OlhzppJCjEmoV8OntdTVw+OIEck8wuhiQzF1Q+je2aOvfNhiu9ciDGnKIIc4dLChuR6NkNyfWMMuZz//tSp'
        b'fUrz8q+r5nOZE5eve7O1Ylx2u5/hrSPqzuuSa0clLn/geMhPT0hcTlxOXE5/v6x0b/XfE744Xp3Lzb3lvOcrxDBWUfVy'
        b'/XM2T5nOuD7Ifdfn8upbup3OX/ep2YnLqlx28bE1ucyl+7g8akm9LMm+2PRybPPiXJPE5ZD9fWP/Aot5GUpcdh9344qJ'
        b'ictN3hOfHVUivRyDp6SllxFMr7JeLiOX814hHnW9msHdw5smvQY/x68/o6fB+iDiE9FbhvCdk1lIz0GyZ+PpzW66YIDH'
        b'NW3zt9Hah/hszXoA7lzmrMN5/YZtb+MbP0R43mlpHH0/U56nXP2hbY6RZV3N7wGW/vsMdm1ll8uouKWA+laWOAztGUhh'
        b'3ST9BIk+x7YXJQZu2vbVFLj+iPyy8QEM8XDZ5bmDdG7y9O2PnjeAis1orf7cNubJQteG6B0kv0iwzjdbR2RsuL3f3TFe'
        b'qWf2qRVUgNyMrUfi4rLvmthy2QjuBcce2XKZYy4UOBcCf1ayXzVK9++vbf+geyhIy5SRyyF1vjxcxn1HHOL6GlxG+1eI'
        b'WofgsqHEZZsYTFxOXH7/+9ltLSzr3/ux4ST398v9x3O+k9W9zvDF3ZE9E3HL67sGjmuSYxosjs2n7T/u3j9ZiYOa3jK3'
        b'l2jDFBcuh8yFAtczhhwxAetDxNMPc90/um8sSk+rtZ6cdVWGy42u8y9TWwvB5e3DF9Q9Z9+SPgsuo3s/In0uG5JjH1rL'
        b'Jy6n38dGaL3EZQkut31tYUm57ONR+3EZ78m4HbedMs7pfjrPnp30cjTPaquml/OYEjuXiZJeRuW4liZNellGL9s8dykP'
        b'l3d/c7LHXjTn8twVsyqglxOX0/eKxHBcJi5r5UtRuExUHS5LvEzd//5078Kcz7jUBPKsUT5123ae3PNqdB3bsYzjGnIy'
        b'zgjul828UCwmpnt2HUsztzXjMJQX3PNy3S/DtIYmdw0H3dctsIbofrjRuiHHQveQrvwMvecDry17bXLQRReE7BfHntre'
        b't82e8q2z7Pc5SMU80X2XjwbPi6uXDhmLGMYii9ggphgjYPxoxiEx5pfPvDhi1eUaoZrUdb8MU371n99zYQbyKDji0HaO'
        b'eQx2zVPbnEf7opKeOScr8TX8iSsWRehR+/Yt2ONTlw4Fe4yGOeZ9uEwBe2HI7e+JjGCMSfU2IeMS4f1nTh3HrStj9sO5'
        b'7iG0ByBPxrmMJcVKKe7k16A1F/YCcoQrNuTWdlH7AqUcRHjvMZyT17eQJQtMAFNiy1/DUIdDtbAhfrZqMQs9LmJ9uHLK'
        b'gOuzbX/oEq++Y5WXy989fwqYEcXm8kWntQvqJkPF6Le566QtlznWqsxc1orJonA5Zp0r2Q9jufxaB1n0iwhdWVa9rFVn'
        b'4uWyXo8dw7g89eGhcbMcmJL0cuJymblcJb2Med22b6zjc4ciaXNy8L6MYJ3h93L3bGgBrqFmD4DobRD9j1HPZbsewAR4'
        b'wuh9d+2vkfMiUJ1H+PBoZklqB0TOcvbztrlHljXB5I71xuuLATGgxWUD7jdi6Ovc1uScI/s87oEofhbHtr/NcrmR7qMc'
        b'7pBDPLt6bEVZ87z18dXUNtpccu6G5LwOE3FtRPshPnvRKJ8R/nPysSV97I/88hgmHzU2DYv2sdH9No92uHzPwgAfm2NN'
        b'ko+N9cFi9rGJko+NXLc8LnN5jGh+xcvl8/ZkSnVG0l+NrdfSuj6XNvTNdx8uc3mwMeamFJf1+/D0fLloXO4/vvtveoA+'
        b'to23TEKxTUI5YuNjG8GcRXg79c+fe/JU5mcBmj5wbLUl1Puy5TIRj15upMGJMH2gAX7WNU5DexujMEeJOoP22BFeBJeX'
        b'6Hb/R73RpuJj/+rFMZXVy+nvpGLysYutlzuGHeeg9WLRy8nHTr+Pje6fi62X33v8f5nM+Ls='),
]


def unpack(data, width=BASE):
    # The payload is only a trial rate vector and a table of admission
    # probabilities. All properties needed of them are checked.
    stream = zlib.decompress(base64.b64decode(data, validate=True))
    assert len(stream) == (102+102*width)*4
    a = np.frombuffer(stream, dtype='<u4').astype(np.int64)
    return a[:102], a[102:].reshape((102, width))


def lower_bound():
    # Georgakopoulos and Panagiotis, arXiv:2107.06272, eq. (16).
    a, b = 12613, 50000
    assert b**b * 2000**a > (b-a)**(b-a) * a**a * 18767**a
    return F(a, b)


def check():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    grid = census()
    q = F(1, 2)
    for num, data in STEPS:
        p = F(num, 100000)
        assert 0 < p < q
        rates, policy = unpack(data)
        mass, slack = verify_link(p, q, rates, policy, grid)
        assert mass > F(3, 10**5) and slack > F(6, 10**7)
        q = p
    assert q == F(2109, 5000)
    fine = split_grid(grid, rates)
    for num, data in EXTRA:
        p = F(num, 1000000)
        assert 0 < p < q
        rates, policy = unpack(data, 2*BASE)
        mass, slack = verify_link(p, q, rates, policy, fine)
        assert mass > F(1, 10**7) and slack > F(1, 10**7)
        q = p
    print(json.dumps({"interval": [str(lower_bound()), str(q)]}))


if __name__ == "__main__":
    check()
