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
BINS = 3**5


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
        tag.append(g*BINS + bins.astype(np.int32) @ (3**np.arange(5, dtype=np.int32)))
    assert len(x) == 632 and sum(map(len, x)) == 11845806
    return (np.concatenate(x), np.concatenate(count), np.concatenate(tag),
            np.array(mask), np.array(extra), np.array(stab), rot)


def down(x):
    return x.numerator // x.denominator


def up(x):
    return -down(-x)


def totals(p, rates, grid):
    X, count, tag, mask, extra, stabilizer, rot = grid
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


def unpack(data):
    # The payload is only a trial rate vector and a table of admission
    # probabilities. All properties needed of them are checked.
    stream = zlib.decompress(base64.b64decode(data, validate=True))
    assert len(stream) == (102+102*243)*4
    a = np.frombuffer(stream, dtype='<u4').astype(np.int64)
    return a[:102], a[102:].reshape((102, 243))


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
    print(json.dumps({"interval": [str(lower_bound()), str(q)]}))


if __name__ == "__main__":
    check()
