# SPDX-License-Identifier: Apache-2.0
"""Klarner's constant. Lower improvement from random bridge insertion.

MoistGavin with Codex, inspired by the forbidden-pair observation in
rough93 #244838. This checker uses the certified width-27 rate quoted
in Barequet, Rote and Shalah (2015), section 6.
"""
import json
from itertools import product
from functools import lru_cache
from fractions import Fraction


def crossing(width, height, start, finish, p, q):
    """Return P(start connected to finish | both open) for density p/q."""
    if not (width > 0 and height > 0 and 0 < p < q and start != finish):
        raise ValueError('parameters')
    if not all(0 <= x < width and 0 <= y < height for x,y in (start, finish)):
        raise ValueError('terminal outside rectangle')

    # Slot y stores the last processed site of row y. The labels 1 and 2
    # identify the components of the two terminals. The empty tuple denotes
    # a successful connection, and None an impossible continuation.
    @lru_cache(None)
    def move(word, y, terminal, occupied):
        if word == ():
            return ()
        left = word[y]
        below = word[y-1] if y else 0
        out = list(word)
        if occupied:
            group = {left, below, terminal} - {0}
            if 1 in group and 2 in group:
                return ()
            new = min(group) if group else height+3
            out = [new if x in group else x for x in word]
            out[y] = new
        else:
            out[y] = 0
            if left in (1,2) and left not in out:
                return None
        rename = {0:0, 1:1, 2:2}
        return tuple(rename.setdefault(x,len(rename)) for x in out)

    table = {(0,)*height:1}
    for x in range(width):
        for y in range(height):
            terminal = 1 if (x,y)==start else 2 if (x,y)==finish else 0
            choices = [(True,1)] if terminal else [(False,q-p), (True,p)]
            totals = {}
            for word, weight in table.items():
                for occupied, factor in choices:
                    target = move(word, y, terminal, occupied)
                    if target is not None:
                        totals[target] = totals.get(target,0) + weight*factor
            table = totals
    move.cache_clear()
    return Fraction(table[()], q**(width*height-2))


def small_check():
    """Compare the transfer with direct flood fills on small grids."""
    for w,h,u,v in [(1,4,(0,0),(0,3)), (3,3,(0,1),(2,0)),
                    (3,4,(0,2),(2,1)), (4,3,(3,0),(0,2))]:
        optional = [s for s in product(range(w),range(h)) if s not in (u,v)]
        good = 0
        for mask in range(1 << len(optional)):
            chosen = {u,v}
            chosen.update(x for i,x in enumerate(optional) if mask >> i & 1)
            reached = {u}
            stack = [u]
            while stack:
                i,j = stack.pop()
                for site in ((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
                    if site in chosen and site not in reached:
                        reached.add(site)
                        stack.append(site)
            if v in reached:
                k = mask.bit_count()
                good += 2**k * 3**(len(optional)-k)
        if crossing(w,h,u,v,2,5) != Fraction(good,5**len(optional)):
            raise ArithmeticError('small crossing check failed')


def certify():
    base = Fraction('4.00253176')
    bound = Fraction('4.00253176000000000616')
    upper = Fraction('4.53')
    z = 1 / bound
    density = Fraction(1998987, 10**7)
    if not (base < bound < upper and 0 < density <= z/(1+z)):
        raise ArithmeticError('parameters')

    # The two walls are x=0 and x=27. Inside them x=1,...,26.
    # The transfer shifts the interior to x=0,...,25.
    height = 12
    a, b = (0,6), (25,5)
    rho = density**2 * crossing(26, height, a, b,
                                density.numerator, density.denominator)
    beta = z * rho
    increment = beta / (1 + beta)**(height-1)
    if (base * z)**28 * (1 + increment) <= 1:
        raise ArithmeticError('growth comparison failed')
    return [str(bound), str(upper)]


if __name__ == '__main__':
    small_check()
    print(json.dumps({'interval': certify()}))
