"""Renewal certificate for fixed polyhexes, using the published A001207 counts."""

import json
from fractions import Fraction

# Indexed by area, with zero at the unused empty-animal index.
COUNTS = (
    0,
    1,
    3,
    11,
    44,
    186,
    814,
    3652,
    16689,
    77359,
    362671,
    1716033,
    8182213,
    39267086,
    189492795,
    918837374,
    4474080844,
    21866153748,
    107217298977,
    527266673134,
    2599804551168,
    12849503756579,
    63646233127758,
    315876691291677,
    1570540515980274,
    7821755377244303,
    39014584984477092,
    194880246951838595,
    974725768600891269,
    4881251640514912341,
    24472502362094874818,
    122826412768568196148,
    617080993446201431307,
    3103152024451536273288,
    15618892303340118758816,
    78679501136505611375745,
    396658618080234793950206,
    2001232317628022658203349,
    10103836183314489605735070,
    51046672861235124190631667,
    258063337786459258279344114,
    1305417245856690662912152269,
    6607298985024639624903163419,
    33460963467529713458350419245,
    169543788582768431534598929547,
    859496482176765849253640160036,
    4359288232974777294574313228655,
)

LOWER = Fraction(493261, 100000)
UPPER = Fraction(591, 100)
DIRECTIONS = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def normalize(cells):
    x0, y0 = min(cells)
    return tuple(sorted((x-x0, y-y0) for x, y in cells))


def blocks(animal):
    columns = {}
    for x, y in animal:
        columns.setdefault(x, []).append(y)
    pieces = []
    piece = []
    for x in sorted(columns):
        if piece and min(columns[x]) - max(columns[x-1]) in (0, 1):
            pieces.append(normalize(piece))
            piece = []
        piece.extend((x, y) for y in columns[x])
    pieces.append(normalize(piece))
    return pieces


def small_enumeration(exact):
    animals = {((0, 0),)}
    small_pieces = {}
    for n in range(1, 9):
        assert len(animals) == COUNTS[n]
        singles = {a for a in animals if len(blocks(a)) == 1}
        assert len(singles) == exact[n]
        if n <= 4:
            small_pieces[n] = singles
        if n < 8:
            expanded = set()
            for animal in animals:
                occupied = set(animal)
                boundary = {(x+dx, y+dy) for x, y in animal for dx, dy in DIRECTIONS}
                for site in boundary - occupied:
                    expanded.add(normalize(occupied | {site}))
            animals = expanded


    for m, lefts in small_pieces.items():
        for rights in small_pieces.values():
            images = set()
            for left in lefts:
                for right in rights:
                    x0, y0 = max(left)
                    joined = tuple(sorted(left + tuple((x+x0, y+y0+1) for x, y in right)))
                    assert len(blocks(joined)) == 1
                    assert normalize(joined[:m]) == left and normalize(joined[m:]) == right
                    images.add(joined)
            assert len(images) == len(lefts) * len(rights)


def certify():
    last = len(COUNTS) - 1
    pieces = [0]
    for n in range(1, last+1):
        decomposable = 2 * sum(pieces[i] * COUNTS[n-i] for i in range(1, n))
        pieces.append(COUNTS[n] - decomposable)
    assert min(pieces[1:]) > 0
    small_enumeration(pieces)
    for n in range(last+1, 321):
        pieces.append(max(pieces[i] * pieces[n-i] for i in range(1, last+1)))

    # Evaluate 2 sum b_n (den/num)^n > 1 with a common denominator num^degree.
    num, den = LOWER.numerator, LOWER.denominator
    degree = len(pieces) - 1
    weighted = 2 * sum(b * den**n * num**(degree-n) for n, b in enumerate(pieces))
    assert weighted > num**degree
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    certify()
