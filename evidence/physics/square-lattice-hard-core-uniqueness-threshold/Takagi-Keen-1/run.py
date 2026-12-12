"""Bound square-lattice taxi walks by excluding short closed subwalks."""
from array import array
from fractions import Fraction
import json
import numpy as np


def polygon_words(length):
    visited = {(0, 0), (1, 0)}

    def extend(x, y, horizontal, word, previous_turn):
        for turn in range(2 - previous_turn):
            along_x = horizontal ^ turn
            u = x + (1 - 2 * (y % 2) if along_x else 0)
            v = y + (0 if along_x else 1 - 2 * (x % 2))
            new_word = word + bytes([turn])
            used = len(new_word) + 1
            if (u, v) == (0, 0):
                yield new_word
            elif (used + abs(u) + abs(v) <= (length if new_word[0] else min(40,length))
                  and (u, v) not in visited):
                visited.add((u, v))
                yield from extend(u, v, along_x, new_word, turn)
                visited.remove((u, v))

    yield bytes([1, 1])
    yield from extend(1, 0, True, b"", 0)


def automaton(words):
    edges = [array("i", [-1]), array("i", [-1])]
    terminal = bytearray(1)
    for word in words:
        i = 0
        for bit in word:
            if edges[bit][i] == -1:
                edges[bit][i] = len(terminal)
                edges[0].append(-1)
                edges[1].append(-1)
                terminal.append(0)
            i = edges[bit][i]
        terminal[i] = True
    fail = array("i", [0]) * len(terminal)
    queue = array("i")
    for bit in range(2):
        j = edges[bit][0]
        if j < 0:
            edges[bit][0] = 0
        else:
            queue.append(j)
    for i in queue:
        terminal[i] |= terminal[fail[i]]
        for bit in range(2):
            j = edges[bit][i]
            suffix = edges[bit][fail[i]]
            if j < 0:
                edges[bit][i] = suffix
            else:
                fail[j] = suffix
                queue.append(j)
    forbidden = np.frombuffer(terminal, dtype=np.uint8)
    for edge in edges:
        targets = np.frombuffer(edge, dtype=np.int32)
        targets[forbidden[targets].astype(bool)] = len(terminal)
    return tuple(np.frombuffer(edge, dtype=np.int32) for edge in edges)


def certify(length, iterations):
    left, right = automaton(polygon_words(length))
    # Scale by ceiling at each step. Any positive final vector suffices.
    weights = np.full(len(left)+1, 10**10, dtype=np.int64)
    weights[-1] = 0
    for _ in range(iterations):
        if int(weights.max()) > 10**15:
            raise ArithmeticError("weight scaling would overflow")
        weights[:-1] = np.maximum(1, ((weights[left]+weights[right])*1000+1586)//1587)
    # Round each ratio upwards to a millionth using bounded integer batches.
    rate_num = 0
    for start in range(0,len(left),100000):
        block = slice(start, min(start+100000,len(left)))
        sums = weights[left[block]]+weights[right[block]]
        w = weights[block]
        if max(int(sums.max()),int(w.max())) > 10**12:
            raise ArithmeticError("certificate product would overflow")
        rate_num = max(rate_num,int(((sums*1000000+w-1)//w).max()))
    rate = Fraction(rate_num,1000000)
    return len(left), rate, rate**4-1


if __name__ == "__main__":
    states, rate, bound = certify(44, 120)
    if bound >= Fraction("5.3506"):
        raise ArithmeticError("the enclosure did not improve the published bound")
    print(json.dumps({"interval": ["2.538", str(bound)]}))
