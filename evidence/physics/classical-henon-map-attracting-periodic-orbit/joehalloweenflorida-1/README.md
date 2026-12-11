# Classical Hénon map: no attracting periodic orbit of period ≤ 35 in Q

Problem: https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit

`run.py` proves that H(x, y) = (1 + y − (7/5)x², (3/10)x) has **no sink of period p ≤ 35** in Hénon's quadrilateral Q. So p* ≥ 36, and it prints the enclosure

  θ = 1/p* ∈ [0, 1/36].

The brief lists 0 ≤ θ ≤ 1/29 as known (periods ≤ 28, Galias and Tucker) and asks for exclusions with N ≥ 32. A pending PR claims N = 32 (θ ≤ 1/33). This result adds periods 33, 34 and 35. It does not decide whether a sink of larger period exists.

Run time: about 3 minutes on one core, where periods 33–35 take most of it. Peak allocated memory: about 0.8 GB (tracemalloc). The program uses only NumPy and the standard library.

## Reduction

Let a = 7/5 and b = 3/10. If {(x_k, y_k)} is a periodic orbit of period p in Q, then y_k = b x_{k−1}, and the x-coordinates form a cyclic sequence (k mod p) with

  x_{k+1} = 1 + b x_{k−1} − a x_k²,  x_k ∈ [−1.33, 1.32],  (R)

since every point of Q has its x-coordinate in that range (the vertices of Q have x between −1.33 and 1.32). Give x_k the symbol s_k = 1 if x_k ≥ 0 and s_k = 0 if x_k ≤ 0; a zero may take either symbol. With the sign fixed, (R) can be solved for each of its three variables:

* x_k = ±√((1 + b x_{k−1} − x_{k+1})/a), with the sign given by s_k;
* x_{k+1} = 1 + b x_{k−1} − a x_k²;
* x_{k−1} = (x_{k+1} − 1 + a x_k²)/b.

`contract` intersects every variable with these three expressions in interval arithmetic. Every solution of (R) inside a box stays inside the contracted box. If some interval becomes empty, there is no solution with that sign pattern.

**Sink test.** DH(x, y) = [[−2a x, 1], [b, 0]] has determinant −b, so the two eigenvalues of M = DH^p at a point of the orbit satisfy λ₁λ₂ = (−b)^p. If both have modulus below 1:
* for real eigenvalues, (1 − |λ₁|)(1 − |λ₂|) > 0 gives |tr M| ≤ |λ₁| + |λ₂| < 1 + |λ₁λ₂| = 1 + b^p;
* for a complex pair, |tr M| ≤ 2bᵖ/² < 1 + b^p.

Hence an interval enclosure of tr M lying outside [−(1 + b^p), 1 + b^p] proves the orbit is not a sink. The trace is invariant under cyclic shifts of the product, so `trace_enc` multiplies the p factors starting at x_0.

## The three steps

1. **Forbidden words (`allowed_words`).** A word w of length L ≤ 20 is kept unless the non-cyclic system (R), for consecutive triples inside the window, with each x_j in its sign half of [−1.33, 1.32], is proved empty by 40 contraction rounds. Words are built by extension, and a word is tried only if its prefix and suffix were kept. So every subword of a kept word is kept. For each kept 20-word, the contracted enclosure of its 11th coordinate (index 10) is stored. Every window of a real orbit is kept, and the stored enclosure contains the corresponding x_k.

2. **Cyclic words (`cyclic_words`).** For each p ≤ 35, `run.py` lists one representative of every rotation class of sign words of length p all of whose cyclic 20-windows are kept. The representative is the least integer among the rotations, with bit j holding s_j.
   * For p > 20, words are grown from kept 20-words one symbol at a time, and each new window is checked. Every rotation of an admissible cyclic word is generated, so its least rotation is too.
   * For p ≤ 20, the candidates are the kept words of length p, which contain all rotations of every admissible cyclic word, because each rotation is a subword of a cyclic window.

   Primitive and non-primitive words are both included. An orbit of least period d | p is also handled at p = d.

3. **Exclusion (`exclude`).** For each word, the initial box is the stored window enclosure of every coordinate, intersected with its sign half. Contraction on the cyclic system then alternates with the trace test. A box is discarded when it is empty or certified. When contraction stalls, the coordinate with the largest width/(|midpoint| + 0.05) is split at its midpoint, and the two halves cover the box. `run.py` asserts that every word of every period ends with all pieces discarded. Otherwise it stops with an error and prints nothing.

Counts of cyclic words processed (a superset of the actual orbits): 34 422 at p = 30, 81 167 at 32, 124 795 at 33, 192 284 at 34, 296 155 at 35.

## Rounding

The parameters and the bounds of Q are enclosed in binary64 intervals checked against exact Fractions (`encl`), and so is 1 + (3/10)^p.

Every arithmetic result r (+, −, ×, /, √; IEEE round-to-nearest) is widened to dn(r) = r − (|r|·2⁻⁵⁰ + 2⁻¹⁰⁰⁰) and up(r) = r + (|r|·2⁻⁵⁰ + 2⁻¹⁰⁰⁰):
* The rounding error of r is at most u|exact| + 2⁻¹⁰⁷⁴, with u = 2⁻⁵³.
* The correction term is computed exactly up to its own rounding, and it is at least 7.9u|r| + 2⁻¹⁰⁰⁰.
* The final subtraction or addition adds at most u(|r| + correction).
* So dn(r) ≤ exact ≤ up(r), including the underflow range.

The interval operations use the usual endpoint formulas: sign cases for scalar products and squares, and min/max of the four products for multiplication.

**NaN handling.** Intersections use `fmax`/`fmin`, which ignore a NaN bound. A NaN can only come from ±∞, and ±∞ appears only after an interval has been proved empty. So lower bounds only rise, upper bounds only fall, and an empty row stays empty. `empty_rows` asserts that rows not proved empty contain no NaN. A row with a NaN trace is not certified by the comparison, so it is bisected rather than accepted.

**Sanity check (not part of `run.py`).** 1903 genuine periodic orbits of periods 1–15, found by Newton's method from random trajectories, all lie in the contracted boxes of their sign words.

## References

* Z. Galias, Rigorous investigation of the Ikeda and Hénon maps, Int. J. Bifurcation Chaos 11 (2001); Z. Galias and W. Tucker, Is the Hénon attractor chaotic?, Chaos 25 (2015) 033102. These give the earlier exclusions and the trace criterion.
* M. Hénon, A two-dimensional mapping with a strange attractor, Commun. Math. Phys. 50 (1976). This is the source of the map and of Q.

Prepared with Claude Code (claude-opus-5-5).
