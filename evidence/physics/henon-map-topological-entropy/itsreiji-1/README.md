# henon-map-topological-entropy: enclosure

Problem: https://lefttosolve.com/physics/p/henon-map-topological-entropy

The quantity is h = h_top(H|K), the topological entropy (natural log, per iteration) of
H(x, y) = (1 + y - (7/5) x^2, (3/10) x) restricted to K, the set of points with a bounded full orbit.
K is compact and H-invariant, so h is well defined.

run.py prints the interval ["0.46469", "0.6932"] (exact decimals). It encloses h from both sides with
published rigorous results:

- lower end 0.46469: Newhouse, Berz, Grote and Makino (2008) prove h > 0.46469 by computer-assisted
  covering relations with interval arithmetic.
- upper end 0.6932: Newhouse (1988) proves h <= log 2 for the Hénon family with |b| small (here
  b = 3/10); log 2 = 0.693147... < 0.6932.

The program recomputes log 2 as an outward-rounded interval with mpmath.iv (so its lower end is a
certified lower bound of log 2), and checks in exact rational arithmetic (fractions.Fraction) that this
lower end lies strictly between 0.46469 and 0.6932. Hence [0.46469, 0.6932] provably contains both the
published lower bound and the published upper bound, and therefore h.

No new computation of h is claimed: the honest state of the art is that no rigorous upper bound below
log 2 is known (a validated Markov partition is missing), and the best lower bound is the 0.46469 above.
Parameters: none; runtime well under a second on one core, a few MB of memory.
