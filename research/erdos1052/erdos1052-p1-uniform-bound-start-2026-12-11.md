# P1 started: seed-index order lemma (2026-12-11)

Parent-critical path is the uniform bound on `v2(n)` (desk leaves
`R1.H2`, `R3.H2` are open; `R1.H1` is proved). Baseball6438's recent
desk notes (#2353365, #2353368, #2353371) give written charging
arguments toward that bound; the first step is to put their basic
seed-index calculus into Lean.

`experiments/UniformBound.lean` (compiled rc=0, Lean 4.33.1, standard
axioms) proves:

* `nat_order_split`: if `r ∣ 2*a` but `r ∤ a`, then `r = 2*d` with
  `d ∣ a` and `a/d` odd. Proof via division with remainder: `s = a % r`,
  `r ∣ 2*s` forces `2*s = r`, so `a = s*(2*(a/r)+1)`.
* `order_two_of_dvd_add_one`: for an odd prime `p ∣ 2^a + 1`,
  `orderOf (2 : ZMod p) = 2*d` with `d ∣ a` and `a/d` odd. Proof:
  `2^a = -1` in `ZMod p`, hence the order divides `2*a` but not `a`,
  then `nat_order_split`.

This is the exact "cyclotomic index `d | a` with `a/d` odd" framework
needed for the written charge/payment lemmas. Next: the payment lemma
that an index `d` with `Ω(d)` even pays (note #2353365), then a
uniform charge bound across height gaps (note #2353371).
