import Mathlib

/-!
# Square hidden number problem

Source: https://mathoverflow.net/questions/456886 (posed by mtheorylord, Oct 21 2023)
Credit: @tempico

The question, verbatim: "Suppose I have a mystery number `m` modulo `p` that I wish to find.
I know the value of `m + x_i^2` where `x_i` is randomly chosen modulo `p` for some large
number of different `x_i`, `N` many, `N ≫ log(p)`. Is it possible to deduce the value of `m`?
If we replace `m + x_i^2` with `m + C_i * x_i^2` for known `C_i`, can we find `m`?"
The author conjectures "the answer should be yes in both cases, there are roughly `p/2`
quadratic residues so each question gives around `1` bit of information".

A comment by the author fixes the setting: `p` is known, the `x_i` are unknown, `m` is
unknown, and the values `m + x_i^2` are given. Ilya Bogdanov's comment ("roughly `p/2`
values suffice") shows the discussion is about when the given values determine `m`.

Formalization choices (the source is informal; the standard readings are taken):
* Both questions are stated at once: the first is the special case `C ≡ fun _ => 1` of the
  second, so `C` is universally quantified ("for known `C_i`" – the conjectured answer is yes
  for every choice of the known coefficients). The consistency predicate below may depend on
  `C`, `N` and `p`: the solver knows them.
* "Deduce `m`" is read information-theoretically: with high probability the given values
  determine `m` uniquely, i.e. `m` is the only candidate that could have produced them.
  This is the reading the author's own bit-counting heuristic and the comments address.
  The stronger algorithmic reading (an *efficient* procedure, as in Bleichenbacher's attack
  on the linear version `m + K_i x_i`, eprint 2013/346) has no Mathlib encoding and is not
  formalized here.
* "Randomly chosen modulo `p`": the `x_i` are independent uniform draws in `ZMod p`
  ("some large number of different `x_i`, `N` many" is read as `N` separate draws;
  conditioning on the draws being distinct is neither stated nor standard). The draws are
  the maps `x : Fin N → ZMod p`, all `p ^ N = Fintype.card (Fin N → ZMod p)` of them equally
  likely, so "at least half of the draws determine `m`" is the probability-≥-1/2 reading of
  "it is possible to deduce `m`" (the source gives no confidence level; the author's
  heuristic suggests the probability tends to `1` as the constant `c` grows, since each
  extra draw can only shrink the set of consistent wrong candidates).
* "`N ≫ log(p)`" (Vinogradov): there is an absolute constant `c > 0` with `c * log p ≤ N`.
  The base of the logarithm only changes `c`; we use `Nat.log 2 p = ⌊log₂ p⌋`.
* `p` is an odd prime (`2 < p`): the source counts "roughly `p/2` quadratic residues", which
  holds only for odd `p` (there are `(p+1)/2` squares including `0`). For `p = 2` the problem
  degenerates: squaring is a bijection modulo `2`, every residue is a square, so each value
  `m + x_i^2` is uniform regardless of `m` and carries no information — every candidate is
  consistent with every observation and `m` is never determined. The hidden-number-problem
  literature works with large odd primes.
* Squares include `0` (`z = 0` is allowed in `Consistent`), matching "randomly chosen modulo
  `p`" (each `x_i` can be `0`).

Degenerate-parameter sweep:
* `N = 0` never satisfies the hypothesis (`c ≥ 1` and `Nat.log 2 p ≥ 1` for `p ≥ 3`), which is
  necessary: with no data every candidate is vacuously consistent.
* The constant `c` is genuinely constrained. For `p = 3` (so `Nat.log 2 p = 1`), `C ≡ 1`,
  `m = 0`: a wrong candidate `m + 1` survives a draw with probability `2/3` and `m + 2` with
  probability `1/3`, and for `N = 1` one of them survives every draw (determination
  probability `0`); for `N = 2` the two failure events are disjoint, so determination
  happens with probability `4/9 < 1/2`. The conclusion already holds at `N = 3`
  (probability `2/3`). So the conjecture needs some `c ≥ 3`; it is plausible for `c = 3` by
  the standard estimate `Pr[x ^ 2 - a is a square] ≤ (p+1)/(2p)` for `a ≠ 0` (the character
  sum `∑ x, χ(x ^ 2 - a) = -1`) and a union bound over the `p - 1` wrong candidates.
* `C i = 0` makes the observation `m + 0 = m` and forces uniqueness for every draw (no
  degeneracy); `m` is arbitrary (the statement is invariant under translating `m`).
* The statement is neither vacuous (for every odd prime `p` there are `N ≥ c * log₂ p`) nor
  trivial: for small `N` the conclusion genuinely fails, as above.

For `C ≡ fun _ => 1`, `Consistent C y m'` unfolds to `∀ i, IsSquare (y i - m')`.
-/

namespace OMA.S_mo_456886

/-- `Consistent C y m'`: the candidate `m'` could have produced the observations `y`, i.e.
each `y i` has the form `m' + C i * z ^ 2` for some `z` (the source: "the value of
`m + C_i * x_i ^ 2`" with `C_i` known). For `C ≡ 1` this says `y i - m'` is a square. -/
def Consistent {p N : ℕ} (C : Fin N → ZMod p) (y : Fin N → ZMod p) (m' : ZMod p) : Prop :=
  ∀ i : Fin N, ∃ z : ZMod p, m' + C i * z ^ 2 = y i

/-- **Square hidden number problem.** There is an absolute constant `c > 0` such that: for
every odd prime `p` and every `N ≥ c * log₂ p` (`N ≫ log p` in the source), for every choice
of known coefficients `C` and every `m`: for at least half of the `N`-tuples of independent
uniform draws `x`, the values `m + C i * (x i) ^ 2` determine `m` uniquely, in that every
candidate consistent with them equals `m`. The case `C ≡ fun _ => 1` is the source's first
question, general known `C` its second; the conjectured answer is yes in both cases. -/
theorem main :
    ∃ c : ℕ, 0 < c ∧
      ∀ p : ℕ, [NeZero p] → p.Prime → 2 < p →
        ∀ N : ℕ, c * Nat.log 2 p ≤ N →
          ∀ C : Fin N → ZMod p, ∀ m : ZMod p,
            p ^ N ≤
              2 * Nat.card {x : Fin N → ZMod p //
                ∀ m' : ZMod p, Consistent C (fun i => m + C i * x i ^ 2) m' → m' = m} := by
  sorry

end OMA.S_mo_456886
