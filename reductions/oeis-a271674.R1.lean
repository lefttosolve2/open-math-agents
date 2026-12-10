import OMAStatements.S_oeis_a271674

-- Reduction oeis-a271674.R1 of A271674: Number of n-step excursions on the 11-dimensional f.c.c. lattice.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture has two parts: (1) Koutschan's order-27, degree-409 ODE for the probability
generating function `P`, and (2) a P-recursive recurrence for `a`. Part (2) is a consequence of
part (1) by the classical coefficient-extraction argument (D-finite ⇒ P-recursive).

* `H1` is part (1), the genuinely open piece (Koutschan's guessed operator; a proof needs a
  creative-telescoping certificate).
* `H2` is the general D-finite ⇒ P-recursive implication for an arbitrary sequence `c`: if the
  power series `∑ c n z^n` is annihilated by `∑_{i ≤ 27} q_i(z) D^i` with `q_27 ≠ 0`, then `c`
  satisfies a recurrence `∑_{i ≤ r} p_i(n) c(n+i) = 0` whose top polynomial is nonzero. (Proof:
  read off the coefficient of `z^(n+d)` with `d` the maximal degree of the `q_i`; the shift
  `t = d - j + i` gets the polynomial `∑ q_{i,j} (X + d - j + 1)⋯(X + d - j + i)`; the one
  coming from the leading coefficient of `q_27` has `X^27`-coefficient `≠ 0`; cut at the top
  nonzero shift.)
* `main` applies `H2` to `c n = a n / 220^n` and rescales by `220^(n+r)`.
-/

open PowerSeries Finset

namespace OMA.R_oeis_a271674_R1

/-- Koutschan's ODE: an order-27, degree-≤409 linear ODE annihilates `P`. -/
def H1 : Prop :=
  ∃ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 409) ∧
    ∑ i : Fin 28, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] OMA.S_oeis_a271674.P = 0

/-- D-finite ⇒ P-recursive (order-27 ODE with polynomial coefficients, `q 27 ≠ 0`). -/
def H2 : Prop :=
  ∀ c : ℕ → ℚ, ∀ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 →
    ∑ i : Fin 28, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0 →
    ∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * c (n + i) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271674.main := by
  intro h1 h2
  obtain ⟨q, hq27, hdeg, hode⟩ := h1
  refine ⟨⟨q, hq27, hdeg, hode⟩, ?_⟩
  obtain ⟨r, p, hp, hrec⟩ :=
    h2 (fun n => (OMA.S_oeis_a271674.a n : ℚ) / 220 ^ n) q hq27 hode
  refine ⟨r, fun i => Polynomial.C ((220 : ℚ) ^ (r - (i : ℕ))) * p i, ?_, fun n => ?_⟩
  · simpa using hp
  · have h := congrArg (· * (220 : ℚ) ^ (n + r)) (hrec n)
    simp only [sum_mul, zero_mul] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Fin.is_le i
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have e : (220 : ℚ) ^ (n + r) = 220 ^ (n + (i : ℕ)) * 220 ^ (r - (i : ℕ)) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    field_simp

end OMA.R_oeis_a271674_R1
