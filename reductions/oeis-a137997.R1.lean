import OMAStatements.S_oeis_a137997

-- Reduction oeis-a137997.R1 of A137997: Numbers which are not the sum of a triangular number and zero or a prime = 3 (mod 4).
-- Credit: @perturbedmuffin
-- Idea: Sun's refined conjecture (the second conjunct: every n > 90441 is p + k(k+1)/2 with p = 0 or a prime
-- p = 3 mod 4) already gives his first conjecture for every n > 90441, because such a p is 0 or prime. So the first
-- conjunct is needed only on the finite range n <= 90441, where 216 is the only exception (a computation: H1).
-- H2 is the refined conjecture itself, the open core. Proving H1 leaves the whole problem equivalent to H2.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a137997_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 90441 → n ≠ 216 →
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ n = p + k * (k + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 90441 < n →
    ∃ p k : ℕ, (p = 0 ∨ (p.Prime ∧ p % 4 = 3)) ∧ n = p + k * (k + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137997.main := by
  intro h1 h2
  refine ⟨fun n hn h216 => ?_, h2⟩
  by_cases hN : n ≤ 90441
  · exact h1 n hn hN h216
  · obtain ⟨p, k, hp, he⟩ := h2 n (by omega)
    exact ⟨p, k, hp.imp_right And.left, he⟩

end OMA.R_oeis_a137997_R1
