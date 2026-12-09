import OMAStatements.S_oeis_a290491

-- Reduction oeis-a290491.R1 of A290491: Number of ways to write 12*n+1 as x^2 + 4*y^2 + 8*z^4, where x and y are positive integers and z is a nonnegative integer.
-- Credit: @perturbedmuffin
-- Idea: the set of representations of 12n + 1 is finite (all coordinates are at most 12n + 1), so two different
-- representations give a(n) >= 2, which settles both parts of the conjecture for that n (a(n) > 0 and a(n) != 1).
-- The largest listed singleton is 25482. H1 is the conjecture on the finite range n <= 25482 (a computation),
-- H2 the open tail: every n > 25482 has two different representations (checked numerically far beyond).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a290491_R1
open OMA.S_oeis_a290491

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 25482 → (0 < a n ∧ (a n = 1 →
      n ∈ ({4, 10, 18, 28, 39, 49, 98, 142, 163, 184, 208, 320, 382, 408, 814, 910, 1414,
        2139, 2674, 3188, 3213, 4230, 6279, 25482} : Finset ℕ)))

def H2 : Prop :=
  ∀ n : ℕ, 25482 < n → ∃ x y z x' y' z' : ℕ,
    P n x y z ∧ P n x' y' z' ∧ (x, y, z) ≠ (x', y', z')

private theorem reps_finite (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply (Set.finite_Iic (12 * n + 1, 12 * n + 1, 12 * n + 1)).subset
  rintro ⟨x, y, z⟩ ⟨-, -, h⟩
  have hx : x ≤ 12 * n + 1 := by nlinarith [Nat.zero_le (4 * y ^ 2), Nat.zero_le (8 * z ^ 4)]
  have hy : y ≤ 12 * n + 1 := by nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (8 * z ^ 4)]
  have hz : z ≤ 12 * n + 1 := by
    have h1 : z ≤ z ^ 4 := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · simp [h0]
      · calc z = z ^ 1 := (pow_one z).symm
          _ ≤ z ^ 4 := Nat.pow_le_pow_right h0 (by norm_num)
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (4 * y ^ 2)]
  exact ⟨hx, hy, hz⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290491.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 25482
  · exact h1 n hn hN
  · obtain ⟨x, y, z, x', y', z', hp, hp', hne⟩ := h2 n (by omega)
    have hlt : 1 < a n := by
      unfold a
      rw [Set.one_lt_ncard_iff (reps_finite n)]
      exact ⟨(x, y, z), (x', y', z'), hp, hp', hne⟩
    exact ⟨by omega, fun h => absurd h (by omega)⟩

end OMA.R_oeis_a290491_R1
