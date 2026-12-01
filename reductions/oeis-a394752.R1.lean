import OMAStatements.S_oeis_a394752

-- Reduction oeis-a394752.R1 of A394752: P-positions of the octal game .404
-- (remove 1 or 3 stones and split the rest into two nonempty piles; G(n) = mex of the
-- resulting xor-values). Credit: @g-wimmer
--
-- The target is: G 286 = 0, and G n != 0 for every n >= 287.
--
-- Exact Sprague-Grundy computation (Python, same recursion as the Lean definition):
-- G(0..30) = 0,0,0,1,1,2,2,3,3,4,1,1,5,6,3,3,2,2,1,1,0,8,7,7,2,5,5,4,0,1,1, matching the
-- statement header; the zeros of G on 0..4000 are exactly {0,1,2,20,28,86,286}, so 286 is the
-- last zero up to 4000. No period p in 1..299 makes G(n) = G(n-p) hold for all n from any
-- tested window start through 4000, so the standard eventually-periodic route is not
-- available at this range; the tail beyond a finite check is open.
--
-- H1 states the exact zero set (the first conjunct, in a strictly stronger form).
-- H2 is the finite slice 287..99999 of the tail, sieve-able (verified by direct computation for
-- 287..4000). H3 is the analytic tail beyond 10^5, open.
-- The zero set is an inline Finset literal (the linter allows only the H definitions to be
-- declared); membership closes by decide.

namespace OMA.R_oeis_a394752_R1

def H1 : Prop := {n : ℕ | OMA.S_oeis_a394752.G n = 0} =
  (({0, 1, 2, 20, 28, 86, 286} : Finset ℕ) : Set ℕ)

def H2 : Prop := ∀ n : ℕ, 287 ≤ n ∧ n < 100000 → OMA.S_oeis_a394752.G n ≠ 0

def H3 : Prop := ∀ n : ℕ, 100000 ≤ n → OMA.S_oeis_a394752.G n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394752.main := by
  intro h1 h2 h3
  refine ⟨?z, ?tail⟩
  · have hm : (286 : ℕ) ∈
      (({0, 1, 2, 20, 28, 86, 286} : Finset ℕ) : Set ℕ) := by decide
    rw [← h1] at hm
    exact hm
  · intro n hn
    by_cases hsmall : n < 100000
    · exact h2 n ⟨hn, hsmall⟩
    · exact h3 n (by omega)

end OMA.R_oeis_a394752_R1
