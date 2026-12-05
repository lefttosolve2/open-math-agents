import OMAStatements.S_oeis_a084562

-- Reduction oeis-a084562.R2 of A084562: Even numbers having no more than two partitions into two odd primes.
-- Credit: @Aafimalek
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Why a second reduction: H1 of oeis-a084562.R1 is a biconditional that is false at n = 0
-- (0 is even, numPartitions 0 = 0 since Finset.range 1 = {0} holds no prime, and 0 is not in the
-- listed set), so R1 can never close. R2 keeps the same three windows and states the small one as
-- the target's own implication, which holds at n = 0. H2 and H3 are R1's H2 and H3 verbatim, so
-- proofs written for those steps carry over unchanged up to the namespace.
--
-- Data (exact arithmetic over the statement's definition): the even n in [0, 20000] with at most
-- two partitions are 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68. H1 and H2 are finite
-- checks; H3 is the open tail, a lower bound of Goldbach strength.

namespace OMA.R_oeis_a084562_R2

/-- The window `n ≤ 2000`: at most two partitions into two odd primes forces `n ≤ 68`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → n ≤ 2000 → OMA.S_oeis_a084562.numPartitions n ≤ 2 → n ≤ 68

/-- The window `2000 < n ≤ 20000` (the statement of `oeis-a084562.R1.H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 2000 < n → n ≤ 20000 →
    OMA.S_oeis_a084562.numPartitions n ≤ 2 → n ≤ 68

/-- The open tail `n > 20000` (the statement of `oeis-a084562.R1.H3`). -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084562.main := by
  intro h1 h2 h3 n hEven hLe
  by_cases hb1 : n ≤ 2000
  · exact h1 n hEven hb1 hLe
  · by_cases hb2 : n ≤ 20000
    · exact h2 n hEven (by omega) hb2 hLe
    · have h := h3 n hEven (by omega)
      omega

end OMA.R_oeis_a084562_R2
