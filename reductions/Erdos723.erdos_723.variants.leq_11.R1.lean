import FormalConjectures.ErdosProblems.«723»

/-!
# Reduction R1 of Erdős 723 (`variants.leq_11`)

Split into the two orders ≤ 11 that are not prime powers. See the comments below for why these
are exactly the residual cases.
-/

open Configuration

-- Reduction Erdos723.erdos_723.variants.leq_11.R1 of Erdős Problem 723: The prime power conjecture. — leq 11
-- Credit: @yubingz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Why this is the natural split: mathlib's `ProjectivePlane.order` is `lineCount - 1`, and
-- `one_lt_order` gives `2 ≤ order`, so the orders admitted by `order ≤ 11` are 2..11. Of those,
-- only 6 and 10 fail to be prime powers. Everything except those two values is discharged here,
-- so H1 and H2 are exactly the residual mathematical content of the problem.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1

/-- No projective plane has order 6. (Bruck–Ryser–Chowla: 6 ≡ 2 mod 4 and 6 is not a sum of two
squares.) -/
def H1 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L] (pp : ProjectivePlane P L),
    pp.order = 6 → False

/-- No projective plane has order 10. (Bruck–Ryser–Chowla does *not* apply: 10 = 1 + 9 is a sum of
two squares; the exclusion is the 1989 exhaustive computation of Lam, Thiel and Swiercz.) -/
def H2 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L] (pp : ProjectivePlane P L),
    pp.order = 10 → False

/-- Among the orders `2 ≤ n ≤ 11`, the only two that are not prime powers are 6 and 10. -/
theorem isPrimePow_of_le_eleven (n : ℕ) (h2 : 2 ≤ n) (h11 : n ≤ 11) (h6 : n ≠ 6) (h10 : n ≠ 10) :
    IsPrimePow n := by
  interval_cases n
  · exact ⟨2, 1, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 1, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 1, by decide, by norm_num, by norm_num⟩
  · exact absurd rfl h6
  · exact ⟨7, 1, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 3, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 2, by decide, by norm_num, by norm_num⟩
  · exact absurd rfl h10
  · exact ⟨11, 1, by decide, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @Erdos723.erdos_723.variants.leq_11 := by
  intro h1 h2 P L _ _ _ pp hle
  have hge : 2 ≤ pp.order := pp.one_lt_order
  by_cases h6 : pp.order = 6
  · exact absurd h6 (h1 pp)
  by_cases h10 : pp.order = 10
  · exact absurd h10 (h2 pp)
  exact isPrimePow_of_le_eleven pp.order hge hle h6 h10

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1
