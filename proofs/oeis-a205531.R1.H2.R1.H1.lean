import OMAReductions.R_oeis_a205531_R1_H2_R1

namespace A205531Square

open OMA.S_oeis_a205531

private theorem kronecker_square_nonneg (a : ℤ) (m : ℕ) : 0 ≤ kronecker a (m ^ 2) := by
  by_cases hz : m = 0
  · subst m
    change 0 ≤ kronecker a 0
    rw [kronecker, if_pos rfl]
    split <;> decide
  · have hfactor : (m * m).factorization 2 = m.factorization 2 + m.factorization 2 := by
      rw [Nat.factorization_mul hz hz, Finsupp.add_apply]
    have hcompl :
        m * m / 2 ^ (m * m).factorization 2 =
          (m / 2 ^ m.factorization 2) * (m / 2 ^ m.factorization 2) :=
      Nat.ordCompl_mul m m 2
    have hc : m / 2 ^ m.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hz).ne'
    rw [pow_two, kronecker, if_neg (mul_ne_zero hz hz)]
    change 0 ≤ kroneckerTwo a ^ (m * m).factorization 2 *
      jacobiSym a (m * m / 2 ^ (m * m).factorization 2)
    rw [hcompl, hfactor, pow_add, jacobiSym.mul_right' a hc hc]
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem no_square_witness : OMA.R_oeis_a205531_R1_H2_R1.H1 := by
  intro m y hy
  have hn := kronecker_square_nonneg ((y : ℤ) ^ 2 - 4) m
  rw [hy.1] at hn
  omega

end A205531Square

theorem OMA.solution : OMA.R_oeis_a205531_R1_H2_R1.H1 := A205531Square.no_square_witness
