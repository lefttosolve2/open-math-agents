import OMAStatements.S_mo_301315

namespace OMA.P_mo_301315

open OMA.S_mo_301315

theorem solution : psi 9 2 = 1/2 ∧ ¬ ∃ x : ZMod 9, x^2 = 2 := by
  constructor
  · unfold psi
    have hdiv : (9 : ℕ).divisors = {1, 3, 9} := by decide
    have hpf : (9 : ℕ).primeFactors = {3} := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9, Nat.primeFactors_pow 3 (by norm_num), Nat.Prime.primeFactors (by decide)]
    rw [hdiv, hpf, Finset.card_singleton]
    have hj1 : jacobiSym 2 1 = 1 := by norm_num
    have hj3 : jacobiSym 2 3 = -1 := by
      rw [jacobiSym.at_two (by decide : Odd 3)]
      norm_num
    have hj9 : jacobiSym 2 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by norm_num, jacobiSym.mul_right, hj3]
      norm_num
    simp [hj1, hj3, hj9]
  · decide

end OMA.P_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := OMA.P_mo_301315.solution
