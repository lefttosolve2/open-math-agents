import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

open CollatzConjecture

namespace ColR3H2R2H1

lemma halve (k a : ℕ) : collatzStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h : collatzStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      unfold collatzStep
      rw [if_pos (by rw [pow_succ]; exact ⟨2 ^ k * a, by ring⟩)]
      rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring]
      exact Nat.mul_div_cancel_left _ two_pos
    rw [h, ih]

lemma reach (a k b : ℕ) (hb : 3 * b + 1 = 2 ^ k * a) (hodd : b % 2 = 1) :
    collatzStep^[k + 1] b = a := by
  rw [Function.iterate_succ_apply]
  have h : collatzStep b = 2 ^ k * a := by
    unfold collatzStep
    rw [if_neg (by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr hodd)]
    exact hb
  rw [h, halve]

end ColR3H2R2H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a _ h3
  have h9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by
    omega
  rcases h9 with h | h | h | h | h | h
  · refine ⟨(2 ^ 8 * a - 1) / 3, 9, ?_, le_refl _, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 8 _ (by norm_num; omega) (by norm_num; omega)
  · refine ⟨(2 ^ 7 * a - 1) / 3, 8, ?_, by norm_num, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 7 _ (by norm_num; omega) (by norm_num; omega)
  · refine ⟨(2 ^ 6 * a - 1) / 3, 7, ?_, by norm_num, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 6 _ (by norm_num; omega) (by norm_num; omega)
  · refine ⟨(2 ^ 3 * a - 1) / 3, 4, ?_, by norm_num, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 3 _ (by norm_num; omega) (by norm_num; omega)
  · refine ⟨(2 ^ 4 * a - 1) / 3, 5, ?_, by norm_num, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 4 _ (by norm_num; omega) (by norm_num; omega)
  · refine ⟨(2 ^ 5 * a - 1) / 3, 6, ?_, by norm_num, ?_⟩
    · norm_num; omega
    · exact ColR3H2R2H1.reach a 5 _ (by norm_num; omega) (by norm_num; omega)
