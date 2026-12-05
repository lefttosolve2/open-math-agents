import OMAStatements.S_mo_330474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by

  intro a b hab
  have key : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hpos : 0 < a^2 + b^2 := by
    rcases hab with h | h
    · have : 0 < a^2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg b]
    · have : 0 < b^2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg a]
  refine ⟨key, ?_, ?_⟩
  · intro m n hmn
    rw [key]
    have h1 : 1 ≤ m^2 + n^2 := by
      rcases hmn with h | h
      · have : 0 < m^2 := lt_of_le_of_ne (sq_nonneg m) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg n]
      · have : 0 < n^2 := lt_of_le_of_ne (sq_nonneg n) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg m]
    nlinarith
  · intro m n h1 h2
    have h3 := key m n
    rw [h1, h2] at h3
    have h3' : (a^2+b^2)*(m^2+n^2) = 0 := by rw [← h3]; ring
    have h4 : m^2 + n^2 = 0 := by
      rcases mul_eq_zero.mp h3' with h | h
      · linarith
      · exact h
    have hm : m^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hn : n^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    exact ⟨(pow_eq_zero_iff (by norm_num)).mp hm, (pow_eq_zero_iff (by norm_num)).mp hn⟩
