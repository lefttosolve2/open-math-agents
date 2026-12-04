import OMAStatements.S_mo_330474
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have iden : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hpos : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → 0 < u^2 + v^2 := by
    intro u v h
    rcases h with h | h
    · have : 0 < u^2 := by positivity
      nlinarith [sq_nonneg v]
    · have : 0 < v^2 := by positivity
      nlinarith [sq_nonneg u]
  refine ⟨iden, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · rw [iden]
    have h1 : 1 ≤ m^2 + n^2 := by have := hpos m n hmn; omega
    have h2 : 0 ≤ a^2 + b^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · have hz : (a^2+b^2)*(m^2+n^2) = 0 := by rw [← iden, h1, h2]; ring
    have hmn : m^2 + n^2 = 0 := (mul_eq_zero.mp hz).resolve_left (hpos a b hab).ne'
    have hm : m^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hn : n^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hm, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn⟩
