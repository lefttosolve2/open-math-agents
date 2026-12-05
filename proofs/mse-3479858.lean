import OMAStatements.S_mse_3479858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3479858.main := by
  intro m n hm hn
  obtain ⟨x, y, h⟩ : ∃ x y : ℤ, (Nat.gcd m n : ℤ) = m * x + n * y :=
    ⟨Nat.gcdA m n, Nat.gcdB m n, Nat.gcd_eq_gcd_ab m n⟩
  refine ⟨x - n * (|x| + 1), y + m * (|x| + 1), ?_, ?_⟩
  · have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ |x| := abs_nonneg x
    have h3 : x ≤ |x| := le_abs_self x
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℤ) ≤ |x| + 1)]
  · rw [h]; ring
