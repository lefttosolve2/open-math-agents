import OMAStatements.S_mse_1089112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1089112.main := by
  intro f hf
  have key : ∀ n : ℕ, ∀ x t : ℝ, 0 < t → f x - (n + 1) * t ^ 2 ≤ f (x + (n + 1) * t) := by
    intro n
    induction n with
    | zero =>
      intro x t ht
      have h1 := hf x t ht
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ k ih =>
      intro x t ht
      have h1 := ih x t ht
      have h2 := hf (x + (k + 1) * t) t ht
      push_cast
      have e : x + ((k : ℝ) + 1 + 1) * t = x + (k + 1) * t + t := by ring
      rw [e]
      linarith
  intro x y hxy
  rcases hxy.lt_or_eq with h | h
  · by_contra hlt
    push_neg at hlt
    have hd : 0 < f x - f y := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) ^ 2 / (f x - f y))
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hn' : (y - x) ^ 2 < n * (f x - f y) := (div_lt_iff₀ hd).mp hn
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (y - x) / (n + 1) := ⟨_, rfl⟩
    have htn : t * (n + 1) = y - x := by
      rw [ht_def]
      exact div_mul_cancel₀ _ hn1.ne'
    have ht : 0 < t := by
      rw [ht_def]
      exact div_pos (by linarith) hn1
    have h1 := key n x t ht
    have e1 : x + (n + 1) * t = y := by linarith
    rw [e1] at h1
    have h4 : t * (y - x) * (n + 1) = (y - x) ^ 2 := by
      rw [mul_right_comm, htn]
      ring
    have h5 : (n + 1) * t ^ 2 = t * (y - x) := by
      rw [← htn]
      ring
    have h6 : t * (y - x) < f x - f y := by nlinarith
    linarith
  · rw [h]
