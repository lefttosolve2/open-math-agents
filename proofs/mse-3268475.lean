import OMAStatements.S_mse_3268475
import Mathlib

open OMA.S_mse_3268475

theorem s1_key : ∀ (es : List ℕ) (n m : ℕ), follows es n m →
    2 ^ es.sum * m = 3 ^ es.length * n + correction es := by
  intro es
  induction es with
  | nil => intro n m h; simp [follows] at h; simp [h, correction]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', hn', hf⟩ := h
    have := ih n' m hf
    simp only [List.sum_cons, List.length_cons, correction, pow_add, pow_succ]
    calc 2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (3 ^ es.length * n' + correction es) := by rw [this]
      _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * correction es := by ring
      _ = _ := by rw [hn']; ring

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro es n m h
  have h1 := s1_key es n m h
  refine ⟨h1, ?_⟩
  rw [h1]
  show (3 ^ es.length * n + correction es) % n = correction es % n
  rw [mul_comm]
  exact Nat.mul_add_mod _ _ _
