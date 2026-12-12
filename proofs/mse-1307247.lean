import OMAStatements.S_mse_1307247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1307247.main := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have h2 := congrFun hn n
  cases hb : f n n <;> simp [hb] at h2
