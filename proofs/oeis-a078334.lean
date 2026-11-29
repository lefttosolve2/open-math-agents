import OMAStatements.S_oeis_a078334
import Mathlib

namespace OMA.A078334Proof

open OMA.S_oeis_a078334

lemma A005728_ten : A005728 10 = 33 := by decide

theorem main_disproof : ¬ (∀ n : ℕ, 1 ≤ n → (A005728 n).Prime) := by
  intro h
  have h10 := h 10 (by norm_num)
  rw [A005728_ten] at h10
  norm_num at h10

end OMA.A078334Proof

open OMA.A078334Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078334.main) := main_disproof
