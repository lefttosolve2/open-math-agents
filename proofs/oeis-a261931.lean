import OMAStatements.S_oeis_a261931
import Mathlib

namespace OMA.A261931proof
open OMA.S_oeis_a261931

theorem len (k : ℕ) : (build k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [build, step, List.length_append, List.length_singleton, ih]; ring

theorem thm : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold a261931
  rw [show 2 * (k + 1) / 2 = k + 1 by omega]
  have hl := len k
  simp only [build, step]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hl]; omega),
    List.getElem?_append_right (by omega)]
  rw [hl, show 2 * (k + 1) - (2 * k + 2) = 0 by omega]
  rfl

end OMA.A261931proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := OMA.A261931proof.thm
