import OMAStatements.S_oeis_a261931
import Mathlib

namespace OMA.S_oeis_a261931

theorem OMA.lenA261931 : ∀ k, (build k).length = 2 * k + 2 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [build, step, ih]; ring

end OMA.S_oeis_a261931

open OMA.S_oeis_a261931 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : 2 * (m + 1) / 2 = m + 1 := by omega
  have h3 : 2 * (m + 1) - (build m).length = 0 := by rw [OMA.lenA261931]; omega
  simp only [a261931, h2, build, step]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, h3]
  · simp
  · rw [OMA.lenA261931]; omega
  · simp [OMA.lenA261931]; omega
