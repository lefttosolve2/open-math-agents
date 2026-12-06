import OMAStatements.S_mo_34936
import Mathlib

open OMA.S_mo_34936 in
theorem OMA.tr0 {K : Type*} [Field K] {n k : ℕ} (w : Word K n k) (hk : 2 ≤ k) :
    w.value.trace = 0 := by
  cases w with
  | leaf A => omega
  | bracket u v => rw [Word.value, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  intro K _ _ d ⟨n, hn, h⟩
  obtain ⟨l, hl, hs⟩ := h 1
  have : (1 : Matrix (Fin n) (Fin n) K).trace = 0 := by
    rw [← hs, Matrix.trace_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact OMA.tr0 w.2 (hl w hw).1
  simp [Matrix.trace_one] at this
  omega
