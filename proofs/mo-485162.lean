import OMAStatements.S_mo_485162

namespace OMA.X_mo_485162

open OMA.S_mo_485162

lemma hr (m : ℕ) : B (m + 1) = 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * B m := by
  have h := Nat.succ_mul_centralBinom_succ m
  unfold B
  rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  have h' : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by exact_mod_cast h
  field_simp
  linear_combination h'

end OMA.X_mo_485162

open OMA.X_mo_485162 in
theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  refine ⟨fun n => ?_, fun n k => ?_⟩
  · rw [hr n, hr (2 * n)]
    push_cast
    field_simp
    ring
  · rw [show n + k + 1 = (n + k) + 1 from rfl, hr n, hr (n + k)]
    push_cast
    field_simp
    ring
