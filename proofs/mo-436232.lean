import OMAStatements.S_mo_436232
import Mathlib.Data.Nat.Basic

namespace OMA.X_mo_436232
open OMA.S_mo_436232

lemma correct (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ)
    (h : ∀ r ∈ rows, 0 < r.1) : search rows b v = true ↔ feasible rows b v := by
  induction rows generalizing b v with
  | nil => simp [search, feasible]
  | cons r rs ih =>
    rcases r with ⟨d,w⟩
    have hd : 0 < d := h (d,w) (by simp)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => h r (by simp [hr])
    simp only [search, feasible, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le hd, ih _ _ hrs]

end OMA.X_mo_436232

open OMA.X_mo_436232 OMA.S_mo_436232 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have pos : ∀ r ∈ seven, 0 < r.1 := by
    simp [seven]
  refine ⟨correct, ?_, ?_⟩
  · rw [← correct _ _ _ _ pos]
    decide
  · rw [← correct _ _ _ _ pos]
    decide
