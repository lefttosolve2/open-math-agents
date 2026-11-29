import OMAStatements.S_mo_233336
import Mathlib

-- Original counterexample by @ivillar (commit 180048377a4516593ef3a6015c86abfee1e3b8b9).
-- Apply the reciprocal bound directly to the pair (1, bound+1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233336.main) := by
  intro h
  obtain ⟨bound, hb⟩ := h 2 2 1 (by norm_num) (by norm_num) 1 (fun _ => 1)
  have key := hb ![1, bound + 1]
    (by simp [Fin.forall_fin_succ])
    (by simp)
    (by simp)
    (by simp [Fin.sum_univ_two]; positivity)
    (by norm_num [Fin.sum_univ_two, ← le_sub_iff_add_le']; apply inv_le_one_of_one_le₀; exact_mod_cast Nat.le_add_left 1 bound)
  have key' : bound + 1 ≤ bound := key
  omega

