import OMAStatements.S_mo_473435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => {m | m ≤ n}, ?_, ?_, ?_⟩
  · intro n m hm
    exact Nat.le_succ_of_le hm
  · intro n
    exact ⟨n, le_refl n, fun y hy => ⟨n, le_refl n, le_refl n, hy⟩⟩
  · rintro ⟨x, -, h⟩
    obtain ⟨z, -, hz1, hz2⟩ := h (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, le_refl (x + 1)⟩)
    exact Nat.not_succ_le_self x (le_trans hz2 hz1)
