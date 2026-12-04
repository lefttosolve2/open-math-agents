import OMAStatements.S_mo_473435

open OMA.S_mo_473435

namespace OMA.P_mo_473435
end OMA.P_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => {m | m ≤ n}, ?_, ?_, ?_⟩
  · intro n m hm
    exact Nat.le_succ_of_le hm
  · intro n
    exact ⟨n, Nat.le_refl n, fun y hy => ⟨n, Nat.le_refl n, Nat.le_refl n, hy⟩⟩
  · rintro ⟨x, -, h⟩
    obtain ⟨z, -, h1, h2⟩ := h (x+1) (Set.mem_iUnion.2 ⟨x+1, Nat.le_refl _⟩)
    have h1' : z ≤ x := h1
    have h2' : x + 1 ≤ z := h2
    omega
