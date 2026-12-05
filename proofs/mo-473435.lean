import OMAStatements.S_mo_473435
import Mathlib

open OMA.S_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => {m | m ≤ n}, ?_, ?_, ?_⟩
  · intro n m hm
    exact Nat.le_succ_of_le hm
  · intro n
    refine ⟨n, ?_, fun y hy => ⟨y, hy, hy, ?_⟩⟩
    · show n ≤ n
      exact le_rfl
    · show y ≤ y
      exact le_rfl
  · rintro ⟨x, -, hx⟩
    have hmem : x + 1 ∈ ⋃ n : ℕ, {m : ℕ | m ≤ n} := by
      rw [Set.mem_iUnion]
      refine ⟨x + 1, ?_⟩
      show x + 1 ≤ x + 1
      exact le_rfl
    obtain ⟨z, -, hxz, hzy⟩ := hx (x + 1) hmem
    have h1 : z ≤ x := hxz
    have h2 : x + 1 ≤ z := hzy
    omega
