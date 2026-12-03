import OMAStatements.S_mo_473435
import Mathlib

open Set OMA.S_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x y => y ≤ x, Iic, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    exact ⟨n, mem_Iic.mpr le_rfl, fun y hy => ⟨n, mem_Iic.mpr le_rfl, le_rfl, hy⟩⟩
  · rintro ⟨x, hx, hh⟩
    have hy : x + 1 ∈ ⋃ n : ℕ, Iic n := mem_iUnion.mpr ⟨x + 1, mem_Iic.mpr le_rfl⟩
    obtain ⟨z, _, hzx, hyz⟩ := hh (x + 1) hy
    omega
