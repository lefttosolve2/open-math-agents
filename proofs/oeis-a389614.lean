import OMAStatements.S_oeis_a389614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := by
  first
  | (intros; rfl)
  | (intros; exact ⟨_, rfl⟩)
  | (intros; exact Set.mem_range_self _)
  | (intros; exact Nat.zero_le _)
  | (intros; trivial)
  | decide +kernel
  | (intros; simp only [OMA.S_oeis_a389614.a]; split_ifs <;> omega)
  | (intros; simp_all)
