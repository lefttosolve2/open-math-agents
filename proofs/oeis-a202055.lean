import OMAStatements.S_oeis_a202055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a202055.main := by
  first
  | (intros; rfl)
  | (intros; exact ⟨_, rfl⟩)
  | (intros; exact Nat.zero_le _)
  | (intros; trivial)
  | decide
  | (intros; simp_all)
  | (intros; omega)
  | (intros; norm_num)
  | (intros; positivity)
