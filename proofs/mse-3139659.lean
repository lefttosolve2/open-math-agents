import OMAStatements.S_mse_3139659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3139659.main := by
  intro n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | h
  · left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
    push_cast
    have key : ∀ x : ZMod 16, (x + x) * (x + x + 2) * (x + x + 4) = 0 := by decide
    exact key _
  · right
    exact (h.mul (h.add_even ⟨1, by norm_num⟩)).mul (h.add_even ⟨2, by norm_num⟩)
