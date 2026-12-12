import OMAStatements.S_mse_1248714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1248714.main := by
  intro a b h
  have h' : Nat.factorial (a + 1) - 1 = Nat.factorial (b + 1) - 1 := h
  have ha := Nat.factorial_pos (a + 1)
  have hb := Nat.factorial_pos (b + 1)
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h2 : Nat.factorial (a + 1) < Nat.factorial (b + 1) :=
      (Nat.factorial_lt (by omega)).2 (by omega)
    omega
  · exact heq
  · have h2 : Nat.factorial (b + 1) < Nat.factorial (a + 1) :=
      (Nat.factorial_lt (by omega)).2 (by omega)
    omega
