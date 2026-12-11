import OMAStatements.S_mse_1678557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1678557.main := by
  intro a
  first
    | (obtain ⟨t, -, h1, h2⟩ := Int.erdos_ginzburg_ziv a (s := Finset.univ) (n := 5) (by simp)
       exact ⟨t, h1, by exact_mod_cast h2⟩)
    | (obtain ⟨t, -, h1, h2⟩ := Int.erdos_ginzburg_ziv (n := 5) a (by simp)
       exact ⟨t, h1, by exact_mod_cast h2⟩)
