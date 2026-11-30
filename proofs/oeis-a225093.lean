import OMAStatements.S_oeis_a225093
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225093.main) := by
  intro h
  have hmem : (2809 : ℕ) ∈ OMA.S_oeis_a225093.sieve 736 := by decide +kernel
  have hp := (h 2809).mp ⟨736, hmem⟩
  norm_num at hp
