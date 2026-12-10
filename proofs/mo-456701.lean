import OMAStatements.S_mo_456701
import Mathlib

open OMA.S_mo_456701

theorem OMA.mo456701.l1 : ∀ m ∈ Finset.range 13,
    B (1 + 2 * m + 2) 1 = (1 + 2 * m) ^ 2 * B (1 + 2 * m) 1 ∧ B (1 + 2 * m) 1 ≠ 0 := by
  decide +kernel

theorem OMA.mo456701.l2 : ∀ m ∈ Finset.range 13,
    B (2 + 2 * m + 2) 2 = (2 + 2 * m) ^ 2 * B (2 + 2 * m) 2 ∧ B (2 + 2 * m) 2 ≠ 0 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro l hl m hm
  have key : B (l + 2 * m + 2) l = (l + 2 * m) ^ 2 * B (l + 2 * m) l ∧ B (l + 2 * m) l ≠ 0 := by
    rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
    interval_cases l
    · exact OMA.mo456701.l1 m hm
    · exact OMA.mo456701.l2 m hm
  have hne : (B (l + 2 * m) l : ℚ) ≠ 0 := by exact_mod_cast key.2
  rw [div_eq_iff hne, key.1]
  push_cast
  ring
