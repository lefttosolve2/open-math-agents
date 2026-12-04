import OMAStatements.S_mo_419970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  obtain ⟨q, h1, h2, h3⟩ := Nat.exists_prime_gt_modEq_one n (pow_pos hp.pos k).ne'
  exact ⟨q, h1, h2, h3⟩
