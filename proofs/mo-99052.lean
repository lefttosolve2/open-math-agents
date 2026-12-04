import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) zero_lt_two
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) zero_lt_two
    have hfac : (x ^ 2 + y ^ 2 - Z - 2 * x * y) * (x ^ 2 + y ^ 2 - Z + 2 * x * y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with hcase | hcase
    · refine ⟨x, -y, -(x - y), by ring, rfl, by ring, ?_⟩
      linear_combination hcase
    · refine ⟨x, y, -(x + y), by ring, rfl, rfl, ?_⟩
      linear_combination hcase
