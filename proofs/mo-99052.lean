import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, hs, hx, hy, hz⟩
    have hz' : z = -(x + y) := by linear_combination hs
    subst hx hy hz
    rw [hz']
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self X
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self Y
    have h2 : (X + Y - Z - 2 * x * y) * (X + Y - Z + 2 * x * y) = 0 := by
      rw [hx, hy] at h ⊢
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine ⟨x, -y, y - x, by ring, by rw [hx]; ring, by rw [hy]; ring, ?_⟩
      rw [hx, hy] at h3
      linear_combination h3
    · refine ⟨x, y, -(x + y), by ring, by rw [hx]; ring, by rw [hy]; ring, ?_⟩
      rw [hx, hy] at h3
      linear_combination h3
