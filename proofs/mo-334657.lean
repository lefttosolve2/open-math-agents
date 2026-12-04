import OMAStatements.S_mo_334657
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hP : ∀ c : ℂ, OMA.S_mo_334657.P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c; simp [OMA.S_mo_334657.P]
  have hd : ∀ c : ℂ, (derivative OMA.S_mo_334657.P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    simp [OMA.S_mo_334657.P, derivative_pow, derivative_sub]
    try ring
  constructor
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hd] at hc
      rw [hP]
      rcases mul_eq_zero.mp hc with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · left
          have : c ^ 5 - c = 0 := pow_eq_zero_iff (by norm_num) |>.mp h
          rw [this]; ring
      · right
        have h4 : c ^ 4 = 1 / 5 := by linear_combination h / 5
        have : (c ^ 5 - c) ^ 4 = (c ^ 4) * (c ^ 4 - 1) ^ 4 := by ring
        rw [this, h4]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hd]; ring, by rw [hP]; ring⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hd, hc]; ring
        · rw [hP]
          have : (c ^ 5 - c) ^ 4 = (c ^ 4) * (c ^ 4 - 1) ^ 4 := by ring
          rw [this, hc]; norm_num
  · intro x hx
    rw [hP]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]; ring
