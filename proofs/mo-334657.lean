import OMAStatements.S_mo_334657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hd : ∀ c : ℂ, (Polynomial.derivative OMA.S_mo_334657.P).eval c
      = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    simp [OMA.S_mo_334657.P, Polynomial.derivative_pow]
  have hP : ∀ c : ℂ, OMA.S_mo_334657.P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c
    simp [OMA.S_mo_334657.P]
  refine ⟨?_, ?_⟩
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
          have h0 : c ^ 5 - c = 0 := by simpa using h
          rw [h0]; norm_num
      · right
        have hz : c ^ 4 = 1 / 5 := by linear_combination (1 / 5) * h
        rw [show (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 by ring, hz]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hd]; norm_num, by rw [hP]; norm_num⟩
      · obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 4 = 1 / 5 :=
          IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num)
        refine ⟨c, ?_, ?_⟩
        · rw [hd, hc]; norm_num
        · rw [hP, show (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 by ring, hc]; norm_num
  · intro x hx
    rw [hP]
    have h1 : x ^ 5 - x = 1 := by linear_combination hx
    rw [h1]; norm_num
