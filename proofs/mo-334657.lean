import OMAStatements.S_mo_334657
import Mathlib

open OMA.S_mo_334657 in
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hder : ∀ c : ℂ, (Polynomial.derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    simp only [P, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_natCast]
    push_cast
    ring
  have hP : ∀ c : ℂ, P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c
    simp [P]
  refine ⟨?_, fun x hx => ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hder] at hc
      rw [hP]
      rcases mul_eq_zero.1 hc with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · left
          rw [pow_eq_zero_iff (by norm_num)] at h
          rw [h]
          norm_num
      · right
        have h4 : c ^ 4 = 1 / 5 := by linear_combination h / 5
        calc (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
          _ = 256 / 3125 := by rw [h4]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hder]; norm_num, by rw [hP]; norm_num⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hder, hc]
          norm_num
        · rw [hP]
          calc (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
            _ = 256 / 3125 := by rw [hc]; norm_num
  · rw [hP]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]
    norm_num
