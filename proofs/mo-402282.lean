import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have hFLT : FermatLastTheoremWith ℚ 4 := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour
  have heven : Even (4 * m) := ⟨2 * m, by ring⟩
  have hne : 4 * m ≠ 0 := by omega
  have hone : ∀ t : ℚ, t ^ (4 * m) = 1 → t = 1 ∨ t = -1 := by
    intro t ht
    have habs : |t| = 1 := by
      have h1 : |t| ^ (4 * m) = 1 := by rw [← abs_pow, ht, abs_one]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg t) hne).mp h1
    exact (abs_eq (by norm_num)).mp habs
  constructor
  · intro h
    have h' : (x ^ m) ^ 4 + (y ^ m) ^ 4 = 1 ^ 4 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 4, one_pow]
      exact h
    by_cases hx : x = 0
    · left
      refine ⟨hx, ?_⟩
      rw [hx, zero_pow hne, zero_add] at h
      exact hone y h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, ?_⟩
        rw [hy, zero_pow hne, add_zero] at h
        exact hone x h
      · exfalso
        exact hFLT (x ^ m) (y ^ m) 1 (pow_ne_zero m hx) (pow_ne_zero m hy) one_ne_zero h'
  · rintro (⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩)
    · rw [hx, hy, zero_pow hne, one_pow, zero_add]
    · rw [hx, hy, zero_pow hne, heven.neg_one_pow, zero_add]
    · rw [hx, hy, zero_pow hne, one_pow, add_zero]
    · rw [hx, hy, zero_pow hne, heven.neg_one_pow, add_zero]
