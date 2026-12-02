import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.pm402282 (y : ℚ) (m : ℕ) (hm : m ≠ 0) (h : y ^ m = 1) : y = 1 ∨ y = -1 := by
  have h1 : |y| ^ m = 1 := by rw [← abs_pow, h, abs_one]
  have h2 : |y| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg y) hm).1 h1
  exact (abs_eq zero_le_one).1 h2

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have hQ : FermatLastTheoremWith ℚ 4 :=
    ((fermatLastTheoremWith_nat_int_rat_tfae 4).out 0 2).1 fermatLastTheoremFour
  have e1 : (-1 : ℚ) ^ (4 * k) = 1 := by
    rw [pow_mul]
    norm_num
  have e0 : (0 : ℚ) ^ (4 * k) = 0 := zero_pow (by omega)
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, ?_⟩
      rw [hx, e0, zero_add] at h
      exact OMA.pm402282 y (4 * k) (by omega) h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, ?_⟩
        rw [hy, e0, add_zero] at h
        exact OMA.pm402282 x (4 * k) (by omega) h
      · exfalso
        have h' : (x ^ k) ^ 4 + (y ^ k) ^ 4 = 1 ^ 4 := by
          rw [← pow_mul', ← pow_mul', one_pow]
          exact h
        exact hQ (x ^ k) (y ^ k) 1 (pow_ne_zero _ hx) (pow_ne_zero _ hy) one_ne_zero h'
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · rw [e0, one_pow, zero_add]
    · rw [e0, e1, zero_add]
    · rw [e0, one_pow, add_zero]
    · rw [e0, e1, add_zero]
