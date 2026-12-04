import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have hQ : FermatLastTheoremWith ℚ 4 :=
    ((fermatLastTheoremWith_nat_int_rat_tfae 4).out 0 2).mp fermatLastTheoremFour
  have hev : Even (4 * m) := ⟨2 * m, by ring⟩
  have hone : ∀ z : ℚ, z ^ (4 * m) = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    have h1 : |z| ^ (4 * m) = 1 := by rw [← abs_pow, hz, abs_one]
    have h2 : |z| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg z) (by omega)).mp h1
    exact (abs_eq zero_le_one).mp h2
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, hone y ?_⟩
      rw [hx, zero_pow (by omega), zero_add] at h
      exact h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, hone x ?_⟩
        rw [hy, zero_pow (by omega), add_zero] at h
        exact h
      · exfalso
        refine hQ (x ^ m) (y ^ m) 1 (pow_ne_zero m hx) (pow_ne_zero m hy) one_ne_zero ?_
        rw [← pow_mul, ← pow_mul, one_pow, mul_comm m 4]
        exact h
  · rintro (⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩)
    · rw [hx, hy, zero_pow (by omega), one_pow, zero_add]
    · rw [hx, hy, zero_pow (by omega), hev.neg_one_pow, zero_add]
    · rw [hy, hx, zero_pow (by omega), one_pow, add_zero]
    · rw [hy, hx, zero_pow (by omega), hev.neg_one_pow, add_zero]
