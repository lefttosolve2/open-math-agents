import OMAStatements.S_mo_402282
import Mathlib

-- Proof of mo-402282: reduce x^n + y^n = 1 for positive multiples n of 4 to FLT for n = 4.
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  have hne : n ≠ 0 := hn.ne'
  have heven : Even n := by
    obtain ⟨k, rfl⟩ := h4
    exact ⟨2 * k, by ring⟩
  constructor
  · intro hxy
    have hflt : FermatLastTheoremWith ℚ n :=
      ((fermatLastTheoremWith_nat_int_rat_tfae n).out 0 2).mp (fermatLastTheoremFour.mono h4)
    by_cases hx : x = 0
    · left
      refine ⟨hx, ?_⟩
      rw [hx, zero_pow hne, zero_add] at hxy
      rcases (pow_eq_one_iff_of_ne_zero hne).mp hxy with rfl | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · right
      have hy : y = 0 := by
        by_contra hy
        exact hflt x y 1 hx hy one_ne_zero (by rw [one_pow]; exact hxy)
      refine ⟨hy, ?_⟩
      rw [hy, zero_pow hne, add_zero] at hxy
      rcases (pow_eq_one_iff_of_ne_zero hne).mp hxy with rfl | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · rw [zero_pow hne, one_pow, zero_add]
    · rw [zero_pow hne, heven.neg_one_pow, zero_add]
    · rw [zero_pow hne, one_pow, add_zero]
    · rw [zero_pow hne, heven.neg_one_pow, add_zero]
