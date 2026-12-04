import OMAStatements.S_mo_402282
import Mathlib.NumberTheory.FLT.Four

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn hd x y
  have hne := hn.ne'
  have heven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd)
  have hpow (a : ℚ) : a^n = 1 ↔ a = 1 ∨ a = -1 := by
    rw [pow_eq_one_iff_of_ne_zero hne]
    simp [heven]
  have hFLT := fermatLastTheoremFor_iff_rat.mp (fermatLastTheoremFour.mono hd)
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl ⟨hx, (hpow y).mp (by simpa [hx, zero_pow hne] using h)⟩
    · have hy : y = 0 := by
        by_contra hy
        exact hFLT x y 1 hx hy one_ne_zero (by simpa using h)
      exact Or.inr ⟨hy, (hpow x).mp (by simpa [hy, zero_pow hne] using h)⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [zero_pow hne, zero_add, (hpow y).mpr h]
    · rw [zero_pow hne, add_zero, (hpow x).mpr h]
