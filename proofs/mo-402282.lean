import OMAStatements.S_mo_402282
import Mathlib
open OMA.S_mo_402282
namespace OMAAux_S_mo_402282

theorem main_aux :
    ∀ n : ℕ, 0 < n → 4 ∣ n → ∀ x y : ℚ,
      x ^ n + y ^ n = 1 ↔ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))  := by
  intro n hn h4 x y
  have ev : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h4)
  have one : ∀ z : ℚ, z ^ n = 1 ↔ z = 1 ∨ z = -1 := by
    intro z
    rw [← ev.pow_abs, pow_eq_one_iff_of_nonneg (abs_nonneg z) hn.ne', abs_eq zero_le_one]
  have z0 : (0:ℚ) ^ n = 0 := zero_pow hn.ne'
  constructor
  · intro h
    have flt : FermatLastTheoremWith ℚ n :=
      fermatLastTheoremFor_iff_rat.mp (FermatLastTheoremFor.mono h4 fermatLastTheoremFour)
    by_cases hx : x = 0
    · subst hx
      rw [z0, zero_add] at h
      exact Or.inl ⟨rfl, (one y).mp h⟩
    · by_cases hy : y = 0
      · subst hy
        rw [z0, add_zero] at h
        exact Or.inr ⟨rfl, (one x).mp h⟩
      · exact absurd (h.trans (one_pow n).symm) (flt x y 1 hx hy one_ne_zero)
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · rw [z0, zero_add, (one y).mpr hy]
    · rw [z0, add_zero, (one x).mpr hx]
end OMAAux_S_mo_402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by exact @OMAAux_S_mo_402282.main_aux
