import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  have key : ∀ X Y : ℚ, X ^ 4 + Y ^ 4 = 1 → X = 0 ∨ Y = 0 := by
    intro X Y h
    by_contra hne
    push_neg at hne
    set a : ℤ := X.num * Y.den with ha
    set b : ℤ := Y.num * X.den with hb
    set c : ℤ := (X.den : ℤ) * Y.den with hc
    have ha0 : a ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hne.1) (by exact_mod_cast Y.den_pos.ne')
    have hb0 : b ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hne.2) (by exact_mod_cast X.den_pos.ne')
    have ea : (a : ℚ) = X * c := by
      simp only [ha, hc]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    have eb : (b : ℚ) = Y * c := by
      simp only [hb, hc]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    have e : ((a ^ 4 + b ^ 4 : ℤ) : ℚ) = (((c ^ 2) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ea, eb]
      linear_combination (c : ℚ) ^ 4 * h
    exact not_fermat_42 ha0 hb0 (by exact_mod_cast e)
  intro n hn h4 x y
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have hev : Even (4 * m) := ⟨2 * m, by ring⟩
  have unit : ∀ z : ℚ, z ^ (4 * m) = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    have : |z| ^ (4 * m) = 1 := by rw [pow_abs, hz, abs_one]
    have := (pow_eq_one_iff_of_nonneg (abs_nonneg z) (by omega)).mp this
    exact (abs_eq zero_le_one).mp this
  constructor
  · intro h
    have h' : (x ^ m) ^ 4 + (y ^ m) ^ 4 = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 4]
      exact h
    rcases key _ _ h' with hx | hy
    · have hx0 : x = 0 := (pow_eq_zero_iff (by omega)).mp hx
      subst hx0
      rw [zero_pow (by omega), zero_add] at h
      exact Or.inl ⟨rfl, unit y h⟩
    · have hy0 : y = 0 := (pow_eq_zero_iff (by omega)).mp hy
      subst hy0
      rw [zero_pow (by omega), add_zero] at h
      exact Or.inr ⟨rfl, unit x h⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      simp [zero_pow (by omega : 4 * m ≠ 0), hev.neg_one_pow]
