import OMAStatements.S_mo_267209

namespace OMA.P_mo_267209

open OMA.S_mo_267209

theorem solution :
    (∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r →
      (1 : ℚ) / p + 1 / q + 1 / r < 1 →
      (1 : ℚ) / 42 ≤ 1 - ((1 : ℚ) / p + 1 / q + 1 / r)) ∧
    1 - ((1 : ℚ) / 2 + 1 / 3 + 1 / 7) = 1 / 42 := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr hlt
  have h1 : ∀ a b : ℕ, 0 < a → a ≤ b → (1 : ℚ) / b ≤ 1 / a := fun a b ha hab => by
    exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  by_cases hp4 : 4 ≤ p
  · have hq4 : 4 ≤ q := le_trans hp4 hpq
    have hr4 : 4 ≤ r := le_trans hq4 hqr
    have := h1 4 p (by omega) hp4
    have := h1 4 q (by omega) hq4
    have := h1 4 r (by omega) hr4
    linarith
  · have hp_cases : p = 2 ∨ p = 3 := by omega
    rcases hp_cases with rfl | rfl
    · by_cases hq6 : 6 ≤ q
      · have hr6 : 6 ≤ r := le_trans hq6 hqr
        have := h1 6 q (by omega) hq6
        have := h1 6 r (by omega) hr6
        linarith
      · have hq_cases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
        rcases hq_cases with rfl | rfl | rfl | rfl
        · have hrpos : (0 : ℚ) < 1 / r := by
            have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
            positivity
          linarith
        · by_cases hr7 : 7 ≤ r
          · have := h1 7 r (by omega) hr7
            linarith
          · have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
            rcases hr_cases with rfl | rfl | rfl | rfl <;> norm_num at hlt
        · by_cases hr5 : 5 ≤ r
          · have := h1 5 r (by omega) hr5
            linarith
          · have : r = 4 := by omega
            subst this; norm_num at hlt
        · have hr5 : 5 ≤ r := hqr
          have := h1 5 r (by omega) hr5
          linarith
    · by_cases hq4 : 4 ≤ q
      · have hr4 : 4 ≤ r := le_trans hq4 hqr
        have := h1 4 q (by omega) hq4
        have := h1 4 r (by omega) hr4
        linarith
      · have : q = 3 := by omega
        subst this
        by_cases hr4 : 4 ≤ r
        · have := h1 4 r (by omega) hr4
          linarith
        · have : r = 3 := by omega
          subst this; norm_num at hlt

end OMA.P_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := OMA.P_mo_267209.solution
