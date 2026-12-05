import OMAStatements.S_mo_267209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  have key : ∀ (n m : ℕ), 0 < m → m ≤ n → (1 : ℚ) / (n : ℚ) ≤ 1 / (m : ℚ) := by
    intro n m hm hmn
    apply one_div_le_one_div_of_le
    · exact_mod_cast hm
    · exact_mod_cast hmn
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · interval_cases p
    · -- p = 2
      rcases Nat.lt_or_ge q 5 with hq5 | hq5
      · interval_cases q
        · -- q = 2 is impossible
          have hr0 : (0 : ℚ) < (r : ℚ) := by
            have : 0 < r := by omega
            exact_mod_cast this
          have hpos : (0 : ℚ) < 1 / (r : ℚ) := one_div_pos.mpr hr0
          push_cast at h ⊢
          linarith
        · -- q = 3
          rcases Nat.lt_or_ge r 7 with hr7 | hr7
          · interval_cases r <;> norm_num at h
          · have h1 := key r 7 (by norm_num) hr7
            push_cast at h1 h ⊢
            linarith
        · -- q = 4
          rcases Nat.lt_or_ge r 5 with hr5 | hr5
          · interval_cases r <;> norm_num at h
          · have h1 := key r 5 (by norm_num) hr5
            push_cast at h1 h ⊢
            linarith
      · have h1 := key q 5 (by norm_num) hq5
        have h2 := key r 5 (by norm_num) (le_trans hq5 hqr)
        push_cast at h1 h2 h ⊢
        linarith
    · -- p = 3
      rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · interval_cases q
        rcases Nat.lt_or_ge r 4 with hr4 | hr4
        · interval_cases r <;> norm_num at h
        · have h1 := key r 4 (by norm_num) hr4
          push_cast at h1 h ⊢
          linarith
      · have h1 := key q 4 (by norm_num) hq4
        have h2 := key r 4 (by norm_num) (le_trans hq4 hqr)
        push_cast at h1 h2 h ⊢
        linarith
  · have h1 := key p 4 (by norm_num) hp4
    have h2 := key q 4 (by norm_num) (le_trans hp4 hpq)
    have h3 := key r 4 (by norm_num) (le_trans (le_trans hp4 hpq) hqr)
    push_cast at h1 h2 h3 h ⊢
    linarith
