import OMAStatements.S_mo_267209

namespace OMA.P_mo_267209

private lemma inv_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) / b ≤ 1 / a :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma lt_of_inv_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (1 : ℚ) / b < 1 / a) : a + 1 ≤ b := by
  have h1 : (a : ℚ) < b := by
    rwa [one_div_lt_one_div (by exact_mod_cast hb) (by exact_mod_cast ha)] at h
  exact_mod_cast h1

end OMA.P_mo_267209

open OMA.P_mo_267209 in
theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr hlt
  have hr_pos : 0 < r := by omega
  rcases (by omega : p = 2 ∨ p = 3 ∨ 4 ≤ p) with rfl | rfl | hp4
  · rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q) with rfl | rfl | rfl | hq5
    · exfalso
      have hr0 : (0 : ℚ) < 1 / (r : ℚ) := by positivity
      norm_num at hlt
      linarith
    · have hr7 : 7 ≤ r := lt_of_inv_lt (by norm_num) hr_pos (by linarith)
      have := inv_le_of_le (by norm_num : 0 < 7) hr7
      norm_num at *
      linarith
    · have hr5 : 5 ≤ r := lt_of_inv_lt (by norm_num) hr_pos (by linarith)
      have := inv_le_of_le (by norm_num : 0 < 5) hr5
      norm_num at *
      linarith
    · have hr5 : 5 ≤ r := by omega
      have hq' := inv_le_of_le (by norm_num : 0 < 5) hq5
      have hr' := inv_le_of_le (by norm_num : 0 < 5) hr5
      norm_num at *
      linarith
  · rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | hq4
    · have hr4 : 4 ≤ r := lt_of_inv_lt (by norm_num) hr_pos (by linarith)
      have := inv_le_of_le (by norm_num : 0 < 4) hr4
      norm_num at *
      linarith
    · have hr4 : 4 ≤ r := by omega
      have hq' := inv_le_of_le (by norm_num : 0 < 4) hq4
      have hr' := inv_le_of_le (by norm_num : 0 < 4) hr4
      norm_num at *
      linarith
  · have hq4 : 4 ≤ q := by omega
    have hr4 : 4 ≤ r := by omega
    have hp' := inv_le_of_le (by norm_num : 0 < 4) hp4
    have hq' := inv_le_of_le (by norm_num : 0 < 4) hq4
    have hr' := inv_le_of_le (by norm_num : 0 < 4) hr4
    norm_num at *
    linarith
