import OMAStatements.S_mo_267209
open OMA.S_mo_267209
namespace OMAAux_S_mo_267209

theorem main_aux :
    (∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r →
      (1 : ℚ) / p + 1 / q + 1 / r < 1 →
      (1 : ℚ) / 42 ≤ 1 - ((1 : ℚ) / p + 1 / q + 1 / r)) ∧
    1 - ((1 : ℚ) / 2 + 1 / 3 + 1 / 7) = 1 / 42  := by
  have recip : ∀ (a b : ℕ), 0 < a → a ≤ b → (1 : ℚ) / b ≤ 1 / a := by
    intro a b ha h
    exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | h4
  · rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with rfl | rfl | rfl | h5
    · have : (0 : ℚ) < 1 / r := by
        have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
        positivity
      norm_num at h this ⊢
      linarith
    · rcases (show r ≤ 6 ∨ 7 ≤ r by omega) with h6 | h7
      · have := recip r 6 (by omega) h6
        norm_num at this h ⊢
        linarith
      · have := recip 7 r (by norm_num) h7
        norm_num at this h ⊢
        linarith
    · rcases (show r = 4 ∨ 5 ≤ r by omega) with rfl | h5
      · norm_num at h
      · have := recip 5 r (by norm_num) h5
        norm_num at this h ⊢
        linarith
    · have a := recip 5 q (by norm_num) h5
      have b := recip 5 r (by norm_num) (by omega)
      norm_num at a b h ⊢
      linarith
  · rcases (show q = 3 ∨ 4 ≤ q by omega) with rfl | h4
    · rcases (show r = 3 ∨ 4 ≤ r by omega) with rfl | h4
      · norm_num at h
      · have := recip 4 r (by norm_num) h4
        norm_num at this h ⊢
        linarith
    · have a := recip 4 q (by norm_num) h4
      have b := recip 4 r (by norm_num) (by omega)
      norm_num at a b h ⊢
      linarith
  · have a := recip 4 p (by norm_num) h4
    have b := recip 4 q (by norm_num) (by omega)
    have c := recip 4 r (by norm_num) (by omega)
    norm_num at a b c h ⊢
    linarith
end OMAAux_S_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by exact @OMAAux_S_mo_267209.main_aux
