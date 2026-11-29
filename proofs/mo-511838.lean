import OMAStatements.S_mo_511838
import Mathlib

namespace OMA.P511838

theorem k2 (c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ)
    (h : 13860 * c2 + 9240 * c3 + 6930 * c4 + 5544 * c5 + 4620 * c6 + 3960 * c7 + 3465 * c8
      + 3080 * c9 + 2772 * c10 + 2520 * c11 + 2310 * c12 < 27720) :
    13860 * c2 + 9240 * c3 + 6930 * c4 + 5544 * c5 + 4620 * c6 + 3960 * c7 + 3465 * c8
      + 3080 * c9 + 2772 * c10 + 2520 * c11 + 2310 * c12 ≤ 27713 := by
  by_contra hlt
  obtain ⟨B, hB⟩ : ∃ B, B = 180 * c2 + 120 * c3 + 90 * c4 + 72 * c5 + 60 * c6 + 45 * c8
      + 40 * c9 + 36 * c10 + 30 * c12 := ⟨_, rfl⟩
  have hN : 13860 * c2 + 9240 * c3 + 6930 * c4 + 5544 * c5 + 4620 * c6 + 3960 * c7 + 3465 * c8
      + 3080 * c9 + 2772 * c10 + 2520 * c11 + 2310 * c12 = 77 * B + 3960 * c7 + 2520 * c11 := by
    subst hB
    ring
  have b14 : B ≠ 14 := by omega
  have b28 : B ≠ 28 := by omega
  have b42 : B ≠ 42 := by omega
  rw [hN] at h hlt
  clear hB hN
  have : c11 ≤ 11 := by omega
  have : c7 ≤ 7 := by omega
  interval_cases c11 <;> interval_cases c7 <;> omega

end OMA.P511838

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  have e : ∀ c : ℕ → ℕ, OMA.S_mo_511838.sumOf c 12 =
      ((13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7
        + 3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 : ℕ) : ℚ) / 27720 := by
    intro c
    rw [OMA.S_mo_511838.sumOf, show Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by rfl]
    simp [Finset.sum_insert]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [OMA.S_mo_511838.best]
    norm_num
  · intro c hc
    rw [e] at hc ⊢
    rw [div_lt_one (by norm_num)] at hc
    have hc' : 13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7
        + 3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 < 27720 := by
      exact_mod_cast hc
    have k := OMA.P511838.k2 _ _ _ _ _ _ _ _ _ _ _ hc'
    rw [div_le_iff₀ (by norm_num)]
    have k' : ((13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7
        + 3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 : ℕ) : ℚ) ≤ 27713 := by
      exact_mod_cast k
    linarith
