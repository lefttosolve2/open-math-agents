import OMAStatements.S_mo_319896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hsd n
  constructor
  · intro i h x
    funext j
    simp only [OMA.S_mo_319896.s]
    have f1 : i ≠ i + 1 + 1 := by omega
    have f2 : i + 1 + 1 ≠ i := by omega
    have f3 : i + 1 ≠ i := by omega
    have f4 : i ≠ i + 1 := by omega
    have f5 : i + 1 + 1 ≠ i + 1 := by omega
    have f6 : i + 1 ≠ i + 1 + 1 := by omega
    by_cases h0 : j.val = i
    · simp only [h0, f1, f2, f3, f4, f5, f6, if_true, if_false]
      exact (hsd _ _ _).symm
    · by_cases h1 : j.val = i + 1
      · simp [h0, h1, f1, f2, f3, f4, f5, f6]
      · by_cases h2 : j.val = i + 1 + 1
        · simp [h0, h1, h2, f1, f2, f3, f4, f5, f6]
        · simp [h0, h1, h2, f1, f2, f3, f4, f5, f6]
  · intro i k hi hk x hik
    funext j
    simp only [OMA.S_mo_319896.s]
    have a1 : k ≠ i := by omega
    have a2 : k ≠ i + 1 := by omega
    have a3 : k + 1 ≠ i := by omega
    have a4 : k + 1 ≠ i + 1 := by omega
    have a5 : i ≠ k := by omega
    have a6 : i + 1 ≠ k := by omega
    have a7 : i ≠ k + 1 := by omega
    have a8 : i + 1 ≠ k + 1 := by omega
    by_cases h0 : j.val = i
    · simp [h0, a1, a2, a3, a4, a5, a6, a7, a8]
    · by_cases h1 : j.val = i + 1
      · simp [h0, h1, a1, a2, a3, a4, a5, a6, a7, a8]
      · by_cases h2 : j.val = k
        · simp [h0, h1, h2, a1, a2, a3, a4, a5, a6, a7, a8]
        · by_cases h3 : j.val = k + 1
          · simp [h0, h1, h2, h3, a1, a2, a3, a4, a5, a6, a7, a8]
          · simp [h0, h1, h2, h3]
