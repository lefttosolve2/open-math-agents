import OMAStatements.S_mo_319896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  refine ⟨?_, ?_⟩
  · intro i h x
    funext j
    have a1 : i + 1 ≠ i := by omega
    have a2 : i + 2 ≠ i := by omega
    have a3 : i + 2 ≠ i + 1 := by omega
    have a4 : i ≠ i + 1 := by omega
    have a5 : i ≠ i + 2 := by omega
    have a6 : i + 1 ≠ i + 2 := by omega
    have a7 : i + 1 + 1 ≠ i := by omega
    have a8 : i + 1 + 1 ≠ i + 1 := by omega
    have a9 : i ≠ i + 1 + 1 := by omega
    have a10 : i + 1 ≠ i + 1 + 1 := by omega
    by_cases h1 : j.val = i
    · simp [OMA.S_mo_319896.s, h1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      exact (hd _ _ _).symm
    · by_cases h2 : j.val = i + 1
      · simp [OMA.S_mo_319896.s, h2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      · by_cases h3 : j.val = i + 1 + 1
        · simp [OMA.S_mo_319896.s, h3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
        · simp [OMA.S_mo_319896.s, h1, h2, h3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  · intro i j hi hj x hij
    funext k
    have b1 : i ≠ j := by omega
    have b2 : i ≠ j + 1 := by omega
    have b3 : i + 1 ≠ j := by omega
    have b4 : i + 1 ≠ j + 1 := by omega
    have b5 : j ≠ i := by omega
    have b6 : j + 1 ≠ i := by omega
    have b7 : j ≠ i + 1 := by omega
    have b8 : j + 1 ≠ i + 1 := by omega
    have b9 : j + 1 ≠ j := by omega
    have b10 : i + 1 ≠ i := by omega
    by_cases h1 : k.val = i
    · simp [OMA.S_mo_319896.s, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
    · by_cases h2 : k.val = i + 1
      · simp [OMA.S_mo_319896.s, h2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
      · by_cases h3 : k.val = j
        · simp [OMA.S_mo_319896.s, h3, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
        · by_cases h4 : k.val = j + 1
          · simp [OMA.S_mo_319896.s, h4, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
          · simp [OMA.S_mo_319896.s, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
