import OMAStatements.S_arxiv_1807_09640
import Mathlib

open OMA.S_arxiv_1807_09640 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  refine ⟨?_, ?_⟩
  · intro t
    simp only [inverseBaseChange, baseChange]
    ext <;> simp <;> ring
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * (t.2 - t.1 ^ 2 / 8)) two_pos
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((t.1 + w) / 2) two_pos
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((t.1 - w) / 2) two_pos
      refine ⟨(x, y), ?_⟩
      simp only [restrictedQuotient, baseChange]
      have h1 : x ^ 2 + y ^ 2 = t.1 := by rw [hx, hy]; ring
      have h2 : -(x ^ 2 - y ^ 2) ^ 2 / 4 = t.2 - t.1 ^ 2 / 8 := by
        rw [hx, hy]; linear_combination (-1/4 : ℂ) * hw
      have h3 : -(x ^ 2 + y ^ 2) * x ^ 2 * y ^ 2 / 6 + 7 * (x ^ 2 + y ^ 2) ^ 3 / 216
          = 5 * t.1 ^ 3 / 432 - t.1 * t.2 / 6 := by
        rw [hx, hy]; linear_combination (t.1 / 24 : ℂ) * hw
      rw [h1] at h3 ⊢
      rw [h2, h3]
    · rintro ⟨z, rfl⟩
      refine ⟨(z.1 ^ 2 + z.2 ^ 2, -(z.1 ^ 2 - z.2 ^ 2) ^ 2 / 4 + (z.1 ^ 2 + z.2 ^ 2) ^ 2 / 8), ?_⟩
      simp only [restrictedQuotient, baseChange]
      ext <;> simp <;> ring
