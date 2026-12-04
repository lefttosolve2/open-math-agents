import OMAStatements.S_arxiv_2010_06996
import Mathlib
open OMA.S_arxiv_2010_06996 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996.main := by
  intro n i C r q a hCi hr hC hCr hq
  funext j
  unfold rootMonomial
  congr 1
  have key : ∀ c : ℤ, (c = 2 ∨ c = 0 ∨ c = -1 ∨ ((c = -2 ∨ c = -3) ∧ r = 1)) →
      spectral q a (-(r * c)) / spectral q a (r * c) =
        cartanDrinfeld q a r c (-r) / cartanDrinfeld q a r c r := by
    intro c hc
    rcases hc with rfl | rfl | rfl | ⟨rfl | rfl, rfl⟩
    · unfold cartanDrinfeld
      simp only [if_true]
      rw [show -r - r = -(r * 2) by ring, show -r + r = r - r by ring,
        show r + r = r * 2 by ring]
      rw [div_eq_div_iff_mul_eq_mul]
      rw [mul_comm (spectral q a (-(r * 2))) (spectral q a (r - r) * spectral q a (r * 2)),
        mul_assoc, mul_comm (spectral q a (r * 2)) (spectral q a (-(r * 2))), ← mul_assoc]
      ac_rfl
    · unfold cartanDrinfeld
      simp
    · unfold cartanDrinfeld
      simp only [show (-1 : ℤ) ≠ 2 by norm_num, if_false, if_true]
      rw [show -(r * -1) = r by ring, show r * -1 = -r by ring, div_eq_div_iff_mul_eq_mul]
      simp
    · unfold cartanDrinfeld
      simp only [show (-2 : ℤ) ≠ 2 by norm_num, show (-2 : ℤ) ≠ -1 by norm_num,
        if_false, if_true]
      norm_num
      rw [div_eq_div_iff_mul_eq_mul]
      group
    · unfold cartanDrinfeld
      simp only [show (-3 : ℤ) ≠ 2 by norm_num, show (-3 : ℤ) ≠ -1 by norm_num,
        show (-3 : ℤ) ≠ -2 by norm_num, if_false, if_true]
      norm_num
      rw [div_eq_div_iff_mul_eq_mul]
      group
  apply key
  by_cases hj : j = i
  · left; rw [hj]; exact hCi
  · rcases hC j hj with h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact ⟨Or.inl h, hCr j (Or.inl h)⟩
    · right; right; right; exact ⟨Or.inr h, hCr j (Or.inr h)⟩
