import OMAStatements.S_mo_380524
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hnc h4
  have hdvd : orderOf (a * b) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf (a * b) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : orderOf (a * b) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne2 : (a * b) ^ 2 ≠ 1 := by
    intro h2
    have hab : a * b * (a * b) = 1 := by simpa [sq] using h2
    have h1 : a * (a * b * (a * b)) * b = a * 1 * b := by rw [hab]
    have h2' : a * (a * b * (a * b)) * b = b * a := by
      calc a * (a * b * (a * b)) * b = (a * a) * b * a * (b * b) := by group
        _ = 1 * b * a * 1 := by rw [← sq, ha, ← sq, hb]
        _ = b * a := by group
    have h3 : a * 1 * b = a * b := by group
    exact hnc (h3.symm.trans (h1.symm.trans h2'))
  have hne1 : a * b ≠ 1 := by
    intro h1; exact hne2 (by rw [h1]; simp)
  have ho_ne1 : orderOf (a * b) ≠ 1 := by
    intro h1; exact hne1 (orderOf_eq_one_iff.mp h1)
  have ho_ne2 : orderOf (a * b) ≠ 2 := by
    intro h2; exact hne2 (by rw [← h2]; exact pow_orderOf_eq_one _)
  interval_cases h : orderOf (a * b) <;> simp_all
