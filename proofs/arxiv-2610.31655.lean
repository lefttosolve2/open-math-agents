import OMAStatements.S_arxiv_2610_31655
import Mathlib

open OMA.S_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hEXdiag
  have hE_gt : ∀ a b, b < a → a < m → E a * E b = q • (E b * E a) := by
    intro a b hba ham
    have h := hEE b a hba ham
    rw [h, smul_smul, mul_inv_cancel₀ hq, one_smul]
  intro i j hi hj
  induction j generalizing i with
  | zero =>
    simp only [numerator, smul_zero, sub_zero]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos le_rfl, ← mul_assoc, hEXdiag 0 hj]
      simp only [numerator, smul_zero, add_zero, smul_mul_assoc, mul_assoc]
    · have h0i : 0 < i := Nat.pos_of_ne_zero hi0
      rw [if_neg (by omega), ← mul_assoc, hEX i 0 hi hj hi0, mul_assoc, hE_gt i 0 h0i hi,
        mul_smul_comm, mul_assoc]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have hnum : numerator q X E (j + 1 + 1) =
        X (j + 1) * E (j + 1) - q⁻¹ • numerator q X E (j + 1) := rfl
    rw [hnum]
    rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc]
    rcases lt_trichotomy i (j + 1) with hilt | rfl | higt
    · have hij : i ≤ j := Nat.le_of_lt_succ hilt
      rw [if_pos (le_of_lt hilt)]
      have h1 : E i * (X (j + 1) * E (j + 1)) = q⁻¹ • (X (j + 1) * E (j + 1) * E i) := by
        rw [← mul_assoc, hEX i (j + 1) hi hj (ne_of_lt hilt), mul_assoc,
          hEE i (j + 1) hilt hj, mul_smul_comm, mul_assoc]
      have h2 := ih i hi hj'
      rw [if_pos hij] at h2
      rw [h1, h2, smul_sub, smul_comm q⁻¹ q⁻¹]
    · rw [if_pos le_rfl]
      have h1 : E (j + 1) * (X (j + 1) * E (j + 1)) =
          q⁻¹ • (X (j + 1) * E (j + 1) * E (j + 1)) +
          (1 - q⁻¹ * q⁻¹) • (numerator q X E (j + 1) * E (j + 1)) := by
        rw [← mul_assoc, hEXdiag (j + 1) hj, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
      have h2 := ih (j + 1) hi hj'
      rw [if_neg (by omega : ¬ j + 1 ≤ j)] at h2
      rw [h1, h2, smul_smul, inv_mul_cancel₀ hq, one_smul]
      rw [smul_sub, smul_smul, sub_smul, one_smul, add_sub_assoc, sub_sub_cancel_left,
        ← sub_eq_add_neg]
    · rw [if_neg (by omega : ¬ i ≤ j + 1)]
      have h1 : E i * (X (j + 1) * E (j + 1)) = q • (X (j + 1) * E (j + 1) * E i) := by
        rw [← mul_assoc, hEX i (j + 1) hi hj (ne_of_gt higt), mul_assoc,
          hE_gt i (j + 1) higt hi, mul_smul_comm, mul_assoc]
      have h2 := ih i hi hj'
      rw [if_neg (by omega : ¬ i ≤ j)] at h2
      rw [h1, h2, smul_sub, smul_comm q⁻¹ q]
