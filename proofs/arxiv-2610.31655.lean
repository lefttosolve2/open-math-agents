import OMAStatements.S_arxiv_2610_31655

namespace OMA.P_arxiv_2610_31655

open OMA.S_arxiv_2610_31655

theorem solution : ∀ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (m : ℕ) (q : K) (X E : ℕ → A), q ≠ 0 →
    (∀ i j, i < j → j < m → E i * E j = q⁻¹ • (E j * E i)) →
    (∀ i j, i < m → j < m → i ≠ j → E i * X j = X j * E i) →
    (∀ j, j < m →
      E j * X j = q⁻¹ • (X j * E j) + (1 - q⁻¹ * q⁻¹) • numerator q X E j) →
    ∀ i j, i < m → j < m →
      E i * numerator q X E (j + 1) =
        (if i ≤ j then q⁻¹ else q) • (numerator q X E (j + 1) * E i) := by
  intro K A _ _ _ m q X E hq hEE hEX hEXdiag i j hi hj
  have hEE_gt : ∀ a b, b < a → a < m → E a * E b = q • (E b * E a) := by
    intro a b hba ham
    have h1 := hEE b a hba ham
    rw [h1, smul_smul, mul_inv_cancel₀ hq, one_smul]
  induction j with
  | zero =>
    simp only [numerator, smul_zero, sub_zero]
    by_cases h0 : i ≤ 0
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero h0
      subst hi0
      simp only [le_refl, ↓reduceIte]
      have hdiag := hEXdiag 0 hj
      simp only [numerator, smul_zero, add_zero] at hdiag
      rw [← mul_assoc, hdiag, smul_mul_assoc]
    · simp only [h0, ↓reduceIte]
      have hi0 : 0 < i := Nat.pos_of_ne_zero (by omega)
      rw [← mul_assoc, hEX i 0 hi hj (by omega), mul_assoc, hEE_gt i 0 hi0 hi,
        mul_smul_comm, mul_assoc]
  | succ j ih =>
    have hj_lt : j < m := by omega
    have hih := ih hj_lt
    change E i * (X (j + 1) * E (j + 1) - q⁻¹ • numerator q X E (j + 1)) = (if i ≤ j + 1 then q⁻¹ else q) • ((X (j + 1) * E (j + 1) - q⁻¹ • numerator q X E (j + 1)) * E i)
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hih]
    rcases lt_trichotomy i (j + 1) with hlt | heq | hgt
    · have hle1 : i ≤ j + 1 := by omega
      have hle2 : i ≤ j := by omega
      simp only [hle1, hle2, ↓reduceIte]
      rw [← mul_assoc, hEX i (j + 1) hi hj (by omega), mul_assoc,
        hEE i (j + 1) hlt hj, mul_smul_comm, mul_assoc, smul_sub, smul_comm]
    · subst heq
      have hle1 : j + 1 ≤ j + 1 := le_rfl
      have hnot : ¬ j + 1 ≤ j := by omega
      simp only [hle1, hnot, ↓reduceIte]
      rw [← mul_assoc, hEXdiag (j + 1) hj, add_mul, smul_mul_assoc, smul_mul_assoc,
        smul_smul, inv_mul_cancel₀ hq, one_smul, smul_sub, smul_smul]
      rw [sub_smul, one_smul]
      abel
    · have hnot1 : ¬ i ≤ j + 1 := by omega
      have hnot2 : ¬ i ≤ j := by omega
      simp only [hnot1, hnot2, ↓reduceIte]
      rw [← mul_assoc, hEX i (j + 1) hi hj (by omega), mul_assoc,
        hEE_gt i (j + 1) hgt hi, mul_smul_comm, mul_assoc, smul_sub, smul_comm]

end OMA.P_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := OMA.P_arxiv_2610_31655.solution
