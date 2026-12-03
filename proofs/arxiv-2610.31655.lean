import OMAStatements.S_arxiv_2610_31655
import Mathlib


open OMA.S_arxiv_2610_31655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hEXj
  have L : ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j = (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero => intro _ i _; simp [numerator]
    | succ j ih =>
      intro hj i hi
      have hjm : j < m := by omega
      have IH := ih (by omega) i hi
      simp only [numerator]
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos (by omega)]
        rw [if_pos h] at IH
        have h1 : E i * X j = X j * E i := hEX i j hi hjm (by omega)
        have h2 : E i * E j = q⁻¹ • (E j * E i) := hEE i j h hjm
        calc E i * (X j * E j - q⁻¹ • numerator q X E j)
            = X j * (E i * E j) - q⁻¹ • (E i * numerator q X E j) := by
              rw [mul_sub, mul_smul_comm, ← mul_assoc, h1, mul_assoc]
          _ = q⁻¹ • ((X j * E j - q⁻¹ • numerator q X E j) * E i) := by
              rw [h2, IH, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
      · subst h
        rw [if_pos (by omega)]
        rw [if_neg (lt_irrefl i)] at IH
        have h3 := hEXj i hi
        calc E i * (X i * E i - q⁻¹ • numerator q X E i)
            = (E i * X i) * E i - q⁻¹ • (E i * numerator q X E i) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = q⁻¹ • ((X i * E i - q⁻¹ • numerator q X E i) * E i) := by
              rw [h3, IH, add_mul, sub_mul]
              simp only [smul_mul_assoc, smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul]
              module
      · rw [if_neg (by omega)]
        rw [if_neg (by omega)] at IH
        have h1 : E i * X j = X j * E i := hEX i j hi hjm (by omega)
        have h2 : E j * E i = q⁻¹ • (E i * E j) := hEE j i h hi
        have h2' : E i * E j = q • (E j * E i) := by
          rw [h2, smul_smul, mul_inv_cancel₀ hq, one_smul]
        calc E i * (X j * E j - q⁻¹ • numerator q X E j)
            = X j * (E i * E j) - q⁻¹ • (E i * numerator q X E j) := by
              rw [mul_sub, mul_smul_comm, ← mul_assoc, h1, mul_assoc]
          _ = q • ((X j * E j - q⁻¹ • numerator q X E j) * E i) := by
              rw [h2', IH, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc,
                smul_smul, smul_smul, mul_comm q⁻¹ q]
  intro i j hi hj
  have := L (j + 1) (by omega) i hi
  rw [this]
  congr 1
  by_cases h : i ≤ j
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]
