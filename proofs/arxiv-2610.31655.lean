import OMAStatements.S_arxiv_2610_31655
import Mathlib

open OMA.S_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hXX
  have hq1 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
  have hq2 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have P : ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j =
        (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero =>
      intro _ i _
      have h0 : numerator q X E 0 = 0 := rfl
      rw [h0, mul_zero, zero_mul, smul_zero]
    | succ j ih =>
      intro hj i hi
      have hjm : j < m := hj
      have ih' := ih (le_of_lt hjm)
      have hN : numerator q X E (j + 1) =
          X j * E j - q⁻¹ • numerator q X E j := rfl
      rw [hN]
      rcases lt_trichotomy i j with h | h | h
      · have h1 : E i * X j = X j * E i := hEX i j hi hjm (ne_of_lt h)
        have h2 : E i * E j = q⁻¹ • (E j * E i) := hEE i j h hjm
        have h3 : E i * numerator q X E j = q⁻¹ • (numerator q X E j * E i) := by
          have h4 := ih' i hi
          rw [if_pos h] at h4
          exact h4
        rw [if_pos (show i < j + 1 by omega)]
        calc E i * (X j * E j - q⁻¹ • numerator q X E j)
            = (E i * X j) * E j - q⁻¹ • (E i * numerator q X E j) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = X j * (E i * E j) - q⁻¹ • (E i * numerator q X E j) := by
              rw [h1, mul_assoc]
          _ = X j * (q⁻¹ • (E j * E i)) - q⁻¹ • (q⁻¹ • (numerator q X E j * E i)) := by
              rw [h2, h3]
          _ = q⁻¹ • ((X j * E j - q⁻¹ • numerator q X E j) * E i) := by
              rw [sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
      · rw [if_pos (show i < j + 1 by omega)]
        rw [h]
        have hx := hXX j hjm
        have h3 : E j * numerator q X E j = q • (numerator q X E j * E j) := by
          have h4 := ih' j hjm
          rw [if_neg (lt_irrefl j)] at h4
          exact h4
        calc E j * (X j * E j - q⁻¹ • numerator q X E j)
            = (E j * X j) * E j - q⁻¹ • (E j * numerator q X E j) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = (q⁻¹ • (X j * E j) + (1 - q⁻¹ * q⁻¹) • numerator q X E j) * E j
                - q⁻¹ • (q • (numerator q X E j * E j)) := by
              rw [hx, h3]
          _ = q⁻¹ • ((X j * E j - q⁻¹ • numerator q X E j) * E j) := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, smul_mul_assoc,
                smul_smul, hq1, smul_sub, smul_smul, sub_smul, one_smul]
              abel
      · have h1 : E i * X j = X j * E i := hEX i j hi hjm (ne_of_gt h)
        have h2 : E i * E j = q • (E j * E i) := by
          rw [hEE j i h hi, smul_smul, hq2, one_smul]
        have h3 : E i * numerator q X E j = q • (numerator q X E j * E i) := by
          have h4 := ih' i hi
          rw [if_neg (show ¬ i < j by omega)] at h4
          exact h4
        rw [if_neg (show ¬ i < j + 1 by omega)]
        calc E i * (X j * E j - q⁻¹ • numerator q X E j)
            = (E i * X j) * E j - q⁻¹ • (E i * numerator q X E j) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
          _ = X j * (E i * E j) - q⁻¹ • (E i * numerator q X E j) := by
              rw [h1, mul_assoc]
          _ = X j * (q • (E j * E i)) - q⁻¹ • (q • (numerator q X E j * E i)) := by
              rw [h2, h3]
          _ = q • ((X j * E j - q⁻¹ • numerator q X E j) * E i) := by
              rw [sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc,
                smul_smul, smul_smul, hq1, hq2]
  intro i j hi hj
  have h := P (j + 1) (Nat.succ_le_of_lt hj) i hi
  by_cases hij : i ≤ j
  · rw [if_pos hij]
    rw [if_pos (show i < j + 1 by omega)] at h
    exact h
  · rw [if_neg hij]
    rw [if_neg (show ¬ i < j + 1 by omega)] at h
    exact h
