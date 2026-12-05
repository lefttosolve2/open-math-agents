import OMAStatements.S_arxiv_2610_31655
import Mathlib

/-!
Induction on j of the stronger claim: for j ≤ m and i < m,
E i * numerator j = (if i < j then q⁻¹ else q) • (numerator j * E i).
The step unfolds numerator (j+1) = X j * E j - q⁻¹ • numerator j and splits on i < j, i = j, i > j,
using the commutation relations; the goal is the case j + 1, since i ≤ j ↔ i < j + 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq h1 h2 h3
  have key : ∀ j, j ≤ m → ∀ i, i < m → E i * OMA.S_arxiv_2610_31655.numerator q X E j =
      (if i < j then q⁻¹ else q) • (OMA.S_arxiv_2610_31655.numerator q X E j * E i) := by
    intro j
    induction j with
    | zero => intro _ i _; simp [OMA.S_arxiv_2610_31655.numerator]
    | succ j ih =>
      intro hj i hi
      have hjm : j < m := by omega
      have IH := ih (by omega) i hi
      have hstep : OMA.S_arxiv_2610_31655.numerator q X E (j + 1) =
          X j * E j - q⁻¹ • OMA.S_arxiv_2610_31655.numerator q X E j := rfl
      rw [hstep]
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [if_pos hij] at IH
        rw [if_pos (by omega)]
        have e1 : E i * (X j * E j) = q⁻¹ • (X j * E j * E i) := by
          rw [← mul_assoc, h2 i j hi hjm (by omega), mul_assoc, h1 i j hij hjm, mul_smul_comm,
            ← mul_assoc]
        rw [mul_sub, mul_smul_comm, e1, IH, sub_mul, smul_mul_assoc]
        module
      · subst hij
        rw [if_neg (lt_irrefl _)] at IH
        rw [if_pos (by omega)]
        have e1 : E i * (X i * E i) = q⁻¹ • (X i * E i * E i) +
            (1 - q⁻¹ * q⁻¹) • (OMA.S_arxiv_2610_31655.numerator q X E i * E i) := by
          rw [← mul_assoc, h3 i hi, add_mul, smul_mul_assoc, smul_mul_assoc]
        rw [mul_sub, mul_smul_comm, e1, IH, sub_mul, smul_mul_assoc]
        match_scalars <;> field_simp
        ring
      · rw [if_neg (by omega)] at IH
        rw [if_neg (by omega)]
        have hEE : E i * E j = q • (E j * E i) := by
          rw [h1 j i hij hi, smul_smul, mul_inv_cancel₀ hq, one_smul]
        have e1 : E i * (X j * E j) = q • (X j * E j * E i) := by
          rw [← mul_assoc, h2 i j hi hjm (by omega), mul_assoc, hEE, mul_smul_comm, ← mul_assoc]
        rw [mul_sub, mul_smul_comm, e1, IH, sub_mul, smul_mul_assoc]
        module
  intro i j hi hj
  rw [key (j + 1) (by omega) i hi]
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
