import OMAStatements.S_arxiv_2610_31655
import Mathlib

open OMA.S_arxiv_2610_31655

namespace P2610b

lemma gen {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (m : ℕ) (q : K) (X E : ℕ → A) (hq : q ≠ 0)
    (hEE : ∀ i j, i < j → j < m → E i * E j = q⁻¹ • (E j * E i))
    (hEX : ∀ i j, i < m → j < m → i ≠ j → E i * X j = X j * E i)
    (hEXj : ∀ j, j < m →
      E j * X j = q⁻¹ • (X j * E j) + (1 - q⁻¹ * q⁻¹) • numerator q X E j) :
    ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j = (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
  intro j
  induction j with
  | zero => intro _ i _; simp [OMA.S_arxiv_2610_31655.numerator]
  | succ j ih =>
    intro hj i hi
    have ihj := ih (by omega) i hi
    simp only [OMA.S_arxiv_2610_31655.numerator]
    rw [mul_sub, mul_smul_comm, ← mul_assoc]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [hEX i j hi (by omega) (by omega), mul_assoc, hEE i j hlt (by omega), ihj,
        if_pos hlt, if_pos (by omega : i < j + 1)]
      rw [mul_smul_comm, ← mul_assoc]
      simp only [sub_mul, smul_mul_assoc]
      module
    · subst heq
      rw [hEXj i hi, ihj, if_neg (lt_irrefl i), if_pos (by omega : i < i + 1)]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, smul_mul_assoc, smul_sub, smul_smul,
        smul_smul, mul_assoc]
      have hqq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
      rw [hqq, one_smul]
      module
    · have hEE' : E i * E j = q • (E j * E i) := by
        rw [hEE j i hgt hi, smul_smul, mul_inv_cancel₀ hq, one_smul]
      rw [hEX i j hi (by omega) (by omega), mul_assoc, hEE', ihj,
        if_neg (by omega : ¬ i < j), if_neg (by omega : ¬ i < j + 1)]
      rw [mul_smul_comm, ← mul_assoc]
      simp only [sub_mul, smul_mul_assoc, smul_sub, smul_smul, mul_inv_cancel₀ hq,
        inv_mul_cancel₀ hq, one_smul]

end P2610b

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hEXj i j hi hj
  have := P2610b.gen m q X E hq hEE hEX hEXj (j + 1) (by omega) i hi
  rw [this]
  congr 1
  by_cases h : i ≤ j
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

