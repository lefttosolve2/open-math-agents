import OMAStatements.S_mo_53542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  intro n A hA I J
  have hI : (I.card : ℝ) ≤ (n : ℝ) := by
    have h := Finset.card_le_univ I
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hJ : (J.card : ℝ) ≤ (n : ℝ) := by
    have h := Finset.card_le_univ J
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have h1 : ∀ i, |∑ j ∈ J, (A i j - 1/2)| ≤ (J.card : ℝ) * (1/2) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ j ∈ J, |A i j - 1/2| ≤ ∑ _j ∈ J, (1/2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_le]
      constructor <;> linarith [(hA i j).1, (hA i j).2]
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h2 : |∑ i ∈ I, ∑ j ∈ J, (A i j - 1/2)|
      ≤ (I.card : ℝ) * ((J.card : ℝ) * (1/2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := I) (fun i _ => h1 i)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h3 : (I.card : ℝ) * (J.card : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
    mul_le_mul hI hJ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nlinarith [h2, h3]
