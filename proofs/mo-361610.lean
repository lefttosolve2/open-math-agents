import OMAStatements.S_mo_361610
import Mathlib

open OMA.S_mo_361610

private theorem changeEnergy {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J ℝ) (i j : I) (t : ℝ) :
    energy (shear M i j t) = energy M + 2*t*(∑ p, M i p*M j p) + t^2*(∑ p, (M j p)^2) := by
  classical
  have he (r : I) : (∑ p, (shear M i j t r p)^2) = (∑ p, (M r p)^2) +
      (if r = i then 2*t*(∑ p, M i p*M j p) + t^2*(∑ p, (M j p)^2) else 0) := by
    by_cases h : r = i
    · subst r
      simp only [shear, eq_self, if_true, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    · simp [shear,h]
  simp only [energy, he, Finset.sum_add_distrib]
  simp [add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_361610.main := by
  intro n hn d hd S
  constructor
  · intro h k i j hij t
    obtain ⟨a,ha⟩ := h k
    have hz := ha i j
    rw [if_neg hij] at hz
    rw [changeEnergy, hz, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  · intro h k
    refine ⟨fun i => ∑ p, flatten S k i p * flatten S k i p, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp
    rw [if_neg hij]
    let b := ∑ p, flatten S k i p * flatten S k j p
    let c := ∑ p, (flatten S k j p)^2
    have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have H := h k i j hij (-b / (c+1))
    rw [changeEnergy] at H
    change _ ≤ energy (flatten S k) + 2 * (-b / (c+1)) * b + (-b / (c+1))^2 * c at H
    have hp : 0 < c+1 := by linarith
    field_simp [ne_of_gt hp] at H
    change b = 0
    nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) hc]
