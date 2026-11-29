import OMAStatements.S_mo_370509
import Mathlib

namespace OMA.P_mo_370509

open Real

/-- The counterexample sequence `a_n = (π/2) j_n` with `j = 1, 2, 3, 4, 7, 8, 9, 10, ...`. -/
noncomputable def a (n : ℕ) : ℝ := π / 2 * (if n ≤ 4 then (n : ℝ) else (n : ℝ) + 2)

lemma cs_even (m : ℕ) : cos (π / 2 * (2 * m)) = (-1) ^ m ∧ sin (π / 2 * (2 * m)) = 0 := by
  rw [show π / 2 * (2 * (m : ℝ)) = m * π by ring]
  exact ⟨cos_nat_mul_pi m, sin_nat_mul_pi m⟩

lemma cs_odd (m : ℕ) : cos (π / 2 * (2 * m + 1)) = 0 ∧ sin (π / 2 * (2 * m + 1)) = (-1) ^ m := by
  rw [show π / 2 * (2 * (m : ℝ) + 1) = m * π + π / 2 by ring, cos_add_pi_div_two,
    sin_add_pi_div_two, sin_nat_mul_pi, cos_nat_mul_pi]
  simp

lemma mono : ∀ m n : ℕ, 1 ≤ m → m < n → a m < a n := by
  intro m n _ hmn
  unfold a
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : (m : ℝ) < n := by exact_mod_cast hmn
  split_ifs <;> linarith

lemma pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  intro n hn
  unfold a
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply mul_pos (by positivity)
  split_ifs <;> linarith

lemma Icc8 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide

end OMA.P_mo_370509

open Real OMA.P_mo_370509 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370509.main) := by
  intro h
  have e1 := cs_odd 0
  have e2 := cs_even 1
  have e3 := cs_odd 1
  have e4 := cs_even 2
  have e7 := cs_odd 3
  have e8 := cs_even 4
  have e9 := cs_odd 4
  have e10 := cs_even 5
  norm_num at e1 e2 e3 e4 e7 e8 e9 e10
  apply h 8 0 a (by norm_num) mono pos
  · simp [OMA.S_mo_370509.C1, Icc8, Finset.sum_insert, a]
    norm_num [e1, e2, e3, e4, e7, e8, e9, e10]
  · simp [OMA.S_mo_370509.S1, Icc8, Finset.sum_insert, a]
    norm_num [e1, e2, e3, e4, e7, e8, e9, e10]
  · constructor
    · simp [OMA.S_mo_370509.C2, Icc8, Finset.sum_insert, a]
      norm_num [e1, e2, e3, e4, e7, e8, e9, e10]
      ring
    · simp [OMA.S_mo_370509.S2, Icc8, Finset.sum_insert, a]
      norm_num [e1, e2, e3, e4, e7, e8, e9, e10]
      ring
