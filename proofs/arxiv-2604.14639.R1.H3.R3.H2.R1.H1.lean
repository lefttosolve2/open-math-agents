import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R1

/-!
Adapted from the user-supplied T2/SmallCase.lean research package.
This file proves H1 of the finite-row reduction, exactly the m = 4 subcase.
The sequence x is imported from the official statement through the reduction.
No copy of the official definitions or target is declared here.
The classification is r = 1 exactly when a = 1 and l >= 3; otherwise r = 2.
-/

open OMA.S_arxiv_2604_14639

namespace T2.Auxiliary

private theorem power_swap (a : ℝ) (n l : ℕ) : (a ^ n) ^ l = (a ^ l) ^ n := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem values_four (l a : ℕ) :
    x 4 l a 1 = (1 + (4 : ℝ)^l * (a : ℝ)^l) / (1 + (a : ℝ)^l) ∧
    x 4 l a 2 = (1 + (4 : ℝ)^l * (a : ℝ)^l + (6 : ℝ)^l * ((a : ℝ)^l)^2) /
      (1 + (2 : ℝ)^l * (a : ℝ)^l + ((a : ℝ)^l)^2) ∧
    x 4 l a 3 = (1 + (4 : ℝ)^l * (a : ℝ)^l + (6 : ℝ)^l * ((a : ℝ)^l)^2 +
        (4 : ℝ)^l * ((a : ℝ)^l)^3) /
      (1 + (3 : ℝ)^l * (a : ℝ)^l + (3 : ℝ)^l * ((a : ℝ)^l)^2 + ((a : ℝ)^l)^3) := by
  norm_num [x, Finset.sum_range_succ, Nat.choose, mul_pow, power_swap]

private theorem three_below_two (l a : ℕ) (hl : 0 < l) (ha : 0 < a) :
    x 4 l a 3 < x 4 l a 2 := by
  obtain ⟨_, h2, h3⟩ := values_four l a
  rw [h2, h3]
  have hA : 0 < (a : ℝ)^l := by positivity
  have h32 : (2 : ℝ)^l < (3 : ℝ)^l := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h64 : (4 : ℝ)^l < (6 : ℝ)^l := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h2 : (2 : ℝ) ≤ (2 : ℝ)^l := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ l by omega)
  have h3 : (3 : ℝ) ≤ (3 : ℝ)^l := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 1 ≤ l by omega)
  have hc4 : 0 < (6 : ℝ)^l * ((3 : ℝ)^l - 1) - (4 : ℝ)^l * ((2 : ℝ)^l - 1) := by
    nlinarith [mul_pos (sub_pos.mpr h64) (show 0 < (2 : ℝ)^l - 1 by linarith),
      mul_pos (show 0 < (6 : ℝ)^l by positivity) (sub_pos.mpr h32)]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  have identity (A B C D E : ℝ) :
      (1 + D*A + E*A^2)*(1+C*A+C*A^2+A^3) -
      (1+D*A+E*A^2+D*A^3)*(1+B*A+A^2) =
        A*(C-B) + A^2*(C-1+D*(C-B)) +
        A^3*(1+D*(C-2)+E*(C-B)) +
        A^4*(E*(C-1)-D*(B-1)) + A^5*(E-D) := by ring
  rw [identity]
  have hc1 : 0 < (3 : ℝ)^l - (2 : ℝ)^l := sub_pos.mpr h32
  have hc0 : 0 < (3 : ℝ)^l - 1 := by linarith
  have hc2 : 0 < (3 : ℝ)^l - 1 + (4 : ℝ)^l * ((3 : ℝ)^l - (2 : ℝ)^l) := by positivity
  have hc3 : 0 < 1 + (4 : ℝ)^l * ((3 : ℝ)^l - 2) + (6 : ℝ)^l * ((3 : ℝ)^l - (2 : ℝ)^l) := by
    have : 0 < (3 : ℝ)^l - 2 := by linarith
    positivity
  have hc5 : 0 < (6 : ℝ)^l - (4 : ℝ)^l := sub_pos.mpr h64
  positivity

private theorem six_ge_twice_four (l : ℕ) (hl : 2 ≤ l) :
    2 * (4 : ℝ)^l ≤ (6 : ℝ)^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ, pow_succ]
    nlinarith [show 0 ≤ (4 : ℝ)^l by positivity]

private theorem one_below_two_large_weight (l a : ℕ) (hl : 0 < l) (ha : 2 ≤ a) :
    x 4 l a 1 < x 4 l a 2 := by
  obtain ⟨h1, h2, _⟩ := values_four l a
  rw [h1, h2]
  have hA : 0 < (a : ℝ)^l := by positivity
  by_cases hl1 : l = 1
  · subst l
    norm_num
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · have hl2 : 2 ≤ l := by omega
    have h64 := six_ge_twice_four l hl2
    have hA2 : (2 : ℝ)^l ≤ (a : ℝ)^l :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) l
    have h4 : 1 ≤ (4 : ℝ)^l := one_le_pow₀ (by norm_num)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    apply sub_pos.mp
    have identity (A B D E : ℝ) :
        (1+D*A+E*A^2)*(1+A) - (1+D*A)*(1+B*A+A^2) =
        (E-2*D)*(A^2+A^3) + D*A^2*(A-B) +
          (3*D-1)*A^2 - (B-1)*A := by ring
    rw [identity]
    have hn1 : 0 ≤ ((6 : ℝ)^l - 2*(4 : ℝ)^l) * (((a : ℝ)^l)^2 + ((a : ℝ)^l)^3) := by positivity
    have hn2 : 0 ≤ (4 : ℝ)^l * ((a : ℝ)^l)^2 * ((a : ℝ)^l - (2 : ℝ)^l) := by positivity
    have hn3 : 0 ≤ ((a : ℝ)^l - (2 : ℝ)^l) * (a : ℝ)^l := by positivity
    nlinarith [sq_nonneg ((a : ℝ)^l), mul_nonneg (show 0 ≤ (4 : ℝ)^l - 1 by linarith) (sq_nonneg ((a : ℝ)^l))]

private theorem four_gt_twice_three (l : ℕ) (hl : 3 ≤ l) :
    2 * (3 : ℝ)^l < (4 : ℝ)^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ, pow_succ]
    nlinarith [show 0 < (3 : ℝ)^l by positivity]

private theorem two_below_one_unit_weight (l : ℕ) (hl : 3 ≤ l) :
    x 4 l (1 : ℕ) 2 < x 4 l (1 : ℕ) 1 := by
  obtain ⟨h1, h2, _⟩ := values_four l 1
  rw [h1, h2]
  norm_num
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  have h42 : (4 : ℝ)^l = (2 : ℝ)^l * (2 : ℝ)^l := by rw [← mul_pow]; norm_num
  have h62 : (6 : ℝ)^l = (2 : ℝ)^l * (3 : ℝ)^l := by rw [← mul_pow]; norm_num
  have h := four_gt_twice_three l hl
  nlinarith [mul_pos (show 0 < (2 : ℝ)^l by positivity) (show 0 < (4 : ℝ)^l - 2*(3 : ℝ)^l by linarith)]

/-- All positive l and a satisfy the exact conclusion of H2 at m = 4. -/
theorem four_case (l a : ℕ) (hl : 0 < l) (ha : 0 < a) :
    ∃ r : ℕ, 0 < r ∧ r < 4 ∧
      (∀ s : ℕ, 0 < s → s < 4 → s ≠ r → x 4 l a s < x 4 l a r) ∧
      (a*4+a+2)/(2*a+1) ≤ r+1 ∧ r ≤ (a*4+a+2)/(2*a+1)+1 := by
  have hc : (a*4+a+2)/(2*a+1) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h32 := three_below_two l a hl ha
  by_cases special : a = 1 ∧ 3 ≤ l
  · obtain ⟨rfl, hlarge⟩ := special
    have h21 := two_below_one_unit_weight l hlarge
    refine ⟨1, by omega, by omega, ?_, by omega, by omega⟩
    intro s hs hs' hne
    have : s = 2 ∨ s = 3 := by omega
    rcases this with rfl | rfl
    · exact h21
    · exact h32.trans h21
  · have h12 : x 4 l a 1 < x 4 l a 2 := by
      by_cases ha1 : a = 1
      · subst a
        have : l = 1 ∨ l = 2 := by omega
        rcases this with rfl | rfl <;> norm_num [x, Finset.sum_range_succ, Nat.choose]
      · exact one_below_two_large_weight l a hl (by omega)
    refine ⟨2, by omega, by omega, ?_, by omega, by omega⟩
    intro s hs hs' hne
    have : s = 1 ∨ s = 3 := by omega
    rcases this with rfl | rfl
    · exact h12
    · exact h32

end T2.Auxiliary


theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1.H1 := by
  intro l a m hl ha hm hupper
  have hm4 : m = 4 := by omega
  subst m
  exact T2.Auxiliary.four_case l a hl ha
