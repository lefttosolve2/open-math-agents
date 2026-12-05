import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2
import Mathlib

/-!
The m = 4 argument is adapted from the supplied T2/SmallCase.lean.
The m = 2, 3 argument is adapted from the Apache-2.0 upstream proof
proofs/arxiv-2604.14639.R1.H3.R3.H1.lean, open-math-agents commit
901359d0629da0cc76be55355b88e009e19e8e26.
All arguments use the official imported definition of x.
-/

/-!
This file proves only the m = 4 subcase, not the quantified official H2.
The sequence x uses the verbatim definition from the pinned official statement.
The classification is r = 1 exactly when a = 1 and l >= 3; otherwise r = 2.
-/

open OMA.S_arxiv_2604_14639

namespace OMA.GPWindowSmallR2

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


theorem small_rows : ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m ≤ 3 →
    ∀ s ≤ m, s ≠ 1 → x m l a s < x m l a 1 := by
  intro l a m hl ha hm hm' s hs hne
  have ha' : 0 < (a:ℝ)^l := by positivity
  have h₂ : (2:ℝ) ≤ 2^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ l by omega))
  have h₃ : (3:ℝ) ≤ 3^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ l by omega))
  have hgt : 1 < x m l a 1 := by
    have hh : (a:ℝ)^l < ((m:ℝ)*a)^l := by
      apply pow_lt_pow_left₀ _ (by positivity) (by omega); nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm,show (0:ℝ) < a by exact_mod_cast ha]
    simp [x,Finset.sum_range_succ]; apply (one_lt_div (by positivity)).2; linarith
  by_cases hh : s=0
  · simpa [hh,x] using hgt
  by_cases hsm : s=m
  · have he : x m l a m = 1 := by
      unfold x; apply div_self; apply ne_of_gt
      apply Finset.sum_pos'; · intros; positivity
      · exact ⟨0,by simp,by simp⟩
    simpa [hsm,he] using hgt
  have hm3 : m=3 := by omega
  have hs2 : s=2 := by omega
  subst m; subst s
  have hc : 1 + (3:ℝ)^l*((2:ℝ)^l-2) > 0 := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3^l) (sub_nonneg.mpr h₂)]
  have eqpow : ((a:ℝ)^2)^l = ((a:ℝ)^l)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  norm_num [x,Finset.sum_range_succ,mul_pow,eqpow,Nat.choose] 
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_pos (show 0 < (2:ℝ)^l-1 by linarith) ha', mul_pos hc (sq_pos_of_pos ha')]


end OMA.GPWindowSmallR2


theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2.H1 := by
  intro l a m hl ha hm hm4
  by_cases hm3 : m ≤ 3
  · have hc2 : (a * m + a + 2) / (2 * a + 1) ≤ 2 := by
      have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * a + 1)).2
        (show a * m + a + 2 < 3 * (2 * a + 1) by
          nlinarith [Nat.mul_le_mul_left a hm3])
      exact Nat.le_of_lt_succ h
    have hcm : (a * m + a + 2) / (2 * a + 1) + 1 ≤ m := by
      have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * a + 1)).2
        (show a * m + a + 2 < m * (2 * a + 1) by
          nlinarith [Nat.mul_le_mul_left a hm])
      omega
    refine ⟨1, hc2, Nat.le_add_left 1 _, ?_⟩
    intro s hslo hshi hsr
    exact OMA.GPWindowSmallR2.small_rows l a m hl ha hm hm3 s (by omega) hsr
  · have hm_eq : m = 4 := by omega
    subst m
    obtain ⟨r, hr, hr4, hmax, hlo, hhi⟩ := OMA.GPWindowSmallR2.four_case l a hl ha
    refine ⟨r, hlo, hhi, ?_⟩
    intro s hslo hshi hsr
    have hc : (a * 4 + a + 2) / (2 * a + 1) = 2 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    exact hmax s (by omega) (by omega) hsr
