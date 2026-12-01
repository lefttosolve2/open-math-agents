import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem m1_recurrence_bound :
    ∀ (p C : ℝ) (u : ℕ → ℝ), 0 < p → 0 ≤ C →
    (∀ j : ℕ, 0 < j → u j ≤ u (j / 2) / (2 : ℝ) ^ (1 + p) +
      C / ((j : ℝ) + 1) ^ p) →
    ∀ j : ℕ, u j ≤ max (u 0) (2 * C) / ((j : ℝ) + 1) ^ p := by
  intro p C u hp hC hrec j
  let M := max (u 0) (2 * C)
  have h2C : 2 * C ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (mul_nonneg (by norm_num) hC).trans h2C
  change u j ≤ M / ((j : ℝ) + 1) ^ p
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      simpa only [Nat.cast_zero, zero_add, Real.one_rpow, div_one] using
        (le_max_left (u 0) (2 * C))
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj
      have hprev := ih (j / 2) (Nat.div_lt_self hjp (by decide))
      have hn : j + 1 ≤ 2 * (j / 2 + 1) := by omega
      have hb : (j : ℝ) + 1 ≤ 2 * (((j / 2 : ℕ) : ℝ) + 1) := by
        exact_mod_cast hn
      have hr : ((j : ℝ) + 1) ^ p ≤
          (2 : ℝ) ^ p * (((j / 2 : ℕ) : ℝ) + 1) ^ p := by
        have hh := Real.rpow_le_rpow (by positivity) hb hp.le
        rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : 0 ≤ ((j / 2 : ℕ) : ℝ) + 1)] at hh
      have hT : 0 < ((j : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) _
      have hE : 0 < (2 : ℝ) ^ (1 + p) := Real.rpow_pos_of_pos (by norm_num) _
      have hden : 2 * ((j : ℝ) + 1) ^ p ≤
          (((j / 2 : ℕ) : ℝ) + 1) ^ p * (2 : ℝ) ^ (1 + p) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        nlinarith only [hr]
      have hfirst : (M / (((j / 2 : ℕ) : ℝ) + 1) ^ p) /
          (2 : ℝ) ^ (1 + p) ≤ M / (2 * ((j : ℝ) + 1) ^ p) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hM (mul_pos (by norm_num) hT) hden
      have hsecond : C / ((j : ℝ) + 1) ^ p ≤
          M / (2 * ((j : ℝ) + 1) ^ p) := by
        apply (div_le_div_iff₀ hT (mul_pos (by norm_num) hT)).2
        have hh := mul_le_mul_of_nonneg_right h2C hT.le
        nlinarith only [hh]
      calc
        u j ≤ u (j / 2) / (2 : ℝ) ^ (1 + p) +
            C / ((j : ℝ) + 1) ^ p := hrec j hjp
        _ ≤ (M / (((j / 2 : ℕ) : ℝ) + 1) ^ p) / (2 : ℝ) ^ (1 + p) +
            C / ((j : ℝ) + 1) ^ p :=
          add_le_add (div_le_div_of_nonneg_right hprev hE.le) le_rfl
        _ ≤ M / (2 * ((j : ℝ) + 1) ^ p) +
            M / (2 * ((j : ℝ) + 1) ^ p) := add_le_add hfirst hsecond
        _ = M / ((j : ℝ) + 1) ^ p := by
          field_simp [ne_of_gt hT]
          <;> ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R2.H2 := by
  exact m1_recurrence_bound
