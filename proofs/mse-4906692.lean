import OMAStatements.S_mse_4906692
import Mathlib

/-!
# Power comparisons for the Flint Hills terms

From `C n^s ≤ |sin n|` one gets `sin² n ≥ C² n^(2s)`, hence
`0 ≤ term n ≤ C^(-2) n^(-(3 + 2s))` for all `n` (`term 0 = 0`). The right-hand side tends to `0`
when `3 + 2s > 0` and is summable when `3 + 2s > 1`.
-/

open Filter OMA.S_mse_4906692 in
theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have h0 : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    unfold term
    positivity
  have hb : ∀ n : ℕ, term n ≤ (1 / C ^ 2) * (n : ℝ) ^ (-(3 + 2 * s)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have ht : term 0 = 0 := by
        unfold term
        simp
      rw [ht]
      positivity
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have hA : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hnr s
      have hle := h n hn
      have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hle 2
        rwa [sq_abs] at h1
      have e3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
        exact_mod_cast Real.rpow_natCast (n : ℝ) 3
      have e : (n : ℝ) ^ (3 + 2 * s) = (n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2 := by
        rw [Real.rpow_add hnr, show 2 * s = s * 2 by ring, Real.rpow_mul hnr.le, Real.rpow_two,
          e3]
      rw [Real.rpow_neg hnr.le, e]
      unfold term
      have hden : 0 < (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by positivity
      have hle2 : (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 ≤ (n : ℝ) ^ 3 * (Real.sin n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      calc 1 / ((n : ℝ) ^ 3 * (Real.sin n) ^ 2)
          ≤ 1 / ((n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2) := one_div_le_one_div_of_le hden hle2
        _ = (1 / C ^ 2) * ((n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2)⁻¹ := by
            field_simp
  constructor
  · intro hs
    have hp : 0 < 3 + 2 * s := by linarith
    have ht : Tendsto (fun n : ℕ => (1 / C ^ 2) * (n : ℝ) ^ (-(3 + 2 * s))) atTop (nhds 0) := by
      have h1 := ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul
        (1 / C ^ 2)
      simpa using h1
    exact squeeze_zero h0 hb ht
  · intro hs
    have hsum : Summable (fun n : ℕ => (1 / C ^ 2) * (n : ℝ) ^ (-(3 + 2 * s))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    exact Summable.of_nonneg_of_le h0 hb hsum
