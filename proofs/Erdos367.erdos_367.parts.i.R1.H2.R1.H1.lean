import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

-- Step Erdos367.erdos_367.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos367.erdos_367.parts.i.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Generic: if P(n)^r <= n^(2r+1) eventually for each r >= 1, then e n := max 0 (log P(n)/log n - 2) is o(1) and P(n) <= n^(2 + e n).

namespace OMA.P_Erdos367_erdos_367_parts_i_R1_H2_R1_H1

open Asymptotics Filter

/-- Key real-analytic step: from `f n ^ r ≤ n ^ (2r+1)` eventually for every `r ≥ 1`,
get `f n ≤ n ^ (2 + o(1))`. -/
theorem generic (f : ℕ → ℕ)
    (hf : ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ^ r ≤ n ^ (2 * r + 1)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, ((f n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  set e : ℕ → ℝ := fun n => max 0 (Real.log (f n) / Real.log n - 2) with he
  refine ⟨e, ?_, ?_⟩
  · show e =o[atTop] (fun _ => (1 : ℝ))
    rw [isLittleO_one_iff]
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _),
      fun ε hε => ?_⟩
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hf (r + 1) (by omega)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hNn : N ≤ n := le_of_max_le_left hn
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have key : Real.log (f n) / Real.log n - 2 ≤ 1 / ((r : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
      · have : (0:ℝ) ≤ 1 / ((r:ℝ) + 1) := by positivity
        rw [h0]; simp only [Nat.cast_zero, Real.log_zero, zero_div]; linarith
      · have h := hN n hNn
        have hR : ((f n : ℝ)) ^ (r + 1) ≤ (n : ℝ) ^ (2 * (r + 1) + 1) := by exact_mod_cast h
        have hfpos : (0 : ℝ) < f n := by exact_mod_cast hpos
        have hl := Real.log_le_log (by positivity) hR
        rw [Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        rw [sub_le_iff_le_add, div_le_iff₀ hlogn]
        have : Real.log (f n) * ((r : ℝ) + 1) ≤ (2 * ((r : ℝ) + 1) + 1) * Real.log n := by
          linarith
        have h2 : Real.log (f n) ≤ (2 * ((r : ℝ) + 1) + 1) * Real.log n / ((r : ℝ) + 1) := by
          rw [le_div_iff₀ hr1]; linarith
        calc Real.log (f n) ≤ (2 * ((r : ℝ) + 1) + 1) * Real.log n / ((r : ℝ) + 1) := h2
          _ = (1 / ((r : ℝ) + 1) + 2) * Real.log n := by field_simp; ring
    have : e n ≤ 1 / ((r : ℝ) + 1) := max_le (by positivity) key
    exact lt_of_le_of_lt this hr
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn : (1 : ℝ) < n := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < n := by linarith
    have hlogn : 0 < Real.log n := Real.log_pos hn
    rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
    · rw [h0]; simp; positivity
    · have hfpos : (0 : ℝ) < f n := by exact_mod_cast hpos
      rw [Real.rpow_def_of_pos hnpos, ← Real.exp_log hfpos, Real.exp_le_exp]
      have h1 : Real.log (f n) / Real.log n ≤ 2 + e n := by
        have := le_max_right 0 (Real.log (f n) / Real.log n - 2)
        simp only [he]; linarith
      have := (div_le_iff₀ hlogn).mp h1
      linarith

end OMA.P_Erdos367_erdos_367_parts_i_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  exact OMA.P_Erdos367_erdos_367_parts_i_R1_H2_R1_H1.generic _ (h k hk)

