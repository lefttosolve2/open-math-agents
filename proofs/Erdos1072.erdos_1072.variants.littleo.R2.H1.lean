import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2

open Nat Filter Finset Set

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let M : ℕ := m + 1
  have hMR : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨N, hN⟩ := h M
  refine Filter.eventually_atTop.2 ⟨max N 2, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlog_pos : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hpow : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hpowR : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast hpow
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_lt : Real.log (x : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (x : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_lt_log hxpos hpowR
      simpa [Real.log_pow] using this
    have hpos_log : (0 : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  set c : ℕ := ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard
  have hbdR : (M : ℝ) * (c : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hN x hxN
  have hbd_log : (M : ℝ) * (c : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) := by
    have hMc : 0 ≤ (M : ℝ) * (c : ℝ) := by positivity
    nlinarith
  have hle_div : (c : ℝ) ≤ (1 / (M : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hden : (0 : ℝ) < (M : ℝ) * Real.log (x : ℝ) := by positivity
    have h1 : (c : ℝ) * ((M : ℝ) * Real.log (x : ℝ)) ≤ (x : ℝ) := by linarith
    have h2 : (c : ℝ) ≤ (x : ℝ) / ((M : ℝ) * Real.log (x : ℝ)) := (le_div_iff₀ hden).2 h1
    calc
      (c : ℝ) ≤ (x : ℝ) / ((M : ℝ) * Real.log (x : ℝ)) := h2
      _ = (1 / (M : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
  have hle_eps : (c : ℝ) ≤ ε * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hq_nn : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
    exact le_trans hle_div (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [M, Nat.cast_add, Nat.cast_one] using hm)) hq_nn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle_eps
