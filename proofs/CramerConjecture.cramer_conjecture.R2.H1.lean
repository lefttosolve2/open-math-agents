import OMAReductions.R_CramerConjecture_cramer_conjecture_R2

/-!
Bridge `H1` of reduction `CramerConjecture.cramer_conjecture.R2` (Cramér's conjecture).

`primeGap n ≤ C * (⌊log₂ p_n⌋) ^ 2` implies `primeGap n = O((log p_n) ^ 2)`, because
`⌊log₂ x⌋ ≤ log x / log 2`.
-/

open Filter Asymptotics

private lemma nat_log_two_le {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  rcases eq_or_lt_of_le hn.le with h | h
  · subst h
    norm_num
  · have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
      exact_mod_cast this
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hlog := Real.log_le_log hpos hpow
    rw [Real.log_pow] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl2]
    linarith

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hN⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound ((C : ℝ) / (Real.log 2) ^ 2) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnat := hN n hn
  have hpprime : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  have hppos : 0 < Nat.nth Nat.Prime n := hpprime.pos
  have hlate : 2 ≤ Nat.nth Nat.Prime n := hpprime.two_le
  have hlogp : (0 : ℝ) ≤ Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((Nat.nth Nat.Prime n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.nth Nat.Prime n by omega)
    linarith
  have hcast : ((primeGap n : ℕ) : ℝ) ≤
      (C : ℝ) * (((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ)) : ℝ) ^ 2 := by
    have h' : ((primeGap n : ℕ) : ℝ) ≤
        ((C * (Nat.log 2 (Nat.nth Nat.Prime n)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h'
    exact h'
  have hlogb : ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) ≤
      Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log 2 := nat_log_two_le hppos
  have hsq : (((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ)) : ℝ) ^ 2 ≤
      (Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    have h1 : (0 : ℝ) ≤ ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) := by positivity
    have h2 : (((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ)) : ℝ) ^ 2 ≤
        (Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log 2) ^ 2 := by
      exact pow_le_pow_left₀ h1 hlogb 2
    rw [div_pow] at h2
    exact h2
  have hstep : (C : ℝ) * (((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ)) : ℝ) ^ 2 ≤
      (C : ℝ) * ((Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2 / (Real.log 2) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hnonneg : (0 : ℝ) ≤ (primeGap n : ℝ) := by positivity
  have hgnonneg : (0 : ℝ) ≤ (Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hgnonneg]
  calc (primeGap n : ℝ)
      ≤ (C : ℝ) * ((Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2 / (Real.log 2) ^ 2) :=
        le_trans hcast hstep
    _ = ((C : ℝ) / (Real.log 2) ^ 2) * (Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)) ^ 2 := by ring
