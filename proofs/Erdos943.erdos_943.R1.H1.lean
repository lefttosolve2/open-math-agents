import OMAReductions.R_Erdos943_erdos_943_R1
import Mathlib

-- Step Erdos943.erdos_943.R1.H1: hypothesis H1 of reduction Erdos943.erdos_943.R1
-- Credit: @shenxicao
-- R n = sumRep Powerful n counts pairs (a, b) on the antidiagonal of n with a, b powerful; projecting to
-- a gives R n <= C n, the count in the hypothesis. Take o n = max 0 (log R n / log n). Then
-- R n <= n^(o n) for n >= 2, and C n^k <= n eventually gives o n <= 1/k, so o tends to 0.

open AdditiveCombinatorics Nat Filter Asymptotics
open scoped Classical

lemma OMA.powerful_iff943 (x : ℕ) :
    Nat.Powerful x ↔ ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x := by
  constructor
  · intro h p hp hd
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hx.ne'⟩)
  · intro h p hp
    have := Nat.mem_primeFactors.mp hp
    exact h p this.1 this.2.1

lemma OMA.R_le_C943 (n : ℕ) : sumRep Nat.Powerful n ≤ ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card := by
  erw [sumRep_def]
  apply Finset.card_le_card_of_injOn (fun q => q.1)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    obtain ⟨hsum, h1, h2⟩ := hq
    beta_reduce
    refine ⟨by omega, (OMA.powerful_iff943 _).mp (by exact h1), ?_⟩
    rw [show n - q.1 = q.2 by omega]
    exact (OMA.powerful_iff943 _).mp (by exact h2)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
    simp only at hab
    ext <;> omega

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro hyp
  set R : ℕ → ℕ := fun n => sumRep Nat.Powerful n with hR
  set o : ℕ → ℝ := fun n => max 0 (Real.log (R n) / Real.log n) with ho
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; simp at hk; linarith [div_pos one_pos hε]
      · exact h
    obtain ⟨N, hN⟩ := hyp k hk1
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hRk : (R n) ^ k ≤ n := le_trans (Nat.pow_le_pow_left (OMA.R_le_C943 n) k) (hN n hnN)
    have hbound : Real.log (R n) / Real.log n ≤ 1 / k := by
      rcases Nat.eq_zero_or_pos (R n) with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, zero_div]; positivity
      · have hRR : ((R n : ℝ)) ^ k ≤ (n : ℝ) := by exact_mod_cast hRk
        have := Real.log_le_log (by positivity) hRR
        rw [Real.log_pow] at this
        rw [div_le_div_iff₀ hlogn hkpos]
        linarith
    have hε' : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hkpos]; rw [div_lt_iff₀ hε] at hk; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact lt_of_le_of_lt (max_le (by positivity) hbound) hε'
  · rw [eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    show ((R n : ℕ) : ℝ) ≤ (n : ℝ) ^ (o n)
    rcases Nat.eq_zero_or_pos (R n) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero]; positivity
    · have hRpos : (0 : ℝ) < R n := by exact_mod_cast hpos
      have hexp : (n : ℝ) ^ (Real.log (R n) / Real.log n) = R n := by
        rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (ne_of_gt hlogn), Real.exp_log hRpos]
      calc ((R n : ℕ) : ℝ) = (n : ℝ) ^ (Real.log (R n) / Real.log n) := hexp.symm
        _ ≤ (n : ℝ) ^ (o n) := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
