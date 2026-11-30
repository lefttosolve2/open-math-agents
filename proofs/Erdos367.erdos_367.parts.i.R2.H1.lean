import OMAReductions.R_Erdos367_erdos_367_parts_i_R2
import Mathlib

-- Step Erdos367.erdos_367.parts.i.R2.H1: hypothesis H1 of reduction Erdos367.erdos_367.parts.i.R2
-- Credit: @shenxicao
-- B 2 m >= 1, so the window product P n over [n, n + k) is at most the one over [n, n + max k 3).
-- Take e n = max 0 (log P n / log n - 2). Then P n = n^(log P n / log n) <= n^(2 + e n) for n >= 2.
-- For each r the hypothesis (with max k 3) gives P n^r <= n^(2r + 1), i.e. e n <= 1/r eventually,
-- so e tends to 0, which is e =o(1).

open Asymptotics Filter

lemma OMA.B_pos367 (r n : ℕ) : 1 ≤ Erdos367.B r n := by
  unfold Erdos367.B
  apply Finset.one_le_prod'
  intro i hi
  simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hi
  exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (fun h => by
    have := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hi.1)
    rw [h] at this; exact Nat.not_prime_zero this))

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R2.H1 := by
  intro hyp k hk
  set K := max k 3 with hK
  set P : ℕ → ℕ := fun n => ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m with hP
  have hPK : ∀ n, P n ≤ ∏ m ∈ Finset.Ico n (n + K), Erdos367.B 2 m := by
    intro n
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    · intro i _ _; exact OMA.B_pos367 2 i
  have hPpos : ∀ n, 1 ≤ P n := fun n => Finset.one_le_prod' (fun i _ => OMA.B_pos367 2 i)
  set e : ℕ → ℝ := fun n => max 0 (Real.log (P n) / Real.log n - 2) with he
  refine ⟨e, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hr; simp at hr; linarith [div_pos one_pos hε]
      · exact h
    obtain ⟨N, hN⟩ := hyp K (le_max_right _ _) r hr1
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hbound := hN n hnN
    have hPr : (P n) ^ r ≤ n ^ (2 * r + 1) := le_trans (Nat.pow_le_pow_left (hPK n) r) hbound
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hPR : ((P n : ℝ)) ^ r ≤ (n : ℝ) ^ (2 * r + 1) := by exact_mod_cast hPr
    have hPpos' : (0 : ℝ) < P n := by exact_mod_cast (hPpos n)
    have hlog : r * Real.log (P n) ≤ (2 * r + 1) * Real.log n := by
      have := Real.log_le_log (by positivity) hPR
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    have hdiv : Real.log (P n) / Real.log n - 2 ≤ 1 / r := by
      rw [div_sub' (ne_of_gt hlogn), div_le_div_iff₀ hlogn hrpos]
      nlinarith
    have hε' : 1 / (r : ℝ) < ε := by
      rw [div_lt_iff₀ hrpos]; rw [div_lt_iff₀ hε] at hr; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact lt_of_le_of_lt (max_le (by positivity) hdiv) hε'
  · rw [eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hPpos' : (0 : ℝ) < P n := by exact_mod_cast (hPpos n)
    have hexp : (n : ℝ) ^ (Real.log (P n) / Real.log n) = P n := by
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (ne_of_gt hlogn), Real.exp_log hPpos']
    calc ((P n : ℕ) : ℝ) = (n : ℝ) ^ (Real.log (P n) / Real.log n) := hexp.symm
      _ ≤ (n : ℝ) ^ (2 + e n) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        simp only [he]
        have := le_max_right 0 (Real.log (P n) / Real.log n - 2)
        linarith
