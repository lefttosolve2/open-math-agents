import OMAReductions.R_Erdos295_erdos_295_R1

-- Step Erdos295.erdos_295.R1.H1: hypothesis H1 of reduction Erdos295.erdos_295.R1
-- Credit: @connoranderson

/-! # A centered logarithmic bound for a finite harmonic block -/

open Filter Finset Real

namespace Harmonic295

lemma centered (x : ℝ) (hx : 1 ≤ x) :
    1 / x ≤ log (x + 1/2) - log (x - 1/2) := by
  have h : 0 < x := by linarith
  have hm : 0 < x - 1/2 := by linarith
  have ht : 1 / (2*x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog := Real.sum_range_le_log_div (by positivity) ht 1
  rw [sum_range_one] at hlog
  have eq : (1 + 1/(2*x)) / (1 - 1/(2*x)) = (x + 1/2)/(x - 1/2) := by
    have h' : 0 < 1 - 1/(2*x) := sub_pos.mpr ht
    field_simp
  rw [eq, Real.log_div (by positivity) hm.ne'] at hlog
  norm_num at hlog
  rw [one_div]
  linarith

lemma block (N k : ℕ) (hN : 1 ≤ N) :
    (∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) ≤
      log ((N : ℝ) + k - 1/2) - log ((N : ℝ) - 1/2) := by
  let f := fun i : ℕ => log ((N : ℝ) + i - 1/2)
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((N+i : ℕ) : ℝ))]
  calc
    _ ≤ ∑ i ∈ range k, (f (i+1) - f i) := by
      refine sum_le_sum fun i _ => ?_
      have h : (1 : ℝ) ≤ (N : ℝ) + i := by exact_mod_cast (by omega : 1 ≤ N+i)
      unfold f
      push_cast
      rw [show (N : ℝ) + (i+1) - 1/2 = (N : ℝ) + i + 1/2 by ring]
      exact centered _ h
    _ = _ := by rw [sum_range_sub]; simp [f]

lemma excess (N k : ℕ) (hN : 1 ≤ N) :
    Real.exp 1 * (N - 1/2 : ℝ) * ((∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) - 1) ≤
      k - (Real.exp 1 - 1) * (N - 1/2 : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < (N : ℝ) - 1/2 := by linarith
  have hy : 0 < (N : ℝ) + k - 1/2 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hd : 0 < Real.exp 1 * ((N : ℝ) - 1/2) := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hd)
  rw [Real.log_div hy.ne' hd.ne', Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at ht
  have hs := block N k hN
  have hh : (∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) ≤
      ((N : ℝ) + k - 1/2) / (Real.exp 1 * (N - 1/2 : ℝ)) := by linarith
  have h := (le_div_iff₀ hd).mp hh
  linarith

end Harmonic295

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1.H1 := by
  intro C
  obtain ⟨A,hA⟩ := exists_nat_ge (C + (Real.exp 1 - 1)/2)
  refine ⟨A,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro k hk
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hfac : (N : ℝ) ≤ Real.exp 1 * (N - 1/2 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (N : ℝ) - 1/2 by linarith)]
  rcases le_total ((∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) - 1) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by positivity)
  · apply (mul_le_mul_of_nonneg_right hfac h).trans
    apply (Harmonic295.excess N k hN).trans
    linarith
