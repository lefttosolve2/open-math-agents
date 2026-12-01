import OMAStatements.S_mo_108895
import Mathlib.Analysis.Complex.ExponentialBounds

open OMA.S_mo_108895

private noncomputable def witness (k : ℕ) : ℝ :=
  if k = 0 then 7 / 12 else if k = 1 then 3 / 8 else if k = 3 then 1 / 24 else 0

private theorem witness_vanishes (k : ℕ) (h : 4 ≤ k) : witness k = 0 := by
  simp [witness, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 3 by omega]

private theorem weighted_witness (f : ℕ → ℝ) :
    HasSum (fun k => f k * witness k) (f 0 * (7 / 12) + f 1 * (3 / 8) + f 3 * (1 / 24)) := by
  have hzero : ∀ k ∉ Finset.range 4, f k * witness k = 0 := by
    intro k hk
    have hge : 4 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [witness_vanishes k hge, mul_zero]
  apply (summable_of_ne_finset_zero hzero).hasSum_iff.mpr
  rw [tsum_eq_sum hzero]
  simp [Finset.sum_range_succ, witness]

private theorem witness_hasSum : HasSum witness 1 := by
  convert weighted_witness (fun _ => 1) using 1 <;> norm_num

private theorem witness_hasMoments : IsDistWithMoments witness (1 / 2) := by
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * witness k) (1 / 2) := by
    convert weighted_witness (fun k => (k : ℝ)) using 1
    norm_num
  have hvar : HasSum (fun k : ℕ => ((k : ℝ) - 1 / 2) ^ 2 * witness k) (1 / 2) := by
    convert weighted_witness (fun k => ((k : ℝ) - 1 / 2) ^ 2) using 1
    norm_num
  refine ⟨?_, witness_hasSum.tsum_eq, hmean.summable, hmean.tsum_eq, hvar.summable, hvar.tsum_eq⟩
  intro k
  unfold witness
  split_ifs <;> norm_num

private theorem poisson_hasSum (lam : ℝ) : HasSum (poissonPMF lam) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  change HasSum (fun k => Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) 1
  simpa only [mul_div_assoc] using h

-- At a single crossing, the mass differences before the crossing give the full distance.
private theorem tv_of_cut {p q : ℕ → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (m : ℕ) (hinit : ∀ k < m, p k ≤ q k) (htail : ∀ k, q (k + m) ≤ p (k + m)) :
    tvDist p q = ∑ k ∈ Finset.range m, (q k - p k) := by
  have hdiff := hp.summable.sub hq.summable
  have htotal := hdiff.sum_add_tsum_nat_add m
  have hzero : (∑' k : ℕ, (p k - q k)) = 0 := by
    rw [hp.summable.tsum_sub hq.summable, hp.tsum_eq, hq.tsum_eq, sub_self]
  simp only [hzero] at htotal
  have hfin : (∑ k ∈ Finset.range m, |p k - q k|) =
      ∑ k ∈ Finset.range m, (q k - p k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [abs_of_nonpos (sub_nonpos.mpr (hinit k (Finset.mem_range.mp hk))), neg_sub]
  have hsign (k : ℕ) : |p (k + m) - q (k + m)| = p (k + m) - q (k + m) :=
    abs_of_nonneg (sub_nonneg.mpr (htail k))
  have hrev : (∑ k ∈ Finset.range m, (p k - q k)) =
      -(∑ k ∈ Finset.range m, (q k - p k)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  unfold tvDist
  rw [← hdiff.abs.sum_add_tsum_nat_add m, hfin]
  simp_rw [hsign]
  rw [hrev] at htotal
  linarith

private theorem exp_neg_one_bounds : (4 / 11 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 3 / 8 := by
  exact ⟨by linarith only [Real.exp_neg_one_gt_d9], by linarith only [Real.exp_neg_one_lt_d9]⟩

private theorem half_exp_sq : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
  rw [sq, ← Real.exp_add]
  congr 1
  norm_num

private theorem half_exp_lower : (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (3 / 5 : ℝ) + Real.exp (-(1 / 2 : ℝ)) by positivity)
  nlinarith only [hmul, half_exp_sq, exp_neg_one_bounds.1]

private theorem poisson_half_tv :
    tvDist (poissonPMF 1) (poissonPMF (1 / 2)) = Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1) := by
  rw [tv_of_cut (poisson_hasSum 1) (poisson_hasSum (1 / 2)) 1]
  · norm_num [poissonPMF, Finset.sum_range_succ]
  · intro k hk
    interval_cases k
    simp only [poissonPMF, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact Real.exp_monotone (by norm_num)
  · intro k
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hexp : Real.exp (-(1 / 2 : ℝ)) * (1 / 2) ≤ Real.exp (-1) := by
      have hmul := mul_nonneg (Real.exp_pos (-(1 / 2 : ℝ))).le
        (show 0 ≤ Real.exp (-(1 / 2 : ℝ)) - 1 / 2 by linarith only [half_exp_lower])
      nlinarith only [hmul, half_exp_sq]
    simp only [poissonPMF, one_pow, mul_one]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans hexp) (by positivity)

private theorem witness_tv :
    tvDist (poissonPMF 1) witness = 23 / 24 - 2 * Real.exp (-1) := by
  rw [tv_of_cut (poisson_hasSum 1) witness_hasSum 2]
  · norm_num [poissonPMF, witness, Finset.sum_range_succ, Nat.factorial]
    ring
  · intro k hk
    interval_cases k <;>
      norm_num [poissonPMF, witness, Nat.factorial] <;>
      linarith only [exp_neg_one_bounds.2]
  · intro k
    by_cases hk : k + 2 = 3
    · rw [hk]
      norm_num [poissonPMF, witness, Nat.factorial]
      linarith only [exp_neg_one_bounds.1]
    · rw [show witness (k + 2) = 0 by
          simp [witness, hk, show k + 2 ≠ 1 by omega]]
      unfold poissonPMF
      positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108895.main) := by
  intro h
  have hle := h (1 / 2) (by norm_num) witness witness_hasMoments
  rw [poisson_half_tv, witness_tv] at hle
  linarith only [hle, half_exp_lower, exp_neg_one_bounds.1]
