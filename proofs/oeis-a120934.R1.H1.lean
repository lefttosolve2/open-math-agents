import OMAReductions.R_oeis_a120934_R1

/-!
# Proof of `OMA.R_oeis_a120934_R1.H1`

We exhibit explicit prime witnesses for `n = 1, 2, 3`:
- `n = 1`: `p = 2` (`⌊log 2⌋ = 0`, prime `{2}` in `[2, 2]`).
- `n = 2`: `p = 11` (`⌊log 11⌋ = 2`, primes `{11, 13}` in `[11, 13]`).
- `n = 3`: `p = 457` (`⌊log 457⌋ = 6`, primes `{457, 461, 463}` in `[457, 463]`).
-/

namespace OMA.P_oeis_a120934_R1_H1

open OMA.S_oeis_a120934

private lemma floor_log_eq {p k : ℕ} (hp : 1 ≤ p)
    (hlo : Real.exp (k : ℝ) ≤ (p : ℝ)) (hhi : (p : ℝ) < Real.exp ((k : ℝ) + 1)) :
    Nat.floor (Real.log (p : ℝ)) = k := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [Nat.floor_eq_iff (Real.log_nonneg hp1)]
  exact ⟨(Real.le_log_iff_exp_le hp0).mpr hlo, (Real.log_lt_iff_lt_exp hp0).mpr hhi⟩

private lemma exp_nat_le (k : ℕ) : Real.exp (k : ℝ) ≤ (2.72 : ℝ) ^ k := by
  rw [show (k : ℝ) = k * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.exp_one_lt_d9.le.trans (by norm_num)) k

private lemma pow_lt_exp_nat (k : ℕ) (hk : 0 < k) : (2.71 : ℝ) ^ k < Real.exp (k : ℝ) := by
  rw [show (k : ℝ) = k * 1 by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ ((by norm_num : (2.71 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    (by positivity) hk.ne'

end OMA.P_oeis_a120934_R1_H1

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n hn1 hn3
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    have hfl : Nat.floor (Real.log ((2 : ℕ) : ℝ)) = 0 := by
      refine OMA.P_oeis_a120934_R1_H1.floor_log_eq (by omega) (by norm_num) ?_
      have h2 := OMA.P_oeis_a120934_R1_H1.pow_lt_exp_nat 1 (by decide)
      norm_num at h2 ⊢
      linarith
    rw [OMA.S_oeis_a120934.primesInLogInterval, hfl]
    have hset : (Finset.Icc 2 (2 + 0)).filter Nat.Prime = {2} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, _⟩; omega
      · rintro rfl; refine ⟨⟨by omega, by omega⟩, by norm_num⟩
    rw [hset]
    simp
  · refine ⟨11, by norm_num, ?_⟩
    have hfl : Nat.floor (Real.log ((11 : ℕ) : ℝ)) = 2 := by
      refine OMA.P_oeis_a120934_R1_H1.floor_log_eq (by omega) ?_ ?_
      · have h1 := OMA.P_oeis_a120934_R1_H1.exp_nat_le 2
        norm_num at h1 ⊢
        linarith
      · have h2 := OMA.P_oeis_a120934_R1_H1.pow_lt_exp_nat 3 (by decide)
        norm_num at h2 ⊢
        linarith
    rw [OMA.S_oeis_a120934.primesInLogInterval, hfl]
    have hset : (Finset.Icc 11 (11 + 2)).filter Nat.Prime = {11, 13} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hqp⟩
        interval_cases q <;> norm_num at hqp <;> omega
      · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by norm_num⟩
    rw [hset]
    decide
  · refine ⟨457, by norm_num, ?_⟩
    have hfl : Nat.floor (Real.log ((457 : ℕ) : ℝ)) = 6 := by
      refine OMA.P_oeis_a120934_R1_H1.floor_log_eq (by omega) ?_ ?_
      · have h1 := OMA.P_oeis_a120934_R1_H1.exp_nat_le 6
        norm_num at h1 ⊢
        linarith
      · have h2 := OMA.P_oeis_a120934_R1_H1.pow_lt_exp_nat 7 (by decide)
        norm_num at h2 ⊢
        linarith
    rw [OMA.S_oeis_a120934.primesInLogInterval, hfl]
    have hset : (Finset.Icc 457 (457 + 6)).filter Nat.Prime = {457, 461, 463} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hqp⟩
        interval_cases q <;> norm_num at hqp <;> omega
      · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by norm_num⟩
    rw [hset]
    decide
