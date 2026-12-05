import OMAReductions.R_oeis_a244041_R1

open Filter

namespace A244

lemma iter_ge (n i : ℕ) :
    (3 / 4 : ℝ) ^ i * (n + 9) ≤ (((fun m : ℕ => 3 * (m / 4))^[i] n : ℕ) : ℝ) + 9 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set v := (fun m : ℕ => 3 * (m / 4))^[i] n with hv
    have h1 : v ≤ 4 * (v / 4) + 3 := by omega
    have h2 : (v : ℝ) ≤ 4 * ((v / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
    rw [pow_succ]
    push_cast
    nlinarith

end A244

theorem OMA.solution : OMA.R_oeis_a244041_R1.H1 := by
  refine ⟨2 * Real.log (4 / 3), ?_⟩
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hq4 : 1 / 4 ≤ Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at this
    linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  set L := ⌊Real.log n / (2 * Real.log (4 / 3))⌋₊ with hL
  have hLle : (L : ℝ) ≤ Real.log n / (2 * Real.log (4 / 3)) := Nat.floor_le (by positivity)
  have hLlt : Real.log n / (2 * Real.log (4 / 3)) < L + 1 := Nat.lt_floor_add_one _
  set r := Real.sqrt n with hr
  have hr10 : 10 ≤ r := by
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hr2 : r ^ 2 = n := Real.sq_sqrt (by positivity)
  have hlr : Real.log n = 2 * Real.log r := by
    rw [← hr2, Real.log_pow]
    norm_num
  have hLn : L < n := by
    have h1 : (L : ℝ) ≤ 2 * Real.log n := by
      refine hLle.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h3 : (L : ℝ) < n := by nlinarith [sq_nonneg (r - 2)]
    exact_mod_cast h3
  have hsub : Finset.range (L + 1) ⊆
      (Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h0 => ?_⟩
    have h1 := A244.iter_ge n i
    rw [h0, Nat.cast_zero, zero_add] at h1
    have hiL : (i : ℝ) ≤ L := by exact_mod_cast (by omega : i ≤ L)
    have h2 : (4 / 3 : ℝ) ^ i ≤ r := by
      rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
      have h3 : (i : ℝ) ≤ Real.log n / (2 * Real.log (4 / 3)) := hiL.trans hLle
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith
    have h4 : (3 / 4 : ℝ) ^ i * (4 / 3) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    have h5 : (n : ℝ) + 9 ≤ 9 * (4 / 3) ^ i := by
      have h6 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (4 / 3) ^ i by positivity)
      have e : (3 / 4 : ℝ) ^ i * (n + 9) * (4 / 3) ^ i = n + 9 := by
        rw [mul_right_comm, h4, one_mul]
      rwa [e] at h6
    nlinarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hc : (L : ℝ) + 1 ≤
      (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ) := by
    exact_mod_cast hcard
  have h7 := hLlt.trans_le hc
  rw [div_lt_iff₀ (by positivity)] at h7
  linarith
