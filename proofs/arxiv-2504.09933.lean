import OMAStatements.S_arxiv_2504_09933

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09933.main := by
  intro d N a p q x hq hpoly hroot hpx; dsimp only
  let H : ℤ := ∑ i, |a i|; let M : ℤ := max |p| |q|
  let S : ℤ := ∑ i : Fin (d + 1), a i * p ^ i.val * q ^ (d - i.val)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hS_q : (S : ℚ) = (q : ℚ) ^ d * ∑ i : Fin (d + 1), (a i : ℚ) * ((p : ℚ) / (q : ℚ)) ^ i.val := by
    rw [Finset.mul_sum]; dsimp only [S]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hqp : (q : ℚ) ^ i.val * ((p : ℚ) / (q : ℚ)) ^ i.val = (p : ℚ) ^ i.val := by rw [← mul_pow, mul_div_cancel₀ _ hq0]
    rw [show (q : ℚ) ^ d = (q : ℚ) ^ (d - i.val) * (q : ℚ) ^ i.val by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]]
    calc (a i : ℚ) * (p : ℚ) ^ i.val * (q : ℚ) ^ (d - i.val)
        = (q : ℚ) ^ (d - i.val) * (a i : ℚ) * ((q : ℚ) ^ i.val * ((p : ℚ) / (q : ℚ)) ^ i.val) := by rw [hqp]; ring
      _ = (q : ℚ) ^ (d - i.val) * (q : ℚ) ^ i.val * ((a i : ℚ) * ((p : ℚ) / (q : ℚ)) ^ i.val) := by ring
  have hS_ne : S ≠ 0 := fun h => by rw [h, Int.cast_zero] at hS_q; exact mul_ne_zero (pow_ne_zero d hq0) (hpoly ((p : ℚ) / q)) hS_q.symm
  have hdvd : (2 : ℤ) ^ N ∣ S := by
    have hS_mod : (S : ZMod (2 ^ N)) = 0 := by
      dsimp only [S]; push_cast
      have hterm : ∀ i : Fin (d + 1), (a i : ZMod (2 ^ N)) * (p : ZMod (2 ^ N)) ^ i.val * (q : ZMod (2 ^ N)) ^ (d - i.val) =
          (q : ZMod (2 ^ N)) ^ d * ((a i : ZMod (2 ^ N)) * x ^ i.val) := fun i => by
        rw [← hpx, mul_pow, show (q : ZMod (2 ^ N)) ^ d = (q : ZMod (2 ^ N)) ^ i.val * (q : ZMod (2 ^ N)) ^ (d - i.val) by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]]; ring
      simp_rw [hterm]; rw [← Finset.mul_sum, hroot, mul_zero]
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S (2 ^ N)).mp hS_mod
    rw [Nat.cast_pow, Nat.cast_ofNat] at h0; exact h0
  have h1 : (2 : ℤ) ^ N ≤ H * M ^ d := le_trans (Int.le_of_dvd (abs_pos.mpr hS_ne) ((dvd_abs _ _).mpr hdvd)) <| by
    calc |S| ≤ ∑ i : Fin (d + 1), |a i * p ^ i.val * q ^ (d - i.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (d + 1), |a i| * M ^ d := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_mul, abs_pow, abs_pow,
          show M ^ d = M ^ i.val * M ^ (d - i.val) by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)], mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg p) (le_max_left _ _) _)
          (pow_le_pow_left₀ (abs_nonneg q) (le_max_right _ _) _) (pow_nonneg (abs_nonneg q) _)
          (pow_nonneg (le_trans (abs_nonneg p) (le_max_left _ _)) _)) (abs_nonneg _)
      _ = H * M ^ d := (Finset.sum_mul _ _ _).symm
  refine ⟨h1, ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr (ne_of_gt hq)) (le_max_right _ _)
  have hH_pos : 0 < H := by
    by_contra hH; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hH) (le_of_lt (pow_pos hM_pos d))
    linarith [pow_pos (show (0 : ℤ) < 2 by norm_num) N]
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) N) (by exact_mod_cast h1 : (2 : ℝ) ^ N ≤ (H : ℝ) * (M : ℝ) ^ d)
  rw [Real.log_pow, Real.log_mul (ne_of_gt (by exact_mod_cast hH_pos : (0 : ℝ) < H))
    (ne_of_gt (pow_pos (by exact_mod_cast hM_pos : (0 : ℝ) < M) d)), Real.log_pow] at hlog; exact hlog
