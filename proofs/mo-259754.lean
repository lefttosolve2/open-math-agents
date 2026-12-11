import OMAStatements.S_mo_259754

open Filter Topology OMA.S_mo_259754

/-! ### Section 1: Exact WZ Identity & Convergence of All s-Step Series to ζ(3) -/

private lemma wz_identity {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wzF n (k + 1) - wzF n k = wzG n k - wzG (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  simp only [wzF, wzG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  have hfac_k : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_m : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2m1 : 2 * (m + 1) + k = (2 * m + k + 1) + 1 := by omega
  have h2m2 : 2 * (m + 1) + (k + 1) = (2 * m + k + 1) + 2 := by omega
  have h2m3 : 2 * (m + 1) + k + 1 = (2 * m + k + 1) + 2 := by omega
  rw [h2m3, h2m2, h2m1]
  have hf1 : (Nat.factorial ((2 * m + k + 1) + 1) : ℝ) =
      ((2 * (m : ℝ) + (k : ℝ) + 2)) * (Nat.factorial (2 * m + k + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : (Nat.factorial ((2 * m + k + 1) + 2) : ℝ) =
      ((2 * (m : ℝ) + (k : ℝ) + 3)) * ((2 * (m : ℝ) + (k : ℝ) + 2)) *
        (Nat.factorial (2 * m + k + 1) : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfac_k, hfac_m, hf2, hf1, pow_succ]
  have hne_f : (Nat.factorial (2 * m + k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : (m : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
  have hne4 : 2 * (m : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
  have hne5 : 2 * (m : ℝ) + (k : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp [hne_f, hne1, hne2, hne3, hne4, hne5]
  ring

private lemma wzG_zero (k : ℕ) : wzG 0 k = ((k + 1 : ℝ) ^ 3)⁻¹ := by
  simp only [wzG, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, mul_zero, zero_add,
    Nat.cast_zero]
  rw [Nat.factorial_succ]
  push_cast
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfk, hk1]

private lemma two_pow_mul_fac_sq_le (n : ℕ) : 2 ^ n * (Nat.factorial n) ^ 2 ≤ Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have hstep : 2 * (n + 1) ^ 2 ≤ (2 * n + 1 + 1) * (2 * n + 1) := by nlinarith
    calc 2 ^ n * 2 * ((n + 1) * n.factorial) ^ 2
        = (2 * (n + 1) ^ 2) * (2 ^ n * n.factorial ^ 2) := by ring
      _ ≤ ((2 * n + 1 + 1) * (2 * n + 1)) * (2 * n).factorial :=
          Nat.mul_le_mul hstep ih
      _ = (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by ring

private lemma factorial_mul_factorial_le (a b : ℕ) :
    Nat.factorial a * Nat.factorial b ≤ Nat.factorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    calc Nat.factorial a * ((b + 1) * Nat.factorial b)
        = (b + 1) * (Nat.factorial a * Nat.factorial b) := by ring
      _ ≤ (a + b + 1) * Nat.factorial (a + b) := Nat.mul_le_mul (by omega) ih

private lemma summable_inv_cube : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 3)⁻¹) := by
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  refine summable_of_sum_le (c := 2) (fun k => by positivity) fun F => ?_
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range F
  have hle_sum : ∑ k ∈ F, ((k + 1 : ℝ) ^ 3)⁻¹ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 3)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)
  have hterm : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3)⁻¹ ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp [ne_of_gt hk1, ne_of_gt hk2]
      ring
    rw [hdiff]
    have hden : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) ^ 3 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ∑ k ∈ F, ((k + 1 : ℝ) ^ 3)⁻¹
      ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 3)⁻¹ := hle_sum
    _ ≤ ∑ k ∈ Finset.range N, 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * (1 - 1 / ((N : ℝ) + 1)) := by rw [← Finset.mul_sum, htele N]
    _ ≤ 2 := by
        have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith

private lemma abs_wzG_le (n k : ℕ) :
    |wzG n k| ≤ (1 / 2 : ℝ) ^ n * ((k + 1 : ℝ) ^ 3)⁻¹ := by
  unfold wzG
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hfac_le : 2 ^ n * (Nat.factorial n) ^ 2 * Nat.factorial k * (k + 1) ≤
      Nat.factorial (2 * n + k + 1) := by
    have h1 := two_pow_mul_fac_sq_le n
    have h2 : Nat.factorial (2 * n) * Nat.factorial k ≤ Nat.factorial (2 * n + k) :=
      factorial_mul_factorial_le (2 * n) k
    have h3 : (k + 1) ≤ 2 * n + k + 1 := by omega
    calc 2 ^ n * (Nat.factorial n) ^ 2 * Nat.factorial k * (k + 1)
        ≤ Nat.factorial (2 * n) * Nat.factorial k * (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ ≤ Nat.factorial (2 * n + k) * (2 * n + k + 1) :=
          Nat.mul_le_mul h2 h3
      _ = Nat.factorial (2 * n + k + 1) := by rw [Nat.factorial_succ, mul_comm]
  have hfac_real : (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ≤
      (Nat.factorial (2 * n + k + 1) : ℝ) := by
    exact_mod_cast hfac_le
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + (k : ℝ) + 1) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hpos1 : (0 : ℝ) < (Nat.factorial (2 * n + k + 1) : ℝ) * ((n : ℝ) + (k : ℝ) + 1) ^ 2 := by
    positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n * ((k : ℝ) + 1) ^ 3 := by positivity
  rw [one_div, inv_pow, ← mul_inv, ← one_div, div_le_div_iff₀ hpos1 hpos2]
  calc (Nat.factorial n : ℝ) ^ 2 * (Nat.factorial k : ℝ) * ((2 : ℝ) ^ n * ((k : ℝ) + 1) ^ 3)
      = ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 * (Nat.factorial k : ℝ) * ((k : ℝ) + 1)) *
          ((k : ℝ) + 1) ^ 2 := by ring
    _ ≤ (Nat.factorial (2 * n + k + 1) : ℝ) * ((n : ℝ) + (k : ℝ) + 1) ^ 2 :=
        mul_le_mul hfac_real hsq (by positivity) (by positivity)
    _ = 1 * ((Nat.factorial (2 * n + k + 1) : ℝ) * ((n : ℝ) + (k : ℝ) + 1) ^ 2) := by ring

private lemma abs_wzF_le (n k : ℕ) (hn : 1 ≤ n) :
    |wzF n k| ≤ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  simp only [wzF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hpoly : 5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 ≤
      5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2 := by
    push_cast; nlinarith
  have hfac_le : 2 ^ m * (Nat.factorial m) ^ 2 * Nat.factorial k ≤
      Nat.factorial (2 * (m + 1) + k) := by
    have h1 := two_pow_mul_fac_sq_le m
    have h2 : Nat.factorial (2 * m) * Nat.factorial k ≤ Nat.factorial (2 * m + k) :=
      factorial_mul_factorial_le (2 * m) k
    have h3 : Nat.factorial (2 * m + k) ≤ Nat.factorial (2 * (m + 1) + k) :=
      Nat.factorial_le (by omega)
    exact le_trans (Nat.mul_le_mul_right _ h1) (le_trans h2 h3)
  have hfac_real : (2 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial k : ℝ) ≤
      (Nat.factorial (2 * (m + 1) + k) : ℝ) := by
    exact_mod_cast hfac_le
  have hden_pos : (0 : ℝ) <
      2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2 := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hden_pos (by positivity)]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
        (5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) * (2 : ℝ) ^ m
      = ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial k : ℝ)) *
          (5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) := by ring
    _ ≤ (Nat.factorial (2 * (m + 1) + k) : ℝ) * (5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) :=
        mul_le_mul hfac_real hpoly (by positivity) (by positivity)
    _ ≤ (Nat.factorial (2 * (m + 1) + k) : ℝ) * (5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) *
          ((m + 1 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hm1
    _ = 5 / 2 * (2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) := by ring

private lemma tendsto_wzF_atTop_k (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ => wzF n k) atTop (nhds 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  refine squeeze_zero_norm (a := fun k : ℕ => (5 / 2 : ℝ) * (Nat.factorial m : ℝ) ^ 2 / ((k : ℝ) + 1))
    (fun k => ?_) ?_
  · rw [Real.norm_eq_abs]
    simp only [wzF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hpoly : 5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 ≤
        5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2 := by
      push_cast; nlinarith
    have hfac_le : Nat.factorial k * (k + 1) ≤ Nat.factorial (2 * (m + 1) + k) := by
      have h1 : Nat.factorial (k + 1) ≤ Nat.factorial (2 * (m + 1) + k) :=
        Nat.factorial_le (by omega)
      rwa [Nat.factorial_succ, mul_comm] at h1
    have hfac_real : (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ≤ (Nat.factorial (2 * (m + 1) + k) : ℝ) := by
      exact_mod_cast hfac_le
    have hden_pos : (0 : ℝ) <
        2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial k : ℝ) *
          (5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) *
          ((k : ℝ) + 1)
        = (Nat.factorial m : ℝ) ^ 2 * ((Nat.factorial k : ℝ) * ((k : ℝ) + 1)) *
            (5 * ((m + 1 : ℕ) : ℝ) ^ 2 + 4 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) := by ring
      _ ≤ (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) *
            (5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfac_real (by positivity)) hpoly
            (by positivity) (by positivity)
      _ ≤ (Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) *
            (5 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) * ((m + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right (by positivity) hm1
      _ = 5 / 2 * (Nat.factorial m : ℝ) ^ 2 *
            (2 * (Nat.factorial (2 * (m + 1) + k) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ^ 2) := by ring
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((5 / 2 : ℝ) * (Nat.factorial m : ℝ) ^ 2)
    simpa only [mul_one_div, mul_zero] using h

private lemma rect_telescoping (N K : ℕ) :
    ∑ n ∈ Finset.range N, wzF (n + 1) 0 - ∑ k ∈ Finset.range K, wzG 0 k =
      ∑ n ∈ Finset.range N, wzF (n + 1) K - ∑ k ∈ Finset.range K, wzG N k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : ∑ n ∈ Finset.range N, wzF (n + 1) (K + 1) - ∑ n ∈ Finset.range N, wzF (n + 1) K =
        wzG N K - wzG 0 K := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ n ∈ Finset.range N, wzF (n + 1) (K + 1) - wzF (n + 1) K =
          wzG (n + 1) K - wzG n K := fun n _ => wz_identity (Nat.succ_pos n) K
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun n => wzG n K) N]
    linarith

private lemma staircase_telescoping (s N : ℕ) :
    ∑ n ∈ Finset.range N, wzAccelTerm s (n + 1) =
      ∑ n ∈ Finset.range N, wzF (n + 1) 0 + ∑ k ∈ Finset.range ((s - 1) * N), wzG N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hstep : wzAccelTerm s (N + 1) - wzF (N + 1) 0 =
        ∑ k ∈ Finset.range ((s - 1) * (N + 1)), wzG (N + 1) k -
          ∑ k ∈ Finset.range ((s - 1) * N), wzG N k := by
      unfold wzAccelTerm
      simp only [Nat.add_sub_cancel]
      have hteleF : wzF (N + 1) ((s - 1) * N) - wzF (N + 1) 0 =
          ∑ k ∈ Finset.range ((s - 1) * N), (wzG (N + 1) k - wzG N k) := by
        rw [← Finset.sum_range_sub (fun k => wzF (N + 1) k) ((s - 1) * N)]
        refine Finset.sum_congr rfl fun k _ => wz_identity (Nat.succ_pos N) k
      have hsplitG : ∑ k ∈ Finset.range ((s - 1) * (N + 1)), wzG (N + 1) k =
          ∑ k ∈ Finset.range ((s - 1) * N), wzG (N + 1) k +
            ∑ j ∈ Finset.range (s - 1), wzG (N + 1) ((s - 1) * N + j) := by
        rw [Nat.mul_succ, Finset.sum_range_add]
      rw [hsplitG, Finset.sum_sub_distrib] at *
      linarith
    linarith

private lemma hasSum_wzAccelTerm (s : ℕ) :
    HasSum (fun n : ℕ => wzAccelTerm s (n + 1)) (∑' k : ℕ, ((k + 1 : ℝ) ^ 3)⁻¹) := by
  let Z : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 3)⁻¹
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun k => by positivity
  have hG_sum_bound : ∀ N K : ℕ, |∑ k ∈ Finset.range K, wzG N k| ≤ (1 / 2 : ℝ) ^ N * Z := by
    intro N K
    calc |∑ k ∈ Finset.range K, wzG N k|
        ≤ ∑ k ∈ Finset.range K, |wzG N k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ N * ((k + 1 : ℝ) ^ 3)⁻¹) :=
          Finset.sum_le_sum fun k _ => abs_wzG_le N k
      _ = (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range K, ((k + 1 : ℝ) ^ 3)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ N * Z :=
          mul_le_mul_of_nonneg_left
            (summable_inv_cube.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  have hF0_tendsto : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, wzF (n + 1) 0) atTop (nhds Z) := by
    have hdiff_le : ∀ N : ℕ, |∑ n ∈ Finset.range N, wzF (n + 1) 0 - Z| ≤ (1 / 2 : ℝ) ^ N * Z := by
      intro N
      have hG_summable : Summable (fun k : ℕ => wzG N k) :=
        Summable.of_norm_bounded (summable_inv_cube.mul_left ((1 / 2 : ℝ) ^ N))
          (fun k => by rw [Real.norm_eq_abs]; exact abs_wzG_le N k)
      have hlhs : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range N, wzF (n + 1) 0 -
          ∑ k ∈ Finset.range K, wzG 0 k) atTop (nhds (∑ n ∈ Finset.range N, wzF (n + 1) 0 - Z)) := by
        have h0 : (fun k : ℕ => wzG 0 k) = fun k : ℕ => ((k + 1 : ℝ) ^ 3)⁻¹ := funext wzG_zero
        rw [h0]
        exact tendsto_const_nhds.sub summable_inv_cube.hasSum.tendsto_sum_nat
      have hrhs : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range N, wzF (n + 1) K -
          ∑ k ∈ Finset.range K, wzG N k) atTop (nhds (0 - ∑' k : ℕ, wzG N k)) := by
        have hF_zero : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range N, wzF (n + 1) K) atTop (nhds 0) := by
          have := tendsto_finsetSum (Finset.range N) fun n _ => tendsto_wzF_atTop_k (n + 1) (Nat.succ_pos n)
          simpa [Finset.sum_const_zero] using this
        exact hF_zero.sub hG_summable.hasSum.tendsto_sum_nat
      have heq_lim : ∑ n ∈ Finset.range N, wzF (n + 1) 0 - Z = -(∑' k : ℕ, wzG N k) := by
        have := tendsto_nhds_unique hlhs (hrhs.congr fun K => (rect_telescoping N K).symm)
        linarith
      rw [heq_lim, abs_neg]
      have hlim_abs : Tendsto (fun K : ℕ => |∑ k ∈ Finset.range K, wzG N k|) atTop
          (nhds |∑' k : ℕ, wzG N k|) :=
        continuous_abs.continuousAt.tendsto.comp hG_summable.hasSum.tendsto_sum_nat
      exact le_of_tendsto hlim_abs (Eventually.of_forall fun K => hG_sum_bound N K)
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ => (1 / 2 : ℝ) ^ N * Z)
      (fun N => by rw [Real.norm_eq_abs]; exact hdiff_le N) ?_
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const Z
  have htail_zero : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range ((s - 1) * N), wzG N k) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => (1 / 2 : ℝ) ^ N * Z)
      (fun N => by rw [Real.norm_eq_abs]; exact hG_sum_bound N ((s - 1) * N)) ?_
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const Z
  have hsum_tendsto : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, wzAccelTerm s (n + 1)) atTop (nhds Z) := by
    have h := hF0_tendsto.add htail_zero
    rw [add_zero] at h
    exact h.congr fun N => (staircase_telescoping s N).symm
  have hsummable : Summable (fun n : ℕ => wzAccelTerm s (n + 1)) := by
    have hgeom : Summable (fun n : ℕ => ((5 / 2 : ℝ) + (s : ℝ)) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [Real.norm_eq_abs]
    unfold wzAccelTerm
    simp only [Nat.add_sub_cancel]
    have h1 : |wzF (n + 1) ((s - 1) * n)| ≤ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      simpa using abs_wzF_le (n + 1) ((s - 1) * n) (Nat.succ_pos n)
    have h2 : |∑ j ∈ Finset.range (s - 1), wzG (n + 1) ((s - 1) * n + j)| ≤
        (s : ℝ) * (1 / 2 : ℝ) ^ n := by
      calc |∑ j ∈ Finset.range (s - 1), wzG (n + 1) ((s - 1) * n + j)|
          ≤ ∑ j ∈ Finset.range (s - 1), |wzG (n + 1) ((s - 1) * n + j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (s - 1), (1 / 2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hg := abs_wzG_le (n + 1) ((s - 1) * n + j)
            have hinv : (((((s - 1) * n + j : ℕ) : ℝ) + 1) ^ 3)⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right
              exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ((s - 1) * n + j)])
            calc |wzG (n + 1) ((s - 1) * n + j)|
                ≤ (1 / 2 : ℝ) ^ (n + 1) * (((((s - 1) * n + j : ℕ) : ℝ) + 1) ^ 3)⁻¹ := hg
              _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
              _ ≤ (1 / 2 : ℝ) ^ n := by rw [mul_one, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
        _ = ((s - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by simp
        _ ≤ (s : ℝ) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le s 1)) (by positivity)
    calc |wzF (n + 1) ((s - 1) * n) + ∑ j ∈ Finset.range (s - 1), wzG (n + 1) ((s - 1) * n + j)|
        ≤ |wzF (n + 1) ((s - 1) * n)| + |∑ j ∈ Finset.range (s - 1), wzG (n + 1) ((s - 1) * n + j)| :=
          abs_add_le _ _
      _ ≤ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n + (s : ℝ) * (1 / 2 : ℝ) ^ n := add_le_add h1 h2
      _ = ((5 / 2 : ℝ) + (s : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
  have heq : ∑' n : ℕ, wzAccelTerm s (n + 1) = Z :=
    tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat hsum_tendsto
  change HasSum (fun n : ℕ => wzAccelTerm s (n + 1)) Z
  rw [← heq]
  exact hsummable.hasSum

/-! ### Section 2: Exact Match to the 1-Step, 2-Step, and 3-Step Formulas -/

private lemma binomDenom_eq_fac {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (binomDenom s n : ℝ) =
      (Nat.factorial ((s + 1) * n) : ℝ) /
        ((Nat.factorial n : ℝ) ^ 2 * (Nat.factorial ((s - 1) * n) : ℝ)) := by
  unfold binomDenom
  have h1 : Nat.choose ((s + 1) * n) n * Nat.factorial n * Nat.factorial (s * n) =
      Nat.factorial ((s + 1) * n) := by
    have hsub : (s + 1) * n - n = s * n := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ (s + 1) * n by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ (s + 1) * n := Nat.mul_le_mul_right n (by omega))
    rwa [hsub] at h
  have h2 : Nat.choose (s * n) n * Nat.factorial n * Nat.factorial ((s - 1) * n) =
      Nat.factorial (s * n) := by
    have hsub : s * n - n = (s - 1) * n := by
      rw [Nat.sub_mul, one_mul]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ s * n by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ s * n := Nat.mul_le_mul_right n hs)
    rwa [hsub] at h
  have h1r : (Nat.choose ((s + 1) * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial (s * n) : ℝ) =
      (Nat.factorial ((s + 1) * n) : ℝ) := by exact_mod_cast h1
  have h2r : (Nat.choose (s * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial ((s - 1) * n) : ℝ) =
      (Nat.factorial (s * n) : ℝ) := by exact_mod_cast h2
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfsn : (Nat.factorial (s * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfsm1 : (Nat.factorial ((s - 1) * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul]
  rw [eq_div_iff (by positivity)]
  have hmul : ((Nat.choose ((s + 1) * n) n : ℝ) * (Nat.choose (s * n) n : ℝ)) *
      ((Nat.factorial n : ℝ) ^ 2 * (Nat.factorial ((s - 1) * n) : ℝ)) * (Nat.factorial (s * n) : ℝ) =
      (Nat.factorial ((s + 1) * n) : ℝ) * (Nat.factorial (s * n) : ℝ) := by
    calc ((Nat.choose ((s + 1) * n) n : ℝ) * (Nat.choose (s * n) n : ℝ)) *
          ((Nat.factorial n : ℝ) ^ 2 * (Nat.factorial ((s - 1) * n) : ℝ)) *
          (Nat.factorial (s * n) : ℝ)
        = ((Nat.choose ((s + 1) * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial (s * n) : ℝ)) *
          ((Nat.choose (s * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial ((s - 1) * n) : ℝ)) := by
            ring
      _ = (Nat.factorial ((s + 1) * n) : ℝ) * (Nat.factorial (s * n) : ℝ) := by rw [h1r, h2r]
  exact mul_right_cancel₀ hfsn hmul

private lemma wzAccelTerm_one {n : ℕ} (hn : 1 ≤ n) :
    wzAccelTerm 1 n =
      (5 / 2 : ℝ) * ((-1 : ℝ) ^ (n - 1)) / ((binomDenom 1 n : ℝ) * (n : ℝ) ^ 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, binomDenom_eq_fac le_rfl]
  simp only [wzAccelTerm, wzF, Nat.sub_self, zero_mul, Finset.range_zero, Finset.sum_empty,
    add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
  have hfm : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2m : (Nat.factorial (2 * (m + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hfm]
  push_cast
  field_simp [h2m, hfm0, hm1]
  ring

private lemma wzAccelTerm_two {n : ℕ} (hn : 1 ≤ n) :
    wzAccelTerm 2 n =
      (1 / 4 : ℝ) * ((-1 : ℝ) ^ (n - 1)) / ((binomDenom 2 n : ℝ) * (n : ℝ) ^ 3) *
        ((56 * (n : ℝ) ^ 2 - 32 * (n : ℝ) + 5) / ((2 * (n : ℝ) - 1) ^ 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, binomDenom_eq_fac (by omega)]
  simp only [wzAccelTerm, wzF, wzG, show 2 - 1 = 1 from rfl, one_mul, Finset.range_one,
    Finset.sum_singleton, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  have h3a : 2 * (m + 1) + m = 3 * m + 2 := by omega
  have h3b : 2 * (m + 1) + m + 1 = (3 * m + 2) + 1 := by omega
  have h3c : (2 + 1) * (m + 1) = (3 * m + 2) + 1 := by omega
  rw [h3b, h3a, h3c, pow_succ]
  have hf3 : (Nat.factorial ((3 * m + 2) + 1) : ℝ) =
      (3 * (m : ℝ) + 3) * (Nat.factorial (3 * m + 2) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfm : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfm]
  have hne_f3 : (Nat.factorial (3 * m + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_fm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hne4 : 3 * (m : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
  field_simp [hne_f3, hne_fm, hne1, hne2, hne3, hne4]
  ring

private lemma wzAccelTerm_three {n : ℕ} (hn : 1 ≤ n) :
    wzAccelTerm 3 n =
      (1 / 18 : ℝ) * ((-1 : ℝ) ^ (n - 1)) / ((binomDenom 3 n : ℝ) * (n : ℝ) ^ 3) *
        ((5265 * (n : ℝ) ^ 4 - 7182 * (n : ℝ) ^ 3 + 3717 * (n : ℝ) ^ 2 - 828 * (n : ℝ) + 68) /
          (((3 * (n : ℝ) - 1) ^ 2) * ((3 * (n : ℝ) - 2) ^ 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, binomDenom_eq_fac (by omega)]
  simp only [wzAccelTerm, wzF, wzG, show 3 - 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel]
  have h4a : 2 * (m + 1) + 2 * m = 4 * m + 2 := by omega
  have h4b : 2 * (m + 1) + 2 * m + 1 = (4 * m + 2) + 1 := by omega
  have h4c : 2 * (m + 1) + (2 * m + 1) + 1 = (4 * m + 2) + 2 := by omega
  have h4d : (3 + 1) * (m + 1) = (4 * m + 2) + 2 := by omega
  have h2m2 : 2 * (m + 1) = (2 * m) + 2 := by omega
  rw [h4b, h4a, h4c, h4d, h2m2, pow_succ]
  have hf41 : (Nat.factorial ((4 * m + 2) + 1) : ℝ) =
      (4 * (m : ℝ) + 3) * (Nat.factorial (4 * m + 2) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf42 : (Nat.factorial ((4 * m + 2) + 2) : ℝ) =
      (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 3) * (Nat.factorial (4 * m + 2) : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf21 : (Nat.factorial (2 * m + 1) : ℝ) =
      (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf22 : (Nat.factorial ((2 * m) + 2) : ℝ) =
      (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfm : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf42, hf41, hf22, hf21, hfm]
  have hne_f4 : (Nat.factorial (4 * m + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_f2 : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_fm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : 3 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hne3 : 3 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hne4 : 3 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hne5 : 4 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hne6 : 4 * (m : ℝ) + 4 ≠ 0 := by positivity
  have hne7 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hne8 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  rw [show 3 * ((m : ℝ) + 1) - 1 = 3 * (m : ℝ) + 2 by ring,
    show 3 * ((m : ℝ) + 1) - 2 = 3 * (m : ℝ) + 1 by ring]
  field_simp [hne_f4, hne_f2, hne_fm, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8]
  ring

/-! ### Section 3: Exact Exponential Convergence Rate of `binomDenom` -/

private lemma factorial_add_eq_prod (a b : ℕ) :
    (Nat.factorial (a + b) : ℝ) =
      (Nat.factorial a : ℝ) * ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ) + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [ih]
    ring

private lemma binomDenom_pos {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : 0 < binomDenom s n := by
  unfold binomDenom
  have h1 : n ≤ (s + 1) * n := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (s + 1) * n := Nat.mul_le_mul_right n (by omega)
  have h2 : n ≤ s * n := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ s * n := Nat.mul_le_mul_right n hs
  exact Nat.mul_pos (Nat.choose_pos h1) (Nat.choose_pos h2)

private lemma tendsto_binomDenom_ratio {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ => (binomDenom s (n + 1) : ℝ) / (binomDenom s n : ℝ))
      atTop (nhds (convBase s)) := by
  have hratio : ∀ n : ℕ, 1 ≤ n →
      (binomDenom s (n + 1) : ℝ) / (binomDenom s n : ℝ) =
        (∏ j ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ))) /
          (((1 + 1 / (n : ℝ)) ^ 2) *
            ∏ j ∈ Finset.range (s - 1), (((s - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ))) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [binomDenom_eq_fac hs (n + 1), binomDenom_eq_fac hs n]
    have hmul1 : (s + 1) * (n + 1) = (s + 1) * n + (s + 1) := by ring
    have hmul2 : (s - 1) * (n + 1) = (s - 1) * n + (s - 1) := by ring
    rw [hmul1, hmul2, factorial_add_eq_prod ((s + 1) * n) (s + 1),
      factorial_add_eq_prod ((s - 1) * n) (s - 1)]
    have hfn1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfn1]
    have hp1 : (∏ j ∈ Finset.range (s + 1), ((((s + 1) * n : ℕ) : ℝ) + (j : ℝ) + 1)) =
        (n : ℝ) ^ (s + 1) *
          ∏ j ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ)) := by
      have hpc : (n : ℝ) ^ (s + 1) = ∏ _j ∈ Finset.range (s + 1), (n : ℝ) := by
        simp [Finset.prod_const]
      rw [hpc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      field_simp [hn_ne]
      ring
    have hp2 : (∏ j ∈ Finset.range (s - 1), ((((s - 1) * n : ℕ) : ℝ) + (j : ℝ) + 1)) =
        (n : ℝ) ^ (s - 1) *
          ∏ j ∈ Finset.range (s - 1), (((s - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ)) := by
      have hpc : (n : ℝ) ^ (s - 1) = ∏ _j ∈ Finset.range (s - 1), (n : ℝ) := by
        simp [Finset.prod_const]
      rw [hpc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      field_simp [hn_ne]
      ring
    rw [hp1, hp2]
    have hpow : (n : ℝ) ^ (s + 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (s - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfs1_ne : (Nat.factorial ((s + 1) * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfsm1_ne : (Nat.factorial ((s - 1) * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_ne : (∏ j ∈ Finset.range (s - 1), (((s - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have : (0 : ℝ) < ((j : ℝ) + 1) / (n : ℝ) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (s - 1)]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1n_ne : 1 + 1 / (n : ℝ) ≠ 0 := by positivity
    rw [hpow]
    field_simp [hn_ne, hfn_ne, hfs1_ne, hfsm1_ne, hprod_ne, hn1_ne, h1n_ne]
  have hlim_num : Tendsto
      (fun n : ℕ => ∏ j ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ)))
      atTop (nhds (((s + 1 : ℕ) : ℝ) ^ (s + 1))) := by
    have h := tendsto_finsetProd (Finset.range (s + 1)) fun j _ =>
      (tendsto_const_nhds (x := ((s + 1 : ℕ) : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => ((j : ℝ) + 1) / (n : ℝ)) atTop (nhds 0))
    simpa [add_zero] using h
  have hlim_den : Tendsto
      (fun n : ℕ => ((1 + 1 / (n : ℝ)) ^ 2) *
        ∏ j ∈ Finset.range (s - 1), (((s - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ)))
      atTop (nhds (((s - 1 : ℕ) : ℝ) ^ (s - 1))) := by
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2) atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2
    have h2 : Tendsto
        (fun n : ℕ => ∏ j ∈ Finset.range (s - 1), (((s - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) / (n : ℝ)))
        atTop (nhds (((s - 1 : ℕ) : ℝ) ^ (s - 1))) := by
      have h := tendsto_finsetProd (Finset.range (s - 1)) fun j _ =>
        (tendsto_const_nhds (x := ((s - 1 : ℕ) : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ => ((j : ℝ) + 1) / (n : ℝ)) atTop (nhds 0))
      simpa [add_zero] using h
    simpa [one_mul] using h1.mul h2
  have hden_ne : (((s - 1 : ℕ) : ℝ) ^ (s - 1)) ≠ 0 := by
    by_cases hs1 : s = 1
    · subst hs1; simp
    · have : 0 < s - 1 := by omega
      positivity
  have hlim_div := hlim_num.div hlim_den hden_ne
  have hval : (((s + 1 : ℕ) : ℝ) ^ (s + 1)) / (((s - 1 : ℕ) : ℝ) ^ (s - 1)) = convBase s := by
    unfold convBase
    by_cases hs1 : s ≤ 1
    · have hse : s = 1 := by omega
      subst hse
      norm_num
    · rw [if_neg hs1, Nat.cast_add, Nat.cast_one, Nat.cast_sub hs, Nat.cast_one]
  rw [hval] at hlim_div
  refine hlim_div.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨1, fun n hn => (hratio n hn).symm⟩

private lemma tendsto_const_rpow_inv {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ => Real.log C * (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log C)
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log C * (n : ℝ)⁻¹)) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hinv
  exact hexp.congr fun n => (Real.rpow_def_of_pos hC _).symm

private lemma tendsto_rpow_inv_of_tendsto_ratio {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, 0 < a n) (hL : 0 < L)
    (hratio : Tendsto (fun n => a (n + 1) / a n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (a n) ^ ((n : ℝ)⁻¹)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (L / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hLlo : 0 < L - δ := by
    have : δ ≤ L / 2 := min_le_right _ _
    linarith
  have hLhi : 0 < L + δ := by linarith
  rcases Metric.tendsto_atTop.mp hratio δ hδ_pos with ⟨N, hN⟩
  have hbounds : ∀ n : ℕ, N ≤ n →
      a N * (L - δ) ^ (n - N) ≤ a n ∧ a n ≤ a N * (L + δ) ^ (n - N) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    simp only [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hN (N + d) (Nat.le_add_right N d)
      rw [Real.dist_eq, abs_lt] at hstep
      have hlo : L - δ ≤ a (N + d + 1) / a (N + d) := by linarith [hstep.1]
      have hhi : a (N + d + 1) / a (N + d) ≤ L + δ := by linarith [hstep.2]
      have ha_pos := ha (N + d)
      rw [le_div_iff₀ ha_pos] at hlo
      rw [div_le_iff₀ ha_pos] at hhi
      constructor
      · calc a N * (L - δ) ^ (d + 1) = (a N * (L - δ) ^ d) * (L - δ) := by rw [pow_succ]; ring
          _ ≤ a (N + d) * (L - δ) := mul_le_mul_of_nonneg_right ih.1 (le_of_lt hLlo)
          _ ≤ a (N + d + 1) := by linarith
      · calc a (N + d + 1) ≤ (L + δ) * a (N + d) := hhi
          _ ≤ (L + δ) * (a N * (L + δ) ^ d) := mul_le_mul_of_nonneg_left ih.2 (le_of_lt hLhi)
          _ = a N * (L + δ) ^ (d + 1) := by rw [pow_succ]; ring
  let c₁ : ℝ := a N / (L - δ) ^ N
  let c₂ : ℝ := a N / (L + δ) ^ N
  have hc₁ : 0 < c₁ := div_pos (ha N) (pow_pos hLlo N)
  have hc₂ : 0 < c₂ := div_pos (ha N) (pow_pos hLhi N)
  have hlim1 : Tendsto (fun n : ℕ => c₁ ^ ((n : ℝ)⁻¹) * (L - δ)) atTop (nhds (L - δ)) := by
    simpa [one_mul] using (tendsto_const_rpow_inv hc₁).mul_const (L - δ)
  have hlim2 : Tendsto (fun n : ℕ => c₂ ^ ((n : ℝ)⁻¹) * (L + δ)) atTop (nhds (L + δ)) := by
    simpa [one_mul] using (tendsto_const_rpow_inv hc₂).mul_const (L + δ)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rcases Metric.tendsto_atTop.mp hlim1 (ε - δ) (sub_pos.mpr hδ_lt) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hlim2 (ε - δ) (sub_pos.mpr hδ_lt) with ⟨N₂, hN₂⟩
  refine ⟨max (max N 1) (max N₁ N₂), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) (le_trans (le_max_left _ _) hn)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_trans (le_max_right _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hb := hbounds n hnN
  have hlo_eq : a N * (L - δ) ^ (n - N) = c₁ * (L - δ) ^ n := by
    dsimp [c₁]
    have hpow : (L - δ) ^ n = (L - δ) ^ (n - N) * (L - δ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [hpow]
    field_simp [ne_of_gt (pow_pos hLlo N)]
  have hhi_eq : a N * (L + δ) ^ (n - N) = c₂ * (L + δ) ^ n := by
    dsimp [c₂]
    have hpow : (L + δ) ^ n = (L + δ) ^ (n - N) * (L + δ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [hpow]
    field_simp [ne_of_gt (pow_pos hLhi N)]
  rw [hlo_eq] at hb
  rw [hhi_eq] at hb
  have hr_lo : c₁ ^ ((n : ℝ)⁻¹) * (L - δ) ≤ (a n) ^ ((n : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (by positivity) hb.1 (inv_nonneg.mpr (le_of_lt hn_pos))
    rw [Real.mul_rpow (le_of_lt hc₁) (pow_nonneg (le_of_lt hLlo) n),
      ← Real.rpow_natCast (L - δ) n, ← Real.rpow_mul (le_of_lt hLlo),
      mul_inv_cancel₀ (ne_of_gt hn_pos), Real.rpow_one] at h
    exact h
  have hr_hi : (a n) ^ ((n : ℝ)⁻¹) ≤ c₂ ^ ((n : ℝ)⁻¹) * (L + δ) := by
    have h := Real.rpow_le_rpow (le_of_lt (ha n)) hb.2 (inv_nonneg.mpr (le_of_lt hn_pos))
    rw [Real.mul_rpow (le_of_lt hc₂) (pow_nonneg (le_of_lt hLhi) n),
      ← Real.rpow_natCast (L + δ) n, ← Real.rpow_mul (le_of_lt hLhi),
      mul_inv_cancel₀ (ne_of_gt hn_pos), Real.rpow_one] at h
    exact h
  have h1 := hN₁ n hnN₁
  have h2 := hN₂ n hnN₂
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-! ### Section 4: Quadratic Envelope & Logarithmic Growth of `convBase` -/

private lemma convBase_pos (s : ℕ) : 0 < convBase s := by
  unfold convBase
  split_ifs with h
  · norm_num
  · have hs : 2 ≤ s := by omega
    have h1 : (0 : ℝ) < (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
      linarith
    positivity

private lemma convBase_eq_mul_pow {s : ℕ} (hs : 2 ≤ s) :
    convBase s = ((s + 1 : ℝ) ^ 2) * (1 + 2 / ((s : ℝ) - 1)) ^ (s - 1) := by
  unfold convBase
  rw [if_neg (by omega)]
  have hsm1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
    linarith
  have h1 : 1 + 2 / ((s : ℝ) - 1) = ((s : ℝ) + 1) / ((s : ℝ) - 1) := by
    field_simp [ne_of_gt hsm1]
    ring
  rw [h1, div_pow, show s + 1 = 2 + (s - 1) by omega, pow_add]
  ring

private lemma convBase_envelope {s : ℕ} (hs : 2 ≤ s) :
    3 * ((s + 1 : ℝ) ^ 2) ≤ convBase s ∧ convBase s < Real.exp 2 * ((s + 1 : ℝ) ^ 2) := by
  rw [convBase_eq_mul_pow hs]
  have hsm1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
    linarith
  have hsq_pos : (0 : ℝ) < (s + 1 : ℝ) ^ 2 := by positivity
  constructor
  · have hbern : 3 ≤ (1 + 2 / ((s : ℝ) - 1)) ^ (s - 1) := by
      have hb := one_add_mul_le_pow (a := 2 / ((s : ℝ) - 1))
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hsm1_pos]) (s - 1)
      have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, mul_div_cancel₀ _ (ne_of_gt hsm1_pos)] at hb
      linarith
    nlinarith
  · have hexp_lt : (1 + 2 / ((s : ℝ) - 1)) ^ (s - 1) < Real.exp 2 := by
      have h1 : 1 + 2 / ((s : ℝ) - 1) < Real.exp (2 / ((s : ℝ) - 1)) := by
        have := Real.add_one_lt_exp (show 2 / ((s : ℝ) - 1) ≠ 0 by positivity)
        linarith
      have hpow := pow_lt_pow_left₀ h1 (by positivity) (show s - 1 ≠ 0 by omega)
      rw [← Real.exp_nat_mul] at hpow
      have hcast : ((s - 1 : ℕ) : ℝ) * (2 / ((s : ℝ) - 1)) = 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ (ne_of_gt hsm1_pos)]
      rwa [hcast] at hpow
    nlinarith

private lemma tendsto_convBase_div_sq :
    Tendsto (fun s : ℕ => convBase s / ((s + 1 : ℝ) ^ 2)) atTop (nhds (Real.exp 2)) := by
  have hlog_lim : Tendsto (fun s : ℕ => ((s : ℝ) - 1) * Real.log (1 + 2 / ((s : ℝ) - 1)))
      atTop (nhds 2) := by
    have hlo : Tendsto (fun s : ℕ => 2 / (1 + 2 / ((s : ℝ) - 1))) atTop (nhds 2) := by
      have hsm1 : Tendsto (fun s : ℕ => (s : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 : Tendsto (fun s : ℕ => 2 / ((s : ℝ) - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsm1
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun s hs => ?_⟩
      have hsm1 : (0 : ℝ) < (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
        linarith
      let y : ℝ := 2 / ((s : ℝ) - 1)
      have hy : 0 < y := by positivity
      have hlog_ge : y / (1 + y) ≤ Real.log (1 + y) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1 + y)⁻¹ by positivity)
        rw [Real.log_inv] at h
        have halg : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [ne_of_gt (by linarith : 0 < 1 + y)]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hsm1)
      have hlhs : ((s : ℝ) - 1) * (y / (1 + y)) = 2 / (1 + y) := by
        dsimp [y]; field_simp [ne_of_gt hsm1, ne_of_gt (by linarith : 0 < 1 + 2 / ((s : ℝ) - 1))]
      linarith
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun s hs => ?_⟩
      have hsm1 : (0 : ℝ) < (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
        linarith
      have hlog_le : Real.log (1 + 2 / ((s : ℝ) - 1)) ≤ 2 / ((s : ℝ) - 1) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / ((s : ℝ) - 1) by positivity)
        linarith
      calc ((s : ℝ) - 1) * Real.log (1 + 2 / ((s : ℝ) - 1))
          ≤ ((s : ℝ) - 1) * (2 / ((s : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hsm1)
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hsm1)
  have hexp_lim : Tendsto (fun s : ℕ => Real.exp (((s : ℝ) - 1) * Real.log (1 + 2 / ((s : ℝ) - 1))))
      atTop (nhds (Real.exp 2)) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hlog_lim
  refine hexp_lim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨2, fun s hs => ?_⟩
  have hsm1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
    linarith
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [convBase_eq_mul_pow hs, mul_div_cancel_left₀ _ (by positivity),
    ← hcast, Real.exp_nat_mul, Real.exp_log (by positivity)]

private lemma tendsto_log_convBase_div_log :
    Tendsto (fun s : ℕ => Real.log (convBase s) / Real.log (s : ℝ)) atTop (nhds 2) := by
  have hlog_atTop : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ratio : Tendsto (fun s : ℕ => Real.log ((s : ℝ) + 1) / Real.log (s : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun s : ℕ => Real.log (1 + 1 / (s : ℝ)) / Real.log (s : ℝ)) atTop (nhds 0) := by
      have hnum : Tendsto (fun s : ℕ => Real.log (1 + 1 / (s : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun s : ℕ => 1 + 1 / (s : ℝ)) atTop (nhds 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      exact hnum.div_atTop hlog_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [add_zero] at h1
    refine h1.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨2, fun s hs => ?_⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (s : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs; linarith))
    have hmul : (s : ℝ) + 1 = (s : ℝ) * (1 + 1 / (s : ℝ)) := by field_simp [ne_of_gt hs_pos]
    rw [hmul, Real.log_mul (ne_of_gt hs_pos) (by positivity), add_div, div_self hlog_ne]
  have hlo : Tendsto (fun s : ℕ => (Real.log 3 + 2 * Real.log ((s : ℝ) + 1)) / Real.log (s : ℝ))
      atTop (nhds 2) := by
    have h1 : Tendsto (fun s : ℕ => Real.log 3 / Real.log (s : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h2 : Tendsto (fun s : ℕ => 2 * (Real.log ((s : ℝ) + 1) / Real.log (s : ℝ))) atTop (nhds 2) := by
      simpa using hlog_ratio.const_mul 2
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr fun s => by ring
  have hhi : Tendsto (fun s : ℕ => (2 + 2 * Real.log ((s : ℝ) + 1)) / Real.log (s : ℝ))
      atTop (nhds 2) := by
    have h1 : Tendsto (fun s : ℕ => (2 : ℝ) / Real.log (s : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h2 : Tendsto (fun s : ℕ => 2 * (Real.log ((s : ℝ) + 1) / Real.log (s : ℝ))) atTop (nhds 2) := by
      simpa using hlog_ratio.const_mul 2
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr fun s => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun s hs => ?_⟩
    have hlog_pos : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs; linarith)
    have henv := (convBase_envelope hs).1
    have hlog_le := Real.log_le_log (by positivity) henv
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
    push_cast at hlog_le
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun s hs => ?_⟩
    have hlog_pos : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs; linarith)
    have henv := (convBase_envelope hs).2
    have hlog_le := Real.log_le_log (convBase_pos s) (le_of_lt henv)
    rw [Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow] at hlog_le
    push_cast at hlog_le
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)

/-! ### Section 5: Asymptotic Complexity Degradation (`s / log B_s → +∞`) -/

private lemma tendsto_s_div_log_convBase :
    Tendsto (fun s : ℕ => (s : ℝ) / Real.log (convBase s)) atTop atTop := by
  have hlog_le_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (le_of_lt hx)]
    linarith
  have hrecip_zero : Tendsto (fun s : ℕ => Real.log (convBase s) / (s : ℝ)) atTop (nhds 0) := by
    have hupper : Tendsto (fun s : ℕ => (2 + 4 * Real.sqrt ((s : ℝ) + 1)) / (s : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun s : ℕ => (2 : ℝ) / (s : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun s : ℕ => 4 * Real.sqrt ((s : ℝ) + 1) / (s : ℝ)) atTop (nhds 0) := by
        have hsq_lim : Tendsto (fun s : ℕ => Real.sqrt (((s : ℝ) + 1) / ((s : ℝ) ^ 2))) atTop (nhds 0) := by
          have hinner : Tendsto (fun s : ℕ => ((s : ℝ) + 1) / ((s : ℝ) ^ 2)) atTop (nhds 0) := by
            have h0 : Tendsto (fun s : ℕ => 1 / (s : ℝ) + 1 / ((s : ℝ) ^ 2)) atTop (nhds 0) := by
              have ha : Tendsto (fun s : ℕ => (1 : ℝ) / (s : ℝ)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              have hb : Tendsto (fun s : ℕ => (1 : ℝ) / ((s : ℝ) ^ 2)) atTop (nhds 0) := by
                simpa [div_pow] using ha.pow 2
              simpa [add_zero] using ha.add hb
            refine h0.congr' ?_
            rw [Filter.EventuallyEq, Filter.eventually_atTop]
            refine ⟨1, fun s hs => ?_⟩
            have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hsne]
          simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hinner
        have h4 := hsq_lim.const_mul 4
        rw [mul_zero] at h4
        refine h4.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨1, fun s hs => ?_⟩
        have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hspos), mul_div_assoc]
      have hsum := h1.add h2
      rw [add_zero] at hsum
      exact hsum.congr fun s => by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun s hs => ?_⟩
      have hlog_pos : 0 < Real.log (convBase s) := by
        apply Real.log_pos
        have henv := (convBase_envelope hs).1
        have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
        nlinarith
      exact div_nonneg (le_of_lt hlog_pos) (Nat.cast_nonneg s)
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun s hs => ?_⟩
      have henv := (convBase_envelope hs).2
      have hlog_le := Real.log_le_log (convBase_pos s) (le_of_lt henv)
      rw [Real.log_mul (ne_of_gt (Real.exp_pos 2)) (by positivity), Real.log_exp, Real.log_pow] at hlog_le
      push_cast at hlog_le
      have hsq := hlog_le_sqrt ((s : ℝ) + 1) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg s)
  have hrecip_gt : Tendsto (fun s : ℕ => Real.log (convBase s) / (s : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hrecip_zero, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨2, fun s hs => ?_⟩
    have hlog_pos : 0 < Real.log (convBase s) := by
      apply Real.log_pos
      have henv := (convBase_envelope hs).1
      have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
      nlinarith
    exact div_pos hlog_pos (Nat.cast_pos.mpr (by omega))
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hrecip_gt
  refine hinv.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun s _ => ?_⟩
  dsimp only [Pi.inv_apply]
  rw [inv_div]

private lemma tendsto_deg_div_log_convBase :
    Tendsto (fun s : ℕ => (2 * ((s : ℝ) - 1)) / Real.log (convBase s)) atTop atTop := by
  have hfac : Tendsto (fun s : ℕ => 2 * (1 - 1 / (s : ℝ))) atTop (nhds 2) := by
    have h0 : Tendsto (fun s : ℕ => 1 / (s : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul 2
  have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hfac tendsto_s_div_log_convBase
  refine hprod.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun s hs => ?_⟩
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hsne]

theorem OMA.solution : type_of% @OMA.S_mo_259754.main := by
  refine ⟨⟨fun n hn k => wz_identity hn k, fun s _ => hasSum_wzAccelTerm s⟩,
    ⟨fun n hn => wzAccelTerm_one hn, fun n hn => wzAccelTerm_two hn, fun n hn => wzAccelTerm_three hn⟩,
    ⟨fun s hs => tendsto_binomDenom_ratio hs, fun s hs =>
      tendsto_rpow_inv_of_tendsto_ratio (fun n => Nat.cast_pos.mpr (binomDenom_pos hs n))
        (convBase_pos s) (tendsto_binomDenom_ratio hs)⟩,
    ⟨⟨by norm_num [convBase], by norm_num [convBase], by norm_num [convBase]⟩,
      fun s hs => convBase_envelope hs,
      tendsto_convBase_div_sq,
      tendsto_log_convBase_div_log⟩,
    ⟨tendsto_s_div_log_convBase, tendsto_deg_div_log_convBase⟩⟩
