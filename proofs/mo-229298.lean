import OMAStatements.S_mo_229298

open OMA.S_mo_229298

theorem OMA.solution : type_of% @OMA.S_mo_229298.main := by
  intro C hC M
  let k : ℕ := max (M + 1) (Nat.ceil (2 * C) + 4)
  have hk4 : 4 ≤ k := le_trans (by omega) (le_max_right _ _)
  have hk_gt_M : M < k := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
  have hk_gt_2C : 2 * C < (k : ℝ) := by
    have h1 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 * C) + 4 ≤ k := le_max_right _ _
    have h3 : (Nat.ceil (2 * C) : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  let N : ℕ := k ^ 4
  have hN_pos : 0 < N := by positivity
  have hN_gt_M : N > M := by
    have hk_le : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  let a : ℝ := 1 / (N : ℝ) ^ 3
  have ha_pos : 0 < a := by positivity
  have haN2 : a * (N : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hne : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
    have hEq : a * (N : ℝ) ^ 2 = 1 / (N : ℝ) := by
      dsimp only [a]; field_simp [hne]
    rw [hEq, div_le_iff₀ hN_real_pos]
    nlinarith
  let S : Finset (ℤ × ℤ) := (Finset.range (N + 1)).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))
  have hS_card : S.card = N + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (N + 1)
    · intro i j h
      exact Int.ofNat.inj (congrArg Prod.fst h)
  have hS_pts : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) ∧
      ∃ x ∈ Set.Icc (0 : ℝ) (N : ℝ),
        ((p.1 : ℝ) - x) ^ 2 + ((p.2 : ℝ) - a * x ^ 2) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine ⟨Int.natCast_nonneg i, Int.ofNat_le.mpr hi_le, le_rfl, Int.natCast_nonneg N,
      (i : ℝ), ⟨Nat.cast_nonneg i, Nat.cast_le.mpr hi_le⟩, ?_⟩
    simp only [Int.cast_natCast, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      Int.cast_zero, zero_sub, neg_sq]
    have hi_real : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi_le
    have hi2 : (i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hmul : a * (i : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
      have h1 : a * (i : ℝ) ^ 2 ≤ a * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hi2 (le_of_lt ha_pos)
      have hne : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
      have h2 : a * (N : ℝ) ^ 2 = 1 / (N : ℝ) := by dsimp only [a]; field_simp [hne]
      linarith
    have hnonneg : 0 ≤ a * (i : ℝ) ^ 2 := by positivity
    nlinarith
  have hlen : length a N ≤ 3 * (N : ℝ) := by
    dsimp only [length]
    have hbound : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), Real.sqrt (1 + (2 * a * x) ^ 2) ≤ 3 := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hxN : x ≤ (N : ℝ) := hx.2
      have h2ax : 2 * a * x ≤ 2 := by
        have h1 : 2 * a * x ≤ 2 * a * (N : ℝ) := by nlinarith
        have hne : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
        have h2 : 2 * a * (N : ℝ) = 2 / (N : ℝ) ^ 2 := by dsimp only [a]; field_simp [hne]
        have h3 : 2 / (N : ℝ) ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have h2ax_nonneg : 0 ≤ 2 * a * x := by positivity
      have hsq : 1 + (2 * a * x) ^ 2 ≤ 3 ^ 2 := by nlinarith
      calc Real.sqrt (1 + (2 * a * x) ^ 2) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hint1 : IntervalIntegrable (fun x => Real.sqrt (1 + (2 * a * x) ^ 2)) MeasureTheory.volume 0 (N : ℝ) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (N : ℝ))
    have hint2 : IntervalIntegrable (fun _ : ℝ => (3 : ℝ)) MeasureTheory.volume 0 (N : ℝ) :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (Nat.cast_nonneg N) hint1 hint2 hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hlen_div : length a N / (N : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hN_real_pos]
    linarith
  have hrpow : (N : ℝ) ^ ((3 : ℝ) / 4) = (k : ℝ) ^ 3 := by
    have hNk : (N : ℝ) = (k : ℝ) ^ (4 : ℕ) := by exact_mod_cast rfl
    rw [hNk, ← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hk3 : (3 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hfinal : C * ((N : ℝ) ^ (3 / 4 : ℝ) + length a N / (N : ℝ)) < (S.card : ℝ) := by
    rw [hrpow, hS_card]
    have hN_cast : ((N + 1 : ℕ) : ℝ) = (k : ℝ) ^ 4 + 1 := by
      push_cast [N]; ring
    rw [hN_cast]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 : C * ((k : ℝ) ^ 3 + length a N / (N : ℝ)) ≤ C * (2 * (k : ℝ) ^ 3) := by nlinarith
    have h2 : C * (2 * (k : ℝ) ^ 3) < (k : ℝ) * (k : ℝ) ^ 3 := by nlinarith [pow_pos hk_pos 3]
    nlinarith
  exact ⟨N, hN_gt_M, hN_pos, a, ha_pos, haN2, S, hS_pts, hfinal⟩
