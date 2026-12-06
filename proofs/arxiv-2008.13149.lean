import OMAStatements.S_arxiv_2008_13149

open Complex Finset

private lemma pow_two_pos (n : ℕ) : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  set M := 2 ^ (n - 1) with hM_def
  have h2n : 2 ^ n = 2 * M := by
    rw [hM_def, ← pow_succ']
    congr 1
    omega
  have hM_pos : 0 < M := Nat.two_pow_pos (n - 1)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have h2nC : (2 : ℂ) ^ n = 2 * (M : ℂ) := by exact_mod_cast h2n
  refine ⟨?_, ?_⟩
  · set q : ℂ := Complex.exp (Real.pi * Complex.I / 2 ^ n)
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have hq_pow : q ^ (2 ^ n) = -1 := by
      dsimp [q]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 ^ n : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n) = Real.pi * Complex.I := by
        have h2n_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
        push_cast
        field_simp
      rw [harg, Complex.exp_pi_mul_I]
    have hq_2M : q ^ (2 * M) = -1 := by rwa [← h2n]
    let ζ : ℕ → ℂ := fun k => q ^ (2 * k + 1)
    have hζ_ne : ∀ k, ζ k ≠ 0 := fun k => pow_ne_zero _ hq_ne
    have hζ_pow : ∀ k, ζ k ^ (2 ^ n) = -1 := by
      intro k
      dsimp [ζ]
      rw [← pow_mul, mul_comm (2 * k + 1) (2 ^ n), pow_mul, hq_pow]
      exact Odd.neg_one_pow (by exact ⟨k, by ring⟩)
    have hζ_inv_pow : ∀ k, (ζ k)⁻¹ ^ (2 ^ n) = -1 := by
      intro k
      rw [inv_pow, hζ_pow k, inv_neg, inv_one]
    have hζ_sub_ne : ∀ k, ζ k - (ζ k)⁻¹ ≠ 0 := by
      intro k h
      have hsq : (ζ k) ^ 2 = 1 := by
        have h' : ζ k = (ζ k)⁻¹ := sub_eq_zero.mp h
        calc (ζ k) ^ 2 = ζ k * ζ k := sq _
          _ = ζ k * (ζ k)⁻¹ := by nth_rw 2 [h']
          _ = 1 := mul_inv_cancel₀ (hζ_ne k)
      have harg : (ζ k) ^ 2 = Complex.exp (((2 * k + 1 : ℕ) : ℂ) / (M : ℂ) * (Real.pi * Complex.I)) := by
        dsimp [ζ, q]
        rw [← pow_mul, ← Complex.exp_nat_mul]
        congr 1
        rw [h2nC]
        push_cast
        field_simp
      rw [harg, Complex.exp_eq_one_iff] at hsq
      rcases hsq with ⟨m, hm⟩
      have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      have h1 : (((2 * k + 1 : ℕ) : ℂ) / (M : ℂ)) * (Real.pi * Complex.I) = ((2 * m : ℤ) : ℂ) * (Real.pi * Complex.I) := by
        rw [hm]
        push_cast
        ring
      have h2 := mul_right_cancel₀ hpiI h1
      have h3 : ((2 * k + 1 : ℕ) : ℂ) = ((2 * m : ℤ) : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp h2
      have h4 : (2 * k + 1 : ℤ) = 2 * m * (M : ℤ) := by exact_mod_cast h3
      have hodd : Odd (2 * k + 1 : ℤ) := ⟨(k : ℤ), by ring⟩
      have heven : Even (2 * m * (M : ℤ)) := ⟨m * (M : ℤ), by ring⟩
      rw [← h4] at heven
      exact Int.not_even_iff_odd.mpr hodd heven
    have hden1 : ∀ k, 1 - ζ k * z ≠ 0 := by
      intro k h
      have h1 : ζ k * z = 1 := (sub_eq_zero.mp h).symm
      have h2 : (ζ k * z) ^ (2 ^ n) = 1 := by rw [h1, one_pow]
      rw [mul_pow, hζ_pow k, neg_one_mul] at h2
      exact hz (neg_eq_iff_eq_neg.mp h2)
    have hden2 : ∀ k, 1 - (ζ k)⁻¹ * z ≠ 0 := by
      intro k h
      have h1 : (ζ k)⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
      have h2 : ((ζ k)⁻¹ * z) ^ (2 ^ n) = 1 := by rw [h1, one_pow]
      rw [mul_pow, hζ_inv_pow k, neg_one_mul] at h2
      exact hz (neg_eq_iff_eq_neg.mp h2)
    have hterm : ∀ k, (1 + z ^ (2 ^ n)) / ((1 - ζ k * z) * (1 - (ζ k)⁻¹ * z)) =
        ∑ r ∈ Finset.range (2 ^ n), ((ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) * z ^ r := by
      intro k
      have hd1 := hden1 k
      have hd2 := hden2 k
      have hsub := hζ_sub_ne k
      have hgs1 : (1 + z ^ (2 ^ n)) / (1 - ζ k * z) = ∑ r ∈ Finset.range (2 ^ n), (ζ k * z) ^ r := by
        have : 1 + z ^ (2 ^ n) = 1 - (ζ k * z) ^ (2 ^ n) := by
          rw [mul_pow, hζ_pow k, neg_one_mul, sub_neg_eq_add]
        rw [this, div_eq_iff hd1]
        calc 1 - (ζ k * z) ^ (2 ^ n)
            = -((ζ k * z) ^ (2 ^ n) - 1) := by ring
          _ = -((∑ r ∈ Finset.range (2 ^ n), (ζ k * z) ^ r) * (ζ k * z - 1)) := by rw [← geom_sum_mul]
          _ = (∑ r ∈ Finset.range (2 ^ n), (ζ k * z) ^ r) * (1 - ζ k * z) := by ring
      have hgs2 : (1 + z ^ (2 ^ n)) / (1 - (ζ k)⁻¹ * z) = ∑ r ∈ Finset.range (2 ^ n), ((ζ k)⁻¹ * z) ^ r := by
        have : 1 + z ^ (2 ^ n) = 1 - ((ζ k)⁻¹ * z) ^ (2 ^ n) := by
          rw [mul_pow, hζ_inv_pow k, neg_one_mul, sub_neg_eq_add]
        rw [this, div_eq_iff hd2]
        calc 1 - ((ζ k)⁻¹ * z) ^ (2 ^ n)
            = -(((ζ k)⁻¹ * z) ^ (2 ^ n) - 1) := by ring
          _ = -((∑ r ∈ Finset.range (2 ^ n), ((ζ k)⁻¹ * z) ^ r) * ((ζ k)⁻¹ * z - 1)) := by rw [← geom_sum_mul]
          _ = (∑ r ∈ Finset.range (2 ^ n), ((ζ k)⁻¹ * z) ^ r) * (1 - (ζ k)⁻¹ * z) := by ring
      have hpf : (ζ k - (ζ k)⁻¹) * ((1 + z ^ (2 ^ n)) / ((1 - ζ k * z) * (1 - (ζ k)⁻¹ * z))) =
          ζ k * ((1 + z ^ (2 ^ n)) / (1 - ζ k * z)) - (ζ k)⁻¹ * ((1 + z ^ (2 ^ n)) / (1 - (ζ k)⁻¹ * z)) := by
        rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', div_sub_div _ _ hd1 hd2]
        congr 1
        ring
      rw [hgs1, hgs2] at hpf
      have hpf2 : (ζ k - (ζ k)⁻¹) * ((1 + z ^ (2 ^ n)) / ((1 - ζ k * z) * (1 - (ζ k)⁻¹ * z))) =
          ∑ r ∈ Finset.range (2 ^ n), (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) * z ^ r := by
        rw [hpf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, mul_pow]
        ring
      have hpf3 : ∑ r ∈ Finset.range (2 ^ n), (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) * z ^ r =
          (ζ k - (ζ k)⁻¹) * ∑ r ∈ Finset.range (2 ^ n), ((ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) * z ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hsub]
      rw [hpf3] at hpf2
      exact mul_left_cancel₀ hsub hpf2
    -- Wait: let's compute ∑ k < M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)
    have hcoeff_odd : ∀ r, Odd r →
        ∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹) = 0 := by
      intro r hr
      have hrefl : ∀ k ∈ Finset.range M,
          (ζ (M - 1 - k) ^ (r + 1) - (ζ (M - 1 - k))⁻¹ ^ (r + 1)) / (ζ (M - 1 - k) - (ζ (M - 1 - k))⁻¹) =
          - ((ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hζ_refl : ζ (M - 1 - k) = - (ζ k)⁻¹ := by
          dsimp [ζ]
          have hexp : 2 * (M - 1 - k) + 1 + (2 * k + 1) = 2 * M := by omega
          have hmul : q ^ (2 * (M - 1 - k) + 1) * q ^ (2 * k + 1) = -1 := by
            rw [← pow_add, hexp, hq_2M]
          rw [eq_neg_iff_add_eq_zero]
          have hnz : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq_ne
          apply mul_right_cancel₀ hnz
          linear_combination hmul + mul_inv_cancel₀ hnz
        rw [hζ_refl]
        have heven : Even (r + 1) := hr.add_one
        rw [inv_neg, inv_inv, heven.neg_pow, heven.neg_pow]
        ring
      have hsum_refl := Finset.sum_range_reflect (fun k => (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) M
      have hsum_neg : ∑ k ∈ Finset.range M, (ζ (M - 1 - k) ^ (r + 1) - (ζ (M - 1 - k))⁻¹ ^ (r + 1)) / (ζ (M - 1 - k) - (ζ (M - 1 - k))⁻¹) =
          - ∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hrefl
      rw [hsum_refl] at hsum_neg
      have h2 : (2 : ℂ) * ∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹) = 0 := by
        calc (2 : ℂ) * ∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)
            = (∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) +
              (∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) := two_mul _
          _ = (∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) +
              (- ∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) := by
              nth_rw 2 [hsum_neg]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hcoeff_even : ∀ j, j < M →
        ∑ k ∈ Finset.range M, (ζ k ^ (2 * j + 1) - (ζ k)⁻¹ ^ (2 * j + 1)) / (ζ k - (ζ k)⁻¹) = (M : ℂ) := by
      intro j hj
      have hsplit : ∀ k, (ζ k ^ (2 * j + 1) - (ζ k)⁻¹ ^ (2 * j + 1)) / (ζ k - (ζ k)⁻¹) =
          ∑ s ∈ Finset.range (2 * j + 1), (ζ k) ^ ((2 * j : ℤ) - 2 * (s : ℤ)) := by
        intro k
        rw [div_eq_iff (hζ_sub_ne k)]
        rw [Finset.sum_mul]
        -- telescoping sum
        have htel : ∀ s ∈ Finset.range (2 * j + 1),
            (ζ k) ^ ((2 * j : ℤ) - 2 * (s : ℤ)) * (ζ k - (ζ k)⁻¹) =
            (ζ k) ^ ((2 * j + 1 : ℤ) - 2 * (s : ℤ)) - (ζ k) ^ ((2 * j + 1 : ℤ) - 2 * ((s + 1 : ℕ) : ℤ)) := by
          intro s _
          have hk_ne := hζ_ne k
          rw [mul_sub, ← zpow_add_one₀ hk_ne, ← zpow_neg_one (ζ k), ← zpow_add₀ hk_ne]
          congr 2 <;> omega
        rw [Finset.sum_congr rfl htel, Finset.sum_range_sub' (fun s => (ζ k) ^ ((2 * j + 1 : ℤ) - 2 * (s : ℤ))) (2 * j + 1)]
        simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [show (2 * (j : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
        rw [show ((2 * j + 1 : ℕ) : ℤ) - 2 * (((2 * j : ℕ) : ℤ) + 1) = -((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
        rw [zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      have hinner : ∀ s ∈ Finset.range (2 * j + 1),
          ∑ k ∈ Finset.range M, (ζ k) ^ ((2 * j : ℤ) - 2 * (s : ℤ)) = if s = j then (M : ℂ) else 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        split_ifs with hsj
        · subst hsj
          simp [sub_self, zpow_zero]
        · set m : ℤ := (j : ℤ) - (s : ℤ)
          have hm_ne : m ≠ 0 := by omega
          have hm_abs : m.natAbs < M := by omega
          have hexp : ∀ k, (ζ k) ^ ((2 * j : ℤ) - 2 * (s : ℤ)) = q ^ (2 * m) * (q ^ (4 * m)) ^ k := by
            intro k
            dsimp [ζ]
            rw [show (2 * j : ℤ) - 2 * (s : ℤ) = 2 * m by omega]
            rw [← zpow_natCast q (2 * k + 1), ← zpow_mul, ← zpow_natCast (q ^ (4 * m)) k, ← zpow_mul]
            rw [← zpow_add₀ hq_ne]
            congr 1
            push_cast
            ring
          simp_rw [hexp, ← Finset.mul_sum]
          have hq4m_ne : q ^ (4 * m) ≠ 1 := by
            intro h1
            have harg : q ^ (4 * m) = Complex.exp ((2 * m : ℂ) / (M : ℂ) * (Real.pi * Complex.I)) := by
              dsimp [q]
              rw [← Complex.exp_int_mul]
              congr 1
              rw [h2nC]
              push_cast
              field_simp
              try ring
            rw [harg, Complex.exp_eq_one_iff] at h1
            rcases h1 with ⟨t, ht⟩
            have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
            have h2 : (2 * m : ℂ) / (M : ℂ) = (2 * t : ℂ) := by
              apply mul_right_cancel₀ hpiI
              rw [ht]
              push_cast
              ring
            have h3 : (2 * m : ℂ) = (2 * t : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp h2
            have h4 : 2 * m = 2 * t * (M : ℤ) := by exact_mod_cast h3
            have h5 : (M : ℤ) ∣ m := ⟨t, by linarith⟩
            have h6 : M ∣ m.natAbs := Int.natCast_dvd.mp h5
            have h7 := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne) h6
            exact (Nat.not_le.mpr hm_abs) h7
          have hsum_geom : ∑ k ∈ Finset.range M, (q ^ (4 * m)) ^ k = 0 := by
            have hgs := geom_sum_mul (q ^ (4 * m)) M
            have hpowM : (q ^ (4 * m)) ^ M = 1 := by
              rw [← zpow_natCast, ← zpow_mul, show 4 * m * (M : ℤ) = ((2 * M : ℕ) : ℤ) * (2 * m) by push_cast; ring]
              rw [zpow_mul, zpow_natCast, hq_2M, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
            rw [hpowM, sub_self] at hgs
            exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hq4m_ne)
          rw [hsum_geom, mul_zero]
      rw [Finset.sum_congr rfl hinner]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr (by omega : j < 2 * j + 1)]
    have hsum_swap : ∑ k ∈ Finset.range M, (1 + z ^ (2 ^ n)) / ((1 - ζ k * z) * (1 - (ζ k)⁻¹ * z)) =
        ∑ r ∈ Finset.range (2 ^ n),
          (∑ k ∈ Finset.range M, (ζ k ^ (r + 1) - (ζ k)⁻¹ ^ (r + 1)) / (ζ k - (ζ k)⁻¹)) * z ^ r := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
    rw [hsum_swap, h2n]
    have hsplit_2M : ∀ (f : ℕ → ℂ) (K : ℕ),
        ∑ r ∈ Finset.range (2 * K), f r = ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1)) := by
      intro f K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    rw [hsplit_2M]
    have heval : ∑ j ∈ Finset.range M,
        ((∑ k ∈ Finset.range M, (ζ k ^ (2 * j + 1) - (ζ k)⁻¹ ^ (2 * j + 1)) / (ζ k - (ζ k)⁻¹)) * z ^ (2 * j) +
         (∑ k ∈ Finset.range M, (ζ k ^ (2 * j + 1 + 1) - (ζ k)⁻¹ ^ (2 * j + 1 + 1)) / (ζ k - (ζ k)⁻¹)) * z ^ (2 * j + 1)) =
        ∑ j ∈ Finset.range M, (M : ℂ) * z ^ (2 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hcoeff_even j hj, hcoeff_odd (2 * j + 1) ⟨j, rfl⟩, zero_mul, add_zero]
    rw [heval, ← Finset.mul_sum]
    have hM_eq : (2 : ℂ) ^ (n - 1) = (M : ℂ) := by exact_mod_cast hM_def.symm
    rw [hM_eq, ← mul_assoc, one_div_mul_cancel hM_ne, one_mul]
  · intro hz2
    have hgs : (∑ j ∈ Finset.range M, z ^ (2 * j)) * (z ^ 2 - 1) = (z ^ 2) ^ M - 1 := by
      have hsum : ∑ j ∈ Finset.range M, z ^ (2 * j) = ∑ j ∈ Finset.range M, (z ^ 2) ^ j :=
        Finset.sum_congr rfl fun j _ => pow_mul z 2 j
      rw [hsum]
      exact geom_sum_mul (z ^ 2) M
    have h1 : 1 - z ^ (2 ^ n) = -( (z ^ 2) ^ M - 1 ) := by
      rw [h2n, pow_mul]
      ring
    have h2 : 1 - z ^ 2 = -(z ^ 2 - 1) := by ring
    rw [h1, h2, neg_div_neg_eq, div_eq_iff (sub_ne_zero.mpr hz2)]
    exact hgs.symm
