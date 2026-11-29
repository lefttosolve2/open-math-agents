import OMAReductions.R_Erdos887_erdos_887_parts_ii_R1

-- Credit: @Oceanswave
/-! Polynomial difference-of-squares `(d ^ 2 - n) ^ 4 < M * n ^ 3` bridge eliminating
`Real.sqrt`, `rpow`, `floor`, and `ceil` (`Erdos887.erdos_887.parts.ii.R1.H1`). -/

open Filter Finset Real

theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨K, fun C hC => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := hC.trans hm
    have : 0 < m := by exact_mod_cast this
    omega
  let M := (3 * m) ^ 4 + 1
  obtain ⟨N, hN⟩ := hK M (by dsimp [M]; omega)
  rw [eventually_atTop]
  refine ⟨max N (m ^ 4 + 1), fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnm4 : m ^ 4 + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsub :
      (Finset.Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter (fun d => d ∣ n) ⊆
      (n.divisors).filter (fun d => n < d ^ 2 ∧ (d ^ 2 - n) ^ 4 < M * n ^ 3) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Ioo] at hd
    obtain ⟨⟨hd_lo, hd_hi⟩, hd_dvd⟩ := hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hsqrt_lt_d : √(n : ℝ) < (d : ℝ) := by
      have h1 : (⌊√(n : ℝ)⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_lo
      have h2 := Nat.lt_floor_add_one (√(n : ℝ))
      linarith
    have hn_lt_d2 : n < d ^ 2 := by
      have hsq : (√(n : ℝ)) ^ 2 < (d : ℝ) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      rw [Real.sq_sqrt hn_r.le] at hsq
      exact_mod_cast hsq
    have hd_lt_rhs : (d : ℝ) < √(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      by_contra hge
      push Not at hge
      have hle_ceil : ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ ≤ d :=
        Nat.ceil_le.mpr hge
      omega
    have hq_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_r _
    have hq_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_r.le]
      norm_num
    have hq_four : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r.le]
      norm_num
    have hm_le_q : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hm4_r : (m : ℝ) ^ 4 ≤ (n : ℝ) := by
        exact_mod_cast (show m ^ 4 ≤ n by omega)
      have h1 : (m : ℝ) ^ 4 ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by rw [hq_four]; exact hm4_r
      by_contra hgt
      push Not at hgt
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (m : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hgt hq_pos.le (by omega)
      linarith
    have hC_lt_q : C < (n : ℝ) ^ ((1 : ℝ) / 4) := lt_of_lt_of_le hm hm_le_q
    have hdiff_lt : (d : ℝ) - √(n : ℝ) < (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      nlinarith
    have hsum_lt : (d : ℝ) + √(n : ℝ) < 3 * √(n : ℝ) := by
      have hC_q_le : C * (n : ℝ) ^ ((1 : ℝ) / 4) < √(n : ℝ) := by
        rw [← hq_sq, sq]
        exact mul_lt_mul_of_pos_right hC_lt_q hq_pos
      linarith
    have hdiff_nn : 0 ≤ (d : ℝ) - √(n : ℝ) := le_of_lt (by linarith)
    have hsum_pos : 0 < (d : ℝ) + √(n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    have hprod_lt : (d : ℝ) ^ 2 - (n : ℝ) < 3 * (m : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 4) * √(n : ℝ)) := by
      have hsq_eq : (d : ℝ) ^ 2 - (n : ℝ) = ((d : ℝ) - √(n : ℝ)) * ((d : ℝ) + √(n : ℝ)) := by
        have := Real.sq_sqrt hn_r.le
        nlinarith
      rw [hsq_eq]
      have hmul := mul_lt_mul'' hdiff_lt hsum_lt hdiff_nn hsum_pos.le
      linarith
    have hprod_nn : 0 ≤ (d : ℝ) ^ 2 - (n : ℝ) := by
      have : (n : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hn_lt_d2
      linarith
    have hpow4 : ((d : ℝ) ^ 2 - (n : ℝ)) ^ 4 < (3 * (m : ℝ)) ^ 4 * (n : ℝ) ^ 3 := by
      have h1 := pow_lt_pow_left₀ hprod_lt hprod_nn (show 4 ≠ 0 by omega)
      have hrhs_eq : (3 * (m : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 4) * √(n : ℝ))) ^ 4 =
          (3 * (m : ℝ)) ^ 4 * (n : ℝ) ^ 3 := by
        rw [mul_pow, mul_pow, mul_pow, hq_four]
        have hsqrt4 : (√(n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
          calc (√(n : ℝ)) ^ 4 = ((√(n : ℝ)) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_r.le]
        rw [hsqrt4]
        ring
      rwa [hrhs_eq] at h1
    have hnat4 : (d ^ 2 - n) ^ 4 < M * n ^ 3 := by
      have hcast : (((d ^ 2 - n) ^ 4 : ℕ) : ℝ) < (((3 * m) ^ 4 * n ^ 3 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (le_of_lt hn_lt_d2)]
        exact hpow4
      have hlt' : (d ^ 2 - n) ^ 4 < (3 * m) ^ 4 * n ^ 3 := by exact_mod_cast hcast
      have hMle : (3 * m) ^ 4 * n ^ 3 ≤ M * n ^ 3 :=
        Nat.mul_le_mul_right (n ^ 3) (by dsimp [M]; omega)
      exact lt_of_lt_of_le hlt' hMle
    exact ⟨⟨hd_dvd, hn_pos.ne'⟩, hn_lt_d2, hnat4⟩
  exact (Finset.card_le_card hsub).trans (hN n hnN)
