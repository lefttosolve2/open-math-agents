import OMAReductions.R_Erdos263_erdos_263_parts_i_R1

-- Credit: @Oceanswave
/-! Positivity, strict monotonicity, super-exponential tail bounds, and rational-exclusion bridge
(`Erdos263.erdos_263.parts.i.R1.H1`). -/

open Filter
open scoped Topology

private lemma two_pow_add_le_two_pow_add (M : ℕ) : ∀ k : ℕ, 2 ^ M + k ≤ 2 ^ (M + k)
  | 0 => le_rfl
  | k + 1 => by
    have ih := two_pow_add_le_two_pow_add M k
    have hpos : 1 ≤ 2 ^ (M + k) := Nat.one_le_two_pow
    have hpow : 2 ^ (M + (k + 1)) = 2 ^ (M + k) + 2 ^ (M + k) := by
      rw [show M + (k + 1) = (M + k) + 1 by omega, pow_succ]
      omega
    omega

private lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_half_pow : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem OMA.solution : OMA.R_Erdos263_erdos_263_parts_i_R1.H1 := by
  intro h2
  refine ⟨fun n => by positivity, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
  · rintro b ⟨hb_pos, hb_tend⟩
    have hsand : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        k * 2 ^ 2 ^ n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * 2 ^ 2 ^ n := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hev := Metric.tendsto_atTop.mp hb_tend (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq, abs_lt] at hdist
      have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos n
      have hlo : (k : ℝ) / ((k : ℝ) + 1) < ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ) := by
        have h1 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by field_simp; ring
        linarith
      have hhi : ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ) < ((k : ℝ) + 1) / (k : ℝ) := by
        have h1 : 1 + 1 / ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have h2' : 1 / ((k : ℝ) + 1) * (k : ℝ) ≤ 1 := by
            rw [one_div, inv_mul_le_iff₀ hkp1_pos]
            linarith
          linarith
        linarith
      have hleft_r : (k : ℝ) * ((2 ^ 2 ^ n : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * (b n : ℝ) := by
        rw [div_lt_div_iff₀ hbn_pos hk_pos] at hhi
        linarith
      have hright_r : (k : ℝ) * (b n : ℝ) ≤ ((k : ℝ) + 1) * ((2 ^ 2 ^ n : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ hkp1_pos hbn_pos] at hlo
        linarith
      constructor
      · exact_mod_cast hleft_r
      · exact_mod_cast hright_r
    -- Prove summability of 1 / b n using k = 1 sandwich
    obtain ⟨N1, hN1⟩ := hsand 1 le_rfl
    have hsum_shift : Summable (fun k : ℕ => (1 : ℝ) / (b (k + N1) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (summable_half_pow.mul_left (2 / ((2 ^ 2 ^ N1 : ℕ) : ℝ)))
      have hle := (hN1 (k + N1) (Nat.le_add_left N1 k)).1
      have hbn_pos : (0 : ℝ) < (b (k + N1) : ℝ) := by exact_mod_cast hb_pos (k + N1)
      have h2exp : 2 ^ N1 + k ≤ 2 ^ (N1 + k) := two_pow_add_le_two_pow_add N1 k
      have hpow_le : 2 ^ (2 ^ N1) * 2 ^ k ≤ 2 ^ 2 ^ (k + N1) := by
        rw [← pow_add, show k + N1 = N1 + k by omega]
        exact Nat.pow_le_pow_right (by norm_num) h2exp
      have hbn_ge : ((2 ^ (2 ^ N1) * 2 ^ k : ℕ) : ℝ) ≤ 2 * (b (k + N1) : ℝ) := by
        have : 2 ^ (2 ^ N1) * 2 ^ k ≤ 2 * b (k + N1) := by omega
        exact_mod_cast this
      have hpow_pos : (0 : ℝ) < ((2 ^ (2 ^ N1) * 2 ^ k : ℕ) : ℝ) := by positivity
      calc (1 : ℝ) / (b (k + N1) : ℝ)
          = 2 / (2 * (b (k + N1) : ℝ)) := by field_simp
        _ ≤ 2 / ((2 ^ (2 ^ N1) * 2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hpow_pos hbn_ge
        _ = (2 / ((2 ^ 2 ^ N1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k := by
            push_cast
            rw [one_div, inv_pow]
            field_simp
    have hsum : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)) :=
      (summable_nat_add_iff N1).mp hsum_shift
    set S : ℝ := ∑' n : ℕ, (1 : ℝ) / (b n : ℝ)
    have hS_pos : 0 < S := by
      have h0 : (1 : ℝ) / (b 0 : ℝ) ≤ S := hsum.le_tsum 0 (fun _ _ => by positivity)
      have h0pos : (0 : ℝ) < (1 : ℝ) / (b 0 : ℝ) := by
        have : (0 : ℝ) < (b 0 : ℝ) := by exact_mod_cast hb_pos 0
        positivity
      linarith
    rintro ⟨r, hr⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by rwa [hr]
    have hnum_pos : (0 : ℤ) < r.num := by
      rw [Rat.cast_def] at hr_pos
      have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
      have hnum_r : (0 : ℝ) < (r.num : ℝ) := (div_pos_iff_of_pos_right hden_pos).mp hr_pos
      exact_mod_cast hnum_r
    set p : ℕ := r.num.toNat
    set q : ℕ := r.den
    have hq1 : 1 ≤ q := r.den_pos
    have hpq_eq : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = S := by
      rw [← hr, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_def]
      congr 1
      have : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast this
    obtain ⟨M, hM_tail, hM_excl⟩ := h2 b hb_pos hsand p q hq1
    have hsplit := hsum.sum_add_tsum_nat_add M
    have hpref_cast : ((∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ) : ℚ) : ℝ) =
        ∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ) := by
      push_cast
      rfl
    have htail_sum : Summable (fun k : ℕ => (1 : ℝ) / (b (k + M) : ℝ)) :=
      (summable_nat_add_iff M).mpr hsum
    have htail_pos : (0 : ℝ) < ∑' k : ℕ, (1 : ℝ) / (b (k + M) : ℝ) := by
      have h0 := htail_sum.le_tsum 0 (fun _ _ => by positivity)
      have h0pos : (0 : ℝ) < (1 : ℝ) / (b (0 + M) : ℝ) := by
        have : (0 : ℝ) < (b (0 + M) : ℝ) := by exact_mod_cast hb_pos (0 + M)
        positivity
      linarith
    have htail_le : ∑' k : ℕ, (1 : ℝ) / (b (k + M) : ℝ) ≤ 4 / ((2 ^ 2 ^ M : ℕ) : ℝ) := by
      have hdom : Summable (fun k : ℕ => (2 / ((2 ^ 2 ^ M : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k) :=
        summable_half_pow.mul_left _
      have hle : ∑' k : ℕ, (1 : ℝ) / (b (k + M) : ℝ) ≤
          ∑' k : ℕ, (2 / ((2 ^ 2 ^ M : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k := by
        refine htail_sum.tsum_le_tsum (fun k => ?_) hdom
        have hleM := hM_tail (k + M) (Nat.le_add_left M k)
        have h2exp : 2 ^ M + k ≤ 2 ^ (M + k) := two_pow_add_le_two_pow_add M k
        have hpow_le : 2 ^ (2 ^ M) * 2 ^ k ≤ 2 ^ 2 ^ (k + M) := by
          rw [← pow_add, show k + M = M + k by omega]
          exact Nat.pow_le_pow_right (by norm_num) h2exp
        have hbn_ge : ((2 ^ (2 ^ M) * 2 ^ k : ℕ) : ℝ) ≤ 2 * (b (k + M) : ℝ) := by
          have : 2 ^ (2 ^ M) * 2 ^ k ≤ 2 * b (k + M) := by omega
          exact_mod_cast this
        have hpow_pos : (0 : ℝ) < ((2 ^ (2 ^ M) * 2 ^ k : ℕ) : ℝ) := by positivity
        have hbn_pos : (0 : ℝ) < (b (k + M) : ℝ) := by exact_mod_cast hb_pos (k + M)
        calc (1 : ℝ) / (b (k + M) : ℝ)
            = 2 / (2 * (b (k + M) : ℝ)) := by field_simp
          _ ≤ 2 / ((2 ^ (2 ^ M) * 2 ^ k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hpow_pos hbn_ge
          _ = (2 / ((2 ^ 2 ^ M : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k := by
              push_cast
              rw [one_div, inv_pow]
              field_simp
      rw [tsum_mul_left, tsum_half_pow] at hle
      exact hle.trans_eq (by ring)
    rcases hM_excl with hle | hgt
    · have hle_r : S ≤ ∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ) := by
        rw [← hpq_eq, ← hpref_cast]
        exact_mod_cast hle
      linarith
    · have hgt_r : (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)) + 4 / ((2 ^ 2 ^ M : ℕ) : ℝ) < S := by
        rw [← hpq_eq, ← hpref_cast]
        have : (((∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ)) + 4 / ((2 ^ 2 ^ M : ℕ) : ℚ) : ℚ) : ℝ) <
            (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by exact_mod_cast hgt
        push_cast at this ⊢
        exact this
      linarith
