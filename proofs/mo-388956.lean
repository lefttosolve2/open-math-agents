import OMAStatements.S_mo_388956

open OMA.S_mo_388956

theorem powsum_mod : (∑ a ∈ Finset.range 34511, a ^ 2678) % (34511 ^ 2) = 0 := by
  decide +kernel

theorem bern_norm_le (p : ℕ) [Fact p.Prime] :
    ∀ j : ℕ, j + 2 ≤ p → padicNorm p (bernoulli j) ≤ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h := sum_bernoulli (j + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h
    have hB : ((j + 1 : ℕ) : ℚ) * bernoulli j
        = (if j + 1 = 1 then (1 : ℚ) else 0)
          - ∑ i ∈ Finset.range j, ((j + 1).choose i : ℚ) * bernoulli i := by
      linarith
    have hunit : padicNorm p ((j + 1 : ℕ) : ℚ) = 1 := by
      rw [padicNorm.nat_eq_one_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)
    have hn : padicNorm p (bernoulli j) = padicNorm p (((j + 1 : ℕ) : ℚ) * bernoulli j) := by
      rw [padicNorm.mul, hunit, one_mul]
    rw [hn, hB]
    refine le_trans padicNorm.sub (max_le ?_ ?_)
    · split_ifs
      · simp
      · simp
    · refine padicNorm.sum_le' (fun i hi => ?_) zero_le_one
      rw [padicNorm.mul]
      have hi' : i < j := Finset.mem_range.1 hi
      have h1 := padicNorm.of_nat (p := p) ((j + 1).choose i)
      have h2 := ih i hi' (by omega)
      exact mul_le_one₀ h1 (padicNorm.nonneg _) h2

theorem num_dvd_of_norm_le (p : ℕ) [hp : Fact p.Prime] (x : ℚ)
    (h : padicNorm p x ≤ (p : ℚ)⁻¹) : (p : ℤ) ∣ x.num := by
  by_contra hn
  have h1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hn
  have hden0 : ((x.den : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast x.den_nz
  have h2 : 0 < padicNorm p ((x.den : ℕ) : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hden0))
  have h3 : padicNorm p ((x.den : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat _
  have hx : x = (x.num : ℚ) / ((x.den : ℕ) : ℚ) := (Rat.num_div_den x).symm
  have h4 : padicNorm p x = 1 / padicNorm p ((x.den : ℕ) : ℚ) := by
    conv_lhs => rw [hx]
    rw [padicNorm.div, h1]
  have h5 : 1 ≤ padicNorm p x := by
    rw [h4, le_div_iff₀ h2]
    simpa using h3
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  have h6 : (p : ℚ)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by linarith)]
    linarith
  linarith

theorem bern_norm_key (p k : ℕ) [hp : Fact p.Prime] (hk : k + 2 ≤ p)
    (hd : p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ k) :
    padicNorm p (bernoulli k) ≤ (p : ℚ)⁻¹ := by
  obtain ⟨c, hc⟩ := hd
  have hF := sum_range_pow p k
  have hS : (∑ a ∈ Finset.range p, (a : ℚ) ^ k) = ((p ^ 2 * c : ℕ) : ℚ) := by
    rw [← hc]; push_cast; rfl
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_range_succ] at hF
  have hmul : ((k : ℚ) + 1) * ((p ^ 2 * c : ℕ) : ℚ)
      = (∑ i ∈ Finset.range k, bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i))
        + bernoulli k * ((k + 1 : ℕ) : ℚ) * (p : ℚ) := by
    rw [← hS, hF]
    have : ∀ i ∈ Finset.range k, ((k : ℚ) + 1) *
        (bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i) / ((k : ℚ) + 1))
        = bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i) := by
      intro i _
      field_simp
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl this]
    have hlast : ((k : ℚ) + 1) *
        (bernoulli k * ((k + 1).choose k : ℚ) * (p : ℚ) ^ (k + 1 - k) / ((k : ℚ) + 1))
        = bernoulli k * ((k + 1 : ℕ) : ℚ) * (p : ℚ) := by
      rw [Nat.choose_succ_self_right]
      simp only [Nat.add_sub_cancel_left, pow_one]
      field_simp
    rw [hlast]
  have hp2 : (0 : ℚ) < (p : ℚ)⁻¹ := by
    have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hpn : padicNorm p (p : ℚ) = (p : ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime
  have hp2n : padicNorm p ((p ^ 2 : ℕ) : ℚ) = (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := by
    push_cast
    rw [sq, padicNorm.mul, hpn]
  have hunit : padicNorm p ((k + 1 : ℕ) : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
  have hR : padicNorm p (∑ i ∈ Finset.range k,
      bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i)) ≤ (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := by
    refine padicNorm.sum_le' (fun i hi => ?_) (by positivity)
    have hi' : i < k := Finset.mem_range.1 hi
    have hterm : bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i)
        = ((p ^ 2 : ℕ) : ℚ) * (bernoulli i * ((k + 1).choose i : ℚ)
          * ((p ^ (k - 1 - i) : ℕ) : ℚ)) := by
      have : k + 1 - i = 2 + (k - 1 - i) := by omega
      rw [this]
      push_cast
      ring
    rw [hterm, padicNorm.mul, hp2n]
    have hB := bern_norm_le p i (by omega)
    have hC := padicNorm.of_nat (p := p) ((k + 1).choose i)
    have hPp := padicNorm.of_nat (p := p) (p ^ (k - 1 - i))
    have hin : padicNorm p (bernoulli i * ((k + 1).choose i : ℚ)
        * ((p ^ (k - 1 - i) : ℕ) : ℚ)) ≤ 1 := by
      rw [padicNorm.mul, padicNorm.mul]
      exact mul_le_one₀ (mul_le_one₀ hB (padicNorm.nonneg _) hC) (padicNorm.nonneg _) hPp
    calc (p : ℚ)⁻¹ * (p : ℚ)⁻¹ * padicNorm p (bernoulli i * ((k + 1).choose i : ℚ)
        * ((p ^ (k - 1 - i) : ℕ) : ℚ)) ≤ (p : ℚ)⁻¹ * (p : ℚ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := mul_one _
  have hBeq : bernoulli k * ((k + 1 : ℕ) : ℚ) * (p : ℚ)
      = ((k : ℚ) + 1) * ((p ^ 2 * c : ℕ) : ℚ)
        - (∑ i ∈ Finset.range k, bernoulli i * ((k + 1).choose i : ℚ) * (p : ℚ) ^ (k + 1 - i)) := by
    linarith
  have hL : padicNorm p (((k : ℚ) + 1) * ((p ^ 2 * c : ℕ) : ℚ)) ≤ (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := by
    have hk' : ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hk', padicNorm.mul, hunit, one_mul]
    have : ((p ^ 2 * c : ℕ) : ℚ) = ((p ^ 2 : ℕ) : ℚ) * (c : ℚ) := by push_cast; rfl
    rw [this, padicNorm.mul, hp2n]
    have hc' := padicNorm.of_nat (p := p) c
    calc (p : ℚ)⁻¹ * (p : ℚ)⁻¹ * padicNorm p (c : ℚ) ≤ (p : ℚ)⁻¹ * (p : ℚ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hc' (by positivity)
      _ = (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := mul_one _
  have hfin : padicNorm p (bernoulli k * ((k + 1 : ℕ) : ℚ) * (p : ℚ))
      ≤ (p : ℚ)⁻¹ * (p : ℚ)⁻¹ := by
    rw [hBeq]
    exact le_trans padicNorm.sub (max_le hL hR)
  rw [padicNorm.mul, padicNorm.mul, hunit, hpn, mul_one] at hfin
  exact le_of_mul_le_mul_right hfin hp2

theorem OMA.solution : type_of% @OMA.S_mo_388956.main := by
  have hP : Nat.Prime 34511 := by norm_num
  have : Fact (Nat.Prime 34511) := ⟨hP⟩
  have hB : padicNorm 34511 (bernoulli 2678) ≤ ((34511 : ℕ) : ℚ)⁻¹ :=
    bern_norm_key 34511 2678 (by norm_num) (Nat.dvd_of_mod_eq_zero powsum_mod)
  have hnum : ((34511 : ℕ) : ℤ) ∣ (bernoulli 2678).num := num_dvd_of_norm_le 34511 _ hB
  have h2 : (34511 : ℤ) ∣ 2 ^ 5355 - 1 := by
    have hm : Nat.ModEq 34511 1 (2 ^ 5355) := by decide +kernel
    have := (Nat.modEq_iff_dvd.1 hm)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact this
  refine ⟨hP, by exact_mod_cast hnum, h2, ?_⟩
  intro k hk
  rcases hk with rfl | rfl
  · apply Dvd.dvd.mul_left
    have habs : padicNorm 34511 |bernoulli 2678| = padicNorm 34511 (bernoulli 2678) := by
      rcases abs_choice (bernoulli 2678) with h | h
      · rw [h]
      · rw [h, padicNorm.neg]
    have hu : padicNorm 34511 (2 * ((2678 : ℕ) : ℚ)) = 1 := by
      have : (2 * ((2678 : ℕ) : ℚ)) = ((2 * 2678 : ℕ) : ℚ) := by norm_num
      rw [this, padicNorm.nat_eq_one_iff]
      norm_num
    have hx : padicNorm 34511 (|bernoulli 2678| / (2 * ((2678 : ℕ) : ℚ))) ≤ ((34511 : ℕ) : ℚ)⁻¹ := by
      rw [padicNorm.div, habs, hu, div_one]
      exact hB
    exact_mod_cast num_dvd_of_norm_le 34511 _ hx
  · exact Dvd.dvd.mul_right (h2) _
