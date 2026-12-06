import OMAStatements.S_arxiv_2504_21204

open OMA.S_arxiv_2504_21204
open scoped BigOperators
open Finset

private lemma root_four_eq_I : root 4 = Complex.I := by
  unfold root
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma root_15_pow : root 15 ^ 15 = 1 := by
  unfold root
  rw [← Complex.exp_nat_mul]
  have h : ((15 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((15 : ℕ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma root_15_pow_ne_one {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 15) :
    root 15 ^ q ≠ 1 := by
  unfold root
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have h1 : ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((15 : ℕ) : ℂ))) =
      (((q : ℝ) / 15 : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h1] at hk
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (((q : ℝ) / 15 : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi hk
  have h3 : (q : ℝ) / 15 = (k : ℝ) := by exact_mod_cast h2
  have h4 : (0 : ℝ) < (k : ℝ) := by
    rw [← h3]
    positivity
  have h5 : (k : ℝ) < 1 := by
    rw [← h3]
    rw [div_lt_one (by norm_num)]
    exact_mod_cast hq2
  have hk1 : (0 : ℤ) < k := by exact_mod_cast h4
  have hk2 : k < 1 := by exact_mod_cast h5
  omega

private lemma pair_ne_zero_of_pow15 {z : ℂ} (hz : z ^ 15 = 1) {q : ℕ}
    (_hq : z ^ q ≠ 1) : pair z q ≠ 0 := by
  unfold pair
  intro h
  have hzq : z ^ q ≠ 0 := by
    intro h0
    have : z ^ 15 = 0 := by
      have h15 : (15 : ℕ) = 1 + 14 := rfl
      have : z ≠ 0 := fun hz0 => by rw [hz0] at hz; norm_num at hz
      exact pow_ne_zero q this h0 |>.elim
    rw [hz] at this
    norm_num at this
  have h2 : (z ^ q) ^ 2 = -1 := by
    have : z ^ q + (z ^ q)⁻¹ = 0 := h
    have hmul := congr_arg (· * z ^ q) this
    simp only [add_mul, inv_mul_cancel₀ hzq, zero_mul] at hmul
    linear_combination hmul
  have h15 : (z ^ q) ^ 15 = ((z ^ q) ^ 2) ^ 7 * z ^ q := by ring
  rw [h2] at h15
  have h15' : (z ^ q) ^ 15 = 1 := by
    rw [← pow_mul, mul_comm q 15, pow_mul, hz, one_pow]
  rw [h15'] at h15
  have hneg : z ^ q = -1 := by linear_combination h15
  rw [hneg] at h2
  norm_num at h2

private lemma pair_ne_two_of_ne_one {z : ℂ} {q : ℕ} (hzq : z ^ q ≠ 0) (hq : z ^ q ≠ 1) :
    pair z q ≠ 2 := by
  unfold pair
  intro h
  have hmul := congr_arg (· * z ^ q) h
  rw [add_mul, inv_mul_cancel₀ hzq] at hmul
  have hsq : (z ^ q - 1) ^ 2 = 0 := by linear_combination hmul
  exact hq (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma pair_ne_neg_two_of_pow15 {z : ℂ} (hz : z ^ 15 = 1) {q : ℕ} (hzq : z ^ q ≠ 0) :
    pair z q ≠ -2 := by
  unfold pair
  intro h
  have hmul := congr_arg (· * z ^ q) h
  rw [add_mul, inv_mul_cancel₀ hzq] at hmul
  have hsq : (z ^ q + 1) ^ 2 = 0 := by linear_combination hmul
  have hneg : z ^ q = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
  have h15 : (z ^ q) ^ 15 = 1 := by
    rw [← pow_mul, mul_comm q 15, pow_mul, hz, one_pow]
  rw [hneg] at h15
  norm_num at h15

private lemma mixedTerm_diff_eq {t₁ t₂ q : ℕ} (ht₁ : t₁ % 2 = 0) (ht₂ : t₂ % 2 = 0)
    (hq1 : 1 ≤ q) (hq2 : q < 15) :
    mixedTerm 2 7 t₁ 0 q - mixedTerm 2 7 t₂ 0 q =
      (pair (root 15) (t₁ * q) - pair (root 15) (t₂ * q)) *
        (8 / (pair (root 15) q * (4 - pair (root 15) q ^ 2))) := by
  unfold mixedTerm
  have hr4 : root (2 ^ 2) = Complex.I := by
    norm_num [root_four_eq_I]
  have hr15 : (2 * 7 + 1 : ℕ) = 15 := rfl
  rw [hr4, hr15]
  have h_even_t : ∀ t l : ℕ, t % 2 = 0 → (-1 : ℂ) ^ (t * l) = 1 := by
    intro t l ht
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero ht
    rw [mul_assoc, pow_mul]
    norm_num
  have hsum : ∀ t : ℕ, t % 2 = 0 →
      (∑ l ∈ range (2 ^ 2),
        ((-1 : ℂ) ^ (t * l) * Complex.I ^ (l * 0) * pair (root 15) (t * q) - 2) /
          (pair Complex.I l - (-1 : ℂ) ^ l * pair (root 15) q)) =
      (pair (root 15) (t * q) - 2) *
        (1 / (2 - pair (root 15) q) + 1 / pair (root 15) q +
          1 / (-2 - pair (root 15) q) + 1 / pair (root 15) q) := by
    intro t ht
    have h4 : (2 ^ 2 : ℕ) = 4 := rfl
    rw [h4, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    have h_even_t1 : (-1 : ℂ) ^ t = 1 := by simpa using h_even_t t 1 ht
    simp only [zero_add, mul_zero, pow_zero, mul_one, pow_one, h_even_t t _ ht, h_even_t1, one_mul]
    have hp0 : pair Complex.I 0 = 2 := by simp [pair]; norm_num
    have hp1 : pair Complex.I 1 = 0 := by simp [pair]
    have hp2 : pair Complex.I 2 = -2 := by simp [pair]; norm_num
    have hp3 : pair Complex.I 3 = 0 := by
      simp only [pair]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = (-1) * Complex.I := by rw [Complex.I_sq]
          _ = -Complex.I := by ring
      rw [hI3]
      simp
    rw [hp0, hp1, hp2, hp3]
    norm_num
    ring
  rw [hsum t₁ ht₁, hsum t₂ ht₂]
  set x := pair (root 15) q
  have hz15 : root 15 ^ 15 = 1 := root_15_pow
  have hz_ne : root 15 ≠ 0 := by unfold root; exact Complex.exp_ne_zero _
  have hzq_ne : root 15 ^ q ≠ 0 := pow_ne_zero q hz_ne
  have hzq1 : root 15 ^ q ≠ 1 := root_15_pow_ne_one hq1 hq2
  have hx0 : x ≠ 0 := pair_ne_zero_of_pow15 hz15 hzq1
  have hx2 : 2 - x ≠ 0 := sub_ne_zero.mpr (pair_ne_two_of_ne_one hzq_ne hzq1).symm
  have hx2' : -2 - x ≠ 0 := by
    intro h
    have : x = -2 := by linear_combination -h
    exact pair_ne_neg_two_of_pow15 hz15 hzq_ne this
  have hx4 : 4 - x ^ 2 ≠ 0 := by
    have : 4 - x ^ 2 = (2 - x) * (-(-2 - x)) := by ring
    rw [this]
    exact mul_ne_zero hx2 (neg_ne_zero.mpr hx2')
  field_simp [hx0, hx2, hx2', hx4]
  ring

private lemma pair_pow15_mod {j k : ℕ} (h : (j + k) % 15 = 0 ∨ j % 15 = k % 15) :
    pair (root 15) j = pair (root 15) k := by
  have hz15 : root 15 ^ 15 = 1 := root_15_pow
  have hz_ne : root 15 ≠ 0 := by unfold root; exact Complex.exp_ne_zero _
  have hpow : ∀ n : ℕ, root 15 ^ n = root 15 ^ (n % 15) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 15]
    rw [pow_add, pow_mul, hz15, one_pow, one_mul]
  rcases h with hsum | hmod
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hsum
    have hmul : root 15 ^ j * root 15 ^ k = 1 := by
      rw [← pow_add, hm, pow_mul, hz15, one_pow]
    have hinv1 : (root 15 ^ j)⁻¹ = root 15 ^ k := inv_eq_of_mul_eq_one_right hmul
    have hinv2 : (root 15 ^ k)⁻¹ = root 15 ^ j := inv_eq_of_mul_eq_one_left hmul
    simp only [pair, hinv1, hinv2, add_comm]
  · simp only [pair, hpow j, hpow k, hmod]

private lemma term_cancel_15 (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q < 15) :
    mixedTerm 2 7 2 0 (15 - q) - mixedTerm 2 7 8 0 (15 - q) =
      mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q := by
  have hq1' : 1 ≤ 15 - q := by omega
  have hq2' : 15 - q < 15 := by omega
  rw [mixedTerm_diff_eq (by decide) (by decide) hq1' hq2',
      mixedTerm_diff_eq (by decide) (by decide) hq1 hq2]
  have hp : pair (root 15) (15 - q) = pair (root 15) q :=
    pair_pow15_mod (Or.inl (by omega))
  have hp2 : pair (root 15) (2 * (15 - q)) = pair (root 15) (2 * q) :=
    pair_pow15_mod (Or.inl (by omega))
  have hp8 : pair (root 15) (8 * (15 - q)) = pair (root 15) (8 * q) :=
    pair_pow15_mod (Or.inl (by omega))
  rw [hp, hp2, hp8]

private lemma core_poly_zero (z : ℂ) (hz15 : z ^ 15 = 1) :
    let d1 := z + z ^ 14 - z ^ 3 - z ^ 12
    let d2 := z ^ 2 + z ^ 13 - z ^ 6 - z ^ 9
    let d4 := z ^ 4 + z ^ 11 - z ^ 12 - z ^ 3
    let d7 := z ^ 7 + z ^ 8 - z ^ 6 - z ^ 9
    let n1 := z ^ 2 + z ^ 13 - z ^ 8 - z ^ 7
    let n2 := z ^ 4 + z ^ 11 - z - z ^ 14
    let n4 := z ^ 8 + z ^ 7 - z ^ 2 - z ^ 13
    let n7 := z + z ^ 14 - z ^ 11 - z ^ 4
    (n1 * d2 + n2 * d1) * (d4 * d7) + (n4 * d7 + n7 * d4) * (d1 * d2) = 0 := by
  intro d1 d2 d4 d7 n1 n2 n4 n7
  have hpow15 : ∀ m : ℕ, z ^ (m + 15) = z ^ m := fun m => by rw [pow_add, hz15, mul_one]
  have h15_eq :
      z ^ 15 = 1 ∧ z ^ 16 = z ∧ z ^ 17 = z ^ 2 ∧ z ^ 18 = z ^ 3 ∧ z ^ 19 = z ^ 4 ∧
      z ^ 20 = z ^ 5 ∧ z ^ 21 = z ^ 6 ∧ z ^ 22 = z ^ 7 ∧ z ^ 23 = z ^ 8 ∧ z ^ 24 = z ^ 9 ∧
      z ^ 25 = z ^ 10 ∧ z ^ 26 = z ^ 11 ∧ z ^ 27 = z ^ 12 ∧ z ^ 28 = z ^ 13 := by
    refine ⟨hz15,
      by rw [show (16 : ℕ) = 1 + 15 from rfl, hpow15 1, pow_one],
      hpow15 2, hpow15 3, hpow15 4, hpow15 5, hpow15 6, hpow15 7, hpow15 8,
      hpow15 9, hpow15 10, hpow15 11, hpow15 12, hpow15 13⟩
  have hd12 : d1 * d2 =
      2 * z ^ 3 - 2 * z ^ 5 + z ^ 6 - z ^ 7 - z ^ 8 + z ^ 9 - 2 * z ^ 10 + 2 * z ^ 12 := by
    dsimp [d1, d2]
    ring_nf
    simp only [h15_eq]
    ring
  have hd47 : d4 * d7 =
      -z ^ 2 + 2 * z ^ 3 - 2 * z ^ 5 + z ^ 6 + z ^ 9 - 2 * z ^ 10 + 2 * z ^ 12 - z ^ 13 := by
    dsimp [d4, d7]
    ring_nf
    simp only [h15_eq]
    ring
  have hn12 : n1 * d2 + n2 * d1 =
      z ^ 2 + z ^ 3 + z ^ 4 - z ^ 6 - 2 * z ^ 7 - 2 * z ^ 8 - z ^ 9 + z ^ 11 + z ^ 12 + z ^ 13 := by
    dsimp [n1, n2, d1, d2]
    ring_nf
    simp only [h15_eq]
    ring
  have hn47 : n4 * d7 + n7 * d4 =
      z - 2 * z ^ 2 + z ^ 3 - z ^ 6 + z ^ 7 + z ^ 8 - z ^ 9 + z ^ 12 - 2 * z ^ 13 + z ^ 14 := by
    dsimp [n4, n7, d4, d7]
    ring_nf
    simp only [h15_eq]
    ring
  rw [hn12, hn47, hd12, hd47]
  ring_nf
  simp only [h15_eq]
  ring

private lemma core_sum_zero :
    (pair (root 15) 2 - pair (root 15) 8) *
        (8 / (pair (root 15) 1 * (4 - pair (root 15) 1 ^ 2))) +
      (pair (root 15) 4 - pair (root 15) 16) *
        (8 / (pair (root 15) 2 * (4 - pair (root 15) 2 ^ 2))) +
      (pair (root 15) 8 - pair (root 15) 32) *
        (8 / (pair (root 15) 4 * (4 - pair (root 15) 4 ^ 2))) +
      (pair (root 15) 14 - pair (root 15) 56) *
        (8 / (pair (root 15) 7 * (4 - pair (root 15) 7 ^ 2))) = 0 := by
  set z := root 15
  have hz15 : z ^ 15 = 1 := root_15_pow
  have hz_ne : z ≠ 0 := by dsimp [z]; unfold root; exact Complex.exp_ne_zero _
  have hden : ∀ q : ℕ, 1 ≤ q → q < 15 →
      pair z q * (4 - pair z q ^ 2) ≠ 0 := by
    intro q hq1 hq2
    have hzq_ne : z ^ q ≠ 0 := pow_ne_zero q hz_ne
    have hzq1 : z ^ q ≠ 1 := root_15_pow_ne_one hq1 hq2
    have hx0 : pair z q ≠ 0 := pair_ne_zero_of_pow15 hz15 hzq1
    have hx2 : pair z q ≠ 2 := pair_ne_two_of_ne_one hzq_ne hzq1
    have hx2' : pair z q ≠ -2 := pair_ne_neg_two_of_pow15 hz15 hzq_ne
    have hx4 : 4 - pair z q ^ 2 ≠ 0 := by
      have : 4 - pair z q ^ 2 = (2 - pair z q) * (2 + pair z q) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hx2.symm) (fun h => hx2' (by linear_combination h))
    exact mul_ne_zero hx0 hx4
  have hinv : ∀ j : ℕ, j < 15 → (z ^ j)⁻¹ = z ^ (15 - j) := by
    intro j hj
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le hj.le, hz15]
  have hp16 : pair z 16 = pair z 1 := pair_pow15_mod (Or.inr rfl)
  have hp32 : pair z 32 = pair z 2 := pair_pow15_mod (Or.inr rfl)
  have hp56 : pair z 56 = pair z 11 := pair_pow15_mod (Or.inr rfl)
  have hp14 : pair z 14 = pair z 1 := pair_pow15_mod (Or.inl rfl)
  rw [hp16, hp32, hp56, hp14]
  have hd_id : ∀ q : ℕ, pair z q * (4 - pair z q ^ 2) = pair z q - pair z (3 * q) := by
    intro q
    have hzq : z ^ q ≠ 0 := pow_ne_zero q hz_ne
    simp only [pair, mul_comm 3 q, pow_mul]
    field_simp [hzq]
    ring
  have hd1_ne := hden 1 (by omega) (by omega)
  have hd2_ne := hden 2 (by omega) (by omega)
  have hd4_ne := hden 4 (by omega) (by omega)
  have hd7_ne := hden 7 (by omega) (by omega)
  rw [hd_id 1] at hd1_ne ⊢
  rw [hd_id 2] at hd2_ne ⊢
  rw [hd_id 4] at hd4_ne ⊢
  rw [hd_id 7] at hd7_ne ⊢
  set d1 := pair z 1 - pair z 3
  set d2 := pair z 2 - pair z 6
  set d4 := pair z 4 - pair z 12
  set d7 := pair z 7 - pair z 21
  have hp1 : pair z 1 = z + z ^ 14 := by simp only [pair]; rw [hinv 1 (by omega)]; simp
  have hp2 : pair z 2 = z ^ 2 + z ^ 13 := by simp [pair, hinv 2 (by omega)]
  have hp3 : pair z 3 = z ^ 3 + z ^ 12 := by simp [pair, hinv 3 (by omega)]
  have hp4 : pair z 4 = z ^ 4 + z ^ 11 := by simp [pair, hinv 4 (by omega)]
  have hp6 : pair z 6 = z ^ 6 + z ^ 9 := by simp [pair, hinv 6 (by omega)]
  have hp7 : pair z 7 = z ^ 7 + z ^ 8 := by simp [pair, hinv 7 (by omega)]
  have hp8 : pair z 8 = z ^ 8 + z ^ 7 := by simp [pair, hinv 8 (by omega)]
  have hp11 : pair z 11 = z ^ 11 + z ^ 4 := by simp [pair, hinv 11 (by omega)]
  have hp12 : pair z 12 = z ^ 12 + z ^ 3 := by simp [pair, hinv 12 (by omega)]
  have hp21 : pair z 21 = z ^ 6 + z ^ 9 := by
    rw [pair_pow15_mod (j := 21) (k := 6) (Or.inr rfl), hp6]
  have hd1v : d1 = z + z ^ 14 - z ^ 3 - z ^ 12 := by dsimp [d1]; rw [hp1, hp3]; ring
  have hd2v : d2 = z ^ 2 + z ^ 13 - z ^ 6 - z ^ 9 := by dsimp [d2]; rw [hp2, hp6]; ring
  have hd4v : d4 = z ^ 4 + z ^ 11 - z ^ 12 - z ^ 3 := by dsimp [d4]; rw [hp4, hp12]; ring
  have hd7v : d7 = z ^ 7 + z ^ 8 - z ^ 6 - z ^ 9 := by dsimp [d7]; rw [hp7, hp21]; ring
  have hn1v : pair z 2 - pair z 8 = z ^ 2 + z ^ 13 - z ^ 8 - z ^ 7 := by rw [hp2, hp8]; ring
  have hn2v : pair z 4 - pair z 1 = z ^ 4 + z ^ 11 - z - z ^ 14 := by rw [hp4, hp1]; ring
  have hn4v : pair z 8 - pair z 2 = z ^ 8 + z ^ 7 - z ^ 2 - z ^ 13 := by rw [hp8, hp2]; ring
  have hn7v : pair z 1 - pair z 11 = z + z ^ 14 - z ^ 11 - z ^ 4 := by rw [hp1, hp11]; ring
  have htot :
      ((pair z 2 - pair z 8) * d2 + (pair z 4 - pair z 1) * d1) * (d4 * d7) +
      ((pair z 8 - pair z 2) * d7 + (pair z 1 - pair z 11) * d4) * (d1 * d2) = 0 := by
    rw [hn1v, hn2v, hn4v, hn7v, hd1v, hd2v, hd4v, hd7v]
    exact core_poly_zero z hz15
  field_simp [hd1_ne, hd2_ne, hd4_ne, hd7_ne]
  linear_combination 8 * htot

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro h
  have hmain := h 2 7 0 2 8 (by omega) (by omega) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by decide)
  have heq : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0 := by
    unfold apsInvariant
    have h1 : (∑ l ∈ Ico 1 (2 ^ 2),
        ((-1 : ℂ) ^ (2 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
          (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) =
      (∑ l ∈ Ico 1 (2 ^ 2),
        ((-1 : ℂ) ^ (8 * l) * 2 * root (2 ^ 2) ^ (l * 0) - 2) /
          (pair (root (2 ^ 2)) l - (-1 : ℂ) ^ l * 2)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have h2l : (-1 : ℂ) ^ (2 * l) = 1 := by rw [pow_mul]; norm_num
      have h8l : (-1 : ℂ) ^ (8 * l) = 1 := by rw [pow_mul]; norm_num
      rw [h2l, h8l]
    have h2 : ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q =
        ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have h15 : (2 * 7 + 1 : ℕ) = 15 := rfl
      rw [h15]
      have hIco : Ico 1 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
      rw [hIco]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      have h3 : mixedTerm 2 7 2 0 3 - mixedTerm 2 7 8 0 3 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 3) (k := 8 * 3) (Or.inl (by norm_num))]
        ring
      have h5 : mixedTerm 2 7 2 0 5 - mixedTerm 2 7 8 0 5 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 5) (k := 8 * 5) (Or.inr (by norm_num))]
        ring
      have h6 : mixedTerm 2 7 2 0 6 - mixedTerm 2 7 8 0 6 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 6) (k := 8 * 6) (Or.inl (by norm_num))]
        ring
      have h9 : mixedTerm 2 7 2 0 9 - mixedTerm 2 7 8 0 9 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 9) (k := 8 * 9) (Or.inl (by norm_num))]
        ring
      have h10 : mixedTerm 2 7 2 0 10 - mixedTerm 2 7 8 0 10 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 10) (k := 8 * 10) (Or.inr (by norm_num))]
        ring
      have h12 : mixedTerm 2 7 2 0 12 - mixedTerm 2 7 8 0 12 = 0 := by
        rw [mixedTerm_diff_eq (by decide) (by decide) (by omega) (by omega)]
        rw [pair_pow15_mod (j := 2 * 12) (k := 8 * 12) (Or.inl (by norm_num))]
        ring
      have hc14 := term_cancel_15 1 (by omega) (by omega)
      have hc13 := term_cancel_15 2 (by omega) (by omega)
      have hc11 := term_cancel_15 4 (by omega) (by omega)
      have hc8 := term_cancel_15 7 (by omega) (by omega)
      norm_num at hc14 hc13 hc11 hc8
      rw [h3, h5, h6, h9, h10, h12, hc14, hc13, hc11, hc8]
      have ht1 := mixedTerm_diff_eq (t₁ := 2) (t₂ := 8) (q := 1) (by decide) (by decide) (by omega) (by omega)
      have ht2 := mixedTerm_diff_eq (t₁ := 2) (t₂ := 8) (q := 2) (by decide) (by decide) (by omega) (by omega)
      have ht4 := mixedTerm_diff_eq (t₁ := 2) (t₂ := 8) (q := 4) (by decide) (by decide) (by omega) (by omega)
      have ht7 := mixedTerm_diff_eq (t₁ := 2) (t₂ := 8) (q := 7) (by decide) (by decide) (by omega) (by omega)
      norm_num at ht1 ht2 ht4 ht7
      rw [ht1, ht2, ht4, ht7]
      have hcore := core_sum_zero
      linear_combination 2 * hcore
    rw [h1, h2]
  exact absurd (hmain heq) (by omega)
