import OMAStatements.S_arxiv_2501_15866

namespace Arxiv250115866Proof

open Complex Real Filter Topology
open OMA.S_arxiv_2501_15866

private lemma mul_succ_div_two_cast (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
  have hcast : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

private lemma mul_succ_div_two_succ (m : ℕ) :
    (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have hmul : 2 * ((m + 1) * (m + 2) / 2) = 2 * (m * (m + 1) / 2 + (m + 1)) := by
    rw [h1, mul_add 2, h2]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

private lemma le_mul_succ_div_two (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hle : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by
      have : 2 ≤ k + 1 + 1 := by omega
      calc 2 * (k + 1) = (k + 1) * 2 := mul_comm _ _
        _ ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) this
    omega

private lemma summable_partialTheta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun j : ℕ => (q : ℂ) ^ (j * (j + 1) / 2) * z ^ j) := by
  have htend : Tendsto (fun n : ℕ => q ^ n * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const ‖z‖
  rw [zero_mul] at htend
  have hev : ∀ᶠ n : ℕ in atTop, q ^ n * ‖z‖ < (1 / 2 : ℝ) :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rcases hev.exists with ⟨M, hM⟩
  rw [← summable_nat_add_iff (2 * M)]
  refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2 * M)) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b hab => by omega)
  · intro n
    set j := n + 2 * M
    have hpow_le : M * j ≤ j * (j + 1) / 2 := by
      have h2 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
      have hle : 2 * M ≤ j + 1 := by omega
      have hmul : 2 * (M * j) ≤ j * (j + 1) := by
        calc 2 * (M * j) = (2 * M) * j := by ring
          _ ≤ (j + 1) * j := Nat.mul_le_mul_right j hle
          _ = j * (j + 1) := mul_comm _ _
      omega
    have hq_le : q ^ (j * (j + 1) / 2) ≤ (q ^ M) ^ j := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq0.le hq1.le hpow_le
    calc ‖(q : ℂ) ^ (j * (j + 1) / 2) * z ^ j‖
        = q ^ (j * (j + 1) / 2) * ‖z‖ ^ j := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      _ ≤ (q ^ M) ^ j * ‖z‖ ^ j := by
          gcongr
      _ = (q ^ M * ‖z‖) ^ j := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ j := by
          gcongr

private lemma norm_one_add_mul_ge_one {c : ℝ} {z : ℂ} (hc : 0 ≤ c) (hz : 0 ≤ z.re) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + (c : ℂ) * z‖ := by
  have hsq : (1 : ℝ) ^ 2 ≤ ‖(1 : ℂ) + (c : ℂ) * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, one_im, mul_im, zero_add]
    nlinarith [mul_nonneg hc hz, sq_nonneg (c * z.re), sq_nonneg (c * z.im)]
  nlinarith [norm_nonneg ((1 : ℂ) + (c : ℂ) * z)]

private lemma norm_one_add_mul_ge_mul {c : ℝ} {z : ℂ} (hc : 0 ≤ c) (hz : 0 ≤ z.re) :
    c * ‖z‖ ≤ ‖(1 : ℂ) + (c : ℂ) * z‖ := by
  have hsq : (c * ‖z‖) ^ 2 ≤ ‖(1 : ℂ) + (c : ℂ) * z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, one_im, mul_im, zero_add]
    nlinarith [mul_nonneg hc hz]
  nlinarith [norm_nonneg ((1 : ℂ) + (c : ℂ) * z), mul_nonneg hc (norm_nonneg z)]

-- Part 1: 1 < ‖z‖ via Enestrom-Kakeya on (1 - z) * partialTheta q z
private lemma norm_gt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz_im : z.im ≠ 0) (hzero : partialTheta q z = 0) :
    1 < ‖z‖ := by
  by_contra hle
  push Not at hle
  let a : ℕ → ℝ := fun j => q ^ (j * (j + 1) / 2)
  have ha0 : a 0 = 1 := by simp [a]
  have ha_pos : ∀ j, 0 < a j := fun j => pow_pos hq0 _
  have ha_step : ∀ j, a (j + 1) = a j * q ^ (j + 1) := by
    intro j
    dsimp [a]
    rw [mul_succ_div_two_succ, pow_add]
  have ha_diff_pos : ∀ j, 0 < a j - a (j + 1) := by
    intro j
    rw [ha_step j]
    have hqp : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
    nlinarith [ha_pos j]
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (ha_pos j).le) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    exact pow_le_pow_of_le_one hq0.le hq1.le (le_mul_succ_div_two j)
  have hsum_diff : HasSum (fun j => a j - a (j + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (ha_diff_pos j).le)]
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (a j - a (j + 1)) = 1 - a n := by
      intro n
      induction n with
      | zero => simp [ha0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub ha_tendsto
  have hf_sum : Summable (fun j : ℕ => (a j : ℂ) * z ^ j) := by
    simpa [a] using summable_partialTheta hq0 hq1 z
  have hf1_sum : Summable (fun j : ℕ => (a (j + 1) : ℂ) * z ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hf_sum
  have hf2_sum : Summable (fun j : ℕ => (a j : ℂ) * z ^ (j + 1)) := by
    simpa [pow_succ', mul_assoc, mul_left_comm] using hf_sum.mul_left z
  have hdiff_sum : Summable (fun j : ℕ => ((a j - a (j + 1) : ℝ) : ℂ) * z ^ (j + 1)) := by
    refine (hf2_sum.sub hf1_sum).congr fun j => ?_
    push_cast
    ring
  have htsum_eq_one : ∑' j : ℕ, ((a j - a (j + 1) : ℝ) : ℂ) * z ^ (j + 1) = 1 := by
    have h1 : (0 : ℂ) = 1 + ∑' j : ℕ, (a (j + 1) : ℂ) * z ^ (j + 1) := by
      have := hf_sum.tsum_eq_zero_add
      simp only [partialTheta] at hzero
      rw [show (∑' j : ℕ, (a j : ℂ) * z ^ j) = 0 from by simpa [a] using hzero] at this
      simpa [ha0] using this
    have h2 : ∑' j : ℕ, (a j : ℂ) * z ^ (j + 1) = 0 := by
      have : (∑' j : ℕ, (a j : ℂ) * z ^ (j + 1)) = z * ∑' j : ℕ, (a j : ℂ) * z ^ j := by
        rw [← tsum_mul_left]
        congr 1
        ext j
        rw [pow_succ']
        ring
      rw [this, show (∑' j : ℕ, (a j : ℂ) * z ^ j) = 0 from by simpa [a, partialTheta] using hzero,
        mul_zero]
    have h3 : ∑' j : ℕ, ((a j - a (j + 1) : ℝ) : ℂ) * z ^ (j + 1) =
        (∑' j : ℕ, (a j : ℂ) * z ^ (j + 1)) - ∑' j : ℕ, (a (j + 1) : ℂ) * z ^ (j + 1) := by
      rw [← hf2_sum.tsum_sub hf1_sum]
      congr 1
      ext j
      push_cast
      ring
    rw [h3, h2]
    linear_combination h1
  have hre_eq : ∑' j : ℕ, (a j - a (j + 1)) * (z ^ (j + 1)).re = 1 := by
    have hre := congr_arg Complex.re htsum_eq_one
    rw [Complex.re_tsum hdiff_sum, Complex.one_re] at hre
    simpa [mul_re] using hre
  have hre_sum : Summable (fun j : ℕ => (a j - a (j + 1)) * (z ^ (j + 1)).re) := by
    simpa [mul_re] using Complex.reCLM.summable hdiff_sum
  have hterm_le : ∀ j : ℕ, (a j - a (j + 1)) * (z ^ (j + 1)).re ≤ a j - a (j + 1) := by
    intro j
    have hre_le : (z ^ (j + 1)).re ≤ 1 := by
      calc (z ^ (j + 1)).re ≤ ‖z ^ (j + 1)‖ := Complex.re_le_norm _
        _ = ‖z‖ ^ (j + 1) := norm_pow z (j + 1)
        _ ≤ 1 ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg z) hle (j + 1)
        _ = 1 := one_pow _
    nlinarith [ha_diff_pos j]
  have hre_z_lt : z.re < 1 := by
    have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hle 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz_im
    nlinarith
  have hterm0_lt : (a 0 - a 1) * (z ^ 1).re < a 0 - a 1 := by
    rw [pow_one]
    nlinarith [ha_diff_pos 0]
  let g : ℕ → ℝ := fun j => (a j - a (j + 1)) * (z ^ (j + 1)).re
  let b : ℕ → ℝ := fun j => a j - a (j + 1)
  have hg_sum : Summable g := hre_sum
  have hb_sum : Summable b := hsum_diff.summable
  have htail_le : ∑' j : ℕ, g (j + 1) ≤ ∑' j : ℕ, b (j + 1) :=
    Summable.tsum_le_tsum (fun j => hterm_le (j + 1))
      ((summable_nat_add_iff (f := g) 1).mpr hg_sum)
      ((summable_nat_add_iff (f := b) 1).mpr hb_sum)
  have hstrict : ∑' j : ℕ, g j < ∑' j : ℕ, b j := by
    rw [hg_sum.tsum_eq_zero_add, hb_sum.tsum_eq_zero_add]
    have h0 : g 0 < b 0 := hterm0_lt
    linarith
  have hg_eq : ∑' j : ℕ, g j = 1 := hre_eq
  have hb_eq : ∑' j : ℕ, b j = 1 := hsum_diff.tsum_eq
  linarith

-- Part 2a: small q (0 < q <= 1/16) has no zeros in Re z >= 0, z != 0
private lemma small_q_ne_zero {q : ℝ} (hq0 : 0 < q) (hq16 : q ≤ 1 / 16) {z : ℂ}
    (hz_re : 0 ≤ z.re) (hR0 : 0 < ‖z‖) (hzero : partialTheta q z = 0) :
    False := by
  have hq1 : q < 1 := by linarith
  set R : ℝ := ‖z‖
  let f : ℕ → ℂ := fun j => (q : ℂ) ^ (j * (j + 1) / 2) * z ^ j
  have hf_sum : Summable f := summable_partialTheta hq0 hq1 z
  have hf_norm : ∀ j, ‖f j‖ = q ^ (j * (j + 1) / 2) * R ^ j := by
    intro j
    simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, R]
  have hf_pos : ∀ j, 0 < ‖f j‖ := by
    intro j
    rw [hf_norm j]
    positivity
  have hf_step : ∀ j, f (j + 1) = f j * ((q ^ (j + 1) : ℝ) * z) := by
    intro j
    simp only [f, mul_succ_div_two_succ, pow_add, pow_succ]
    push_cast
    ring
  have hf_norm_step : ∀ j, ‖f (j + 1)‖ = ‖f j‖ * (q ^ (j + 1) * R) := by
    intro j
    calc ‖f (j + 1)‖
        = ‖f j * ((q ^ (j + 1) : ℝ) * z)‖ := by rw [hf_step j]
      _ = ‖f j‖ * ‖((q ^ (j + 1) : ℝ) : ℂ) * z‖ := norm_mul _ _
      _ = ‖f j‖ * (q ^ (j + 1) * R) := by
          congr 1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  have hex : ∃ n : ℕ, q ^ (n + 1) * R ≤ 4 := by
    have htend : Tendsto (fun n : ℕ => q ^ (n + 1) * R) atTop (𝓝 (0 * R)) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
      exact h1.mul_const R
    rw [zero_mul] at htend
    rcases (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 4))).exists with ⟨n, hn⟩
    exact ⟨n, hn.le⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_le : q ^ (k + 1) * R ≤ 4 := Nat.find_spec hex
  have hk_gt : ∀ j < k, (4 : ℝ) < q ^ (j + 1) * R := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  have hP_ge_k : ‖f k‖ ≤ ‖f k + f (k + 1)‖ := by
    have hfac : f k + f (k + 1) = f k * (1 + ((q ^ (k + 1) : ℝ) : ℂ) * z) := by
      rw [hf_step k]
      ring
    conv_rhs => rw [hfac, norm_mul]
    calc ‖f k‖ = ‖f k‖ * 1 := (mul_one _).symm
      _ ≤ ‖f k‖ * ‖(1 : ℂ) + ((q ^ (k + 1) : ℝ) : ℂ) * z‖ :=
        mul_le_mul_of_nonneg_left
          (norm_one_add_mul_ge_one (pow_nonneg hq0.le _) hz_re) (norm_nonneg _)
  have hP_ge_k1 : ‖f (k + 1)‖ ≤ ‖f k + f (k + 1)‖ := by
    have hfac : f k + f (k + 1) = f k * (1 + ((q ^ (k + 1) : ℝ) : ℂ) * z) := by
      rw [hf_step k]
      ring
    conv_rhs => rw [hfac, norm_mul]
    rw [hf_norm_step k]
    exact mul_le_mul_of_nonneg_left
      (norm_one_add_mul_ge_mul (pow_nonneg hq0.le _) hz_re) (norm_nonneg _)
  have hP_pos : 0 < ‖f k + f (k + 1)‖ := lt_of_lt_of_le (hf_pos k) hP_ge_k
  -- Bound lower tail: sum_{j < k} ‖f j‖ <= (1/3) * ‖f k‖
  have hlo_step : ∀ d : ℕ, d ≤ k → ‖f (k - d)‖ ≤ (1 / 4 : ℝ) ^ d * ‖f k‖ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hdk : d ≤ k := by omega
      have hjk : k - (d + 1) < k := by omega
      have hj1 : k - (d + 1) + 1 = k - d := by omega
      have hgt : (4 : ℝ) < q ^ (k - (d + 1) + 1) * R := hk_gt (k - (d + 1)) hjk
      have hstep := hf_norm_step (k - (d + 1))
      rw [hj1] at hstep hgt
      have h4le : ‖f (k - (d + 1))‖ * 4 ≤ ‖f (k - d)‖ := by
        rw [hstep]
        exact mul_le_mul_of_nonneg_left hgt.le (norm_nonneg _)
      have hih := ih hdk
      rw [pow_succ']
      linarith
  have hSlo : ‖∑ j ∈ Finset.range k, f j‖ ≤ (1 / 3 : ℝ) * ‖f k‖ := by
    calc ‖∑ j ∈ Finset.range k, f j‖
        ≤ ∑ j ∈ Finset.range k, ‖f j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (k - j) * ‖f k‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hsub : k - (k - j) = j := by omega
          have := hlo_step (k - j) (by omega)
          rwa [hsub] at this
      _ = (∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (k - j)) * ‖f k‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 3 : ℝ) * ‖f k‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hrefl : ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (k - j) =
              ∑ d ∈ Finset.range k, (1 / 4 : ℝ) ^ (d + 1) := by
            rw [← Finset.sum_range_reflect (fun d => (1 / 4 : ℝ) ^ (d + 1)) k]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j < k := Finset.mem_range.mp hj
            congr 1
            omega
          rw [hrefl]
          have hgeom : ∑ d ∈ Finset.range k, (1 / 4 : ℝ) ^ (d + 1) =
              (1 / 4 : ℝ) * ∑ d ∈ Finset.range k, (1 / 4 : ℝ) ^ d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by rw [pow_succ']
          rw [hgeom, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hsimp : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1)) =
              (1 - (1 / 4 : ℝ) ^ k) / 3 := by ring
          rw [hsimp]
          have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
          linarith
  -- Bound upper tail: sum_{m} ‖f (k + 2 + m)‖ <= (1/3) * ‖f (k + 1)‖
  have hhi_step : ∀ m : ℕ, ‖f (k + 2 + m)‖ ≤ (1 / 4 : ℝ) ^ (m + 1) * ‖f (k + 1)‖ := by
    intro m
    induction m with
    | zero =>
      have h1 : q ^ (k + 2) * R ≤ 1 / 4 := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        nlinarith [pow_nonneg hq0.le (k + 1), hR0]
      have hs := hf_norm_step (k + 1)
      rw [show k + 2 + 0 = k + 1 + 1 by omega, pow_one, hs]
      nlinarith [norm_nonneg (f (k + 1))]
    | succ m ih =>
      have h1 : q ^ (k + 2 + m + 1) * R ≤ 1 / 4 := by
        have hqpow : q ^ (k + 2 + m + 1) ≤ q ^ (k + 2) :=
          pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        have hbase : q ^ (k + 2) * R ≤ 1 / 4 := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
          nlinarith [pow_nonneg hq0.le (k + 1), hR0]
        nlinarith
      have hs := hf_norm_step (k + 2 + m)
      calc ‖f (k + 2 + (m + 1))‖
          = ‖f (k + 2 + m)‖ * (q ^ (k + 2 + m + 1) * R) := by
            rw [show k + 2 + (m + 1) = k + 2 + m + 1 by omega, hs]
        _ ≤ ((1 / 4 : ℝ) ^ (m + 1) * ‖f (k + 1)‖) * (1 / 4 : ℝ) :=
            mul_le_mul ih h1 (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) ^ (m + 1 + 1) * ‖f (k + 1)‖ := by
            rw [pow_succ]
            ring
  have hhi_geom_sum : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ (m + 1) * ‖f (k + 1)‖) := by
    have hg : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ', mul_assoc] using (hg.mul_left (1 / 4 : ℝ)).mul_right ‖f (k + 1)‖
  have hShi : ‖∑' m : ℕ, f (k + 2 + m)‖ ≤ (1 / 3 : ℝ) * ‖f (k + 1)‖ := by
    have hsum_hi : Summable (fun m : ℕ => f (k + 2 + m)) :=
      (summable_nat_add_iff (k + 2)).mpr hf_sum |> fun h => by
        simpa [add_comm] using h
    calc ‖∑' m : ℕ, f (k + 2 + m)‖
        ≤ ∑' m : ℕ, ‖f (k + 2 + m)‖ := norm_tsum_le_tsum_norm hsum_hi.norm
      _ ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) * ‖f (k + 1)‖ :=
          Summable.tsum_le_tsum hhi_step hsum_hi.norm hhi_geom_sum
      _ = (1 / 4 : ℝ) * (∑' m : ℕ, (1 / 4 : ℝ) ^ m) * ‖f (k + 1)‖ := by
          rw [tsum_mul_right, ← tsum_mul_left]
          congr 2
          ext m
          rw [pow_succ']
      _ = (1 / 3 : ℝ) * ‖f (k + 1)‖ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  -- Combine with decomposition of partialTheta q z
  have hsplit : (∑ j ∈ Finset.range k, f j) + (f k + f (k + 1)) + ∑' m : ℕ, f (k + 2 + m) = 0 := by
    have h1 := hf_sum.sum_add_tsum_nat_add (k + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
    have h2 : ∑' m : ℕ, f (m + (k + 2)) = ∑' m : ℕ, f (k + 2 + m) := by
      congr 1; ext m; congr 1; omega
    rw [h2] at h1
    have h0 : ∑' j : ℕ, f j = 0 := by simpa [f, partialTheta] using hzero
    rw [h0] at h1
    linear_combination h1
  have hP_eq : f k + f (k + 1) = -((∑ j ∈ Finset.range k, f j) + ∑' m : ℕ, f (k + 2 + m)) := by
    linear_combination hsplit
  have hlt : ‖f k + f (k + 1)‖ < ‖f k + f (k + 1)‖ := by
    calc ‖f k + f (k + 1)‖
        = ‖(∑ j ∈ Finset.range k, f j) + ∑' m : ℕ, f (k + 2 + m)‖ := by
          rw [hP_eq, norm_neg]
      _ ≤ ‖∑ j ∈ Finset.range k, f j‖ + ‖∑' m : ℕ, f (k + 2 + m)‖ := norm_add_le _ _
      _ ≤ (1 / 3 : ℝ) * ‖f k‖ + (1 / 3 : ℝ) * ‖f (k + 1)‖ := add_le_add hSlo hShi
      _ ≤ (1 / 3 : ℝ) * ‖f k + f (k + 1)‖ + (1 / 3 : ℝ) * ‖f k + f (k + 1)‖ := by
          gcongr
      _ < ‖f k + f (k + 1)‖ := by linarith
  exact lt_irrefl _ hlt

-- Numerical helpers for Part 2b
private lemma exp_three_gt_nineteen : (19 : ℝ) < Real.exp 3 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  linarith [show (19 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]

private lemma pi_div_two_lt_log_five : Real.pi / 2 < Real.log 5 := by
  have hpi : Real.pi / 2 < (8 / 5 : ℝ) := by linarith [Real.pi_lt_d4]
  have hexp : Real.exp (8 / 5 : ℝ) < 5 := by
    have he : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp (8 / 5 : ℝ)) ^ 5 < (5 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h8 : ((5 : ℕ) : ℝ) * (8 / 5 : ℝ) = ((8 : ℕ) : ℝ) * 1 := by norm_num
      rw [h8, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 8 < (2.7183 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < (5 : ℝ) ^ 5 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num : (0 : ℝ) ≤ 5) hpow
  have hlog : (8 / 5 : ℝ) < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5)]
    exact hexp
  exact lt_trans hpi hlog

-- Part 2b: large q (1/16 < q < 1) and 5 <= ‖z‖, Re z >= 0 has no zeros
-- via Mathlib's jacobiTheta₂_functional_equation
private lemma large_q_ne_zero {q : ℝ} (hq16 : (1 / 16 : ℝ) < q) (hq1 : q < 1) {z : ℂ}
    (hz_re : 0 ≤ z.re) (hR5 : (5 : ℝ) ≤ ‖z‖) (hzero : partialTheta q z = 0) :
    False := by
  have hq0 : (0 : ℝ) < q := by linarith
  set R : ℝ := ‖z‖
  have hR0 : 0 < R := by linarith
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  have ht3 : t < 3 := by
    have hexp : Real.exp (-3 : ℝ) < q := by
      rw [Real.exp_neg]
      have h16 : (16 : ℝ) < Real.exp 3 := lt_trans (by norm_num) exp_three_gt_nineteen
      have hinv : (Real.exp 3)⁻¹ < (16 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) h16
      linarith [show (16 : ℝ)⁻¹ = 1 / 16 by norm_num]
    have hlog : (-3 : ℝ) < Real.log q := by
      rw [← Real.exp_lt_exp, Real.exp_log hq0]
      exact hexp
    linarith
  set u : ℝ := Real.log R
  have hu_gt : Real.pi / 2 < u :=
    lt_of_lt_of_le pi_div_two_lt_log_five (Real.log_le_log (by norm_num) hR5)
  set φ : ℝ := Complex.arg z
  have hφ_le : φ ≤ Real.pi / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hz_re)
  have hφ_ge : -(Real.pi / 2) ≤ φ := Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hz_re)
  have hφ_abs : |φ| ≤ Real.pi / 2 := abs_le.mpr ⟨hφ_ge, hφ_le⟩
  have hφ_sq_lt : φ ^ 2 < u ^ 2 := by
    nlinarith [hφ_le, hφ_ge, hu_gt, Real.pi_pos]
  have hz_exp : z = Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR0]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hq_exp : (q : ℂ) = Complex.exp (-(t : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 1
    simp only [t, neg_neg, Real.exp_log hq0]
  -- Define τ and w so that jacobiTheta₂ w τ = partialTheta q z + G
  set τ : ℂ := Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)
  set w : ℂ := ((φ / (2 * Real.pi) : ℝ) : ℂ) -
    Complex.I * (((u - t / 2) / (2 * Real.pi) : ℝ) : ℂ)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hτ_im : 0 < τ.im := by
    simp only [τ, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im]
    positivity
  have hterm_nat : ∀ m : ℕ,
      jacobiTheta₂_term (m : ℤ) w τ = (q : ℂ) ^ (m * (m + 1) / 2) * z ^ m := by
    intro m
    rw [hq_exp, hz_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    simp only [jacobiTheta₂_term]
    congr 1
    have htri : ((m * (m + 1) / 2 : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
      rw [← Complex.ofReal_natCast, mul_succ_div_two_cast]
      push_cast
      ring
    rw [htri]
    simp only [w, τ, Int.cast_natCast, ofReal_div, ofReal_mul, ofReal_sub, ofReal_ofNat]
    field_simp [hpi_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hterm_neg : ∀ m : ℕ,
      jacobiTheta₂_term (-((m : ℤ) + 1)) w τ = (q : ℂ) ^ (m * (m + 1) / 2) * (z ^ (m + 1))⁻¹ := by
    intro m
    rw [hq_exp, hz_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      ← Complex.exp_add]
    simp only [jacobiTheta₂_term]
    congr 1
    have htri : ((m * (m + 1) / 2 : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
      rw [← Complex.ofReal_natCast, mul_succ_div_two_cast]
      push_cast
      ring
    rw [htri]
    simp only [w, τ, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
      Nat.cast_one, ofReal_div, ofReal_mul, ofReal_sub, ofReal_ofNat]
    field_simp [hpi_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hjt_sum : Summable (fun n : ℤ => jacobiTheta₂_term n w τ) :=
    (hasSum_jacobiTheta₂_term w hτ_im).summable
  have hjt_h1 : Summable (fun m : ℕ => jacobiTheta₂_term (m : ℤ) w τ) :=
    hjt_sum.comp_injective Nat.cast_injective
  have hjt_h2 : Summable (fun m : ℕ => jacobiTheta₂_term (-((m : ℤ) + 1)) w τ) :=
    hjt_sum.comp_injective (fun a b hab => by omega)
  have hjt_eq_G : jacobiTheta₂ w τ =
      ∑' m : ℕ, (q : ℂ) ^ (m * (m + 1) / 2) * (z ^ (m + 1))⁻¹ := by
    unfold jacobiTheta₂
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => jacobiTheta₂_term n w τ) hjt_h1 hjt_h2]
    have hpos_sum : (∑' m : ℕ, jacobiTheta₂_term (m : ℤ) w τ) = 0 := by
      simp_rw [hterm_nat]
      simpa [partialTheta] using hzero
    rw [hpos_sum, zero_add]
    exact tsum_congr hterm_neg
  -- Upper bound on ‖jacobiTheta₂ w τ‖ = ‖G‖ <= 1 / (R - 1)
  have hG_sum : Summable (fun m : ℕ => (q : ℂ) ^ (m * (m + 1) / 2) * (z ^ (m + 1))⁻¹) :=
    hjt_h2.congr hterm_neg
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hRinv_geom : Summable (fun m : ℕ => R⁻¹ * (R⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hR0.le) hRinv_lt).mul_left R⁻¹
  have hjt_upper : ‖jacobiTheta₂ w τ‖ ≤ 1 / (R - 1) := by
    rw [hjt_eq_G]
    calc ‖∑' m : ℕ, (q : ℂ) ^ (m * (m + 1) / 2) * (z ^ (m + 1))⁻¹‖
        ≤ ∑' m : ℕ, ‖(q : ℂ) ^ (m * (m + 1) / 2) * (z ^ (m + 1))⁻¹‖ :=
          norm_tsum_le_tsum_norm hG_sum.norm
      _ ≤ ∑' m : ℕ, R⁻¹ * (R⁻¹) ^ m := by
          refine Summable.tsum_le_tsum (fun m => ?_) hG_sum.norm hRinv_geom
          rw [norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hq0.le, ← inv_pow, pow_succ']
          have hqpow : q ^ (m * (m + 1) / 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
          exact mul_le_of_le_one_left (by positivity) hqpow
      _ = R⁻¹ * (1 - R⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) hRinv_lt]
      _ = 1 / (R - 1) := by
          have hRne : R ≠ 0 := hR0.ne'
          have hR1 : R - 1 ≠ 0 := by linarith
          field_simp [hRne, hR1]
  -- Now apply jacobiTheta₂_functional_equation w τ and bound the 3 factors from below
  have hfe := jacobiTheta₂_functional_equation w τ
  -- Factor 1: ‖1 / (-I * τ) ^ (1 / 2 : ℂ)‖ > 7 / 5
  have hnegIτ : -Complex.I * τ = ((t / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [τ]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hfac1 : (7 / 5 : ℝ) < ‖(1 : ℂ) / (-Complex.I * τ) ^ (1 / 2 : ℂ)‖ := by
    rw [hnegIτ, norm_div, norm_one]
    have ha_pos : (0 : ℝ) < t / (2 * Real.pi) := by positivity
    have hcpow : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha_pos.le]
      norm_num
    rw [hcpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (t / (2 * Real.pi)) < 5 / 7 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    have hsq_pos : 0 < Real.sqrt (t / (2 * Real.pi)) := Real.sqrt_pos.mpr ha_pos
    rw [lt_div_iff₀ hsq_pos]
    linarith
  -- Factor 2: ‖cexp (-π * I * w ^ 2 / τ)‖ > 1 / Real.sqrt R
  have hfac2 : 1 / Real.sqrt R < ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * w ^ 2 / τ)‖ := by
    rw [Complex.norm_exp]
    have hexp_re : (-(Real.pi : ℂ) * Complex.I * w ^ 2 / τ).re =
        ((u - t / 2) ^ 2 - φ ^ 2) / (2 * t) := by
      have hval : -(Real.pi : ℂ) * Complex.I * w ^ 2 / τ =
          ((((u - t / 2) ^ 2 - φ ^ 2) / (2 * t) : ℝ) : ℂ) +
          Complex.I * (((φ * (u - t / 2)) / t : ℝ) : ℂ) := by
        simp only [w, τ, ofReal_div, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_ofNat]
        field_simp [hpi_ne, ht_ne, Complex.I_ne_zero]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hval]
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [hexp_re]
    have hre_gt : -u / 2 < ((u - t / 2) ^ 2 - φ ^ 2) / (2 * t) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
      nlinarith [hφ_sq_lt, sq_pos_of_pos ht0]
    have hsqrt : 1 / Real.sqrt R = Real.exp (-u / 2) := by
      have hs : Real.sqrt R = Real.exp (u / 2) := by
        rw [Real.sqrt_eq_iff_mul_self_eq hR0.le (Real.exp_pos _).le, ← Real.exp_add]
        have : u / 2 + u / 2 = u := by ring
        rw [this, Real.exp_log hR0]
      rw [hs, one_div, ← Real.exp_neg, neg_div]
    rw [hsqrt]
    exact Real.exp_lt_exp.mpr hre_gt
  -- Factor 3: 8 / 9 <= ‖jacobiTheta₂ (w / τ) (-1 / τ)‖
  have hneg1τ : (-1 : ℂ) / τ = Complex.I * ((2 * Real.pi / t : ℝ) : ℂ) := by
    simp only [τ, ofReal_div, ofReal_mul, ofReal_ofNat]
    field_simp [hpi_ne, ht_ne, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
  have hwτ : w / τ = (((-(u - t / 2) / t : ℝ) : ℂ) - Complex.I * ((φ / t : ℝ) : ℂ)) := by
    simp only [w, τ, ofReal_div, ofReal_mul, ofReal_sub, ofReal_neg, ofReal_ofNat]
    field_simp [hpi_ne, ht_ne, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hτ'_im : 0 < ((-1 : ℂ) / τ).im := by
    rw [hneg1τ]
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im]
    positivity
  have hterm'_re : ∀ n : ℤ,
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (w / τ) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (-1 / τ)).re =
      -(2 * Real.pi ^ 2 / t) * (n : ℝ) ^ 2 + (2 * Real.pi * φ / t) * (n : ℝ) := by
    intro n
    rw [hwτ, hneg1τ]
    have hval : 2 * ↑Real.pi * Complex.I * (n : ℂ) *
          ((((-(u - t / 2) / t : ℝ) : ℂ) - Complex.I * ((φ / t : ℝ) : ℂ))) +
        ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((2 * Real.pi / t : ℝ) : ℂ)) =
        ((-(2 * Real.pi ^ 2 / t) * (n : ℝ) ^ 2 + (2 * Real.pi * φ / t) * (n : ℝ) : ℝ) : ℂ) +
        Complex.I * ((-2 * Real.pi * (u - t / 2) / t * (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hval]
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hterm'_bound : ∀ (m : ℕ) (s : ℤ), (s = (m + 1 : ℤ) ∨ s = -((m : ℤ) + 1)) →
      ‖jacobiTheta₂_term s (w / τ) (-1 / τ)‖ ≤ (1 / 19 : ℝ) ^ (m + 1) := by
    intro m s hs
    simp only [jacobiTheta₂_term, Complex.norm_exp]
    rw [hterm'_re s]
    have hs_sq : ((s : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ 2 := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    have hs_abs : |(s : ℝ)| = (m : ℝ) + 1 := by
      rcases hs with rfl | rfl
      · push_cast
        exact abs_of_pos (by positivity)
      · push_cast
        rw [abs_neg]
        exact abs_of_pos (by positivity)
    have hlin : (2 * Real.pi * φ / t) * (s : ℝ) ≤ (Real.pi ^ 2 / t) * ((m : ℝ) + 1) := by
      have h1 : φ * (s : ℝ) ≤ |φ| * |(s : ℝ)| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |φ| * |(s : ℝ)| ≤ (Real.pi / 2) * ((m : ℝ) + 1) := by
        rw [hs_abs]
        exact mul_le_mul_of_nonneg_right hφ_abs (by positivity)
      have h3 : φ * (s : ℝ) ≤ (Real.pi / 2) * ((m : ℝ) + 1) := le_trans h1 h2
      have hcoef : (0 : ℝ) ≤ 2 * Real.pi / t := by positivity
      calc (2 * Real.pi * φ / t) * (s : ℝ)
          = (2 * Real.pi / t) * (φ * (s : ℝ)) := by ring
        _ ≤ (2 * Real.pi / t) * ((Real.pi / 2) * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h3 hcoef
        _ = (Real.pi ^ 2 / t) * ((m : ℝ) + 1) := by ring
    have hquad : -(2 * Real.pi ^ 2 / t) * (s : ℝ) ^ 2 + (2 * Real.pi * φ / t) * (s : ℝ) ≤
        -((m + 1 : ℕ) : ℝ) * 3 := by
      rw [hs_sq]
      have hpi2 : (3 : ℝ) < Real.pi ^ 2 / t := by
        rw [lt_div_iff₀ ht0]
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        nlinarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep1 : -(2 * Real.pi ^ 2 / t) * ((m : ℝ) + 1) ^ 2 +
          (Real.pi ^ 2 / t) * ((m : ℝ) + 1) ≤ -(Real.pi ^ 2 / t) * ((m : ℝ) + 1) := by
        have hnn : 0 ≤ (Real.pi ^ 2 / t) * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 2) :=
          mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
        have hid : -(Real.pi ^ 2 / t) * ((m : ℝ) + 1) -
            (-(2 * Real.pi ^ 2 / t) * ((m : ℝ) + 1) ^ 2 + (Real.pi ^ 2 / t) * ((m : ℝ) + 1)) =
            (Real.pi ^ 2 / t) * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 2) := by ring
        linarith
      have hstep2 : -(Real.pi ^ 2 / t) * ((m : ℝ) + 1) ≤ -((m + 1 : ℕ) : ℝ) * 3 := by
        push_cast
        nlinarith
      linarith
    calc Real.exp (-(2 * Real.pi ^ 2 / t) * (s : ℝ) ^ 2 + (2 * Real.pi * φ / t) * (s : ℝ))
        ≤ Real.exp (-((m + 1 : ℕ) : ℝ) * 3) := Real.exp_le_exp.mpr hquad
      _ = (Real.exp (-3 : ℝ)) ^ (m + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ (1 / 19 : ℝ) ^ (m + 1) := by
          refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ (m + 1)
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) exp_three_gt_nineteen.le
  have hjt'_sum : Summable (fun n : ℤ => jacobiTheta₂_term n (w / τ) (-1 / τ)) :=
    (hasSum_jacobiTheta₂_term (w / τ) hτ'_im).summable
  have hjt'_pos : Summable (fun m : ℕ => jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)) :=
    hjt'_sum.comp_injective (fun a b hab => by omega)
  have hjt'_neg : Summable (fun m : ℕ => jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)) :=
    hjt'_sum.comp_injective (fun a b hab => by omega)
  have h19_geom : Summable (fun m : ℕ => (1 / 19 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 19) (by norm_num)).mul_left
        (1 / 19 : ℝ)
  have h19_tsum : ∑' m : ℕ, (1 / 19 : ℝ) ^ (m + 1) = 1 / 18 := by
    have : (∑' m : ℕ, (1 / 19 : ℝ) ^ (m + 1)) = (1 / 19 : ℝ) * ∑' m : ℕ, (1 / 19 : ℝ) ^ m := by
      rw [← tsum_mul_left]
      congr 1; ext m; rw [pow_succ']
    rw [this, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hfac3 : (8 / 9 : ℝ) ≤ ‖jacobiTheta₂ (w / τ) (-1 / τ)‖ := by
    have hdecomp : jacobiTheta₂ (w / τ) (-1 / τ) =
        1 + ((∑' m : ℕ, jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)) +
          ∑' m : ℕ, jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)) := by
      unfold jacobiTheta₂
      rw [tsum_of_add_one_of_neg_add_one
        (f := fun n : ℤ => jacobiTheta₂_term n (w / τ) (-1 / τ)) hjt'_pos hjt'_neg]
      have h0 : jacobiTheta₂_term 0 (w / τ) (-1 / τ) = 1 := by
        simp [jacobiTheta₂_term]
      rw [h0]
      ring
    have htail_pos : ‖∑' m : ℕ, jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)‖ ≤ 1 / 18 := by
      calc ‖∑' m : ℕ, jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)‖
          ≤ ∑' m : ℕ, ‖jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)‖ :=
            norm_tsum_le_tsum_norm hjt'_pos.norm
        _ ≤ ∑' m : ℕ, (1 / 19 : ℝ) ^ (m + 1) :=
            Summable.tsum_le_tsum (fun m => hterm'_bound m (m + 1) (Or.inl rfl))
              hjt'_pos.norm h19_geom
        _ = 1 / 18 := h19_tsum
    have htail_neg : ‖∑' m : ℕ, jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)‖ ≤ 1 / 18 := by
      calc ‖∑' m : ℕ, jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)‖
          ≤ ∑' m : ℕ, ‖jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)‖ :=
            norm_tsum_le_tsum_norm hjt'_neg.norm
        _ ≤ ∑' m : ℕ, (1 / 19 : ℝ) ^ (m + 1) :=
            Summable.tsum_le_tsum (fun m => hterm'_bound m (-((m : ℤ) + 1)) (Or.inr rfl))
              hjt'_neg.norm h19_geom
        _ = 1 / 18 := h19_tsum
    set tail := (∑' m : ℕ, jacobiTheta₂_term ((m : ℤ) + 1) (w / τ) (-1 / τ)) +
        ∑' m : ℕ, jacobiTheta₂_term (-((m : ℤ) + 1)) (w / τ) (-1 / τ)
    have htail : ‖tail‖ ≤ 1 / 9 := by
      calc ‖tail‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ 1 / 18 + 1 / 18 := add_le_add htail_pos htail_neg
        _ = 1 / 9 := by norm_num
    rw [hdecomp]
    have hrev : ‖(1 : ℂ)‖ - ‖tail‖ ≤ ‖(1 : ℂ) + tail‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-tail)
      simpa using this
    rw [norm_one] at hrev
    linarith
  -- Combine all 3 lower bounds and contradict hjt_upper
  have hjt_lower : 1 / Real.sqrt R < ‖jacobiTheta₂ w τ‖ := by
    rw [hfe, norm_mul, norm_mul]
    have hpos1 : (0 : ℝ) < 7 / 5 := by norm_num
    have hpos2 : (0 : ℝ) < 1 / Real.sqrt R := by positivity
    have hprod12 : (7 / 5 : ℝ) * (1 / Real.sqrt R) <
        ‖(1 : ℂ) / (-Complex.I * τ) ^ (1 / 2 : ℂ)‖ *
        ‖Complex.exp (-↑Real.pi * Complex.I * w ^ 2 / τ)‖ :=
      mul_lt_mul'' hfac1 hfac2 hpos1.le hpos2.le
    have hprod123 : (7 / 5 : ℝ) * (1 / Real.sqrt R) * (8 / 9 : ℝ) <
        ‖(1 : ℂ) / (-Complex.I * τ) ^ (1 / 2 : ℂ)‖ *
        ‖Complex.exp (-↑Real.pi * Complex.I * w ^ 2 / τ)‖ *
        ‖jacobiTheta₂ (w / τ) (-1 / τ)‖ := by
      have hpos3 : (0 : ℝ) < 8 / 9 := by norm_num
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hprod12 hpos3)
        (mul_le_mul_of_nonneg_left hfac3 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have h56 : 1 / Real.sqrt R < (7 / 5 : ℝ) * (1 / Real.sqrt R) * (8 / 9 : ℝ) := by
      nlinarith
    exact lt_trans h56 hprod123
  have hsqrt_vs_R : 1 / (R - 1) < 1 / Real.sqrt R := by
    rw [one_div_lt_one_div (by linarith : (0 : ℝ) < R - 1) (Real.sqrt_pos.mpr hR0)]
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

end Arxiv250115866Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15866.main := by
  intro q hq0 hq1 z hz_im hz_re hzero
  have hgt1 : 1 < ‖z‖ := Arxiv250115866Proof.norm_gt_one hq0 hq1 hz_im hzero
  refine ⟨hgt1, ?_⟩
  by_contra hge5
  push Not at hge5
  rcases le_or_gt q (1 / 16 : ℝ) with hq16 | hq16
  · exact Arxiv250115866Proof.small_q_ne_zero hq0 hq16 hz_re (by linarith) hzero
  · exact Arxiv250115866Proof.large_q_ne_zero hq16 hq1 hz_re hge5 hzero
