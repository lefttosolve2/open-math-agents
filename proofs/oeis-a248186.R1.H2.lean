import OMAReductions.R_oeis_a248186_R1

open OMA.S_oeis_a248186

private lemma tail_eq (k : ℕ) :
    tail k = 1 / (3 * ((k : ℝ) + 1) * (k + 2) * (k + 3)) := by
  unfold tail
  have hsum : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (1 : ℝ) / (((i : ℝ) + 1) * (i + 2) * (i + 3) * (i + 4)) =
        1 / 18 - 1 / (3 * ((m : ℝ) + 1) * (m + 2) * (m + 3)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring
  rw [hsum k]
  ring

private lemma r_pos : 0 < r := by
  unfold r
  positivity

private lemma r_cube : r ^ 3 = 1 / 3 := by
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma two_lt_threshold {n : ℕ} (hn : 2 < n) : 2 < threshold n := by
  unfold threshold
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hrp : 0 < r := r_pos
  have hr3 : r ^ 3 = 1 / 3 := r_cube
  have h3r : 2 < 3 * r := by
    have hpow : (2 : ℝ) ^ 3 < (3 * r) ^ 3 := by
      have : (3 * r) ^ 3 = 27 * r ^ 3 := by ring
      rw [this, hr3]
      norm_num
    nlinarith [sq_nonneg (3 * r - 2)]
  have hpos : 0 < r ^ 2 / (n : ℝ) := by positivity
  nlinarith

theorem OMA.solution : OMA.R_oeis_a248186_R1.H2 := by
  intro n hn m ⟨hm_pos, htail⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht2 : 2 < threshold n := two_lt_threshold hn
  rw [tail_eq] at htail
  have hden_pos : 0 < 3 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by positivity
  have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
  rw [div_lt_div_iff₀ hden_pos hn3_pos] at htail
  have hnat : n ^ 3 < 3 * (m + 1) * (m + 2) * (m + 3) := by
    have : ((n ^ 3 : ℕ) : ℝ) < ((3 * (m + 1) * (m + 2) * (m + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hnat_ge : n ^ 3 + 1 ≤ 3 * (m + 1) * (m + 2) * (m + 3) := hnat
  have hreal_ge : (n : ℝ) ^ 3 + 1 ≤ 3 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
    exact_mod_cast hnat_ge
  have hcube_sub : 3 * ((threshold n) ^ 3 - threshold n) = (n : ℝ) ^ 3 + 1 / (3 * (n : ℝ) ^ 3) := by
    unfold threshold
    have hr3 : r ^ 3 = 1 / 3 := r_cube
    have hr6 : r ^ 6 = 1 / 9 := by
      calc r ^ 6 = (r ^ 3) ^ 2 := by ring
        _ = (1 / 3) ^ 2 := by rw [hr3]
        _ = 1 / 9 := by norm_num
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h1 : 3 * ((r * (n : ℝ) + r ^ 2 / (n : ℝ)) ^ 3 - (r * (n : ℝ) + r ^ 2 / (n : ℝ))) =
        3 * r ^ 3 * (n : ℝ) ^ 3 + 3 * (3 * r ^ 3 - 1) * (r * (n : ℝ) + r ^ 2 / (n : ℝ)) +
          3 * r ^ 6 / (n : ℝ) ^ 3 := by
      field_simp
      ring
    rw [h1, hr3, hr6]
    field_simp
    ring
  have hsmall : 1 / (3 * (n : ℝ) ^ 3) < 1 := by
    rw [div_lt_one (by positivity)]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hcmp : (threshold n) ^ 3 - threshold n < ((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2) := by
    have hfac : 3 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) =
        3 * (((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2)) := by ring
    linarith
  have hlt_t : threshold n < (m : ℝ) + 2 := by
    by_contra hle
    push Not at hle
    have hdiff : ((threshold n) ^ 3 - threshold n) - (((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2)) =
        (threshold n - ((m : ℝ) + 2)) *
          ((threshold n) ^ 2 + threshold n * ((m : ℝ) + 2) + ((m : ℝ) + 2) ^ 2 - 1) := by ring
    have hf1 : 0 ≤ threshold n - ((m : ℝ) + 2) := by linarith
    have hf2 : 0 ≤ (threshold n) ^ 2 + threshold n * ((m : ℝ) + 2) + ((m : ℝ) + 2) ^ 2 - 1 := by
      nlinarith
    linarith [mul_nonneg hf1 hf2]
  have hfl : ⌊threshold n - 1⌋₊ < m + 1 :=
    (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  omega
