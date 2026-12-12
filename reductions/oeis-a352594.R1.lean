import OMAStatements.S_oeis_a352594

/-!
Source: https://oeis.org/A352594
Credit: @max-otc

At a zero digit the normalized remainder either returns to the zero branch
in one step, or produces a one and returns in two steps. The cut between
these possibilities is the reciprocal of the golden ratio.
-/

namespace OMA.R_oeis_a352594_R1

open OMA.S_oeis_a352594 Real Filter
open scoped Topology

private theorem normalized_step (j : ℕ) :
    goldenRatio ^ (j + 1) * rem (j + 1) = goldenRatio *
      (goldenRatio ^ j * rem j - if 1 ≤ goldenRatio ^ j * rem j then 1 else 0) := by
  have hp : 0 < goldenRatio ^ j := pow_pos goldenRatio_pos _
  have hunit : goldenRatio ^ j * (goldenRatio⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]
  have hc : (goldenRatio⁻¹) ^ j ≤ rem j ↔ 1 ≤ goldenRatio ^ j * rem j := by
    rw [← hunit]
    exact (mul_le_mul_iff_of_pos_left hp).symm
  rw [rem, pow_succ]
  by_cases h : (goldenRatio⁻¹) ^ j ≤ rem j
  · rw [if_pos h, if_pos (hc.1 h), ← hunit]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
    ring

private theorem normalized_bounds (j : ℕ) :
    0 ≤ goldenRatio ^ j * rem j ∧ goldenRatio ^ j * rem j < goldenRatio := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, rem]
    refine ⟨sqrt_nonneg _, (sqrt_lt' goldenRatio_pos).2 ?_⟩
    rw [goldenRatio_sq]
    linarith
  | succ j ih =>
    rw [normalized_step]
    split
    · rename_i h
      constructor
      · exact mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr h)
      · have hlt : goldenRatio * (goldenRatio ^ j * rem j - 1) < goldenRatio * (goldenRatio - 1) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right ih.2 _) goldenRatio_pos
        have hone : goldenRatio * (goldenRatio - 1) = 1 := by nlinarith only [goldenRatio_sq]
        rw [hone] at hlt
        exact hlt.trans one_lt_goldenRatio
    · rename_i h
      rw [sub_zero]
      exact ⟨mul_nonneg goldenRatio_pos.le ih.1,
        (mul_lt_mul_of_pos_left (lt_of_not_ge h) goldenRatio_pos).trans_eq (mul_one _)⟩

private theorem digit_from_normalized (j : ℕ) :
    (a (j + 1) : ℝ) = if 1 ≤ goldenRatio ^ j * rem j then 1 else 0 := by
  have hp : 0 < goldenRatio ^ j := pow_pos goldenRatio_pos _
  have hunit : goldenRatio ^ j * (goldenRatio⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]
  have hc : (goldenRatio⁻¹) ^ j ≤ rem j ↔ 1 ≤ goldenRatio ^ j * rem j := by
    rw [← hunit]
    exact (mul_le_mul_iff_of_pos_left hp).symm
  simp only [a, Nat.add_sub_cancel, hc, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem short_return_indicator (j : ℕ) :
    (if goldenRatio ^ j * rem j < goldenRatio⁻¹ then (1 : ℝ) else 0) =
      1 - (a (j + 1) : ℝ) - (a (j + 2) : ℝ) := by
  have hφ := goldenRatio_pos
  have hcut : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hm : goldenRatio * (goldenRatio - 1) = 1 := by nlinarith only [goldenRatio_sq]
  rw [digit_from_normalized j, show j + 2 = (j + 1) + 1 by omega,
    digit_from_normalized (j + 1), normalized_step]
  by_cases h : 1 ≤ goldenRatio ^ j * rem j
  · have hle : ¬ goldenRatio ^ j * rem j < goldenRatio⁻¹ := not_lt_of_ge (hcut.le.trans h)
    have hlt : goldenRatio * (goldenRatio ^ j * rem j - 1) < 1 :=
      (mul_lt_mul_of_pos_left (sub_lt_sub_right (normalized_bounds j).2 1) hφ).trans_eq hm
    rw [if_neg hle, if_pos h, if_neg (not_le.mpr hlt)]
    norm_num
  · have he : goldenRatio ^ j * rem j < goldenRatio⁻¹ ↔
        goldenRatio * (goldenRatio ^ j * rem j) < 1 := by
      calc
        _ ↔ goldenRatio * (goldenRatio ^ j * rem j) < goldenRatio * goldenRatio⁻¹ :=
          (mul_lt_mul_iff_of_pos_left hφ).symm
        _ ↔ _ := by rw [mul_inv_cancel₀ goldenRatio_ne_zero]
    rw [if_neg h, sub_zero, sub_zero]
    by_cases hh : 1 ≤ goldenRatio * (goldenRatio ^ j * rem j)
    · rw [if_pos hh, if_neg (fun ht => (not_lt_of_ge hh) (he.1 ht))]
      norm_num
    · rw [if_neg hh, if_pos (he.2 (lt_of_not_ge hh))]
      norm_num

private theorem prefix_shift (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (j + 1)) - (∑ j ∈ Finset.range n, f j) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih]

private theorem trimmed_ratio_limit (L Z : ℕ → ℝ) (I : ℝ → ℕ → ℝ) {u : ℝ}
    (hle : ∀ t : ℝ, 0 < t → ∀ n, I t n / Z n ≤ L n / Z n)
    (hi : ∀ t : ℝ, 0 < t → 2 * t < u → Tendsto (fun n => I t n / Z n) atTop (𝓝 (u - 2 * t)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 2 * t < u ∧ 2 * t < ε ∧
      ∀ᶠ n in atTop, L n / Z n - I t n / Z n ≤ ε) :
    Tendsto (fun n => L n / Z n) atTop (𝓝 u) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨t, ht₀, htu, htε, htail⟩ := ht (ε / 4) (by positivity)
  have hc := Metric.tendsto_nhds.1 (hi t ht₀ htu) (ε / 4) (by positivity)
  filter_upwards [htail, hc] with n hn hcn
  have hlo := hle t ht₀ n
  rw [Real.dist_eq, abs_lt] at hcn ⊢
  exact ⟨by linarith only [hcn.1, hlo, htε, hε], by linarith only [hcn.2, hn, ht₀, hε]⟩

private theorem ratio_constant : (1 - goldenRatio⁻¹) / (2 - goldenRatio⁻¹) =
    1 / (sqrt 5 * goldenRatio) := by
  have hi : goldenRatio⁻¹ = goldenRatio - 1 := by
    symm
    rw [← one_div]
    exact (eq_div_iff goldenRatio_ne_zero).2 (by nlinarith only [goldenRatio_sq])
  have hs : sqrt 5 = 2 * goldenRatio - 1 := by
    rw [goldenRatio]
    ring
  rw [hi, hs]
  have hnonzero : (2 * goldenRatio - 1) * goldenRatio ≠ 0 :=
    mul_ne_zero (by linarith [one_lt_goldenRatio]) goldenRatio_ne_zero
  apply (div_eq_div_iff (by linarith [goldenRatio_lt_two]) hnonzero).2
  have hprod : (2 * goldenRatio - 1) * goldenRatio = goldenRatio + 2 := by nlinarith only [goldenRatio_sq]
  rw [hprod]
  nlinarith only [goldenRatio_sq]

/-- The interior intervals of the one-step return branch have the uniform
conditional frequencies among the visits to the zero-digit branch. -/
def H1 : Prop :=
  let s := fun j : ℕ => goldenRatio ^ j * rem j
  let Z := fun n : ℕ => ∑ j ∈ Finset.range n, if s j < 1 then (1 : ℝ) else 0
  ∀ t : ℝ, 0 < t → 2 * t < goldenRatio⁻¹ → Tendsto (fun n : ℕ =>
    (∑ j ∈ Finset.range n, if t ≤ s j ∧ s j < goldenRatio⁻¹ - t then (1 : ℝ) else 0) / Z n)
    atTop (𝓝 (goldenRatio⁻¹ - 2 * t))

/-- The visits near the two endpoints of the one-step return branch carry
arbitrarily little mass relative to all visits to the zero-digit branch. -/
def H2 : Prop :=
  let s := fun j : ℕ => goldenRatio ^ j * rem j
  let Z := fun n : ℕ => ∑ j ∈ Finset.range n, if s j < 1 then (1 : ℝ) else 0
  let L := fun n : ℕ => ∑ j ∈ Finset.range n, if s j < goldenRatio⁻¹ then (1 : ℝ) else 0
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 2 * t < goldenRatio⁻¹ ∧ 2 * t < ε ∧
    ∀ᶠ n : ℕ in atTop, L n / Z n -
      (∑ j ∈ Finset.range n, if t ≤ s j ∧ s j < goldenRatio⁻¹ - t then (1 : ℝ) else 0) / Z n ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352594.main := by
  intro hi ht
  let s := fun j : ℕ => goldenRatio ^ j * rem j
  let Z := fun n : ℕ => ∑ j ∈ Finset.range n, if s j < 1 then (1 : ℝ) else 0
  let L := fun n : ℕ => ∑ j ∈ Finset.range n, if s j < goldenRatio⁻¹ then (1 : ℝ) else 0
  let I := fun t n => ∑ j ∈ Finset.range n, if t ≤ s j ∧ s j < goldenRatio⁻¹ - t then (1 : ℝ) else 0
  let d := fun j : ℕ => (a (j + 1) : ℝ)
  let W := fun n : ℕ => ∑ j ∈ Finset.range n, d j
  let V := fun n : ℕ => ∑ j ∈ Finset.range n, d (j + 1)
  let A := fun n : ℕ => W n / n
  let E := fun n : ℕ => (V n - W n) / n
  let B := fun n : ℕ => L n / Z n
  have hcut : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hZ₀ (n : ℕ) : 0 ≤ Z n := Finset.sum_nonneg (fun j _ => by split <;> norm_num)
  have hI (t : ℝ) (ht₀ : 0 < t) (n : ℕ) : I t n / Z n ≤ L n / Z n := by
    apply div_le_div_of_nonneg_right _ (hZ₀ n)
    apply Finset.sum_le_sum
    intro j hj
    by_cases hh : t ≤ s j ∧ s j < goldenRatio⁻¹ - t
    · have hj' : s j < goldenRatio⁻¹ := by linarith only [hh.2, ht₀]
      rw [if_pos hh, if_pos hj']
    · rw [if_neg hh]
      split <;> norm_num
  have hB : Tendsto B atTop (𝓝 goldenRatio⁻¹) := trimmed_ratio_limit L Z I hI hi ht
  have hd (j : ℕ) : 0 ≤ d j ∧ d j ≤ 1 := by
    dsimp only [d]
    rw [digit_from_normalized]
    split <;> norm_num
  have hZ (n : ℕ) : Z n = n - W n := by
    have h (j : ℕ) : (if s j < 1 then (1 : ℝ) else 0) = 1 - d j := by
      dsimp only [s, d]
      rw [digit_from_normalized]
      by_cases hj : 1 ≤ goldenRatio ^ j * rem j
      · simp [hj, not_lt_of_ge hj]
      · simp [hj, lt_of_not_ge hj]
    simp only [Z, W, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hL (n : ℕ) : L n = n - W n - V n := by
    simpa only [L, s, W, V, d, Nat.add_assoc, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] using
      (Finset.sum_congr (s₁ := Finset.range n) rfl (fun j _ => short_return_indicator j))
  have hLE (n : ℕ) : L n ≤ Z n := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : s j < goldenRatio⁻¹
    · rw [if_pos h, if_pos (h.trans hcut)]
    · rw [if_neg h]
      split <;> norm_num
  have hZpos (n : ℕ) (hn : 2 ≤ n) : 0 < Z n := by
    have hzero : ∃ j < 2, s j < 1 := by
      by_cases h0 : s 0 < 1
      · exact ⟨0, by decide, h0⟩
      · refine ⟨1, by decide, ?_⟩
        have h0' : 1 ≤ goldenRatio ^ 0 * rem 0 := le_of_not_gt h0
        have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right (normalized_bounds 0).2 1) goldenRatio_pos
        have hunit : goldenRatio * (goldenRatio - 1) = 1 := by nlinarith only [goldenRatio_sq]
        change goldenRatio ^ (0 + 1) * rem (0 + 1) < 1
        rw [normalized_step, if_pos h0']
        exact hlt.trans_eq hunit
    obtain ⟨j, hj, hj'⟩ := hzero
    have h := Finset.single_le_sum (f := fun i => if s i < 1 then (1 : ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_range.mpr (hj.trans_le hn))
    rw [if_pos hj'] at h
    exact zero_lt_one.trans_le h
  have hE : Tendsto E atTop (𝓝 0) := by
    have he (n : ℕ) : |E n| ≤ (1 : ℝ) / n := by
      dsimp only [E, V, W]
      rw [prefix_shift, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact abs_le.mpr ⟨by linarith only [(hd n).1, (hd 0).2], by linarith only [(hd n).2, (hd 0).1]⟩
    have hz := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (1 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using hz.neg) hz
      (fun n => (abs_le.mp (he n)).1) (fun n => (abs_le.mp (he n)).2)
  have hresult : Tendsto A atTop (𝓝 ((1 - goldenRatio⁻¹) / (2 - goldenRatio⁻¹))) := by
    have hd' : (2 : ℝ) - goldenRatio⁻¹ ≠ 0 := by linarith only [hcut]
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hB |>.sub hE).div
      ((tendsto_const_nhds (x := (2 : ℝ))).sub hB) hd'
    simp only [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hz := hZpos n hn
    have hBn : B n ≤ 1 := (div_le_one hz).2 (hLE n)
    have hprod : B n * Z n = L n := div_mul_cancel₀ _ hz.ne'
    have hzn : Z n / n = 1 - A n := by rw [hZ, sub_div, div_self hn']
    have hln : L n / n = 1 - A n - (A n + E n) := by
      dsimp only [A, E]
      rw [hL, sub_div, sub_div, div_self hn', sub_div]
      ring
    have heq : B n * (1 - A n) = 1 - A n - (A n + E n) := by
      calc
        B n * (1 - A n) = L n / n := by rw [← hzn, ← mul_div_assoc, hprod]
        _ = _ := hln
    exact (div_eq_iff (by linarith only [hBn])).2 (by nlinarith only [heq])
  rw [ratio_constant] at hresult
  refine hresult.congr (fun n => ?_)
  have hs : (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) = W n := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [W, d, Nat.add_comm]
  rw [hs]
  simp [A, div_eq_mul_inv, mul_comm]

end OMA.R_oeis_a352594_R1
