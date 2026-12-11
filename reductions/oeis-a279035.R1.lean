import OMAStatements.S_oeis_a279035

-- Reduction oeis-a279035.R1 of Schoenfield's column-sum conjecture.
-- Credit: @para1lel
-- A decimal column is a base-five digit sum plus five times a quotient-parity sum.

namespace OMA.R_oeis_a279035_R1

open Filter Topology
open OMA.S_oeis_a279035 (a)

/-- The mean base-five digit of the power of two tends to the uniform digit mean. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    let x : ℕ := 2 ^ (n - 1)
    let L := Nat.log 5 x + 1
    ((∑ j ∈ Finset.range L, (x / 5 ^ j) % 5 : ℕ) : ℝ) / L) atTop (𝓝 2)

/-- The successive higher prefixes in base five are asymptotically balanced in parity. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let x : ℕ := 2 ^ (n - 1)
    let L := Nat.log 5 x + 1
    ((∑ j ∈ Finset.range L, (x / 5 ^ (j + 1)) % 2 : ℕ) : ℝ) / L) atTop (𝓝 (1 / 2))

theorem column_digit_cancel {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    (2 ^ (k - 1) / 10 ^ (k - n)) % 10 = (2 ^ (n - 1) / 5 ^ (k - n)) % 10 := by
  have hexp : k - 1 = (n - 1) + (k - n) := by omega
  have hpow : (10 : ℕ) ^ (k - n) = 2 ^ (k - n) * 5 ^ (k - n) := by
    rw [← mul_pow]
    rfl
  rw [hexp, pow_add, hpow, mul_comm (2 ^ (n - 1)), Nat.mul_div_mul_left _ _ (by positivity)]

theorem quotient_digit_split (x j : ℕ) :
    (x / 5 ^ j) % 10 = (x / 5 ^ j) % 5 + 5 * ((x / 5 ^ (j + 1)) % 2) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  generalize x / 5 ^ j = y
  omega

theorem column_sum_split {n : ℕ} (hn : 1 ≤ n) :
    let x : ℕ := 2 ^ (n - 1)
    let L := Nat.log 5 x + 1
    a n = (∑ j ∈ Finset.range L, (x / 5 ^ j) % 5) +
      5 * (∑ j ∈ Finset.range L, (x / 5 ^ (j + 1)) % 2) := by
  let x : ℕ := 2 ^ (n - 1)
  let L := Nat.log 5 x + 1
  have hx : x < 5 ^ L := Nat.lt_pow_succ_log_self (by decide) x
  have hshort : L ≤ n + 1 := by
    have hx' : x < 5 ^ (n + 1) := by
      calc
        x ≤ 5 ^ (n - 1) := by unfold x; gcongr <;> decide
        _ < 5 ^ (n + 1) := pow_lt_pow_right₀ (by decide) (by omega)
    have hx₀ : x ≠ 0 := by dsimp [x]; positivity
    exact Nat.succ_le_iff.2 ((Nat.log_lt_iff_lt_pow (by decide : 1 < (5 : ℕ)) hx₀).2 hx')
  have hrow : a n = ∑ j ∈ Finset.range (n + 1), (x / 5 ^ j) % 10 := by
    rw [a, Finset.sum_Ico_eq_sum_range, show 2 * n + 1 - n = n + 1 by omega]
    apply Finset.sum_congr rfl
    intro j _
    simpa [x] using column_digit_cancel hn (show n ≤ n + j by omega)
  have hsupport : (∑ j ∈ Finset.range L, (x / 5 ^ j) % 10) =
      ∑ j ∈ Finset.range (n + 1), (x / 5 ^ j) % 10 := by
    apply Finset.sum_subset (Finset.range_mono hshort)
    intro j _ hj
    have hLj : L ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.2 h))
    have hzero : x / 5 ^ j = 0 := Nat.div_eq_of_lt (hx.trans_le (pow_le_pow_right₀ (by decide) hLj))
    rw [hzero, Nat.zero_mod]
  change a n = (∑ j ∈ Finset.range L, (x / 5 ^ j) % 5) +
      5 * (∑ j ∈ Finset.range L, (x / 5 ^ (j + 1)) % 2)
  rw [hrow, ← hsupport]
  simp_rw [quotient_digit_split, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem base_five_length_limit :
    Tendsto (fun n : ℕ => ((Nat.log 5 (2 ^ (n - 1)) + 1 : ℕ) : ℝ) / n)
      atTop (𝓝 (Real.logb 5 2)) := by
  let c := Real.logb 5 2
  let L (n : ℕ) := Nat.log 5 (2 ^ (n - 1)) + 1
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hscaled : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / n) * c) atTop (𝓝 c) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const c
  have hbounds (n : ℕ) : (n - 1 : ℕ) * c ≤ (L n : ℝ) ∧ (L n : ℝ) ≤ (n - 1 : ℕ) * c + 1 := by
    have hx : 2 ^ (n - 1) < 5 ^ L n := Nat.lt_pow_succ_log_self (by decide) _
    have hy : 5 ^ Nat.log 5 (2 ^ (n - 1)) ≤ 2 ^ (n - 1) := Nat.pow_log_le_self 5 (by positivity)
    have hx' : (2 : ℝ) ^ (n - 1) < (5 : ℝ) ^ L n := by exact_mod_cast hx
    have hy' : (5 : ℝ) ^ Nat.log 5 (2 ^ (n - 1)) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hy
    have hlo := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 5) (by positivity) hx'
    have hhi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) (by positivity) hy'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlo hhi
    refine ⟨hlo.le, ?_⟩
    simp only [L, Nat.cast_add, Nat.cast_one]
    simpa only [c, add_comm] using add_le_add_right hhi 1
  have hscale {n : ℕ} (hn : 1 ≤ n) : (1 - (1 : ℝ) / n) * c = ((n - 1 : ℕ) * c) / n := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  change Tendsto (fun n : ℕ => (L n : ℝ) / n) atTop (𝓝 c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hscaled (by simpa only [add_zero] using hscaled.add hinv) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hscale hn]
    exact div_le_div_of_nonneg_right (hbounds n).1 (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hscale hn, ← add_div]
    exact div_le_div_of_nonneg_right (hbounds n).2 (Nat.cast_nonneg n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279035.main := by
  intro hdigit hparity
  let x (n : ℕ) : ℕ := 2 ^ (n - 1)
  let L (n : ℕ) := Nat.log 5 (x n) + 1
  let D (n : ℕ) := ∑ j ∈ Finset.range (L n), (x n / 5 ^ j) % 5
  let E (n : ℕ) := ∑ j ∈ Finset.range (L n), (x n / 5 ^ (j + 1)) % 2
  have hD : Tendsto (fun n : ℕ => (D n : ℝ) / L n) atTop (𝓝 2) := hdigit
  have hE : Tendsto (fun n : ℕ => (E n : ℝ) / L n) atTop (𝓝 (1 / 2)) := hparity
  have hL : Tendsto (fun n : ℕ => (L n : ℝ) / n) atTop (𝓝 (Real.logb 5 2)) := base_five_length_limit
  have h := (hD.add (hE.const_mul 5)).mul hL
  rw [show (2 : ℝ) + 5 * (1 / 2) = 9 / 2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hsplit : a n = D n + 5 * E n := column_sum_split hn
  have hL' : (L n : ℝ) ≠ 0 := by dsimp [L]; positivity
  change ((D n : ℝ) / L n + 5 * ((E n : ℝ) / L n)) * ((L n : ℝ) / n) = (a n : ℝ) / n
  have hcast : (a n : ℝ) = (D n : ℝ) + 5 * (E n : ℝ) := by exact_mod_cast hsplit
  rw [hcast]
  rw [← mul_div_assoc (5 : ℝ) (E n : ℝ), ← add_div, div_mul_div_cancel₀ hL']

end OMA.R_oeis_a279035_R1
