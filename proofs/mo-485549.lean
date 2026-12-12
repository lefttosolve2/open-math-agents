import OMAStatements.S_mo_485549
import Mathlib

namespace OMA485549

open OMA.S_mo_485549

theorem dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig; split_ifs <;> simp

theorem dig_le (j : ℕ) : (dig j : ℝ) ≤ 7 := by
  rcases dig_cases j with h | h <;> rw [h] <;> norm_num

theorem summ (M : ℕ) : Summable (fun j : ℕ => (dig (j + M) : ℝ) / 10 ^ (j + 1)) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => div_le_div_of_nonneg_right (dig_le _) (by positivity))
  have : Summable (fun j : ℕ => (7 / 10 : ℝ) * (1 / 10) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  convert this using 1
  funext j; rw [one_div, inv_pow, pow_succ]; field_simp

theorem tail_bounds (M : ℕ) : 0 ≤ ∑' j : ℕ, (dig (j + M) : ℝ) / 10 ^ (j + 1) ∧
    ∑' j : ℕ, (dig (j + M) : ℝ) / 10 ^ (j + 1) < 1 := by
  constructor
  · exact tsum_nonneg (fun j => by positivity)
  · have hg : HasSum (fun j : ℕ => (7 / 10 : ℝ) * (1 / 10) ^ j) ((7 / 10) * (1 - 1 / 10)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∑' j : ℕ, (dig (j + M) : ℝ) / 10 ^ (j + 1) ≤ (7 / 10) * (1 - 1 / 10)⁻¹ := by
      apply hasSum_le _ (summ M).hasSum hg
      intro j
      rw [pow_succ]
      have := dig_le (j + M)
      rw [show (7 / 10 : ℝ) * (1 / 10) ^ j = 7 / (10 ^ j * 10) by
        rw [one_div, inv_pow]; field_simp]
      exact div_le_div_of_nonneg_right this (by positivity)
    norm_num at hle
    linarith

theorem summ0 : Summable (fun j : ℕ => (dig j : ℝ) / 10 ^ (j + 1)) := by
  simpa using summ 0

theorem floor_eq (m : ℕ) :
    ⌊x * 10 ^ (m + 1)⌋ = ((∑ j ∈ Finset.range (m + 1), dig j * 10 ^ (m - j) : ℕ) : ℤ) := by
  have hsplit := summ0.sum_add_tsum_nat_add (m + 1)
  have hx : x * 10 ^ (m + 1) = ((∑ j ∈ Finset.range (m + 1), dig j * 10 ^ (m - j) : ℕ) : ℝ) +
      ∑' j : ℕ, (dig (j + (m + 1)) : ℝ) / 10 ^ (j + 1) := by
    unfold x
    rw [← hsplit, add_mul, Finset.sum_mul, ← tsum_mul_right]
    push_cast
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have : (10 : ℝ) ^ (m + 1) = 10 ^ (j + 1) * 10 ^ (m - j) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    · congr 1
      funext j
      rw [show j + (m + 1) + 1 = (j + 1) + (m + 1) by ring, pow_add]
      field_simp
  rw [hx, Int.floor_eq_iff]
  obtain ⟨h0, h1⟩ := tail_bounds (m + 1)
  push_cast
  constructor <;> linarith

theorem mod_ten (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), dig j * 10 ^ (m - j)) % 10 = dig m := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hdvd : 10 ∣ ∑ j ∈ Finset.range m, dig j * 10 ^ (m - j) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    apply Dvd.dvd.mul_left
    exact dvd_pow_self 10 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  rcases dig_cases m with h | h <;> rw [h] <;> omega

theorem digit_ne_one (n i : ℕ) (hn : 1 ≤ n) : digit (10 ^ n) x i ≠ 1 := by
  unfold digit
  obtain ⟨m, hm⟩ : ∃ m, n * (i + 1) = m + 1 := ⟨n * (i + 1) - 1, by
    have : 1 ≤ n * (i + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  have e : x * ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = x * 10 ^ (m + 1) := by
    push_cast; rw [← pow_mul, hm]
  rw [e, floor_eq, Int.toNat_natCast]
  intro h
  have h10 : (10 : ℕ) ∣ 10 ^ n := dvd_pow_self 10 (by omega)
  have := congrArg (· % 10) h
  rw [Nat.mod_mod_of_dvd _ h10, mod_ten] at this
  rcases dig_cases m with h' | h' <;> rw [h'] at this <;> simp at this

end OMA485549

open OMA.S_mo_485549 OMA485549 in
theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have h1 : (1 : ℕ) < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have ht := hnorm 1 (fun _ => 1) (fun _ => h1)
  have hz : (fun N : ℕ => (((Finset.range N).filter fun i => ∀ t : Fin 1,
      digit (10 ^ n) x (i + t) = (fun _ => 1) t).card : ℝ) / N) = fun _ => 0 := by
    funext N
    rw [Finset.filter_false_of_mem]
    · simp
    · intro i _ hall
      have := hall 0
      simp only [Fin.val_zero, add_zero] at this
      exact digit_ne_one n i hn this
  rw [hz] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  have hpos : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
