import OMAStatements.S_mo_485549
import Mathlib

open OMA.S_mo_485549

/-! Proof: all decimal digits of `x` are `0` or `7`. Writing `x · 10^m = N_m + T_m` with
`N_{m+1} = 10 N_m + d_m` and tail `0 ≤ T_m ≤ 7/9 < 1`, we get `⌊x · 10^m⌋ = N_m`, whose last decimal
digit is `d_{m-1} ∈ {0, 7}`. A base-`10^n` digit of `x` is `N_m mod 10^n` with `m = n(i+1)`, so its
last decimal digit is `0` or `7` and it is never `1`: the one-letter word `1` has frequency `0`,
not `10^{-n}`. -/

private theorem dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig; split_ifs <;> simp

private theorem dig_le (j : ℕ) : (dig j : ℝ) ≤ 7 := by
  rcases dig_cases j with h | h <;> rw [h] <;> norm_num

private def N : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * N m + dig m

private noncomputable def T (m : ℕ) : ℝ := ∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)

private theorem summ (m : ℕ) : Summable fun j : ℕ => (dig (j + m) : ℝ) / 10 ^ (j + 1) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_left 7)
  rw [div_eq_mul_inv, ← inv_pow, pow_succ]
  have := dig_le (j + m)
  have h0 : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ j := by positivity
  rw [one_div]
  nlinarith

private theorem T_nonneg (m : ℕ) : 0 ≤ T m := tsum_nonneg fun j => by positivity

private theorem T_lt (m : ℕ) : T m < 1 := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_left
    (7 / 10)
  have hle : T m ≤ ∑' j : ℕ, 7 / 10 * (1 / 10 : ℝ) ^ j := by
    refine (summ m).tsum_le_tsum (fun j => ?_) hg
    rw [div_eq_mul_inv, ← inv_pow, pow_succ, one_div]
    have := dig_le (j + m)
    have h0 : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ j := by positivity
    nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith [show (7 / 10 : ℝ) * (1 - 1 / 10)⁻¹ = 7 / 9 by norm_num]

private theorem split (m : ℕ) : x * 10 ^ m = N m + T m := by
  induction m with
  | zero => simp [N, T, x]
  | succ m ih =>
    have h := (summ m).tsum_eq_zero_add
    have e : (∑' j : ℕ, (dig (j + 1 + m) : ℝ) / 10 ^ (j + 1 + 1)) * 10 = T (m + 1) := by
      rw [← tsum_mul_right]
      unfold T
      congr 1
      funext j
      rw [show j + 1 + m = j + (m + 1) by ring, pow_succ]
      field_simp
    calc x * 10 ^ (m + 1) = (x * 10 ^ m) * 10 := by ring
      _ = (N m + T m) * 10 := by rw [ih]
      _ = N m * 10 + dig m + (∑' j : ℕ, (dig (j + 1 + m) : ℝ) / 10 ^ (j + 1 + 1)) * 10 := by
          rw [T, h]; simp only [zero_add, pow_one]; ring
      _ = N (m + 1) + T (m + 1) := by rw [e, N]; push_cast; ring

private theorem floor_eq (m : ℕ) : ⌊x * 10 ^ m⌋ = (N m : ℤ) := by
  rw [Int.floor_eq_iff, split]
  push_cast
  exact ⟨by linarith [T_nonneg m], by linarith [T_lt m]⟩

private theorem N_mod (m : ℕ) : N (m + 1) % 10 = dig m := by
  have : dig m < 10 := by rcases dig_cases m with h | h <;> omega
  simp only [N]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have hb : 1 < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have hnever : ∀ i, digit (10 ^ n) x i ≠ 1 := by
    intro i hi
    unfold digit at hi
    have e : x * ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = x * 10 ^ (n * i + (n - 1) + 1) := by
      push_cast
      rw [← pow_mul]
      congr 2
      have : 1 ≤ n := hn
      rw [show n * i + (n - 1) + 1 = n * (i + 1) by
        rw [Nat.mul_succ]; omega]
    rw [e, floor_eq, Int.toNat_natCast] at hi
    have h10 : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega)
    have := congrArg (· % 10) hi
    rw [Nat.mod_mod_of_dvd _ h10, N_mod] at this
    rcases dig_cases (n * i + (n - 1)) with h | h <;> rw [h] at this <;> norm_num at this
  have ht := hnorm 1 (fun _ => 1) (fun _ => hb)
  have hzero : (fun N : ℕ => (((Finset.range N).filter fun i =>
      ∀ t : Fin 1, digit (10 ^ n) x (i + t) = (fun _ => 1) t).card : ℝ) / N) = fun _ => 0 := by
    funext M
    rw [Finset.card_eq_zero.2]
    · simp
    · rw [Finset.filter_eq_empty_iff]
      intro i _ h
      exact hnever i (by simpa using h 0)
  rw [hzero] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  have hpos : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
