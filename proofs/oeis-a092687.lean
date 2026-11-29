import OMAStatements.S_oeis_a092687

/-!
# Growth of A092687

With G(n) the sum over antidiagonals of C(i, j) (3/4)^j, we have G(n+2) = G(n+1) + (3/4) G(n), so
4 * 2^n * G(n) = 3^(n+1) + (-1)^n. Hence the sum over k of C(n-k, k) 2^(n-2k) 3^k equals
(3^(n+1) + (-1)^n)/4. Strong induction on the recurrence then gives
3^n/(n+1) <= a(n) <= 3^n. Since (n+1)^(1/n) tends to 1, a(n)^(1/n) tends to 3.
-/

namespace OMA.P_oeis_a092687

open Finset Filter
open scoped Topology

/-- weighted Fibonacci polynomial sum -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, (Nat.choose p.1 p.2 : ℝ) * (3 / 4 : ℝ) ^ p.2

theorem G_rec (n : ℕ) : G (n + 2) = G (n + 1) + (3 / 4) * G n := by
  unfold G
  rw [Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_succ']
  simp only [Finset.sum_cons, Finset.sum_map]
  simp [Nat.choose_succ_succ, Finset.sum_add_distrib, add_mul, pow_succ, Finset.mul_sum]
  rw [add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem G_zero : G 0 = 1 := by simp [G]

theorem G_one : G 1 = 1 := by
  simp [G, Finset.Nat.antidiagonal_succ]

theorem G_closed (n : ℕ) : G n * 4 * 2 ^ n = 3 ^ (n + 1) + (-1) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [G_zero]; norm_num
    · rw [G_one]; norm_num
    · rw [G_rec]
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have e : (G (n + 1) + 3 / 4 * G n) * 4 * 2 ^ (n + 2) =
          2 * (G (n + 1) * 4 * 2 ^ (n + 1)) + 3 * (G n * 4 * 2 ^ n) := by ring
      rw [e, h1, h0]
      ring

theorem G_eq_range (n : ℕ) :
    G n = ∑ k ∈ range (n / 2 + 1), ((n - k).choose k : ℝ) * (3 / 4 : ℝ) ^ k := by
  unfold G
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end OMA.P_oeis_a092687

namespace OMA.P_oeis_a092687

open Finset Filter
open scoped Topology

theorem key_sum (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (3 : ℝ) ^ k =
      2 ^ n * G n := by
  rw [G_eq_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have e : (2 : ℝ) ^ n = 2 ^ (n - 2 * k) * 4 ^ k := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  rw [e, div_pow]
  field_simp

theorem neg_one_pow_bounds (n : ℕ) : -1 ≤ ((-1 : ℝ) ^ n) ∧ ((-1 : ℝ) ^ n) ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

theorem three_pow_ge (n : ℕ) : (n : ℝ) + 1 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    nlinarith

theorem upper (a : ℕ → ℕ) (h0 : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k) :
    ∀ n, (a n : ℝ) ≤ 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rw [h0]; norm_num
    · rw [hrec n hn]
      push_cast
      calc ∑ k ∈ range (n / 2 + 1), ((n - k).choose k : ℝ) * 2 ^ (n - 2 * k) * (a k : ℝ)
          ≤ ∑ k ∈ range (n / 2 + 1), ((n - k).choose k : ℝ) * 2 ^ (n - 2 * k) * (3 : ℝ) ^ k := by
            apply Finset.sum_le_sum
            intro k hk
            rw [Finset.mem_range] at hk
            apply mul_le_mul_of_nonneg_left (ih k (by omega))
            positivity
        _ = 2 ^ n * G n := key_sum n
        _ ≤ 3 ^ n := by
            have hc := G_closed n
            have hb := neg_one_pow_bounds n
            have h1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
            have e : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by ring
            nlinarith

theorem lower (a : ℕ → ℕ) (h0 : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k) :
    ∀ n : ℕ, (3 : ℝ) ^ n / ((n : ℝ) + 1) ≤ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [h0]; norm_num
    · rw [hrec 1 (by omega)]
      simp [h0]
      norm_num
    · rw [hrec (n + 1 + 1) (by omega), Nat.cast_sum]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      set N := n + 1 + 1 with hN
      have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      calc (3 : ℝ) ^ N / ((N : ℝ) + 1)
          ≤ 2 / ((N : ℝ) + 2) * (2 ^ N * G N) := by
            have hc := G_closed N
            have hb := neg_one_pow_bounds N
            have h3 := three_pow_ge N
            have e : (3 : ℝ) ^ (N + 1) = 3 * 3 ^ N := by ring
            have hN2 : (2 : ℝ) ≤ N := by
              have : 2 ≤ N := by omega
              exact_mod_cast this
            rw [div_le_iff₀ (by positivity)]
            rw [show 2 / ((N : ℝ) + 2) * (2 ^ N * G N) * ((N : ℝ) + 1) =
              (G N * 4 * 2 ^ N) * ((N : ℝ) + 1) / (2 * ((N : ℝ) + 2)) by field_simp; ring]
            rw [le_div_iff₀ (by positivity), hc]
            nlinarith
        _ = ∑ k ∈ range (N / 2 + 1), ((N - k).choose k : ℝ) * 2 ^ (N - 2 * k) * (3 : ℝ) ^ k *
              (2 / ((N : ℝ) + 2)) := by
            rw [← Finset.sum_mul, key_sum]; ring
        _ ≤ ∑ k ∈ range (N / 2 + 1), ((N - k).choose k : ℝ) * 2 ^ (N - 2 * k) * (a k : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [Finset.mem_range] at hk
            have hk' : k < N := by omega
            have ihk := ih k hk'
            have hfrac : 2 / ((N : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : (2 : ℝ) * k ≤ N := by
                have : 2 * k ≤ N := by omega
                exact_mod_cast this
              linarith
            have h3k : (3 : ℝ) ^ k * (2 / ((N : ℝ) + 2)) ≤ (a k : ℝ) := by
              calc (3 : ℝ) ^ k * (2 / ((N : ℝ) + 2)) ≤ (3 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hfrac (by positivity)
                _ = (3 : ℝ) ^ k / ((k : ℝ) + 1) := by ring
                _ ≤ a k := ihk
            calc ((N - k).choose k : ℝ) * 2 ^ (N - 2 * k) * (3 : ℝ) ^ k * (2 / ((N : ℝ) + 2))
                = ((N - k).choose k : ℝ) * 2 ^ (N - 2 * k) * ((3 : ℝ) ^ k * (2 / ((N : ℝ) + 2))) := by
                  ring
              _ ≤ ((N - k).choose k : ℝ) * 2 ^ (N - 2 * k) * (a k : ℝ) :=
                  mul_le_mul_of_nonneg_left h3k (by positivity)

theorem main_proof (a : ℕ → ℕ) (h0 : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 3) := by
  have hup := upper a h0 hrec
  have hlo := lower a h0 hrec
  -- (n+1)^(1/n) tends to 1
  have hlim1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine h.congr' ?_
    filter_upwards with n
    simp only [Function.comp, one_mul]
    congr 1
    ring
  have hlim3 : Tendsto (fun n : ℕ => 3 / ((n : ℝ) + 1) ^ ((1 : ℝ) / n)) atTop (𝓝 3) := by
    have := hlim1.inv₀ (by norm_num)
    have h2 := this.const_mul 3
    simp only [inv_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards with n
    exact (div_eq_mul_inv _ _).symm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim3 tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℕ) ≠ 0 := by omega
    have h1 : (3 : ℝ) ^ n / ((n : ℝ) + 1) ≤ a n := hlo n
    have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ n / ((n : ℝ) + 1) := by positivity
    calc 3 / ((n : ℝ) + 1) ^ ((1 : ℝ) / n)
        = ((3 : ℝ) ^ n / ((n : ℝ) + 1)) ^ ((1 : ℝ) / n) := by
          rw [Real.div_rpow (by positivity) (by positivity), one_div,
            Real.pow_rpow_inv_natCast (by norm_num) hn0]
      _ ≤ (a n : ℝ) ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hpos h1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℕ) ≠ 0 := by omega
    calc (a n : ℝ) ^ ((1 : ℝ) / n) ≤ ((3 : ℝ) ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (by positivity) (hup n) (by positivity)
      _ = 3 := by rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn0]

end OMA.P_oeis_a092687

theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main := by
  intro a h0 hrec
  exact OMA.P_oeis_a092687.main_proof a h0 hrec
