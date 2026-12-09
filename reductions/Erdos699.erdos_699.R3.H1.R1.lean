import OMAReductions.R_Erdos699_erdos_699_R3

/-!
# Reduction `R1` of `Erdos699.erdos_699.R3.H1` (`3 i < j ≤ 4 i`)

For `i ≥ 8000`, we prove Erdős 699 outright in two infinite regimes:
* `n ≤ 10 * i`: `E699N3.nagura10` supplies a prime `q ∈ (n - i, n]`, and `E699B3.window` shows
  `q ∣ gcd (n.choose i) (n.choose j)` with `q ≥ i` (valid for any `i < j ≤ n / 2`).
* `14 * i < n`: adapting `E699B3.tail3c` to `j ≤ 4 * i` using `n ^ 5 ≤ j ^ 7 ≤ (4 * i) ^ 7`,
  the midpoint inequality `(2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i`,
  and `E699N3.log_primorial_le` yields a contradiction since `log ((27 * i + 1) / (7 * i + 1)) ≥ log (15 / 4) > 1.3217 > 1.105552`.

This reduces `Erdos699.erdos_699.R3.H1` to:
* `H1`: `i < 8000`;
* `H2`: `8000 ≤ i` and `10 * i < n ≤ 14 * i`.

Credit: @kili1 (building on `@goldjoshua81-dev`'s `R3`).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1

open Real

private theorem log16384_le : Real.log 16384 ≤ 9.7041 := by
  have h : Real.log 16384 = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [E699N3.log2_hi']

private theorem log14_ge : 2.3025 ≤ Real.log 14 := by
  have h : (10 : ℝ) ≤ 14 := by norm_num
  have h10 : Real.log 10 ≤ Real.log 14 := Real.log_le_log (by norm_num) h
  linarith [E699B3.log10_ge]

private theorem tail_base14 (I : ℝ) (hI : 8000 ≤ I) :
    (4 / 7) * (Real.sqrt (14 * I) + 1) * Real.log (Real.sqrt (14 * I)) +
      5 * (Real.log I + 1) ^ 2 + (1105552 / 1000000) * I <
      I * Real.log ((27 * I + 1) / (7 * I + 1)) := by
  set r := Real.sqrt (14 * I) with hrdef
  have hr2 : r ^ 2 = 14 * I := Real.sq_sqrt (by linarith)
  have hr : 334 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrat : Real.log (15 / 4) ≤ Real.log ((27 * I + 1) / (7 * I + 1)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hq := E699B3.log_ratio10_ge
  have hlr := E699B3.log_le_lin r 256 (by linarith) (by norm_num)
  have h256 := E699B3.log256_le
  have hlogr : Real.log r ≤ 4.5452 + r / 256 := by linarith
  have hI0 : 0 < I := by linarith
  have hlogI : Real.log I = 2 * Real.log r - Real.log 14 := by
    have : I = r ^ 2 / 14 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h14 := log14_ge
  have hlI0 : 0 ≤ Real.log I + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ I by linarith)
    linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (7.7879 + r / 128) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]
    linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (4.5452 + r / 256) := by
    apply mul_le_mul_of_nonneg_left hlogr
    positivity
  have step3 : I * 1.3217 ≤ I * Real.log ((27 * I + 1) / (7 * I + 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hI0.le
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr),
    mul_nonneg (sub_nonneg.2 hr) (show (0 : ℝ) ≤ r by linarith)]

private theorem tail_slope14 (I t t0 : ℝ) (hI : 8000 ≤ I) (ht : 0 < t) (ht0 : 334 ≤ t0)
    (h10 : t ^ 10 ≤ (4 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 16384 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (16384 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (4 * I) ^ 7 := h10
        _ = t ^ 7 * (16384 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw5 : 5 ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < 5 ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 16384 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (16384 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (4 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 16384 * I ^ 10 := by ring
          _ = t ^ 10 * (16384 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (8000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 16384 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hlw : Real.log w ≤ w / 2.718 := by
    have h := E699B3.log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have : w / Real.exp 1 ≤ w / 2.718 := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    linarith
  have h16384 := log16384_le
  have hlt : Real.log t ≤ (9.7041 + 7 * (w / 2.718)) / 3 := by linarith
  have hinv : 1 / t0 ≤ 1 / 334 := one_div_le_one_div_of_le (by norm_num) ht0
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 334) := by linarith
  have : (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 334) ≤ w := by
    norm_num
    linarith
  linarith

private theorem tail_incr14 (I t t0 : ℝ) (hI : 1 ≤ I) (ht0 : 0 < t0) (htt : t0 ≤ t)
    (ht02 : t0 ^ 2 = 14 * I) :
    I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (27 * I + 1)) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have hden : 0 < 2 * t ^ 2 + 1 - I := by nlinarith
  have hpos : 0 < (2 * t ^ 2 + 1 - I) / (27 * I + 1) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have key : (t - t0) / t ≤ 1 - (27 * I + 1) / (2 * t ^ 2 + 1 - I) := by
    rw [show 1 - (27 * I + 1) / (2 * t ^ 2 + 1 - I) = (2 * t ^ 2 - 28 * I) / (2 * t ^ 2 + 1 - I) by
      field_simp; ring]
    rw [div_le_div_iff₀ ht hden]
    have h1 : 0 ≤ t - t0 := by linarith
    have h2 : 2 * t ^ 2 - 28 * I = 2 * (t - t0) * (t + t0) := by nlinarith
    rw [h2]
    have h3 : 2 * t ^ 2 + 1 - I ≤ 2 * t * (t + t0) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h1]
  exact mul_le_mul_of_nonneg_left (le_trans key hlog) (by linarith)

private theorem key_real14 (I x S Lp : ℝ) (hI : 8000 ≤ I) (hx : 14 * I < x) (h5 : x ^ 5 ≤ (4 * I) ^ 7)
    (_hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hP : Lp ≤ (1105552 / 1000000) * I + 5 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (7 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (14 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 14 * I := Real.sq_sqrt (by linarith)
  have ht0 : 334 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (4 * I) ^ 7 := by
    rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]
    exact h5
  have hlogx : Real.log x = 2 * Real.log t := by
    rw [← htx, Real.log_pow]
    push_cast
    ring
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by
      have := Real.log_nonneg (show (1 : ℝ) ≤ t by linarith)
      linarith)
    nlinarith
  have hbase := tail_base14 I hI
  rw [← ht0def] at hbase
  have hinc := tail_incr14 I t t0 (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope14 I t t0 hI ht ht0 h10
  have hrhs := E699B3.tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (7 * I + 1) +
      Real.log ((27 * I + 1) / (7 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (27 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  nlinarith

private theorem tail4c (n i j : ℕ) (hi : 8000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 4 * i)
    (hn : 14 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := E699B3.counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := E699B3.seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (4 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := E699B3.gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 334 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact E699B3.prime_bound27' (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj)
      (E699B3.choose_dvd_gcd_mul hij.le)
  have hmid := E699B3.midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 7 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (7 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤
      (primorial i : ℝ) * (n : ℝ) ^ s * ((7 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (8000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 14 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (4 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real14 i n s _ hiR hxR h5R (Nat.cast_nonneg _) hS (E699N3.log_primorial_le i)
  linarith

/-- Finite range `i < 8000` for `3 * i < j ≤ 4 * i`. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < 8000 → 3 * i < j → j ≤ 4 * i → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- Narrow window `8000 ≤ i`, `10 * i < n ≤ 14 * i` for `3 * i < j ≤ 4 * i`. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 8000 ≤ i → 3 * i < j → j ≤ 4 * i → j ≤ n / 2 → 10 * i < n → n ≤ 14 * i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3.H1 := by
  intro h1 h2 n i j hi h3j hj4 hjn
  by_cases hi8 : i < 8000
  · exact h1 n i j hi hi8 h3j hj4 hjn
  · have hi8' : 8000 ≤ i := by omega
    by_cases hn10 : n ≤ 10 * i
    · obtain ⟨q, hq, hxq, hq10⟩ := E699N3.nagura10
        (by simpa only [div_one] using E699N3.LB_L1)
        (by simpa only [div_one] using E699N3.UB_U1) (n - i) (by omega)
      exact E699B3.window hi (by omega) hjn hq (by omega) (by omega)
    · by_cases hn14 : n ≤ 14 * i
      · exact h2 n i j hi8' h3j hj4 hjn (by omega) hn14
      · exact tail4c n i j hi8' (by omega) hjn hj4 (by omega)

end OMA.R_Erdos699_erdos_699_R3_H1_R1
