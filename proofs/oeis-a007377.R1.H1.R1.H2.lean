import OMAReductions.R_oeis_a007377_R1_H1_R1
import Mathlib
/-! `2^100 ≡ 1 (mod 5^3)`, `2^500 ≡ 1 (mod 5^4)`; for `k ≥ d` the last `d` digits of `2^k` are periodic. -/
lemma OMA.P89A007377.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.P89A007377.period (d P : ℕ) (hP : 2 ^ P % 5 ^ d = 1) (r : ℕ) (hr : d ≤ r) :
    ∀ q : ℕ, 2 ^ (P * q + r) % 10 ^ d = 2 ^ r % 10 ^ d := by
  have h10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by rw [← mul_pow]; norm_num
  have key : ∀ B : ℕ, (2 ^ d * (B * 2 ^ P)) % 10 ^ d = (2 ^ d * B) % 10 ^ d := by
    intro B
    rw [h10, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hP, mul_one, Nat.mod_mod]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    calc 2 ^ (P * q + P + r) % 10 ^ d = (2 ^ d * (2 ^ (P * q + r - d) * 2 ^ P)) % 10 ^ d := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ = (2 ^ d * 2 ^ (P * q + r - d)) % 10 ^ d := key _
      _ = 2 ^ (P * q + r) % 10 ^ d := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ r % 10 ^ d := ih


lemma big4 {k : ℕ} (hk : 62588 ≤ k) : 10000 ≤ 2 ^ k :=
  le_trans (by norm_num : 10000 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma hmod500 {k : ℕ} (hk : 62588 ≤ k) (r : ℕ) (h : k % 500 = r) (v : ℕ)
    (hv : 2 ^ (500 + r) % 10000 = v := by decide +kernel) : 2 ^ k % 10000 = v := by
  rw [show k = 500 * (k / 500 - 1) + (500 + r) by omega]
  rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by omega)]
  exact hv

lemma tail (x i d : ℕ) (hd : d = 10 ^ i)
    (hval : x / d % 10 = 0 := by omega)
    (hpos : 0 < x / d := by omega) : 0 ∈ Nat.digits 10 x := by
  subst hd
  have := OMA.P89A007377.digit i x hpos
  rwa [hval] at this


theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H2 := by
  intro k hk _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hbig := big4 hk
    have ht := hmod500 hk 7 h 128
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 8 h 256
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 9 h 512
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 29 h 912
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 48 h 656
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 52 h 496
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 53 h 992
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 87 h 528
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 96 h 336
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 97 h 672
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 101 h 752
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 113 h 192
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 114 h 384
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 115 h 768
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 138 h 944
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 144 h 416
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 145 h 832
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 166 h 464
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 167 h 928
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 177 h 272
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 178 h 544
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 199 h 688
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 218 h 144
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 219 h 288
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 220 h 576
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 250 h 624
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 284 h 816
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 325 h 432
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 326 h 864
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 333 h 592
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 371 h 848
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 435 h 368
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 436 h 736
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 460 h 976
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 474 h 784
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 480 h 176
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 481 h 352
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 489 h 112
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 490 h 224
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 491 h 448
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
  · have hbig := big4 hk
    have ht := hmod500 hk 492 h 896
    generalize 2 ^ k = x at ht hbig
    exact tail x 3 1000 (by norm_num)
