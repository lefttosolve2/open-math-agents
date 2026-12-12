import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma big729 (j : ℕ) (hj : 3^15 ≤ j) : 729 ≤ 4 ^ j :=
  le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))

lemma hmod243 {j : ℕ} (r : ℕ) (h : j % 243 = r) (v : ℕ)
    (hv : 4 ^ r % 729 = v := by decide +kernel) : 4 ^ j % 729 = v := by
  rw [show j = 243 * (j / 243) + r by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
  exact hv

lemma tail (x i d : ℕ) (hd : d = 3 ^ i)
    (hval : x / d % 3 = 2 := by omega)
    (hpos : 0 < x / d := by omega) : 2 ∈ Nat.digits 3 x := by
  subst hd
  have := OMA.P89A259667.digit i x hpos
  rwa [hval] at this


theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H2 := by
  intro j hj _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hbig := big729 j hj
    have ht := hmod243 27 h 568
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 39 h 577
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 48 h 523
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 85 h 499
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 91 h 517
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 112 h 580
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 117 h 514
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 118 h 598
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 156 h 604
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 162 h 487
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 163 h 490
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 174 h 496
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 175 h 526
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 190 h 571
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 202 h 607
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
  · have hbig := big729 j hj
    have ht := hmod243 225 h 595
    generalize 4 ^ j = x at ht hbig
    exact tail x 5 243 (by norm_num)
