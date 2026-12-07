import OMAReductions.R_OeisA189286_conjecture_3_R1
import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors and Yuto Nakahara.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OeisA189286

private def tN (k : ℕ) := (6 * k).choose (3 * k) * (3 * k).choose k
private def sN (n : ℕ) := ∑ k ∈ Finset.range (n + 1), tN k * tN (n - k)
private lemma tN_pos (k : ℕ) : 0 < tN k := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma a_eq {n : ℕ} (hn : 0 < n) :
    a n = (sN n : ℚ) / (((2 * n - 1) * (3 * n).choose n : ℕ) : ℚ) := by
  unfold a sN tTerm
  have hs : ((2 * n - 1 : ℕ) : ℚ) = 2 * n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  simp only [tN, Nat.cast_sum, Nat.cast_mul, hs]

private def s2 (n : ℕ) := (Nat.digits 2 n).sum
private lemma v2_fac (n : ℕ) : padicValNat 2 n.factorial = n - s2 n := by
  simpa [s2] using sub_one_mul_padicValNat_factorial (p := 2) n

private lemma s2_two (n : ℕ) : s2 (2 * n) = s2 n := by
  rcases eq_or_ne n 0 with rfl | h
  · rfl
  · unfold s2; rw [Nat.digits_def' (by decide) (by omega)]; simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

private lemma s2_pow (k : ℕ) : s2 (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ', s2_two, ih]

private lemma v2_tN (k : ℕ) : padicValNat 2 (tN k) = 2 * s2 k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 6 * k) (k := 3 * k) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := 3 * k) (k := k) (by omega)
  rw [show 6 * k - 3 * k = 3 * k by omega] at h1
  rw [show 3 * k - k = 2 * k by omega] at h2
  have hf : tN k * (3 * k).factorial * (2 * k).factorial * k.factorial = (6 * k).factorial := by
    unfold tN; linear_combination h1 + (6 * k).choose (3 * k) * (3 * k).factorial * h2
  have hv := congrArg (padicValNat 2) hf
  simp only [padicValNat.mul, (tN_pos k).ne', Nat.factorial_ne_zero, mul_ne_zero_iff, ne_eq,
    not_false_eq_true, and_self, v2_fac] at hv
  have := s2_two (3 * k); have := s2_two k
  have := Nat.digit_sum_le 2 (6 * k); have := Nat.digit_sum_le 2 (3 * k)
  have := Nat.digit_sum_le 2 (2 * k); have := Nat.digit_sum_le 2 k
  rw [show 2 * (3 * k) = 6 * k by omega] at *
  change s2 _ ≤ _ at *; unfold s2 at *; omega

private lemma v2_ch3 (n : ℕ) : padicValNat 2 ((3 * n).choose n) = 2 * s2 n - s2 (3 * n) := by
  have hf := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  rw [show 3 * n - n = 2 * n by omega] at hf
  have hv := congrArg (padicValNat 2) hf
  simp only [padicValNat.mul, (Nat.choose_pos (show n ≤ 3 * n by omega)).ne', Nat.factorial_ne_zero,
    mul_ne_zero_iff, ne_eq, not_false_eq_true, and_self, v2_fac, s2_two] at hv
  have := Nat.digit_sum_le 2 (3 * n); have := Nat.digit_sum_le 2 (2 * n); have := Nat.digit_sum_le 2 n
  unfold s2 at *; omega

private def op : ℕ → ℕ
  | 0 => 1
  | n + 1 => op n * (2 * n + 1)

private lemma split_fac (n : ℕ) : (2 * n).factorial = 2 ^ n * n.factorial * op n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
      Nat.factorial_succ, pow_succ, op]; ring

private lemma cb_fac (n : ℕ) : n.centralBinom * n.factorial ^ 2 = (2 * n).factorial := by
  simpa [Nat.centralBinom, sq, mul_assoc, show 2 * n - n = n by omega] using
    Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)

private lemma dbl_cb (n : ℕ) : (2 * n).centralBinom * op n ^ 2 = n.centralBinom * op (2 * n) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 ^ n * n.factorial) ^ 2 by positivity)
  calc _ = (2 * n).centralBinom * (2 * n).factorial ^ 2 := by rw [split_fac]; ring
    _ = (2 * (2 * n)).factorial := cb_fac _
    _ = 2 ^ (2 * n) * (2 * n).factorial * op (2 * n) := split_fac _
    _ = _ := by rw [← cb_fac n, two_mul n, pow_add]; ring

private lemma op4 (n : ℕ) : op (4 * n) % 4 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : op (4 * n + 1) % 4 = 1 := by rw [op, Nat.mul_mod, ih, show (2 * (4 * n) + 1) % 4 = 1 by omega]
    have h2 : op (4 * n + 2) % 4 = 3 := by rw [op, Nat.mul_mod, h1, show (2 * (4 * n + 1) + 1) % 4 = 3 by omega]
    have h3 : op (4 * n + 3) % 4 = 3 := by rw [op, Nat.mul_mod, h2, show (2 * (4 * n + 2) + 1) % 4 = 1 by omega]
    rw [show 4 * (n + 1) = 4 * n + 3 + 1 by omega, op, Nat.mul_mod, h3, show (2 * (4 * n + 3) + 1) % 4 = 3 by omega]

private lemma op_odd (n : ℕ) : op n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [op, Nat.mul_mod, ih, show (2 * n + 1) % 2 = 1 by omega]

private lemma cb_res (k : ℕ) : (3 * 2 ^ (k + 1)).centralBinom % 16 = 12 := by
  induction k with
  | zero => decide
  | succ k ih =>
    set n := 3 * 2 ^ (k + 1)
    rw [show 3 * 2 ^ (k + 1 + 1) = 2 * n by simp [n]; ring]
    have h := congrArg (· % 16) (dbl_cb n)
    have h1 := op_odd n
    have h2 : op (2 * n) % 4 = 1 := by rw [show 2 * n = 4 * (3 * 2 ^ k) by simp [n]; ring]; exact op4 _
    rw [Nat.mul_mod, Nat.pow_mod, Nat.mul_mod n.centralBinom, ih] at h
    have cert : ∀ x y z : Fin 16, y.1 % 2 = 1 → z.1 % 4 = 1 →
        x.1 * (y.1 ^ 2 % 16) % 16 = 12 * z.1 % 16 → x.1 = 12 := by decide
    exact cert ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨op n % 16, Nat.mod_lt _ (by decide)⟩
      ⟨op (2 * n) % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega) h

private lemma dvd4 {j : ℕ} (hj : 0 < j) : 4 ∣ tN j := by
  have hs : s2 j ≠ 0 := fun h => by
    have hn : Nat.digits 2 j ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hj.ne'
    have := List.sum_pos_iff_exists_pos_nat.2 ⟨_, List.getLast_mem hn, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hj.ne')⟩
    unfold s2 at h; omega
  exact (padicValNat_dvd_iff_le (tN_pos j).ne' (p := 2) (n := 2)).2 (by rw [v2_tN]; omega)

private lemma tN_pow (k : ℕ) : tN (2 ^ k) % 8 = 4 := by
  have hv : padicValNat 2 (tN (2 ^ k)) = 2 := by rw [v2_tN, s2_pow]
  have hd := dvd4 (show 0 < 2 ^ k by positivity)
  have hnd : ¬ 8 ∣ tN (2 ^ k) := fun h => by
    have := (padicValNat_dvd_iff_le (tN_pos _).ne' (p := 2) (n := 3)).1 h; omega
  omega

private lemma conv_mid {h : ℕ} (hh : 0 < h) : sN (2 * h) % 32 = (2 * tN (2 * h) + tN h ^ 2) % 32 := by
  let F i := tN i * tN (2 * h - i)
  have hr : ∑ i ∈ Finset.range h, F (h + 1 + i) = ∑ i ∈ Finset.range h, F i := by
    rw [← Finset.sum_range_reflect F h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    dsimp [F]; rw [show 2 * h - (h + 1 + i) = h - 1 - i by omega, show 2 * h - (h - 1 - i) = h + 1 + i by omega, mul_comm]
  have hs : sN (2 * h) = F h + 2 * ∑ i ∈ Finset.range h, F i := by
    change ∑ i ∈ Finset.range (2 * h + 1), F i = _
    rw [show 2 * h + 1 = h + 1 + h by omega, Finset.sum_range_add, hr, Finset.sum_range_succ]; ring
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [hs, Finset.sum_range_succ']
  have hd : 16 ∣ ∑ i ∈ Finset.range l, F (i + 1) := Finset.dvd_sum fun i hi => by
    have := Finset.mem_range.1 hi
    exact Nat.mul_dvd_mul (dvd4 (Nat.succ_pos i)) (dvd4 (by omega))
  have hmid : F (l + 1) = tN (l + 1) ^ 2 := by simp [F, show 2 * (l + 1) - (l + 1) = l + 1 by omega, sq]
  have hend : F 0 = tN (2 * (l + 1)) := by simp [F, show tN 0 = 1 by decide]
  rw [hmid, hend]; simp only [Nat.succ_eq_add_one] at *; omega

private lemma ch_odd (k : ℕ) : (3 * 2 ^ k).choose (2 ^ k) % 2 = 1 := by
  have hs : s2 (3 * 2 ^ k) = 2 := by
    induction k with
    | zero => decide
    | succ k ih => rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by ring, s2_two, ih]
  have h := v2_ch3 (2 ^ k); rw [s2_pow, hs] at h
  by_contra! he
  have := (padicValNat_dvd_iff_le (p := 2) (Nat.choose_pos (show 2 ^ k ≤ 3 * 2 ^ k by omega)).ne').1 (show 2 ^ 1 ∣ _ by omega)
  omega

private lemma p2_quot (k : ℕ) (m : ℤ) (hm : a (2 ^ (k + 1)) = 8 * m) : m % 4 = 3 := by
  set h := 2 ^ k; set n := 2 ^ (k + 1); set B := (3 * n).choose n; set C := (3 * n).centralBinom
  have hh : 0 < h := by positivity
  have hn : n = 2 * h := by simp [n, h]; ring
  have hn0 : 0 < n := by omega
  rw [a_eq hn0] at hm
  have heq : (sN n : ℤ) = 8 * m * ((2 * n - 1 : ℕ) * B : ℕ) := by
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))).ne')).1 hm
  have hpair := conv_mid hh; rw [← hn] at hpair
  have ht : tN n = C * B := by dsimp [tN, C, Nat.centralBinom, B]; rw [show 2 * (3 * n) = 6 * n by ring]
  rw [ht] at hpair
  obtain ⟨b, hb⟩ : ∃ b, B = 2 * b + 1 := ⟨B / 2, by have : B % 2 = 1 := ch_odd (k + 1); omega⟩
  obtain ⟨c, hc⟩ : ∃ c, C = 16 * c + 12 := ⟨C / 16, by have : C % 16 = 12 := cb_res k; omega⟩
  obtain ⟨f, hf⟩ : ∃ f, tN h = 8 * f + 4 := ⟨tN h / 8, by have : tN h % 8 = 4 := tN_pow k; omega⟩
  have hd : 2 * n - 1 = 4 * (h - 1) + 3 := by omega
  have hz := congrArg (fun z : ℤ => (z : ZMod 32)) heq
  have hp := (ZMod.natCast_eq_natCast_iff' _ _ _).2 hpair
  rw [hd, hb] at hz; rw [hc, hb, hf] at hp; push_cast at hz hp
  have zs : (64 : ZMod 32) = 0 ∧ (96 : ZMod 32) = 0 ∧ (192 : ZMod 32) = 0 ∧ (288 : ZMod 32) = 0 ∧ (384 : ZMod 32) = 0 := by decide
  have hm32 : 8 * (m : ZMod 32) = 24 := by
    linear_combination (norm := (ring_nf; simp [zs])) (3 * (2 * (b : ZMod 32) + 1)) * (hp - hz)
  have : (8 * m) % 32 = 24 := by simpa using (ZMod.intCast_eq_intCast_iff' (8 * m) 24 32).1 (by push_cast; exact hm32)
  omega

end OeisA189286

theorem OMA.solution : OMA.R_OeisA189286_conjecture_3_R1.H2 := by
  rintro n _ m hm ⟨k, rfl⟩
  rw [Int.odd_iff]
  cases k with
  | zero =>
    rw [pow_zero, OeisA189286.a_1] at hm
    have : m = 5 := by exact_mod_cast (show (m : ℚ) = 5 by linarith)
    omega
  | succ k => have := OeisA189286.p2_quot k m hm; omega
