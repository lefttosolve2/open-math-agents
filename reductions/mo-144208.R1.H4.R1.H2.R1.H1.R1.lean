import OMAReductions.R_mo_144208_R1_H4_R1_H2_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4.R1.H2.R1.H1: for n ≡ 5 (mod 8), 4 ≤ b, b < c ≤ 2b - 2,
(n(n+1)/2)^b ≠ 1^c + ... + n^c.

Write Q_d(N) = 0^d + ... + (N-1)^d and T = n(n+1)/2. main proves, with no Bernoulli numbers:

* size: n ≥ 2^b gives S_c(n) < T^b.
* even c (even_class): if some odd prime p ∣ n(n+1) has p^2 ∤ Q_c(p), then v_p(S_c(n)) ≤ v_p(T) < b v_p(T).
  (Q_c(p^(v+1) m) ≡ p^v m Q_c(p) mod p^(v+2) for p ≥ 5; ≡ -m p^v mod p^(v+1) when (p-1) ∣ c.)
* odd c (odd_class_div, odd_class_reg): 8 Q_c(N) ≡ 4 c N Q_(c-1)(N) mod N^3, so for p^w ∥ n(n+1)
  v_p(S_c(n)) = 2w - 1 + v_p(Q_(c-1)(p)) + v_p(c) < 3w unless a high power of p divides c.

For p ≥ 5 with (p-1) ∤ d, p^2 ∣ Q_d(p) says exactly that p divides the numerator of the Bernoulli
number B_d (p ∣ d, or (p, d mod (p-1)) is an irregular pair), so what is left is:

* H1: c even, n < 2^b, and every odd prime p of n(n+1) has p^2 ∣ Q_c(p).
  Strictly easier: 3 ∤ n(n+1), and every prime of n(n+1)/2 divides c or is irregular for c
  (an instance of the premises: n = 13, c = 182).
* H2: c odd, n < 2^b, and every odd prime power p^w ∣ n(n+1) has p^(w+1) ∣ c when (p-1) ∣ (c-1),
  and (p ≥ 5) p^w ∣ c or p^2 ∣ Q_(c-1)(p). Strictly easier: e.g. 3 ∣ n(n+1) forces 9 ∣ c
  (an instance of the premises: n = 5, c = 135).

Tested ranges: parent ranges (n ≤ 600, 3 ≤ b ≤ 50, exact search modulo 2^61 - 1, no solutions).
For n < 20000, n ≡ 5 (mod 8), 4 ≤ b ≤ 40, all c: 1,702,556 cases with n < 2^b, every one closed by
main (no case satisfies the premises of H1 or H2); the valuation formulas behind main were checked
exactly on 2,745 (n, c, p) triples (research branch oma/mo-144208.R1.H4-research, a1_*.py).
-/

-- Reduction mo-144208.R1.H4.R1.H2.R1.H1.R1 of step mo-144208.R1.H4.R1.H2.R1.H1
-- Closes a = 1 at every prime of n(n+1) not dividing a Bernoulli numerator; H1, H2 are the rest.

namespace OMA.R_mo_144208_R1_H4_R1_H2_R1_H1_R1

open Finset

lemma ev_sumZMod (p c : ℕ) [Fact p.Prime] (hc : 0 < c) (hd : (p - 1) ∣ c) :
    ∑ x ∈ range p, ((x : ZMod p)) ^ c = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h : range p = range (n + 1) := by rw [hn]
  rw [h, Finset.sum_range_succ']
  have hterm : ∀ i ∈ range n, (((i + 1 : ℕ) : ZMod p)) ^ c = 1 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hne : (((i + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdv
      have := Nat.le_of_dvd (by omega) hdv
      omega
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
  rw [Finset.sum_congr rfl hterm]
  have h0 : ((n + 1 : ℕ) : ZMod p) = 0 := by rw [← hn]; exact ZMod.natCast_self p
  push_cast at h0
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_pow hc.ne',
    add_zero]
  linear_combination h0

lemma ev_baseZMod (p m c : ℕ) [Fact p.Prime] (hc : 0 < c) (hd : (p - 1) ∣ c) :
    ∑ k ∈ range (p * m), ((k : ZMod p)) ^ c = -(m : ZMod p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : ∀ x ∈ range p, (((p * m + x : ℕ) : ZMod p)) ^ c = ((x : ZMod p)) ^ c := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl hs, ev_sumZMod p c hc hd]
    push_cast
    ring

lemma base (p m c : ℕ) (hp : p.Prime) (hc : 0 < c) (hd : (p - 1) ∣ c) :
    ∃ x : ℤ, ∑ k ∈ range (p * m), (k : ℤ) ^ c = -(m : ℤ) + p * x := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (((∑ k ∈ range (p * m), (k : ℤ) ^ c + m : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [ev_baseZMod p m c hc hd]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by linarith⟩

lemma ev_binom (s t N : ℤ) (c : ℕ) :
    N ^ 2 ∣ (s + N * t) ^ (c + 1) - s ^ (c + 1) - s ^ c * ((c + 1) * N * t) := by
  induction c with
  | zero => exact ⟨0, by ring⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨s * z + (c + 1) * s ^ c * t ^ 2 + N * t * z, ?_⟩
    rw [pow_succ (s + N * t) (c + 1)]
    push_cast
    linear_combination (s + N * t) * hz

lemma ev_block (N c : ℕ) (j : ℕ) :
    ((N : ℤ)) ^ 2 ∣ ∑ k ∈ range (N * j), (k : ℤ) ^ (c + 1)
      - j * ∑ k ∈ range N, (k : ℤ) ^ (c + 1)
      - (c + 1) * N * (j.choose 2) * ∑ k ∈ range N, (k : ℤ) ^ c := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hb : ((N : ℤ)) ^ 2 ∣ ∑ x ∈ range N, ((((N * j + x : ℕ) : ℤ)) ^ (c + 1)
        - (x : ℤ) ^ (c + 1) - (x : ℤ) ^ c * ((c + 1) * N * j)) := by
      apply Finset.dvd_sum
      intro x _
      rw [show (((N * j + x : ℕ) : ℤ)) = (x : ℤ) + N * j by push_cast; ring]
      exact ev_binom (x : ℤ) (j : ℤ) (N : ℤ) c
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hb
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hb
    refine ⟨a + b, ?_⟩
    rw [Nat.mul_succ, Finset.sum_range_add, hch]
    push_cast at ha hb ⊢
    linear_combination ha + hb

lemma lift (p N c : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hN : p ∣ N) (hc : 0 < c) :
    ∃ x : ℤ, ∑ k ∈ range (p * N), (k : ℤ) ^ c
      = p * ∑ k ∈ range N, (k : ℤ) ^ c + p * N * x := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨a, ha⟩ := ev_block N c' p
  obtain ⟨n, rfl⟩ := hN
  obtain ⟨e, he⟩ := hp.dvd_choose_self (k := 2) (by norm_num)
    (by have := hp.two_le; omega)
  rw [he] at ha
  refine ⟨(c' + 1) * e * ∑ k ∈ range (p * n), (k : ℤ) ^ c' + n * a, ?_⟩
  rw [show p * (p * n) = p * n * p by ring]
  push_cast at ha ⊢
  linear_combination ha

lemma level (p m c v : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 0 < c) (hd : (p - 1) ∣ c) :
    ∃ x : ℤ, ∑ k ∈ range (p ^ (v + 1) * m), (k : ℤ) ^ c
      = -(m : ℤ) * p ^ v + p ^ (v + 1) * x := by
  induction v with
  | zero =>
    obtain ⟨x, hx⟩ := base p m c hp hc hd
    exact ⟨x, by rw [zero_add, pow_one, hx]; ring⟩
  | succ v ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := lift p (p ^ (v + 1) * m) c hp hp2
      (Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero v)) m) hc
    refine ⟨x + m * y, ?_⟩
    rw [show p ^ (v + 1 + 1) * m = p * (p ^ (v + 1) * m) by ring, hy, hx]
    push_cast
    ring

lemma od_refl (N : ℕ) (f : ℤ → ℤ) :
    ∑ k ∈ range (N + 1), f ((N : ℤ) - k) = ∑ k ∈ range (N + 1), f (k : ℤ) := by
  rw [← Finset.sum_range_reflect (fun k => f (k : ℤ))]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma symdiv (N d : ℕ) (hd : Odd d) :
    ∃ z : ℤ, 2 * ∑ k ∈ range N, (k : ℤ) ^ d = N * z := by
  have h1 : (N : ℤ) ∣ ∑ k ∈ range (N + 1), (((k : ℤ)) ^ d + ((N : ℤ) - k) ^ d) := by
    apply dvd_sum
    intro k _
    have := Odd.add_dvd_pow_add_pow (k : ℤ) ((N : ℤ) - k) hd
    simpa using this
  rw [sum_add_distrib, od_refl N (fun x => x ^ d), sum_range_succ] at h1
  have h2 : (N : ℤ) ∣ (N : ℤ) ^ d := dvd_pow_self _ (by rcases hd with ⟨m, rfl⟩; omega)
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  exact ⟨z - 2 * w, by linear_combination hz - 2 * hw⟩

lemma od_bin (x y : ℤ) (j : ℕ) : ∃ w : ℤ, 2 * (x + y) ^ (j + 2)
    = 2 * x ^ (j + 2) + 2 * (j + 2) * x ^ (j + 1) * y + (j + 2) * (j + 1) * x ^ j * y ^ 2
      + y ^ 3 * w := by
  induction j with
  | zero => exact ⟨0, by push_cast; ring⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(j + 2) * (j + 1) * x ^ j + w * (x + y), ?_⟩
    push_cast
    linear_combination (x + y) * hw

lemma sym3 (N c : ℕ) (hc : Odd c) (hc5 : 5 ≤ c) :
    ∃ y : ℤ, 8 * ∑ k ∈ range N, (k : ℤ) ^ c
      = 4 * c * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) + N ^ 3 * y := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 5 := ⟨c - 5, by omega⟩
  have hm : Even m := by
    rcases hc with ⟨t, ht⟩
    exact ⟨t - 2, by omega⟩
  have e1 : m + 5 - 1 = m + 4 := by omega
  rw [e1]
  have key : ∀ k : ℤ, (N : ℤ) ^ 3 ∣ 2 * ((N : ℤ) - k) ^ (m + 5) + 2 * k ^ (m + 5)
      - 2 * ((m : ℤ) + 5) * N * k ^ (m + 4) + ((m : ℤ) + 5) * ((m : ℤ) + 4) * N ^ 2 * k ^ (m + 3) := by
    intro k
    obtain ⟨w, hw⟩ := od_bin (-k) (N : ℤ) (m + 3)
    have o5 : Odd (m + 5) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 2, by omega⟩
    have o4 : Even (m + 4) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 2, by omega⟩
    have o3 : Odd (m + 3) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    rw [show m + 3 + 2 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega,
      Odd.neg_pow o5, Even.neg_pow o4, Odd.neg_pow o3] at hw
    push_cast at hw
    exact ⟨w, by linear_combination hw⟩
  have hD := dvd_sum (s := range (N + 1)) (fun k _ => key (k : ℤ))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hD
  rw [od_refl N (fun x => x ^ (m + 5)), sum_range_succ, sum_range_succ,
    sum_range_succ] at hD
  obtain ⟨W, hW⟩ := hD
  obtain ⟨z, hz⟩ := symdiv N (m + 3) (by rcases hm with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩)
  refine ⟨2 * W - (m + 5) * (m + 4) * z + 2 * (m + 5) * N ^ (m + 2)
    - 8 * N ^ (m + 2) - 2 * (m + 5) * (m + 3) * N ^ (m + 2), ?_⟩
  push_cast
  linear_combination 2 * hW - ((m : ℤ) + 5) * ((m : ℤ) + 4) * N ^ 2 * hz

lemma od_gauss (n : ℕ) : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

lemma size (b c n : ℕ) (hb : 1 ≤ b) (hc : c + 2 ≤ 2 * b) (hn : 2 ^ b ≤ n) :
    ∑ k ∈ Icc 1 n, k ^ c < (∑ k ∈ Icc 1 n, k) ^ b := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
  have hS : ∑ k ∈ Icc 1 n, k ^ c ≤ n ^ (c + 1) := by
    calc ∑ k ∈ Icc 1 n, k ^ c ≤ ∑ _k ∈ Icc 1 n, n ^ c := by
          apply sum_le_sum
          intro k hk
          simp only [mem_Icc] at hk
          exact Nat.pow_le_pow_left hk.2 c
      _ = n ^ (c + 1) := by simp [pow_succ, mul_comm]
  have h1 : n ^ (c + 1) ≤ n ^ (2 * b - 1) := Nat.pow_le_pow_right hn1 (by omega)
  have h2 : 2 ^ b * n ^ (2 * b - 1) ≤ (n ^ 2) ^ b := by
    rw [← pow_mul, show 2 * b = (2 * b - 1) + 1 by omega, pow_succ]
    rw [show 2 * b - 1 + 1 - 1 = 2 * b - 1 by omega, mul_comm]
    exact Nat.mul_le_mul_left _ hn
  have h3 : (n ^ 2) ^ b < (n * (n + 1)) ^ b :=
    Nat.pow_lt_pow_left (by nlinarith) (by omega)
  have h4 : (n * (n + 1)) ^ b = 2 ^ b * (∑ k ∈ Icc 1 n, k) ^ b := by
    rw [← od_gauss, mul_pow]
  have h5 : 2 ^ b * n ^ (c + 1) < 2 ^ b * (∑ k ∈ Icc 1 n, k) ^ b := by
    calc 2 ^ b * n ^ (c + 1) ≤ 2 ^ b * n ^ (2 * b - 1) := Nat.mul_le_mul_left _ h1
      _ < 2 ^ b * (∑ k ∈ Icc 1 n, k) ^ b := by omega
  exact lt_of_le_of_lt hS (Nat.lt_of_mul_lt_mul_left h5)

lemma l2_symdiv (N d : ℕ) (hd : Odd d) :
    ∃ z : ℤ, 2 * ∑ k ∈ range N, (k : ℤ) ^ d = N * z := by
  have h1 : (N : ℤ) ∣ ∑ j ∈ range (N + 1), ((j : ℤ) ^ d + ((N - j : ℕ) : ℤ) ^ d) := by
    apply Finset.dvd_sum
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : (j : ℤ) + ((N - j : ℕ) : ℤ) = N := by push_cast [Nat.cast_sub hjN]; ring
    rw [← this]
    exact Odd.add_dvd_pow_add_pow _ _ hd
  have h2 : ∑ j ∈ range (N + 1), ((N - j : ℕ) : ℤ) ^ d = ∑ j ∈ range (N + 1), (j : ℤ) ^ d := by
    have := Finset.sum_range_reflect (fun j => (j : ℤ) ^ d) (N + 1)
    simpa using this
  rw [Finset.sum_add_distrib, h2, Finset.sum_range_succ] at h1
  obtain ⟨z, hz⟩ := h1
  have hdpos : d = (d - 1) + 1 := by obtain ⟨k, rfl⟩ := hd; omega
  have hN : (N : ℤ) ^ d = N * N ^ (d - 1) := by rw [← pow_succ', ← hdpos]
  refine ⟨z - 2 * (N : ℤ) ^ (d - 1), ?_⟩
  linear_combination hz - 2 * hN

lemma l2_expand (a b : ℤ) (e : ℕ) :
    ∃ w : ℤ, (a + b) ^ (e + 2) = a ^ (e + 2) + (e + 2) * a ^ (e + 1) * b
      + (((e + 2).choose 2 : ℕ) : ℤ) * a ^ e * b ^ 2 + b ^ 3 * w := by
  induction e with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ e ih =>
    obtain ⟨w, hw⟩ := ih
    have hc : (e + 1 + 2).choose 2 = (e + 2).choose 1 + (e + 2).choose 2 :=
      Nat.choose_succ_succ (e + 2) 1
    rw [Nat.choose_one_right] at hc
    refine ⟨(((e + 2).choose 2 : ℕ) : ℤ) * a ^ e + (a + b) * w, ?_⟩
    rw [hc, show e + 1 + 2 = (e + 2) + 1 by ring, pow_succ, hw]
    push_cast
    ring

lemma l2_shift (e M : ℕ) (b : ℤ) :
    ∃ V : ℤ, ∑ s ∈ range M, ((s : ℤ) + b) ^ (e + 2)
      = ∑ s ∈ range M, (s : ℤ) ^ (e + 2) + (e + 2) * b * ∑ s ∈ range M, (s : ℤ) ^ (e + 1)
        + (((e + 2).choose 2 : ℕ) : ℤ) * b ^ 2 * ∑ s ∈ range M, (s : ℤ) ^ e + b ^ 3 * V := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨w, hw⟩ := l2_expand (M : ℤ) b e
    refine ⟨V + w, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hV + hw

lemma l2_block (e N j : ℕ) :
    ∃ W : ℤ, ∑ k ∈ range (N * j), (k : ℤ) ^ (e + 2)
      = j * ∑ k ∈ range N, (k : ℤ) ^ (e + 2)
        + (e + 2) * N * (∑ t ∈ range j, (t : ℤ)) * ∑ k ∈ range N, (k : ℤ) ^ (e + 1)
        + (((e + 2).choose 2 : ℕ) : ℤ) * N ^ 2 * (∑ t ∈ range j, (t : ℤ) ^ 2)
          * ∑ k ∈ range N, (k : ℤ) ^ e
        + N ^ 3 * W := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ := l2_shift e N ((N : ℤ) * j)
    refine ⟨W + (j : ℤ) ^ 3 * V, ?_⟩
    rw [Nat.mul_succ, Finset.sum_range_add]
    have hs : ∑ x ∈ range N, ((N * j + x : ℕ) : ℤ) ^ (e + 2)
        = ∑ s ∈ range N, ((s : ℤ) + N * j) ^ (e + 2) := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      ring
    rw [hs]
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination hW + hV

lemma l2_gauss1 (n : ℕ) : 2 * ∑ t ∈ range n, (t : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

lemma l2_gauss2 (n : ℕ) : 6 * ∑ t ∈ range n, (t : ℤ) ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

/-- L6. -/
lemma base2 (p m c : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Even c) (hc2 : 2 ≤ c) :
    ∃ x : ℤ, ∑ k ∈ range (p * m), (k : ℤ) ^ c
      = m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ 2 * x := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
  obtain ⟨h, hh⟩ := hc
  have hodd : Odd (e + 1) := ⟨h - 1, by omega⟩
  obtain ⟨z, hz⟩ := l2_symdiv p (e + 1) hodd
  obtain ⟨W, hW⟩ := l2_block e p m
  have hh' : ((e : ℤ) + 2) = h + h := by exact_mod_cast hh
  refine ⟨h * (∑ t ∈ range m, (t : ℤ)) * z
    + (((e + 2).choose 2 : ℕ) : ℤ) * (∑ t ∈ range m, (t : ℤ) ^ 2) * ∑ k ∈ range p, (k : ℤ) ^ e
    + p * W, ?_⟩
  linear_combination hW
    + ((p : ℤ) * (∑ t ∈ range m, (t : ℤ)) * ∑ k ∈ range p, (k : ℤ) ^ (e + 1)) * hh'
    + ((h : ℤ) * p * (∑ t ∈ range m, (t : ℤ))) * hz

/-- L7. -/
lemma lift2 (p N c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hN : p ∣ N) (hc : Even c) (hc2 : 2 ≤ c) :
    ∃ x : ℤ, ∑ k ∈ range (p * N), (k : ℤ) ^ c
      = p * ∑ k ∈ range N, (k : ℤ) ^ c + p * N ^ 2 * x := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
  obtain ⟨h, hh⟩ := hc
  have hodd : Odd (e + 1) := ⟨h - 1, by omega⟩
  obtain ⟨z, hz⟩ := l2_symdiv N (e + 1) hodd
  obtain ⟨W, hW⟩ := l2_block e N p
  have hh' : ((e : ℤ) + 2) = h + h := by exact_mod_cast hh
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have hpr : (p : ℤ) = 2 * r + 1 := by exact_mod_cast hr
  have hT1 : ∑ t ∈ range p, (t : ℤ) = p * r := by
    have := l2_gauss1 p
    rw [hpr] at this ⊢
    linarith
  have hcop : Nat.Coprime p 6 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have hcopZ : IsCoprime (p : ℤ) 6 := by
    have := Nat.isCoprime_iff_coprime.mpr hcop
    exact_mod_cast this
  have hdvd6 : (p : ℤ) ∣ 6 * ∑ t ∈ range p, (t : ℤ) ^ 2 :=
    ⟨((p : ℤ) - 1) * (2 * p - 1), by rw [l2_gauss2]; ring⟩
  obtain ⟨a, ha⟩ := hcopZ.dvd_of_dvd_mul_left hdvd6
  obtain ⟨n', hn'⟩ := hN
  have hn : (N : ℤ) = p * n' := by exact_mod_cast hn'
  rw [hT1, ha, mul_comm N p] at hW
  refine ⟨h * r * z + (((e + 2).choose 2 : ℕ) : ℤ) * a * ∑ k ∈ range N, (k : ℤ) ^ e + n' * W, ?_⟩
  linear_combination hW
    + ((N : ℤ) * p * r * ∑ k ∈ range N, (k : ℤ) ^ (e + 1)) * hh'
    + ((h : ℤ) * N * p * r) * hz + ((N : ℤ) ^ 2 * W) * hn

/-- L8. -/
lemma level2 (p m c v : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hc2 : 2 ≤ c) :
    ∃ x : ℤ, ∑ k ∈ range (p ^ (v + 1) * m), (k : ℤ) ^ c
      = p ^ v * m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ (v + 2) * x := by
  induction v with
  | zero =>
    obtain ⟨x, hx⟩ := base2 p m c hp (by omega) hc hc2
    refine ⟨x, ?_⟩
    simp only [zero_add, pow_one, pow_zero, one_mul]
    exact hx
  | succ v ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := lift2 p (p ^ (v + 1) * m) c hp hp5
      (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) hc hc2
    refine ⟨x + (p : ℤ) ^ v * m ^ 2 * y, ?_⟩
    rw [show p ^ (v + 1 + 1) * m = p * (p ^ (v + 1) * m) by ring, hy, hx]
    push_cast
    ring

lemma cl_gauss (n : ℕ) : (∑ k ∈ Icc 1 n, k) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

lemma cl_icc (c : ℕ) (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℤ) ^ c = ∑ k ∈ range (n + 1), (k : ℤ) ^ c := by
  induction n with
  | zero => simp [zero_pow hc.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]

lemma cl_split (p w n : ℕ) (hn : 0 < n) (hp : p.Prime) (hw : 0 < w)
    (hpn : p ^ w ∣ n * (n + 1)) :
    ∃ N V m : ℕ, (N = n ∨ N = n + 1) ∧ N = p ^ (V + 1) * m ∧ ¬ p ∣ m ∧ w ≤ V + 1 := by
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hp1 : p ∣ n * (n + 1) := (dvd_pow_self p hw.ne').trans hpn
  have key : ∃ N, (N = n ∨ N = n + 1) ∧ p ^ w ∣ N := by
    rcases hp.dvd_mul.mp hp1 with h | h
    · refine ⟨n, Or.inl rfl, ?_⟩
      have h2 : ¬ p ∣ n + 1 := fun h' =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h h'))
      exact (Nat.Coprime.pow_left w ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)).dvd_of_dvd_mul_right hpn
    · refine ⟨n + 1, Or.inr rfl, ?_⟩
      have h2 : ¬ p ∣ n := fun h' =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h' h))
      exact (Nat.Coprime.pow_left w ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)).dvd_of_dvd_mul_left hpn
  obtain ⟨N, hN, hwN⟩ := key
  have hN0 : N ≠ 0 := by rcases hN with h | h <;> omega
  obtain ⟨e, m, hm, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.one_lt.ne'
  have hwe : p ^ w ∣ p ^ e :=
    (Nat.Coprime.pow_left w ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).dvd_of_dvd_mul_right
      (hNe ▸ hwN)
  have hle : w ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hwe
  refine ⟨N, e - 1, m, hN, ?_, hm, by omega⟩
  rw [show e - 1 + 1 = e by omega]
  exact hNe

lemma cl_dvd (p n b c N V m E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 0 < c)
    (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (heq : (∑ k ∈ Icc 1 n, k) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hE1 : E ≤ (V + 1) * b) (hE2 : E ≤ (V + 1) * c) :
    (p : ℤ) ^ E ∣ ∑ k ∈ range N, (k : ℤ) ^ c := by
  have hPN : p ^ (V + 1) ∣ N := hNm ▸ dvd_mul_right _ _
  have hNprod : N ∣ n * (n + 1) := by
    rcases hN with h | h <;> subst h
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hcop2 : Nat.Coprime (p ^ (V + 1)) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have hT : p ^ (V + 1) ∣ ∑ k ∈ Icc 1 n, k :=
    hcop2.dvd_of_dvd_mul_right ((cl_gauss n).symm ▸ hPN.trans hNprod)
  have hS : p ^ E ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq]
    exact (pow_dvd_pow p hE1).trans (pow_mul p (V + 1) b ▸ pow_dvd_pow_of_dvd hT b)
  have hSz : (p : ℤ) ^ E ∣ ∑ k ∈ range (n + 1), (k : ℤ) ^ c := by
    rw [← cl_icc c hc n]
    have := Int.natCast_dvd_natCast.mpr hS
    push_cast at this
    exact this
  rcases hN with h | h
  · subst h
    rw [Finset.sum_range_succ] at hSz
    have hn : (p : ℤ) ^ E ∣ (N : ℤ) ^ c := by
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by exact_mod_cast hPN
      exact (pow_dvd_pow (p : ℤ) hE2).trans (pow_mul (p : ℤ) (V + 1) c ▸ pow_dvd_pow_of_dvd h1 c)
    have := dvd_sub hSz hn
    simpa using this
  · subst h
    exact hSz

lemma cl_cop (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) a :=
  IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ha)

lemma cl_ndm (p m : ℕ) (hm : ¬ p ∣ m) : ¬ (p : ℤ) ∣ (m : ℤ) := fun h =>
  hm (Int.natCast_dvd_natCast.mp h)

/-- T1. Even class: an odd prime p | n(n+1) with p^2 ∤ Q_c(p). -/
theorem even_class (p n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Even c) (hc2 : 2 ≤ c)
    (hb : 2 ≤ b) (hpn : p ∣ n * (n + 1))
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ c) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  obtain ⟨N, V, m, hN, hNm, hm, -⟩ := cl_split p 1 n hn hp one_pos (by simpa using hpn)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h3 : p = 3
  · have hd : (p - 1) ∣ c := by
      rw [h3]; exact even_iff_two_dvd.mp hc
    obtain ⟨x, hx⟩ := level p m c V hp hp2 (by omega) hd
    rw [← hNm] at hx
    have hD := cl_dvd p n b c N V m (V + 1) hp hp2 (by omega) hN hNm heq (by nlinarith) (by nlinarith)
    rw [hx] at hD
    have h1 : (p : ℤ) ^ (V + 1) ∣ (m : ℤ) * p ^ V := by
      have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + 1)) x)
      rw [show -(m : ℤ) * p ^ V + p ^ (V + 1) * x - p ^ (V + 1) * x = -((m : ℤ) * p ^ V) by ring,
        dvd_neg] at this
      exact this
    rw [pow_succ, mul_comm (m : ℤ)] at h1
    exact cl_ndm p m hm ((mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1)
  · have hp5 : 5 ≤ p := by
      have h2l := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    obtain ⟨x, hx⟩ := level2 p m c V hp hp5 hc hc2
    rw [← hNm] at hx
    have hD := cl_dvd p n b c N V m (V + 2) hp hp2 (by omega) hN hNm heq (by nlinarith) (by nlinarith)
    rw [hx] at hD
    set Q := ∑ k ∈ range p, (k : ℤ) ^ c with hQ
    have h1 : (p : ℤ) ^ V * (p : ℤ) ^ 2 ∣ (p : ℤ) ^ V * ((m : ℤ) * Q) := by
      have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + 2)) x)
      rw [show (p : ℤ) ^ V * m * Q + p ^ (V + 2) * x - p ^ (V + 2) * x = p ^ V * (m * Q) by ring,
        pow_add] at this
      exact this
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1
    exact hreg ((cl_cop p hp m (cl_ndm p m hm) 2).dvd_of_dvd_mul_left h2)

/-- T2. Odd class, (p-1) | (c-1): p^w | n(n+1), w > 0, p^(w+1) ∤ c. -/
theorem odd_class_div (p w n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Odd c) (hc5 : 5 ≤ c)
    (hb : 3 ≤ b) (hw : 0 < w) (hpn : p ^ w ∣ n * (n + 1)) (hd : (p - 1) ∣ (c - 1))
    (hpc : ¬ p ^ (w + 1) ∣ c) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  obtain ⟨N, V, m, hN, hNm, hm, hwV⟩ := cl_split p w n hn hp hw hpn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, hy⟩ := sym3 N c hc hc5
  obtain ⟨x, hx⟩ := level p m (c - 1) V hp hp2 (by omega) hd
  rw [← hNm] at hx
  have hD := cl_dvd p n b c N V m (3 * (V + 1)) hp hp2 (by omega) hN hNm heq (by nlinarith)
    (by nlinarith)
  have hNz : (N : ℤ) = (p : ℤ) ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have h1 : (p : ℤ) ^ (2 * V + 1) * (p : ℤ) ^ (V + 2) ∣
      (p : ℤ) ^ (2 * V + 1) * (4 * c * m * (-(m : ℤ) + p * x)) := by
    have e1 : 4 * (c : ℤ) * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) = 8 * ∑ k ∈ range N, (k : ℤ) ^ c
        - (p : ℤ) ^ (3 * (V + 1)) * (m ^ 3 * y) := by
      rw [hy, hNz]; ring
    have e2 := dvd_sub (dvd_mul_of_dvd_right hD 8) (dvd_mul_right ((p : ℤ) ^ (3 * (V + 1))) (m ^ 3 * y))
    rw [← e1, hx, hNz, show 3 * (V + 1) = 2 * V + 1 + (V + 2) by ring, pow_add,
      show 4 * (c : ℤ) * (p ^ (V + 1) * m) * (-(m : ℤ) * p ^ V + p ^ (V + 1) * x)
        = (p : ℤ) ^ (2 * V + 1) * (4 * c * m * (-(m : ℤ) + p * x)) by ring] at e2
    exact e2
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * V + 1) hp0)).mp h1
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have h' : p ∣ 4 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h'))
    exact hp2 this
  have hr : ¬ (p : ℤ) ∣ (-(m : ℤ) + p * x) := by
    intro h
    exact cl_ndm p m hm (by simpa using dvd_sub h (dvd_mul_right (p : ℤ) x))
  rw [show (4 : ℤ) * c * m * (-(m : ℤ) + p * x) = (c : ℤ) * (4 * (m * (-(m : ℤ) + p * x))) by ring]
    at h2
  have hcop : IsCoprime ((p : ℤ) ^ (V + 2)) (4 * (m * (-(m : ℤ) + p * x))) :=
    (cl_cop p hp 4 h4 _).mul_right ((cl_cop p hp m (cl_ndm p m hm) _).mul_right (cl_cop p hp _ hr _))
  have h3 := hcop.dvd_of_dvd_mul_right h2
  have h5 : p ^ (V + 2) ∣ c := by exact_mod_cast h3
  exact hpc ((pow_dvd_pow p (by omega)).trans h5)

/-- T3. Odd class, regular: p ≥ 5, p^w | n(n+1), w > 0, p^2 ∤ Q_(c-1)(p), p^w ∤ c. -/
theorem odd_class_reg (p w n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Odd c) (hc5 : 5 ≤ c)
    (hb : 3 ≤ b) (hw : 0 < w) (hpn : p ^ w ∣ n * (n + 1))
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c - 1))
    (hpc : ¬ p ^ w ∣ c) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  have hp2 : p ≠ 2 := by omega
  obtain ⟨N, V, m, hN, hNm, hm, hwV⟩ := cl_split p w n hn hp hw hpn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, hy⟩ := sym3 N c hc hc5
  have hce : Even (c - 1) := by
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, by omega⟩
  obtain ⟨x, hx⟩ := level2 p m (c - 1) V hp hp5 hce (by omega)
  rw [← hNm] at hx
  set P := ∑ k ∈ range p, (k : ℤ) ^ (c - 1) with hP
  have hD := cl_dvd p n b c N V m (3 * (V + 1)) hp hp2 (by omega) hN hNm heq (by nlinarith)
    (by nlinarith)
  have hNz : (N : ℤ) = (p : ℤ) ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have h1 : (p : ℤ) ^ (2 * V + 1) * (p : ℤ) ^ (V + 2) ∣
      (p : ℤ) ^ (2 * V + 1) * (4 * c * m * ((m : ℤ) * P + p ^ 2 * x)) := by
    have e1 : 4 * (c : ℤ) * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) = 8 * ∑ k ∈ range N, (k : ℤ) ^ c
        - (p : ℤ) ^ (3 * (V + 1)) * (m ^ 3 * y) := by
      rw [hy, hNz]; ring
    have e2 := dvd_sub (dvd_mul_of_dvd_right hD 8) (dvd_mul_right ((p : ℤ) ^ (3 * (V + 1))) (m ^ 3 * y))
    rw [← e1, hx, hNz, show 3 * (V + 1) = 2 * V + 1 + (V + 2) by ring, pow_add,
      show 4 * (c : ℤ) * (p ^ (V + 1) * m) * (p ^ V * m * P + p ^ (V + 2) * x)
        = (p : ℤ) ^ (2 * V + 1) * (4 * c * m * ((m : ℤ) * P + p ^ 2 * x)) by ring] at e2
    exact e2
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * V + 1) hp0)).mp h1
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have h' : p ∣ 4 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  rw [show (4 : ℤ) * c * m * ((m : ℤ) * P + p ^ 2 * x)
      = (4 * m) * ((c : ℤ) * ((m : ℤ) * P + p ^ 2 * x)) by ring] at h2
  have hcop : IsCoprime ((p : ℤ) ^ (V + 2)) (4 * m) :=
    (cl_cop p hp 4 h4 _).mul_right (cl_cop p hp m (cl_ndm p m hm) _)
  have h3 := hcop.dvd_of_dvd_mul_left h2
  obtain ⟨j, c', hc', hcj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show c ≠ 0 by omega) p hp.one_lt.ne'
  by_cases hj : V + 1 ≤ j
  · exact hpc ((pow_dvd_pow p (by omega)).trans (hcj ▸ (pow_dvd_pow p hj).trans (dvd_mul_right _ _)))
  · rw [hcj, show V + 2 = j + (V + 2 - j) by omega, pow_add] at h3
    push_cast at h3
    rw [mul_assoc] at h3
    have h6 := (mul_dvd_mul_iff_left (pow_ne_zero j hp0)).mp h3
    have h7 := (cl_cop p hp c' (cl_ndm p c' hc') _).dvd_of_dvd_mul_left h6
    have h8 : (p : ℤ) ^ 2 ∣ (m : ℤ) * P + p ^ 2 * x := (pow_dvd_pow (p : ℤ) (by omega)).trans h7
    have h9 : (p : ℤ) ^ 2 ∣ (m : ℤ) * P := by
      simpa using dvd_sub h8 (dvd_mul_right ((p : ℤ) ^ 2) x)
    exact hreg ((cl_cop p hp m (cl_ndm p m hm) 2).dvd_of_dvd_mul_left h9)

lemma cast_reg (p d : ℕ) (h : ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ d) :
    ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ d := by
  intro h'
  apply h
  have : ((p ^ 2 : ℕ) : ℤ) ∣ ((∑ k ∈ range p, k ^ d : ℕ) : ℤ) := by
    push_cast
    exact h'
  exact Int.natCast_dvd_natCast.mp this

def H1 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 5 → n < 2 ^ b → Even c → (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n * (n + 1) → p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ c) → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H2 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 5 → n < 2 ^ b → Odd c → (∀ p w : ℕ, p.Prime → p ≠ 2 → 0 < w → p ^ w ∣ n * (n + 1) → (p - 1) ∣ (c - 1) → p ^ (w + 1) ∣ c) → (∀ p w : ℕ, p.Prime → 5 ≤ p → 0 < w → p ^ w ∣ n * (n + 1) → p ^ w ∣ c ∨ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (c - 1)) → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 b c n hb hbc hc hn heq
  have hn0 : 0 < n := by omega
  rcases le_or_gt (2 ^ b) n with hsz | hsz
  · exact absurd heq (size b c n (by omega) hc hsz).ne'
  rcases Nat.even_or_odd c with hce | hco
  · refine h1 b c n hb hbc hc hn hsz hce (fun p hp hp2 hpn => ?_) heq
    by_contra hreg
    exact even_class p n b c hn0 hp hp2 hce (by omega) (by omega) hpn (cast_reg p c hreg) heq
  · refine h2 b c n hb hbc hc hn hsz hco (fun p w hp hp2 hw hpn hd => ?_)
      (fun p w hp hp5 hw hpn => ?_) heq
    · by_contra hpc
      exact odd_class_div p w n b c hn0 hp hp2 hco (by omega) (by omega) hw hpn hd hpc heq
    · by_contra hcon
      rw [not_or] at hcon
      exact odd_class_reg p w n b c hn0 hp hp5 hco (by omega) (by omega) hw hpn
        (cast_reg p (c - 1) hcon.2) hcon.1 heq

end OMA.R_mo_144208_R1_H4_R1_H2_R1_H1_R1
