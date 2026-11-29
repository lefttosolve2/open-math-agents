import OMAReductions.R_mo_144208_R1_H4_R1_H3_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4.R1.H3.R1.H2: for n ≡ 2 (mod 8), 4 ≤ b, b < c ≤ 2b - 2,
(n(n+1)/2)^b ≠ 1^c + ... + n^c.

Write Q_d(N) = 0^d + ... + (N-1)^d, T = n(n+1)/2, S = 1^c + ... + n^c. For p ≥ 5 call (p, d) regular when
r = d mod (p-1) is not 0 and p^2 ∤ Q_r(p) (that is, p does not divide the numerator of the Bernoulli
number B_r). main closes the cases below with no Bernoulli numbers, uniformly in the odd prime p ∣ n(n+1),
p^w ∥ n(n+1) (valuations quoted are the numerically checked formulas; Lean proves the bound each case needs):

* size: n ≥ 2^b gives S < T^b.
* even c, (p-1) ∣ c (even_class_div): v_p(S) = w - 1.
* even c, (p, c) regular (even_class_reg): v_p(S) = w + v_p(c) < b w.
  Lemmas: level_deep, Q_c(p^(v+1) m) ≡ p^v m Q_c(p) mod p^(v+u+2) when p^u ∣ c (block lifting with the
  binomial bounds bin2, bin3), and kummer, v_p(Q_c(p)) = 1 + v_p(c) for regular (p, c) (the Kummer
  congruence in power-sum form, from k ↦ g k mod p for a primitive root g).
* odd c (odd_class_div, odd_class_reg2): 8 Q_c(N) ≡ 4 c N Q_(c-1)(N) mod N^3 (sym3), so
  v_p(S) = 2w - 1 + v_p(c) when (p-1) ∣ (c-1) and p^(w+1) ∤ c, and v_p(S) = 2w + v_p(c) + v_p(c-1) when
  (p, c-1) is regular and p^w divides neither c nor c - 1; both are < 3w ≤ b w.

What is left (each strictly easier than the step: the same statement on a thin explicit subclass):

* H1: c even, n < 2^b, and every odd prime p of n(n+1) is irregular for c: (p-1) ∤ c and p^2 ∣ Q_r(p),
  r = c mod (p-1). So 3 ∤ n(n+1), and every prime of n(n+1)/2 is an irregular prime (37, 59, 67, 101, ...)
  with c mod (p-1) one of its irregular indices.
* H2: c odd, n < 2^b, and every odd prime power p^w ∣ n(n+1) has p^(w+1) ∣ c when (p-1) ∣ (c-1), and
  otherwise p^w ∣ c or p^w ∣ c - 1 or (p, c-1) irregular. So e.g. 3 ∣ n(n+1) forces 9 ∣ c, and c(c-1) is
  divisible by a large part of n(n+1) (example of the premises: n = 5, c = 135).

Tested ranges: parent ranges (n ≤ 600, 3 ≤ b ≤ 50, exact search modulo 2^61 - 1, no solutions).
For n < 20000, n ≡ 2 (mod 8), 4 ≤ b ≤ 40, all c: 1,701,816 cases with n < 2^b; main closes all but 28,
which satisfy the premises of H2 (first: n = 10, b = 29, c = 55) and have no solution (exact search
modulo 2^61 - 1); none satisfies the premises of H1.
The valuation formulas were checked exactly on 38,818 (n, c, p) triples, n ≤ 400, c ≤ 58
(branch oma/mo-144208.R1.H4-research, a1_deep.py, a1_classes.py).
-/

-- Reduction mo-144208.R1.H4.R1.H3.R1.H2.R1 of step mo-144208.R1.H4.R1.H3.R1.H2
-- Closes a = 1 at every regular prime of n(n+1); H1, H2 are the irregular and high-power leftovers.

namespace OMA.R_mo_144208_R1_H4_R1_H3_R1_H2_R1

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

lemma bn_pow5 (a : ℕ) : 4 * a + 1 ≤ 5 ^ a := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma bn_core (p u c j e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hu : p ^ u ∣ c)
    (he : e ≤ 2) (hj : e + 1 ≤ j) : p ^ (u + e) ∣ c.choose j * p ^ (j - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hid := Nat.add_one_mul_choose_eq n k
  have h1 : p ^ u ∣ (n + 1).choose (k + 1) * (k + 1) := hid ▸ Dvd.dvd.mul_right hu _
  obtain ⟨a, j', hj', hjeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1) (by omega) p
    (by have := hp.two_le; omega)
  replace h1 : p ^ u ∣ (n + 1).choose (k + 1) * p ^ a * j' := by
    rw [mul_assoc, ← hjeq]; exact h1
  have hcop : Nat.Coprime (p ^ u) j' :=
    Nat.Coprime.pow_left u ((Nat.Prime.coprime_iff_not_dvd hp).2 hj')
  have h2 : p ^ u ∣ (n + 1).choose (k + 1) * p ^ a := hcop.dvd_of_dvd_mul_right h1
  have hj'pos : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with h | h
    · subst h; simp at hjeq
    · exact h
  have hineq : a + e ≤ k + 1 - 1 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    · have h5 : 5 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp5 a
      have h6 : p ^ a ≤ p ^ a * j' := Nat.le_mul_of_pos_right _ hj'pos
      have := bn_pow5 a
      omega
  have h3 : p ^ (u + e) ∣ (n + 1).choose (k + 1) * p ^ (a + e) := by
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_dvd_mul_right h2 _
  exact h3.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow p hineq))

lemma bn_term (p u c j e Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hu : p ^ u ∣ c)
    (hY : p ∣ Y) (he : e ≤ 2) (hj : e + 1 ≤ j) : p ^ (u + e) * Y ∣ c.choose j * Y ^ j := by
  obtain ⟨Y', rfl⟩ := hY
  have h := bn_core p u c j e hp hp5 hc hu he hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w * Y' ^ m, ?_⟩
  calc c.choose (m + 1) * (p * Y') ^ (m + 1)
      = (c.choose (m + 1) * p ^ m) * p * Y' * Y' ^ m := by ring
    _ = p ^ (u + e) * (p * Y') * (w * Y' ^ m) := by rw [hw]; ring

/-- K1. Binomial remainder after three terms: p ≥ 5, p^u | c, p | Y. -/
lemma bin3 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c) (hu : p ^ u ∣ c) (hY : p ∣ Y)
    (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2 + p ^ (u + 2) * Y * z := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 + 1 := ⟨c - 2, by omega⟩
  rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hd : ((p ^ (u + 2) * Y : ℕ) : ℤ) ∣ ∑ i ∈ range n, (↑Y * t) ^ (i + 1 + 1 + 1)
      * s ^ (n + 1 + 1 - (i + 1 + 1 + 1)) * ((n + 1 + 1).choose (i + 1 + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    have hk := bn_term p u (n + 1 + 1) (i + 1 + 1 + 1) 2 Y hp hp5 (by omega) hu hY le_rfl
      (by omega)
    have := (Int.natCast_dvd_natCast.mpr hk).mul_right
      (t ^ (i + 1 + 1 + 1) * s ^ (n + 1 + 1 - (i + 1 + 1 + 1)))
    push_cast at this ⊢
    convert this using 1
    ring
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one]
  push_cast
  ring

/-- K2. Binomial remainder after two terms: p ≥ 5, p^u | c, p | Y. -/
lemma bin2 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hu : p ^ u ∣ c) (hY : p ∣ Y)
    (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t) + p ^ (u + 1) * Y * z := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  have hd : ((p ^ (u + 1) * Y : ℕ) : ℤ) ∣ ∑ i ∈ range n, (↑Y * t) ^ (i + 1 + 1)
      * s ^ (n + 1 - (i + 1 + 1)) * ((n + 1).choose (i + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    have hk := bn_term p u (n + 1) (i + 1 + 1) 1 Y hp hp5 (by omega) hu hY (by omega)
      (by omega)
    have := (Int.natCast_dvd_natCast.mpr hk).mul_right
      (t ^ (i + 1 + 1) * s ^ (n + 1 - (i + 1 + 1)))
    push_cast at this ⊢
    convert this using 1
    ring
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one]
  push_cast
  ring

lemma dp_symdiv (N d : ℕ) (hd : Odd d) :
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

lemma dp_gauss1 (n : ℕ) : 2 * ∑ t ∈ range n, (t : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

lemma dp_gauss2 (n : ℕ) : 6 * ∑ t ∈ range n, (t : ℤ) ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

lemma dp_shift2 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hu : p ^ u ∣ c)
    (hY : p ∣ Y) (t : ℤ) (M : ℕ) :
    ∃ V : ℤ, ∑ s ∈ range M, ((s : ℤ) + Y * t) ^ c
      = ∑ s ∈ range M, (s : ℤ) ^ c + c * (Y * t) * ∑ s ∈ range M, (s : ℤ) ^ (c - 1)
        + p ^ (u + 1) * Y * V := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨z, hz⟩ := bin2 p u c Y hp hp5 hc hu hY (M : ℤ) t
    refine ⟨V + z, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hV + hz

lemma dp_block2 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hu : p ^ u ∣ c)
    (hY : p ∣ Y) (j : ℕ) :
    ∃ W : ℤ, ∑ k ∈ range (Y * j), (k : ℤ) ^ c
      = j * ∑ k ∈ range Y, (k : ℤ) ^ c
        + c * Y * (∑ t ∈ range j, (t : ℤ)) * ∑ k ∈ range Y, (k : ℤ) ^ (c - 1)
        + p ^ (u + 1) * Y * W := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ := dp_shift2 p u c Y hp hp5 hc hu hY (j : ℤ) Y
    refine ⟨W + V, ?_⟩
    rw [Nat.mul_succ, Finset.sum_range_add]
    have hs : ∑ x ∈ range Y, ((Y * j + x : ℕ) : ℤ) ^ c
        = ∑ s ∈ range Y, ((s : ℤ) + Y * j) ^ c := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      ring
    rw [hs]
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination hW + hV

lemma dp_shift3 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c) (hu : p ^ u ∣ c)
    (hY : p ∣ Y) (t : ℤ) (M : ℕ) :
    ∃ V : ℤ, ∑ s ∈ range M, ((s : ℤ) + Y * t) ^ c
      = ∑ s ∈ range M, (s : ℤ) ^ c + c * (Y * t) * ∑ s ∈ range M, (s : ℤ) ^ (c - 1)
        + ((c.choose 2 : ℕ) : ℤ) * (Y * t) ^ 2 * ∑ s ∈ range M, (s : ℤ) ^ (c - 2)
        + p ^ (u + 2) * Y * V := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨z, hz⟩ := bin3 p u c Y hp hp5 hc hu hY (M : ℤ) t
    refine ⟨V + z, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hV + hz

lemma dp_block3 (p u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c) (hu : p ^ u ∣ c)
    (hY : p ∣ Y) (j : ℕ) :
    ∃ W : ℤ, ∑ k ∈ range (Y * j), (k : ℤ) ^ c
      = j * ∑ k ∈ range Y, (k : ℤ) ^ c
        + c * Y * (∑ t ∈ range j, (t : ℤ)) * ∑ k ∈ range Y, (k : ℤ) ^ (c - 1)
        + ((c.choose 2 : ℕ) : ℤ) * Y ^ 2 * (∑ t ∈ range j, (t : ℤ) ^ 2)
          * ∑ k ∈ range Y, (k : ℤ) ^ (c - 2)
        + p ^ (u + 2) * Y * W := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ := dp_shift3 p u c Y hp hp5 hc hu hY (j : ℤ) Y
    refine ⟨W + V, ?_⟩
    rw [Nat.mul_succ, Finset.sum_range_add]
    have hs : ∑ x ∈ range Y, ((Y * j + x : ℕ) : ℤ) ^ c
        = ∑ s ∈ range Y, ((s : ℤ) + Y * j) ^ c := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      ring
    rw [hs]
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination hW + hV

lemma dp_half (p u c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hu : p ^ u ∣ c) :
    ∃ h g : ℕ, c = h + h ∧ h = p ^ u * g := by
  obtain ⟨h, hh⟩ := hc
  have hcop : Nat.Coprime (p ^ u) 2 := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2 : p ^ u ∣ 2 * h := by rw [two_mul, ← hh]; exact hu
  obtain ⟨g, hg⟩ := hcop.dvd_of_dvd_mul_left h2
  exact ⟨h, g, hh, hg⟩

/-- K3. -/
lemma base_deep (p u m c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hc2 : 2 ≤ c)
    (hu : p ^ u ∣ c) :
    ∃ x : ℤ, ∑ k ∈ range (p * m), (k : ℤ) ^ c
      = m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ (u + 2) * x := by
  obtain ⟨h, g, hh, hg⟩ := dp_half p u c hp hp5 hc hu
  have hodd : Odd (c - 1) := ⟨h - 1, by omega⟩
  obtain ⟨z, hz⟩ := dp_symdiv p (c - 1) hodd
  obtain ⟨W, hW⟩ := dp_block2 p u c p hp hp5 (by omega) hu dvd_rfl m
  have hh' : (c : ℤ) = h + h := by exact_mod_cast hh
  have hg' : (h : ℤ) = p ^ u * g := by exact_mod_cast hg
  refine ⟨g * (∑ t ∈ range m, (t : ℤ)) * z + W, ?_⟩
  linear_combination hW
    + ((p : ℤ) * (∑ t ∈ range m, (t : ℤ)) * ∑ k ∈ range p, (k : ℤ) ^ (c - 1)) * hh'
    + ((h : ℤ) * p * (∑ t ∈ range m, (t : ℤ))) * hz
    + ((p : ℤ) ^ 2 * (∑ t ∈ range m, (t : ℤ)) * z) * hg'

/-- K4. -/
lemma lift_deep (p u N c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hN : p ∣ N) (hc : Even c) (hc2 : 2 ≤ c)
    (hu : p ^ u ∣ c) :
    ∃ x : ℤ, ∑ k ∈ range (p * N), (k : ℤ) ^ c
      = p * ∑ k ∈ range N, (k : ℤ) ^ c + p ^ (u + 2) * N * x := by
  obtain ⟨h, g, hh, hg⟩ := dp_half p u c hp hp5 hc hu
  have hodd : Odd (c - 1) := ⟨h - 1, by omega⟩
  obtain ⟨z, hz⟩ := dp_symdiv N (c - 1) hodd
  obtain ⟨W, hW⟩ := dp_block3 p u c N hp hp5 hc2 hu hN p
  rw [mul_comm N p] at hW
  have hh' : (c : ℤ) = h + h := by exact_mod_cast hh
  have hg' : (h : ℤ) = p ^ u * g := by exact_mod_cast hg
  have hch : c.choose 2 = h * (c - 1) := by
    rw [Nat.choose_two_right, hh, show (h + h) * (h + h - 1) = h * (h + h - 1) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have hch' : ((c.choose 2 : ℕ) : ℤ) = h * ((c : ℤ) - 1) := by
    rw [hch]; push_cast [Nat.cast_sub (show 1 ≤ c by omega)]; ring
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have hpr : (p : ℤ) = 2 * r + 1 := by exact_mod_cast hr
  have hT1 : ∑ t ∈ range p, (t : ℤ) = p * r := by
    have := dp_gauss1 p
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
    ⟨((p : ℤ) - 1) * (2 * p - 1), by rw [dp_gauss2]; ring⟩
  obtain ⟨a, ha⟩ := hcopZ.dvd_of_dvd_mul_left hdvd6
  obtain ⟨n', hn'⟩ := hN
  have hn : (N : ℤ) = p * n' := by exact_mod_cast hn'
  rw [hT1, ha, hch'] at hW
  set Q1 := ∑ k ∈ range N, (k : ℤ) ^ (c - 1)
  set Q2 := ∑ k ∈ range N, (k : ℤ) ^ (c - 2)
  refine ⟨g * r * n' * z + g * ((c : ℤ) - 1) * n' * a * Q2 + W, ?_⟩
  linear_combination hW
    + ((N : ℤ) * p * r * Q1) * hh'
    + ((h : ℤ) * N * p * r) * hz
    + ((N : ℤ) * p * r * N * z + ((c : ℤ) - 1) * N ^ 2 * p * a * Q2) * hg'
    + ((p : ℤ) ^ u * g * p * r * N * z + (p : ℤ) ^ u * g * ((c : ℤ) - 1) * N * p * a * Q2) * hn

/-- K5. -/
lemma level_deep (p u m c v : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hc2 : 2 ≤ c)
    (hu : p ^ u ∣ c) :
    ∃ x : ℤ, ∑ k ∈ range (p ^ (v + 1) * m), (k : ℤ) ^ c
      = p ^ v * m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ (v + u + 2) * x := by
  induction v with
  | zero =>
    obtain ⟨x, hx⟩ := base_deep p u m c hp hp5 hc hc2 hu
    refine ⟨x, ?_⟩
    simp only [zero_add, pow_one, pow_zero, one_mul]
    exact hx
  | succ v ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := lift_deep p u (p ^ (v + 1) * m) c hp hp5
      (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) hc hc2 hu
    refine ⟨x + m * y, ?_⟩
    rw [show p ^ (v + 1 + 1) * m = p * (p ^ (v + 1) * m) by ring, hy, hx]
    push_cast
    ring

lemma km_perm (p g : ℕ) (hp : p.Prime) (hg : ¬ p ∣ g) (f : ℕ → ℤ) :
    ∑ k ∈ range p, f (g * k % p) = ∑ k ∈ range p, f k := by
  have hcop : Nat.gcd p g = 1 := (hp.coprime_iff_not_dvd.mpr hg)
  have hinj : Set.InjOn (fun k => g * k % p) (range p) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : g * a ≡ g * b [MOD p] := hab
    have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have himg : (range p).image (fun k => g * k % p) = range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨k, -, rfl⟩ := hx
      exact Nat.mod_lt _ hp.pos
    · rw [card_image_of_injOn hinj]
  rw [← sum_image (f := f) hinj, himg]

lemma km_step (p e d g : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 1 ≤ d) (he : p ^ e ∣ d)
    (hg : ¬ p ∣ g) :
    ∃ Z : ℤ, ((g : ℤ) ^ d - 1) * ∑ k ∈ range p, (k : ℤ) ^ d
      = d * p * ∑ k ∈ range p, (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (d - 1))
        + (p : ℤ) ^ (e + 2) * Z := by
  have hb : ∀ k : ℕ, ∃ z : ℤ, ((g * k : ℕ) : ℤ) ^ d = ((g * k % p : ℕ) : ℤ) ^ d
      + d * ((g * k % p : ℕ) : ℤ) ^ (d - 1) * (p * ((g * k / p : ℕ) : ℤ)) + p ^ (e + 1) * p * z := by
    intro k
    obtain ⟨z, hz⟩ := bin2 p e d p hp hp5 hd he dvd_rfl ((g * k % p : ℕ) : ℤ) ((g * k / p : ℕ) : ℤ)
    refine ⟨z, ?_⟩
    rw [← hz]
    congr 1
    exact_mod_cast (Nat.mod_add_div (g * k) p).symm
  choose z hz using hb
  refine ⟨∑ k ∈ range p, z k, ?_⟩
  have h1 : ∑ k ∈ range p, ((g * k : ℕ) : ℤ) ^ d = (g : ℤ) ^ d * ∑ k ∈ range p, (k : ℤ) ^ d := by
    rw [mul_sum]; refine sum_congr rfl (fun k _ => ?_); push_cast; ring
  have h2 : ∑ k ∈ range p, ((g * k % p : ℕ) : ℤ) ^ d = ∑ k ∈ range p, (k : ℤ) ^ d :=
    km_perm p g hp hg (fun x => (x : ℤ) ^ d)
  rw [sum_congr rfl (fun k _ => hz k), sum_add_distrib, sum_add_distrib, h2] at h1
  have h3 : ∑ k ∈ range p, (d : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (d - 1) * (p * ((g * k / p : ℕ) : ℤ))
      = d * p * ∑ k ∈ range p, (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (d - 1)) := by
    rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)
  have h4 : ∑ k ∈ range p, (p : ℤ) ^ (e + 1) * p * z k = (p : ℤ) ^ (e + 2) * ∑ k ∈ range p, z k := by
    rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)
  linear_combination -h1 + h3 + h4

lemma km_cong (p c g : ℕ) (hp : p.Prime) (hg : ¬ p ∣ g) (hr : c % (p - 1) ≠ 0) :
    ((∑ k ∈ range p, (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (c - 1)) : ℤ) : ZMod p)
      = ((∑ k ∈ range p, (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (c % (p - 1) - 1)) : ℤ)
          : ZMod p) := by
  have := Fact.mk hp
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  refine sum_congr rfl (fun k hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have hkp : k < p := mem_range.mp hk
    have hs : ((g * k % p : ℕ) : ZMod p) ≠ 0 := by
      rw [ZMod.natCast_mod]
      push_cast
      refine mul_ne_zero ?_ ?_
      · intro h; exact hg ((CharP.cast_eq_zero_iff (ZMod p) p g).mp h)
      · intro h
        have := (CharP.cast_eq_zero_iff (ZMod p) p k).mp h
        exact absurd (Nat.le_of_dvd hk0 this) (by omega)
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, c - 1 = (c % (p - 1) - 1) + (p - 1) * m := by
      refine ⟨c / (p - 1), ?_⟩
      have := Nat.div_add_mod c (p - 1)
      generalize (p - 1) * (c / (p - 1)) = M at this ⊢
      generalize c % (p - 1) = R at this hr ⊢
      omega
    rw [hm, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hs, one_pow, mul_one]

lemma km_gen (p r : ℕ) (hp : p.Prime) (hr0 : r ≠ 0) (hr : r < p - 1) :
    ∃ g : ℕ, ¬ p ∣ g ∧ ¬ (p : ℤ) ∣ (g : ℤ) ^ r - 1 := by
  have := Fact.mk hp
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf ζ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, ZMod.card_units]
  have hne : ζ ^ r ≠ 1 := pow_ne_one_of_lt_orderOf hr0 (hord ▸ hr)
  refine ⟨(ζ : ZMod p).val, ?_, ?_⟩
  · intro h
    have h' : (((ζ : ZMod p).val : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h
    rw [ZMod.natCast_zmod_val] at h'
    exact ζ.ne_zero h'
  · intro h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    push_cast at h
    rw [ZMod.natCast_zmod_val, sub_eq_zero] at h
    apply hne
    ext
    simpa using h

/-- K6. Kummer congruence in power-sum form: if (p-1) ∤ c and p^2 ∤ Q_r(p) for r = c mod (p-1),
then v_p(Q_c(p)) ≤ 1 + v_p(c). -/
lemma kummer (p u c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (hr : c % (p - 1) ≠ 0)
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c % (p - 1)))
    (hu : p ^ u ∣ c) (hu' : ¬ p ^ (u + 1) ∣ c) :
    ¬ (p : ℤ) ^ (u + 2) ∣ ∑ k ∈ range p, (k : ℤ) ^ c := by
  have hrlt : c % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
  obtain ⟨g, hg, hgr⟩ := km_gen p (c % (p - 1)) hp hr hrlt
  obtain ⟨Z1, hZ1⟩ := km_step p 0 (c % (p - 1)) g hp hp5 (Nat.pos_of_ne_zero hr) (by simp) hg
  obtain ⟨Z2, hZ2⟩ := km_step p u c g hp hp5 hc hu hg
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hWr : ¬ (p : ℤ) ∣ ∑ k ∈ range p,
      (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (c % (p - 1) - 1)) := by
    rintro ⟨w, hw⟩
    apply hreg
    apply hpZ.pow_dvd_of_dvd_mul_left 2 hgr
    rw [hZ1, hw]
    exact ⟨(c % (p - 1) : ℕ) * w + Z1, by ring⟩
  have hWc : ¬ (p : ℤ) ∣ ∑ k ∈ range p,
      (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (c - 1)) := by
    intro h
    apply hWr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
    rw [← km_cong p c g hp hg hr]
    exact h
  intro hdiv
  apply hu'
  have h5 : (p : ℤ) ^ (u + 2) ∣ (c : ℤ) * p * ∑ k ∈ range p,
      (((g * k / p : ℕ) : ℤ) * ((g * k % p : ℕ) : ℤ) ^ (c - 1)) := by
    have := dvd_sub (dvd_mul_of_dvd_right hdiv ((g : ℤ) ^ c - 1)) (dvd_mul_right ((p : ℤ) ^ (u + 2)) Z2)
    rw [hZ2, add_sub_cancel_right] at this
    exact this
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_succ, mul_right_comm] at h5
  have h6 := (mul_dvd_mul_iff_right hp0).mp h5
  have h7 := hpZ.pow_dvd_of_dvd_mul_right (u + 1) hWc h6
  exact_mod_cast h7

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

lemma c2_gauss (n : ℕ) : (∑ k ∈ Icc 1 n, k) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

lemma c2_icc (c : ℕ) (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℤ) ^ c = ∑ k ∈ range (n + 1), (k : ℤ) ^ c := by
  induction n with
  | zero => simp [zero_pow hc.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]

lemma c2_split (p w n : ℕ) (hn : 0 < n) (hp : p.Prime) (hw : 0 < w)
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

lemma c2_dvd (p n b c N V m E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 0 < c)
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
    hcop2.dvd_of_dvd_mul_right ((c2_gauss n).symm ▸ hPN.trans hNprod)
  have hS : p ^ E ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq]
    exact (pow_dvd_pow p hE1).trans (pow_mul p (V + 1) b ▸ pow_dvd_pow_of_dvd hT b)
  have hSz : (p : ℤ) ^ E ∣ ∑ k ∈ range (n + 1), (k : ℤ) ^ c := by
    rw [← c2_icc c hc n]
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

lemma c2_cop (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) a :=
  IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ha)

lemma c2_ndm (p m : ℕ) (hm : ¬ p ∣ m) : ¬ (p : ℤ) ∣ (m : ℤ) := fun h =>
  hm (Int.natCast_dvd_natCast.mp h)

lemma c2_five (k : ℕ) : 2 * k < 5 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k 5 (by norm_num)
    rw [pow_succ]; omega

lemma c2_exact (p c : ℕ) (hp : p.Prime) (hc : c ≠ 0) :
    ∃ u : ℕ, p ^ u ∣ c ∧ ¬ p ^ (u + 1) ∣ c := by
  obtain ⟨u, c', hc', hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc p hp.one_lt.ne'
  refine ⟨u, hcu ▸ dvd_mul_right _ _, ?_⟩
  intro h
  rw [hcu, pow_succ] at h
  exact hc' ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos u)).mp h)

theorem even_class_div (p n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Even c)
    (hc2 : 2 ≤ c) (hb : 1 ≤ b) (hpn : p ∣ n * (n + 1)) (hd : (p - 1) ∣ c) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  obtain ⟨N, V, m, hN, hNm, hm, -⟩ := c2_split p 1 n hn hp one_pos (by simpa using hpn)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨x, hx⟩ := level p m c V hp hp2 (by omega) hd
  rw [← hNm] at hx
  have hD := c2_dvd p n b c N V m (V + 1) hp hp2 (by omega) hN hNm heq (by nlinarith) (by nlinarith)
  rw [hx] at hD
  have h1 : (p : ℤ) ^ (V + 1) ∣ (m : ℤ) * p ^ V := by
    have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + 1)) x)
    rw [show -(m : ℤ) * p ^ V + p ^ (V + 1) * x - p ^ (V + 1) * x = -((m : ℤ) * p ^ V) by ring,
      dvd_neg] at this
    exact this
  rw [pow_succ, mul_comm (m : ℤ)] at h1
  exact c2_ndm p m hm ((mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1)

theorem even_class_reg (p n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c)
    (hc2 : 2 ≤ c) (hb : 4 ≤ b) (hcb : c + 2 ≤ 2 * b) (hpn : p ∣ n * (n + 1))
    (hr : c % (p - 1) ≠ 0)
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c % (p - 1))) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  have hp2 : p ≠ 2 := by omega
  obtain ⟨N, V, m, hN, hNm, hm, -⟩ := c2_split p 1 n hn hp one_pos (by simpa using hpn)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨u, hu, hu'⟩ := c2_exact p c hp (by omega)
  have hpu : p ^ u ≤ c := Nat.le_of_dvd (by omega) hu
  have h5u : 5 ^ u ≤ p ^ u := Nat.pow_le_pow_left hp5 u
  have hub : u + 2 ≤ b := by
    by_contra hcon
    have h1 : 5 ^ (b - 1) ≤ 5 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := c2_five (b - 1)
    omega
  have huc : u + 2 ≤ c := by
    have := c2_five u
    rcases Nat.eq_zero_or_pos u with h | h
    · omega
    · omega
  obtain ⟨x, hx⟩ := level_deep p u m c V hp hp5 hc hc2 hu
  rw [← hNm] at hx
  have hD := c2_dvd p n b c N V m (V + u + 2) hp hp2 (by omega) hN hNm heq (by nlinarith)
    (by nlinarith)
  rw [hx] at hD
  set Q := ∑ k ∈ range p, (k : ℤ) ^ c with hQ
  have h1 : (p : ℤ) ^ V * (p : ℤ) ^ (u + 2) ∣ (p : ℤ) ^ V * ((m : ℤ) * Q) := by
    have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + u + 2)) x)
    rw [show (p : ℤ) ^ V * m * Q + p ^ (V + u + 2) * x - p ^ (V + u + 2) * x = p ^ V * (m * Q) by ring,
      show V + u + 2 = V + (u + 2) by ring, pow_add] at this
    exact this
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1
  exact kummer p u c hp hp5 (by omega) hr hreg hu hu'
    ((c2_cop p hp m (c2_ndm p m hm) _).dvd_of_dvd_mul_left h2)

theorem odd_class_reg2 (p w n b c : ℕ) (hn : 0 < n) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Odd c)
    (hc5 : 5 ≤ c) (hb : 3 ≤ b) (hw : 0 < w) (hpn : p ^ w ∣ n * (n + 1))
    (hr : (c - 1) % (p - 1) ≠ 0)
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ ((c - 1) % (p - 1)))
    (hpc : ¬ p ^ w ∣ c) (hpc1 : ¬ p ^ w ∣ c - 1) :
    (∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  have hp2 : p ≠ 2 := by omega
  obtain ⟨N, V, m, hN, hNm, hm, hwV⟩ := c2_split p w n hn hp hw hpn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, hy⟩ := sym3 N c hc hc5
  have hce : Even (c - 1) := by
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, by omega⟩
  obtain ⟨u, hu, hu'⟩ := c2_exact p (c - 1) hp (by omega)
  have huV : u ≤ V := by
    by_contra hcon
    exact hpc1 ((pow_dvd_pow p (by omega)).trans hu)
  obtain ⟨x, hx⟩ := level_deep p u m (c - 1) V hp hp5 hce (by omega) hu
  rw [← hNm] at hx
  set P := ∑ k ∈ range p, (k : ℤ) ^ (c - 1) with hP
  have hD := c2_dvd p n b c N V m (3 * (V + 1)) hp hp2 (by omega) hN hNm heq (by nlinarith)
    (by nlinarith)
  have hNz : (N : ℤ) = (p : ℤ) ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have h1 : (p : ℤ) ^ (2 * V + 1) * (p : ℤ) ^ (V + 2) ∣
      (p : ℤ) ^ (2 * V + 1) * (4 * c * m * ((m : ℤ) * P + p ^ (u + 2) * x)) := by
    have e1 : 4 * (c : ℤ) * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) = 8 * ∑ k ∈ range N, (k : ℤ) ^ c
        - (p : ℤ) ^ (3 * (V + 1)) * (m ^ 3 * y) := by
      rw [hy, hNz]; ring
    have e2 := dvd_sub (dvd_mul_of_dvd_right hD 8) (dvd_mul_right ((p : ℤ) ^ (3 * (V + 1))) (m ^ 3 * y))
    rw [← e1, hx, hNz, show 3 * (V + 1) = 2 * V + 1 + (V + 2) by ring, pow_add,
      show 4 * (c : ℤ) * (p ^ (V + 1) * m) * (p ^ V * m * P + p ^ (V + u + 2) * x)
        = (p : ℤ) ^ (2 * V + 1) * (4 * c * m * ((m : ℤ) * P + p ^ (u + 2) * x)) by ring] at e2
    exact e2
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * V + 1) hp0)).mp h1
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have h' : p ∣ 4 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  rw [show (4 : ℤ) * c * m * ((m : ℤ) * P + p ^ (u + 2) * x)
      = (4 * m) * ((c : ℤ) * ((m : ℤ) * P + p ^ (u + 2) * x)) by ring] at h2
  have hcop : IsCoprime ((p : ℤ) ^ (V + 2)) (4 * m) :=
    (c2_cop p hp 4 h4 _).mul_right (c2_cop p hp m (c2_ndm p m hm) _)
  have h3 := hcop.dvd_of_dvd_mul_left h2
  obtain ⟨j, c', hc', hcj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show c ≠ 0 by omega) p hp.one_lt.ne'
  have hjV : j ≤ V := by
    by_contra hcon
    exact hpc ((pow_dvd_pow p (by omega)).trans (hcj ▸ (pow_dvd_pow p (show V + 1 ≤ j by omega)).trans
      (dvd_mul_right _ _)))
  have hju : u + j ≤ V := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · omega
    · have hpc' : p ∣ c := hcj ▸ (dvd_pow_self p hj.ne').trans (dvd_mul_right _ _)
      have hu0 : u = 0 := by
        by_contra hcon
        have hpc1' : p ∣ c - 1 := (dvd_pow_self p hcon).trans hu
        have h1' := Nat.dvd_sub hpc' hpc1'
        rw [show c - (c - 1) = 1 by omega] at h1'
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1')
      omega
  rw [hcj, show V + 2 = j + (V + 2 - j) by omega, pow_add] at h3
  push_cast at h3
  rw [mul_assoc] at h3
  have h6 := (mul_dvd_mul_iff_left (pow_ne_zero j hp0)).mp h3
  have h7 := (c2_cop p hp c' (c2_ndm p c' hc') _).dvd_of_dvd_mul_left h6
  have h8 : (p : ℤ) ^ (u + 2) ∣ (m : ℤ) * P + p ^ (u + 2) * x :=
    (pow_dvd_pow (p : ℤ) (by omega)).trans h7
  have h9 : (p : ℤ) ^ (u + 2) ∣ (m : ℤ) * P := by
    simpa using dvd_sub h8 (dvd_mul_right ((p : ℤ) ^ (u + 2)) x)
  exact kummer p u (c - 1) hp hp5 (by omega) hr hreg hu hu'
    ((c2_cop p hp m (c2_ndm p m hm) _).dvd_of_dvd_mul_left h9)

lemma cast_reg (p d : ℕ) (h : ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ d) :
    ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ d := by
  intro h'
  apply h
  have : ((p ^ 2 : ℕ) : ℤ) ∣ ((∑ k ∈ range p, k ^ d : ℕ) : ℤ) := by
    push_cast
    exact h'
  exact Int.natCast_dvd_natCast.mp this

lemma five_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  by_contra hlt
  have hp1 := hp.two_le
  have hp4 : p = 4 := by omega
  rw [hp4] at hp
  norm_num at hp

def H1 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 2 → 5 ≤ n → n < 2 ^ b → Even c → (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n * (n + 1) → c % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (c % (p - 1))) → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H2 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 2 → 5 ≤ n → n < 2 ^ b → Odd c → (∀ p w : ℕ, p.Prime → p ≠ 2 → 0 < w → p ^ w ∣ n * (n + 1) → (p - 1) ∣ (c - 1) → p ^ (w + 1) ∣ c) → (∀ p w : ℕ, p.Prime → p ≠ 2 → 0 < w → p ^ w ∣ n * (n + 1) → ¬ (p - 1) ∣ (c - 1) → p ^ w ∣ c ∨ p ^ w ∣ c - 1 ∨ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((c - 1) % (p - 1))) → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 b c n hb hbc hc hn hn5 heq
  have hn0 : 0 < n := by omega
  rcases le_or_gt (2 ^ b) n with hsz | hsz
  · exact absurd heq (size b c n (by omega) hc hsz).ne'
  rcases Nat.even_or_odd c with hce | hco
  · refine h1 b c n hb hbc hc hn hn5 hsz hce (fun p hp hp2 hpn => ?_) heq
    by_contra hcon
    by_cases hr : c % (p - 1) = 0
    · exact even_class_div p n b c hn0 hp hp2 hce (by omega) (by omega) hpn
        (Nat.dvd_of_mod_eq_zero hr) heq
    · have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hce
        omega
      have hreg : ¬ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (c % (p - 1)) := fun h => hcon ⟨hr, h⟩
      exact even_class_reg p n b c hn0 hp (five_le p hp hp2 hp3) hce (by omega) hb hc hpn hr
        (cast_reg p _ hreg) heq
  · refine h2 b c n hb hbc hc hn hn5 hsz hco (fun p w hp hp2 hw hpn hd => ?_)
      (fun p w hp hp2 hw hpn hd => ?_) heq
    · by_contra hpc
      exact odd_class_div p w n b c hn0 hp hp2 hco (by omega) (by omega) hw hpn hd hpc heq
    · by_contra hcon
      rw [not_or, not_or] at hcon
      have hr : (c - 1) % (p - 1) ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hco
        omega
      exact odd_class_reg2 p w n b c hn0 hp (five_le p hp hp2 hp3) hco (by omega) (by omega) hw hpn
        hr (cast_reg p _ hcon.2.2) hcon.1 hcon.2.1 heq

end OMA.R_mo_144208_R1_H4_R1_H3_R1_H2_R1
