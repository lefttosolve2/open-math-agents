import OMAReductions.R_mo_144208_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4.R1.H3.R1.H3.R1.H1 (even a ≥ 2, n ≡ 2 (mod 8), n ≥ 5, 2^(a + v_2(b) + 2) not dividing n - 2, b ≥ 4, ab < c ≤ ab + b - 2:
(1^a + ... + n^a)^b ≠ 1^c + ... + n^c).

main proves every case outside four explicit classes, by exact p-adic valuations of power sums at the
odd primes of n(n+1). Write S_t = 1^t + ... + n^t, Q_t(N) = 0^t + ... + (N-1)^t, and let p be an odd
prime with p^w exactly dividing N, N = n or n + 1.
* New lower bound (ea_nz, ea_low, ea_left): if (p-1) does not divide a then p^w | S_a, so p^(bw) | S_c.
* Upper bounds for S_c (cap_* of the parent's method): v_p(S_c) = w - 1 if (p-1) | c;
  = w + v_p(c) if c is even and (p, c) is regular; ≤ 2w + v_p(c) + v_p(c-1) if c is odd and
  (p-1) | c-1 or (p, c-1) is regular. Regular means p^2 does not divide Q_e(p), e the residue mod p-1.
* Hence (ea_prime_core): a prime p ≥ 5 of n(n+1) with (p-1) not dividing a, regular for c, forces
  p^(b-1) | c (c even) or p^(b-2) | c(c-1) (c odd).
* If (p-1) | a then v_p(S_a) = w - 1 exactly, and (ea_div_core): w = 1 forces c even with (p-1) | c;
  w ≥ 2 forces (p-1) not dividing c.

* H1 (unit class): every odd prime p of n(n+1) divides it once and has (p-1) | a and (p-1) | c, so all
  these valuations are 0 on both sides (first instances n = 5, a = 4 and n = 6, a = 6); and modulo p,
  with n or n + 1 = p m, (-m)^b = -m (ea_unit_core; this forces b odd for n = 5 and n = 6). For n < 25
  this is covered by a cited theorem: Berczes, Hajdu, Miyazaki, Pink, J. Number Theory 163 (2016)
  43-60, Thm 2.1: for x < 25 and m ≥ 3 the only solutions of 1^k + ... + x^k = y^m are x = 1 and
  (x, k, y, m) = (8, 3, 6, 4). In the tested range the class is empty for n ≥ 25.
* H2 (square class): (p-1) | a for all primes p ≥ 5 of n(n+1), some odd p has p^2 | n(n+1), and every
  odd p with p^w exactly dividing n(n+1), w ≥ 2, passes the exact tests (ea_sq_core; left side is
  exactly b(w-1)): (p-1) does not divide c; c odd with (p-1) | c-1 forces v_p(c) = (b-2)(w-1) - 1
  exactly (new lower bound ea_odd_low: p^(2w-1+x) | S_c for odd c, p^x | c); and for regular p,
  p^((b-1)(w-1)-1) | c (c even) or p^((b-2)(w-1)-2) | c(c-1) (c odd).
* H3 (irregular, second order): some prime p ≥ 5 of n(n+1) is irregular for c and passes the second-order
  test: p^3 | Q_c(p) (c even), or p^3 | Q_(c-1)(p) or p^(b-3) | c (c odd). Same wording as the odd-a
  leftover of the parent (its cap_even_sec, cap_odd_sec; here via ea_irr_core).
* H4 (deep power, exact exponents, at every prime): some prime p ≥ 5 of n(n+1) has (p-1) not dividing a,
  and EVERY such p, with p^w exactly dividing n(n+1) and p^u exactly dividing a, has p^((b-1)w + bu) | c (c even), or p^(b(w+u) - 2w + 1) | c
  (c odd, (p-1) | c-1), or p^(b(w+u) - 2w) | c(c-1) (c odd otherwise). New Kummer lower bound
  (ea_kl: p^u | t, (p-1) not dividing t gives p^(u+1) | Q_t(p)) lifted by level_deep: p^(w+u) | S_a,
  so the left side is b(w+u); ea_deep_core compares it with the caps above, using the sharper
  2w - 1 + v_p(c) cap when (p-1) | c-1. Strictly easier: c < n b^2 by size, so this is a thin set.

Tested: for fixed (n, b, c - ab) at most two a can solve the equation (the size crossing). Over all
n ≤ 400 with n ≡ 1, 2 (mod 4), 4 ≤ b ≤ 40 there are 132,417 crossing triples with even a; main closes
130,616 of them outright and all 751 of the square class by the exact tests now inside H2; the
classes hold 27 (H1, b odd only), 0 (H2), at most 988 (H3), 0 (H4; 6 under the older p^(b-1), p^(b-2)
wording), none a solution. Wider scan (n ≤ 1000, 4 ≤ b ≤ 60, 774,892 crossing triples): H4 holds 0
(3 if the condition is asked at one prime only: n = 573, 574, 581, c = 441, closed at p = 41). Whole step:
exact search modulo 2^61 - 1 as for the parent (n ≤ 600, a ≤ 80, b ≤ 50 and n ≤ 250, a ≤ 200, b ≤ 100),
no solutions. Base lemmas (base .. odd_a_core) are copied from the same owner's parent reduction;
ea_* and even_a_core are new.
-/

namespace OMA.R_mo_144208_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

lemma rf_pow5 (a : ℕ) : 4 * a + 1 ≤ 5 ^ a := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma rf_pow3 (a : ℕ) : 2 * a + 1 ≤ 3 ^ a := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma rf_core_o (p a c j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 1 ≤ c) (ha : p ^ a ∣ c)
    (hj : 3 ≤ j) : p ^ a ∣ c.choose j * p ^ (j - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hid := Nat.add_one_mul_choose_eq n k
  have h1 : p ^ a ∣ (n + 1).choose (k + 1) * (k + 1) := hid ▸ Dvd.dvd.mul_right ha _
  obtain ⟨e, j', hj', hjeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1) (by omega) p
    (by have := hp.two_le; omega)
  replace h1 : p ^ a ∣ (n + 1).choose (k + 1) * p ^ e * j' := by
    rw [mul_assoc, ← hjeq]; exact h1
  have hcop : Nat.Coprime (p ^ a) j' :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hj')
  have h2 : p ^ a ∣ (n + 1).choose (k + 1) * p ^ e := hcop.dvd_of_dvd_mul_right h1
  have hj'pos : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with h | h
    · subst h; simp at hjeq
    · exact h
  have hineq : e ≤ k + 1 - 2 := by
    rcases Nat.eq_zero_or_pos e with he | he
    · omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have h5 : 3 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp3 e
      have h6 : p ^ e ≤ p ^ e * j' := Nat.le_mul_of_pos_right _ hj'pos
      have := rf_pow3 e
      omega
  exact h2.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow p hineq))

lemma rf_core_c (p a u c j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c) (ha : p ^ a ∣ c)
    (hu : p ^ u ∣ c - 1) (hj : 3 ≤ j) : p ^ (a + u + 1) ∣ c.choose j * p ^ (j - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 + 1 := ⟨c - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 + 1 := ⟨j - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hu
  have hid1 := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
  have hid2 := Nat.add_one_mul_choose_eq n k
  have hprod : (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) * (k + 1)
      = (n + 1 + 1) * ((n + 1) * n.choose k) := by
    rw [← hid1, hid2]; ring
  have h1 : p ^ (a + u) ∣ (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) * (k + 1) := by
    rw [hprod, pow_add]
    exact mul_dvd_mul ha (Dvd.dvd.mul_right hu _)
  have hp1 : 1 < p := by have := hp.two_le; omega
  obtain ⟨e1, q1, hq1, hq1eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1 + 1) (by omega) p
    (by omega)
  obtain ⟨e2, q2, hq2, hq2eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1) (by omega) p
    (by omega)
  replace h1 : p ^ (a + u) ∣ (n + 1 + 1).choose (k + 1 + 1) * p ^ (e1 + e2) * (q1 * q2) := by
    have : (n + 1 + 1).choose (k + 1 + 1) * p ^ (e1 + e2) * (q1 * q2)
        = (n + 1 + 1).choose (k + 1 + 1) * (p ^ e1 * q1) * (p ^ e2 * q2) := by
      rw [pow_add]; ring
    rw [this, ← hq1eq, ← hq2eq]; exact h1
  have hcop : Nat.Coprime (p ^ (a + u)) (q1 * q2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hq1))
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hq2))
  have h2 : p ^ (a + u) ∣ (n + 1 + 1).choose (k + 1 + 1) * p ^ (e1 + e2) :=
    hcop.dvd_of_dvd_mul_right h1
  have hq1pos : 1 ≤ q1 := by
    rcases Nat.eq_zero_or_pos q1 with h | h
    · subst h; simp at hq1eq
    · exact h
  have hq2pos : 1 ≤ q2 := by
    rcases Nat.eq_zero_or_pos q2 with h | h
    · subst h; simp at hq2eq
    · exact h
  have hone : e1 = 0 ∨ e2 = 0 := by
    by_contra hne
    push Not at hne
    have d1 : p ∣ k + 1 + 1 := hq1eq ▸ Dvd.dvd.mul_right (dvd_pow_self p hne.1) _
    have d2 : p ∣ k + 1 := hq2eq ▸ Dvd.dvd.mul_right (dvd_pow_self p hne.2) _
    have : p ∣ 1 := (Nat.dvd_add_right d2).1 d1
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hineq : e1 + e2 + 1 ≤ k + 1 + 1 - 2 := by
    rcases hone with h | h
    · subst h
      rcases Nat.eq_zero_or_pos e2 with he | he
      · omega
      · have h5 : 5 ^ e2 ≤ p ^ e2 := Nat.pow_le_pow_left hp5 e2
        have h6 : p ^ e2 ≤ p ^ e2 * q2 := Nat.le_mul_of_pos_right _ hq2pos
        have := rf_pow5 e2
        omega
    · subst h
      rcases Nat.eq_zero_or_pos e1 with he | he
      · omega
      · have h5 : 5 ^ e1 ≤ p ^ e1 := Nat.pow_le_pow_left hp5 e1
        have h6 : p ^ e1 ≤ p ^ e1 * q1 := Nat.le_mul_of_pos_right _ hq1pos
        have := rf_pow5 e1
        omega
  have h3 : p ^ (a + u + 1) ∣ (n + 1 + 1).choose (k + 1 + 1) * p ^ (e1 + e2 + 1) := by
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact Nat.mul_dvd_mul_right h2 _
  exact h3.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow p hineq))

lemma rf_term (p M c j Y : ℕ) (hj : 2 ≤ j) (h : p ^ M ∣ c.choose j * p ^ (j - 2))
    (hY : p ∣ Y) : p ^ M * Y ^ 2 ∣ c.choose j * Y ^ j := by
  obtain ⟨Y', rfl⟩ := hY
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w * Y' ^ m, ?_⟩
  calc c.choose (m + 2) * (p * Y') ^ (m + 2)
      = (c.choose (m + 2) * p ^ m) * p ^ 2 * Y' ^ 2 * Y' ^ m := by ring
    _ = p ^ M * (p * Y') ^ 2 * (w * Y' ^ m) := by rw [hw]; ring

lemma rf_bin3 (p M c Y : ℕ) (hc : 2 ≤ c) (hY : p ∣ Y)
    (hcore : ∀ j, 3 ≤ j → p ^ M ∣ c.choose j * p ^ (j - 2)) (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2 + p ^ M * Y ^ 2 * z := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 + 1 := ⟨c - 2, by omega⟩
  rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hd : ((p ^ M * Y ^ 2 : ℕ) : ℤ) ∣ ∑ i ∈ range n, (↑Y * t) ^ (i + 1 + 1 + 1)
      * s ^ (n + 1 + 1 - (i + 1 + 1 + 1)) * ((n + 1 + 1).choose (i + 1 + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    have hk := rf_term p M (n + 1 + 1) (i + 1 + 1 + 1) Y (by omega)
      (hcore _ (by omega)) hY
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

lemma bin3c (p a u c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c) (ha : p ^ a ∣ c)
    (hu : p ^ u ∣ c - 1) (hY : p ∣ Y) (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2 + p ^ (a + u + 1) * Y ^ 2 * z :=
  rf_bin3 p (a + u + 1) c Y hc hY (fun j hj => rf_core_c p a u c j hp hp5 hc ha hu hj) s t

lemma bin3o (p a c Y : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 2 ≤ c) (ha : p ^ a ∣ c)
    (hY : p ∣ Y) (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2 + p ^ a * Y ^ 2 * z :=
  rf_bin3 p a c Y hc hY (fun j hj => rf_core_o p a c j hp hp2 (by omega) ha hj) s t

lemma rf_refl (N : ℕ) (f : ℤ → ℤ) :
    ∑ k ∈ range (N + 1), f ((N : ℤ) - k) = ∑ k ∈ range (N + 1), f (k : ℤ) := by
  rw [← Finset.sum_range_reflect (fun k => f (k : ℤ))]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma rf_symdiv (N d : ℕ) (hd : Odd d) :
    ∃ z : ℤ, 2 * ∑ k ∈ range N, (k : ℤ) ^ d = N * z := by
  have h1 : (N : ℤ) ∣ ∑ k ∈ range (N + 1), (((k : ℤ)) ^ d + ((N : ℤ) - k) ^ d) := by
    apply dvd_sum
    intro k _
    have := Odd.add_dvd_pow_add_pow (k : ℤ) ((N : ℤ) - k) hd
    simpa using this
  rw [sum_add_distrib, rf_refl N (fun x => x ^ d), sum_range_succ] at h1
  have h2 : (N : ℤ) ∣ (N : ℤ) ^ d := dvd_pow_self _ (by rcases hd with ⟨m, rfl⟩; omega)
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  exact ⟨z - 2 * w, by linear_combination hz - 2 * hw⟩

lemma rf_sym (p M N c : ℕ) (hc : Odd c) (hc5 : 5 ≤ c) (hN : p ∣ N)
    (hC : p ^ M ∣ c.choose 2 * p)
    (hbin : ∀ s t : ℤ, ∃ z : ℤ, (s + N * t) ^ c = s ^ c + c * s ^ (c - 1) * (N * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (N * t) ^ 2 + p ^ M * N ^ 2 * z) :
    ∃ y : ℤ, 4 * ∑ k ∈ range N, (k : ℤ) ^ c
      = 2 * c * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) + p ^ M * N ^ 2 * y := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 5 := ⟨c - 5, by omega⟩
  have hm : Even m := by
    rcases hc with ⟨t, ht⟩
    exact ⟨t - 2, by omega⟩
  have o5 : Odd (m + 5) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 2, by omega⟩
  have o4 : Even (m + 4) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 2, by omega⟩
  have o3 : Odd (m + 3) := by rcases hm with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  have e1 : m + 5 - 1 = m + 4 := by omega
  have e2 : m + 5 - 2 = m + 3 := by omega
  rw [e1]
  have key : ∀ k : ℤ, ((p : ℤ) ^ M * (N : ℤ) ^ 2) ∣ ((N : ℤ) - k) ^ (m + 5) + k ^ (m + 5)
      - ((m : ℤ) + 5) * N * k ^ (m + 4)
      + (((m + 5).choose 2 : ℕ) : ℤ) * N ^ 2 * k ^ (m + 3) := by
    intro k
    obtain ⟨z, hz⟩ := hbin (-k) 1
    rw [e1, e2, Odd.neg_pow o5, Even.neg_pow o4, Odd.neg_pow o3] at hz
    push_cast at hz
    exact ⟨z, by linear_combination hz⟩
  have hD := dvd_sum (s := range (N + 1)) (fun k _ => key (k : ℤ))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hD
  rw [rf_refl N (fun x => x ^ (m + 5)), sum_range_succ, sum_range_succ,
    sum_range_succ] at hD
  obtain ⟨W, hW⟩ := hD
  obtain ⟨z', hz'⟩ := rf_symdiv N (m + 3) o3
  obtain ⟨z0, hz0⟩ := hbin 0 1
  rw [e1, e2, zero_pow (by omega : m + 5 ≠ 0), zero_pow (by omega : m + 4 ≠ 0),
    zero_pow (by omega : m + 3 ≠ 0)] at hz0
  obtain ⟨r, hr⟩ := hC
  have hr' : (((m + 5).choose 2 : ℕ) : ℤ) * p = (p : ℤ) ^ M * r := by exact_mod_cast hr
  obtain ⟨N1, hN1⟩ := hN
  have hN1' : (N : ℤ) = p * N1 := by exact_mod_cast hN1
  refine ⟨2 * W - r * N1 * z' - 2 * (2 - ((m : ℤ) + 5) + (((m + 5).choose 2 : ℕ) : ℤ)) * z0, ?_⟩
  push_cast
  linear_combination 2 * hW - (((m + 5).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * hz'
    - 2 * (2 - ((m : ℤ) + 5) + (((m + 5).choose 2 : ℕ) : ℤ)) * hz0
    - (((m + 5).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * z' * hN1' - (N1 : ℤ) * (N : ℤ) ^ 2 * z' * hr'

lemma rf_two (c : ℕ) (hc : 1 ≤ c) : 2 * c.choose 2 = c * (c - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  have := Nat.add_one_mul_choose_eq n 1
  simp only [Nat.choose_one_right] at this
  simp only [Nat.add_sub_cancel]
  linarith

lemma sym_deep (p a u N c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Odd c) (hc5 : 5 ≤ c)
    (ha : p ^ a ∣ c) (hu : p ^ u ∣ c - 1) (hN : p ∣ N) :
    ∃ y : ℤ, 4 * ∑ k ∈ range N, (k : ℤ) ^ c
      = 2 * c * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) + p ^ (a + u + 1) * N ^ 2 * y := by
  have hcop : Nat.Coprime (p ^ (a + u)) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
  have h1 : p ^ (a + u) ∣ 2 * c.choose 2 := by
    rw [rf_two c (by omega), pow_add]; exact mul_dvd_mul ha hu
  have h2 : p ^ (a + u) ∣ c.choose 2 := hcop.dvd_of_dvd_mul_left h1
  have hC : p ^ (a + u + 1) ∣ c.choose 2 * p := by
    rw [pow_succ]; exact Nat.mul_dvd_mul_right h2 _
  exact rf_sym p (a + u + 1) N c hc hc5 hN hC
    (fun s t => bin3c p a u c N hp hp5 (by omega) ha hu hN s t)

lemma sym_odd (p a N c : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Odd c) (hc5 : 5 ≤ c)
    (ha : p ^ a ∣ c) (hN : p ∣ N) :
    ∃ y : ℤ, 4 * ∑ k ∈ range N, (k : ℤ) ^ c
      = 2 * c * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) + p ^ a * N ^ 2 * y := by
  have hcop : Nat.Coprime (p ^ a) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h1 : p ^ a ∣ 2 * c.choose 2 := by
    rw [rf_two c (by omega)]; exact Dvd.dvd.mul_right ha _
  have h2 : p ^ a ∣ c.choose 2 := hcop.dvd_of_dvd_mul_left h1
  have hC : p ^ a ∣ c.choose 2 * p := Dvd.dvd.mul_right h2 _
  exact rf_sym p a N c hc hc5 hN hC
    (fun s t => bin3o p a c N hp hp2 (by omega) ha hN s t)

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
lemma s2_bin (x y : ℤ) (e : ℕ) :
    ∃ z : ℤ, (x + y) ^ (e + 1) = y ^ (e + 1) + (e + 1) * x * y ^ e + x ^ 2 * z := by
  induction e with
  | zero => exact ⟨0, by ring⟩
  | succ e ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(e + 1) * y ^ e + (x + y) * z, ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

lemma s2_sum (N : ℤ) (e M : ℕ) (he : Even e) :
    ∃ Z : ℤ, ∑ j ∈ range M, (N - (j : ℤ)) ^ (e + 1)
      = -∑ j ∈ range M, (j : ℤ) ^ (e + 1) + (e + 1) * N * ∑ j ∈ range M, (j : ℤ) ^ e
        + N ^ 2 * Z := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨Z, hZ⟩ := ih
    obtain ⟨z, hz⟩ := s2_bin N (-(M : ℤ)) e
    have h1 : (-(M : ℤ)) ^ e = (M : ℤ) ^ e := he.neg_pow _
    have h2 : (-(M : ℤ)) ^ (e + 1) = -(M : ℤ) ^ (e + 1) := (he.add_one).neg_pow _
    rw [h1, h2, ← sub_eq_add_neg] at hz
    refine ⟨Z + z, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hZ + hz

/-- Odd exponent e + 1 ≥ 3: 2 Q_(e+1)(N) ≡ (e+1) N Q_e(N) (mod N^2). -/
lemma s2_sym (N e : ℕ) (he : Even e) (he2 : 2 ≤ e) :
    ∃ y : ℤ, 2 * ∑ k ∈ range N, (k : ℤ) ^ (e + 1)
      = (e + 1) * N * ∑ k ∈ range N, (k : ℤ) ^ e + N ^ 2 * y := by
  obtain ⟨Z, hZ⟩ := s2_sum (N : ℤ) e (N + 1) he
  have h2 : ∑ j ∈ range (N + 1), ((N : ℤ) - (j : ℤ)) ^ (e + 1)
      = ∑ j ∈ range (N + 1), (j : ℤ) ^ (e + 1) := by
    have := Finset.sum_range_reflect (fun j => (j : ℤ) ^ (e + 1)) (N + 1)
    rw [← this]
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : ((N + 1 - 1 - j : ℕ) : ℤ) = (N : ℤ) - j := by
      rw [Nat.add_sub_cancel, Nat.cast_sub hjN]
    rw [this]
  rw [h2] at hZ
  simp only [Finset.sum_range_succ] at hZ
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  refine ⟨Z + (e' + 1) * (N : ℤ) ^ (e' + 1), ?_⟩
  push_cast at hZ ⊢
  linear_combination hZ

lemma cast_reg (p d : ℕ) (h : ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ d) :
    ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ d := by
  intro h'
  apply h
  have : ((p ^ 2 : ℕ) : ℤ) ∣ ((∑ k ∈ range p, k ^ d : ℕ) : ℤ) := by
    push_cast
    exact h'
  exact Int.natCast_dvd_natCast.mp this

lemma cast_reg3 (p d : ℕ) (h : ¬ p ^ 3 ∣ ∑ k ∈ range p, k ^ d) :
    ¬ (p : ℤ) ^ 3 ∣ ∑ k ∈ range p, (k : ℤ) ^ d := by
  intro h'
  apply h
  have : ((p ^ 3 : ℕ) : ℤ) ∣ ((∑ k ∈ range p, k ^ d : ℕ) : ℤ) := by
    push_cast
    exact h'
  exact Int.natCast_dvd_natCast.mp this

lemma cast_irr (p d : ℕ) (h : p ^ 2 ∣ ∑ k ∈ range p, k ^ d) :
    (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ d := by
  have := Int.natCast_dvd_natCast.mpr h
  push_cast at this
  exact this

lemma five_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  by_contra hlt
  have hp1 := hp.two_le
  have hp4 : p = 4 := by omega
  rw [hp4] at hp
  norm_num at hp

lemma s2_univ (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ k ∈ range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  symm
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun x _ y _ h => ZMod.val_injective p h)
    (fun k hk => ⟨(k : ZMod p), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hk)⟩)
    (fun x _ => by rw [ZMod.natCast_zmod_val])

lemma s2_zsum (p e : ℕ) [Fact p.Prime] (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    ∑ k ∈ range p, ((k : ZMod p)) ^ e = 0 := by
  have hp : p.Prime := Fact.out
  have hterm : ∀ k ∈ range p, ((k : ZMod p)) ^ e = ((k : ZMod p)) ^ (e % (p - 1)) := by
    intro k _
    by_cases hk : (k : ZMod p) = 0
    · rw [hk, zero_pow he0.ne', zero_pow (fun h => he (Nat.dvd_of_mod_eq_zero h))]
    · conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hk, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, s2_univ p (fun x => x ^ (e % (p - 1)))]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]
  exact Nat.mod_lt _ (by have := hp.two_le; omega)

lemma s2_nzZ (p M e : ℕ) [Fact p.Prime] (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    ∑ k ∈ range (p * M), ((k : ZMod p)) ^ e = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : ∀ x ∈ range p, (((p * M + x : ℕ) : ZMod p)) ^ e = ((x : ZMod p)) ^ e := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl hs, s2_zsum p e he0 he, add_zero]

lemma s2_nz (p M e : ℕ) (hp : p.Prime) (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    ∃ q : ℤ, ∑ k ∈ range (p * M), (k : ℤ) ^ e = p * q := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (((∑ k ∈ range (p * M), (k : ℤ) ^ e : ℤ)) : ZMod p) = 0 := by
    push_cast
    exact s2_nzZ p M e he0 he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

lemma s2_bin4 (p c Y : ℕ) (hc : 3 ≤ c) (hY : p ∣ Y) (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2
      + (c.choose 3 : ℕ) * s ^ (c - 3) * (Y * t) ^ 3 + p ^ 3 * Y * z := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 + 1 + 1 := ⟨c - 3, by omega⟩
  obtain ⟨Y', rfl⟩ := hY
  rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hd : ((p ^ 3 * (p * Y') : ℕ) : ℤ) ∣ ∑ i ∈ range n, (↑(p * Y') * t) ^ (i + 1 + 1 + 1 + 1)
      * s ^ (n + 1 + 1 + 1 - (i + 1 + 1 + 1 + 1))
      * ((n + 1 + 1 + 1).choose (i + 1 + 1 + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    refine ⟨(Y' : ℤ) ^ 3 * (↑(p * Y') * t) ^ i * t ^ 4 * s ^ (n + 1 + 1 + 1 - (i + 1 + 1 + 1 + 1))
      * ((n + 1 + 1 + 1).choose (i + 1 + 1 + 1 + 1) : ℤ), ?_⟩
    push_cast
    ring
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one]
  push_cast
  ring

lemma s2_shift4 (p c Y : ℕ) (hc : 3 ≤ c) (hY : p ∣ Y) (t : ℤ) (M : ℕ) :
    ∃ V : ℤ, ∑ s ∈ range M, ((s : ℤ) + Y * t) ^ c
      = ∑ s ∈ range M, (s : ℤ) ^ c + c * (Y * t) * ∑ s ∈ range M, (s : ℤ) ^ (c - 1)
        + ((c.choose 2 : ℕ) : ℤ) * (Y * t) ^ 2 * ∑ s ∈ range M, (s : ℤ) ^ (c - 2)
        + ((c.choose 3 : ℕ) : ℤ) * (Y * t) ^ 3 * ∑ s ∈ range M, (s : ℤ) ^ (c - 3)
        + p ^ 3 * Y * V := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨z, hz⟩ := s2_bin4 p c Y hc hY (M : ℤ) t
    refine ⟨V + z, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hV + hz

lemma s2_block4 (p c Y : ℕ) (hc : 3 ≤ c) (hY : p ∣ Y) (j : ℕ) :
    ∃ W : ℤ, ∑ k ∈ range (Y * j), (k : ℤ) ^ c
      = j * ∑ k ∈ range Y, (k : ℤ) ^ c
        + c * Y * (∑ t ∈ range j, (t : ℤ)) * ∑ k ∈ range Y, (k : ℤ) ^ (c - 1)
        + ((c.choose 2 : ℕ) : ℤ) * Y ^ 2 * (∑ t ∈ range j, (t : ℤ) ^ 2)
          * ∑ k ∈ range Y, (k : ℤ) ^ (c - 2)
        + ((c.choose 3 : ℕ) : ℤ) * Y ^ 3 * (∑ t ∈ range j, (t : ℤ) ^ 3)
          * ∑ k ∈ range Y, (k : ℤ) ^ (c - 3)
        + p ^ 3 * Y * W := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hV⟩ := s2_shift4 p c Y hc hY (j : ℤ) Y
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

lemma s2_gauss3 (n : ℕ) : 4 * ∑ t ∈ range n, (t : ℤ) ^ 3 = n ^ 2 * (n - 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

/-- Second-order base: p ≥ 5, c even ≥ 4, (p-1) ∤ (c-2): Q_c(p m) ≡ m Q_c(p) (mod p^3). -/
lemma base3 (p m c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hc4 : 4 ≤ c)
    (hd : ¬ (p - 1) ∣ (c - 2)) :
    ∃ x : ℤ, ∑ k ∈ range (p * m), (k : ℤ) ^ c
      = m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ 3 * x := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  obtain ⟨h, hh⟩ := hc
  have hk : Even k := by
    rcases Nat.even_or_odd k with h1 | ⟨j, hj⟩
    · exact h1
    · omega
  obtain ⟨W, hW⟩ := dp_block3 p 0 (k + 2) p hp hp5 (by omega) (one_dvd _) dvd_rfl m
  obtain ⟨q, hq⟩ := s2_nz p 1 k hp (by omega) (by simpa using hd)
  rw [mul_one] at hq
  obtain ⟨y, hy⟩ := s2_sym p k hk (by omega)
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2] at hW
  have hh' : ((k + 2 : ℕ) : ℤ) = h + h := by exact_mod_cast hh
  set Q1 := ∑ k_1 ∈ range p, (k_1 : ℤ) ^ (k + 1)
  set Q0 := ∑ k_1 ∈ range p, (k_1 : ℤ) ^ k
  set S1 := ∑ t ∈ range m, (t : ℤ)
  set S2 := ∑ t ∈ range m, (t : ℤ) ^ 2
  set C2 : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  refine ⟨h * S1 * ((k + 1) * q + y) + C2 * S2 * q + W, ?_⟩
  linear_combination hW + (C2 * (p : ℤ) ^ 2 * S2) * hq + ((h : ℤ) * p * S1) * hy
    + ((h : ℤ) * p ^ 2 * S1 * (k + 1)) * hq + ((p : ℤ) * S1 * Q1) * hh'

/-- Second-order lift: p ≥ 5, p | N, c even ≥ 4, (p-1) ∤ (c-2): Q_c(pN) ≡ p Q_c(N) (mod p^3 N). -/
lemma lift3 (p N c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hN : p ∣ N) (hc : Even c) (hc4 : 4 ≤ c)
    (hd : ¬ (p - 1) ∣ (c - 2)) :
    ∃ x : ℤ, ∑ k ∈ range (p * N), (k : ℤ) ^ c
      = p * ∑ k ∈ range N, (k : ℤ) ^ c + p ^ 3 * N * x := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  obtain ⟨h, hh⟩ := hc
  have hk : Even k := by
    rcases Nat.even_or_odd k with h1 | ⟨j, hj⟩
    · exact h1
    · omega
  obtain ⟨W, hW⟩ := s2_block4 p (k + 2) N (by omega) hN p
  rw [mul_comm N p] at hW
  obtain ⟨n', hn'⟩ := hN
  obtain ⟨q, hq⟩ := s2_nz p n' k hp (by omega) (by simpa using hd)
  rw [← hn'] at hq
  obtain ⟨y, hy⟩ := s2_sym N k hk (by omega)
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2] at hW
  have hh' : ((k + 2 : ℕ) : ℤ) = h + h := by exact_mod_cast hh
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have hpr : (p : ℤ) = 2 * r + 1 := by exact_mod_cast hr
  have hT1 : ∑ t ∈ range p, (t : ℤ) = p * r := by
    have := dp_gauss1 p
    rw [hpr] at this ⊢
    linarith
  have hT3 : ∑ t ∈ range p, (t : ℤ) ^ 3 = p ^ 2 * r ^ 2 := by
    have h3 := s2_gauss3 p
    have h4 : (4 : ℤ) * ∑ t ∈ range p, (t : ℤ) ^ 3 = 4 * (p ^ 2 * r ^ 2) := by
      rw [h3]
      have h5 : (p : ℤ) - 1 = 2 * r := by rw [hpr]; ring
      rw [h5]; ring
    exact mul_left_cancel₀ (by norm_num) h4
  have hcop : Nat.Coprime p 6 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd6
    have := Nat.le_of_dvd (by norm_num) hd6
    interval_cases p
    · norm_num at hd6
    · norm_num at hp
  have hcopZ : IsCoprime (p : ℤ) 6 := by
    have := Nat.isCoprime_iff_coprime.mpr hcop
    exact_mod_cast this
  have hdvd6 : (p : ℤ) ∣ 6 * ∑ t ∈ range p, (t : ℤ) ^ 2 :=
    ⟨((p : ℤ) - 1) * (2 * p - 1), by rw [dp_gauss2]; ring⟩
  obtain ⟨a, ha⟩ := hcopZ.dvd_of_dvd_mul_left hdvd6
  have hn : (N : ℤ) = p * n' := by exact_mod_cast hn'
  rw [hT1, ha, hT3] at hW
  set Q1 := ∑ k_1 ∈ range N, (k_1 : ℤ) ^ (k + 1)
  set Q0 := ∑ k_1 ∈ range N, (k_1 : ℤ) ^ k
  set Q3 := ∑ k_1 ∈ range N, (k_1 : ℤ) ^ (k + 2 - 3)
  set C2 : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  set C3 : ℤ := (((k + 2).choose 3 : ℕ) : ℤ)
  refine ⟨h * r * n' * ((k + 1) * q + n' * y) + C2 * n' * a * q
    + C3 * p * n' ^ 2 * r ^ 2 * Q3 + W, ?_⟩
  linear_combination hW + ((N : ℤ) * p * r * Q1) * hh' + ((h : ℤ) * N * p * r) * hy
    + ((h : ℤ) * N * p * r * (k + 1) * N + C2 * N ^ 2 * p * a) * hq
    + ((N : ℤ) * p ^ 2 * ((h : ℤ) * r * (k + 1) * q + C2 * a * q)
        + (N : ℤ) * p * h * r * y * (N + p * n')
        + (N : ℤ) * p ^ 2 * r ^ 2 * C3 * Q3 * (N + p * n')) * hn

/-- Second-order level: Q_c(p^(v+1) m) ≡ p^v m Q_c(p) (mod p^(v+3)). -/
lemma level3 (p m c v : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c) (hc4 : 4 ≤ c)
    (hd : ¬ (p - 1) ∣ (c - 2)) :
    ∃ x : ℤ, ∑ k ∈ range (p ^ (v + 1) * m), (k : ℤ) ^ c
      = p ^ v * m * ∑ k ∈ range p, (k : ℤ) ^ c + p ^ (v + 3) * x := by
  induction v with
  | zero =>
    obtain ⟨x, hx⟩ := base3 p m c hp hp5 hc hc4 hd
    refine ⟨x, ?_⟩
    simp only [zero_add, pow_one, pow_zero, one_mul]
    exact hx
  | succ v ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := lift3 p (p ^ (v + 1) * m) c hp hp5
      (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) hc hc4 hd
    refine ⟨x + m * y, ?_⟩
    rw [show p ^ (v + 1 + 1) * m = p * (p ^ (v + 1) * m) by ring, hy, hx]
    push_cast
    ring

/-- Even class, second order: p ≥ 5, (p-1) ∤ (c-2), p^3 ∤ Q_c(p) (p^2 ∤ numerator of B_c). -/
lemma s2_q2 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ 2 := by
  rintro ⟨w, hw⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h6 := dp_gauss2 p
  rw [hw] at h6
  have h1 : (p : ℤ) * (p * (6 * w - 2 * p + 3)) = p * 1 := by linear_combination h6
  have h2 := mul_left_cancel₀ hp0 h1
  have h3 : (p : ℤ) ∣ 1 := ⟨_, h2.symm⟩
  have h4 := Int.eq_one_of_dvd_one (by positivity) h3
  have : p = 1 := by exact_mod_cast h4
  omega

/-- If p ≥ 5 is irregular for c, then (p-1) ∤ (c-2). -/
lemma s2_nd2 (p c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 2 ≤ c)
    (hirr : (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c % (p - 1))) : ¬ (p - 1) ∣ (c - 2) := by
  rintro ⟨j, hj⟩
  have hc' : c = (p - 1) * j + 2 := by omega
  have hr : c % (p - 1) = 2 := by
    rw [hc', Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hr] at hirr
  exact s2_q2 p hp hp5 hirr

lemma s2_core (p a c j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (ha : p ^ a ∣ c)
    (hj : 4 ≤ j) : p ^ (a + 2) ∣ c.choose j * p ^ (j - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hid := Nat.add_one_mul_choose_eq n k
  have h1 : p ^ a ∣ (n + 1).choose (k + 1) * (k + 1) := hid ▸ Dvd.dvd.mul_right ha _
  obtain ⟨e, j', hj', hjeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1) (by omega) p
    (by have := hp.two_le; omega)
  replace h1 : p ^ a ∣ (n + 1).choose (k + 1) * p ^ e * j' := by
    rw [mul_assoc, ← hjeq]; exact h1
  have hcop : Nat.Coprime (p ^ a) j' :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hj')
  have h2 : p ^ a ∣ (n + 1).choose (k + 1) * p ^ e := hcop.dvd_of_dvd_mul_right h1
  have hj'pos : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with h | h
    · subst h; simp at hjeq
    · exact h
  have hineq : e + 2 ≤ k + 1 - 2 := by
    rcases Nat.eq_zero_or_pos e with he | he
    · omega
    · have h5 : 5 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp5 e
      have h6 : p ^ e ≤ p ^ e * j' := Nat.le_mul_of_pos_right _ hj'pos
      have := bn_pow5 e
      omega
  have h3 : p ^ (a + 2) ∣ (n + 1).choose (k + 1) * p ^ (e + 2) := by
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_dvd_mul_right h2 _
  exact h3.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow p hineq))

lemma s2_term4 (p a c j Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 1 ≤ c) (ha : p ^ a ∣ c)
    (hY : p ∣ Y) (hj : 4 ≤ j) : p ^ (a + 2) * Y ^ 2 ∣ c.choose j * Y ^ j := by
  obtain ⟨Y', rfl⟩ := hY
  obtain ⟨w, hw⟩ := s2_core p a c j hp hp5 hc ha hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hw
  refine ⟨w * Y' ^ m, ?_⟩
  calc c.choose (m + 2) * (p * Y') ^ (m + 2)
      = (c.choose (m + 2) * p ^ m) * (p * Y') ^ 2 * Y' ^ m := by ring
    _ = p ^ (a + 2) * (p * Y') ^ 2 * (w * Y' ^ m) := by rw [hw]; ring

lemma s2_bin4c (p a c Y : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hc : 3 ≤ c) (ha : p ^ a ∣ c)
    (hY : p ∣ Y) (s t : ℤ) :
    ∃ z : ℤ, (s + Y * t) ^ c = s ^ c + c * s ^ (c - 1) * (Y * t)
      + (c.choose 2 : ℕ) * s ^ (c - 2) * (Y * t) ^ 2
      + (c.choose 3 : ℕ) * s ^ (c - 3) * (Y * t) ^ 3 + p ^ (a + 2) * Y ^ 2 * z := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 + 1 + 1 := ⟨c - 3, by omega⟩
  rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hd : ((p ^ (a + 2) * Y ^ 2 : ℕ) : ℤ) ∣ ∑ i ∈ range n, (↑Y * t) ^ (i + 1 + 1 + 1 + 1)
      * s ^ (n + 1 + 1 + 1 - (i + 1 + 1 + 1 + 1))
      * ((n + 1 + 1 + 1).choose (i + 1 + 1 + 1 + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    have hk := s2_term4 p a (n + 1 + 1 + 1) (i + 1 + 1 + 1 + 1) Y hp hp5 (by omega) ha hY
      (by omega)
    have := (Int.natCast_dvd_natCast.mpr hk).mul_right
      (t ^ (i + 1 + 1 + 1 + 1) * s ^ (n + 1 + 1 + 1 - (i + 1 + 1 + 1 + 1)))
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

lemma s2_sum4 (p a k N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : Even k) (ha : p ^ a ∣ k + 3)
    (hN : p ∣ N) (M : ℕ) :
    ∃ Z : ℤ, ∑ j ∈ range M, ((N : ℤ) - (j : ℤ)) ^ (k + 3)
      = -∑ j ∈ range M, (j : ℤ) ^ (k + 3) + ((k + 3 : ℕ) : ℤ) * N * ∑ j ∈ range M, (j : ℤ) ^ (k + 2)
        - (((k + 3).choose 2 : ℕ) : ℤ) * N ^ 2 * ∑ j ∈ range M, (j : ℤ) ^ (k + 1)
        + (((k + 3).choose 3 : ℕ) : ℤ) * N ^ 3 * ∑ j ∈ range M, (j : ℤ) ^ k
        + p ^ (a + 2) * N ^ 2 * Z := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨Z, hZ⟩ := ih
    obtain ⟨z, hz⟩ := s2_bin4c p a (k + 3) N hp hp5 (by omega) ha hN (-(M : ℤ)) 1
    have e1 : k + 3 - 1 = k + 2 := rfl
    have e2 : k + 3 - 2 = k + 1 := rfl
    have e3 : k + 3 - 3 = k := rfl
    rw [e1, e2, e3] at hz
    have h0 : (-(M : ℤ)) ^ k = (M : ℤ) ^ k := hk.neg_pow _
    have h1 : (-(M : ℤ)) ^ (k + 1) = -(M : ℤ) ^ (k + 1) := (hk.add_one).neg_pow _
    have h2 : (-(M : ℤ)) ^ (k + 2) = (M : ℤ) ^ (k + 2) := (hk.add (by decide)).neg_pow _
    have h3 : (-(M : ℤ)) ^ (k + 3) = -(M : ℤ) ^ (k + 3) :=
      ((hk.add (by decide : Even 2)).add_one).neg_pow _
    rw [h0, h1, h2, h3] at hz
    have hz' : ((N : ℤ) - (M : ℤ)) ^ (k + 3) = -(M : ℤ) ^ (k + 3)
        + ((k + 3 : ℕ) : ℤ) * (M : ℤ) ^ (k + 2) * (N * 1)
        + (((k + 3).choose 2 : ℕ) : ℤ) * -(M : ℤ) ^ (k + 1) * (N * 1) ^ 2
        + (((k + 3).choose 3 : ℕ) : ℤ) * (M : ℤ) ^ k * (N * 1) ^ 3 + p ^ (a + 2) * N ^ 2 * z := by
      have e : (N : ℤ) - (M : ℤ) = -(M : ℤ) + N * 1 := by ring
      rw [e]
      exact hz
    refine ⟨Z + z, ?_⟩
    simp only [Finset.sum_range_succ]
    linear_combination hZ + hz'

/-- Odd exponent k + 3 ≥ 5, p ≥ 5, p | N, p^a | k + 3, (p-1) ∤ k:
4 Q_(k+3)(N) ≡ 2 (k+3) N Q_(k+2)(N) (mod p^(a+2) N^2). -/
lemma s2_sym4 (p a k N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : Even k) (hk2 : 2 ≤ k)
    (ha : p ^ a ∣ k + 3) (hN : p ∣ N) (hd : ¬ (p - 1) ∣ k) :
    ∃ y : ℤ, 4 * ∑ j ∈ range N, (j : ℤ) ^ (k + 3)
      = 2 * ((k + 3 : ℕ) : ℤ) * N * ∑ j ∈ range N, (j : ℤ) ^ (k + 2) + p ^ (a + 2) * N ^ 2 * y := by
  obtain ⟨Z, hZ⟩ := s2_sum4 p a k N hp hp5 hk ha hN (N + 1)
  have hrefl : ∑ j ∈ range (N + 1), ((N : ℤ) - (j : ℤ)) ^ (k + 3)
      = ∑ j ∈ range (N + 1), (j : ℤ) ^ (k + 3) := by
    have := Finset.sum_range_reflect (fun j => (j : ℤ) ^ (k + 3)) (N + 1)
    rw [← this]
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : ((N + 1 - 1 - j : ℕ) : ℤ) = (N : ℤ) - j := by
      rw [Nat.add_sub_cancel, Nat.cast_sub hjN]
    rw [this]
  rw [hrefl] at hZ
  simp only [Finset.sum_range_succ] at hZ
  obtain ⟨z0, hz0⟩ := s2_bin4c p a (k + 3) N hp hp5 (by omega) ha hN 0 1
  have e1 : k + 3 - 1 = k + 2 := rfl
  have e2 : k + 3 - 2 = k + 1 := rfl
  have e3 : k + 3 - 3 = k := rfl
  rw [e1, e2, e3, zero_pow (by omega : k + 3 ≠ 0), zero_pow (by omega : k + 2 ≠ 0),
    zero_pow (by omega : k + 1 ≠ 0), zero_pow (by omega : k ≠ 0)] at hz0
  have hN0 : (N : ℤ) ^ (k + 3) = p ^ (a + 2) * N ^ 2 * z0 := by linear_combination hz0
  obtain ⟨y2, hy2⟩ := s2_sym N k hk hk2
  obtain ⟨n', hn'⟩ := hN
  obtain ⟨q, hq⟩ := s2_nz p n' k hp (by omega) hd
  rw [← hn'] at hq
  have hn : (N : ℤ) = p * n' := by exact_mod_cast hn'
  obtain ⟨g, hg⟩ := ha
  obtain ⟨h', hh'⟩ := hk
  have hC2 : (k + 3).choose 2 = p ^ a * (g * (h' + 1)) := by
    have h1 : (k + 3) * (k + 3 - 1) = (k + 3) * (h' + 1) * 2 := by
      have : k + 3 - 1 = (h' + 1) * 2 := by omega
      rw [this]; ring
    rw [Nat.choose_two_right, h1, Nat.mul_div_cancel _ (by norm_num), hg]
    ring
  have hcop3 : Nat.Coprime (p ^ a) 3 :=
    Nat.Coprime.pow_left a ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have h3 : (k + 3).choose 3 * 3 = (k + 3).choose 2 * (k + 3 - 2) :=
    Nat.choose_succ_right_eq (k + 3) 2
  obtain ⟨g3, hg3⟩ : p ^ a ∣ (k + 3).choose 3 :=
    hcop3.dvd_of_dvd_mul_right (h3 ▸ Dvd.dvd.mul_right ⟨_, hC2⟩ _)
  have hC2' : (((k + 3).choose 2 : ℕ) : ℤ) = (p : ℤ) ^ a * (g * (h' + 1)) := by
    rw [hC2]; push_cast; ring
  have hC3' : (((k + 3).choose 3 : ℕ) : ℤ) = (p : ℤ) ^ a * g3 := by
    rw [hg3]; push_cast; ring
  rw [pow_add] at hZ hN0 ⊢
  set Q3 := ∑ j ∈ range N, (j : ℤ) ^ (k + 3)
  set Q2 := ∑ j ∈ range N, (j : ℤ) ^ (k + 2)
  set Q1 := ∑ j ∈ range N, (j : ℤ) ^ (k + 1)
  set Q0 := ∑ j ∈ range N, (j : ℤ) ^ k
  set C2 : ℤ := (((k + 3).choose 2 : ℕ) : ℤ)
  set C3 : ℤ := (((k + 3).choose 3 : ℕ) : ℤ)
  set P : ℤ := (p : ℤ) ^ a
  set G2 : ℤ := (g : ℤ) * ((h' : ℤ) + 1)
  refine ⟨-G2 * (n' * (k + 1) * q + n' ^ 2 * y2) + 2 * g3 * n' * q + 2 * Z
    + 2 * (k + 1 - C2 + C3) * z0, ?_⟩
  push_cast at hZ hy2 ⊢
  linear_combination 2 * hZ + 2 * ((k : ℤ) + 1 - C2 + C3) * hN0 + (-C2 * (N : ℤ) ^ 2) * hy2
    + (-C2 * (N : ℤ) ^ 3 * (k + 1) + 2 * C3 * N ^ 3) * hq
    + (-(N : ℤ) ^ 3 * (k + 1) * p * q - (N : ℤ) ^ 4 * y2) * hC2'
    + (2 * (N : ℤ) ^ 3 * p * q) * hC3'
    + (P * (N : ℤ) ^ 2 * (-G2 * (k + 1) * p * q - G2 * y2 * (N + p * n') + 2 * g3 * p * q)) * hn

lemma s2_pow5b (a : ℕ) (ha : 2 ≤ a) : 2 * a + 6 ≤ 5 ^ a := by
  have := bn_pow5 a
  rcases Nat.lt_or_ge a 3 with h | h
  · have : a = 2 := by omega
    subst this; norm_num
  · omega

/-- Odd class, second order: p ≥ 5 irregular for c - 1 but p^3 ∤ Q_(c-1)(p). -/

lemma ga_lvl0 (p m e V : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) :
    (p : ℤ) ^ V ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ e := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hN : p ∣ p ^ (V + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
    obtain ⟨x, hx⟩ := lift p (p ^ (V + 1) * m) e hp hp2 hN he
    rw [show p ^ (V + 1 + 1) * m = p * (p ^ (V + 1) * m) by ring, hx]
    apply dvd_add
    · rw [pow_succ']; exact mul_dvd_mul_left _ ih
    · apply Dvd.dvd.mul_right
      push_cast
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right dvd_rfl _) _

lemma ga_low (p m a V : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hao : Odd a) (ha3 : 3 ≤ a) :
    (p : ℤ) ^ (2 * V + 1) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ a := by
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
  have he : Even e := by
    rcases hao with ⟨t, ht⟩; exact ⟨t, by omega⟩
  obtain ⟨y, hy⟩ := s2_sym (p ^ (V + 1) * m) e he (by omega)
  have h0 := ga_lvl0 p m e V hp hp2 (by omega)
  have hN : (p : ℤ) ^ (V + 1) ∣ ((p ^ (V + 1) * m : ℕ) : ℤ) := by
    push_cast; exact Dvd.dvd.mul_right dvd_rfl _
  have h2 : (p : ℤ) ^ (2 * V + 1) ∣ 2 * ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ (e + 1) := by
    rw [hy]
    apply dvd_add
    · rw [mul_assoc]
      apply Dvd.dvd.mul_left
      rw [show 2 * V + 1 = (V + 1) + V by ring, pow_add]
      exact mul_dvd_mul hN h0
    · apply Dvd.dvd.mul_right
      exact (pow_dvd_pow _ (by omega : 2 * V + 1 ≤ (V + 1) * 2)).trans
        (pow_mul (p : ℤ) (V + 1) 2 ▸ pow_dvd_pow_of_dvd hN 2)
  have h2p : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  exact (c2_cop p hp 2 h2p (2 * V + 1)).dvd_of_dvd_mul_left h2

lemma ga_lowS (p n a N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hao : Odd a) (ha3 : 3 ≤ a)
    (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m) :
    p ^ (2 * V + 1) ∣ ∑ k ∈ Icc 1 n, k ^ a := by
  have hL := ga_low p m a V hp hp2 hao ha3
  rw [← hNm] at hL
  have hZ : (p : ℤ) ^ (2 * V + 1) ∣ ∑ k ∈ Icc 1 n, (k : ℤ) ^ a := by
    rw [c2_icc a (by omega) n]
    rcases hN with h | h
    · subst h
      rw [Finset.sum_range_succ]
      apply dvd_add hL
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by rw [hNm]; push_cast; exact Dvd.dvd.mul_right dvd_rfl _
      exact (pow_dvd_pow (p : ℤ) (by nlinarith : 2 * V + 1 ≤ (V + 1) * a)).trans
        (pow_mul (p : ℤ) (V + 1) a ▸ pow_dvd_pow_of_dvd h1 a)
    · rw [← h]; exact hL
  have : ((p ^ (2 * V + 1) : ℕ) : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) := by
    push_cast; exact hZ
  exact Int.natCast_dvd_natCast.mp this

lemma ga_dvd (p n c N V m E : ℕ) (hc : 0 < c)
    (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (hS : p ^ E ∣ ∑ k ∈ Icc 1 n, k ^ c) (hE2 : E ≤ (V + 1) * c) :
    (p : ℤ) ^ E ∣ ∑ k ∈ range N, (k : ℤ) ^ c := by
  have hPN : p ^ (V + 1) ∣ N := hNm ▸ dvd_mul_right _ _
  have hSz : (p : ℤ) ^ E ∣ ∑ k ∈ range (n + 1), (k : ℤ) ^ c := by
    rw [← c2_icc c hc n]; have := Int.natCast_dvd_natCast.mpr hS; push_cast at this; exact this
  rcases hN with h | h
  · subst h; rw [Finset.sum_range_succ] at hSz
    have hn : (p : ℤ) ^ E ∣ (N : ℤ) ^ c := by
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by exact_mod_cast hPN
      exact (pow_dvd_pow (p : ℤ) hE2).trans (pow_mul (p : ℤ) (V + 1) c ▸ pow_dvd_pow_of_dvd h1 c)
    have := dvd_sub hSz hn; simpa using this
  · subst h; exact hSz

lemma ga_left (p n a b c N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hao : Odd a) (ha3 : 3 ≤ a)
    (hc : a * b < c) (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (p : ℤ) ^ (b * (2 * V + 1)) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  have hA := ga_lowS p n a N V m hp hp2 hao ha3 hN hNm
  have hS : p ^ (b * (2 * V + 1)) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq, mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hA b
  have hc3 : 3 * b ≤ c := by nlinarith
  have hE : b * (2 * V + 1) ≤ (V + 1) * c := by nlinarith [Nat.mul_le_mul_left (V + 1) hc3]
  rw [← hNm]
  exact ga_dvd p n c N V m _ (by omega) hN hNm hS hE

lemma cap_even_div (p m c V : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : ¬ p ∣ m) (hc : 0 < c)
    (hd : (p - 1) ∣ c) :
    ¬ (p : ℤ) ^ (V + 1) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨x, hx⟩ := level p m c V hp hp2 hc hd
  rw [hx] at hD
  have h1 : (p : ℤ) ^ (V + 1) ∣ (m : ℤ) * p ^ V := by
    have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + 1)) x)
    rw [show -(m : ℤ) * p ^ V + p ^ (V + 1) * x - p ^ (V + 1) * x = -((m : ℤ) * p ^ V) by ring,
      dvd_neg] at this
    exact this
  rw [pow_succ, mul_comm (m : ℤ)] at h1
  exact c2_ndm p m hm ((mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1)

lemma cap_even_reg (p m c V u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : ¬ p ∣ m) (hc : Even c)
    (hc2 : 2 ≤ c) (hr : c % (p - 1) ≠ 0)
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c % (p - 1)))
    (hu : p ^ u ∣ c) (hu' : ¬ p ^ (u + 1) ∣ c) :
    ¬ (p : ℤ) ^ (V + u + 2) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨x, hx⟩ := level_deep p u m c V hp hp5 hc hc2 hu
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

lemma cap_odd_div (p m c V a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : ¬ p ∣ m) (hc : Odd c)
    (hc5 : 5 ≤ c) (hd : (p - 1) ∣ (c - 1)) (ha : p ^ a ∣ c) (ha' : ¬ p ^ (a + 1) ∣ c) :
    ¬ (p : ℤ) ^ (2 * V + 1 + (a + 1)) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  set N := p ^ (V + 1) * m with hNm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpN : p ∣ N := hNm ▸ (dvd_pow_self p (Nat.succ_ne_zero V)).trans (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := sym_odd p a N c hp hp2 hc hc5 ha hpN
  obtain ⟨x, hx⟩ := level p m (c - 1) V hp hp2 (by omega) hd
  rw [← hNm] at hx
  have hNz : (N : ℤ) = (p : ℤ) ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have h1 : (p : ℤ) ^ (2 * V + 1) * (p : ℤ) ^ (a + 1) ∣
      (p : ℤ) ^ (2 * V + 1) * (2 * m * (-(m : ℤ) + p * x) * c) := by
    have e1 : 2 * (c : ℤ) * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) = 4 * ∑ k ∈ range N, (k : ℤ) ^ c
        - (p : ℤ) ^ (2 * V + 1 + (a + 1)) * (m ^ 2 * y) := by
      rw [hy, hNz]; ring
    have e2 := dvd_sub (dvd_mul_of_dvd_right hD 4)
      (dvd_mul_right ((p : ℤ) ^ (2 * V + 1 + (a + 1))) (m ^ 2 * y))
    rw [← e1, hx, hNz, pow_add (p : ℤ) (2 * V + 1) (a + 1),
      show 2 * (c : ℤ) * (p ^ (V + 1) * m) * (-(m : ℤ) * p ^ V + p ^ (V + 1) * x)
        = (p : ℤ) ^ (2 * V + 1) * (2 * m * (-(m : ℤ) + p * x) * c) by ring] at e2
    exact e2
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * V + 1) hp0)).mp h1
  have hR : ¬ (p : ℤ) ∣ (-(m : ℤ) + p * x) := by
    intro h
    apply c2_ndm p m hm
    have := dvd_sub (dvd_mul_right (p : ℤ) x) h
    rw [show (p : ℤ) * x - (-(m : ℤ) + p * x) = m by ring] at this
    exact this
  have h2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hcop : IsCoprime ((p : ℤ) ^ (a + 1)) (2 * m * (-(m : ℤ) + p * x)) :=
    ((c2_cop p hp 2 h2' _).mul_right (c2_cop p hp m (c2_ndm p m hm) _)).mul_right
      (c2_cop p hp _ hR _)
  have h3 := hcop.dvd_of_dvd_mul_left h2
  exact ha' (Int.natCast_dvd_natCast.mp (by push_cast; exact h3))

lemma cap_odd_reg (p m c V a u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : ¬ p ∣ m) (hc : Odd c)
    (hc5 : 5 ≤ c) (hr : (c - 1) % (p - 1) ≠ 0)
    (hreg : ¬ (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ ((c - 1) % (p - 1)))
    (ha : p ^ a ∣ c) (ha' : ¬ p ^ (a + 1) ∣ c) (hu : p ^ u ∣ c - 1) (hu' : ¬ p ^ (u + 1) ∣ c - 1) :
    ¬ (p : ℤ) ^ (2 * V + 1 + (a + u + 2)) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  set N := p ^ (V + 1) * m with hNm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hce : Even (c - 1) := by
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, by omega⟩
  obtain ⟨c', hca⟩ := ha
  have hc' : ¬ p ∣ c' := by
    intro h
    apply ha'
    rw [hca, pow_succ]
    exact mul_dvd_mul_left _ h
  have ha : p ^ a ∣ c := hca ▸ dvd_mul_right _ _
  have hpN : p ∣ N := hNm ▸ (dvd_pow_self p (Nat.succ_ne_zero V)).trans (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := sym_deep p a u N c hp hp5 hc hc5 ha hu hpN
  obtain ⟨x, hx⟩ := level_deep p u m (c - 1) V hp hp5 hce (by omega) hu
  rw [← hNm] at hx
  set P := ∑ k ∈ range p, (k : ℤ) ^ (c - 1) with hP
  have hNz : (N : ℤ) = (p : ℤ) ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have h1 : (p : ℤ) ^ (2 * V + 1) * (p : ℤ) ^ (a + u + 2) ∣
      (p : ℤ) ^ (2 * V + 1) * (2 * m * (c * ((m : ℤ) * P + p ^ (u + 2) * x))) := by
    have e1 : 2 * (c : ℤ) * N * ∑ k ∈ range N, (k : ℤ) ^ (c - 1) = 4 * ∑ k ∈ range N, (k : ℤ) ^ c
        - (p : ℤ) ^ (2 * V + 1 + (a + u + 2)) * (m ^ 2 * y) := by
      rw [hy, hNz]; ring
    have e2 := dvd_sub (dvd_mul_of_dvd_right hD 4)
      (dvd_mul_right ((p : ℤ) ^ (2 * V + 1 + (a + u + 2))) (m ^ 2 * y))
    rw [← e1, hx, hNz, pow_add (p : ℤ) (2 * V + 1) (a + u + 2),
      show 2 * (c : ℤ) * (p ^ (V + 1) * m) * (p ^ V * m * P + p ^ (V + u + 2) * x)
        = (p : ℤ) ^ (2 * V + 1) * (2 * m * (c * ((m : ℤ) * P + p ^ (u + 2) * x))) by ring] at e2
    exact e2
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (2 * V + 1) hp0)).mp h1
  have h2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hcop : IsCoprime ((p : ℤ) ^ (a + u + 2)) (2 * m) :=
    (c2_cop p hp 2 h2' _).mul_right (c2_cop p hp m (c2_ndm p m hm) _)
  have h3 := hcop.dvd_of_dvd_mul_left h2
  rw [hca, show a + u + 2 = a + (u + 2) by ring, pow_add] at h3
  push_cast at h3
  rw [mul_assoc] at h3
  have h6 := (mul_dvd_mul_iff_left (pow_ne_zero a hp0)).mp h3
  have h7 := (c2_cop p hp c' (c2_ndm p c' hc') _).dvd_of_dvd_mul_left h6
  have h9 : (p : ℤ) ^ (u + 2) ∣ (m : ℤ) * P := by
    simpa using dvd_sub h7 (dvd_mul_right ((p : ℤ) ^ (u + 2)) x)
  exact kummer p u (c - 1) hp hp5 (by omega) hr hreg hu hu'
    ((c2_cop p hp m (c2_ndm p m hm) _).dvd_of_dvd_mul_left h9)

lemma cap_even_sec (p m c V : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : ¬ p ∣ m) (hc : Even c)
    (hc4 : 4 ≤ c) (hd : ¬ (p - 1) ∣ (c - 2))
    (hreg : ¬ (p : ℤ) ^ 3 ∣ ∑ k ∈ range p, (k : ℤ) ^ c) :
    ¬ (p : ℤ) ^ (V + 3) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨x, hx⟩ := level3 p m c V hp hp5 hc hc4 hd
  rw [hx] at hD
  set Q := ∑ k ∈ range p, (k : ℤ) ^ c with hQ
  have h1 : (p : ℤ) ^ V * (p : ℤ) ^ 3 ∣ (p : ℤ) ^ V * ((m : ℤ) * Q) := by
    have := dvd_sub hD (dvd_mul_right ((p : ℤ) ^ (V + 3)) x)
    rw [show (p : ℤ) ^ V * m * Q + p ^ (V + 3) * x - p ^ (V + 3) * x = p ^ V * (m * Q) by ring,
      pow_add] at this
    exact this
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero V hp0)).mp h1
  exact hreg ((c2_cop p hp m (c2_ndm p m hm) _).dvd_of_dvd_mul_left h2)

lemma cap_odd_sec (p m c V a : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : ¬ p ∣ m) (hc : Odd c)
    (hc5 : 5 ≤ c) (hd : ¬ (p - 1) ∣ (c - 3))
    (hreg : ¬ (p : ℤ) ^ 3 ∣ ∑ k ∈ range p, (k : ℤ) ^ (c - 1))
    (ha : p ^ a ∣ c) (ha' : ¬ p ^ (a + 1) ∣ c) :
    ¬ (p : ℤ) ^ (a + 2 * V + 4) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  intro hD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨c', hca⟩ := ha
  have hc' : ¬ p ∣ c' := by
    intro h
    apply ha'
    rw [hca, pow_succ]
    exact mul_dvd_mul_left _ h
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 3 := ⟨c - 3, by omega⟩
  have hk : Even k := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j - 1, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := rfl
  have e3 : k + 3 - 3 = k := rfl
  rw [e1] at hreg
  rw [e3] at hd
  set N := p ^ (V + 1) * m with hNm
  have hpN : p ∣ N := hNm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  obtain ⟨y, hy⟩ := s2_sym4 p a k N hp hp5 hk (by omega) ⟨c', hca⟩ hpN hd
  obtain ⟨x, hx⟩ := level3 p m (k + 2) V hp hp5 (hk.add (by decide)) (by omega)
    (by simpa using hd)
  rw [← hNm] at hx
  have hNz : (N : ℤ) = p ^ (V + 1) * m := by rw [hNm]; push_cast; ring
  have hcz : ((k + 3 : ℕ) : ℤ) = (p : ℤ) ^ a * c' := by exact_mod_cast hca
  set Q := ∑ j ∈ range p, (j : ℤ) ^ (k + 2) with hQ
  have h4 : (p : ℤ) ^ (a + 2 * V + 4) ∣ 4 * ∑ j ∈ range N, (j : ℤ) ^ (k + 3) :=
    Dvd.dvd.mul_left hD 4
  rw [hy, hx, hcz, hNz] at h4
  have h5 : (p : ℤ) ^ (a + 2 * V + 1) * (p : ℤ) ^ 3
      ∣ (p : ℤ) ^ (a + 2 * V + 1) * (2 * c' * m * (m * Q)) := by
    have hsub := dvd_sub h4 (dvd_mul_right ((p : ℤ) ^ (a + 2 * V + 4))
      (2 * c' * m * x + m ^ 2 * y))
    have hrw : 2 * ((p : ℤ) ^ a * c') * (p ^ (V + 1) * m) * (p ^ V * m * Q + p ^ (V + 3) * x)
        + p ^ (a + 2) * (p ^ (V + 1) * m) ^ 2 * y
        - p ^ (a + 2 * V + 4) * (2 * c' * m * x + m ^ 2 * y)
        = p ^ (a + 2 * V + 1) * (2 * c' * m * (m * Q)) := by ring
    rw [hrw] at hsub
    rw [← pow_add]
    exact hsub
  have h6 := (mul_dvd_mul_iff_left (pow_ne_zero (a + 2 * V + 1) hp0)).mp h5
  have hc'z : ¬ (p : ℤ) ∣ (c' : ℤ) := c2_ndm p c' hc'
  have hmz : ¬ (p : ℤ) ∣ (m : ℤ) := c2_ndm p m hm
  have h2z : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have : (p : ℤ) ≥ 5 := by exact_mod_cast hp5
    omega
  have h7 : (p : ℤ) ^ 3 ∣ (2 : ℤ) * ((c' : ℤ) * ((m : ℤ) * ((m : ℤ) * Q))) := by
    rw [show (2 : ℤ) * ((c' : ℤ) * ((m : ℤ) * ((m : ℤ) * Q))) = 2 * c' * m * (m * Q) by ring]
    exact h6
  have h8 := (c2_cop p hp 2 h2z 3).dvd_of_dvd_mul_left h7
  have h9 := (c2_cop p hp c' hc'z 3).dvd_of_dvd_mul_left h8
  have h10 := (c2_cop p hp m hmz 3).dvd_of_dvd_mul_left h9
  exact hreg ((c2_cop p hp m hmz 3).dvd_of_dvd_mul_left h10)

lemma pc_arith (b V s : ℕ) (hb : 4 ≤ b) (hs : s < (b - 2) * (V + 1)) :
    2 * V + 3 + s ≤ b * (2 * V + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  rw [show b' + 4 - 2 = b' + 2 by omega] at hs
  nlinarith

theorem prime_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hao : Odd a) (ha3 : 3 ≤ a)
    (hb : 4 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (hm : ¬ p ∣ m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hregE : Even c → c % (p - 1) ≠ 0 → p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) →
      ¬ p ^ 3 ∣ ∑ k ∈ range p, k ^ c)
    (hregO : Odd c → (c - 1) % (p - 1) ≠ 0 →
      p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) →
      ¬ p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∧ ¬ p ^ (b - 3) ∣ c) :
    p ^ ((b - 2) * (V + 1)) ∣ c * (c - 1) := by
  have h12 : 12 ≤ a * b := by nlinarith
  have hD := ga_left p n a b c N V m hp hp2 hao ha3 hc hN hNm heq
  obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
  obtain ⟨u, hu, hu'⟩ := c2_exact p (c - 1) hp (by omega)
  have hxu : p ^ (x + u) ∣ c * (c - 1) := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      rw [Nat.zero_add]
      exact dvd_mul_of_dvd_right hu c
    rcases Nat.eq_zero_or_pos u with h1 | h1
    · subst h1
      rw [Nat.add_zero]
      exact dvd_mul_of_dvd_left hx _
    exfalso
    have hpc : p ∣ c := (dvd_pow_self p h0.ne').trans hx
    have hpc1 : p ∣ c - 1 := (dvd_pow_self p h1.ne').trans hu
    have h1' : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
    rw [show c - (c - 1) = 1 by omega] at h1'
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1')
  by_contra hcon
  have hlt : x + u < (b - 2) * (V + 1) := by
    by_contra hle
    exact hcon ((pow_dvd_pow p (by omega)).trans hxu)
  have hA := pc_arith b V (x + u) hb hlt
  have kill : ∀ E : ℕ, E ≤ b * (2 * V + 1) →
      ¬ (p : ℤ) ^ E ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c → False :=
    fun E hE hn => hn ((pow_dvd_pow (p : ℤ) hE).trans hD)
  rcases Nat.even_or_odd c with hce | hco
  · by_cases hr : c % (p - 1) = 0
    · exact kill (V + 1) (by omega)
        (cap_even_div p m c V hp hp2 hm (by omega) (Nat.dvd_of_mod_eq_zero hr))
    · have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hce
        omega
      have hp5 := five_le p hp hp2 hp3
      by_cases hirr : p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1))
      · exact kill (V + 3) (by omega)
          (cap_even_sec p m c V hp hp5 hm hce (by omega)
            (s2_nd2 p c hp hp5 (by omega) (cast_irr p _ hirr))
            (cast_reg3 p c (hregE hce hr hirr)))
      · exact kill (V + x + 2) (by omega)
          (cap_even_reg p m c V x hp hp5 hm hce (by omega) hr (cast_reg p _ hirr) hx hx')
  · by_cases hr : (c - 1) % (p - 1) = 0
    · exact kill (2 * V + 1 + (x + 1)) (by omega)
        (cap_odd_div p m c V x hp hp2 hm hco (by omega) (Nat.dvd_of_mod_eq_zero hr) hx hx')
    · have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hco
        omega
      have hp5 := five_le p hp hp2 hp3
      by_cases hirr : p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1))
      · obtain ⟨h3, hb3⟩ := hregO hco hr hirr
        have hd := s2_nd2 p (c - 1) hp hp5 (by omega) (cast_irr p _ hirr)
        rw [show c - 1 - 2 = c - 3 by omega] at hd
        have hxb : x < b - 3 := by
          by_contra hle
          exact hb3 ((pow_dvd_pow p (by omega)).trans hx)
        have hE : x + 2 * V + 4 ≤ b * (2 * V + 1) := by
          have h4 : x + 4 ≤ b := by omega
          have h5 : 2 * V ≤ b * (2 * V) := Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact kill (x + 2 * V + 4) hE
          (cap_odd_sec p m c V x hp hp5 hm hco (by omega) hd (cast_reg3 p (c - 1) h3) hx hx')
      · exact kill (2 * V + 1 + (x + u + 2)) (by omega)
          (cap_odd_reg p m c V x u hp hp5 hm hco (by omega) hr (cast_reg p _ hirr)
            hx hx' hu hu')

theorem glob (a b c n : ℕ) (hn : 5 ≤ n) (hn4 : n % 4 = 1 ∨ n % 4 = 2) (hao : Odd a) (ha3 : 3 ≤ a)
    (hb : 4 ≤ b) (hc : a * b < c)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hreg : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n * (n + 1) →
      (Even c → c % (p - 1) ≠ 0 → p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) →
        ¬ p ^ 3 ∣ ∑ k ∈ range p, k ^ c) ∧
      (Odd c → (c - 1) % (p - 1) ≠ 0 →
        p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) →
        ¬ p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∧ ¬ p ^ (b - 3) ∣ c)) :
    (n * (n + 1) / 2) ^ (b - 2) ∣ c * (c - 1) := by
  have h12 : 12 ≤ a * b := by nlinarith
  set T := n * (n + 1) / 2 with hT
  have h2T : 2 * T = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hmod : n * (n + 1) % 4 = 2 := by
    rcases hn4 with h | h
    · have h1 : (n + 1) % 4 = 2 := by omega
      rw [Nat.mul_mod, h, h1]
    · have h1 : (n + 1) % 4 = 3 := by omega
      rw [Nat.mul_mod, h, h1]
  have hTodd : ¬ 2 ∣ T := by
    rintro ⟨t, ht⟩
    omega
  have hT0 : T ≠ 0 := by
    intro h0
    exact hTodd (h0 ▸ dvd_zero 2)
  have hTn : T ∣ n * (n + 1) := ⟨2, by rw [← h2T]; ring⟩
  have hcc : c * (c - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hT0) hcc]
  intro q hq
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  set w := T.factorization q with hw
  rcases Nat.eq_zero_or_pos w with hw0 | hw0
  · rw [hw0, Nat.mul_zero]
    exact Nat.zero_le _
  have hqT : q ^ w ∣ T := Nat.ordProj_dvd T q
  have hqd : q ∣ T := (dvd_pow_self q hw0.ne').trans hqT
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hTodd hqd
  have hqn : q ∣ n * (n + 1) := hqd.trans hTn
  obtain ⟨N, V, m, hN, hNm, hm, hwV⟩ := c2_split q w n (by omega) hq hw0 (hqT.trans hTn)
  have hRE : Even c → c % (q - 1) ≠ 0 → q ^ 2 ∣ ∑ k ∈ range q, k ^ (c % (q - 1)) →
      ¬ q ^ 3 ∣ ∑ k ∈ range q, k ^ c := by
    intro hce hr
    by_cases hq3 : q = 3
    · subst hq3
      exfalso
      obtain ⟨j, hj⟩ := hce
      omega
    · exact (hreg q hq (five_le q hq hq2 hq3) hqn).1 hce hr
  have hRO : Odd c → (c - 1) % (q - 1) ≠ 0 →
      q ^ 2 ∣ ∑ k ∈ range q, k ^ ((c - 1) % (q - 1)) →
      ¬ q ^ 3 ∣ ∑ k ∈ range q, k ^ (c - 1) ∧ ¬ q ^ (b - 3) ∣ c := by
    intro hco hr
    by_cases hq3 : q = 3
    · subst hq3
      exfalso
      obtain ⟨j, hj⟩ := hco
      omega
    · exact (hreg q hq (five_le q hq hq2 hq3) hqn).2 hco hr
  have hP := prime_core q n a b c N V m hq hq2 hao ha3 hb hc hN hNm hm heq hRE hRO
  have hle := (hq.pow_dvd_iff_le_factorization hcc).mp hP
  exact le_trans (Nat.mul_le_mul_left _ hwV) hle



lemma sz_bern (k m : ℕ) : k ^ m * (k + m) ≤ (k + 1) ^ m * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : k * (k + (m + 1)) ≤ (k + m) * (k + 1) := by nlinarith
    calc k ^ (m + 1) * (k + (m + 1)) = k ^ m * (k * (k + (m + 1))) := by ring
      _ ≤ k ^ m * ((k + m) * (k + 1)) := Nat.mul_le_mul_left _ h1
      _ = (k ^ m * (k + m)) * (k + 1) := by ring
      _ ≤ ((k + 1) ^ m * k) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) ^ (m + 1) * k := by ring

lemma sz_two (k n : ℕ) (hk : k < n) : 2 * k ^ n ≤ (k + 1) ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [zero_pow (by omega)]; simp
  · have h := sz_bern k n
    have h2 : k ^ n * (2 * k) ≤ k ^ n * (k + n) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 * k ^ n) * k ≤ (k + 1) ^ n * k := by nlinarith
    exact Nat.le_of_mul_le_mul_right h3 hk0

lemma sz_up (k n : ℕ) : ∀ j, k + j ≤ n → k ^ n * 2 ^ j ≤ (k + j) ^ n := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := sz_two (k + j) n (by omega)
    calc k ^ n * 2 ^ (j + 1) = 2 * (k ^ n * 2 ^ j) := by ring
      _ ≤ 2 * (k + j) ^ n := by omega
      _ ≤ (k + j + 1) ^ n := h2
      _ = (k + (j + 1)) ^ n := by ring

lemma sz_upa (a b k n j : ℕ) (ha : n * b ≤ a) (h : k + j ≤ n) :
    k ^ a * 2 ^ (b * j) ≤ (k + j) ^ a := by
  have e : a = n * b + (a - n * b) := by omega
  have h1 : (k ^ n * 2 ^ j) ^ b ≤ ((k + j) ^ n) ^ b := Nat.pow_le_pow_left (sz_up k n j h) b
  have h2 : k ^ (a - n * b) ≤ (k + j) ^ (a - n * b) := Nat.pow_le_pow_left (by omega) _
  calc k ^ a * 2 ^ (b * j) = (k ^ n * 2 ^ j) ^ b * k ^ (a - n * b) := by
        rw [e, pow_add, mul_pow, ← pow_mul, ← pow_mul, Nat.add_sub_cancel_left]; ring
    _ ≤ ((k + j) ^ n) ^ b * (k + j) ^ (a - n * b) := Nat.mul_le_mul h1 h2
    _ = (k + j) ^ a := by
        rw [← pow_mul, ← pow_add]; congr 1; omega

lemma sz_term (a b k n j : ℕ) (hb : 1 ≤ b) (ha : n * b ≤ a) (h : k + 1 + j = n) :
    k ^ a * 2 ^ b * 2 ^ j ≤ n ^ a := by
  have h1 := sz_upa a b k n (j + 1) ha (by omega)
  have h2 : 2 ^ b * 2 ^ j ≤ 2 ^ (b * (j + 1)) := by
    rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num); nlinarith
  have e : k + (j + 1) = n := by omega
  rw [e] at h1
  calc k ^ a * 2 ^ b * 2 ^ j = k ^ a * (2 ^ b * 2 ^ j) := by ring
    _ ≤ k ^ a * 2 ^ (b * (j + 1)) := Nat.mul_le_mul_left _ h2
    _ ≤ n ^ a := h1

lemma sz_geo (a b n : ℕ) (hb : 1 ≤ b) (ha : n * b ≤ a) :
    ∀ m j, m + j = n → (∑ k ∈ range m, k ^ a) * 2 ^ b * 2 ^ j ≤ 2 * n ^ a := by
  intro m
  induction m with
  | zero => intro j _; simp
  | succ m ih =>
    intro j h
    have h1 := ih (j + 1) (by omega)
    have h2 := sz_term a b m n j hb ha (by omega)
    rw [sum_range_succ]
    have e : (∑ k ∈ range m, k ^ a) * 2 ^ b * 2 ^ (j + 1)
        = 2 * ((∑ k ∈ range m, k ^ a) * 2 ^ b * 2 ^ j) := by ring
    rw [e] at h1
    calc ((∑ k ∈ range m, k ^ a) + m ^ a) * 2 ^ b * 2 ^ j
        = (∑ k ∈ range m, k ^ a) * 2 ^ b * 2 ^ j + m ^ a * 2 ^ b * 2 ^ j := by ring
      _ ≤ 2 * n ^ a := by omega

lemma sz_split (a n : ℕ) (ha : 0 < a) :
    ∑ k ∈ Icc 1 n, k ^ a = ∑ k ∈ range n, k ^ a + n ^ a := by
  rw [← sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), zero_pow (by omega),
    zero_add]
  congr 1

lemma sz_four (b : ℕ) (hb : 4 ≤ b) : 4 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ]; omega

lemma sz_pow (b : ℕ) (hb : 4 ≤ b) : (2 ^ b + 2) ^ b ≤ 2 * (2 ^ b) ^ b := by
  have h4 := sz_four b hb
  have key : ∀ j, j ≤ b → (2 ^ b + 2) ^ j * 2 ^ b ≤ (2 ^ b) ^ j * (2 ^ b + 4 * j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : (2 ^ b + 2) * (2 ^ b + 4 * j) ≤ 2 ^ b * (2 ^ b + 4 * (j + 1)) := by nlinarith
      calc (2 ^ b + 2) ^ (j + 1) * 2 ^ b = (2 ^ b + 2) * ((2 ^ b + 2) ^ j * 2 ^ b) := by ring
        _ ≤ (2 ^ b + 2) * ((2 ^ b) ^ j * (2 ^ b + 4 * j)) := Nat.mul_le_mul_left _ h1
        _ = (2 ^ b) ^ j * ((2 ^ b + 2) * (2 ^ b + 4 * j)) := by ring
        _ ≤ (2 ^ b) ^ j * (2 ^ b * (2 ^ b + 4 * (j + 1))) := Nat.mul_le_mul_left _ h2
        _ = (2 ^ b) ^ (j + 1) * (2 ^ b + 4 * (j + 1)) := by ring
  have h := key b le_rfl
  have hpos : 0 < 2 ^ b := by positivity
  have h3 : (2 ^ b) ^ b * (2 ^ b + 4 * b) ≤ (2 * (2 ^ b) ^ b) * 2 ^ b := by
    calc (2 ^ b) ^ b * (2 ^ b + 4 * b) ≤ (2 ^ b) ^ b * (2 * 2 ^ b) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (2 ^ b) ^ b) * 2 ^ b := by ring
  exact Nat.le_of_mul_le_mul_right (h.trans h3) hpos

theorem ga_size (a b c n : ℕ) (hb : 4 ≤ b) (hn : 5 ≤ n) (ha : n * b ≤ a) (hc : a * b < c) :
    (∑ k ∈ Icc 1 n, k ^ a) ^ b < ∑ k ∈ Icc 1 n, k ^ c := by
  have ha0 : 0 < a := by nlinarith
  have hS := sz_split a n ha0
  have hg := sz_geo a b n (by omega) ha n 0 (by omega)
  simp only [pow_zero, mul_one] at hg
  set S := ∑ k ∈ Icc 1 n, k ^ a with hSdef
  have h1 : 2 ^ b * S ≤ (2 ^ b + 2) * n ^ a := by
    rw [hS]; nlinarith
  have h2 : (2 ^ b) ^ b * S ^ b ≤ (2 ^ b + 2) ^ b * n ^ (a * b) := by
    rw [← mul_pow, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left h1 b
  have h3 := sz_pow b hb
  have h4 : (2 ^ b) ^ b * S ^ b ≤ (2 ^ b) ^ b * (2 * n ^ (a * b)) := by
    calc (2 ^ b) ^ b * S ^ b ≤ (2 ^ b + 2) ^ b * n ^ (a * b) := h2
      _ ≤ (2 * (2 ^ b) ^ b) * n ^ (a * b) := Nat.mul_le_mul_right _ h3
      _ = (2 ^ b) ^ b * (2 * n ^ (a * b)) := by ring
  have h5 : S ^ b ≤ 2 * n ^ (a * b) := Nat.le_of_mul_le_mul_left h4 (by positivity)
  have hp : 0 < n ^ (a * b) := by positivity
  have h6 : 2 * n ^ (a * b) < n ^ (a * b + 1) := by rw [pow_succ]; nlinarith
  have h7 : n ^ (a * b + 1) ≤ n ^ c := Nat.pow_le_pow_right (by omega) hc
  have h8 : n ^ c ≤ ∑ k ∈ Icc 1 n, k ^ c :=
    single_le_sum (f := fun k => k ^ c) (fun _ _ => Nat.zero_le _)
      (by simp; omega)
  omega

lemma sz_ind (d : ℕ) : (d + 6) ^ 4 ≤ 9 * 15 ^ (d + 2) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h : (d + 7) ^ 4 ≤ 15 * (d + 6) ^ 4 :=
      Nat.le.intro (k := 14 * d ^ 4 + 332 * d ^ 3 + 2946 * d ^ 2 + 11588 * d + 17039)
        (by ring)
    calc (d + 1 + 6) ^ 4 = (d + 7) ^ 4 := by ring
      _ ≤ 15 * (d + 6) ^ 4 := h
      _ ≤ 15 * (9 * 15 ^ (d + 2)) := Nat.mul_le_mul_left _ ih
      _ = 9 * 15 ^ (d + 1 + 2) := by ring

theorem ga_box (a b c n : ℕ) (hb : 4 ≤ b) (hn : 5 ≤ n) (ha : a < n * b)
    (hc : c + 2 ≤ a * b + b) (hc2 : 2 ≤ c)
    (hT : (n * (n + 1) / 2) ^ (b - 2) ≤ c * (c - 1)) : b ≤ 5 ∧ n ≤ 30 := by
  set T := n * (n + 1) / 2 with hTdef
  have hT3 : 3 * n ≤ T := by
    rw [hTdef, Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have hab : a * b + b ≤ n * b * b := by nlinarith
  have hcl : c < n * b * b := by omega
  have hcc : c * (c - 1) < (n * b * b) ^ 2 := by
    have : c * (c - 1) ≤ c * c := Nat.mul_le_mul_left _ (by omega)
    have : c * c < (n * b * b) * (n * b * b) := Nat.mul_self_lt_mul_self hcl
    nlinarith
  have hlt : T ^ (b - 2) < (n * b * b) ^ 2 := lt_of_le_of_lt hT hcc
  by_cases h6 : 6 ≤ b
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 6 := ⟨b - 6, by omega⟩
    have e : d + 6 - 2 = d + 2 + 2 := by omega
    rw [e] at hlt
    have h1 : (3 * n) ^ (d + 2 + 2) ≤ T ^ (d + 2 + 2) := Nat.pow_le_pow_left hT3 _
    have h2 : 15 ^ (d + 2) ≤ (3 * n) ^ (d + 2) := Nat.pow_le_pow_left (by omega) _
    have h3 := sz_ind d
    have h4 : (n * (d + 6) * (d + 6)) ^ 2 ≤ (3 * n) ^ (d + 2 + 2) := by
      calc (n * (d + 6) * (d + 6)) ^ 2 = n ^ 2 * (d + 6) ^ 4 := by ring
        _ ≤ n ^ 2 * (9 * 15 ^ (d + 2)) := Nat.mul_le_mul_left _ h3
        _ ≤ n ^ 2 * (9 * (3 * n) ^ (d + 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * n) ^ (d + 2 + 2) := by ring
    omega
  · have hb5 : b ≤ 5 := by omega
    refine ⟨hb5, ?_⟩
    interval_cases b
    · simp at hlt
      have hT16 : T < 16 * n := by
        by_contra hh
        rw [not_lt] at hh
        have : (16 * n) ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hh 2
        nlinarith
      rw [hTdef, Nat.div_lt_iff_lt_mul (by norm_num)] at hT16
      nlinarith
    · simp at hlt
      have h1 : (3 * n) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hT3 3
      have h2 : n ^ 2 * (27 * n) < n ^ 2 * 625 := by nlinarith
      have h3 := Nat.lt_of_mul_lt_mul_left h2
      omega


/-- Odd a ≥ 3, no prime p ≥ 5 of n(n+1) second-order irregular for c: the equation forces the finite box. -/
theorem odd_a_core (a b c n : ℕ) (hn : 5 ≤ n) (hn4 : n % 4 = 1 ∨ n % 4 = 2) (hao : Odd a)
    (ha3 : 3 ≤ a) (hb : 4 ≤ b) (hc : a * b < c) (hcb : c + 2 ≤ a * b + b)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hirr : ¬ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧
      ((Even c ∧ c % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) ∧
          p ^ 3 ∣ ∑ k ∈ range p, k ^ c) ∨
       (Odd c ∧ (c - 1) % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) ∧
          (p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∨ p ^ (b - 3) ∣ c)))) :
    b ≤ 5 ∧ n ≤ 30 ∧ a < n * b := by
  have han : a < n * b := by
    by_contra hcon
    exact (ga_size a b c n hb hn (by omega) hc).ne heq
  have hd := glob a b c n hn hn4 hao ha3 hb hc heq (fun p hp hp5 hpn =>
    ⟨fun he hr h2 h3 => hirr ⟨p, hp, hp5, hpn, Or.inl ⟨he, hr, h2, h3⟩⟩,
     fun ho hr h2 => ⟨fun h3 => hirr ⟨p, hp, hp5, hpn, Or.inr ⟨ho, hr, h2, Or.inl h3⟩⟩,
       fun h4 => hirr ⟨p, hp, hp5, hpn, Or.inr ⟨ho, hr, h2, Or.inr h4⟩⟩⟩⟩)
  have hc12 : 12 < c := by nlinarith
  have hpos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨h5, h30⟩ := ga_box a b c n hb hn han hcb (by omega) (Nat.le_of_dvd hpos hd)
  exact ⟨h5, h30, han⟩

/-- Odd a ≥ 3: the equation forces a < nb, and every odd prime power q^w of n(n+1) either has q
second-order irregular for c or satisfies q^((b-2)w) | c(c-1). -/
theorem odd_a_part (a b c n : ℕ) (hn : 5 ≤ n) (hao : Odd a) (ha3 : 3 ≤ a) (hb : 4 ≤ b)
    (hc : a * b < c)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    a < n * b ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → ∀ w : ℕ, q ^ w ∣ n * (n + 1) → (5 ≤ q ∧ ((Even c ∧ c % (q - 1) ≠ 0 ∧ q ^ 2 ∣ ∑ k ∈ range q, k ^ (c % (q - 1)) ∧ q ^ 3 ∣ ∑ k ∈ range q, k ^ c) ∨ (Odd c ∧ (c - 1) % (q - 1) ≠ 0 ∧ q ^ 2 ∣ ∑ k ∈ range q, k ^ ((c - 1) % (q - 1)) ∧ (q ^ 3 ∣ ∑ k ∈ range q, k ^ (c - 1) ∨ q ^ (b - 3) ∣ c)))) ∨ q ^ ((b - 2) * w) ∣ c * (c - 1)) := by
  refine ⟨?_, ?_⟩
  · by_contra hcon
    exact (ga_size a b c n hb hn (by omega) hc).ne heq
  intro q hq hq2 w hw
  by_cases hbad : (5 ≤ q ∧ ((Even c ∧ c % (q - 1) ≠ 0 ∧ q ^ 2 ∣ ∑ k ∈ range q, k ^ (c % (q - 1)) ∧ q ^ 3 ∣ ∑ k ∈ range q, k ^ c) ∨ (Odd c ∧ (c - 1) % (q - 1) ≠ 0 ∧ q ^ 2 ∣ ∑ k ∈ range q, k ^ ((c - 1) % (q - 1)) ∧ (q ^ 3 ∣ ∑ k ∈ range q, k ^ (c - 1) ∨ q ^ (b - 3) ∣ c))))
  · exact Or.inl hbad
  right
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp
  obtain ⟨N, V, m, hN, hNm, hm, hwV⟩ := c2_split q w n (by omega) hq hw0 hw
  have hpc := prime_core q n a b c N V m hq hq2 hao ha3 hb hc hN hNm hm heq
    (fun he hr h2 h3 => by
      have hq3 : q ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := he
        omega
      exact hbad ⟨five_le q hq hq2 hq3, Or.inl ⟨he, hr, h2, h3⟩⟩)
    (fun ho hr h2 => by
      have hq3 : q ≠ 3 := by
        rintro rfl
        obtain ⟨j, hj⟩ := ho
        omega
      exact ⟨fun h3 => hbad ⟨five_le q hq hq2 hq3, Or.inr ⟨ho, hr, h2, Or.inl h3⟩⟩,
        fun h4 => hbad ⟨five_le q hq hq2 hq3, Or.inr ⟨ho, hr, h2, Or.inr h4⟩⟩⟩)
  exact (pow_dvd_pow q (Nat.mul_le_mul_left (b - 2) hwV)).trans hpc

lemma ea_univ (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ k ∈ range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  symm
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun x _ y _ h => ZMod.val_injective p h)
    (fun k hk => ⟨(k : ZMod p), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hk)⟩)
    (fun x _ => by rw [ZMod.natCast_zmod_val])

lemma ea_zsum (p e : ℕ) [Fact p.Prime] (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    ∑ k ∈ range p, ((k : ZMod p)) ^ e = 0 := by
  have hp : p.Prime := Fact.out
  have hterm : ∀ k ∈ range p, ((k : ZMod p)) ^ e = ((k : ZMod p)) ^ (e % (p - 1)) := by
    intro k _
    by_cases hk : (k : ZMod p) = 0
    · rw [hk, zero_pow he0.ne', zero_pow (fun h => he (Nat.dvd_of_mod_eq_zero h))]
    · conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hk, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ea_univ p (fun x => x ^ (e % (p - 1)))]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]
  exact Nat.mod_lt _ (by have := hp.two_le; omega)

lemma ea_nzZ (p M e : ℕ) [Fact p.Prime] (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    ∑ k ∈ range (p * M), ((k : ZMod p)) ^ e = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : ∀ x ∈ range p, (((p * M + x : ℕ) : ZMod p)) ^ e = ((x : ZMod p)) ^ e := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl hs, ea_zsum p e he0 he, add_zero]

lemma ea_nz (p M e : ℕ) (hp : p.Prime) (he0 : 0 < e) (he : ¬ (p - 1) ∣ e) :
    (p : ℤ) ∣ ∑ k ∈ range (p * M), (k : ℤ) ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (((∑ k ∈ range (p * M), (k : ℤ) ^ e : ℤ)) : ZMod p) = 0 := by
    push_cast
    exact ea_nzZ p M e he0 he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

lemma ea_low (p m a V : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 0 < a) (hna : ¬ (p - 1) ∣ a) :
    (p : ℤ) ^ (V + 1) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ a := by
  induction V with
  | zero => simpa using ea_nz p m a hp ha0 hna
  | succ V ih =>
    have hN : p ∣ p ^ (V + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
    obtain ⟨x, hx⟩ := lift p (p ^ (V + 1) * m) a hp hp2 hN ha0
    rw [show p ^ (V + 1 + 1) * m = p * (p ^ (V + 1) * m) by ring, hx]
    apply dvd_add
    · rw [pow_succ']; exact mul_dvd_mul_left _ ih
    · apply Dvd.dvd.mul_right
      rw [pow_succ']
      apply mul_dvd_mul_left
      push_cast
      exact Dvd.dvd.mul_right dvd_rfl _

lemma ea_lowS (p n a N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 0 < a) (hna : ¬ (p - 1) ∣ a)
    (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m) :
    p ^ (V + 1) ∣ ∑ k ∈ Icc 1 n, k ^ a := by
  have hL := ea_low p m a V hp hp2 ha0 hna
  rw [← hNm] at hL
  have hZ : (p : ℤ) ^ (V + 1) ∣ ∑ k ∈ Icc 1 n, (k : ℤ) ^ a := by
    rw [c2_icc a ha0 n]
    rcases hN with h | h
    · subst h
      rw [Finset.sum_range_succ]
      apply dvd_add hL
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by
        rw [hNm]; push_cast; exact Dvd.dvd.mul_right dvd_rfl _
      exact h1.trans (dvd_pow_self _ ha0.ne')
    · rw [← h]; exact hL
  have : ((p ^ (V + 1) : ℕ) : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) := by
    push_cast; exact hZ
  exact Int.natCast_dvd_natCast.mp this

lemma ea_left (p n a b c N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 0 < a) (hna : ¬ (p - 1) ∣ a)
    (hb : 1 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (p : ℤ) ^ (b * (V + 1)) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  have hA := ea_lowS p n a N V m hp hp2 ha0 hna hN hNm
  have hS : p ^ (b * (V + 1)) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq, mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hA b
  have hbc : b ≤ c := by nlinarith
  have hE : b * (V + 1) ≤ (V + 1) * c := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hbc
  rw [← hNm]
  exact ga_dvd p n c N V m _ (by omega) hN hNm hS hE

lemma ea_arith1 (b V s : ℕ) (hb : 1 ≤ b) (hs : s < (b - 1) * (V + 1)) :
    V + s + 2 ≤ b * (V + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show b' + 1 - 1 = b' by omega] at hs
  nlinarith

lemma ea_arith2 (b V s : ℕ) (hb : 2 ≤ b) (hs : s < (b - 2) * (V + 1)) :
    2 * V + 3 + s ≤ b * (V + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  rw [show b' + 2 - 2 = b' by omega] at hs
  nlinarith

theorem ea_prime_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ha0 : 0 < a)
    (hna : ¬ (p - 1) ∣ a) (hb : 4 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hregE : Even c → c % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)))
    (hregO : Odd c → (c - 1) % (p - 1) ≠ 0 →
      ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1))) :
    (Even c → c % (p - 1) ≠ 0 ∧ p ^ ((b - 1) * (V + 1)) ∣ c) ∧
    (Odd c → p ^ ((b - 2) * (V + 1)) ∣ c * (c - 1)) := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 4 ≤ a * b := by nlinarith
  have hD := ea_left p n a b c N V m hp hp2 ha0 hna (by omega) hc hN hNm heq
  obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
  obtain ⟨u, hu, hu'⟩ := c2_exact p (c - 1) hp (by omega)
  have kill : ∀ E : ℕ, E ≤ b * (V + 1) →
      ¬ (p : ℤ) ^ E ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c → False :=
    fun E hE hn => hn ((pow_dvd_pow (p : ℤ) hE).trans hD)
  refine ⟨fun hce => ?_, fun hco => ?_⟩
  · have hr : c % (p - 1) ≠ 0 := by
      intro hr
      exact kill (V + 1) (by nlinarith)
        (cap_even_div p m c V hp hp2 hm (by omega) (Nat.dvd_of_mod_eq_zero hr))
    refine ⟨hr, ?_⟩
    by_contra hcon
    have hlt : x < (b - 1) * (V + 1) := by
      by_contra hle
      exact hcon ((pow_dvd_pow p (by omega)).trans hx)
    exact kill (V + x + 2) (ea_arith1 b V x (by omega) hlt)
      (cap_even_reg p m c V x hp hp5 hm hce (by omega) hr (cast_reg p _ (hregE hce hr)) hx hx')
  · have hxu : p ^ (x + u) ∣ c * (c - 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        rw [Nat.zero_add]
        exact dvd_mul_of_dvd_right hu c
      rcases Nat.eq_zero_or_pos u with h1 | h1
      · subst h1
        rw [Nat.add_zero]
        exact dvd_mul_of_dvd_left hx _
      exfalso
      have hpc : p ∣ c := (dvd_pow_self p h0.ne').trans hx
      have hpc1 : p ∣ c - 1 := (dvd_pow_self p h1.ne').trans hu
      have h1' : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
      rw [show c - (c - 1) = 1 by omega] at h1'
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1')
    by_cases hr : (c - 1) % (p - 1) = 0
    · by_contra hcon
      have hlt : x < (b - 2) * (V + 1) := by
        by_contra hle
        exact hcon ((pow_dvd_pow p (by omega)).trans (hx.trans (dvd_mul_right c (c - 1))))
      have hA := ea_arith2 b V x (by omega) hlt
      exact kill (2 * V + 1 + (x + 1)) (by omega)
        (cap_odd_div p m c V x hp hp2 hm hco (by omega) (Nat.dvd_of_mod_eq_zero hr) hx hx')
    · by_contra hcon
      have hlt : x + u < (b - 2) * (V + 1) := by
        by_contra hle
        exact hcon ((pow_dvd_pow p (by omega)).trans hxu)
      have hA := ea_arith2 b V (x + u) (by omega) hlt
      exact kill (2 * V + 1 + (x + u + 2)) (by omega)
        (cap_odd_reg p m c V x u hp hp5 hm hco (by omega) hr (cast_reg p _ (hregO hco hr))
          hx hx' hu hu')

lemma ea_d_up (p n t N V m E : ℕ) (ht : 0 < t)
    (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (hQ : (p : ℤ) ^ E ∣ ∑ k ∈ range N, (k : ℤ) ^ t) (hE : E ≤ (V + 1) * t) :
    p ^ E ∣ ∑ k ∈ Icc 1 n, k ^ t := by
  have hZ : (p : ℤ) ^ E ∣ ∑ k ∈ Icc 1 n, (k : ℤ) ^ t := by
    rw [c2_icc t ht n]
    rcases hN with h | h
    · subst h
      rw [Finset.sum_range_succ]
      apply dvd_add hQ
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by
        rw [hNm]; push_cast; exact Dvd.dvd.mul_right dvd_rfl _
      exact (pow_dvd_pow (p : ℤ) hE).trans (pow_mul (p : ℤ) (V + 1) t ▸ pow_dvd_pow_of_dvd h1 t)
    · rw [← h]; exact hQ
  have : ((p ^ E : ℕ) : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ t : ℕ) : ℤ) := by
    push_cast; exact hZ
  exact Int.natCast_dvd_natCast.mp this

theorem ea_div_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 0 < a)
    (hda : (p - 1) ∣ a) (hb : 2 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (V = 0 → Even c ∧ (p - 1) ∣ c) ∧ (0 < V → ¬ (p - 1) ∣ c) := by
  have hc0 : 0 < c := by nlinarith
  constructor
  · intro hV
    subst hV
    have hSa : ¬ p ∣ ∑ k ∈ Icc 1 n, k ^ a := by
      intro h
      have h1 : p ^ 1 ∣ ∑ k ∈ Icc 1 n, k ^ a := by simpa using h
      have := ga_dvd p n a N 0 m 1 ha0 hN hNm h1 (by omega)
      rw [hNm] at this
      exact cap_even_div p m a 0 hp hp2 hm ha0 hda (by simpa using this)
    have hSc : ¬ p ∣ ∑ k ∈ Icc 1 n, k ^ c := by
      rw [← heq]; intro h; exact hSa (hp.dvd_of_dvd_pow h)
    have hQc : ¬ (p : ℤ) ∣ ∑ k ∈ range N, (k : ℤ) ^ c := by
      intro h
      exact hSc (by simpa using ea_d_up p n c N 0 m 1 hc0 hN hNm (by simpa using h) (by omega))
    have hNp : N = p * m := by rw [hNm]; ring
    refine ⟨?_, ?_⟩
    · rcases Nat.even_or_odd c with he | ho
      · exact he
      · exfalso
        obtain ⟨z, hz⟩ := dp_symdiv N c ho
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have h2 : (p : ℤ) ∣ 2 * ∑ k ∈ range N, (k : ℤ) ^ c := by
          rw [hz, hNp]; push_cast; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _
        rcases hpz.dvd_or_dvd h2 with h | h
        · have : p ∣ 2 := by exact_mod_cast h
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
          exact hp2 this
        · exact hQc h
    · by_contra hd
      apply hQc
      rw [hNp]
      exact ea_nz p m c hp hc0 hd
  · intro hV hd
    have hA0 := ga_lvl0 p m a V hp hp2 ha0
    rw [← hNm] at hA0
    have hSa : p ^ V ∣ ∑ k ∈ Icc 1 n, k ^ a :=
      ea_d_up p n a N V m V ha0 hN hNm hA0 (by nlinarith)
    have hSc : p ^ (V + 1) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
      rw [← heq]
      have : p ^ (V * b) ∣ (∑ k ∈ Icc 1 n, k ^ a) ^ b := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hSa b
      exact (pow_dvd_pow p (by nlinarith)).trans this
    have hQ := ga_dvd p n c N V m (V + 1) hc0 hN hNm hSc (by nlinarith)
    rw [hNm] at hQ
    exact cap_even_div p m c V hp hp2 hm hc0 hd hQ

lemma ea_odd_low (p m c V x : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : Odd c) (hc5 : 5 ≤ c)
    (hx : p ^ x ∣ c) :
    (p : ℤ) ^ (2 * V + 1 + x) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  set N := p ^ (V + 1) * m with hNm
  have hpN : p ∣ N := hNm ▸ (dvd_pow_self p (Nat.succ_ne_zero V)).trans (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := sym_odd p x N c hp hp2 hc hc5 hx hpN
  have h0 := ga_lvl0 p m (c - 1) V hp hp2 (by omega)
  rw [← hNm] at h0
  have hNz : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by
    rw [hNm]; push_cast; exact Dvd.dvd.mul_right dvd_rfl _
  have hxz : (p : ℤ) ^ x ∣ (c : ℤ) := by
    have := Int.natCast_dvd_natCast.mpr hx; push_cast at this; exact this
  have h4 : (p : ℤ) ^ (2 * V + 1 + x) ∣ 4 * ∑ k ∈ range N, (k : ℤ) ^ c := by
    rw [hy]
    apply dvd_add
    · rw [show 2 * V + 1 + x = x + (V + 1) + V by ring, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (Dvd.dvd.mul_left hxz 2) hNz) h0
    · apply Dvd.dvd.mul_right
      rw [show 2 * V + 1 + x = x + (2 * V + 1) by ring, pow_add]
      apply mul_dvd_mul_left
      exact (pow_dvd_pow _ (by omega : 2 * V + 1 ≤ (V + 1) * 2)).trans
        (pow_mul (p : ℤ) (V + 1) 2 ▸ pow_dvd_pow_of_dvd hNz 2)
  have h4p : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have h' : p ∣ 2 ^ 2 := by norm_num; exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
  exact (c2_cop p hp 4 h4p _).dvd_of_dvd_mul_left h4

lemma ea_s_ar1 (b V x : ℕ) (hb : 4 ≤ b) (h : V * b < 2 * V + 1 + (x + 1)) :
    (b - 2) * V - 1 ≤ x := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  have e1 : V * (b' + 4) = V * b' + 4 * V := by ring
  have e2 : (b' + 4 - 2) * V = V * b' + 2 * V := by
    rw [show b' + 4 - 2 = b' + 2 by omega]; ring
  rw [e2]; rw [e1] at h
  generalize V * b' = t at *
  omega

lemma ea_s_ar2 (b V : ℕ) (hb : 4 ≤ b) : V * b + 1 ≤ 2 * V + 1 + (b - 2) * V := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  have e1 : V * (b' + 4) = V * b' + 4 * V := by ring
  have e2 : (b' + 4 - 2) * V = V * b' + 2 * V := by
    rw [show b' + 4 - 2 = b' + 2 by omega]; ring
  rw [e2, e1]
  omega

lemma ea_s_ar3 (b V x : ℕ) (hb : 4 ≤ b) (h : V * b < V + x + 2) :
    (b - 1) * V - 1 ≤ x := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  have e1 : V * (b' + 4) = V * b' + 4 * V := by ring
  have e2 : (b' + 4 - 1) * V = V * b' + 3 * V := by
    rw [show b' + 4 - 1 = b' + 3 by omega]; ring
  rw [e2]; rw [e1] at h
  generalize V * b' = t at *
  omega

lemma ea_s_ar4 (b V s : ℕ) (hb : 4 ≤ b) (h : V * b < 2 * V + 1 + (s + 2)) :
    (b - 2) * V - 2 ≤ s := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  have e1 : V * (b' + 4) = V * b' + 4 * V := by ring
  have e2 : (b' + 4 - 2) * V = V * b' + 2 * V := by
    rw [show b' + 4 - 2 = b' + 2 by omega]; ring
  rw [e2]; rw [e1] at h
  generalize V * b' = t at *
  omega

theorem ea_sq_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 0 < a)
    (hda : (p - 1) ∣ a) (hb : 4 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m) (hV : 0 < V)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (Odd c → (p - 1) ∣ (c - 1) → p ^ ((b - 2) * V - 1) ∣ c ∧ ¬ p ^ ((b - 2) * V) ∣ c) ∧
    (Even c → c % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) →
      p ^ ((b - 1) * V - 1) ∣ c) ∧
    (Odd c → (c - 1) % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) →
      p ^ ((b - 2) * V - 2) ∣ c * (c - 1)) := by
  have hab : 4 ≤ a * b := by nlinarith
  have hc5 : 5 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have hcb : b < c := by nlinarith
  have hA0 := ga_lvl0 p m a V hp hp2 ha0
  rw [← hNm] at hA0
  have hSa : p ^ V ∣ ∑ k ∈ Icc 1 n, k ^ a :=
    ea_d_up p n a N V m V ha0 hN hNm hA0 (by nlinarith)
  have hSa' : ¬ p ^ (V + 1) ∣ ∑ k ∈ Icc 1 n, k ^ a := by
    intro h
    have := ga_dvd p n a N V m (V + 1) ha0 hN hNm h (by nlinarith)
    rw [hNm] at this
    exact cap_even_div p m a V hp hp2 hm ha0 hda this
  obtain ⟨s, hs⟩ := hSa
  have hps : ¬ p ∣ s := by
    intro h; apply hSa'; rw [hs, pow_succ]; exact mul_dvd_mul_left _ h
  have hSc : p ^ (V * b) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq, hs, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
  have hSc' : ¬ p ^ (V * b + 1) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq, hs, mul_pow, ← pow_mul, pow_succ]
    intro h
    have := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp h
    exact hps (hp.dvd_of_dvd_pow this)
  have hle1 : V * b + 1 ≤ (V + 1) * c := by nlinarith [Nat.mul_le_mul_left (V + 1) hcb]
  have hD := ga_dvd p n c N V m (V * b) hc0 hN hNm hSc (by omega)
  have hU : ¬ (p : ℤ) ^ (V * b + 1) ∣ ∑ k ∈ range N, (k : ℤ) ^ c :=
    fun h => hSc' (ea_d_up p n c N V m _ hc0 hN hNm h hle1)
  rw [hNm] at hD hU
  have kill : ∀ E : ℕ, E ≤ V * b →
      ¬ (p : ℤ) ^ E ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c → False :=
    fun E hE hn => hn ((pow_dvd_pow (p : ℤ) hE).trans hD)
  refine ⟨fun hco hd => ?_, fun hce hr hreg => ?_, fun hco hr hreg => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
    have h1 : V * b < 2 * V + 1 + (x + 1) := by
      by_contra h
      exact kill _ (by omega) (cap_odd_div p m c V x hp hp2 hm hco hc5 hd hx hx')
    refine ⟨(pow_dvd_pow p (ea_s_ar1 b V x hb h1)).trans hx, fun h => ?_⟩
    exact hU ((pow_dvd_pow (p : ℤ) (ea_s_ar2 b V hb)).trans
      (ea_odd_low p m c V ((b - 2) * V) hp hp2 hco hc5 h))
  · have hp3 : p ≠ 3 := by
      rintro rfl
      obtain ⟨j, hj⟩ := hce
      omega
    have hp5 := five_le p hp hp2 hp3
    obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
    have h1 : V * b < V + x + 2 := by
      by_contra h
      exact kill _ (by omega)
        (cap_even_reg p m c V x hp hp5 hm hce (by omega) hr (cast_reg p _ hreg) hx hx')
    exact (pow_dvd_pow p (ea_s_ar3 b V x hb h1)).trans hx
  · have hp3 : p ≠ 3 := by
      rintro rfl
      obtain ⟨j, hj⟩ := hco
      omega
    have hp5 := five_le p hp hp2 hp3
    obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
    obtain ⟨u, hu, hu'⟩ := c2_exact p (c - 1) hp (by omega)
    have hxu : p ^ (x + u) ∣ c * (c - 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        rw [Nat.zero_add]
        exact dvd_mul_of_dvd_right hu c
      rcases Nat.eq_zero_or_pos u with h1 | h1
      · subst h1
        rw [Nat.add_zero]
        exact dvd_mul_of_dvd_left hx _
      exfalso
      have hpc : p ∣ c := (dvd_pow_self p h0.ne').trans hx
      have hpc1 : p ∣ c - 1 := (dvd_pow_self p h1.ne').trans hu
      have h1' : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
      rw [show c - (c - 1) = 1 by omega] at h1'
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1')
    have h1 : V * b < 2 * V + 1 + (x + u + 2) := by
      by_contra h
      exact kill _ (by omega)
        (cap_odd_reg p m c V x u hp hp5 hm hco hc5 hr (cast_reg p _ hreg) hx hx' hu hu')
    exact (pow_dvd_pow p (ea_s_ar4 b V (x + u) hb h1)).trans hxu

/-- Second-order step for the irregular class: at a prime p ≥ 5 of n(n+1) with (p-1) not dividing a,
an irregular pair forces the second-order condition (the sibling reduction's exact leftover). -/
theorem ea_irr_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ha0 : 0 < a)
    (hna : ¬ (p - 1) ∣ a) (hb : 4 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (Even c → c % (p - 1) ≠ 0 → p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) →
      p ^ 3 ∣ ∑ k ∈ range p, k ^ c) ∧
    (Odd c → (c - 1) % (p - 1) ≠ 0 → p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) →
      p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∨ p ^ (b - 3) ∣ c) := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 4 ≤ a * b := by nlinarith
  have hD := ea_left p n a b c N V m hp hp2 ha0 hna (by omega) hc hN hNm heq
  have hbV : V + 3 ≤ b * (V + 1) := by nlinarith
  refine ⟨fun hce hr hirr => ?_, fun hco hr hirr => ?_⟩
  · by_contra h3
    exact cap_even_sec p m c V hp hp5 hm hce (by omega)
      (s2_nd2 p c hp hp5 (by omega) (cast_irr p _ hirr)) (cast_reg3 p c h3)
      ((pow_dvd_pow (p : ℤ) hbV).trans hD)
  · by_contra hcon
    push Not at hcon
    obtain ⟨h3, hb3⟩ := hcon
    obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
    have hd := s2_nd2 p (c - 1) hp hp5 (by omega) (cast_irr p _ hirr)
    rw [show c - 1 - 2 = c - 3 by omega] at hd
    have hxb : x < b - 3 := by
      by_contra hle
      exact hb3 ((pow_dvd_pow p (by omega)).trans hx)
    have hE : x + 2 * V + 4 ≤ b * (V + 1) := by
      have h5 : x + 4 ≤ b := by omega
      have h6 : 2 * V ≤ b * V := Nat.mul_le_mul_right V (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact cap_odd_sec p m c V x hp hp5 hm hco (by omega) hd (cast_reg3 p (c - 1) h3) hx hx'
      ((pow_dvd_pow (p : ℤ) hE).trans hD)

/-- Kummer lower bound: if (p-1) does not divide t and p^u divides t, then p^(u+1) divides Q_t(p). -/
lemma ea_kl (p u t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 1 ≤ t) (hr : t % (p - 1) ≠ 0)
    (hu : p ^ u ∣ t) :
    (p : ℤ) ^ (u + 1) ∣ ∑ k ∈ range p, (k : ℤ) ^ t := by
  have hrlt : t % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
  obtain ⟨g, hg, hgr⟩ := km_gen p (t % (p - 1)) hp hr hrlt
  have hgt : ¬ (p : ℤ) ∣ (g : ℤ) ^ t - 1 := by
    intro h
    apply hgr
    have := Fact.mk hp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
    push_cast at h ⊢
    have hg0 : (g : ZMod p) ≠ 0 := fun h0 => hg ((CharP.cast_eq_zero_iff (ZMod p) p g).mp h0)
    rw [← Nat.div_add_mod t (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hg0, one_pow,
      one_mul] at h
    exact h
  obtain ⟨Z, hZ⟩ := km_step p u t g hp hp5 ht hu hg
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply hpZ.pow_dvd_of_dvd_mul_left (u + 1) hgt
  rw [hZ]
  have htp : (p : ℤ) ^ (u + 1) ∣ (t : ℤ) * p := by
    obtain ⟨s, hs⟩ := hu
    rw [hs, pow_succ]
    push_cast
    exact mul_dvd_mul_right (dvd_mul_right _ _) _
  exact dvd_add (Dvd.dvd.mul_right htp _) (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

lemma ea_ua (p u a : ℕ) (hp : p.Prime) (ha0 : 0 < a) (hu : p ^ u ∣ a) : u + 1 ≤ a := by
  have h1 := Nat.le_of_dvd ha0 hu
  have h2 : u < p ^ u := Nat.lt_pow_self hp.one_lt
  omega

lemma ea_low_u (p m a V u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hae : Even a) (ha2 : 2 ≤ a)
    (hna : ¬ (p - 1) ∣ a) (hu : p ^ u ∣ a) :
    (p : ℤ) ^ (V + 1 + u) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ a := by
  obtain ⟨x, hx⟩ := level_deep p u m a V hp hp5 hae ha2 hu
  rw [hx]
  have hK := ea_kl p u a hp hp5 (by omega) (fun h => hna (Nat.dvd_of_mod_eq_zero h)) hu
  apply dvd_add
  · rw [show V + 1 + u = V + (u + 1) by ring, pow_add]
    exact mul_dvd_mul (Dvd.dvd.mul_right dvd_rfl _) hK
  · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _

lemma ea_lowS_u (p n a N V m u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hae : Even a) (ha2 : 2 ≤ a)
    (hna : ¬ (p - 1) ∣ a) (hu : p ^ u ∣ a) (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m) :
    p ^ (V + 1 + u) ∣ ∑ k ∈ Icc 1 n, k ^ a := by
  have hL := ea_low_u p m a V u hp hp5 hae ha2 hna hu
  rw [← hNm] at hL
  have hZ : (p : ℤ) ^ (V + 1 + u) ∣ ∑ k ∈ Icc 1 n, (k : ℤ) ^ a := by
    rw [c2_icc a (by omega) n]
    rcases hN with h | h
    · subst h
      rw [Finset.sum_range_succ]
      apply dvd_add hL
      have h1 : (p : ℤ) ^ (V + 1) ∣ (N : ℤ) := by
        rw [hNm]; push_cast; exact Dvd.dvd.mul_right dvd_rfl _
      have h2 := pow_dvd_pow_of_dvd h1 a
      rw [← pow_mul] at h2
      have hua := ea_ua p u a hp (by omega) hu
      exact (pow_dvd_pow (p : ℤ) (show V + 1 + u ≤ (V + 1) * a by nlinarith)).trans h2
    · rw [← h]; exact hL
  have : ((p ^ (V + 1 + u) : ℕ) : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) := by
    push_cast; exact hZ
  exact Int.natCast_dvd_natCast.mp this

lemma ea_left_u (p n a b c N V m u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hae : Even a) (ha2 : 2 ≤ a)
    (hna : ¬ (p - 1) ∣ a) (hu : p ^ u ∣ a)
    (hb : 1 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1) (hNm : N = p ^ (V + 1) * m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (p : ℤ) ^ (b * (V + 1 + u)) ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c := by
  have hA := ea_lowS_u p n a N V m u hp hp5 hae ha2 hna hu hN hNm
  have hS : p ^ (b * (V + 1 + u)) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
    rw [← heq, mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hA b
  have hua := ea_ua p u a hp (by omega) hu
  have h1 : V + 1 + u ≤ (V + 1) * a := by nlinarith
  have h2 : b * (V + 1 + u) ≤ b * ((V + 1) * a) := Nat.mul_le_mul_left b h1
  have h3 : (V + 1) * (a * b) ≤ (V + 1) * c := Nat.mul_le_mul_left (V + 1) hc.le
  have hE : b * (V + 1 + u) ≤ (V + 1) * c := by
    have e : b * ((V + 1) * a) = (V + 1) * (a * b) := by ring
    omega
  rw [← hNm]
  exact ga_dvd p n c N V m _ (by omega) hN hNm hS hE

lemma ea_exact_w (p n N V m : ℕ) (hp : p.Prime) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m) :
    p ^ (V + 1) ∣ n * (n + 1) ∧ ¬ p ^ (V + 1 + 1) ∣ n * (n + 1) := by
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hpN : p ∣ N := by rw [hNm]; exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
  obtain ⟨M, hM, hpM⟩ : ∃ M, n * (n + 1) = N * M ∧ ¬ p ∣ M := by
    rcases hN with h | h
    · refine ⟨n + 1, by rw [h], fun h' => ?_⟩
      rw [h] at hpN
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpN h'))
    · refine ⟨n, by rw [h, mul_comm], fun h' => ?_⟩
      rw [h] at hpN
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h' hpN))
  rw [hM, hNm]
  refine ⟨Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl m) M, fun h => ?_⟩
  rw [pow_succ, mul_assoc] at h
  have h2 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (V + 1))).mp h
  rcases hp.dvd_mul.mp h2 with h3 | h3
  · exact hm h3
  · exact hpM h3

lemma ea_arith3 (b V u x : ℕ) (hb : 1 ≤ b) (hs : x < (b - 1) * (V + 1) + b * u) :
    V + x + 2 ≤ b * (V + 1 + u) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show b' + 1 - 1 = b' by omega] at hs
  have e : (b' + 1) * (V + 1 + u) = b' * (V + 1) + (b' + 1) * u + (V + 1) := by ring
  omega

/-- Deep step at a prime p ≥ 5 of n(n+1) with (p-1) not dividing a: the left side carries
p^(b(V+1+u)) where p^u divides a, which forces the stated powers of p into c or c(c-1). -/
theorem ea_deep_core (p n a b c N V m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ha0 : 0 < a)
    (hna : ¬ (p - 1) ∣ a) (hb : 4 ≤ b) (hc : a * b < c) (hN : N = n ∨ N = n + 1)
    (hNm : N = p ^ (V + 1) * m) (hm : ¬ p ∣ m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c)
    (hregE : Even c → c % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)))
    (hregO : Odd c → (c - 1) % (p - 1) ≠ 0 →
      ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)))
    (hae : Even a) (ha2 : 2 ≤ a) (u : ℕ) (hu : p ^ u ∣ a) :
    (Even c → p ^ ((b - 1) * (V + 1) + b * u) ∣ c) ∧
    (Odd c → (p - 1) ∣ (c - 1) → p ^ (b * (V + 1 + u) - 2 * (V + 1) + 1) ∣ c) ∧
    (Odd c → ¬ (p - 1) ∣ (c - 1) → p ^ (b * (V + 1 + u) - 2 * (V + 1)) ∣ c * (c - 1)) := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 8 ≤ a * b := by nlinarith
  have hD := ea_left_u p n a b c N V m u hp hp5 hae ha2 hna hu (by omega) hc hN hNm heq
  obtain ⟨x, hx, hx'⟩ := c2_exact p c hp (by omega)
  obtain ⟨y, hy, hy'⟩ := c2_exact p (c - 1) hp (by omega)
  have kill : ∀ E : ℕ, E ≤ b * (V + 1 + u) →
      ¬ (p : ℤ) ^ E ∣ ∑ k ∈ range (p ^ (V + 1) * m), (k : ℤ) ^ c → False :=
    fun E hE hn => hn ((pow_dvd_pow (p : ℤ) hE).trans hD)
  have hT : 2 * (V + 1) ≤ b * (V + 1 + u) := by nlinarith
  refine ⟨fun hce => ?_, fun hco hd => ?_, fun hco hd => ?_⟩
  · have hr : c % (p - 1) ≠ 0 := by
      intro hr
      exact kill (V + 1) (by nlinarith)
        (cap_even_div p m c V hp hp2 hm (by omega) (Nat.dvd_of_mod_eq_zero hr))
    by_contra hcon
    have hlt : x < (b - 1) * (V + 1) + b * u := by
      by_contra hle
      exact hcon ((pow_dvd_pow p (by omega)).trans hx)
    exact kill (V + x + 2) (ea_arith3 b V u x (by omega) hlt)
      (cap_even_reg p m c V x hp hp5 hm hce (by omega) hr (cast_reg p _ (hregE hce hr)) hx hx')
  · by_contra hcon
    have hlt : x < b * (V + 1 + u) - 2 * (V + 1) + 1 := by
      by_contra hle
      exact hcon ((pow_dvd_pow p (by omega)).trans hx)
    exact kill (2 * V + 1 + (x + 1)) (by omega)
      (cap_odd_div p m c V x hp hp2 hm hco (by omega) hd hx hx')
  · have hxu : p ^ (x + y) ∣ c * (c - 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        rw [Nat.zero_add]
        exact dvd_mul_of_dvd_right hy c
      rcases Nat.eq_zero_or_pos y with h1 | h1
      · subst h1
        rw [Nat.add_zero]
        exact dvd_mul_of_dvd_left hx _
      exfalso
      have hpc : p ∣ c := (dvd_pow_self p h0.ne').trans hx
      have hpc1 : p ∣ c - 1 := (dvd_pow_self p h1.ne').trans hy
      have h1' : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
      rw [show c - (c - 1) = 1 by omega] at h1'
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1')
    have hr : (c - 1) % (p - 1) ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    by_contra hcon
    have hlt : x + y < b * (V + 1 + u) - 2 * (V + 1) := by
      by_contra hle
      exact hcon ((pow_dvd_pow p (by omega)).trans hxu)
    exact kill (2 * V + 1 + (x + y + 2)) (by omega)
      (cap_odd_reg p m c V x y hp hp5 hm hco (by omega) hr (cast_reg p _ (hregO hco hr))
        hx hx' hy hy')

lemma ea_u_mod (p n t N m : ℕ) (hp : p.Prime) (ht : 0 < t) (hd : (p - 1) ∣ t)
    (hN : N = n ∨ N = n + 1) (hNm : N = p * m) :
    ∃ y : ℤ, ((∑ k ∈ Icc 1 n, k ^ t : ℕ) : ℤ) = -(m : ℤ) + p * y := by
  obtain ⟨x, hx⟩ := base p m t hp ht hd
  rw [← hNm] at hx
  have hcast : ((∑ k ∈ Icc 1 n, k ^ t : ℕ) : ℤ) = ∑ k ∈ range (n + 1), (k : ℤ) ^ t := by
    rw [← c2_icc t ht n]; push_cast; rfl
  rcases hN with h | h
  · subst h
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    refine ⟨x + m * (N : ℤ) ^ t', ?_⟩
    rw [hcast, Finset.sum_range_succ, hx]
    have hNz : (N : ℤ) = p * m := by exact_mod_cast hNm
    rw [pow_succ]
    nth_rewrite 2 [hNz]
    ring
  · subst h
    exact ⟨x, by rw [hcast, hx]⟩

/-- Unit class, modulo p: if (p-1) divides a and c and N = p m (N = n or n + 1), a solution forces
(-m)^b = -m modulo p. -/
theorem ea_unit_core (p n a b c N m : ℕ) (hp : p.Prime) (ha0 : 0 < a) (hda : (p - 1) ∣ a)
    (hc0 : 0 < c) (hdc : (p - 1) ∣ c) (hN : N = n ∨ N = n + 1) (hNm : N = p * m)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (p : ℤ) ∣ (-(m : ℤ)) ^ b + (m : ℤ) := by
  obtain ⟨y, hy⟩ := ea_u_mod p n a N m hp ha0 hda hN hNm
  obtain ⟨z, hz⟩ := ea_u_mod p n c N m hp hc0 hdc hN hNm
  have hZ : ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) ^ b = ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) := by
    exact_mod_cast heq
  rw [hy, hz] at hZ
  have h1 : (p : ℤ) ∣ (-(m : ℤ) + p * y) ^ b - (-(m : ℤ)) ^ b :=
    (Dvd.intro y (by ring)).trans (sub_dvd_pow_sub_pow _ _ b)
  rw [hZ] at h1
  have h2 : (-(m : ℤ)) ^ b + (m : ℤ) = p * z - (-(m : ℤ) + p * z - (-(m : ℤ)) ^ b) := by ring
  rw [h2]
  exact dvd_sub (Dvd.intro z rfl) h1

/-- Even a: a solution lies in one of four explicit classes (the four hypotheses of the reduction). -/
theorem even_a_core (a b c n : ℕ) (hn : 5 ≤ n) (hae : Even a) (ha2 : 2 ≤ a) (hb : 4 ≤ b)
    (hc : a * b < c)
    (heq : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n * (n + 1) →
        (p - 1) ∣ a ∧ (p - 1) ∣ c ∧ ¬ p ^ 2 ∣ n * (n + 1) ∧
        ∀ m : ℕ, n = p * m ∨ n + 1 = p * m → (p : ℤ) ∣ (-(m : ℤ)) ^ b + (m : ℤ)) ∨
    ((∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n * (n + 1) → (p - 1) ∣ a) ∧
        (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n * (n + 1)) ∧
        ∀ p w : ℕ, p.Prime → p ≠ 2 → 2 ≤ w → p ^ w ∣ n * (n + 1) → ¬ p ^ (w + 1) ∣ n * (n + 1) →
          ¬ (p - 1) ∣ c ∧
          (Odd c → (p - 1) ∣ (c - 1) →
            p ^ ((b - 2) * (w - 1) - 1) ∣ c ∧ ¬ p ^ ((b - 2) * (w - 1)) ∣ c) ∧
          (Even c → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) →
            p ^ ((b - 1) * (w - 1) - 1) ∣ c) ∧
          (Odd c → (c - 1) % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) →
            p ^ ((b - 2) * (w - 1) - 2) ∣ c * (c - 1))) ∨
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧
        ((Even c ∧ c % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) ∧
            p ^ 3 ∣ ∑ k ∈ range p, k ^ c) ∨
         (Odd c ∧ (c - 1) % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) ∧
            (p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∨ p ^ (b - 3) ∣ c)))) ∨
    ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧ ¬ (p - 1) ∣ a) ∧ ∀ p w u : ℕ, p.Prime → 5 ≤ p → 1 ≤ w → p ^ w ∣ n * (n + 1) → ¬ p ^ (w + 1) ∣ n * (n + 1) → p ^ u ∣ a → ¬ p ^ (u + 1) ∣ a → ¬ (p - 1) ∣ a → ((Even c ∧ p ^ ((b - 1) * w + b * u) ∣ c) ∨ (Odd c ∧ (p - 1) ∣ (c - 1) ∧ p ^ (b * (w + u) - 2 * w + 1) ∣ c) ∨ (Odd c ∧ ¬ (p - 1) ∣ (c - 1) ∧ p ^ (b * (w + u) - 2 * w) ∣ c * (c - 1)))) := by
  by_cases hR : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n * (n + 1) → (p - 1) ∣ a
  · have hall : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n * (n + 1) → (p - 1) ∣ a := by
      intro p hp hp2 hpn
      by_cases hp3 : p = 3
      · subst hp3
        obtain ⟨j, hj⟩ := hae
        exact ⟨j, by omega⟩
      · exact hR p hp (five_le p hp hp2 hp3) hpn
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n * (n + 1)
    · right; left
      refine ⟨hR, hsq, ?_⟩
      intro p w hp hp2 hw hpw hnpw
      obtain ⟨N, V, m, hN, hNm, hm, hV⟩ := c2_split p w n (by omega) hp (by omega) hpw
      have hVw : V + 1 = w := by
        by_contra hne
        apply hnpw
        have h1 : p ^ (w + 1) ∣ N := by
          rw [hNm]
          exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) m
        rcases hN with h | h
        · rw [← h]; exact Dvd.dvd.mul_right h1 _
        · rw [← h]; exact Dvd.dvd.mul_left h1 _
      have hpn : p ∣ n * (n + 1) := (dvd_pow_self p (by omega)).trans hpw
      have hda := hall p hp hp2 hpn
      have hnd := (ea_div_core p n a b c N V m hp hp2 (by omega) hda (by omega) hc hN
        hNm hm heq).2 (by omega)
      have h := ea_sq_core p n a b c N V m hp hp2 (by omega) hda hb hc hN hNm hm (by omega) heq
      have e : w - 1 = V := by omega
      rw [e]
      exact ⟨hnd, h.1, fun hce hreg => h.2.1 hce (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)) hreg,
        h.2.2⟩
    · left
      intro p hp hp2 hpn
      obtain ⟨N, V, m, hN, hNm, hm, _⟩ := c2_split p 1 n (by omega) hp (by omega)
        (by simpa using hpn)
      have hnsq : ¬ p ^ 2 ∣ n * (n + 1) := fun h => hsq ⟨p, hp, hp2, h⟩
      have hV0 : V = 0 := by
        by_contra hV
        apply hnsq
        have h1 : p ^ 2 ∣ N := by
          rw [hNm]
          exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) m
        rcases hN with h | h
        · rw [← h]; exact Dvd.dvd.mul_right h1 _
        · rw [← h]; exact Dvd.dvd.mul_left h1 _
      have h := (ea_div_core p n a b c N V m hp hp2 (by omega) (hall p hp hp2 hpn) (by omega) hc
        hN hNm hm heq).1 hV0
      refine ⟨hall p hp hp2 hpn, h.2, hnsq, fun m' hm' => ?_⟩
      have hc0 : 0 < c := by omega
      rcases hm' with h1 | h1
      · exact ea_unit_core p n a b c n m' hp (by omega) (hall p hp hp2 hpn) hc0 h.2 (Or.inl rfl) h1
            heq
      · exact ea_unit_core p n a b c (n + 1) m' hp (by omega) (hall p hp hp2 hpn) hc0 h.2
            (Or.inr rfl) h1 heq
  · push Not at hR
    obtain ⟨p, hp, hp5, hpn, hna⟩ := hR
    right; right
    by_cases h3 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧
        ((Even c ∧ c % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ (c % (p - 1)) ∧
            p ^ 3 ∣ ∑ k ∈ range p, k ^ c) ∨
         (Odd c ∧ (c - 1) % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ range p, k ^ ((c - 1) % (p - 1)) ∧
            (p ^ 3 ∣ ∑ k ∈ range p, k ^ (c - 1) ∨ p ^ (b - 3) ∣ c)))
    · left; exact h3
    · right
      refine ⟨⟨p, hp, hp5, hpn, hna⟩, ?_⟩
      intro q w u hq hq5 hw hqw hnqw hu _ hqa
      obtain ⟨N, V, m, hN, hNm, hm, _⟩ := c2_split q w n (by omega) hq (by omega) hqw
      have hVw : V + 1 = w := by
        by_contra hne
        apply hnqw
        have h1 : q ^ (w + 1) ∣ N := by
          rw [hNm]
          exact Dvd.dvd.mul_right (pow_dvd_pow q (by omega)) m
        rcases hN with h | h
        · rw [← h]; exact Dvd.dvd.mul_right h1 _
        · rw [← h]; exact Dvd.dvd.mul_left h1 _
      have hqn : q ∣ n * (n + 1) := (dvd_pow_self q (by omega)).trans hqw
      have hI := ea_irr_core q n a b c N V m hq hq5 (by omega) hqa hb hc hN hNm hm heq
      have h := ea_deep_core q n a b c N V m hq hq5 (by omega) hqa hb hc hN hNm hm heq
        (fun he hr hd => h3 ⟨q, hq, hq5, hqn, Or.inl ⟨he, hr, hd, hI.1 he hr hd⟩⟩)
        (fun ho hr hd => h3 ⟨q, hq, hq5, hqn, Or.inr ⟨ho, hr, hd, hI.2 ho hr hd⟩⟩) hae ha2 u hu
      subst hVw
      rcases Nat.even_or_odd c with hce | hco
      · left
        exact ⟨hce, h.1 hce⟩
      · by_cases hd : (q - 1) ∣ (c - 1)
        · right; left
          exact ⟨hco, hd, h.2.1 hco hd⟩
        · right; right
          exact ⟨hco, hd, h.2.2 hco hd⟩

def H1 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Even a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n → ¬ 2 ^ (a + s + 2) ∣ n - 2 → (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n * (n + 1) → (p - 1) ∣ a ∧ (p - 1) ∣ c ∧ ¬ p ^ 2 ∣ n * (n + 1) ∧ ∀ m : ℕ, n = p * m ∨ n + 1 = p * m → (p : ℤ) ∣ (-(m : ℤ)) ^ b + (m : ℤ)) → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H2 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Even a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n → ¬ 2 ^ (a + s + 2) ∣ n - 2 → ((∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n * (n + 1) → (p - 1) ∣ a) ∧ (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n * (n + 1)) ∧ ∀ p w : ℕ, p.Prime → p ≠ 2 → 2 ≤ w → p ^ w ∣ n * (n + 1) → ¬ p ^ (w + 1) ∣ n * (n + 1) → ¬ (p - 1) ∣ c ∧ (Odd c → (p - 1) ∣ (c - 1) → p ^ ((b - 2) * (w - 1) - 1) ∣ c ∧ ¬ p ^ ((b - 2) * (w - 1)) ∣ c) ∧ (Even c → ¬ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (c % (p - 1)) → p ^ ((b - 1) * (w - 1) - 1) ∣ c) ∧ (Odd c → (c - 1) % (p - 1) ≠ 0 → ¬ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((c - 1) % (p - 1)) → p ^ ((b - 2) * (w - 1) - 2) ∣ c * (c - 1))) → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H3 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Even a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n → ¬ 2 ^ (a + s + 2) ∣ n - 2 → (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧ ((Even c ∧ c % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (c % (p - 1)) ∧ p ^ 3 ∣ ∑ k ∈ Finset.range p, k ^ c) ∨ (Odd c ∧ (c - 1) % (p - 1) ≠ 0 ∧ p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ ((c - 1) % (p - 1)) ∧ (p ^ 3 ∣ ∑ k ∈ Finset.range p, k ^ (c - 1) ∨ p ^ (b - 3) ∣ c)))) → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H4 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Even a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n → ¬ 2 ^ (a + s + 2) ∣ n - 2 → ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n * (n + 1) ∧ ¬ (p - 1) ∣ a) ∧ ∀ p w u : ℕ, p.Prime → 5 ≤ p → 1 ≤ w → p ^ w ∣ n * (n + 1) → ¬ p ^ (w + 1) ∣ n * (n + 1) → p ^ u ∣ a → ¬ p ^ (u + 1) ∣ a → ¬ (p - 1) ∣ a → ((Even c ∧ p ^ ((b - 1) * w + b * u) ∣ c) ∨ (Odd c ∧ (p - 1) ∣ (c - 1) ∧ p ^ (b * (w + u) - 2 * w + 1) ∣ c) ∨ (Odd c ∧ ¬ (p - 1) ∣ (c - 1) ∧ p ^ (b * (w + u) - 2 * w) ∣ c * (c - 1)))) → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_144208_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 a b c n s q ha hae hq hbq hb hc hcb hn hn5 h2adic
  intro heq
  rcases even_a_core a b c n (hn5) hae ha hb hc heq with h | h | h | h
  · exact h1 a b c n s q ha hae hq hbq hb hc hcb hn hn5 h2adic h heq
  · exact h2 a b c n s q ha hae hq hbq hb hc hcb hn hn5 h2adic h heq
  · exact h3 a b c n s q ha hae hq hbq hb hc hcb hn hn5 h2adic h heq
  · exact h4 a b c n s q ha hae hq hbq hb hc hcb hn hn5 h2adic h heq

end OMA.R_mo_144208_R1_H4_R1_H3_R1_H3_R1_H1_R1
