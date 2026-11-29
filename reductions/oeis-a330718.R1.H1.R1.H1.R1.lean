import OMAReductions.R_oeis_a330718_R1_H1_R1
import Mathlib

/-!
# Reduction oeis-a330718.R1.H1.R1.H1.R1

Target: step `H1` of `oeis-a330718.R1.H1.R1`: for a prime `p ≥ 5` with `p ∤ num B_{p-3}`,
`S(p^2) ≠ 0`, `v_p(S(p^2)) < 4`, `S(p^3) ≠ 0` and `v_p(S(p^3)) ≤ 0`, where
`S(N) = ∑_{k=1}^N (2^k - 2)/k`.

Proved here (new): the base congruences
  `S(p^2)/p ≡ B_{p-3}/12 (mod p)` and `S(p^3) ≡ B_{p-3}/12 (mod p)`,
from which the target follows (`v_p(B_{p-3}) ≤ 0` when `p ∤ num B_{p-3}`). Steps:
* `bc_id`: `p S(p^2) = S(p) + p P + E1` (exact; `P` = terms with `p ∤ k`, `E1` = the `(2^(pj) - 2^j)/j`).
* `bc_E1`: `E1 ≡ 2pq + 2p^2q^2 (mod p^3)`, `q = q_p(2) = (2^(p-1) - 1)/p`.
* `bc_P`: `P ≡ G1 + 2p G2 - 2p H (mod p^2)` (`k = r + pt`, first order in `p`).
* `bc_Sp`: `S(p) = G1 - 2H + 2q` (exact); `bc_vs`: `v_p(B_{p-3}) ≥ 0` (von Staudt–Clausen, Mathlib).
* `bc_L5`: `p S(p^3) ≡ S(p^2) (mod p^2)`.
Here `G1 = ∑_{r<p} 2^r/r`, `G2 = ∑_{r<p} 2^r/r^2`, `H = ∑_{r<p} 1/r`.

Hypotheses (classical congruences, each about sums of `p - 1` terms, so strictly easier than the
target, which is about `p^2` and `p^3` terms):
* `H1` (Glaisher, Quart. J. Math. 31 (1900); Z.-H. Sun, Discrete Appl. Math. 105 (2000), Thm 5.1(a)):
  `H ≡ -p^2 B_{p-3}/3 (mod p^3)`.
* `H2` (Z.-H. Sun, J. Number Theory 128 (2008), Thm 4.1(i)): `G1 ≡ -2q - 7p^2 B_{p-3}/12 (mod p^3)`.
* `H3` (Granville, The square of the Fermat quotient, Integers 4 (2004) #A22, eq. (2)): `G2 ≡ -q^2 (mod p)`.
Tested: all three hold exactly for every prime `5 ≤ p < 4000` (`hyp.py` on the research branch);
the assembled congruence `S(p^2)/p ≡ B_{p-3}/12` was checked directly for `5 ≤ p ≤ 211`.
-/

namespace OMA.R_oeis_a330718_R1_H1_R1_H1_R1

theorem cg_add {p : ℕ} [Fact p.Prime] {m : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ m ≤ padicValRat p y) : x + y = 0 ∨ m ≤ padicValRat p (x + y) := by
  rcases hx with hx | hx
  · subst hx; simpa using hy
  rcases hy with hy | hy
  · subst hy; simpa using Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy))

theorem cg_neg {p : ℕ} [Fact p.Prime] {m : ℤ} {x : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x) :
    -x = 0 ∨ m ≤ padicValRat p (-x) := by
  rcases hx with hx | hx
  · left; simp [hx]
  · right; rwa [padicValRat.neg]

theorem cg_sub {p : ℕ} [Fact p.Prime] {m : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ m ≤ padicValRat p y) : x - y = 0 ∨ m ≤ padicValRat p (x - y) := by
  rw [sub_eq_add_neg]; exact cg_add hx (cg_neg hy)

theorem cg_mul {p : ℕ} [Fact p.Prime] {m n : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ n ≤ padicValRat p y) : x * y = 0 ∨ m + n ≤ padicValRat p (x * y) := by
  rcases hx with hx | hx
  · left; simp [hx]
  rcases hy with hy | hy
  · left; simp [hy]
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right; rw [padicValRat.mul hx0 hy0]; omega

theorem cg_mono {p : ℕ} {m n : ℤ} {x : ℚ} (h : x = 0 ∨ m ≤ padicValRat p x) (hnm : n ≤ m) :
    x = 0 ∨ n ≤ padicValRat p x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem cg_ppow {p : ℕ} [hp : Fact p.Prime] (k : ℤ) :
    ((p : ℚ) ^ k) = 0 ∨ k ≤ padicValRat p ((p : ℚ) ^ k) := by
  right
  have h1 : 1 < p := hp.out.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [padicValRat.zpow, padicValRat.self h1]; simp

theorem cg_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : (n : ℚ) = 0 ∨ 0 ≤ padicValRat p (n : ℚ) := by
  right; rw [padicValRat.of_nat]; exact_mod_cast Nat.zero_le _

theorem cg_inv12 {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ((1 : ℚ) / 12) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / 12) := by
  right
  have h12 : padicValNat p 12 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have h' : p ∣ 2 ^ 2 * 3 := by norm_num; exact hd
    rcases (Nat.Prime.dvd_mul hp.out).mp h' with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  rw [one_div, padicValRat.inv]
  have : padicValRat p (12 : ℚ) = 0 := by
    have := padicValRat.of_nat (p := p) (n := 12); rw [show ((12 : ℕ) : ℚ) = 12 by norm_num] at this; rw [this, h12]; simp
  rw [this]; simp

theorem cg_val {p : ℕ} [Fact p.Prime] {x y : ℚ} (h : x - y = 0 ∨ 1 ≤ padicValRat p (x - y))
    (hy : y ≠ 0) (hv : padicValRat p y ≤ 0) : x ≠ 0 ∧ padicValRat p x = padicValRat p y := by
  rcases h with h | h
  · have : x = y := by linarith
    subst this; exact ⟨hy, rfl⟩
  have hx : x ≠ 0 := by
    intro hx; subst hx
    have : padicValRat p (0 - y) = padicValRat p y := by rw [zero_sub, padicValRat.neg]
    omega
  refine ⟨hx, le_antisymm ?_ ?_⟩
  · by_contra hc
    push Not at hc
    have e : y = x + -(x - y) := by ring
    have := padicValRat.min_le_padicValRat_add (p := p) (q := x) (r := -(x - y)) (by rw [← e]; exact hy)
    rw [← e, padicValRat.neg] at this
    have : min (padicValRat p x) (padicValRat p (x - y)) > padicValRat p y := lt_min hc (by omega)
    omega
  · have e : x = y + (x - y) := by ring
    have := padicValRat.min_le_padicValRat_add (p := p) (q := y) (r := (x - y)) (by rw [← e]; exact hx)
    rw [← e] at this
    have : min (padicValRat p y) (padicValRat p (x - y)) = padicValRat p y := min_eq_left (by omega)
    omega

/-- Descent identity at level 2 (exact). -/
theorem bc_id (p : ℕ) (hp : p.Prime) :
    (p : ℚ) * (∑ k ∈ Finset.Icc 1 (p ^ 2), ((2 : ℚ) ^ k - 2) / k) =
      (∑ k ∈ Finset.Icc 1 p, ((2 : ℚ) ^ k - 2) / k)
      + p * (∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k)
      + (∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j) := by
  have hpp : p ^ 2 = p * p := by ring
  rw [hpp]
  have himg : (Finset.Icc 1 p).image (fun j => p * j) =
      (Finset.Icc 1 (p * p)).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p j⟩
      exact le_trans h1 (Nat.le_mul_of_pos_left j hp.pos)
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h1
      · exact h
  have h1 : ∑ k ∈ (Finset.Icc 1 (p * p)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) =
      ∑ j ∈ Finset.Icc 1 p, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : ∑ j ∈ Finset.Icc 1 p, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) =
      (∑ k ∈ Finset.Icc 1 p, ((2 : ℚ) ^ k - 2) / k)
      + (∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    ring
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun k => p ∣ k), h1, h2,
    Finset.mul_sum]
  ring

/-- S(p) split (exact). -/
theorem bc_Sp (p : ℕ) (hp : p.Prime) :
    (∑ k ∈ Finset.Icc 1 p, ((2 : ℚ) ^ k - 2) / k) =
      (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r) - 2 * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r)
      + 2 * (((2 : ℚ) ^ (p - 1) - 1) / p) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsplit : ∀ r ∈ Finset.Icc 1 n, ((2 : ℚ) ^ r - 2) / r = (2 : ℚ) ^ r / r - 2 * (1 / r) := by
    intro r _; ring
  rw [Finset.sum_congr rfl hsplit]
  push_cast
  ring

theorem mi_sum0 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ 0 ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ 0 ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ 0 ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

/-- von Staudt: B_{p-3} is p-integral. -/
theorem bc_vs (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    bernoulli (p - 3) = 0 ∨ 0 ≤ padicValRat p (bernoulli (p - 3)) := by
  have := Fact.mk hp
  obtain ⟨k, hk⟩ : ∃ k, p - 3 = 2 * k := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · omega
    · exact ⟨m - 1, by omega⟩
  rw [hk]
  obtain ⟨n, hn⟩ := Bernoulli.vonStaudt_clausen k
  set T := ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q
  have hB : bernoulli (2 * k) = (n : ℚ) + (-T) := by rw [hn]; ring
  have hT : T = 0 ∨ 0 ≤ padicValRat p T := by
    apply mi_sum0
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    right
    have hqp : q ≠ p := by omega
    have hq0 : q ≠ 0 := hq.2.1.ne_zero
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
    have : padicValNat p q = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hd).symm
    rw [this]; simp
  have hN : (n : ℚ) = 0 ∨ 0 ≤ padicValRat p (n : ℚ) := by
    right; rw [padicValRat.of_int]; positivity
  have hnT : -T = 0 ∨ 0 ≤ padicValRat p (-T) := by
    rcases hT with h | h
    · left; rw [h, neg_zero]
    · right; rw [padicValRat.neg]; exact h
  rw [hB]
  rcases hN with hN | hN
  · rw [hN, zero_add]; exact hnT
  rcases hnT with hnT | hnT
  · rw [hnT, add_zero]; exact Or.inr hN
  by_cases h0 : (n : ℚ) + -T = 0
  · exact Or.inl h0
  · exact Or.inr (le_trans (le_min hN hnT) (padicValRat.min_le_padicValRat_add h0))



theorem e1_F (x : ℤ) (j : ℕ) :
    x ^ 4 ∣ (1 + x) ^ j - 1 - j * x - (j.choose 2 : ℤ) * x ^ 2 - (j.choose 3 : ℤ) * x ^ 3 := by
  induction j with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(1 + x) * k + (n.choose 3 : ℤ), ?_⟩
    have h2 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have h3 : (n + 1).choose 3 = n.choose 3 + n.choose 2 := by
      rw [Nat.choose_succ_succ']; ring
    rw [h2, h3]
    push_cast
    have e : (1 + x) ^ n = x ^ 4 * k + 1 + n * x + (n.choose 2 : ℤ) * x ^ 2
        + (n.choose 3 : ℤ) * x ^ 3 := by linear_combination hk
    rw [pow_succ, e]; ring

theorem e1_s1 (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (2 : ℚ) ^ j = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

theorem e1_s2 (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, ((j : ℚ) - 1) * 2 ^ j = ((n : ℚ) - 2) * 2 ^ (n + 1) + 4 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

theorem e1_v3 (p : ℕ) [hp : Fact p.Prime] (M : ℤ) (d : ℕ) (hd : ¬ p ∣ d) :
    (p : ℚ) ^ 3 * (M / d) = 0 ∨ 3 ≤ padicValRat p ((p : ℚ) ^ 3 * (M / d)) := by
  rcases eq_or_ne M 0 with h | h
  · left; simp [h]
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero p)
  right
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hM : (M : ℚ) ≠ 0 := by exact_mod_cast h
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  rw [padicValRat.mul (pow_ne_zero 3 hp0) (div_ne_zero hM hdQ), padicValRat.pow,
    padicValRat.self hp.out.one_lt, padicValRat.div hM hdQ, padicValRat.of_int,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  omega

theorem e1_sum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ 3 ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ 3 ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ 3 ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem e1_add (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (ha : a = 0 ∨ 3 ≤ padicValRat p a) (hb : b = 0 ∨ 3 ≤ padicValRat p b) :
    a + b = 0 ∨ 3 ≤ padicValRat p (a + b) := by
  have := e1_sum p {0, 1} (fun i => if i = 0 then a else b) (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simpa)
  simpa using this

/-- E1 expansion mod p^3. -/
theorem bc_E1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j) - 2 * p * (((2 : ℚ) ^ (p - 1) - 1) / p)
      - 2 * (p : ℚ) ^ 2 * (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2 = 0 ∨
    3 ≤ padicValRat p ((∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j) - 2 * p * (((2 : ℚ) ^ (p - 1) - 1) / p)
      - 2 * (p : ℚ) ^ 2 * (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp h.symm
  obtain ⟨q, hq⟩ := hferm
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hX : (2 : ℚ) ^ (p - 1) = 1 + p * q := by
    have : (2 : ℕ) ^ (p - 1) = 1 + p * q := by omega
    exact_mod_cast this
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqq : ((2 : ℚ) ^ (p - 1) - 1) / p = q := by rw [hX]; field_simp; ring
  rw [hqq]
  have h2p : (2 : ℚ) ^ p = 2 * (1 + p * q) := by
    have : (2 : ℚ) ^ p = 2 ^ (p - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [this, hX]; ring
  have hterm : ∀ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j =
      2 ^ j * ((1 + p * q) ^ j - 1 - j * (p * q) - (j.choose 2 : ℚ) * (p * q) ^ 2) / j
        + (p * q) * 2 ^ j + (p * q) ^ 2 / 2 * (((j : ℚ) - 1) * 2 ^ j) := by
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    rw [pow_mul, h2p, mul_pow, Nat.cast_choose_two]
    field_simp
    ring
  have hsum : ∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j =
      ∑ j ∈ Finset.Icc 1 p,
        2 ^ j * ((1 + p * q) ^ j - 1 - j * (p * q) - (j.choose 2 : ℚ) * (p * q) ^ 2) / j
      + (p * q) * ∑ j ∈ Finset.Icc 1 p, (2 : ℚ) ^ j
      + (p * q) ^ 2 / 2 * ∑ j ∈ Finset.Icc 1 p, ((j : ℚ) - 1) * 2 ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have h2p1 : (2 : ℚ) ^ (p + 1) = 4 * (1 + p * q) := by rw [pow_succ, h2p]; ring
  rw [hsum, e1_s1, e1_s2, h2p1]
  have key : ∀ A : ℚ, A + (p * q) * (4 * (1 + p * q) - 2)
      + (p * q) ^ 2 / 2 * (((p : ℚ) - 2) * (4 * (1 + p * q)) + 4) - 2 * p * q
      - 2 * (p : ℚ) ^ 2 * q ^ 2 =
      A + (p : ℚ) ^ 3 * (((2 * q ^ 2 + 2 * ((p : ℤ) - 2) * q ^ 3 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) := by
    intro A; push_cast; ring
  rw [key]
  apply e1_add p _ _ _ (e1_v3 p _ 1 hp.not_dvd_one)
  apply e1_sum
  intro j hj
  obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
  obtain ⟨k, hk⟩ := e1_F ((p : ℤ) * q) j
  have hkQ := congrArg (Int.cast : ℤ → ℚ) hk
  push_cast at hkQ
  have hG : (1 + p * q : ℚ) ^ j - 1 - j * (p * q) - (j.choose 2 : ℚ) * (p * q) ^ 2 =
      (p * q : ℚ) ^ 4 * k + (j.choose 3 : ℚ) * (p * q) ^ 3 := by linear_combination hkQ
  rw [hG]
  rcases Nat.lt_or_ge j p with hlt | hge
  · have hnd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) hlt
    have e : (2 : ℚ) ^ j * ((p * q : ℚ) ^ 4 * k + (j.choose 3 : ℚ) * (p * q) ^ 3) / j =
        (p : ℚ) ^ 3 * (((2 ^ j * (p * q ^ 4 * k + (j.choose 3 : ℤ) * q ^ 3) : ℤ) : ℚ) / (j : ℚ)) := by
      push_cast; ring
    rw [e]; exact e1_v3 p _ j hnd
  · have hjeq : j = p := by omega
    subst hjeq
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 3) (by norm_num) (by omega)
    rw [hc]
    have e : (2 : ℚ) ^ j * ((j * q : ℚ) ^ 4 * k + (((j * c : ℕ)) : ℚ) * (j * q) ^ 3) / j =
        (j : ℚ) ^ 3 * ((((2 ^ j * (q ^ 4 * k + (c : ℤ) * q ^ 3)) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) := by
      push_cast; field_simp
    rw [e]; exact e1_v3 j _ 1 hp.not_dvd_one



theorem pp_intdiv (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (hn : ¬ p ∣ n) :
    (z : ℚ) / n = 0 ∨ 0 ≤ padicValRat p ((z : ℚ) / n) := by
  by_cases hz : z = 0
  · left; simp [hz]
  right
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  rw [padicValRat.div (by exact_mod_cast hz) (by exact_mod_cast hn0), padicValRat.of_int,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
  simp

theorem pp_iadd (p : ℕ) [Fact p.Prime] (a b : ℚ) (ha : a = 0 ∨ 0 ≤ padicValRat p a)
    (hb : b = 0 ∨ 0 ≤ padicValRat p b) : a + b = 0 ∨ 0 ≤ padicValRat p (a + b) := by
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem pp_gadd (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (ha : ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ a = (p : ℚ) ^ 2 * y)
    (hb : ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ b = (p : ℚ) ^ 2 * y) :
    ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ a + b = (p : ℚ) ^ 2 * y := by
  obtain ⟨y1, h1, e1⟩ := ha
  obtain ⟨y2, h2, e2⟩ := hb
  exact ⟨y1 + y2, pp_iadd p _ _ h1 h2, by rw [e1, e2]; ring⟩

theorem pp_gsum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ g i = (p : ℚ) ^ 2 * y) :
    ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ ∑ i ∈ s, g i = (p : ℚ) ^ 2 * y := by
  apply Finset.sum_induction g
    (fun x => ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧ x = (p : ℚ) ^ 2 * y)
  · intro a b ha hb; exact pp_gadd p a b ha hb
  · exact ⟨0, Or.inl rfl, by simp⟩
  · exact h

theorem pp_fin (p : ℕ) [hp : Fact p.Prime] (X y : ℚ) (hy : y = 0 ∨ 0 ≤ padicValRat p y)
    (hX : X = (p : ℚ) ^ 2 * y) : X = 0 ∨ 2 ≤ padicValRat p X := by
  by_cases h : y = 0
  · left; simp [hX, h]
  right
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hX, padicValRat.mul (pow_ne_zero 2 hp0) h, sq, padicValRat.mul hp0 hp0,
    padicValRat.self hp.out.one_lt]
  rcases hy with h0 | h0
  · exact absurd h0 h
  · push_cast; linarith

theorem pp_binom (x : ℤ) (t : ℕ) :
    ∃ W : ℤ, (1 + (x : ℚ)) ^ t = 1 + t * x + (x : ℚ) ^ 2 * W := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨n + W + x * W, ?_⟩
    rw [pow_succ, hW]; push_cast; ring

theorem pp_reindex (p : ℕ) (hp : p.Prime) (f : ℕ → ℚ) :
    ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), f k =
      ∑ r ∈ Finset.Icc 1 (p - 1), ∑ t ∈ Finset.range p, f (r + p * t) := by
  rw [← Finset.sum_product']
  symm
  have hp1 := hp.one_lt
  have e : p * (p - 1) + p = p ^ 2 := by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  apply Finset.sum_nbij' (fun x => x.1 + p * x.2) (fun k => (k % p, k / p))
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have : p * x.2 ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd
    have h4 : p ∣ x.1 := (Nat.dvd_add_right (dvd_mul_right p x.2)).mp (by rwa [add_comm] at hd)
    have := Nat.le_of_dvd (by omega) h4
    omega
  · intro k hk
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    have hm : k % p ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hl := Nat.mod_lt k hp.pos
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    have hne : k ≠ p ^ 2 := by rintro rfl; exact h3 (dvd_pow_self p two_ne_zero)
    rw [← sq]; omega
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    ext
    · simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp only
      rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  · intro k _
    simp only
    exact Nat.mod_add_div k p
  · intro x _; rfl

theorem pp_lin (a b c d : ℚ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((2 : ℚ) ^ t * a + t * 2 ^ t * b + c + t * d) =
      (2 ^ n - 1) * a + ((n - 2) * 2 ^ n + 2) * b + n * c + n * (n - 1) / 2 * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem pp_term (p Q r t : ℕ) (hp : p.Prime) (hQ : (2 : ℚ) ^ p = 2 + 2 * p * Q)
    (hr : ¬ p ∣ r) :
    ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧
      ((2 : ℚ) ^ (r + p * t) - 2) / ((r + p * t : ℕ) : ℚ) -
        ((2 : ℚ) ^ t * (1 + p * Q * t) * ((2 : ℚ) ^ r / r) - p * t * 2 ^ t * ((2 : ℚ) ^ r / (r : ℚ) ^ 2)
          - 2 / r + 2 * p * t / (r : ℚ) ^ 2) = (p : ℚ) ^ 2 * y := by
  have := Fact.mk hp
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
  have hk : ¬ p ∣ r + p * t := by
    intro hd
    exact hr ((Nat.dvd_add_right (dvd_mul_right p t)).mp (by rwa [add_comm] at hd))
  have hk0 : r + p * t ≠ 0 := by omega
  have hn : ¬ p ∣ r ^ 2 * (r + p * t) := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact hr (hp.dvd_of_dvd_pow h)
    · exact hk h
  obtain ⟨W, hW⟩ := pp_binom ((p : ℤ) * Q) t
  push_cast at hW
  have h2k : (2 : ℚ) ^ (r + p * t) = 2 ^ r * 2 ^ t * (1 + t * (p * Q) + (p * Q) ^ 2 * W) := by
    rw [pow_add, pow_mul, hQ, ← hW, show (2 : ℚ) + 2 * p * Q = 2 * (1 + p * Q) by ring, mul_pow]
    ring
  refine ⟨(((2 ^ (r + p * t) - 2) * t ^ 2 + 2 ^ r * 2 ^ t * (Q ^ 2 * W) * (r - p * t) * (r + p * t)
      - 2 ^ r * 2 ^ t * Q * t ^ 2 * (r + p * t) : ℤ) : ℚ) / ((r ^ 2 * (r + p * t) : ℕ) : ℚ),
    pp_intdiv p _ _ hn, ?_⟩
  have hr0' : (r : ℚ) ≠ 0 := by exact_mod_cast hr0
  have hk0' : (r : ℚ) + p * t ≠ 0 := by exact_mod_cast hk0
  push_cast
  rw [h2k]
  field_simp
  ring

theorem pp_row (p Q r : ℕ) (hp : p.Prime) (hQ : (2 : ℚ) ^ p = 2 + 2 * p * Q)
    (hr : ¬ p ∣ r) :
    ∃ y : ℚ, (y = 0 ∨ 0 ≤ padicValRat p y) ∧
      ∑ t ∈ Finset.range p,
        ((2 : ℚ) ^ t * (1 + p * Q * t) * ((2 : ℚ) ^ r / r) - p * t * 2 ^ t * ((2 : ℚ) ^ r / (r : ℚ) ^ 2)
          - 2 / r + 2 * p * t / (r : ℚ) ^ 2)
        - ((2 : ℚ) ^ r / r + 2 * p * ((2 : ℚ) ^ r / (r : ℚ) ^ 2) - 2 * p * ((1 : ℚ) / r))
        = (p : ℚ) ^ 2 * y := by
  have := Fact.mk hp
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
  have hn : ¬ p ∣ r ^ 2 := fun h => hr (hp.dvd_of_dvd_pow h)
  refine ⟨((Q * (2 ^ p - 4 * Q) * 2 ^ r * r - (2 ^ p - 4 * Q) * 2 ^ r + ((p : ℤ) - 1) : ℤ) : ℚ)
      / ((r ^ 2 : ℕ) : ℚ), pp_intdiv p _ _ hn, ?_⟩
  have hr0' : (r : ℚ) ≠ 0 := by exact_mod_cast hr0
  rw [Finset.sum_congr rfl (fun (t : ℕ) _ => show
      ((2 : ℚ) ^ t * (1 + p * Q * t) * ((2 : ℚ) ^ r / r) - p * t * 2 ^ t * ((2 : ℚ) ^ r / (r : ℚ) ^ 2)
          - 2 / r + 2 * p * t / (r : ℚ) ^ 2) =
      (2 : ℚ) ^ t * ((2 : ℚ) ^ r / r) + t * 2 ^ t * (p * Q * ((2 : ℚ) ^ r / r) - p * ((2 : ℚ) ^ r / (r : ℚ) ^ 2))
        + (-2 / r) + t * (2 * p / (r : ℚ) ^ 2) by ring), pp_lin]
  push_cast
  rw [hQ]
  field_simp
  ring

theorem pp_assemble (s : Finset ℕ) (n : ℕ) (F T : ℕ → ℕ → ℚ) (A B C : ℕ → ℚ) (c : ℚ) :
    ∑ r ∈ s, ∑ t ∈ Finset.range n, F r t - ∑ r ∈ s, A r - c * ∑ r ∈ s, B r + c * ∑ r ∈ s, C r =
      ∑ r ∈ s, (∑ t ∈ Finset.range n, (F r t - T r t) +
        (∑ t ∈ Finset.range n, T r t - (A r + c * B r - c * C r))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_sub_distrib]
  ring

/-- P expansion mod p^2. -/
theorem bc_P (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k)
      - (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r)
      - 2 * p * (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2)
      + 2 * p * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) = 0 ∨
    2 ≤ padicValRat p ((∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k)
      - (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r)
      - 2 * p * (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2)
      + 2 * p * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r)) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  obtain ⟨Q, hpQ⟩ := hferm
  have e : 2 ^ p = 2 + 2 * p * Q := by
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc, ← hpQ]; omega
  have hQ : (2 : ℚ) ^ p = 2 + 2 * p * Q := by exact_mod_cast e
  have hre := pp_reindex p hp (fun k => ((2 : ℚ) ^ k - 2) / k)
  rw [hre]
  rw [pp_assemble _ _ _ (fun r t => (2 : ℚ) ^ t * (1 + p * Q * t) * ((2 : ℚ) ^ r / r)
    - p * t * 2 ^ t * ((2 : ℚ) ^ r / (r : ℚ) ^ 2) - 2 / r + 2 * p * t / (r : ℚ) ^ 2)]
  obtain ⟨y, hy, hX⟩ := pp_gsum p (Finset.Icc 1 (p - 1)) _ (fun r hr => by
    have hr' := Finset.mem_Icc.mp hr
    have hpr : ¬ p ∣ r := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    apply pp_gadd
    · apply pp_gsum
      intro t _
      exact pp_term p Q r t hp hQ hpr
    · exact pp_row p Q r hp hQ hpr)
  exact pp_fin p _ y hy hX






open OMA.R_oeis_a330718_R1_H1_R1 OMA.R_oeis_a330718_R1

theorem l5_gen (p : ℕ) [Fact p.Prime] (e Z n : ℕ) (hn : n ≠ 0)
    (h : p ^ (padicValNat p n + e) ∣ Z) :
    (Z : ℚ) / n = 0 ∨ (e : ℤ) ≤ padicValRat p ((Z : ℚ) / n) := by
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · left; simp [hZ]
  right
  have hZ' : Z ≠ 0 := by omega
  rw [padicValRat.div (by exact_mod_cast hZ') (by exact_mod_cast hn), padicValRat.of_nat,
    padicValRat.of_nat]
  have := (padicValNat_dvd_iff_le hZ').mp h
  omega

theorem l5_add (p : ℕ) [Fact p.Prime] (e : ℤ) (a b : ℚ)
    (ha : a = 0 ∨ e ≤ padicValRat p a) (hb : b = 0 ∨ e ≤ padicValRat p b) :
    a + b = 0 ∨ e ≤ padicValRat p (a + b) := by
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem l5_sum (p : ℕ) [Fact p.Prime] (e : ℤ) (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ e ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ e ≤ padicValRat p (∑ i ∈ s, g i) :=
  Finset.sum_induction g (fun x => x = 0 ∨ e ≤ padicValRat p x)
    (fun a b ha hb => l5_add p e a b ha hb) (Or.inl rfl) h

theorem l5_vm (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (m : ℕ) : padicValNat p (m + 2) ≤ m := by
  by_contra hc
  rw [not_le] at hc
  have h1 : p ^ padicValNat p (m + 2) ≤ m + 2 :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : 3 ^ (m + 1) ≤ p ^ padicValNat p (m + 2) :=
    le_trans (Nat.pow_le_pow_left h3 _) (Nat.pow_le_pow_right hp.pos hc)
  have h4 : ∀ k : ℕ, k + 2 < 3 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have := h4 m
  omega

theorem l5_split {M : Type*} [AddCommMonoid M] (h : ℕ → M) (p N : ℕ) :
    ∑ k ∈ Finset.range (p * N), h k = ∑ t ∈ Finset.range N, ∑ r ∈ Finset.range p, h (p * t + r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem l5_qadd (p : ℕ) [Fact p.Prime] (x y : ℚ) (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x + y).den ∧ ((x + y : ℚ) : ZMod p) = (x : ZMod p) + (y : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.add_den_dvd x y)) with h1 | h1
    · exact hx h1
    · exact hy h1
  · apply Rat.cast_add_of_ne_zero
    · rwa [Ne, ZMod.natCast_eq_zero_iff]
    · rwa [Ne, ZMod.natCast_eq_zero_iff]

theorem l5_qmul (p : ℕ) [Fact p.Prime] (x y : ℚ) (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x * y).den ∧ ((x * y : ℚ) : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.mul_den_dvd x y)) with h1 | h1
    · exact hx h1
    · exact hy h1
  · apply Rat.cast_mul_of_ne_zero
    · rwa [Ne, ZMod.natCast_eq_zero_iff]
    · rwa [Ne, ZMod.natCast_eq_zero_iff]

theorem l5_qsum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ¬ p ∣ (∑ i ∈ s, f i).den ∧
      ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, ((f i : ℚ) : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := l5_qadd p (f a) (∑ i ∈ s, f i) (h a (Finset.mem_insert_self a s)) h1.1
    exact ⟨h2.1, by rw [h2.2, h1.2]⟩

theorem l5_qterm (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬ p ∣ k) :
    ¬ p ∣ (((2 : ℚ) ^ k - 2) / k).den ∧
      (((((2 : ℚ) ^ k - 2) / k) : ℚ) : ZMod p) = ((2 : ZMod p) ^ k - 2) * (k : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  have e : ((2 : ℚ) ^ k - 2) / k = (((2 ^ k - 2 : ℤ)) : ℚ) * ((k : ℚ))⁻¹ := by
    push_cast; ring
  have hi1 : ¬ p ∣ (((2 ^ k - 2 : ℤ)) : ℚ).den := by rw [Rat.den_intCast]; exact hp.not_dvd_one
  have hi2 : ¬ p ∣ ((k : ℚ))⁻¹.den := by rw [Rat.inv_natCast_den, if_neg hk0]; exact hk
  have hm := l5_qmul p _ _ hi1 hi2
  rw [e]
  refine ⟨hm.1, ?_⟩
  rw [hm.2, Rat.cast_intCast, Rat.cast_inv_of_ne_zero, Rat.cast_natCast]
  · push_cast; ring
  · rw [Rat.num_natCast]
    exact_mod_cast (by rwa [Ne, ZMod.natCast_eq_zero_iff] : ((k : ℕ) : ZMod p) ≠ 0)

theorem l5_bridge (p : ℕ) [Fact p.Prime] (x : ℚ) (hd : ¬ p ∣ x.den) (h : ((x : ℚ) : ZMod p) = 0) :
    x = 0 ∨ 1 ≤ padicValRat p x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  rw [Rat.cast_def, div_eq_zero_iff] at h
  have hden : ((x.den : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hnum : ((x.num : ℤ) : ZMod p) = 0 := by
    rcases h with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hden
  have hdv : ((p : ℤ)) ^ 1 ∣ x.num := by
    rw [pow_one]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hnum
  have hnz : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have h1 : 1 ≤ padicValInt p x.num := by
    rcases (padicValInt_dvd_iff 1 x.num).1 hdv with h | h
    · exact absurd h hnz
    · exact h
  have h0 : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hd
  unfold padicValRat
  rw [h0]
  omega

theorem l5_modp (p : ℕ) [hp : Fact p.Prime] :
    ∑ k ∈ (Finset.Icc 1 (p ^ 3)).filter (fun k => ¬ p ∣ k), ((2 : ZMod p) ^ k - 2) * (k : ZMod p)⁻¹ =
      ∑ r ∈ Finset.range p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ := by
  set g : ℕ → ZMod p := fun k => ((2 : ZMod p) ^ k - 2) * (k : ZMod p)⁻¹ with hg
  have h0 : ∀ k, p ∣ k → g k = 0 := by
    intro k hk; simp [hg, (ZMod.natCast_eq_zero_iff k p).2 hk]
  have e1 : ∑ k ∈ (Finset.Icc 1 (p ^ 3)).filter (fun k => ¬ p ∣ k), g k =
      ∑ k ∈ Finset.Icc 1 (p ^ 3), g k :=
    Finset.sum_filter_of_ne (fun k _ hk hd => hk (h0 k hd))
  have e2 : ∑ k ∈ Finset.Icc 1 (p ^ 3), g k = ∑ k ∈ Finset.range (p ^ 3), g k := by
    rw [gl_Icc_range]
    have a := Finset.sum_range_succ' g (p ^ 3)
    have b := Finset.sum_range_succ g (p ^ 3)
    rw [h0 0 (dvd_zero p), add_zero] at a
    rw [h0 (p ^ 3) (dvd_pow_self p (by norm_num)), add_zero] at b
    rw [← a, b]
  have e3 : p ^ 3 = p * p ^ 2 := by ring
  rw [e1, e2, e3, l5_split]
  have e4 : ∀ t r, g (p * t + r) = ((2 : ZMod p) ^ r * 2 ^ t - 2) * (r : ZMod p)⁻¹ := by
    intro t r
    simp only [hg]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, pow_add, pow_mul, ZMod.pow_card]
    ring
  simp_rw [e4]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have gs : ∑ t ∈ Finset.range (p ^ 2), (2 : ZMod p) ^ t = 1 := by
    rw [sq p]
    have := geom_sum_mul (2 : ZMod p) (p * p)
    rw [show (2 : ZMod p) - 1 = 1 by ring, mul_one, pow_mul, ZMod.pow_card,
      ZMod.pow_card] at this
    rw [this]; ring
  rw [gs]
  simp [Finset.sum_const]

theorem l5_glai (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (qn : ℕ) (hq : 2 ^ (p - 1) = 1 + p * qn) :
    ∑ r ∈ Finset.range p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ + 2 * (qn : ZMod p) = 0 := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hg := glaisher p 1 hp (by omega) le_rfl
  have hz : (2 : ℤ) ^ (p ^ 1) - 2 = (p : ℤ) * (2 * qn) := by
    have : (2 : ℤ) ^ (p - 1) = 1 + p * qn := by exact_mod_cast hq
    have hp1 : (2 : ℤ) ^ p = 2 ^ (p - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [pow_one, hp1, this]
    ring
  rw [hz, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)] at hg
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have h2 : (2 : ZMod (n + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (n + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hh := gl_harm n hp h2
  simp only [Nat.add_sub_cancel] at hg
  rw [gl_Icc_range] at hg
  rw [Finset.sum_range_succ']
  have hs : ∑ k ∈ Finset.range n, ((2 : ZMod (n + 1)) ^ (k + 1) - 2) * (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ =
      ∑ k ∈ Finset.range n, (2 : ZMod (n + 1)) ^ (k + 1) * (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ -
        2 * ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ZMod (n + 1)))⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hs, hh] at hg
  push_cast at hg ⊢
  simp only [inv_zero, mul_zero, add_zero]
  linear_combination hg

theorem l5_term (p qn n : ℕ) (hp : 1 ≤ p) (hq : 2 ^ (p - 1) = 1 + p * qn) :
    ((2 : ℚ) ^ (p * (n + 1)) - 2 ^ (n + 1)) / ((n + 1 : ℕ) : ℚ) - p * qn * 2 ^ (n + 1) =
      ∑ m ∈ Finset.range n,
        ((2 ^ (n + 1) * n.choose (m + 1) * qn ^ (m + 2) * p ^ (m + 2) : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) := by
  set x : ℚ := (p : ℚ) * qn with hx
  have hQ : (2 : ℚ) ^ (p - 1) = 1 + x := by rw [hx]; exact_mod_cast hq
  have h2 : (2 : ℚ) ^ (p * (n + 1)) = 2 ^ (n + 1) * (1 + x) ^ (n + 1) := by
    rw [← hQ, ← pow_mul, ← pow_add]
    congr 1
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hK : (1 + x) ^ (n + 1) = 1 + ((n + 1 : ℕ) : ℚ) * x +
      ∑ m ∈ Finset.range n, x ^ (m + 2) * (((n + 1).choose (m + 2) : ℕ) : ℚ) := by
    rw [add_comm 1 x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_one_right, zero_add,
      pow_one, Nat.cast_one]
    push_cast
    ring_nf
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [h2, hK]
  have hL : (2 ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℚ) * x +
      ∑ m ∈ Finset.range n, x ^ (m + 2) * (((n + 1).choose (m + 2) : ℕ) : ℚ)) - 2 ^ (n + 1)) /
        ((n + 1 : ℕ) : ℚ) - x * 2 ^ (n + 1) =
      ∑ m ∈ Finset.range n, 2 ^ (n + 1) * (x ^ (m + 2) * (((n + 1).choose (m + 2) : ℕ) : ℚ) /
        ((n + 1 : ℕ) : ℚ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp
    ring
  rw [hL]
  apply Finset.sum_congr rfl
  intro m _
  have e := Nat.add_one_mul_choose_eq n (m + 1)
  have e' : ((n + 1 : ℕ) : ℚ) * (n.choose (m + 1) : ℚ) =
      (((n + 1).choose (m + 2) : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) := by exact_mod_cast e
  have hm0 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_div_iff hn0 hm0, hx]
  push_cast at e' ⊢
  rw [mul_pow]
  linear_combination (-(2 : ℚ) ^ (n + 1) * (p : ℚ) ^ (m + 2) * (qn : ℚ) ^ (m + 2)) * e'

theorem l5_geo (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, (2 : ℚ) ^ j = 2 ^ (N + 1) - 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ, pow_succ]; ring

theorem l5_id (p : ℕ) (hp : p.Prime) :
    (p : ℚ) * (∑ k ∈ Finset.Icc 1 (p ^ 3), ((2 : ℚ) ^ k - 2) / k)
      - (∑ k ∈ Finset.Icc 1 (p ^ 2), ((2 : ℚ) ^ k - 2) / k) =
    (p : ℚ) * (∑ k ∈ (Finset.Icc 1 (p ^ 3)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k)
      + ∑ j ∈ Finset.Icc 1 (p ^ 2), (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) := by
  rw [show p ^ 3 = p * p ^ 2 by ring]
  set m := p ^ 2
  have himg : (Finset.Icc 1 m).image (fun j => p * j) =
      (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p j⟩
      exact le_trans h1 (Nat.le_mul_of_pos_left j hp.pos)
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h1
      · exact h
  have h1 : ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) =
      ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) =
      (∑ k ∈ Finset.Icc 1 m, ((2 : ℚ) ^ k - 2) / k) +
        ∑ j ∈ Finset.Icc 1 m, (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    ring
  have h3 : (p : ℚ) * (∑ k ∈ Finset.Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / k) =
      ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k), (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) +
      ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => ¬ p ∣ k), (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) := by
    rw [Finset.mul_sum, Finset.sum_filter_add_sum_filter_not]
  rw [h3, h1, h2, Finset.mul_sum]
  ring

theorem bc_L5 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℚ) * (∑ k ∈ Finset.Icc 1 (p ^ 3), ((2 : ℚ) ^ k - 2) / k)
      - (∑ k ∈ Finset.Icc 1 (p ^ 2), ((2 : ℚ) ^ k - 2) / k) = 0 ∨
    2 ≤ padicValRat p ((p : ℚ) * (∑ k ∈ Finset.Icc 1 (p ^ 3), ((2 : ℚ) ^ k - 2) / k)
      - (∑ k ∈ Finset.Icc 1 (p ^ 2), ((2 : ℚ) ^ k - 2) / k)) := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' h1).mp h.symm
  obtain ⟨qn, hqn⟩ := hferm
  have hq : 2 ^ (p - 1) = 1 + p * qn := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    omega
  rw [l5_id p hp]
  set P3 := ∑ k ∈ (Finset.Icc 1 (p ^ 3)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k with hP3
  set E2 := ∑ j ∈ Finset.Icc 1 (p ^ 2), (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) with hE2
  have hY : P3 + ((2 * qn : ℕ) : ℚ) = 0 ∨ 1 ≤ padicValRat p (P3 + ((2 * qn : ℕ) : ℚ)) := by
    have hs := l5_qsum p ((Finset.Icc 1 (p ^ 3)).filter (fun k => ¬ p ∣ k))
      (fun k => ((2 : ℚ) ^ k - 2) / k) (fun k hk => (l5_qterm p k (Finset.mem_filter.1 hk).2).1)
    have h2q : ¬ p ∣ (((2 * qn : ℕ) : ℚ)).den := by rw [Rat.den_natCast]; exact hp.not_dvd_one
    have ha := l5_qadd p P3 _ hs.1 h2q
    apply l5_bridge p _ ha.1
    rw [ha.2, hs.2, Finset.sum_congr rfl (fun k hk => (l5_qterm p k (Finset.mem_filter.1 hk).2).2),
      l5_modp, Rat.cast_natCast]
    push_cast
    exact l5_glai p hp h5 qn hq
  have hA : (p : ℚ) * (P3 + ((2 * qn : ℕ) : ℚ)) = 0 ∨
      2 ≤ padicValRat p ((p : ℚ) * (P3 + ((2 * qn : ℕ) : ℚ))) := by
    rcases hY with h | h
    · left; rw [h, mul_zero]
    by_cases h0 : P3 + ((2 * qn : ℕ) : ℚ) = 0
    · left; rw [h0, mul_zero]
    right
    rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) h0, padicValRat.self hp.one_lt]
    linarith
  have h22 : 2 ≤ 2 ^ (p ^ 2) := Nat.le_self_pow (by positivity) 2
  have hB : E2 - 2 * p * qn = 0 ∨ 2 ≤ padicValRat p (E2 - 2 * p * qn) := by
    have hsplit : E2 - 2 * p * qn =
        ∑ j ∈ Finset.Icc 1 (p ^ 2), ((((2 : ℚ) ^ (p * j) - 2 ^ j) / j) - p * qn * 2 ^ j) +
          ((2 * p * qn * (2 ^ (p ^ 2) - 2) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, l5_geo, Nat.cast_mul, Nat.cast_sub h22]
      push_cast
      ring
    rw [hsplit]
    apply l5_add
    · apply l5_sum
      intro j hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      rw [l5_term p qn n (by omega) hq]
      apply l5_sum
      intro m _
      rcases l5_gen p 2 (2 ^ (n + 1) * n.choose (m + 1) * qn ^ (m + 2) * p ^ (m + 2)) (m + 2)
        (by omega) ((pow_dvd_pow p (by have := l5_vm p hp (by omega) m; omega)).trans
          (dvd_mul_left _ _)) with h | h
      · exact Or.inl h
      · exact Or.inr (by exact_mod_cast h)
    · have hd : p ∣ 2 ^ (p ^ 2) - 2 := by
        apply (ZMod.natCast_eq_zero_iff _ p).1
        rw [Nat.cast_sub h22, Nat.cast_pow, sq, pow_mul, ZMod.pow_card, ZMod.pow_card]
        push_cast
        ring
      rcases l5_gen p 2 (2 * p * qn * (2 ^ (p ^ 2) - 2)) 1 (by omega) (by
          rw [padicValNat_one_right, zero_add]
          obtain ⟨c, hc⟩ := hd
          exact ⟨2 * qn * c, by rw [hc]; ring⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (by exact_mod_cast h)
  have hsum : (p : ℚ) * P3 + E2 = (p : ℚ) * (P3 + ((2 * qn : ℕ) : ℚ)) + (E2 - 2 * p * qn) := by
    push_cast; ring
  rw [hsum]
  exact l5_add p 2 _ _ hA hB



/-- `H1` (Glaisher 1900): `H_{p-1} ≡ -p^2 B_{p-3}/3 (mod p^3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) + (p : ℚ) ^ 2 * bernoulli (p - 3) / 3 = 0 ∨
    3 ≤ padicValRat p ((∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r) + (p : ℚ) ^ 2 * bernoulli (p - 3) / 3)

/-- `H2` (Z.-H. Sun 2008, Thm 4.1(i)): `∑_{r<p} 2^r/r ≡ -2 q_p(2) - 7 p^2 B_{p-3}/12 (mod p^3)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r) + 2 * (((2 : ℚ) ^ (p - 1) - 1) / p)
      + 7 * (p : ℚ) ^ 2 * bernoulli (p - 3) / 12 = 0 ∨
    3 ≤ padicValRat p ((∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r) + 2 * (((2 : ℚ) ^ (p - 1) - 1) / p)
      + 7 * (p : ℚ) ^ 2 * bernoulli (p - 3) / 12)

/-- `H3` (Granville 2004): `∑_{r<p} 2^r/r^2 ≡ -q_p(2)^2 (mod p)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2) + (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2 = 0 ∨
    1 ≤ padicValRat p ((∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2) + (((2 : ℚ) ^ (p - 1) - 1) / p) ^ 2)

theorem cg_ppow' {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((p : ℚ) ^ k) = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k) := by
  have := cg_ppow (p := p) (k : ℤ)
  simpa [zpow_natCast] using this

theorem cg_divp {p : ℕ} [hp : Fact p.Prime] {m : ℤ} {x : ℚ} (k : ℕ)
    (h : x = 0 ∨ m ≤ padicValRat p x) : x / (p : ℚ) ^ k = 0 ∨ m - k ≤ padicValRat p (x / (p : ℚ) ^ k) := by
  have e : x / (p : ℚ) ^ k = x * (p : ℚ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [e]
  have := cg_mul h (cg_ppow (p := p) (-(k : ℤ)))
  rw [← sub_eq_add_neg] at this
  exact this

theorem cg_inv {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (hn : ¬ p ∣ n) :
    padicValRat p ((1 : ℚ) / n) = 0 := by
  rw [one_div, padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]; simp

theorem cg_two {p : ℕ} [Fact p.Prime] {m : ℤ} {x : ℚ} (h : x = 0 ∨ m ≤ padicValRat p x) :
    2 * x = 0 ∨ m ≤ padicValRat p (2 * x) := by
  rw [two_mul]; exact cg_add h h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a330718_R1_H1_R1.H1 := by
  intro hG hS hGr p hp h5 hB
  haveI := Fact.mk hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hid := bc_id p hp
  have hSp := bc_Sp p hp
  have hE := bc_E1 p hp h5
  have hP := bc_P p hp h5
  have hL5 := bc_L5 p hp h5
  have hvs := bc_vs p hp h5
  have hG' := hG p hp h5
  have hS' := hS p hp h5
  have hGr' := hGr p hp h5
  set S1 := ∑ k ∈ Finset.Icc 1 p, ((2 : ℚ) ^ k - 2) / k with hS1
  set S2 := ∑ k ∈ Finset.Icc 1 (p ^ 2), ((2 : ℚ) ^ k - 2) / k with hS2
  set S3 := ∑ k ∈ Finset.Icc 1 (p ^ 3), ((2 : ℚ) ^ k - 2) / k with hS3
  set P := ∑ k ∈ (Finset.Icc 1 (p ^ 2)).filter (fun k => ¬ p ∣ k), ((2 : ℚ) ^ k - 2) / k with hPd
  set E1 := ∑ j ∈ Finset.Icc 1 p, ((2 : ℚ) ^ (p * j) - 2 ^ j) / j with hE1
  set G1 := ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / r with hG1
  set G2 := ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2 with hG2
  set H := ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / r with hH
  set q := ((2 : ℚ) ^ (p - 1) - 1) / p with hq
  set B := bernoulli (p - 3) with hBd
  have n3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have n12 : ¬ p ∣ 12 := by
    intro hd
    have h' : p ∣ 2 ^ 2 * 3 := by norm_num; exact hd
    rcases (Nat.Prime.dvd_mul hp).mp h' with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
    · exact n3 h3
  have c3 : ((1 : ℚ) / 3) = 0 ∨ 0 ≤ padicValRat p ((1 : ℚ) / 3) := by
    right; have := cg_inv (p := p) 3 n3; push_cast at this; omega
  have c12v : padicValRat p ((1 : ℚ) / 12) = 0 := by
    have := cg_inv (p := p) 12 n12; push_cast at this; exact this
  have c712 : ((7 : ℚ) / 12) = 0 ∨ 0 ≤ padicValRat p ((7 : ℚ) / 12) := by
    have e : (7 : ℚ) / 12 = ((7 : ℕ) : ℚ) * (1 / 12) := by norm_num
    rw [e]; have := cg_mul (cg_nat (p := p) 7) (Or.inr (le_of_eq c12v.symm)); simpa using this
  have hB2 : (p : ℚ) ^ 2 * B = 0 ∨ 2 ≤ padicValRat p ((p : ℚ) ^ 2 * B) := by
    have := cg_mul (cg_ppow' (p := p) 2) hvs; simpa using this
  have hHm : H = 0 ∨ 2 ≤ padicValRat p H := by
    have e : H = (H + (p : ℚ) ^ 2 * B / 3) - ((p : ℚ) ^ 2 * B) * (1 / 3) := by ring
    rw [e]; exact cg_sub (cg_mono hG' (by norm_num)) (by simpa using cg_mul hB2 c3)
  have hGq : G1 + 2 * q = 0 ∨ 2 ≤ padicValRat p (G1 + 2 * q) := by
    have e : G1 + 2 * q = (G1 + 2 * q + 7 * (p : ℚ) ^ 2 * B / 12) - ((p : ℚ) ^ 2 * B) * (7 / 12) := by ring
    rw [e]; exact cg_sub (cg_mono hS' (by norm_num)) (by simpa using cg_mul hB2 c712)
  have hS1m : S1 - (p : ℚ) ^ 2 * B / 12 = 0 ∨ 3 ≤ padicValRat p (S1 - (p : ℚ) ^ 2 * B / 12) := by
    have e : S1 - (p : ℚ) ^ 2 * B / 12 = ((G1 + 2 * q + 7 * (p : ℚ) ^ 2 * B / 12)
        - (H + (p : ℚ) ^ 2 * B / 3)) - (H + (p : ℚ) ^ 2 * B / 3) := by rw [hSp]; ring
    rw [e]; exact cg_sub (cg_sub hS' hG') hG'
  have hS2e : S2 = (S1 + p * P + E1) / p := by
    rw [eq_div_iff hp0, ← hid]; ring
  have key : S2 / p - B / 12 = 0 ∨ 1 ≤ padicValRat p (S2 / p - B / 12) := by
    have e : S2 / p - B / 12 = (S1 - (p : ℚ) ^ 2 * B / 12) / (p : ℚ) ^ 2
        + (P - G1 - 2 * p * G2 + 2 * p * H) / (p : ℚ) ^ 1
        + (E1 - 2 * p * q - 2 * (p : ℚ) ^ 2 * q ^ 2) / (p : ℚ) ^ 2
        + (G1 + 2 * q) / (p : ℚ) ^ 1 + 2 * (G2 + q ^ 2) - 2 * H := by
      rw [hS2e]; field_simp; ring
    rw [e]
    have t1 := cg_divp 2 hS1m
    have t2 := cg_divp 1 hP
    have t3 := cg_divp 2 hE
    have t4 := cg_divp 1 hGq
    have t5 := cg_two hGr'
    have t6 := cg_two (cg_mono hHm (show (1 : ℤ) ≤ 2 by norm_num))
    push_cast at t1 t2 t3 t4
    exact cg_sub (cg_add (cg_add (cg_add (cg_add (cg_mono t1 (by norm_num)) (cg_mono t2 (by norm_num)))
      (cg_mono t3 (by norm_num))) (cg_mono t4 (by norm_num))) t5) t6
  have key3 : S3 - B / 12 = 0 ∨ 1 ≤ padicValRat p (S3 - B / 12) := by
    have e : S3 - B / 12 = ((p : ℚ) * S3 - S2) / (p : ℚ) ^ 1 + (S2 / p - B / 12) := by
      field_simp; ring
    rw [e]
    have t := cg_divp 1 hL5
    push_cast at t
    exact cg_add (cg_mono t (by norm_num)) key
  have hBne : B ≠ 0 := by
    intro h; apply hB; rw [h]; simp
  have hB12 : B / 12 ≠ 0 := div_ne_zero hBne (by norm_num)
  have hBv : padicValRat p (B / 12) ≤ 0 := by
    have e : B / 12 = B * (1 / 12) := by ring
    rw [e, padicValRat.mul hBne (by norm_num), c12v, add_zero]
    have hn : padicValInt p B.num = 0 := padicValInt.eq_zero_of_not_dvd hB
    unfold padicValRat; rw [hn]; simp
  obtain ⟨n2, v2⟩ := cg_val key hB12 hBv
  obtain ⟨n3', v3⟩ := cg_val key3 hB12 hBv
  have hS2ne : S2 ≠ 0 := by intro h; apply n2; rw [h]; simp
  have hv2 : padicValRat p (S2 / p) = padicValRat p S2 - 1 := by
    rw [padicValRat.div hS2ne hp0, padicValRat.self hp.one_lt]
  refine ⟨hS2ne, by omega, n3', by omega⟩

end OMA.R_oeis_a330718_R1_H1_R1_H1_R1
