import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main c3af89f11f062f6a645ce4b08a52d443f2152a0e,
-- blob a1f968030b7993eae3ec2a341008eeec8af34e22;
-- self-contained two-regime proof over the entire cutoff-441 5-prime box (extending our
-- checked cutoff-309/313/333/411/433 proofs):
-- (1) Abundance, proper-divisor deficiency (n / p₄^e₄), and size n < 10^21 give
--     443 ≤ p₀ < 1921, p₁ < 11733, p₂ ≤ 16327, p₃ ≤ 97594, p₄ ≤ 20660975,
--     e₀ + e₁ + e₂ + e₃ + e₄ ≤ 6, 231 · Δ < n, Δ % 12 = 6, and Δ % 9 ≠ 0.
-- (2) D1155 covers [3, 1146] ∪ [1158, 2301], hence covers every Δ ≤ 2304 with Δ % 12 = 6.
-- (3) Case A (443 ≤ p₀ ≤ 1143): (1155 · p₀).properDivisors covers [3, 1146 · p₀ + 2301]
--     uniformly; multiplicative lifts by p₁^e₁, p₂^e₂, p₃^e₃, p₄^e₄, and p₀^(e₀-1) (via D1155)
--     cover [3, 1146 · (n / 1155)], closing all of Case A with zero residual cases.
-- (4) Case B (1151 ≤ p₀ < 1921): n < 10^21 forces e₀ = e₁ = e₂ = e₃ = e₄ = 1, p₁ ≤ 2297,
--     p₂ < 3473. For Δ ≥ 4 · p₀ + 3, paired shifts (c = 1 for g ∈ {8} ∪ [12, 1146], c = 4 for
--     g ∈ {2, 4, 6, 10}) and greedy extension cover [4 · p₀ + 3, 1149 · p₀ · p₁], lifting by
--     p₂, p₃, p₄ past Δ. For 2310 ≤ Δ < 4 · p₀ + 3, pure-symbolic narrowing isolates Category A
--     (16 pairs) and Category B (218 triples), all eliminated by certified linear-p₄ checks.

/-!
# Box Closure (`3^1, 5^1, 7^1, 11^1` and Five Primes `≥ 441`, `n < 10^21`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2.H2`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 441 5 (10 ^ 21)`.
-/

namespace Erdos470Box441K5H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic, bounds, and congruences -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE]; ring

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : sigmaPE p e * (b - 1) * p < p ^ e * b * p := by
    calc sigmaPE p e * (b - 1) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = p ^ e * b * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using h

private lemma coprime_prime_pow_both {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow a b

private lemma not_dvd_1155_of_prime_ge_443 {p : ℕ} (hp : p.Prime) (h443 : 443 ≤ p) :
    ¬ p ∣ 1155 := by
  intro hd
  have hfact : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by decide
  rw [hfact] at hd
  rcases hp.dvd_mul.mp hd with h3 | h5711
  · have := Nat.le_of_dvd (by decide) h3; omega
  · rcases hp.dvd_mul.mp h5711 with h5 | h711
    · have := Nat.le_of_dvd (by decide) h5; omega
    · rcases hp.dvd_mul.mp h711 with h7 | h11
      · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) h11; omega

private lemma coprime_1155_of_prime_ge_443 {p : ℕ} (hp : p.Prime) (h443 : 443 ≤ p) :
    Nat.Coprime 1155 p :=
  (hp.coprime_iff_not_dvd.mpr (not_dvd_1155_of_prime_ge_443 hp h443)).symm

private lemma sum_divisors_1155 : ∑ d ∈ (1155 : ℕ).divisors, d = 2304 := by
  have h1 : (1155 : ℕ) = ((3 * 5) * 7) * 11 := by decide
  rw [h1,
      sum_divisors_mul_of_coprime (by decide : Nat.Coprime ((3 * 5) * 7) 11),
      sum_divisors_mul_of_coprime (by decide : Nat.Coprime (3 * 5) 7),
      sum_divisors_mul_of_coprime (by decide : Nat.Coprime 3 5)]
  decide

private lemma sigma_5_factors {p0 p1 p2 p3 e0 e1 e2 e3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h0 : 443 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) :
    ∑ d ∈ (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3).divisors, d =
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
  have c0 : Nat.Coprime 1155 (p0 ^ e0) := (coprime_1155_of_prime_ge_443 hp0 h0).pow_right _
  have c1 : Nat.Coprime (1155 * p0 ^ e0) (p1 ^ e1) :=
    ((coprime_1155_of_prime_ge_443 hp1 (by omega)).pow_right _).mul_left
      (coprime_prime_pow_both hp0 hp1 (by omega))
  have c2 : Nat.Coprime (1155 * p0 ^ e0 * p1 ^ e1) (p2 ^ e2) :=
    (((coprime_1155_of_prime_ge_443 hp2 (by omega)).pow_right _).mul_left
      (coprime_prime_pow_both hp0 hp2 (by omega))).mul_left
      (coprime_prime_pow_both hp1 hp2 (by omega))
  have c3 : Nat.Coprime (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
    ((((coprime_1155_of_prime_ge_443 hp3 (by omega)).pow_right _).mul_left
      (coprime_prime_pow_both hp0 hp3 (by omega))).mul_left
      (coprime_prime_pow_both hp1 hp3 (by omega))).mul_left
      (coprime_prime_pow_both hp2 hp3 (by omega))
  rw [sum_divisors_mul_of_coprime c3, sum_divisors_mul_of_coprime c2,
      sum_divisors_mul_of_coprime c1, sum_divisors_mul_of_coprime c0, sum_divisors_1155,
      sum_divisors_prime_pow_eq_sigmaPE hp0, sum_divisors_prime_pow_eq_sigmaPE hp1,
      sum_divisors_prime_pow_eq_sigmaPE hp2, sum_divisors_prime_pow_eq_sigmaPE hp3]

private lemma sigma_6_factors {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0 : 443 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    ∑ d ∈ (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).divisors, d =
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
  have c4 : Nat.Coprime (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
    (((((coprime_1155_of_prime_ge_443 hp4 (by omega)).pow_right _).mul_left
      (coprime_prime_pow_both hp0 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp1 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp2 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp3 hp4 (by omega))
  rw [sum_divisors_mul_of_coprime c4, sigma_5_factors hp0 hp1 hp2 hp3 h0 h01 h12 h23,
      sum_divisors_prime_pow_eq_sigmaPE hp4]

private lemma not_abundant_of_tail_ge
    {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 b0 b1 b2 b3 b4 : ℕ}
    (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h0 : b0 ≤ p0) (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4)
    (hnum : 2304 * b0 * b1 * b2 * b3 * b4 ≤
      2 * 1155 * (b0 - 1) * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) :
    ¬ (2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) := by
  have l0 := sigmaPE_mul_sub_lt_of_le hb0 h0 e0
  have l1 := sigmaPE_mul_sub_lt_of_le hb1 h1 e1
  have l2 := sigmaPE_mul_sub_lt_of_le hb2 h2 e2
  have l3 := sigmaPE_mul_sub_lt_of_le hb3 h3 e3
  have l4 := sigmaPE_mul_sub_lt_of_le hb4 h4 e4
  have hprod :
      (sigmaPE p0 e0 * (b0 - 1)) * (sigmaPE p1 e1 * (b1 - 1)) *
      (sigmaPE p2 e2 * (b2 - 1)) * (sigmaPE p3 e3 * (b3 - 1)) *
      (sigmaPE p4 e4 * (b4 - 1)) <
      (p0 ^ e0 * b0) * (p1 ^ e1 * b1) * (p2 ^ e2 * b2) * (p3 ^ e3 * b3) * (p4 ^ e4 * b4) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' l0 l1) l2) l3) l4
  set P := p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  set D := (b0 - 1) * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)
  have hDpos : 0 < D := by
    dsimp only [D]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hLHS :
      (2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) * D <
      (2 * (1155 * P)) * D := by
    calc (2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) * D
        = 2304 * ((sigmaPE p0 e0 * (b0 - 1)) * (sigmaPE p1 e1 * (b1 - 1)) *
            (sigmaPE p2 e2 * (b2 - 1)) * (sigmaPE p3 e3 * (b3 - 1)) *
            (sigmaPE p4 e4 * (b4 - 1))) := by dsimp only [D]; ring
      _ < 2304 * ((p0 ^ e0 * b0) * (p1 ^ e1 * b1) * (p2 ^ e2 * b2) *
            (p3 ^ e3 * b3) * (p4 ^ e4 * b4)) :=
          Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ = P * (2304 * b0 * b1 * b2 * b3 * b4) := by dsimp only [P]; ring
      _ ≤ P * (2 * 1155 * (b0 - 1) * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) :=
          Nat.mul_le_mul_left _ hnum
      _ = (2 * (1155 * P)) * D := by dsimp only [D]; ring
  intro hab
  have hPeq : 1155 * P = 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    dsimp only [P]; ring
  rw [← hPeq] at hab
  have hge : (2 * (1155 * P)) * D <
      (2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) * D :=
    Nat.mul_lt_mul_of_pos_right hab hDpos
  omega

private lemma odd_mul {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

private lemma odd_pow {p e : ℕ} (hp : p % 2 = 1) : p ^ e % 2 = 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma prime_odd_of_ge_3 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd <;> omega

private lemma prime_triple_gap_ge_6 {p0 p1 p2 : ℕ}
    (ho0 : p0 % 2 = 1) (ho1 : p1 % 2 = 1) (ho2 : p2 % 2 = 1)
    (h30 : p0 % 3 ≠ 0) (h31 : p1 % 3 ≠ 0) (h32 : p2 % 3 ≠ 0)
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2) : p0 + 6 ≤ p2 := by
  by_contra hlt
  have h12' : p1 = p0 + 2 ∧ p2 = p0 + 4 := by omega
  rcases h12' with ⟨rfl, rfl⟩
  have h3 : p0 % 3 = 1 ∨ p0 % 3 = 2 := by omega
  rcases h3 with h | h
  · exact h31 (by omega)
  · exact h32 (by omega)

private def IsChainLt : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsChainLt (b :: rest)

private lemma lt_of_isChainLt : ∀ (a : ℕ) (rest : List ℕ), IsChainLt (a :: rest) → ∀ x ∈ rest, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact h.1
    · exact lt_trans h.1 (lt_of_isChainLt b rest h.2 x hxr)

private lemma nodup_of_isChainLt : ∀ L : List ℕ, IsChainLt L → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    rw [List.nodup_cons]
    exact ⟨fun hmem => lt_irrefl a (lt_of_isChainLt a (b :: rest) h a hmem),
           nodup_of_isChainLt (b :: rest) h.2⟩

private lemma delta_congr_6_mod_12 {n σ : ℕ}
    (hodd : n % 2 = 1) (h3n : 3 ∣ n) (h4s : 4 ∣ σ) (h3s : 3 ∣ σ) (hab : 2 * n < σ) :
    (σ - 2 * n) % 12 = 6 := by
  obtain ⟨a, ha⟩ := h3n
  obtain ⟨b, hb⟩ := h4s
  obtain ⟨c, hc⟩ := h3s
  omega

private lemma delta_not_dvd_9 {n σ : ℕ}
    (h3n : 3 ∣ n) (h9n : ¬ 9 ∣ n) (h9s : 9 ∣ σ) (hab : 2 * n < σ) :
    (σ - 2 * n) % 9 ≠ 0 := by
  obtain ⟨a, ha⟩ := h3n
  obtain ⟨b, hb⟩ := h9s
  intro h0
  have h3a : 3 ∣ a := by omega
  obtain ⟨c, hc⟩ := h3a
  exact h9n ⟨c, by omega⟩

private lemma dvd_delta_of_dvd {k n σ : ℕ} (hkn : k ∣ n) (hks : k ∣ σ) :
    k ∣ (σ - 2 * n) := by
  obtain ⟨a, ha⟩ := hkn
  obtain ⟨b, hb⟩ := hks
  exact ⟨b - 2 * a, by rw [Nat.mul_sub_left_distrib, ← hb, show k * (2 * a) = 2 * (k * a) by ring, ← ha]⟩

private lemma odd_ge_443_of_ge_441 {p : ℕ} (hp : p.Prime) (h : 441 ≤ p) : 443 ≤ p := by
  by_contra hlt
  have hle : p ≤ 442 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_449_of_gt_443 {p : ℕ} (hp : p.Prime) (h : 443 < p) : 449 ≤ p := by
  by_contra hlt
  have hle : p ≤ 448 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_457_of_gt_449 {p : ℕ} (hp : p.Prime) (h : 449 < p) : 457 ≤ p := by
  by_contra hlt
  have hle : p ≤ 456 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_461_of_gt_457 {p : ℕ} (hp : p.Prime) (h : 457 < p) : 461 ≤ p := by
  by_contra hlt
  have hle : p ≤ 460 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_463_of_gt_461 {p : ℕ} (hp : p.Prime) (h : 461 < p) : 463 ≤ p := by
  by_contra hlt
  have hle : p ≤ 462 := by omega
  interval_cases p
  norm_num at hp

private lemma prime_ge_1151_of_ge_1145 {p : ℕ} (hp : p.Prime) (h : 1145 ≤ p) : 1151 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1150 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1163_of_ge_1155 {p : ℕ} (hp : p.Prime) (h : 1155 ≤ p) : 1163 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1162 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_le_2297_of_lt_2309 {p : ℕ} (hp : p.Prime) (h : p < 2309) : p ≤ 2297 := by
  by_contra hgt
  have hlo : 2298 ≤ p := by omega
  interval_cases p <;> norm_num at hp

private lemma p0_lt_1921 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :
    p0 < 1921 := by
  by_contra hge
  have h1921 : 1921 ≤ p0 := Nat.le_of_not_lt hge
  exact not_abundant_of_tail_ge (b0 := 1921) (b1 := 1923) (b2 := 1925) (b3 := 1927) (b4 := 1929)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    h1921 (by omega) (by omega) (by omega) (by omega) (by decide) hab

private lemma p1_lt_11733 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (h0 : 443 ≤ p0) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :
    p1 < 11733 := by
  by_contra hge
  have h11733 : 11733 ≤ p1 := Nat.le_of_not_lt hge
  exact not_abundant_of_tail_ge (b0 := 443) (b1 := 11733) (b2 := 11735) (b3 := 11737) (b4 := 11739)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    h0 h11733 (by omega) (by omega) (by omega) (by decide) hab

private lemma caseB_p1_le_2297 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (h0 : 1151 ≤ p0) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :
    p1 ≤ 2297 := by
  have hlt : p1 < 2309 := by
    by_contra hge
    exact not_abundant_of_tail_ge (b0 := 1151) (b1 := 2309) (b2 := 2311) (b3 := 2313) (b4 := 2315)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      h0 (Nat.le_of_not_lt hge) (by omega) (by omega) (by omega) (by decide) hab
  exact prime_le_2297_of_lt_2309 hp1 hlt

private lemma caseB_p2_lt_3473 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (h0 : 1151 ≤ p0) (h1 : 1153 ≤ p1) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :
    p2 < 3473 := by
  by_contra hge
  exact not_abundant_of_tail_ge (b0 := 1151) (b1 := 1153) (b2 := 3473) (b3 := 3475) (b4 := 3477)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    h0 h1 (Nat.le_of_not_lt hge) (by omega) (by omega) (by decide) hab

private lemma caseB_all_exps_one {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (h0 : 1151 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hlt : 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT) :
    e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
  have hsum : e0 + e1 + e2 + e3 + e4 ≤ 5 := by
    by_contra hge
    have h6 : 1 ≤ (e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1) := by omega
    have hpe : ∀ p e : ℕ, 1151 ≤ p → 1 ≤ e → p * 1151 ^ (e - 1) ≤ p ^ e := by
      intro p e hp he
      calc p * 1151 ^ (e - 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp _)
        _ = p ^ (e - 1 + 1) := by rw [pow_succ']
        _ = p ^ e := by rw [Nat.sub_add_cancel he]
    have hpow1 : 1151 ≤ 1151 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 1151) h6
    have hbound : 1155 * 1151 * 1151 * 1151 * 1151 * 1151 * 1151 ≤
        1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      calc 1155 * 1151 * 1151 * 1151 * 1151 * 1151 * 1151
          ≤ 1155 * p0 * p1 * p2 * p3 * p4 *
              1151 ^ ((e0 - 1) + (e1 - 1) + (e2 - 1) + (e3 - 1) + (e4 - 1)) := by
            have ha : 1155 * 1151 * 1151 * 1151 * 1151 * 1151 ≤ 1155 * p0 * p1 * p2 * p3 * p4 := by
              have h1 : 1151 ≤ p1 := by omega
              have h2 : 1151 ≤ p2 := by omega
              have h3 : 1151 ≤ p3 := by omega
              have h4 : 1151 ≤ p4 := by omega
              gcongr
            exact Nat.mul_le_mul ha hpow1
        _ = 1155 * (p0 * 1151 ^ (e0 - 1)) * (p1 * 1151 ^ (e1 - 1)) * (p2 * 1151 ^ (e2 - 1)) *
              (p3 * 1151 ^ (e3 - 1)) * (p4 * 1151 ^ (e4 - 1)) := by
            simp only [pow_add]; ring
        _ ≤ 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
            have l0 := hpe p0 e0 h0 he0
            have l1 := hpe p1 e1 (by omega) he1
            have l2 := hpe p2 e2 (by omega) he2
            have l3 := hpe p3 e3 (by omega) he3
            have l4 := hpe p4 e4 (by omega) he4
            gcongr
    have hbig : LIMIT ≤ 1155 * 1151 * 1151 * 1151 * 1151 * 1151 * 1151 := by decide
    omega
  omega

private lemma excess_bound_from_def_p4 {m p4 e4 : ℕ}
    (hm_pos : 0 < m) (hp4 : 463 ≤ p4) (_he4 : 1 ≤ e4)
    (hcop : Nat.Coprime m (p4 ^ e4)) (hp4_prime : p4.Prime)
    (hdef : m.Deficient) :
    231 * ((∑ d ∈ (m * p4 ^ e4).divisors, d) - 2 * (m * p4 ^ e4)) < m * p4 ^ e4 := by
  have hdef_lt : ∑ d ∈ m.divisors, d < 2 * m := by
    rw [Nat.Deficient] at hdef
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have hsig_mul : ∑ d ∈ (m * p4 ^ e4).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p4 e4 := by
    rw [sum_divisors_mul_of_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp4_prime]
  have hpe_lt : sigmaPE p4 e4 * (p4 - 1) < p4 * p4 ^ e4 := sigmaPE_mul_sub_lt (by omega) e4
  have hsig_lt : (∑ d ∈ (m * p4 ^ e4).divisors, d) * (p4 - 1) < 2 * p4 * (m * p4 ^ e4) := by
    rw [hsig_mul]
    calc (∑ d ∈ m.divisors, d) * sigmaPE p4 e4 * (p4 - 1)
        = (∑ d ∈ m.divisors, d) * (sigmaPE p4 e4 * (p4 - 1)) := by ring
      _ < (2 * m) * (p4 * p4 ^ e4) := Nat.mul_lt_mul'' hdef_lt hpe_lt
      _ = 2 * p4 * (m * p4 ^ e4) := by ring
  set n := m * p4 ^ e4
  set σ := ∑ d ∈ n.divisors, d
  have hn_pos : 0 < n := Nat.mul_pos hm_pos (Nat.pow_pos (by omega))
  by_cases hab : 2 * n < σ
  · have hsub : (σ - 2 * n) * (p4 - 1) < 2 * n := by
      have h1 : (σ - 2 * n) * (p4 - 1) + 2 * n * (p4 - 1) = σ * (p4 - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : 2 * p4 * n = 2 * n * (p4 - 1) + 2 * n := by
        have hp4eq : p4 = (p4 - 1) + 1 := by omega
        calc 2 * p4 * n = 2 * ((p4 - 1) + 1) * n := by rw [← hp4eq]
          _ = 2 * n * (p4 - 1) + 2 * n := by ring
      omega
    have h462 : 462 * (σ - 2 * n) ≤ (σ - 2 * n) * (p4 - 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have : σ - 2 * n = 0 := by omega
    omega

/- ### Part 2: `D1155` subset-sum coverage, `pair_shift_cover`, and multiplicative lifts -/

private lemma pseudoperfect_of_excess_subset_sum {n : ℕ}
    (hn : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsum_prop : ∑ d ∈ n.properDivisors, d = (∑ d ∈ n.divisors, d) - n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff hTsub (f := id)
  simp only [id_eq] at hsplit
  omega

private lemma mem_properDivisors_of_mul {d m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) (hd : d ∣ m) :
    d ∈ (m * k).properDivisors := by
  refine Nat.mem_properDivisors.mpr ⟨dvd_trans hd ⟨k, rfl⟩, ?_⟩
  have hle : d ≤ m := Nat.le_of_dvd hm hd
  nlinarith

private def D1155 : Finset ℕ := (1155 : ℕ).divisors

private lemma D1155_dvd {d : ℕ} (hd : d ∈ D1155) : d ∣ 1155 :=
  (Nat.mem_divisors.mp hd).1

private lemma mem_D1155_of_dvd {d : ℕ} (h : d ∣ 1155) : d ∈ D1155 :=
  Nat.mem_divisors.mpr ⟨h, by decide⟩

private lemma sub_D1155_of_all {S : Finset ℕ} (h : ∀ d ∈ S, d ∣ 1155) : S ⊆ D1155 :=
  fun _ hd => mem_D1155_of_dvd (h _ hd)

private lemma cover_insert_step {S : Finset ℕ} {a L U : ℕ}
    (ha : a ∉ S) (hstep : L + a ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U + a → ∃ T ⊆ insert a S, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · rcases hcov t ht1 hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, Finset.Subset.trans hTsub (Finset.subset_insert a S), hTsum⟩
  · rcases hcov (t - a) (by omega) (by omega) with ⟨T, hTsub, hTsum⟩
    refine ⟨insert a T, Finset.insert_subset_insert a hTsub, ?_⟩
    rw [Finset.sum_insert (fun h => ha (hTsub h)), hTsum]; omega

private def d1155PropList : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private lemma d1155PropList_toFinset_sub : d1155PropList.toFinset ⊆ D1155 :=
  sub_D1155_of_all (by decide)

private lemma d1155_base_cov :
    ∀ t, 3 ≤ t → t ≤ 24 → ∃ T ⊆ ({1, 3, 5, 7, 11} : Finset ℕ), ∑ d ∈ T, d = t := by
  intro t h1 h2
  interval_cases t
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide⟩
  · exact ⟨{3, 7}, by decide, by decide⟩
  · exact ⟨{11}, by decide, by decide⟩
  · exact ⟨{1, 11}, by decide, by decide⟩
  · exact ⟨{1, 5, 7}, by decide, by decide⟩
  · exact ⟨{3, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 11}, by decide, by decide⟩
  · exact ⟨{5, 11}, by decide, by decide⟩
  · exact ⟨{1, 5, 11}, by decide, by decide⟩
  · exact ⟨{7, 11}, by decide, by decide⟩
  · exact ⟨{1, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11}, by decide, by decide⟩
  · exact ⟨{3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
  · exact ⟨{5, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 11}, by decide, by decide⟩

private lemma d1155PropList_cov :
    ∀ t, 3 ≤ t → t ≤ 1146 → ∃ T ⊆ d1155PropList.toFinset, ∑ d ∈ T, d = t := by
  have h1 := cover_insert_step (a := 15) (by decide) (by omega) d1155_base_cov
  have h2 := cover_insert_step (a := 21) (by decide) (by omega) h1
  have h3 := cover_insert_step (a := 33) (by decide) (by omega) h2
  have h4 := cover_insert_step (a := 35) (by decide) (by omega) h3
  have h5 := cover_insert_step (a := 55) (by decide) (by omega) h4
  have h6 := cover_insert_step (a := 77) (by decide) (by omega) h5
  have h7 := cover_insert_step (a := 105) (by decide) (by omega) h6
  have h8 := cover_insert_step (a := 165) (by decide) (by omega) h7
  have h9 := cover_insert_step (a := 231) (by decide) (by omega) h8
  have h10 := cover_insert_step (a := 385) (by decide) (by omega) h9
  have hsub :
      insert 385 (insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35
        (insert 33 (insert 21 (insert 15 ({1, 3, 5, 7, 11} : Finset ℕ)))))))))) ⊆
      d1155PropList.toFinset := by decide
  intro t ht1 ht2
  rcases h10 t ht1 (by omega) with ⟨T, hTsub, hTsum⟩
  exact ⟨T, Finset.Subset.trans hTsub hsub, hTsum⟩

private lemma D1155_cov_lo :
    ∀ t, 3 ≤ t → t ≤ 1146 → ∃ T ⊆ D1155, ∑ d ∈ T, d = t := by
  intro t h1 h2
  rcases d1155PropList_cov t h1 h2 with ⟨T, hsub, hsum⟩
  exact ⟨T, Finset.Subset.trans hsub d1155PropList_toFinset_sub, hsum⟩

private lemma D1155_cov_hi :
    ∀ t, 1158 ≤ t → t ≤ 2301 → ∃ T ⊆ D1155, ∑ d ∈ T, d = t := by
  intro t h1 h2
  rcases d1155PropList_cov (t - 1155) (by omega) (by omega) with ⟨T, hsub, hsum⟩
  have h1155_not : 1155 ∉ T := by
    intro hmem
    have hnot : (1155 : ℕ) ∉ d1155PropList.toFinset := by decide
    exact hnot (hsub hmem)
  refine ⟨insert 1155 T, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact mem_D1155_of_dvd (by decide)
    · exact d1155PropList_toFinset_sub (hsub hxT)
  · rw [Finset.sum_insert h1155_not, hsum]; omega

private def inD1155 (x : ℕ) : Bool :=
  decide (x ≤ 2304) &&
  (x != 2) && (x != 1147) && (x != 1150) && (x != 1151) && (x != 1152) &&
  (x != 1153) && (x != 1154) && (x != 1157) && (x != 2302)

private lemma D1155_cov_of_inD1155 {x : ℕ} (hx : inD1155 x = true) :
    ∃ T ⊆ D1155, ∑ d ∈ T, d = x := by
  simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hle, h2⟩, h1147⟩, h1150⟩, h1151⟩, h1152⟩, h1153⟩, h1154⟩, h1157⟩, h2302⟩
  by_cases hlo : 3 ≤ x ∧ x ≤ 1146
  · exact D1155_cov_lo x hlo.1 hlo.2
  · by_cases hhi : 1158 ≤ x ∧ x ≤ 2301
    · exact D1155_cov_hi x hhi.1 hhi.2
    · have hspec : x = 0 ∨ x = 1 ∨ x = 1148 ∨ x = 1149 ∨ x = 1155 ∨ x = 1156 ∨ x = 2303 ∨ x = 2304 := by omega
      rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{1155}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{1, 1155}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155}, sub_D1155_of_all (by decide), by decide⟩
      · exact ⟨{1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155}, sub_D1155_of_all (by decide), by decide⟩

private lemma D1155_cov_mod12 {x : ℕ} (hx : x ≤ 2304) (hmod : x % 12 = 6) :
    ∃ T ⊆ D1155, ∑ d ∈ T, d = x := by
  apply D1155_cov_of_inD1155
  simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  omega

private lemma not_inD1155_odd {x : ℕ} (hodd : x % 2 = 1) (hx : x ≤ 2304) (h : inD1155 x = false) :
    x = 1147 ∨ x = 1151 ∨ x = 1153 ∨ x = 1157 := by
  by_contra hne
  have ht : inD1155 x = true := by
    simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  rw [ht] at h; exact Bool.noConfusion h

private lemma not_inD1155_even {x : ℕ} (heven : x % 2 = 0) (hx : x ≤ 2304) (h : inD1155 x = false) :
    x = 2 ∨ x = 1150 ∨ x = 1152 ∨ x = 1154 ∨ x = 2302 := by
  by_contra hne
  have ht : inD1155 x = true := by
    simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  rw [ht] at h; exact Bool.noConfusion h

private lemma shift_D1155_cov {S T0 : Finset ℕ} {u t : ℕ}
    (hDsub : D1155 ⊆ S) (hT0sub : T0 ⊆ S) (hT0disj : Disjoint T0 D1155)
    (hT0sum : ∑ d ∈ T0, d = u) (hu : u ≤ t) (hhi : inD1155 (t - u) = true) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  rcases D1155_cov_of_inD1155 hhi with ⟨T1, hT1sub, hT1sum⟩
  refine ⟨T0 ∪ T1, Finset.union_subset hT0sub (Finset.Subset.trans hT1sub hDsub), ?_⟩
  rw [Finset.sum_union (Finset.disjoint_of_subset_right hT1sub hT0disj), hT0sum, hT1sum]; omega

private lemma pair_shift_cover {S T1 T2 : Finset ℕ} {u v : ℕ}
    (hDsub : D1155 ⊆ S)
    (h1sub : T1 ⊆ S) (h1disj : Disjoint T1 D1155) (h1sum : ∑ d ∈ T1, d = u)
    (h2sub : T2 ⊆ S) (h2disj : Disjoint T2 D1155) (h2sum : ∑ d ∈ T2, d = v)
    (huv : u < v)
    (hdiff : v - u = 8 ∨ v - u = 9 ∨ (11 ≤ v - u ∧ v - u ≤ 1144) ∨ v - u = 1146 ∨ v - u = 1147) :
    ∀ t, u + 3 ≤ t → t ≤ v + 2301 → ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hc1 : inD1155 (t - u) = true
  · exact shift_D1155_cov hDsub h1sub h1disj h1sum (by omega) hc1
  · have hfa : inD1155 (t - u) = false := Bool.eq_false_iff.mpr hc1
    have hc2 : v ≤ t ∧ inD1155 (t - v) = true := by
      simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      by_cases hle1 : t - u ≤ 2304
      · by_cases hp : (t - u) % 2 = 1
        · have := not_inD1155_odd hp hle1 hfa; omega
        · have := not_inD1155_even (by omega) hle1 hfa; omega
      · omega
    exact shift_D1155_cov hDsub h2sub h2disj h2sum hc2.1 hc2.2

private def ChainOk (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | U, a :: rest => L + a ≤ U + 1 ∧ ChainOk L (U + a) rest

private lemma cover_extend_list :
    ∀ (xs : List ℕ) (S : Finset ℕ) (L U : ℕ),
      xs.Nodup → (∀ x ∈ xs, x ∉ S) → ChainOk L U xs →
      (∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t) →
      ∀ t, L ≤ t → t ≤ U + xs.sum → ∃ T ⊆ S ∪ xs.toFinset, ∑ d ∈ T, d = t := by
  intro xs
  induction xs with
  | nil =>
    intro S L U _ _ _ hcov t ht1 ht2
    simpa using hcov t ht1 (by simpa using ht2)
  | cons a rest ih =>
    intro S L U hnd hdisj hch hcov t ht1 ht2
    rw [List.nodup_cons] at hnd
    rcases hch with ⟨hstep, hch_rest⟩
    have haS : a ∉ S := hdisj a (List.mem_cons_self ..)
    have hcov1 := cover_insert_step haS hstep hcov
    have hdisj1 : ∀ x ∈ rest, x ∉ insert a S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxS
    have hcov2 := ih (insert a S) L (U + a) hnd.2 hdisj1 hch_rest hcov1 t ht1
      (by simpa [List.sum_cons, Nat.add_assoc] using ht2)
    rcases hcov2 with ⟨T, hTsub, hTsum⟩
    refine ⟨T, Finset.Subset.trans hTsub ?_, hTsum⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
    tauto

private lemma cover_mul_step_gen {B : Finset ℕ} {m q L LB U : ℕ}
    (hq : 2 ≤ q) (hcop : ∀ b ∈ B, ¬ q ∣ b)
    (hBsub : ∀ b ∈ B, b ∣ m)
    (hBcov : ∀ r, LB ≤ r → r ≤ LB + (q - 1) → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hm_pos : 0 < m)
    (hgap : LB + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ q * U → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · rcases hcov t ht1 hle with ⟨T, hTsub, hTsum⟩
    refine ⟨T, ?_, hTsum⟩
    intro x hx
    exact mem_properDivisors_of_mul hm_pos hq (Nat.mem_properDivisors.mp (hTsub hx)).1
  · set r0 := (t - LB) % q
    set r := LB + r0
    have hr0_lt : r0 < q := Nat.mod_lt _ (by omega)
    have hLB_le : LB ≤ t := by omega
    have hmod_le : r0 ≤ t - LB := Nat.mod_le (t - LB) q
    have hr_le : r ≤ t := by omega
    have htr_dvd : q ∣ (t - r) := by
      have h1 : t - LB = q * ((t - LB) / q) + r0 := (Nat.div_add_mod (t - LB) q).symm
      exact ⟨(t - LB) / q, by omega⟩
    set k := (t - r) / q
    have hqk : q * k = t - r := Nat.mul_div_cancel' htr_dvd
    have hk_lo : L ≤ k := by
      have h1 : q * L < q * (k + 1) := by
        have hmul : q * (k + 1) = q * k + q := by ring
        omega
      have h2 : L < k + 1 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hk_hi : k ≤ U := Nat.le_of_mul_le_mul_left (by omega : q * k ≤ q * U) (by omega)
    rcases hBcov r (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
    rcases hcov k hk_lo hk_hi with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (fun d => d * q)
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact hcop (y * q) (hT1sub hx1) ⟨y, by ring⟩
    refine ⟨T1 ∪ T2', ?_, ?_⟩
    · refine Finset.union_subset ?_ ?_
      · intro x hx
        exact mem_properDivisors_of_mul hm_pos hq (hBsub x (hT1sub hx))
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' := Nat.mem_properDivisors.mp (hT2sub hy)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hy'.1 q, Nat.mul_lt_mul_of_pos_right hy'.2 (by omega)⟩
    · rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : ∑ d ∈ T2', d = q * k := by
        rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
        rw [← Finset.sum_mul, hT2sum]; ring
      rw [hsum2, hqk]; omega

private lemma cover_mul_prime_pow_gen {B : Finset ℕ} {m q L LB U : ℕ}
    (hq : 2 ≤ q) (hcop : ∀ b ∈ B, ¬ q ∣ b)
    (hBsub : ∀ b ∈ B, b ∣ m)
    (hBcov : ∀ r, LB ≤ r → r ≤ LB + (q - 1) → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hm_pos : 0 < m)
    (hgap : LB + q * L ≤ U + 1) :
    ∀ k : ℕ,
      (∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) →
      ∀ t, L ≤ t → t ≤ q ^ k * U → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    intro hcov t ht1 ht2
    simpa using hcov t ht1 (by simpa using ht2)
  | succ k ih =>
    intro hcov
    have hprev := ih hcov
    have hU_le : U ≤ q ^ k * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hstep := cover_mul_step_gen (m := m * q ^ k) (q := q) (L := L) (LB := LB) (U := q ^ k * U)
      hq hcop (fun b hb => dvd_trans (hBsub b hb) ⟨q ^ k, rfl⟩) hBcov
      (Nat.mul_pos hm_pos (Nat.pow_pos (by omega))) (by omega) hprev
    intro t ht1 ht2
    have hmul : (m * q ^ k) * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hpow : q * (q ^ k * U) = q ^ (k + 1) * U := by rw [pow_succ']; ring
    rw [← hmul]
    exact hstep t ht1 (by rw [hpow]; exact ht2)

private lemma cov_chain_nat {S : Finset ℕ} {a0 step width : ℕ}
    (hstep : step ≤ width + 1) :
    ∀ n : ℕ,
      (∀ i, i ≤ n → ∀ t, a0 + i * step ≤ t → t ≤ a0 + i * step + width →
        ∃ T ⊆ S, ∑ d ∈ T, d = t) →
      ∀ t, a0 ≤ t → t ≤ a0 + n * step + width → ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  intro n
  induction n with
  | zero =>
    intro h t ht1 ht2
    exact h 0 (le_refl 0) t (by simpa using ht1) (by simpa using ht2)
  | succ n ih =>
    intro h t ht1 ht2
    by_cases hle : t ≤ a0 + n * step + width
    · exact ih (fun i hi => h i (by omega)) t ht1 hle
    · have hmul : (n + 1) * step = n * step + step := by ring
      exact h (n + 1) (le_refl _) t (by omega) ht2

private lemma ge_three_of_mod_12_eq_6 {x : ℕ} (h : x % 12 = 6) : 3 ≤ x := by omega

private lemma mul_1155_le_1146_of_231 {Δ n : ℕ} (h : 231 * Δ < n) : 1155 * Δ ≤ 1146 * n := by
  omega

/- ### Part 3: Case A (`443 ≤ p0 ≤ 1143`) — complete uniform closure with zero residual cases -/

private lemma caseA_m0_cover {p0 : ℕ} (hp0 : p0.Prime) (hlo : 443 ≤ p0) (hhi : p0 ≤ 1143) :
    ∀ t, 3 ≤ t → t ≤ 1146 * p0 + 2301 →
      ∃ T ⊆ (1155 * p0).properDivisors, ∑ d ∈ T, d = t := by
  set S : Finset ℕ := (1155 * p0).properDivisors
  have hDsub : D1155 ⊆ S := by
    intro d hd
    exact mem_properDivisors_of_mul (by decide) (by omega) (D1155_dvd hd)
  have hdisj_p0 : ∀ T0 : Finset ℕ, T0 ⊆ d1155PropList.toFinset →
      Disjoint (T0.image (· * p0)) D1155 := by
    intro T0 _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
    exact not_dvd_1155_of_prime_ge_443 hp0 hlo (dvd_trans ⟨d, by ring⟩ (D1155_dvd hx2))
  have hsub_p0 : ∀ T0 : Finset ℕ, T0 ⊆ d1155PropList.toFinset →
      T0.image (· * p0) ⊆ S := by
    intro T0 hT0 x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hd1155 : d ∣ 1155 := D1155_dvd (d1155PropList_toFinset_sub (hT0 hd))
    have hd_lt : d < 1155 := by
      have hmem : d ∈ d1155PropList.toFinset := hT0 hd
      have hle : ∀ y ∈ d1155PropList.toFinset, y < 1155 := by decide
      exact hle d hmem
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hd1155 p0, Nat.mul_lt_mul_of_pos_right hd_lt (by omega)⟩
  have hmul_cov : ∀ k r : ℕ, (k = 0 ∨ k = 1 ∨ (3 ≤ k ∧ k ≤ 1146)) →
      ((3 ≤ r ∧ r ≤ 1146) ∨ (1158 ≤ r ∧ r ≤ 2301)) →
      ∃ T ⊆ S, ∑ d ∈ T, d = k * p0 + r := by
    intro k r hk hr
    have hr_cov : ∃ Tr ⊆ D1155, ∑ d ∈ Tr, d = r := by
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact D1155_cov_lo r h1 h2
      · exact D1155_cov_hi r h1 h2
    rcases hr_cov with ⟨Tr, hTr_sub, hTr_sum⟩
    have hk_cov : ∃ Tk ⊆ d1155PropList.toFinset, ∑ d ∈ Tk, d = k := by
      rcases hk with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
      · exact d1155PropList_cov k h1 h2
    rcases hk_cov with ⟨Tk, hTk_sub, hTk_sum⟩
    set Tkp := Tk.image (· * p0)
    refine ⟨Tkp ∪ Tr, Finset.union_subset (hsub_p0 Tk hTk_sub) (Finset.Subset.trans hTr_sub hDsub), ?_⟩
    rw [Finset.sum_union (Finset.disjoint_of_subset_right hTr_sub (hdisj_p0 Tk hTk_sub)), hTr_sum]
    have hsum1 : ∑ d ∈ Tkp, d = k * p0 := by
      rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
      rw [← Finset.sum_mul, hTk_sum]
    rw [hsum1]
  intro t ht1 ht2
  by_cases c1 : t ≤ 1146
  · simpa using hmul_cov 0 t (Or.inl rfl) (Or.inl ⟨ht1, c1⟩)
  · by_cases c2 : t ≤ 1157
    · have h := hmul_cov 1 (t - p0) (Or.inr (Or.inl rfl)) (Or.inl ⟨by omega, by omega⟩)
      rcases h with ⟨T, hT, hs⟩
      exact ⟨T, hT, by omega⟩
    · by_cases c3 : t ≤ 2301
      · simpa using hmul_cov 0 t (Or.inl rfl) (Or.inr ⟨by omega, c3⟩)
      · by_cases c4 : t ≤ p0 + 2301
        · have h := hmul_cov 1 (t - p0) (Or.inr (Or.inl rfl)) (Or.inr ⟨by omega, by omega⟩)
          rcases h with ⟨T, hT, hs⟩
          exact ⟨T, hT, by omega⟩
        · by_cases c5 : t ≤ 3 * p0 + 1146
          · have h := hmul_cov 3 (t - 3 * p0) (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl ⟨by omega, by omega⟩)
            rcases h with ⟨T, hT, hs⟩
            exact ⟨T, hT, by omega⟩
          · by_cases c6 : t ≤ 3 * p0 + 1157
            · have h := hmul_cov 4 (t - 4 * p0) (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl ⟨by omega, by omega⟩)
              rcases h with ⟨T, hT, hs⟩
              exact ⟨T, hT, by omega⟩
            · set q := (t - 1158) / p0
              set rem := (t - 1158) % p0
              have hdiv : p0 * q + rem = t - 1158 := Nat.div_add_mod (t - 1158) p0
              have hrem_lt : rem < p0 := Nat.mod_lt _ (by omega)
              have hq_ge3 : 3 ≤ q := by
                have h3 : 3 * p0 ≤ t - 1158 := by omega
                have : 3 * p0 < (q + 1) * p0 := by
                  have : (q + 1) * p0 = p0 * q + p0 := by ring
                  omega
                have := Nat.lt_of_mul_lt_mul_right this
                omega
              by_cases hq_le : q ≤ 1146
              · have h := hmul_cov q (1158 + rem) (Or.inr (Or.inr ⟨hq_ge3, hq_le⟩))
                  (Or.inr ⟨by omega, by omega⟩)
                rcases h with ⟨T, hT, hs⟩
                have heq : q * p0 + (1158 + rem) = t := by
                  have : q * p0 = p0 * q := Nat.mul_comm q p0
                  omega
                exact ⟨T, hT, by rw [hs, heq]⟩
              · have hge1147 : 1147 * p0 ≤ p0 * q := by
                  rw [Nat.mul_comm p0 q]
                  exact Nat.mul_le_mul_right p0 (by omega)
                have h := hmul_cov 1146 (t - 1146 * p0) (Or.inr (Or.inr ⟨by omega, by omega⟩))
                  (Or.inr ⟨by omega, by omega⟩)
                rcases h with ⟨T, hT, hs⟩
                exact ⟨T, hT, by omega⟩

private lemma caseA_p_bounds {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 443 ≤ p0)
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hlt : 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) :
    p1 < 11733 ∧ p2 ≤ 16327 ∧ p3 ≤ 97594 ∧ p4 ≤ 20660975 := by
  have hp1_449 : 449 ≤ p1 := prime_ge_449_of_gt_443 hp1 (by omega)
  have hp2_457 : 457 ≤ p2 := prime_ge_457_of_gt_449 hp2 (by omega)
  have hp3_461 : 461 ≤ p3 := prime_ge_461_of_gt_457 hp3 (by omega)
  have _hp4_463 : 463 ≤ p4 := prime_ge_463_of_gt_461 hp4 (by omega)
  have hp1_lt : p1 < 11733 := p1_lt_11733 h0l h12 h23 h34 hab
  have hp2_le : p2 ≤ 16327 := by
    by_contra hgt
    have hbound : 1155 * 443 * 449 * 16328 * 16328 * 16328 ≤
        1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp0e : 443 ≤ p0 ^ e0 := le_trans h0l (Nat.le_self_pow (by omega) p0)
      have hp1e : 449 ≤ p1 ^ e1 := le_trans hp1_449 (Nat.le_self_pow (by omega) p1)
      have hp2e : 16328 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
      have hp3e : 16328 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have hp4e : 16328 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      gcongr
    have hbig : LIMIT ≤ 1155 * 443 * 449 * 16328 * 16328 * 16328 := by decide
    omega
  have hp3_le : p3 ≤ 97594 := by
    by_contra hgt
    have hbound : 1155 * 443 * 449 * 457 * 97595 * 97595 ≤
        1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp0e : 443 ≤ p0 ^ e0 := le_trans h0l (Nat.le_self_pow (by omega) p0)
      have hp1e : 449 ≤ p1 ^ e1 := le_trans hp1_449 (Nat.le_self_pow (by omega) p1)
      have hp2e : 457 ≤ p2 ^ e2 := le_trans hp2_457 (Nat.le_self_pow (by omega) p2)
      have hp3e : 97595 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have hp4e : 97595 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      gcongr
    have hbig : LIMIT ≤ 1155 * 443 * 449 * 457 * 97595 * 97595 := by decide
    omega
  have hp4_le : p4 ≤ 20660975 := by
    by_contra hgt
    have hbound : 1155 * 443 * 449 * 457 * 461 * 20660976 ≤
        1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hp0e : 443 ≤ p0 ^ e0 := le_trans h0l (Nat.le_self_pow (by omega) p0)
      have hp1e : 449 ≤ p1 ^ e1 := le_trans hp1_449 (Nat.le_self_pow (by omega) p1)
      have hp2e : 457 ≤ p2 ^ e2 := le_trans hp2_457 (Nat.le_self_pow (by omega) p2)
      have hp3e : 461 ≤ p3 ^ e3 := le_trans hp3_461 (Nat.le_self_pow (by omega) p3)
      have hp4e : 20660976 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      gcongr
    have hbig : LIMIT ≤ 1155 * 443 * 449 * 457 * 461 * 20660976 := by decide
    omega
  exact ⟨hp1_lt, hp2_le, hp3_le, hp4_le⟩

private lemma caseA_lift_step {m U q e : ℕ}
    (hm_pos : 0 < m) (hq : q.Prime) (hcop : Nat.Coprime m q)
    (hgap : 3 + q * 3 ≤ U + 1)
    (hcov : ∀ t, 3 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, 3 ≤ t → t ≤ q ^ e * U → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t :=
  cover_mul_prime_pow_gen (B := m.properDivisors) (m := m) (q := q) (L := 3) (LB := 3) (U := U)
    hq.two_le
    (fun b hb hqb => hq.coprime_iff_not_dvd.mp hcop.symm
      (dvd_trans hqb (Nat.mem_properDivisors.mp hb).1))
    (fun b hb => (Nat.mem_properDivisors.mp hb).1)
    (fun r h1 h2 => hcov r h1 (by have := hq.two_le; omega))
    hm_pos hgap e hcov

private lemma caseA_cov_012 {p0 p1 p2 e1 e2 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h0l : 443 ≤ p0) (h0h : p0 ≤ 1143)
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (hp1_lt : p1 < 11733) (hp2_le : p2 ≤ 16327) :
    ∀ t, 3 ≤ t → t ≤ p2 ^ e2 * (p1 ^ e1 * (1146 * p0)) →
      ∃ T ⊆ (1155 * p0 * p1 ^ e1 * p2 ^ e2).properDivisors, ∑ d ∈ T, d = t := by
  have hm0_pos : 0 < 1155 * p0 := Nat.mul_pos (by decide) (by omega)
  have hcov0 : ∀ t, 3 ≤ t → t ≤ 1146 * p0 → ∃ T ⊆ (1155 * p0).properDivisors, ∑ d ∈ T, d = t :=
    fun t h1 h2 => caseA_m0_cover hp0 h0l h0h t h1 (by omega)
  have hcop01 : Nat.Coprime (1155 * p0) p1 :=
    (coprime_1155_of_prime_ge_443 hp1 (by omega)).mul_left
      ((Nat.coprime_primes hp0 hp1).mpr (by omega))
  have hcov1 := caseA_lift_step hm0_pos hp1 hcop01 (by omega) hcov0 (e := e1)
  have hm1_pos : 0 < 1155 * p0 * p1 ^ e1 := Nat.mul_pos hm0_pos (Nat.pow_pos (by omega))
  have hU1_lo : 507678 ≤ p1 ^ e1 * (1146 * p0) :=
    le_trans (by omega : 507678 ≤ 1146 * p0) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hcop12 : Nat.Coprime (1155 * p0 * p1 ^ e1) p2 :=
    ((coprime_1155_of_prime_ge_443 hp2 (by omega)).mul_left
      ((Nat.coprime_primes hp0 hp2).mpr (by omega))).mul_left
      (((Nat.coprime_primes hp1 hp2).mpr (by omega)).pow_left _)
  exact caseA_lift_step hm1_pos hp2 hcop12 (by omega) hcov1 (e := e2)

private lemma caseA_cov_345 {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 443 ≤ p0) (h0h : p0 ≤ 1143)
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1)
    (hp1_449 : 449 ≤ p1) (hp1_lt : p1 < 11733) (hp2_le : p2 ≤ 16327)
    (hp3_le : p3 ≤ 97594) (hp4_le : p4 ≤ 20660975) :
    ∀ t, 3 ≤ t → 1155 * t ≤ 1146 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) →
      ∃ T ⊆ (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, ∑ d ∈ T, d = t := by
  have hcov2 := caseA_cov_012 (e1 := e1) (e2 := e2) hp0 hp1 hp2 h0l h0h h01 h12 hp1_lt hp2_le
  have hm2_pos : 0 < 1155 * p0 * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))
  have hU1_big : 227947422 ≤ p1 ^ e1 * (1146 * p0) := by
    have h1 : 449 ≤ p1 ^ e1 := le_trans hp1_449 (Nat.le_self_pow (by omega) p1)
    have h2 : 507678 ≤ 1146 * p0 := by omega
    exact le_trans (by decide : 227947422 ≤ 449 * 507678) (Nat.mul_le_mul h1 h2)
  have hU2_big : 227947422 ≤ p2 ^ e2 * (p1 ^ e1 * (1146 * p0)) :=
    le_trans hU1_big (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hcop23 : Nat.Coprime (1155 * p0 * p1 ^ e1 * p2 ^ e2) p3 :=
    ((((coprime_1155_of_prime_ge_443 hp3 (by omega)).mul_left
      ((Nat.coprime_primes hp0 hp3).mpr (by omega))).mul_left
      (((Nat.coprime_primes hp1 hp3).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2 hp3).mpr (by omega)).pow_left _))
  have hcov3 := caseA_lift_step hm2_pos hp3 hcop23 (by omega) hcov2 (e := e3)
  have hm3_pos : 0 < 1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos (by omega))
  have hU3_big : 227947422 ≤ p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0))) :=
    le_trans hU2_big (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hcop34 : Nat.Coprime (1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) p4 :=
    (((((coprime_1155_of_prime_ge_443 hp4 (by omega)).mul_left
      ((Nat.coprime_primes hp0 hp4).mpr (by omega))).mul_left
      (((Nat.coprime_primes hp1 hp4).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2 hp4).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp3 hp4).mpr (by omega)).pow_left _))
  have hcov4 := caseA_lift_step hm3_pos hp4 hcop34 (by omega) hcov3 (e := e4)
  have hm4_pos : 0 < 1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos (by omega))
  have hU4_big : 227947422 ≤ p4 ^ e4 * (p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0)))) :=
    le_trans hU3_big (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hcov5 := cover_mul_prime_pow_gen (B := D1155)
    (m := 1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (q := p0) (L := 3) (LB := 3)
    (U := p4 ^ e4 * (p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0)))))
    (by omega)
    (fun b hb hpb => not_dvd_1155_of_prime_ge_443 hp0 h0l (dvd_trans hpb (D1155_dvd hb)))
    (fun b hb => dvd_trans (D1155_dvd hb)
      ⟨p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩)
    (fun r h1 h2 => D1155_cov_lo r h1 (by omega))
    hm4_pos (by omega) (e0 - 1) hcov4
  have hpow : p0 * p0 ^ (e0 - 1) = p0 ^ e0 := by
    rw [← pow_succ', Nat.sub_add_cancel he0]
  have hm5_eq : 1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p0 ^ (e0 - 1) =
      1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    calc 1155 * p0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p0 ^ (e0 - 1)
        = 1155 * (p0 * p0 ^ (e0 - 1)) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
      _ = 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by rw [hpow]
  have hU5_eq : 1155 * (p0 ^ (e0 - 1) * (p4 ^ e4 * (p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0)))))) =
      1146 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
    calc 1155 * (p0 ^ (e0 - 1) * (p4 ^ e4 * (p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0))))))
        = 1146 * (1155 * (p0 * p0 ^ (e0 - 1)) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
      _ = 1146 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by rw [hpow]
  intro t ht1 ht2
  have ht2' : t ≤ p0 ^ (e0 - 1) * (p4 ^ e4 * (p3 ^ e3 * (p2 ^ e2 * (p1 ^ e1 * (1146 * p0))))) :=
    Nat.le_of_mul_le_mul_left (by rw [hU5_eq]; exact ht2) (by decide : 0 < 1155)
  rcases hcov5 t ht1 ht2' with ⟨T, hTsub, hTsum⟩
  rw [hm5_eq] at hTsub
  exact ⟨T, hTsub, hTsum⟩

private lemma caseA_close {p0 p1 p2 p3 p4 e0 e1 e2 e3 e4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 443 ≤ p0) (h0h : p0 ≤ 1143)
    (h01 : p0 + 2 ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hlt : 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4)
    (hdef : ∀ d ∈ (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient) :
    (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Pseudoperfect := by
  rcases caseA_p_bounds hp1 hp2 hp3 hp4 h0l h01 h12 h23 h34 he0 he1 he2 he3 he4 hlt hab with
    ⟨hp1_lt, hp2_le, hp3_le, hp4_le⟩
  have hp1_449 : 449 ≤ p1 := prime_ge_449_of_gt_443 hp1 (by omega)
  have hp4_463 : 463 ≤ p4 :=
    prime_ge_463_of_gt_461 hp4 (by
      have := prime_ge_457_of_gt_449 hp2 (by omega)
      have := prime_ge_461_of_gt_457 hp3 (by omega)
      omega)
  have hcov := caseA_cov_345 (e2 := e2) (e3 := e3) (e4 := e4) hp0 hp1 hp2 hp3 hp4 h0l h0h
    h01 h12 h23 h34 he0 he1 hp1_449 hp1_lt hp2_le hp3_le hp4_le
  set n := 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  have hsig : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 :=
    sigma_6_factors hp0 hp1 hp2 hp3 hp4 h0l (by omega) (by omega) (by omega) (by omega)
  set m_pre := 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  have hm_pre_pos : 0 < m_pre :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hcop_pre : Nat.Coprime m_pre (p4 ^ e4) :=
    (((((coprime_1155_of_prime_ge_443 hp4 (by omega)).pow_right _).mul_left
      (coprime_prime_pow_both hp0 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp1 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp2 hp4 (by omega))).mul_left
      (coprime_prime_pow_both hp3 hp4 (by omega))
  have hm_pre_prop : m_pre ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ e4, rfl⟩, ?_⟩
    have hp4_gt1 : 1 < p4 ^ e4 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) p4)
    exact lt_mul_of_one_lt_right hm_pre_pos hp4_gt1
  have h231 : 231 * ((∑ d ∈ n.divisors, d) - 2 * n) < n :=
    excess_bound_from_def_p4 hm_pre_pos hp4_463 he4 hcop_pre hp4 (hdef m_pre hm_pre_prop)
  have hodd_n : n % 2 = 1 := by
    dsimp only [n]
    exact odd_mul (odd_mul (odd_mul (odd_mul (odd_mul (by decide)
      (odd_pow (prime_odd_of_ge_3 hp0 (by omega))))
      (odd_pow (prime_odd_of_ge_3 hp1 (by omega))))
      (odd_pow (prime_odd_of_ge_3 hp2 (by omega))))
      (odd_pow (prime_odd_of_ge_3 hp3 (by omega))))
      (odd_pow (prime_odd_of_ge_3 hp4 (by omega)))
  have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 1155)
    ⟨p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by dsimp only [n]; ring⟩
  have h4s : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig]; exact dvd_trans (by decide : 4 ∣ 2304)
      ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have h3s : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig]; exact dvd_trans (by decide : 3 ∣ 2304)
      ⟨sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have hmod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 :=
    delta_congr_6_mod_12 hodd_n h3n h4s h3s (by rw [hsig]; exact hab)
  have hD_lo : 3 ≤ (∑ d ∈ n.divisors, d) - 2 * n := ge_three_of_mod_12_eq_6 hmod12
  have hD_hi : 1155 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ 1146 * n := mul_1155_le_1146_of_231 h231
  rcases hcov ((∑ d ∈ n.divisors, d) - 2 * n) hD_lo hD_hi with ⟨T, hTsub, hTsum⟩
  have hn_pos : 0 < n := Nat.mul_pos hm_pre_pos (Nat.pow_pos (by omega : 0 < p4))
  exact pseudoperfect_of_excess_subset_sum hn_pos (by rw [hsig]; exact hab) T hTsub hTsum

/- ### Part 4: Case B (`1151 ≤ p0 < 1921`, all exponents `1`) — Large-`Δ` uniform lift -/

private lemma caseB_m1_cover {p0 p1 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime)
    (h0l : 1151 ≤ p0) (h0h : p0 < 1921) (h01 : p0 + 2 ≤ p1) (h1h : p1 ≤ 2297) :
    ∀ t, 4 * p0 + 3 ≤ t → t ≤ 1149 * p0 * p1 →
      ∃ T ⊆ (1155 * p0 * p1).properDivisors, ∑ d ∈ T, d = t := by
  set S_all : Finset ℕ := (1155 * p0 * p1).properDivisors
  set Ba : Finset ℕ := d1155PropList.toFinset.image (· * p0)
  set Bb_seed : Finset ℕ := ({1, 3, 5} : Finset ℕ).image (· * p1)
  set S0 : Finset ℕ := D1155 ∪ Ba ∪ Bb_seed
  have hDsub : D1155 ⊆ S0 := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hBa_disj_D : Disjoint Ba D1155 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
    exact not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans ⟨d, by ring⟩ (D1155_dvd hx2))
  have hBb_disj_D : Disjoint Bb_seed D1155 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
    exact not_dvd_1155_of_prime_ge_443 hp1 (by omega) (dvd_trans ⟨d, by ring⟩ (D1155_dvd hx2))
  have hBa_disj_Bb : Disjoint Ba Bb_seed := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨d2, _, heq⟩
    have hp1_dvd : p1 ∣ d1 * p0 := ⟨d2, by linarith⟩
    rcases hp1.dvd_mul.mp hp1_dvd with hd1p | hp1p0
    · exact not_dvd_1155_of_prime_ge_443 hp1 (by omega)
        (dvd_trans hd1p (D1155_dvd (d1155PropList_toFinset_sub hd1)))
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp hp1p0; omega
  have hBa_sub : Ba ⊆ S0 := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hBb_sub : Bb_seed ⊆ S0 := Finset.subset_union_right
  -- Helper: k*p0 + m*p1 for k ∈ (0, 1) ∪ [3,1146], m ∈ (0, 1, 4, 5)
  have hkm : ∀ k m : ℕ, (k = 0 ∨ k = 1 ∨ (3 ≤ k ∧ k ≤ 1146)) →
      (m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5) →
      ∃ T ⊆ S0, Disjoint T D1155 ∧ ∑ d ∈ T, d = k * p0 + m * p1 := by
    intro k m hk hm
    have hk_cov : ∃ Tk ⊆ d1155PropList.toFinset, ∑ d ∈ Tk, d = k := by
      rcases hk with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
      · exact d1155PropList_cov k h1 h2
    have hm_cov : ∃ Tm ⊆ ({1, 3, 5} : Finset ℕ), ∑ d ∈ Tm, d = m := by
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, by decide, by decide⟩
      · exact ⟨{1, 3}, by decide, by decide⟩
      · exact ⟨{5}, by decide, by decide⟩
    rcases hk_cov with ⟨Tk, hTk_sub, hTk_sum⟩
    rcases hm_cov with ⟨Tm, hTm_sub, hTm_sum⟩
    set Ta := Tk.image (· * p0)
    set Tb := Tm.image (· * p1)
    have hTa_sub : Ta ⊆ Ba := Finset.image_subset_image hTk_sub
    have hTb_sub : Tb ⊆ Bb_seed := Finset.image_subset_image hTm_sub
    refine ⟨Ta ∪ Tb, Finset.union_subset (Finset.Subset.trans hTa_sub hBa_sub)
      (Finset.Subset.trans hTb_sub hBb_sub), ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hTa_sub hBa_disj_D,
         Finset.disjoint_of_subset_left hTb_sub hBb_disj_D⟩
    · rw [Finset.sum_union (Finset.disjoint_of_subset_left hTa_sub (Finset.disjoint_of_subset_right hTb_sub hBa_disj_Bb))]
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hTk_sum, hTm_sum]
  have hp0_odd : p0 % 2 = 1 := by rcases hp0.eq_two_or_odd with rfl | h <;> omega
  have hp1_odd : p1 % 2 = 1 := by rcases hp1.eq_two_or_odd with rfl | h <;> omega
  -- Seed coverage: [4*p0 + 3, 1142 * p0] from S0!
  have hseed : ∀ t, 4 * p0 + 3 ≤ t → t ≤ 1142 * p0 → ∃ T ⊆ S0, ∑ d ∈ T, d = t := by
    by_cases hg : p1 - p0 = 8 ∨ (12 ≤ p1 - p0 ∧ p1 - p0 ≤ 1146)
    · -- B1: c = 1, pair (i+4, 0) and (i+3, 1) for i = 0..1141
      have hchain := cov_chain_nat (S := S0) (a0 := 4 * p0 + 3) (step := p0) (width := (p1 - p0) + 2298)
        (by omega) 1141 (by
          intro i hi t ht1 ht2
          rcases hkm (i + 4) 0 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl rfl) with ⟨T1, hT1, hT1d, hT1s⟩
          rcases hkm (i + 3) 1 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inr (Or.inl rfl)) with ⟨T2, hT2, hT2d, hT2s⟩
          have hu : (i + 4) * p0 + 0 * p1 = 4 * p0 + i * p0 := by ring
          have hv : (i + 3) * p0 + 1 * p1 = 4 * p0 + i * p0 + (p1 - p0) := by
            have : (i + 4) * p0 = (i + 3) * p0 + p0 := by ring
            omega
          have hdiff : ((i + 3) * p0 + 1 * p1) - ((i + 4) * p0 + 0 * p1) = p1 - p0 := by omega
          have ht1' : ((i + 4) * p0 + 0 * p1) + 3 ≤ t :=
            calc ((i + 4) * p0 + 0 * p1) + 3 = (4 * p0 + 3) + i * p0 := by rw [hu]; ring
              _ ≤ t := ht1
          have ht2' : t ≤ ((i + 3) * p0 + 1 * p1) + 2301 :=
            calc t ≤ (4 * p0 + 3) + i * p0 + ((p1 - p0) + 2298) := ht2
              _ = ((i + 3) * p0 + 1 * p1) + 2301 := by rw [hv]; ring
          exact pair_shift_cover hDsub hT1 hT1d hT1s hT2 hT2d hT2s (by omega)
            (by rw [hdiff]; rcases hg with h8 | ⟨h12, h1146⟩; · exact Or.inl h8
                · by_cases h1144 : p1 - p0 ≤ 1144
                  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h1144⟩))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
            t ht1' ht2')
      intro t ht1 ht2
      exact hchain t ht1 (by omega)
    · -- B2: p1 - p0 ∈ {2, 4, 6, 10}, so 4*(p1 - p0) ∈ {8, 16, 24, 40}
      have hg4 : 4 * (p1 - p0) = 8 ∨ (11 ≤ 4 * (p1 - p0) ∧ 4 * (p1 - p0) ≤ 1144) := by omega
      have hstep1 : ∀ t, 4 * p0 + 3 ≤ t → t ≤ 4 * p1 + 2301 → ∃ T ⊆ S0, ∑ d ∈ T, d = t := by
        rcases hkm 4 0 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl rfl) with ⟨T1, hT1, hT1d, hT1s⟩
        rcases hkm 0 4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) with ⟨T2, hT2, hT2d, hT2s⟩
        have hdiff : (0 * p0 + 4 * p1) - (4 * p0 + 0 * p1) = 4 * (p1 - p0) := by omega
        intro t ht1 ht2
        exact pair_shift_cover hDsub hT1 hT1d hT1s hT2 hT2d hT2s (by omega)
          (by rw [hdiff]; rcases hg4 with h8 | h11; exact Or.inl h8; exact Or.inr (Or.inr (Or.inl h11)))
          t (by omega) (by omega)
      have hstep2 : ∀ t, 5 * p0 + 3 ≤ t → t ≤ p0 + 4 * p1 + 2301 → ∃ T ⊆ S0, ∑ d ∈ T, d = t := by
        rcases hkm 5 0 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl rfl) with ⟨T1, hT1, hT1d, hT1s⟩
        rcases hkm 1 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) with ⟨T2, hT2, hT2d, hT2s⟩
        have hdiff : (1 * p0 + 4 * p1) - (5 * p0 + 0 * p1) = 4 * (p1 - p0) := by omega
        intro t ht1 ht2
        exact pair_shift_cover hDsub hT1 hT1d hT1s hT2 hT2d hT2s (by omega)
          (by rw [hdiff]; rcases hg4 with h8 | h11; exact Or.inl h8; exact Or.inr (Or.inr (Or.inl h11)))
          t (by omega) (by omega)
      have hstep3 : ∀ t, 5 * p0 + p1 + 3 ≤ t → t ≤ p0 + 5 * p1 + 2301 → ∃ T ⊆ S0, ∑ d ∈ T, d = t := by
        rcases hkm 5 1 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inr (Or.inl rfl)) with ⟨T1, hT1, hT1d, hT1s⟩
        rcases hkm 1 5 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) with ⟨T2, hT2, hT2d, hT2s⟩
        have hdiff : (1 * p0 + 5 * p1) - (5 * p0 + 1 * p1) = 4 * (p1 - p0) := by omega
        intro t ht1 ht2
        exact pair_shift_cover hDsub hT1 hT1d hT1s hT2 hT2d hT2s (by omega)
          (by rw [hdiff]; rcases hg4 with h8 | h11; exact Or.inl h8; exact Or.inr (Or.inr (Or.inl h11)))
          t (by omega) (by omega)
      have hchain := cov_chain_nat (S := S0) (a0 := 7 * p0 + 3) (step := p0) (width := 4 * (p1 - p0) + 2298)
        (by omega) 1139 (by
          intro i hi t ht1 ht2
          rcases hkm (i + 7) 0 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inl rfl) with ⟨T1, hT1, hT1d, hT1s⟩
          rcases hkm (i + 3) 4 (Or.inr (Or.inr ⟨by omega, by omega⟩)) (Or.inr (Or.inr (Or.inl rfl))) with ⟨T2, hT2, hT2d, hT2s⟩
          have hu : (i + 7) * p0 + 0 * p1 = 7 * p0 + i * p0 := by ring
          have hv : (i + 3) * p0 + 4 * p1 = 7 * p0 + i * p0 + 4 * (p1 - p0) := by
            have : (i + 7) * p0 = (i + 3) * p0 + 4 * p0 := by ring
            omega
          have hdiff : ((i + 3) * p0 + 4 * p1) - ((i + 7) * p0 + 0 * p1) = 4 * (p1 - p0) := by omega
          have ht1' : ((i + 7) * p0 + 0 * p1) + 3 ≤ t :=
            calc ((i + 7) * p0 + 0 * p1) + 3 = (7 * p0 + 3) + i * p0 := by rw [hu]; ring
              _ ≤ t := ht1
          have ht2' : t ≤ ((i + 3) * p0 + 4 * p1) + 2301 :=
            calc t ≤ (7 * p0 + 3) + i * p0 + (4 * (p1 - p0) + 2298) := ht2
              _ = ((i + 3) * p0 + 4 * p1) + 2301 := by rw [hv]; ring
          exact pair_shift_cover hDsub hT1 hT1d hT1s hT2 hT2d hT2s (by omega)
            (by rw [hdiff]; rcases hg4 with h8 | h11; exact Or.inl h8; exact Or.inr (Or.inr (Or.inl h11)))
            t ht1' ht2')
      intro t ht1 ht2
      by_cases c1 : t ≤ 4 * p1 + 2301
      · exact hstep1 t ht1 c1
      · by_cases c2 : t ≤ p0 + 4 * p1 + 2301
        · exact hstep2 t (by omega) c2
        · by_cases c3 : t ≤ p0 + 5 * p1 + 2301
          · exact hstep3 t (by omega) c3
          · exact hchain t (by omega) (by omega)
  -- Greedy extension from [4*p0 + 3, 1142*p0] to [4*p0 + 3, 1149*p0*p1]
  set P := p0 * p1
  set Lp1 : List ℕ :=
    [7 * p1, 11 * p1, 15 * p1, 21 * p1, 33 * p1, 35 * p1, 55 * p1, 77 * p1,
     105 * p1, 165 * p1, 231 * p1, 385 * p1, 1155 * p1]
  set LP : List ℕ :=
    [1 * P, 3 * P, 5 * P, 7 * P, 11 * P, 15 * P, 21 * P, 33 * P, 35 * P,
     55 * P, 77 * P, 105 * P, 165 * P, 231 * P, 385 * P]
  set extList : List ℕ := Lp1 ++ [1155 * p0] ++ LP
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (by omega)
  have hLp1_nd : Lp1.Nodup := nodup_of_isChainLt Lp1 (by
    dsimp only [Lp1, IsChainLt]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, trivial⟩)
  have hLP_nd : LP.Nodup := nodup_of_isChainLt LP (by
    dsimp only [LP, IsChainLt]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩)
  have hnot_p0_Lp1 : ∀ x ∈ Lp1, ¬ p0 ∣ x := by
    intro x hx hdiv
    dsimp only [Lp1] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hmul : ∀ c : ℕ, c ∣ 1155 → ¬ p0 ∣ c * p1 := fun c hc hd => by
      rcases hp0.dvd_mul.mp hd with hcp0 | hp0p1
      · exact not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans hcp0 hc)
      · have := (Nat.prime_dvd_prime_iff_eq hp0 hp1).mp hp0p1; omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmul 7 (by decide) hdiv
    · exact hmul 11 (by decide) hdiv
    · exact hmul 15 (by decide) hdiv
    · exact hmul 21 (by decide) hdiv
    · exact hmul 33 (by decide) hdiv
    · exact hmul 35 (by decide) hdiv
    · exact hmul 55 (by decide) hdiv
    · exact hmul 77 (by decide) hdiv
    · exact hmul 105 (by decide) hdiv
    · exact hmul 165 (by decide) hdiv
    · exact hmul 231 (by decide) hdiv
    · exact hmul 385 (by decide) hdiv
    · exact hmul 1155 (by decide) hdiv
  have hnot_p1_1155p0 : ¬ p1 ∣ 1155 * p0 := by
    intro hd
    rcases hp1.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_1155_of_prime_ge_443 hp1 (by omega) h1
    · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp h2; omega
  have hp0_dvd_LP : ∀ x ∈ LP, p0 ∣ x := by
    have hmul0 : ∀ c : ℕ, p0 ∣ c * P := fun c => ⟨c * p1, by dsimp only [P]; ring⟩
    intro x hx
    dsimp only [LP] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hmul0 _
  have hp1_dvd_LP : ∀ x ∈ LP, p1 ∣ x := by
    have hmul1 : ∀ c : ℕ, p1 ∣ c * P := fun c => ⟨c * p0, by dsimp only [P]; ring⟩
    intro x hx
    dsimp only [LP] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hmul1 _
  have hext_nd : extList.Nodup := by
    dsimp only [extList]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hLp1_nd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩, hLP_nd, fun x hx y hy heq => ?_⟩
    · rw [List.mem_singleton.mp hy] at heq
      exact hnot_p0_Lp1 x hx (heq ▸ ⟨1155, by ring⟩)
    · rcases List.mem_append.mp hx with hx1 | hx0
      · exact hnot_p0_Lp1 x hx1 (heq ▸ hp0_dvd_LP y hy)
      · rw [List.mem_singleton.mp hx0] at heq
        exact hnot_p1_1155p0 (heq ▸ hp1_dvd_LP y hy)
  -- Disjointness of extList from S0
  have hnot_S0_p1 : ∀ c : ℕ, c ∣ 1155 → 7 ≤ c → c * p1 ∉ S0 := by
    intro c hc hc7 hmem
    rcases Finset.mem_union.mp hmem with h1 | hBb
    · rcases Finset.mem_union.mp h1 with hD | hBa
      · exact not_dvd_1155_of_prime_ge_443 hp1 (by omega) (dvd_trans ⟨c, by ring⟩ (D1155_dvd hD))
      · rcases Finset.mem_image.mp hBa with ⟨d, hd, heq⟩
        have hp1_dvd : p1 ∣ d * p0 := ⟨c, by linarith⟩
        rcases hp1.dvd_mul.mp hp1_dvd with hdp | hp1p0
        · exact not_dvd_1155_of_prime_ge_443 hp1 (by omega)
            (dvd_trans hdp (D1155_dvd (d1155PropList_toFinset_sub hd)))
        · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp hp1p0; omega
    · rcases Finset.mem_image.mp hBb with ⟨d, hd, heq⟩
      have hdc : d = c := Nat.eq_of_mul_eq_mul_right (by omega) heq
      have hd_le : d ≤ 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
      omega
  have hnot_S0_1155p0 : 1155 * p0 ∉ S0 := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | hBb
    · rcases Finset.mem_union.mp h1 with hD | hBa
      · exact not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans ⟨1155, by ring⟩ (D1155_dvd hD))
      · rcases Finset.mem_image.mp hBa with ⟨d, hd, heq⟩
        have hd1155 : d = 1155 := Nat.eq_of_mul_eq_mul_right (by omega) heq
        have hnot : (1155 : ℕ) ∉ d1155PropList.toFinset := by decide
        exact hnot (hd1155 ▸ hd)
    · rcases Finset.mem_image.mp hBb with ⟨d, _, heq⟩
      exact hnot_p1_1155p0 ⟨d, by linarith⟩
  have hnot_S0_P : ∀ c : ℕ, c * P ∉ S0 := by
    intro c hmem
    have hp0c : p0 ∣ c * P := ⟨c * p1, by dsimp only [P]; ring⟩
    have hp1c : p1 ∣ c * P := ⟨c * p0, by dsimp only [P]; ring⟩
    rcases Finset.mem_union.mp hmem with h1 | hBb
    · rcases Finset.mem_union.mp h1 with hD | hBa
      · exact not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans hp0c (D1155_dvd hD))
      · rcases Finset.mem_image.mp hBa with ⟨d, hd, heq⟩
        rcases hp1.dvd_mul.mp (heq.symm ▸ hp1c) with hdp | hp1p0
        · exact not_dvd_1155_of_prime_ge_443 hp1 (by omega)
            (dvd_trans hdp (D1155_dvd (d1155PropList_toFinset_sub hd)))
        · have := (Nat.prime_dvd_prime_iff_eq hp1 hp0).mp hp1p0; omega
    · rcases Finset.mem_image.mp hBb with ⟨d, hd, heq⟩
      have hd1155 : d ∣ 1155 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;> decide
      rcases hp0.dvd_mul.mp (heq.symm ▸ hp0c) with hdp | hp0p1
      · exact not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans hdp hd1155)
      · have := (Nat.prime_dvd_prime_iff_eq hp0 hp1).mp hp0p1; omega
  have hext_disj : ∀ x ∈ extList, x ∉ S0 := by
    intro x hx
    dsimp only [extList, Lp1, LP] at hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot_S0_p1 7 (by decide) (by omega)
    · exact hnot_S0_p1 11 (by decide) (by omega)
    · exact hnot_S0_p1 15 (by decide) (by omega)
    · exact hnot_S0_p1 21 (by decide) (by omega)
    · exact hnot_S0_p1 33 (by decide) (by omega)
    · exact hnot_S0_p1 35 (by decide) (by omega)
    · exact hnot_S0_p1 55 (by decide) (by omega)
    · exact hnot_S0_p1 77 (by decide) (by omega)
    · exact hnot_S0_p1 105 (by decide) (by omega)
    · exact hnot_S0_p1 165 (by decide) (by omega)
    · exact hnot_S0_p1 231 (by decide) (by omega)
    · exact hnot_S0_p1 385 (by decide) (by omega)
    · exact hnot_S0_p1 1155 (by decide) (by omega)
    · exact hnot_S0_1155p0
    · exact hnot_S0_P 1
    · exact hnot_S0_P 3
    · exact hnot_S0_P 5
    · exact hnot_S0_P 7
    · exact hnot_S0_P 11
    · exact hnot_S0_P 15
    · exact hnot_S0_P 21
    · exact hnot_S0_P 33
    · exact hnot_S0_P 35
    · exact hnot_S0_P 55
    · exact hnot_S0_P 77
    · exact hnot_S0_P 105
    · exact hnot_S0_P 165
    · exact hnot_S0_P 231
    · exact hnot_S0_P 385
  -- ChainOk for extList starting at U = 1142 * p0, L = 4 * p0 + 3
  have hP_le_lin2 : 2 * P + 4 * p0 + 3 ≤ 2297 * p0 + 2295 * p1 := by
    have h1 : P ≤ 2297 * p0 := by dsimp only [P]; nlinarith
    have h2 : P ≤ 1920 * p1 := by dsimp only [P]; nlinarith
    omega
  have hchain_ext : ChainOk (4 * p0 + 3) (1142 * p0) extList := by
    dsimp only [extList, Lp1, LP]
    simp only [List.cons_append, List.nil_append, ChainOk]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, trivial⟩
  have hext_sum : extList.sum = 2295 * p1 + 1155 * p0 + 1149 * P := by
    dsimp only [extList, Lp1, LP]
    simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]; ring
  -- Subset of S_all
  have hS0_sub : S0 ⊆ S_all := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | hBb
    · rcases Finset.mem_union.mp h1 with hD | hBa
      · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (D1155_dvd hD) ⟨p0 * p1, by ring⟩,
          lt_of_le_of_lt (Nat.le_of_dvd (by decide) (D1155_dvd hD))
            (lt_of_lt_of_le (by omega : 1155 < 1155 * p0) (Nat.le_mul_of_pos_right _ (by omega)))⟩
      · rcases Finset.mem_image.mp hBa with ⟨d, hd, rfl⟩
        have hd1155 := D1155_dvd (d1155PropList_toFinset_sub hd)
        have hle := Nat.le_of_dvd (by decide) hd1155
        have h1 : d * p0 ≤ 1155 * p0 := Nat.mul_le_mul_right p0 hle
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hd1155 p0) ⟨p1, by ring⟩,
          lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by omega) (by omega))⟩
    · rcases Finset.mem_image.mp hBb with ⟨d, hd, rfl⟩
      have hd1155 : d ∣ 1155 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;> decide
      have hle := Nat.le_of_dvd (by decide) hd1155
      have h1 : d * p1 ≤ 1155 * p1 := Nat.mul_le_mul_right p1 hle
      have h2 : 1155 * p1 < (1155 * p1) * p0 := lt_mul_of_one_lt_right (by omega) (by omega)
      have h3 : 1155 * p0 * p1 = (1155 * p1) * p0 := by ring
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hd1155 p1) ⟨p0, by ring⟩, by omega⟩
  have hext_sub : extList.toFinset ⊆ S_all := by
    intro x hx
    rw [List.mem_toFinset] at hx
    dsimp only [extList, Lp1, LP] at hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have h_p1 : ∀ c : ℕ, c ∣ 1155 → c * p1 ∈ S_all := fun c hc => by
      have hle := Nat.le_of_dvd (by decide) hc
      have h1 : c * p1 ≤ 1155 * p1 := Nat.mul_le_mul_right p1 hle
      have h2 : 1155 * p1 < (1155 * p1) * p0 := lt_mul_of_one_lt_right (by omega) (by omega)
      have h3 : 1155 * p0 * p1 = (1155 * p1) * p0 := by ring
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans (mul_dvd_mul_right hc p1) ⟨p0, by ring⟩, by omega⟩
    have h_P : ∀ c : ℕ, c ∣ 1155 → c < 1155 → c * P ∈ S_all := fun c hc hlt =>
      Nat.mem_properDivisors.mpr ⟨by rw [show 1155 * p0 * p1 = 1155 * P by dsimp only [P]; ring]; exact mul_dvd_mul_right hc P,
        by rw [show 1155 * p0 * p1 = 1155 * P by dsimp only [P]; ring]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_p1 7 (by decide)
    · exact h_p1 11 (by decide)
    · exact h_p1 15 (by decide)
    · exact h_p1 21 (by decide)
    · exact h_p1 33 (by decide)
    · exact h_p1 35 (by decide)
    · exact h_p1 55 (by decide)
    · exact h_p1 77 (by decide)
    · exact h_p1 105 (by decide)
    · exact h_p1 165 (by decide)
    · exact h_p1 231 (by decide)
    · exact h_p1 385 (by decide)
    · exact h_p1 1155 (by decide)
    · exact Nat.mem_properDivisors.mpr ⟨⟨p1, rfl⟩, lt_mul_of_one_lt_right (by omega) (by omega)⟩
    · exact h_P 1 (by decide) (by decide)
    · exact h_P 3 (by decide) (by decide)
    · exact h_P 5 (by decide) (by decide)
    · exact h_P 7 (by decide) (by decide)
    · exact h_P 11 (by decide) (by decide)
    · exact h_P 15 (by decide) (by decide)
    · exact h_P 21 (by decide) (by decide)
    · exact h_P 33 (by decide) (by decide)
    · exact h_P 35 (by decide) (by decide)
    · exact h_P 55 (by decide) (by decide)
    · exact h_P 77 (by decide) (by decide)
    · exact h_P 105 (by decide) (by decide)
    · exact h_P 165 (by decide) (by decide)
    · exact h_P 231 (by decide) (by decide)
    · exact h_P 385 (by decide) (by decide)
  intro t ht1 ht2
  have h1149 : 1149 * p0 * p1 = 1149 * P := by dsimp only [P]; ring
  have hcov := cover_extend_list extList S0 (4 * p0 + 3) (1142 * p0) hext_nd hext_disj hchain_ext hseed
    t ht1 (by rw [hext_sum]; omega)
  rcases hcov with ⟨T, hTsub, hTsum⟩
  exact ⟨T, Finset.Subset.trans hTsub (Finset.union_subset hS0_sub hext_sub), hTsum⟩

private lemma caseB_large_delta {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 1151 ≤ p0) (h0h : p0 < 1921) (h01 : p0 + 2 ≤ p1) (h1h : p1 ≤ 2297)
    (h12 : p1 + 2 ≤ p2) (h2h : p2 < 3473) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hlt : 1155 * p0 * p1 * p2 * p3 * p4 < LIMIT)
    (hab : 2 * (1155 * p0 * p1 * p2 * p3 * p4) <
      2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef : ∀ d ∈ (1155 * p0 * p1 * p2 * p3 * p4).properDivisors, d.Deficient)
    (hbigD : 4 * p0 + 3 ≤ (∑ d ∈ (1155 * p0 * p1 * p2 * p3 * p4).divisors, d) -
      2 * (1155 * p0 * p1 * p2 * p3 * p4)) :
    (1155 * p0 * p1 * p2 * p3 * p4).Pseudoperfect := by
  set n := 1155 * p0 * p1 * p2 * p3 * p4
  have hp3_le : p3 ≤ 24000 := by
    by_contra hgt
    have hbound : 1155 * 1151 * 1153 * 1155 * 24001 * 24001 ≤ n := by
      have h1 : 1153 ≤ p1 := by omega
      have h2 : 1155 ≤ p2 := by omega
      have h3 : 24001 ≤ p3 := by omega
      have h4 : 24001 ≤ p4 := by omega
      dsimp only [n]; gcongr
    have hbig : LIMIT ≤ 1155 * 1151 * 1153 * 1155 * 24001 * 24001 := by decide
    omega
  have hp4_le : p4 ≤ 500000 := by
    by_contra hgt
    have hbound : 1155 * 1151 * 1153 * 1155 * 1157 * 500001 ≤ n := by
      have h1 : 1153 ≤ p1 := by omega
      have h2 : 1155 ≤ p2 := by omega
      have h3 : 1157 ≤ p3 := by omega
      have h4 : 500001 ≤ p4 := by omega
      dsimp only [n]; gcongr
    have hbig : LIMIT ≤ 1155 * 1151 * 1153 * 1155 * 1157 * 500001 := by decide
    omega
  have hnot_dvd_m : ∀ (a : ℕ) (q : ℕ), q.Prime → Nat.Coprime a q → ∀ b ∈ a.properDivisors, ¬ q ∣ b := by
    intro a q hq hcop b hb hqb
    exact (hq.coprime_iff_not_dvd.mp hcop.symm) (dvd_trans hqb (Nat.mem_properDivisors.mp hb).1)
  set m1 := 1155 * p0 * p1
  set L := 4 * p0 + 3
  set U1 := 1149 * p0 * p1
  have hm1_pos : 0 < m1 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hU1_lo : 1149 * 1151 * 1153 ≤ U1 := by
    have h1 : 1153 ≤ p1 := by omega
    dsimp only [U1]; gcongr
  have hcov1 : ∀ t, L ≤ t → t ≤ U1 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    caseB_m1_cover hp0 hp1 h0l h0h h01 h1h
  have hcop12 : Nat.Coprime m1 p2 :=
    ((coprime_1155_of_prime_ge_443 hp2 (by omega)).mul_left ((Nat.coprime_primes hp0 hp2).mpr (by omega))).mul_left
      ((Nat.coprime_primes hp1 hp2).mpr (by omega))
  have hgap1 : L + p2 * L ≤ U1 + 1 := by dsimp only [L]; nlinarith
  have hcov2 : ∀ t, L ≤ t → t ≤ p2 * U1 → ∃ T ⊆ (m1 * p2).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_step_gen (B := m1.properDivisors) (m := m1) (q := p2) (L := L) (LB := L) (U := U1)
      (by omega) (hnot_dvd_m m1 p2 hp2 hcop12)
      (fun b hb => (Nat.mem_properDivisors.mp hb).1)
      (fun r h1 h2 => hcov1 r h1 (by dsimp only [L] at *; omega))
      hm1_pos hgap1 hcov1
  set m2 := m1 * p2
  set U2 := p2 * U1
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (by omega)
  have hU2_lo : 1155 * (1149 * 1151 * 1153) ≤ U2 := Nat.mul_le_mul (by omega) hU1_lo
  have hcop23 : Nat.Coprime m2 p3 :=
    (((coprime_1155_of_prime_ge_443 hp3 (by omega)).mul_left ((Nat.coprime_primes hp0 hp3).mpr (by omega))).mul_left
      ((Nat.coprime_primes hp1 hp3).mpr (by omega))).mul_left ((Nat.coprime_primes hp2 hp3).mpr (by omega))
  have hgap2 : L + p3 * L ≤ U2 + 1 := by dsimp only [L]; nlinarith
  have hcov3 : ∀ t, L ≤ t → t ≤ p3 * U2 → ∃ T ⊆ (m2 * p3).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_step_gen (B := m2.properDivisors) (m := m2) (q := p3) (L := L) (LB := L) (U := U2)
      (by omega) (hnot_dvd_m m2 p3 hp3 hcop23)
      (fun b hb => (Nat.mem_properDivisors.mp hb).1)
      (fun r h1 h2 => hcov2 r h1 (by dsimp only [L] at *; omega))
      hm2_pos hgap2 hcov2
  set m3 := m2 * p3
  set U3 := p3 * U2
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (by omega)
  have hU3_lo : 1157 * (1155 * (1149 * 1151 * 1153)) ≤ U3 := Nat.mul_le_mul (by omega) hU2_lo
  have hcop34 : Nat.Coprime m3 p4 :=
    ((((coprime_1155_of_prime_ge_443 hp4 (by omega)).mul_left ((Nat.coprime_primes hp0 hp4).mpr (by omega))).mul_left
      ((Nat.coprime_primes hp1 hp4).mpr (by omega))).mul_left ((Nat.coprime_primes hp2 hp4).mpr (by omega))).mul_left
      ((Nat.coprime_primes hp3 hp4).mpr (by omega))
  have hgap3 : L + p4 * L ≤ U3 + 1 := by dsimp only [L]; nlinarith
  have hcov4 : ∀ t, L ≤ t → t ≤ p4 * U3 → ∃ T ⊆ (m3 * p4).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_step_gen (B := m3.properDivisors) (m := m3) (q := p4) (L := L) (LB := L) (U := U3)
      (by omega) (hnot_dvd_m m3 p4 hp4 hcop34)
      (fun b hb => (Nat.mem_properDivisors.mp hb).1)
      (fun r h1 h2 => hcov3 r h1 (by dsimp only [L] at *; omega))
      hm3_pos hgap3 hcov3
  have hU4_eq : 1155 * (p4 * U3) = 1149 * n := by dsimp only [U3, U2, U1, n]; ring
  have hm3_prop : m3 ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨p4, rfl⟩, lt_mul_of_one_lt_right hm3_pos (by omega)⟩
  have h231 : 231 * ((∑ d ∈ n.divisors, d) - 2 * n) < n := by
    have h := excess_bound_from_def_p4 (e4 := 1) hm3_pos (by omega) (le_refl 1)
      (by simpa using hcop34) hp4 (hdef m3 hm3_prop)
    simpa [m3, m2, m1, n] using h
  have hsig : ∑ d ∈ n.divisors, d = 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have h := sigma_6_factors (e0 := 1) (e1 := 1) (e2 := 1) (e3 := 1) (e4 := 1)
      hp0 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [sigmaPE_one, n] using h
  rcases hcov4 ((∑ d ∈ n.divisors, d) - 2 * n) hbigD (by omega) with ⟨T, hTsub, hTsum⟩
  exact pseudoperfect_of_excess_subset_sum (Nat.mul_pos hm3_pos (by omega))
    (by rw [hsig]; exact hab) T hTsub hTsum

/- ### Part 5: Case B Small-`Δ` pure-symbolic narrowing and certified finite elimination -/

private lemma shift_elem_cover {n s t : ℕ}
    (hs_dvd : s ∣ n) (hs_lt : s < n) (hs_cop : ∀ d ∈ D1155, s ≠ d)
    (h1155_dvd : 1155 ∣ n) (h1155_lt : 1155 < n)
    (hs_le : s ≤ t) (hin : inD1155 (t - s) = true) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have hDsub : D1155 ⊆ n.properDivisors := fun d hd =>
    Nat.mem_properDivisors.mpr ⟨dvd_trans (D1155_dvd hd) h1155_dvd,
      lt_of_le_of_lt (Nat.le_of_dvd (by decide) (D1155_dvd hd)) h1155_lt⟩
  have hT0sub : ({s} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact Nat.mem_properDivisors.mpr ⟨hs_dvd, hs_lt⟩
  have hdisj : Disjoint ({s} : Finset ℕ) D1155 := by
    rw [Finset.disjoint_singleton_left]; intro h; exact hs_cop s h rfl
  exact shift_D1155_cov hDsub hT0sub hdisj (Finset.sum_singleton _ _) hs_le hin

private lemma shift_pair_cover {n a b t : ℕ}
    (hab : a ≠ b) (ha_dvd : a ∣ n) (ha_lt : a < n) (hb_dvd : b ∣ n) (hb_lt : b < n)
    (ha_cop : ∀ d ∈ D1155, a ≠ d) (hb_cop : ∀ d ∈ D1155, b ≠ d)
    (h1155_dvd : 1155 ∣ n) (h1155_lt : 1155 < n)
    (hs_le : a + b ≤ t) (hin : inD1155 (t - (a + b)) = true) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have hDsub : D1155 ⊆ n.properDivisors := fun d hd =>
    Nat.mem_properDivisors.mpr ⟨dvd_trans (D1155_dvd hd) h1155_dvd,
      lt_of_le_of_lt (Nat.le_of_dvd (by decide) (D1155_dvd hd)) h1155_lt⟩
  have hT0sub : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact Nat.mem_properDivisors.mpr ⟨ha_dvd, ha_lt⟩
    · rw [Finset.mem_singleton.mp hxb]; exact Nat.mem_properDivisors.mpr ⟨hb_dvd, hb_lt⟩
  have hdisj : Disjoint ({a, b} : Finset ℕ) D1155 := by
    rw [Finset.disjoint_left]; intro x hx hxD
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact ha_cop x hxD rfl
    · rw [Finset.mem_singleton.mp hxb] at hxD; exact hb_cop b hxD rfl
  exact shift_D1155_cov hDsub hT0sub hdisj (Finset.sum_pair hab) hs_le hin

private lemma caseB_small_delta_narrow {p0 p1 p2 p3 p4 Δ : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h0l : 1151 ≤ p0) (h0h : p0 < 1921) (h01 : p0 + 2 ≤ p1) (h1h : p1 ≤ 2297)
    (h12 : p1 + 2 ≤ p2) (h2h : p2 < 3473) (h23 : p2 + 2 ≤ p3) (_h34 : p3 + 2 ≤ p4)
    (hD_lo : 2310 ≤ Δ) (hD_hi : Δ < 4 * p0 + 3) (hmod12 : Δ % 12 = 6)
    (hnot_p0 : ¬ (p0 ≤ Δ ∧ inD1155 (Δ - p0) = true))
    (hnot_p1 : ¬ (p1 ≤ Δ ∧ inD1155 (Δ - p1) = true))
    (hnot_p01 : ¬ (p0 + p1 ≤ Δ ∧ inD1155 (Δ - (p0 + p1)) = true))
    (hnot_3p0 : ¬ (3 * p0 ≤ Δ ∧ inD1155 (Δ - 3 * p0) = true))
    (hnot_p2 : ¬ (p2 ≤ Δ ∧ inD1155 (Δ - p2) = true))
    (hnot_p02 : ¬ (p0 + p2 ≤ Δ ∧ inD1155 (Δ - (p0 + p2)) = true))
    (hnot_p12 : ¬ (p1 + p2 ≤ Δ ∧ inD1155 (Δ - (p1 + p2)) = true)) :
    ((Δ - p0 = 1147 ∨ Δ - p0 = 1151 ∨ Δ - p0 = 1153 ∨ Δ - p0 = 1157) ∧
     (Δ - p1 = 1147 ∨ Δ - p1 = 1151 ∨ Δ - p1 = 1153 ∨ Δ - p1 = 1157)) ∨
    ((Δ - (p0 + p1) = 1150 ∨ Δ - (p0 + p1) = 1152 ∨ Δ - (p0 + p1) = 1154) ∧
     Δ ≤ 3 * p0 - 3 ∧
     (Δ - p2 = 1147 ∨ Δ - p2 = 1151 ∨ Δ - p2 = 1153 ∨ Δ - p2 = 1157)) := by
  have hp0_odd : p0 % 2 = 1 := by rcases hp0.eq_two_or_odd with rfl | h <;> omega
  have hp1_odd : p1 % 2 = 1 := by rcases hp1.eq_two_or_odd with rfl | h <;> omega
  have hp2_odd : p2 % 2 = 1 := by rcases hp2.eq_two_or_odd with rfl | h <;> omega
  -- Step 1: Δ < 3*p0 + 3 (since 3*p0 % 6 = 3 and Δ % 6 = 0 => (Δ - 3*p0) % 6 = 3, never a hole!)
  have hD_lt_3p0 : Δ ≤ 3 * p0 - 3 := by
    by_contra hge
    have hlo3 : 3 * p0 + 3 ≤ Δ := by omega
    have hhi3 : Δ - 3 * p0 ≤ 2301 := by omega
    have hin : inD1155 (Δ - 3 * p0) = true := by
      simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      omega
    exact hnot_3p0 ⟨by omega, hin⟩
  -- Step 2: Split on Δ ≤ p0 + 2301 (Cat A) vs Δ ≥ p0 + 2302 (Cat B)
  by_cases hcA : Δ ≤ p0 + 2301
  · left
    have hfa0 : inD1155 (Δ - p0) = false := Bool.eq_false_iff.mpr (fun h => hnot_p0 ⟨by omega, h⟩)
    have hr0 := not_inD1155_odd (by omega) (by omega) hfa0
    have hfa1 : inD1155 (Δ - p1) = false := Bool.eq_false_iff.mpr (fun h => hnot_p1 ⟨by omega, h⟩)
    have hr1 := not_inD1155_odd (by omega) (by omega) hfa1
    exact ⟨hr0, hr1⟩
  · right
    -- First rule out Δ ≤ p1 + 2301 (only possible at p0=1151, p1=2297, Δ ∈ [3453,3454], impossible mod 12!)
    have hD_gt_p1 : p1 + 2302 ≤ Δ := by
      by_contra hle
      have hfa1 : inD1155 (Δ - p1) = false := Bool.eq_false_iff.mpr (fun h => hnot_p1 ⟨by omega, h⟩)
      have hr1 := not_inD1155_odd (by omega) (by omega) hfa1
      omega
    -- Now 3 ≤ Δ - (p0 + p1) ≤ 2301, even => Δ - (p0 + p1) ∈ {1150, 1152, 1154}
    have hfa01 : inD1155 (Δ - (p0 + p1)) = false :=
      Bool.eq_false_iff.mpr (fun h => hnot_p01 ⟨by omega, h⟩)
    have hr01_raw := not_inD1155_even (by omega) (by omega) hfa01
    have hr01 : Δ - (p0 + p1) = 1150 ∨ Δ - (p0 + p1) = 1152 ∨ Δ - (p0 + p1) = 1154 := by omega
    -- Therefore p0 ≥ 1155 => p0 ≥ 1163 => Δ ≥ 3484 > 3473 > p2
    have hp0_1163 : 1163 ≤ p0 := prime_ge_1163_of_ge_1155 hp0 (by omega)
    have hD_gt_p2 : p2 + 3 ≤ Δ := by omega
    -- Also rule out Δ - p2 ≥ 2302 using (p0 + p2) and (p1 + p2)
    have hD_p2_le : Δ - p2 ≤ 2301 := by
      by_contra hgt
      -- 3 ≤ Δ - (p0 + p2) ≤ 1152, even => Δ - (p0 + p2) ∈ {1150, 1152}
      have hfa02 : inD1155 (Δ - (p0 + p2)) = false :=
        Bool.eq_false_iff.mpr (fun h => hnot_p02 ⟨by omega, h⟩)
      have hr02 := not_inD1155_even (by omega) (by omega) hfa02
      -- One of p0, p0+2, p0+4 is divisible by 3, so p2 ≥ p0 + 6
      have h3p0 : p0 % 3 ≠ 0 := by
        intro h; rcases (Nat.dvd_prime hp0).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
      have h3p1 : p1 % 3 ≠ 0 := by
        intro h; rcases (Nat.dvd_prime hp1).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
      have h3p2 : p2 % 3 ≠ 0 := by
        intro h; rcases (Nat.dvd_prime hp2).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
      have hp2_ge6 : p0 + 6 ≤ p2 := prime_triple_gap_ge_6 hp0_odd hp1_odd hp2_odd h3p0 h3p1 h3p2 h01 h12
      -- Now 3 ≤ Δ - (p1 + p2) ≤ 1148 and even => inD1155 (Δ - (p1 + p2)) = true!
      have hin12 : inD1155 (Δ - (p1 + p2)) = true := by
        simp only [inD1155, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        omega
      exact hnot_p12 ⟨by omega, hin12⟩
    have hfa2 : inD1155 (Δ - p2) = false :=
      Bool.eq_false_iff.mpr (fun h => hnot_p2 ⟨by omega, h⟩)
    have hr2 := not_inD1155_odd (by omega) (by omega) hfa2
    exact ⟨hr01, hD_lt_3p0, hr2⟩

/- ### Part 6: Certified finite checker for Case B Category A & Category B -/

private def isPrimeTrialGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if n < d * d then true
      else if n % d == 0 then false
      else isPrimeTrialGo n fuel (d + 2)

private def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeTrialGo n 35 3

private lemma isPrimeTrialGo_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d, 3 ≤ d → d < n → isPrimeTrialGo n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _ _; simp [isPrimeTrialGo]
  | succ fuel ih =>
    intro d hd hdn
    simp only [isPrimeTrialGo]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases (Nat.dvd_prime hn).mp hdvd with rfl | rfl <;> omega
    · have hdn2 : d + 2 < n := by
        by_contra hge
        have hle : n ≤ d + 2 := by omega
        have hdd : d * d ≤ d + 2 := by omega
        nlinarith
      exact ih (d + 2) (by omega) hdn2

private lemma isPrimeTrial_of_prime {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) :
    isPrimeTrial n = true := by
  have hodd : n % 2 = 1 := by rcases hn.eq_two_or_odd with rfl | h <;> omega
  simp only [isPrimeTrial, show ¬ (n < 2) by omega, ↓reduceIte,
    show (n == 2) = false by exact beq_false_of_ne (by omega),
    show (n % 2 == 0) = false by exact beq_false_of_ne (by omega)]
  exact isPrimeTrialGo_of_prime hn 35 3 (by omega) (by omega)

private def primes4550Chunks : List (List ℕ) :=
[
  [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289],
  [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447],
  [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579],
  [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723],
  [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879],
  [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039],
  [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207],
  [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351],
  [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521],
  [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683],
  [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803],
  [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971],
  [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169],
  [3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329],
  [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499],
  [3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637],
  [3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803],
  [3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967],
  [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133],
  [4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289],
  [4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483],
  [4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549]
]

private def primes3473Chunks : List (List ℕ) :=
[
  [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289],
  [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447],
  [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579],
  [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723],
  [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879],
  [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039],
  [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207],
  [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351],
  [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521],
  [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683],
  [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803],
  [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971],
  [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169],
  [3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329],
  [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469]
]

private def primes2297Chunks : List (List ℕ) :=
[
  [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289],
  [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447],
  [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579],
  [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723],
  [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879],
  [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039],
  [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207],
  [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]
]

private def primes1920Chunks : List (List ℕ) :=
[
  [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279],
  [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427],
  [1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543],
  [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663],
  [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801],
  [1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
]

private def inChunks (chunks : List (List ℕ)) (p : ℕ) : Bool :=
  chunks.any (fun c => c.any (fun x => x == p))

private lemma primes4550_complete_check :
    (List.range 60).all (fun i =>
      (List.range 60).all (fun j =>
        let n := 1151 + 60 * i + j
        if 4550 < n then true
        else if isPrimeTrial n then inChunks primes4550Chunks n
        else true)) = true := by decide

private lemma mem_primes4550Chunks_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1151 ≤ p) (hhi : p ≤ 4550) :
    ∃ c ∈ primes4550Chunks, p ∈ c := by
  have hchk := primes4550_complete_check
  simp only [List.all_eq_true, List.mem_range] at hchk
  set i := (p - 1151) / 60
  set j := (p - 1151) % 60
  have hi : i < 60 := by omega
  have hj : j < 60 := Nat.mod_lt _ (by decide)
  have h1 := hchk i hi j hj
  have hp_eq : 1151 + 60 * i + j = p := by
    have := Nat.div_add_mod (p - 1151) 60; omega
  rw [hp_eq, if_neg (by omega), isPrimeTrial_of_prime hp (by omega), if_pos rfl] at h1
  simp only [inChunks, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨c, hc, x, hx, rfl⟩
  exact ⟨c, hc, hx⟩

private lemma primes3473_sub_check :
    primes4550Chunks.all (fun c => c.all (fun p =>
      if p < 3473 then inChunks primes3473Chunks p else true)) = true := by decide

private lemma mem_primes3473Chunks_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1151 ≤ p) (hhi : p < 3473) :
    ∃ c ∈ primes3473Chunks, p ∈ c := by
  rcases mem_primes4550Chunks_of_prime hp hlo (by omega) with ⟨c, hc, hpc⟩
  have hchk := primes3473_sub_check
  simp only [List.all_eq_true] at hchk
  have h1 := hchk c hc p hpc
  rw [if_pos hhi] at h1
  simp only [inChunks, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨c', hc', x, hx, rfl⟩
  exact ⟨c', hc', hx⟩

private lemma primes2297_sub_check :
    primes4550Chunks.all (fun c => c.all (fun p =>
      if p ≤ 2297 then inChunks primes2297Chunks p else true)) = true := by decide

private lemma mem_primes2297Chunks_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1151 ≤ p) (hhi : p ≤ 2297) :
    ∃ c ∈ primes2297Chunks, p ∈ c := by
  rcases mem_primes4550Chunks_of_prime hp hlo (by omega) with ⟨c, hc, hpc⟩
  have hchk := primes2297_sub_check
  simp only [List.all_eq_true] at hchk
  have h1 := hchk c hc p hpc
  rw [if_pos hhi] at h1
  simp only [inChunks, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨c', hc', x, hx, rfl⟩
  exact ⟨c', hc', hx⟩

private lemma primes1920_sub_check :
    primes4550Chunks.all (fun c => c.all (fun p =>
      if p < 1921 then inChunks primes1920Chunks p else true)) = true := by decide

private lemma mem_primes1920Chunks_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1151 ≤ p) (hhi : p < 1921) :
    ∃ c ∈ primes1920Chunks, p ∈ c := by
  rcases mem_primes4550Chunks_of_prime hp hlo (by omega) with ⟨c, hc, hpc⟩
  have hchk := primes1920_sub_check
  simp only [List.all_eq_true] at hchk
  have h1 := hchk c hc p hpc
  rw [if_pos hhi] at h1
  simp only [inChunks, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨c', hc', x, hx, rfl⟩
  exact ⟨c', hc', hx⟩

private def checkQuad (D3 S3 t p3 : ℕ) : Bool :=
  if (p3 + 1) % 5 == 0 && t % 5 != 0 then true
  else if (p3 + 1) % 7 == 0 && t % 7 != 0 then true
  else if (p3 + 1) % 11 == 0 && t % 11 != 0 then true
  else if p3 + 3 ≤ t && t - p3 ≤ 2304 && inD1155 (t - p3) then true
  else
    let D4 := D3 * p3
    let S4 := S3 * (p3 + 1)
    if 2 * D4 ≤ S4 then true
    else
      let A4 := 2 * D4 - S4
      if S4 ≤ t then true
      else
        let num := S4 - t
        if num % A4 != 0 then true
        else
          let p4 := num / A4
          decide (p4 ≤ p3) || decide (LIMIT ≤ D4 * p4)

private def checkTripleChunk (D3 S3 p2 p3max t : ℕ) (chunk : List ℕ) : Bool :=
  match chunk with
  | [] => true
  | p_lo :: _ =>
      if p3max < p_lo then true
      else chunk.all (fun p3 =>
        if p3 ≤ p2 || p3max < p3 then true
        else checkQuad D3 S3 t p3)

private def checkTriple (p0 p1 p2 t : ℕ) : Bool :=
  if p2 ≤ p1 then true
  else if (p2 + 1) % 5 == 0 && t % 5 != 0 then true
  else if (p2 + 1) % 7 == 0 && t % 7 != 0 then true
  else if (p2 + 1) % 11 == 0 && t % 11 != 0 then true
  else if p2 + 3 ≤ t && t - p2 ≤ 2304 && inD1155 (t - p2) then true
  else
    let D3 := 1155 * p0 * p1 * p2
    let S3 := 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1)
    if 2 * D3 ≤ S3 then true
    else
      let A3 := 2 * D3 - S3
      let p3max := (2 * S3) / A3
      if p3max ≤ p2 then true
      else if 4550 < p3max then false
      else primes4550Chunks.all (checkTripleChunk D3 S3 p2 p3max t)

private lemma primes4550Chunks_sorted :
    primes4550Chunks.all (fun c =>
      match c with
      | [] => true
      | h :: rest => rest.all (fun x => decide (h ≤ x))) = true := by decide

private lemma checkQuad_sound {p0 p1 p2 p3 p4 t : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (_hp4 : p4.Prime)
    (h0l : 1151 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hlt : 1155 * p0 * p1 * p2 * p3 * p4 < LIMIT)
    (ht_eq : t = 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
      2 * (1155 * p0 * p1 * p2 * p3 * p4))
    (hab : 2 * (1155 * p0 * p1 * p2 * p3 * p4) <
      2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef4 : (1155 * p0 * p1 * p2 * p3).Deficient)
    (hnot_p3 : ¬ (p3 ≤ t ∧ inD1155 (t - p3) = true))
    (hmod5 : 5 ∣ (p3 + 1) → 5 ∣ t)
    (hmod7 : 7 ∣ (p3 + 1) → 7 ∣ t)
    (hmod11 : 11 ∣ (p3 + 1) → 11 ∣ t)
    (hchk : checkQuad (1155 * p0 * p1 * p2) (2304 * (p0 + 1) * (p1 + 1) * (p2 + 1)) t p3 = true) :
    False := by
  set D3 := 1155 * p0 * p1 * p2
  set S3 := 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1)
  unfold checkQuad at hchk
  have h5f : ((p3 + 1) % 5 == 0 && t % 5 != 0) = false := by
    by_cases h : (p3 + 1) % 5 = 0
    · have ht5 : 5 ∣ t := hmod5 (Nat.dvd_of_mod_eq_zero h)
      have : t % 5 = 0 := Nat.mod_eq_zero_of_dvd ht5
      simp [h, this]
    · simp [beq_false_of_ne h]
  have h7f : ((p3 + 1) % 7 == 0 && t % 7 != 0) = false := by
    by_cases h : (p3 + 1) % 7 = 0
    · have ht7 : 7 ∣ t := hmod7 (Nat.dvd_of_mod_eq_zero h)
      have : t % 7 = 0 := Nat.mod_eq_zero_of_dvd ht7
      simp [h, this]
    · simp [beq_false_of_ne h]
  have h11f : ((p3 + 1) % 11 == 0 && t % 11 != 0) = false := by
    by_cases h : (p3 + 1) % 11 = 0
    · have ht11 : 11 ∣ t := hmod11 (Nat.dvd_of_mod_eq_zero h)
      have : t % 11 = 0 := Nat.mod_eq_zero_of_dvd ht11
      simp [h, this]
    · simp [beq_false_of_ne h]
  have hcovf : (decide (p3 + 3 ≤ t) && decide (t - p3 ≤ 2304) && inD1155 (t - p3)) = false := by
    by_cases h1 : p3 + 3 ≤ t
    · by_cases h2 : inD1155 (t - p3) = true
      · exact absurd ⟨by omega, h2⟩ hnot_p3
      · simp [Bool.eq_false_iff.mpr h2]
    · simp [h1]
  rw [h5f, h7f, h11f] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hcovf' : ¬ (p3 + 3 ≤ t ∧ t - p3 ≤ 2304 ∧ inD1155 (t - p3) = true) := by
    rintro ⟨h1, _, h3⟩; exact hnot_p3 ⟨by omega, h3⟩
  rw [if_neg (by simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcovf')] at hchk
  set D4 := D3 * p3
  set S4 := S3 * (p3 + 1)
  have hsig4 : ∑ d ∈ D4.divisors, d = S4 := by
    have h := sigma_5_factors (e0 := 1) (e1 := 1) (e2 := 1) (e3 := 1)
      hp0 hp1 hp2 hp3 (by omega) h01 h12 h23
    simpa [sigmaPE_one, D4, D3, S4, S3] using h
  have hS4_lt : S4 < 2 * D4 := by
    rw [Nat.Deficient] at hdef4
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := D4)
    rw [hsig4] at h2; omega
  rw [if_neg (by omega : ¬ 2 * D4 ≤ S4)] at hchk
  set A4 := 2 * D4 - S4
  have hA4_pos : 0 < A4 := by omega
  have hAS4 : A4 + S4 = 2 * D4 := by dsimp only [A4]; exact Nat.sub_add_cancel (le_of_lt hS4_lt)
  have hlin : A4 * p4 + t = S4 := by
    have h1 : S4 * (p4 + 1) = 2 * (D4 * p4) + t := by
      change t = S4 * (p4 + 1) - 2 * (D4 * p4) at ht_eq
      change 2 * (D4 * p4) < S4 * (p4 + 1) at hab
      rw [ht_eq, Nat.add_sub_of_le (le_of_lt hab)]
    have h2 : A4 * p4 + S4 * p4 = 2 * (D4 * p4) := by
      calc A4 * p4 + S4 * p4 = (A4 + S4) * p4 := by ring
        _ = (2 * D4) * p4 := by rw [hAS4]
        _ = 2 * (D4 * p4) := by ring
    have h3 : S4 * (p4 + 1) = S4 * p4 + S4 := by ring
    omega
  have hS4_gt_t : t < S4 := by
    have : 0 < A4 * p4 := Nat.mul_pos hA4_pos (by omega)
    omega
  rw [if_neg (by omega : ¬ S4 ≤ t)] at hchk
  have hnum_eq : S4 - t = A4 * p4 := by omega
  have hmod0 : (S4 - t) % A4 = 0 := by rw [hnum_eq, Nat.mul_mod_right]
  rw [show ((S4 - t) % A4 != 0) = false by simp [hmod0]] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hp4_eq : (S4 - t) / A4 = p4 := by rw [hnum_eq, Nat.mul_div_right _ hA4_pos]
  rw [hp4_eq] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hD4p4 : D4 * p4 = 1155 * p0 * p1 * p2 * p3 * p4 := rfl
  rw [hD4p4] at hchk
  omega

private lemma checkTriple_sound {p0 p1 p2 p3 p4 t : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 1151 ≤ p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hlt : 1155 * p0 * p1 * p2 * p3 * p4 < LIMIT)
    (ht_eq : t = 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) -
      2 * (1155 * p0 * p1 * p2 * p3 * p4))
    (hab : 2 * (1155 * p0 * p1 * p2 * p3 * p4) <
      2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef3 : (1155 * p0 * p1 * p2).Deficient)
    (hdef4 : (1155 * p0 * p1 * p2 * p3).Deficient)
    (hnot_p2 : ¬ (p2 ≤ t ∧ inD1155 (t - p2) = true))
    (hnot_p3 : ¬ (p3 ≤ t ∧ inD1155 (t - p3) = true))
    (hmod5 : ∀ q, (q = p2 ∨ q = p3) → 5 ∣ (q + 1) → 5 ∣ t)
    (hmod7 : ∀ q, (q = p2 ∨ q = p3) → 7 ∣ (q + 1) → 7 ∣ t)
    (hmod11 : ∀ q, (q = p2 ∨ q = p3) → 11 ∣ (q + 1) → 11 ∣ t)
    (hchk : checkTriple p0 p1 p2 t = true) :
    False := by
  unfold checkTriple at hchk
  rw [if_neg (by omega : ¬ p2 ≤ p1)] at hchk
  have h5f : ((p2 + 1) % 5 == 0 && t % 5 != 0) = false := by
    by_cases h : (p2 + 1) % 5 = 0
    · have : t % 5 = 0 := Nat.mod_eq_zero_of_dvd (hmod5 p2 (Or.inl rfl) (Nat.dvd_of_mod_eq_zero h))
      simp [h, this]
    · simp [beq_false_of_ne h]
  have h7f : ((p2 + 1) % 7 == 0 && t % 7 != 0) = false := by
    by_cases h : (p2 + 1) % 7 = 0
    · have : t % 7 = 0 := Nat.mod_eq_zero_of_dvd (hmod7 p2 (Or.inl rfl) (Nat.dvd_of_mod_eq_zero h))
      simp [h, this]
    · simp [beq_false_of_ne h]
  have h11f : ((p2 + 1) % 11 == 0 && t % 11 != 0) = false := by
    by_cases h : (p2 + 1) % 11 = 0
    · have : t % 11 = 0 := Nat.mod_eq_zero_of_dvd (hmod11 p2 (Or.inl rfl) (Nat.dvd_of_mod_eq_zero h))
      simp [h, this]
    · simp [beq_false_of_ne h]
  rw [h5f, h7f, h11f] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hcovf' : ¬ (p2 + 3 ≤ t ∧ t - p2 ≤ 2304 ∧ inD1155 (t - p2) = true) := by
    rintro ⟨h1, _, h3⟩; exact hnot_p2 ⟨by omega, h3⟩
  rw [if_neg (by simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcovf')] at hchk
  set D3 := 1155 * p0 * p1 * p2
  set S3 := 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1)
  have hsig3 : ∑ d ∈ D3.divisors, d = S3 := by
    have c0 : Nat.Coprime 1155 p0 := coprime_1155_of_prime_ge_443 hp0 (by omega)
    have c1 : Nat.Coprime (1155 * p0) p1 :=
      (coprime_1155_of_prime_ge_443 hp1 (by omega)).mul_left ((Nat.coprime_primes hp0 hp1).mpr (by omega))
    have c2 : Nat.Coprime (1155 * p0 * p1) p2 :=
      ((coprime_1155_of_prime_ge_443 hp2 (by omega)).mul_left ((Nat.coprime_primes hp0 hp2).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp1 hp2).mpr (by omega))
    rw [show D3 = 1155 * p0 * p1 * p2 from rfl,
        sum_divisors_mul_of_coprime c2, sum_divisors_mul_of_coprime c1,
        sum_divisors_mul_of_coprime c0, sum_divisors_1155]
    have hsp : ∀ p : ℕ, p.Prime → ∑ d ∈ p.divisors, d = p + 1 := fun p hp => by
      have := sum_divisors_prime_pow_eq_sigmaPE hp 1
      simpa [sigmaPE_one] using this
    rw [hsp p0 hp0, hsp p1 hp1, hsp p2 hp2]
  have hS3_lt : S3 < 2 * D3 := by
    rw [Nat.Deficient] at hdef3
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := D3)
    rw [hsig3] at h2; omega
  rw [if_neg (by omega : ¬ 2 * D3 ≤ S3)] at hchk
  set A3 := 2 * D3 - S3
  have hA3_pos : 0 < A3 := by omega
  have hAS3 : A3 + S3 = 2 * D3 := by dsimp only [A3]; exact Nat.sub_add_cancel (le_of_lt hS3_lt)
  have hA3p3_lt : A3 * p3 < 2 * S3 := by
    have h1 : 2 * (D3 * (p3 * p4)) < S3 * ((p3 + 1) * (p4 + 1)) := by
      have hn : 1155 * p0 * p1 * p2 * p3 * p4 = D3 * (p3 * p4) := by dsimp only [D3]; ring
      have hs : 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
          S3 * ((p3 + 1) * (p4 + 1)) := by dsimp only [S3]; ring
      rw [hn, hs] at hab; exact hab
    have h2 : A3 * (p3 * p4) + S3 * (p3 * p4) = 2 * (D3 * (p3 * p4)) := by
      calc A3 * (p3 * p4) + S3 * (p3 * p4) = (A3 + S3) * (p3 * p4) := by ring
        _ = (2 * D3) * (p3 * p4) := by rw [hAS3]
        _ = 2 * (D3 * (p3 * p4)) := by ring
    have h3 : S3 * ((p3 + 1) * (p4 + 1)) = S3 * (p3 * p4) + S3 * (p3 + p4 + 1) := by ring
    have h4 : A3 * p3 * p4 < 2 * S3 * p4 := by
      have h5 : S3 * (p3 + p4 + 1) ≤ S3 * (2 * p4) := Nat.mul_le_mul_left S3 (by omega)
      have h6 : A3 * (p3 * p4) = A3 * p3 * p4 := by ring
      have h7 : S3 * (2 * p4) = 2 * S3 * p4 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h4
  set p3max := (2 * S3) / A3
  have hp3_le_max : p3 ≤ p3max := by
    have hdm : A3 * p3max + (2 * S3) % A3 = 2 * S3 := Nat.div_add_mod (2 * S3) A3
    have hlt' : A3 * p3 < A3 * (p3max + 1) := by
      have hmul : A3 * (p3max + 1) = A3 * p3max + A3 := by ring
      have hmod_lt : (2 * S3) % A3 < A3 := Nat.mod_lt _ hA3_pos
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt'
    omega
  rw [if_neg (by omega : ¬ p3max ≤ p2)] at hchk
  by_cases h4550 : 4550 < p3max
  · rw [if_pos h4550] at hchk; exact Bool.noConfusion hchk
  · rw [if_neg h4550] at hchk
    rcases mem_primes4550Chunks_of_prime hp3 (by omega) (by omega) with ⟨c, hc, hp3c⟩
    simp only [List.all_eq_true] at hchk
    have hc_ok := hchk c hc
    have hsort := primes4550Chunks_sorted
    simp only [List.all_eq_true] at hsort
    have hc_sort := hsort c hc
    cases c with
    | nil => cases hp3c
    | cons p_lo rest =>
      have hp_lo_le : p_lo ≤ p3 := by
        rcases List.mem_cons.mp hp3c with rfl | hp3_rest
        · exact le_refl _
        · simp only [List.all_eq_true, decide_eq_true_eq] at hc_sort
          exact hc_sort p3 hp3_rest
      simp only [checkTripleChunk] at hc_ok
      rw [if_neg (by omega : ¬ p3max < p_lo)] at hc_ok
      simp only [List.all_eq_true] at hc_ok
      have hp3_ok := hc_ok p3 hp3c
      rw [if_neg (by simp [Bool.or_eq_true, decide_eq_true_eq]; omega)] at hp3_ok
      exact checkQuad_sound hp0 hp1 hp2 hp3 hp4 h0l h01 h12 h23 h34 hlt ht_eq hab hdef4 hnot_p3
        (hmod5 p3 (Or.inr rfl)) (hmod7 p3 (Or.inr rfl)) (hmod11 p3 (Or.inr rfl)) hp3_ok


private def catA16 : List (ℕ × ℕ × ℕ) :=
[
  (1153, 1163, 2310),
  (1213, 1223, 2370),
  (1303, 1307, 2454),
  (1321, 1327, 2478),
  (1361, 1367, 2514),
  (1481, 1487, 2634),
  (1657, 1663, 2814),
  (1657, 1667, 2814),
  (1663, 1667, 2814),
  (1697, 1699, 2850),
  (1801, 1811, 2958),
  (1867, 1871, 3018),
  (1873, 1877, 3030),
  (1873, 1879, 3030),
  (1877, 1879, 3030),
  (1901, 1907, 3054)
]

private lemma catA16_complete :
    primes1920Chunks.all (fun c0 => c0.all (fun p0 =>
      [1147, 1151, 1153, 1157].all (fun r0 =>
        let t := p0 + r0
        if t % 12 != 6 || t % 9 == 0 then true
        else if ((p0 + 1) % 5 == 0 && t % 5 != 0) ||
                ((p0 + 1) % 7 == 0 && t % 7 != 0) ||
                ((p0 + 1) % 11 == 0 && t % 11 != 0) then true
        else [1147, 1151, 1153, 1157].all (fun r1 =>
          if r0 ≤ r1 then true
          else
            let p1 := t - r1
            if !inChunks primes2297Chunks p1 then true
            else if ((p1 + 1) % 5 == 0 && t % 5 != 0) ||
                    ((p1 + 1) % 7 == 0 && t % 7 != 0) ||
                    ((p1 + 1) % 11 == 0 && t % 11 != 0) then true
            else catA16.any (fun x => x.1 == p0 && x.2.1 == p1 && x.2.2 == t))))) = true := by decide

private def checkCatAPairChunk (p0 p1 t : ℕ) (c : List ℕ) : Bool :=
  c.all (fun p2 => checkTriple p0 p1 p2 t)

private lemma catA_big0_c0 : checkCatAPairChunk 1153 1163 2310 [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289] = true := by decide

private lemma catA_big0_c1 : checkCatAPairChunk 1153 1163 2310 [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447] = true := by decide

private lemma catA_big0_c2 : checkCatAPairChunk 1153 1163 2310 [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579] = true := by decide

private lemma catA_big0_c3 : checkCatAPairChunk 1153 1163 2310 [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] = true := by decide

private lemma catA_big0_c4 : checkCatAPairChunk 1153 1163 2310 [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879] = true := by decide

private lemma catA_big0_c5 : checkCatAPairChunk 1153 1163 2310 [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] = true := by decide

private lemma catA_big0_c6 : checkCatAPairChunk 1153 1163 2310 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207] = true := by decide

private lemma catA_big0_c7 : checkCatAPairChunk 1153 1163 2310 [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] = true := by decide

private lemma catA_big0_c8 : checkCatAPairChunk 1153 1163 2310 [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521] = true := by decide

private lemma catA_big0_c9 : checkCatAPairChunk 1153 1163 2310 [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] = true := by decide

private lemma catA_big0_c10 : checkCatAPairChunk 1153 1163 2310 [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] = true := by decide

private lemma catA_big0_c11 : checkCatAPairChunk 1153 1163 2310 [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] = true := by decide

private lemma catA_big0_c12 : checkCatAPairChunk 1153 1163 2310 [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169] = true := by decide

private lemma catA_big0_c13 : checkCatAPairChunk 1153 1163 2310 [3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] = true := by decide

private lemma catA_big0_c14 : checkCatAPairChunk 1153 1163 2310 [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469] = true := by decide

private lemma catA_big0_ok :
    primes3473Chunks.all (checkCatAPairChunk 1153 1163 2310) = true := by
  simp only [primes3473Chunks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨catA_big0_c0, catA_big0_c1, catA_big0_c2, catA_big0_c3, catA_big0_c4, catA_big0_c5, catA_big0_c6, catA_big0_c7, catA_big0_c8, catA_big0_c9, catA_big0_c10, catA_big0_c11, catA_big0_c12, catA_big0_c13, catA_big0_c14⟩

private lemma catA_big1_c0 : checkCatAPairChunk 1213 1223 2370 [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289] = true := by decide

private lemma catA_big1_c1 : checkCatAPairChunk 1213 1223 2370 [1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447] = true := by decide

private lemma catA_big1_c2 : checkCatAPairChunk 1213 1223 2370 [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579] = true := by decide

private lemma catA_big1_c3 : checkCatAPairChunk 1213 1223 2370 [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] = true := by decide

private lemma catA_big1_c4 : checkCatAPairChunk 1213 1223 2370 [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879] = true := by decide

private lemma catA_big1_c5 : checkCatAPairChunk 1213 1223 2370 [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] = true := by decide

private lemma catA_big1_c6 : checkCatAPairChunk 1213 1223 2370 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207] = true := by decide

private lemma catA_big1_c7 : checkCatAPairChunk 1213 1223 2370 [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] = true := by decide

private lemma catA_big1_c8 : checkCatAPairChunk 1213 1223 2370 [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521] = true := by decide

private lemma catA_big1_c9 : checkCatAPairChunk 1213 1223 2370 [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] = true := by decide

private lemma catA_big1_c10 : checkCatAPairChunk 1213 1223 2370 [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] = true := by decide

private lemma catA_big1_c11 : checkCatAPairChunk 1213 1223 2370 [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] = true := by decide

private lemma catA_big1_c12 : checkCatAPairChunk 1213 1223 2370 [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169] = true := by decide

private lemma catA_big1_c13 : checkCatAPairChunk 1213 1223 2370 [3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] = true := by decide

private lemma catA_big1_c14 : checkCatAPairChunk 1213 1223 2370 [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469] = true := by decide

private lemma catA_big1_ok :
    primes3473Chunks.all (checkCatAPairChunk 1213 1223 2370) = true := by
  simp only [primes3473Chunks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨catA_big1_c0, catA_big1_c1, catA_big1_c2, catA_big1_c3, catA_big1_c4, catA_big1_c5, catA_big1_c6, catA_big1_c7, catA_big1_c8, catA_big1_c9, catA_big1_c10, catA_big1_c11, catA_big1_c12, catA_big1_c13, catA_big1_c14⟩

private def catARest : List (ℕ × ℕ × ℕ) :=
[
  (1303, 1307, 2454),
  (1321, 1327, 2478),
  (1361, 1367, 2514),
  (1481, 1487, 2634),
  (1657, 1663, 2814),
  (1657, 1667, 2814),
  (1663, 1667, 2814),
  (1697, 1699, 2850),
  (1801, 1811, 2958),
  (1867, 1871, 3018),
  (1873, 1877, 3030),
  (1873, 1879, 3030),
  (1877, 1879, 3030),
  (1901, 1907, 3054)
]

private lemma catARest_ok :
    catARest.all (fun x => primes3473Chunks.all (checkCatAPairChunk x.1 x.2.1 x.2.2)) = true := by decide

private lemma catA16_all_ok :
    catA16.all (fun x => primes3473Chunks.all (checkCatAPairChunk x.1 x.2.1 x.2.2)) = true := by
  have h0 := catA_big0_ok
  have h1 := catA_big1_ok
  have hr := catARest_ok
  simp only [catA16, catARest, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr ⊢
  exact ⟨h0, h1, hr⟩


private def catB_b0 : List (ℕ × ℕ × ℕ × ℕ) := [(1163, 1171, 2333, 3486), (1181, 1201, 2377, 3534), (1181, 1201, 2381, 3534), (1181, 1201, 2383, 3534), (1193, 1213, 2411, 3558), (1193, 1223, 2417, 3570), (1193, 1223, 2423, 3570), (1201, 1217, 2417, 3570), (1201, 1217, 2423, 3570), (1229, 1249, 2473, 3630), (1237, 1291, 2521, 3678), (1237, 1291, 2531, 3678), (1277, 1283, 2557, 3714), (1277, 1307, 2591, 3738), (1277, 1321, 2593, 3750), (1277, 1381, 2657, 3810), (1277, 1381, 2663, 3810), (1279, 1321, 2593, 3750)]

private def catB_b1 : List (ℕ × ℕ × ℕ × ℕ) := [(1279, 1381, 2657, 3810), (1279, 1381, 2663, 3810), (1283, 1301, 2591, 3738), (1283, 1303, 2591, 3738), (1283, 1373, 2657, 3810), (1283, 1373, 2663, 3810), (1289, 1307, 2593, 3750), (1289, 1367, 2657, 3810), (1289, 1367, 2663, 3810), (1291, 1307, 2593, 3750), (1291, 1367, 2657, 3810), (1291, 1367, 2663, 3810), (1291, 1381, 2671, 3822), (1301, 1367, 2671, 3822), (1303, 1321, 2621, 3774), (1303, 1367, 2671, 3822), (1307, 1327, 2633, 3786), (1307, 1361, 2671, 3822)]

private def catB_b2 : List (ℕ × ℕ × ℕ × ℕ) := [(1307, 1423, 2731, 3882), (1307, 1433, 2741, 3894), (1321, 1373, 2693, 3846), (1321, 1423, 2741, 3894), (1321, 1447, 2767, 3918), (1321, 1459, 2777, 3930), (1321, 1481, 2797, 3954), (1321, 1481, 2801, 3954), (1321, 1481, 2803, 3954), (1327, 1367, 2693, 3846), (1327, 1381, 2707, 3858), (1327, 1381, 2711, 3858), (1327, 1453, 2777, 3930), (1361, 1367, 2731, 3882), (1361, 1381, 2741, 3894), (1361, 1487, 2851, 4002), (1361, 1523, 2887, 4038), (1367, 1373, 2741, 3894)]

private def catB_b3 : List (ℕ × ℕ × ℕ × ℕ) := [(1367, 1409, 2777, 3930), (1367, 1433, 2797, 3954), (1367, 1433, 2801, 3954), (1367, 1433, 2803, 3954), (1367, 1471, 2833, 3990), (1367, 1471, 2843, 3990), (1367, 1481, 2851, 4002), (1367, 1553, 2917, 4074), (1367, 1553, 2927, 4074), (1381, 1423, 2797, 3954), (1381, 1423, 2801, 3954), (1381, 1423, 2803, 3954), (1381, 1459, 2833, 3990), (1381, 1459, 2843, 3990), (1381, 1471, 2851, 4002), (1381, 1543, 2917, 4074), (1381, 1543, 2927, 4074), (1381, 1579, 2957, 4110)]

private def catB_b4 : List (ℕ × ℕ × ℕ × ℕ) := [(1381, 1579, 2963, 4110), (1399, 1439, 2833, 3990), (1399, 1439, 2843, 3990), (1409, 1427, 2833, 3990), (1409, 1427, 2843, 3990), (1409, 1549, 2957, 4110), (1409, 1549, 2963, 4110), (1409, 1607, 3019, 4170), (1423, 1597, 3019, 4170), (1427, 1493, 2917, 4074), (1427, 1493, 2927, 4074), (1433, 1453, 2887, 4038), (1433, 1487, 2917, 4074), (1433, 1487, 2927, 4074), (1433, 1523, 2957, 4110), (1433, 1523, 2963, 4110), (1439, 1579, 3019, 4170), (1439, 1697, 3137, 4290)]

private def catB_b5 : List (ℕ × ℕ × ℕ × ℕ) := [(1439, 1699, 3137, 4290), (1447, 1571, 3019, 4170), (1447, 1621, 3061, 4218), (1447, 1621, 3067, 4218), (1453, 1471, 2917, 4074), (1453, 1471, 2927, 4074), (1453, 1613, 3061, 4218), (1453, 1613, 3067, 4218), (1453, 1747, 3203, 4350), (1459, 1499, 2957, 4110), (1459, 1499, 2963, 4110), (1459, 1559, 3019, 4170), (1459, 1741, 3203, 4350), (1471, 1487, 2957, 4110), (1471, 1487, 2963, 4110), (1471, 1489, 2957, 4110), (1471, 1489, 2963, 4110), (1471, 1549, 3019, 4170)]

private def catB_b6 : List (ℕ × ℕ × ℕ × ℕ) := [(1471, 1597, 3061, 4218), (1471, 1597, 3067, 4218), (1471, 1667, 3137, 4290), (1471, 1669, 3137, 4290), (1481, 1657, 3137, 4290), (1481, 1787, 3271, 4422), (1487, 1531, 3019, 4170), (1487, 1709, 3203, 4350), (1487, 1783, 3271, 4422), (1489, 1531, 3019, 4170), (1489, 1709, 3203, 4350), (1493, 1523, 3019, 4170), (1493, 1571, 3061, 4218), (1493, 1571, 3067, 4218), (1493, 1753, 3251, 4398), (1493, 1811, 3301, 4458), (1493, 1811, 3307, 4458), (1493, 1823, 3313, 4470)]

private def catB_b7 : List (ℕ × ℕ × ℕ × ℕ) := [(1493, 1823, 3319, 4470), (1493, 1823, 3323, 4470), (1499, 1697, 3203, 4350), (1499, 1699, 3203, 4350), (1511, 1831, 3347, 4494), (1523, 1543, 3061, 4218), (1523, 1543, 3067, 4218), (1523, 1613, 3137, 4290), (1523, 1723, 3251, 4398), (1523, 1747, 3271, 4422), (1523, 1783, 3301, 4458), (1523, 1783, 3307, 4458), (1523, 1867, 3391, 4542), (1531, 1607, 3137, 4290), (1531, 1667, 3203, 4350), (1531, 1669, 3203, 4350), (1531, 1741, 3271, 4422), (1531, 1787, 3313, 4470)]

private def catB_b8 : List (ℕ × ℕ × ℕ × ℕ) := [(1531, 1787, 3319, 4470), (1531, 1787, 3323, 4470), (1531, 1789, 3313, 4470), (1531, 1789, 3319, 4470), (1531, 1789, 3323, 4470), (1531, 1811, 3347, 4494), (1543, 1597, 3137, 4290), (1543, 1657, 3203, 4350), (1543, 1801, 3347, 4494), (1543, 1871, 3413, 4566), (1543, 1873, 3413, 4566), (1553, 1787, 3347, 4494), (1559, 1579, 3137, 4290), (1567, 1777, 3347, 4494), (1571, 1697, 3271, 4422), (1571, 1733, 3301, 4458), (1571, 1733, 3307, 4458), (1571, 1747, 3313, 4470)]

private def catB_b9 : List (ℕ × ℕ × ℕ × ℕ) := [(1571, 1747, 3319, 4470), (1571, 1747, 3323, 4470), (1579, 1619, 3203, 4350), (1579, 1621, 3203, 4350), (1579, 1741, 3313, 4470), (1579, 1741, 3319, 4470), (1579, 1741, 3323, 4470), (1597, 1601, 3203, 4350), (1597, 1723, 3313, 4470), (1597, 1723, 3319, 4470), (1597, 1723, 3323, 4470), (1597, 1747, 3347, 4494), (1597, 1867, 3461, 4614), (1597, 1867, 3463, 4614), (1597, 1867, 3467, 4614), (1601, 1667, 3271, 4422), (1601, 1741, 3347, 4494), (1601, 1787, 3391, 4542)]

private def catB_b10 : List (ℕ × ℕ × ℕ × ℕ) := [(1601, 1811, 3413, 4566), (1607, 1663, 3271, 4422), (1607, 1697, 3301, 4458), (1607, 1697, 3307, 4458), (1607, 1709, 3313, 4470), (1607, 1709, 3319, 4470), (1607, 1709, 3323, 4470), (1607, 1733, 3347, 4494), (1607, 1783, 3391, 4542), (1613, 1657, 3271, 4422), (1613, 1801, 3413, 4566), (1619, 1697, 3313, 4470), (1619, 1697, 3319, 4470), (1619, 1697, 3323, 4470), (1619, 1699, 3313, 4470), (1619, 1699, 3319, 4470), (1619, 1699, 3323, 4470), (1621, 1697, 3313, 4470)]

private def catB_b11 : List (ℕ × ℕ × ℕ × ℕ) := [(1621, 1697, 3319, 4470), (1621, 1697, 3323, 4470), (1621, 1699, 3313, 4470), (1621, 1699, 3319, 4470), (1621, 1699, 3323, 4470), (1621, 1721, 3347, 4494), (1621, 1723, 3347, 4494), (1657, 1663, 3313, 4470), (1657, 1663, 3319, 4470), (1657, 1663, 3323, 4470), (1657, 1733, 3391, 4542), (1663, 1753, 3413, 4566), (1663, 1801, 3461, 4614), (1663, 1801, 3463, 4614), (1663, 1801, 3467, 4614), (1667, 1723, 3391, 4542), (1667, 1747, 3413, 4566), (1723, 1741, 3461, 4614)]

private def catB_b12 : List (ℕ × ℕ × ℕ × ℕ) := [(1723, 1741, 3463, 4614), (1723, 1741, 3467, 4614)]

private def catBChunks : List (List (ℕ × ℕ × ℕ × ℕ)) := [catB_b0, catB_b1, catB_b2, catB_b3, catB_b4, catB_b5, catB_b6, catB_b7, catB_b8, catB_b9, catB_b10, catB_b11, catB_b12]

private def inCatBChunks (p0 p1 p2 t : ℕ) : Bool :=
  catBChunks.any (fun c => c.any (fun x => x.1 == p0 && x.2.1 == p1 && x.2.2.1 == p2 && x.2.2.2 == t))

private def catBCompleteChunk (c0 : List ℕ) : Bool :=
  c0.all (fun p0 =>
    primes2297Chunks.all (fun c1 => c1.all (fun p1 =>
      if p1 ≤ p0 then true
      else [1150, 1152, 1154].all (fun r =>
        let t := p0 + p1 + r
        if t % 12 != 6 || t % 9 == 0 || 3 * p0 - 3 < t then true
        else if ((p0 + 1) % 5 == 0 && t % 5 != 0) ||
                ((p0 + 1) % 7 == 0 && t % 7 != 0) ||
                ((p0 + 1) % 11 == 0 && t % 11 != 0) ||
                ((p1 + 1) % 5 == 0 && t % 5 != 0) ||
                ((p1 + 1) % 7 == 0 && t % 7 != 0) ||
                ((p1 + 1) % 11 == 0 && t % 11 != 0) then true
        else [1147, 1151, 1153, 1157].all (fun r2 =>
          let p2 := t - r2
          if p2 ≤ p1 || 3473 ≤ p2 then true
          else if !inChunks primes3473Chunks p2 then true
          else if ((p2 + 1) % 5 == 0 && t % 5 != 0) ||
                  ((p2 + 1) % 7 == 0 && t % 7 != 0) ||
                  ((p2 + 1) % 11 == 0 && t % 11 != 0) then true
          else inCatBChunks p0 p1 p2 t)))))

private lemma catB_comp_c0 : catBCompleteChunk [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] = true := by decide

private lemma catB_comp_c1 : catBCompleteChunk [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427] = true := by decide

private lemma catB_comp_c2 : catBCompleteChunk [1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543] = true := by decide

private lemma catB_comp_c3 : catBCompleteChunk [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663] = true := by decide

private lemma catB_comp_c4 : catBCompleteChunk [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801] = true := by decide

private lemma catB_comp_c5 : catBCompleteChunk [1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913] = true := by decide

private lemma catB36_complete :
    primes1920Chunks.all catBCompleteChunk = true := by
  simp only [primes1920Chunks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨catB_comp_c0, catB_comp_c1, catB_comp_c2, catB_comp_c3, catB_comp_c4, catB_comp_c5⟩

private lemma catB_ok_b0 : catB_b0.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b1 : catB_b1.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b2 : catB_b2.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b3 : catB_b3.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b4 : catB_b4.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b5 : catB_b5.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b6 : catB_b6.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b7 : catB_b7.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b8 : catB_b8.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b9 : catB_b9.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b10 : catB_b10.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b11 : catB_b11.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catB_ok_b12 : catB_b12.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2) = true := by decide

private lemma catBChunks_all_ok :
    catBChunks.all (fun c => c.all (fun x => checkTriple x.1 x.2.1 x.2.2.1 x.2.2.2)) = true := by
  simp only [catBChunks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨catB_ok_b0, catB_ok_b1, catB_ok_b2, catB_ok_b3, catB_ok_b4, catB_ok_b5, catB_ok_b6, catB_ok_b7, catB_ok_b8, catB_ok_b9, catB_ok_b10, catB_ok_b11, catB_ok_b12⟩


private lemma not_dvd_9_of_1155_mul {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0 : 443 ≤ p0) (h1 : 443 ≤ p1) (h2 : 443 ≤ p2) (h3 : 443 ≤ p3) (h4 : 443 ≤ p4) :
    ¬ 9 ∣ 1155 * p0 * p1 * p2 * p3 * p4 := by
  intro h9
  rcases h9 with ⟨k, hk⟩
  have h3m : 3 ∣ 385 * p0 * p1 * p2 * p3 * p4 := ⟨k, by
    have h1155 : 1155 * p0 * p1 * p2 * p3 * p4 = 3 * (385 * p0 * p1 * p2 * p3 * p4) := by ring
    have h9k : 9 * k = 3 * (3 * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by linarith)⟩
  have hprime3 : Nat.Prime 3 := by decide
  have hnd : ∀ q : ℕ, q.Prime → 443 ≤ q → ¬ 3 ∣ q := fun q hq hq443 hd => by
    rcases (Nat.dvd_prime hq).mp hd with h1 | h2 <;> omega
  have h385 : ¬ 3 ∣ 385 := by decide
  rcases hprime3.dvd_mul.mp h3m with h4' | h4'
  · rcases hprime3.dvd_mul.mp h4' with h3' | h3'
    · rcases hprime3.dvd_mul.mp h3' with h2' | h2'
      · rcases hprime3.dvd_mul.mp h2' with h1' | h1'
        · rcases hprime3.dvd_mul.mp h1' with h0' | h0'
          · exact h385 h0'
          · exact hnd p0 hp0 h0 h0'
        · exact hnd p1 hp1 h1 h1'
      · exact hnd p2 hp2 h2 h2'
    · exact hnd p3 hp3 h3 h3'
  · exact hnd p4 hp4 h4 h4'

private lemma caseB_small_delta {p0 p1 p2 p3 p4 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h0l : 1151 ≤ p0) (h0h : p0 < 1921) (h01 : p0 + 2 ≤ p1) (h1h : p1 ≤ 2297)
    (h12 : p1 + 2 ≤ p2) (h2h : p2 < 3473) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hlt : 1155 * p0 * p1 * p2 * p3 * p4 < LIMIT)
    (hab : 2 * (1155 * p0 * p1 * p2 * p3 * p4) <
      2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef : ∀ d ∈ (1155 * p0 * p1 * p2 * p3 * p4).properDivisors, d.Deficient)
    (hsmallD : (∑ d ∈ (1155 * p0 * p1 * p2 * p3 * p4).divisors, d) -
      2 * (1155 * p0 * p1 * p2 * p3 * p4) < 4 * p0 + 3) :
    (1155 * p0 * p1 * p2 * p3 * p4).Pseudoperfect := by
  set n := 1155 * p0 * p1 * p2 * p3 * p4
  set σ := ∑ d ∈ n.divisors, d
  set Δ := σ - 2 * n
  have hsig : σ = 2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have h := sigma_6_factors (e0 := 1) (e1 := 1) (e2 := 1) (e3 := 1) (e4 := 1)
      hp0 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [sigmaPE_one, n, σ] using h
  have hab_sig : 2 * n < ∑ d ∈ n.divisors, d := by change 2 * n < σ; rw [hsig]; exact hab
  have hn_pos : 0 < n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)
  have h1155_dvd : 1155 ∣ n := ⟨p0 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩
  have hlt_fac : ∀ a b : ℕ, 0 < a → 2 ≤ b → n = a * b → a < n := fun a b ha hb heq => by
    rw [heq]; exact lt_mul_of_one_lt_right ha (by omega)
  have hge2_mul : ∀ a b : ℕ, 2 ≤ a → 0 < b → 2 ≤ a * b := fun a b ha hb =>
    le_trans ha (Nat.le_mul_of_pos_right a hb)
  have h1155_lt : 1155 < n := hlt_fac 1155 (p0 * (p1 * (p2 * (p3 * p4)))) (by decide)
    (hge2_mul p0 _ (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have hp0_lt : p0 < n := hlt_fac p0 (1155 * (p1 * (p2 * (p3 * p4)))) (by omega)
    (hge2_mul 1155 _ (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have hp1_lt : p1 < n := hlt_fac p1 (1155 * (p0 * (p2 * (p3 * p4)))) (by omega)
    (hge2_mul 1155 _ (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have hp2_lt : p2 < n := hlt_fac p2 (1155 * (p0 * (p1 * (p3 * p4)))) (by omega)
    (hge2_mul 1155 _ (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have hp3_lt : p3 < n := hlt_fac p3 (1155 * (p0 * (p1 * (p2 * p4)))) (by omega)
    (hge2_mul 1155 _ (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have h3p0_lt : 3 * p0 < n := hlt_fac (3 * p0) (385 * (p1 * (p2 * (p3 * p4)))) (by omega)
    (hge2_mul 385 _ (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
    (by dsimp only [n]; ring)
  have hodd_n : n % 2 = 1 := by
    dsimp only [n]
    exact odd_mul (odd_mul (odd_mul (odd_mul (odd_mul (by decide)
      (prime_odd_of_ge_3 hp0 (by omega)))
      (prime_odd_of_ge_3 hp1 (by omega)))
      (prime_odd_of_ge_3 hp2 (by omega)))
      (prime_odd_of_ge_3 hp3 (by omega)))
      (prime_odd_of_ge_3 hp4 (by omega))
  have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 1155) h1155_dvd
  have h4s : 4 ∣ σ := by
    rw [hsig]; exact dvd_trans (by decide : 4 ∣ 2304)
      ⟨(p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have h3s : 3 ∣ σ := by
    rw [hsig]; exact dvd_trans (by decide : 3 ∣ 2304)
      ⟨(p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have h9s : 9 ∣ σ := by
    rw [hsig]; exact dvd_trans (by decide : 9 ∣ 2304)
      ⟨(p0 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have hmod12 : Δ % 12 = 6 := delta_congr_6_mod_12 hodd_n h3n h4s h3s (by rw [hsig]; exact hab)
  have h9n : ¬ 9 ∣ n := not_dvd_9_of_1155_mul hp0 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmod9 : Δ % 9 ≠ 0 := delta_not_dvd_9 h3n h9n h9s (by rw [hsig]; exact hab)
  -- If Δ ≤ 2304, D1155 covers Δ directly!
  by_cases hD_le : Δ ≤ 2304
  · rcases D1155_cov_mod12 hD_le hmod12 with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors := fun d hd =>
      Nat.mem_properDivisors.mpr ⟨dvd_trans (D1155_dvd (hTsub hd)) h1155_dvd,
        lt_of_le_of_lt (Nat.le_of_dvd (by decide) (D1155_dvd (hTsub hd))) h1155_lt⟩
    exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hTprop hTsum
  · have hD_lo : 2310 ≤ Δ := by omega
    -- Check if any elementary shift covers Δ; if so, n.Pseudoperfect immediately!
    have hnot_D1155_p : ∀ q : ℕ, q.Prime → 443 ≤ q → ∀ d ∈ D1155, q ≠ d := fun q hq h443 d hd heq =>
      not_dvd_1155_of_prime_ge_443 hq h443 (heq ▸ D1155_dvd hd)
    have hnot_D1155_3p0 : ∀ d ∈ D1155, 3 * p0 ≠ d := fun d hd heq =>
      not_dvd_1155_of_prime_ge_443 hp0 (by omega) (dvd_trans ⟨3, by ring⟩ (heq ▸ D1155_dvd hd))
    by_cases hp0_cov : p0 ≤ Δ ∧ inD1155 (Δ - p0) = true
    · rcases shift_elem_cover ⟨1155 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp0_lt
        (hnot_D1155_p p0 hp0 (by omega)) h1155_dvd h1155_lt hp0_cov.1 hp0_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp1_cov : p1 ≤ Δ ∧ inD1155 (Δ - p1) = true
    · rcases shift_elem_cover ⟨1155 * p0 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp1_lt
        (hnot_D1155_p p1 hp1 (by omega)) h1155_dvd h1155_lt hp1_cov.1 hp1_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp01_cov : p0 + p1 ≤ Δ ∧ inD1155 (Δ - (p0 + p1)) = true
    · rcases shift_pair_cover (by omega : p0 ≠ p1)
        ⟨1155 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp0_lt
        ⟨1155 * p0 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp1_lt
        (hnot_D1155_p p0 hp0 (by omega)) (hnot_D1155_p p1 hp1 (by omega))
        h1155_dvd h1155_lt hp01_cov.1 hp01_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases h3p0_cov : 3 * p0 ≤ Δ ∧ inD1155 (Δ - 3 * p0) = true
    · rcases shift_elem_cover ⟨385 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩ h3p0_lt
        hnot_D1155_3p0 h1155_dvd h1155_lt h3p0_cov.1 h3p0_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp2_cov : p2 ≤ Δ ∧ inD1155 (Δ - p2) = true
    · rcases shift_elem_cover ⟨1155 * p0 * p1 * p3 * p4, by dsimp only [n]; ring⟩ hp2_lt
        (hnot_D1155_p p2 hp2 (by omega)) h1155_dvd h1155_lt hp2_cov.1 hp2_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp02_cov : p0 + p2 ≤ Δ ∧ inD1155 (Δ - (p0 + p2)) = true
    · rcases shift_pair_cover (by omega : p0 ≠ p2)
        ⟨1155 * p1 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp0_lt
        ⟨1155 * p0 * p1 * p3 * p4, by dsimp only [n]; ring⟩ hp2_lt
        (hnot_D1155_p p0 hp0 (by omega)) (hnot_D1155_p p2 hp2 (by omega))
        h1155_dvd h1155_lt hp02_cov.1 hp02_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp12_cov : p1 + p2 ≤ Δ ∧ inD1155 (Δ - (p1 + p2)) = true
    · rcases shift_pair_cover (by omega : p1 ≠ p2)
        ⟨1155 * p0 * p2 * p3 * p4, by dsimp only [n]; ring⟩ hp1_lt
        ⟨1155 * p0 * p1 * p3 * p4, by dsimp only [n]; ring⟩ hp2_lt
        (hnot_D1155_p p1 hp1 (by omega)) (hnot_D1155_p p2 hp2 (by omega))
        h1155_dvd h1155_lt hp12_cov.1 hp12_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    by_cases hp3_cov : p3 ≤ Δ ∧ inD1155 (Δ - p3) = true
    · rcases shift_elem_cover ⟨1155 * p0 * p1 * p2 * p4, by dsimp only [n]; ring⟩ hp3_lt
        (hnot_D1155_p p3 hp3 (by omega)) h1155_dvd h1155_lt hp3_cov.1 hp3_cov.2 with ⟨T, hT, hs⟩
      exact pseudoperfect_of_excess_subset_sum hn_pos hab_sig T hT hs
    -- Otherwise, rule out by narrowing + certified checkTriple!
    exfalso
    have hmod_q : ∀ k : ℕ, k ∣ 1155 →
        (∀ q, (q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) → k ∣ (q + 1) → k ∣ Δ) := by
      intro k hk q hq hkq
      have hks : k ∣ σ := by
        rw [hsig]
        rcases hq with rfl | rfl | rfl | rfl
        · exact dvd_trans hkq ⟨2304 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
        · exact dvd_trans hkq ⟨2304 * (p0 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
        · exact dvd_trans hkq ⟨2304 * (p0 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
        · exact dvd_trans hkq ⟨2304 * (p0 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1), by ring⟩
      exact dvd_delta_of_dvd (dvd_trans hk h1155_dvd) hks
    have hm5 := hmod_q 5 (by decide)
    have hm7 := hmod_q 7 (by decide)
    have hm11 := hmod_q 11 (by decide)
    have hdef3 : (1155 * p0 * p1 * p2).Deficient :=
      hdef _ (Nat.mem_properDivisors.mpr ⟨⟨p3 * p4, by dsimp only [n]; ring⟩,
        hlt_fac (1155 * p0 * p1 * p2) (p3 * p4)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega))
          (hge2_mul p3 p4 (by omega) (by omega)) (by dsimp only [n]; ring)⟩)
    have hdef4 : (1155 * p0 * p1 * p2 * p3).Deficient :=
      hdef _ (Nat.mem_properDivisors.mpr ⟨⟨p4, rfl⟩,
        hlt_fac (1155 * p0 * p1 * p2 * p3) p4
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega))
          (by omega) rfl⟩)
    have hnarrow := caseB_small_delta_narrow hp0 hp1 hp2 h0l h0h h01 h1h h12 h2h h23 h34
      hD_lo hsmallD hmod12 hp0_cov hp1_cov hp01_cov h3p0_cov hp2_cov hp02_cov hp12_cov
    have hmod_neg : ∀ q : ℕ, (q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3) →
        (((q + 1) % 5 == 0 && Δ % 5 != 0) ||
         ((q + 1) % 7 == 0 && Δ % 7 != 0) ||
         ((q + 1) % 11 == 0 && Δ % 11 != 0)) = false := by
      intro q hq
      have f5 : ((q + 1) % 5 == 0 && Δ % 5 != 0) = false := by
        by_cases h : (q + 1) % 5 = 0
        · simp [h, Nat.mod_eq_zero_of_dvd (hm5 q hq (Nat.dvd_of_mod_eq_zero h))]
        · simp [beq_false_of_ne h]
      have f7 : ((q + 1) % 7 == 0 && Δ % 7 != 0) = false := by
        by_cases h : (q + 1) % 7 = 0
        · simp [h, Nat.mod_eq_zero_of_dvd (hm7 q hq (Nat.dvd_of_mod_eq_zero h))]
        · simp [beq_false_of_ne h]
      have f11 : ((q + 1) % 11 == 0 && Δ % 11 != 0) = false := by
        by_cases h : (q + 1) % 11 = 0
        · simp [h, Nat.mod_eq_zero_of_dvd (hm11 q hq (Nat.dvd_of_mod_eq_zero h))]
        · simp [beq_false_of_ne h]
      simp [f5, f7, f11]
    rcases mem_primes1920Chunks_of_prime hp0 h0l h0h with ⟨c0, hc0, hp0c⟩
    rcases mem_primes2297Chunks_of_prime hp1 (by omega) h1h with ⟨c1, hc1, hp1c⟩
    rcases mem_primes3473Chunks_of_prime hp2 (by omega) h2h with ⟨c2, hc2, hp2c⟩
    have hin1 : inChunks primes2297Chunks p1 = true := by
      simp only [inChunks, List.any_eq_true, beq_iff_eq]; exact ⟨c1, hc1, p1, hp1c, rfl⟩
    have hin2 : inChunks primes3473Chunks p2 = true := by
      simp only [inChunks, List.any_eq_true, beq_iff_eq]; exact ⟨c2, hc2, p2, hp2c, rfl⟩
    rcases hnarrow with ⟨hr0, hr1⟩ | ⟨hr01, hD_3p0, hr2⟩
    · -- Category A
      have hcomp := catA16_complete
      simp only [List.all_eq_true] at hcomp
      have h1 := hcomp c0 hc0 p0 hp0c (Δ - p0) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have hD_eq0 : p0 + (Δ - p0) = Δ := by omega
      rw [hD_eq0, show (Δ % 12 != 6 || Δ % 9 == 0) = false by simp [hmod12, beq_false_of_ne hmod9],
          hmod_neg p0 (Or.inl rfl)] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 (Δ - p1) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have hp1_eq : Δ - (Δ - p1) = p1 := by omega
      rw [if_neg (by omega : ¬ (Δ - p0 ≤ Δ - p1)), hp1_eq, hin1,
          hmod_neg p1 (Or.inr (Or.inl rfl))] at h2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h2
      rcases h2 with ⟨x, hx_mem, ⟨hx1, hx2⟩, hx3⟩
      have hok := catA16_all_ok
      simp only [List.all_eq_true] at hok
      have h4 := hok x hx_mem c2 hc2
      unfold checkCatAPairChunk at h4
      simp only [List.all_eq_true] at h4
      have h5 := h4 p2 hp2c
      rw [hx1, hx2, hx3] at h5
      exact checkTriple_sound hp0 hp1 hp2 hp3 hp4 h0l (by omega) (by omega) (by omega) (by omega)
        hlt (by dsimp only [Δ]; rw [hsig]) hab hdef3 hdef4 hp2_cov hp3_cov
        (fun q hq => hm5 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        (fun q hq => hm7 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        (fun q hq => hm11 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        h5
    · -- Category B
      have hcomp := catB36_complete
      simp only [List.all_eq_true] at hcomp
      have h1 := hcomp c0 hc0
      unfold catBCompleteChunk at h1
      simp only [List.all_eq_true] at h1
      have h2 := h1 p0 hp0c c1 hc1 p1 hp1c
      rw [if_neg (by omega : ¬ p1 ≤ p0)] at h2
      simp only [List.all_eq_true] at h2
      have h3 := h2 (Δ - (p0 + p1)) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have hD_eq01 : p0 + p1 + (Δ - (p0 + p1)) = Δ := by omega
      rw [hD_eq01, show (Δ % 12 != 6 || Δ % 9 == 0 || decide (3 * p0 - 3 < Δ)) = false by
            simp [hmod12, beq_false_of_ne hmod9, Nat.not_lt.mpr hD_3p0]] at h3
      have hmod01 : (((p0 + 1) % 5 == 0 && Δ % 5 != 0) ||
          ((p0 + 1) % 7 == 0 && Δ % 7 != 0) ||
          ((p0 + 1) % 11 == 0 && Δ % 11 != 0) ||
          ((p1 + 1) % 5 == 0 && Δ % 5 != 0) ||
          ((p1 + 1) % 7 == 0 && Δ % 7 != 0) ||
          ((p1 + 1) % 11 == 0 && Δ % 11 != 0)) = false := by
        have m0 := hmod_neg p0 (Or.inl rfl)
        have m1 := hmod_neg p1 (Or.inr (Or.inl rfl))
        simp only [Bool.or_eq_false_iff] at m0 m1 ⊢
        exact ⟨⟨⟨⟨⟨m0.1.1, m0.1.2⟩, m0.2⟩, m1.1.1⟩, m1.1.2⟩, m1.2⟩
      rw [hmod01] at h3
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3
      have h4 := h3 (Δ - p2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have hp2_eq : Δ - (Δ - p2) = p2 := by omega
      rw [hp2_eq, if_neg (by simp [Bool.or_eq_true, decide_eq_true_eq]; omega), hin2,
          hmod_neg p2 (Or.inr (Or.inr (Or.inl rfl)))] at h4
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, inCatBChunks, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h4
      rcases h4 with ⟨cb, hcb, x, hx_mem, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩
      have hok := catBChunks_all_ok
      simp only [List.all_eq_true] at hok
      have h5 := hok cb hcb x hx_mem
      rw [hx1, hx2, hx3, hx4] at h5
      exact checkTriple_sound hp0 hp1 hp2 hp3 hp4 h0l (by omega) (by omega) (by omega) (by omega)
        hlt (by dsimp only [Δ]; rw [hsig]) hab hdef3 hdef4 hp2_cov hp3_cov
        (fun q hq => hm5 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        (fun q hq => hm7 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        (fun q hq => hm11 q (by rcases hq with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        h5

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hlt hweird hproper
  rcases xs with _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a5, b5⟩, _ | ⟨⟨a7, b7⟩, _ | ⟨⟨a11, b11⟩, _ | _⟩⟩⟩⟩
  · cases hxs
  · cases hxs with | cons _ h => cases h
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  · simp only [List.forall₂_cons] at hxs
    rcases hxs with ⟨⟨_, h3p, _, h3e⟩, ⟨_, h5p, _, h5e⟩, ⟨_, h7p, _, h7e⟩, ⟨_, h11p, _, h11e⟩, _⟩
    obtain rfl : a3 = 3 := h3p.symm
    obtain rfl : b3 = 1 := (h3e trivial).symm
    obtain rfl : a5 = 5 := h5p.symm
    obtain rfl : b5 = 1 := (h5e trivial).symm
    obtain rfl : a7 = 7 := h7p.symm
    obtain rfl : b7 = 1 := (h7e trivial).symm
    obtain rfl : a11 = 11 := h11p.symm
    obtain rfl : b11 = 1 := (h11e trivial).symm
    rcases ys with _ | ⟨⟨p0, e0⟩, _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.foldr_cons, List.foldr_nil] at hys
      rcases hys with ⟨h0_441, _, hp0, _, he0, h01, _, hp1, _, he1, h12, _, hp2, _, he2,
        h23, _, hp3, _, he3, h34, _, hp4, _, he4, _⟩
      have hn_eq : n = 1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil]
        ring
      have h0l : 443 ≤ p0 := odd_ge_443_of_ge_441 hp0 h0_441
      have hp0_odd : p0 % 2 = 1 := prime_odd_of_ge_3 hp0 (by omega)
      have hsig : ∑ d ∈ n.divisors, d =
          2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
        rw [hn_eq]
        exact sigma_6_factors (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
          hp0 hp1 hp2 hp3 hp4 h0l (by omega) (by omega) (by omega) (by omega)
      have hab : 2 * (1155 * p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
          2304 * sigmaPE p0 e0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 := by
        have h1 := hweird.1
        rw [Nat.Abundant] at h1
        have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
        rw [hsig] at h2
        rw [hn_eq] at h1 h2
        omega
      have hpp : n.Pseudoperfect := by
        rw [hn_eq] at hlt hproper ⊢
        by_cases hA : p0 ≤ 1143
        · exact caseA_close hp0 hp1 hp2 hp3 hp4 h0l hA h01 h12 h23 h34 he0 he1 he2 he3 he4 hlt hab hproper
        · have hp0_1151 : 1151 ≤ p0 := prime_ge_1151_of_ge_1145 hp0 (by omega)
          have hp0_lt : p0 < 1921 := p0_lt_1921 h01 h12 h23 h34 hab
          rcases caseB_all_exps_one hp0_1151 (by omega) (by omega) (by omega) (by omega)
              he0 he1 he2 he3 he4 hlt with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hp1_le : p1 ≤ 2297 := caseB_p1_le_2297 hp1 hp0_1151 h12 h23 h34 hab
          have hp2_lt : p2 < 3473 := caseB_p2_lt_3473 hp0_1151 (by omega) h23 h34 hab
          simp only [pow_one, sigmaPE_one] at hlt hab hproper ⊢
          by_cases hbig : 4 * p0 + 3 ≤ (∑ d ∈ (1155 * p0 * p1 * p2 * p3 * p4).divisors, d) -
              2 * (1155 * p0 * p1 * p2 * p3 * p4)
          · exact caseB_large_delta hp0 hp1 hp2 hp3 hp4 hp0_1151 hp0_lt h01 hp1_le h12 hp2_lt h23 h34
              hlt hab hproper hbig
          · exact caseB_small_delta hp0 hp1 hp2 hp3 hp4 hp0_1151 hp0_lt h01 hp1_le h12 hp2_lt h23 h34
              hlt hab hproper (by omega)
      exact hweird.2 hpp
    · simp at hlen
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h

end Erdos470Box441K5H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2.H2 := Erdos470Box441K5H2.h2_proof
