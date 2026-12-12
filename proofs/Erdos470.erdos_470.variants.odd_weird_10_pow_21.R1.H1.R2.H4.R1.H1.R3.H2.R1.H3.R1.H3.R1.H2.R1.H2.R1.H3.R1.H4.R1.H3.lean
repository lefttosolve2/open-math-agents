import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-105 `H3` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3`:
`closes [(3, 2, true), (7, 1, true), (11, 1, false), (17, 2, true), (37, 1, false)] 105 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main e027560bfc1e`, blob `889e6539aa6ecd9d2fca5de3e2eb5b265b4c5fa8`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`,
  `cover_mul_fixed_pow_sym`), pure-ℕ 5-variable AM-GM excess lower bounds, and
  unique-`p5` `decide +kernel` certificates from earlier accepted Erdős #470 proofs.
-/

namespace Erdos470Cutoff105H3

private def LIMIT : ℕ := 10 ^ 21
private def B11 : ℕ := 7410249
private def sB11 : ℕ := 14559168

/- ### Part 1: Divisor-sum arithmetic, unconditional bounds, and pure-ℕ 5-variable AM-GM -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have h1 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [h1, add_mul]
    have h2 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have : p - 1 + 1 = p := by omega
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * (p - 1 + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [this]
        _ = p ^ (k + 1 + 1) := by rw [← pow_succ]
    omega

private lemma sigmaPE_ratio_le {p lo : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ p) (e : ℕ) :
    sigmaPE p e * (lo - 1) < p ^ e * lo := by
  have hp : 2 ≤ p := le_trans hlo hle
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt hp e
  have h2 : sigmaPE p e * (p - 1) * (lo - 1) < p ^ e * p * (lo - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (lo - 1) ≤ (p - 1) * lo := by
    have hpl : p * (lo - 1) + p = p * lo := by
      calc p * (lo - 1) + p = p * (lo - 1 + 1) := by ring
        _ = p * lo := by rw [show lo - 1 + 1 = lo by omega]
    have hlp : (p - 1) * lo + lo = p * lo := by
      calc (p - 1) * lo + lo = (p - 1 + 1) * lo := by ring
        _ = p * lo := by rw [show p - 1 + 1 = p by omega]
    omega
  have h4 : p ^ e * p * (lo - 1) ≤ p ^ e * lo * (p - 1) := by
    have := Nat.mul_le_mul_left (p ^ e) h3
    calc p ^ e * p * (lo - 1) = p ^ e * (p * (lo - 1)) := by ring
      _ ≤ p ^ e * ((p - 1) * lo) := this
      _ = p ^ e * lo * (p - 1) := by ring
  have h5 : sigmaPE p e * (lo - 1) * (p - 1) < p ^ e * lo * (p - 1) := by
    calc sigmaPE p e * (lo - 1) * (p - 1) = sigmaPE p e * (p - 1) * (lo - 1) := by ring
      _ < p ^ e * p * (lo - 1) := h2
      _ ≤ p ^ e * lo * (p - 1) := h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sigmaPE_eq_sum_divisors {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change (∑ x ∈ Finset.range (k + 1), p ^ x) + p ^ (k + 1) = sigmaPE p k + p ^ (k + 1)
    rw [ih]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma coprime_list_prod_right {p : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, Nat.Coprime p x) → Nat.Coprime p l.prod
  | [], _ => Nat.coprime_one_right p
  | x :: xs, h =>
    Nat.Coprime.mul_right (h x (List.mem_cons_self ..))
      (coprime_list_prod_right xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma sum_divisors_eq_prod_sigmaPE :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) →
      l.Pairwise (fun x y => x.1 < y.1) →
      ∑ d ∈ (Nat.divisors (l.map fun x => x.1 ^ x.2).prod), d =
        (l.map fun x => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    have hp : p.Prime := hpr (p, e) (List.mem_cons_self ..)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt : ∀ x ∈ tl, p < x.1 := hpw_cons.1
    have hcop : Nat.Coprime (p ^ e) (tl.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, f⟩, hqf, rfl⟩
      apply Nat.Coprime.pow_right
      have hq : q.Prime := htl_pr (q, f) hqf
      have hne : p ≠ q := ne_of_lt (hlt (q, f) hqf)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))
    simp only [List.map_cons, List.prod_cons]
    rw [sum_divisors_mul_coprime hcop, sigmaPE_eq_sum_divisors hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_pr hpw_cons.2]


private lemma pow_le_sigmaPE (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    change p ^ (e + 1) ≤ sigmaPE p e + p ^ (e + 1)
    omega

private lemma pow_pred_mul_succ_le_sigmaPE {p a : ℕ} (ha : 1 ≤ a) :
    p ^ (a - 1) * (p + 1) ≤ sigmaPE p a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hk := pow_le_sigmaPE p k
  have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
  have h1 : p ^ (k + 1 - 1) * (p + 1) = p ^ k + p ^ (k + 1) := by
    simp only [Nat.add_sub_cancel]; rw [hpow]; ring
  rw [h1]
  change p ^ k + p ^ (k + 1) ≤ sigmaPE p k + p ^ (k + 1)
  omega

private lemma sigmaPE_ratio_mono_one {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ sigmaPE p e * p := by
  have h := pow_pred_mul_succ_le_sigmaPE (p := p) he
  have hpow : p ^ (e - 1) * p = p ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  have hm := Nat.mul_le_mul_right p h
  calc (p + 1) * p ^ e = (p + 1) * (p ^ (e - 1) * p) := by rw [hpow]
    _ = p ^ (e - 1) * (p + 1) * p := by ring
    _ ≤ sigmaPE p e * p := hm

private lemma amgm2 (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  zify; nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm4 (a b c d : ℕ) : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 := amgm2 a b
  have h2 := amgm2 c d
  have h3 := amgm2 (a + b) (c + d)
  have h12 : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
  have h3sq : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left (by simpa [add_assoc] using h3) 2
  have h16 : 16 * ((4 * a * b) * (4 * c * d)) ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) :=
    Nat.mul_le_mul_left 16 h12
  calc 256 * a * b * c * d = 16 * ((4 * a * b) * (4 * c * d)) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := h16
    _ = (4 * (a + b) * (c + d)) ^ 2 := by ring
    _ ≤ ((a + b + c + d) ^ 2) ^ 2 := h3sq
    _ = (a + b + c + d) ^ 4 := by rw [← pow_mul]

private lemma amgm8 (a b c d e f g h : ℕ) :
    16777216 * a * b * c * d * e * f * g * h ≤ (a + b + c + d + e + f + g + h) ^ 8 := by
  have h1 := amgm4 a b c d
  have h2 := amgm4 e f g h
  have h3 := amgm2 (a + b + c + d) (e + f + g + h)
  have h12 : (256 * a * b * c * d) * (256 * e * f * g * h) ≤ (a + b + c + d) ^ 4 * (e + f + g + h) ^ 4 :=
    Nat.mul_le_mul h1 h2
  have h3p : (4 * (a + b + c + d) * (e + f + g + h)) ^ 4 ≤ ((a + b + c + d + e + f + g + h) ^ 2) ^ 4 :=
    Nat.pow_le_pow_left (by simpa [add_assoc] using h3) 4
  have h256 : 256 * ((256 * a * b * c * d) * (256 * e * f * g * h)) ≤
      256 * ((a + b + c + d) ^ 4 * (e + f + g + h) ^ 4) := Nat.mul_le_mul_left 256 h12
  calc 16777216 * a * b * c * d * e * f * g * h
      = 256 * ((256 * a * b * c * d) * (256 * e * f * g * h)) := by ring
    _ ≤ 256 * ((a + b + c + d) ^ 4 * (e + f + g + h) ^ 4) := h256
    _ = (4 * (a + b + c + d) * (e + f + g + h)) ^ 4 := by ring
    _ ≤ ((a + b + c + d + e + f + g + h) ^ 2) ^ 4 := h3p
    _ = (a + b + c + d + e + f + g + h) ^ 8 := by rw [← pow_mul]

private lemma amgm5 (x1 x2 x3 x4 x5 : ℕ) :
    3125 * x1 * x2 * x3 * x4 * x5 ≤ (x1 + x2 + x3 + x4 + x5) ^ 5 := by
  set S := x1 + x2 + x3 + x4 + x5
  by_cases hS : S = 0
  · have h1 : x1 = 0 := by omega
    subst h1; simp
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    have h8 := amgm8 (5 * x1) (5 * x2) (5 * x3) (5 * x4) (5 * x5) S S S
    have hsum : 5 * x1 + 5 * x2 + 5 * x3 + 5 * x4 + 5 * x5 + S + S + S = 8 * S := by dsimp only [S]; ring
    rw [hsum] at h8
    have hL : (16777216 * S ^ 3) * (3125 * x1 * x2 * x3 * x4 * x5) =
        16777216 * (5 * x1) * (5 * x2) * (5 * x3) * (5 * x4) * (5 * x5) * S * S * S := by ring
    have hR : (16777216 * S ^ 3) * (S ^ 5) = (8 * S) ^ 8 := by ring
    rw [← hL, ← hR] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by positivity)

private lemma lt_of_pow5_lt {a b : ℕ} (h : a ^ 5 < b ^ 5) : a < b := by
  by_contra hge
  exact not_lt_of_ge (Nat.pow_le_pow_left (by omega) 5) h

private lemma amgm5_ge44 {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (hB_pos : 0 < B)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : 107 ≤ p1) (hp2 : 109 ≤ p2) (hp3 : 113 ≤ p3) (hp4 : 127 ≤ p4) (hp5 : 131 ≤ p5)
    (hratio : sB11 * B ≤ sB * B11)
    (hbig : 107 * B11 * (p1 * p2 * p3 * p4 * p5) ≤
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ) :
    44 ≤ Δ := by
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set P5 := p1 * p2 * p3 * p4 * p5
  set E := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)
  set S5 := p2 * p3 * p4 * p5 + p1 * p3 * p4 * p5 + p1 * p2 * p4 * p5 + p1 * p2 * p3 * p5 + p1 * p2 * p3 * p4
  have hP5_pos : 0 < P5 := by positivity
  have hE_pos : 0 < E := by positivity
  have hP5_le : P5 ≤ 1261198428355 := by
    have hlt : 107 * B11 * P5 < LIMIT := lt_of_le_of_lt hbig hn_lt
    by_contra hgt
    have h1 : 107 * B11 * 1261198428356 ≤ 107 * B11 * P5 := Nat.mul_le_mul_left _ (by omega)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 107 * B11 * 1261198428356) h1) hlt
  have ham : 3125 * P5 ^ 4 ≤ S5 ^ 5 := by
    have h5 := amgm5 (p2 * p3 * p4 * p5) (p1 * p3 * p4 * p5) (p1 * p2 * p4 * p5) (p1 * p2 * p3 * p5) (p1 * p2 * p3 * p4)
    have hprod : 3125 * P5 ^ 4 =
        3125 * (p2 * p3 * p4 * p5) * (p1 * p3 * p4 * p5) * (p1 * p2 * p4 * p5) * (p1 * p2 * p3 * p5) * (p1 * p2 * p3 * p4) := by
      dsimp only [P5]; ring
    rw [hprod]; exact h5
  have hconst : (2001 * B11 - 1000 * sB11) ^ 5 * 1261198428355 < 3125 * (1000 * sB11) ^ 5 := by decide
  have hpow5 : ((2001 * B11 - 1000 * sB11) * P5) ^ 5 < (1000 * sB11 * S5) ^ 5 := by
    have h1 : (2001 * B11 - 1000 * sB11) ^ 5 * P5 ≤ (2001 * B11 - 1000 * sB11) ^ 5 * 1261198428355 :=
      Nat.mul_le_mul_left _ hP5_le
    have h2 : (2001 * B11 - 1000 * sB11) ^ 5 * P5 < 3125 * (1000 * sB11) ^ 5 := lt_of_le_of_lt h1 hconst
    have h3 : ((2001 * B11 - 1000 * sB11) ^ 5 * P5) * P5 ^ 4 < (3125 * (1000 * sB11) ^ 5) * P5 ^ 4 :=
      Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    have h4 : (1000 * sB11) ^ 5 * (3125 * P5 ^ 4) ≤ (1000 * sB11) ^ 5 * S5 ^ 5 :=
      Nat.mul_le_mul_left _ ham
    calc ((2001 * B11 - 1000 * sB11) * P5) ^ 5
        = ((2001 * B11 - 1000 * sB11) ^ 5 * P5) * P5 ^ 4 := by ring
      _ < (3125 * (1000 * sB11) ^ 5) * P5 ^ 4 := h3
      _ = (1000 * sB11) ^ 5 * (3125 * P5 ^ 4) := by ring
      _ ≤ (1000 * sB11) ^ 5 * S5 ^ 5 := h4
      _ = (1000 * sB11 * S5) ^ 5 := by ring
  have hlin : (2001 * B11 - 1000 * sB11) * P5 < 1000 * sB11 * S5 := lt_of_pow5_lt hpow5
  have hsub : 1000 * sB11 ≤ 2001 * B11 := by decide
  have h2001_P5 : 2001 * B11 * P5 < 1000 * sB11 * (P5 + S5) := by
    have hadd : (2001 * B11 - 1000 * sB11) * P5 + 1000 * sB11 * P5 = 2001 * B11 * P5 := by
      rw [← add_mul, Nat.sub_add_cancel hsub]
    have hrhs : 1000 * sB11 * (P5 + S5) = 1000 * sB11 * P5 + 1000 * sB11 * S5 := by ring
    omega
  have hn_fac : n = B * P5 * E := by
    have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by rw [← pow_succ', show a1 - 1 + 1 = a1 by omega]
    have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by rw [← pow_succ', show a2 - 1 + 1 = a2 by omega]
    have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by rw [← pow_succ', show a3 - 1 + 1 = a3 by omega]
    have h4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by rw [← pow_succ', show a4 - 1 + 1 = a4 by omega]
    have h5 : p5 ^ a5 = p5 * p5 ^ (a5 - 1) := by rw [← pow_succ', show a5 - 1 + 1 = a5 by omega]
    dsimp only [n, P5, E]; rw [h1, h2, h3, h4, h5]; ring
  have hsig_ge : sB * E * (P5 + S5) ≤ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    have h1 := pow_pred_mul_succ_le_sigmaPE (p := p1) ha1
    have h2 := pow_pred_mul_succ_le_sigmaPE (p := p2) ha2
    have h3 := pow_pred_mul_succ_le_sigmaPE (p := p3) ha3
    have h4 := pow_pred_mul_succ_le_sigmaPE (p := p4) ha4
    have h5 := pow_pred_mul_succ_le_sigmaPE (p := p5) ha5
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hexp : P5 + S5 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      have hfull : (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          (P5 + S5) + ((p1 * p2 * p3 + p1 * p2 * p4 + p1 * p2 * p5 + p1 * p3 * p4 + p1 * p3 * p5 +
            p1 * p4 * p5 + p2 * p3 * p4 + p2 * p3 * p5 + p2 * p4 * p5 + p3 * p4 * p5) +
            (p1 * p2 + p1 * p3 + p1 * p4 + p1 * p5 + p2 * p3 + p2 * p4 + p2 * p5 + p3 * p4 + p3 * p5 + p4 * p5) +
            (p1 + p2 + p3 + p4 + p5) + 1) := by dsimp only [P5, S5]; ring
      rw [hfull]; exact Nat.le_add_right _ _
    calc sB * E * (P5 + S5)
        ≤ sB * E * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := Nat.mul_le_mul_left _ hexp
      _ = sB * (p1 ^ (a1 - 1) * (p1 + 1) * (p2 ^ (a2 - 1) * (p2 + 1)) * (p3 ^ (a3 - 1) * (p3 + 1)) *
            (p4 ^ (a4 - 1) * (p4 + 1)) * (p5 ^ (a5 - 1) * (p5 + 1))) := by dsimp only [E]; ring
      _ ≤ sB * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :=
          Nat.mul_le_mul_left sB hprod
      _ = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by ring
  have h2001_n : B11 * (2001 * n) < B11 * (1000 * ∑ d ∈ n.divisors, d) := by
    have hm1 : (2001 * B11 * P5) * (B * E) < (1000 * sB11 * (P5 + S5)) * (B * E) :=
      Nat.mul_lt_mul_of_pos_right h2001_P5 (by positivity)
    have hm2 : 1000 * (sB11 * B) * (E * (P5 + S5)) ≤ 1000 * (sB * B11) * (E * (P5 + S5)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hratio)
    have hm3 : (1000 * B11) * (sB * E * (P5 + S5)) ≤ (1000 * B11) * (∑ d ∈ n.divisors, d) :=
      Nat.mul_le_mul_left _ hsig_ge
    calc B11 * (2001 * n)
        = (2001 * B11 * P5) * (B * E) := by rw [hn_fac]; ring
      _ < (1000 * sB11 * (P5 + S5)) * (B * E) := hm1
      _ = 1000 * (sB11 * B) * (E * (P5 + S5)) := by ring
      _ ≤ 1000 * (sB * B11) * (E * (P5 + S5)) := hm2
      _ = (1000 * B11) * (sB * E * (P5 + S5)) := by ring
      _ ≤ (1000 * B11) * (∑ d ∈ n.divisors, d) := hm3
      _ = B11 * (1000 * ∑ d ∈ n.divisors, d) := by ring
  have h2001' : 2001 * n < 1000 * ∑ d ∈ n.divisors, d := Nat.lt_of_mul_lt_mul_left h2001_n
  have hn_ge : 44000 ≤ n := by
    have hP5_ge : 107 * 109 * 113 * 127 * 131 ≤ P5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
    have : 44000 ≤ 107 * B11 * P5 := le_trans (by decide : 44000 ≤ 107 * B11 * (107 * 109 * 113 * 127 * 131))
      (Nat.mul_le_mul_left _ hP5_ge)
    exact le_trans this hbig
  omega

private lemma prime_ge_107 {p : ℕ} (h105 : 105 ≤ p) (hp : p.Prime) (hodd : Odd p) : 107 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 52 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_113 {p : ℕ} (h111 : 111 ≤ p) (hp : p.Prime) (hodd : Odd p) : 113 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 55 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_127 {p : ℕ} (h115 : 115 ≤ p) (hp : p.Prime) (hodd : Odd p) : 127 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 ∨ m = 61 ∨ m = 62 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_131 {p : ℕ} (h129 : 129 ≤ p) (hp : p.Prime) (hodd : Odd p) : 131 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 64 := by omega
  subst hm; norm_num at hp

private lemma sigma_B_lt (e11 e37 : ℕ) :
    819315 * (31928 * sigmaPE 11 e11 * sigmaPE 37 e37) <
      1624337 * (18207 * 11 ^ e11 * 37 ^ e37) := by
  have h11 : sigmaPE 11 e11 * 10 < 11 ^ e11 * 11 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 11) (by omega) e11
  have h37 : sigmaPE 37 e37 * 36 < 37 ^ e37 * 37 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 37) (by omega) e37
  have hprod := Nat.mul_lt_mul'' h11 h37
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 31928 * 18207)
  have hL : 8 * (819315 * (31928 * sigmaPE 11 e11 * sigmaPE 37 e37)) =
      31928 * 18207 * (sigmaPE 11 e11 * 10 * (sigmaPE 37 e37 * 36)) := by ring
  have hR : 8 * (1624337 * (18207 * 11 ^ e11 * 37 ^ e37)) =
      31928 * 18207 * (11 ^ e11 * 11 * (37 ^ e37 * 37)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 107 ≤ p1) (hp2 : 109 ≤ p2) (hp3 : 113 ≤ p3) (hp4 : 127 ≤ p4) (hp5 : 131 ≤ p5) :
    10 * (31928 * sigmaPE 11 e11 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (18207 * 11 ^ e11 * 37 ^ e37 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e11 e37
  have h1 := sigmaPE_ratio_le (p := p1) (lo := 107) (by omega) hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := 109) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := 113) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := 127) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := 131) (by omega) hp5 a5
  have h1' : sigmaPE p1 a1 * 106 < p1 ^ a1 * 107 := by simpa using h1
  have h2' : sigmaPE p2 a2 * 108 < p2 ^ a2 * 109 := by simpa using h2
  have h3' : sigmaPE p3 a3 * 112 < p3 ^ a3 * 113 := by simpa using h3
  have h4' : sigmaPE p4 a4 * 126 < p4 ^ a4 * 127 := by simpa using h4
  have h5' : sigmaPE p5 a5 * 130 < p5 ^ a5 * 131 := by simpa using h5
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1') h2') h3') h4') h5'
  have hconst : 10 * (1624337 * 107 * 109 * 113 * 127 * 131) ≤
      21 * (819315 * 106 * 108 * 112 * 126 * 130) := by decide
  set B := 18207 * 11 ^ e11 * 37 ^ e37
  set sB := 31928 * sigmaPE 11 e11 * sigmaPE 37 e37
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (819315 * 106 * 108 * 112 * 126 * 130) * (10 * S) <
      (1624337 * 107 * 109 * 113 * 127 * 131) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (819315 * 106 * 108 * 112 * 126 * 130) * (10 * S)
        = 10 * (819315 * sB * (sigmaPE p1 a1 * 106) * (sigmaPE p2 a2 * 108) *
            (sigmaPE p3 a3 * 112) * (sigmaPE p4 a4 * 126) * (sigmaPE p5 a5 * 130)) := by ring
      _ < 10 * (1624337 * B * (p1 ^ a1 * 107) * (p2 ^ a2 * 109) *
            (p3 ^ a3 * 113) * (p4 ^ a4 * 127) * (p5 ^ a5 * 131)) := hmul
      _ = (1624337 * 107 * 109 * 113 * 127 * 131) * (10 * N) := by ring
  have hB' : (1624337 * 107 * 109 * 113 * 127 * 131) * (10 * N) ≤
      (819315 * 106 * 108 * 112 * 126 * 130) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (1624337 * 107 * 109 * 113 * 127 * 131) * (10 * N)
        = (10 * (1624337 * 107 * 109 * 113 * 127 * 131)) * N := by ring
      _ ≤ (21 * (819315 * 106 * 108 * 112 * 126 * 130)) * N := this
      _ = (819315 * 106 * 108 * 112 * 126 * 130) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

/- ### Part 2: Certified interval seeds (`200,277`, `T11`) and symmetric lifting -/

private lemma pseudoperfect_of_complement {n Δ : ℕ} (hn : 0 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = Δ) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h2 : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: pushIv iv rest
    else pushIv (min iv.1 a, max iv.2 b) rest

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | iv :: rest, acc => mergeIvs rest (pushIv iv acc)

private def stepIvs (ivs : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  induction acc generalizing iv with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv t ht1 ht2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab : ∀ t, a ≤ t → t ≤ b → ∃ T ⊆ S, ∑ d ∈ T, d = t := hacc (a, b) (List.mem_cons_self ..)
    have hrest : ValidIvs S rest := fun j hj => hacc j (List.mem_cons_of_mem _ hj)
    unfold pushIv
    split_ifs with h1 h2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv t ht1 ht2
      · exact hacc j hj' t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hab t ht1 ht2
      · exact ih hiv hrest j hj' t ht1 ht2
    · apply ih _ hrest
      intro t ht1 ht2
      by_cases hle : t ≤ iv.2
      · by_cases hge : iv.1 ≤ t
        · exact hiv t hge hle
        · exact hab t (by omega) (by omega)
      · exact hab t (by omega) (by omega)

private lemma validIvs_mergeIvs {S : Finset ℕ} :
    ∀ {xs acc : List (ℕ × ℕ)}, ValidIvs S xs → ValidIvs S acc → ValidIvs S (mergeIvs xs acc)
  | [], _, _, hacc => hacc
  | iv :: rest, _acc, hxs, hacc =>
    validIvs_mergeIvs (xs := rest)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hxs iv (List.mem_cons_self ..)) hacc)

private lemma validIvs_stepIvs {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {d : ℕ}
    (hd : d ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert d S) (stepIvs ivs d) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    rcases List.mem_map.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at ht1 ht2
    have ht_sub : a ≤ t - d ∧ t - d ≤ b := by omega
    obtain ⟨T, hT, hsum⟩ := h (a, b) hab (t - d) ht_sub.1 ht_sub.2
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    have hdT : d ∉ T := fun hm => hd (hT hm)
    rw [Finset.sum_insert hdT, hsum]; omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hsum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkSeed (B sumB lo hi : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_sound {B sumB lo hi : ℕ} {L : List ℕ} (h : checkSeed B sumB lo hi L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd_b, hdvd_b⟩, hsum_eq⟩, ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩⟩
  have hnd : L.Nodup := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have hpair := hdvd_b d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hpair.1, hpair.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum_eq
  · intro t ht1 ht2
    exact hvalid iv hiv_mem t (le_trans hiv_lo ht1) (le_trans ht2 hiv_hi)


private def divs200277 : List ℕ :=
[66759, 28611, 22253, 18207, 11781, 9537, 6069, 3927, 3179, 2601, 2023, 1683,
  1309, 1071, 867, 693, 561, 357, 289, 231, 187, 153, 119, 99,
  77, 63, 51, 33, 21, 17, 11, 9, 7, 3, 1]

private def divsT11 : List ℕ :=
[153, 119, 111, 63, 51, 37, 21, 17, 9, 7, 3, 1]

private lemma seed_200277_ok : checkSeed 200277 182859 7 182852 divs200277 = true := by decide +kernel
private lemma seed_t11_ok : checkSeed 673659 592 44 548 divsT11 = true := by decide +kernel

private lemma symCov_mul_prime_disjoint {U A : Finset ℕ} {L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hndvd : ∀ u ∈ U, ¬ q ∣ u)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (h2L_A : 2 * L ≤ ∑ d ∈ A, d)
    (hU : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∈ U ∨ ∃ x ∈ A, d = x * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ U, d) + q * (∑ d ∈ A, d) ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) + q * (∑ d ∈ A, d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  set SU := ∑ d ∈ U, d
  set SA := ∑ d ∈ A, d
  let img := A.image (· * q)
  have hdisj : Disjoint U img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (y * q) hd (dvd_mul_left q y)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SA := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; dsimp only [SA]; ring
  refine ⟨U ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdU | hdI
    · exact Or.inl hdU
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      exact Or.inr ⟨y, hy, rfl⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SU - L
    · obtain ⟨T, hT, hs⟩ := hU t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SA - L) + (SU - L)
      · have hqL : q * L + L ≤ t := by omega
        set a := min (SA - L) ((t - L) / q)
        have ha_lo : L ≤ a := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have ha_hi : a ≤ SA - L := min_le_left _ _
        have hqa_le : q * a ≤ t - L := by
          have hdiv : a ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * a
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SU - L := by
          by_cases hcmp : (t - L) / q ≤ SA - L
          · have ha_eq : a = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have ha_eq : a = SA - L := min_eq_left (by omega)
            dsimp only [r]; rw [ha_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hU r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA a ha_lo ha_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hTdisj : Disjoint T1 T2' :=
          Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
            hinj x (hT2 hx) y (hT2 hy)
          rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hTdisj, hs1, hT2'_sum]; omega
      · set s := SU + q * SA - t
        have hs1 : L ≤ s := by omega
        have hqL_le : q * L ≤ SU := by omega
        have hs2 : s ≤ q * (SA - L) + (SU - L) := by
          have hqL2 : q * (SA - L) + q * L = q * SA := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
          omega
        by_cases hslow : s ≤ SU - L
        · obtain ⟨T, hT, hs⟩ := hU s hs1 hslow
          have hTsub : T ⊆ U ∪ img := Finset.Subset.trans hT Finset.subset_union_left
          refine ⟨(U ∪ img) \ T, Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ T, d + ∑ d ∈ T, d = ∑ d ∈ U ∪ img, d := Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, hs] at hsd
          omega
        · have hqLs : q * L + L ≤ s := by omega
          set a := min (SA - L) ((s - L) / q)
          have ha_lo : L ≤ a := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : L * q = q * L := Nat.mul_comm L q
            omega
          have ha_hi : a ≤ SA - L := min_le_left _ _
          have hqa_le : q * a ≤ s - L := by
            have hdiv : a ≤ (s - L) / q := min_le_right _ _
            exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (s - L) q)
          set r := s - q * a
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ SU - L := by
            by_cases hcmp : (s - L) / q ≤ SA - L
            · have ha_eq : a = (s - L) / q := min_eq_right hcmp
              have hmod : s - L = q * ((s - L) / q) + (s - L) % q := (Nat.div_add_mod (s - L) q).symm
              have hrem : (s - L) % q < q := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
              have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
              omega
            · have ha_eq : a = SA - L := min_eq_left (by omega)
              dsimp only [r]; rw [ha_eq]; omega
          obtain ⟨T1, hT1, hs1'⟩ := hU r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2'⟩ := hA a ha_lo ha_hi
          let T2' := T2.image (· * q)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hTdisj : Disjoint T1 T2' :=
            Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
          have hT2'_sum : ∑ d ∈ T2', d = q * a := by
            have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
              hinj x (hT2 hx) y (hT2 hy)
            rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2']; ring
          have hTsub : T1 ∪ T2' ⊆ U ∪ img := Finset.union_subset_union hT1 hT2'_sub
          refine ⟨(U ∪ img) \ (T1 ∪ T2'), Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ (T1 ∪ T2'), d + ∑ d ∈ T1 ∪ T2', d = ∑ d ∈ U ∪ img, d :=
            Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, Finset.sum_union hTdisj, hs1', hT2'_sum] at hsd
          omega

private lemma cover_mul_prime_pow_sym {M L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hcop : Nat.Coprime q M)
    {A0 : Finset ℕ} (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ A0, d) + 1)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ A0, ¬ q ∣ u := by
      intro u hu hqu
      have hqM : q ∣ M := dvd_trans hqu (hA0_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqM
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hstep h2L_Aj hcov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hd0 | ⟨x, hx, rfl⟩
      · have h0 := hA0_dvd d hd0
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0.1 _) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega

private lemma cover_mul_fixed_pow_sym {M C L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hC_dvd : C ∣ M)
    (hcop : Nat.Coprime q C)
    {U A0 : Finset ℕ}
    (hU_dvd : ∀ u ∈ U, u ∣ C ∧ u < M)
    (hU_step : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (hU_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ U, ¬ q ∣ u := by
      intro u hu hqu
      have hqC : q ∣ C := dvd_trans hqu (hU_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqC
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hU_step h2L_Aj hU_cov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hdU | ⟨x, hx, rfl⟩
      · have h0 := hU_dvd d hdU
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h0.1 hC_dvd) (q ^ j)) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega


private lemma close_7_43 {e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he11 : 1 ≤ e11)
    (hp1_107 : 107 ≤ p1) (hp2_109 : 109 ≤ p2) (hp3_113 : 113 ≤ p3) (hp4_127 : 127 ≤ p4) (hp5_131 : 131 ≤ p5)
    (hDelta : ∑ d ∈ (18207 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (18207 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hlo : 7 ≤ Δ) (hhi : Δ ≤ 43) :
    (18207 * 11 ^ e11 * 37 ^ e37 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set n := 18207 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  have h200277_dvd : 200277 ∣ n := by
    have h11 : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
    refine ⟨11 ^ (e11 - 1) * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [h11]; ring
  obtain ⟨h0_dvd, _, h0_cov⟩ := seed_sound seed_200277_ok
  obtain ⟨T, hT_sub, hT_sum⟩ := h0_cov Δ hlo (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := h0_dvd d (hT_sub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_trans hpair.1 h200277_dvd, ?_⟩
    have hle : 200277 ≤ n := Nat.le_of_dvd hn_pos h200277_dvd
    omega
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

private lemma close_ge44 {e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he11 : 1 ≤ e11) (he37 : 1 ≤ e37)
    (hp1_107 : 107 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_109 : 109 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_113 : 113 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_127 : 127 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_131 : 131 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 18207 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (18207 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      31928 * sigmaPE 11 e11 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (18207 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (18207 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ_ge : 44 ≤ Δ) :
    (18207 * 11 ^ e11 * 37 ^ e37 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set B := 18207 * 11 ^ e11 * 37 ^ e37
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e11 := e11) (e37 := e37)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_107 hp2_109 hp3_113 hp4_127 hp5_131
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Pure-size upper bounds on p1..p5 from n < 10^21
  have h11g : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 11) he11
  have h37g : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 37) he37
  have hB_ge : 7410249 ≤ B :=
    le_trans (by decide : 7410249 ≤ 18207 * 11 * 37)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 18207 h11g) h37g)
  have hp1g : 107 ≤ p1 ^ a1 := le_trans hp1_107 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 109 ≤ p2 ^ a2 := le_trans hp2_109 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 113 ≤ p3 ^ a3 := le_trans hp3_113 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 127 ≤ p4 ^ a4 := le_trans hp4_127 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 131 ≤ p5 ^ a5 := le_trans hp5_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hp1_le : p1 ≤ 669 := by
    by_contra hgt
    have h1 : 670 ≤ p1 ^ a1 := le_trans (by omega) hp1a
    have h2 : 670 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 670 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 670 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 670 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge h1) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 7410249 * 670 * 670 * 670 * 670 * 670) hmul) hn_lt
  have hp2_le : p2 ≤ 1059 := by
    by_contra hgt
    have h2 : 1060 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 1060 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 1060 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 1060 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 7410249 * 107 * 1060 * 1060 * 1060 * 1060) hmul) hn_lt
  have hp3_le : p3 ≤ 2261 := by
    by_contra hgt
    have h3 : 2262 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 2262 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 2262 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 7410249 * 107 * 109 * 2262 * 2262 * 2262) hmul) hn_lt
  have hp4_le : p4 ≤ 10119 := by
    by_contra hgt
    have h4 : 10120 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 10120 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 7410249 * 107 * 109 * 113 * 10120 * 10120) hmul) hn_lt
  have hp5_le : p5 ≤ 806259 := by
    by_contra hgt
    have h5 : 806260 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 7410249 * 107 * 109 * 113 * 127 * 806260) hmul) hn_lt
  -- Step 3: Build [44, SA - 44] seed for B = 18207 * 11^e11 * 37^e37 with B ≤ 2 * SA
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_200277_ok
  have h0_cov44 : ∀ t, 44 ≤ t → t ≤ (∑ d ∈ divs200277.toFinset, d) - 44 →
      ∃ T ⊆ divs200277.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t (by omega) (by rw [h0_sum] at ht2; omega)
  -- Lift 37^e37 onto 200277 = 18207 * 11
  obtain ⟨A37, hA37_dvd, hA37_sum, hA37_cov⟩ :=
    cover_mul_prime_pow_sym (M := 200277) (L := 44) (q := 37) (by omega) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; omega) (by rw [h0_sum]; omega) h0_cov44 e37
  rw [h0_sum] at hA37_sum
  set M37 := 200277 * 37 ^ e37
  have hM37_le_2SA37 : M37 ≤ 2 * (∑ d ∈ A37, d) := by
    have h1 := Nat.mul_le_mul_left (37 ^ e37) (by decide : 200277 ≤ 2 * 182859)
    have h2 := Nat.mul_le_mul_left 2 hA37_sum
    calc M37 = 37 ^ e37 * 200277 := by dsimp only [M37]; ring
      _ ≤ 37 ^ e37 * (2 * 182859) := h1
      _ = 2 * (37 ^ e37 * 182859) := by ring
      _ ≤ 2 * (∑ d ∈ A37, d) := h2
  have hSA37_lo : 182859 ≤ ∑ d ∈ A37, d := by
    have h1 : 182859 ≤ 37 ^ e37 * 182859 := Nat.le_mul_of_pos_left 182859 (Nat.one_le_pow _ _ (by omega))
    exact le_trans h1 hA37_sum
  -- Lift 11^(e11 - 1) onto M37 using divsT11 ⊆ divisors(673659 = 18207 * 37)
  have h673659_dvd : 673659 ∣ M37 := by
    have h37s : 37 ^ e37 = 37 * 37 ^ (e37 - 1) := by rw [← pow_succ', show e37 - 1 + 1 = e37 by omega]
    refine ⟨11 * 37 ^ (e37 - 1), ?_⟩
    dsimp only [M37]; rw [h37s]; ring
  obtain ⟨ht11_dvd, ht11_sum, ht11_cov⟩ := seed_sound seed_t11_ok
  have hM37_ge : 673659 ≤ M37 := Nat.le_of_dvd (by positivity) h673659_dvd
  have ht11_dvd' : ∀ u ∈ divsT11.toFinset, u ∣ 673659 ∧ u < M37 := fun u hu =>
    ⟨(ht11_dvd u hu).1, lt_of_lt_of_le (ht11_dvd u hu).2 hM37_ge⟩
  have ht11_cov' : ∀ t, 44 ≤ t → t ≤ (∑ d ∈ divsT11.toFinset, d) - 44 →
      ∃ T ⊆ divsT11.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    ht11_cov t ht1 (by rw [ht11_sum] at ht2; omega)
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_fixed_pow_sym (M := M37) (C := 673659) (L := 44) (q := 11) (by omega) (by norm_num)
      h673659_dvd (by decide) ht11_dvd' (by rw [ht11_sum]; omega) ht11_cov'
      hA37_dvd (by omega) hA37_cov (e11 - 1)
  have h11_split : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
    rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
  have hB_eq : M37 * 11 ^ (e11 - 1) = B := by
    dsimp only [M37, B]
    calc 200277 * 37 ^ e37 * 11 ^ (e11 - 1)
        = 18207 * (11 * 11 ^ (e11 - 1)) * 37 ^ e37 := by ring
      _ = 18207 * 11 ^ e11 * 37 ^ e37 := by rw [h11_split]
  rw [hB_eq] at hAB_dvd0
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have h1 := Nat.mul_le_mul_left (11 ^ (e11 - 1)) hM37_le_2SA37
    have h2 := Nat.mul_le_mul_left 2 hAB_sum0
    calc B = 11 ^ (e11 - 1) * M37 := by rw [← hB_eq]; ring
      _ ≤ 11 ^ (e11 - 1) * (2 * (∑ d ∈ A37, d)) := h1
      _ = 2 * (11 ^ (e11 - 1) * (∑ d ∈ A37, d)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := h2
  -- Step 4: Lift across p1^a1..p5^a5
  have hcopB : ∀ {p : ℕ}, p.Prime → 107 ≤ p → Nat.Coprime p B := by
    intro p hp h107
    have hne : ∀ q : ℕ, q.Prime → q < 107 → Nat.Coprime p q := fun q hq hq107 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h18207 : (18207 : ℕ) = 3 ^ 2 * 7 * 17 ^ 2 := by norm_num
    rw [h18207]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 2 (hne 3 (by norm_num) (by omega)))
            (hne 7 (by norm_num) (by omega)))
          (Nat.Coprime.pow_right 2 (hne 17 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e11 (hne 11 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e37 (hne 37 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 44) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_107)
      hAB_dvd0 (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 7410249 * 107 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 44) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 7410249 * 107 * 109 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 44) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 7410249 * 107 * 109 * 113 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
  have hcop4 : Nat.Coprime p4 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcopB hp4_p (by omega))
          (Nat.Coprime.pow_right a1 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp hd; omega))))
        (Nat.Coprime.pow_right a2 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp hd; omega))))
      (Nat.Coprime.pow_right a3 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp hd; omega)))
  obtain ⟨A4, hA4_dvd, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 44) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd (by omega) (by omega) hA3_cov a4
  have hM4_le_2SA4 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hM4_ge : 7410249 * 107 * 109 * 113 * 127 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul hM3_ge hp4g
  have hcop5 : Nat.Coprime p5 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcopB hp5_p (by omega))
            (Nat.Coprime.pow_right a1 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp hd; omega))))
          (Nat.Coprime.pow_right a2 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp hd; omega))))
        (Nat.Coprime.pow_right a3 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp hd; omega))))
      (Nat.Coprime.pow_right a4 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp hd; omega)))
  obtain ⟨A5, hA5_dvd, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 44) (q := p5)
      (by omega) hp5_p hcop5 hA4_dvd (by omega) (by omega) hA4_cov a5
  have hn_le_2SA5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    have h1 := Nat.mul_le_mul_left (p5 ^ a5) hM4_le_2SA4
    have h2 := Nat.mul_le_mul_left 2 hA5_sum
    calc n = p5 ^ a5 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n]; ring
      _ ≤ p5 ^ a5 * (2 * (∑ d ∈ A4, d)) := h1
      _ = 2 * (p5 ^ a5 * (∑ d ∈ A4, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A5, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 7410249 * 107 * 109 * 113 * 127 * 131)
    (Nat.mul_le_mul hM4_ge hp5g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA5_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Low excess `Δ ∈ {2, 6}` — AM-GM + `(1, 1)` unique-`p5` certificate -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private def checkPrefix (e11 e37 : ℕ) : Bool :=
  let B := 18207 * 11 ^ e11 * 37 ^ e37
  let sB := 31928 * sigmaPE 11 e11 * sigmaPE 37 e37
  decide (LIMIT ≤ B * 107 * 109 * 113 * 127 * 131) ||
  (sB % 7 == 0) ||
  decide (107 * B11 ≤ B) ||
  ((e11 == 1) && (e37 == 1))

private lemma all_12_checked :
    ([1, 2, 3, 4].all fun e11 =>
     [1, 2, 3].all fun e37 => checkPrefix e11 e37) = true := by decide +kernel

private def smallPrimes83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def okCand1 (p : ℕ) : Bool :=
  smallPrimes83.all (fun q => p % q != 0) &&
  ((p + 1) % 3 != 0) && ((p + 1) % 7 != 0) && ((p + 1) % 11 != 0) &&
  ((p + 1) % 17 != 0) && ((p + 1) % 37 != 0)

private def candsP1 : List ℕ :=
[127, 151, 157, 163, 193, 199, 211, 229, 277]

private def candsP2 : List ℕ :=
[127, 151, 157, 163, 193, 199, 211, 229, 277, 283, 313, 331,
  337, 367, 379, 397]

private def candsP3 : List ℕ :=
[127, 151, 157, 163, 193, 199, 211, 229, 277, 283, 313, 331,
  337, 367, 379, 397, 409, 421, 457, 463, 487, 499, 523, 541,
  547, 607, 613, 619, 631, 661, 673, 691, 709, 733, 751, 757,
  787, 823, 829, 859, 877]

private def candsP4 : List ℕ :=
[127, 151, 157, 163, 193, 199, 211, 229, 277, 283, 313, 331, 337, 367, 379,
  397, 409, 421, 457, 463, 487, 499, 523, 541, 547, 607, 613, 619, 631, 661,
  673, 691, 709, 733, 751, 757, 787, 823, 829, 859, 877, 907, 919, 991, 997,
  1009, 1039, 1051, 1069, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1237, 1249, 1279,
  1303, 1321, 1327, 1381, 1423, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1579, 1621,
  1657, 1663, 1669, 1723, 1741, 1747, 1753, 1783, 1789, 1831, 1867, 1873, 1879, 1933, 1951,
  1993, 1999, 2011, 2017, 2053, 2083, 2131, 2137, 2143, 2161, 2179, 2203, 2251, 2269, 2341,
  2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2557, 2593, 2647, 2671,
  2677, 2689, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2971,
  3001, 3019, 3049, 3061, 3067, 3109, 3169, 3187, 3217, 3253, 3259, 3271, 3301, 3307, 3313,
  3319, 3361, 3391, 3463, 3469, 3511, 3517, 3529, 3547, 3559, 3571, 3613, 3631, 3643, 3691,
  3697, 3727, 3733, 3769, 3823, 3853, 3889, 3907, 3931, 3967, 4021, 4027, 4051, 4057, 4093,
  4099, 4111, 4153, 4159, 4177, 4219, 4231, 4243, 4261, 4273, 4327, 4357, 4363, 4441, 4447,
  4483, 4519, 4561, 4567, 4603, 4621, 4639, 4651, 4723, 4783, 4789, 4813, 4831, 4903, 4909,
  4933, 4951, 4987, 4999, 5023, 5077, 5101, 5107, 5113, 5119, 5197, 5209, 5227, 5233, 5281,
  5407, 5413, 5419, 5437, 5443, 5449, 5479, 5503, 5527, 5563, 5569, 5581, 5647, 5659, 5689,
  5701, 5737, 5743, 5749, 5791, 5821, 5827, 5839, 5857, 5869, 5923, 5953, 6007, 6037, 6043,
  6073, 6079, 6091, 6121, 6133, 6151, 6163, 6199, 6211, 6217, 6277, 6301, 6337, 6343, 6361,
  6367, 6373, 6421, 6427, 6451, 6469, 6529, 6547, 6553, 6571, 6619, 6637, 6661, 6673, 6679]

private lemma candsP4_complete_bool :
    ((List.range 6694).all fun p =>
      if 107 ≤ p && okCand1 p then candsP4.contains p else true) = true := by decide +kernel

private lemma candsP1_complete_bool :
    (candsP4.all fun p => if p ≤ 280 then candsP1.contains p else true) = true := by decide +kernel

private lemma candsP2_complete_bool :
    (candsP4.all fun p => if p ≤ 401 then candsP2.contains p else true) = true := by decide +kernel

private lemma candsP3_complete_bool :
    (candsP4.all fun p => if p ≤ 895 then candsP3.contains p else true) = true := by decide +kernel

private lemma candsP4_min1 : (candsP4.all fun p => decide (127 ≤ p)) = true := by decide +kernel
private lemma candsP4_min2 : (candsP4.all fun p => if 127 < p then decide (151 ≤ p) else true) = true := by decide +kernel
private lemma candsP4_min3 : (candsP4.all fun p => if 151 < p then decide (157 ≤ p) else true) = true := by decide +kernel

private lemma mem_candsP4 {p : ℕ} (hlo : 107 ≤ p) (hhi : p ≤ 6693) (hok : okCand1 p = true) :
    p ∈ candsP4 := by
  have hall := candsP4_complete_bool
  rw [List.all_eq_true] at hall
  have hmem := hall p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true hlo, hok, Bool.and_self, ↓reduceIte] at hmem
  exact List.contains_iff_mem.mp hmem

private lemma mem_candsP1 {p : ℕ} (hp4 : p ∈ candsP4) (hhi : p ≤ 280) : p ∈ candsP1 := by
  have hall := candsP1_complete_bool
  rw [List.all_eq_true] at hall
  have h := hall p hp4
  simp only [hhi, ↓reduceIte] at h
  exact List.contains_iff_mem.mp h

private lemma mem_candsP2 {p : ℕ} (hp4 : p ∈ candsP4) (hhi : p ≤ 401) : p ∈ candsP2 := by
  have hall := candsP2_complete_bool
  rw [List.all_eq_true] at hall
  have h := hall p hp4
  simp only [hhi, ↓reduceIte] at h
  exact List.contains_iff_mem.mp h

private lemma mem_candsP3 {p : ℕ} (hp4 : p ∈ candsP4) (hhi : p ≤ 895) : p ∈ candsP3 := by
  have hall := candsP3_complete_bool
  rw [List.all_eq_true] at hall
  have h := hall p hp4
  simp only [hhi, ↓reduceIte] at h
  exact List.contains_iff_mem.mp h

private def checkP4Item (M3 sM3 p3 hi4 p4 : ℕ) : Bool :=
  if p4 ≤ p3 || hi4 < p4 then true
  else
    let M4 := M3 * p4
    if LIMIT ≤ M4 * (p4 + 2) then true
    else
      let sM4 := sM3 * (p4 + 1)
      if 2 * M4 ≤ sM4 then true
      else if sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2) then true
      else
        let denom := 2 * M4 - sM4
        let num := sM4 - 6
        if num % denom != 0 then true
        else
          let p5 := num / denom
          decide (p5 < p4 + 2) || decide (LIMIT ≤ M4 * p5)

private def checkAll11 : Bool :=
  candsP1.all fun p1 =>
    let M1 := B11 * p1
    let sM1 := sB11 * (p1 + 1)
    candsP2.all fun p2 =>
      if p2 ≤ p1 then true
      else
        let M2 := M1 * p2
        let sM2 := sM1 * (p2 + 1)
        if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true
        else
          candsP3.all fun p3 =>
            if p3 ≤ p2 then true
            else
              let M3 := M2 * p3
              let sM3 := sM2 * (p3 + 1)
              if 2 * M3 ≤ sM3 then true
              else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true
              else
                let hi4 := (3 * sM3) / (2 * M3 - sM3)
                candsP4.all fun p4 => checkP4Item M3 sM3 p3 hi4 p4

private lemma checkAll11_ok : checkAll11 = true := by decide +kernel

private lemma ratio_succ_le {a b : ℕ} (hab : a ≤ b) :
    (b + 1) * a ≤ b * (a + 1) := by
  calc (b + 1) * a = b * a + a := by ring
    _ ≤ b * a + b := by omega
    _ = b * (a + 1) := by ring

private lemma close_11_a1 {p1 p2 p3 p4 p5 : ℕ}
    (hp1_107 : 107 ≤ p1) (hp1_p : p1.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime)
    (hp45 : p4 + 2 ≤ p5)
    (hn_lt : B11 * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hDelta : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B11 * p1 * p2 * p3 * p4 * p5) + 6)
    (hM3_def : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B11 * p1 * p2 * p3))
    (hM4_def : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B11 * p1 * p2 * p3 * p4)) :
    False := by
  have hAb : 2 * (B11 * p1 * p2 * p3 * p4 * p5) <
      sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by omega
  -- Helper: any p in {p1, p2, p3, p4} satisfies okCand1 p = true
  have hok_of_factor : ∀ p : ℕ, 107 ≤ p → p.Prime →
      sB11 * (p + 1) ∣ sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
      okCand1 p = true := by
    intro p hp107 hp_pr hfac
    have hsp : smallPrimes83.all (fun q => p % q != 0) = true := by
      rw [List.all_eq_true]
      intro q hq
      have hq_pr : q.Prime ∧ q < 107 := by
        have hchk : smallPrimes83.all (fun r => decide (r.Prime) && decide (r < 107)) = true := by decide
        rw [List.all_eq_true] at hchk
        have h := hchk q hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h
      have hndvd : ¬ q ∣ p := fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hq_pr.1 hp_pr).mp hd; omega
      simp only [bne_iff_ne, ne_eq]
      intro h0
      exact hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hbad : ∀ d : ℕ, d ∣ B11 → ¬ d ∣ 6 → (p + 1) % d ≠ 0 := by
      intro d hdB hnd6 h0
      have hd_sig : d ∣ sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) :=
        dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) sB11) hfac
      have hd_n : d ∣ B11 * p1 * p2 * p3 * p4 * p5 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdB _) _) _) _) _
      exact hnd6 (dvd_delta_of_dvd hDelta hd_n hd_sig)
    have hbad3 : (p + 1) % 3 ≠ 0 := by
      intro h0
      have h9_fac : 9 ∣ sB11 * (p + 1) := by
        have : 3 * 3 ∣ sB11 * (p + 1) := mul_dvd_mul (by decide : 3 ∣ sB11) (Nat.dvd_of_mod_eq_zero h0)
        simpa using this
      have h9_sig : 9 ∣ sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := dvd_trans h9_fac hfac
      have h9_n : 9 ∣ B11 * p1 * p2 * p3 * p4 * p5 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by decide : 9 ∣ B11) _) _) _) _) _
      exact absurd (dvd_delta_of_dvd hDelta h9_n h9_sig) (by decide)
    simp only [okCand1, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨hsp, hbad3⟩, hbad 7 (by decide) (by decide)⟩, hbad 11 (by decide) (by decide)⟩,
      hbad 17 (by decide) (by decide)⟩, hbad 37 (by decide) (by decide)⟩
  have hok1 : okCand1 p1 = true := hok_of_factor p1 hp1_107 hp1_p ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok2 : okCand1 p2 = true := hok_of_factor p2 (by omega) hp2_p ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok3 : okCand1 p3 = true := hok_of_factor p3 (by omega) hp3_p ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok4 : okCand1 p4 = true := hok_of_factor p4 (by omega) hp4_p ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩
  -- Static bound 1: p1 ≤ 280
  have hp1_le : p1 ≤ 280 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 281) (b := p1) (by omega)
    have h2 := ratio_succ_le (a := 281) (b := p2) (by omega)
    have h3 := ratio_succ_le (a := 281) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 281) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 281) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 282 ^ 5 ≤ 2 * B11 * 281 ^ 5 := by decide
    have hA : (281 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (281 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (281 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (281 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (281 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 281 * ((p2 + 1) * 281) * ((p3 + 1) * 281) * ((p4 + 1) * 281) * ((p5 + 1) * 281)) := by ring
        _ ≤ sB11 * (p1 * 282 * (p2 * 282) * (p3 * 282) * (p4 * 282) * (p5 * 282)) := hm1
        _ = (sB11 * 282 ^ 5) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 281 ^ 5) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (281 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp1_m4 : p1 ∈ candsP4 := mem_candsP4 hp1_107 (by omega) hok1
  have hp1_m1 : p1 ∈ candsP1 := mem_candsP1 hp1_m4 hp1_le
  have hp1_127 : 127 ≤ p1 := by
    have h := candsP4_min1; rw [List.all_eq_true] at h
    exact of_decide_eq_true (h p1 hp1_m4)
  -- Static bound 2: p2 ≤ 401
  have hp2_le : p2 ≤ 401 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 127) (b := p1) hp1_127
    have h2 := ratio_succ_le (a := 402) (b := p2) (by omega)
    have h3 := ratio_succ_le (a := 402) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 402) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 402) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 128 * 403 ^ 4 ≤ 2 * B11 * 127 * 402 ^ 4 := by decide
    have hA : (127 * 402 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (127 * 402 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (127 * 402 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (127 * 402 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (127 * 402 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 127 * ((p2 + 1) * 402) * ((p3 + 1) * 402) * ((p4 + 1) * 402) * ((p5 + 1) * 402)) := by ring
        _ ≤ sB11 * (p1 * 128 * (p2 * 403) * (p3 * 403) * (p4 * 403) * (p5 * 403)) := hm1
        _ = (sB11 * 128 * 403 ^ 4) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 127 * 402 ^ 4) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (127 * 402 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp2_m4 : p2 ∈ candsP4 := mem_candsP4 (by omega) (by omega) hok2
  have hp2_m2 : p2 ∈ candsP2 := mem_candsP2 hp2_m4 hp2_le
  have hp2_151 : 151 ≤ p2 := by
    have h := candsP4_min2; rw [List.all_eq_true] at h
    have hp := h p2 hp2_m4
    simp only [show 127 < p2 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 3: p3 ≤ 895
  have hp3_le : p3 ≤ 895 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 127) (b := p1) hp1_127
    have h2 := ratio_succ_le (a := 151) (b := p2) hp2_151
    have h3 := ratio_succ_le (a := 896) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 896) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 896) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 128 * 152 * 897 ^ 3 ≤ 2 * B11 * 127 * 151 * 896 ^ 3 := by decide
    have hA : (127 * 151 * 896 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (127 * 151 * 896 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (127 * 151 * 896 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (127 * 151 * 896 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (127 * 151 * 896 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 127 * ((p2 + 1) * 151) * ((p3 + 1) * 896) * ((p4 + 1) * 896) * ((p5 + 1) * 896)) := by ring
        _ ≤ sB11 * (p1 * 128 * (p2 * 152) * (p3 * 897) * (p4 * 897) * (p5 * 897)) := hm1
        _ = (sB11 * 128 * 152 * 897 ^ 3) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 127 * 151 * 896 ^ 3) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (127 * 151 * 896 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp3_m4 : p3 ∈ candsP4 := mem_candsP4 (by omega) (by omega) hok3
  have hp3_m3 : p3 ∈ candsP3 := mem_candsP3 hp3_m4 hp3_le
  have hp3_157 : 157 ≤ p3 := by
    have h := candsP4_min3; rw [List.all_eq_true] at h
    have hp := h p3 hp3_m4
    simp only [show 151 < p3 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 4: p4 ≤ 6693 from pure size
  have hp4_le : p4 ≤ 6693 := by
    by_contra hgt
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B11 hp1_127) hp2_151) hp3_157) (by omega : 6694 ≤ p4)) (by omega : 6696 ≤ p5)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B11 * 127 * 151 * 157 * 6694 * 6696) hmul) hn_lt
  have hp4_m4 : p4 ∈ candsP4 := mem_candsP4 (by omega) hp4_le hok4
  -- Intermediate dynamic inequalities required to enter the leaf of checkAll11
  set M2 := B11 * p1 * p2
  set sM2 := sB11 * (p1 + 1) * (p2 + 1)
  have hM2_ab : 2 * M2 * p2 ^ 3 < sM2 * (p2 + 1) ^ 3 := by
    have h3 := ratio_succ_le (a := p2) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := p2) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := p2) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hA : (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) < (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      have hm := Nat.mul_le_mul_left sM2 hprod
      calc (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sM2 * ((p3 + 1) * p2 * ((p4 + 1) * p2) * ((p5 + 1) * p2)) := by ring
        _ ≤ sM2 * (p3 * (p2 + 1) * (p4 * (p2 + 1)) * (p5 * (p2 + 1))) := hm
        _ = (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by ring
    have hlt : (2 * M2 * p2 ^ 3) * (p3 * p4 * p5) < (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      calc (2 * M2 * p2 ^ 3) * (p3 * p4 * p5)
          = (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) := by ring
        _ < (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) := hA
        _ ≤ (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  set M3 := M2 * p3
  set sM3 := sM2 * (p3 + 1)
  have hM3_ab : 2 * M3 * p3 ^ 2 < sM3 * (p3 + 1) ^ 2 := by
    have h4 := ratio_succ_le (a := p3) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := p3) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul h4 h5
    have hA : (p3 ^ 2) * (2 * (M3 * p4 * p5)) < (p3 ^ 2) * (sM3 * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p3 ^ 2) * (sM3 * (p4 + 1) * (p5 + 1)) ≤ (sM3 * (p3 + 1) ^ 2) * (p4 * p5) := by
      have hm := Nat.mul_le_mul_left sM3 hprod
      calc (p3 ^ 2) * (sM3 * (p4 + 1) * (p5 + 1))
          = sM3 * ((p4 + 1) * p3 * ((p5 + 1) * p3)) := by ring
        _ ≤ sM3 * (p4 * (p3 + 1) * (p5 * (p3 + 1))) := hm
        _ = (sM3 * (p3 + 1) ^ 2) * (p4 * p5) := by ring
    have hlt : (2 * M3 * p3 ^ 2) * (p4 * p5) < (sM3 * (p3 + 1) ^ 2) * (p4 * p5) := by
      calc (2 * M3 * p3 ^ 2) * (p4 * p5)
          = (p3 ^ 2) * (2 * (M3 * p4 * p5)) := by ring
        _ < (p3 ^ 2) * (sM3 * (p4 + 1) * (p5 + 1)) := hA
        _ ≤ (sM3 * (p3 + 1) ^ 2) * (p4 * p5) := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  set M4 := M3 * p4
  set sM4 := sM3 * (p4 + 1)
  have hM4_ab : 2 * M4 * (p4 + 2) < sM4 * (p4 + 3) := by
    have h5 := ratio_succ_le (a := p4 + 2) (b := p5) hp45
    have hA : (p4 + 2) * (2 * (M4 * p5)) < (p4 + 2) * (sM4 * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p4 + 2) * (sM4 * (p5 + 1)) ≤ (sM4 * (p4 + 3)) * p5 := by
      have hm := Nat.mul_le_mul_left sM4 h5
      calc (p4 + 2) * (sM4 * (p5 + 1))
          = sM4 * ((p5 + 1) * (p4 + 2)) := by ring
        _ ≤ sM4 * (p5 * (p4 + 3)) := hm
        _ = (sM4 * (p4 + 3)) * p5 := by ring
    have hlt : (2 * M4 * (p4 + 2)) * p5 < (sM4 * (p4 + 3)) * p5 := by
      calc (2 * M4 * (p4 + 2)) * p5
          = (p4 + 2) * (2 * (M4 * p5)) := by ring
        _ < (p4 + 2) * (sM4 * (p5 + 1)) := hA
        _ ≤ (sM4 * (p4 + 3)) * p5 := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hp4_hi4 : p4 ≤ (3 * sM3) / (2 * M3 - sM3) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * M3 - sM3)]
    have hd3 : (2 * M3 - sM3) + sM3 = 2 * M3 := by omega
    have hlt1 : (2 * M3 - sM3) * p4 * (p4 + 2) < sM3 * (2 * p4 + 3) := by
      have hL : 2 * M4 * (p4 + 2) = (2 * M3 - sM3) * p4 * (p4 + 2) + sM3 * p4 * (p4 + 2) := by
        dsimp only [M4]; calc 2 * (M3 * p4) * (p4 + 2) = (2 * M3) * p4 * (p4 + 2) := by ring
          _ = ((2 * M3 - sM3) + sM3) * p4 * (p4 + 2) := by rw [hd3]
          _ = (2 * M3 - sM3) * p4 * (p4 + 2) + sM3 * p4 * (p4 + 2) := by ring
      have hR : sM4 * (p4 + 3) = sM3 * p4 * (p4 + 2) + sM3 * (2 * p4 + 3) := by dsimp only [sM4]; ring
      rw [hL, hR] at hM4_ab; omega
    have hlt2 : sM3 * (2 * p4 + 3) < 3 * sM3 * (p4 + 2) := by
      have hspos : 0 < sM3 := by dsimp only [sM3, sM2, sB11]; positivity
      have : 2 * p4 + 3 < 3 * (p4 + 2) := by omega
      calc sM3 * (2 * p4 + 3) < sM3 * (3 * (p4 + 2)) := Nat.mul_lt_mul_of_pos_left this hspos
        _ = 3 * sM3 * (p4 + 2) := by ring
    have hlt3 : ((2 * M3 - sM3) * p4) * (p4 + 2) < (3 * sM3) * (p4 + 2) := lt_trans hlt1 hlt2
    have := Nat.lt_of_mul_lt_mul_right hlt3
    rw [mul_comm]; omega
  have hM4_lim : M4 * (p4 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp45) hn_lt
  -- Apply checkAll11_ok to (p1, p2, p3, p4)
  have hchk := checkAll11_ok
  unfold checkAll11 at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk p1 hp1_m1
  rw [List.all_eq_true] at h1
  have h2 := h1 p2 hp2_m2
  have h2a : ¬ (p2 ≤ p1) := by omega
  have h2b : ¬ (sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3) := not_le_of_gt hM2_ab
  simp only [h2a, ↓reduceIte] at h2
  change (if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true else _) = true at h2
  simp only [h2b, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 p3 hp3_m3
  have h3a : ¬ (p3 ≤ p2) := by omega
  have h3b : ¬ (2 * M3 ≤ sM3) := not_le_of_gt hM3_def
  have h3c : ¬ (sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2) := not_le_of_gt hM3_ab
  simp only [h3a, ↓reduceIte] at h3
  change (if 2 * M3 ≤ sM3 then true else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true else _) = true at h3
  simp only [h3b, h3c, ↓reduceIte] at h3
  rw [List.all_eq_true] at h3
  have h4 := h3 p4 hp4_m4
  change checkP4Item M3 sM3 p3 ((3 * sM3) / (2 * M3 - sM3)) p4 = true at h4
  unfold checkP4Item at h4
  have h4a : ¬ (p4 ≤ p3) := by omega
  have h4b : ¬ ((3 * sM3) / (2 * M3 - sM3) < p4) := not_lt_of_ge hp4_hi4
  have h4c : ¬ (LIMIT ≤ M4 * (p4 + 2)) := not_le_of_gt hM4_lim
  have h4d : ¬ (2 * M4 ≤ sM4) := not_le_of_gt hM4_def
  have h4e : ¬ (sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2)) := not_le_of_gt hM4_ab
  simp only [decide_eq_false h4a, decide_eq_false h4b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h4
  change (if LIMIT ≤ M4 * (p4 + 2) then true else
    if 2 * M4 ≤ sM4 then true else
    if sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2) then true else
    if (sM4 - 6) % (2 * M4 - sM4) != 0 then true else
      decide ((sM4 - 6) / (2 * M4 - sM4) < p4 + 2) || decide (LIMIT ≤ M4 * ((sM4 - 6) / (2 * M4 - sM4)))) = true at h4
  simp only [h4c, h4d, h4e, ↓reduceIte] at h4
  -- Unique p5 equation: (2 * M4 - sM4) * p5 = sM4 - 6
  have hp5_eq : (2 * M4 - sM4) * p5 = sM4 - 6 := by
    have hd4 : (2 * M4 - sM4) + sM4 = 2 * M4 := by omega
    have hmul : 2 * M4 * p5 = (2 * M4 - sM4) * p5 + sM4 * p5 := by
      calc 2 * M4 * p5 = ((2 * M4 - sM4) + sM4) * p5 := by rw [hd4]
        _ = (2 * M4 - sM4) * p5 + sM4 * p5 := by ring
    have hD : sM4 * p5 + sM4 = 2 * M4 * p5 + 6 := by
      have : sM4 * (p5 + 1) = 2 * (M4 * p5) + 6 := hDelta
      linarith
    omega
  have hden_pos : 0 < 2 * M4 - sM4 := by omega
  have hmod0 : (sM4 - 6) % (2 * M4 - sM4) = 0 := by
    rw [← hp5_eq]; exact Nat.mul_mod_right (2 * M4 - sM4) p5
  have hdiv_eq : (sM4 - 6) / (2 * M4 - sM4) = p5 := by
    rw [← hp5_eq]; exact Nat.mul_div_right p5 hden_pos
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv_eq,
    Bool.or_eq_true, decide_eq_true_eq] at h4
  rcases h4 with hlt | hge
  · omega
  · exact not_lt_of_ge hge hn_lt

private lemma eq_1_4 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 4) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private theorem h3_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  -- Unpack xs (5 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs7, hxs⟩
  rcases hxs with _ | ⟨hs11, hxs⟩
  rcases hxs with _ | ⟨hs17, hxs⟩
  rcases hxs with _ | ⟨hs37, hxs⟩
  cases hxs
  rename_i x3 x7 x11 x17 x37
  rcases x3 with ⟨p3_, e3⟩; rcases x7 with ⟨p7_, e7⟩; rcases x11 with ⟨p11_, e11⟩
  rcases x17 with ⟨p17_, e17⟩; rcases x37 with ⟨p37_, e37⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 2 := (he3_eq rfl).symm; subst he3
  rcases hs7 with ⟨_, rfl, _, he7_eq⟩; have he7 : e7 = 1 := (he7_eq rfl).symm; subst he7
  rcases hs11 with ⟨_, rfl, he11, _⟩
  rcases hs17 with ⟨_, rfl, _, he17_eq⟩; have he17 : e17 = 2 := (he17_eq rfl).symm; subst he17
  rcases hs37 with ⟨_, rfl, he37, _⟩
  dsimp only at he11 he37
  -- Unpack ys (5 tail primes)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_105, _, hp1_p, hp1_odd, ha1,
    hp12, _, hp2_p, hp2_odd, ha2,
    hp23, _, hp3_p, hp3_odd, ha3,
    hp34, _, hp4_p, hp4_odd, ha4,
    hp45, _, hp5_p, hp5_odd, ha5, _⟩
  have hp1_107 : 107 ≤ p1 := prime_ge_107 hp1_105 hp1_p hp1_odd
  have hp2_109 : 109 ≤ p2 := by omega
  have hp3_113 : 113 ≤ p3 := prime_ge_113 (by omega) hp3_p hp3_odd
  have hp4_127 : 127 ≤ p4 := prime_ge_127 (by omega) hp4_p hp4_odd
  have hp5_131 : 131 ≤ p5 := prime_ge_131 (by omega) hp5_p hp5_odd
  -- Normalize n and ∑ d ∈ n.divisors, d
  set L : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, e11), (17, 2), (37, e37), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      18207 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 18207 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d =
      31928 * sigmaPE 11 e11 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have hs := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at hs
    have h31928 : sigmaPE 3 2 * sigmaPE 7 1 * sigmaPE 17 2 = 31928 := by decide
    rw [hs]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h31928]; ring
  -- Unpack Weird → Abundant ∧ ¬ Pseudoperfect
  rcases hWeird with ⟨hAbund, hNotPP⟩
  rw [Nat.Abundant] at hAbund
  have hn_pos : 0 < n := by positivity
  have hsum_gt : 2 * n < ∑ d ∈ n.divisors, d := by
    have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  -- Case 1: Δ ≥ 44 → Pseudoperfect via certified [44, S - 44] lifting
  by_cases h44 : 44 ≤ Δ
  · exact hNotPP (close_ge44 he11 he37 hp1_107 hp1_p ha1 hp12 hp2_109 hp2_p ha2
      hp23 hp3_113 hp3_p ha3 hp34 hp4_127 hp4_p ha4 hp45 hp5_131 hp5_p ha5 hn_lt hsum_eq hDelta h44)
  -- Case 2: 7 ≤ Δ ≤ 43 → Pseudoperfect directly from 200,277 ∣ n seed [7, 182,852]
  by_cases h7 : 7 ≤ Δ
  · exact hNotPP (close_7_43 he11 hp1_107 hp2_109 hp3_113 hp4_127 hp5_131 hDelta h7 (by omega))
  -- Case 3: Δ < 7; since 4 ∣ 31928 ∣ σ(n) and Odd n, Δ ∈ {2, 6}
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 31928) _) _) _) _) _) _) _
  have hn_odd : Odd n := by
    dsimp only [n]
    have h18207 : Odd 18207 := ⟨9103, by norm_num⟩
    have h11 : Odd (11 ^ e11) := Odd.pow ⟨5, by norm_num⟩
    have h37 : Odd (37 ^ e37) := Odd.pow ⟨18, by norm_num⟩
    exact ((((((h18207.mul h11).mul h37).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)).mul (hp5_odd.pow)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨q, hq⟩
    rcases hn_odd with ⟨m, hm⟩
    omega
  have hΔ_26 : Δ = 2 ∨ Δ = 6 := by omega
  -- Size caps on e11, e37
  have h11g : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 11) he11
  have h37g : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 37) he37
  have hp1g : 107 ≤ p1 ^ a1 := le_trans hp1_107 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 109 ≤ p2 ^ a2 := le_trans hp2_109 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 113 ≤ p3 ^ a3 := le_trans hp3_113 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 127 ≤ p4 ^ a4 := le_trans hp4_127 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 131 ≤ p5 ^ a5 := le_trans hp5_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have he11_le : e11 ≤ 4 := by
    by_contra hgt
    have hpow : 11 ^ 5 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18207 hpow) h37g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 18207 * 11 ^ 5 * 37 * 107 * 109 * 113 * 127 * 131) h7p) hn_lt
  have he37_le : e37 ≤ 3 := by
    by_contra hgt
    have hpow : 37 ^ 4 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18207 h11g) hpow) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 18207 * 11 * 37 ^ 4 * 107 * 109 * 113 * 127 * 131) h7p) hn_lt
  -- Classify (e11, e37) via all_12_checked
  have hckP : checkPrefix e11 e37 = true := by
    have hall := all_12_checked
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e11 (eq_1_4 he11 he11_le) e37 (eq_1_3 he37 he37_le)
  unfold checkPrefix at hckP
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hckP
  set B := 18207 * 11 ^ e11 * 37 ^ e37
  set sB := 31928 * sigmaPE 11 e11 * sigmaPE 37 e37
  have hratio_B : sB11 * B ≤ sB * B11 := by
    have hm11 := sigmaPE_ratio_mono_one (p := 11) he11
    have hm37 := sigmaPE_ratio_mono_one (p := 37) he37
    have hprod := Nat.mul_le_mul hm11 hm37
    have hsc := Nat.mul_le_mul_left (31928 * 18207) hprod
    have hL : sB11 * B = 31928 * 18207 * (12 * 11 ^ e11 * (38 * 37 ^ e37)) := by
      dsimp only [sB11, B]; ring
    have hR : sB * B11 = 31928 * 18207 * (sigmaPE 11 e11 * 11 * (sigmaPE 37 e37 * 37)) := by
      dsimp only [sB, B11]; ring
    rw [hL, hR]; exact hsc
  rcases hckP with ((hlim | hmod7) | hbigB) | ⟨he11_1, he37_1⟩
  · have hle : B * 107 * 109 * 113 * 127 * 131 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans hlim hle) hn_lt
  · have hsB_dvd : sB ∣ ∑ d ∈ n.divisors, d := by
      rw [hsum_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl sB) _) _) _) _) _
    have h7n : 7 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 18207) _) _) _) _) _) _) _
    have h7d : 7 ∣ Δ := dvd_delta_of_dvd hDelta h7n (dvd_trans (Nat.dvd_of_mod_eq_zero hmod7) hsB_dvd)
    rcases hΔ_26 with hEq | hEq <;> (rw [hEq] at h7d; exact absurd h7d (by decide))
  · have hbig : 107 * B11 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
      have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
      have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
      have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
      have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
      have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbigB hp1a) hp2a) hp3a) hp4a) hp5a
      calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
          = 107 * B11 * p1 * p2 * p3 * p4 * p5 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
    exact h44 (amgm5_ge44 (by positivity) ha1 ha2 ha3 ha4 ha5 hp1_107 hp2_109 hp3_113 hp4_127 hp5_131 hratio_B hbig hn_lt hsum_eq hDelta)
  · -- Remaining case: (e11, e37) = (1, 1)
    subst he11_1 he37_1
    have hB_eq : B = B11 := by dsimp only [B, B11]; decide
    have hsB_eq : sB = sB11 := by dsimp only [sB, sB11]; decide
    -- 3 ∣ sB11 and 3 ∣ n ⇒ 3 ∣ Δ ⇒ Δ = 6
    have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsum_eq]
      have : 3 ∣ 31928 * sigmaPE 11 1 * sigmaPE 37 1 := by decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
    have h3_n : 3 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 18207) _) _) _) _) _) _) _
    have h3_Δ : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3_n h3_sig
    have hΔ_6 : Δ = 6 := by
      rcases hΔ_26 with h2 | h6
      · rw [h2] at h3_Δ; exact absurd h3_Δ (by decide)
      · exact h6
    -- If any a_i ≥ 2, AM-GM gives 44 ≤ Δ, contradicting ¬44 ≤ Δ!
    by_cases ha_all1 : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1
    · rcases ha_all1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      -- Derive proper-divisor deficiency for M3 and M4 from hPrim
      have hM3_def : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B11 * p1 * p2 * p3) := by
        set L3 : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, 1), (17, 2), (37, 1), (p1, 1), (p2, 1), (p3, 1)]
        have hsub3 : L3.Sublist L := by
          dsimp only [L3, L]
          exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))))))
        have hM3_eq : (L3.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = B11 * p1 * p2 * p3 := by
          dsimp only [L3, B11]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; ring
        have hsM3 : ∑ d ∈ (B11 * p1 * p2 * p3).divisors, d = sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
          have hs := sum_divisors_eq_prod_sigmaPE L3 (fun x hx => hAllPr x (hsub3.subset hx)) (hAllPw.sublist hsub3)
          rw [hM3_eq] at hs
          rw [hs]; dsimp only [L3]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hc : sigmaPE 3 2 * sigmaPE 7 1 * sigmaPE 11 1 * sigmaPE 17 2 * sigmaPE 37 1 = sB11 := by decide
          have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          rw [hp1s, hp2s, hp3s, ← hc]; ring
        have hM3_mem : B11 * p1 * p2 * p3 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hne : n = B11 * p1 * p2 * p3 * (p4 * p5) := by dsimp only [n, B11]; ring
          refine ⟨⟨p4 * p5, hne⟩, ?_⟩
          have hpos : 0 < B11 * p1 * p2 * p3 := by dsimp only [B11]; positivity
          rw [hne]; exact lt_mul_of_one_lt_right hpos (by nlinarith)
        have hdef := hPrim (B11 * p1 * p2 * p3) hM3_mem
        rw [Nat.Deficient] at hdef
        have hM3_pos : 0 < B11 * p1 * p2 * p3 := by dsimp only [B11]; positivity
        have hsum_split : ∑ d ∈ (B11 * p1 * p2 * p3).divisors, d =
            (∑ d ∈ (B11 * p1 * p2 * p3).properDivisors, d) + B11 * p1 * p2 * p3 := by
          rw [← Nat.insert_self_properDivisors hM3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
        omega
      have hM4_def : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B11 * p1 * p2 * p3 * p4) := by
        set L4 : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, 1), (17, 2), (37, 1), (p1, 1), (p2, 1), (p3, 1), (p4, 1)]
        have hsub4 : L4.Sublist L := by
          dsimp only [L4, L]
          exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
              (List.Sublist.cons_cons _ (List.nil_sublist _)))))))))
        have hM4_eq : (L4.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = B11 * p1 * p2 * p3 * p4 := by
          dsimp only [L4, B11]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; ring
        have hsM4 : ∑ d ∈ (B11 * p1 * p2 * p3 * p4).divisors, d =
            sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
          have hs := sum_divisors_eq_prod_sigmaPE L4 (fun x hx => hAllPr x (hsub4.subset hx)) (hAllPw.sublist hsub4)
          rw [hM4_eq] at hs
          rw [hs]; dsimp only [L4]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hc : sigmaPE 3 2 * sigmaPE 7 1 * sigmaPE 11 1 * sigmaPE 17 2 * sigmaPE 37 1 = sB11 := by decide
          have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
          rw [hp1s, hp2s, hp3s, hp4s, ← hc]; ring
        have hM4_mem : B11 * p1 * p2 * p3 * p4 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hne : n = B11 * p1 * p2 * p3 * p4 * p5 := by dsimp only [n, B11]; ring
          refine ⟨⟨p5, hne⟩, ?_⟩
          have hpos : 0 < B11 * p1 * p2 * p3 * p4 := by dsimp only [B11]; positivity
          rw [hne]; exact lt_mul_of_one_lt_right hpos (by omega)
        have hdef := hPrim (B11 * p1 * p2 * p3 * p4) hM4_mem
        rw [Nat.Deficient] at hdef
        have hM4_pos : 0 < B11 * p1 * p2 * p3 * p4 := by dsimp only [B11]; positivity
        have hsum_split : ∑ d ∈ (B11 * p1 * p2 * p3 * p4).divisors, d =
            (∑ d ∈ (B11 * p1 * p2 * p3 * p4).properDivisors, d) + B11 * p1 * p2 * p3 * p4 := by
          rw [← Nat.insert_self_properDivisors hM4_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
        omega
      have hn_lt' : B11 * p1 * p2 * p3 * p4 * p5 < LIMIT := by
        have : B11 * p1 * p2 * p3 * p4 * p5 = n := by dsimp only [n, B11]; ring
        rwa [this]
      have hDelta' : sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (B11 * p1 * p2 * p3 * p4 * p5) + 6 := by
        have h1 : ∑ d ∈ n.divisors, d = sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
          rw [hsum_eq]
          have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
          have hp5s : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
          rw [hsB_eq, hp1s, hp2s, hp3s, hp4s, hp5s]
        have h2 : B11 * p1 * p2 * p3 * p4 * p5 = n := by dsimp only [n, B11]; ring
        rw [← h1, h2, hDelta, hΔ_6]
      exact close_11_a1 hp1_107 hp1_p hp12 hp2_p hp23 hp3_p hp34 hp4_p hp45 hn_lt' hDelta' hM3_def hM4_def
    · -- At least one a_i ≥ 2 ⇒ 107 * B11 * P5 ≤ n ⇒ AM-GM gives 44 ≤ Δ!
      have hbig : 107 * B11 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        have hge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 := by omega
        have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
        have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
        have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
        have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
        have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
        have hpow2 : ∀ p a : ℕ, 107 ≤ p → 2 ≤ a → 107 * p ≤ p ^ a := fun p a hp ha => by
          have h1 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
          have h2 : 107 * p ≤ p * p := Nat.mul_le_mul_right p hp
          calc 107 * p ≤ p * p := h2
            _ = p ^ 2 := (sq p).symm
            _ ≤ p ^ a := h1
        have hB11_eq : 18207 * 11 ^ 1 * 37 ^ 1 = B11 := by decide
        dsimp only [n]; rw [hB11_eq]
        rcases hge2 with h2 | h2 | h2 | h2 | h2
        · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left B11 (hpow2 p1 a1 hp1_107 h2)) hp2a) hp3a) hp4a) hp5a
          calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
              = B11 * (107 * p1) * p2 * p3 * p4 * p5 := by ring
            _ ≤ B11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
        · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left B11 hp1a) (hpow2 p2 a2 (le_trans (by decide : 107 ≤ 109) hp2_109) h2)) hp3a) hp4a) hp5a
          calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
              = B11 * p1 * (107 * p2) * p3 * p4 * p5 := by ring
            _ ≤ B11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
        · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left B11 hp1a) hp2a) (hpow2 p3 a3 (le_trans (by decide : 107 ≤ 113) hp3_113) h2)) hp4a) hp5a
          calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
              = B11 * p1 * p2 * (107 * p3) * p4 * p5 := by ring
            _ ≤ B11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
        · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left B11 hp1a) hp2a) hp3a) (hpow2 p4 a4 (le_trans (by decide : 107 ≤ 127) hp4_127) h2)) hp5a
          calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
              = B11 * p1 * p2 * p3 * (107 * p4) * p5 := by ring
            _ ≤ B11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
        · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left B11 hp1a) hp2a) hp3a) hp4a) (hpow2 p5 a5 (le_trans (by decide : 107 ≤ 131) hp5_131) h2)
          calc 107 * B11 * (p1 * p2 * p3 * p4 * p5)
              = B11 * p1 * p2 * p3 * p4 * (107 * p5) := by ring
            _ ≤ B11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
      exact h44 (amgm5_ge44 (by positivity) ha1 ha2 ha3 ha4 ha5 hp1_107 hp2_109 hp3_113 hp4_127 hp5_131 hratio_B hbig hn_lt hsum_eq hDelta)

end Erdos470Cutoff105H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := Erdos470Cutoff105H3.h3_proof
