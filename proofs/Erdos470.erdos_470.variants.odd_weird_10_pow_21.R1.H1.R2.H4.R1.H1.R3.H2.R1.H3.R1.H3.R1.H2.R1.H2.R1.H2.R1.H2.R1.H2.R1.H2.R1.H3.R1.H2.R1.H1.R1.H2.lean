import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-83 `H2` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2`:
`closes [(3, 3, true), (7, 1, true), (17, 2, true), (19, 1, false), (29, 1, false)] 83 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main af3eafe9c1b6`, blob `bd33764eaa7bd90ac6cf3493298bd36e489718a2`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`),
  pure-ℕ 5-variable AM-GM excess lower bounds, and unique-`p5` `decide +kernel`
  certificates from earlier accepted Erdős #470 proofs (cutoff-105 / cutoff-129).
-/

namespace Erdos470Cutoff83H2

private def LIMIT : ℕ := 10 ^ 21
private def B11 : ℕ := 30096171
private def sB11 : ℕ := 58944000
private def B12 : ℕ := 872788959
private def sB12 : ℕ := 1711340800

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


private lemma amgm5_ge24 {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (hB_pos : 0 < B)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) (hp5 : 103 ≤ p5)
    (hratio : sB11 * B ≤ sB * B11)
    (hbig : 83 * B11 * (p1 * p2 * p3 * p4 * p5) ≤
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ) :
    24 ≤ Δ := by
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set P5 := p1 * p2 * p3 * p4 * p5
  set E := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)
  set S5 := p2 * p3 * p4 * p5 + p1 * p3 * p4 * p5 + p1 * p2 * p4 * p5 + p1 * p2 * p3 * p5 + p1 * p2 * p3 * p4
  have hP5_pos : 0 < P5 := by positivity
  have hE_pos : 0 < E := by positivity
  have hP5_le : P5 ≤ 400323109909 := by
    have hlt : 83 * B11 * P5 < LIMIT := lt_of_le_of_lt hbig hn_lt
    by_contra hgt
    have h1 : 83 * B11 * 400323109910 ≤ 83 * B11 * P5 := Nat.mul_le_mul_left _ (by omega)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 83 * B11 * 400323109910) h1) hlt
  have ham : 3125 * P5 ^ 4 ≤ S5 ^ 5 := by
    have h5 := amgm5 (p2 * p3 * p4 * p5) (p1 * p3 * p4 * p5) (p1 * p2 * p4 * p5) (p1 * p2 * p3 * p5) (p1 * p2 * p3 * p4)
    have hprod : 3125 * P5 ^ 4 =
        3125 * (p2 * p3 * p4 * p5) * (p1 * p3 * p4 * p5) * (p1 * p2 * p4 * p5) * (p1 * p2 * p3 * p5) * (p1 * p2 * p3 * p4) := by
      dsimp only [P5]; ring
    rw [hprod]; exact h5
  have hconst : (2001 * B11 - 1000 * sB11) ^ 5 * 400323109909 < 3125 * (1000 * sB11) ^ 5 := by decide
  have hpow5 : ((2001 * B11 - 1000 * sB11) * P5) ^ 5 < (1000 * sB11 * S5) ^ 5 := by
    have h1 : (2001 * B11 - 1000 * sB11) ^ 5 * P5 ≤ (2001 * B11 - 1000 * sB11) ^ 5 * 400323109909 :=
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
  have hn_ge : 24000 ≤ n := by
    have hP5_ge : 83 * 89 * 97 * 101 * 103 ≤ P5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
    have : 24000 ≤ 83 * B11 * P5 := le_trans (by decide : 24000 ≤ 83 * B11 * (83 * 89 * 97 * 101 * 103))
      (Nat.mul_le_mul_left _ hP5_ge)
    exact le_trans this hbig
  omega

private lemma prime_ge_89 {p : ℕ} (h85 : 85 ≤ p) (hp : p.Prime) (hodd : Odd p) : 89 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 42 ∨ m = 43 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma prime_ge_97 {p : ℕ} (h91 : 91 ≤ p) (hp : p.Prime) (hodd : Odd p) : 97 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 45 ∨ m = 46 ∨ m = 47 := by omega
  rcases hm with rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_101 {p : ℕ} (h99 : 99 ≤ p) (hp : p.Prime) (hodd : Odd p) : 101 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 49 := by omega
  subst hm; norm_num at hp

private lemma sigma_B_lt (e19 e29 : ℕ) :
    3441123 * (98240 * sigmaPE 19 e19 * sigmaPE 29 e29) <
      6766280 * (54621 * 19 ^ e19 * 29 ^ e29) := by
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 19) (by omega) e19
  have h29 : sigmaPE 29 e29 * 28 < 29 ^ e29 * 29 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 29) (by omega) e29
  have hprod := Nat.mul_lt_mul'' h19 h29
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 98240 * 54621)
  have hL : 8 * (3441123 * (98240 * sigmaPE 19 e19 * sigmaPE 29 e29)) =
      98240 * 54621 * (sigmaPE 19 e19 * 18 * (sigmaPE 29 e29 * 28)) := by ring
  have hR : 8 * (6766280 * (54621 * 19 ^ e19 * 29 ^ e29)) =
      98240 * 54621 * (19 ^ e19 * 19 * (29 ^ e29 * 29)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e19 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) (hp5 : 103 ≤ p5) :
    10 * (98240 * sigmaPE 19 e19 * sigmaPE 29 e29 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (54621 * 19 ^ e19 * 29 ^ e29 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e19 e29
  have h1 := sigmaPE_ratio_le (p := p1) (lo := 83) (by omega) hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := 89) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := 97) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := 101) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := 103) (by omega) hp5 a5
  have h1' : sigmaPE p1 a1 * 82 < p1 ^ a1 * 83 := by simpa using h1
  have h2' : sigmaPE p2 a2 * 88 < p2 ^ a2 * 89 := by simpa using h2
  have h3' : sigmaPE p3 a3 * 96 < p3 ^ a3 * 97 := by simpa using h3
  have h4' : sigmaPE p4 a4 * 100 < p4 ^ a4 * 101 := by simpa using h4
  have h5' : sigmaPE p5 a5 * 102 < p5 ^ a5 * 103 := by simpa using h5
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1') h2') h3') h4') h5'
  have hconst : 10 * (6766280 * 83 * 89 * 97 * 101 * 103) ≤
      21 * (3441123 * 82 * 88 * 96 * 100 * 102) := by decide
  set B := 54621 * 19 ^ e19 * 29 ^ e29
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 29 e29
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (3441123 * 82 * 88 * 96 * 100 * 102) * (10 * S) <
      (6766280 * 83 * 89 * 97 * 101 * 103) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (3441123 * 82 * 88 * 96 * 100 * 102) * (10 * S)
        = 10 * (3441123 * sB * (sigmaPE p1 a1 * 82) * (sigmaPE p2 a2 * 88) *
            (sigmaPE p3 a3 * 96) * (sigmaPE p4 a4 * 100) * (sigmaPE p5 a5 * 102)) := by ring
      _ < 10 * (6766280 * B * (p1 ^ a1 * 83) * (p2 ^ a2 * 89) *
            (p3 ^ a3 * 97) * (p4 ^ a4 * 101) * (p5 ^ a5 * 103)) := hmul
      _ = (6766280 * 83 * 89 * 97 * 101 * 103) * (10 * N) := by ring
  have hB' : (6766280 * 83 * 89 * 97 * 101 * 103) * (10 * N) ≤
      (3441123 * 82 * 88 * 96 * 100 * 102) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (6766280 * 83 * 89 * 97 * 101 * 103) * (10 * N)
        = (10 * (6766280 * 83 * 89 * 97 * 101 * 103)) * N := by ring
      _ ≤ (21 * (3441123 * 82 * 88 * 96 * 100 * 102)) * N := this
      _ = (3441123 * 82 * 88 * 96 * 100 * 102) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

/- ### Part 2: Certified interval seed (`54,621`) and symmetric prime-power lifting -/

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


private def divs54621 : List ℕ :=
[18207, 7803, 6069, 3213, 2601, 2023, 1071, 867, 459, 357, 289, 189,
  153, 119, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private lemma seed_54621_ok : checkSeed 54621 43619 24 43595 divs54621 = true := by decide +kernel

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


private lemma close_ge24 {e19 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he19 : 1 ≤ e19) (he29 : 1 ≤ e29)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_103 : 103 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 54621 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (54621 * 19 ^ e19 * 29 ^ e29 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      98240 * sigmaPE 19 e19 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (54621 * 19 ^ e19 * 29 ^ e29 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (54621 * 19 ^ e19 * 29 ^ e29 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ_ge : 24 ≤ Δ) :
    (54621 * 19 ^ e19 * 29 ^ e29 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set B := 54621 * 19 ^ e19 * 29 ^ e29
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e19 := e19) (e29 := e29)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Pure-size upper bounds on p1..p5 from n < 10^21
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h29g : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 29) he29
  have hB_ge : 30096171 ≤ B :=
    le_trans (by decide : 30096171 ≤ 54621 * 19 * 29)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) h29g)
  have hp1g : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 103 ≤ p5 ^ a5 := le_trans hp5_103 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hp1_le : p1 ≤ 506 := by
    by_contra hgt
    have h1 : 507 ≤ p1 ^ a1 := le_trans (by omega) hp1a
    have h2 : 507 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 507 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 507 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 507 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge h1) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 30096171 * 507 * 507 * 507 * 507 * 507) hmul) hn_lt
  have hp2_le : p2 ≤ 795 := by
    by_contra hgt
    have h2 : 796 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 796 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 796 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 796 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 30096171 * 83 * 796 * 796 * 796 * 796) hmul) hn_lt
  have hp3_le : p3 ≤ 1650 := by
    by_contra hgt
    have h3 : 1651 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 1651 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 1651 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 30096171 * 83 * 89 * 1651 * 1651 * 1651) hmul) hn_lt
  have hp4_le : p4 ≤ 6809 := by
    by_contra hgt
    have h4 : 6810 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 6810 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 30096171 * 83 * 89 * 97 * 6810 * 6810) hmul) hn_lt
  have hp5_le : p5 ≤ 459121 := by
    by_contra hgt
    have h5 : 459122 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 30096171 * 83 * 89 * 97 * 101 * 459122) hmul) hn_lt
  -- Step 3: Lift 19^e19 and 29^e29 directly onto 54,621 (coprime to both!)
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_54621_ok
  have h0_cov24 : ∀ t, 24 ≤ t → t ≤ (∑ d ∈ divs54621.toFinset, d) - 24 →
      ∃ T ⊆ divs54621.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t ht1 (by rw [h0_sum] at ht2; omega)
  obtain ⟨A19, hA19_dvd, hA19_sum, hA19_cov⟩ :=
    cover_mul_prime_pow_sym (M := 54621) (L := 24) (q := 19) (by omega) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; omega) (by rw [h0_sum]; omega) h0_cov24 e19
  rw [h0_sum] at hA19_sum
  have hM19_le_2SA19 : 54621 * 19 ^ e19 ≤ 2 * (∑ d ∈ A19, d) := by
    have h1 := Nat.mul_le_mul_left (19 ^ e19) (by decide : 54621 ≤ 2 * 43619)
    have h2 := Nat.mul_le_mul_left 2 hA19_sum
    calc 54621 * 19 ^ e19 = 19 ^ e19 * 54621 := by ring
      _ ≤ 19 ^ e19 * (2 * 43619) := h1
      _ = 2 * (19 ^ e19 * 43619) := by ring
      _ ≤ 2 * (∑ d ∈ A19, d) := h2
  have hSA19_ge : 43619 * 19 ≤ ∑ d ∈ A19, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 43619 h19g) hA19_sum
  have hcop29 : Nat.Coprime 29 (54621 * 19 ^ e19) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e19 (by decide))
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_prime_pow_sym (M := 54621 * 19 ^ e19) (L := 24) (q := 29) (by omega) (by norm_num) hcop29
      hA19_dvd (by omega) (by omega) hA19_cov e29
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have h1 := Nat.mul_le_mul_left (29 ^ e29) hM19_le_2SA19
    have h2 := Nat.mul_le_mul_left 2 hAB_sum0
    calc B = 29 ^ e29 * (54621 * 19 ^ e19) := by dsimp only [B]; ring
      _ ≤ 29 ^ e29 * (2 * (∑ d ∈ A19, d)) := h1
      _ = 2 * (29 ^ e29 * (∑ d ∈ A19, d)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := h2
  -- Step 4: Lift across p1^a1..p5^a5
  have hcopB : ∀ {p : ℕ}, p.Prime → 83 ≤ p → Nat.Coprime p B := by
    intro p hp h83
    have hne : ∀ q : ℕ, q.Prime → q < 83 → Nat.Coprime p q := fun q hq hq83 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h54621 : (54621 : ℕ) = 3 ^ 3 * 7 * 17 ^ 2 := by norm_num
    rw [h54621]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 3 (hne 3 (by norm_num) (by omega)))
            (hne 7 (by norm_num) (by omega)))
          (Nat.Coprime.pow_right 2 (hne 17 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e19 (hne 19 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e29 (hne 29 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 24) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_83)
      hAB_dvd0 (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 30096171 * 83 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 24) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 30096171 * 83 * 89 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 24) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 30096171 * 83 * 89 * 97 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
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
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 24) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd (by omega) (by omega) hA3_cov a4
  have hM4_le_2SA4 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hM4_ge : 30096171 * 83 * 89 * 97 * 101 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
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
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 24) (q := p5)
      (by omega) hp5_p hcop5 hA4_dvd (by omega) (by omega) hA4_cov a5
  have hn_le_2SA5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    have h1 := Nat.mul_le_mul_left (p5 ^ a5) hM4_le_2SA4
    have h2 := Nat.mul_le_mul_left 2 hA5_sum
    calc n = p5 ^ a5 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n]; ring
      _ ≤ p5 ^ a5 * (2 * (∑ d ∈ A4, d)) := h1
      _ = 2 * (p5 ^ a5 * (∑ d ∈ A4, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A5, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 30096171 * 83 * 89 * 97 * 101 * 103)
    (Nat.mul_le_mul hM4_ge hp5g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA5_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Explicit pairs (`10, 18, 22`), AM-GM, and `(1, 1)` / `(1, 2)` certificates -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private lemma close_10_18_22 {n Δ : ℕ} (hn_pos : 0 < n) (h54621 : 54621 ∣ n) (h54621_lt : 54621 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ_in : Δ = 10 ∨ Δ = 18 ∨ Δ = 22) :
    n.Pseudoperfect := by
  have hpd : ∀ d : ℕ, d ∣ 54621 → d < 54621 → d ∈ n.properDivisors := fun d hd1 hd2 =>
    Nat.mem_properDivisors.mpr ⟨dvd_trans hd1 h54621, lt_trans hd2 h54621_lt⟩
  rcases hΔ_in with rfl | rfl | rfl
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 9} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 17} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 21} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)

private def checkPrefix (e19 e29 : ℕ) : Bool :=
  let B := 54621 * 19 ^ e19 * 29 ^ e29
  let sB := 98240 * sigmaPE 19 e19 * sigmaPE 29 e29
  decide (LIMIT ≤ B * 83 * 89 * 97 * 101 * 103) ||
  (sB % 9 == 0) ||
  decide (83 * B11 ≤ B) ||
  ((e19 == 1) && (e29 == 1)) ||
  ((e19 == 1) && (e29 == 2))

private lemma all_9_checked :
    ([1, 2, 3].all fun e19 =>
     [1, 2, 3].all fun e29 => checkPrefix e19 e29) = true := by decide +kernel

private def smallPrimes73 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def okCand11 (p : ℕ) : Bool :=
  smallPrimes73.all (fun q => p % q != 0) &&
  ((p + 1) % 3 != 0) && ((p + 1) % 7 != 0) && ((p + 1) % 17 != 0) &&
  ((p + 1) % 19 != 0) && ((p + 1) % 29 != 0)

private def okCand12 (p : ℕ) : Bool :=
  smallPrimes73.all (fun q => p % q != 0) &&
  ((p + 1) % 9 != 0) && ((p + 1) % 17 != 0) &&
  ((p + 1) % 19 != 0) && ((p + 1) % 29 != 0)

private def cands11P1 : List ℕ :=
[103, 109, 127, 157, 163, 193, 199, 211, 229]

private def cands11P2 : List ℕ :=
[103, 109, 127, 157, 163, 193, 199, 211, 229, 241, 277, 283, 313, 331, 337]

private def cands11P3 : List ℕ :=
[103, 109, 127, 157, 163, 193, 199, 211, 229, 241, 277, 283, 313, 331, 337,
  367, 397, 409, 421, 439, 457, 487, 499, 523, 541, 547, 571, 613, 619, 631,
  661, 673, 691, 709, 733, 739, 751, 757, 787, 823, 829, 859, 877, 907, 919,
  967, 991, 997, 1009, 1033, 1039, 1051, 1069, 1093, 1117, 1123, 1129, 1153, 1171, 1201,
  1213, 1237, 1249, 1279, 1297, 1303, 1321, 1327, 1381]

private def cands11P4 : List ℕ :=
[103, 109, 127, 157, 163, 193, 199, 211, 229, 241, 277, 283, 313, 331, 337,
  367, 397, 409, 421, 439, 457, 487, 499, 523, 541, 547, 571, 613, 619, 631,
  661, 673, 691, 709, 733, 739, 751, 757, 787, 823, 829, 859, 877, 907, 919,
  967, 991, 997, 1009, 1033, 1039, 1051, 1069, 1093, 1117, 1123, 1129, 1153, 1171, 1201,
  1213, 1237, 1249, 1279, 1297, 1303, 1321, 1327, 1381, 1423, 1429, 1447, 1453, 1459, 1471,
  1489, 1531, 1543, 1549, 1579, 1621, 1627, 1657, 1663, 1669, 1723, 1741, 1753, 1759, 1783,
  1789, 1831, 1867, 1873, 1879, 1933, 1951, 1993, 1999, 2011, 2017, 2053, 2083, 2131, 2137,
  2143, 2161, 2179, 2221, 2251, 2269, 2287, 2293, 2341, 2347, 2371, 2383, 2389, 2437, 2467,
  2473, 2503, 2521, 2539, 2557, 2593, 2647, 2671, 2677, 2683, 2689, 2707, 2713, 2731, 2749,
  2767, 2791, 2797, 2803, 2833, 2851, 2857, 2917, 2971, 3019, 3049, 3061, 3067, 3109, 3169,
  3181, 3187, 3217, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3361, 3391, 3463, 3469, 3511,
  3517, 3529, 3547, 3559, 3607, 3613, 3631, 3643, 3673, 3691, 3697, 3727, 3733, 3823, 3847,
  3853, 3889, 3907, 3931, 3967, 4021, 4051, 4057, 4093, 4099, 4111, 4153, 4159, 4177, 4201,
  4219, 4231, 4243, 4261, 4273, 4327, 4357, 4363, 4441, 4447, 4513, 4519, 4561, 4567, 4603,
  4621, 4651, 4663, 4723, 4729, 4783, 4789]

private def cands12P1 : List ℕ :=
[83, 97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 167, 181, 191, 193,
  199, 211, 223, 229, 239, 241]

private def cands12P2 : List ℕ :=
[83, 97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 167, 181, 191, 193,
  199, 211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337]

private def cands12P3 : List ℕ :=
[83, 97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 167, 181, 191, 193,
  199, 211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 349, 353, 367, 383, 389, 397, 401, 409, 419, 421, 433, 439,
  443, 457, 461, 479, 487, 491, 499]

private def cands12P4 : List ℕ :=
[83, 97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 167, 181, 191, 193,
  199, 211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 349, 353, 367, 383, 389, 397, 401, 409, 419, 421, 433, 439,
  443, 457, 461, 479, 487, 491, 499, 523, 541, 547, 563, 571, 587, 599, 601,
  613, 617, 619, 631, 641, 643, 653, 659, 661, 673, 677, 691, 709, 727, 733,
  739, 743, 751, 757, 761, 769, 787, 821, 823, 829, 839, 853, 857, 859, 877,
  887, 907, 919, 929, 937, 941, 947, 967, 977, 983, 991, 997, 1009, 1013, 1021,
  1031, 1033, 1039, 1049, 1051, 1069, 1091, 1093, 1103, 1109, 1117, 1123, 1129, 1153, 1163,
  1171]

private lemma cands11P4_complete_bool :
    ((List.range 4827).all fun p =>
      if 83 ≤ p && okCand11 p then cands11P4.contains p else true) = true := by decide +kernel

private lemma cands11P1_complete_bool :
    (cands11P4.all fun p => if p ≤ 238 then cands11P1.contains p else true) = true := by decide +kernel

private lemma cands11P2_complete_bool :
    (cands11P4.all fun p => if p ≤ 353 then cands11P2.contains p else true) = true := by decide +kernel

private lemma cands11P3_complete_bool :
    (cands11P4.all fun p => if p ≤ 1386 then cands11P3.contains p else true) = true := by decide +kernel

private lemma cands11P4_min1 : (cands11P4.all fun p => decide (103 ≤ p)) = true := by decide +kernel
private lemma cands11P4_min2 : (cands11P4.all fun p => if 103 < p then decide (109 ≤ p) else true) = true := by decide +kernel
private lemma cands11P4_min3 : (cands11P4.all fun p => if 109 < p then decide (127 ≤ p) else true) = true := by decide +kernel

private lemma cands12P4_complete_bool :
    ((List.range 1176).all fun p =>
      if 83 ≤ p && okCand12 p then cands12P4.contains p else true) = true := by decide +kernel

private lemma cands12P1_complete_bool :
    (cands12P4.all fun p => if p ≤ 251 then cands12P1.contains p else true) = true := by decide +kernel

private lemma cands12P2_complete_bool :
    (cands12P4.all fun p => if p ≤ 342 then cands12P2.contains p else true) = true := by decide +kernel

private lemma cands12P3_complete_bool :
    (cands12P4.all fun p => if p ≤ 522 then cands12P3.contains p else true) = true := by decide +kernel

private lemma cands12P4_min2 : (cands12P4.all fun p => if 83 < p then decide (97 ≤ p) else true) = true := by decide +kernel
private lemma cands12P4_min3 : (cands12P4.all fun p => if 97 < p then decide (103 ≤ p) else true) = true := by decide +kernel

private lemma mem_cands11P4 {p : ℕ} (hlo : 83 ≤ p) (hhi : p ≤ 4826) (hok : okCand11 p = true) : p ∈ cands11P4 := by
  have hall := cands11P4_complete_bool; rw [List.all_eq_true] at hall
  have hmem := hall p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true hlo, hok, Bool.and_self, ↓reduceIte] at hmem
  exact List.contains_iff_mem.mp hmem

private lemma mem_cands11P1 {p : ℕ} (hp4 : p ∈ cands11P4) (hhi : p ≤ 238) : p ∈ cands11P1 := by
  have hall := cands11P1_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private lemma mem_cands11P2 {p : ℕ} (hp4 : p ∈ cands11P4) (hhi : p ≤ 353) : p ∈ cands11P2 := by
  have hall := cands11P2_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private lemma mem_cands11P3 {p : ℕ} (hp4 : p ∈ cands11P4) (hhi : p ≤ 1386) : p ∈ cands11P3 := by
  have hall := cands11P3_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private lemma mem_cands12P4 {p : ℕ} (hlo : 83 ≤ p) (hhi : p ≤ 1175) (hok : okCand12 p = true) : p ∈ cands12P4 := by
  have hall := cands12P4_complete_bool; rw [List.all_eq_true] at hall
  have hmem := hall p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true hlo, hok, Bool.and_self, ↓reduceIte] at hmem
  exact List.contains_iff_mem.mp hmem

private lemma mem_cands12P1 {p : ℕ} (hp4 : p ∈ cands12P4) (hhi : p ≤ 251) : p ∈ cands12P1 := by
  have hall := cands12P1_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private lemma mem_cands12P2 {p : ℕ} (hp4 : p ∈ cands12P4) (hhi : p ≤ 342) : p ∈ cands12P2 := by
  have hall := cands12P2_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private lemma mem_cands12P3 {p : ℕ} (hp4 : p ∈ cands12P4) (hhi : p ≤ 522) : p ∈ cands12P3 := by
  have hall := cands12P3_complete_bool; rw [List.all_eq_true] at hall
  have h := hall p hp4; simp only [hhi, ↓reduceIte] at h; exact List.contains_iff_mem.mp h

private def checkP4Item11 (M3 sM3 p3 hi4 p4 : ℕ) : Bool :=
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
  cands11P1.all fun p1 =>
    let M1 := B11 * p1
    let sM1 := sB11 * (p1 + 1)
    cands11P2.all fun p2 =>
      if p2 ≤ p1 then true
      else
        let M2 := M1 * p2
        let sM2 := sM1 * (p2 + 1)
        if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true
        else
          cands11P3.all fun p3 =>
            if p3 ≤ p2 then true
            else
              let M3 := M2 * p3
              let sM3 := sM2 * (p3 + 1)
              if 2 * M3 ≤ sM3 then true
              else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true
              else
                let hi4 := (3 * sM3) / (2 * M3 - sM3)
                cands11P4.all fun p4 => checkP4Item11 M3 sM3 p3 hi4 p4

private lemma checkAll11_ok : checkAll11 = true := by decide +kernel

private def checkDelta12 (M4 sM4 p4 δ : ℕ) : Bool :=
  let denom := 2 * M4 - sM4
  let num := sM4 - δ
  if num % denom != 0 then true
  else
    let p5 := num / denom
    decide (p5 < p4 + 2) || decide (LIMIT ≤ M4 * p5)

private def badMod12 (s : ℕ) : Bool :=
  (s % 9 == 0) || ((s % 3 == 0) && (s % 7 == 0))

private def checkP4Item12 (M3 sM3 p3 hi4 p4 : ℕ) : Bool :=
  if p4 ≤ p3 || hi4 < p4 then true
  else
    let sM4 := sM3 * (p4 + 1)
    if badMod12 sM4 then true
    else
      let M4 := M3 * p4
      if LIMIT ≤ M4 * (p4 + 2) then true
      else if 2 * M4 ≤ sM4 then true
      else if sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2) then true
      else
        checkDelta12 M4 sM4 p4 2 && checkDelta12 M4 sM4 p4 6 && checkDelta12 M4 sM4 p4 14

private def checkAll12 : Bool :=
  cands12P1.all fun p1 =>
    let M1 := B12 * p1
    let sM1 := sB12 * (p1 + 1)
    if badMod12 sM1 then true
    else
      cands12P2.all fun p2 =>
        if p2 ≤ p1 then true
        else
          let sM2 := sM1 * (p2 + 1)
          if badMod12 sM2 then true
          else
            let M2 := M1 * p2
            if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
            else if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true
            else
              cands12P3.all fun p3 =>
                if p3 ≤ p2 then true
                else
                  let sM3 := sM2 * (p3 + 1)
                  if badMod12 sM3 then true
                  else
                    let M3 := M2 * p3
                    if LIMIT ≤ M3 * (p3 + 2) * (p3 + 4) then true
                    else if 2 * M3 ≤ sM3 then true
                    else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true
                    else
                      let hi4 := min ((3 * sM3) / (2 * M3 - sM3)) (Nat.sqrt (LIMIT / M3))
                      cands12P4.all fun p4 => checkP4Item12 M3 sM3 p3 hi4 p4

private lemma checkAll12_ok : checkAll12 = true := by decide +kernel

private lemma ratio_succ_le {a b : ℕ} (hab : a ≤ b) :
    (b + 1) * a ≤ b * (a + 1) := by
  calc (b + 1) * a = b * a + a := by ring
    _ ≤ b * a + b := by omega
    _ = b * (a + 1) := by ring

private lemma smallPrimes73_ok {p : ℕ} (hp83 : 83 ≤ p) (hp_pr : p.Prime) :
    smallPrimes73.all (fun q => p % q != 0) = true := by
  rw [List.all_eq_true]
  intro q hq
  have hq_pr : q.Prime ∧ q < 83 := by
    have hchk : smallPrimes73.all (fun r => decide (r.Prime) && decide (r < 83)) = true := by decide
    rw [List.all_eq_true] at hchk
    have h := hchk q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hndvd : ¬ q ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hq_pr.1 hp_pr).mp hd; omega
  simp only [bne_iff_ne, ne_eq]
  intro h0
  exact hndvd (Nat.dvd_of_mod_eq_zero h0)

private lemma hi4_ab_bound {M3 sM3 p4 : ℕ} (hspos : 0 < sM3) (hdef : sM3 < 2 * M3)
    (hab : 2 * (M3 * p4) * (p4 + 2) < sM3 * (p4 + 1) * (p4 + 3)) :
    p4 ≤ (3 * sM3) / (2 * M3 - sM3) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * M3 - sM3)]
  have hd3 : (2 * M3 - sM3) + sM3 = 2 * M3 := by omega
  have hlt1 : (2 * M3 - sM3) * p4 * (p4 + 2) < sM3 * (2 * p4 + 3) := by
    have hL : 2 * (M3 * p4) * (p4 + 2) = (2 * M3 - sM3) * p4 * (p4 + 2) + sM3 * p4 * (p4 + 2) := by
      calc 2 * (M3 * p4) * (p4 + 2) = (2 * M3) * p4 * (p4 + 2) := by ring
        _ = ((2 * M3 - sM3) + sM3) * p4 * (p4 + 2) := by rw [hd3]
        _ = (2 * M3 - sM3) * p4 * (p4 + 2) + sM3 * p4 * (p4 + 2) := by ring
    have hR : sM3 * (p4 + 1) * (p4 + 3) = sM3 * p4 * (p4 + 2) + sM3 * (2 * p4 + 3) := by ring
    rw [hL, hR] at hab; omega
  have hlt2 : sM3 * (2 * p4 + 3) < 3 * sM3 * (p4 + 2) := by
    have : 2 * p4 + 3 < 3 * (p4 + 2) := by omega
    calc sM3 * (2 * p4 + 3) < sM3 * (3 * (p4 + 2)) := Nat.mul_lt_mul_of_pos_left this hspos
      _ = 3 * sM3 * (p4 + 2) := by ring
  have hlt3 : ((2 * M3 - sM3) * p4) * (p4 + 2) < (3 * sM3) * (p4 + 2) := lt_trans hlt1 hlt2
  have := Nat.lt_of_mul_lt_mul_right hlt3
  rw [mul_comm]; omega

private lemma close_11_a1 {p1 p2 p3 p4 p5 : ℕ}
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime)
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
  have hok_of_factor : ∀ p : ℕ, 83 ≤ p → p.Prime →
      sB11 * (p + 1) ∣ sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
      okCand11 p = true := by
    intro p hp83 hp_pr hfac
    have hsp := smallPrimes73_ok hp83 hp_pr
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
    simp only [okCand11, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨hsp, hbad3⟩, hbad 7 (by decide) (by decide)⟩, hbad 17 (by decide) (by decide)⟩,
      hbad 19 (by decide) (by decide)⟩, hbad 29 (by decide) (by decide)⟩
  have hok1 : okCand11 p1 = true := hok_of_factor p1 hp1_83 hp1_p ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok2 : okCand11 p2 = true := hok_of_factor p2 (by omega) hp2_p ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok3 : okCand11 p3 = true := hok_of_factor p3 (by omega) hp3_p ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok4 : okCand11 p4 = true := hok_of_factor p4 (by omega) hp4_p ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩
  -- Static bound 1: p1 ≤ 238
  have hp1_le : p1 ≤ 238 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 239) (b := p1) (by omega)
    have h2 := ratio_succ_le (a := 239) (b := p2) (by omega)
    have h3 := ratio_succ_le (a := 239) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 239) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 239) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 240 ^ 5 ≤ 2 * B11 * 239 ^ 5 := by decide
    have hA : (239 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (239 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (239 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (239 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (239 ^ 5) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 239 * ((p2 + 1) * 239) * ((p3 + 1) * 239) * ((p4 + 1) * 239) * ((p5 + 1) * 239)) := by ring
        _ ≤ sB11 * (p1 * 240 * (p2 * 240) * (p3 * 240) * (p4 * 240) * (p5 * 240)) := hm1
        _ = (sB11 * 240 ^ 5) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 239 ^ 5) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (239 ^ 5) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp1_m4 : p1 ∈ cands11P4 := mem_cands11P4 hp1_83 (by omega) hok1
  have hp1_m1 : p1 ∈ cands11P1 := mem_cands11P1 hp1_m4 hp1_le
  have hp1_103 : 103 ≤ p1 := by
    have h := cands11P4_min1; rw [List.all_eq_true] at h
    exact of_decide_eq_true (h p1 hp1_m4)
  -- Static bound 2: p2 ≤ 353
  have hp2_le : p2 ≤ 353 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 103) (b := p1) hp1_103
    have h2 := ratio_succ_le (a := 354) (b := p2) (by omega)
    have h3 := ratio_succ_le (a := 354) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 354) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 354) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 104 * 355 ^ 4 ≤ 2 * B11 * 103 * 354 ^ 4 := by decide
    have hA : (103 * 354 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (103 * 354 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (103 * 354 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (103 * 354 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (103 * 354 ^ 4) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 103 * ((p2 + 1) * 354) * ((p3 + 1) * 354) * ((p4 + 1) * 354) * ((p5 + 1) * 354)) := by ring
        _ ≤ sB11 * (p1 * 104 * (p2 * 355) * (p3 * 355) * (p4 * 355) * (p5 * 355)) := hm1
        _ = (sB11 * 104 * 355 ^ 4) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 103 * 354 ^ 4) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (103 * 354 ^ 4) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp2_m4 : p2 ∈ cands11P4 := mem_cands11P4 (by omega) (by omega) hok2
  have hp2_m2 : p2 ∈ cands11P2 := mem_cands11P2 hp2_m4 hp2_le
  have hp2_109 : 109 ≤ p2 := by
    have h := cands11P4_min2; rw [List.all_eq_true] at h
    have hp := h p2 hp2_m4
    simp only [show 103 < p2 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 3: p3 ≤ 1386
  have hp3_le : p3 ≤ 1386 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 103) (b := p1) hp1_103
    have h2 := ratio_succ_le (a := 109) (b := p2) hp2_109
    have h3 := ratio_succ_le (a := 1387) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 1387) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 1387) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB11 * 104 * 110 * 1388 ^ 3 ≤ 2 * B11 * 103 * 109 * 1387 ^ 3 := by decide
    have hA : (103 * 109 * 1387 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) <
        (103 * 109 * 1387 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (103 * 109 * 1387 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (103 * 109 * 1387 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB11 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (103 * 109 * 1387 ^ 3) * (sB11 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB11 * ((p1 + 1) * 103 * ((p2 + 1) * 109) * ((p3 + 1) * 1387) * ((p4 + 1) * 1387) * ((p5 + 1) * 1387)) := by ring
        _ ≤ sB11 * (p1 * 104 * (p2 * 110) * (p3 * 1388) * (p4 * 1388) * (p5 * 1388)) := hm1
        _ = (sB11 * 104 * 110 * 1388 ^ 3) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B11 * 103 * 109 * 1387 ^ 3) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (103 * 109 * 1387 ^ 3) * (2 * (B11 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp3_m4 : p3 ∈ cands11P4 := mem_cands11P4 (by omega) (by omega) hok3
  have hp3_m3 : p3 ∈ cands11P3 := mem_cands11P3 hp3_m4 hp3_le
  have hp3_127 : 127 ≤ p3 := by
    have h := cands11P4_min3; rw [List.all_eq_true] at h
    have hp := h p3 hp3_m4
    simp only [show 109 < p3 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 4: p4 ≤ 4826 from pure size
  have hp4_le : p4 ≤ 4826 := by
    by_contra hgt
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B11 hp1_103) hp2_109) hp3_127) (by omega : 4827 ≤ p4)) (by omega : 4829 ≤ p5)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B11 * 103 * 109 * 127 * 4827 * 4829) hmul) hn_lt
  have hp4_m4 : p4 ∈ cands11P4 := mem_cands11P4 (by omega) hp4_le hok4
  set M2 := B11 * p1 * p2
  set sM2 := sB11 * (p1 + 1) * (p2 + 1)
  have hM2_ab : 2 * M2 * p2 ^ 3 < sM2 * (p2 + 1) ^ 3 := by
    have h3 := ratio_succ_le (a := p2) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := p2) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := p2) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hA : (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) < (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤ (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      have hm := Nat.mul_le_mul_left sM2 hprod
      calc (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sM2 * ((p3 + 1) * p2 * ((p4 + 1) * p2) * ((p5 + 1) * p2)) := by ring
        _ ≤ sM2 * (p3 * (p2 + 1) * (p4 * (p2 + 1)) * (p5 * (p2 + 1))) := hm
        _ = (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by ring
    have hlt : (2 * M2 * p2 ^ 3) * (p3 * p4 * p5) < (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      calc (2 * M2 * p2 ^ 3) * (p3 * p4 * p5) = (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) := by ring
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
      calc (2 * M3 * p3 ^ 2) * (p4 * p5) = (p3 ^ 2) * (2 * (M3 * p4 * p5)) := by ring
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
      calc (p4 + 2) * (sM4 * (p5 + 1)) = sM4 * ((p5 + 1) * (p4 + 2)) := by ring
        _ ≤ sM4 * (p5 * (p4 + 3)) := hm
        _ = (sM4 * (p4 + 3)) * p5 := by ring
    have hlt : (2 * M4 * (p4 + 2)) * p5 < (sM4 * (p4 + 3)) * p5 := by
      calc (2 * M4 * (p4 + 2)) * p5 = (p4 + 2) * (2 * (M4 * p5)) := by ring
        _ < (p4 + 2) * (sM4 * (p5 + 1)) := hA
        _ ≤ (sM4 * (p4 + 3)) * p5 := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hp4_hi4 : p4 ≤ (3 * sM3) / (2 * M3 - sM3) :=
    hi4_ab_bound (by dsimp only [sM3, sM2, sB11]; positivity) hM3_def hM4_ab
  have hM4_lim : M4 * (p4 + 2) < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp45) hn_lt
  -- Apply checkAll11_ok
  have hchk := checkAll11_ok
  unfold checkAll11 at hchk; rw [List.all_eq_true] at hchk
  have h1 := hchk p1 hp1_m1; rw [List.all_eq_true] at h1
  have h2 := h1 p2 hp2_m2
  have h2a : ¬ (p2 ≤ p1) := by omega
  have h2b : ¬ (sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3) := not_le_of_gt hM2_ab
  simp only [h2a, ↓reduceIte] at h2
  change (if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true else _) = true at h2
  simp only [h2b, ↓reduceIte] at h2; rw [List.all_eq_true] at h2
  have h3 := h2 p3 hp3_m3
  have h3a : ¬ (p3 ≤ p2) := by omega
  have h3b : ¬ (2 * M3 ≤ sM3) := not_le_of_gt hM3_def
  have h3c : ¬ (sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2) := not_le_of_gt hM3_ab
  simp only [h3a, ↓reduceIte] at h3
  change (if 2 * M3 ≤ sM3 then true else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true else _) = true at h3
  simp only [h3b, h3c, ↓reduceIte] at h3; rw [List.all_eq_true] at h3
  have h4 := h3 p4 hp4_m4
  change checkP4Item11 M3 sM3 p3 ((3 * sM3) / (2 * M3 - sM3)) p4 = true at h4
  unfold checkP4Item11 at h4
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
  have hmod0 : (sM4 - 6) % (2 * M4 - sM4) = 0 := by rw [← hp5_eq]; exact Nat.mul_mod_right _ p5
  have hdiv_eq : (sM4 - 6) / (2 * M4 - sM4) = p5 := by rw [← hp5_eq]; exact Nat.mul_div_right p5 hden_pos
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv_eq,
    Bool.or_eq_true, decide_eq_true_eq] at h4
  rcases h4 with hlt | hge
  · omega
  · exact not_lt_of_ge hge hn_lt

private lemma close_12_a1 {p1 p2 p3 p4 p5 Δ : ℕ}
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime)
    (hp45 : p4 + 2 ≤ p5)
    (hn_lt : B12 * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hDelta : sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B12 * p1 * p2 * p3 * p4 * p5) + Δ)
    (hΔ_in : Δ = 2 ∨ Δ = 6 ∨ Δ = 14)
    (hM3_def : sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B12 * p1 * p2 * p3))
    (hM4_def : sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B12 * p1 * p2 * p3 * p4)) :
    False := by
  have hAb : 2 * (B12 * p1 * p2 * p3 * p4 * p5) <
      sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by omega
  have hnot_bad_sig : ∀ d : ℕ, d ∣ B12 → (¬ d ∣ 2 ∧ ¬ d ∣ 6 ∧ ¬ d ∣ 14) →
      ¬ d ∣ sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    intro d hdB ⟨hn2, hn6, hn14⟩ hds
    have hdn : d ∣ B12 * p1 * p2 * p3 * p4 * p5 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdB _) _) _) _) _
    have hdΔ : d ∣ Δ := dvd_delta_of_dvd hDelta hdn hds
    rcases hΔ_in with rfl | rfl | rfl
    · exact hn2 hdΔ
    · exact hn6 hdΔ
    · exact hn14 hdΔ
  have hnot_badMod : ∀ s : ℕ, s ∣ sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
      badMod12 s = false := by
    intro s hs
    cases h : badMod12 s
    · rfl
    · exfalso
      unfold badMod12 at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h9 | ⟨h3, h7⟩
      · exact hnot_bad_sig 9 (by decide) (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h9) hs)
      · have h21 : 21 ∣ s := by
          have : Nat.Coprime 3 7 := by decide
          exact this.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h7)
        exact hnot_bad_sig 21 (by decide) (by decide) (dvd_trans h21 hs)
  have hok_of_factor : ∀ p : ℕ, 83 ≤ p → p.Prime →
      (p + 1) ∣ sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
      okCand12 p = true := by
    intro p hp83 hp_pr hfac
    have hsp := smallPrimes73_ok hp83 hp_pr
    have hbad : ∀ d : ℕ, d ∣ B12 → (¬ d ∣ 2 ∧ ¬ d ∣ 6 ∧ ¬ d ∣ 14) → (p + 1) % d ≠ 0 := fun d hdB hnd h0 =>
      hnot_bad_sig d hdB hnd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hfac)
    simp only [okCand12, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨hsp, hbad 9 (by decide) (by decide)⟩, hbad 17 (by decide) (by decide)⟩,
      hbad 19 (by decide) (by decide)⟩, hbad 29 (by decide) (by decide)⟩
  have hok1 : okCand12 p1 = true := hok_of_factor p1 hp1_83 hp1_p ⟨sB12 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok2 : okCand12 p2 = true := hok_of_factor p2 (by omega) hp2_p ⟨sB12 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok3 : okCand12 p3 = true := hok_of_factor p3 (by omega) hp3_p ⟨sB12 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hok4 : okCand12 p4 = true := hok_of_factor p4 (by omega) hp4_p ⟨sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩
  -- Static bound 1: p1 ≤ 251 (abundancy)
  have hp1_le : p1 ≤ 251 := by
    by_contra hgt
    have h1 := ratio_succ_le (a := 252) (b := p1) (by omega)
    have h2 := ratio_succ_le (a := 252) (b := p2) (by omega)
    have h3 := ratio_succ_le (a := 252) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := 252) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := 252) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hconst : sB12 * 253 ^ 5 ≤ 2 * B12 * 252 ^ 5 := by decide
    have hA : (252 ^ 5) * (2 * (B12 * p1 * p2 * p3 * p4 * p5)) <
        (252 ^ 5) * (sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (252 ^ 5) * (sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (252 ^ 5) * (2 * (B12 * p1 * p2 * p3 * p4 * p5)) := by
      have hm1 := Nat.mul_le_mul_left sB12 hprod
      have hm2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
      calc (252 ^ 5) * (sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB12 * ((p1 + 1) * 252 * ((p2 + 1) * 252) * ((p3 + 1) * 252) * ((p4 + 1) * 252) * ((p5 + 1) * 252)) := by ring
        _ ≤ sB12 * (p1 * 253 * (p2 * 253) * (p3 * 253) * (p4 * 253) * (p5 * 253)) := hm1
        _ = (sB12 * 253 ^ 5) * (p1 * p2 * p3 * p4 * p5) := by ring
        _ ≤ (2 * B12 * 252 ^ 5) * (p1 * p2 * p3 * p4 * p5) := hm2
        _ = (252 ^ 5) * (2 * (B12 * p1 * p2 * p3 * p4 * p5)) := by ring
    exact not_lt_of_ge hB hA
  have hp1_m4 : p1 ∈ cands12P4 := mem_cands12P4 hp1_83 (by omega) hok1
  have hp1_m1 : p1 ∈ cands12P1 := mem_cands12P1 hp1_m4 hp1_le
  -- Static bound 2: p2 ≤ 342 (pure size from p1 ≥ 83)
  have hp2_le : p2 ≤ 342 := by
    by_contra hgt
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B12 hp1_83) (by omega : 343 ≤ p2)) (by omega : 343 ≤ p3)) (by omega : 343 ≤ p4)) (by omega : 343 ≤ p5)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B12 * 83 * 343 * 343 * 343 * 343) hmul) hn_lt
  have hp2_m4 : p2 ∈ cands12P4 := mem_cands12P4 (by omega) (by omega) hok2
  have hp2_m2 : p2 ∈ cands12P2 := mem_cands12P2 hp2_m4 hp2_le
  have hp2_97 : 97 ≤ p2 := by
    have h := cands12P4_min2; rw [List.all_eq_true] at h
    have hp := h p2 hp2_m4
    simp only [show 83 < p2 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 3: p3 ≤ 522 (pure size from p1 ≥ 83, p2 ≥ 97)
  have hp3_le : p3 ≤ 522 := by
    by_contra hgt
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B12 hp1_83) hp2_97) (by omega : 523 ≤ p3)) (by omega : 523 ≤ p4)) (by omega : 523 ≤ p5)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B12 * 83 * 97 * 523 * 523 * 523) hmul) hn_lt
  have hp3_m4 : p3 ∈ cands12P4 := mem_cands12P4 (by omega) (by omega) hok3
  have hp3_m3 : p3 ∈ cands12P3 := mem_cands12P3 hp3_m4 hp3_le
  have hp3_103 : 103 ≤ p3 := by
    have h := cands12P4_min3; rw [List.all_eq_true] at h
    have hp := h p3 hp3_m4
    simp only [show 97 < p3 by omega, ↓reduceIte] at hp
    exact of_decide_eq_true hp
  -- Static bound 4: p4 ≤ 1175 (pure size from p1 ≥ 83, p2 ≥ 97, p3 ≥ 103)
  have hp4_le : p4 ≤ 1175 := by
    by_contra hgt
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B12 hp1_83) hp2_97) hp3_103) (by omega : 1176 ≤ p4)) (by omega : 1176 ≤ p5)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B12 * 83 * 97 * 103 * 1176 * 1176) hmul) hn_lt
  have hp4_m4 : p4 ∈ cands12P4 := mem_cands12P4 (by omega) hp4_le hok4
  set M1 := B12 * p1
  set sM1 := sB12 * (p1 + 1)
  set M2 := M1 * p2
  set sM2 := sM1 * (p2 + 1)
  set M3 := M2 * p3
  set sM3 := sM2 * (p3 + 1)
  set M4 := M3 * p4
  set sM4 := sM3 * (p4 + 1)
  have hbm1 : badMod12 sM1 = false := hnot_badMod sM1 ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by dsimp only [sM1]; ring⟩
  have hbm2 : badMod12 sM2 = false := hnot_badMod sM2 ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by dsimp only [sM2, sM1]; ring⟩
  have hbm3 : badMod12 sM3 = false := hnot_badMod sM3 ⟨(p4 + 1) * (p5 + 1), by dsimp only [sM3, sM2, sM1]; ring⟩
  have hbm4 : badMod12 sM4 = false := hnot_badMod sM4 ⟨p5 + 1, rfl⟩
  have hM2_lim : M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp23) (by omega : p2 + 4 ≤ p4)) (by omega : p2 + 6 ≤ p5)) hn_lt
  have hM3_lim : M3 * (p3 + 2) * (p3 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M3 hp34) (by omega : p3 + 4 ≤ p5)) hn_lt
  have hM4_lim : M4 * (p4 + 2) < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp45) hn_lt
  have hM2_ab : 2 * M2 * p2 ^ 3 < sM2 * (p2 + 1) ^ 3 := by
    have h3 := ratio_succ_le (a := p2) (b := p3) (by omega)
    have h4 := ratio_succ_le (a := p2) (b := p4) (by omega)
    have h5 := ratio_succ_le (a := p2) (b := p5) (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hA : (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) < (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤ (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      have hm := Nat.mul_le_mul_left sM2 hprod
      calc (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sM2 * ((p3 + 1) * p2 * ((p4 + 1) * p2) * ((p5 + 1) * p2)) := by ring
        _ ≤ sM2 * (p3 * (p2 + 1) * (p4 * (p2 + 1)) * (p5 * (p2 + 1))) := hm
        _ = (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by ring
    have hlt : (2 * M2 * p2 ^ 3) * (p3 * p4 * p5) < (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := by
      calc (2 * M2 * p2 ^ 3) * (p3 * p4 * p5) = (p2 ^ 3) * (2 * (M2 * p3 * p4 * p5)) := by ring
        _ < (p2 ^ 3) * (sM2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) := hA
        _ ≤ (sM2 * (p2 + 1) ^ 3) * (p3 * p4 * p5) := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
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
      calc (2 * M3 * p3 ^ 2) * (p4 * p5) = (p3 ^ 2) * (2 * (M3 * p4 * p5)) := by ring
        _ < (p3 ^ 2) * (sM3 * (p4 + 1) * (p5 + 1)) := hA
        _ ≤ (sM3 * (p3 + 1) ^ 2) * (p4 * p5) := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hM4_ab : 2 * M4 * (p4 + 2) < sM4 * (p4 + 3) := by
    have h5 := ratio_succ_le (a := p4 + 2) (b := p5) hp45
    have hA : (p4 + 2) * (2 * (M4 * p5)) < (p4 + 2) * (sM4 * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (p4 + 2) * (sM4 * (p5 + 1)) ≤ (sM4 * (p4 + 3)) * p5 := by
      have hm := Nat.mul_le_mul_left sM4 h5
      calc (p4 + 2) * (sM4 * (p5 + 1)) = sM4 * ((p5 + 1) * (p4 + 2)) := by ring
        _ ≤ sM4 * (p5 * (p4 + 3)) := hm
        _ = (sM4 * (p4 + 3)) * p5 := by ring
    have hlt : (2 * M4 * (p4 + 2)) * p5 < (sM4 * (p4 + 3)) * p5 := by
      calc (2 * M4 * (p4 + 2)) * p5 = (p4 + 2) * (2 * (M4 * p5)) := by ring
        _ < (p4 + 2) * (sM4 * (p5 + 1)) := hA
        _ ≤ (sM4 * (p4 + 3)) * p5 := hB
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hp4_hi4 : p4 ≤ min ((3 * sM3) / (2 * M3 - sM3)) (Nat.sqrt (LIMIT / M3)) := by
    apply le_min
    · exact hi4_ab_bound (by dsimp only [sM3, sM2, sM1, sB12]; positivity) hM3_def hM4_ab
    · rw [Nat.le_sqrt]
      rw [Nat.le_div_iff_mul_le (by dsimp only [M3, M2, M1, B12]; positivity)]
      have h1 : p4 * p4 * M3 ≤ M4 * (p4 + 2) := by
        dsimp only [M4]
        calc p4 * p4 * M3 = M3 * p4 * p4 := by ring
          _ ≤ M3 * p4 * (p4 + 2) := Nat.mul_le_mul_left _ (by omega)
      exact le_of_lt (lt_of_le_of_lt h1 hM4_lim)
  -- Apply checkAll12_ok
  have hchk := checkAll12_ok
  unfold checkAll12 at hchk; rw [List.all_eq_true] at hchk
  have h1 := hchk p1 hp1_m1
  change (if badMod12 sM1 then true else _) = true at h1
  simp only [hbm1, Bool.false_eq_true, ↓reduceIte] at h1; rw [List.all_eq_true] at h1
  have h2 := h1 p2 hp2_m2
  have h2a : ¬ (p2 ≤ p1) := by omega
  simp only [h2a, ↓reduceIte] at h2
  change (if badMod12 sM2 then true else
    if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true else
    if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true else _) = true at h2
  have h2c : ¬ (LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) := not_le_of_gt hM2_lim
  have h2d : ¬ (sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3) := not_le_of_gt hM2_ab
  simp only [hbm2, Bool.false_eq_true, h2c, h2d, ↓reduceIte] at h2; rw [List.all_eq_true] at h2
  have h3 := h2 p3 hp3_m3
  have h3a : ¬ (p3 ≤ p2) := by omega
  simp only [h3a, ↓reduceIte] at h3
  change (if badMod12 sM3 then true else
    if LIMIT ≤ M3 * (p3 + 2) * (p3 + 4) then true else
    if 2 * M3 ≤ sM3 then true else
    if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true else _) = true at h3
  have h3c : ¬ (LIMIT ≤ M3 * (p3 + 2) * (p3 + 4)) := not_le_of_gt hM3_lim
  have h3d : ¬ (2 * M3 ≤ sM3) := not_le_of_gt hM3_def
  have h3e : ¬ (sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2) := not_le_of_gt hM3_ab
  simp only [hbm3, Bool.false_eq_true, h3c, h3d, h3e, ↓reduceIte] at h3; rw [List.all_eq_true] at h3
  have h4 := h3 p4 hp4_m4
  change checkP4Item12 M3 sM3 p3 (min ((3 * sM3) / (2 * M3 - sM3)) (Nat.sqrt (LIMIT / M3))) p4 = true at h4
  unfold checkP4Item12 at h4
  have h4a : ¬ (p4 ≤ p3) := by omega
  have h4b : ¬ (min ((3 * sM3) / (2 * M3 - sM3)) (Nat.sqrt (LIMIT / M3)) < p4) := not_lt_of_ge hp4_hi4
  simp only [decide_eq_false h4a, decide_eq_false h4b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h4
  change (if badMod12 sM4 then true else
    if LIMIT ≤ M4 * (p4 + 2) then true else
    if 2 * M4 ≤ sM4 then true else
    if sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2) then true else
      checkDelta12 M4 sM4 p4 2 && checkDelta12 M4 sM4 p4 6 && checkDelta12 M4 sM4 p4 14) = true at h4
  have h4c : ¬ (LIMIT ≤ M4 * (p4 + 2)) := not_le_of_gt hM4_lim
  have h4d : ¬ (2 * M4 ≤ sM4) := not_le_of_gt hM4_def
  have h4e : ¬ (sM4 * (p4 + 3) ≤ 2 * M4 * (p4 + 2)) := not_le_of_gt hM4_ab
  simp only [hbm4, Bool.false_eq_true, h4c, h4d, h4e, ↓reduceIte, Bool.and_eq_true] at h4
  rcases h4 with ⟨⟨hd2, hd6⟩, hd14⟩
  have hkill_δ : ∀ δ : ℕ, Δ = δ → checkDelta12 M4 sM4 p4 δ = true → False := by
    intro δ hδ hchk_δ
    subst hδ
    unfold checkDelta12 at hchk_δ
    have hp5_eq : (2 * M4 - sM4) * p5 = sM4 - Δ := by
      have hd4 : (2 * M4 - sM4) + sM4 = 2 * M4 := by omega
      have hmul : 2 * M4 * p5 = (2 * M4 - sM4) * p5 + sM4 * p5 := by
        calc 2 * M4 * p5 = ((2 * M4 - sM4) + sM4) * p5 := by rw [hd4]
          _ = (2 * M4 - sM4) * p5 + sM4 * p5 := by ring
      have hD : sM4 * p5 + sM4 = 2 * M4 * p5 + Δ := by
        have : sM4 * (p5 + 1) = 2 * (M4 * p5) + Δ := hDelta
        linarith
      omega
    have hden_pos : 0 < 2 * M4 - sM4 := by omega
    have hmod0 : (sM4 - Δ) % (2 * M4 - sM4) = 0 := by rw [← hp5_eq]; exact Nat.mul_mod_right _ p5
    have hdiv_eq : (sM4 - Δ) / (2 * M4 - sM4) = p5 := by rw [← hp5_eq]; exact Nat.mul_div_right p5 hden_pos
    simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv_eq,
      Bool.or_eq_true, decide_eq_true_eq] at hchk_δ
    rcases hchk_δ with hlt | hge
    · omega
    · exact not_lt_of_ge hge hn_lt
  rcases hΔ_in with h2 | h6 | h14
  · exact hkill_δ 2 h2 hd2
  · exact hkill_δ 6 h6 hd6
  · exact hkill_δ 14 h14 hd14

private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private lemma def_M3_M4 {e29 Bv sBv p1 p2 p3 p4 p5 : ℕ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 2 ≤ p4) (hp5 : 2 ≤ p5)
    (hBv_pos : 0 < Bv)
    (hBv : 54621 * 19 ^ 1 * 29 ^ e29 = Bv)
    (hsBv : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 17 2 * sigmaPE 19 1 * sigmaPE 29 e29 = sBv)
    (hAllPr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, 1), (29, e29), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)], x.1.Prime)
    (hAllPw : [(3, 3), (7, 1), (17, 2), (19, 1), (29, e29), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)].Pairwise (fun x y => x.1 < y.1))
    (hPrim : ∀ d ∈ (Bv * p1 * p2 * p3 * p4 * p5).properDivisors, d.Deficient) :
    sBv * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (Bv * p1 * p2 * p3) ∧
    sBv * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (Bv * p1 * p2 * p3 * p4) := by
  set L : List (ℕ × ℕ) := [(3, 3), (7, 1), (17, 2), (19, 1), (29, e29), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)]
  have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
  have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
  constructor
  · set L3 : List (ℕ × ℕ) := [(3, 3), (7, 1), (17, 2), (19, 1), (29, e29), (p1, 1), (p2, 1), (p3, 1)]
    have hsub3 : L3.Sublist L := by
      dsimp only [L3, L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))))))
    have hM3_eq : (L3.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = Bv * p1 * p2 * p3 := by
      dsimp only [L3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      rw [← hBv]; ring
    have hsM3 : ∑ d ∈ (Bv * p1 * p2 * p3).divisors, d = sBv * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
      have hs := sum_divisors_eq_prod_sigmaPE L3 (fun x hx => hAllPr x (hsub3.subset hx)) (hAllPw.sublist hsub3)
      rw [hM3_eq] at hs; rw [hs]; dsimp only [L3]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hp1s, hp2s, hp3s, ← hsBv]; ring
    have hM3_pos : 0 < Bv * p1 * p2 * p3 := by positivity
    have hM3_mem : Bv * p1 * p2 * p3 ∈ (Bv * p1 * p2 * p3 * p4 * p5).properDivisors := by
      rw [Nat.mem_properDivisors]
      have hne : Bv * p1 * p2 * p3 * p4 * p5 = Bv * p1 * p2 * p3 * (p4 * p5) := by ring
      refine ⟨⟨p4 * p5, hne⟩, ?_⟩
      have hgt1 : 1 < p4 * p5 := by have := Nat.mul_le_mul hp4 hp5; omega
      rw [hne]; exact lt_mul_of_one_lt_right hM3_pos hgt1
    have hdef := hPrim (Bv * p1 * p2 * p3) hM3_mem; rw [Nat.Deficient] at hdef
    have hsum_split : ∑ d ∈ (Bv * p1 * p2 * p3).divisors, d =
        (∑ d ∈ (Bv * p1 * p2 * p3).properDivisors, d) + Bv * p1 * p2 * p3 := by
      rw [← Nat.insert_self_properDivisors hM3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  · set L4 : List (ℕ × ℕ) := [(3, 3), (7, 1), (17, 2), (19, 1), (29, e29), (p1, 1), (p2, 1), (p3, 1), (p4, 1)]
    have hsub4 : L4.Sublist L := by
      dsimp only [L4, L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons_cons _ (List.nil_sublist _)))))))))
    have hM4_eq : (L4.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = Bv * p1 * p2 * p3 * p4 := by
      dsimp only [L4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      rw [← hBv]; ring
    have hsM4 : ∑ d ∈ (Bv * p1 * p2 * p3 * p4).divisors, d =
        sBv * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      have hs := sum_divisors_eq_prod_sigmaPE L4 (fun x hx => hAllPr x (hsub4.subset hx)) (hAllPw.sublist hsub4)
      rw [hM4_eq] at hs; rw [hs]; dsimp only [L4]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hp1s, hp2s, hp3s, hp4s, ← hsBv]; ring
    have hM4_pos : 0 < Bv * p1 * p2 * p3 * p4 := by positivity
    have hM4_mem : Bv * p1 * p2 * p3 * p4 ∈ (Bv * p1 * p2 * p3 * p4 * p5).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p5, rfl⟩, lt_mul_of_one_lt_right hM4_pos (by omega)⟩
    have hdef := hPrim (Bv * p1 * p2 * p3 * p4) hM4_mem; rw [Nat.Deficient] at hdef
    have hsum_split : ∑ d ∈ (Bv * p1 * p2 * p3 * p4).divisors, d =
        (∑ d ∈ (Bv * p1 * p2 * p3 * p4).properDivisors, d) + Bv * p1 * p2 * p3 * p4 := by
      rw [← Nat.insert_self_properDivisors hM4_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  -- Unpack xs (5 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs7, hxs⟩
  rcases hxs with _ | ⟨hs17, hxs⟩
  rcases hxs with _ | ⟨hs19, hxs⟩
  rcases hxs with _ | ⟨hs29, hxs⟩
  cases hxs
  rename_i x3 x7 x17 x19 x29
  rcases x3 with ⟨p3_, e3⟩; rcases x7 with ⟨p7_, e7⟩; rcases x17 with ⟨p17_, e17⟩
  rcases x19 with ⟨p19_, e19⟩; rcases x29 with ⟨p29_, e29⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 3 := (he3_eq rfl).symm; subst he3
  rcases hs7 with ⟨_, rfl, _, he7_eq⟩; have he7 : e7 = 1 := (he7_eq rfl).symm; subst he7
  rcases hs17 with ⟨_, rfl, _, he17_eq⟩; have he17 : e17 = 2 := (he17_eq rfl).symm; subst he17
  rcases hs19 with ⟨_, rfl, he19, _⟩
  rcases hs29 with ⟨_, rfl, he29, _⟩
  dsimp only at he19 he29
  -- Unpack ys (5 tail primes)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_83, _, hp1_p, hp1_odd, ha1,
    hp12, _, hp2_p, hp2_odd, ha2,
    hp23, _, hp3_p, hp3_odd, ha3,
    hp34, _, hp4_p, hp4_odd, ha4,
    hp45, _, hp5_p, hp5_odd, ha5, _⟩
  have hp2_89 : 89 ≤ p2 := prime_ge_89 (by omega) hp2_p hp2_odd
  have hp3_97 : 97 ≤ p3 := prime_ge_97 (by omega) hp3_p hp3_odd
  have hp4_101 : 101 ≤ p4 := prime_ge_101 (by omega) hp4_p hp4_odd
  have hp5_103 : 103 ≤ p5 := by omega
  -- Normalize n and ∑ d ∈ n.divisors, d
  set L : List (ℕ × ℕ) := [(3, 3), (7, 1), (17, 2), (19, e19), (29, e29), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      54621 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 54621 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d =
      98240 * sigmaPE 19 e19 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have hs := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at hs
    have h98240 : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 17 2 = 98240 := by decide
    rw [hs]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h98240]; ring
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
  -- Case 1: Δ ≥ 24 → Pseudoperfect via certified [24, S - 24] lifting
  by_cases h24 : 24 ≤ Δ
  · exact hNotPP (close_ge24 he19 he29 hp1_83 hp1_p ha1 hp12 hp2_89 hp2_p ha2
      hp23 hp3_97 hp3_p ha3 hp34 hp4_101 hp4_p ha4 hp45 hp5_103 hp5_p ha5 hn_lt hsum_eq hDelta h24)
  -- Case 2: Δ < 24; since 4 ∣ 98240 ∣ σ(n) and Odd n, Δ ∈ {2, 6, 10, 14, 18, 22}
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 98240) _) _) _) _) _) _) _
  have hn_odd : Odd n := by
    dsimp only [n]
    have h54621 : Odd 54621 := ⟨27310, by norm_num⟩
    have h19 : Odd (19 ^ e19) := Odd.pow ⟨9, by norm_num⟩
    have h29 : Odd (29 ^ e29) := Odd.pow ⟨14, by norm_num⟩
    exact ((((((h54621.mul h19).mul h29).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)).mul (hp5_odd.pow)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨q, hq⟩
    rcases hn_odd with ⟨m, hm⟩
    omega
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h29g : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 29) he29
  have hp1g : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 103 ≤ p5 ^ a5 := le_trans hp5_103 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  -- Close Δ ∈ {10, 18, 22} directly via explicit 2-divisor subsets dividing 54,621 ∣ n
  by_cases h101822 : Δ = 10 ∨ Δ = 18 ∨ Δ = 22
  · have h54621_dvd : 54621 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 54621) _) _) _) _) _) _) _
    have h54621_lt : 54621 < n := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) h29g) hp1g) hp2g) hp3g) hp4g) hp5g
      exact lt_of_lt_of_le (by decide : 54621 < 54621 * 19 * 29 * 83 * 89 * 97 * 101 * 103) hmul
    exact hNotPP (close_10_18_22 hn_pos h54621_dvd h54621_lt hDelta h101822)
  have hΔ_2614 : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 := by omega
  -- Size caps on e19, e29
  have he19_le : e19 ≤ 3 := by
    by_contra hgt
    have hpow : 19 ^ 4 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 hpow) h29g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 54621 * 19 ^ 4 * 29 * 83 * 89 * 97 * 101 * 103) h7p) hn_lt
  have he29_le : e29 ≤ 3 := by
    by_contra hgt
    have hpow : 29 ^ 4 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) hpow) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 54621 * 19 * 29 ^ 4 * 83 * 89 * 97 * 101 * 103) h7p) hn_lt
  have hckP : checkPrefix e19 e29 = true := by
    have hall := all_9_checked
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e19 (eq_1_3 he19 he19_le) e29 (eq_1_3 he29 he29_le)
  unfold checkPrefix at hckP
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hckP
  set B := 54621 * 19 ^ e19 * 29 ^ e29
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 29 e29
  have hratio_B : sB11 * B ≤ sB * B11 := by
    have hm19 := sigmaPE_ratio_mono_one (p := 19) he19
    have hm29 := sigmaPE_ratio_mono_one (p := 29) he29
    have hprod := Nat.mul_le_mul hm19 hm29
    have hsc := Nat.mul_le_mul_left (98240 * 54621) hprod
    have hL : sB11 * B = 98240 * 54621 * (20 * 19 ^ e19 * (30 * 29 ^ e29)) := by dsimp only [sB11, B]; ring
    have hR : sB * B11 = 98240 * 54621 * (sigmaPE 19 e19 * 19 * (sigmaPE 29 e29 * 29)) := by dsimp only [sB, B11]; ring
    rw [hL, hR]; exact hsc
  -- Helper: if any a_i ≥ 2 and B11 ≤ B, then 83 * B11 * P5 ≤ n → AM-GM gives 24 ≤ Δ
  have hkill_ge2 : B11 ≤ B → ¬ (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) → False := by
    intro hB_ge11 hnot1
    have hbig : 83 * B11 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
      have hge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 := by omega
      have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
      have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
      have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
      have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
      have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
      have hpow2 : ∀ p a : ℕ, 83 ≤ p → 2 ≤ a → 83 * p ≤ p ^ a := fun p a hp ha => by
        have h1 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
        have h2 : 83 * p ≤ p * p := Nat.mul_le_mul_right p hp
        calc 83 * p ≤ p * p := h2
          _ = p ^ 2 := (sq p).symm
          _ ≤ p ^ a := h1
      change 83 * B11 * (p1 * p2 * p3 * p4 * p5) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
      rcases hge2 with h2 | h2 | h2 | h2 | h2
      · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hB_ge11 (hpow2 p1 a1 hp1_83 h2)) hp2a) hp3a) hp4a) hp5a
        calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = B11 * (83 * p1) * p2 * p3 * p4 * p5 := by ring
          _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
      · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hB_ge11 hp1a) (hpow2 p2 a2 (le_trans (by decide : 83 ≤ 89) hp2_89) h2)) hp3a) hp4a) hp5a
        calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = B11 * p1 * (83 * p2) * p3 * p4 * p5 := by ring
          _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
      · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hB_ge11 hp1a) hp2a) (hpow2 p3 a3 (le_trans (by decide : 83 ≤ 97) hp3_97) h2)) hp4a) hp5a
        calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = B11 * p1 * p2 * (83 * p3) * p4 * p5 := by ring
          _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
      · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hB_ge11 hp1a) hp2a) hp3a) (hpow2 p4 a4 (le_trans (by decide : 83 ≤ 101) hp4_101) h2)) hp5a
        calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = B11 * p1 * p2 * p3 * (83 * p4) * p5 := by ring
          _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
      · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hB_ge11 hp1a) hp2a) hp3a) hp4a) (hpow2 p5 a5 (le_trans (by decide : 83 ≤ 103) hp5_103) h2)
        calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = B11 * p1 * p2 * p3 * p4 * (83 * p5) := by ring
          _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
    exact h24 (amgm5_ge24 (by positivity) ha1 ha2 ha3 ha4 ha5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hratio_B hbig hn_lt hsum_eq hDelta)
  rcases hckP with (((hlim | hmod9) | hbigB) | ⟨he19_1, he29_1⟩) | ⟨he19_1, he29_2⟩
  · have hle : B * 83 * 89 * 97 * 101 * 103 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans hlim hle) hn_lt
  · have hsB_dvd : sB ∣ ∑ d ∈ n.divisors, d := by
      rw [hsum_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl sB) _) _) _) _) _
    have h9n : 9 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 54621) _) _) _) _) _) _) _
    have h9d : 9 ∣ Δ := dvd_delta_of_dvd hDelta h9n (dvd_trans (Nat.dvd_of_mod_eq_zero hmod9) hsB_dvd)
    rcases hΔ_2614 with hEq | hEq | hEq <;> (rw [hEq] at h9d; exact absurd h9d (by decide))
  · have hbig : 83 * B11 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
      have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
      have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
      have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
      have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
      have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbigB hp1a) hp2a) hp3a) hp4a) hp5a
      calc 83 * B11 * (p1 * p2 * p3 * p4 * p5) = 83 * B11 * p1 * p2 * p3 * p4 * p5 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := hm
    exact h24 (amgm5_ge24 (by positivity) ha1 ha2 ha3 ha4 ha5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hratio_B hbig hn_lt hsum_eq hDelta)
  · -- Case (1, 1)
    subst he19_1 he29_1
    have hB_eq : B = B11 := by dsimp only [B, B11]; decide
    have hsB_eq : sB = sB11 := by dsimp only [sB, sB11]; decide
    have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsum_eq]
      have : 3 ∣ sB := by rw [hsB_eq]; decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _
    have h3_n : 3 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 54621) _) _) _) _) _) _) _
    have h3_Δ : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3_n h3_sig
    have hΔ_6 : Δ = 6 := by
      rcases hΔ_2614 with h2 | h6 | h14
      · rw [h2] at h3_Δ; exact absurd h3_Δ (by decide)
      · exact h6
      · rw [h14] at h3_Δ; exact absurd h3_Δ (by decide)
    by_cases ha_all1 : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1
    · rcases ha_all1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hn_B11 : n = B11 * p1 * p2 * p3 * p4 * p5 := by dsimp only [n, B11]; ring
      have hPrim' : ∀ d ∈ (B11 * p1 * p2 * p3 * p4 * p5).properDivisors, d.Deficient := by rwa [← hn_B11]
      obtain ⟨hM3_def, hM4_def⟩ := def_M3_M4 (e29 := 1) (Bv := B11) (sBv := sB11)
        (Nat.lt_of_lt_of_le (by decide) hp1_83) (Nat.lt_of_lt_of_le (by decide) hp2_89)
        (Nat.lt_of_lt_of_le (by decide) hp3_97) (le_trans (by decide) hp4_101) (le_trans (by decide) hp5_103)
        (by decide) (by decide) (by decide) hAllPr hAllPw hPrim'
      have hn_lt' : B11 * p1 * p2 * p3 * p4 * p5 < LIMIT := by rwa [← hn_B11]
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
        rw [← h1, ← hn_B11, hDelta, hΔ_6]
      exact close_11_a1 hp1_83 hp1_p hp12 hp2_p hp23 hp3_p hp34 hp4_p hp45 hn_lt' hDelta' hM3_def hM4_def
    · exact hkill_ge2 (le_of_eq hB_eq.symm) ha_all1
  · -- Case (1, 2)
    subst he19_1 he29_2
    have hB_eq : B = B12 := by dsimp only [B, B12]; decide
    have hsB_eq : sB = sB12 := by dsimp only [sB, sB12]; decide
    by_cases ha_all1 : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1
    · rcases ha_all1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hn_B12 : n = B12 * p1 * p2 * p3 * p4 * p5 := by dsimp only [n, B12]; ring
      have hPrim' : ∀ d ∈ (B12 * p1 * p2 * p3 * p4 * p5).properDivisors, d.Deficient := by rwa [← hn_B12]
      obtain ⟨hM3_def, hM4_def⟩ := def_M3_M4 (e29 := 2) (Bv := B12) (sBv := sB12)
        (Nat.lt_of_lt_of_le (by decide) hp1_83) (Nat.lt_of_lt_of_le (by decide) hp2_89)
        (Nat.lt_of_lt_of_le (by decide) hp3_97) (le_trans (by decide) hp4_101) (le_trans (by decide) hp5_103)
        (by decide) (by decide) (by decide) hAllPr hAllPw hPrim'
      have hn_lt' : B12 * p1 * p2 * p3 * p4 * p5 < LIMIT := by rwa [← hn_B12]
      have hDelta' : sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (B12 * p1 * p2 * p3 * p4 * p5) + Δ := by
        have h1 : ∑ d ∈ n.divisors, d = sB12 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
          rw [hsum_eq]
          have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
          have hp5s : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
          rw [hsB_eq, hp1s, hp2s, hp3s, hp4s, hp5s]
        rw [← h1, ← hn_B12, hDelta]
      exact close_12_a1 hp1_83 hp1_p hp12 hp2_p hp23 hp3_p hp34 hp4_p hp45 hn_lt' hDelta' hΔ_2614 hM3_def hM4_def
    · exact hkill_ge2 (by rw [hB_eq]; decide) ha_all1

end Erdos470Cutoff83H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := Erdos470Cutoff83H2.h2_proof
