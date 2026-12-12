import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-83 `H2` Closure (Base `81·7·289·19^a·31^b`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2`:
`closes [(3, 4, false), (7, 1, true), (17, 2, true), (19, 1, false), (31, 1, false)] 83 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 977e7ebe03ef`, blob `e714f97db375c9bdf45aebcce18ce2462571bf55`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`),
  modular residue lifting for `3^(e3 - 4)`, pure-ℕ 5-variable AM-GM excess lower bounds,
  and unique-`p5` `decide +kernel` certificates from earlier accepted Erdős #470 proofs.
-/

namespace Erdos470Cutoff83H2v2

private def LIMIT : ℕ := 10 ^ 21
private def B0 : ℕ := 96515307
private def sB0 : ℕ := 190192640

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


private lemma sigmaPE_succ_eq (p : ℕ) : ∀ e : ℕ, sigmaPE p (e + 1) = p * sigmaPE p e + 1
  | 0 => by simp [sigmaPE]; ring
  | e + 1 => by
    have ih := sigmaPE_succ_eq p e
    simp only [sigmaPE] at ih ⊢
    have hp : p ^ (e + 2) = p * p ^ (e + 1) := by ring
    linarith

private lemma sigmaPE_ratio_mono {p e0 e : ℕ} (hle : e0 ≤ e) :
    sigmaPE p e0 * p ^ e ≤ sigmaPE p e * p ^ e0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show e0 + (k + 1) = (e0 + k) + 1 by omega, pow_succ, sigmaPE_succ_eq]
    calc sigmaPE p e0 * (p ^ (e0 + k) * p)
        = (sigmaPE p e0 * p ^ (e0 + k)) * p := by ring
      _ ≤ (sigmaPE p (e0 + k) * p ^ e0) * p := Nat.mul_le_mul_right p ih
      _ = (p * sigmaPE p (e0 + k)) * p ^ e0 := by ring
      _ ≤ (p * sigmaPE p (e0 + k) + 1) * p ^ e0 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private lemma amgm5_ge24 {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (hB_pos : 0 < B)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) (hp5 : 103 ≤ p5)
    (hratio : sB0 * B ≤ sB * B0)
    (hbig : 3 * B0 * (p1 * p2 * p3 * p4 * p5) ≤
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
  have hP5_le : P5 ≤ 3453683604128 := by
    have hlt : 3 * B0 * P5 < LIMIT := lt_of_le_of_lt hbig hn_lt
    by_contra hgt
    have h1 : 3 * B0 * 3453683604129 ≤ 3 * B0 * P5 := Nat.mul_le_mul_left _ (by omega)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 3 * B0 * 3453683604129) h1) hlt
  have ham : 3125 * P5 ^ 4 ≤ S5 ^ 5 := by
    have h5 := amgm5 (p2 * p3 * p4 * p5) (p1 * p3 * p4 * p5) (p1 * p2 * p4 * p5) (p1 * p2 * p3 * p5) (p1 * p2 * p3 * p4)
    have hprod : 3125 * P5 ^ 4 =
        3125 * (p2 * p3 * p4 * p5) * (p1 * p3 * p4 * p5) * (p1 * p2 * p4 * p5) * (p1 * p2 * p3 * p5) * (p1 * p2 * p3 * p4) := by
      dsimp only [P5]; ring
    rw [hprod]; exact h5
  have hconst : (2001 * B0 - 1000 * sB0) ^ 5 * 3453683604128 < 3125 * (1000 * sB0) ^ 5 := by decide
  have hpow5 : ((2001 * B0 - 1000 * sB0) * P5) ^ 5 < (1000 * sB0 * S5) ^ 5 := by
    have h1 : (2001 * B0 - 1000 * sB0) ^ 5 * P5 ≤ (2001 * B0 - 1000 * sB0) ^ 5 * 3453683604128 :=
      Nat.mul_le_mul_left _ hP5_le
    have h2 : (2001 * B0 - 1000 * sB0) ^ 5 * P5 < 3125 * (1000 * sB0) ^ 5 := lt_of_le_of_lt h1 hconst
    have h3 : ((2001 * B0 - 1000 * sB0) ^ 5 * P5) * P5 ^ 4 < (3125 * (1000 * sB0) ^ 5) * P5 ^ 4 :=
      Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    have h4 : (1000 * sB0) ^ 5 * (3125 * P5 ^ 4) ≤ (1000 * sB0) ^ 5 * S5 ^ 5 :=
      Nat.mul_le_mul_left _ ham
    calc ((2001 * B0 - 1000 * sB0) * P5) ^ 5
        = ((2001 * B0 - 1000 * sB0) ^ 5 * P5) * P5 ^ 4 := by ring
      _ < (3125 * (1000 * sB0) ^ 5) * P5 ^ 4 := h3
      _ = (1000 * sB0) ^ 5 * (3125 * P5 ^ 4) := by ring
      _ ≤ (1000 * sB0) ^ 5 * S5 ^ 5 := h4
      _ = (1000 * sB0 * S5) ^ 5 := by ring
  have hlin : (2001 * B0 - 1000 * sB0) * P5 < 1000 * sB0 * S5 := lt_of_pow5_lt hpow5
  have hsub : 1000 * sB0 ≤ 2001 * B0 := by decide
  have h2001_P5 : 2001 * B0 * P5 < 1000 * sB0 * (P5 + S5) := by
    have hadd : (2001 * B0 - 1000 * sB0) * P5 + 1000 * sB0 * P5 = 2001 * B0 * P5 := by
      rw [← add_mul, Nat.sub_add_cancel hsub]
    have hrhs : 1000 * sB0 * (P5 + S5) = 1000 * sB0 * P5 + 1000 * sB0 * S5 := by ring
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
  have h2001_n : B0 * (2001 * n) < B0 * (1000 * ∑ d ∈ n.divisors, d) := by
    have hm1 : (2001 * B0 * P5) * (B * E) < (1000 * sB0 * (P5 + S5)) * (B * E) :=
      Nat.mul_lt_mul_of_pos_right h2001_P5 (by positivity)
    have hm2 : 1000 * (sB0 * B) * (E * (P5 + S5)) ≤ 1000 * (sB * B0) * (E * (P5 + S5)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hratio)
    have hm3 : (1000 * B0) * (sB * E * (P5 + S5)) ≤ (1000 * B0) * (∑ d ∈ n.divisors, d) :=
      Nat.mul_le_mul_left _ hsig_ge
    calc B0 * (2001 * n)
        = (2001 * B0 * P5) * (B * E) := by rw [hn_fac]; ring
      _ < (1000 * sB0 * (P5 + S5)) * (B * E) := hm1
      _ = 1000 * (sB0 * B) * (E * (P5 + S5)) := by ring
      _ ≤ 1000 * (sB * B0) * (E * (P5 + S5)) := hm2
      _ = (1000 * B0) * (sB * E * (P5 + S5)) := by ring
      _ ≤ (1000 * B0) * (∑ d ∈ n.divisors, d) := hm3
      _ = B0 * (1000 * ∑ d ∈ n.divisors, d) := by ring
  have h2001' : 2001 * n < 1000 * ∑ d ∈ n.divisors, d := Nat.lt_of_mul_lt_mul_left h2001_n
  have hn_ge : 24000 ≤ n := by
    have hP5_ge : 83 * 89 * 97 * 101 * 103 ≤ P5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
    have : 24000 ≤ 3 * B0 * P5 := le_trans (by decide : 24000 ≤ 3 * B0 * (83 * 89 * 97 * 101 * 103))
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

private lemma sigma_B_lt (e3 e19 e31 : ℕ) :
    91035 * (sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31) <
      180823 * (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31) := by
  have h3 : sigmaPE 3 e3 * 2 < 3 ^ e3 * 3 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 3) (by omega) e3
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 19) (by omega) e19
  have h31 : sigmaPE 31 e31 * 30 < 31 ^ e31 * 31 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 31) (by omega) e31
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3 h19) h31
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 2456 * 2023)
  have hL : 24 * (91035 * (sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31)) =
      2456 * 2023 * (sigmaPE 3 e3 * 2 * (sigmaPE 19 e19 * 18) * (sigmaPE 31 e31 * 30)) := by ring
  have hR : 24 * (180823 * (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31)) =
      2456 * 2023 * (3 ^ e3 * 3 * (19 ^ e19 * 19) * (31 ^ e31 * 31)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e3 e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) (hp5 : 103 ≤ p5) :
    10 * (sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e3 e19 e31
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
  have hconst : 10 * (180823 * 83 * 89 * 97 * 101 * 103) ≤
      21 * (91035 * 82 * 88 * 96 * 100 * 102) := by decide
  set B := 3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31
  set sB := sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (91035 * 82 * 88 * 96 * 100 * 102) * (10 * S) <
      (180823 * 83 * 89 * 97 * 101 * 103) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (91035 * 82 * 88 * 96 * 100 * 102) * (10 * S)
        = 10 * (91035 * sB * (sigmaPE p1 a1 * 82) * (sigmaPE p2 a2 * 88) *
            (sigmaPE p3 a3 * 96) * (sigmaPE p4 a4 * 100) * (sigmaPE p5 a5 * 102)) := by ring
      _ < 10 * (180823 * B * (p1 ^ a1 * 83) * (p2 ^ a2 * 89) *
            (p3 ^ a3 * 97) * (p4 ^ a4 * 101) * (p5 ^ a5 * 103)) := hmul
      _ = (180823 * 83 * 89 * 97 * 101 * 103) * (10 * N) := by ring
  have hB' : (180823 * 83 * 89 * 97 * 101 * 103) * (10 * N) ≤
      (91035 * 82 * 88 * 96 * 100 * 102) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (180823 * 83 * 89 * 97 * 101 * 103) * (10 * N)
        = (10 * (180823 * 83 * 89 * 97 * 101 * 103)) * N := by ring
      _ ≤ (21 * (91035 * 82 * 88 * 96 * 100 * 102)) * N := this
      _ = (91035 * 82 * 88 * 96 * 100 * 102) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

/- ### Part 2: Certified interval seed (`163,863`), prime-power lifting, and `3^r` residue lifting -/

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


private def divs163863 : List ℕ :=
[54621, 23409, 18207, 9639, 7803, 6069, 3213, 2601, 2023, 1377, 1071, 867,
  567, 459, 357, 289, 189, 153, 119, 81, 63, 51, 27, 21,
  17, 9, 7, 3, 1]

private lemma seed_163863_ok : checkSeed 163863 133313 24 133289 divs163863 = true := by decide +kernel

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


private lemma cover_mul_3_step {M L : ℕ} {A : Finset ℕ}
    (h7M : 7 ∣ M) (hM_ge : 8 ≤ M)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hS_ge : 2 * L ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ 3 * M ∧ d < 3 * M) ∧
      3 * (∑ d ∈ A, d) + 8 = ∑ d ∈ A', d ∧
      ∀ t, 3 * L + 8 ≤ t → t ≤ (∑ d ∈ A', d) - (3 * L + 8) →
        ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  let A3 : Finset ℕ := A.image (3 * ·)
  let R : Finset ℕ := {1, 7}
  have hdisj : Disjoint R A3 := by
    rw [Finset.disjoint_left]
    intro x hxR hxA3
    rw [Finset.mem_image] at hxA3
    obtain ⟨d, _, rfl⟩ := hxA3
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
    rcases hxR with h1 | h7 <;> omega
  have hRsum : ∑ d ∈ R, d = 8 := by decide
  have hA3sum : ∑ d ∈ A3, d = 3 * ∑ d ∈ A, d := by
    rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum]
  refine ⟨R ∪ A3, ?_, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hR | hA3
    · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨dvd_mul_of_dvd_right h7M 3, by omega⟩
    · rw [Finset.mem_image] at hA3
      obtain ⟨x, hx, rfl⟩ := hA3
      obtain ⟨hdvd, hlt⟩ := hA_dvd x hx
      exact ⟨Nat.mul_dvd_mul_left 3 hdvd, by omega⟩
  · rw [Finset.sum_union hdisj, hRsum, hA3sum]; ring
  · intro t ht1 ht2
    have hUs : ∑ d ∈ R ∪ A3, d = 3 * ∑ d ∈ A, d + 8 := by rw [Finset.sum_union hdisj, hRsum, hA3sum]; ring
    rw [hUs] at ht2
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · obtain ⟨T, hTA, hTsum⟩ := hA_cov (t / 3) (by omega) (by omega)
      refine ⟨T.image (3 * ·), Finset.Subset.trans (Finset.image_subset_image hTA) Finset.subset_union_right, ?_⟩
      rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hTsum]; omega
    · obtain ⟨T, hTA, hTsum⟩ := hA_cov ((t - 1) / 3) (by omega) (by omega)
      have hsub1 : ({1} : Finset ℕ) ⊆ R := by intro x hx; simp [R] at hx ⊢; left; exact hx
      have hdisj1 : Disjoint ({1} : Finset ℕ) (T.image (3 * ·)) :=
        Disjoint.mono hsub1 (Finset.image_subset_image hTA) hdisj
      refine ⟨{1} ∪ T.image (3 * ·), Finset.union_subset
        (Finset.Subset.trans hsub1 Finset.subset_union_left)
        (Finset.Subset.trans (Finset.image_subset_image hTA) Finset.subset_union_right), ?_⟩
      rw [Finset.sum_union hdisj1, Finset.sum_singleton,
          Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hTsum]; omega
    · obtain ⟨T, hTA, hTsum⟩ := hA_cov ((t - 8) / 3) (by omega) (by omega)
      have hdisj2 : Disjoint R (T.image (3 * ·)) :=
        Finset.disjoint_of_subset_right (Finset.image_subset_image hTA) hdisj
      refine ⟨R ∪ T.image (3 * ·), Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans (Finset.image_subset_image hTA) Finset.subset_union_right), ?_⟩
      rw [Finset.sum_union hdisj2, hRsum,
          Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hTsum]; omega

private lemma cover_mul_3_pow {M L : ℕ} {A : Finset ℕ}
    (h7M : 7 ∣ M) (hM_ge : 8 ≤ M)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hS_ge : 2 * L + 8 ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ r : ℕ, ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ 3 ^ r * M ∧ d < 3 ^ r * M) ∧
      3 ^ r * (∑ d ∈ A, d) ≤ ∑ d ∈ A', d ∧
      ∀ t, 3 ^ r * (L + 4) - 4 ≤ t → t ≤ (∑ d ∈ A', d) - (3 ^ r * (L + 4) - 4) →
        ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  intro r
  induction r with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · simpa using hA_dvd
    · simp
    · intro t ht1 ht2
      have h0 : 3 ^ 0 * (L + 4) - 4 = L := by omega
      rw [h0] at ht1 ht2
      exact hA_cov t ht1 ht2
  | succ r ih =>
    obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ := ih
    have h7M1 : 7 ∣ 3 ^ r * M := dvd_mul_of_dvd_right h7M _
    have hM1_ge : 8 ≤ 3 ^ r * M := le_trans hM_ge (Nat.le_mul_of_pos_left _ (by positivity))
    have hLr_le : 2 * (3 ^ r * (L + 4) - 4) ≤ ∑ d ∈ A1, d := by
      have h1 : 2 * (3 ^ r * (L + 4) - 4) ≤ 3 ^ r * (2 * L + 8) := by
        have : 3 ^ r * (L + 4) - 4 ≤ 3 ^ r * (L + 4) := Nat.sub_le _ _
        calc 2 * (3 ^ r * (L + 4) - 4) ≤ 2 * (3 ^ r * (L + 4)) := Nat.mul_le_mul_left 2 this
          _ = 3 ^ r * (2 * L + 8) := by ring
      exact le_trans h1 (le_trans (Nat.mul_le_mul_left (3 ^ r) hS_ge) hA1_sum)
    obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
      cover_mul_3_step h7M1 hM1_ge hA1_dvd hLr_le hA1_cov
    have hpow : 3 ^ (r + 1) * M = 3 * (3 ^ r * M) := by rw [pow_succ']; ring
    have hLstep : 3 * (3 ^ r * (L + 4) - 4) + 8 = 3 ^ (r + 1) * (L + 4) - 4 := by
      have hge4 : 4 ≤ 3 ^ r * (L + 4) := by
        have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
        have h2 : 4 ≤ L + 4 := by omega
        calc 4 = 1 * 4 := by ring
          _ ≤ 3 ^ r * (L + 4) := Nat.mul_le_mul h1 h2
      have hmul : 3 * (3 ^ r * (L + 4) - 4) = 3 * (3 ^ r * (L + 4)) - 12 := by
        rw [Nat.mul_sub_left_distrib]
      have h3 : 3 * (3 ^ r * (L + 4)) = 3 ^ (r + 1) * (L + 4) := by rw [pow_succ']; ring
      omega
    refine ⟨A2, ?_, ?_, ?_⟩
    · rw [hpow]; exact hA2_dvd
    · calc 3 ^ (r + 1) * ∑ d ∈ A, d = 3 * (3 ^ r * ∑ d ∈ A, d) := by rw [pow_succ']; ring
        _ ≤ 3 * ∑ d ∈ A1, d := Nat.mul_le_mul_left 3 hA1_sum
        _ ≤ 3 * ∑ d ∈ A1, d + 8 := Nat.le_add_right _ _
        _ = ∑ d ∈ A2, d := hA2_sum
    · rw [← hLstep]; exact hA2_cov

private lemma mul24_bounds {S p pmax : ℕ}
    (hp : p ≤ pmax) (hS : 2 * (48 + 24 * pmax) ≤ 2 * S) :
    2 * 24 + p * 24 ≤ S + 1 ∧ 2 * 24 ≤ S := by
  have h1 : 48 + 24 * pmax ≤ S := Nat.le_of_mul_le_mul_left hS (by decide)
  have h2 : p * 24 ≤ 24 * pmax := by rw [mul_comm]; exact Nat.mul_le_mul_left 24 hp
  exact ⟨by omega, by omega⟩

private lemma close_ge24 {e3 e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_103 : 103 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ_ge : 24 ≤ Δ) :
    (3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set r := e3 - 4
  have he3_eq : 3 ^ e3 = 3 ^ r * 81 := by
    have : e3 = r + 4 := by omega
    rw [this, pow_add]; norm_num
  set Mno3 := 163863 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set n := 3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_eq_3r : n = 3 ^ r * Mno3 := by
    dsimp only [n, Mno3]; rw [he3_eq]; ring
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e3 := e3) (e19 := e19) (e31 := e31)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n] at h21 ⊢
    omega
  -- Step 2: Seed 163,863 directly covers [24, 133289]
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_163863_ok
  by_cases hΔ_small : Δ ≤ 133289
  · obtain ⟨T, hTsub, hTsum⟩ := h0_cov Δ hΔ_ge hΔ_small
    refine pseudoperfect_of_complement hn_pos hDelta T ?_ hTsum
    intro d hd
    rw [Nat.mem_properDivisors]
    obtain ⟨hdvd, hlt⟩ := h0_dvd d (hTsub hd)
    have h163_dvd : 163863 ∣ n := by
      rw [hn_eq_3r]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_refl 163863) _) _) _) _) _) _) _) _
    have h163_le : 163863 ≤ n := Nat.le_of_dvd hn_pos h163_dvd
    exact ⟨dvd_trans hdvd h163_dvd, lt_of_lt_of_le hlt h163_le⟩
  -- Step 3: Pure-size upper bounds on p1..p5 and 3^r < 1390 from n < 10^21
  have h3g : 81 ≤ 3 ^ e3 := by
    have : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega : 0 < 3) he3
    omega
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have hB_ge : B0 ≤ 3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31 :=
    le_trans (by decide : B0 ≤ 81 * 2023 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2023 h3g) h19g) h31g)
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
  have hMno3_ge : B0 * 83 * 89 * 97 * 101 * 103 ≤ Mno3 := by
    have hB0_le : B0 ≤ 163863 * 19 ^ e19 * 31 ^ e31 :=
      le_trans (by decide : B0 ≤ 163863 * 19 * 31)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 163863 h19g) h31g)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB0_le hp1g) hp2g) hp3g) hp4g) hp5g
  have h3r_le : 3 ^ r ≤ 1389 := by
    by_contra hgt
    have h1 : 1390 * (B0 * 83 * 89 * 97 * 101 * 103) ≤ 3 ^ r * Mno3 :=
      Nat.mul_le_mul (Nat.lt_of_not_le hgt) hMno3_ge
    rw [← hn_eq_3r] at h1
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 1390 * (B0 * 83 * 89 * 97 * 101 * 103)) h1) hn_lt
  have hp1_le : p1 ≤ 400 := by
    by_contra hgt
    have h1 : 401 ≤ p1 ^ a1 := le_trans (by clear * - hgt; omega) hp1a
    have h2 : 401 ≤ p2 ^ a2 := le_trans (by clear * - hgt hp12; omega) hp2a
    have h3 : 401 ≤ p3 ^ a3 := le_trans (by clear * - hgt hp12 hp23; omega) hp3a
    have h4 : 401 ≤ p4 ^ a4 := le_trans (by clear * - hgt hp12 hp23 hp34; omega) hp4a
    have h5 : 401 ≤ p5 ^ a5 := le_trans (by clear * - hgt hp12 hp23 hp34 hp45; omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge h1) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 401 * 401 * 401 * 401 * 401) hmul) hn_lt
  have hp2_le : p2 ≤ 594 := by
    by_contra hgt
    have h2 : 595 ≤ p2 ^ a2 := le_trans (by clear * - hgt; omega) hp2a
    have h3 : 595 ≤ p3 ^ a3 := le_trans (by clear * - hgt hp23; omega) hp3a
    have h4 : 595 ≤ p4 ^ a4 := le_trans (by clear * - hgt hp23 hp34; omega) hp4a
    have h5 : 595 ≤ p5 ^ a5 := le_trans (by clear * - hgt hp23 hp34 hp45; omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 595 * 595 * 595 * 595) hmul) hn_lt
  have hp3_le : p3 ≤ 1120 := by
    by_contra hgt
    have h3 : 1121 ≤ p3 ^ a3 := le_trans (by clear * - hgt; omega) hp3a
    have h4 : 1121 ≤ p4 ^ a4 := le_trans (by clear * - hgt hp34; omega) hp4a
    have h5 : 1121 ≤ p5 ^ a5 := le_trans (by clear * - hgt hp34 hp45; omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 89 * 1121 * 1121 * 1121) hmul) hn_lt
  have hp4_le : p4 ≤ 3802 := by
    by_contra hgt
    have h4 : 3803 ≤ p4 ^ a4 := le_trans (by clear * - hgt; omega) hp4a
    have h5 : 3803 ≤ p5 ^ a5 := le_trans (by clear * - hgt hp45; omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 89 * 97 * 3803 * 3803) hmul) hn_lt
  have hp5_le : p5 ≤ 143166 := by
    by_contra hgt
    have h5 : 143167 ≤ p5 ^ a5 := le_trans (by clear * - hgt; omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 89 * 97 * 101 * 143167) hmul) hn_lt
  -- Step 4: Lift 19^e19, 31^e31, p1^a1..p5^a5 onto 163,863
  have h0_cov24 : ∀ t, 24 ≤ t → t ≤ (∑ d ∈ divs163863.toFinset, d) - 24 →
      ∃ T ⊆ divs163863.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t ht1 (by rw [h0_sum] at ht2; exact ht2)
  obtain ⟨A19, hA19_dvd, hA19_sum, hA19_cov⟩ :=
    cover_mul_prime_pow_sym (M := 163863) (L := 24) (q := 19) (by decide) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; decide) (by rw [h0_sum]; decide) h0_cov24 e19
  rw [h0_sum] at hA19_sum
  have hM19_le_2SA19 : 163863 * 19 ^ e19 ≤ 2 * (∑ d ∈ A19, d) := by
    have h1 := Nat.mul_le_mul_left (19 ^ e19) (by decide : 163863 ≤ 2 * 133313)
    have h2 := Nat.mul_le_mul_left 2 hA19_sum
    calc 163863 * 19 ^ e19 = 19 ^ e19 * 163863 := by ring
      _ ≤ 19 ^ e19 * (2 * 133313) := h1
      _ = 2 * (19 ^ e19 * 133313) := by ring
      _ ≤ 2 * (∑ d ∈ A19, d) := h2
  have hSA19_ge : 133313 * 19 ≤ ∑ d ∈ A19, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 133313 h19g) hA19_sum
  have hcop31 : Nat.Coprime 31 (163863 * 19 ^ e19) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e19 (by decide))
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_prime_pow_sym (M := 163863 * 19 ^ e19) (L := 24) (q := 31) (by decide) (by norm_num) hcop31
      hA19_dvd
      (le_trans (by decide : 2 * 24 + 31 * 24 ≤ 133313 * 19 + 1) (Nat.add_le_add_right hSA19_ge 1))
      (le_trans (by decide : 2 * 24 ≤ 133313 * 19) hSA19_ge)
      hA19_cov e31
  set Bno3 := 163863 * 19 ^ e19 * 31 ^ e31
  have hBno3_le_2SAB : Bno3 ≤ 2 * (∑ d ∈ AB, d) := by
    have h1 := Nat.mul_le_mul_left (31 ^ e31) hM19_le_2SA19
    have h2 := Nat.mul_le_mul_left 2 hAB_sum0
    calc Bno3 = 31 ^ e31 * (163863 * 19 ^ e19) := by dsimp only [Bno3]; ring
      _ ≤ 31 ^ e31 * (2 * (∑ d ∈ A19, d)) := h1
      _ = 2 * (31 ^ e31 * (∑ d ∈ A19, d)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := h2
  have hcopB : ∀ {p : ℕ}, p.Prime → 83 ≤ p → Nat.Coprime p Bno3 := by
    intro p hp h83
    have hne : ∀ q : ℕ, q.Prime → q < 83 → Nat.Coprime p q := fun q hq hq83 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [Bno3]
    have h163 : (163863 : ℕ) = 3 ^ 4 * 7 * 17 ^ 2 := by norm_num
    rw [h163]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 4 (hne 3 (by norm_num) (by omega)))
            (hne 7 (by norm_num) (by omega)))
          (Nat.Coprime.pow_right 2 (hne 17 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e19 (hne 19 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e31 (hne 31 (by norm_num) (by omega)))
  have hSAB_ge : B0 ≤ 2 * (∑ d ∈ AB, d) :=
    le_trans (le_trans (by decide : B0 ≤ 163863 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 163863 h19g) h31g)) hBno3_le_2SAB
  -- Lift p1^a1
  have hb1 := mul24_bounds hp1_le (le_trans (by decide : 2 * (48 + 24 * 400) ≤ B0) hSAB_ge)
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := Bno3) (L := 24) (q := p1) (by decide) hp1_p (hcopB hp1_p hp1_83)
      hAB_dvd0 hb1.1 hb1.2 hAB_cov a1
  have hM1_le_2S1 : Bno3 * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    calc Bno3 * p1 ^ a1 = p1 ^ a1 * Bno3 := by ring
      _ ≤ p1 ^ a1 * (2 * ∑ d ∈ AB, d) := Nat.mul_le_mul_left _ hBno3_le_2SAB
      _ = 2 * (p1 ^ a1 * ∑ d ∈ AB, d) := by ring
      _ ≤ 2 * ∑ d ∈ A1, d := Nat.mul_le_mul_left 2 hA1_sum
  have hS1_ge : B0 * 83 ≤ 2 * ∑ d ∈ A1, d :=
    le_trans (Nat.mul_le_mul (le_trans (by decide : B0 ≤ 163863 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 163863 h19g) h31g)) hp1g) hM1_le_2S1
  -- Lift p2^a2
  have hcop2 : Nat.Coprime p2 (Bno3 * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (le_trans (by decide) hp2_89))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  have hb2 := mul24_bounds hp2_le (le_trans (by decide : 2 * (48 + 24 * 594) ≤ B0 * 83) hS1_ge)
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := Bno3 * p1 ^ a1) (L := 24) (q := p2) (by decide) hp2_p hcop2
      hA1_dvd hb2.1 hb2.2 hA1_cov a2
  have hM2_le_2S2 : Bno3 * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    calc Bno3 * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (Bno3 * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * ∑ d ∈ A1, d) := Nat.mul_le_mul_left _ hM1_le_2S1
      _ = 2 * (p2 ^ a2 * ∑ d ∈ A1, d) := by ring
      _ ≤ 2 * ∑ d ∈ A2, d := Nat.mul_le_mul_left 2 hA2_sum
  have hS2_ge : B0 * 83 * 89 ≤ 2 * ∑ d ∈ A2, d := by
    have h1 := Nat.mul_le_mul hp2g hS1_ge
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B0 * 83 * 89 = 89 * (B0 * 83) := by ring
      _ ≤ p2 ^ a2 * (2 * ∑ d ∈ A1, d) := h1
      _ = 2 * (p2 ^ a2 * ∑ d ∈ A1, d) := by ring
      _ ≤ 2 * ∑ d ∈ A2, d := h2
  -- Lift p3^a3
  have hcop3 : Nat.Coprime p3 (Bno3 * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (le_trans (by decide) hp3_97))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  have hb3 := mul24_bounds hp3_le (le_trans (by decide : 2 * (48 + 24 * 1120) ≤ B0 * 83 * 89) hS2_ge)
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := Bno3 * p1 ^ a1 * p2 ^ a2) (L := 24) (q := p3) (by decide) hp3_p hcop3
      hA2_dvd hb3.1 hb3.2 hA2_cov a3
  have hM3_le_2S3 : Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    calc Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (Bno3 * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * ∑ d ∈ A2, d) := Nat.mul_le_mul_left _ hM2_le_2S2
      _ = 2 * (p3 ^ a3 * ∑ d ∈ A2, d) := by ring
      _ ≤ 2 * ∑ d ∈ A3, d := Nat.mul_le_mul_left 2 hA3_sum
  have hS3_ge : B0 * 83 * 89 * 97 ≤ 2 * ∑ d ∈ A3, d := by
    have h1 := Nat.mul_le_mul hp3g hS2_ge
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B0 * 83 * 89 * 97 = 97 * (B0 * 83 * 89) := by ring
      _ ≤ p3 ^ a3 * (2 * ∑ d ∈ A2, d) := h1
      _ = 2 * (p3 ^ a3 * ∑ d ∈ A2, d) := by ring
      _ ≤ 2 * ∑ d ∈ A3, d := h2
  -- Lift p4^a4
  have hcop4 : Nat.Coprime p4 (Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcopB hp4_p (le_trans (by decide) hp4_101))
          (Nat.Coprime.pow_right a1 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp hd; omega))))
        (Nat.Coprime.pow_right a2 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp hd; omega))))
      (Nat.Coprime.pow_right a3 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp hd; omega)))
  have hb4 := mul24_bounds hp4_le (le_trans (by decide : 2 * (48 + 24 * 3802) ≤ B0 * 83 * 89 * 97) hS3_ge)
  obtain ⟨A4, hA4_dvd, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (M := Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 24) (q := p4) (by decide) hp4_p hcop4
      hA3_dvd hb4.1 hb4.2 hA3_cov a4
  have hM4_le_2S4 : Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    calc Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * ∑ d ∈ A3, d) := Nat.mul_le_mul_left _ hM3_le_2S3
      _ = 2 * (p4 ^ a4 * ∑ d ∈ A3, d) := by ring
      _ ≤ 2 * ∑ d ∈ A4, d := Nat.mul_le_mul_left 2 hA4_sum
  have hS4_ge : B0 * 83 * 89 * 97 * 101 ≤ 2 * ∑ d ∈ A4, d := by
    have h1 := Nat.mul_le_mul hp4g hS3_ge
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B0 * 83 * 89 * 97 * 101 = 101 * (B0 * 83 * 89 * 97) := by ring
      _ ≤ p4 ^ a4 * (2 * ∑ d ∈ A3, d) := h1
      _ = 2 * (p4 ^ a4 * ∑ d ∈ A3, d) := by ring
      _ ≤ 2 * ∑ d ∈ A4, d := h2
  -- Lift p5^a5
  have hcop5 : Nat.Coprime p5 (Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcopB hp5_p (le_trans (by decide) hp5_103))
            (Nat.Coprime.pow_right a1 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp hd; omega))))
          (Nat.Coprime.pow_right a2 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp hd; omega))))
        (Nat.Coprime.pow_right a3 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp hd; omega))))
      (Nat.Coprime.pow_right a4 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp hd; omega)))
  have hb5 := mul24_bounds hp5_le (le_trans (by decide : 2 * (48 + 24 * 143166) ≤ B0 * 83 * 89 * 97 * 101) hS4_ge)
  obtain ⟨A5, hA5_dvd, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (M := Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 24) (q := p5) (by decide) hp5_p hcop5
      hA4_dvd hb5.1 hb5.2 hA4_cov a5
  have hM5_le_2S5 : Mno3 ≤ 2 * (∑ d ∈ A5, d) := by
    calc Mno3 = p5 ^ a5 * (Bno3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [Mno3, Bno3]; ring
      _ ≤ p5 ^ a5 * (2 * ∑ d ∈ A4, d) := Nat.mul_le_mul_left _ hM4_le_2S4
      _ = 2 * (p5 ^ a5 * ∑ d ∈ A4, d) := by ring
      _ ≤ 2 * ∑ d ∈ A5, d := Nat.mul_le_mul_left 2 hA5_sum
  -- Step 5: Lift 3^r via modular residue lifting with {1, 7}
  have h7Mno3 : 7 ∣ Mno3 := by
    dsimp only [Mno3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 163863) _) _) _) _) _) _) _
  have hMno3_ge8 : 8 ≤ Mno3 := le_trans (by decide : 8 ≤ B0 * 83 * 89 * 97 * 101 * 103) hMno3_ge
  have hS5_ge56 : 2 * 24 + 8 ≤ ∑ d ∈ A5, d :=
    Nat.le_of_mul_le_mul_left
      (le_trans (by decide : 2 * (2 * 24 + 8) ≤ B0 * 83 * 89 * 97 * 101 * 103) (le_trans hMno3_ge hM5_le_2S5))
      (by decide)
  obtain ⟨Af, hAf_dvd, hAf_sum, hAf_cov⟩ :=
    cover_mul_3_pow h7Mno3 hMno3_ge8 hA5_dvd hS5_ge56 hA5_cov r
  have hn_le_2Sf : n ≤ 2 * ∑ d ∈ Af, d := by
    rw [hn_eq_3r]
    calc 3 ^ r * Mno3 ≤ 3 ^ r * (2 * ∑ d ∈ A5, d) := Nat.mul_le_mul_left _ hM5_le_2S5
      _ = 2 * (3 ^ r * ∑ d ∈ A5, d) := by ring
      _ ≤ 2 * ∑ d ∈ Af, d := Nat.mul_le_mul_left 2 hAf_sum
  have hLr_le : 3 ^ r * (24 + 4) - 4 ≤ 133289 :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.mul_le_mul_right 28 h3r_le) (by decide))
  have hAf_lo : 3 ^ r * (24 + 4) - 4 ≤ Δ :=
    le_trans hLr_le (le_of_lt (Nat.lt_of_not_le hΔ_small))
  have hAf_hi : Δ ≤ (∑ d ∈ Af, d) - (3 ^ r * (24 + 4) - 4) := by
    apply Nat.le_sub_of_add_le
    have hn_ge : 4000000 ≤ n := by
      rw [hn_eq_3r]
      exact le_trans (by decide : 4000000 ≤ B0 * 83 * 89 * 97 * 101 * 103)
        (le_trans hMno3_ge (Nat.le_mul_of_pos_left _ (by positivity)))
    have h10L : 10 * (3 ^ r * (24 + 4) - 4) ≤ 4 * n :=
      le_trans (Nat.mul_le_mul_left 10 hLr_le)
        (le_trans (by decide : 10 * 133289 ≤ 4 * 4000000) (Nat.mul_le_mul_left 4 hn_ge))
    have hsum10 : 10 * (Δ + (3 ^ r * (24 + 4) - 4)) ≤ 10 * ∑ d ∈ Af, d := by
      calc 10 * (Δ + (3 ^ r * (24 + 4) - 4))
          = 10 * Δ + 10 * (3 ^ r * (24 + 4) - 4) := by ring
        _ ≤ n + 4 * n := Nat.add_le_add (le_of_lt h10Δ) h10L
        _ = 5 * n := by ring
        _ ≤ 5 * (2 * ∑ d ∈ Af, d) := Nat.mul_le_mul_left 5 hn_le_2Sf
        _ = 10 * ∑ d ∈ Af, d := by ring
    exact Nat.le_of_mul_le_mul_left hsum10 (by decide)
  obtain ⟨T, hTsub, hTsum⟩ := hAf_cov Δ hAf_lo hAf_hi
  refine pseudoperfect_of_complement hn_pos hDelta T ?_ hTsum
  intro d hd
  rw [Nat.mem_properDivisors, hn_eq_3r]
  exact hAf_dvd d (hTsub hd)

/- ### Part 3: Certified unique-`p5` closure of `(e3, e19, e31) = (4, 1, 1)`, `a_i = 1`, `Δ ∈ {2, 6, 14}` -/

private lemma ratio_succ_le {a b : ℕ} (hab : a ≤ b) : (b + 1) * a ≤ b * (a + 1) := by
  have : (b + 1) * a = b * a + a := by ring
  have : b * (a + 1) = b * a + b := by ring
  omega

private lemma dvd_delta_of_dvd {n Δ q : ℕ}
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ) (hqn : q ∣ n) (hqsig : q ∣ ∑ d ∈ n.divisors, d) :
    q ∣ Δ := by
  have h2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  rw [hDelta] at hqsig
  exact (Nat.dvd_add_right h2n).mp hqsig

private lemma hi4_205_bound {M3 sM3 p4 : ℕ}
    (hp4_101 : 101 ≤ p4) (hM3_def : sM3 < 2 * M3)
    (hM4_ab : 2 * (M3 * p4) * (p4 + 2) < (sM3 * (p4 + 1)) * (p4 + 3)) :
    p4 ≤ (205 * sM3) / (101 * (2 * M3 - sM3)) := by
  set D3 := 2 * M3 - sM3
  have hD3_pos : 0 < D3 := by omega
  have h2M3 : 2 * M3 = D3 + sM3 := by omega
  have hstep1 : D3 * p4 * p4 < 2 * sM3 * p4 + 3 * sM3 := by
    have hL : 2 * (M3 * p4) * (p4 + 2) = (D3 + sM3) * p4 * (p4 + 2) := by
      calc 2 * (M3 * p4) * (p4 + 2) = (2 * M3) * p4 * (p4 + 2) := by ring
        _ = (D3 + sM3) * p4 * (p4 + 2) := by rw [h2M3]
    rw [hL] at hM4_ab
    nlinarith
  have hstep2 : 101 * D3 * p4 * p4 < 205 * sM3 * p4 := by
    have hm1 : 101 * (D3 * p4 * p4) < 101 * (2 * sM3 * p4 + 3 * sM3) :=
      Nat.mul_lt_mul_of_pos_left hstep1 (by omega)
    have hm2 : 303 * sM3 ≤ 3 * sM3 * p4 := by
      calc 303 * sM3 = (3 * sM3) * 101 := by ring
        _ ≤ (3 * sM3) * p4 := Nat.mul_le_mul_left _ hp4_101
        _ = 3 * sM3 * p4 := by ring
    calc 101 * D3 * p4 * p4 = 101 * (D3 * p4 * p4) := by ring
      _ < 101 * (2 * sM3 * p4 + 3 * sM3) := hm1
      _ = 202 * sM3 * p4 + 303 * sM3 := by ring
      _ ≤ 202 * sM3 * p4 + 3 * sM3 * p4 := Nat.add_le_add_left hm2 _
      _ = 205 * sM3 * p4 := by ring
  have hstep3 : 101 * D3 * p4 < 205 * sM3 := Nat.lt_of_mul_lt_mul_right hstep2
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact le_of_lt hstep3)

private lemma lo4_def_bound {M3 sM3 p4 : ℕ}
    (hM3_def : sM3 < 2 * M3)
    (hM4_def : sM3 * (p4 + 1) < 2 * (M3 * p4)) :
    sM3 / (2 * M3 - sM3) < p4 := by
  set D3 := 2 * M3 - sM3
  have hD3_pos : 0 < D3 := by omega
  have h2M3 : 2 * M3 = D3 + sM3 := by omega
  have hlt : sM3 < D3 * p4 := by
    have hL : 2 * (M3 * p4) = (D3 + sM3) * p4 := by
      calc 2 * (M3 * p4) = (2 * M3) * p4 := by ring
        _ = (D3 + sM3) * p4 := by rw [h2M3]
    rw [hL] at hM4_def
    nlinarith
  exact (Nat.div_lt_iff_lt_mul hD3_pos).mpr (by rw [mul_comm]; exact hlt)

private def smallPrimes31 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def passesMod (p : ℕ) : Bool :=
  smallPrimes31.all (fun q => p % q != 0) &&
    ((p + 1) % 9 != 0) && ((p + 1) % 17 != 0) && ((p + 1) % 19 != 0) &&
    ((p + 1) % 31 != 0) && ((p + 1) % 21 != 0)

private def candsP1_A : List ℕ :=
[97, 103, 109, 127, 131, 137, 139, 149]

private def candsP1_B : List ℕ :=
[157, 163]

private def candsP1_C : List ℕ :=
[173, 181, 191, 193]

private def candsP1_D : List ℕ :=
[199, 211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 307, 311, 313, 317,
  331, 337]

private def candsP1 : List ℕ := candsP1_A ++ candsP1_B ++ candsP1_C ++ candsP1_D

private def candsP2 : List ℕ :=
[97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 173, 181, 191, 193, 199,
  211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 307, 311, 313, 317, 331,
  337, 347, 349, 353, 367, 383, 389, 397, 401, 409, 421, 439, 443, 457, 463,
  479, 487, 491, 499, 523, 541, 547, 563, 571]

private def candsP3 : List ℕ :=
[97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 173, 181, 191, 193, 199,
  211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 307, 311, 313, 317, 331,
  337, 347, 349, 353, 367, 383, 389, 397, 401, 409, 421, 439, 443, 457, 463,
  479, 487, 491, 499, 523, 541, 547, 563, 571, 599, 601, 613, 617, 631, 641,
  643, 653, 659, 661, 673, 677, 691, 709, 727, 733, 739, 751, 757, 761, 769,
  787, 811, 821, 823, 829, 853, 857, 859, 877, 887, 907, 919, 937, 941, 947,
  967, 977, 983, 997, 1009, 1013, 1021, 1031, 1033, 1039, 1051, 1069, 1093, 1103, 1109,
  1117]

private def candsP4 : List ℕ :=
[97, 103, 109, 127, 131, 137, 139, 149, 157, 163, 173, 181, 191, 193, 199,
  211, 223, 229, 239, 241, 257, 263, 277, 281, 283, 307, 311, 313, 317, 331,
  337, 347, 349, 353, 367, 383, 389, 397, 401, 409, 421, 439, 443, 457, 463,
  479, 487, 491, 499, 523, 541, 547, 563, 571, 599, 601, 613, 617, 631, 641,
  643, 653, 659, 661, 673, 677, 691, 709, 727, 733, 739, 751, 757, 761, 769,
  787, 811, 821, 823, 829, 853, 857, 859, 877, 887, 907, 919, 937, 941, 947,
  967, 977, 983, 997, 1009, 1013, 1021, 1031, 1033, 1039, 1051, 1069, 1093, 1103, 1109,
  1117]

private lemma candsP1_cov :
    (List.range 255).all (fun k => let p := 83 + k; if passesMod p then candsP1.contains p else true) = true := by
  decide +kernel

private lemma candsP2_cov :
    (List.range 512).all (fun k => let p := 83 + k; if passesMod p then candsP2.contains p else true) = true := by
  decide +kernel

private lemma candsP3_cov :
    (List.range 1035).all (fun k => let p := 83 + k; if passesMod p then candsP3.contains p else true) = true := by
  decide +kernel

private lemma candsP4_cov :
    (List.range 1035).all (fun k => let p := 83 + k; if passesMod p then candsP4.contains p else true) = true := by
  decide +kernel

private lemma prime_mod_small31 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) :
    smallPrimes31.all (fun q => p % q != 0) = true := by
  rw [List.all_eq_true]
  intro q hq
  have hq_info : q.Prime ∧ q < 83 := by
    simp only [smallPrimes31, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by omega⟩
  rw [bne_iff_ne]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have := (Nat.prime_dvd_prime_iff_eq hq_info.1 hp).mp hdvd
  omega

private lemma mem_of_range_cov {N : ℕ} {L : List ℕ}
    (hcov : (List.range N).all (fun k => let p := 83 + k; if passesMod p then L.contains p else true) = true)
    {p : ℕ} (hlo : 83 ≤ p) (hhi : p < 83 + N) (hpm : passesMod p = true) : p ∈ L := by
  rw [List.all_eq_true] at hcov
  have hk := hcov (p - 83) (List.mem_range.mpr (by omega))
  have hpeq : 83 + (p - 83) = p := by omega
  simp only [hpeq, hpm, ↓reduceIte] at hk
  exact List.contains_iff_mem.mp hk

private def bad37 (h3 h7 : Bool) (p : ℕ) : Bool :=
  (h3 && ((p + 1) % 3 == 0 || (p + 1) % 7 == 0)) || (h7 && (p + 1) % 3 == 0)

private def checkDelta (M3 sM3 D3 p4 δ : ℕ) : Bool :=
  let den := D3 * p4 - sM3
  let sM4 := sM3 * (p4 + 1)
  if (sM4 - δ) % den != 0 then true
  else
    let p5 := (sM4 - δ) / den
    decide (p5 < p4 + 2) || decide (LIMIT ≤ M3 * p4 * p5)

private def checkP4Item (M3 sM3 D3 lo4 hi4 : ℕ) (h3 h7 : Bool) (p4 : ℕ) : Bool :=
  if p4 ≤ lo4 || hi4 < p4 then true
  else if bad37 h3 h7 p4 then true
  else
    let h3' := h3 || ((p4 + 1) % 3 == 0)
    let h7' := h7 || ((p4 + 1) % 7 == 0)
    if h3' then checkDelta M3 sM3 D3 p4 6
    else if h7' then checkDelta M3 sM3 D3 p4 14
    else checkDelta M3 sM3 D3 p4 2 && checkDelta M3 sM3 D3 p4 6 && checkDelta M3 sM3 D3 p4 14

private def checkChunk (ps1 : List ℕ) : Bool :=
  ps1.all fun p1 =>
    let h3_1 := ((p1 + 1) % 3 == 0)
    let h7_1 := ((p1 + 1) % 7 == 0)
    let M1 := B0 * p1
    let sM1 := sB0 * (p1 + 1)
    candsP2.all fun p2 =>
      if p2 ≤ p1 then true
      else if bad37 h3_1 h7_1 p2 then true
      else
        let h3_2 := h3_1 || ((p2 + 1) % 3 == 0)
        let h7_2 := h7_1 || ((p2 + 1) % 7 == 0)
        let M2 := M1 * p2
        let sM2 := sM1 * (p2 + 1)
        if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
        else if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true
        else
          candsP3.all fun p3 =>
            if p3 ≤ p2 then true
            else if bad37 h3_2 h7_2 p3 then true
            else
              let h3_3 := h3_2 || ((p3 + 1) % 3 == 0)
              let h7_3 := h7_2 || ((p3 + 1) % 7 == 0)
              let M3 := M2 * p3
              let sM3 := sM2 * (p3 + 1)
              if LIMIT ≤ M3 * (p3 + 2) * (p3 + 4) then true
              else if 2 * M3 ≤ sM3 then true
              else if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true
              else
                let D3 := 2 * M3 - sM3
                let lo4 := max p3 (sM3 / D3)
                let hi4 := min ((205 * sM3) / (101 * D3)) (Nat.sqrt (LIMIT / M3))
                if 1117 < hi4 then false
                else candsP4.all (checkP4Item M3 sM3 D3 lo4 hi4 h3_3 h7_3)

private lemma checkChunk_A_ok : checkChunk candsP1_A = true := by decide +kernel
private lemma checkChunk_B_ok : checkChunk candsP1_B = true := by decide +kernel
private lemma checkChunk_C_ok : checkChunk candsP1_C = true := by decide +kernel
private lemma checkChunk_D_ok : checkChunk candsP1_D = true := by decide +kernel

private lemma checkAll_ok : checkChunk candsP1 = true := by
  unfold checkChunk candsP1
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨checkChunk_A_ok, checkChunk_B_ok⟩, checkChunk_C_ok⟩, checkChunk_D_ok⟩

private lemma bad37_false {A p n Δ : ℕ} {h3 h7 : Bool}
    (hh3 : h3 = true → 3 ∣ A) (hh7 : h7 = true → 7 ∣ A)
    (hAp_dvd : A * (p + 1) ∣ ∑ d ∈ n.divisors, d)
    (h9n : 9 ∣ n) (h7n : 7 ∣ n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ_in : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    bad37 h3 h7 p = false := by
  by_contra hne
  have htrue : bad37 h3 h7 p = true := by cases hb : bad37 h3 h7 p <;> simp_all
  unfold bad37 at htrue
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htrue
  have h21n : 21 ∣ n := by
    have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9n
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 7) h3n h7n
  rcases htrue with ⟨h3t, hmod3 | hmod7⟩ | ⟨h7t, hmod3⟩
  · have h9s : 9 ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.mul_dvd_mul (hh3 h3t) (Nat.dvd_of_mod_eq_zero hmod3)) hAp_dvd
    have h9d : 9 ∣ Δ := dvd_delta_of_dvd hDelta h9n h9s
    rcases hΔ_in with rfl | rfl | rfl <;> exact absurd h9d (by decide)
  · have h21s : 21 ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.mul_dvd_mul (hh3 h3t) (Nat.dvd_of_mod_eq_zero hmod7)) hAp_dvd
    have h21d : 21 ∣ Δ := dvd_delta_of_dvd hDelta h21n h21s
    rcases hΔ_in with rfl | rfl | rfl <;> exact absurd h21d (by decide)
  · have h21s : 21 ∣ ∑ d ∈ n.divisors, d := by
      have : 7 * 3 ∣ A * (p + 1) := Nat.mul_dvd_mul (hh7 h7t) (Nat.dvd_of_mod_eq_zero hmod3)
      exact dvd_trans (by simpa using this) hAp_dvd
    have h21d : 21 ∣ Δ := dvd_delta_of_dvd hDelta h21n h21s
    rcases hΔ_in with rfl | rfl | rfl <;> exact absurd h21d (by decide)

private lemma passesMod_of_dvd {p n Δ : ℕ}
    (hp_p : p.Prime) (hp_83 : 83 ≤ p)
    (hp_dvd : p + 1 ∣ ∑ d ∈ n.divisors, d)
    (h9n : 9 ∣ n) (h7n : 7 ∣ n) (h17n : 17 ∣ n) (h19n : 19 ∣ n) (h31n : 31 ∣ n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ_in : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    passesMod p = true := by
  have h21n : 21 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 7)
      (dvd_trans (by decide : 3 ∣ 9) h9n) h7n
  have hbad : ∀ q : ℕ, q ∣ n → ¬ (q ∣ 2) → ¬ (q ∣ 6) → ¬ (q ∣ 14) → (p + 1) % q ≠ 0 := by
    intro q hqn h2 h6 h14 hmod
    have hqd : q ∣ Δ := dvd_delta_of_dvd hDelta hqn (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hp_dvd)
    rcases hΔ_in with rfl | rfl | rfl
    · exact h2 hqd
    · exact h6 hqd
    · exact h14 hqd
  unfold passesMod
  simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨prime_mod_small31 hp_p hp_83,
    hbad 9 h9n (by decide) (by decide) (by decide)⟩,
    hbad 17 h17n (by decide) (by decide) (by decide)⟩,
    hbad 19 h19n (by decide) (by decide) (by decide)⟩,
    hbad 31 h31n (by decide) (by decide) (by decide)⟩,
    hbad 21 h21n (by decide) (by decide) (by decide)⟩

private lemma close_411_a1 {p1 p2 p3 p4 p5 Δ : ℕ}
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime)
    (hp45 : p4 + 2 ≤ p5)
    (hn_lt : B0 * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hDelta : sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B0 * p1 * p2 * p3 * p4 * p5) + Δ)
    (hsum_n : ∑ d ∈ (B0 * p1 * p2 * p3 * p4 * p5).divisors, d =
      sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hΔ_in : Δ = 2 ∨ Δ = 6 ∨ Δ = 14)
    (hM3_def : sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B0 * p1 * p2 * p3))
    (hM4_def : sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B0 * p1 * p2 * p3 * p4)) :
    False := by
  set n := B0 * p1 * p2 * p3 * p4 * p5
  have hDelta_n : ∑ d ∈ n.divisors, d = 2 * n + Δ := by rw [hsum_n]; exact hDelta
  have h9n : 9 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ B0) _) _) _) _) _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ B0) _) _) _) _) _
  have h17n : 17 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 17 ∣ B0) _) _) _) _) _
  have h19n : 19 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 19 ∣ B0) _) _) _) _) _
  have h31n : 31 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 31 ∣ B0) _) _) _) _) _
  have hAb : 2 * n < sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    have hΔ_pos : 0 < Δ := by rcases hΔ_in with h | h | h <;> rw [h] <;> decide
    rw [hDelta]
    exact Nat.lt_add_of_pos_right hΔ_pos
  -- Abundancy upper bound p1 ≤ 337
  have hp1_le : p1 ≤ 337 := by
    by_contra hgt
    have h1_le : 338 ≤ p1 := Nat.lt_of_not_le hgt
    have h2_le : 338 ≤ p2 := le_trans h1_le (le_trans (Nat.le_add_right p1 2) hp12)
    have h3_le : 338 ≤ p3 := le_trans h2_le (le_trans (Nat.le_add_right p2 2) hp23)
    have h4_le : 338 ≤ p4 := le_trans h3_le (le_trans (Nat.le_add_right p3 2) hp34)
    have h5_le : 338 ≤ p5 := le_trans h4_le (le_trans (Nat.le_add_right p4 2) hp45)
    have h1 := ratio_succ_le (a := 338) (b := p1) h1_le
    have h2 := ratio_succ_le (a := 338) (b := p2) h2_le
    have h3 := ratio_succ_le (a := 338) (b := p3) h3_le
    have h4 := ratio_succ_le (a := 338) (b := p4) h4_le
    have h5 := ratio_succ_le (a := 338) (b := p5) h5_le
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hA : (338 ^ 5) * (2 * n) < (338 ^ 5) * (sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :=
      Nat.mul_lt_mul_of_pos_left hAb (by positivity)
    have hB : (338 ^ 5) * (sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (sB0 * 339 ^ 5) * (p1 * p2 * p3 * p4 * p5) := by
      have hm := Nat.mul_le_mul_left sB0 hprod
      calc (338 ^ 5) * (sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
          = sB0 * ((p1 + 1) * 338 * ((p2 + 1) * 338) * ((p3 + 1) * 338) * ((p4 + 1) * 338) * ((p5 + 1) * 338)) := by ring
        _ ≤ sB0 * (p1 * 339 * (p2 * 339) * (p3 * 339) * (p4 * 339) * (p5 * 339)) := hm
        _ = (sB0 * 339 ^ 5) * (p1 * p2 * p3 * p4 * p5) := by ring
    have hC : (sB0 * 339 ^ 5) * (p1 * p2 * p3 * p4 * p5) ≤ (2 * B0 * 338 ^ 5) * (p1 * p2 * p3 * p4 * p5) :=
      Nat.mul_le_mul_right _ (by decide : sB0 * 339 ^ 5 ≤ 2 * B0 * 338 ^ 5)
    have hD : (2 * B0 * 338 ^ 5) * (p1 * p2 * p3 * p4 * p5) = (338 ^ 5) * (2 * n) := by dsimp only [n]; ring
    exact absurd (lt_of_lt_of_le hA (le_trans hB (by rw [← hD]; exact hC))) (lt_irrefl _)
  -- Pure-size upper bounds p2 ≤ 594, p3 ≤ 1117
  have hp2_le : p2 ≤ 594 := by
    by_contra hgt
    have h1 : B0 * 83 * 595 * 595 * 595 * 595 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left B0 hp1_83) (by clear * - hgt; omega)) (by clear * - hgt hp23; omega))
        (by clear * - hgt hp23 hp34; omega)) (by clear * - hgt hp23 hp34 hp45; omega)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 595 * 595 * 595 * 595) h1) hn_lt
  have hp3_le : p3 ≤ 1117 := by
    by_contra hgt
    have h1 : B0 * 83 * 89 * 1118 * 1120 * 1122 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left B0 hp1_83) hp2_89)
        (by clear * - hgt; omega)) (by clear * - hgt hp34; omega)) (by clear * - hgt hp34 hp45; omega)
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 83 * 89 * 1118 * 1120 * 1122) h1) hn_lt
  -- Membership of p1, p2, p3 in candsP1, candsP2, candsP3
  have hdvd_p1 : p1 + 1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ sB0) _) _) _) _
  have hdvd_p2 : p2 + 1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hdvd_p3 : p3 + 1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hdvd_p4 : p4 + 1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hp2_83 : 83 ≤ p2 := by clear * - hp1_83 hp12; omega
  have hp3_83 : 83 ≤ p3 := by clear * - hp2_83 hp23; omega
  have hp4_83 : 83 ≤ p4 := by clear * - hp3_83 hp34; omega
  have hp1_m : p1 ∈ candsP1 := mem_of_range_cov candsP1_cov hp1_83 (by clear * - hp1_le; omega)
    (passesMod_of_dvd hp1_p hp1_83 hdvd_p1 h9n h7n h17n h19n h31n hDelta_n hΔ_in)
  have hp2_m : p2 ∈ candsP2 := mem_of_range_cov candsP2_cov hp2_83 (by clear * - hp2_le; omega)
    (passesMod_of_dvd hp2_p hp2_83 hdvd_p2 h9n h7n h17n h19n h31n hDelta_n hΔ_in)
  have hp3_m : p3 ∈ candsP3 := mem_of_range_cov candsP3_cov hp3_83 (by clear * - hp3_le; omega)
    (passesMod_of_dvd hp3_p hp3_83 hdvd_p3 h9n h7n h17n h19n h31n hDelta_n hΔ_in)
  -- Prefix products & tracked mod-3/mod-7 booleans
  set M1 := B0 * p1
  set sM1 := sB0 * (p1 + 1)
  set M2 := M1 * p2
  set sM2 := sM1 * (p2 + 1)
  set M3 := M2 * p3
  set sM3 := sM2 * (p3 + 1)
  set M4 := M3 * p4
  set sM4 := sM3 * (p4 + 1)
  set h3_1 : Bool := ((p1 + 1) % 3 == 0)
  set h7_1 : Bool := ((p1 + 1) % 7 == 0)
  have hh3_1 : h3_1 = true → 3 ∣ sM1 := fun h =>
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)) sB0
  have hh7_1 : h7_1 = true → 7 ∣ sM1 := fun h =>
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)) sB0
  have hsM2_dvd : sM1 * (p2 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _
  have hb37_2 : bad37 h3_1 h7_1 p2 = false :=
    bad37_false hh3_1 hh7_1 hsM2_dvd h9n h7n hDelta_n hΔ_in
  set h3_2 : Bool := h3_1 || ((p2 + 1) % 3 == 0)
  set h7_2 : Bool := h7_1 || ((p2 + 1) % 7 == 0)
  have hh3_2 : h3_2 = true → 3 ∣ sM2 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh3_1 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  have hh7_2 : h7_2 = true → 7 ∣ sM2 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh7_1 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  have hsM3_dvd : sM2 * (p3 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
  have hb37_3 : bad37 h3_2 h7_2 p3 = false :=
    bad37_false hh3_2 hh7_2 hsM3_dvd h9n h7n hDelta_n hΔ_in
  set h3_3 : Bool := h3_2 || ((p3 + 1) % 3 == 0)
  set h7_3 : Bool := h7_2 || ((p3 + 1) % 7 == 0)
  have hh3_3 : h3_3 = true → 3 ∣ sM3 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh3_2 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  have hh7_3 : h7_3 = true → 7 ∣ sM3 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh7_2 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  have hsM4_dvd : sM3 * (p4 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_n]; exact dvd_mul_of_dvd_left (dvd_refl _) _
  have hb37_4 : bad37 h3_3 h7_3 p4 = false :=
    bad37_false hh3_3 hh7_3 hsM4_dvd h9n h7n hDelta_n hΔ_in
  set h3_4 : Bool := h3_3 || ((p4 + 1) % 3 == 0)
  set h7_4 : Bool := h7_3 || ((p4 + 1) % 7 == 0)
  have hh3_4 : h3_4 = true → 3 ∣ sM4 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh3_3 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  have hh7_4 : h7_4 = true → 7 ∣ sM4 := fun h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact dvd_mul_of_dvd_left (hh7_3 h1) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)) _
  -- Size and abundancy pruning conditions at M2, M3, M4
  have hM2_lim : M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp23)
      (by clear * - hp23 hp34; omega)) (by clear * - hp23 hp34 hp45; omega)) hn_lt
  have hM3_lim : M3 * (p3 + 2) * (p3 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M3 hp34) (by clear * - hp34 hp45; omega)) hn_lt
  have hM4_lim : M4 * (p4 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp45) hn_lt
  have hM2_ab : 2 * M2 * p2 ^ 3 < sM2 * (p2 + 1) ^ 3 := by
    have h3 := ratio_succ_le (a := p2) (b := p3) (by clear * - hp23; omega)
    have h4 := ratio_succ_le (a := p2) (b := p4) (by clear * - hp23 hp34; omega)
    have h5 := ratio_succ_le (a := p2) (b := p5) (by clear * - hp23 hp34 hp45; omega)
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
    have h4 := ratio_succ_le (a := p3) (b := p4) (by clear * - hp34; omega)
    have h5 := ratio_succ_le (a := p3) (b := p5) (by clear * - hp34 hp45; omega)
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
  set D3 := 2 * M3 - sM3
  set lo4 := max p3 (sM3 / D3)
  set hi4 := min ((205 * sM3) / (101 * D3)) (Nat.sqrt (LIMIT / M3))
  have hp4_gt_lo4 : lo4 < p4 := max_lt (by clear * - hp34; omega) (lo4_def_bound hM3_def hM4_def)
  have hp4_le_hi4 : p4 ≤ hi4 := by
    apply le_min
    · exact hi4_205_bound hp4_101 hM3_def hM4_ab
    · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by dsimp only [M3, M2, M1, B0]; positivity)]
      have h1 : p4 * p4 * M3 ≤ M4 * (p4 + 2) := by
        dsimp only [M4]
        calc p4 * p4 * M3 = M3 * p4 * p4 := by ring
          _ ≤ M3 * p4 * (p4 + 2) := Nat.mul_le_mul_left _ (Nat.le_add_right p4 2)
      exact le_of_lt (lt_of_le_of_lt h1 hM4_lim)
  -- Apply checkAll_ok
  have hchk := checkAll_ok
  unfold checkChunk at hchk; rw [List.all_eq_true] at hchk
  have h1 := hchk p1 hp1_m
  rw [List.all_eq_true] at h1
  have h2 := h1 p2 hp2_m
  have h2a : ¬ (p2 ≤ p1) := by clear * - hp12; omega
  have h2c : ¬ (LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) := not_le_of_gt hM2_lim
  have h2d : ¬ (sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3) := not_le_of_gt hM2_ab
  change (if p2 ≤ p1 then true else if bad37 h3_1 h7_1 p2 then true else
    if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true else
    if sM2 * (p2 + 1) ^ 3 ≤ 2 * M2 * p2 ^ 3 then true else _) = true at h2
  simp only [h2a, hb37_2, h2c, h2d, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 p3 hp3_m
  have h3a : ¬ (p3 ≤ p2) := by clear * - hp23; omega
  have h3c : ¬ (LIMIT ≤ M3 * (p3 + 2) * (p3 + 4)) := not_le_of_gt hM3_lim
  have h3d : ¬ (2 * M3 ≤ sM3) := not_le_of_gt hM3_def
  have h3e : ¬ (sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2) := not_le_of_gt hM3_ab
  change (if p3 ≤ p2 then true else if bad37 h3_2 h7_2 p3 then true else
    if LIMIT ≤ M3 * (p3 + 2) * (p3 + 4) then true else
    if 2 * M3 ≤ sM3 then true else
    if sM3 * (p3 + 1) ^ 2 ≤ 2 * M3 * p3 ^ 2 then true else
    if 1117 < hi4 then false else
    candsP4.all (checkP4Item M3 sM3 D3 lo4 hi4 h3_3 h7_3)) = true at h3
  simp only [h3a, hb37_3, h3c, h3d, h3e, Bool.false_eq_true, ↓reduceIte] at h3
  have hhi4_le : hi4 ≤ 1117 := by
    by_contra hgt
    have hlt : 1117 < hi4 := Nat.lt_of_not_le hgt
    simp only [hlt, ↓reduceIte, Bool.false_eq_true] at h3
  have hnot_hi : ¬ (1117 < hi4) := not_lt_of_ge hhi4_le
  simp only [hnot_hi, ↓reduceIte] at h3
  rw [List.all_eq_true] at h3
  have hp4_m : p4 ∈ candsP4 := mem_of_range_cov candsP4_cov hp4_83 (by clear * - hp4_le_hi4 hhi4_le; omega)
    (passesMod_of_dvd hp4_p hp4_83 hdvd_p4 h9n h7n h17n h19n h31n hDelta_n hΔ_in)
  have h4 := h3 p4 hp4_m
  unfold checkP4Item at h4
  have h4a : (decide (p4 ≤ lo4) || decide (hi4 < p4)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨not_le_of_gt hp4_gt_lo4, not_lt_of_ge hp4_le_hi4⟩
  simp only [h4a, hb37_4, Bool.false_eq_true, ↓reduceIte] at h4
  -- Soundness of checkDelta
  have hden_eq : D3 * p4 - sM3 = 2 * M4 - sM4 := by
    have h2M3 : D3 + sM3 = 2 * M3 := Nat.sub_add_cancel (le_of_lt hM3_def)
    have hmul : D3 * p4 + sM3 * p4 = 2 * M4 := by
      calc D3 * p4 + sM3 * p4 = (D3 + sM3) * p4 := by ring
        _ = (2 * M3) * p4 := by rw [h2M3]
        _ = 2 * M4 := by dsimp only [M4]; ring
    have hsM4_eq : sM4 = sM3 * p4 + sM3 := by dsimp only [sM4]; ring
    clear * - hmul hsM4_eq
    omega
  have hkill_δ : ∀ δ : ℕ, Δ = δ → checkDelta M3 sM3 D3 p4 δ = true → False := by
    intro δ hδ hchk_δ
    subst hδ
    unfold checkDelta at hchk_δ
    have hp5_eq : (2 * M4 - sM4) * p5 = sM4 - Δ := by
      have hd4 : (2 * M4 - sM4) + sM4 = 2 * M4 := Nat.sub_add_cancel (le_of_lt hM4_def)
      have hmul : 2 * M4 * p5 = (2 * M4 - sM4) * p5 + sM4 * p5 := by
        calc 2 * M4 * p5 = ((2 * M4 - sM4) + sM4) * p5 := by rw [hd4]
          _ = (2 * M4 - sM4) * p5 + sM4 * p5 := by ring
      have hD : sM4 * p5 + sM4 = 2 * M4 * p5 + Δ := by
        have : sM4 * (p5 + 1) = 2 * (M4 * p5) + Δ := hDelta
        linarith
      clear * - hmul hD
      omega
    have hden_pos : 0 < 2 * M4 - sM4 := Nat.sub_pos_of_lt hM4_def
    have hmod0 : (sM4 - Δ) % (D3 * p4 - sM3) = 0 := by
      rw [hden_eq, ← hp5_eq]; exact Nat.mul_mod_right _ p5
    have hdiv_eq : (sM4 - Δ) / (D3 * p4 - sM3) = p5 := by
      rw [hden_eq, ← hp5_eq]; exact Nat.mul_div_right p5 hden_pos
    change (if (sM4 - Δ) % (D3 * p4 - sM3) != 0 then true
      else decide ((sM4 - Δ) / (D3 * p4 - sM3) < p4 + 2) ||
           decide (LIMIT ≤ M4 * ((sM4 - Δ) / (D3 * p4 - sM3)))) = true at hchk_δ
    simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv_eq,
      Bool.or_eq_true, decide_eq_true_eq] at hchk_δ
    rcases hchk_δ with hlt | hge
    · exact not_lt_of_ge hp45 hlt
    · exact not_lt_of_ge hge hn_lt
  -- Dispatch on h3_4 and h7_4
  change (if h3_4 then checkDelta M3 sM3 D3 p4 6
    else if h7_4 then checkDelta M3 sM3 D3 p4 14
    else checkDelta M3 sM3 D3 p4 2 && checkDelta M3 sM3 D3 p4 6 && checkDelta M3 sM3 D3 p4 14) = true at h4
  cases hc3 : h3_4
  · cases hc7 : h7_4
    · simp only [hc3, hc7, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h4
      rcases h4 with ⟨⟨hd2, hd6⟩, hd14⟩
      rcases hΔ_in with h2 | h6 | h14
      · exact hkill_δ 2 h2 hd2
      · exact hkill_δ 6 h6 hd6
      · exact hkill_δ 14 h14 hd14
    · simp only [hc3, hc7, Bool.false_eq_true, ↓reduceIte] at h4
      have h7d : 7 ∣ Δ := dvd_delta_of_dvd hDelta_n h7n (dvd_trans (hh7_4 hc7) hsM4_dvd)
      have hΔ14 : Δ = 14 := by
        rcases hΔ_in with h2 | h6 | h14
        · rw [h2] at h7d; exact absurd h7d (by decide)
        · rw [h6] at h7d; exact absurd h7d (by decide)
        · exact h14
      exact hkill_δ 14 hΔ14 h4
  · simp only [hc3, ↓reduceIte] at h4
    have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9n
    have h3d : 3 ∣ Δ := dvd_delta_of_dvd hDelta_n h3n (dvd_trans (hh3_4 hc3) hsM4_dvd)
    have hΔ6 : Δ = 6 := by
      rcases hΔ_in with h2 | h6 | h14
      · rw [h2] at h3d; exact absurd h3d (by decide)
      · exact h6
      · rw [h14] at h3d; exact absurd h3d (by decide)
    exact hkill_δ 6 hΔ6 h4

private lemma def_M3_M4 {p1 p2 p3 p4 p5 : ℕ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 2 ≤ p4) (hp5 : 2 ≤ p5)
    (hAllPr : ∀ x ∈ [(3, 4), (7, 1), (17, 2), (19, 1), (31, 1), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)], x.1.Prime)
    (hAllPw : [(3, 4), (7, 1), (17, 2), (19, 1), (31, 1), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)].Pairwise (fun x y => x.1 < y.1))
    (hPrim : ∀ d ∈ (B0 * p1 * p2 * p3 * p4 * p5).properDivisors, d.Deficient) :
    sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B0 * p1 * p2 * p3) ∧
    sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B0 * p1 * p2 * p3 * p4) := by
  set L : List (ℕ × ℕ) := [(3, 4), (7, 1), (17, 2), (19, 1), (31, 1), (p1, 1), (p2, 1), (p3, 1), (p4, 1), (p5, 1)]
  have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
  have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
  have hB0_eq : 3 ^ 4 * 7 ^ 1 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = B0 := by decide
  have hsB0_eq : sigmaPE 3 4 * sigmaPE 7 1 * sigmaPE 17 2 * sigmaPE 19 1 * sigmaPE 31 1 = sB0 := by decide
  constructor
  · set L3 : List (ℕ × ℕ) := [(3, 4), (7, 1), (17, 2), (19, 1), (31, 1), (p1, 1), (p2, 1), (p3, 1)]
    have hsub3 : L3.Sublist L := by
      dsimp only [L3, L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil)))))))))
    have hd3 := hPrim (B0 * p1 * p2 * p3) (by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p4 * p5, by ring⟩, ?_⟩
      have hBpos : 0 < B0 * p1 * p2 * p3 := by dsimp only [B0]; positivity
      have h45 : 2 ≤ p4 * p5 := le_trans (by omega : 2 ≤ 2 * 2) (Nat.mul_le_mul hp4 hp5)
      calc B0 * p1 * p2 * p3 < (B0 * p1 * p2 * p3) * 2 := by omega
        _ ≤ (B0 * p1 * p2 * p3) * (p4 * p5) := Nat.mul_le_mul_left _ h45
        _ = B0 * p1 * p2 * p3 * p4 * p5 := by ring)
    have hM3_pos : 0 < B0 * p1 * p2 * p3 := by dsimp only [B0]; positivity
    have hM3_eq : (L3.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = B0 * p1 * p2 * p3 := by
      dsimp only [L3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      rw [← hB0_eq]; ring
    have hsum3 : ∑ d ∈ (B0 * p1 * p2 * p3).divisors, d = sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
      have h := sum_divisors_eq_prod_sigmaPE L3 (fun x hx => hAllPr x (hsub3.subset hx)) (hAllPw.sublist hsub3)
      rw [hM3_eq] at h; rw [h]; dsimp only [L3]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hp1s, hp2s, hp3s, ← hsB0_eq]; ring
    rw [Nat.Deficient] at hd3
    have hsum_split : ∑ d ∈ (B0 * p1 * p2 * p3).divisors, d =
        (∑ d ∈ (B0 * p1 * p2 * p3).properDivisors, d) + B0 * p1 * p2 * p3 := by
      rw [← Nat.insert_self_properDivisors hM3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  · set L4 : List (ℕ × ℕ) := [(3, 4), (7, 1), (17, 2), (19, 1), (31, 1), (p1, 1), (p2, 1), (p3, 1), (p4, 1)]
    have hsub4 : L4.Sublist L := by
      dsimp only [L4, L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.Sublist.cons _ List.Sublist.slnil)))))))))
    have hd4 := hPrim (B0 * p1 * p2 * p3 * p4) (by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p5, by ring⟩, ?_⟩
      have hBpos : 0 < B0 * p1 * p2 * p3 * p4 := by dsimp only [B0]; positivity
      calc B0 * p1 * p2 * p3 * p4 < (B0 * p1 * p2 * p3 * p4) * 2 := by omega
        _ ≤ (B0 * p1 * p2 * p3 * p4) * p5 := Nat.mul_le_mul_left _ hp5
        _ = B0 * p1 * p2 * p3 * p4 * p5 := by ring)
    have hM4_pos : 0 < B0 * p1 * p2 * p3 * p4 := by dsimp only [B0]; positivity
    have hM4_eq : (L4.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = B0 * p1 * p2 * p3 * p4 := by
      dsimp only [L4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
      rw [← hB0_eq]; ring
    have hsum4 : ∑ d ∈ (B0 * p1 * p2 * p3 * p4).divisors, d =
        sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      have h := sum_divisors_eq_prod_sigmaPE L4 (fun x hx => hAllPr x (hsub4.subset hx)) (hAllPw.sublist hsub4)
      rw [hM4_eq] at h; rw [h]; dsimp only [L4]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hp1s, hp2s, hp3s, hp4s, ← hsB0_eq]; ring
    rw [Nat.Deficient] at hd4
    have hsum_split : ∑ d ∈ (B0 * p1 * p2 * p3 * p4).divisors, d =
        (∑ d ∈ (B0 * p1 * p2 * p3 * p4).properDivisors, d) + B0 * p1 * p2 * p3 * p4 := by
      rw [← Nat.insert_self_properDivisors hM4_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega

/- ### Part 4: Main Theorem -/

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro xs ys ⟨hSlots, hTail, hLen⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  rcases hSlots with _ | ⟨h3, hSlots⟩
  rcases hSlots with _ | ⟨h7, hSlots⟩
  rcases hSlots with _ | ⟨h17, hSlots⟩
  rcases hSlots with _ | ⟨h19, hSlots⟩
  rcases hSlots with _ | ⟨h31, hSlots⟩
  cases hSlots
  rename_i x3 x7 x17 x19 x31
  rcases x3 with ⟨q3, e3⟩; rcases x7 with ⟨q7, e7⟩; rcases x17 with ⟨q17, e17⟩
  rcases x19 with ⟨q19, e19⟩; rcases x31 with ⟨q31, e31⟩
  rcases h3 with ⟨_, hq3, he3, _⟩
  rcases h7 with ⟨_, hq7, _, he7⟩
  rcases h17 with ⟨_, hq17, _, he17⟩
  rcases h19 with ⟨_, hq19, he19, _⟩
  rcases h31 with ⟨_, hq31, he31, _⟩
  dsimp only at hq3 he3 hq7 he7 hq17 he17 hq19 he19 hq31 he31
  have he7_eq : e7 = 1 := (he7 rfl).symm
  have he17_eq : e17 = 2 := (he17 rfl).symm
  subst hq3 hq7 hq17 hq19 hq31 he7_eq he17_eq
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
  simp only [List.foldr] at hTail
  rcases hTail with ⟨hp1_83, _, hp1_p, hp1_o, ha1, hp12, _, hp2_p, hp2_o, ha2,
    hp23, _, hp3_p, hp3_o, ha3, hp34, _, hp4_p, hp4_o, ha4, hp45, _, hp5_p, hp5_o, ha5, _⟩
  have hp2_89 : 89 ≤ p2 := prime_ge_89 (by omega) hp2_p hp2_o
  have hp3_97 : 97 ≤ p3 := prime_ge_97 (by omega) hp3_p hp3_o
  have hp4_101 : 101 ≤ p4 := prime_ge_101 (by omega) hp4_p hp4_o
  have hp5_103 : 103 ≤ p5 := by omega
  set L : List (ℕ × ℕ) := [(3, e3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  set B := 3 ^ e3 * 2023 * 19 ^ e19 * 31 ^ e31
  set sB := sigmaPE 3 e3 * 2456 * sigmaPE 19 e19 * sigmaPE 31 e31
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [n, B]; ring
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d =
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have h := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at h
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h17s : sigmaPE 17 2 = 307 := by decide
    rw [h]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h7s, h17s]; dsimp only [sB]; ring
  rcases hWeird with ⟨hAbund, hNotPP⟩
  rw [Nat.Abundant] at hAbund
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  have hΔ_pos : 0 < Δ := by omega
  have h24 : ¬ (24 ≤ Δ) := fun hge =>
    hNotPP (close_ge24 he3 he19 he31 hp1_83 hp1_p ha1 hp12 hp2_89 hp2_p ha2
      hp23 hp3_97 hp3_p ha3 hp34 hp4_101 hp4_p ha4 hp45 hp5_103 hp5_p ha5 hn_lt hsum_eq hDelta hge)
  -- Δ < 24 and 4 | 2456 | σ(n) and Odd n ⇒ Δ ∈ {2, 6, 10, 14, 18, 22}
  have hOdd_n : Odd n := by
    have ho : ∀ (p e : ℕ), Odd p → Odd (p ^ e) := fun p e hp => Odd.pow hp
    dsimp only [n, B]
    exact (((((((((ho 3 e3 (by decide)).mul (by decide : Odd 2023)).mul
      (ho 19 e19 (by decide))).mul (ho 31 e31 (by decide))).mul
      (ho p1 a1 hp1_o)).mul (ho p2 a2 hp2_o)).mul (ho p3 a3 hp3_o)).mul
      (ho p4 a4 hp4_o)).mul (ho p5 a5 hp5_o))
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    have h4_sB : 4 ∣ sB := by
      dsimp only [sB]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 4 ∣ 2456) _) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h4_sB _) _) _) _) _
  have hΔ_mod4 : Δ % 4 = 2 := by
    clear * - hDelta hOdd_n h4_sig
    rcases hOdd_n with ⟨k, hk⟩
    rcases h4_sig with ⟨m, hm⟩
    omega
  -- Close Δ ∈ {10, 18, 22} using explicit 2-divisor subsets of 163,863 | n
  have h163_dvd : 163863 ∣ n := by
    have he3_eq : 3 ^ e3 = 3 ^ (e3 - 4) * 81 := by
      have : e3 = (e3 - 4) + 4 := (Nat.sub_add_cancel he3).symm
      rw [this, pow_add]; norm_num
    have h1 : 163863 ∣ B := by
      dsimp only [B]; rw [he3_eq]
      exact ⟨3 ^ (e3 - 4) * 19 ^ e19 * 31 ^ e31, by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _
  have h163_le : 163863 ≤ n := Nat.le_of_dvd hn_pos h163_dvd
  have hclose_pair : ∀ a b : ℕ, a ≠ b → a ∣ 163863 → a < 163863 → b ∣ 163863 → b < 163863 →
      Δ = a + b → False := by
    intro a b hab ha_d ha_lt hb_d hb_lt hEq
    apply hNotPP
    refine pseudoperfect_of_complement hn_pos hDelta {a, b} ?_ (by rw [Finset.sum_pair hab, hEq])
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl
    · exact ⟨dvd_trans ha_d h163_dvd, lt_of_lt_of_le ha_lt h163_le⟩
    · exact ⟨dvd_trans hb_d h163_dvd, lt_of_lt_of_le hb_lt h163_le⟩
  have hΔ_2614 : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 := by
    have h6 : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 22 := by
      clear * - h24 hΔ_mod4 hΔ_pos; omega
    rcases h6 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (hclose_pair 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) h) id
    · exact Or.inr (Or.inr h)
    · exact absurd (hclose_pair 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) h) id
    · exact absurd (hclose_pair 1 21 (by decide) (by decide) (by decide) (by decide) (by decide) h) id
  -- Ratio bound sB0 * B ≤ sB * B0 (always holds for e3 ≥ 4, e19 ≥ 1, e31 ≥ 1)
  have hratio_B : sB0 * B ≤ sB * B0 := by
    have h3m := sigmaPE_ratio_mono (p := 3) he3
    have h19m := sigmaPE_ratio_mono (p := 19) he19
    have h31m := sigmaPE_ratio_mono (p := 31) he31
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul h3m h19m) h31m
    have hm := Nat.mul_le_mul_left (2023 * 2456) hprod
    have hB0_fac : B0 = 3 ^ 4 * 2023 * 19 ^ 1 * 31 ^ 1 := by decide
    have hsB0_fac : sB0 = sigmaPE 3 4 * 2456 * sigmaPE 19 1 * sigmaPE 31 1 := by decide
    calc sB0 * B
        = 2023 * 2456 * (sigmaPE 3 4 * 3 ^ e3 * (sigmaPE 19 1 * 19 ^ e19) * (sigmaPE 31 1 * 31 ^ e31)) := by
            rw [hsB0_fac]; dsimp only [B]; ring
      _ ≤ 2023 * 2456 * (sigmaPE 3 e3 * 3 ^ 4 * (sigmaPE 19 e19 * 19 ^ 1) * (sigmaPE 31 e31 * 31 ^ 1)) := hm
      _ = sB * B0 := by rw [hB0_fac]; dsimp only [sB]; ring
  -- Eliminate EVERY raised exponent (e3 ≥ 5, e19 ≥ 2, e31 ≥ 2, or any a_i ≥ 2) in one shot via AM-GM!
  have h3_ge : 81 ≤ 3 ^ e3 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 3) he3)
  have h19_ge : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19
  have h31_ge : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he31
  have hB_ge : B0 ≤ B :=
    le_trans (by decide : B0 ≤ 81 * 2023 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2023 h3_ge) h19_ge) h31_ge)
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp1_83) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp2_89) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp3_97) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp4_101) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp5_103) ha5
  have hpow2 : ∀ p a : ℕ, 3 ≤ p → 2 ≤ a → 3 * p ≤ p ^ a := by
    intro p a hp ha
    have h1 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp) ha
    have h2 : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp
    exact le_trans h2 (by simpa [sq] using h1)
  have hkill_big : 3 * B0 * (p1 * p2 * p3 * p4 * p5) ≤ n → False := fun hbig =>
    h24 (amgm5_ge24 (by positivity) ha1 ha2 ha3 ha4 ha5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hratio_B hbig hn_lt hsum_eq hDelta)
  by_cases hall : e3 = 4 ∧ e19 = 1 ∧ e31 = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1
  · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hB_eq : B = B0 := by dsimp only [B, B0]; decide
    have hsB_eq : sB = sB0 := by dsimp only [sB, sB0]; decide
    have hn_B0 : n = B0 * p1 * p2 * p3 * p4 * p5 := by dsimp only [n]; rw [hB_eq]; ring
    have hPrim' : ∀ d ∈ (B0 * p1 * p2 * p3 * p4 * p5).properDivisors, d.Deficient := by rwa [← hn_B0]
    obtain ⟨hM3_def, hM4_def⟩ := def_M3_M4
      (Nat.lt_of_lt_of_le (by decide) hp1_83) (Nat.lt_of_lt_of_le (by decide) hp2_89)
      (Nat.lt_of_lt_of_le (by decide) hp3_97) (le_trans (by decide) hp4_101) (le_trans (by decide) hp5_103)
      hAllPr hAllPw hPrim'
    have hn_lt' : B0 * p1 * p2 * p3 * p4 * p5 < LIMIT := by rwa [← hn_B0]
    have hsum_n' : ∑ d ∈ (B0 * p1 * p2 * p3 * p4 * p5).divisors, d =
        sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      rw [← hn_B0, hsum_eq, hsB_eq]
      have hp1s : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
      have hp2s : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
      have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
      have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
      have hp5s : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
      rw [hp1s, hp2s, hp3s, hp4s, hp5s]
    have hDelta' : sB0 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
        2 * (B0 * p1 * p2 * p3 * p4 * p5) + Δ := by
      rw [← hsum_n', ← hn_B0]; exact hDelta
    exact close_411_a1 hp1_83 hp1_p hp12 hp2_89 hp2_p hp23 hp3_p hp34 hp4_101 hp4_p hp45 hn_lt' hDelta' hsum_n' hΔ_2614 hM3_def hM4_def
  · apply hkill_big
    have hcases : 5 ≤ e3 ∨ 2 ≤ e19 ∨ 2 ≤ e31 ∨ 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 := by
      clear * - hall he3 he19 he31 ha1 ha2 ha3 ha4 ha5; omega
    rcases hcases with h | h | h | h | h | h | h | h
    · have h3_big : 243 ≤ 3 ^ e3 := le_trans (by decide : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 3) h)
      have hB3 : 3 * B0 ≤ B := le_trans (by decide : 3 * B0 ≤ 243 * 2023 * 19 * 31)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2023 h3_big) h19_ge) h31_ge)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB3 hp1a) hp2a) hp3a) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = 3 * B0 * p1 * p2 * p3 * p4 * p5 := by ring
        _ ≤ n := hm
    · have h19_big : 361 ≤ 19 ^ e19 := le_trans (by decide : 361 ≤ 19 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 19) h)
      have hB3 : 3 * B0 ≤ B := le_trans (by decide : 3 * B0 ≤ 81 * 2023 * 361 * 31)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2023 h3_ge) h19_big) h31_ge)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB3 hp1a) hp2a) hp3a) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = 3 * B0 * p1 * p2 * p3 * p4 * p5 := by ring
        _ ≤ n := hm
    · have h31_big : 961 ≤ 31 ^ e31 := le_trans (by decide : 961 ≤ 31 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 31) h)
      have hB3 : 3 * B0 ≤ B := le_trans (by decide : 3 * B0 ≤ 81 * 2023 * 19 * 961)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2023 h3_ge) h19_ge) h31_big)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB3 hp1a) hp2a) hp3a) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = 3 * B0 * p1 * p2 * p3 * p4 * p5 := by ring
        _ ≤ n := hm
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB_ge (hpow2 p1 a1 (le_trans (by decide) hp1_83) h)) hp2a) hp3a) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = B0 * (3 * p1) * p2 * p3 * p4 * p5 := by ring
        _ ≤ n := hm
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB_ge hp1a) (hpow2 p2 a2 (le_trans (by decide) hp2_89) h)) hp3a) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = B0 * p1 * (3 * p2) * p3 * p4 * p5 := by ring
        _ ≤ n := hm
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB_ge hp1a) hp2a) (hpow2 p3 a3 (le_trans (by decide) hp3_97) h)) hp4a) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = B0 * p1 * p2 * (3 * p3) * p4 * p5 := by ring
        _ ≤ n := hm
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB_ge hp1a) hp2a) hp3a) (hpow2 p4 a4 (le_trans (by decide) hp4_101) h)) hp5a
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = B0 * p1 * p2 * p3 * (3 * p4) * p5 := by ring
        _ ≤ n := hm
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB_ge hp1a) hp2a) hp3a) hp4a) (hpow2 p5 a5 (le_trans (by decide) hp5_103) h)
      calc 3 * B0 * (p1 * p2 * p3 * p4 * p5) = B0 * p1 * p2 * p3 * p4 * (3 * p5) := by ring
        _ ≤ n := hm

end Erdos470Cutoff83H2v2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := Erdos470Cutoff83H2v2.h2_proof
