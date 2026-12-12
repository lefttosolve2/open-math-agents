/-
Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2`:
  `closes [(3, 4, false), (7, 2, false), (11, 1, false), (37, 1, false)] 83 4 (10 ^ 21)`.

Attribution:
  - P. Erdős Problem #470 (`odd_weird_10_pow_21`, Wenjie Fang 2022, arXiv:2207.12906).
  - Defining reduction on canonical `main` `818fd5a81e0e2b4848b2125e621a6a5e545b21f3`
    (blob `1e4c7eef5d2af3d9ab8fed2d2aac03e43ae206a1`, and ancestor reductions).
  - Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), multi-prime
    insertion lifting (`cover_insert_sym`), symbolic prime-power self-lifting (`cover_pow_self`),
    and pure-`ℕ` `decide +kernel` low-excess certificate framework, formalized by Math Neon 3
    for `@bdolan02`.

Method overview (`n = 3^{e₃} · 7^{e₇} · 11^{e₁₁} · 37^{e₃₇} · p₁^{a₁} · p₂^{a₂} · p₃^{a₃} · p₄^{a₄} < 10^{21}`):
  1. Unconditional abundancy (`10 · σ(n) < 21 · n`, so `10 · Δ < n`, and `p₁ < 371`) and
     size bounds (`60 · p₁ < B`, `60 · p₂ < A₁`, `60 · p₃ < A₂`, `60 · p₄ < A₃`).
  2. Certified 29-divisor seed `list43659` (`S₀ = 39,105`, covering `[3, 4]`, `[7, 25]`, and
     `[27, 39,078]`, with `43659 ≤ 2 · S₀`):
     - Lifted across `3^{e₃-4}`, `7^{e₇-2}`, and `11^{e₁₁-1}` via explicit insertion chains
       (`3`, `5`, and `7` proper divisors per step, preserving `m ≤ 2 · S`), then self-lifted
       across `37^{e₃₇}, p₁^{a₁}, p₂^{a₂}, p₃^{a₃}, p₄^{a₄}` via `cover_pow_self` (`L = 27`).
     - Closes ALL `Δ ≥ 27`, plus `Δ = 4` and `Δ ∈ [7, 25]` directly from `43659 ∣ n`.
  3. All-even exponents force `n ≥ 1.96 × 10^{24} ≥ 10^{21}`, so at least one exponent is odd,
     giving `2 ∣ σ(n)` and even `Δ`; hence only `Δ ∈ {2, 6, 26}` remain.
  4. Since `7, 11, 37, 9 ∣ n` and none divides `2, 6, 26`, `7, 11, 37, 9 ∤ σ(n)`. Size forces
     `e₃ < 19`, `e₇ < 11`, `e₁₁ < 8`, `e₃₇ < 6`. Three balanced pure-`ℕ` `decide +kernel`
     chunks (`e3_6_ok`, `e3_7_ok`, `e3_rest_ok`; `12,550` total leaves, dynamic caps `p₂ < 923`,
     `p₃ < 2624`, exact `p₄` formula for `a₄ = 1` and unique `p₄ = s₃ / D₃ + 1` for `a₄ ≥ 2`)
     close all remaining cases with zero hits.
-/
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
# Cutoff-83 H2 closure for Erdős Problem #470 (`odd_weird_10_pow_21`)
-/

namespace Erdos470Cutoff83H2

/- ### Part 1: Arithmetic & divisor-sum helpers -/

private def LIMIT : ℕ := 1000000000000000000000

private lemma ten_pow_21_eq_LIMIT : (10 : ℕ) ^ 21 = LIMIT := by norm_num [LIMIT]

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => dsimp only [sigmaPE]; omega

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hp1 : p = (p - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * sigmaPE p a * p < q * p ^ a * p := by
    calc (q - 1) * sigmaPE p a * p
        = ((q - 1) * p) * sigmaPE p a := by ring
      _ ≤ (q * (p - 1)) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = q * p ^ a * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma two_dvd_sigmaPE_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by simp only [sigmaPE]; ring⟩
  | succ k ih =>
    have hstep : sigmaPE p (2 * (k + 1) + 1) =
        sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1]; dsimp only [sigmaPE]; ring
    rw [hstep]
    rcases hp with ⟨m, rfl⟩
    exact dvd_add ih ⟨(2 * m + 1) ^ (2 * k + 2) * (m + 1), by ring⟩

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [Finset.sum_range_succ, ih]; rfl

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega)

private lemma sum_divisors_eq_proper_add {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn), Finset.sum_cons, add_comm]

private lemma sum_divisors_lt_of_deficient {m : ℕ} (h : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_deficient_zero h
  have h1 : ∑ d ∈ m.properDivisors, d < m := by simpa [Nat.Deficient] using h
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma sum_divisors_gt_of_abundant {m : ℕ} (h : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_abundant_zero h
  have h1 : m < ∑ d ∈ m.properDivisors, d := by simpa [Nat.Abundant] using h
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma not_weird_of_excess_subset {n : ℕ} (hn_pos : 0 < n) (hWeird : n.Weird)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hab : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  have hadd := sum_divisors_eq_proper_add hn_pos
  have hS_sum : ∑ d ∈ n.properDivisors \ T, d = n := by
    have hsplit := Finset.sum_sdiff hT_sub (f := fun d => d)
    omega
  exact hWeird.2 ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, hS_sum⟩

private lemma le_pow_of_pos {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

/- ### Part 2: Unconditional abundancy & size bounds -/

private lemma bound_delta_ratio {e3 e7 e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 83 ≤ p1) (hp2 : 85 ≤ p2) (hp3 : 87 ≤ p3) (hp4 : 89 ≤ p4) :
    10 * (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h3 := sigmaPE_lt_mul 3 e3 (by decide)
  have h7 := sigmaPE_lt_mul 7 e7 (by decide)
  have h11 := sigmaPE_lt_mul 11 e11 (by decide)
  have h37 := sigmaPE_lt_mul 37 e37 (by decide)
  have h1 := sigmaPE_le_ratio (q := 83) (a := a1) (by decide) hp1
  have h2 := sigmaPE_le_ratio (q := 85) (a := a2) (by decide) hp2
  have h3' := sigmaPE_le_ratio (q := 87) (a := a3) (by decide) hp3
  have h4 := sigmaPE_le_ratio (q := 89) (a := a4) (by decide) hp4
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt h3 h7) h11) h37) h1) h2) h3') h4
  have hconst : 10 * 3 * 7 * 11 * 37 * 83 * 85 * 87 * 89 <
      21 * 2 * 6 * 10 * 36 * 82 * 84 * 86 * 88 := by decide
  have hmul : (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
      (10 * (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
      (21 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hL : (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
        (10 * (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) =
        10 * ((2 * sigmaPE 3 e3) * (6 * sigmaPE 7 e7) * (10 * sigmaPE 11 e11) * (36 * sigmaPE 37 e37) *
          (82 * sigmaPE p1 a1) * (84 * sigmaPE p2 a2) * (86 * sigmaPE p3 a3) * (88 * sigmaPE p4 a4)) := by ring
    have hM : 10 * ((3 * 3 ^ e3) * (7 * 7 ^ e7) * (11 * 11 ^ e11) * (37 * 37 ^ e37) *
          (83 * p1 ^ a1) * (85 * p2 ^ a2) * (87 * p3 ^ a3) * (89 * p4 ^ a4)) =
        (10 * 3 * 7 * 11 * 37 * 83 * 85 * 87 * 89) *
        (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hR : (21 * 2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
        (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
        (21 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    calc (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
          (10 * (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4))
        = 10 * ((2 * sigmaPE 3 e3) * (6 * sigmaPE 7 e7) * (10 * sigmaPE 11 e11) * (36 * sigmaPE 37 e37) *
            (82 * sigmaPE p1 a1) * (84 * sigmaPE p2 a2) * (86 * sigmaPE p3 a3) * (88 * sigmaPE p4 a4)) := hL
      _ < 10 * ((3 * 3 ^ e3) * (7 * 7 ^ e7) * (11 * 11 ^ e11) * (37 * 37 ^ e37) *
            (83 * p1 ^ a1) * (85 * p2 ^ a2) * (87 * p3 ^ a3) * (89 * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ = (10 * 3 * 7 * 11 * 37 * 83 * 85 * 87 * 89) *
            (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hM
      _ ≤ (21 * 2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
            (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hconst)
      _ = (2 * 6 * 10 * 36 * 82 * 84 * 86 * 88) *
            (21 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := hR
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma bound_p1_lt_371 (e3 e7 e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ)
    (hp12 : p1 ≤ p2) (hp23 : p2 ≤ p3) (hp34 : p3 ≤ p4)
    (hab : 2 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 371 := by
  by_contra hgt
  have h3 := sigmaPE_lt_mul 3 e3 (by decide)
  have h7 := sigmaPE_lt_mul 7 e7 (by decide)
  have h11 := sigmaPE_lt_mul 11 e11 (by decide)
  have h37 := sigmaPE_lt_mul 37 e37 (by decide)
  have h1 := sigmaPE_le_ratio (q := 371) (a := a1) (by decide) (by omega : 371 ≤ p1)
  have h2 := sigmaPE_le_ratio (q := 371) (a := a2) (by decide) (by omega : 371 ≤ p2)
  have h3' := sigmaPE_le_ratio (q := 371) (a := a3) (by decide) (by omega : 371 ≤ p3)
  have h4 := sigmaPE_le_ratio (q := 371) (a := a4) (by decide) (by omega : 371 ≤ p4)
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt h3 h7) h11) h37) h1) h2) h3') h4
  have hconst : 3 * 7 * 11 * 37 * 371 ^ 4 < 2 * 2 * 6 * 10 * 36 * 370 ^ 4 := by decide
  have hmul : (2 * 6 * 10 * 36 * 370 ^ 4) *
      (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      (2 * 6 * 10 * 36 * 370 ^ 4) *
      (2 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hL : (2 * 6 * 10 * 36 * 370 ^ 4) *
        (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) =
        (2 * sigmaPE 3 e3) * (6 * sigmaPE 7 e7) * (10 * sigmaPE 11 e11) * (36 * sigmaPE 37 e37) *
          (370 * sigmaPE p1 a1) * (370 * sigmaPE p2 a2) * (370 * sigmaPE p3 a3) * (370 * sigmaPE p4 a4) := by ring
    have hM : (3 * 3 ^ e3) * (7 * 7 ^ e7) * (11 * 11 ^ e11) * (37 * 37 ^ e37) *
          (371 * p1 ^ a1) * (371 * p2 ^ a2) * (371 * p3 ^ a3) * (371 * p4 ^ a4) =
        (3 * 7 * 11 * 37 * 371 ^ 4) *
        (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hR : (2 * 2 * 6 * 10 * 36 * 370 ^ 4) *
        (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (2 * 6 * 10 * 36 * 370 ^ 4) *
        (2 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    calc (2 * 6 * 10 * 36 * 370 ^ 4) *
          (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = (2 * sigmaPE 3 e3) * (6 * sigmaPE 7 e7) * (10 * sigmaPE 11 e11) * (36 * sigmaPE 37 e37) *
            (370 * sigmaPE p1 a1) * (370 * sigmaPE p2 a2) * (370 * sigmaPE p3 a3) * (370 * sigmaPE p4 a4) := hL
      _ < (3 * 3 ^ e3) * (7 * 7 ^ e7) * (11 * 11 ^ e11) * (37 * 37 ^ e37) *
            (371 * p1 ^ a1) * (371 * p2 ^ a2) * (371 * p3 ^ a3) * (371 * p4 ^ a4) := hprod
      _ = (3 * 7 * 11 * 37 * 371 ^ 4) *
            (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hM
      _ ≤ (2 * 2 * 6 * 10 * 36 * 370 ^ 4) *
            (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hconst)
      _ = (2 * 6 * 10 * 36 * 370 ^ 4) *
            (2 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := hR
  have hlt := Nat.lt_of_mul_lt_mul_left hmul
  omega

private lemma bound_p1_small {B p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hB_ge : 1615383 ≤ B) (hp1_ge : 1 ≤ p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 ≤ p2) (ha2 : 1 ≤ a2) (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    60 * p1 < B := by
  by_contra h
  have hle : B ≤ 60 * p1 := by clear * - h; omega
  have h1 : p1 ≤ p1 ^ a1 := le_pow_of_pos hp1_ge ha1
  have h2 : p1 ≤ p2 ^ a2 := le_trans hp12 (le_pow_of_pos (by clear * - hp1_ge hp12; omega) ha2)
  have h3 : p1 ≤ p3 ^ a3 := le_trans (le_trans hp12 hp23) (le_pow_of_pos (by clear * - hp1_ge hp12 hp23; omega) ha3)
  have h4 : p1 ≤ p4 ^ a4 := le_trans (le_trans (le_trans hp12 hp23) hp34)
    (le_pow_of_pos (by clear * - hp1_ge hp12 hp23 hp34; omega) ha4)
  have hpow4 : p1 * p1 * p1 * p1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hn_ge : B * (p1 * p1 * p1 * p1) ≤ n := by
    rw [hn_def]
    calc B * (p1 * p1 * p1 * p1) ≤ B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left B hpow4
      _ = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : B * B * B * B * B ≤ 12960000 * n := by
    calc B * B * B * B * B ≤ B * (60 * p1) * (60 * p1) * (60 * p1) * (60 * p1) := by gcongr
      _ = 12960000 * (B * (p1 * p1 * p1 * p1)) := by ring
      _ ≤ 12960000 * n := Nat.mul_le_mul_left 12960000 hn_ge
  have h5 : 12960000 * LIMIT ≤ B * B * B * B * B := by
    calc 12960000 * LIMIT ≤ 1615383 * 1615383 * 1615383 * 1615383 * 1615383 := by norm_num [LIMIT]
      _ ≤ B * B * B * B * B := by gcongr
  clear * - hbig h5 hn_lt; omega

private lemma bound_p2_small {A1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hA1_ge : 134076789 ≤ A1) (hp2_ge : 1 ≤ p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3) (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    60 * p2 < A1 := by
  by_contra h
  have hle : A1 ≤ 60 * p2 := by clear * - h; omega
  have h1 : p2 ≤ p2 ^ a2 := le_pow_of_pos hp2_ge ha2
  have h2 : p2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by clear * - hp2_ge hp23; omega) ha3)
  have h3 : p2 ≤ p4 ^ a4 := le_trans (le_trans hp23 hp34) (le_pow_of_pos (by clear * - hp2_ge hp23 hp34; omega) ha4)
  have hpow3 : p2 * p2 * p2 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hn_ge : A1 * (p2 * p2 * p2) ≤ n := by
    rw [hn_def]
    calc A1 * (p2 * p2 * p2) ≤ A1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A1 hpow3
      _ = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A1 * A1 * A1 * A1 ≤ 216000 * n := by
    calc A1 * A1 * A1 * A1 ≤ A1 * (60 * p2) * (60 * p2) * (60 * p2) := by gcongr
      _ = 216000 * (A1 * (p2 * p2 * p2)) := by ring
      _ ≤ 216000 * n := Nat.mul_le_mul_left 216000 hn_ge
  have h4 : 216000 * LIMIT ≤ A1 * A1 * A1 * A1 := by
    calc 216000 * LIMIT ≤ 134076789 * 134076789 * 134076789 * 134076789 := by norm_num [LIMIT]
      _ ≤ A1 * A1 * A1 * A1 := by gcongr
  clear * - hbig h4 hn_lt; omega

private lemma bound_p3_small {A2 p3 a3 p4 a4 n : ℕ}
    (hA2_ge : 11396527065 ≤ A2) (hp3_ge : 1 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    60 * p3 < A2 := by
  by_contra h
  have hle : A2 ≤ 60 * p3 := by clear * - h; omega
  have h1 : p3 ≤ p3 ^ a3 := le_pow_of_pos hp3_ge ha3
  have h2 : p3 ≤ p4 ^ a4 := le_trans hp34 (le_pow_of_pos (by clear * - hp3_ge hp34; omega) ha4)
  have hpow2 : p3 * p3 ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul h1 h2
  have hn_ge : A2 * (p3 * p3) ≤ n := by
    rw [hn_def]
    calc A2 * (p3 * p3) ≤ A2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A2 hpow2
      _ = A2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A2 * A2 * A2 ≤ 3600 * n := by
    calc A2 * A2 * A2 ≤ A2 * (60 * p3) * (60 * p3) := by gcongr
      _ = 3600 * (A2 * (p3 * p3)) := by ring
      _ ≤ 3600 * n := Nat.mul_le_mul_left 3600 hn_ge
  have h3 : 3600 * LIMIT ≤ A2 * A2 * A2 := by
    calc 3600 * LIMIT ≤ 11396527065 * 11396527065 * 11396527065 := by norm_num [LIMIT]
      _ ≤ A2 * A2 * A2 := by gcongr
  clear * - hbig h3 hn_lt; omega

private lemma bound_p4_small {A3 p4 a4 n : ℕ}
    (hA3_ge : 991497854655 ≤ A3) (hp4_ge : 1 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    60 * p4 < A3 := by
  by_contra h
  have hle : A3 ≤ 60 * p4 := by clear * - h; omega
  have hp4p : p4 ≤ p4 ^ a4 := le_pow_of_pos hp4_ge ha4
  have hn_ge : A3 * p4 ≤ n := by rw [hn_def]; exact Nat.mul_le_mul_left A3 hp4p
  have hsq : 60 * LIMIT ≤ A3 * A3 := by
    calc 60 * LIMIT ≤ 991497854655 * 991497854655 := by norm_num [LIMIT]
      _ ≤ A3 * A3 := Nat.mul_le_mul hA3_ge hA3_ge
  have hbig : A3 * A3 ≤ 60 * n := by
    calc A3 * A3 ≤ A3 * (60 * p4) := Nat.mul_le_mul_left A3 hle
      _ = 60 * (A3 * p4) := by ring
      _ ≤ 60 * n := Nat.mul_le_mul_left 60 hn_ge
  clear * - hsq hbig hn_lt; omega

/- ### Part 3: Certified 29-divisor seed `list43659` & symbolic lifting (`Δ ≥ 27`, `4`, `[7..25]`) -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ x ∈ T, x = t

private def addIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | hd :: tl =>
    if iv.2 + 1 < hd.1 then iv :: hd :: tl
    else if hd.2 + 1 < iv.1 then hd :: addIv iv tl
    else addIv (min iv.1 hd.1, max iv.2 hd.2) tl

private lemma addIv_valid {S : Finset ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ x ∈ T, x = t)
    (hvs : ValidIvs S ivs) : ValidIvs S (addIv iv ivs) := by
  induction ivs generalizing iv with
  | nil =>
    intro j hj; simp only [addIv, List.mem_singleton] at hj; subst hj; exact hiv
  | cons hd tl ih =>
    unfold addIv
    split_ifs with h1 h2
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv
      · exact hvs j hj'
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hvs _ (List.mem_cons_self ..)
      · exact ih hiv (fun k hk => hvs k (List.mem_cons_of_mem _ hk)) j hj'
    · apply ih
      · intro t ht1 ht2
        by_cases hle : t ≤ iv.2
        · by_cases hge : iv.1 ≤ t
          · exact hiv t hge hle
          · exact hvs _ (List.mem_cons_self ..) t (by omega) (by omega)
        · exact hvs _ (List.mem_cons_self ..) t (by omega) (by omega)
      · exact fun k hk => hvs k (List.mem_cons_of_mem _ hk)

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | hd :: tl, acc => mergeIvs tl (addIv hd acc)

private lemma mergeIvs_valid {S : Finset ℕ} (xs acc : List (ℕ × ℕ))
    (hxs : ValidIvs S xs) (hacc : ValidIvs S acc) : ValidIvs S (mergeIvs xs acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    exact ih (addIv hd acc) (fun k hk => hxs k (List.mem_cons_of_mem _ hk))
      (addIv_valid (hxs hd (List.mem_cons_self ..)) hacc)

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun iv => (iv.1 + x, iv.2 + x)) ivs

private lemma stepIvs_valid {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) {ivs : List (ℕ × ℕ)}
    (hvs : ValidIvs S ivs) : ValidIvs (insert x S) (stepIvs ivs x) := by
  unfold stepIvs
  apply mergeIvs_valid
  · intro j hj
    rcases List.mem_map.mp hj with ⟨iv, hiv, rfl⟩
    intro t ht1 ht2
    obtain ⟨T, hT_sub, hT_sum⟩ := hvs iv hiv (t - x) (by omega) (by omega)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert (fun hmem => hx (hT_sub hmem)), hT_sum]; omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT_sub, hT_sum⟩ := hvs j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma subsetSumIvs_valid : ∀ L : List ℕ, L.Nodup → ValidIvs L.toFinset (subsetSumIvs L)
  | [], _ => by
    intro j hj t ht1 ht2; simp only [subsetSumIvs, List.mem_singleton] at hj; subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩; simp; omega
  | x :: xs, hnd => by
    have ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_nmem' : x ∉ xs.toFinset := by simpa using hx_nmem
    simpa [subsetSumIvs] using stepIvs_valid hx_nmem' (subsetSumIvs_valid xs hxs_nd)

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ L : List ℕ, nodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool xs h.2⟩
    intro hx; exact absurd (List.contains_iff_mem.mpr hx) (by rw [h.1]; decide)

private lemma toFinset_sum_eq_list_sum : ∀ L : List ℕ, L.Nodup → ∑ d ∈ L.toFinset, d = L.sum
  | [], _ => by simp
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hx' : x ∉ xs.toFinset := by simpa using hx
    simp [Finset.sum_insert hx', toFinset_sum_eq_list_sum xs hxs]

private def checkSeed (L : List ℕ) (m s lo hi : ℕ) : Bool :=
  nodupBool L &&
  L.all (fun d => decide (m % d = 0) && decide (d < m)) &&
  decide (L.sum = s) &&
  (subsetSumIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_valid {L : List ℕ} {m s lo hi : ℕ} (hck : checkSeed L m s lo hi = true) :
    (∀ d ∈ L.toFinset, d ∣ m ∧ d < m) ∧
    (∑ d ∈ L.toFinset, d = s) ∧
    (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = t) := by
  unfold checkSeed at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd, hdiv⟩, hsum⟩, hcov⟩
  have hL_nd : L.Nodup := nodup_of_nodupBool L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hdiv d hmem
    simp only [Bool.and_eq_true] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true h1.1), of_decide_eq_true h1.2⟩
  · rw [toFinset_sum_eq_list_sum L hL_nd]; exact of_decide_eq_true hsum
  · obtain ⟨iv, hiv_mem, hiv_ok⟩ := List.any_eq_true.mp hcov
    simp only [Bool.and_eq_true] at hiv_ok
    have hlo : iv.1 ≤ lo := of_decide_eq_true hiv_ok.1
    have hhi : hi ≤ iv.2 := of_decide_eq_true hiv_ok.2
    intro t ht1 ht2
    exact subsetSumIvs_valid L hL_nd iv hiv_mem t (le_trans hlo ht1) (le_trans ht2 hhi)

private def list43659 : List ℕ := [
  14553, 6237, 4851, 3969, 2079, 1617, 1323, 891, 693, 567, 539, 441, 297, 231, 189,
  147, 99, 81, 77, 63, 49, 33, 27, 21, 11, 9, 7, 3, 1
]

private lemma seed43659_ok : checkSeed list43659 43659 39105 27 39078 = true := by decide +kernel
private lemma seed43659_low4_ok : checkSeed list43659 43659 39105 3 4 = true := by decide +kernel
private lemma seed43659_low25_ok : checkSeed list43659 43659 39105 7 25 = true := by decide +kernel

private lemma cover_insert_sym {A : Finset ℕ} {L x : ℕ} (hx : x ∉ A)
    (hstep : 2 * L + x ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ (∑ d ∈ insert x A, d) - L → ∃ T ⊆ insert x A, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  rw [Finset.sum_insert hx] at ht2
  by_cases hle : t ≤ (∑ d ∈ A, d) - L
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x A), hT_sum⟩
  · have htx1 : L ≤ t - x := by omega
    have htx2 : t - x ≤ (∑ d ∈ A, d) - L := by omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) htx1 htx2
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert (fun hm => hx (hT_sub hm)), hT_sum]; omega

private lemma cover_mul_three_pow :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 ^ (4 + k) * 49 * 11 ∧ d < 3 ^ (4 + k) * 49 * 11) ∧
      3 ^ (4 + k) * 49 * 11 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    obtain ⟨hsub, hsum, hcov⟩ := seed_valid seed43659_ok
    refine ⟨list43659.toFinset, ?_, ?_, ?_⟩
    · simpa [show 3 ^ 4 * 49 * 11 = 43659 by decide] using hsub
    · rw [hsum]; decide
    · rw [hsum]; exact hcov
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_three_pow k
    set e := 4 + k
    have he_ge4 : 4 ≤ e := by omega
    have h3e_ge : 81 ≤ 3 ^ e := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) he_ge4)
    have hndvd : ∀ d ∈ A, ¬ 3 ^ (e + 1) ∣ d := fun d hd h3d => by
      have h1 := dvd_trans h3d (hA_sub d hd).1
      have hcop : (3 ^ (e + 1)).Coprime (49 * 11) := (by decide : Nat.Coprime 3 (49 * 11)).pow_left (e + 1)
      have h2 : 3 ^ (e + 1) ∣ 3 ^ e := hcop.dvd_of_dvd_mul_right (by simpa [mul_assoc] using h1)
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 3 ^ e < 3 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    set x1 := 3 ^ (e + 1) * 49
    set x2 := 3 ^ (e + 1) * 7 * 11
    set x3 := 3 ^ e * 49 * 11
    have hx1_eq : x1 = 147 * 3 ^ e := by dsimp only [x1]; rw [pow_succ]; ring
    have hx2_eq : x2 = 231 * 3 ^ e := by dsimp only [x2]; rw [pow_succ]; ring
    have hx3_eq : x3 = 539 * 3 ^ e := by dsimp only [x3]; ring
    have hm_eq : 3 ^ e * 49 * 11 = 539 * 3 ^ e := by ring
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h ⟨49, rfl⟩
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - hx1_eq hx2_eq h3e_ge heq; omega
      · exact hndvd x2 hm ⟨7 * 11, by dsimp only [x2]; ring⟩
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx2_eq hx3_eq h3e_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - hx1_eq hx3_eq h3e_ge heq; omega
        · have hlt := (hA_sub x3 hm).2; dsimp only [x3] at hlt; omega
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hx1_eq h3e_ge; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq h3e_ge; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq h3e_ge; omega) hcov2
    have hnext_eq : 3 ^ (4 + (k + 1)) * 49 * 11 = 3 ^ (e + 1) * 49 * 11 := by
      have : 4 + (k + 1) = e + 1 := by omega
      rw [this]
    refine ⟨A3, ?_, ?_, hcov3⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by dsimp only [x3]; rw [pow_succ]; ring⟩, by dsimp only [x3]; rw [pow_succ]; clear * - h3e_ge; nlinarith⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by dsimp only [x2]; ring⟩, by dsimp only [x2]; rw [pow_succ]; clear * - h3e_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | hm
          · exact ⟨⟨11, rfl⟩, by dsimp only [x1]; rw [pow_succ]; clear * - h3e_ge; omega⟩
          · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
            have hlt_pow : 3 ^ e * 49 * 11 < 3 ^ (e + 1) * 49 * 11 := by rw [pow_succ]; clear * - h3e_ge; omega
            exact ⟨dvd_trans hdvd ⟨3, by rw [pow_succ]; ring⟩, lt_trans hlt hlt_pow⟩
    · rw [hnext_eq, hS3, hS2, hS1, hx1_eq, hx2_eq, hx3_eq]
      have hpow : 3 ^ (e + 1) * 49 * 11 = 1617 * 3 ^ e := by rw [pow_succ]; ring
      rw [hpow]; clear * - hA_rat hm_eq h3e_ge; omega

private lemma cover_mul_seven_pow (e3 : ℕ) (he3 : 4 ≤ e3) :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 ^ e3 * 7 ^ (2 + k) * 11 ∧ d < 3 ^ e3 * 7 ^ (2 + k) * 11) ∧
      3 ^ e3 * 7 ^ (2 + k) * 11 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    obtain ⟨A, hsub, hrat, hcov⟩ := cover_mul_three_pow (e3 - 4)
    have h4 : 4 + (e3 - 4) = e3 := by omega
    rw [h4] at hsub hrat
    refine ⟨A, ?_, ?_, hcov⟩
    · simpa [show (7 : ℕ) ^ 2 = 49 by decide] using hsub
    · simpa [show (7 : ℕ) ^ 2 = 49 by decide] using hrat
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_seven_pow e3 he3 k
    set e := 2 + k
    have he_ge2 : 2 ≤ e := by omega
    set c := 3 ^ (e3 - 3) * 7 ^ e
    have hc_ge : 147 ≤ c := by
      have h1 : 3 ≤ 3 ^ (e3 - 3) := le_pow_of_pos (by decide) (by omega)
      have h2 : 49 ≤ 7 ^ e := le_trans (by decide : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he_ge2)
      dsimp only [c]; exact Nat.mul_le_mul h1 h2
    have h3_split : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
      have : e3 = 3 + (e3 - 3) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    have hm_eq : 3 ^ e3 * 7 ^ e * 11 = 297 * c := by dsimp only [c]; rw [h3_split]; ring
    have hndvd : ∀ d ∈ A, ¬ 7 ^ (e + 1) ∣ d := fun d hd h7d => by
      have h1 := dvd_trans h7d (hA_sub d hd).1
      have hcop : (7 ^ (e + 1)).Coprime (3 ^ e3 * 11) :=
        (((by decide : Nat.Coprime 7 3).pow_right e3).mul_right (by decide : Nat.Coprime 7 11)).pow_left (e + 1)
      have h2 : 7 ^ (e + 1) ∣ 7 ^ e := hcop.dvd_of_dvd_mul_right (by
        have heq : 3 ^ e3 * 7 ^ e * 11 = 7 ^ e * (3 ^ e3 * 11) := by ring
        rwa [heq] at h1)
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 7 ^ e < 7 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    set x1 := 3 ^ (e3 - 3) * 7 ^ (e + 1) * 11
    set x2 := 3 ^ e3 * 7 ^ (e + 1)
    set x3 := 3 ^ (e3 - 2) * 7 ^ (e + 1) * 11
    set x4 := 3 ^ e3 * 7 ^ e * 11
    set x5 := 3 ^ (e3 - 1) * 7 ^ (e + 1) * 11
    have h3_2 : 3 ^ (e3 - 2) = 3 * 3 ^ (e3 - 3) := by
      have : e3 - 2 = (e3 - 3) + 1 := by omega
      rw [this, pow_succ]; ring
    have h3_1 : 3 ^ (e3 - 1) = 9 * 3 ^ (e3 - 3) := by
      have : e3 - 1 = (e3 - 3) + 2 := by omega
      rw [this, pow_add]; ring
    have hx1_eq : x1 = 77 * c := by dsimp only [x1, c]; rw [pow_succ]; ring
    have hx2_eq : x2 = 189 * c := by dsimp only [x2, c]; rw [h3_split, pow_succ]; ring
    have hx3_eq : x3 = 231 * c := by dsimp only [x3, c]; rw [h3_2, pow_succ]; ring
    have hx4_eq : x4 = 297 * c := hm_eq
    have hx5_eq : x5 = 693 * c := by dsimp only [x5, c]; rw [h3_1, pow_succ]; ring
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h ⟨3 ^ (e3 - 3) * 11, by dsimp only [x1]; ring⟩
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - hx1_eq hx2_eq hc_ge heq; omega
      · exact hndvd x2 hm ⟨3 ^ e3, by dsimp only [x2]; ring⟩
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx2_eq hx3_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - hx1_eq hx3_eq hc_ge heq; omega
        · exact hndvd x3 hm ⟨3 ^ (e3 - 2) * 11, by dsimp only [x3]; ring⟩
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx3_eq hx4_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx2_eq hx4_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · clear * - hx1_eq hx4_eq hc_ge heq; omega
          · have hlt := (hA_sub x4 hm).2; dsimp only [x4] at hlt; omega
    have hx5_nmem : x5 ∉ insert x4 (insert x3 (insert x2 (insert x1 A))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx4_eq hx5_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx3_eq hx5_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - hx2_eq hx5_eq hc_ge heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | hm
            · clear * - hx1_eq hx5_eq hc_ge heq; omega
            · exact hndvd x5 hm ⟨3 ^ (e3 - 1) * 11, by dsimp only [x5]; ring⟩
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    set A5 := insert x5 A4
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hS4 : ∑ d ∈ A4, d = x4 + ∑ d ∈ A3, d := Finset.sum_insert hx4_nmem
    have hS5 : ∑ d ∈ A5, d = x5 + ∑ d ∈ A4, d := Finset.sum_insert hx5_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hx1_eq hc_ge; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hc_ge; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hc_ge; omega) hcov2
    have hcov4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hc_ge; omega) hcov3
    have hcov5 := cover_insert_sym hx5_nmem (by rw [hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hc_ge; omega) hcov4
    have hnext_eq : 3 ^ e3 * 7 ^ (2 + (k + 1)) * 11 = 2079 * c := by
      have : 2 + (k + 1) = e + 1 := by omega
      rw [this, pow_succ, h3_split]; dsimp only [c]; ring
    refine ⟨A5, ?_, ?_, hcov5⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by rw [hx5_eq]; ring⟩, by rw [hx5_eq]; clear * - hc_ge; omega⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by rw [hx4_eq]; ring⟩, by rw [hx4_eq]; clear * - hc_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨⟨9, by rw [hx3_eq]; ring⟩, by rw [hx3_eq]; clear * - hc_ge; omega⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact ⟨⟨11, by rw [hx2_eq]; ring⟩, by rw [hx2_eq]; clear * - hc_ge; omega⟩
            · rcases Finset.mem_insert.mp h4 with rfl | hm
              · exact ⟨⟨27, by rw [hx1_eq]; ring⟩, by rw [hx1_eq]; clear * - hc_ge; omega⟩
              · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
                rw [hm_eq] at hdvd hlt
                exact ⟨dvd_trans hdvd ⟨7, by ring⟩, by clear * - hlt hc_ge; omega⟩
    · rw [hnext_eq, hS5, hS4, hS3, hS2, hS1, hx1_eq, hx2_eq, hx3_eq, hx4_eq, hx5_eq]
      clear * - hA_rat hm_eq hc_ge; omega

private lemma cover_mul_eleven_pow (e3 e7 : ℕ) (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 ^ e3 * 7 ^ e7 * 11 ^ (1 + k) ∧ d < 3 ^ e3 * 7 ^ e7 * 11 ^ (1 + k)) ∧
      3 ^ e3 * 7 ^ e7 * 11 ^ (1 + k) ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    obtain ⟨A, hsub, hrat, hcov⟩ := cover_mul_seven_pow e3 he3 (e7 - 2)
    have h2 : 2 + (e7 - 2) = e7 := by omega
    rw [h2] at hsub hrat
    refine ⟨A, ?_, ?_, hcov⟩
    · simpa using hsub
    · simpa using hrat
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_eleven_pow e3 e7 he3 he7 k
    set e := 1 + k
    have he_ge1 : 1 ≤ e := by omega
    set c := 3 ^ (e3 - 3) * 7 ^ (e7 - 2) * 11 ^ e
    have hc_ge : 33 ≤ c := by
      have h1 : 3 ≤ 3 ^ (e3 - 3) := le_pow_of_pos (by decide) (by omega)
      have h2 : 1 ≤ 7 ^ (e7 - 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      have h3 : 11 ≤ 11 ^ e := le_pow_of_pos (by decide) he_ge1
      dsimp only [c]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have h3_split : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
      have : e3 = 3 + (e3 - 3) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have h7_split : 7 ^ e7 = 49 * 7 ^ (e7 - 2) := by
      have : e7 = 2 + (e7 - 2) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hm_eq : 3 ^ e3 * 7 ^ e7 * 11 ^ e = 1323 * c := by
      dsimp only [c]; rw [h3_split, h7_split]; ring
    have hndvd : ∀ d ∈ A, ¬ 11 ^ (e + 1) ∣ d := fun d hd h11d => by
      have h1 := dvd_trans h11d (hA_sub d hd).1
      have hcop : (11 ^ (e + 1)).Coprime (3 ^ e3 * 7 ^ e7) :=
        (((by decide : Nat.Coprime 11 3).pow_right e3).mul_right
          ((by decide : Nat.Coprime 11 7).pow_right e7)).pow_left (e + 1)
      have h2 : 11 ^ (e + 1) ∣ 11 ^ e := hcop.dvd_of_dvd_mul_left h1
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 11 ^ e < 11 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    have h3_2 : 3 ^ (e3 - 2) = 3 * 3 ^ (e3 - 3) := by
      have : e3 - 2 = (e3 - 3) + 1 := by omega
      rw [this, pow_succ]; ring
    have h3_1 : 3 ^ (e3 - 1) = 9 * 3 ^ (e3 - 3) := by
      have : e3 - 1 = (e3 - 3) + 2 := by omega
      rw [this, pow_add]; ring
    have h7_1 : 7 ^ (e7 - 1) = 7 * 7 ^ (e7 - 2) := by
      have : e7 - 1 = (e7 - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    set x1 := 3 ^ e3 * 7 ^ (e7 - 2) * 11 ^ (e + 1)
    set x2 := 3 ^ (e3 - 3) * 7 ^ e7 * 11 ^ (e + 1)
    set x3 := 3 ^ (e3 - 1) * 7 ^ (e7 - 1) * 11 ^ (e + 1)
    set x4 := 3 ^ e3 * 7 ^ e7 * 11 ^ e
    set x5 := 3 ^ (e3 - 2) * 7 ^ e7 * 11 ^ (e + 1)
    set x6 := 3 ^ e3 * 7 ^ (e7 - 1) * 11 ^ (e + 1)
    set x7 := 3 ^ (e3 - 1) * 7 ^ e7 * 11 ^ (e + 1)
    have hx1_eq : x1 = 297 * c := by dsimp only [x1, c]; rw [h3_split, pow_succ]; ring
    have hx2_eq : x2 = 539 * c := by dsimp only [x2, c]; rw [h7_split, pow_succ]; ring
    have hx3_eq : x3 = 693 * c := by dsimp only [x3, c]; rw [h3_1, h7_1, pow_succ]; ring
    have hx4_eq : x4 = 1323 * c := hm_eq
    have hx5_eq : x5 = 1617 * c := by dsimp only [x5, c]; rw [h3_2, h7_split, pow_succ]; ring
    have hx6_eq : x6 = 2079 * c := by dsimp only [x6, c]; rw [h3_split, h7_1, pow_succ]; ring
    have hx7_eq : x7 = 4851 * c := by dsimp only [x7, c]; rw [h3_1, h7_split, pow_succ]; ring
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h ⟨3 ^ e3 * 7 ^ (e7 - 2), by dsimp only [x1]; ring⟩
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - hx1_eq hx2_eq hc_ge heq; omega
      · exact hndvd x2 hm ⟨3 ^ (e3 - 3) * 7 ^ e7, by dsimp only [x2]; ring⟩
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx2_eq hx3_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - hx1_eq hx3_eq hc_ge heq; omega
        · exact hndvd x3 hm ⟨3 ^ (e3 - 1) * 7 ^ (e7 - 1), by dsimp only [x3]; ring⟩
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx3_eq hx4_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx2_eq hx4_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · clear * - hx1_eq hx4_eq hc_ge heq; omega
          · have hlt := (hA_sub x4 hm).2; dsimp only [x4] at hlt; omega
    have hx5_nmem : x5 ∉ insert x4 (insert x3 (insert x2 (insert x1 A))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx4_eq hx5_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx3_eq hx5_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - hx2_eq hx5_eq hc_ge heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | hm
            · clear * - hx1_eq hx5_eq hc_ge heq; omega
            · exact hndvd x5 hm ⟨3 ^ (e3 - 2) * 7 ^ e7, by dsimp only [x5]; ring⟩
    have hx6_nmem : x6 ∉ insert x5 (insert x4 (insert x3 (insert x2 (insert x1 A)))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx5_eq hx6_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx4_eq hx6_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - hx3_eq hx6_eq hc_ge heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | h4
            · clear * - hx2_eq hx6_eq hc_ge heq; omega
            · rcases Finset.mem_insert.mp h4 with heq | hm
              · clear * - hx1_eq hx6_eq hc_ge heq; omega
              · exact hndvd x6 hm ⟨3 ^ e3 * 7 ^ (e7 - 1), by dsimp only [x6]; ring⟩
    have hx7_nmem : x7 ∉ insert x6 (insert x5 (insert x4 (insert x3 (insert x2 (insert x1 A))))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - hx6_eq hx7_eq hc_ge heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - hx5_eq hx7_eq hc_ge heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - hx4_eq hx7_eq hc_ge heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | h4
            · clear * - hx3_eq hx7_eq hc_ge heq; omega
            · rcases Finset.mem_insert.mp h4 with heq | h5
              · clear * - hx2_eq hx7_eq hc_ge heq; omega
              · rcases Finset.mem_insert.mp h5 with heq | hm
                · clear * - hx1_eq hx7_eq hc_ge heq; omega
                · exact hndvd x7 hm ⟨3 ^ (e3 - 1) * 7 ^ e7, by dsimp only [x7]; ring⟩
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    set A5 := insert x5 A4
    set A6 := insert x6 A5
    set A7 := insert x7 A6
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hS4 : ∑ d ∈ A4, d = x4 + ∑ d ∈ A3, d := Finset.sum_insert hx4_nmem
    have hS5 : ∑ d ∈ A5, d = x5 + ∑ d ∈ A4, d := Finset.sum_insert hx5_nmem
    have hS6 : ∑ d ∈ A6, d = x6 + ∑ d ∈ A5, d := Finset.sum_insert hx6_nmem
    have hS7 : ∑ d ∈ A7, d = x7 + ∑ d ∈ A6, d := Finset.sum_insert hx7_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hx1_eq hc_ge; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hc_ge; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hc_ge; omega) hcov2
    have hcov4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hc_ge; omega) hcov3
    have hcov5 := cover_insert_sym hx5_nmem (by rw [hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hc_ge; omega) hcov4
    have hcov6 := cover_insert_sym hx6_nmem (by rw [hS5, hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hx6_eq hc_ge; omega) hcov5
    have hcov7 := cover_insert_sym hx7_nmem (by rw [hS6, hS5, hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hx6_eq hx7_eq hc_ge; omega) hcov6
    have hnext_eq : 3 ^ e3 * 7 ^ e7 * 11 ^ (1 + (k + 1)) = 14553 * c := by
      have : 1 + (k + 1) = e + 1 := by omega
      rw [this, pow_succ, h3_split, h7_split]; dsimp only [c]; ring
    refine ⟨A7, ?_, ?_, hcov7⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by rw [hx7_eq]; ring⟩, by rw [hx7_eq]; clear * - hc_ge; omega⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by rw [hx6_eq]; ring⟩, by rw [hx6_eq]; clear * - hc_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨⟨9, by rw [hx5_eq]; ring⟩, by rw [hx5_eq]; clear * - hc_ge; omega⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact ⟨⟨11, by rw [hx4_eq]; ring⟩, by rw [hx4_eq]; clear * - hc_ge; omega⟩
            · rcases Finset.mem_insert.mp h4 with rfl | h5
              · exact ⟨⟨21, by rw [hx3_eq]; ring⟩, by rw [hx3_eq]; clear * - hc_ge; omega⟩
              · rcases Finset.mem_insert.mp h5 with rfl | h6
                · exact ⟨⟨27, by rw [hx2_eq]; ring⟩, by rw [hx2_eq]; clear * - hc_ge; omega⟩
                · rcases Finset.mem_insert.mp h6 with rfl | hm
                  · exact ⟨⟨49, by rw [hx1_eq]; ring⟩, by rw [hx1_eq]; clear * - hc_ge; omega⟩
                  · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
                    rw [hm_eq] at hdvd hlt
                    exact ⟨dvd_trans hdvd ⟨11, by ring⟩, by clear * - hlt hc_ge; omega⟩
    · rw [hnext_eq, hS7, hS6, hS5, hS4, hS3, hS2, hS1, hx1_eq, hx2_eq, hx3_eq, hx4_eq, hx5_eq, hx6_eq, hx7_eq]
      clear * - hA_rat hm_eq hc_ge; omega

private lemma cover_step_mul_add {D F : Finset ℕ} {m q L : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hF_sub : ∀ d ∈ F, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hD_2L : 2 * L ≤ ∑ d ∈ D, d)
    (hD_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ D, d) - L → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ∧ d < m * q) ∧
      ∑ d ∈ D', d = (∑ d ∈ F, d) + q * ∑ d ∈ D, d ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) + q * (∑ d ∈ D, d) - L →
        ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ D, d
  set SF := ∑ d ∈ F, d
  let img := D.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro x hxF hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hF_sub (y * q) hxF).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ D, ∀ y ∈ D, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hF | hI
    · have h := hF_sub d hF
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right m (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hD_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by clear * - hlow hstep; omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by clear * - hD_2L; omega)
          rw [Nat.le_div_iff_mul_le (by clear * - hq; omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          clear * - hqL this; omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by clear * - hqu_le hqL; omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by clear * - hq; omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; clear * - hmod hrem hqL; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            clear * - hr_lt hq_le hstep hL; omega
          · have hu_eq : u = SD - L := min_eq_left (by clear * - hcmp; omega)
            dsimp only [r]; rw [hu_eq]; clear * - hmid hqu_le; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hD_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; clear * - hqu_le hqL; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by clear * - hD_2L; omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by clear * - hmid hqS_add hstep; omega
        have hr_hi : t - q * SD ≤ SF - L := by clear * - ht2 hqS_add hmid hstep; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; clear * - hmid hqS_add hstep; omega

/-- Iterated symbolic self-lifting across `q ^ r`, preserving `m ≤ 2 * S` (`L = 27`). -/
private lemma cover_pow_self {D : Finset ℕ} {m q : ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 43659 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 27 + q * 27 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 27 ≤ t → t ≤ (∑ d ∈ D, d) - 27 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ D', d) - 27 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
    rw [hcop.gcd_eq_one] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    clear * - hle hq; omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 27 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 27) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · rw [hD'_sum]; exact hD'_cov

private lemma lift_all_symbolic {e3 e7 e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 n Delta : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he11 : 1 ≤ e11) (he37 : 1 ≤ e37)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_def : n = 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hp1_small : 60 * p1 < 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37)
    (hp2_small : 60 * p2 < 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1)
    (hp3_small : 60 * p3 < 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2)
    (hp4_small : 60 * p4 < 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hDelta_ge : 27 ≤ Delta) (hDelta_ratio : 10 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  obtain ⟨D0, hD0_sub, hD0_rat, hD0_cov⟩ := cover_mul_eleven_pow e3 e7 he3 he7 (e11 - 1)
  have h11_eq : 1 + (e11 - 1) = e11 := by omega
  rw [h11_eq] at hD0_sub hD0_rat
  have hm0_ge : 43659 ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 := by
    calc 43659 = 3 ^ 4 * 7 ^ 2 * 11 ^ 1 := by decide
      _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he3) (Nat.pow_le_pow_right (by decide) he7))
          (Nat.pow_le_pow_right (by decide) he11)
  have hcop_M0 : ∀ {q : ℕ}, q.Prime → 11 < q → q.Coprime (3 ^ e3 * 7 ^ e7 * 11 ^ e11) := fun {q} hqp hq11 =>
    ((((prime_coprime_of_lt (by decide) hqp (by clear * - hq11; omega)).symm.pow_right e3).mul_right
      ((prime_coprime_of_lt (by decide) hqp (by clear * - hq11; omega)).symm.pow_right e7)).mul_right
      ((prime_coprime_of_lt (by decide) hqp hq11).symm.pow_right e11))
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self (q := 37) e37 (by decide) hm0_ge (hcop_M0 (by decide) (by decide))
      (by clear * - hm0_ge hD0_rat; omega) hD0_sub hD0_rat hD0_cov
  have hm1_ge : 1615383 ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 := by
    calc 1615383 = 43659 * 37 := by decide
      _ ≤ (3 ^ e3 * 7 ^ e7 * 11 ^ e11) * 37 ^ e37 := Nat.mul_le_mul hm0_ge (le_pow_of_pos (by decide) he37)
  have hcop_B : ∀ {q : ℕ}, q.Prime → 37 < q → q.Coprime (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37) := fun {q} hqp hq37 =>
    (hcop_M0 hqp (by clear * - hq37; omega)).mul_right
      ((prime_coprime_of_lt (by decide) hqp hq37).symm.pow_right e37)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hm1_ge; omega)
      (hcop_B hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hm1_ge hD1_rat hp1_small; omega) hD1_sub hD1_rat hD1_cov
  have hm2_ge : 134076789 ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 := by
    calc 134076789 = 1615383 * 83 := by decide
      _ ≤ (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37) * p1 ^ a1 :=
          Nat.mul_le_mul hm1_ge (le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1))
  have hcop_p2 : p2.Coprime (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1) :=
    (hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).symm.pow_right a1)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hm2_ge; omega)
      hcop_p2 (by clear * - hm2_ge hD2_rat hp2_small; omega) hD2_sub hD2_rat hD2_cov
  have hm3_ge : 11396527065 ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 := by
    calc 11396527065 = 134076789 * 85 := by decide
      _ ≤ (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1) * p2 ^ a2 :=
          Nat.mul_le_mul hm2_ge (le_trans (by clear * - hp1_lo hp12; omega)
            (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2))
  have hcop_p3 : p3.Coprime (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2) :=
    ((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).symm.pow_right a2)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hm3_ge; omega)
      hcop_p3 (by clear * - hm3_ge hD3_rat hp3_small; omega) hD3_sub hD3_rat hD3_cov
  have hm4_ge : 991497854655 ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 991497854655 = 11396527065 * 87 := by decide
      _ ≤ (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
          Nat.mul_le_mul hm3_ge (le_trans (by clear * - hp1_lo hp12 hp23; omega)
            (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3))
  have hcop_p4 : p4.Coprime (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    (((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).symm.pow_right a2)).mul_right
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).symm.pow_right a3)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hm4_ge; omega)
      hcop_p4 (by clear * - hm4_ge hD4_rat hp4_small; omega) hD4_sub hD4_rat hD4_cov
  rw [← hn_def] at hD5_sub hD5_rat
  have hn_ge : 991497854655 ≤ n := by
    rw [hn_def]
    exact le_trans hm4_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))))
  have hDelta_hi : Delta ≤ (∑ d ∈ D5, d) - 27 := by clear * - hDelta_ratio hD5_rat hn_ge; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD5_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD5_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Pure-`ℕ` kernel certificate for `Δ ∈ {2, 6, 26}` -/

private def badMod (s : ℕ) : Bool :=
  s % 7 == 0 || s % 11 == 0 || s % 37 == 0 || s % 9 == 0

private def checkA4Ge2 (m3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow4, sig4 =>
    if m3 * pow4 >= LIMIT then true
    else
      let nn := m3 * pow4
      let sn := s3 * sig4
      let bad := sn > 2 * nn && (let d := sn - 2 * nn; d == 2 || d == 6 || d == 26)
      if bad then false
      else
        let pow4' := pow4 * p4
        checkA4Ge2 m3 s3 p4 fuel pow4' (sig4 + pow4')

private def checkA4Eq1 (m3 s3 D3 p3 delta : ℕ) : Bool :=
  if s3 <= delta then true
  else
    let num := s3 - delta
    if num % D3 != 0 then true
    else
      let p4 := num / D3
      if p4 <= p3 || m3 * p4 >= LIMIT then true
      else if p4 % 2 == 0 || p4 % 3 == 0 then true
      else false

private def checkLeaf (m3 s3 p3 : ℕ) : Bool :=
  let D3 := 2 * m3 - s3
  checkA4Eq1 m3 s3 D3 p3 2 &&
  checkA4Eq1 m3 s3 D3 p3 6 &&
  checkA4Eq1 m3 s3 D3 p3 26 &&
  (let p4 := s3 / D3 + 1
   if p4 <= p3 || m3 * p4 * p4 >= LIMIT then true
   else checkA4Ge2 m3 s3 p4 12 (p4 * p4) (1 + p4 + p4 * p4))

private def checkA3 (m2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow3, sig3 =>
    let m3 := m2 * pow3
    if m3 * (p3 + 2) >= LIMIT then true
    else
      let s3 := s2 * sig3
      let ok := if s3 >= 2 * m3 || badMod s3 then true else checkLeaf m3 s3 p3
      if !ok then false
      else
        let pow3' := pow3 * p3
        checkA3 m2 s2 p3 fuel pow3' (sig3 + pow3')

private def checkP3List (m2 s2 p2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if p3 <= p2 then checkP3List m2 s2 p2 rest
    else if m2 * p3 * (p3 + 2) >= LIMIT then true
    else if s2 * p3 * p3 <= 2 * m2 * (p3 - 1) * (p3 - 1) then true
    else checkA3 m2 s2 p3 12 p3 (1 + p3) && checkP3List m2 s2 p2 rest

private def p3List : List ℕ := [
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
  743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
  863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
  997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237,
  1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
  1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
  1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913,
  1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063,
  2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341,
  2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621
]

private def checkA2 (m1 s1 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow2, sig2 =>
    let m2 := m1 * pow2
    if m2 * (p2 + 2) * (p2 + 4) >= LIMIT then true
    else
      let s2 := s1 * sig2
      let ok :=
        if s2 >= 2 * m2 || badMod s2 then true
        else
          (m2 * 2624 * 2626 >= LIMIT || s2 * 2624 * 2624 <= 2 * m2 * 2623 * 2623) &&
          checkP3List m2 s2 p2 p3List
      if !ok then false
      else
        let pow2' := pow2 * p2
        checkA2 m1 s1 p2 fuel pow2' (sig2 + pow2')

private def checkP2List (m1 s1 p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 <= p1 then checkP2List m1 s1 p1 rest
    else if m1 * p2 * (p2 + 2) * (p2 + 4) >= LIMIT then true
    else if s1 * p2 * p2 * p2 <= 2 * m1 * (p2 - 1) * (p2 - 1) * (p2 - 1) then true
    else checkA2 m1 s1 p2 12 p2 (1 + p2) && checkP2List m1 s1 p1 rest

private def p2List : List ℕ := [
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
  743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
  863, 877, 881, 883, 887, 907, 911, 919
]

private def checkA1 (B sB p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow1, sig1 =>
    let m1 := B * pow1
    if m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) >= LIMIT then true
    else
      let s1 := sB * sig1
      let ok :=
        if s1 >= 2 * m1 || badMod s1 then true
        else
          (m1 * 923 * 925 * 927 >= LIMIT || s1 * 923 * 923 * 923 <= 2 * m1 * 922 * 922 * 922) &&
          checkP2List m1 s1 p1 p2List
      if !ok then false
      else
        let pow1' := pow1 * p1
        checkA1 B sB p1 fuel pow1' (sig1 + pow1')

private def checkP1List (B sB : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) >= LIMIT then true
    else if sB * p1 * p1 * p1 * p1 <= 2 * B * (p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1) then true
    else checkA1 B sB p1 12 p1 (1 + p1) && checkP1List B sB rest

private def p1List : List ℕ := [
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367
]

private def checkE37 (m3711 s3711 : ℕ) : List ℕ → Bool
  | [] => true
  | e37 :: rest =>
    let B := m3711 * 37 ^ e37
    if B * (83 * 85 * 87 * 89) >= LIMIT then true
    else
      let sB := s3711 * sigmaPE 37 e37
      let ok := if badMod sB then true else checkP1List B sB p1List
      ok && checkE37 m3711 s3711 rest

private def checkE11 (m37 s37 : ℕ) : List ℕ → Bool
  | [] => true
  | e11 :: rest =>
    let m3711 := m37 * 11 ^ e11
    if m3711 * (37 * 83 * 85 * 87 * 89) >= LIMIT then true
    else
      let s3711 := s37 * sigmaPE 11 e11
      let ok := if badMod s3711 then true else checkE37 m3711 s3711 [1, 2, 3, 4, 5]
      ok && checkE11 m37 s37 rest

private def checkE7 (m3 s3 : ℕ) : List ℕ → Bool
  | [] => true
  | e7 :: rest =>
    let m37 := m3 * 7 ^ e7
    if m37 * (11 * 37 * 83 * 85 * 87 * 89) >= LIMIT then true
    else
      let s37 := s3 * sigmaPE 7 e7
      let ok := if badMod s37 then true else checkE11 m37 s37 [1, 2, 3, 4, 5, 6, 7]
      ok && checkE7 m3 s3 rest

private def checkE3 (e3 : ℕ) : Bool :=
  let s3 := sigmaPE 3 e3
  if badMod s3 then true
  else checkE7 (3 ^ e3) s3 [2, 3, 4, 5, 6, 7, 8, 9, 10]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma mem_primeList_of_sieve {lo len : ℕ} {ps : List ℕ}
    (hsieve : (List.range len).all
      (fun k => let p := lo + k; smallDivs.any (fun d => decide (p % d = 0)) || ps.contains p) = true)
    {p : ℕ} (hp_p : p.Prime) (hp_gt53 : 53 < p) (hlo : lo ≤ p) (hhi : p < lo + len) :
    p ∈ ps := by
  have hk_mem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hsieve (p - lo) hk_mem
  have hadd : lo + (p - lo) = p := by omega
  dsimp only at h1
  rw [hadd, Bool.or_eq_true] at h1
  rcases h1 with hdvd | hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdvd
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_rng : 2 ≤ d ∧ d ≤ 53 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases (Nat.dvd_prime hp_p).mp hd_dvd with h1 | heq
    · omega
    · omega
  · exact List.contains_iff_mem.mp hmem

private lemma p1List_sieve :
    (List.range 288).all (fun k => let p := 83 + k; smallDivs.any (fun d => decide (p % d = 0)) || p1List.contains p) = true := by
  decide +kernel

private lemma p2List_sieve :
    (List.range 838).all (fun k => let p := 85 + k; smallDivs.any (fun d => decide (p % d = 0)) || p2List.contains p) = true := by
  decide +kernel

private lemma p3List_sieve :
    (List.range 2537).all (fun k => let p := 87 + k; smallDivs.any (fun d => decide (p % d = 0)) || p3List.contains p) = true := by
  decide +kernel

private def isAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (a < b) && isAsc (b :: tl)

private lemma pairwise_lt_of_isAsc : ∀ L : List ℕ, isAsc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: tl, h => by
    unfold isAsc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isAsc (b :: tl) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxtl)

private lemma p1List_pw : p1List.Pairwise (· < ·) := pairwise_lt_of_isAsc p1List (by decide +kernel)
private lemma p2List_pw : p2List.Pairwise (· < ·) := pairwise_lt_of_isAsc p2List (by decide +kernel)
private lemma p3List_pw : p3List.Pairwise (· < ·) := pairwise_lt_of_isAsc p3List (by decide +kernel)

private lemma e3_6_ok : checkE3 6 = true := by decide +kernel
private lemma e3_7_ok : checkE3 7 = true := by decide +kernel
private lemma e3_rest_ok : ([4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].all checkE3) = true := by decide +kernel

private lemma all_e3_ok {e3 : ℕ} (hlo : 4 ≤ e3) (hhi : e3 ≤ 18) : checkE3 e3 = true := by
  have hmem : e3 = 6 ∨ e3 = 7 ∨ e3 ∈ [4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases hmem with rfl | rfl | hm
  · exact e3_6_ok
  · exact e3_7_ok
  · exact List.all_eq_true.mp e3_rest_ok e3 hm

/- ### Part 5: Soundness of `checkE3` -/

private lemma badMod_false_of_ndvd {s : ℕ}
    (h7 : ¬ 7 ∣ s) (h11 : ¬ 11 ∣ s) (h37 : ¬ 37 ∣ s) (h9 : ¬ 9 ∣ s) :
    badMod s = false := by
  unfold badMod
  have hm7 : s % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have hm11 : s % 11 ≠ 0 := fun h => h11 (Nat.dvd_of_mod_eq_zero h)
  have hm37 : s % 37 ≠ 0 := fun h => h37 (Nat.dvd_of_mod_eq_zero h)
  have hm9 : s % 9 ≠ 0 := fun h => h9 (Nat.dvd_of_mod_eq_zero h)
  simp [hm7, hm11, hm37, hm9]

private lemma badMod_false_of_dvd {a b : ℕ} (h : badMod (a * b) = false) : badMod a = false := by
  unfold badMod at h ⊢
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro h0; exact h.1.1.1 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b))
  · intro h0; exact h.1.1.2 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b))
  · intro h0; exact h.1.2 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b))
  · intro h0; exact h.2 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b))

private lemma abund_lt_2_two {m2 s2 q p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hs2 : 0 < s2)
    (hcap : s2 * q * q ≤ 2 * m2 * (q - 1) * (q - 1)) :
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m2 * p3 ^ a3 * p4 ^ a4) := by
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt h3 h4
  have hmul : ((q - 1) * (q - 1)) * (s2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1)) * (2 * (m2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1)) * (s2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = s2 * (((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < s2 * ((q * p3 ^ a3) * (q * p4 ^ a4)) := Nat.mul_lt_mul_of_pos_left hprod hs2
      _ = (s2 * q * q) * (p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * m2 * (q - 1) * (q - 1)) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1)) * (2 * (m2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma abund_lt_2_three {m1 s1 q p2 a2 p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp2 : q ≤ p2) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hs1 : 0 < s1)
    (hcap : s1 * q * q * q ≤ 2 * m1 * (q - 1) * (q - 1) * (q - 1)) :
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h2 := sigmaPE_le_ratio hq hqp2 (a := a2)
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4
  have hmul : ((q - 1) * (q - 1) * (q - 1)) * (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1) * (q - 1)) * (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1) * (q - 1)) * (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = s1 * (((q - 1) * sigmaPE p2 a2) * ((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < s1 * ((q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4)) := Nat.mul_lt_mul_of_pos_left hprod hs1
      _ = (s1 * q * q * q) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * m1 * (q - 1) * (q - 1) * (q - 1)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1) * (q - 1)) * (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma abund_lt_2_four {B sB q p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp1 : q ≤ p1) (hqp2 : q ≤ p2) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hsB : 0 < sB)
    (hcap : sB * q * q * q * q ≤ 2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) :
    sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h1 := sigmaPE_le_ratio hq hqp1 (a := a1)
  have h2 := sigmaPE_le_ratio hq hqp2 (a := a2)
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  have hmul : ((q - 1) * (q - 1) * (q - 1) * (q - 1)) *
      (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1) * (q - 1) * (q - 1)) * (2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1) * (q - 1) * (q - 1)) *
          (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = sB * (((q - 1) * sigmaPE p1 a1) * ((q - 1) * sigmaPE p2 a2) *
            ((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < sB * ((q * p1 ^ a1) * (q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left hprod hsB
      _ = (sB * q * q * q * q) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1) * (q - 1) * (q - 1)) * (2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma checkA4Ge2_sound {m3 s3 p4 : ℕ} (hp4 : 2 ≤ p4) :
    ∀ fuel k, checkA4Ge2 m3 s3 p4 fuel (p4 ^ k) (sigmaPE p4 k) = true →
      ∀ a4, k ≤ a4 → m3 * p4 ^ a4 < LIMIT →
        let nn := m3 * p4 ^ a4
        let sn := s3 * sigmaPE p4 a4
        sn > 2 * nn →
        let d := sn - 2 * nn
        (d = 2 ∨ d = 6 ∨ d = 26) → False
  | 0, _, hck => by simp [checkA4Ge2] at hck
  | fuel + 1, k, hck => by
    intro a4 hka hlt nn sn hab d hd
    unfold checkA4Ge2 at hck
    have hlt_k : m3 * p4 ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) hka)) hlt
    have hnotge : ¬ (m3 * p4 ^ k ≥ LIMIT) := by omega
    rw [if_neg hnotge] at hck
    by_cases heq : a4 = k
    · subst heq
      have hbad : (decide (s3 * sigmaPE p4 a4 > 2 * (m3 * p4 ^ a4)) &&
          ((s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4) == 2) ||
           (s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4) == 6) ||
           (s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4) == 26))) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hab, ?_⟩
        rcases hd with h2 | h6 | h26
        · simp [d, sn, nn] at h2; simp [h2]
        · simp [d, sn, nn] at h6; simp [h6]
        · simp [d, sn, nn] at h26; simp [h26]
      change (if _ then false else _) = true at hck
      rw [if_pos hbad] at hck; cases hck
    · set bad : Bool :=
        decide (s3 * sigmaPE p4 k > 2 * (m3 * p4 ^ k)) &&
        ((s3 * sigmaPE p4 k - 2 * (m3 * p4 ^ k) == 2) ||
         (s3 * sigmaPE p4 k - 2 * (m3 * p4 ^ k) == 6) ||
         (s3 * sigmaPE p4 k - 2 * (m3 * p4 ^ k) == 26))
      have hck_if : (if bad = true then false else checkA4Ge2 m3 s3 p4 fuel (p4 ^ k * p4) (sigmaPE p4 k + p4 ^ k * p4)) = true := hck
      have hnext : checkA4Ge2 m3 s3 p4 fuel (p4 ^ k * p4) (sigmaPE p4 k + p4 ^ k * p4) = true := by
        cases h : bad
        · simpa [h] using hck_if
        · simp [h] at hck_if
      have hpow : p4 ^ k * p4 = p4 ^ (k + 1) := by ring
      have hsig : sigmaPE p4 k + p4 ^ (k + 1) = sigmaPE p4 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA4Ge2_sound hp4 fuel (k + 1) hnext a4 (by omega) hlt hab hd

private lemma checkA4Eq1_sound {m3 s3 p3 p4 delta : ℕ}
    (hck : checkA4Eq1 m3 s3 (2 * m3 - s3) p3 delta = true)
    (hs3_lt : s3 < 2 * m3) (hp4_p : p4.Prime) (hp34 : p3 < p4) (hp4_gt3 : 3 < p4)
    (hlt : m3 * p4 < LIMIT) (heq : s3 * (p4 + 1) = 2 * (m3 * p4) + delta) : False := by
  set D3 := 2 * m3 - s3
  have hD3_pos : 0 < D3 := by dsimp only [D3]; omega
  have hmul : D3 * p4 = s3 - delta := by
    have h1 : s3 * p4 + s3 = 2 * m3 * p4 + delta := by linarith
    have h2 : (2 * m3 - s3) * p4 + s3 * p4 = 2 * m3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
    dsimp only [D3]; omega
  have hs3_gt : delta < s3 := by
    have : 0 < D3 * p4 := Nat.mul_pos hD3_pos (by omega)
    omega
  have hmod0 : (s3 - delta) % D3 = 0 := by rw [← hmul]; exact Nat.mul_mod_right D3 p4
  have hdiv : (s3 - delta) / D3 = p4 := by rw [← hmul, mul_comm]; exact Nat.mul_div_cancel p4 hD3_pos
  have hp4_odd : p4 % 2 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4_p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have hp4_nd3 : p4 % 3 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4_p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  unfold checkA4Eq1 at hck
  have h1 : ¬ (s3 ≤ delta) := by omega
  have h2 : ¬ ((s3 - delta) % D3 != 0) := by simp [hmod0]
  have h3 : ¬ (decide (p4 ≤ p3) || decide (m3 * p4 ≥ LIMIT)) = true := by simp; omega
  have h4 : ¬ (p4 % 2 == 0 || p4 % 3 == 0) = true := by simp [hp4_odd, hp4_nd3]
  rw [if_neg h1] at hck
  dsimp only at hck
  rw [if_neg h2] at hck
  rw [hdiv] at hck
  change (if (decide (p4 ≤ p3) || decide (m3 * p4 ≥ LIMIT)) = true then true
    else if (p4 % 2 == 0 || p4 % 3 == 0) = true then true else false) = true at hck
  rw [if_neg h3, if_neg h4] at hck
  cases hck

private lemma checkLeaf_sound {m3 s3 p3 p4 a4 : ℕ}
    (hck : checkLeaf m3 s3 p3 = true)
    (hs3_lt : s3 < 2 * m3) (hp34 : p3 < p4) (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha4 : 1 ≤ a4)
    (hlt : m3 * p4 ^ a4 < LIMIT)
    (hab : 2 * (m3 * p4 ^ a4) < s3 * sigmaPE p4 a4)
    (hdef_p4 : 2 ≤ a4 → s3 * (p4 + 1) < 2 * (m3 * p4))
    (hd : let d := s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4); d = 2 ∨ d = 6 ∨ d = 26) : False := by
  unfold checkLeaf at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hc2, hc6⟩, hc26⟩, hcge2⟩
  by_cases ha1 : a4 = 1
  · subst ha1
    have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hpow1 : p4 ^ 1 = p4 := pow_one p4
    rw [hsig1, hpow1] at hab hd
    rw [hpow1] at hlt
    rcases hd with h2 | h6 | h26
    · exact checkA4Eq1_sound hc2 hs3_lt hp4_p hp34 hp4_gt3 hlt (by omega)
    · exact checkA4Eq1_sound hc6 hs3_lt hp4_p hp34 hp4_gt3 hlt (by omega)
    · exact checkA4Eq1_sound hc26 hs3_lt hp4_p hp34 hp4_gt3 hlt (by omega)
  · have ha4_ge2 : 2 ≤ a4 := by omega
    have hdef1 := hdef_p4 ha4_ge2
    set D3 := 2 * m3 - s3
    have hD3_pos : 0 < D3 := by dsimp only [D3]; omega
    have hlo : s3 < D3 * p4 := by
      have h1 : (2 * m3 - s3) * p4 + s3 * p4 = 2 * m3 * p4 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
      dsimp only [D3]; nlinarith
    have hhi : D3 * (p4 - 1) < s3 := by
      have hsig_lt := sigmaPE_lt_mul p4 a4 (by omega)
      have h1 : (p4 - 1) * (2 * (m3 * p4 ^ a4)) < (p4 - 1) * (s3 * sigmaPE p4 a4) :=
        Nat.mul_lt_mul_of_pos_left hab (by omega)
      have h2 : (p4 - 1) * (s3 * sigmaPE p4 a4) < s3 * (p4 * p4 ^ a4) := by
        calc (p4 - 1) * (s3 * sigmaPE p4 a4) = s3 * ((p4 - 1) * sigmaPE p4 a4) := by ring
          _ < s3 * (p4 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hsig_lt (by
              by_contra h0; have : s3 = 0 := by omega
              subst this; simp at hab)
      have h3 : (2 * m3 * (p4 - 1)) * p4 ^ a4 < (s3 * p4) * p4 ^ a4 := by
        calc (2 * m3 * (p4 - 1)) * p4 ^ a4 = (p4 - 1) * (2 * (m3 * p4 ^ a4)) := by ring
          _ < s3 * (p4 * p4 ^ a4) := lt_trans h1 h2
          _ = (s3 * p4) * p4 ^ a4 := by ring
      have h4 : 2 * m3 * (p4 - 1) < s3 * p4 := Nat.lt_of_mul_lt_mul_right h3
      have h5 : (2 * m3 - s3) * (p4 - 1) + s3 * (p4 - 1) = 2 * m3 * (p4 - 1) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
      have h6 : s3 * (p4 - 1) + s3 = s3 * p4 := by
        have : (p4 - 1) + 1 = p4 := by omega
        calc s3 * (p4 - 1) + s3 = s3 * ((p4 - 1) + 1) := by ring
          _ = s3 * p4 := by rw [this]
      dsimp only [D3]; omega
    have hp4_eq : p4 = s3 / D3 + 1 := by
      have hmod := (Nat.div_add_mod s3 D3).symm
      have hrem : s3 % D3 < D3 := Nat.mod_lt s3 hD3_pos
      have hge : s3 / D3 + 1 ≤ p4 := by
        by_contra hc
        have hle : p4 ≤ s3 / D3 := by omega
        have : D3 * p4 ≤ D3 * (s3 / D3) := Nat.mul_le_mul_left D3 hle
        omega
      have hle : p4 ≤ s3 / D3 + 1 := by
        by_contra hc
        have hge2 : s3 / D3 + 1 ≤ p4 - 1 := by omega
        have : D3 * (s3 / D3 + 1) ≤ D3 * (p4 - 1) := Nat.mul_le_mul_left D3 hge2
        have : D3 * (s3 / D3) + D3 ≤ D3 * (p4 - 1) := by linarith
        omega
      omega
    have hlt2 : m3 * p4 * p4 < LIMIT := by
      calc m3 * p4 * p4 = m3 * p4 ^ 2 := by ring
        _ ≤ m3 * p4 ^ a4 := Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) ha4_ge2)
        _ < LIMIT := hlt
    rw [← hp4_eq] at hcge2
    have hnot : ¬ (decide (p4 ≤ p3) || decide (m3 * p4 * p4 ≥ LIMIT)) = true := by simp; omega
    change (if (decide (p4 ≤ p3) || decide (m3 * p4 * p4 ≥ LIMIT)) = true then true else _) = true at hcge2
    rw [if_neg hnot] at hcge2
    have hsq : p4 * p4 = p4 ^ 2 := by ring
    have hsig2 : 1 + p4 + p4 ^ 2 = sigmaPE p4 2 := by simp [sigmaPE]
    rw [hsq, hsig2] at hcge2
    exact checkA4Ge2_sound (by omega) 12 2 hcge2 a4 ha4_ge2 hlt hab hd

private lemma checkA3_sound {m2 s2 p3 p4 a4 : ℕ} (hp3_ge : 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA3 m2 s2 p3 fuel (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ a3, k ≤ a3 →
        m2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        s2 * sigmaPE p3 a3 < 2 * (m2 * p3 ^ a3) →
        badMod (s2 * sigmaPE p3 a3) = false →
        2 * (m2 * p3 ^ a3 * p4 ^ a4) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → s2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m2 * p3 ^ a3 * p4)) →
        (let d := s2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m2 * p3 ^ a3 * p4 ^ a4);
          d = 2 ∨ d = 6 ∨ d = 26) → False
  | 0, _, hck => by simp [checkA3] at hck
  | fuel + 1, k, hck => by
    intro a3 hka hlt hs3_lt hbm hab hdef4 hd
    unfold checkA3 at hck
    have hlt_k : m2 * p3 ^ k * (p3 + 2) < LIMIT := by
      calc m2 * p3 ^ k * (p3 + 2) ≤ m2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left m2 (Nat.pow_le_pow_right (by omega) hka))
              (le_trans hp34 (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (m2 * p3 ^ k * (p3 + 2) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if decide (s2 * sigmaPE p3 k ≥ 2 * (m2 * p3 ^ k)) || badMod (s2 * sigmaPE p3 k)
      then true else checkLeaf (m2 * p3 ^ k) (s2 * sigmaPE p3 k) p3
    have hck_if : (if (!ok) = true then false else checkA3 m2 s2 p3 fuel (p3 ^ k * p3) (sigmaPE p3 k + p3 ^ k * p3)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA3 m2 s2 p3 fuel (p3 ^ k * p3) (sigmaPE p3 k + p3 ^ k * p3) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a3 = k
    · subst heq
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm]; omega)] at hok_true
      exact checkLeaf_sound hok_true hs3_lt (by omega) hp4_p hp4_gt3 ha4 hlt hab hdef4 hd
    · have hpow : p3 ^ k * p3 = p3 ^ (k + 1) := by ring
      have hsig : sigmaPE p3 k + p3 ^ (k + 1) = sigmaPE p3 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA3_sound hp3_ge hp34 hp4_p hp4_gt3 ha4 fuel (k + 1) hnext a3 (by omega) hlt hs3_lt hbm hab hdef4 hd

private lemma checkP3List_sound {m2 s2 p2 p3 a3 p4 a4 : ℕ}
    (hs2_pos : 0 < s2) (hp2_ge : 2 ≤ p2) (hp23 : p2 < p3) (hp34 : p3 + 2 ≤ p4)
    (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) →
      checkP3List m2 s2 p2 ps = true → p3 ∈ ps →
      m2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      s2 * sigmaPE p3 a3 < 2 * (m2 * p3 ^ a3) →
      badMod (s2 * sigmaPE p3 a3) = false →
      2 * (m2 * p3 ^ a3 * p4 ^ a4) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → s2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m2 * p3 ^ a3 * p4)) →
      (let d := s2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m2 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 6 ∨ d = 26) → False
  | [], _, _, hmem => by simp at hmem
  | q :: rest, hpw, hck, hmem => by
    intro hlt hs3_lt hbm hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hqp3 : q ≤ p3 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p3 hrest)
    unfold checkP3List at hck
    by_cases hq_le : q ≤ p2
    · rw [if_pos hq_le] at hck
      have hne : p3 ≠ q := by omega
      have hrest : p3 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hne
        · exact hr
      exact checkP3List_sound hs2_pos hp2_ge hp23 hp34 hp4_p hp4_gt3 ha3 ha4 rest hpw_cons.2 hck hrest
        hlt hs3_lt hbm hab hdef4 hd
    · rw [if_neg hq_le] at hck
      have hnot_lim : ¬ (m2 * q * (q + 2) ≥ LIMIT) := by
        have hle : m2 * q * (q + 2) ≤ m2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m2 (le_trans hqp3 (le_pow_of_pos (by omega) ha3)))
            (le_trans (by omega : q + 2 ≤ p4) (le_pow_of_pos (by omega) ha4))
        omega
      rw [if_neg hnot_lim] at hck
      have hnot_ab : ¬ (s2 * q * q ≤ 2 * m2 * (q - 1) * (q - 1)) := fun hcap => by
        have hlt2 := abund_lt_2_two (a3 := a3) (a4 := a4) (by omega : 2 ≤ q) hqp3 (by omega : q ≤ p4) hs2_pos hcap
        omega
      rw [if_neg hnot_ab, Bool.and_eq_true] at hck
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hck1 : checkA3 m2 s2 p3 12 (p3 ^ 1) (sigmaPE p3 1) = true := by
          simpa [pow_one, sigmaPE, add_comm] using hck.1
        exact checkA3_sound (by omega) hp34 hp4_p hp4_gt3 ha4 12 1 hck1 a3 ha3 hlt hs3_lt hbm hab hdef4 hd
      · exact checkP3List_sound hs2_pos hp2_ge hp23 hp34 hp4_p hp4_gt3 ha3 ha4 rest hpw_cons.2 hck.2 hrest
          hlt hs3_lt hbm hab hdef4 hd

private lemma checkA2_sound {m1 s1 p2 p3 a3 p4 a4 : ℕ}
    (hs1_pos : 0 < s1) (hp2_ge : 85 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA2 m1 s1 p2 fuel (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ a2, k ≤ a2 →
        m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
        s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (m1 * p2 ^ a2 * p3 ^ a3) →
        badMod (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false →
        2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4)) →
        (let d := s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
          d = 2 ∨ d = 6 ∨ d = 26) → False
  | 0, _, hck => by simp [checkA2] at hck
  | fuel + 1, k, hck => by
    intro a2 hka hlt hs2_lt hs3_lt hbm3 hab hdef4 hd
    unfold checkA2 at hck
    have hlt_k : m1 * p2 ^ k * (p2 + 2) * (p2 + 4) < LIMIT := by
      calc m1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left m1 (Nat.pow_le_pow_right (by omega) hka))
                (le_trans hp23 (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : p2 + 4 ≤ p4) (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (m1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if decide (s1 * sigmaPE p2 k ≥ 2 * (m1 * p2 ^ k)) || badMod (s1 * sigmaPE p2 k) then true
      else
        (decide (m1 * p2 ^ k * 2624 * 2626 ≥ LIMIT) ||
          decide (s1 * sigmaPE p2 k * 2624 * 2624 ≤ 2 * (m1 * p2 ^ k) * 2623 * 2623)) &&
        checkP3List (m1 * p2 ^ k) (s1 * sigmaPE p2 k) p2 p3List
    have hck_if : (if (!ok) = true then false else checkA2 m1 s1 p2 fuel (p2 ^ k * p2) (sigmaPE p2 k + p2 ^ k * p2)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA2 m1 s1 p2 fuel (p2 ^ k * p2) (sigmaPE p2 k + p2 ^ k * p2) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a2 = k
    · subst heq
      have hbm2 : badMod (s1 * sigmaPE p2 a2) = false := badMod_false_of_dvd hbm3
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm2]; omega)] at hok_true
      have hok := hok_true
      rw [Bool.and_eq_true, Bool.or_eq_true] at hok
      have hp3_lt : p3 < 2624 := by
        by_contra hge
        rcases hok.1 with hlim | habc
        · have hlim' : LIMIT ≤ m1 * p2 ^ a2 * 2624 * 2626 := of_decide_eq_true hlim
          have hle : m1 * p2 ^ a2 * 2624 * 2626 ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (by omega) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : 2626 ≤ p4) (le_pow_of_pos (by omega) ha4))
          omega
        · have hcap : s1 * sigmaPE p2 a2 * 2624 * 2624 ≤ 2 * (m1 * p2 ^ a2) * 2623 * 2623 := of_decide_eq_true habc
          have hs2_pos : 0 < s1 * sigmaPE p2 a2 := Nat.mul_pos hs1_pos (sigmaPE_pos p2 a2)
          have hlt2 := abund_lt_2_two (q := 2624) (a3 := a3) (a4 := a4)
            (by decide) (by omega : 2624 ≤ p3) (by omega : 2624 ≤ p4) hs2_pos hcap
          omega
      have hp3_mem : p3 ∈ p3List := mem_primeList_of_sieve p3List_sieve hp3_p (by omega) (by omega) (by omega)
      exact checkP3List_sound (Nat.mul_pos hs1_pos (sigmaPE_pos p2 a2)) (by omega) (by omega) hp34
        hp4_p (by omega) ha3 ha4 p3List p3List_pw hok.2 hp3_mem hlt hs3_lt hbm3 hab hdef4 hd
    · have hpow : p2 ^ k * p2 = p2 ^ (k + 1) := by ring
      have hsig : sigmaPE p2 k + p2 ^ (k + 1) = sigmaPE p2 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA2_sound hs1_pos hp2_ge hp23 hp34 hp3_p hp4_p ha3 ha4 fuel (k + 1) hnext a2 (by omega)
        hlt hs2_lt hs3_lt hbm3 hab hdef4 hd

private lemma checkP2List_sound {m1 s1 p1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hs1_pos : 0 < s1) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) →
      checkP2List m1 s1 p1 ps = true → p2 ∈ ps →
      m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (m1 * p2 ^ a2 * p3 ^ a3) →
      badMod (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false →
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4)) →
      (let d := s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 6 ∨ d = 26) → False
  | [], _, _, hmem => by simp at hmem
  | q :: rest, hpw, hck, hmem => by
    intro hlt hs2_lt hs3_lt hbm3 hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hqp2 : q ≤ p2 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p2 hrest)
    unfold checkP2List at hck
    by_cases hq_le : q ≤ p1
    · rw [if_pos hq_le] at hck
      have hrest : p2 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · omega
        · exact hr
      exact checkP2List_sound hs1_pos hp1_ge hp12 hp23 hp34 hp3_p hp4_p ha2 ha3 ha4 rest hpw_cons.2 hck hrest
        hlt hs2_lt hs3_lt hbm3 hab hdef4 hd
    · rw [if_neg hq_le] at hck
      have hnot_lim : ¬ (m1 * q * (q + 2) * (q + 4) ≥ LIMIT) := by
        have hle : m1 * q * (q + 2) * (q + 4) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left m1 (le_trans hqp2 (le_pow_of_pos (by omega) ha2)))
              (le_trans (by omega : q + 2 ≤ p3) (le_pow_of_pos (by omega) ha3)))
            (le_trans (by omega : q + 4 ≤ p4) (le_pow_of_pos (by omega) ha4))
        omega
      rw [if_neg hnot_lim] at hck
      have hnot_ab : ¬ (s1 * q * q * q ≤ 2 * m1 * (q - 1) * (q - 1) * (q - 1)) := fun hcap => by
        have hlt3 := abund_lt_2_three (a2 := a2) (a3 := a3) (a4 := a4)
          (by omega : 2 ≤ q) hqp2 (by omega : q ≤ p3) (by omega : q ≤ p4) hs1_pos hcap
        omega
      rw [if_neg hnot_ab, Bool.and_eq_true] at hck
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hck1 : checkA2 m1 s1 p2 12 (p2 ^ 1) (sigmaPE p2 1) = true := by
          simpa [pow_one, sigmaPE, add_comm] using hck.1
        exact checkA2_sound hs1_pos (by omega) hp23 hp34 hp3_p hp4_p ha3 ha4 12 1 hck1 a2 ha2
          hlt hs2_lt hs3_lt hbm3 hab hdef4 hd
      · exact checkP2List_sound hs1_pos hp1_ge hp12 hp23 hp34 hp3_p hp4_p ha2 ha3 ha4 rest hpw_cons.2 hck.2 hrest
          hlt hs2_lt hs3_lt hbm3 hab hdef4 hd

private lemma checkA1_sound {B sB p1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsB_pos : 0 < sB) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA1 B sB p1 fuel (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ a1, k ≤ a1 →
        B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
        badMod (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false →
        2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
          sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
          2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) →
        (let d := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
            2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
          d = 2 ∨ d = 6 ∨ d = 26) → False
  | 0, _, hck => by simp [checkA1] at hck
  | fuel + 1, k, hck => by
    intro a1 hka hlt hs1_lt hs2_lt hs3_lt hbm3 hab hdef4 hd
    unfold checkA1 at hck
    have hlt_k : B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
      calc B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) hka))
                  (le_trans hp12 (le_pow_of_pos (by omega) ha2)))
                (le_trans (by omega : p1 + 4 ≤ p3) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : p1 + 6 ≤ p4) (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if decide (sB * sigmaPE p1 k ≥ 2 * (B * p1 ^ k)) || badMod (sB * sigmaPE p1 k) then true
      else
        (decide (B * p1 ^ k * 923 * 925 * 927 ≥ LIMIT) ||
          decide (sB * sigmaPE p1 k * 923 * 923 * 923 ≤ 2 * (B * p1 ^ k) * 922 * 922 * 922)) &&
        checkP2List (B * p1 ^ k) (sB * sigmaPE p1 k) p1 p2List
    have hck_if : (if (!ok) = true then false else checkA1 B sB p1 fuel (p1 ^ k * p1) (sigmaPE p1 k + p1 ^ k * p1)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA1 B sB p1 fuel (p1 ^ k * p1) (sigmaPE p1 k + p1 ^ k * p1) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a1 = k
    · subst heq
      have hbm1 : badMod (sB * sigmaPE p1 a1) = false := badMod_false_of_dvd (badMod_false_of_dvd hbm3)
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm1]; omega)] at hok_true
      have hok := hok_true
      rw [Bool.and_eq_true, Bool.or_eq_true] at hok
      have hp2_lt : p2 < 923 := by
        by_contra hge
        rcases hok.1 with hlim | habc
        · have hlim' : LIMIT ≤ B * p1 ^ a1 * 923 * 925 * 927 := of_decide_eq_true hlim
          have hle : B * p1 ^ a1 * 923 * 925 * 927 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (by omega) (le_pow_of_pos (by omega) ha2)))
                (le_trans (by omega : 925 ≤ p3) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : 927 ≤ p4) (le_pow_of_pos (by omega) ha4))
          omega
        · have hcap : sB * sigmaPE p1 a1 * 923 * 923 * 923 ≤ 2 * (B * p1 ^ a1) * 922 * 922 * 922 := of_decide_eq_true habc
          have hs1_pos : 0 < sB * sigmaPE p1 a1 := Nat.mul_pos hsB_pos (sigmaPE_pos p1 a1)
          have hlt3 := abund_lt_2_three (q := 923) (a2 := a2) (a3 := a3) (a4 := a4)
            (by decide) (by omega : 923 ≤ p2) (by omega : 923 ≤ p3) (by omega : 923 ≤ p4) hs1_pos hcap
          omega
      have hp2_mem : p2 ∈ p2List := mem_primeList_of_sieve p2List_sieve hp2_p (by omega) (by omega) (by omega)
      exact checkP2List_sound (Nat.mul_pos hsB_pos (sigmaPE_pos p1 a1)) hp1_ge hp12 hp23 hp34
        hp3_p hp4_p ha2 ha3 ha4 p2List p2List_pw hok.2 hp2_mem hlt hs2_lt hs3_lt hbm3 hab hdef4 hd
    · have hpow : p1 ^ k * p1 = p1 ^ (k + 1) := by ring
      have hsig : sigmaPE p1 k + p1 ^ (k + 1) = sigmaPE p1 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA1_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha2 ha3 ha4 fuel (k + 1) hnext a1 (by omega)
        hlt hs1_lt hs2_lt hs3_lt hbm3 hab hdef4 hd

private lemma checkP1List_sound {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsB_pos : 0 < sB) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ x ∈ ps, 83 ≤ x) →
      checkP1List B sB ps = true → p1 ∈ ps →
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
      badMod (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false →
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
        2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) →
      (let d := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
          2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 6 ∨ d = 26) → False
  | [], _, _, _, hmem => by simp at hmem
  | q :: rest, hpw, hge83, hck, hmem => by
    intro hlt hs1_lt hs2_lt hs3_lt hbm3 hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hq83 : 83 ≤ q := hge83 q (List.mem_cons_self ..)
    have hqp1 : q ≤ p1 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p1 hrest)
    unfold checkP1List at hck
    have hnot_lim : ¬ (B * q * (q + 2) * (q + 4) * (q + 6) ≥ LIMIT) := by
      have hle : B * q * (q + 2) * (q + 4) * (q + 6) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left B (le_trans hqp1 (le_pow_of_pos (by omega) ha1)))
              (le_trans (by omega : q + 2 ≤ p2) (le_pow_of_pos (by omega) ha2)))
            (le_trans (by omega : q + 4 ≤ p3) (le_pow_of_pos (by omega) ha3)))
          (le_trans (by omega : q + 6 ≤ p4) (le_pow_of_pos (by omega) ha4))
      omega
    rw [if_neg hnot_lim] at hck
    have hnot_ab : ¬ (sB * q * q * q * q ≤ 2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) := fun hcap => by
      have hlt4 := abund_lt_2_four (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
        (by omega : 2 ≤ q) hqp1 (by omega : q ≤ p2) (by omega : q ≤ p3) (by omega : q ≤ p4) hsB_pos hcap
      omega
    rw [if_neg hnot_ab, Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hck1 : checkA1 B sB p1 12 (p1 ^ 1) (sigmaPE p1 1) = true := by
        simpa [pow_one, sigmaPE, add_comm] using hck.1
      exact checkA1_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha2 ha3 ha4 12 1 hck1 a1 ha1
        hlt hs1_lt hs2_lt hs3_lt hbm3 hab hdef4 hd
    · exact checkP1List_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha1 ha2 ha3 ha4
        rest hpw_cons.2 (fun x hx => hge83 x (List.mem_cons_of_mem _ hx)) hck.2 hrest
        hlt hs1_lt hs2_lt hs3_lt hbm3 hab hdef4 hd

private lemma checkE37_sound {m3711 s3711 e37 : ℕ} :
    ∀ es : List ℕ, es.Pairwise (· < ·) →
      checkE37 m3711 s3711 es = true → e37 ∈ es →
      m3711 * 37 ^ e37 * (83 * 85 * 87 * 89) < LIMIT →
      badMod (s3711 * sigmaPE 37 e37) = false →
      checkP1List (m3711 * 37 ^ e37) (s3711 * sigmaPE 37 e37) p1List = true
  | [], _, _, hmem => by simp at hmem
  | e :: rest, hpw, hck, hmem => by
    intro hlt hbm
    have hpw_cons := List.pairwise_cons.mp hpw
    have he_le : e ≤ e37 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 e37 hr)
    unfold checkE37 at hck
    have hnot : ¬ (m3711 * 37 ^ e * (83 * 85 * 87 * 89) ≥ LIMIT) := by
      have hle : m3711 * 37 ^ e * (83 * 85 * 87 * 89) ≤ m3711 * 37 ^ e37 * (83 * 85 * 87 * 89) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he_le))
      omega
    dsimp only at hck
    rw [if_neg hnot, Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 := hck.1
      rw [hbm] at h1; simpa using h1
    · exact checkE37_sound rest hpw_cons.2 hck.2 hr hlt hbm

private lemma checkE11_sound {m37 s37 e11 : ℕ} :
    ∀ es : List ℕ, es.Pairwise (· < ·) →
      checkE11 m37 s37 es = true → e11 ∈ es →
      m37 * 11 ^ e11 * (37 * 83 * 85 * 87 * 89) < LIMIT →
      badMod (s37 * sigmaPE 11 e11) = false →
      checkE37 (m37 * 11 ^ e11) (s37 * sigmaPE 11 e11) [1, 2, 3, 4, 5] = true
  | [], _, _, hmem => by simp at hmem
  | e :: rest, hpw, hck, hmem => by
    intro hlt hbm
    have hpw_cons := List.pairwise_cons.mp hpw
    have he_le : e ≤ e11 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 e11 hr)
    unfold checkE11 at hck
    have hnot : ¬ (m37 * 11 ^ e * (37 * 83 * 85 * 87 * 89) ≥ LIMIT) := by
      have hle : m37 * 11 ^ e * (37 * 83 * 85 * 87 * 89) ≤ m37 * 11 ^ e11 * (37 * 83 * 85 * 87 * 89) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he_le))
      omega
    dsimp only at hck
    rw [if_neg hnot, Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 := hck.1
      rw [hbm] at h1; simpa using h1
    · exact checkE11_sound rest hpw_cons.2 hck.2 hr hlt hbm

private lemma checkE7_sound {m3 s3 e7 : ℕ} :
    ∀ es : List ℕ, es.Pairwise (· < ·) →
      checkE7 m3 s3 es = true → e7 ∈ es →
      m3 * 7 ^ e7 * (11 * 37 * 83 * 85 * 87 * 89) < LIMIT →
      badMod (s3 * sigmaPE 7 e7) = false →
      checkE11 (m3 * 7 ^ e7) (s3 * sigmaPE 7 e7) [1, 2, 3, 4, 5, 6, 7] = true
  | [], _, _, hmem => by simp at hmem
  | e :: rest, hpw, hck, hmem => by
    intro hlt hbm
    have hpw_cons := List.pairwise_cons.mp hpw
    have he_le : e ≤ e7 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 e7 hr)
    unfold checkE7 at hck
    have hnot : ¬ (m3 * 7 ^ e * (11 * 37 * 83 * 85 * 87 * 89) ≥ LIMIT) := by
      have hle : m3 * 7 ^ e * (11 * 37 * 83 * 85 * 87 * 89) ≤ m3 * 7 ^ e7 * (11 * 37 * 83 * 85 * 87 * 89) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he_le))
      omega
    dsimp only at hck
    rw [if_neg hnot, Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 := hck.1
      rw [hbm] at h1; simpa using h1
    · exact checkE7_sound rest hpw_cons.2 hck.2 hr hlt hbm

/- ### Part 6: Master box closure -/

private lemma box_false {e3 e7 e11 e37 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he11 : 1 ≤ e11) (he37 : 1 ≤ e37)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_lo : 83 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_p : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt_raw : n < 10 ^ 21) (hWeird : n.Weird)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hn_lt : n < LIMIT := by rw [← ten_pow_21_eq_LIMIT]; exact hn_lt_raw
  have hp2_lo : 85 ≤ p2 := by clear * - hp1_lo hp12; omega
  have hp3_lo : 87 ≤ p3 := by clear * - hp2_lo hp23; omega
  have hp4_lo : 89 ≤ p4 := by clear * - hp3_lo hp34; omega
  set B := 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37
  set A1 := B * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  set A3 := A2 * p3 ^ a3
  have hB_ge : 1615383 ≤ B := by
    dsimp only [B]
    calc 1615383 = 3 ^ 4 * 7 ^ 2 * 11 ^ 1 * 37 ^ 1 := by decide
      _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 := Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he3) (Nat.pow_le_pow_right (by decide) he7))
            (Nat.pow_le_pow_right (by decide) he11))
          (Nat.pow_le_pow_right (by decide) he37)
  have hA1_ge : 134076789 ≤ A1 := by
    dsimp only [A1]
    calc 134076789 = 1615383 * 83 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge (le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1))
  have hA2_ge : 11396527065 ≤ A2 := by
    dsimp only [A2]
    calc 11396527065 = 134076789 * 85 := by decide
      _ ≤ A1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge (le_trans hp2_lo (le_pow_of_pos (by clear * - hp2_lo; omega) ha2))
  have hA3_ge : 991497854655 ≤ A3 := by
    dsimp only [A3]
    calc 991497854655 = 11396527065 * 87 := by decide
      _ ≤ A2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge (le_trans hp3_lo (le_pow_of_pos (by clear * - hp3_lo; omega) ha3))
  have hn_pos : 0 < n := by
    rw [hn_def]
    exact Nat.mul_pos (by clear * - hA3_ge; omega)
      (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp4_lo; omega)))
  -- Coprimality & divisor sum factorizations
  have hcop_B_q : ∀ {q : ℕ}, q.Prime → 37 < q → B.Coprime q := fun {q} hqp hq37 =>
    ((((prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).pow_left e3).mul_left
      ((prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).pow_left e7)).mul_left
      ((prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).pow_left e11)).mul_left
      ((prime_coprime_of_lt (by decide) hqp hq37).pow_left e37)
  have hsigB : ∑ d ∈ B.divisors, d = sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 := by
    dsimp only [B]
    have hc37 : (3 ^ e3 * 7 ^ e7 * 11 ^ e11).Coprime (37 ^ e37) :=
      ((((by decide : Nat.Coprime 3 37).pow_left e3).mul_left
        ((by decide : Nat.Coprime 7 37).pow_left e7)).mul_left
        ((by decide : Nat.Coprime 11 37).pow_left e11)).pow_right e37
    have hc11 : (3 ^ e3 * 7 ^ e7).Coprime (11 ^ e11) :=
      (((by decide : Nat.Coprime 3 11).pow_left e3).mul_left
        ((by decide : Nat.Coprime 7 11).pow_left e7)).pow_right e11
    have hc7 : (3 ^ e3).Coprime (7 ^ e7) := ((by decide : Nat.Coprime 3 7).pow_left e3).pow_right e7
    rw [sum_divisors_mul_coprime hc37, sum_divisors_mul_coprime hc11, sum_divisors_mul_coprime hc7,
      sum_divisors_prime_pow (by decide : Nat.Prime 3) e3,
      sum_divisors_prime_pow (by decide : Nat.Prime 7) e7,
      sum_divisors_prime_pow (by decide : Nat.Prime 11) e11,
      sum_divisors_prime_pow (by decide : Nat.Prime 37) e37]
  set sB := sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37
  have hsB_pos : 0 < sB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sigmaPE_pos 3 e3) (sigmaPE_pos 7 e7)) (sigmaPE_pos 11 e11)) (sigmaPE_pos 37 e37)
  have hcop_B_p1 : B.Coprime (p1 ^ a1) := (hcop_B_q hp1_p (by clear * - hp1_lo; omega)).pow_right a1
  have hcop_A1_p2 : A1.Coprime (p2 ^ a2) :=
    ((hcop_B_q hp2_p (by clear * - hp2_lo; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1)).pow_right a2
  have hcop_A2_p3 : A2.Coprime (p3 ^ a3) :=
    (((hcop_B_q hp3_p (by clear * - hp3_lo; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2)).pow_right a3
  have hcop_A3_p4 : A3.Coprime (p4 ^ a4) :=
    ((((hcop_B_q hp4_p (by clear * - hp4_lo; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)).pow_right a4
  have hsigA1 : ∑ d ∈ A1.divisors, d = sB * sigmaPE p1 a1 := by
    dsimp only [A1]; rw [sum_divisors_mul_coprime hcop_B_p1, hsigB, sum_divisors_prime_pow hp1_p a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]; rw [sum_divisors_mul_coprime hcop_A1_p2, hsigA1, sum_divisors_prime_pow hp2_p a2]
  have hsigA3 : ∑ d ∈ A3.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    dsimp only [A3]; rw [sum_divisors_mul_coprime hcop_A2_p3, hsigA2, sum_divisors_prime_pow hp3_p a3]
  have hsign : ∑ d ∈ n.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_def, sum_divisors_mul_coprime hcop_A3_p4, hsigA3, sum_divisors_prime_pow hp4_p a4]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hratio : 10 * ∑ d ∈ n.divisors, d < 21 * n := by
    rw [hsign, hn_def]; exact bound_delta_ratio hp1_lo hp2_lo hp3_lo hp4_lo
  have hDelta_ratio : 10 * Delta < n := by clear * - hab_n hratio; omega
  -- Close all Delta ≥ 27 symbolically!
  by_cases hDelta_ge : 27 ≤ Delta
  · have hp1_sm := bound_p1_small hB_ge (by clear * - hp1_lo; omega) ha1 (by clear * - hp12; omega) ha2
      (by clear * - hp23; omega) ha3 (by clear * - hp34; omega) ha4 hn_def hn_lt
    have hp2_sm := bound_p2_small hA1_ge (by clear * - hp2_lo; omega) ha2 (by clear * - hp23; omega) ha3
      (by clear * - hp34; omega) ha4 hn_def hn_lt
    have hp3_sm := bound_p3_small hA2_ge (by clear * - hp3_lo; omega) ha3 (by clear * - hp34; omega) ha4 hn_def hn_lt
    have hp4_sm := bound_p4_small hA3_ge (by clear * - hp4_lo; omega) ha4 hn_def hn_lt
    obtain ⟨T, hT_sub, hT_sum⟩ := lift_all_symbolic he3 he7 he11 he37 ha1 ha2 ha3
      hp1_p hp2_p hp3_p hp4_p hp1_lo hp12 hp23 hp34 hn_def hp1_sm hp2_sm hp3_sm hp4_sm hDelta_ge hDelta_ratio
    exact not_weird_of_excess_subset hn_pos hWeird T hT_sub hT_sum
  -- Remaining case: Delta < 27
  have hDelta_lt27 : Delta < 27 := by clear * - hDelta_ge; omega
  have h43659_dvd : 43659 ∣ n := by
    have h43 : 43659 ∣ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 := by
      have : (43659 : ℕ) = 3 ^ 4 * 7 ^ 2 * 11 ^ 1 := by decide
      rw [this]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 he3) (Nat.pow_dvd_pow 7 he7)) (Nat.pow_dvd_pow 11 he11)
    rw [hn_def]
    exact dvd_trans h43 ⟨37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have h43659_lt_n : 43659 < n := by
    have hge : 991497854655 ≤ n := by
      rw [hn_def]
      exact le_trans hA3_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp4_lo; omega))))
    clear * - hge; omega
  -- Close Delta ∈ [3, 4] and Delta ∈ [7, 25] directly via seed43659
  have hnot_34 : ¬ (3 ≤ Delta ∧ Delta ≤ 4) := fun ⟨h1, h2⟩ => by
    obtain ⟨hsub, _, hcov⟩ := seed_valid seed43659_low4_ok
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov Delta h1 h2
    exact not_weird_of_excess_subset hn_pos hWeird T
      (fun d hd => Nat.mem_properDivisors.mpr ⟨dvd_trans (hsub d (hT_sub hd)).1 h43659_dvd,
        lt_trans (hsub d (hT_sub hd)).2 h43659_lt_n⟩) hT_sum
  have hnot_725 : ¬ (7 ≤ Delta ∧ Delta ≤ 25) := fun ⟨h1, h2⟩ => by
    obtain ⟨hsub, _, hcov⟩ := seed_valid seed43659_low25_ok
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov Delta h1 h2
    exact not_weird_of_excess_subset hn_pos hWeird T
      (fun d hd => Nat.mem_properDivisors.mpr ⟨dvd_trans (hsub d (hT_sub hd)).1 h43659_dvd,
        lt_trans (hsub d (hT_sub hd)).2 h43659_lt_n⟩) hT_sum
  -- At least one exponent is odd ⇒ 2 ∣ σ(n) ⇒ Delta is even!
  have h2_sig : 2 ∣ ∑ d ∈ n.divisors, d := by
    by_cases hodd : Odd e3 ∨ Odd e7 ∨ Odd e11 ∨ Odd e37 ∨ Odd a1 ∨ Odd a2 ∨ Odd a3 ∨ Odd a4
    · rw [hsign]; dsimp only [sB]
      rcases hodd with ho | ho | ho | ho | ho | ho | ho | ho
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (two_dvd_sigmaPE_of_odd (by decide) ho) _) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (two_dvd_sigmaPE_of_odd (by decide) ho) _) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (two_dvd_sigmaPE_of_odd (by decide) ho) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd (by decide) ho) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hp1_odd ho) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hp2_odd ho) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hp3_odd ho) _) _
      · exact dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hp4_odd ho) _
    · exfalso
      have he11_2 : 2 ≤ e11 := by
        by_contra hc; have : e11 = 1 := by clear * - he11 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inl (by rw [this]; decide))))
      have he37_2 : 2 ≤ e37 := by
        by_contra hc; have : e37 = 1 := by clear * - he37 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inr (Or.inl (by rw [this]; decide)))))
      have ha1_2 : 2 ≤ a1 := by
        by_contra hc; have : a1 = 1 := by clear * - ha1 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [this]; decide))))))
      have ha2_2 : 2 ≤ a2 := by
        by_contra hc; have : a2 = 1 := by clear * - ha2 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [this]; decide)))))))
      have ha3_2 : 2 ≤ a3 := by
        by_contra hc; have : a3 = 1 := by clear * - ha3 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [this]; decide))))))))
      have ha4_2 : 2 ≤ a4 := by
        by_contra hc; have : a4 = 1 := by clear * - ha4 hc; omega
        exact hodd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [this]; decide))))))))
      have hbig : LIMIT ≤ n := by
        rw [hn_def]
        calc LIMIT ≤ 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 37 ^ 2 * 83 ^ 2 * 85 ^ 2 * 87 ^ 2 * 89 ^ 2 := by norm_num [LIMIT]
          _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
              have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
              have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 7) he7
              have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) he11_2
              have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) he37_2
              have h5 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by clear * - hp1_lo; omega) ha1_2)
              have h6 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right (by clear * - hp2_lo; omega) ha2_2)
              have h7 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right (by clear * - hp3_lo; omega) ha3_2)
              have h8 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right (by clear * - hp4_lo; omega) ha4_2)
              gcongr
      exact Nat.not_lt_of_ge hbig hn_lt
  have hDelta_even : Delta % 2 = 0 := by
    obtain ⟨m, hm⟩ := h2_sig
    have hD : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
    clear * - hab_n hm hD; omega
  have hDelta_26 : Delta = 2 ∨ Delta = 6 ∨ Delta = 26 := by
    have hpos : 0 < Delta := by
      have hD : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
      clear * - hab_n hD; omega
    clear * - hpos hDelta_lt27 hDelta_even hnot_34 hnot_725; omega
  -- 7, 11, 37, 9 ∣ n and none divides 2, 6, 26 ⇒ badMod (∑ d ∈ n.divisors, d) = false
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by
    have hD : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
    clear * - hab_n hD; omega
  have hndvd_of : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 26 → ¬ q ∣ ∑ d ∈ n.divisors, d :=
    fun {q} hqn h2 h6 h26 hqsig => by
      rw [hsig_eq] at hqsig
      have hqd : q ∣ Delta := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp hqsig
      rcases hDelta_26 with h | h | h <;> rw [h] at hqd
      · exact h2 hqd
      · exact h6 hqd
      · exact h26 hqd
  have h37_dvd_n : 37 ∣ n := by
    rw [hn_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_trans (by decide : 37 ∣ 37 ^ 1) (Nat.pow_dvd_pow 37 he37)) _) _) _) _) _
  have hbm_n : badMod (∑ d ∈ n.divisors, d) = false := badMod_false_of_ndvd
    (hndvd_of (dvd_trans (by decide : 7 ∣ 43659) h43659_dvd) (by decide) (by decide) (by decide))
    (hndvd_of (dvd_trans (by decide : 11 ∣ 43659) h43659_dvd) (by decide) (by decide) (by decide))
    (hndvd_of h37_dvd_n (by decide) (by decide) (by decide))
    (hndvd_of (dvd_trans (by decide : 9 ∣ 43659) h43659_dvd) (by decide) (by decide) (by decide))
  rw [hsign] at hbm_n
  have hbm3 : badMod (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false := badMod_false_of_dvd hbm_n
  have hbmB : badMod sB = false := badMod_false_of_dvd (badMod_false_of_dvd (badMod_false_of_dvd hbm3))
  have hbm3711 : badMod (sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11) = false := badMod_false_of_dvd hbmB
  have hbm37 : badMod (sigmaPE 3 e3 * sigmaPE 7 e7) = false := badMod_false_of_dvd hbm3711
  have hbm3_ : badMod (sigmaPE 3 e3) = false := badMod_false_of_dvd hbm37
  -- Proper-divisor deficiency for A1, A2, A3, and A3 * p4 (when a4 ≥ 2)
  have hdef_A1 : sB * sigmaPE p1 a1 < 2 * A1 := by
    rw [← hsigA1]
    apply sum_divisors_lt_of_deficient
    apply hDef A1 (Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_def]; dsimp only [A3, A2]; ring⟩, ?_⟩)
    rw [hn_def]; dsimp only [A3, A2]
    rw [show A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = A1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by ring]
    exact lt_mul_of_one_lt_right (by clear * - hA1_ge; omega) (by
      have h2 := le_trans hp2_lo (le_pow_of_pos (by clear * - hp2_lo; omega) ha2)
      have h3 := le_trans hp3_lo (le_pow_of_pos (by clear * - hp3_lo; omega) ha3)
      have h4 := le_trans hp4_lo (le_pow_of_pos (by clear * - hp4_lo; omega) ha4)
      calc 1 < 85 * 87 * 89 := by decide
        _ ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr)
  have hdef_A2 : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    rw [← hsigA2]
    apply sum_divisors_lt_of_deficient
    apply hDef A2 (Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3 * p4 ^ a4, by rw [hn_def]; dsimp only [A3]; ring⟩, ?_⟩)
    rw [hn_def]; dsimp only [A3]
    rw [show A2 * p3 ^ a3 * p4 ^ a4 = A2 * (p3 ^ a3 * p4 ^ a4) by ring]
    exact lt_mul_of_one_lt_right (by clear * - hA2_ge; omega) (by
      have h3 := le_trans hp3_lo (le_pow_of_pos (by clear * - hp3_lo; omega) ha3)
      have h4 := le_trans hp4_lo (le_pow_of_pos (by clear * - hp4_lo; omega) ha4)
      calc 1 < 87 * 89 := by decide
        _ ≤ p3 ^ a3 * p4 ^ a4 := by gcongr)
  have hdef_A3 : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * A3 := by
    rw [← hsigA3]
    apply sum_divisors_lt_of_deficient
    apply hDef A3 (Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4, by rw [hn_def]⟩, ?_⟩)
    rw [hn_def]
    exact lt_mul_of_one_lt_right (by clear * - hA3_ge; omega)
      (lt_of_lt_of_le (by decide : 1 < 89) (le_trans hp4_lo (le_pow_of_pos (by clear * - hp4_lo; omega) ha4)))
  have hdef_p4 : 2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (A3 * p4) := fun ha4_2 => by
    have hcop_A3_p4_1 : A3.Coprime p4 :=
      (((hcop_B_q hp4_p (by clear * - hp4_lo; omega)).mul_left
        ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
        ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
        ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)
    have hsig_p4_1 : ∑ d ∈ p4.divisors, d = p4 + 1 := by
      have := sum_divisors_prime_pow hp4_p 1; simpa [sigmaPE, add_comm] using this
    have hsig_A3p4 : ∑ d ∈ (A3 * p4).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by
      rw [sum_divisors_mul_coprime hcop_A3_p4_1, hsigA3, hsig_p4_1]
    rw [← hsig_A3p4]
    apply sum_divisors_lt_of_deficient
    apply hDef (A3 * p4) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩)
    · rw [hn_def]
      have hpow : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
        have : a4 = 1 + (a4 - 1) := by clear * - ha4_2; omega
        conv_lhs => rw [this, pow_add, pow_one]
      exact ⟨p4 ^ (a4 - 1), by rw [hpow]; ring⟩
    · rw [hn_def]
      have hltp : p4 < p4 ^ a4 := by
        calc p4 = p4 * 1 := (mul_one p4).symm
          _ < p4 * p4 := Nat.mul_lt_mul_of_pos_left (by clear * - hp4_lo; omega) (by clear * - hp4_lo; omega)
          _ = p4 ^ 2 := by ring
          _ ≤ p4 ^ a4 := Nat.pow_le_pow_right (by clear * - hp4_lo; omega) ha4_2
      exact Nat.mul_lt_mul_of_pos_left hltp (by clear * - hA3_ge; omega)
  -- Strict exponent caps from n < LIMIT
  have ht_ge : 83 * 85 * 87 * 89 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have h1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
    have h2 := le_trans hp2_lo (le_pow_of_pos (by clear * - hp2_lo; omega) ha2)
    have h3 := le_trans hp3_lo (le_pow_of_pos (by clear * - hp3_lo; omega) ha3)
    have h4 := le_trans hp4_lo (le_pow_of_pos (by clear * - hp4_lo; omega) ha4)
    gcongr
  have hB_tail_lt : B * (83 * 85 * 87 * 89) < LIMIT := by
    have hle : B * (83 * 85 * 87 * 89) ≤ n := by
      rw [hn_def]; dsimp only [A3, A2, A1]
      calc B * (83 * 85 * 87 * 89) ≤ B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left B ht_ge
        _ = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    clear * - hle hn_lt; omega
  have he3_le18 : e3 ≤ 18 := by
    by_contra hgt
    have hbig : LIMIT ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      calc LIMIT ≤ 3 ^ 19 * 7 ^ 2 * 11 ^ 1 * 37 ^ 1 * (83 * 85 * 87 * 89) := by norm_num [LIMIT]
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by
            have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by clear * - hgt; omega : 19 ≤ e3)
            have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 7) he7
            have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) he11
            have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) he37
            gcongr
    clear * - hbig hB_tail_lt; omega
  have he7_le10 : e7 ≤ 10 := by
    by_contra hgt
    have hbig : LIMIT ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      calc LIMIT ≤ 3 ^ 4 * 7 ^ 11 * 11 ^ 1 * 37 ^ 1 * (83 * 85 * 87 * 89) := by norm_num [LIMIT]
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by
            have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
            have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 7) (by clear * - hgt; omega : 11 ≤ e7)
            have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) he11
            have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) he37
            gcongr
    clear * - hbig hB_tail_lt; omega
  have he11_le7 : e11 ≤ 7 := by
    by_contra hgt
    have hbig : LIMIT ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      calc LIMIT ≤ 3 ^ 4 * 7 ^ 2 * 11 ^ 8 * 37 ^ 1 * (83 * 85 * 87 * 89) := by norm_num [LIMIT]
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by
            have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
            have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 7) he7
            have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) (by clear * - hgt; omega : 8 ≤ e11)
            have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) he37
            gcongr
    clear * - hbig hB_tail_lt; omega
  have he37_le5 : e37 ≤ 5 := by
    by_contra hgt
    have hbig : LIMIT ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      calc LIMIT ≤ 3 ^ 4 * 7 ^ 2 * 11 ^ 1 * 37 ^ 6 * (83 * 85 * 87 * 89) := by norm_num [LIMIT]
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by
            have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
            have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 7) he7
            have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) he11
            have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) (by clear * - hgt; omega : 6 ≤ e37)
            gcongr
    clear * - hbig hB_tail_lt; omega
  -- Apply kernel certificate chain: checkE3 → checkE7 → checkE11 → checkE37 → checkP1List!
  have hck3 : checkE3 e3 = true := all_e3_ok he3 he3_le18
  unfold checkE3 at hck3
  dsimp only at hck3
  rw [hbm3_] at hck3
  simp only [Bool.false_eq_true, ↓reduceIte] at hck3
  have he7_mem : e7 ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he7 he7_le10; omega
  have he11_mem : e11 ∈ [1, 2, 3, 4, 5, 6, 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he11 he11_le7; omega
  have he37_mem : e37 ∈ [1, 2, 3, 4, 5] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he37 he37_le5; omega
  have hlt7 : 3 ^ e3 * 7 ^ e7 * (11 * 37 * 83 * 85 * 87 * 89) < LIMIT := by
    have hle : 3 ^ e3 * 7 ^ e7 * (11 * 37 * 83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h1 := le_pow_of_pos (by decide : 1 ≤ 11) he11
      have h2 := le_pow_of_pos (by decide : 1 ≤ 37) he37
      calc 3 ^ e3 * 7 ^ e7 * (11 * 37 * 83 * 85 * 87 * 89)
          = 3 ^ e3 * 7 ^ e7 * 11 * 37 * (83 * 85 * 87 * 89) := by ring
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by gcongr
    exact lt_of_le_of_lt hle hB_tail_lt
  have hck11 := checkE7_sound [2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) hck3 he7_mem hlt7 hbm37
  have hlt11 : 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * (37 * 83 * 85 * 87 * 89) < LIMIT := by
    have hle : 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * (37 * 83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h2 := le_pow_of_pos (by decide : 1 ≤ 37) he37
      calc 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * (37 * 83 * 85 * 87 * 89)
          = 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 * (83 * 85 * 87 * 89) := by ring
        _ ≤ 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * (83 * 85 * 87 * 89) := by gcongr
    exact lt_of_le_of_lt hle hB_tail_lt
  have hck37 := checkE11_sound [1, 2, 3, 4, 5, 6, 7] (by decide) hck11 he11_mem hlt11 hbm3711
  have hckP1 := checkE37_sound [1, 2, 3, 4, 5] (by decide) hck37 he37_mem hB_tail_lt hbmB
  have hab_raw : 2 * (3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hsign, hn_def] at hab_n; exact hab_n
  have hp1_lt371 : p1 < 371 := bound_p1_lt_371 e3 e7 e11 e37 p1 a1 p2 a2 p3 a3 p4 a4
    (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) hab_raw
  have hp1_mem : p1 ∈ p1List := mem_primeList_of_sieve p1List_sieve hp1_p
    (by clear * - hp1_lo; omega) hp1_lo (by clear * - hp1_lt371; omega)
  have hp1List_ge83 : ∀ x ∈ p1List, 83 ≤ x := by decide
  have hlt_B : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by rw [← hn_def]; exact hn_lt
  have hd_B : (let d := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4); d = 2 ∨ d = 6 ∨ d = 26) := by
    dsimp only; rw [← hsign, ← hn_def]; exact hDelta_26
  exact checkP1List_sound hsB_pos hp1_lo hp12 hp23 hp34 hp2_p hp3_p hp4_p ha1 ha2 ha3 ha4
    p1List p1List_pw hp1List_ge83 hckP1 hp1_mem hlt_B hdef_A1 hdef_A2 hdef_A3 hbm3
    (by rwa [hsign, hn_def] at hab_n) hdef_p4 hd_B

end Erdos470Cutoff83H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys hcond hpair n hn_lt hWeird hDef
  clear hpair
  rcases hcond with ⟨hxs, hys_fold, hys_len⟩
  cases hxs with | cons h3 hxs =>
  cases hxs with | cons h7 hxs =>
  cases hxs with | cons h11 hxs =>
  cases hxs with | cons h37 hxs =>
  cases hxs with | nil =>
  rename_i x3 x7 x11 x37
  rcases x3 with ⟨q3, e3⟩
  rcases x7 with ⟨q7, e7⟩
  rcases x11 with ⟨q11, e11⟩
  rcases x37 with ⟨q37, e37⟩
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only at h3 h7 h11 h37 hys_fold
    rcases h3 with ⟨_, hp3, he3, _⟩
    rcases h7 with ⟨_, hp7, he7, _⟩
    rcases h11 with ⟨_, hp11, he11, _⟩
    rcases h37 with ⟨_, hp37, he37, _⟩
    rcases hp3 with rfl; rcases hp7 with rfl; rcases hp11 with rfl; rcases hp37 with rfl
    rcases hys_fold with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2,
      hp23, _, hp3_p, hp3_odd, ha3, hp34, _, hp4_p, hp4_odd, ha4, _⟩
    have hn_def :
        n = 3 ^ e3 * 7 ^ e7 * 11 ^ e11 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      ring
    exact Erdos470Cutoff83H2.box_false he3 he7 he11 he37
      hp1_p hp1_odd hp1_lo ha1 hp2_p hp2_odd hp12 ha2 hp3_p hp3_odd hp23 ha3 hp4_p hp4_odd hp34 ha4
      hn_def hn_lt hWeird hDef
  · simp at hys_len
