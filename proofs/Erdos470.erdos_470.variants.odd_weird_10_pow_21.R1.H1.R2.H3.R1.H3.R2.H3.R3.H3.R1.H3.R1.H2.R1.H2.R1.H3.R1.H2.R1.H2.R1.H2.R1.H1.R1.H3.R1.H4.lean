import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4:
-- hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, Wenjie Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main 5faa45f49300 (blob 00ad6fd65fb7491112112ff7802233c72b05774f,
-- and ancestor reductions); reuses Math Neon 3's proper-divisor deficiency bounds, certified
-- interval-coverage seed, uniform symbolic prime-power lifting, and pure-ℕ mod-30 wheel kernel framework.

/-!
# Cutoff-153 Box Closure for `3 · 5^e₅ · 7 · 31^e₃₁ · 97^e₉₇` (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4`:
`closes [(3, 1, true), (5, 3, false), (7, 1, true), (31, 1, false), (97, 1, false)] 153 3 (10 ^ 21)`.

1. For arbitrary exponents `3 ≤ e₅`, `1 ≤ e₃₁, e₉₇, a₁, a₂, a₃` and odd primes `153 ≤ p₁ < p₂ < p₃`
   (forcing `157 ≤ p₁`, `159 ≤ p₂`, `161 ≤ p₃`):
   - `1512 · σ(B) < 3007 · B` gives `10 · Δ < n` and `p₁ < 531`.
   - `B ≥ 7,893,375`, `A₁ ≥ 1,239,259,875`, `A₂ ≥ 197,042,320,125` give unconditional lifting bounds
     `25 · p₁ < B`, `25 · p₂ < A₁`, and `25 · p₃ < A₂`.
2. **All `Δ ≥ 18` close 100% symbolically** from a single certified 15-divisor seed `properDivs2625`
   (`S₀ = 2,367`, covering `[18, 2,349]`, preserving `9 · m ≤ 10 · S`), lifted across `5^{e₅ - 3}`
   by four-divisor insertion (`cover_mul_five`), then self-lifted across `31^{e₃₁}, 97^{e₉₇}, p₁^{a₁}, p₂^{a₂}, p₃^{a₃}`
   via `cover_pow_mul_add` (`L = 18`).
3. **Small excesses `Δ < 18`:**
   - `32 ∣ σ(n)` and `Odd n` give `Δ % 4 = 2`, leaving `Δ ∈ {2, 6, 10, 14}`.
   - Explicit two-divisor sums close `6 = 1 + 5` and `10 = 3 + 7`.
   - For `Δ ∈ {2, 14}`, `3 ∣ n` and `5 ∣ n` force `3 ∤ σ(n)` and `5 ∤ σ(n)` (eliminating every factor
     with `3 ∣ σ(q^e)` or `5 ∣ σ(q^e)`, restricting `a₂ = 1` to `p₂ % 30 ∈ {1, 7, 13}` and forcing
     `p₃ = sA₂ / D₂ + 1` uniquely when `a₃ ≥ 2`). Three pure-`ℕ` `decide +kernel` checks
     (`d_e5_4_ok`, `d_e5_6_ok`, `d_e5_ge7_ok`) exhaust all surviving tuples with zero hits.
-/

namespace Erdos470Cutoff153H4

private def LIMIT : ℕ := 1000000000000000000000

private lemma ten_pow_21_eq_LIMIT : (10 : ℕ) ^ 21 = LIMIT := by norm_num [LIMIT]

/- ### Part 1: Divisor-sum and weirdness helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; omega

private lemma sigmaPE_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE]
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [Nat.sub_add_cancel hp]
    calc (p - 1) * (sigmaPE p e + p ^ (e + 1)) + 1
        = ((p - 1) * sigmaPE p e + 1) + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by ring
      _ = p * p ^ (e + 1) := hmul
      _ = p ^ (e + 2) := by ring

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred_add_one (by omega : 1 ≤ p) e
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  omega

private lemma sigmaPE_ge_pow (p k : ℕ) : p ^ k ≤ sigmaPE p k := by
  cases k with
  | zero => simp [sigmaPE]
  | succ k => simp only [sigmaPE]; omega

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_divisors_eq_proper_add {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn), Finset.sum_cons, add_comm]

private lemma sum_divisors_gt_of_abundant {n : ℕ} (hab : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.not_abundant_zero hab
  have hlt : n < ∑ d ∈ n.properDivisors, d := by
    simpa [Nat.Abundant] using hab
  have hsum := sum_divisors_eq_proper_add hpos
  omega

private lemma sum_divisors_lt_of_deficient {n : ℕ} (hdef : n.Deficient) :
    ∑ d ∈ n.divisors, d < 2 * n := by
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.not_deficient_zero hdef
  have hlt : ∑ d ∈ n.properDivisors, d < n := by
    simpa [Nat.Deficient] using hdef
  have hsum := sum_divisors_eq_proper_add hpos
  omega

private lemma not_weird_of_excess_subset {n : ℕ} (hn : 0 < n) (hw : n.Weird)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hhab := sum_divisors_gt_of_abundant hw.1
  have htot := sum_divisors_eq_proper_add hn
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d = n := by
    have hsplit := Finset.sum_sdiff hT (f := fun d => d)
    omega
  exact hw.2 ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, hsdiff⟩

private lemma not_weird_of_pair {n a b : ℕ} (hn : 0 < n) (hw : n.Weird)
    (ha_dvd : a ∣ n) (ha_lt : a < n) (hb_dvd : b ∣ n) (hb_lt : b < n)
    (hab_ne : a ≠ b) (hsum : a + b = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  apply not_weird_of_excess_subset hn hw ({a, b} : Finset ℕ)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨ha_dvd, ha_lt⟩
    · exact Nat.mem_properDivisors.mpr ⟨hb_dvd, hb_lt⟩
  · rw [Finset.sum_pair hab_ne]; exact hsum

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (hp.coprime_iff_not_dvd).mpr fun hdvd => by
    have := (hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    omega

private lemma le_pow_of_pos {a e : ℕ} (ha : 1 ≤ a) (he : 1 ≤ e) : a ≤ a ^ e := by
  calc a = a ^ 1 := (pow_one a).symm
    _ ≤ a ^ e := Nat.pow_le_pow_right (by omega) he

/- ### Part 2: Abundancy and size bounds -/

private lemma bound_sB {e5 e31 e97 : ℕ} :
    1512 * (32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97) <
      3007 * (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97) := by
  have h5 : 4 * sigmaPE 5 e5 < 5 * 5 ^ e5 := sigmaPE_mul_pred_lt (p := 5) (by decide) e5
  have h31 : 30 * sigmaPE 31 e31 < 31 * 31 ^ e31 := sigmaPE_mul_pred_lt (p := 31) (by decide) e31
  have h97 : 96 * sigmaPE 97 e97 < 97 * 97 ^ e97 := sigmaPE_mul_pred_lt (p := 97) (by decide) e97
  have h5_31 : (4 * sigmaPE 5 e5) * (30 * sigmaPE 31 e31) < (5 * 5 ^ e5) * (31 * 31 ^ e31) :=
    Nat.mul_lt_mul_of_lt_of_lt h5 h31
  have h5_31_97 :
      ((4 * sigmaPE 5 e5) * (30 * sigmaPE 31 e31)) * (96 * sigmaPE 97 e97) <
      ((5 * 5 ^ e5) * (31 * 31 ^ e31)) * (97 * 97 ^ e97) :=
    Nat.mul_lt_mul_of_lt_of_lt h5_31 h97
  have hL : 160 * (1512 * (32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97)) =
      21 * 32 * (((4 * sigmaPE 5 e5) * (30 * sigmaPE 31 e31)) * (96 * sigmaPE 97 e97)) := by ring
  have hR : 160 * (3007 * (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97)) =
      21 * 32 * (((5 * 5 ^ e5) * (31 * 31 ^ e31)) * (97 * 97 ^ e97)) := by ring
  have hmul := Nat.mul_lt_mul_of_pos_left h5_31_97 (by decide : 0 < 21 * 32)
  rw [← hL, ← hR] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma sigmaPE_le_ratio {q p a : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_mul_pred_lt (by omega) a
  have h2 : p * (q - 1) ≤ q * (p - 1) := by
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ q)).symm
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
    nlinarith
  have h3 : (q - 1) * p * sigmaPE p a ≤ q * ((p - 1) * sigmaPE p a) := by
    calc (q - 1) * p * sigmaPE p a = (p * (q - 1)) * sigmaPE p a := by ring
      _ ≤ (q * (p - 1)) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = q * ((p - 1) * sigmaPE p a) := by ring
  have h4 : q * ((p - 1) * sigmaPE p a) < q * (p * p ^ a) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : p * ((q - 1) * sigmaPE p a) < p * (q * p ^ a) := by
    calc p * ((q - 1) * sigmaPE p a) = (q - 1) * p * sigmaPE p a := by ring
      _ < q * (p * p ^ a) := lt_of_le_of_lt h3 h4
      _ = p * (q * p ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma bound_delta_ratio {e5 e31 e97 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_lo : 157 ≤ p1) (hp2_lo : 159 ≤ p2) (hp3_lo : 161 ≤ p3) :
    10 * (32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
      21 * (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hB := bound_sB (e5 := e5) (e31 := e31) (e97 := e97)
  have h1 : 156 * sigmaPE p1 a1 < 157 * p1 ^ a1 := sigmaPE_le_ratio (by decide) hp1_lo
  have h2 : 158 * sigmaPE p2 a2 < 159 * p2 ^ a2 := sigmaPE_le_ratio (by decide) hp2_lo
  have h3 : 160 * sigmaPE p3 a3 < 161 * p3 ^ a3 := sigmaPE_le_ratio (by decide) hp3_lo
  have hm1 := Nat.mul_lt_mul_of_lt_of_lt hB h1
  have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h2
  have hm3 := Nat.mul_lt_mul_of_lt_of_lt hm2 h3
  set sB := 32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97
  set B := 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97
  have hL : (1512 * 156 * 158 * 160) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) =
      10 * (((1512 * sB) * (156 * sigmaPE p1 a1)) * (158 * sigmaPE p2 a2) * (160 * sigmaPE p3 a3)) := by
    ring
  have hR : 10 * (((3007 * B) * (157 * p1 ^ a1)) * (159 * p2 ^ a2) * (161 * p3 ^ a3)) =
      (10 * 3007 * 157 * 159 * 161) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
  have hconst : 10 * 3007 * 157 * 159 * 161 ≤ 21 * (1512 * 156 * 158 * 160) := by decide
  have hstep : (1512 * 156 * 158 * 160) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) <
      (1512 * 156 * 158 * 160) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    rw [hL]
    calc 10 * (((1512 * sB) * (156 * sigmaPE p1 a1)) * (158 * sigmaPE p2 a2) * (160 * sigmaPE p3 a3))
        < 10 * (((3007 * B) * (157 * p1 ^ a1)) * (159 * p2 ^ a2) * (161 * p3 ^ a3)) :=
          Nat.mul_lt_mul_of_pos_left hm3 (by decide)
      _ = (10 * 3007 * 157 * 159 * 161) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := hR
      _ ≤ (21 * (1512 * 156 * 158 * 160)) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
          Nat.mul_le_mul_right _ hconst
      _ = (1512 * 156 * 158 * 160) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hstep

private lemma bound_p1_lt {e5 e31 e97 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_lo : 157 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hab : 2 * (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 531 := by
  by_contra hge
  have hp1_ge : 531 ≤ p1 := by omega
  have hB := bound_sB (e5 := e5) (e31 := e31) (e97 := e97)
  have h1 : (p1 - 1) * sigmaPE p1 a1 < p1 * p1 ^ a1 := sigmaPE_mul_pred_lt (by omega) a1
  have h2 : (p1 + 1) * sigmaPE p2 a2 < (p1 + 2) * p2 ^ a2 := sigmaPE_le_ratio (q := p1 + 2) (by omega) hp12
  have h3 : (p1 + 3) * sigmaPE p3 a3 < (p1 + 4) * p3 ^ a3 := sigmaPE_le_ratio (q := p1 + 4) (by omega) (by omega)
  have hm1 := Nat.mul_lt_mul_of_lt_of_lt hB h1
  have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h2
  have hm3 := Nat.mul_lt_mul_of_lt_of_lt hm2 h3
  set sB := 32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97
  set B := 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hN_pos : 0 < N := by
    dsimp only [N, B]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
        (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
        (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hfactor_pos : 0 < 1512 * (p1 - 1) * (p1 + 1) * (p1 + 3) := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hL : (1512 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * (2 * N) <
      (1512 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
    Nat.mul_lt_mul_of_pos_left hab hfactor_pos
  have hEqL : (1512 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) =
      (((1512 * sB) * ((p1 - 1) * sigmaPE p1 a1)) * ((p1 + 1) * sigmaPE p2 a2)) * ((p1 + 3) * sigmaPE p3 a3) := by
    ring
  have hEqR : (((3007 * B) * (p1 * p1 ^ a1)) * ((p1 + 2) * p2 ^ a2)) * ((p1 + 4) * p3 ^ a3) =
      (3007 * p1 * (p1 + 2) * (p1 + 4)) * N := by
    dsimp only [N]; ring
  have hstrict : (3024 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * N <
      (3007 * p1 * (p1 + 2) * (p1 + 4)) * N := by
    calc (3024 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * N
        = (1512 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * (2 * N) := by ring
      _ < (1512 * (p1 - 1) * (p1 + 1) * (p1 + 3)) * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := hL
      _ = (((1512 * sB) * ((p1 - 1) * sigmaPE p1 a1)) * ((p1 + 1) * sigmaPE p2 a2)) * ((p1 + 3) * sigmaPE p3 a3) := hEqL
      _ < (((3007 * B) * (p1 * p1 ^ a1)) * ((p1 + 2) * p2 ^ a2)) * ((p1 + 4) * p3 ^ a3) := hm3
      _ = (3007 * p1 * (p1 + 2) * (p1 + 4)) * N := hEqR
  have hpoly_lt : 3024 * (p1 - 1) * (p1 + 1) * (p1 + 3) < 3007 * p1 * (p1 + 2) * (p1 + 4) :=
    Nat.lt_of_mul_lt_mul_right hstrict
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp1_ge
  have hsub : k + 531 - 1 = k + 530 := by omega
  rw [hsub] at hpoly_lt
  have hge_poly : 3007 * (k + 531) * (k + 531 + 2) * (k + 531 + 4) ≤
      3024 * (k + 530) * (k + 531 + 1) * (k + 531 + 3) := by
    have hdiff : 3024 * (k + 530) * (k + 531 + 1) * (k + 531 + 3) =
        3007 * (k + 531) * (k + 531 + 2) * (k + 531 + 4) +
        (17 * k ^ 3 + 18111 * k ^ 2 + 4826791 * k + 1683225) := by ring
    rw [hdiff]
    exact Nat.le_add_right _ _
  omega

private lemma bound_p2_small {A1 p2 a2 p3 a3 n : ℕ}
    (hA1_ge : 1239259875 ≤ A1) (hp2_ge : 1 ≤ p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3)
    (hn_def : n = A1 * p2 ^ a2 * p3 ^ a3) (hn_lt : n < LIMIT) :
    25 * p2 < A1 := by
  by_contra h
  have hle : A1 ≤ 25 * p2 := by omega
  have h1 : p2 ≤ p2 ^ a2 := le_pow_of_pos hp2_ge ha2
  have h2 : p2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by omega) ha3)
  have hp2sq : p2 * p2 ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul h1 h2
  have hn_ge : A1 * (p2 * p2) ≤ n := by
    rw [hn_def]
    calc A1 * (p2 * p2) ≤ A1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left A1 hp2sq
      _ = A1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hbig : A1 * A1 * A1 ≤ 625 * n := by
    calc A1 * A1 * A1 ≤ A1 * (25 * p2) * (25 * p2) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) hle
      _ = 625 * (A1 * (p2 * p2)) := by ring
      _ ≤ 625 * n := Nat.mul_le_mul_left 625 hn_ge
  have hcube : 625 * LIMIT ≤ A1 * A1 * A1 := by
    calc 625 * LIMIT ≤ 1239259875 * 1239259875 * 1239259875 := by norm_num [LIMIT]
      _ ≤ A1 * A1 * A1 := Nat.mul_le_mul (Nat.mul_le_mul hA1_ge hA1_ge) hA1_ge
  omega

private lemma bound_p3_small {A2 p3 a3 n : ℕ}
    (hA2_ge : 197042320125 ≤ A2) (hp3_lo : 161 ≤ p3) (ha3 : 1 ≤ a3)
    (hn_def : n = A2 * p3 ^ a3) (hn_lt : n < LIMIT) :
    25 * p3 < A2 := by
  by_contra h
  have hle : A2 ≤ 25 * p3 := by omega
  have hp3p : p3 ≤ p3 ^ a3 := le_pow_of_pos (by omega) ha3
  have hn_ge : A2 * p3 ≤ n := by rw [hn_def]; exact Nat.mul_le_mul_left A2 hp3p
  have hsq : 25 * LIMIT ≤ A2 * A2 := by
    calc 25 * LIMIT ≤ 197042320125 * 197042320125 := by norm_num [LIMIT]
      _ ≤ A2 * A2 := Nat.mul_le_mul hA2_ge hA2_ge
  have hbig : A2 * A2 ≤ 25 * n := by
    calc A2 * A2 ≤ A2 * (25 * p3) := Nat.mul_le_mul_left A2 hle
      _ = 25 * (A2 * p3) := by ring
      _ ≤ 25 * n := Nat.mul_le_mul_left 25 hn_ge
  omega

/- ### Part 3: Certified single 15-divisor seed (`2625`) & symbolic lifting for all `Δ ≥ 18` -/

private def bitsetOrShift (b : ℕ) (d : ℕ) : ℕ := b ||| (b <<< d)

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: ds => bitsetOrShift (subsetBits ds) d

private lemma testBit_bitsetOrShift (b d k : ℕ) :
    (bitsetOrShift b d).testBit k = (b.testBit k || (decide (d ≤ k) && b.testBit (k - d))) := by
  simp only [bitsetOrShift, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma subsetBits_sound (L : List ℕ) (hnd : L.Nodup) :
    ∀ k, (subsetBits L).testBit k = true → ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = k := by
  induction L with
  | nil =>
    intro k hk
    simp only [subsetBits] at hk
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hk
    subst hk0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons d ds ih =>
    have hnd' := List.nodup_cons.mp hnd
    intro k hk
    simp only [subsetBits, testBit_bitsetOrShift, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hk
    rcases hk with h1 | ⟨hdle, h2⟩
    · obtain ⟨T, hTsub, hTsum⟩ := ih hnd'.2 k h1
      exact ⟨T, Finset.Subset.trans hTsub (by intro x hx; simp [hx]), hTsum⟩
    · obtain ⟨T, hTsub, hTsum⟩ := ih hnd'.2 (k - d) h2
      have hd_not : d ∉ T := fun hdT => hnd'.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub hxT)))
      · rw [Finset.sum_insert hd_not, hTsum]; omega

private def checkRangeBits (b lo : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => b.testBit lo && checkRangeBits b (lo + 1) fuel

private lemma checkRangeBits_sound (b lo fuel : ℕ) (h : checkRangeBits b lo fuel = true) :
    ∀ k, lo ≤ k → k < lo + fuel → b.testBit k = true := by
  induction fuel generalizing lo with
  | zero => intro k h1 h2; omega
  | succ fuel ih =>
    simp only [checkRangeBits, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases heq : k = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

private lemma nodup_of_isStrictlyInc (L : List ℕ) (h : isStrictlyInc L = true) : L.Nodup := by
  have hpair : L.Pairwise (· < ·) := by
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
        have hr := ih h.2
        refine List.pairwise_cons.mpr ⟨?_, hr⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h.1
        · exact lt_trans h.1 ((List.pairwise_cons.mp hr).1 x hx')
  exact hpair.imp fun hlt => Nat.ne_of_lt hlt

private def checkProperDivs (L : List ℕ) (m : ℕ) : Bool :=
  L.all fun d => decide (d < m && m % d == 0)

private lemma checkProperDivs_sound (L : List ℕ) (m : ℕ) (h : checkProperDivs L m = true) :
    ∀ d ∈ L, d ∣ m ∧ d < m := by
  simp only [checkProperDivs, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  intro d hd
  have hdm := h d hd
  exact ⟨Nat.dvd_of_mod_eq_zero hdm.2, hdm.1⟩

private def checkSeed (L : List ℕ) (m s lo hi : ℕ) : Bool :=
  isStrictlyInc L &&
  checkProperDivs L m &&
  decide (L.sum = s) &&
  checkRangeBits (subsetBits L) lo (hi - lo + 1)

private lemma seed_valid {L : List ℕ} {m s lo hi : ℕ} (hck : checkSeed L m s lo hi = true) :
    (∀ d ∈ L.toFinset, d ∣ m ∧ d < m) ∧
    ∑ d ∈ L.toFinset, d = s ∧
    (∀ k, lo ≤ k → k ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = k) := by
  simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with ⟨⟨⟨hinc, hpdivs⟩, hsum⟩, hbits⟩
  have hnd := nodup_of_isStrictlyInc L hinc
  have hpd := checkProperDivs_sound L m hpdivs
  refine ⟨?_, ?_, ?_⟩
  · intro d hd; exact hpd d (List.mem_toFinset.mp hd)
  · rw [List.sum_toFinset _ hnd]; simpa using hsum
  · intro k hk1 hk2
    have hb := checkRangeBits_sound (subsetBits L) lo (hi - lo + 1) hbits k hk1 (by omega)
    exact subsetBits_sound L hnd k hb

private def properDivs2625 : List ℕ :=
  [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 125, 175, 375, 525, 875]

private lemma seed2625_ok :
    checkSeed properDivs2625 2625 2367 18 2349 = true := by decide +kernel

private lemma cover_insert {D : Finset ℕ} {S L d : ℕ}
    (hsum : ∑ x ∈ D, x = S) (h2L : 2 * L ≤ S)
    (hcov : ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ D, ∑ x ∈ T, x = t)
    (hd_not : d ∉ D) (hd_le : d + 2 * L ≤ S + 1) :
    ∑ x ∈ insert d D, x = S + d ∧
    (∀ t, L ≤ t → t ≤ (S + d) - L → ∃ T ⊆ insert d D, ∑ x ∈ T, x = t) := by
  have hsum' : ∑ x ∈ insert d D, x = S + d := by
    rw [Finset.sum_insert hd_not, hsum]; omega
  refine ⟨hsum', ?_⟩
  intro t ht1 ht2
  by_cases hlow : t ≤ S - L
  · obtain ⟨T, hTsub, hTsum⟩ := hcov t ht1 hlow
    exact ⟨T, Finset.Subset.trans hTsub (Finset.subset_insert d D), hTsum⟩
  · have htd_lo : L ≤ t - d := by omega
    have htd_hi : t - d ≤ S - L := by omega
    obtain ⟨T, hTsub, hTsum⟩ := hcov (t - d) htd_lo htd_hi
    have hd_notT : d ∉ T := fun hdT => hd_not (hTsub hdT)
    refine ⟨insert d T, Finset.insert_subset_insert d hTsub, ?_⟩
    rw [Finset.sum_insert hd_notT, hTsum]; omega

private lemma not_dvd_five_succ_21 (j : ℕ) : ¬ (5 ^ (j + 1) ∣ 21 * 5 ^ j) := by
  intro hdvd
  have h1 : 5 * 5 ^ j ∣ 21 * 5 ^ j := by
    have : 5 ^ (j + 1) = 5 * 5 ^ j := by ring
    rwa [← this]
  have hpos : 0 < 5 ^ j := Nat.pos_of_ne_zero (pow_ne_zero j (by decide))
  have h2 : 5 ∣ 21 := (Nat.mul_dvd_mul_iff_right hpos).mp h1
  exact absurd h2 (by decide)

private lemma cover_mul_five_step {j : ℕ} (hj : 3 ≤ j) {D : Finset ℕ}
    (hD_sub : ∀ d ∈ D, d ∣ 21 * 5 ^ j ∧ d < 21 * 5 ^ j)
    (hD_rat : 9 * (21 * 5 ^ j) ≤ 10 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ D, d) - 18 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ 21 * 5 ^ (j + 1) ∧ d < 21 * 5 ^ (j + 1)) ∧
      9 * (21 * 5 ^ (j + 1)) ≤ 10 * ∑ d ∈ D', d ∧
      (∀ t, 18 ≤ t → t ≤ (∑ d ∈ D', d) - 18 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  set S := ∑ d ∈ D, d
  set p5j := 5 ^ j
  have hp5j_ge : 125 ≤ p5j := by
    calc 125 = 5 ^ 3 := by decide
      _ ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hndvd5 : ¬ (5 ^ (j + 1) ∣ 21 * p5j) := not_dvd_five_succ_21 j
  have h5_not : 5 ^ (j + 1) ∉ D := fun hm => hndvd5 (hD_sub _ hm).1
  have h15_not : 3 * 5 ^ (j + 1) ∉ D := fun hm =>
    hndvd5 (dvd_trans (dvd_mul_left _ 3) (hD_sub _ hm).1)
  have h35_not : 7 * 5 ^ (j + 1) ∉ D := fun hm =>
    hndvd5 (dvd_trans (dvd_mul_left _ 7) (hD_sub _ hm).1)
  have h21_not : 21 * p5j ∉ D := fun hm => Nat.lt_irrefl _ (hD_sub _ hm).2
  have hp5j1 : 5 ^ (j + 1) = 5 * p5j := by dsimp only [p5j]; ring
  have hS_ge : 189 * p5j ≤ 10 * S := by dsimp only [p5j] at *; omega
  -- Step 1: insert 5 ^ (j + 1)
  obtain ⟨hs1, hc1⟩ := cover_insert (D := D) (S := S) (L := 18) (d := 5 ^ (j + 1))
    rfl (by omega) hD_cov h5_not (by rw [hp5j1]; omega)
  set D1 := insert (5 ^ (j + 1)) D
  -- Step 2: insert 3 * 5 ^ (j + 1)
  have h15_not1 : 3 * 5 ^ (j + 1) ∉ D1 := by
    simp only [D1, Finset.mem_insert, not_or]
    exact ⟨by rw [hp5j1]; omega, h15_not⟩
  obtain ⟨hs2, hc2⟩ := cover_insert (D := D1) (S := S + 5 ^ (j + 1)) (L := 18)
    (d := 3 * 5 ^ (j + 1)) hs1 (by rw [hp5j1]; omega) hc1 h15_not1 (by rw [hp5j1]; omega)
  set D2 := insert (3 * 5 ^ (j + 1)) D1
  -- Step 3: insert 7 * 5 ^ (j + 1)
  have h35_not2 : 7 * 5 ^ (j + 1) ∉ D2 := by
    simp only [D2, D1, Finset.mem_insert, not_or]
    exact ⟨by rw [hp5j1]; omega, by rw [hp5j1]; omega, h35_not⟩
  obtain ⟨hs3, hc3⟩ := cover_insert (D := D2) (S := S + 5 ^ (j + 1) + 3 * 5 ^ (j + 1)) (L := 18)
    (d := 7 * 5 ^ (j + 1)) hs2 (by rw [hp5j1]; omega) hc2 h35_not2 (by rw [hp5j1]; omega)
  set D3 := insert (7 * 5 ^ (j + 1)) D2
  -- Step 4: insert 21 * p5j
  have h21_not3 : 21 * p5j ∉ D3 := by
    simp only [D3, D2, D1, Finset.mem_insert, not_or]
    exact ⟨by rw [hp5j1]; omega, by rw [hp5j1]; omega, by rw [hp5j1]; omega, h21_not⟩
  obtain ⟨hs4, hc4⟩ := cover_insert (D := D3)
    (S := S + 5 ^ (j + 1) + 3 * 5 ^ (j + 1) + 7 * 5 ^ (j + 1)) (L := 18)
    (d := 21 * p5j) hs3 (by rw [hp5j1]; omega) hc3 h21_not3 (by rw [hp5j1]; omega)
  set D4 := insert (21 * p5j) D3
  refine ⟨D4, ?_, ?_, ?_⟩
  · intro d hd
    simp only [D4, D3, D2, D1, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | rfl | rfl | hdD
    · exact ⟨⟨5, by rw [hp5j1]; ring⟩, by rw [hp5j1]; omega⟩
    · exact ⟨⟨3, by ring⟩, by rw [hp5j1]; omega⟩
    · exact ⟨⟨7, by ring⟩, by rw [hp5j1]; omega⟩
    · exact ⟨⟨21, by ring⟩, by rw [hp5j1]; omega⟩
    · have h := hD_sub d hdD
      exact ⟨dvd_trans h.1 ⟨5, by rw [hp5j1]; ring⟩, by rw [hp5j1]; omega⟩
  · rw [hs4, hp5j1]; omega
  · rw [hs4]; exact hc4

private lemma cover_mul_five {e5 : ℕ} (he5 : 3 ≤ e5) :
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ 21 * 5 ^ e5 ∧ d < 21 * 5 ^ e5) ∧
      9 * (21 * 5 ^ e5) ≤ 10 * ∑ d ∈ D, d ∧
      (∀ t, 18 ≤ t → t ≤ (∑ d ∈ D, d) - 18 → ∃ T ⊆ D, ∑ d ∈ T, d = t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he5
  clear he5
  induction k with
  | zero =>
    obtain ⟨hsub, hsum, hcov⟩ := seed_valid seed2625_ok
    have h2625 : 21 * 5 ^ (0 + 3) = 2625 := by decide
    rw [h2625]
    refine ⟨properDivs2625.toFinset, hsub, by rw [hsum]; decide, ?_⟩
    rw [hsum]; exact hcov
  | succ k ih =>
    obtain ⟨D, hD_sub, hD_rat, hD_cov⟩ := ih
    have hj : 3 ≤ k + 3 := by omega
    have hidx : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [hidx]
    exact cover_mul_five_step hj hD_sub hD_rat hD_cov

private lemma cover_step_mul_add {D F : Finset ℕ} {m L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hF_sub : ∀ d ∈ F, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hD_2L : 2 * L ≤ ∑ d ∈ D, d)
    (hD_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ D, d) - L → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ∧ d < m * q) ∧
      ∑ d ∈ D', d = (∑ d ∈ F, d) + q * (∑ d ∈ D, d) ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) + q * (∑ d ∈ D, d) - L → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ D, d
  set SF := ∑ d ∈ F, d
  have hSF_2L : 2 * L ≤ SF := by nlinarith
  let img := D.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact (hF_sub (y * q) hd).2.2 (dvd_mul_left q y)
  have hinj : ∀ x ∈ D, ∀ y ∈ D, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdF | hdI
    · have hF := hF_sub d hdF
      exact ⟨dvd_mul_of_dvd_left hF.1 q,
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m (by omega))⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      have hD := hD_sub y hy
      exact ⟨Nat.mul_dvd_mul_right hD.1 q, Nat.mul_lt_mul_of_pos_right hD.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have hu_eq : u = SD - L := min_eq_left (by omega)
            dsimp only [r]; rw [hu_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hD_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by omega
        have hr_hi : t - q * SD ≤ SF - L := by omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

/-- Iterated symbolic self-lifting across `q ^ r` for any `r : ℕ`, preserving `9 * m ≤ 10 * S`. -/
private lemma cover_pow_self {D : Finset ℕ} {m q : ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 2625 ≤ m) (hcop : q.Coprime m) (hsmall : 25 * q < m)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : 9 * m ≤ 10 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ D, d) - 18 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      9 * (m * q ^ r) ≤ 10 * ∑ d ∈ D', d ∧
      (∀ t, 18 ≤ t → t ≤ (∑ d ∈ D', d) - 18 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
    rw [hcop.gcd_eq_one] at h2
    have := Nat.le_of_dvd (by decide) h2
    omega
  have hstep : 2 * 18 + q * 18 ≤ (∑ d ∈ D, d) + 1 := by omega
  have h2L : 2 * 18 ≤ ∑ d ∈ D, d := by omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
    have hDr_2L : 2 * 18 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 18) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : 9 * (m * q ^ r * q) = q * (9 * (m * q ^ r)) := by ring
      have h2 : q * (10 * ∑ d ∈ Dr, d) ≤ 10 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      nlinarith
    · rw [hD'_sum]; exact hD'_cov

private lemma lift_all_symbolic {e5 e31 e97 p1 a1 p2 a2 p3 a3 n Delta : ℕ}
    (he5 : 3 ≤ e5) (he31 : 1 ≤ e31) (he97 : 1 ≤ e97)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_lo : 157 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hp1_small : 25 * p1 < 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97)
    (hp2_small : 25 * p2 < 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1)
    (hp3_small : 25 * p3 < 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2)
    (hDelta_ge : 18 ≤ Delta) (hDelta_ratio : 10 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  -- 1. Seed & lift across 5 ^ e5
  obtain ⟨D0, hD0_sub, hD0_rat, hD0_cov⟩ := cover_mul_five he5
  have hm0_ge : 2625 ≤ 21 * 5 ^ e5 := by
    calc 2625 = 21 * 5 ^ 3 := by decide
      _ ≤ 21 * 5 ^ e5 := Nat.mul_le_mul_left 21 (Nat.pow_le_pow_right (by decide) he5)
  -- 2. Lift across 31 ^ e31
  have hcop31 : Nat.Coprime 31 (21 * 5 ^ e5) :=
    (by decide : Nat.Coprime 31 21).mul_right ((by decide : Nat.Coprime 31 5).pow_right e5)
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self e31 (by decide) hm0_ge hcop31 (by omega) hD0_sub hD0_rat hD0_cov
  have hm1_ge : 81375 ≤ 21 * 5 ^ e5 * 31 ^ e31 := by
    have h31 := le_pow_of_pos (by decide : 1 ≤ 31) he31
    calc 81375 = 2625 * 31 := by decide
      _ ≤ (21 * 5 ^ e5) * 31 ^ e31 := Nat.mul_le_mul hm0_ge h31
  -- 3. Lift across 97 ^ e97
  have hcop97 : Nat.Coprime 97 (21 * 5 ^ e5 * 31 ^ e31) :=
    ((by decide : Nat.Coprime 97 21).mul_right ((by decide : Nat.Coprime 97 5).pow_right e5)).mul_right
      ((by decide : Nat.Coprime 97 31).pow_right e31)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self e97 (by decide) (by omega) hcop97 (by omega) hD1_sub hD1_rat hD1_cov
  have hm2_ge : 7893375 ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 := by
    have h97 := le_pow_of_pos (by decide : 1 ≤ 97) he97
    calc 7893375 = 81375 * 97 := by decide
      _ ≤ (21 * 5 ^ e5 * 31 ^ e31) * 97 ^ e97 := Nat.mul_le_mul hm1_ge h97
  -- Coprimality helper for tail primes > 97
  have hcop_B : ∀ {q : ℕ}, q.Prime → 97 < q → q.Coprime (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97) :=
    fun {q} hqp hq97 => by
      have hc3 : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by omega)).symm
      have hc7 : q.Coprime 7 := (prime_coprime_of_lt (by decide) hqp (by omega)).symm
      have hc21 : q.Coprime 21 := by
        have h := hc3.mul_right hc7
        simpa using h
      have hc5 : q.Coprime (5 ^ e5) := (prime_coprime_of_lt (by decide) hqp (by omega)).symm.pow_right e5
      have hc31 : q.Coprime (31 ^ e31) := (prime_coprime_of_lt (by decide) hqp (by omega)).symm.pow_right e31
      have hc97 : q.Coprime (97 ^ e97) := (prime_coprime_of_lt (by decide) hqp (by omega)).symm.pow_right e97
      exact ((hc21.mul_right hc5).mul_right hc31).mul_right hc97
  -- 4. Lift across p1 ^ a1
  have hcop_p1 : p1.Coprime (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97) := hcop_B hp1_p (by omega)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a1 (by omega) (by omega) hcop_p1 hp1_small hD2_sub hD2_rat hD2_cov
  have hm3_ge : 2625 ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 := by
    have hp1p : 157 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by omega) ha1)
    calc 2625 ≤ 7893375 * 157 := by decide
      _ ≤ (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97) * p1 ^ a1 := Nat.mul_le_mul hm2_ge hp1p
  -- 5. Lift across p2 ^ a2
  have hcop_p2 : p2.Coprime (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1) :=
    (hcop_B hp2_p (by omega)).mul_right ((prime_coprime_of_lt hp1_p hp2_p (by omega)).symm.pow_right a1)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a2 (by omega) hm3_ge hcop_p2 hp2_small hD3_sub hD3_rat hD3_cov
  have hm4_ge : 2625 ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 := by
    have hp2p : 1 ≤ p2 ^ a2 := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    exact le_trans hm3_ge (Nat.le_mul_of_pos_right _ hp2p)
  -- 6. Lift across p3 ^ a3
  have hcop_p3 : p3.Coprime (21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2) :=
    ((hcop_B hp3_p (by omega)).mul_right ((prime_coprime_of_lt hp1_p hp3_p (by omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp3_p (by omega)).symm.pow_right a2)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a3 (by omega) hm4_ge hcop_p3 hp3_small hD4_sub hD4_rat hD4_cov
  rw [← hn_def] at hD5_sub hD5_rat
  have hn_ge : 2625 ≤ n := by
    rw [hn_def]
    have hp3p : 1 ≤ p3 ^ a3 := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    exact le_trans hm4_ge (Nat.le_mul_of_pos_right _ hp3p)
  have hDelta_hi : Delta ≤ (∑ d ∈ D5, d) - 18 := by omega
  obtain ⟨T, hTsub, hTsum⟩ := hD5_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  have h := hD5_sub d (hTsub hd)
  exact Nat.mem_properDivisors.mpr ⟨h.1, h.2⟩

/- ### Part 4: Pure-ℕ kernel checker for `Δ ∈ {2, 14}` -/

private def hasSmallDiv23 (p : ℕ) : Bool :=
  p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 ||
  p % 13 == 0 || p % 17 == 0 || p % 19 == 0 || p % 23 == 0

private def checkA3Ge2Loop (A2 sA2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p3pow, sp3 =>
    if A2 * p3pow ≥ LIMIT then true
    else
      let ok :=
        if sp3 % 3 == 0 || sp3 % 5 == 0 then true
        else
          let lhs := sA2 * sp3
          let rhs := 2 * A2 * p3pow
          decide (lhs ≠ rhs + 2) && decide (lhs ≠ rhs + 14)
      let p3pow' := p3pow * p3
      ok && checkA3Ge2Loop A2 sA2 p3 fuel p3pow' (sp3 + p3pow')

private def checkA3Full (A2 sA2 p2 : ℕ) : Bool :=
  if A2 * (p2 + 2) ≥ LIMIT then true
  else if sA2 ≥ 2 * A2 then true
  else
    let D2 := 2 * A2 - sA2
    if sA2 * (p2 + 2) ≤ 2 * A2 * (p2 + 1) then true
    else
      let ok1 :=
        (decide (sA2 ≤ 2) || decide ((sA2 - 2) % D2 ≠ 0)) &&
        (decide (sA2 ≤ 14) || decide ((sA2 - 14) % D2 ≠ 0))
      let ok2 :=
        if sA2 % D2 == 0 then true
        else
          let p3 := sA2 / D2 + 1
          if p3 < p2 + 2 || A2 * (p3 * p3) ≥ LIMIT then true
          else checkA3Ge2Loop A2 sA2 p3 8 (p3 * p3) (1 + p3 + p3 * p3)
      ok1 && ok2

private def checkA2Ge2Loop (A1 sA1 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p2pow, sp2 =>
    if A1 * p2pow * (p2 + 2) ≥ LIMIT then true
    else
      let ok :=
        if sp2 % 3 == 0 || sp2 % 5 == 0 then true
        else checkA3Full (A1 * p2pow) (sA1 * sp2) p2
      let p2pow' := p2pow * p2
      ok && checkA2Ge2Loop A1 sA1 p2 fuel p2pow' (sp2 + p2pow')

private def checkP2Ge2Loop (A1 sA1 p2_hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if p2 > p2_hi || A1 * (p2 * p2) * (p2 + 2) ≥ LIMIT then true
    else
      let ok :=
        if hasSmallDiv23 p2 then true
        else checkA2Ge2Loop A1 sA1 p2 8 (p2 * p2) (1 + p2 + p2 * p2)
      ok && checkP2Ge2Loop A1 sA1 p2_hi fuel (p2 + 2)

private def checkP2One (A1 sA1 p2_lo p2_hi p2 : ℕ) : Bool :=
  if p2 < p2_lo || p2_hi < p2 then true
  else checkA3Full (A1 * p2) (sA1 * (p2 + 1)) p2

private def checkP2Blocks (A1 sA1 p2_lo p2_hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, b =>
    let base := 30 * b
    if A1 * base * base ≥ LIMIT then true
    else
      checkP2One A1 sA1 p2_lo p2_hi (base + 1) &&
      checkP2One A1 sA1 p2_lo p2_hi (base + 7) &&
      checkP2One A1 sA1 p2_lo p2_hi (base + 13) &&
      checkP2Blocks A1 sA1 p2_lo p2_hi fuel (b + 1)

private def checkP2All (A1 sA1 p1 : ℕ) : Bool :=
  if A1 * (p1 + 2) * (p1 + 4) ≥ LIMIT then true
  else if sA1 ≥ 2 * A1 then true
  else
    let D1 := 2 * A1 - sA1
    if sA1 * (p1 + 2) * (p1 + 4) ≤ 2 * A1 * (p1 + 1) * (p1 + 3) then true
    else
      let p2_lo := max (p1 + 2) (sA1 / D1 + 1)
      let p2_hi := (2 * sA1) / D1 + 2
      if p2_hi < p2_lo then true
      else
        let b0 := p2_lo / 30
        let b1 := p2_hi / 30
        let p2_start := if p2_lo % 2 == 1 then p2_lo else p2_lo + 1
        checkP2Blocks A1 sA1 p2_lo p2_hi (b1 - b0 + 1) b0 &&
        (if p2_hi < p2_start then true
         else checkP2Ge2Loop A1 sA1 p2_hi ((p2_hi - p2_start) / 2 + 2) p2_start)

private def checkA1Loop (B sB p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p1pow, sp1 =>
    if B * p1pow * (p1 + 2) * (p1 + 4) ≥ LIMIT then true
    else
      let ok :=
        if sp1 % 3 == 0 || sp1 % 5 == 0 then true
        else checkP2All (B * p1pow) (sB * sp1) p1
      let p1pow' := p1pow * p1
      ok && checkA1Loop B sB p1 fuel p1pow' (sp1 + p1pow')

private def checkP1Loop (B sB : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p1 =>
    if p1 ≥ 531 || B * p1 * (p1 + 2) * (p1 + 4) ≥ LIMIT ||
       sB * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) then true
    else
      let ok := if hasSmallDiv23 p1 then true else checkA1Loop B sB p1 8 p1 (1 + p1)
      ok && checkP1Loop B sB fuel (p1 + 2)

private def checkPowLoop (q remV : ℕ) (cont : ℕ → ℕ → Bool) (dq sdq : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qpow, sq =>
    if dq * qpow * remV ≥ LIMIT then true
    else
      let ok :=
        if sq % 3 == 0 || sq % 5 == 0 then true
        else cont (dq * qpow) (sdq * sq)
      let qpow' := qpow * q
      ok && checkPowLoop q remV cont dq sdq fuel qpow' (sq + qpow')

private def checkAfter31 (dq sdq : ℕ) : Bool :=
  checkPowLoop 97 (157 * 159 * 161) (fun B sB => checkP1Loop B sB 190 157) dq sdq 8 97 98

private def checkAfter5 (dq sdq : ℕ) : Bool :=
  checkPowLoop 31 (97 * 157 * 159 * 161) checkAfter31 dq sdq 8 31 32

-- Three balanced decide +kernel chunks for Δ ∈ {2, 14}:
private lemma d_e5_4_ok :
    checkAfter5 (21 * 625) (32 * 781) = true := by decide +kernel

private lemma d_e5_6_ok :
    checkAfter5 (21 * 15625) (32 * 19531) = true := by decide +kernel

private lemma d_e5_ge7_ok :
    checkPowLoop 5 (31 * 97 * 157 * 159 * 161) checkAfter5 21 32 10 (5 ^ 7) (sigmaPE 5 7) = true := by
  decide +kernel

/- ### Part 5: Soundness of the pure-ℕ kernel checker -/

private lemma hasSmallDiv23_false_of_prime {p : ℕ} (hp : p.Prime) (hlo : 157 ≤ p) :
    hasSmallDiv23 p = false := by
  have hnd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt hmod => by
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have := (hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one
    omega
  have h3 := hnd 3 (by decide) (by omega)
  have h5 := hnd 5 (by decide) (by omega)
  have h7 := hnd 7 (by decide) (by omega)
  have h11 := hnd 11 (by decide) (by omega)
  have h13 := hnd 13 (by decide) (by omega)
  have h17 := hnd 17 (by decide) (by omega)
  have h19 := hnd 19 (by decide) (by omega)
  have h23 := hnd 23 (by decide) (by omega)
  simp [hasSmallDiv23, h3, h5, h7, h11, h13, h17, h19, h23]

private lemma mod30_a2_eq_one (r : Fin 30)
    (h2 : r.val % 2 = 1) (h3 : r.val % 3 = 1) (h5a : r.val % 5 ≠ 0) (h5b : r.val % 5 ≠ 4) :
    r.val = 1 ∨ r.val = 7 ∨ r.val = 13 := by
  revert h2 h3 h5a h5b
  revert r
  decide

private lemma checkA3Ge2Loop_sound {A2 sA2 p3 a3 : ℕ} :
    ∀ fuel k,
      checkA3Ge2Loop A2 sA2 p3 fuel (p3 ^ k) (sigmaPE p3 k) = true →
      1 ≤ p3 → k ≤ a3 →
      A2 * p3 ^ a3 < LIMIT →
      sigmaPE p3 a3 % 3 ≠ 0 →
      sigmaPE p3 a3 % 5 ≠ 0 →
      (sA2 * sigmaPE p3 a3 = 2 * A2 * p3 ^ a3 + 2 ∨
       sA2 * sigmaPE p3 a3 = 2 * A2 * p3 ^ a3 + 14) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro k hck; simp [checkA3Ge2Loop] at hck
  | succ fuel ih =>
    intro k hck hp3_pos hka hlt h3 h5 hEq
    unfold checkA3Ge2Loop at hck
    by_cases hbig : A2 * p3 ^ k ≥ LIMIT
    · have hpow_le : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3_pos hka
      have : A2 * p3 ^ k ≤ A2 * p3 ^ a3 := Nat.mul_le_mul_left A2 hpow_le
      omega
    · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at hck
      by_cases heq : k = a3
      · subst heq
        have h3b : (sigmaPE p3 k % 3 == 0) = false := beq_false_of_ne h3
        have h5b : (sigmaPE p3 k % 5 == 0) = false := beq_false_of_ne h5
        have hok := hck.1
        simp only [h3b, h5b, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hEq with h2 | h14
        · exact hok.1 h2
        · exact hok.2 h14
      · have hpow' : p3 ^ k * p3 = p3 ^ (k + 1) := by ring
        have hrec := hck.2
        rw [hpow'] at hrec
        exact ih (k + 1) hrec hp3_pos (by omega) hlt h3 h5 hEq

private lemma checkA3Full_sound {A2 sA2 p2 p3 a3 : ℕ}
    (hck : checkA3Full A2 sA2 p2 = true)
    (hp2_ge : 159 ≤ p2) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hA2_lt : A2 * p3 ^ a3 < LIMIT)
    (hA2_def : sA2 < 2 * A2)
    (hA2p3_def : 2 ≤ a3 → sA2 * (p3 + 1) < 2 * A2 * p3)
    (h3 : sigmaPE p3 a3 % 3 ≠ 0) (h5 : sigmaPE p3 a3 % 5 ≠ 0)
    (hEq : sA2 * sigmaPE p3 a3 = 2 * A2 * p3 ^ a3 + 2 ∨
           sA2 * sigmaPE p3 a3 = 2 * A2 * p3 ^ a3 + 14) : False := by
  have hp3_lo : 161 ≤ p3 := by omega
  have hp3_pow_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by omega) ha3)
  have hsz : ¬ (A2 * (p2 + 2) ≥ LIMIT) := by
    have : A2 * (p2 + 2) ≤ A2 * p3 ^ a3 := Nat.mul_le_mul_left A2 hp3_pow_ge
    omega
  have hdef_not : ¬ (sA2 ≥ 2 * A2) := by omega
  -- Abundance of A2 * p3^a3: 2 * A2 * p3^a3 < sA2 * sigmaPE p3 a3
  have hab : 2 * A2 * p3 ^ a3 < sA2 * sigmaPE p3 a3 := by rcases hEq with h2 | h14 <;> omega
  have hsig_lt : (p2 + 1) * sigmaPE p3 a3 < (p2 + 2) * p3 ^ a3 :=
    sigmaPE_le_ratio (by omega) hp23
  have hab_p2 : 2 * A2 * (p2 + 1) < sA2 * (p2 + 2) := by
    have hp3pow_pos : 0 < p3 ^ a3 := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have h1 : (2 * A2 * (p2 + 1)) * p3 ^ a3 = (p2 + 1) * (2 * A2 * p3 ^ a3) := by ring
    have h2 : (p2 + 1) * (2 * A2 * p3 ^ a3) < (p2 + 1) * (sA2 * sigmaPE p3 a3) :=
      Nat.mul_lt_mul_of_pos_left hab (by omega)
    have h3m : (p2 + 1) * (sA2 * sigmaPE p3 a3) = sA2 * ((p2 + 1) * sigmaPE p3 a3) := by ring
    have hsA2_pos : 0 < sA2 := by
      by_contra h0
      have : sA2 = 0 := by omega
      rw [this, zero_mul] at hab; omega
    have h4 : sA2 * ((p2 + 1) * sigmaPE p3 a3) < sA2 * ((p2 + 2) * p3 ^ a3) :=
      Nat.mul_lt_mul_of_pos_left hsig_lt hsA2_pos
    have h5m : sA2 * ((p2 + 2) * p3 ^ a3) = (sA2 * (p2 + 2)) * p3 ^ a3 := by ring
    have hlt' : (2 * A2 * (p2 + 1)) * p3 ^ a3 < (sA2 * (p2 + 2)) * p3 ^ a3 := by
      calc (2 * A2 * (p2 + 1)) * p3 ^ a3 = (p2 + 1) * (2 * A2 * p3 ^ a3) := h1
        _ < (p2 + 1) * (sA2 * sigmaPE p3 a3) := h2
        _ = sA2 * ((p2 + 1) * sigmaPE p3 a3) := h3m
        _ < sA2 * ((p2 + 2) * p3 ^ a3) := h4
        _ = (sA2 * (p2 + 2)) * p3 ^ a3 := h5m
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hab_not : ¬ (sA2 * (p2 + 2) ≤ 2 * A2 * (p2 + 1)) := by omega
  unfold checkA3Full at hck
  simp only [hsz, hdef_not, hab_not, ↓reduceIte, Bool.and_eq_true] at hck
  set D2 := 2 * A2 - sA2
  have hD2_pos : 0 < D2 := by omega
  by_cases ha3_one : a3 = 1
  · subst ha3_one
    have hsig1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    rw [hsig1, pow_one] at hEq
    have hok1 := hck.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok1
    rcases hEq with h2 | h14
    · have hdvd : D2 * p3 = sA2 - 2 := by
        have hD2_eq : D2 + sA2 = 2 * A2 := by omega
        have hmul : (D2 + sA2) * p3 + 2 = sA2 * (p3 + 1) := by rw [hD2_eq]; exact h2.symm
        have h1 : D2 * p3 + 2 = sA2 := by nlinarith
        omega
      have hsA2_gt2 : ¬ (sA2 ≤ 2) := by nlinarith
      have hmod0 : (sA2 - 2) % D2 = 0 := by rw [← hdvd]; exact Nat.mul_mod_right D2 p3
      exact (hok1.1.resolve_left hsA2_gt2) hmod0
    · have hdvd : D2 * p3 = sA2 - 14 := by
        have hD2_eq : D2 + sA2 = 2 * A2 := by omega
        have hmul : (D2 + sA2) * p3 + 14 = sA2 * (p3 + 1) := by rw [hD2_eq]; exact h14.symm
        have h1 : D2 * p3 + 14 = sA2 := by nlinarith
        omega
      have hsA2_gt14 : ¬ (sA2 ≤ 14) := by nlinarith
      have hmod0 : (sA2 - 14) % D2 = 0 := by rw [← hdvd]; exact Nat.mul_mod_right D2 p3
      exact (hok1.2.resolve_left hsA2_gt14) hmod0
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hdef_p3 : sA2 * (p3 + 1) < 2 * A2 * p3 := hA2p3_def ha3_ge2
    -- Unique p3: sA2 < D2 * p3 < sA2 + D2 => sA2 % D2 ≠ 0 and p3 = sA2 / D2 + 1
    have hD2_lo : sA2 < D2 * p3 := by
      have hD2_eq : D2 + sA2 = 2 * A2 := by omega
      nlinarith
    have hD2_hi : D2 * p3 < sA2 + D2 := by
      have hsig_p3 : (p3 - 1) * sigmaPE p3 a3 < p3 * p3 ^ a3 := sigmaPE_mul_pred_lt (by omega) a3
      have hsA2_pos : 0 < sA2 := by
        by_contra h0
        have : sA2 = 0 := by omega
        rw [this, zero_mul] at hab; omega
      have h1 : (2 * A2 * (p3 - 1)) * p3 ^ a3 < (sA2 * p3) * p3 ^ a3 := by
        calc (2 * A2 * (p3 - 1)) * p3 ^ a3 = (p3 - 1) * (2 * A2 * p3 ^ a3) := by ring
          _ < (p3 - 1) * (sA2 * sigmaPE p3 a3) := Nat.mul_lt_mul_of_pos_left hab (by omega)
          _ = sA2 * ((p3 - 1) * sigmaPE p3 a3) := by ring
          _ < sA2 * (p3 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hsig_p3 hsA2_pos
          _ = (sA2 * p3) * p3 ^ a3 := by ring
      have h2 : 2 * A2 * (p3 - 1) < sA2 * p3 := Nat.lt_of_mul_lt_mul_right h1
      have hD2_eq : D2 + sA2 = 2 * A2 := by omega
      have hp3_sub : p3 = (p3 - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p3)).symm
      nlinarith
    have hdm : sA2 = D2 * (sA2 / D2) + sA2 % D2 := (Nat.div_add_mod sA2 D2).symm
    have hrem_lt : sA2 % D2 < D2 := Nat.mod_lt sA2 hD2_pos
    have hmod_ne : sA2 % D2 ≠ 0 := by
      intro hm0
      rw [hm0, add_zero] at hdm
      have hlt1 : D2 * (sA2 / D2) < D2 * p3 := by omega
      have hlt2 : D2 * p3 < D2 * (sA2 / D2 + 1) := by
        have : D2 * (sA2 / D2 + 1) = D2 * (sA2 / D2) + D2 := by ring
        omega
      have hq1 : sA2 / D2 < p3 := Nat.lt_of_mul_lt_mul_left hlt1
      have hq2 : p3 < sA2 / D2 + 1 := Nat.lt_of_mul_lt_mul_left hlt2
      omega
    have hp3_eq : p3 = sA2 / D2 + 1 := by
      have hlt1 : D2 * (sA2 / D2) < D2 * p3 := by omega
      have hlt2 : D2 * p3 < D2 * (sA2 / D2 + 2) := by
        have : D2 * (sA2 / D2 + 2) = D2 * (sA2 / D2) + D2 + D2 := by ring
        omega
      have hq1 : sA2 / D2 < p3 := Nat.lt_of_mul_lt_mul_left hlt1
      have hq2 : p3 < sA2 / D2 + 2 := Nat.lt_of_mul_lt_mul_left hlt2
      omega
    have hok2 := hck.2
    have hmod_b : (sA2 % D2 == 0) = false := beq_false_of_ne hmod_ne
    simp only [hmod_b, Bool.false_eq_true, ↓reduceIte] at hok2
    rw [← hp3_eq] at hok2
    have hsq_lt : A2 * (p3 * p3) < LIMIT := by
      have h2le : p3 * p3 ≤ p3 ^ a3 := by
        calc p3 * p3 = p3 ^ 2 := by ring
          _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_ge2
      exact lt_of_le_of_lt (Nat.mul_le_mul_left A2 h2le) hA2_lt
    have hcond_f : (decide (p3 < p2 + 2) || decide (A2 * (p3 * p3) ≥ LIMIT)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    have hloop : checkA3Ge2Loop A2 sA2 p3 8 (p3 ^ 2) (sigmaPE p3 2) = true := by
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hok2
      have hsq : p3 * p3 = p3 ^ 2 := by ring
      have hsp2 : 1 + p3 + p3 ^ 2 = sigmaPE p3 2 := by simp [sigmaPE]
      simpa [hsq, hsp2] using hok2
    exact checkA3Ge2Loop_sound 8 2 hloop (by omega) ha3_ge2 hA2_lt h3 h5 hEq

private lemma checkA2Ge2Loop_sound {A1 sA1 p2 a2 p3 a3 : ℕ} :
    ∀ fuel k,
      checkA2Ge2Loop A1 sA1 p2 fuel (p2 ^ k) (sigmaPE p2 k) = true →
      k ≤ a2 →
      159 ≤ p2 → p2 + 2 ≤ p3 → 1 ≤ a3 →
      A1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      sA1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2) →
      (2 ≤ a3 → (sA1 * sigmaPE p2 a2) * (p3 + 1) < 2 * (A1 * p2 ^ a2) * p3) →
      sigmaPE p2 a2 % 3 ≠ 0 → sigmaPE p2 a2 % 5 ≠ 0 →
      sigmaPE p3 a3 % 3 ≠ 0 → sigmaPE p3 a3 % 5 ≠ 0 →
      ((sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
       (sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 14) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro k hck; simp [checkA2Ge2Loop] at hck
  | succ fuel ih =>
    intro k hck hka hp2_ge hp23 ha3 hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq
    unfold checkA2Ge2Loop at hck
    by_cases hbig : A1 * p2 ^ k * (p2 + 2) ≥ LIMIT
    · have hp2p : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) hka
      have hp3p : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by omega) ha3)
      have : A1 * p2 ^ k * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hp2p) hp3p
      omega
    · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at hck
      by_cases heq : k = a2
      · subst heq
        have h3b : (sigmaPE p2 k % 3 == 0) = false := beq_false_of_ne h2_3
        have h5b : (sigmaPE p2 k % 5 == 0) = false := beq_false_of_ne h2_5
        have hok := hck.1
        simp only [h3b, h5b, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        exact checkA3Full_sound hok hp2_ge hp23 ha3 hlt hA2_def hA2p3_def h3_3 h3_5 hEq
      · have hpow' : p2 ^ k * p2 = p2 ^ (k + 1) := by ring
        have hrec := hck.2
        rw [hpow'] at hrec
        exact ih (k + 1) hrec (by omega) hp2_ge hp23 ha3 hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq

private lemma checkP2Ge2Loop_sound {A1 sA1 p2_hi p2 a2 p3 a3 : ℕ} :
    ∀ fuel pcur,
      checkP2Ge2Loop A1 sA1 p2_hi fuel pcur = true →
      pcur ≤ p2 → p2 % 2 = pcur % 2 → p2 ≤ p2_hi →
      p2.Prime → 159 ≤ p2 → 2 ≤ a2 → p2 + 2 ≤ p3 → 1 ≤ a3 →
      A1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      sA1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2) →
      (2 ≤ a3 → (sA1 * sigmaPE p2 a2) * (p3 + 1) < 2 * (A1 * p2 ^ a2) * p3) →
      sigmaPE p2 a2 % 3 ≠ 0 → sigmaPE p2 a2 % 5 ≠ 0 →
      sigmaPE p3 a3 % 3 ≠ 0 → sigmaPE p3 a3 % 5 ≠ 0 →
      ((sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
       (sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 14) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro pcur hck; simp [checkP2Ge2Loop] at hck
  | succ fuel ih =>
    intro pcur hck hle hpar hhi hp2_p hp2_ge ha2 hp23 ha3 hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq
    unfold checkP2Ge2Loop at hck
    have hnot_hi : ¬ (pcur > p2_hi) := by omega
    have hnot_big : ¬ (A1 * (pcur * pcur) * (pcur + 2) ≥ LIMIT) := by
      have hp2sq : pcur * pcur ≤ p2 ^ a2 := by
        calc pcur * pcur ≤ p2 * p2 := Nat.mul_le_mul hle hle
          _ = p2 ^ 2 := by ring
          _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2
      have hp3p : pcur + 2 ≤ p3 ^ a3 := le_trans (by omega) (le_pow_of_pos (by omega) ha3)
      have : A1 * (pcur * pcur) * (pcur + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hp2sq) hp3p
      omega
    simp only [hnot_hi, hnot_big, Bool.or_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : pcur = p2
    · subst heq
      have hsd := hasSmallDiv23_false_of_prime hp2_p (by omega)
      have hok := hck.1
      simp only [hsd, Bool.false_eq_true, ↓reduceIte] at hok
      have hok' : checkA2Ge2Loop A1 sA1 pcur 8 (pcur ^ 2) (sigmaPE pcur 2) = true := by
        have hsq : pcur * pcur = pcur ^ 2 := by ring
        have hsp2 : 1 + pcur + pcur ^ 2 = sigmaPE pcur 2 := by simp [sigmaPE]
        simpa [hsq, hsp2] using hok
      exact checkA2Ge2Loop_sound 8 2 hok' ha2 hp2_ge hp23 ha3 hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq
    · exact ih (pcur + 2) hck.2 (by omega) (by omega) hhi hp2_p hp2_ge ha2 hp23 ha3
        hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq

private lemma checkP2Blocks_sound {A1 sA1 p2_lo p2_hi p2 : ℕ} :
    ∀ fuel b,
      checkP2Blocks A1 sA1 p2_lo p2_hi fuel b = true →
      b ≤ p2 / 30 → p2 / 30 < b + fuel →
      p2_lo ≤ p2 → p2 ≤ p2_hi →
      A1 * p2 * p2 < LIMIT →
      (p2 % 30 = 1 ∨ p2 % 30 = 7 ∨ p2 % 30 = 13) →
      checkA3Full (A1 * p2) (sA1 * (p2 + 1)) p2 = true := by
  intro fuel
  induction fuel with
  | zero => intro b _ h1 h2; omega
  | succ fuel ih =>
    intro b hck hb1 hb2 hlo hhi hsq_lt hmod
    unfold checkP2Blocks at hck
    have hbase_le : 30 * b ≤ p2 := by
      have hdm : p2 = 30 * (p2 / 30) + p2 % 30 := (Nat.div_add_mod p2 30).symm
      omega
    have hnot_big : ¬ (A1 * (30 * b) * (30 * b) ≥ LIMIT) := by
      have h1 : A1 * (30 * b) * (30 * b) ≤ A1 * p2 * p2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hbase_le) hbase_le
      omega
    simp only [hnot_big, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : b = p2 / 30
    · have hp2_eq : p2 = 30 * b + p2 % 30 := by rw [heq]; exact (Nat.div_add_mod p2 30).symm
      have hOne : ∀ {x}, checkP2One A1 sA1 p2_lo p2_hi x = true → x = p2 →
          checkA3Full (A1 * p2) (sA1 * (p2 + 1)) p2 = true := fun {x} hx hxp => by
        subst hxp
        unfold checkP2One at hx
        have hc : (decide (x < p2_lo) || decide (p2_hi < x)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, by omega⟩
        simpa [hc] using hx
      rcases hmod with h1 | h7 | h13
      · exact hOne hck.1.1.1 (by omega)
      · exact hOne hck.1.1.2 (by omega)
      · exact hOne hck.1.2 (by omega)
    · exact ih (b + 1) hck.2 (by omega) (by omega) hlo hhi hsq_lt hmod

private lemma checkP2All_sound {A1 sA1 p1 p2 a2 p3 a3 : ℕ}
    (hck : checkP2All A1 sA1 p1 = true)
    (hp1_lo : 157 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2)
    (ha2 : 1 ≤ a2) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hA1_le_sA1 : A1 ≤ sA1) (hA1_def : sA1 < 2 * A1)
    (hA1p2_def : sA1 * (p2 + 1) < 2 * (A1 * p2))
    (hA2_def : sA1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hA2p3_def : 2 ≤ a3 → (sA1 * sigmaPE p2 a2) * (p3 + 1) < 2 * (A1 * p2 ^ a2) * p3)
    (hlt : A1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (h2_3 : sigmaPE p2 a2 % 3 ≠ 0) (h2_5 : sigmaPE p2 a2 % 5 ≠ 0)
    (h3_3 : sigmaPE p3 a3 % 3 ≠ 0) (h3_5 : sigmaPE p3 a3 % 5 ≠ 0)
    (hEq : (sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
           (sA1 * sigmaPE p2 a2) * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2) * p3 ^ a3 + 14) : False := by
  have hp2_ge : 159 ≤ p2 := by omega
  have hp2p : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (le_pow_of_pos (by omega) ha2)
  have hp3p : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (le_pow_of_pos (by omega) ha3)
  have hsz_not : ¬ (A1 * (p1 + 2) * (p1 + 4) ≥ LIMIT) := by
    have : A1 * (p1 + 2) * (p1 + 4) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A1 hp2p) hp3p
    omega
  have hdef_not : ¬ (sA1 ≥ 2 * A1) := by omega
  have hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < sA1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hassoc : 2 * (A1 * p2 ^ a2 * p3 ^ a3) = 2 * (A1 * p2 ^ a2) * p3 ^ a3 := by ring
    rw [hassoc]; rcases hEq with h2 | h14 <;> omega
  -- Abundance necessity at (p2, p3): 2 * A1 * (p2 - 1) * (p2 + 1) < sA1 * p2 * (p2 + 2)
  have hsA1_pos : 0 < sA1 := by
    by_contra h0
    have : sA1 = 0 := by omega
    rw [this, zero_mul, zero_mul] at hab; omega
  have hab_p2 : 2 * A1 * (p2 - 1) * (p2 + 1) < sA1 * p2 * (p2 + 2) := by
    have h2 : (p2 - 1) * sigmaPE p2 a2 < p2 * p2 ^ a2 := sigmaPE_mul_pred_lt (by omega) a2
    have h3 : (p2 + 1) * sigmaPE p3 a3 < (p2 + 2) * p3 ^ a3 := sigmaPE_le_ratio (q := p2 + 2) (by omega) hp23
    have hm := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have h1 : (2 * A1 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) <
        (sA1 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * A1 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3)
          = ((p2 - 1) * (p2 + 1)) * (2 * (A1 * p2 ^ a2 * p3 ^ a3)) := by ring
        _ < ((p2 - 1) * (p2 + 1)) * (sA1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
        _ = sA1 * (((p2 - 1) * sigmaPE p2 a2) * ((p2 + 1) * sigmaPE p3 a3)) := by ring
        _ < sA1 * ((p2 * p2 ^ a2) * ((p2 + 2) * p3 ^ a3)) :=
            Nat.mul_lt_mul_of_pos_left hm hsA1_pos
        _ = (sA1 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Abundance necessity at (p1+2, p1+4)
  have hab_p1 : 2 * A1 * (p1 + 1) * (p1 + 3) < sA1 * (p1 + 2) * (p1 + 4) := by
    have h2 : (p1 + 1) * sigmaPE p2 a2 < (p1 + 2) * p2 ^ a2 := sigmaPE_le_ratio (q := p1 + 2) (by omega) hp12
    have h3 : (p1 + 3) * sigmaPE p3 a3 < (p1 + 4) * p3 ^ a3 := sigmaPE_le_ratio (q := p1 + 4) (by omega) (by omega)
    have hm := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have h1 : (2 * A1 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3) <
        (sA1 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * A1 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3)
          = ((p1 + 1) * (p1 + 3)) * (2 * (A1 * p2 ^ a2 * p3 ^ a3)) := by ring
        _ < ((p1 + 1) * (p1 + 3)) * (sA1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
        _ = sA1 * (((p1 + 1) * sigmaPE p2 a2) * ((p1 + 3) * sigmaPE p3 a3)) := by ring
        _ < sA1 * (((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3)) :=
            Nat.mul_lt_mul_of_pos_left hm hsA1_pos
        _ = (sA1 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab1_not : ¬ (sA1 * (p1 + 2) * (p1 + 4) ≤ 2 * A1 * (p1 + 1) * (p1 + 3)) := by omega
  unfold checkP2All at hck
  simp only [hsz_not, hdef_not, hab1_not, ↓reduceIte] at hck
  set D1 := 2 * A1 - sA1
  have hD1_pos : 0 < D1 := by omega
  have hD1_eq : D1 + sA1 = 2 * A1 := by omega
  -- Lower bound: sA1 < D1 * p2 => sA1 / D1 + 1 ≤ p2
  have hD1p2_gt : sA1 < D1 * p2 := by clear * - hA1p2_def hD1_eq; nlinarith
  have hp2_ge_div : sA1 / D1 + 1 ≤ p2 := by
    have hdm : sA1 = D1 * (sA1 / D1) + sA1 % D1 := (Nat.div_add_mod sA1 D1).symm
    have : D1 * (sA1 / D1) < D1 * p2 := by omega
    have : sA1 / D1 < p2 := Nat.lt_of_mul_lt_mul_left this
    omega
  set p2_lo := max (p1 + 2) (sA1 / D1 + 1)
  have hp2_ge_lo : p2_lo ≤ p2 := max_le hp12 hp2_ge_div
  -- Upper bound 1: p2 ≤ (2 * sA1) / D1 + 2
  have hp2_le_ab : p2 ≤ (2 * sA1) / D1 + 2 := by
    by_contra hgt
    have hge : (2 * sA1) / D1 + 3 ≤ p2 := by omega
    have hdm : 2 * sA1 = D1 * ((2 * sA1) / D1) + (2 * sA1) % D1 := (Nat.div_add_mod (2 * sA1) D1).symm
    have hrem : (2 * sA1) % D1 < D1 := Nat.mod_lt _ hD1_pos
    have h1 : 2 * sA1 + 2 * D1 < D1 * p2 := by
      have : D1 * ((2 * sA1) / D1 + 3) = D1 * ((2 * sA1) / D1) + D1 + 2 * D1 := by ring
      have : D1 * ((2 * sA1) / D1 + 3) ≤ D1 * p2 := Nat.mul_le_mul_left D1 hge
      omega
    have h2 : 2 * A1 < 2 * D1 * p2 := by clear * - hA1_le_sA1 hD1p2_gt; nlinarith
    have h3 : 2 * sA1 * p2 + 2 * A1 < D1 * p2 * p2 := by clear * - h1 h2 hp2_ge; nlinarith
    have hsub : p2 = (p2 - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p2)).symm
    have h4 : sA1 * p2 * (p2 + 2) + 2 * A1 < 2 * A1 * p2 * p2 := by
      have hL : sA1 * p2 * (p2 + 2) + 2 * A1 = sA1 * p2 * p2 + (2 * sA1 * p2 + 2 * A1) := by ring
      have hR : 2 * A1 * p2 * p2 = sA1 * p2 * p2 + D1 * p2 * p2 := by
        calc 2 * A1 * p2 * p2 = (D1 + sA1) * p2 * p2 := by rw [← hD1_eq]
          _ = sA1 * p2 * p2 + D1 * p2 * p2 := by ring
      clear * - h3 hL hR; omega
    have h5 : 2 * A1 * (p2 - 1) * (p2 + 1) + 2 * A1 = 2 * A1 * p2 * p2 := by
      set m := p2 - 1
      have hp2m : p2 = m + 1 := hsub
      rw [hp2m]; ring
    clear * - hab_p2 h4 h5; omega
  set p2_hi := (2 * sA1) / D1 + 2
  have hp2_le_hi : p2 ≤ p2_hi := hp2_le_ab
  have hlo_le_hi : ¬ (p2_hi < p2_lo) := by omega
  simp only [hlo_le_hi, ↓reduceIte, Bool.and_eq_true] at hck
  by_cases ha2_one : a2 = 1
  · subst ha2_one
    have hsig1 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    rw [hsig1] at h2_3 h2_5 hA2_def hA2p3_def hEq
    rw [pow_one] at hA2_def hA2p3_def hlt hEq
    have hmod2 : p2 % 2 = 1 := by rcases hp2_odd with ⟨k, hk⟩; omega
    have hmod3_ne0 : p2 % 3 ≠ 0 := fun hm => by
      have hdvd : 3 ∣ p2 := Nat.dvd_of_mod_eq_zero hm
      have := (hp2_p.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)
      omega
    have hmod3 : p2 % 3 = 1 := by omega
    have hmod5_ne0 : p2 % 5 ≠ 0 := fun hm => by
      have hdvd : 5 ∣ p2 := Nat.dvd_of_mod_eq_zero hm
      have := (hp2_p.eq_one_or_self_of_dvd 5 hdvd).resolve_left (by decide)
      omega
    have hmod5_ne4 : p2 % 5 ≠ 4 := by omega
    have hr_lt : p2 % 30 < 30 := Nat.mod_lt p2 (by decide)
    have hmod30 : p2 % 30 = 1 ∨ p2 % 30 = 7 ∨ p2 % 30 = 13 :=
      mod30_a2_eq_one ⟨p2 % 30, hr_lt⟩
        (by dsimp only; clear * - hmod2; omega)
        (by dsimp only; clear * - hmod3; omega)
        (by dsimp only; clear * - hmod5_ne0; omega)
        (by dsimp only; clear * - hmod5_ne4; omega)
    have hsq_lt : A1 * p2 * p2 < LIMIT := by
      have hp3_ge : p2 ≤ p3 ^ a3 := le_trans (by omega) (le_pow_of_pos (by omega) ha3)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (A1 * p2) hp3_ge) hlt
    have hb0_le : p2_lo / 30 ≤ p2 / 30 := Nat.div_le_div_right hp2_ge_lo
    have hb1_ge : p2 / 30 ≤ p2_hi / 30 := Nat.div_le_div_right hp2_le_hi
    have hA3_ok := checkP2Blocks_sound (p2_hi / 30 - p2_lo / 30 + 1) (p2_lo / 30) hck.1
      hb0_le (by omega) hp2_ge_lo hp2_le_hi hsq_lt hmod30
    exact checkA3Full_sound hA3_ok hp2_ge hp23 ha3 hlt hA2_def hA2p3_def h3_3 h3_5 hEq
  · have ha2_ge2 : 2 ≤ a2 := by omega
    have hmod2 : p2 % 2 = 1 := by rcases hp2_odd with ⟨k, hk⟩; omega
    set p2_start := if p2_lo % 2 == 1 then p2_lo else p2_lo + 1
    have hp2_start_le : p2_start ≤ p2 := by
      dsimp only [p2_start]
      split
      · exact hp2_ge_lo
      · rename_i h; simp only [beq_iff_eq] at h; clear * - h hp2_ge_lo hmod2; omega
    have hp2_start_par : p2 % 2 = p2_start % 2 := by
      dsimp only [p2_start]
      split
      · rename_i h; simp only [beq_iff_eq] at h; clear * - h hmod2; omega
      · rename_i h; simp only [beq_iff_eq] at h; clear * - h hmod2; omega
    have hnot_lt_start : ¬ (p2_hi < p2_start) := by omega
    have hok2 := hck.2
    simp only [hnot_lt_start, ↓reduceIte] at hok2
    exact checkP2Ge2Loop_sound ((p2_hi - p2_start) / 2 + 2) p2_start hok2
      hp2_start_le hp2_start_par hp2_le_hi hp2_p hp2_ge ha2_ge2 hp23 ha3
      hlt hA2_def hA2p3_def h2_3 h2_5 h3_3 h3_5 hEq

private lemma checkA1Loop_sound {B sB p1 a1 p2 a2 p3 a3 : ℕ} :
    ∀ fuel k,
      checkA1Loop B sB p1 fuel (p1 ^ k) (sigmaPE p1 k) = true →
      k ≤ a1 →
      157 ≤ p1 → p1 + 2 ≤ p2 → p2.Prime → Odd p2 → 1 ≤ a2 → p2 + 2 ≤ p3 → 1 ≤ a3 →
      B ≤ sB →
      sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
      (sB * sigmaPE p1 a1) * (p2 + 1) < 2 * (B * p1 ^ a1 * p2) →
      (sB * sigmaPE p1 a1) * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
      (2 ≤ a3 → ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * (p3 + 1) < 2 * (B * p1 ^ a1 * p2 ^ a2) * p3) →
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      sigmaPE p1 a1 % 3 ≠ 0 → sigmaPE p1 a1 % 5 ≠ 0 →
      sigmaPE p2 a2 % 3 ≠ 0 → sigmaPE p2 a2 % 5 ≠ 0 →
      sigmaPE p3 a3 % 3 ≠ 0 → sigmaPE p3 a3 % 5 ≠ 0 →
      (((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
         2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
       ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
         2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 14) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro k hck; simp [checkA1Loop] at hck
  | succ fuel ih =>
    intro k hck hka hp1_lo hp12 hp2_p hp2_odd ha2 hp23 ha3 hB_le_sB
      hA1_def hA1p2_def hA2_def hA2p3_def hlt h1_3 h1_5 h2_3 h2_5 h3_3 h3_5 hEq
    unfold checkA1Loop at hck
    by_cases hbig : B * p1 ^ k * (p1 + 2) * (p1 + 4) ≥ LIMIT
    · have hp1p : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) hka
      have hp2p : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (le_pow_of_pos (by omega) ha2)
      have hp3p : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (le_pow_of_pos (by omega) ha3)
      have : B * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1p) hp2p) hp3p
      omega
    · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at hck
      by_cases heq : k = a1
      · subst heq
        have h3b : (sigmaPE p1 k % 3 == 0) = false := beq_false_of_ne h1_3
        have h5b : (sigmaPE p1 k % 5 == 0) = false := beq_false_of_ne h1_5
        have hok := hck.1
        simp only [h3b, h5b, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        have hA1_le : B * p1 ^ k ≤ sB * sigmaPE p1 k :=
          Nat.mul_le_mul hB_le_sB (sigmaPE_ge_pow p1 k)
        exact checkP2All_sound hok hp1_lo hp12 hp2_p hp2_odd ha2 hp23 ha3
          hA1_le hA1_def hA1p2_def hA2_def hA2p3_def hlt h2_3 h2_5 h3_3 h3_5 hEq
      · have hpow' : p1 ^ k * p1 = p1 ^ (k + 1) := by ring
        have hrec := hck.2
        rw [hpow'] at hrec
        exact ih (k + 1) hrec (by omega) hp1_lo hp12 hp2_p hp2_odd ha2 hp23 ha3 hB_le_sB
          hA1_def hA1p2_def hA2_def hA2p3_def hlt h1_3 h1_5 h2_3 h2_5 h3_3 h3_5 hEq

private lemma checkP1Loop_sound {B sB p1 a1 p2 a2 p3 a3 : ℕ} :
    ∀ fuel pcur,
      checkP1Loop B sB fuel pcur = true →
      157 ≤ pcur → pcur ≤ p1 → pcur % 2 = 1 → p1 % 2 = 1 → p1 < 531 →
      p1.Prime → 1 ≤ a1 → p1 + 2 ≤ p2 → p2.Prime → Odd p2 → 1 ≤ a2 → p2 + 2 ≤ p3 → 1 ≤ a3 →
      B ≤ sB → 0 < sB →
      sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
      (sB * sigmaPE p1 a1) * (p2 + 1) < 2 * (B * p1 ^ a1 * p2) →
      (sB * sigmaPE p1 a1) * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
      (2 ≤ a3 → ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * (p3 + 1) < 2 * (B * p1 ^ a1 * p2 ^ a2) * p3) →
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      sigmaPE p1 a1 % 3 ≠ 0 → sigmaPE p1 a1 % 5 ≠ 0 →
      sigmaPE p2 a2 % 3 ≠ 0 → sigmaPE p2 a2 % 5 ≠ 0 →
      sigmaPE p3 a3 % 3 ≠ 0 → sigmaPE p3 a3 % 5 ≠ 0 →
      (((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
         2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
       ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
         2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 14) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro pcur hck; simp [checkP1Loop] at hck
  | succ fuel ih =>
    intro pcur hck hcur_lo hle hcur_odd hp1_odd hp1_hi hp1_p ha1 hp12 hp2_p hp2_odd ha2 hp23 ha3
      hB_le_sB hsB_pos hA1_def hA1p2_def hA2_def hA2p3_def hlt h1_3 h1_5 h2_3 h2_5 h3_3 h3_5 hEq
    unfold checkP1Loop at hck
    have hnot531 : ¬ (pcur ≥ 531) := by omega
    have hnot_sz : ¬ (B * pcur * (pcur + 2) * (pcur + 4) ≥ LIMIT) := by
      have hp1p : pcur ≤ p1 ^ a1 := le_trans hle (le_pow_of_pos (by omega) ha1)
      have hp2p : pcur + 2 ≤ p2 ^ a2 := le_trans (by omega) (le_pow_of_pos (by omega) ha2)
      have hp3p : pcur + 4 ≤ p3 ^ a3 := le_trans (by omega) (le_pow_of_pos (by omega) ha3)
      have : B * pcur * (pcur + 2) * (pcur + 4) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1p) hp2p) hp3p
      omega
    have hnot_ab : ¬ (sB * pcur * (pcur + 2) * (pcur + 4) ≤
        2 * B * (pcur - 1) * (pcur + 1) * (pcur + 3)) := by
      have hab : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        have hassoc : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = 2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 := by ring
        rw [hassoc]; rcases hEq with h2 | h14 <;> omega
      have h1 : (pcur - 1) * sigmaPE p1 a1 < pcur * p1 ^ a1 := sigmaPE_le_ratio (q := pcur) (by omega) hle
      have h2 : (pcur + 1) * sigmaPE p2 a2 < (pcur + 2) * p2 ^ a2 := sigmaPE_le_ratio (q := pcur + 2) (by omega) (by omega)
      have h3 : (pcur + 3) * sigmaPE p3 a3 < (pcur + 4) * p3 ^ a3 := sigmaPE_le_ratio (q := pcur + 4) (by omega) (by omega)
      have hm1 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h3
      have hmul : (2 * B * (pcur - 1) * (pcur + 1) * (pcur + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          (sB * pcur * (pcur + 2) * (pcur + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
        calc (2 * B * (pcur - 1) * (pcur + 1) * (pcur + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
            = ((pcur - 1) * (pcur + 1) * (pcur + 3)) * (2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by ring
          _ < ((pcur - 1) * (pcur + 1) * (pcur + 3)) *
                (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
              Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          _ = sB * (((pcur - 1) * sigmaPE p1 a1) * ((pcur + 1) * sigmaPE p2 a2) *
                ((pcur + 3) * sigmaPE p3 a3)) := by ring
          _ < sB * ((pcur * p1 ^ a1) * ((pcur + 2) * p2 ^ a2) * ((pcur + 4) * p3 ^ a3)) :=
              Nat.mul_lt_mul_of_pos_left hm2 hsB_pos
          _ = (sB * pcur * (pcur + 2) * (pcur + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      have hlt' := Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hcond_f : (decide (pcur ≥ 531) || decide (B * pcur * (pcur + 2) * (pcur + 4) ≥ LIMIT) ||
        decide (sB * pcur * (pcur + 2) * (pcur + 4) ≤ 2 * B * (pcur - 1) * (pcur + 1) * (pcur + 3))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hnot531, hnot_sz⟩, hnot_ab⟩
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : pcur = p1
    · subst heq
      have hsd := hasSmallDiv23_false_of_prime hp1_p hcur_lo
      have hok := hck.1
      simp only [hsd, Bool.false_eq_true, ↓reduceIte] at hok
      have hok' : checkA1Loop B sB pcur 8 (pcur ^ 1) (sigmaPE pcur 1) = true := by
        simpa [pow_one, sigmaPE] using hok
      exact checkA1Loop_sound 8 1 hok' ha1 hcur_lo hp12 hp2_p hp2_odd ha2 hp23 ha3
        hB_le_sB hA1_def hA1p2_def hA2_def hA2p3_def hlt h1_3 h1_5 h2_3 h2_5 h3_3 h3_5 hEq
    · exact ih (pcur + 2) hck.2 (by omega) (by omega) (by omega) hp1_odd hp1_hi hp1_p ha1
        hp12 hp2_p hp2_odd ha2 hp23 ha3 hB_le_sB hsB_pos hA1_def hA1p2_def hA2_def hA2p3_def
        hlt h1_3 h1_5 h2_3 h2_5 h3_3 h3_5 hEq

private lemma checkPowLoop_sound {q remV : ℕ} {cont : ℕ → ℕ → Bool} {dq sdq e_act : ℕ} :
    ∀ fuel k,
      checkPowLoop q remV cont dq sdq fuel (q ^ k) (sigmaPE q k) = true →
      1 ≤ q → k ≤ e_act →
      dq * q ^ e_act * remV < LIMIT →
      sigmaPE q e_act % 3 ≠ 0 →
      sigmaPE q e_act % 5 ≠ 0 →
      cont (dq * q ^ e_act) (sdq * sigmaPE q e_act) = true := by
  intro fuel
  induction fuel with
  | zero => intro k hck; simp [checkPowLoop] at hck
  | succ fuel ih =>
    intro k hck hq hke hlt h3 h5
    unfold checkPowLoop at hck
    by_cases hbig : dq * q ^ k * remV ≥ LIMIT
    · have hpow : q ^ k ≤ q ^ e_act := Nat.pow_le_pow_right hq hke
      have : dq * q ^ k * remV ≤ dq * q ^ e_act * remV :=
        Nat.mul_le_mul_right remV (Nat.mul_le_mul_left dq hpow)
      omega
    · simp only [hbig, ↓reduceIte, Bool.and_eq_true] at hck
      by_cases heq : k = e_act
      · subst heq
        have h3b : (sigmaPE q k % 3 == 0) = false := beq_false_of_ne h3
        have h5b : (sigmaPE q k % 5 == 0) = false := beq_false_of_ne h5
        have hok := hck.1
        simp only [h3b, h5b, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        exact hok
      · have hpow' : q ^ k * q = q ^ (k + 1) := by ring
        have hrec := hck.2
        rw [hpow'] at hrec
        exact ih (k + 1) hrec hq (by omega) hlt h3 h5

/- ### Part 6: Main box closure -/

private lemma box_false {e5 e31 e97 p1 a1 p2 a2 p3 a3 n : ℕ}
    (he5 : 3 ≤ e5) (he31 : 1 ≤ e31) (he97 : 1 ≤ e97)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_153 : 153 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hn_raw : n = 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt21 : n < 10 ^ 21) (hWeird : n.Weird)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hn_lt : n < LIMIT := by rw [← ten_pow_21_eq_LIMIT]; exact hn_lt21
  -- Establish 157 ≤ p1 (153 = 9*17, 154 = 2*77, 155 = 5*31, 156 = 2*78 are composite)
  have hp1_lo : 157 ≤ p1 := by
    by_contra hlt
    have : p1 = 153 ∨ p1 = 154 ∨ p1 = 155 ∨ p1 = 156 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp1_p (by norm_num)
  have hp2_lo : 159 ≤ p2 := by omega
  have hp3_lo : 161 ≤ p3 := by omega
  have hp1_ge1 : 1 ≤ p1 := by omega
  have hp2_ge1 : 1 ≤ p2 := by omega
  have hp3_ge1 : 1 ≤ p3 := by omega
  -- Coprimality and divisor-sum factorization
  have hp5_c : Nat.Prime 5 := by decide
  have hp31_c : Nat.Prime 31 := by decide
  have hp97_c : Nat.Prime 97 := by decide
  have hcop_pow : ∀ {q r c d : ℕ}, q.Prime → r.Prime → q < r → (q ^ c).Coprime (r ^ d) :=
    fun hq hr hlt => ((prime_coprime_of_lt hq hr hlt).pow_left _).pow_right _
  have hcop_21 : ∀ {r d : ℕ}, r.Prime → 7 < r → (21 : ℕ).Coprime (r ^ d) := fun {r d} hr h7 => by
    have hc3 := prime_coprime_of_lt (by decide : Nat.Prime 3) hr (by omega)
    have hc7 := prime_coprime_of_lt (by decide : Nat.Prime 7) hr (by omega)
    have hc21 : (21 : ℕ).Coprime r := by
      have h := hc3.mul_left hc7
      simpa using h
    exact hc21.pow_right d
  set B := 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 with hB_def
  set A1 := B * p1 ^ a1 with hA1_def
  set A2 := A1 * p2 ^ a2 with hA2_def
  have hn_def : n = A2 * p3 ^ a3 := by
    rw [hn_raw, hA2_def, hA1_def, hB_def]
  set sB := 32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 with hsB_def
  set sA1 := sB * sigmaPE p1 a1 with hsA1_def
  set sA2 := sA1 * sigmaPE p2 a2 with hsA2_def
  have hsig21 : ∑ d ∈ (21 : ℕ).divisors, d = 32 := by decide
  have hsigB : ∑ d ∈ B.divisors, d = sB := by
    have hc1 : (21 : ℕ).Coprime (5 ^ e5) := by
      have h : (21 : ℕ).Coprime 5 := by decide
      exact h.pow_right e5
    have hc2 : (21 * 5 ^ e5).Coprime (31 ^ e31) :=
      (hcop_21 hp31_c (by decide)).mul_left (hcop_pow hp5_c hp31_c (by decide))
    have hc3 : (21 * 5 ^ e5 * 31 ^ e31).Coprime (97 ^ e97) :=
      ((hcop_21 hp97_c (by decide)).mul_left (hcop_pow hp5_c hp97_c (by decide))).mul_left
        (hcop_pow hp31_c hp97_c (by decide))
    dsimp only [B, sB]
    rw [sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      hsig21, sum_divisors_prime_pow hp5_c, sum_divisors_prime_pow hp31_c,
      sum_divisors_prime_pow hp97_c]
  have hcop_Bp1 : B.Coprime (p1 ^ a1) :=
    (((hcop_21 hp1_p (by omega)).mul_left (hcop_pow hp5_c hp1_p (by omega))).mul_left
      (hcop_pow hp31_c hp1_p (by omega))).mul_left (hcop_pow hp97_c hp1_p (by omega))
  have hsigA1 : ∑ d ∈ A1.divisors, d = sA1 := by
    dsimp only [A1, sA1]
    rw [sum_divisors_mul_coprime hcop_Bp1, hsigB, sum_divisors_prime_pow hp1_p]
  have hcop_A1p2 : A1.Coprime (p2 ^ a2) :=
    ((((hcop_21 hp2_p (by omega)).mul_left (hcop_pow hp5_c hp2_p (by omega))).mul_left
      (hcop_pow hp31_c hp2_p (by omega))).mul_left (hcop_pow hp97_c hp2_p (by omega))).mul_left
      (hcop_pow hp1_p hp2_p (by omega))
  have hsigA2 : ∑ d ∈ A2.divisors, d = sA2 := by
    dsimp only [A2, sA2]
    rw [sum_divisors_mul_coprime hcop_A1p2, hsigA1, sum_divisors_prime_pow hp2_p]
  have hcop_A2p3 : A2.Coprime (p3 ^ a3) :=
    (((((hcop_21 hp3_p (by omega)).mul_left (hcop_pow hp5_c hp3_p (by omega))).mul_left
      (hcop_pow hp31_c hp3_p (by omega))).mul_left (hcop_pow hp97_c hp3_p (by omega))).mul_left
      (hcop_pow hp1_p hp3_p (by omega))).mul_left (hcop_pow hp2_p hp3_p (by omega))
  have hsign : ∑ d ∈ n.divisors, d = sA2 * sigmaPE p3 a3 := by
    rw [hn_def, sum_divisors_mul_coprime hcop_A2p3, hsigA2, sum_divisors_prime_pow hp3_p]
  -- Positivity & lower bounds
  have hB_ge : 7893375 ≤ B := by
    have h5 : 125 ≤ 5 ^ e5 := by
      calc 125 = 5 ^ 3 := by decide
        _ ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
    have h31 := le_pow_of_pos (by decide : 1 ≤ 31) he31
    have h97 := le_pow_of_pos (by decide : 1 ≤ 97) he97
    dsimp only [B]
    calc 7893375 = 21 * 125 * 31 * 97 := by decide
      _ ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21 h5) h31) h97
  have hA1_ge : 1239259875 ≤ A1 := by
    have hp1p : 157 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
    dsimp only [A1]
    calc 1239259875 = 7893375 * 157 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1p
  have hA2_ge : 197042320125 ≤ A2 := by
    have hp2p : 159 ≤ p2 ^ a2 := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
    dsimp only [A2]
    calc 197042320125 = 1239259875 * 159 := by decide
      _ ≤ A1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge hp2p
  have hA1_pos : 0 < A1 := by omega
  have hA2_pos : 0 < A2 := by omega
  have hn_pos : 0 < n := by
    rw [hn_def]
    exact Nat.mul_pos hA2_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hsB_pos : 0 < sB := by
    dsimp only [sB]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos 5 e5))
      (sigmaPE_pos 31 e31)) (sigmaPE_pos 97 e97)
  have hB_le_sB : B ≤ sB := by
    rw [← hsigB]
    have hmem : B ∈ B.divisors := Nat.mem_divisors.mpr ⟨dvd_refl B, by omega⟩
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
  -- p1 < 531 and tail smallness bounds
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  have hp1_lt531 : p1 < 531 := by
    apply bound_p1_lt hp1_lo hp12 hp23
    rw [← hn_raw]
    have hsig_raw : ∑ d ∈ n.divisors, d =
        32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := hsign
    rw [← hsig_raw]
    exact hab_n
  have hp1_small : 25 * p1 < B := by omega
  have hp2_small : 25 * p2 < A1 := bound_p2_small (p3 := p3) hA1_ge hp2_ge1 ha2 (by omega) ha3
    (by rw [hn_def, hA2_def]) hn_lt
  have hp3_small : 25 * p3 < A2 := bound_p3_small hA2_ge hp3_lo ha3 hn_def hn_lt
  -- Excess Δ and 10 * Δ < n
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 10 * Delta < n := by
    have hsig_lt : 10 * (∑ d ∈ n.divisors, d) < 21 * n := by
      rw [hsign, hn_raw]
      dsimp only [sA2, sA1, sB]
      exact bound_delta_ratio hp1_lo hp2_lo hp3_lo
    dsimp only [Delta]; clear * - hsig_lt hab_n; omega
  -- Case 1: Δ ≥ 18 — closed 100% symbolically from single seed 2625!
  by_cases hDelta_ge : 18 ≤ Delta
  · obtain ⟨T, hT_sub, hT_sum⟩ :=
      lift_all_symbolic he5 he31 he97 ha1 ha2 ha3 hp1_p hp2_p hp3_p
        hp1_lo hp12 hp23 hn_raw hp1_small hp2_small hp3_small hDelta_ge hDelta_ratio
    exact not_weird_of_excess_subset hn_pos hWeird T hT_sub hT_sum
  -- Case 2: Δ < 18 — derive Δ % 4 = 2 ⇒ Δ ∈ {2, 6, 10, 14}
  have h32_sig : 32 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; dsimp only [sA2, sA1, sB]
    exact ⟨sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_raw]
    refine ((((((Odd.mul (⟨10, rfl⟩ : Odd 21) (Odd.pow ⟨2, rfl⟩)).mul (Odd.pow ⟨15, rfl⟩)).mul
      (Odd.pow ⟨48, rfl⟩)).mul (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd))
  have hDelta_mod4 : Delta % 4 = 2 := by
    rcases h32_sig with ⟨ks, hks⟩
    rcases hn_odd with ⟨ko, hko⟩
    dsimp only [Delta]; clear * - hab_n hks hko; omega
  have h21_n : 21 ∣ n := by
    rw [hn_raw]
    exact ⟨5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have h3_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 21) h21_n
  have h7_n : 7 ∣ n := dvd_trans (by decide : 7 ∣ 21) h21_n
  have h5_n : 5 ∣ n := by
    rw [hn_raw]
    have h : 5 ∣ 5 ^ e5 := dvd_pow_self 5 (by clear * - he5; omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _
  have hn_gt7 : 7 < n := by
    have hp3p : 161 ≤ p3 ^ a3 := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
    calc 7 < 197042320125 * 161 := by norm_num
      _ ≤ A2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge hp3p
      _ = n := hn_def.symm
  have hDelta_cases : Delta = 6 ∨ Delta = 10 ∨ (Delta = 2 ∨ Delta = 14) := by
    clear * - hDelta_ge hDelta_mod4; omega
  rcases hDelta_cases with h6 | h10 | h2_14
  · -- Δ = 6 = 1 + 5
    exact not_weird_of_pair hn_pos hWeird (one_dvd n) (by clear * - hn_gt7; omega) h5_n
      (by clear * - hn_gt7; omega) (by decide) (by dsimp only [Delta] at h6; clear * - h6; omega)
  · -- Δ = 10 = 3 + 7
    exact not_weird_of_pair hn_pos hWeird h3_n (by clear * - hn_gt7; omega) h7_n
      (by clear * - hn_gt7; omega) (by decide) (by dsimp only [Delta] at h10; clear * - h10; omega)
  · -- Δ ∈ {2, 14}: first derive 3 ∤ σ(n) and 5 ∤ σ(n)
    have hndvd3_sig : ¬ (3 ∣ ∑ d ∈ n.divisors, d) := fun h3s => by
      rcases h3s with ⟨k1, hk1⟩
      rcases h3_n with ⟨k2, hk2⟩
      dsimp only [Delta] at h2_14
      rcases h2_14 with h2 | h14
      · clear * - hab_n hk1 hk2 h2; omega
      · clear * - hab_n hk1 hk2 h14; omega
    have hndvd5_sig : ¬ (5 ∣ ∑ d ∈ n.divisors, d) := fun h5s => by
      rcases h5s with ⟨k1, hk1⟩
      rcases h5_n with ⟨k2, hk2⟩
      dsimp only [Delta] at h2_14
      rcases h2_14 with h2 | h14
      · clear * - hab_n hk1 hk2 h2; omega
      · clear * - hab_n hk1 hk2 h14; omega
    have hsig_fac : ∑ d ∈ n.divisors, d =
        32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := hsign
    have hne3 : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → x % 3 ≠ 0 := fun x hx hm =>
      hndvd3_sig (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hx)
    have hne5 : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → x % 5 ≠ 0 := fun x hx hm =>
      hndvd5_sig (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hx)
    have hs5_dvd : sigmaPE 5 e5 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 31 e31 * sigmaPE 97 e97 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    have hs31_dvd : sigmaPE 31 e31 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 5 e5 * sigmaPE 97 e97 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    have hs97_dvd : sigmaPE 97 e97 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    have hsp1_dvd : sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    have hsp2_dvd : sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩
    have hsp3_dvd : sigmaPE p3 a3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_fac]; exact ⟨32 * sigmaPE 5 e5 * sigmaPE 31 e31 * sigmaPE 97 e97 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
    have hs5_3 := hne3 _ hs5_dvd; have hs5_5 := hne5 _ hs5_dvd
    have hs31_3 := hne3 _ hs31_dvd; have hs31_5 := hne5 _ hs31_dvd
    have hs97_3 := hne3 _ hs97_dvd; have hs97_5 := hne5 _ hs97_dvd
    have hsp1_3 := hne3 _ hsp1_dvd; have hsp1_5 := hne5 _ hsp1_dvd
    have hsp2_3 := hne3 _ hsp2_dvd; have hsp2_5 := hne5 _ hsp2_dvd
    have hsp3_3 := hne3 _ hsp3_dvd; have hsp3_5 := hne5 _ hsp3_dvd
    -- Proper-divisor deficiencies needed for checkP1Loop_sound
    have hA1_lt_n : A1 < n := by
      have hp23_gt1 : 1 < p2 ^ a2 * p3 ^ a3 := by
        have h2 : 159 ≤ p2 ^ a2 := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
        have h3 : 161 ≤ p3 ^ a3 := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
        calc 1 < 159 * 161 := by decide
          _ ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul h2 h3
      rw [hn_def, hA2_def]
      have : A1 * (p2 ^ a2 * p3 ^ a3) = A1 * p2 ^ a2 * p3 ^ a3 := by ring
      rw [← this]
      exact lt_mul_of_one_lt_right hA1_pos hp23_gt1
    have hA1_def_ineq : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
      have hdvd : A1 ∣ n := by rw [hn_def, hA2_def]; exact dvd_mul_of_dvd_left (dvd_mul_right A1 _) _
      have hd := sum_divisors_lt_of_deficient (hDef A1 (Nat.mem_properDivisors.mpr ⟨hdvd, hA1_lt_n⟩))
      rw [hsigA1] at hd; exact hd
    have hA2_lt_n : A2 < n := by
      rw [hn_def]
      exact lt_mul_of_one_lt_right hA2_pos
        (lt_of_lt_of_le (by decide : 1 < 161) (le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)))
    have hA2_def_ineq : (sB * sigmaPE p1 a1) * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
      have hdvd : A2 ∣ n := by rw [hn_def]; exact dvd_mul_right A2 _
      have hd := sum_divisors_lt_of_deficient (hDef A2 (Nat.mem_properDivisors.mpr ⟨hdvd, hA2_lt_n⟩))
      rw [hsigA2] at hd; exact hd
    have hA1p2_def : (sB * sigmaPE p1 a1) * (p2 + 1) < 2 * (B * p1 ^ a1 * p2) := by
      have hdvd : A1 * p2 ∣ n := by
        rw [hn_def, hA2_def]
        have h : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (Nat.pos_iff_ne_zero.mp ha2)
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl A1) h) _
      have hlt : A1 * p2 < n := by
        have hle : A1 * p2 ≤ A2 := by dsimp only [A2]; exact Nat.mul_le_mul_left A1 (le_pow_of_pos hp2_ge1 ha2)
        exact lt_of_le_of_lt hle hA2_lt_n
      have hd := sum_divisors_lt_of_deficient (hDef (A1 * p2) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
      have hc : A1.Coprime p2 := by
        have h : A1.Coprime (p2 ^ 1) :=
          ((((hcop_21 hp2_p (by omega)).mul_left (hcop_pow hp5_c hp2_p (by omega))).mul_left
            (hcop_pow hp31_c hp2_p (by omega))).mul_left (hcop_pow hp97_c hp2_p (by omega))).mul_left
            (hcop_pow hp1_p hp2_p (by omega))
        rwa [pow_one] at h
      rw [sum_divisors_mul_coprime hc, hsigA1] at hd
      have hsigp2 : ∑ d ∈ p2.divisors, d = p2 + 1 := by
        simpa [sigmaPE, add_comm] using sum_divisors_prime_pow hp2_p 1
      rwa [hsigp2] at hd
    have hA2p3_def : 2 ≤ a3 → ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * (p3 + 1) <
        2 * (B * p1 ^ a1 * p2 ^ a2) * p3 := fun ha3_ge2 => by
      have hdvd : A2 * p3 ∣ n := by
        rw [hn_def]
        have h : p3 ∣ p3 ^ a3 := dvd_pow_self p3 (Nat.pos_iff_ne_zero.mp ha3)
        exact Nat.mul_dvd_mul (dvd_refl A2) h
      have hlt : A2 * p3 < n := by
        rw [hn_def]
        have hp3_lt : p3 < p3 ^ a3 := by
          calc p3 = p3 * 1 := (mul_one p3).symm
            _ < p3 * p3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = p3 ^ 2 := by ring
            _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_ge2
        exact Nat.mul_lt_mul_of_pos_left hp3_lt hA2_pos
      have hd := sum_divisors_lt_of_deficient (hDef (A2 * p3) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
      have hc : A2.Coprime p3 := by
        have h : A2.Coprime (p3 ^ 1) :=
          (((((hcop_21 hp3_p (by omega)).mul_left (hcop_pow hp5_c hp3_p (by omega))).mul_left
            (hcop_pow hp31_c hp3_p (by omega))).mul_left (hcop_pow hp97_c hp3_p (by omega))).mul_left
            (hcop_pow hp1_p hp3_p (by omega))).mul_left (hcop_pow hp2_p hp3_p (by omega))
        rwa [pow_one] at h
      rw [sum_divisors_mul_coprime hc, hsigA2] at hd
      have hsigp3 : ∑ d ∈ p3.divisors, d = p3 + 1 := by
        simpa [sigmaPE, add_comm] using sum_divisors_prime_pow hp3_p 1
      rw [hsigp3] at hd
      simpa [sA2, sA1, A2, A1, mul_assoc] using hd
    -- Dispatch e5 into 3 (contra), 4 (d_e5_4_ok), 5 (contra), 6 (d_e5_6_ok), ≥ 7 (d_e5_ge7_ok)
    have hAfter5_ok : checkAfter5 (21 * 5 ^ e5) (32 * sigmaPE 5 e5) = true := by
      by_cases h3 : e5 = 3
      · subst h3; exact absurd (by decide : sigmaPE 5 3 % 3 = 0) hs5_3
      · by_cases h4 : e5 = 4
        · subst h4
          have h54 : (5 : ℕ) ^ 4 = 625 := by decide
          have hs54 : sigmaPE 5 4 = 781 := by decide
          rw [h54, hs54]; exact d_e5_4_ok
        · by_cases h5 : e5 = 5
          · subst h5; exact absurd (by decide : sigmaPE 5 5 % 3 = 0) hs5_3
          · by_cases h6 : e5 = 6
            · subst h6
              have h56 : (5 : ℕ) ^ 6 = 15625 := by decide
              have hs56 : sigmaPE 5 6 = 19531 := by decide
              rw [h56, hs56]; exact d_e5_6_ok
            · have he5_ge7 : 7 ≤ e5 := by omega
              have hlt5 : 21 * 5 ^ e5 * (31 * 97 * 157 * 159 * 161) < LIMIT := by
                have h31p := le_pow_of_pos (by decide : 1 ≤ 31) he31
                have h97p := le_pow_of_pos (by decide : 1 ≤ 97) he97
                have hp1p := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
                have hp2p := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
                have hp3p := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
                have hle : 21 * 5 ^ e5 * (31 * 97 * 157 * 159 * 161) ≤ n := by
                  rw [hn_raw]
                  calc 21 * 5 ^ e5 * (31 * 97 * 157 * 159 * 161)
                      = 21 * 5 ^ e5 * 31 * 97 * 157 * 159 * 161 := by ring
                    _ ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
                        gcongr
                exact lt_of_le_of_lt hle hn_lt
              exact checkPowLoop_sound 10 7 d_e5_ge7_ok (by decide) he5_ge7 hlt5 hs5_3 hs5_5
    have hAfter31_ok : checkAfter31 (21 * 5 ^ e5 * 31 ^ e31) (32 * sigmaPE 5 e5 * sigmaPE 31 e31) = true := by
      have hlt31 : (21 * 5 ^ e5) * 31 ^ e31 * (97 * 157 * 159 * 161) < LIMIT := by
        have h97p := le_pow_of_pos (by decide : 1 ≤ 97) he97
        have hp1p := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
        have hp2p := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
        have hp3p := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
        have hle : (21 * 5 ^ e5) * 31 ^ e31 * (97 * 157 * 159 * 161) ≤ n := by
          rw [hn_raw]
          calc (21 * 5 ^ e5) * 31 ^ e31 * (97 * 157 * 159 * 161)
              = 21 * 5 ^ e5 * 31 ^ e31 * 97 * 157 * 159 * 161 := by ring
            _ ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by gcongr
        exact lt_of_le_of_lt hle hn_lt
      have h31_1 : (31 : ℕ) = 31 ^ 1 := by decide
      have hs31_1 : (32 : ℕ) = sigmaPE 31 1 := by decide
      unfold checkAfter5 at hAfter5_ok
      rw [h31_1, hs31_1] at hAfter5_ok
      exact checkPowLoop_sound 8 1 hAfter5_ok (by decide) he31 hlt31 hs31_3 hs31_5
    have hP1_ok : checkP1Loop B sB 190 157 = true := by
      have hlt97 : (21 * 5 ^ e5 * 31 ^ e31) * 97 ^ e97 * (157 * 159 * 161) < LIMIT := by
        have hp1p := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
        have hp2p := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
        have hp3p := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
        have hle : (21 * 5 ^ e5 * 31 ^ e31) * 97 ^ e97 * (157 * 159 * 161) ≤ n := by
          rw [hn_raw]
          calc (21 * 5 ^ e5 * 31 ^ e31) * 97 ^ e97 * (157 * 159 * 161)
              = 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * 157 * 159 * 161 := by ring
            _ ≤ 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by gcongr
        exact lt_of_le_of_lt hle hn_lt
      have h97_1 : (97 : ℕ) = 97 ^ 1 := by decide
      have hs97_1 : (98 : ℕ) = sigmaPE 97 1 := by decide
      unfold checkAfter31 at hAfter31_ok
      rw [h97_1, hs97_1] at hAfter31_ok
      exact checkPowLoop_sound 8 1 hAfter31_ok (by decide) he97 hlt97 hs97_3 hs97_5
    have hEq_2_14 :
        ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
          2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 2 ∨
        ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 =
          2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 + 14 := by
      have hL : ∑ d ∈ n.divisors, d = ((sB * sigmaPE p1 a1) * sigmaPE p2 a2) * sigmaPE p3 a3 := by
        rw [hsign]
      have hR : n = (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 := by
        rw [hn_def, hA2_def, hA1_def]
      have hassoc : 2 * (B * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 = 2 * n := by rw [hR]; ring
      dsimp only [Delta] at h2_14
      rcases h2_14 with h2 | h14
      · left; clear * - hab_n hL hassoc h2; omega
      · right; clear * - hab_n hL hassoc h14; omega
    have hp1_mod2 : p1 % 2 = 1 := by rcases hp1_odd with ⟨k, hk⟩; omega
    have hn_lt_B : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by
      simpa [hn_def, hA2_def, hA1_def] using hn_lt
    exact checkP1Loop_sound 190 157 hP1_ok (by decide) hp1_lo (by decide) hp1_mod2 hp1_lt531
      hp1_p ha1 hp12 hp2_p hp2_odd ha2 hp23 ha3 hB_le_sB hsB_pos
      hA1_def_ineq hA1p2_def hA2_def_ineq hA2p3_def hn_lt_B
      hsp1_3 hsp1_5 hsp2_3 hsp2_5 hsp3_3 hsp3_5 hEq_2_14

end Erdos470Cutoff153H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro xs ys hcond hpair n hn_lt hWeird hDef
  clear hpair
  rcases hcond with ⟨hxs, hys_fold, hys_len⟩
  cases hxs with | cons h3 hxs =>
  cases hxs with | cons h5 hxs =>
  cases hxs with | cons h7 hxs =>
  cases hxs with | cons h31 hxs =>
  cases hxs with | cons h97 hxs =>
  cases hxs with | nil =>
  rename_i x3 x5 x7 x31 x97
  rcases x3 with ⟨q3, e3⟩
  rcases x5 with ⟨q5, e5⟩
  rcases x7 with ⟨q7, e7⟩
  rcases x31 with ⟨q31, e31⟩
  rcases x97 with ⟨q97, e97⟩
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only at h3 h5 h7 h31 h97 hys_fold
    rcases h3 with ⟨_, hp3, _, he3⟩
    rcases h5 with ⟨_, hp5, he5, _⟩
    rcases h7 with ⟨_, hp7, _, he7⟩
    rcases h31 with ⟨_, hp31, he31, _⟩
    rcases h97 with ⟨_, hp97, he97, _⟩
    have he3_eq : 1 = e3 := he3 rfl
    have he7_eq : 1 = e7 := he7 rfl
    rcases hp3 with rfl; rcases hp5 with rfl; rcases hp7 with rfl
    rcases hp31 with rfl; rcases hp97 with rfl
    rcases he3_eq with rfl; rcases he7_eq with rfl
    rcases hys_fold with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2, hp23, _, hp3_p, hp3_odd, ha3, _⟩
    have hn_def :
        n = 21 * 5 ^ e5 * 31 ^ e31 * 97 ^ e97 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, pow_one]
      ring
    exact Erdos470Cutoff153H4.box_false he5 he31 he97
      hp1_p hp1_odd hp1_lo ha1 hp2_p hp2_odd hp12 ha2 hp3_p hp3_odd hp23 ha3
      hn_def hn_lt hWeird hDef
  · simp at hys_len
