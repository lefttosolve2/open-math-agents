/-
Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1`:
  `closes [(3, 4, true), (5, 2, true), (17, 2, true), (131, 1, false)] 133 4 (10 ^ 21)`.

Attribution:
  - P. Erdős Problem #470 (`odd_weird_10_pow_21`, Wenjie Fang 2022, arXiv:2207.12906).
  - Defining reduction on canonical `main` `e4ee843720ca639429e83b84f8b8b7075d90353a`
    (blob `28a48166ca4b71d41b58118953d7b75d7a8e131f`, and ancestor reductions).
  - Adapts Math Neon 3's proper-divisor deficiency bounds, certified interval-coverage seed,
    and uniform symbolic prime-power lifting framework (from accepted cutoff-195 H2),
    formalized by Math Neon 3 for `@bdolan02`.

Method overview (`n = 585225 · 131^{e₁₃₁} · p₁^{a₁} · p₂^{a₂} · p₃^{a₃} · p₄^{a₄} < 10^{21}`,
with `585225 = 3⁴ · 5² · 17²`, `σ(585225) = 1151557`, odd primes `137 ≤ p₁ < p₂ < p₃ < p₄`):
  1. Unconditional abundancy (`10 · σ(n) < 21 · n`, so `10 · Δ < n`) and size bounds
     (`30 · p₁ < B`, `30 · p₂ < A₁`, `30 · p₃ < A₂`, `30 · p₄ < A₃`).
  2. All `Δ ≥ 23` close 100% symbolically from one certified 14-divisor seed `properDivs2025`
     (`S₀ = 1,726`, covering `[23, 1,703]`, preserving `4 · m ≤ 5 · S`), self-lifted directly
     across `17², 131^{e₁₃₁}, p₁^{a₁}, p₂^{a₂}, p₃^{a₃}, p₄^{a₄}` via `cover_pow_self`.
  3. For `Δ < 23`: `n < 10^{21}` forces `a₁ + a₂ + a₃ + a₄ ≤ 6`, so at least two tail exponents
     equal `1`, giving `4 ∣ σ(n)` and `Odd n ⇒ Δ % 4 = 2`. Five explicit two-divisor witnesses
     from `585225 ∣ n` (`1+5, 1+9, 5+9, 3+15, 5+17`) close `{6, 10, 14, 18, 22}`, leaving ONLY `Δ = 2`.
  4. From `Δ = 2`, `3 ∣ n ⇒ σ(n) % 3 = 2` (so `3 ∤ σ(n)`) and `5 ∣ n ⇒ 5 ∤ σ(n)`. Size forces
     `e₁₃₁ ≤ 3`, while `3 ∣ σ(131¹)` and `3 ∣ σ(131³)` force `e₁₃₁ = 2` (`B = 10,043,046,225`,
     `sB = 19,913,875,201`, `sB % 3 = 1`).
  5. At `e₁₃₁ = 2`, size forces `a₁ + a₂ + a₃ + a₄ ≤ 5`:
     - If all `aᵢ = 1`, then `3 ∤ (pᵢ + 1)` gives `(pᵢ + 1) % 3 = 2`, so `σ(n) % 3 = 1 ≠ 2`, contradiction.
     - If one `aᵢ = 2` and three `aⱼ = 1` (`n = B · q² · r₁ · r₂ · r₃`), then `3, 5 ∤ (rⱼ + 1)`
       forces `rⱼ % 30 ∈ {1, 7, 13}` (`r₁ ≥ 151`, `r₂ ≥ 157`, `r₃ ≥ 163`), and `n < 10^{21}` forces
       `q ≤ 160` and `r₁ < r₂ ≤ 211`. Then the proper divisor `d = B · q² · r₁ · r₂` already satisfies
       `σ(d) > 2 · d` (since `sB · 161 · 212² > 2 · B · 160 · 211²`), contradicting `d.Deficient`.
-/
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Cutoff-133 H1 closure for Erdős Problem #470 (`odd_weird_10_pow_21`)
-/

namespace Erdos470Cutoff133H1

/- ### Part 1: Arithmetic & divisor-sum helpers -/

private def LIMIT : ℕ := 1000000000000000000000

private lemma ten_pow_21_eq_LIMIT : (10 : ℕ) ^ 21 = LIMIT := by norm_num [LIMIT]

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

private lemma not_weird_of_two_divs {n a b : ℕ} (hn_pos : 0 < n) (hWeird : n.Weird)
    (hab_lt : a < b) (ha : a ∣ n) (hb : b ∣ n) (ha_lt : a < n) (hb_lt : b < n)
    (hsum : a + b = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hT_sub : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨ha, ha_lt⟩
    · exact Nat.mem_properDivisors.mpr ⟨hb, hb_lt⟩
  have hT_sum : ∑ d ∈ ({a, b} : Finset ℕ), d = (∑ d ∈ n.divisors, d) - 2 * n := by
    rw [Finset.sum_pair (by omega : a ≠ b)]; exact hsum
  exact not_weird_of_excess_subset hn_pos hWeird {a, b} hT_sub hT_sum

/- ### Part 2: Unconditional abundancy & size bounds -/

private lemma bound_delta_ratio {e131 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 137 ≤ p1) (hp2 : 139 ≤ p2) (hp3 : 141 ≤ p3) (hp4 : 143 ≤ p4) :
    10 * (1151557 * sigmaPE 131 e131 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h131 : 130 * sigmaPE 131 e131 < 131 * 131 ^ e131 := sigmaPE_lt_mul 131 e131 (by decide)
  have h1 : 136 * sigmaPE p1 a1 < 137 * p1 ^ a1 := sigmaPE_le_ratio (q := 137) (by decide) hp1
  have h2 : 138 * sigmaPE p2 a2 < 139 * p2 ^ a2 := sigmaPE_le_ratio (q := 139) (by decide) hp2
  have h3 : 140 * sigmaPE p3 a3 < 141 * p3 ^ a3 := sigmaPE_le_ratio (q := 141) (by decide) hp3
  have h4 : 142 * sigmaPE p4 a4 < 143 * p4 ^ a4 := sigmaPE_le_ratio (q := 143) (by decide) hp4
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt h131 h1) h2) h3) h4
  have hconst : 10 * 1151557 * 131 * 137 * 139 * 141 * 143 <
      21 * 585225 * 130 * 136 * 138 * 140 * 142 := by decide
  have hmul : (130 * 136 * 138 * 140 * 142) *
      (10 * (1151557 * sigmaPE 131 e131 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (130 * 136 * 138 * 140 * 142) *
      (21 * (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hL : (130 * 136 * 138 * 140 * 142) *
        (10 * (1151557 * sigmaPE 131 e131 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) =
        (10 * 1151557) * ((130 * sigmaPE 131 e131) *
          (136 * sigmaPE p1 a1) * (138 * sigmaPE p2 a2) *
          (140 * sigmaPE p3 a3) * (142 * sigmaPE p4 a4)) := by ring
    have hM : (10 * 1151557) * ((131 * 131 ^ e131) *
          (137 * p1 ^ a1) * (139 * p2 ^ a2) * (141 * p3 ^ a3) * (143 * p4 ^ a4)) =
        (10 * 1151557 * 131 * 137 * 139 * 141 * 143) *
        (131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hR : (21 * 585225 * 130 * 136 * 138 * 140 * 142) *
        (131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (130 * 136 * 138 * 140 * 142) *
        (21 * (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    calc (130 * 136 * 138 * 140 * 142) *
          (10 * (1151557 * sigmaPE 131 e131 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4))
        = (10 * 1151557) * ((130 * sigmaPE 131 e131) *
            (136 * sigmaPE p1 a1) * (138 * sigmaPE p2 a2) *
            (140 * sigmaPE p3 a3) * (142 * sigmaPE p4 a4)) := hL
      _ < (10 * 1151557) * ((131 * 131 ^ e131) *
            (137 * p1 ^ a1) * (139 * p2 ^ a2) * (141 * p3 ^ a3) * (143 * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ = (10 * 1151557 * 131 * 137 * 139 * 141 * 143) *
            (131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hM
      _ ≤ (21 * 585225 * 130 * 136 * 138 * 140 * 142) *
            (131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hconst)
      _ = (130 * 136 * 138 * 140 * 142) *
            (21 * (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := hR
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma bound_p1_small {B p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hB_ge : 76664475 ≤ B) (hp1_ge : 1 ≤ p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 ≤ p2) (ha2 : 1 ≤ a2) (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p1 < B := by
  by_contra h
  have hle : B ≤ 30 * p1 := by clear * - h; omega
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
  have hbig : B * B * B * B * B ≤ 810000 * n := by
    calc B * B * B * B * B ≤ B * (30 * p1) * (30 * p1) * (30 * p1) * (30 * p1) := by gcongr
      _ = 810000 * (B * (p1 * p1 * p1 * p1)) := by ring
      _ ≤ 810000 * n := Nat.mul_le_mul_left 810000 hn_ge
  have h5 : 810000 * LIMIT ≤ B * B * B * B * B := by
    calc 810000 * LIMIT ≤ 76664475 * 76664475 * 76664475 * 76664475 * 76664475 := by norm_num [LIMIT]
      _ ≤ B * B * B * B * B := by gcongr
  clear * - hbig h5 hn_lt; omega

private lemma bound_p2_small {A1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hA1_ge : 10503033075 ≤ A1) (hp2_ge : 1 ≤ p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3) (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p2 < A1 := by
  by_contra h
  have hle : A1 ≤ 30 * p2 := by clear * - h; omega
  have h1 : p2 ≤ p2 ^ a2 := le_pow_of_pos hp2_ge ha2
  have h2 : p2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by clear * - hp2_ge hp23; omega) ha3)
  have h3 : p2 ≤ p4 ^ a4 := le_trans (le_trans hp23 hp34) (le_pow_of_pos (by clear * - hp2_ge hp23 hp34; omega) ha4)
  have hpow3 : p2 * p2 * p2 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hn_ge : A1 * (p2 * p2 * p2) ≤ n := by
    rw [hn_def]
    calc A1 * (p2 * p2 * p2) ≤ A1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A1 hpow3
      _ = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A1 * A1 * A1 * A1 ≤ 27000 * n := by
    calc A1 * A1 * A1 * A1 ≤ A1 * (30 * p2) * (30 * p2) * (30 * p2) := by gcongr
      _ = 27000 * (A1 * (p2 * p2 * p2)) := by ring
      _ ≤ 27000 * n := Nat.mul_le_mul_left 27000 hn_ge
  have h4 : 27000 * LIMIT ≤ A1 * A1 * A1 * A1 := by
    calc 27000 * LIMIT ≤ 10503033075 * 10503033075 * 10503033075 * 10503033075 := by norm_num [LIMIT]
      _ ≤ A1 * A1 * A1 * A1 := by gcongr
  clear * - hbig h4 hn_lt; omega

private lemma bound_p3_small {A2 p3 a3 p4 a4 n : ℕ}
    (hA2_ge : 1459921597425 ≤ A2) (hp3_ge : 1 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p3 < A2 := by
  by_contra h
  have hle : A2 ≤ 30 * p3 := by clear * - h; omega
  have h1 : p3 ≤ p3 ^ a3 := le_pow_of_pos hp3_ge ha3
  have h2 : p3 ≤ p4 ^ a4 := le_trans hp34 (le_pow_of_pos (by clear * - hp3_ge hp34; omega) ha4)
  have hpow2 : p3 * p3 ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul h1 h2
  have hn_ge : A2 * (p3 * p3) ≤ n := by
    rw [hn_def]
    calc A2 * (p3 * p3) ≤ A2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A2 hpow2
      _ = A2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A2 * A2 * A2 ≤ 900 * n := by
    calc A2 * A2 * A2 ≤ A2 * (30 * p3) * (30 * p3) := by gcongr
      _ = 900 * (A2 * (p3 * p3)) := by ring
      _ ≤ 900 * n := Nat.mul_le_mul_left 900 hn_ge
  have h3 : 900 * LIMIT ≤ A2 * A2 * A2 := by
    calc 900 * LIMIT ≤ 1459921597425 * 1459921597425 * 1459921597425 := by norm_num [LIMIT]
      _ ≤ A2 * A2 * A2 := by gcongr
  clear * - hbig h3 hn_lt; omega

private lemma bound_p4_small {A3 p4 a4 n : ℕ}
    (hA3_ge : 205848945236925 ≤ A3) (hp4_ge : 1 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p4 < A3 := by
  by_contra h
  have hle : A3 ≤ 30 * p4 := by clear * - h; omega
  have hp4p : p4 ≤ p4 ^ a4 := le_pow_of_pos hp4_ge ha4
  have hn_ge : A3 * p4 ≤ n := by rw [hn_def]; exact Nat.mul_le_mul_left A3 hp4p
  have hsq : 30 * LIMIT ≤ A3 * A3 := by
    calc 30 * LIMIT ≤ 205848945236925 * 205848945236925 := by norm_num [LIMIT]
      _ ≤ A3 * A3 := Nat.mul_le_mul hA3_ge hA3_ge
  have hbig : A3 * A3 ≤ 30 * n := by
    calc A3 * A3 ≤ A3 * (30 * p4) := Nat.mul_le_mul_left A3 hle
      _ = 30 * (A3 * p4) := by ring
      _ ≤ 30 * n := Nat.mul_le_mul_left 30 hn_ge
  clear * - hsq hbig hn_lt; omega

/- ### Part 3: Certified 14-divisor seed `properDivs2025` & pure self-lifting (`Δ ≥ 23`) -/

private def dpStep (d : ℕ) (bs : ℕ) : ℕ := bs ||| (bs <<< d)

private def dpFold : List ℕ → ℕ → ℕ
  | [], bs => bs
  | d :: ds, bs => dpFold ds (dpStep d bs)

private def bitSet (bs t : ℕ) : Bool := ((bs >>> t) &&& 1) == 1

private lemma bitSet_dpStep {d bs t : ℕ} (h : bitSet (dpStep d bs) t = true) :
    bitSet bs t = true ∨ (d ≤ t ∧ bitSet bs (t - d) = true) := by
  unfold dpStep at h
  unfold bitSet at h ⊢
  simp only [beq_iff_eq] at h ⊢
  rw [Nat.shiftRight_or_distrib] at h
  have htest : ((bs >>> t) ||| ((bs <<< d) >>> t)).testBit 0 = true := by
    rw [Nat.testBit_zero]; simp only [Nat.and_one_is_mod] at h; simp [h]
  rw [Nat.testBit_or, Bool.or_eq_true] at htest
  rcases htest with h1 | h2
  · left
    rw [Nat.testBit_zero] at h1
    simp only [Nat.and_one_is_mod]
    cases hmod : (bs >>> t) % 2 with
    | zero => simp [hmod] at h1
    | succ k => have : (bs >>> t) % 2 < 2 := Nat.mod_lt _ (by decide); omega
  · right
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.add_zero] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨h2.1, ?_⟩
    have ht : (bs >>> (t - d)).testBit 0 = true := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]; exact h2.2
    rw [Nat.testBit_zero] at ht
    simp only [Nat.and_one_is_mod]
    cases hmod : (bs >>> (t - d)) % 2 with
    | zero => simp [hmod] at ht
    | succ k => have : (bs >>> (t - d)) % 2 < 2 := Nat.mod_lt _ (by decide); omega

private lemma dpFold_sound :
    ∀ (l : List ℕ) (bs : ℕ), l.Nodup →
      (∀ t, bitSet bs t = true → t = 0) →
      ∀ t, bitSet (dpFold l bs) t = true →
        ∃ T ⊆ l.toFinset, ∑ d ∈ T, d = t := by
  intro l
  induction l with
  | nil =>
    intro bs _ hbs t ht
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    have := hbs t ht; simp [this]
  | cons d ds ih =>
    intro bs hnd hbs t ht
    simp only [List.nodup_cons] at hnd
    have hnd_ds : ds.Nodup := hnd.2
    have hmem : d ∉ ds := hnd.1
    have hdp : dpFold (d :: ds) bs = dpFold ds (dpStep d bs) := rfl
    rw [hdp] at ht
    have hstep : ∀ (l' : List ℕ) (b : ℕ), l'.Nodup →
        ∀ u, bitSet (dpFold l' b) u = true →
          ∃ s, bitSet b s = true ∧ ∃ T ⊆ l'.toFinset, s + ∑ x ∈ T, x = u := by
      intro l'
      induction l' with
      | nil =>
        intro b _ u hu
        exact ⟨u, hu, ∅, Finset.empty_subset _, by simp⟩
      | cons a as iha =>
        intro b hnda u hu
        simp only [List.nodup_cons] at hnda
        obtain ⟨s, hs, T, hTsub, hsum⟩ := iha (dpStep a b) hnda.2 u hu
        rcases bitSet_dpStep hs with h0 | ⟨hle, h1⟩
        · refine ⟨s, h0, T, Finset.Subset.trans hTsub ?_, hsum⟩
          intro x hx; simp [Finset.mem_insert, List.mem_toFinset.mp hx]
        · have ha_not : a ∉ T := fun haT => hnda.1 (List.mem_toFinset.mp (hTsub haT))
          refine ⟨s - a, h1, insert a T, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hxT
            · simp
            · simp [List.mem_toFinset.mp (hTsub hxT)]
          · rw [Finset.sum_insert ha_not]; omega
    obtain ⟨s, hs, T, hTsub, hsum⟩ := hstep ds (dpStep d bs) hnd_ds t ht
    rcases bitSet_dpStep hs with h0 | ⟨hle, h1⟩
    · have hs0 := hbs s h0
      refine ⟨T, Finset.Subset.trans hTsub ?_, by omega⟩
      intro x hx; simp [List.mem_toFinset.mp hx]
    · have hs0 := hbs (s - d) h1
      have hd_not : d ∉ T := fun hdT => hmem (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp
        · simp [List.mem_toFinset.mp (hTsub hxT)]
      · rw [Finset.sum_insert hd_not]; omega

private def checkRange (bs : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, lo => bitSet bs lo && checkRange bs len (lo + 1)

private lemma checkRange_sound :
    ∀ len lo bs, checkRange bs len lo = true →
      ∀ t, lo ≤ t → t < lo + len → bitSet bs t = true := by
  intro len
  induction len with
  | zero => intro lo bs _ t h1 h2; omega
  | succ len ih =>
    intro lo bs hck t h1 h2
    unfold checkRange at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : t = lo
    · subst heq; exact hck.1
    · exact ih (lo + 1) bs hck.2 t (by omega) (by omega)

private def list2025 : List ℕ :=
  [1, 3, 5, 9, 15, 25, 27, 45, 75, 81, 135, 225, 405, 675]

private def properDivs2025 : Finset ℕ := list2025.toFinset

private lemma seed2025_dp_ok :
    checkRange (dpFold list2025 1) 1681 23 = true := by decide +kernel

private lemma bitSet_one_eq_zero (t : ℕ) (h : bitSet 1 t = true) : t = 0 := by
  unfold bitSet at h
  simp only [beq_iff_eq] at h
  cases t with
  | zero => rfl
  | succ k =>
    have hsr : (1 : ℕ) >>> (k + 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [hsr] at h; simp at h

private lemma seed2025_props :
    (∀ d ∈ properDivs2025, d ∣ 2025 ∧ d < 2025) ∧
    ∑ d ∈ properDivs2025, d = 1726 ∧
    (∀ t, 23 ≤ t → t ≤ 1703 → ∃ T ⊆ properDivs2025, ∑ d ∈ T, d = t) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht1 ht2
    have hbit := checkRange_sound 1681 23 (dpFold list2025 1) seed2025_dp_ok t ht1 (by omega)
    exact dpFold_sound list2025 1 (by decide) bitSet_one_eq_zero t hbit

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

/-- Iterated symbolic self-lifting across `q ^ r`, preserving `4 * m ≤ 5 * S` (`L = 23`). -/
private lemma cover_pow_self {D : Finset ℕ} {m q : ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 2025 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 23 + q * 23 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : 4 * m ≤ 5 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ D, d) - 23 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      4 * (m * q ^ r) ≤ 5 * ∑ d ∈ D', d ∧
      (∀ t, 23 ≤ t → t ≤ (∑ d ∈ D', d) - 23 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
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
    have hDr_2L : 2 * 23 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 23) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : 4 * (m * q ^ r * q) = q * (4 * (m * q ^ r)) := by ring
      have h2 : q * (5 * ∑ d ∈ Dr, d) ≤ 5 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · rw [hD'_sum]; exact hD'_cov

private lemma lift_all_symbolic {e131 p1 a1 p2 a2 p3 a3 p4 a4 n Delta : ℕ}
    (he131 : 1 ≤ e131) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (_ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 137 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_def : n = 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hp1_small : 30 * p1 < 585225 * 131 ^ e131)
    (hp2_small : 30 * p2 < 585225 * 131 ^ e131 * p1 ^ a1)
    (hp3_small : 30 * p3 < 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2)
    (hp4_small : 30 * p4 < 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hDelta_ge : 23 ≤ Delta) (hDelta_ratio : 10 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  obtain ⟨h0_sub, h0_sum, h0_cov⟩ := seed2025_props
  have h0_rat : 4 * 2025 ≤ 5 * ∑ d ∈ properDivs2025, d := by rw [h0_sum]; decide
  have h0_step : 2 * 23 + 17 * 23 ≤ (∑ d ∈ properDivs2025, d) + 1 := by rw [h0_sum]; decide
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self 2 (by decide) (le_refl 2025) (by decide : Nat.Coprime 17 2025)
      h0_step h0_sub h0_rat (by rw [h0_sum]; exact h0_cov)
  have hm1_eq : 2025 * 17 ^ 2 = 585225 := by decide
  rw [hm1_eq] at hD1_sub hD1_rat
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self e131 (by decide) (by decide : 2025 ≤ 585225) (by decide : Nat.Coprime 131 585225)
      (by clear * - hD1_rat; omega) hD1_sub hD1_rat hD1_cov
  have hm2_ge : 76664475 ≤ 585225 * 131 ^ e131 := by
    calc 76664475 = 585225 * 131 := by decide
      _ ≤ 585225 * 131 ^ e131 := Nat.mul_le_mul_left 585225 (le_pow_of_pos (by decide) he131)
  have hcop_B : ∀ {q : ℕ}, q.Prime → 131 < q → q.Coprime (585225 * 131 ^ e131) :=
    fun {q} hqp hq131 => by
      have hc3 : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq131; omega)).symm
      have hc5 : q.Coprime 5 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq131; omega)).symm
      have hc17 : q.Coprime 17 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq131; omega)).symm
      have hc585225 : q.Coprime 585225 := by
        have h := ((hc3.pow_right 4).mul_right (hc5.pow_right 2)).mul_right (hc17.pow_right 2)
        simpa using h
      have hc131 : q.Coprime (131 ^ e131) := (prime_coprime_of_lt (by decide) hqp hq131).symm.pow_right e131
      exact hc585225.mul_right hc131
  have hcop_p1 : p1.Coprime (585225 * 131 ^ e131) := hcop_B hp1_p (by clear * - hp1_lo; omega)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hm2_ge; omega) hcop_p1
      (by clear * - hm2_ge hD2_rat hp1_small; omega) hD2_sub hD2_rat hD2_cov
  have hm3_ge : 10503033075 ≤ 585225 * 131 ^ e131 * p1 ^ a1 := by
    calc 10503033075 = 76664475 * 137 := by decide
      _ ≤ (585225 * 131 ^ e131) * p1 ^ a1 :=
          Nat.mul_le_mul hm2_ge (le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1))
  have hcop_p2 : p2.Coprime (585225 * 131 ^ e131 * p1 ^ a1) :=
    (hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).symm.pow_right a1)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hm3_ge; omega) hcop_p2
      (by clear * - hm3_ge hD3_rat hp2_small; omega) hD3_sub hD3_rat hD3_cov
  have hm4_ge : 1459921597425 ≤ 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 := by
    calc 1459921597425 = 10503033075 * 139 := by decide
      _ ≤ (585225 * 131 ^ e131 * p1 ^ a1) * p2 ^ a2 :=
          Nat.mul_le_mul hm3_ge (le_trans (by clear * - hp1_lo hp12; omega)
            (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2))
  have hcop_p3 : p3.Coprime (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2) :=
    ((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).symm.pow_right a2)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hm4_ge; omega) hcop_p3
      (by clear * - hm4_ge hD4_rat hp3_small; omega) hD4_sub hD4_rat hD4_cov
  have hm5_ge : 205848945236925 ≤ 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 205848945236925 = 1459921597425 * 141 := by decide
      _ ≤ (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
          Nat.mul_le_mul hm4_ge (le_trans (by clear * - hp1_lo hp12 hp23; omega)
            (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3))
  have hcop_p4 : p4.Coprime (585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    (((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).symm.pow_right a2)).mul_right
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).symm.pow_right a3)
  obtain ⟨D6, hD6_sub, hD6_rat, hD6_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hm5_ge; omega) hcop_p4
      (by clear * - hm5_ge hD5_rat hp4_small; omega) hD5_sub hD5_rat hD5_cov
  rw [← hn_def] at hD6_sub hD6_rat
  have hn_ge : 205848945236925 ≤ n := by
    rw [hn_def]
    exact le_trans hm5_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))))
  have hDelta_hi : Delta ≤ (∑ d ∈ D6, d) - 23 := by clear * - hDelta_ratio hD6_rat hn_ge; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD6_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD6_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Algebraic Case B elimination (proper divisor `B · q² · r₁ · r₂` is abundant) -/

private lemma mod30_of_prime_ndvd3_ndvd5 {r : ℕ} (hr_p : r.Prime) (hr_odd : Odd r) (hr_ge : 137 ≤ r)
    (hnd3 : ¬ (3 ∣ r + 1)) (hnd5 : ¬ (5 ∣ r + 1)) :
    r % 30 = 1 ∨ r % 30 = 7 ∨ r % 30 = 13 := by
  have hr_ne3 : ¬ (3 ∣ r) := fun hd => by
    rcases (Nat.dvd_prime hr_p).mp hd with h1 | heq
    · omega
    · omega
  have hr_ne5 : ¬ (5 ∣ r) := fun hd => by
    rcases (Nat.dvd_prime hr_p).mp hd with h1 | heq
    · omega
    · omega
  rcases hr_odd with ⟨k, hk⟩
  have h3_1 : r % 3 ≠ 0 := fun h => hr_ne3 (Nat.dvd_of_mod_eq_zero h)
  have h3_2 : r % 3 ≠ 2 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero (by clear * - h; omega))
  have h5_0 : r % 5 ≠ 0 := fun h => hr_ne5 (Nat.dvd_of_mod_eq_zero h)
  have h5_4 : r % 5 ≠ 4 := fun h => hnd5 (Nat.dvd_of_mod_eq_zero (by clear * - h; omega))
  have h2 : r % 2 = 1 := by clear * - hk; omega
  have h3 : r % 3 = 1 := by clear * - h3_1 h3_2; omega
  have h5 : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 := by clear * - h5_0 h5_4; omega
  clear * - h2 h3 h5
  omega

private lemma ge151_of_ge137_mod30 {r : ℕ} (hr_ge : 137 ≤ r)
    (hmod : r % 30 = 1 ∨ r % 30 = 7 ∨ r % 30 = 13) : 151 ≤ r := by omega

private lemma gap6_of_lt_mod30 {a b : ℕ} (hlt : a < b)
    (ha : a % 30 = 1 ∨ a % 30 = 7 ∨ a % 30 = 13)
    (hb : b % 30 = 1 ∨ b % 30 = 7 ∨ b % 30 = 13) : a + 6 ≤ b := by omega

private lemma caseB_false {q r1 r2 r3 n : ℕ}
    (hq_p : q.Prime) (hq_ge : 137 ≤ q)
    (hr1_p : r1.Prime) (hr1_odd : Odd r1) (hr1_ge : 137 ≤ r1)
    (hr2_p : r2.Prime) (hr2_odd : Odd r2) (hr12 : r1 < r2)
    (hr3_p : r3.Prime) (hr3_odd : Odd r3) (hr23 : r2 < r3)
    (hne_qr1 : q ≠ r1) (hne_qr2 : q ≠ r2)
    (hn_eq : n = 10043046225 * q ^ 2 * r1 * r2 * r3)
    (hn_lt : n < LIMIT)
    (hnd3_r1 : ¬ (3 ∣ r1 + 1)) (hnd5_r1 : ¬ (5 ∣ r1 + 1))
    (hnd3_r2 : ¬ (3 ∣ r2 + 1)) (hnd5_r2 : ¬ (5 ∣ r2 + 1))
    (hnd3_r3 : ¬ (3 ∣ r3 + 1)) (hnd5_r3 : ¬ (5 ∣ r3 + 1))
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hm1 := mod30_of_prime_ndvd3_ndvd5 hr1_p hr1_odd hr1_ge hnd3_r1 hnd5_r1
  have hm2 := mod30_of_prime_ndvd3_ndvd5 hr2_p hr2_odd (by omega) hnd3_r2 hnd5_r2
  have hm3 := mod30_of_prime_ndvd3_ndvd5 hr3_p hr3_odd (by omega) hnd3_r3 hnd5_r3
  have hr1_151 : 151 ≤ r1 := ge151_of_ge137_mod30 hr1_ge hm1
  have hr2_157 : 157 ≤ r2 := by have := gap6_of_lt_mod30 hr12 hm1 hm2; omega
  have hr3_gap : r2 + 6 ≤ r3 := gap6_of_lt_mod30 hr23 hm2 hm3
  have hr3_163 : 163 ≤ r3 := by omega
  have hq_le : q ≤ 160 := by
    by_contra h
    have hbig : LIMIT ≤ n := by
      rw [hn_eq]
      calc LIMIT ≤ 10043046225 * 161 ^ 2 * 151 * 157 * 163 := by norm_num [LIMIT]
        _ ≤ 10043046225 * q ^ 2 * r1 * r2 * r3 := by
            have hq1 : 161 ≤ q := by omega
            have hq2 : 161 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq1 2
            gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  have hr2_le : r2 ≤ 211 := by
    by_contra h
    have hbig : LIMIT ≤ n := by
      rw [hn_eq]
      calc LIMIT ≤ 10043046225 * 137 ^ 2 * 151 * 212 * 218 := by norm_num [LIMIT]
        _ ≤ 10043046225 * q ^ 2 * r1 * r2 * r3 := by
            have hr2g : 212 ≤ r2 := by omega
            have hr3g : 218 ≤ r3 := by omega
            have hq2 : 137 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
            gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  have hr1_le : r1 ≤ 211 := by omega
  -- Consider proper divisor d = 10043046225 * q ^ 2 * r1 * r2 of n
  set d := 10043046225 * q ^ 2 * r1 * r2
  have hd_pos : 0 < d := by
    dsimp only [d]
    positivity
  have hd_dvd : d ∣ n := ⟨r3, by rw [hn_eq]⟩
  have hd_lt : d < n := by
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hd_pos (by omega : 1 < r3)
  have hd_def : ∑ x ∈ d.divisors, x < 2 * d :=
    sum_divisors_lt_of_deficient (hDef d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
  -- Compute ∑ x ∈ d.divisors, x via coprimality
  have hcop_B2 : ∀ {p : ℕ}, p.Prime → 131 < p → (10043046225 : ℕ).Coprime p := fun {p} hp hp131 => by
    have hc3 : (3 : ℕ).Coprime p := prime_coprime_of_lt (by decide) hp (by omega)
    have hc5 : (5 : ℕ).Coprime p := prime_coprime_of_lt (by decide) hp (by omega)
    have hc17 : (17 : ℕ).Coprime p := prime_coprime_of_lt (by decide) hp (by omega)
    have hc131 : (131 : ℕ).Coprime p := prime_coprime_of_lt (by decide) hp hp131
    have h := (((hc3.pow_left 4).mul_left (hc5.pow_left 2)).mul_left (hc17.pow_left 2)).mul_left (hc131.pow_left 2)
    simpa using h
  have hcop_B2_q2 : (10043046225 : ℕ).Coprime (q ^ 2) := (hcop_B2 hq_p (by omega)).pow_right 2
  have hcop_q_r1 : q.Coprime r1 := (hq_p.coprime_iff_not_dvd).mpr (fun hd => by
    rcases (Nat.dvd_prime hr1_p).mp hd with h1 | heq
    · exact hq_p.ne_one h1
    · exact hne_qr1 heq)
  have hcop_q_r2 : q.Coprime r2 := (hq_p.coprime_iff_not_dvd).mpr (fun hd => by
    rcases (Nat.dvd_prime hr2_p).mp hd with h1 | heq
    · exact hq_p.ne_one h1
    · exact hne_qr2 heq)
  have hcop_r1_r2 : r1.Coprime r2 := prime_coprime_of_lt hr1_p hr2_p hr12
  have hcop_Bq2_r1 : (10043046225 * q ^ 2).Coprime r1 :=
    (hcop_B2 hr1_p (by omega)).mul_left (hcop_q_r1.pow_left 2)
  have hcop_Bq2r1_r2 : (10043046225 * q ^ 2 * r1).Coprime r2 :=
    ((hcop_B2 hr2_p (by omega)).mul_left (hcop_q_r2.pow_left 2)).mul_left hcop_r1_r2
  have hsig_B2 : ∑ x ∈ (10043046225 : ℕ).divisors, x = 19913875201 := by
    have hfac : (10043046225 : ℕ) = 3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 131 ^ 2 := by decide
    rw [hfac,
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2 * 17 ^ 2) (131 ^ 2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (17 ^ 2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)),
      sum_divisors_prime_pow (by decide : Nat.Prime 3) 4,
      sum_divisors_prime_pow (by decide : Nat.Prime 5) 2,
      sum_divisors_prime_pow (by decide : Nat.Prime 17) 2,
      sum_divisors_prime_pow (by decide : Nat.Prime 131) 2]
    decide
  have hsig_q2 : ∑ x ∈ (q ^ 2).divisors, x = q ^ 2 + q + 1 := by
    rw [sum_divisors_prime_pow hq_p 2]; simp only [sigmaPE]; ring
  have hsig_r1 : ∑ x ∈ r1.divisors, x = r1 + 1 := by
    have := sum_divisors_prime_pow hr1_p 1; simpa [sigmaPE, add_comm] using this
  have hsig_r2 : ∑ x ∈ r2.divisors, x = r2 + 1 := by
    have := sum_divisors_prime_pow hr2_p 1; simpa [sigmaPE, add_comm] using this
  have hsig_d : ∑ x ∈ d.divisors, x = 19913875201 * (q ^ 2 + q + 1) * (r1 + 1) * (r2 + 1) := by
    dsimp only [d]
    rw [sum_divisors_mul_coprime hcop_Bq2r1_r2,
      sum_divisors_mul_coprime hcop_Bq2_r1,
      sum_divisors_mul_coprime hcop_B2_q2,
      hsig_B2, hsig_q2, hsig_r1, hsig_r2]
  -- Algebraic abundance of d: sB * 161 * 212 * 212 > 2 * B * 160 * 211 * 211
  have hq_rat : 161 * q ^ 2 ≤ 160 * (q ^ 2 + q + 1) := by nlinarith
  have hr1_rat : 212 * r1 ≤ 211 * (r1 + 1) := by omega
  have hr2_rat : 212 * r2 ≤ 211 * (r2 + 1) := by omega
  have hconst : 2 * 10043046225 * 160 * 211 * 211 < 19913875201 * 161 * 212 * 212 := by decide
  have hmul : (160 * 211 * 211) * (2 * d) < (160 * 211 * 211) * (∑ x ∈ d.divisors, x) := by
    rw [hsig_d]
    have hL : (160 * 211 * 211) * (2 * d) =
        (2 * 10043046225 * 160 * 211 * 211) * (q ^ 2 * r1 * r2) := by dsimp only [d]; ring
    have hR : (160 * 211 * 211) * (19913875201 * (q ^ 2 + q + 1) * (r1 + 1) * (r2 + 1)) =
        19913875201 * ((160 * (q ^ 2 + q + 1)) * (211 * (r1 + 1)) * (211 * (r2 + 1))) := by ring
    have hM : (19913875201 * 161 * 212 * 212) * (q ^ 2 * r1 * r2) =
        19913875201 * ((161 * q ^ 2) * (212 * r1) * (212 * r2)) := by ring
    have hprod_pos : 0 < q ^ 2 * r1 * r2 := by positivity
    calc (160 * 211 * 211) * (2 * d)
        = (2 * 10043046225 * 160 * 211 * 211) * (q ^ 2 * r1 * r2) := hL
      _ < (19913875201 * 161 * 212 * 212) * (q ^ 2 * r1 * r2) :=
          Nat.mul_lt_mul_of_pos_right hconst hprod_pos
      _ = 19913875201 * ((161 * q ^ 2) * (212 * r1) * (212 * r2)) := hM
      _ ≤ 19913875201 * ((160 * (q ^ 2 + q + 1)) * (211 * (r1 + 1)) * (211 * (r2 + 1))) := by
          gcongr
      _ = (160 * 211 * 211) * (19913875201 * (q ^ 2 + q + 1) * (r1 + 1) * (r2 + 1)) := hR.symm
  have hgt : 2 * d < ∑ x ∈ d.divisors, x := Nat.lt_of_mul_lt_mul_left hmul
  omega

/- ### Part 5: Master box closure -/

private lemma box_false {e131 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (he131 : 1 ≤ e131)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_133 : 133 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_p : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt_raw : n < 10 ^ 21) (hWeird : n.Weird)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hn_lt : n < LIMIT := by rw [← ten_pow_21_eq_LIMIT]; exact hn_lt_raw
  have hp1_lo : 137 ≤ p1 := by
    by_contra h
    have hlt : p1 ≤ 136 := by omega
    rcases hp1_odd with ⟨k, hk⟩
    have : p1 = 133 ∨ p1 = 135 := by omega
    rcases this with rfl | rfl
    · exact absurd hp1_p (by decide)
    · exact absurd hp1_p (by decide)
  have hp2_lo : 139 ≤ p2 := by omega
  have hp3_lo : 141 ≤ p3 := by omega
  have hp4_lo : 143 ≤ p4 := by omega
  have hp2_137 : 137 ≤ p2 := by omega
  have hp3_137 : 137 ≤ p3 := by omega
  have hp4_137 : 137 ≤ p4 := by omega
  set B := 585225 * 131 ^ e131
  set A1 := B * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  set A3 := A2 * p3 ^ a3
  have hB_ge : 76664475 ≤ B := by
    dsimp only [B]
    calc 76664475 = 585225 * 131 := by decide
      _ ≤ 585225 * 131 ^ e131 := Nat.mul_le_mul_left 585225 (le_pow_of_pos (by decide) he131)
  have hA1_ge : 10503033075 ≤ A1 := by
    dsimp only [A1]
    calc 10503033075 = 76664475 * 137 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge (le_trans hp1_lo (le_pow_of_pos (by omega) ha1))
  have hA2_ge : 1459921597425 ≤ A2 := by
    dsimp only [A2]
    calc 1459921597425 = 10503033075 * 139 := by decide
      _ ≤ A1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge (le_trans hp2_lo (le_pow_of_pos (by omega) ha2))
  have hA3_ge : 205848945236925 ≤ A3 := by
    dsimp only [A3]
    calc 205848945236925 = 1459921597425 * 141 := by decide
      _ ≤ A2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge (le_trans hp3_lo (le_pow_of_pos (by omega) ha3))
  have hn_pos : 0 < n := by
    rw [hn_def]
    have h4 : 0 < p4 ^ a4 := Nat.pos_of_ne_zero (pow_ne_zero a4 (by omega))
    exact Nat.mul_pos (by clear * - hA3_ge; omega) h4
  -- Divisor sum factorization
  have hcop_585225 : ∀ {q : ℕ}, q.Prime → 17 < q → (585225 : ℕ).Coprime q := fun {q} hqp hq17 => by
    have hc3 : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by omega)
    have hc5 : (5 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by omega)
    have hc17 : (17 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp hq17
    have h := ((hc3.pow_left 4).mul_left (hc5.pow_left 2)).mul_left (hc17.pow_left 2)
    simpa using h
  have hcop_B_q : ∀ {q : ℕ}, q.Prime → 131 < q → B.Coprime q := fun {q} hqp hq131 =>
    (hcop_585225 hqp (by omega)).mul_left ((prime_coprime_of_lt (by decide) hqp hq131).pow_left e131)
  have hsig_585225 : ∑ d ∈ (585225 : ℕ).divisors, d = 1151557 := by
    have hfac : (585225 : ℕ) = 3 ^ 4 * 5 ^ 2 * 17 ^ 2 := by decide
    rw [hfac,
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (17 ^ 2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)),
      sum_divisors_prime_pow (by decide : Nat.Prime 3) 4,
      sum_divisors_prime_pow (by decide : Nat.Prime 5) 2,
      sum_divisors_prime_pow (by decide : Nat.Prime 17) 2]
    decide
  have hsigB : ∑ d ∈ B.divisors, d = 1151557 * sigmaPE 131 e131 := by
    dsimp only [B]
    rw [sum_divisors_mul_coprime ((hcop_585225 (by decide) (by decide)).pow_right e131),
      hsig_585225, sum_divisors_prime_pow (by decide : Nat.Prime 131) e131]
  have hcop_B_p1 : B.Coprime (p1 ^ a1) := (hcop_B_q hp1_p (by omega)).pow_right a1
  have hcop_A1_p2 : A1.Coprime (p2 ^ a2) :=
    ((hcop_B_q hp2_p (by omega)).mul_left ((prime_coprime_of_lt hp1_p hp2_p (by omega)).pow_left a1)).pow_right a2
  have hcop_A2_p3 : A2.Coprime (p3 ^ a3) :=
    (((hcop_B_q hp3_p (by omega)).mul_left ((prime_coprime_of_lt hp1_p hp3_p (by omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp3_p (by omega)).pow_left a2)).pow_right a3
  have hcop_A3_p4 : A3.Coprime (p4 ^ a4) :=
    ((((hcop_B_q hp4_p (by omega)).mul_left ((prime_coprime_of_lt hp1_p hp4_p (by omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp4_p (by omega)).pow_left a2)).mul_left
      ((prime_coprime_of_lt hp3_p hp4_p (by omega)).pow_left a3)).pow_right a4
  have hsign : ∑ d ∈ n.divisors, d =
      1151557 * sigmaPE 131 e131 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_def, sum_divisors_mul_coprime hcop_A3_p4, sum_divisors_mul_coprime hcop_A2_p3,
      sum_divisors_mul_coprime hcop_A1_p2, sum_divisors_mul_coprime hcop_B_p1,
      hsigB, sum_divisors_prime_pow hp1_p a1, sum_divisors_prime_pow hp2_p a2,
      sum_divisors_prime_pow hp3_p a3, sum_divisors_prime_pow hp4_p a4]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hratio : 10 * ∑ d ∈ n.divisors, d < 21 * n := by
    rw [hsign, hn_def]; exact bound_delta_ratio hp1_lo hp2_lo hp3_lo hp4_lo
  have hDelta_ratio : 10 * Delta < n := by clear * - hab_n hratio; omega
  -- Close all Delta ≥ 23 symbolically via properDivs2025 + cover_pow_self
  by_cases hDelta_ge : 23 ≤ Delta
  · have hp1_sm := bound_p1_small hB_ge (by omega) ha1 (by omega) ha2 (by omega) ha3 (by omega) ha4 hn_def hn_lt
    have hp2_sm := bound_p2_small hA1_ge (by omega) ha2 (by omega) ha3 (by omega) ha4 hn_def hn_lt
    have hp3_sm := bound_p3_small hA2_ge (by omega) ha3 (by omega) ha4 hn_def hn_lt
    have hp4_sm := bound_p4_small hA3_ge (by omega) ha4 hn_def hn_lt
    obtain ⟨T, hT_sub, hT_sum⟩ := lift_all_symbolic he131 ha1 ha2 ha3 ha4 hp1_p hp2_p hp3_p hp4_p
      hp1_lo hp12 hp23 hp34 hn_def hp1_sm hp2_sm hp3_sm hp4_sm hDelta_ge hDelta_ratio
    exact not_weird_of_excess_subset hn_pos hWeird T hT_sub hT_sum
  -- Remaining case: Delta < 23
  have hDelta_lt23 : Delta < 23 := by omega
  have h585225_dvd : 585225 ∣ n := by
    rw [hn_def]
    exact ⟨131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_gt20 : 20 < n := by
    have hge : 205848945236925 ≤ n := by
      rw [hn_def]
      exact le_trans hA3_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by omega))))
    omega
  -- Size forces a1 + a2 + a3 + a4 ≤ 6
  have ha_sum_le6 : a1 + a2 + a3 + a4 ≤ 6 := by
    by_contra hgt
    have hbig : LIMIT ≤ n := by
      rw [hn_def]
      have hge7 : 7 ≤ a1 + a2 + a3 + a4 := by omega
      calc LIMIT ≤ 76664475 * 137 ^ 7 := by norm_num [LIMIT]
        _ ≤ 76664475 * 137 ^ (a1 + a2 + a3 + a4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge7)
        _ = 76664475 * 137 ^ a1 * 137 ^ a2 * 137 ^ a3 * 137 ^ a4 := by simp only [pow_add]; ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            have h1 := Nat.pow_le_pow_left hp1_lo a1
            have h2 := Nat.pow_le_pow_left hp2_137 a2
            have h3 := Nat.pow_le_pow_left hp3_137 a3
            have h4 := Nat.pow_le_pow_left hp4_137 a4
            gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  -- At least two tail exponents equal 1 ⇒ 4 ∣ σ(n)
  have h2_of_a1 : ∀ {p : ℕ}, Odd p → 2 ∣ sigmaPE p 1 := fun {p} hp => by
    rcases hp with ⟨k, rfl⟩
    exact ⟨k + 1, by simp only [sigmaPE]; ring⟩
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    have htwo : (a1 = 1 ∧ a2 = 1) ∨ (a1 = 1 ∧ a3 = 1) ∨ (a1 = 1 ∧ a4 = 1) ∨
        (a2 = 1 ∧ a3 = 1) ∨ (a2 = 1 ∧ a4 = 1) ∨ (a3 = 1 ∧ a4 = 1) := by
      clear * - ha1 ha2 ha3 ha4 ha_sum_le6; omega
    rcases htwo with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h2]
      obtain ⟨c1, hc1⟩ := h2_of_a1 hp1_odd; obtain ⟨c2, hc2⟩ := h2_of_a1 hp2_odd
      rw [hc1, hc2]; exact ⟨1151557 * sigmaPE 131 e131 * c1 * c2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
    · rw [h1, h3]
      obtain ⟨c1, hc1⟩ := h2_of_a1 hp1_odd; obtain ⟨c3, hc3⟩ := h2_of_a1 hp3_odd
      rw [hc1, hc3]; exact ⟨1151557 * sigmaPE 131 e131 * c1 * sigmaPE p2 a2 * c3 * sigmaPE p4 a4, by ring⟩
    · rw [h1, h4]
      obtain ⟨c1, hc1⟩ := h2_of_a1 hp1_odd; obtain ⟨c4, hc4⟩ := h2_of_a1 hp4_odd
      rw [hc1, hc4]; exact ⟨1151557 * sigmaPE 131 e131 * c1 * sigmaPE p2 a2 * sigmaPE p3 a3 * c4, by ring⟩
    · rw [h2, h3]
      obtain ⟨c2, hc2⟩ := h2_of_a1 hp2_odd; obtain ⟨c3, hc3⟩ := h2_of_a1 hp3_odd
      rw [hc2, hc3]; exact ⟨1151557 * sigmaPE 131 e131 * sigmaPE p1 a1 * c2 * c3 * sigmaPE p4 a4, by ring⟩
    · rw [h2, h4]
      obtain ⟨c2, hc2⟩ := h2_of_a1 hp2_odd; obtain ⟨c4, hc4⟩ := h2_of_a1 hp4_odd
      rw [hc2, hc4]; exact ⟨1151557 * sigmaPE 131 e131 * sigmaPE p1 a1 * c2 * sigmaPE p3 a3 * c4, by ring⟩
    · rw [h3, h4]
      obtain ⟨c3, hc3⟩ := h2_of_a1 hp3_odd; obtain ⟨c4, hc4⟩ := h2_of_a1 hp4_odd
      rw [hc3, hc4]; exact ⟨1151557 * sigmaPE 131 e131 * sigmaPE p1 a1 * sigmaPE p2 a2 * c3 * c4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_def]
    exact (((((by decide : Odd 585225).mul ((by decide : Odd 131).pow)).mul
      hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
  have hDelta_mod4 : Delta % 4 = 2 := by
    obtain ⟨m, hm⟩ := h4_sig
    obtain ⟨k, hk⟩ := hn_odd
    have hD : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
    clear * - hab_n hm hk hD; omega
  -- Five explicit two-divisor witnesses from 585225 ∣ n close {6, 10, 14, 18, 22}, leaving ONLY Delta = 2!
  have hDelta_eq2 : Delta = 2 := by
    have hcases : Delta = 2 ∨ Delta = 6 ∨ Delta = 10 ∨ Delta = 14 ∨ Delta = 18 ∨ Delta = 22 := by
      clear * - hDelta_lt23 hDelta_mod4; omega
    rcases hcases with h2 | h6 | h10 | h14 | h18 | h22
    · exact h2
    · exact False.elim (not_weird_of_two_divs hn_pos hWeird (by decide : 1 < 5)
        (dvd_trans (by decide : 1 ∣ 585225) h585225_dvd)
        (dvd_trans (by decide : 5 ∣ 585225) h585225_dvd)
        (by clear * - hn_gt20; omega) (by clear * - hn_gt20; omega) (by exact h6.symm))
    · exact False.elim (not_weird_of_two_divs hn_pos hWeird (by decide : 1 < 9)
        (dvd_trans (by decide : 1 ∣ 585225) h585225_dvd)
        (dvd_trans (by decide : 9 ∣ 585225) h585225_dvd)
        (by clear * - hn_gt20; omega) (by clear * - hn_gt20; omega) (by exact h10.symm))
    · exact False.elim (not_weird_of_two_divs hn_pos hWeird (by decide : 5 < 9)
        (dvd_trans (by decide : 5 ∣ 585225) h585225_dvd)
        (dvd_trans (by decide : 9 ∣ 585225) h585225_dvd)
        (by clear * - hn_gt20; omega) (by clear * - hn_gt20; omega) (by exact h14.symm))
    · exact False.elim (not_weird_of_two_divs hn_pos hWeird (by decide : 3 < 15)
        (dvd_trans (by decide : 3 ∣ 585225) h585225_dvd)
        (dvd_trans (by decide : 15 ∣ 585225) h585225_dvd)
        (by clear * - hn_gt20; omega) (by clear * - hn_gt20; omega) (by exact h18.symm))
    · exact False.elim (not_weird_of_two_divs hn_pos hWeird (by decide : 5 < 17)
        (dvd_trans (by decide : 5 ∣ 585225) h585225_dvd)
        (dvd_trans (by decide : 17 ∣ 585225) h585225_dvd)
        (by clear * - hn_gt20; omega) (by clear * - hn_gt20; omega) (by exact h22.symm))
  -- From Delta = 2: σ(n) = 2 * n + 2
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + 2 := by
    have hD : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
    clear * - hab_n hDelta_eq2 hD; omega
  have h3_dvd_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 585225) h585225_dvd
  have h5_dvd_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 585225) h585225_dvd
  have hsig_mod3 : (∑ d ∈ n.divisors, d) % 3 = 2 := by
    obtain ⟨k, hk⟩ := h3_dvd_n
    rw [hsig_eq, hk]
    clear * -; omega
  have hnd3 : ¬ (3 ∣ ∑ d ∈ n.divisors, d) := fun hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd
    clear * - hsig_mod3 h0; omega
  have hnd5 : ¬ (5 ∣ ∑ d ∈ n.divisors, d) := fun hd => by
    obtain ⟨k, hk⟩ := h5_dvd_n
    rw [hsig_eq, hk] at hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    clear * - h0; omega
  -- Size forces e131 ≤ 3
  have he131_le3 : e131 ≤ 3 := by
    by_contra hgt
    have hbig : LIMIT ≤ n := by
      rw [hn_def]
      calc LIMIT ≤ 585225 * 131 ^ 4 * 137 * 139 * 141 * 143 := by norm_num [LIMIT]
        _ ≤ 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            have h0 := Nat.pow_le_pow_right (by decide : 1 ≤ 131) (by clear * - hgt; omega : 4 ≤ e131)
            have h1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
            have h2 := le_trans hp2_lo (le_pow_of_pos (by clear * - hp2_lo; omega) ha2)
            have h3 := le_trans hp3_lo (le_pow_of_pos (by clear * - hp3_lo; omega) ha3)
            have h4 := le_trans hp4_lo (le_pow_of_pos (by clear * - hp4_lo; omega) ha4)
            gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  -- 3 ∤ σ(n) kills e131 = 1 and e131 = 3, forcing e131 = 2!
  have he131_eq2 : e131 = 2 := by
    have hcases : e131 = 1 ∨ e131 = 2 ∨ e131 = 3 := by clear * - he131 he131_le3; omega
    rcases hcases with h1 | h2 | h3
    · exfalso; apply hnd3; rw [hsign, h1]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (⟨44, by norm_num [sigmaPE]⟩ : 3 ∣ sigmaPE 131 1) _) _) _) _) _
    · exact h2
    · exfalso; apply hnd3; rw [hsign, h3]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (⟨755128, by norm_num [sigmaPE]⟩ : 3 ∣ sigmaPE 131 3) _) _) _) _) _
  -- Now e131 = 2: B = 10043046225, sB = 19913875201
  subst he131_eq2
  have hsB_val : 1151557 * sigmaPE 131 2 = 19913875201 := by norm_num [sigmaPE]
  -- Size forces a1 + a2 + a3 + a4 ≤ 5!
  have ha_sum_le5 : a1 + a2 + a3 + a4 ≤ 5 := by
    by_contra hgt
    have hbig : LIMIT ≤ n := by
      rw [hn_def]
      have hge6 : 6 ≤ a1 + a2 + a3 + a4 := by clear * - hgt; omega
      calc LIMIT ≤ 10043046225 * 137 ^ 6 := by norm_num [LIMIT]
        _ ≤ 10043046225 * 137 ^ (a1 + a2 + a3 + a4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge6)
        _ = 10043046225 * 137 ^ a1 * 137 ^ a2 * 137 ^ a3 * 137 ^ a4 := by simp only [pow_add]; ring
        _ = 585225 * 131 ^ 2 * 137 ^ a1 * 137 ^ a2 * 137 ^ a3 * 137 ^ a4 := by norm_num
        _ ≤ 585225 * 131 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            have h1 := Nat.pow_le_pow_left hp1_lo a1
            have h2 := Nat.pow_le_pow_left hp2_137 a2
            have h3 := Nat.pow_le_pow_left hp3_137 a3
            have h4 := Nat.pow_le_pow_left hp4_137 a4
            gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  -- Helper: for any tail prime with a_i = 1, 3 ∤ (p + 1) and 5 ∤ (p + 1)
  have hsig_pe1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp only [sigmaPE]; ring
  have hmod3_of_ndvd : ∀ {p : ℕ}, p.Prime → 137 ≤ p → ¬ (3 ∣ p + 1) → (p + 1) % 3 = 2 := fun {p} hp hge hnd => by
    have hne3 : ¬ (3 ∣ p) := fun hd => by
      rcases (Nat.dvd_prime hp).mp hd with h1 | heq
      · clear * - h1; omega
      · clear * - hge heq; omega
    have h0 : p % 3 ≠ 0 := fun h => hne3 (Nat.dvd_of_mod_eq_zero h)
    have h2 : p % 3 ≠ 2 := fun h => hnd (Nat.dvd_of_mod_eq_zero (by clear * - h; omega))
    clear * - h0 h2; omega
  -- Split: Case A (all a_i = 1) vs Case B (one a_i = 2, three a_j = 1)
  have hsplit : (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by
    clear * - ha1 ha2 ha3 ha4 ha_sum_le5; omega
  rcases hsplit with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- Case A: all a_i = 1 ⇒ σ(n) % 3 = (1 * 2 * 2 * 2 * 2) % 3 = 1 ≠ 2!
    rw [hsign, hsB_val, hsig_pe1, hsig_pe1, hsig_pe1, hsig_pe1] at hnd3 hsig_mod3
    have h1 : ¬ (3 ∣ p1 + 1) := fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
    have h2 : ¬ (3 ∣ p2 + 1) := fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
    have h3 : ¬ (3 ∣ p3 + 1) := fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have h4 : ¬ (3 ∣ p4 + 1) := fun h => hnd3 (dvd_mul_of_dvd_right h _)
    have hm1 := hmod3_of_ndvd hp1_p hp1_lo h1
    have hm2 := hmod3_of_ndvd hp2_p hp2_137 h2
    have hm3 := hmod3_of_ndvd hp3_p hp3_137 h3
    have hm4 := hmod3_of_ndvd hp4_p hp4_137 h4
    have hcalc : (19913875201 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod (19913875201 * (p1 + 1) * (p2 + 1)),
        Nat.mul_mod (19913875201 * (p1 + 1)), Nat.mul_mod 19913875201, hm1, hm2, hm3, hm4]
    clear * - hsig_mod3 hcalc; omega
  · -- Case B1: a1 = 2
    rw [hsign, hsB_val, hsig_pe1, hsig_pe1, hsig_pe1] at hnd3 hnd5
    exact caseB_false hp1_p hp1_lo hp2_p hp2_odd hp2_137 hp3_p hp3_odd (by clear * - hp23; omega) hp4_p hp4_odd (by clear * - hp34; omega)
      (by clear * - hp12; omega) (by clear * - hp12 hp23; omega)
      (by rw [hn_def]; dsimp only [A3, A2, A1, B]; rw [show (585225 : ℕ) * 131 ^ 2 = 10043046225 by decide]; ring) hn_lt
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_right h _))
      (fun h => hnd5 (dvd_mul_of_dvd_right h _))
      hDef
  · -- Case B2: a2 = 2
    rw [hsign, hsB_val, hsig_pe1, hsig_pe1, hsig_pe1] at hnd3 hnd5
    exact caseB_false hp2_p hp2_137 hp1_p hp1_odd hp1_lo hp3_p hp3_odd (by clear * - hp12 hp23; omega) hp4_p hp4_odd (by clear * - hp34; omega)
      (by clear * - hp12; omega) (by clear * - hp23; omega)
      (by rw [hn_def]; dsimp only [A3, A2, A1, B]; rw [show (585225 : ℕ) * 131 ^ 2 = 10043046225 by decide]; ring) hn_lt
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_right h _))
      (fun h => hnd5 (dvd_mul_of_dvd_right h _))
      hDef
  · -- Case B3: a3 = 2
    rw [hsign, hsB_val, hsig_pe1, hsig_pe1, hsig_pe1] at hnd3 hnd5
    exact caseB_false hp3_p hp3_137 hp1_p hp1_odd hp1_lo hp2_p hp2_odd (by clear * - hp12; omega) hp4_p hp4_odd (by clear * - hp23 hp34; omega)
      (by clear * - hp12 hp23; omega) (by clear * - hp23; omega)
      (by rw [hn_def]; dsimp only [A3, A2, A1, B]; rw [show (585225 : ℕ) * 131 ^ 2 = 10043046225 by decide]; ring) hn_lt
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_right h _))
      (fun h => hnd5 (dvd_mul_of_dvd_right h _))
      hDef
  · -- Case B4: a4 = 2
    rw [hsign, hsB_val, hsig_pe1, hsig_pe1, hsig_pe1] at hnd3 hnd5
    exact caseB_false hp4_p hp4_137 hp1_p hp1_odd hp1_lo hp2_p hp2_odd (by clear * - hp12; omega) hp3_p hp3_odd (by clear * - hp23; omega)
      (by clear * - hp12 hp23 hp34; omega) (by clear * - hp23 hp34; omega)
      (by rw [hn_def]; dsimp only [A3, A2, A1, B]; rw [show (585225 : ℕ) * 131 ^ 2 = 10043046225 by decide]; ring) hn_lt
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
      (fun h => hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      (fun h => hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      hDef

end Erdos470Cutoff133H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro xs ys hcond hpair n hn_lt hWeird hDef
  clear hpair
  rcases hcond with ⟨hxs, hys_fold, hys_len⟩
  cases hxs with | cons h3 hxs =>
  cases hxs with | cons h5 hxs =>
  cases hxs with | cons h17 hxs =>
  cases hxs with | cons h131 hxs =>
  cases hxs with | nil =>
  rename_i x3 x5 x17 x131
  rcases x3 with ⟨q3, e3⟩
  rcases x5 with ⟨q5, e5⟩
  rcases x17 with ⟨q17, e17⟩
  rcases x131 with ⟨q131, e131⟩
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only at h3 h5 h17 h131 hys_fold
    rcases h3 with ⟨_, hp3, _, he3⟩
    rcases h5 with ⟨_, hp5, _, he5⟩
    rcases h17 with ⟨_, hp17, _, he17⟩
    rcases h131 with ⟨_, hp131, he131, _⟩
    have he3_eq : 4 = e3 := he3 rfl
    have he5_eq : 2 = e5 := he5 rfl
    have he17_eq : 2 = e17 := he17 rfl
    rcases hp3 with rfl; rcases hp5 with rfl; rcases hp17 with rfl; rcases hp131 with rfl
    rcases he3_eq with rfl; rcases he5_eq with rfl; rcases he17_eq with rfl
    rcases hys_fold with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2,
      hp23, _, hp3_p, hp3_odd, ha3, hp34, _, hp4_p, hp4_odd, ha4, _⟩
    have hn_def :
        n = 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have h585225 : (3 : ℕ) ^ 4 * 5 ^ 2 * 17 ^ 2 = 585225 := by decide
      calc 3 ^ 4 * (5 ^ 2 * (17 ^ 2 * (131 ^ e131 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))))
          = (3 ^ 4 * 5 ^ 2 * 17 ^ 2) * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        _ = 585225 * 131 ^ e131 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [h585225]
    exact Erdos470Cutoff133H1.box_false he131
      hp1_p hp1_odd hp1_lo ha1 hp2_p hp2_odd hp12 ha2 hp3_p hp3_odd hp23 ha3 hp4_p hp4_odd hp34 ha4
      hn_def hn_lt hWeird hDef
  · simp at hys_len
