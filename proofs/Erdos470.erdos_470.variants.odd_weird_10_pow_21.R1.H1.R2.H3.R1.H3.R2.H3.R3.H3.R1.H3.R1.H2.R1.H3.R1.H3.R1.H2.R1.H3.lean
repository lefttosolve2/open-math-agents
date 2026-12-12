import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, Wenjie Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main 7d95bea88a2ca7bce8cbdd6aaf7b7d2344c999f0
-- (blob 08fd666507409593da627efae2a9a6687360981a);
-- adapts Math Neon 3's checked cutoff-183 and cutoff-225 certified interval-coverage,
-- symmetric prime-power lifting, and pure-ℕ low-excess exclusion framework.

/-!
# Box Closure for `[(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (157, 1, false)]` + 3 Primes ≥ 159 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3`:
`closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (157, 1, false)] 159 3 (10 ^ 21)`.

## Proof structure (zero DFS)
1. **Exact prime-tail, exponent, and parity bounds:**
   Base `3 · 5² · 7 = 525` (`σ(525) = 992 = 32 · 31`), `23^e23` (`e23 ≥ 1`), `157^e157` (`e157 ≥ 1`),
   cutoff `159` forces first admissible tail `(163, 167, 173)`. Abundance yields strict ordered cap
   `p₁ < 501` (`primesP1`, 58 primes via `smallDivsP1` sieve) and global excess ratio `41 · Δ < n`
   (`Δ = σ(n) - 2n`). Size bound `n < 10^21` gives `e23 ≤ 6`, `e157 ≤ 4`, `p₂ < 1,798,925` (`e23 = 1`),
   and for `e23 ≥ 2`: `p₂ < 375,103`, `p₃ < 842,522,091`, `a₁, a₂ ≤ 4`, `a₃ ≤ 3`.
   Since `32 ∣ 992 ∣ σ(n)` and `Odd n`, `Δ % 4 = 2`.
2. **`Δ ≥ 18` symmetric prime-power lifting:**
   - For `e23 ≥ 2`: `properDivs525` (`11` elements, sum `467`, `525 ≤ 2 · 467`, covering `[18, 449]` via
     `seed525_ok`). Five symmetric prime-power lifts (`23^e23`, `157^e157`, `p₁^a₁`, `p₂^a₂`, `p₃^a₃`) yield
     `A₅ ⊆ n.properDivisors` covering `[18, S(A₅) - 18]` with `n ≤ 2 · S(A₅)`, contradicting `n.Weird` by complement.
   - For `e23 = 1`: `properDivs12075` (`23` elements, sum `11,733`, `12,075 ≤ 2 · 11,733`, covering `[18, 11,715]`
     via `seed12075_ok`). Three lifts (`157^e157`, `p₁^a₁`, `p₂^a₂`) yield `C₃` with `11,733 · P ≤ S(C₃)`
     (`P = 157^e157 · p₁^a₁ · p₂^a₂`) and `51,076,283,328 ≤ S(C₃)`. Either `11,271,667 ≤ P` (directly forcing
     `36 + 18 · p₃ ≤ 11,733 · P + 1` from `12,075 · P · p₃ < 10^21`), or `P < 11,271,667` (forcing
     `e157 = a₁ = a₂ = 1`, `p₁ · p₂ ≤ 71,794`, `p₂ < 441 < 501`, where `smallP_ok` over `primesP1 × primesP1`
     certifies either `d_pre` abundant — contradicting `d_pre.Deficient` — or `p₃ < 300,000`). The fourth lift
     (`p₃^a₃`) closes all `Δ ≥ 18`.
3. **Small `Δ < 18` (`Δ ∈ {2, 6, 10, 14}`):**
   - `Δ = 6`: `{1, 5} ⊆ n.properDivisors`; `Δ = 10`: `{3, 7} ⊆ n.properDivisors`.
   - `Δ ∈ {2, 14}`: `3, 5, 23, 157 ∣ n` (and `7 ∣ n` for `Δ = 2`) force `3, 5, 23, 157 ∤ σ(n)` (and `7 ∤ σ(n)`
     for `Δ = 2`), restricting `e23 ∈ {4, 6}` (`Δ = 2`) or `{2, 4, 6}` (`Δ = 14`), `e157 = 1` (since `(2, 4)`
     forces `a₁ = 1`, rules out `p₁ = 163` by `m₁` abundant contradicting `m₁.Deficient`, rules out
     `p₁ ∈ {167, 173, 179}` via `3 ∣ (p₁ + 1)`, and `p₁ ≥ 181` exceeds `10^21`), `a₁, a₂ ≤ 4`, and `a₃ ≤ 3`.
     Six binary-split pure-`ℕ` `decide +kernel` certificates (`delta2_e4_ok`, `delta2_e6_ok`, `delta14_e2_lo_ok`,
     `delta14_e2_hi_ok`, `delta14_e4_ok`, `delta14_e6_ok`, `fuel = 17`, covering all odd `p₂ ≤ (336 s₁)/(167 D₁)`
     with monotone `LIMIT` pruning) certify zero integer solutions for `a₃ ∈ {1, 2, 3}`.
-/

namespace Erdos470Cutoff159P23P157H3

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    have h1 : 1 + p * 1 ≤ 1 + p * sigmaPE p k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left p (sigmaPE_pos p k)) 1
    rw [sigmaPE_succ_eq]; omega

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
    have hb' : b * (p - 1) + b = b * p := by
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

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_list_prod :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) →
      l.Pairwise (fun x y => x.1 < y.1) →
      ∑ d ∈ (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (l.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpr, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hpr (p, e) (List.mem_cons_self ..)
    have hpr' : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hcop : (p ^ e).Coprime ((rest.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) :=
      (coprime_prod_prime_pow hp fun x hx => ⟨hpr' x hx, hpw_cons.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp,
      sum_divisors_list_prod rest hpr' hpw_cons.2]

/- ### Part 2: Exact pure-`ℕ` binary-split leaf checker for `Δ ∈ {2, 14}` and `smallP` check -/

private def badMod (Delta s : ℕ) : Bool :=
  decide (s % 3 = 0) || decide (s % 5 = 0) || decide (s % 23 = 0) ||
  decide (s % 157 = 0) || (decide (Delta = 2) && decide (s % 7 = 0))

private def exps4 : List ℕ := [1, 2, 3, 4]

private def checkLeaf (Delta m2 s2 p2 : ℕ) : Bool :=
  if !(decide (s2 < 2 * m2)) || !(decide (2 * m2 * (p2 + 1) < s2 * (p2 + 2))) then true
  else
    let D := 2 * m2 - s2
    let q := s2 / D + 1
    let ok1 :=
      decide ((s2 - Delta) % D ≠ 0) ||
      decide ((s2 - Delta) / D ≤ p2) ||
      decide (LIMIT ≤ m2 * ((s2 - Delta) / D))
    let ok2 :=
      decide (LIMIT ≤ m2 * q * q) ||
      decide (s2 * (q * q + q + 1) ≠ 2 * m2 * q * q + Delta)
    let ok3 :=
      decide (LIMIT ≤ m2 * q * q * q) ||
      decide (s2 * (q * q * q + q * q + q + 1) ≠ 2 * m2 * q * q * q + Delta)
    decide (Delta < s2) && ok1 && ok2 && ok3

private lemma q_unique_of_bounds {s D q : ℕ} (hD : 0 < D) (h1 : s < D * q) (h2 : D * q < s + D) :
    q = s / D + 1 := by
  have hdiv := Nat.div_add_mod s D
  have hmod := Nat.mod_lt s hD
  have hlo : D * (s / D) < D * q := by omega
  have hhi : D * q < D * (s / D + 2) := by
    have : D * (s / D + 2) = D * (s / D) + D + D := by ring
    omega
  have hq1 : s / D < q := Nat.lt_of_mul_lt_mul_left hlo
  have hq2 : q < s / D + 2 := Nat.lt_of_mul_lt_mul_left hhi
  omega

private lemma leaf_no_sol {Delta m2 s2 p2 p3 a3 : ℕ}
    (hck : checkLeaf Delta m2 s2 p2 = true)
    (hs2_lt : s2 < 2 * m2)
    (hab2 : 2 * m2 * (p2 + 1) < s2 * (p2 + 2))
    (hp23 : p2 + 2 ≤ p3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : m2 * p3 ^ a3 < LIMIT)
    (heq : s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + Delta) : False := by
  unfold checkLeaf at hck
  have hcond : (!(decide (s2 < 2 * m2)) || !(decide (2 * m2 * (p2 + 1) < s2 * (p2 + 2)))) = false := by
    rw [decide_eq_true hs2_lt, decide_eq_true hab2]; rfl
  rw [if_neg (by rw [hcond]; decide)] at hck
  set D := 2 * m2 - s2
  have hD_pos : 0 < D := by dsimp only [D]; omega
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hDlt, hok1⟩, hok2⟩, hok3⟩
  have hs2_gt : Delta < s2 := of_decide_eq_true hDlt
  have ha3_cases : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by omega
  rcases ha3_cases with rfl | rfl | rfl
  · have hsig1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hmul : D * p3 = s2 - Delta := by
      rw [hsig1, pow_one, mul_add, mul_one] at heq
      have hadd : D * p3 + s2 * p3 = 2 * (m2 * p3) := by
        rw [← add_mul, show D + s2 = 2 * m2 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs2_gt; omega
    have hmod0 : (s2 - Delta) % D = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s2 - Delta) / D = p3 := by rw [← hmul, Nat.mul_div_cancel_left p3 hD_pos]
    rw [pow_one] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok1 with h12 | hlim
    · rcases Bool.or_eq_true_iff.mp h12 with hmod | hle
      · exact (of_decide_eq_true hmod) hmod0
      · have := of_decide_eq_true hle; rw [hdiv_eq] at this; omega
    · have := of_decide_eq_true hlim; rw [hdiv_eq] at this; omega
  · have hsig2 : sigmaPE p3 2 = p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
    have hpow2 : p3 ^ 2 = p3 * p3 := by ring
    rw [hsig2, hpow2] at heq
    have hDp3 : D * (p3 * p3) = s2 * p3 + (s2 - Delta) := by
      rw [mul_add, mul_add, mul_one] at heq
      have hadd : D * (p3 * p3) + s2 * (p3 * p3) = 2 * (m2 * (p3 * p3)) := by
        rw [← add_mul, show D + s2 = 2 * m2 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs2_gt; omega
    have hgt_s : s2 < D * p3 := by
      have h1 : s2 * p3 < (D * p3) * p3 := by
        have : (D * p3) * p3 = D * (p3 * p3) := by ring
        rw [this, hDp3]; clear * - hs2_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_sD : D * p3 < s2 + D := by
      have h1 : (D * p3) * p3 < (s2 + D) * p3 := by
        have : (D * p3) * p3 = D * (p3 * p3) := by ring
        rw [this, hDp3, add_mul]; clear * - hgt_s hs2_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hp3_eq : p3 = s2 / D + 1 := q_unique_of_bounds hD_pos hgt_s hlt_sD
    rw [hpow2] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok2 with hlim | hneq
    · have h1 := of_decide_eq_true hlim
      rw [← hp3_eq] at h1
      have h2 : m2 * p3 * p3 = m2 * (p3 * p3) := by ring
      rw [h2] at h1; omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp3_eq] at h1
      exact h1 (by simpa [mul_assoc] using heq)
  · have hsig3 : sigmaPE p3 3 = p3 * p3 * p3 + p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
    have hpow3 : p3 ^ 3 = p3 * p3 * p3 := by ring
    rw [hsig3, hpow3] at heq
    have hDp3 : D * (p3 * p3 * p3) = s2 * (p3 * p3) + s2 * p3 + (s2 - Delta) := by
      rw [mul_add, mul_add, mul_add, mul_one] at heq
      have hadd : D * (p3 * p3 * p3) + s2 * (p3 * p3 * p3) = 2 * (m2 * (p3 * p3 * p3)) := by
        rw [← add_mul, show D + s2 = 2 * m2 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs2_gt; omega
    have hgt_s : s2 < D * p3 := by
      have h1 : s2 * (p3 * p3) < (D * p3) * (p3 * p3) := by
        have : (D * p3) * (p3 * p3) = D * (p3 * p3 * p3) := by ring
        rw [this, hDp3]; clear * - hs2_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_sD : D * p3 < s2 + D := by
      have hp3_pos : 1 ≤ p3 := by omega
      have hsub_lt : (p3 * p3 + p3 + 1) * (p3 - 1) < p3 * p3 * p3 := by
        have hmul : (p3 * p3 + p3 + 1) * (p3 - 1) + 1 = p3 * p3 * p3 := by
          have h1 : sigmaPE p3 2 * (p3 - 1) + 1 = p3 ^ 3 := sigmaPE_mul_sub_add_one hp3_pos 2
          have h2 : sigmaPE p3 2 = p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
          rw [h2, hpow3] at h1; exact h1
        omega
      have hD_le : D * (p3 * p3 * p3) ≤ s2 * (p3 * p3 + p3 + 1) := by
        have : s2 * (p3 * p3 + p3 + 1) = s2 * (p3 * p3) + s2 * p3 + s2 := by ring
        rw [this, hDp3]; omega
      have h1 : (D * (p3 - 1)) * (p3 * p3 * p3) < s2 * (p3 * p3 * p3) := by
        calc (D * (p3 - 1)) * (p3 * p3 * p3)
            = (D * (p3 * p3 * p3)) * (p3 - 1) := by ring
          _ ≤ (s2 * (p3 * p3 + p3 + 1)) * (p3 - 1) := Nat.mul_le_mul_right _ hD_le
          _ = s2 * ((p3 * p3 + p3 + 1) * (p3 - 1)) := by ring
          _ < s2 * (p3 * p3 * p3) := Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
      have h2 : D * (p3 - 1) < s2 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : D * (p3 - 1) + D = D * p3 := by
        have : (p3 - 1) + 1 = p3 := by omega
        calc D * (p3 - 1) + D = D * ((p3 - 1) + 1) := by ring
          _ = D * p3 := by rw [this]
      omega
    have hp3_eq : p3 = s2 / D + 1 := q_unique_of_bounds hD_pos hgt_s hlt_sD
    rw [hpow3] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok3 with hlim | hneq
    · have h1 := of_decide_eq_true hlim
      rw [← hp3_eq] at h1
      have h2 : m2 * p3 * p3 * p3 = m2 * (p3 * p3 * p3) := by ring
      rw [h2] at h1; omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp3_eq] at h1
      exact h1 (by simpa [mul_assoc] using heq)

private def checkP2At (Delta m1 s1 p2 : ℕ) : Bool :=
  if LIMIT ≤ m1 * p2 * (p2 + 2) then true
  else if p2 % 3 = 0 || p2 % 5 = 0 || p2 % 7 = 0 then true
  else
    exps4.all fun a2 =>
      let m2 := m1 * p2 ^ a2
      if LIMIT ≤ m2 * (p2 + 2) then true
      else
        let s2 := s1 * sigmaPE p2 a2
        if badMod Delta s2 then true
        else checkLeaf Delta m2 s2 p2

private def checkP2Range (Delta m1 s1 base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, len =>
      if len = 0 then true
      else if LIMIT ≤ m1 * (base + 2 * lo) * (base + 2 * lo + 2) then true
      else if len = 1 then checkP2At Delta m1 s1 (base + 2 * lo)
      else
        let half := len / 2
        checkP2Range Delta m1 s1 base fuel lo half &&
        checkP2Range Delta m1 s1 base fuel (lo + half) (len - half)

private lemma checkP2Range_sound {Delta m1 s1 base : ℕ} :
    ∀ fuel lo len k,
      checkP2Range Delta m1 s1 base fuel lo len = true →
      lo ≤ k → k < lo + len →
      m1 * (base + 2 * k) * (base + 2 * k + 2) < LIMIT →
      checkP2At Delta m1 s1 (base + 2 * k) = true
  | 0, _, _, _, hck, _, _, _ => by simp [checkP2Range] at hck
  | fuel + 1, lo, len, k, hck, hlo, hhi, hlim => by
    unfold checkP2Range at hck
    by_cases hlen0 : len = 0
    · omega
    rw [if_neg hlen0] at hck
    by_cases hlim_lo : LIMIT ≤ m1 * (base + 2 * lo) * (base + 2 * lo + 2)
    · exfalso
      have hmono : m1 * (base + 2 * lo) * (base + 2 * lo + 2) ≤
          m1 * (base + 2 * k) * (base + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m1 (by omega)) (by omega)
      omega
    rw [if_neg hlim_lo] at hck
    by_cases hlen1 : len = 1
    · rw [if_pos hlen1] at hck
      have hk : k = lo := by omega
      subst hk; exact hck
    rw [if_neg hlen1] at hck
    rw [Bool.and_eq_true] at hck
    set half := len / 2
    by_cases hk_lt : k < lo + half
    · exact checkP2Range_sound fuel lo half k hck.1 hlo hk_lt hlim
    · exact checkP2Range_sound fuel (lo + half) (len - half) k hck.2 (by omega) (by omega) hlim

private def checkP1A1 (Delta m0 s0 p1 a1 : ℕ) : Bool :=
  let m1 := m0 * p1 ^ a1
  if LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) then true
  else
    let s1 := s0 * sigmaPE p1 a1
    if badMod Delta s1 then true
    else if !(decide (s1 < 2 * m1)) || !(decide (2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4))) then true
    else
      let D1 := 2 * m1 - s1
      let p2_hi := (336 * s1) / (167 * D1)
      if p2_hi < p1 + 2 then true
      else
        let len := (p2_hi - (p1 + 2)) / 2 + 1
        checkP2Range Delta m1 s1 (p1 + 2) 17 0 len

private def checkSmallDeltaList (Delta e23 : ℕ) (ps : List ℕ) : Bool :=
  let m0 := 525 * 23 ^ e23 * 157
  let s0 := 992 * sigmaPE 23 e23 * 158
  ps.all fun p1 => exps4.all fun a1 => checkP1A1 Delta m0 s0 p1 a1

private def primesP1_lo : List ℕ :=
  [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private def primesP1_hi : List ℕ :=
  [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499]

private def primesP1 : List ℕ := primesP1_lo ++ primesP1_hi

private def smallDivsP1 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma primesP1_sieve :
    (List.range 338).all (fun k =>
      let p := 163 + k
      smallDivsP1.any (fun d => decide (p % d = 0)) || primesP1.contains p) = true := by
  decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (hlo : 163 ≤ p) (hhi : p < 501) :
    p ∈ primesP1 := by
  have hk : p - 163 ∈ List.range 338 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP1_sieve (p - 163) hk
  have hp_eq : 163 + (p - 163) = p := by omega
  dsimp only at hall
  rw [hp_eq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hdiv | hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_bounds : 2 ≤ d ∧ d ≤ 19 := by
      simp only [smallDivsP1, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega
  · exact List.contains_iff_mem.mp hmem

private lemma delta2_e4_ok : checkSmallDeltaList 2 4 primesP1 = true := by decide +kernel
private lemma delta2_e6_ok : checkSmallDeltaList 2 6 primesP1 = true := by decide +kernel
private lemma delta14_e2_lo_ok : checkSmallDeltaList 14 2 primesP1_lo = true := by decide +kernel
private lemma delta14_e2_hi_ok : checkSmallDeltaList 14 2 primesP1_hi = true := by decide +kernel
private lemma delta14_e4_ok : checkSmallDeltaList 14 4 primesP1 = true := by decide +kernel
private lemma delta14_e6_ok : checkSmallDeltaList 14 6 primesP1 = true := by decide +kernel

private lemma delta14_e2_ok : checkSmallDeltaList 14 2 primesP1 = true := by
  unfold checkSmallDeltaList primesP1
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨delta14_e2_lo_ok, delta14_e2_hi_ok⟩

private def checkSmallPPair (p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 || 71794 < p1 * p2 then true
  else
    let dpre := 12075 * 157 * p1 * p2
    let spre := 23808 * 158 * (p1 + 1) * (p2 + 1)
    decide (2 * dpre ≤ spre) || decide (spre * 300000 ≤ 2 * dpre * 299999)

private lemma smallP_ok :
    primesP1.all (fun p1 => primesP1.all (fun p2 => checkSmallPPair p1 p2)) = true := by
  decide +kernel

/- ### Part 3: Certified interval subset-sum cover for base seeds `525` and `12075` -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def addIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | cur :: rest =>
      if iv.2 + 1 < cur.1 then iv :: cur :: rest
      else if cur.2 + 1 < iv.1 then cur :: addIv iv rest
      else addIv (min iv.1 cur.1, max iv.2 cur.2) rest

private lemma validIvs_addIv {S : Finset ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (iv : ℕ × ℕ),
      (∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t) →
      ValidIvs S ivs →
      ValidIvs S (addIv iv ivs)
  | [], iv, hiv, _ => by
    intro j hj
    simp only [addIv, List.mem_singleton] at hj
    subst hj; exact hiv
  | cur :: rest, iv, hiv, hrest => by
    have hcur : ∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t :=
      hrest cur (List.mem_cons_self ..)
    have hr : ValidIvs S rest := fun j hj => hrest j (List.mem_cons_of_mem _ hj)
    unfold addIv
    split_ifs with h1 h2
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv
      · exact hrest j hj'
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hcur
      · exact validIvs_addIv rest iv hiv hr j hj'
    · apply validIvs_addIv rest (min iv.1 cur.1, max iv.2 cur.2)
      · intro t ht1 ht2
        by_cases hle : t ≤ iv.2
        · by_cases hge : iv.1 ≤ t
          · exact hiv t hge hle
          · exact hcur t (by omega) (by omega)
        · exact hcur t (by omega) (by omega)
      · exact hr

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | iv :: rest, acc => mergeIvs rest (addIv iv acc)

private lemma validIvs_mergeIvs {S : Finset ℕ} :
    ∀ (l acc : List (ℕ × ℕ)), ValidIvs S l → ValidIvs S acc → ValidIvs S (mergeIvs l acc)
  | [], _, _, hacc => hacc
  | iv :: rest, acc, hl, hacc =>
      validIvs_mergeIvs rest (addIv iv acc)
        (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        (validIvs_addIv acc iv (hl iv (List.mem_cons_self ..)) hacc)

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} (hx : x ∉ S)
    {ivs : List (ℕ × ℕ)} (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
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

private lemma cover_of_any_ok {L : List ℕ} {lo hi : ℕ} (hnd : L.Nodup)
    (hany : (subsetSumIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2)) = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hany
  rw [Bool.and_eq_true] at hcond
  intro t ht1 ht2
  exact validIvs_subsetSumIvs L hnd iv hiv t
    (le_trans (of_decide_eq_true hcond.1) ht1) (le_trans ht2 (of_decide_eq_true hcond.2))

private def checkSeed (L : List ℕ) (m s lo hi : ℕ) : Bool :=
  nodupBool L &&
  L.all (fun d => decide (m % d = 0) && decide (d < m)) &&
  decide (L.sum = s) &&
  (subsetSumIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_cov_of_checkSeed {L : List ℕ} {m s lo hi : ℕ}
    (hck : checkSeed L m s lo hi = true) :
    (∀ d ∈ L.toFinset, d ∣ m ∧ d < m) ∧
    ∑ d ∈ L.toFinset, d = s ∧
    (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t) := by
  unfold checkSeed at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd_b, hdiv_b⟩, hsum_b⟩, hcov_b⟩
  have hnd0 : L.Nodup := nodup_of_nodupBool hnd_b
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hprop := List.all_eq_true.mp hdiv_b d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true] at hprop
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hprop.1), of_decide_eq_true hprop.2⟩
  · rw [List.sum_toFinset _ hnd0]; simp [of_decide_eq_true hsum_b]
  · exact cover_of_any_ok hnd0 hcov_b

private def properDivs525 : List ℕ := [175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]

private def properDivs12075 : List ℕ :=
  [4025, 2415, 1725, 805, 575, 525, 483, 345, 175, 161, 115, 105, 75, 69, 35, 25, 23, 21, 15, 7, 5, 3, 1]

private lemma seed525_ok : checkSeed properDivs525 525 467 18 449 = true := by
  decide +kernel

private lemma seed12075_ok : checkSeed properDivs12075 12075 11733 18 11715 = true := by
  decide +kernel

private lemma seed525_cov :
    (∀ d ∈ properDivs525.toFinset, d ∣ 525 ∧ d < 525) ∧
    ∑ d ∈ properDivs525.toFinset, d = 467 ∧
    (∀ t, 18 ≤ t → t ≤ 449 → ∃ T ⊆ properDivs525.toFinset, ∑ d ∈ T, d = t) :=
  seed_cov_of_checkSeed seed525_ok

private lemma seed12075_cov :
    (∀ d ∈ properDivs12075.toFinset, d ∣ 12075 ∧ d < 12075) ∧
    ∑ d ∈ properDivs12075.toFinset, d = 11733 ∧
    (∀ t, 18 ≤ t → t ≤ 11715 → ∃ T ⊆ properDivs12075.toFinset, ∑ d ∈ T, d = t) :=
  seed_cov_of_checkSeed seed12075_ok

private lemma sigmaPE_23_ge_553 {e : ℕ} (he : 2 ≤ e) : 553 ≤ sigmaPE 23 e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega]
    simp only [sigmaPE]
    exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

/- ### Part 4: Multiplicative symmetric prime-power lifting and complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' :=
            Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma sum_divisors_lt_of_deficient {m : ℕ} (hm : 0 < m) (h : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  have hdef : ∑ d ∈ m.properDivisors, d < m := h
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    rw [← Nat.insert_self_properDivisors hm.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma sum_divisors_gt_of_abundant {m : ℕ} (hm : 0 < m) (h : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  have hab : m < ∑ d ∈ m.properDivisors, d := h
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    rw [← Nat.insert_self_properDivisors hm.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma weird_contradiction_of_cover {n : ℕ} (hWeird : n.Weird)
    {T : Finset ℕ} (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hAb : n < ∑ d ∈ n.properDivisors, d := hWeird.1
  have hNotP : ¬ n.Pseudoperfect := hWeird.2
  apply hNotP
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hAb
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT_sub
  omega

/- ### Part 5: Elimination of `Δ ∈ {2, 14}` via binary-split pure-`ℕ` leaf certificates -/

private lemma small_delta_elim
    {Delta e23 e157 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hDelta : Delta = 2 ∨ Delta = 14)
    (he23_lo : 1 ≤ e23) (he23_le6 : e23 ≤ 6)
    (he157_lo : 1 ≤ e157) (he157_le4 : e157 ≤ 4)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_163 : 163 ≤ p1) (hp2_167 : 167 ≤ p2) (hp3_173 : 173 ≤ p3)
    (hp1_lt : p1 < 501)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2)
    (hn_def : n = 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hD_eq : (∑ d ∈ n.divisors, d) - 2 * n = Delta)
    (hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) : False := by
  set s0 := 992 * sigmaPE 23 e23 * sigmaPE 157 e157
  set s1 := s0 * sigmaPE p1 a1
  set s2 := s1 * sigmaPE p2 a2
  set s3 := s2 * sigmaPE p3 a3
  have hsig_eq : ∑ d ∈ n.divisors, d = s3 := hsig_n
  have heq_sig : s3 = 2 * (525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Delta := by
    rw [← hn_def, ← hsig_eq]; omega
  have hndvd3_s3 : s3 % 3 ≠ 0 := by
    have hn3 : 3 ∣ 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 525) _) _) _) _) _
    rcases hn3 with ⟨k, hk⟩
    have h1 : s3 = 2 * (3 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd5_s3 : s3 % 5 ≠ 0 := by
    have hn5 : 5 ∣ 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 5 ∣ 525) _) _) _) _) _
    rcases hn5 with ⟨k, hk⟩
    have h1 : s3 = 2 * (5 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd23_s3 : s3 % 23 ≠ 0 := by
    have h23d : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
    have hn23 : 23 ∣ 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h23d 525) _) _) _) _
    rcases hn23 with ⟨k, hk⟩
    have h1 : s3 = 2 * (23 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd157_s3 : s3 % 157 ≠ 0 := by
    have h157d : 157 ∣ 157 ^ e157 := dvd_pow_self 157 (by omega)
    have hn157 : 157 ∣ 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h157d _) _) _) _
    rcases hn157 with ⟨k, hk⟩
    have h1 : s3 = 2 * (157 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd7_s3 : Delta = 2 → s3 % 7 ≠ 0 := by
    intro hD2
    have hn7 : 7 ∣ 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 7 ∣ 525) _) _) _) _) _
    rcases hn7 with ⟨k, hk⟩
    have h1 : s3 = 2 * (7 * k) + Delta := by rw [← hk]; exact heq_sig
    omega
  have hbad_of_dvd : ∀ s : ℕ, s ∣ s3 → badMod Delta s = false := by
    intro s hs
    have hnd : ∀ d : ℕ, s3 % d ≠ 0 → s % d ≠ 0 := fun d hd h0 =>
      hd (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hs))
    dsimp only [badMod]
    rw [decide_eq_false (hnd 3 hndvd3_s3), decide_eq_false (hnd 5 hndvd5_s3),
        decide_eq_false (hnd 23 hndvd23_s3), decide_eq_false (hnd 157 hndvd157_s3)]
    rcases hDelta with rfl | rfl
    · rw [decide_eq_true rfl, decide_eq_false (hnd 7 (hndvd7_s3 rfl))]; rfl
    · simp
  have hs2_dvd : s2 ∣ s3 := dvd_mul_right s2 _
  have hs1_dvd : s1 ∣ s3 := dvd_trans (dvd_mul_right s1 _) hs2_dvd
  have hs0_dvd : s0 ∣ s3 := dvd_trans (dvd_mul_right s0 _) hs1_dvd
  have hbad1 : badMod Delta s1 = false := hbad_of_dvd s1 hs1_dvd
  have hbad2 : badMod Delta s2 = false := hbad_of_dvd s2 hs2_dvd
  have hsig23_dvd : sigmaPE 23 e23 ∣ s3 :=
    dvd_trans (dvd_trans (dvd_mul_left _ 992) (dvd_mul_right _ _)) hs0_dvd
  have hsig157_dvd : sigmaPE 157 e157 ∣ s3 :=
    dvd_trans (dvd_mul_left _ _) hs0_dvd
  have hbad23 : badMod Delta (sigmaPE 23 e23) = false := hbad_of_dvd _ hsig23_dvd
  have hbad157 : badMod Delta (sigmaPE 157 e157) = false := hbad_of_dvd _ hsig157_dvd
  have he23_valid : (Delta = 2 ∧ (e23 = 4 ∨ e23 = 6)) ∨ (Delta = 14 ∧ (e23 = 2 ∨ e23 = 4 ∨ e23 = 6)) := by
    rcases hDelta with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      interval_cases e23
      · exfalso; exact absurd hbad23 (by decide)
      · exfalso; exact absurd hbad23 (by decide)
      · exfalso; exact absurd hbad23 (by decide)
      · left; rfl
      · exfalso; exact absurd hbad23 (by decide)
      · right; rfl
    · right; refine ⟨rfl, ?_⟩
      interval_cases e23
      · exfalso; exact absurd hbad23 (by decide)
      · left; rfl
      · exfalso; exact absurd hbad23 (by decide)
      · right; left; rfl
      · exfalso; exact absurd hbad23 (by decide)
      · right; right; rfl
  have he23_ge2 : 2 ≤ e23 := by rcases he23_valid with ⟨_, h | h⟩ | ⟨_, h | h | h⟩ <;> omega
  have he157_14 : e157 = 1 ∨ e157 = 4 := by
    rcases hDelta with rfl | rfl
    · interval_cases e157
      · left; rfl
      · exfalso; exact absurd hbad157 (by decide)
      · exfalso; exact absurd hbad157 (by decide)
      · right; rfl
    · interval_cases e157
      · left; rfl
      · exfalso; exact absurd hbad157 (by decide)
      · exfalso; exact absurd hbad157 (by decide)
      · right; rfl
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  -- Rule out e157 = 4
  have he157_eq1 : e157 = 1 := by
    rcases he157_14 with h1 | h4
    · exact h1
    · exfalso
      subst h4
      by_cases he4 : 4 ≤ e23
      · have hle : 525 * 23 ^ 4 * 157 ^ 4 * 163 * 167 * 173 ≤ n := by
          rw [hn_def]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by omega) he4)))
            (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)
        have hbig : LIMIT ≤ 525 * 23 ^ 4 * 157 ^ 4 * 163 * 167 * 173 := by norm_num [LIMIT]
        omega
      · have he2 : e23 = 2 := by rcases he23_valid with ⟨_, h | h⟩ | ⟨_, h | h | h⟩ <;> omega
        subst he2
        by_cases ha1_ge2 : 2 ≤ a1
        · have hpow : 163 ^ 2 ≤ p1 ^ a1 :=
            le_trans (Nat.pow_le_pow_left hp1_163 2) (Nat.pow_le_pow_right (by omega) ha1_ge2)
          have hle : 525 * 23 ^ 2 * 157 ^ 4 * 163 ^ 2 * 167 * 173 ≤ n := by
            rw [hn_def]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hpow)
              (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)
          have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 ^ 4 * 163 ^ 2 * 167 * 173 := by norm_num [LIMIT]
          omega
        · have ha1_eq : a1 = 1 := by omega
          have hp1_ge181 : 181 ≤ p1 := by
            by_contra hlt181
            have hp1_small : p1 = 163 ∨ p1 = 167 ∨ p1 = 173 ∨ p1 = 179 := by
              have hlt : p1 < 181 := by omega
              interval_cases p1
              · left; rfl
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · right; left; rfl
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · right; right; left; rfl
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · exact absurd hp1_p (by norm_num)
              · right; right; right; rfl
              · exact absurd hp1_p (by norm_num)
            rcases hp1_small with rfl | hp1_3
            · -- p1 = 163, e23 = 2, e157 = 4, a1 = 1: m1 is already abundant!
              set d1 := 525 * 23 ^ 2 * 157 ^ 4 * 163
              have hd1_pos : 0 < d1 := by dsimp only [d1]; positivity
              have hd1_dvd : d1 ∣ n := ⟨p2 ^ a2 * p3 ^ a3, by
                rw [hn_def, ha1_eq, pow_one]; dsimp only [d1]; ring⟩
              have hd1_lt : d1 < n := by
                have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 := by
                  have h2 : 2 ≤ p2 ^ a2 := le_trans (by omega) hp2_le_pow
                  have h3 : 1 ≤ p3 ^ a3 := le_trans (by omega) hp3_le_pow
                  nlinarith
                calc d1 = d1 * 1 := (mul_one d1).symm
                  _ < d1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt1 hd1_pos
                  _ = n := by rw [hn_def, ha1_eq, pow_one]; dsimp only [d1]; ring
              have hdef1 : ∑ d ∈ d1.divisors, d < 2 * d1 :=
                sum_divisors_lt_of_deficient hd1_pos (hDef d1 (Nat.mem_properDivisors.mpr ⟨hd1_dvd, hd1_lt⟩))
              have hl1 : d1 = ([(3, 1), (5, 2), (7, 1), (23, 2), (157, 4), (163, 1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
                dsimp only [d1]; simp
              have hl1_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, 2), (157, 4), (163, 1)] : List (ℕ × ℕ)), x.1.Prime := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
              have hl1_pw : ([(3, 1), (5, 2), (7, 1), (23, 2), (157, 4), (163, 1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
                decide
              have hsig1 : ∑ d ∈ d1.divisors, d = 992 * sigmaPE 23 2 * sigmaPE 157 4 * 164 := by
                rw [hl1, sum_divisors_list_prod _ hl1_pr hl1_pw]
                have h3 : sigmaPE 3 1 = 4 := by decide
                have h5 : sigmaPE 5 2 = 31 := by decide
                have h7 : sigmaPE 7 1 = 8 := by decide
                have h163 : sigmaPE 163 1 = 164 := by decide
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h163]
                ring
              rw [hsig1] at hdef1
              have hge_ab : 2 * d1 ≤ 992 * sigmaPE 23 2 * sigmaPE 157 4 * 164 := by
                dsimp only [d1]
                have h23 : sigmaPE 23 2 = 553 := by decide
                have h157 : sigmaPE 157 4 = 611467901 := by decide
                rw [h23, h157]; norm_num
              omega
            · have hsig_p1_dvd : p1 + 1 ∣ s3 := by
                have hsp : sigmaPE p1 a1 = p1 + 1 := by rw [ha1_eq]; simp [sigmaPE]; ring
                rw [← hsp]
                exact dvd_trans (dvd_mul_left _ s0) hs1_dvd
              have hbad_p1 : badMod Delta (p1 + 1) = false := hbad_of_dvd _ hsig_p1_dvd
              rcases hDelta with rfl | rfl <;>
                rcases hp1_3 with rfl | rfl | rfl <;>
                exact absurd hbad_p1 (by decide)
          have hle : 525 * 23 ^ 2 * 157 ^ 4 * 181 * 183 * 185 ≤ n := by
            rw [hn_def]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp1_ge181 hp1_le_pow))
              (le_trans (by omega) hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
          have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 ^ 4 * 181 * 183 * 185 := by norm_num [LIMIT]
          omega
  -- Now e157 = 1 and e23 >= 2
  have hQ2_le : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_ge2
  have h157_le : 157 ≤ 157 ^ e157 := by rw [he157_eq1, pow_one]
  have ha1_le4 : a1 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ a1 := by omega
    have hpow : 163 ^ 5 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_163 5) (Nat.pow_le_pow_right (by omega) h5)
    have hle : 525 * 23 ^ 2 * 157 * 163 ^ 5 * 167 * 173 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h157_le) hpow)
        (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 * 163 ^ 5 * 167 * 173 := by norm_num [LIMIT]
    omega
  have ha2_le4 : a2 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ a2 := by omega
    have hpow : 167 ^ 5 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_167 5) (Nat.pow_le_pow_right (by omega) h5)
    have hle : 525 * 23 ^ 2 * 157 * 163 * 167 ^ 5 * 173 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h157_le)
        (le_trans hp1_163 hp1_le_pow)) hpow) (le_trans hp3_173 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 * 163 * 167 ^ 5 * 173 := by norm_num [LIMIT]
    omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a3 := by omega
    have hpow : 173 ^ 4 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_173 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 157 * 163 * 167 * 173 ^ 4 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h157_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) hpow
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 * 163 * 167 * 173 ^ 4 := by norm_num [LIMIT]
    omega
  have ha1_mem : a1 ∈ exps4 := by
    have : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have ha2_mem : a2 ∈ exps4 := by
    have : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 ∨ a2 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hckE : checkSmallDeltaList Delta e23 primesP1 = true := by
    rcases he23_valid with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact delta2_e4_ok
    · exact delta2_e6_ok
    · exact delta14_e2_ok
    · exact delta14_e4_ok
    · exact delta14_e6_ok
  set m0 := 525 * 23 ^ e23 * 157
  set m1 := m0 * p1 ^ a1
  set m2 := m1 * p2 ^ a2
  have hn_eq : n = m2 * p3 ^ a3 := by
    rw [hn_def, he157_eq1, pow_one]
  have hs0_eq : s0 = 992 * sigmaPE 23 e23 * 158 := by
    dsimp only [s0]; rw [he157_eq1]; rfl
  -- Proper divisor deficiency for m1 and m2
  have hm1_def : s1 < 2 * m1 := by
    have hm1_pos : 0 < m1 := by
      dsimp only [m1, m0]
      have : 0 < 23 ^ e23 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      positivity
    have hm1_dvd : m1 ∣ n := ⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [m2]; ring⟩
    have hm1_lt : m1 < n := by
      have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 := by
        have h2 : 2 ≤ p2 ^ a2 := le_trans (by omega) hp2_le_pow
        have h3 : 1 ≤ p3 ^ a3 := le_trans (by omega) hp3_le_pow
        nlinarith
      calc m1 = m1 * 1 := (mul_one m1).symm
        _ < m1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt1 hm1_pos
        _ = n := by rw [hn_eq]; dsimp only [m2]; ring
    have hdef1 : ∑ d ∈ m1.divisors, d < 2 * m1 :=
      sum_divisors_lt_of_deficient hm1_pos (hDef m1 (Nat.mem_properDivisors.mpr ⟨hm1_dvd, hm1_lt⟩))
    have hl1 : m1 = ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m1, m0]; simp; ring
    have hl1_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · dsimp only; decide
      · norm_num
      · exact hp1_p
    have hl1_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig1 : ∑ d ∈ m1.divisors, d = s1 := by
      rw [hl1, sum_divisors_list_prod _ hl1_pr hl1_pw]
      dsimp only [s1]; rw [hs0_eq]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h157 : sigmaPE 157 1 = 158 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h157]
      ring
    rw [hsig1] at hdef1; exact hdef1
  have hm2_def : s2 < 2 * m2 := by
    have hm2_pos : 0 < m2 := by
      dsimp only [m2, m1, m0]
      have : 0 < 23 ^ e23 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      positivity
    have hm2_dvd : m2 ∣ n := ⟨p3 ^ a3, hn_eq⟩
    have hm2_lt : m2 < n := by
      have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) hp3_le_pow
      calc m2 = m2 * 1 := (mul_one m2).symm
        _ < m2 * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt1 hm2_pos
        _ = n := hn_eq.symm
    have hdef2 : ∑ d ∈ m2.divisors, d < 2 * m2 :=
      sum_divisors_lt_of_deficient hm2_pos (hDef m2 (Nat.mem_properDivisors.mpr ⟨hm2_dvd, hm2_lt⟩))
    have hl2 : m2 = ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1), (p2, a2)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m2, m1, m0]; simp; ring
    have hl2_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1), (p2, a2)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · dsimp only; decide
      · norm_num
      · exact hp1_p
      · exact hp2_p
    have hl2_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (157, 1), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig2 : ∑ d ∈ m2.divisors, d = s2 := by
      rw [hl2, sum_divisors_list_prod _ hl2_pr hl2_pw]
      dsimp only [s2, s1]; rw [hs0_eq]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h157 : sigmaPE 157 1 = 158 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h157]
      ring
    rw [hsig2] at hdef2; exact hdef2
  rw [← hn_def, hn_eq] at heq_sig
  have hlim1 : m1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have hle : m1 * (p1 + 2) * (p1 + 4) ≤ n := by
      rw [hn_eq]; dsimp only [m2]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp12 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    clear * - hle hn_lt; omega
  have hlim_p2 : m1 * p2 * (p2 + 2) < LIMIT := by
    have hle : m1 * p2 * (p2 + 2) ≤ n := by
      rw [hn_eq]; dsimp only [m2]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_le_pow) (le_trans hp23 hp3_le_pow)
    clear * - hle hn_lt; omega
  have hlim2 : m2 * (p2 + 2) < LIMIT := by
    have hle : m2 * (p2 + 2) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul le_rfl (le_trans hp23 hp3_le_pow)
    clear * - hle hn_lt; omega
  have hAb_s3 : 2 * (m2 * p3 ^ a3) < s3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hab1_p2 : 2 * m1 * (p2 - 1) * (p2 + 1) < s1 * p2 * (p2 + 2) := by
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := p2) (by omega) le_rfl a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p2 + 2) (by omega) hp23 a3
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have hs1_pos : 0 < s1 := by
      dsimp only [s1, s0]
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 157 e157; have := sigmaPE_pos p1 a1; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left hprod hs1_pos
    have h1 : (2 * m1 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) <
        (s1 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * m1 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3)
          = (2 * (m2 * p3 ^ a3)) * ((p2 - 1) * (p2 + 1)) := by dsimp only [m2]; ring
        _ < s3 * ((p2 - 1) * (p2 + 1)) :=
            Nat.mul_lt_mul_of_pos_right hAb_s3 (Nat.mul_pos (by omega) (by omega))
        _ = s1 * ((sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p2 + 2 - 1))) := by
              rw [show p2 + 2 - 1 = p2 + 1 by omega]
              dsimp only [s3, s2]; ring
        _ < s1 * ((p2 ^ a2 * p2) * (p3 ^ a3 * (p2 + 2))) := hmul
        _ = (s1 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab1 : 2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4) := by
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := p1 + 2) (by omega) hp12 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p1 + 4) (by omega) (by omega) a3
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have hs1_pos : 0 < s1 := by
      dsimp only [s1, s0]
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 157 e157; have := sigmaPE_pos p1 a1; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left hprod hs1_pos
    have h1 : (2 * m1 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3) <
        (s1 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * m1 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3)
          = (2 * (m2 * p3 ^ a3)) * ((p1 + 1) * (p1 + 3)) := by dsimp only [m2]; ring
        _ < s3 * ((p1 + 1) * (p1 + 3)) :=
            Nat.mul_lt_mul_of_pos_right hAb_s3 (Nat.mul_pos (by omega) (by omega))
        _ = s1 * ((sigmaPE p2 a2 * (p1 + 2 - 1)) * (sigmaPE p3 a3 * (p1 + 4 - 1))) := by
              rw [show p1 + 2 - 1 = p1 + 1 by omega, show p1 + 4 - 1 = p1 + 3 by omega]
              dsimp only [s3, s2]; ring
        _ < s1 * ((p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4))) := hmul
        _ = (s1 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab2 : 2 * m2 * (p2 + 1) < s2 * (p2 + 2) := by
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p2 + 2) (by omega) hp23 a3
    have hs2_pos : 0 < s2 := by
      dsimp only [s2, s1, s0]
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 157 e157
      have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left h3 hs2_pos
    have h1 : (2 * m2 * (p2 + 1)) * p3 ^ a3 < (s2 * (p2 + 2)) * p3 ^ a3 := by
      calc (2 * m2 * (p2 + 1)) * p3 ^ a3
          = (2 * (m2 * p3 ^ a3)) * (p2 + 1) := by ring
        _ < s3 * (p2 + 1) := Nat.mul_lt_mul_of_pos_right hAb_s3 (by omega)
        _ = s2 * (sigmaPE p3 a3 * (p2 + 2 - 1)) := by
              rw [show p2 + 2 - 1 = p2 + 1 by omega]
              dsimp only [s3]; ring
        _ < s2 * (p3 ^ a3 * (p2 + 2)) := hmul
        _ = (s2 * (p2 + 2)) * p3 ^ a3 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  set D1 := 2 * m1 - s1
  have hD1_pos : 0 < D1 := by dsimp only [D1]; omega
  have hm1_le_s1 : m1 ≤ s1 := by
    dsimp only [m1, m0, s1]; rw [hs0_eq]
    have h23 : 23 ^ e23 ≤ sigmaPE 23 e23 := sigmaPE_ge_pow 23 e23
    have hp1_s : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h525 : 525 ≤ 992 := by decide
    have h157 : 157 ≤ 158 := by decide
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h525 h23) h157) hp1_s
  have hp2_le_hi : p2 ≤ (336 * s1) / (167 * D1) := by
    have hquad : D1 * (p2 * p2) < 2 * s1 * p2 + 2 * m1 := by
      have hmul_sub : (p2 - 1) * (p2 + 1) + 1 = p2 * p2 := by
        obtain ⟨q2, hq2⟩ : ∃ q2, p2 = q2 + 1 := ⟨p2 - 1, by omega⟩
        rw [hq2]; simp only [Nat.add_sub_cancel]; ring
      have hLHS : 2 * m1 * (p2 * p2) = 2 * m1 * (p2 - 1) * (p2 + 1) + 2 * m1 := by
        calc 2 * m1 * (p2 * p2) = 2 * m1 * ((p2 - 1) * (p2 + 1) + 1) := by rw [hmul_sub]
          _ = 2 * m1 * (p2 - 1) * (p2 + 1) + 2 * m1 := by ring
      have hRHS : s1 * p2 * (p2 + 2) = s1 * (p2 * p2) + 2 * s1 * p2 := by ring
      have hD : D1 * (p2 * p2) + s1 * (p2 * p2) = 2 * m1 * (p2 * p2) := by
        rw [← add_mul, show D1 + s1 = 2 * m1 by dsimp only [D1]; omega]
      omega
    have hlin : (167 * D1 * p2) * p2 < (336 * s1) * p2 := by
      have h1 : 167 * (D1 * (p2 * p2)) < 167 * (2 * s1 * p2 + 2 * m1) :=
        Nat.mul_lt_mul_of_pos_left hquad (by decide)
      have h2 : 167 * (2 * s1 * p2 + 2 * m1) ≤ 336 * s1 * p2 := by
        have hm1_2 : 2 * 167 * m1 ≤ 2 * s1 * p2 := by
          calc 2 * 167 * m1 ≤ 2 * 167 * s1 := Nat.mul_le_mul_left _ hm1_le_s1
            _ = 2 * s1 * 167 := by ring
            _ ≤ 2 * s1 * p2 := Nat.mul_le_mul_left _ hp2_167
        linarith
      calc (167 * D1 * p2) * p2 = 167 * (D1 * (p2 * p2)) := by ring
        _ < 167 * (2 * s1 * p2 + 2 * m1) := h1
        _ ≤ 336 * s1 * p2 := h2
    have hlt : 167 * D1 * p2 < 336 * s1 := Nat.lt_of_mul_lt_mul_right hlin
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_lt (by linarith [hlt]))
  have hp1_mem : p1 ∈ primesP1 := mem_primesP1 hp1_p hp1_163 hp1_lt
  have hck1 : checkP1A1 Delta m0 s0 p1 a1 = true := by
    unfold checkSmallDeltaList at hckE
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hckE p1 hp1_mem) a1 ha1_mem
    dsimp only [m0] at h1 ⊢
    rw [hs0_eq]; exact h1
  unfold checkP1A1 at hck1
  dsimp only at hck1
  rw [if_neg (by dsimp only [m1] at hlim1; clear * - hlim1; omega), if_neg (by rw [hbad1]; decide)] at hck1
  have hcond1 : (!(decide (s1 < 2 * m1)) || !(decide (2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4)))) = false := by
    rw [decide_eq_true hm1_def, decide_eq_true hab1]; rfl
  rw [if_neg (by rw [hcond1]; decide)] at hck1
  set p2_hi := (336 * s1) / (167 * D1)
  have hp2_hi_ge : ¬ p2_hi < p1 + 2 := by clear * - hp12 hp2_le_hi; omega
  rw [if_neg hp2_hi_ge] at hck1
  rcases hp1_odd with ⟨u1, hu1⟩
  rcases hp2_odd with ⟨u2, hu2⟩
  set k := (p2 - (p1 + 2)) / 2
  have hp2_eq_k : p1 + 2 + 2 * k = p2 := by dsimp only [k]; omega
  have hk_lt : k < 0 + ((p2_hi - (p1 + 2)) / 2 + 1) := by dsimp only [k]; omega
  have hck_p2 : checkP2At Delta m1 s1 p2 = true := by
    have h := checkP2Range_sound 17 0 ((p2_hi - (p1 + 2)) / 2 + 1) k hck1 (Nat.zero_le k) hk_lt
      (by rw [hp2_eq_k]; exact hlim_p2)
    rw [hp2_eq_k] at h; exact h
  unfold checkP2At at hck_p2
  rw [if_neg (by clear * - hlim_p2; omega)] at hck_p2
  have hp2_cop : (p2 % 3 = 0 || p2 % 5 = 0 || p2 % 7 = 0) = false := by
    have hnd : ∀ d : ℕ, 2 ≤ d → d ≤ 7 → p2 % d ≠ 0 := by
      intro d hd1 hd2 hmod
      rcases hp2_p.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
    rw [decide_eq_false (hnd 3 (by omega) (by omega)),
        decide_eq_false (hnd 5 (by omega) (by omega)),
        decide_eq_false (hnd 7 (by omega) (by omega))]; rfl
  rw [if_neg (by rw [hp2_cop]; decide)] at hck_p2
  have hck2 := List.all_eq_true.mp hck_p2 a2 ha2_mem
  dsimp only at hck2
  rw [if_neg (by dsimp only [m2] at hlim2; clear * - hlim2; omega), if_neg (by rw [hbad2]; decide)] at hck2
  exact leaf_no_sol hck2 hm2_def hab2 hp23 ha3_pos ha3_le3 (by rw [← hn_eq]; exact hn_lt) heq_sig

/- ### Part 6: `Δ ≥ 18` symmetric prime-power lifting (`e23 ≥ 2` and `e23 = 1`) -/

private lemma big_delta_cov_eQ_ge2
    {e23 e157 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he23_ge2 : 2 ≤ e23) (he157_lo : 1 ≤ e157)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_163 : 163 ≤ p1) (hp2_167 : 167 ≤ p2) (hp3_173 : 173 ≤ p3)
    (hp1_lt : p1 < 501)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 41 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have h23_sq : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_ge2
  have h157_le : 157 ≤ 157 ^ e157 := by
    calc 157 = 157 ^ 1 := (pow_one 157).symm
      _ ≤ 157 ^ e157 := Nat.pow_le_pow_right (by omega) he157_lo
  have hp2_lt : p2 < 375103 := by
    by_contra hge
    have hle : 525 * 23 ^ 2 * 157 * 163 * 375103 * 375103 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_sq) h157_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans (by omega) hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 * 163 * 375103 * 375103 := by norm_num [LIMIT]
    omega
  have hp3_lt : p3 < 842522091 := by
    by_contra hge
    have hle : 525 * 23 ^ 2 * 157 * 163 * 167 * 842522091 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_sq) h157_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 157 * 163 * 167 * 842522091 := by norm_num [LIMIT]
    omega
  set A0 := properDivs525.toFinset
  obtain ⟨hA0_div, hA0_sum, hA0_cov⟩ := seed525_cov
  have hndvd_A0_23 : ∀ d ∈ A0, ¬ 23 ∣ d := by
    intro d hd h23
    exact absurd (dvd_trans h23 (hA0_div d hd).1) (by decide)
  obtain ⟨A1, hA1_mem, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (A := A0) (L := 18) (p := 23) (by decide) (by decide)
      hndvd_A0_23 (by rw [hA0_sum]; decide)
      (by rw [hA0_sum]; exact hA0_cov) e23
  rw [hA0_sum] at hA1_sum hA1_cov
  have hSA1_ge : 258251 ≤ ∑ d ∈ A1, d := by
    rw [hA1_sum]; have := sigmaPE_23_ge_553 he23_ge2; nlinarith
  have hndvd_A1_157 : ∀ d ∈ A1, ¬ 157 ∣ d := by
    intro d hd h157
    rcases hA1_mem d hd with ⟨x, hx, j, _, rfl⟩
    rcases (by norm_num : Nat.Prime 157).dvd_mul.mp h157 with hx157 | hj157
    · exact absurd (dvd_trans hx157 (hA0_div x hx).1) (by decide)
    · exact absurd ((by norm_num : Nat.Prime 157).dvd_of_dvd_pow hj157) (by decide)
  obtain ⟨A2, hA2_mem, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (A := A1) (L := 18) (p := 157) (by decide) (by decide)
      hndvd_A1_157 (by omega) (by rw [hA1_sum]; exact hA1_cov) e157
  have hsig157_ge : 158 ≤ sigmaPE 157 e157 := sigmaPE_ge_add_one he157_lo
  have hSA2_ge : 40803658 ≤ ∑ d ∈ A2, d := by
    rw [hA2_sum]; nlinarith
  have hndvd_A2_p1 : ∀ d ∈ A2, ¬ p1 ∣ d := by
    intro d hd hp1d
    rcases hA2_mem d hd with ⟨y, hy, k, _, rfl⟩
    rcases hp1_p.dvd_mul.mp hp1d with hyp1 | hkp1
    · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
      rcases hp1_p.dvd_mul.mp hyp1 with hxp1 | hjp1
      · have h525 := dvd_trans hxp1 (hA0_div x hx).1
        have hcop : p1.Coprime 525 := by
          have hc3 : p1.Coprime 3 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have hc5 : p1.Coprime 5 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have hc7 : p1.Coprime 7 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have : (525 : ℕ) = 3 * (5 * 5) * 7 := by decide
          rw [this]; exact ((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7)
        exact absurd (Nat.dvd_gcd (dvd_refl p1) h525) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
      · have hle := Nat.le_of_dvd (by decide) (hp1_p.dvd_of_dvd_pow hjp1); omega
    · have hle := Nat.le_of_dvd (by decide) (hp1_p.dvd_of_dvd_pow hkp1); omega
  obtain ⟨A3, hA3_mem, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (A := A2) (L := 18) (p := p1) (by decide) (by omega)
      hndvd_A2_p1 (by clear * - hp1_lt hSA2_ge; omega) (by rw [hA2_sum]; exact hA2_cov) a1
  have hsig1_ge : 164 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSA3_ge : 6691799912 ≤ ∑ d ∈ A3, d := by
    rw [hA3_sum]; nlinarith
  have hndvd_A3_p2 : ∀ d ∈ A3, ¬ p2 ∣ d := by
    intro d hd hp2d
    rcases hA3_mem d hd with ⟨z, hz, m, _, rfl⟩
    rcases hp2_p.dvd_mul.mp hp2d with hzp2 | hmp2
    · rcases hA2_mem z hz with ⟨y, hy, k, _, rfl⟩
      rcases hp2_p.dvd_mul.mp hzp2 with hyp2 | hkp2
      · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
        rcases hp2_p.dvd_mul.mp hyp2 with hxp2 | hjp2
        · have h525 := dvd_trans hxp2 (hA0_div x hx).1
          have hcop : p2.Coprime 525 := by
            have hc3 : p2.Coprime 3 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hc5 : p2.Coprime 5 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hc7 : p2.Coprime 7 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have : (525 : ℕ) = 3 * (5 * 5) * 7 := by decide
            rw [this]; exact ((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7)
          exact absurd (Nat.dvd_gcd (dvd_refl p2) h525) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
        · have hle := Nat.le_of_dvd (by decide) (hp2_p.dvd_of_dvd_pow hjp2); omega
      · have hle := Nat.le_of_dvd (by decide) (hp2_p.dvd_of_dvd_pow hkp2); omega
    · have hle := Nat.le_of_dvd (by omega) (hp2_p.dvd_of_dvd_pow hmp2); omega
  obtain ⟨A4, hA4_mem, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (A := A3) (L := 18) (p := p2) (by decide) (by omega)
      hndvd_A3_p2 (by clear * - hp2_lt hSA3_ge; omega) (by rw [hA3_sum]; exact hA3_cov) a2
  have hsig2_ge : 168 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSA4_ge : 1124222385216 ≤ ∑ d ∈ A4, d := by
    rw [hA4_sum]; nlinarith
  have hndvd_A4_p3 : ∀ d ∈ A4, ¬ p3 ∣ d := by
    intro d hd hp3d
    rcases hA4_mem d hd with ⟨w, hw, r, _, rfl⟩
    rcases hp3_p.dvd_mul.mp hp3d with hwp3 | hrp3
    · rcases hA3_mem w hw with ⟨z, hz, m, _, rfl⟩
      rcases hp3_p.dvd_mul.mp hwp3 with hzp3 | hmp3
      · rcases hA2_mem z hz with ⟨y, hy, k, _, rfl⟩
        rcases hp3_p.dvd_mul.mp hzp3 with hyp3 | hkp3
        · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
          rcases hp3_p.dvd_mul.mp hyp3 with hxp3 | hjp3
          · have h525 := dvd_trans hxp3 (hA0_div x hx).1
            have hcop : p3.Coprime 525 := by
              have hc3 : p3.Coprime 3 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
              have hc5 : p3.Coprime 5 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
              have hc7 : p3.Coprime 7 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
              have : (525 : ℕ) = 3 * (5 * 5) * 7 := by decide
              rw [this]; exact ((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7)
            exact absurd (Nat.dvd_gcd (dvd_refl p3) h525) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
          · have hle := Nat.le_of_dvd (by decide) (hp3_p.dvd_of_dvd_pow hjp3); omega
        · have hle := Nat.le_of_dvd (by decide) (hp3_p.dvd_of_dvd_pow hkp3); omega
      · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hmp3); omega
    · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hrp3); omega
  obtain ⟨A5, hA5_mem, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (A := A4) (L := 18) (p := p3) (by decide) (by omega)
      hndvd_A4_p3 (by clear * - hp3_lt hSA4_ge; omega) (by rw [hA4_sum]; exact hA4_cov) a3
  have hA5_sub : A5 ⊆ n.properDivisors := by
    intro d hd
    rcases hA5_mem d hd with ⟨w, hw, t, ht, rfl⟩
    rcases hA4_mem w hw with ⟨z, hz, r, hr, rfl⟩
    rcases hA3_mem z hz with ⟨y, hy, m, hm, rfl⟩
    rcases hA2_mem y hy with ⟨u, hu, k, hk, rfl⟩
    rcases hA1_mem u hu with ⟨x, hx, j, hj, rfl⟩
    obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
    rw [Nat.mem_properDivisors, hn_def]
    refine ⟨?_, ?_⟩
    · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 23 hj)) (Nat.pow_dvd_pow 157 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 23 ^ e23 := by positivity
        have : 0 < 157 ^ e157 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 23 ^ j * 157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hj) (Nat.pow_le_pow_right (by omega) hk))
          (Nat.pow_le_pow_right (by omega) hm)) (Nat.pow_le_pow_right (by omega) hr))
          (Nat.pow_le_pow_right (by omega) ht)
      calc x * 23 ^ j * 157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (23 ^ j * 157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 525 * (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS5_ge : n ≤ 2 * (∑ d ∈ A5, d) := by
    have hsum_eq : ∑ d ∈ A5, d =
        467 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum]
    rw [hn_def, hsum_eq]
    have h525 : 525 ≤ 2 * 467 := by decide
    have h23 : 23 ^ e23 ≤ sigmaPE 23 e23 := sigmaPE_ge_pow 23 e23
    have h157 : 157 ^ e157 ≤ sigmaPE 157 e157 := sigmaPE_ge_pow 157 e157
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 467) * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h525 h23) h157) h1) h2) h3
      _ = 2 * (467 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ A5, d) - 18 := by
    have hSA5_big : 1124222385216 ≤ ∑ d ∈ A5, d := by
      rw [hA5_sum]; exact le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Delta hDelta_ge (by rw [← hA5_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hA5_sub, hT_sum⟩

private lemma big_delta_cov_eQ_eq1
    {e157 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he157_lo : 1 ≤ e157)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_163 : 163 ≤ p1) (hp2_167 : 167 ≤ p2) (hp3_173 : 173 ≤ p3)
    (hp1_lt : p1 < 501)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_raw : 2 * (12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      23808 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 41 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have h157_le : 157 ≤ 157 ^ e157 := by
    calc 157 = 157 ^ 1 := (pow_one 157).symm
      _ ≤ 157 ^ e157 := Nat.pow_le_pow_right (by omega) he157_lo
  have hp2_lt : p2 < 1798925 := by
    by_contra hge
    have hle : 12075 * 157 * 163 * 1798925 * 1798925 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 12075 h157_le) (le_trans hp1_163 hp1_le_pow))
        (le_trans (by omega) hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 12075 * 157 * 163 * 1798925 * 1798925 := by norm_num [LIMIT]
    omega
  set C0 := properDivs12075.toFinset
  obtain ⟨hC0_div, hC0_sum, hC0_cov⟩ := seed12075_cov
  have hndvd_C0_157 : ∀ d ∈ C0, ¬ 157 ∣ d := by
    intro d hd h157
    exact absurd (dvd_trans h157 (hC0_div d hd).1) (by decide)
  obtain ⟨C1, hC1_mem, hC1_sum, hC1_cov⟩ :=
    cover_mul_prime_pow_sym (A := C0) (L := 18) (p := 157) (by decide) (by decide)
      hndvd_C0_157 (by rw [hC0_sum]; norm_num)
      (by rw [hC0_sum]; exact hC0_cov) e157
  rw [hC0_sum] at hC1_sum hC1_cov
  have hsig157_ge : 158 ≤ sigmaPE 157 e157 := sigmaPE_ge_add_one he157_lo
  have hSC1_ge : 1853814 ≤ ∑ d ∈ C1, d := by
    rw [hC1_sum]; nlinarith
  have hndvd_C1_p1 : ∀ d ∈ C1, ¬ p1 ∣ d := by
    intro d hd hp1d
    rcases hC1_mem d hd with ⟨x, hx, k, _, rfl⟩
    rcases hp1_p.dvd_mul.mp hp1d with hxp1 | hkp1
    · have h12075 := dvd_trans hxp1 (hC0_div x hx).1
      have hcop : p1.Coprime 12075 := by
        have hc3 : p1.Coprime 3 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
        have hc5 : p1.Coprime 5 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
        have hc7 : p1.Coprime 7 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
        have hc23 : p1.Coprime 23 := (hp1_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
        have : (12075 : ℕ) = 3 * (5 * 5) * 7 * 23 := by norm_num
        rw [this]; exact (((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7).mul_right hc23)
      exact absurd (Nat.dvd_gcd (dvd_refl p1) h12075) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
    · have hle := Nat.le_of_dvd (by decide) (hp1_p.dvd_of_dvd_pow hkp1); omega
  obtain ⟨C2, hC2_mem, hC2_sum, hC2_cov⟩ :=
    cover_mul_prime_pow_sym (A := C1) (L := 18) (p := p1) (by decide) (by omega)
      hndvd_C1_p1 (by clear * - hp1_lt hSC1_ge; omega) (by rw [hC1_sum]; exact hC1_cov) a1
  have hsig1_ge : 164 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSC2_ge : 304025496 ≤ ∑ d ∈ C2, d := by
    rw [hC2_sum]; nlinarith
  have hndvd_C2_p2 : ∀ d ∈ C2, ¬ p2 ∣ d := by
    intro d hd hp2d
    rcases hC2_mem d hd with ⟨y, hy, m, _, rfl⟩
    rcases hp2_p.dvd_mul.mp hp2d with hyp2 | hmp2
    · rcases hC1_mem y hy with ⟨x, hx, k, _, rfl⟩
      rcases hp2_p.dvd_mul.mp hyp2 with hxp2 | hkp2
      · have h12075 := dvd_trans hxp2 (hC0_div x hx).1
        have hcop : p2.Coprime 12075 := by
          have hc3 : p2.Coprime 3 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have hc5 : p2.Coprime 5 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have hc7 : p2.Coprime 7 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have hc23 : p2.Coprime 23 := (hp2_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have : (12075 : ℕ) = 3 * (5 * 5) * 7 * 23 := by norm_num
          rw [this]; exact (((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7).mul_right hc23)
        exact absurd (Nat.dvd_gcd (dvd_refl p2) h12075) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
      · have hle := Nat.le_of_dvd (by decide) (hp2_p.dvd_of_dvd_pow hkp2); omega
    · have hle := Nat.le_of_dvd (by omega) (hp2_p.dvd_of_dvd_pow hmp2); omega
  obtain ⟨C3, hC3_mem, hC3_sum, hC3_cov⟩ :=
    cover_mul_prime_pow_sym (A := C2) (L := 18) (p := p2) (by decide) (by omega)
      hndvd_C2_p2 (by clear * - hp2_lt hSC2_ge; omega) (by rw [hC2_sum]; exact hC2_cov) a2
  have hsig2_ge : 168 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSC3_ge : 51076283328 ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum]; nlinarith
  set P := 157 ^ e157 * p1 ^ a1 * p2 ^ a2
  have hSC3_ge_P : 11733 * P ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum, hC2_sum, hC1_sum]
    dsimp only [P]
    have h157 := sigmaPE_ge_pow 157 e157
    have h1 := sigmaPE_ge_pow p1 a1
    have h2 := sigmaPE_ge_pow p2 a2
    calc 11733 * (157 ^ e157 * p1 ^ a1 * p2 ^ a2)
        = 11733 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 := by ring
      _ ≤ 11733 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11733 h157) h1) h2
  have hstep_p3 : 2 * 18 + p3 * 18 ≤ (∑ d ∈ C3, d) + 1 := by
    by_cases hP_ge : 11271667 ≤ P
    · have hprod_lt : 12075 * P * p3 < LIMIT := by
        have hle : 12075 * P * p3 ≤ n := by
          rw [hn_def]; dsimp only [P]
          have : 12075 * (157 ^ e157 * p1 ^ a1 * p2 ^ a2) * p3 =
              12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ hp3_le_pow
        clear * - hle hn_lt; omega
      have hP_quad : 18 * LIMIT ≤ 12075 * P * (11733 * P - 35) := by
        have h1 : 18 * LIMIT ≤ 12075 * 11271667 * (11733 * 11271667 - 35) := by norm_num [LIMIT]
        have h2 : 12075 * 11271667 * (11733 * 11271667 - 35) ≤ 12075 * P * (11733 * P - 35) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 12075 hP_ge)
            (Nat.sub_le_sub_right (Nat.mul_le_mul_left 11733 hP_ge) 35)
        exact le_trans h1 h2
      have h18p3 : (12075 * P) * (18 * p3) < (12075 * P) * (11733 * P - 35) := by
        calc (12075 * P) * (18 * p3) = 18 * (12075 * P * p3) := by ring
          _ < 18 * LIMIT := Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
          _ ≤ 12075 * P * (11733 * P - 35) := hP_quad
      have hlt : 18 * p3 < 11733 * P - 35 := Nat.lt_of_mul_lt_mul_left h18p3
      have : 35 ≤ 11733 * P := by clear * - hP_ge; omega
      clear * - hlt hSC3_ge_P this; omega
    · have hP_lt' : P < 11271667 := by omega
      have he157_eq : e157 = 1 := by
        by_contra hne
        have hge : 2 ≤ e157 := by omega
        have h1 : 157 ^ 2 * 163 * 167 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hge)
            (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)
        have h2 : 11271667 ≤ 157 ^ 2 * 163 * 167 := by norm_num
        omega
      have ha1_eq : a1 = 1 := by
        by_contra hne
        have hge : 2 ≤ a1 := by omega
        have hpow : 163 ^ 2 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_163 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 157 * 163 ^ 2 * 167 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h157_le hpow) (le_trans hp2_167 hp2_le_pow)
        have h2 : 11271667 ≤ 157 * 163 ^ 2 * 167 := by norm_num
        omega
      have ha2_eq : a2 = 1 := by
        by_contra hne
        have hge : 2 ≤ a2 := by omega
        have hpow : 167 ^ 2 ≤ p2 ^ a2 :=
          le_trans (Nat.pow_le_pow_left hp2_167 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 157 * 163 * 167 ^ 2 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h157_le (le_trans hp1_163 hp1_le_pow)) hpow
        have h2 : 11271667 ≤ 157 * 163 * 167 ^ 2 := by norm_num
        omega
      have hP_eq : P = 157 * p1 * p2 := by
        dsimp only [P]; rw [he157_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
      have hp1p2_le : p1 * p2 ≤ 71794 := by
        have h1 : 157 * (p1 * p2) < 11271667 := by
          calc 157 * (p1 * p2) = 157 * p1 * p2 := by ring
            _ = P := hP_eq.symm
            _ < 11271667 := hP_lt'
        omega
      have hp2_lt501 : p2 < 501 := by
        by_contra hge
        have h1 : 163 * 501 ≤ p1 * p2 := Nat.mul_le_mul hp1_163 (by omega)
        omega
      have hckP := List.all_eq_true.mp (List.all_eq_true.mp smallP_ok p1
        (mem_primesP1 hp1_p hp1_163 hp1_lt)) p2 (mem_primesP1 hp2_p (by omega) hp2_lt501)
      dsimp only [checkSmallPPair] at hckP
      have hcondP : (p2 ≤ p1 || 71794 < p1 * p2) = false := by
        rw [decide_eq_false (by clear * - hp12; omega), decide_eq_false (by clear * - hp1p2_le; omega)]; rfl
      rw [if_neg (by rw [hcondP]; decide)] at hckP
      set dpre := 12075 * 157 * p1 * p2
      set spre := 23808 * 158 * (p1 + 1) * (p2 + 1)
      rcases Bool.or_eq_true_iff.mp hckP with hab_pre | hcap_p3
      · exfalso
        have h1 := of_decide_eq_true hab_pre
        have hd_pos : 0 < dpre := by dsimp only [dpre]; positivity
        have hd_dvd : dpre ∣ n := ⟨p3 ^ a3, by
          rw [hn_def, he157_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]⟩
        have hd_lt : dpre < n := by
          have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) hp3_le_pow
          calc dpre = dpre * 1 := (mul_one dpre).symm
            _ < dpre * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt1 hd_pos
            _ = n := by rw [hn_def, he157_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
        have hdef_pre : ∑ d ∈ dpre.divisors, d < 2 * dpre :=
          sum_divisors_lt_of_deficient hd_pos (hDef dpre (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hl_pre : dpre = ([(3, 1), (5, 2), (7, 1), (23, 1), (157, 1), (p1, 1), (p2, 1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
          dsimp only [dpre]; simp; ring
        have hl_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, 1), (157, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)), x.1.Prime := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
          · norm_num
          · exact hp1_p
          · exact hp2_p
        have hl_pw : ([(3, 1), (5, 2), (7, 1), (23, 1), (157, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
          simp [List.pairwise_cons]; omega
        have hsig_pre : ∑ d ∈ dpre.divisors, d = spre := by
          rw [hl_pre, sum_divisors_list_prod _ hl_pr hl_pw]
          dsimp only [spre]
          have h3 : sigmaPE 3 1 = 4 := by decide
          have h5 : sigmaPE 5 2 = 31 := by decide
          have h7 : sigmaPE 7 1 = 8 := by decide
          have h23 : sigmaPE 23 1 = 24 := by decide
          have h157 : sigmaPE 157 1 = 158 := by decide
          have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            h3, h5, h7, h23, h157, hs1, hs2]
          ring
        rw [hsig_pre] at hdef_pre
        omega
      · have h1 := of_decide_eq_true hcap_p3
        have hp3_lt_300k : p3 < 300000 := by
          by_contra hge
          have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 300000) (by norm_num) (by clear * - hge; omega) a3
          have hsub : (300000 : ℕ) - 1 = 299999 := by norm_num
          rw [hsub] at h3
          have hsig1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
          have hAb' : 2 * (dpre * p3 ^ a3) < spre * sigmaPE p3 a3 := by
            rw [he157_eq, ha1_eq, ha2_eq, hsig1, hsig1, hsig1, pow_one, pow_one, pow_one] at hAb_raw
            exact hAb_raw
          have hmul : (2 * (dpre * p3 ^ a3)) * 299999 < (2 * (dpre * p3 ^ a3)) * 299999 := by
            calc (2 * (dpre * p3 ^ a3)) * 299999
                < (spre * sigmaPE p3 a3) * 299999 := Nat.mul_lt_mul_of_pos_right hAb' (by norm_num)
              _ = spre * (sigmaPE p3 a3 * 299999) := by ring
              _ < spre * (p3 ^ a3 * 300000) := Nat.mul_lt_mul_of_pos_left h3 (by dsimp only [spre]; positivity)
              _ = (spre * 300000) * p3 ^ a3 := by ring
              _ ≤ (2 * dpre * 299999) * p3 ^ a3 := Nat.mul_le_mul_right _ h1
              _ = (2 * (dpre * p3 ^ a3)) * 299999 := by ring
          exact lt_irrefl _ hmul
        clear * - hp3_lt_300k hSC3_ge; omega
  have hndvd_C3_p3 : ∀ d ∈ C3, ¬ p3 ∣ d := by
    intro d hd hp3d
    rcases hC3_mem d hd with ⟨z, hz, r, _, rfl⟩
    rcases hp3_p.dvd_mul.mp hp3d with hzp3 | hrp3
    · rcases hC2_mem z hz with ⟨y, hy, m, _, rfl⟩
      rcases hp3_p.dvd_mul.mp hzp3 with hyp3 | hmp3
      · rcases hC1_mem y hy with ⟨x, hx, k, _, rfl⟩
        rcases hp3_p.dvd_mul.mp hyp3 with hxp3 | hkp3
        · have h12075 := dvd_trans hxp3 (hC0_div x hx).1
          have hcop : p3.Coprime 12075 := by
            have hc3 : p3.Coprime 3 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hc5 : p3.Coprime 5 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hc7 : p3.Coprime 7 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have hc23 : p3.Coprime 23 := (hp3_p.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have : (12075 : ℕ) = 3 * (5 * 5) * 7 * 23 := by norm_num
            rw [this]; exact (((hc3.mul_right (hc5.mul_right hc5)).mul_right hc7).mul_right hc23)
          exact absurd (Nat.dvd_gcd (dvd_refl p3) h12075) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
        · have hle := Nat.le_of_dvd (by decide) (hp3_p.dvd_of_dvd_pow hkp3); omega
      · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hmp3); omega
    · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hrp3); omega
  obtain ⟨C4, hC4_mem, hC4_sum, hC4_cov⟩ :=
    cover_mul_prime_pow_sym (A := C3) (L := 18) (p := p3) (by decide) (by omega)
      hndvd_C3_p3 hstep_p3 (by rw [hC3_sum]; exact hC3_cov) a3
  have hC4_sub : C4 ⊆ n.properDivisors := by
    intro d hd
    rcases hC4_mem d hd with ⟨z, hz, t, ht, rfl⟩
    rcases hC3_mem z hz with ⟨y, hy, r, hr, rfl⟩
    rcases hC2_mem y hy with ⟨u, hu, m, hm, rfl⟩
    rcases hC1_mem u hu with ⟨x, hx, k, hk, rfl⟩
    obtain ⟨hx_dvd, hx_lt⟩ := hC0_div x hx
    rw [Nat.mem_properDivisors, hn_def]
    refine ⟨?_, ?_⟩
    · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 157 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 157 ^ e157 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_right (by omega) hm))
          (Nat.pow_le_pow_right (by omega) hr)) (Nat.pow_le_pow_right (by omega) ht)
      calc x * 157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (157 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 12075 * (157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS4_ge : n ≤ 2 * (∑ d ∈ C4, d) := by
    have hsum_eq : ∑ d ∈ C4, d =
        11733 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hC4_sum, hC3_sum, hC2_sum, hC1_sum]
    rw [hn_def, hsum_eq]
    have h12075 : 12075 ≤ 2 * 11733 := by norm_num
    have h157 : 157 ^ e157 ≤ sigmaPE 157 e157 := sigmaPE_ge_pow 157 e157
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 11733) * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h12075 h157) h1) h2) h3
      _ = 2 * (11733 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ C4, d) - 18 := by
    have hSC4_big : 51076283328 ≤ ∑ d ∈ C4, d := by
      rw [hC4_sum]; exact le_trans hSC3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hC4_cov Delta hDelta_ge (by rw [← hC4_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hC4_sub, hT_sum⟩

/- ### Part 7: Main box-closure theorem -/

private theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ ⟨hpr_all, hpw_all⟩ n hn_lt hWeird hDef
  -- Unpack fixed prefix xs = [(3,1), (5,2), (7,1), (23,e23), (157,e157)]
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨q3, e3⟩, xs1, h3, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨⟨q5, e5⟩, xs2, h5, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨⟨q7, e7⟩, xs3, h7, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨⟨q23, e23⟩, xs4, h23, hslots4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots4 with ⟨⟨q157, e157⟩, xs5, h157, hslots5, rfl⟩
  have hxs5 : xs5 = [] := List.forall₂_nil_left_iff.mp hslots5
  subst hxs5
  rcases h3 with ⟨_, hq3, _, he3⟩
  rcases h5 with ⟨_, hq5, _, he5⟩
  rcases h7 with ⟨_, hq7, _, he7⟩
  rcases h23 with ⟨_, hq23, he23_lo, _⟩
  rcases h157 with ⟨_, hq157, he157_lo, _⟩
  dsimp only at hq3 he3 hq5 he5 hq7 he7 hq23 he23_lo hq157 he157_lo
  have hq3' : q3 = 3 := hq3.symm; subst hq3'
  have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  have hq5' : q5 = 5 := hq5.symm; subst hq5'
  have he5' : e5 = 2 := (he5 rfl).symm; subst he5'
  have hq7' : q7 = 7 := hq7.symm; subst hq7'
  have he7' : e7 = 1 := (he7 rfl).symm; subst he7'
  have hq23' : q23 = 23 := hq23.symm; subst hq23'
  have hq157' : q157 = 157 := hq157.symm; subst hq157'
  -- Unpack 3-prime tail ys = [(p1,a1), (p2,a2), (p3,a3)]
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge159, _, hp1_p, hp1_odd, ha1_pos,
    hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  -- Exact first admissible tail (163, 167, 173)
  have hp1_163 : 163 ≤ p1 := by
    by_contra hlt
    have : p1 < 163 := by omega
    interval_cases p1 <;> exact absurd hp1_p (by norm_num)
  have hp2_167 : 167 ≤ p2 := by
    by_contra hlt
    have : p2 = 165 ∨ p2 = 166 := by omega
    rcases this with rfl | rfl <;> exact absurd hp2_p (by norm_num)
  have hp3_173 : 173 ≤ p3 := by
    by_contra hlt
    have : 169 ≤ p3 := by omega
    have : p3 < 173 := by omega
    interval_cases p3 <;> exact absurd hp3_p (by norm_num)
  -- Express n and sigma(n) cleanly
  have hn_list : n = (([(3, 1), (5, 2), (7, 1), (23, e23), (157, e157)] ++
      [(p1, a1), (p2, a2), (p3, a3)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_def : n = 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_list]; simp; ring
  have hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_list, sum_divisors_list_prod _ hpr_all hpw_all]
    have h3 : sigmaPE 3 1 = 4 := by decide
    have h5 : sigmaPE 5 2 = 31 := by decide
    have h7 : sigmaPE 7 1 = 8 := by decide
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, h3, h5, h7]
    ring
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hn_pos : 0 < n := by
      rw [hn_def]
      have : 0 < 23 ^ e23 := by positivity
      have : 0 < 157 ^ e157 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
      positivity
    exact sum_divisors_gt_of_abundant hn_pos hWeird.1
  have hsig_gt : 2 * (525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      992 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_def, ← hsig_n]; exact hAb_div
  -- Strict ordered cap p1 < 501 and global ratio 41 * Delta < n
  have hQ_ub : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 :=
    sigmaPE_mul_sub_lt_of_le (p := 23) (b := 23) (by decide) le_rfl e23
  have h157_ub : sigmaPE 157 e157 * 156 < 157 ^ e157 * 157 :=
    sigmaPE_mul_sub_lt_of_le (p := 157) (b := 157) (by decide) le_rfl e157
  have hp1_lt : p1 < 501 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 501) (by decide) (by omega) a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 503) (by decide) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 505) (by decide) (by omega) a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 157 e157 * 156) *
        (sigmaPE p1 a1 * 500) * (sigmaPE p2 a2 * 502) * (sigmaPE p3 a3 * 504) <
        (23 ^ e23 * 23) * (157 ^ e157 * 157) *
        (p1 ^ a1 * 501) * (p2 ^ a2 * 503) * (p3 ^ a3 * 505) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h157_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 22 * 156 * 500 * 502 * 504)
    have hconst : 992 * 23 * 157 * 501 * 503 * 505 ≤ 2 * 525 * (22 * 156 * 500 * 502 * 504) := by norm_num
    have h3' : 2 * (525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 156 * 500 * 502 * 504) <
        2 * (525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 156 * 500 * 502 * 504) := by
      calc _ < (992 * sigmaPE 23 e23 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
              (22 * 156 * 500 * 502 * 504) := h2'
        _ = 992 * ((sigmaPE 23 e23 * 22) * (sigmaPE 157 e157 * 156) *
              (sigmaPE p1 a1 * 500) * (sigmaPE p2 a2 * 502) * (sigmaPE p3 a3 * 504)) := by ring
        _ < 992 * ((23 ^ e23 * 23) * (157 ^ e157 * 157) *
              (p1 ^ a1 * 501) * (p2 ^ a2 * 503) * (p3 ^ a3 * 505)) := h1'
        _ = (992 * 23 * 157 * 501 * 503 * 505) *
              (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (2 * 525 * (22 * 156 * 500 * 502 * 504)) *
              (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
              (22 * 156 * 500 * 502 * 504) := by ring
    exact lt_irrefl _ h3'
  -- Excess Delta = sigma(n) - 2*n and 41 * Delta < n
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 41 * Delta < n := by
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 163) (by decide) hp1_163 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 167) (by decide) hp2_167 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 173) (by decide) hp3_173 a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 157 e157 * 156) *
        (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 166) * (sigmaPE p3 a3 * 172) <
        (23 ^ e23 * 23) * (157 ^ e157 * 157) *
        (p1 ^ a1 * 163) * (p2 ^ a2 * 167) * (p3 ^ a3 * 173) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h157_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992 * 41)
    have hconst : 992 * 41 * 23 * 157 * 163 * 167 * 173 ≤ 83 * 525 * (22 * 156 * 162 * 166 * 172) := by norm_num
    have h41 : (41 * (∑ d ∈ n.divisors, d)) * (22 * 156 * 162 * 166 * 172) <
        (83 * n) * (22 * 156 * 162 * 166 * 172) := by
      calc (41 * (∑ d ∈ n.divisors, d)) * (22 * 156 * 162 * 166 * 172)
          = (992 * 41) * ((sigmaPE 23 e23 * 22) * (sigmaPE 157 e157 * 156) *
              (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 166) * (sigmaPE p3 a3 * 172)) := by rw [hsig_n]; ring
        _ < (992 * 41) * ((23 ^ e23 * 23) * (157 ^ e157 * 157) *
              (p1 ^ a1 * 163) * (p2 ^ a2 * 167) * (p3 ^ a3 * 173)) := h1'
        _ = (992 * 41 * 23 * 157 * 163 * 167 * 173) *
              (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (83 * 525 * (22 * 156 * 162 * 166 * 172)) *
              (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = (83 * n) * (22 * 156 * 162 * 166 * 172) := by rw [hn_def]; ring
    have hlt := Nat.lt_of_mul_lt_mul_right h41
    dsimp only [Delta]; omega
  -- Global exponent bounds e23 <= 6, e157 <= 4
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have h157_le : 157 ≤ 157 ^ e157 := by
    calc 157 = 157 ^ 1 := (pow_one 157).symm
      _ ≤ 157 ^ e157 := Nat.pow_le_pow_right (by omega) he157_lo
  have h23_le : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := (pow_one 23).symm
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_lo
  have he23_le6 : e23 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ≤ e23 := by omega
    have hle : 525 * 23 ^ 7 * 157 * 163 * 167 * 173 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by omega) h7)) h157_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 7 * 157 * 163 * 167 * 173 := by norm_num [LIMIT]
    omega
  have he157_le4 : e157 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ e157 := by omega
    have hle : 525 * 23 * 157 ^ 5 * 163 * 167 * 173 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_le) (Nat.pow_le_pow_right (by omega) h5))
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 * 157 ^ 5 * 163 * 167 * 173 := by norm_num [LIMIT]
    omega
  -- Parity: 32 | 992 | sigma(n) and Odd n => Delta % 4 = 2
  have hn_odd : Odd n := by
    rw [hn_def]
    exact (((((by decide : Odd 525).mul ((by decide : Odd 23).pow)).mul
      ((by decide : Odd 157).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
  have hsig_div4 : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 992) _) _) _) _) _
  have hDelta_mod4 : Delta % 4 = 2 := by
    rcases hn_odd with ⟨u, hu⟩
    rcases hsig_div4 with ⟨v, hv⟩
    dsimp only [Delta]; omega
  -- Case split: Delta ≥ 18 vs Delta < 18
  by_cases hD18 : 18 ≤ Delta
  · by_cases he23_2 : 2 ≤ e23
    · obtain ⟨T, hT_sub, hT_sum⟩ :=
        big_delta_cov_eQ_ge2 he23_2 he157_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_163 hp2_167 hp3_173 hp1_lt hp12 hp23
          hn_def hn_lt hD18 hDelta_ratio
      exact weird_contradiction_of_cover hWeird hT_sub hT_sum
    · have he23_1 : e23 = 1 := by omega
      have hn_def1 : n = 12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        rw [hn_def, he23_1, pow_one]
      have hAb_raw1 : 2 * (12075 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          23808 * sigmaPE 157 e157 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        have hs23 : sigmaPE 23 1 = 24 := by decide
        have h := hsig_gt
        rw [he23_1, pow_one, hs23] at h
        exact h
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        big_delta_cov_eQ_eq1 he157_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_163 hp2_167 hp3_173 hp1_lt hp12 hp23
          hn_def1 hn_lt hDef hAb_raw1 hD18 hDelta_ratio
      exact weird_contradiction_of_cover hWeird hT_sub hT_sum
  · have hD_cases : Delta = 2 ∨ Delta = 6 ∨ Delta = 10 ∨ Delta = 14 := by omega
    have h525_dvd : 525 ∣ n := by
      rw [hn_def]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right 525 _) _) _) _) _
    have hn_gt_10 : 10 < n := by
      have h1 : 525 ≤ n := by
        rw [hn_def]
        have hpos : 0 < 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
          have : 0 < 23 ^ e23 := by positivity
          have : 0 < 157 ^ e157 := by positivity
          have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
          have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
          have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
          positivity
        have hre : 525 * 23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
            525 * (23 ^ e23 * 157 ^ e157 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        rw [hre]; exact Nat.le_mul_of_pos_right 525 hpos
      omega
    rcases hD_cases with h2 | h6 | h10 | h14
    · exact small_delta_elim (Or.inl h2) he23_lo he23_le6 he157_lo he157_le4
        ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp1_163 hp2_167 hp3_173 hp1_lt
        hp12 hp23 hp1_odd hp2_odd hn_def hn_lt hDef hAb_div rfl hsig_n
    · -- Delta = 6 = 1 + 5
      have hT_sub : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
        · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 5 ∣ 525) h525_dvd, by omega⟩
      exact weird_contradiction_of_cover hWeird hT_sub
        (by change ∑ d ∈ ({1, 5} : Finset ℕ), d = Delta; rw [h6]; decide)
    · -- Delta = 10 = 3 + 7
      have hT_sub : ({3, 7} : Finset ℕ) ⊆ n.properDivisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 3 ∣ 525) h525_dvd, by omega⟩
        · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 7 ∣ 525) h525_dvd, by omega⟩
      exact weird_contradiction_of_cover hWeird hT_sub
        (by change ∑ d ∈ ({3, 7} : Finset ℕ), d = Delta; rw [h10]; decide)
    · exact small_delta_elim (Or.inr h14) he23_lo he23_le6 he157_lo he157_le4
        ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp1_163 hp2_167 hp3_173 hp1_lt
        hp12 hp23 hp1_odd hp2_odd hn_def hn_lt hDef hAb_div rfl hsig_n

end Erdos470Cutoff159P23P157H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  Erdos470Cutoff159P23P157H3.main_proof
